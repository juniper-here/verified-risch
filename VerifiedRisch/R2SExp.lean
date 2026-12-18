import VerifiedRisch.R2InfSer
import VerifiedRisch.R2InfVal

/-!
# The expansion at infinity of `K(s)` (milestone S5)

`expF : K(s) →+* K((T))` with `s ↦ T⁻¹`. `exists_zMap_pow_mul`: an element of `infRing` whose
coefficients `T⁰, …, T^(E−1)` vanish is `ε^E` times an element of `infRing`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

lemma polyInf_injective : Function.Injective (polyInf (K := K)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext m
  have := congrArg (fun x : LaurentSeries K ↦ x.coeff (-(m : ℤ))) hp
  simpa [coeff_polyInf] using this

/-- The expansion at infinity: `s ↦ T⁻¹`. -/
noncomputable def expF : RatFunc K →+* LaurentSeries K :=
  IsFractionRing.lift (A := K[X]) (K := RatFunc K) (polyInf_injective (K := K))

lemma expF_algebraMap (p : K[X]) : expF (algebraMap K[X] (RatFunc K) p) = polyInf p :=
  IsFractionRing.lift_algebraMap _ p

lemma expF_tE : expF (tE K (RatFunc K)) = HahnSeries.single (-1 : ℤ) (1 : K) := by
  rw [tE, expF_algebraMap, polyInf, coe_eval₂RingHom, eval₂_X]

lemma expF_zMap (a : K[X]) : expF (zMap K (RatFunc K) a) = ofPS (a : PowerSeries K) := by
  have : expF.comp (zMap K (RatFunc K)) = (HahnSeries.ofPowerSeries ℤ K).comp
      (Polynomial.coeToPowerSeries.ringHom) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · have h : zMap K (RatFunc K) (C c) = algebraMap K[X] (RatFunc K) (C c) := by
        simp [zMap]
      simp only [RingHom.comp_apply, h, expF_algebraMap]
      simp [polyInf, HahnSeries.C_apply]
    · have h : zMap K (RatFunc K) X = (tE K (RatFunc K))⁻¹ := by
        rw [zMap, coe_eval₂RingHom, eval₂_X, Ring.inverse_eq_inv']
      simp only [RingHom.comp_apply, h, map_inv₀, expF_tE]
      simp
  exact congrArg (fun f ↦ f a) this

/-- **Vanishing of the first `E` coefficients** at infinity: `f = ε^E f'`. -/
lemma exists_zMap_pow_mul {f : RatFunc K} (hf : f ∈ infRing K (RatFunc K)) (E : ℕ)
    (h0 : ∀ k < E, (expF f).coeff (k : ℤ) = 0) :
    ∃ f' ∈ infRing K (RatFunc K), f = zMap K (RatFunc K) (X ^ E) * f' := by
  obtain ⟨a, b, hb, hab⟩ := hf
  have hb0 : b ≠ 0 := ne_zero_of_coeff hb
  have hbz : zMap K (RatFunc K) b ≠ 0 := zMap_ne_zero hb0
  have hcb : PowerSeries.constantCoeff (b : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; exact hb
  have hex : expF f * ofPS (b : PowerSeries K) = ofPS (a : PowerSeries K) := by
    rw [← expF_zMap, ← expF_zMap, ← hab, map_mul]
  have hg : expF f = ofPS ((a : PowerSeries K) * (b : PowerSeries K)⁻¹) := by
    have hbl : ofPS (b : PowerSeries K) ≠ 0 := by
      intro h
      have := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
        (h.trans (map_zero _).symm)
      exact hcb (by rw [this]; simp)
    refine mul_right_cancel₀ hbl ?_
    rw [hex, map_mul, mul_assoc, ← map_mul, PowerSeries.inv_mul_cancel _ hcb]
    simp
  have hdvd : (PowerSeries.X : PowerSeries K) ^ E ∣ (a : PowerSeries K) := by
    have h1 : (PowerSeries.X : PowerSeries K) ^ E ∣
        (a : PowerSeries K) * (b : PowerSeries K)⁻¹ := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      have := h0 m hm
      rw [hg, coeff_ofPS] at this
      simpa using this
    have h2 := h1.mul_right (b : PowerSeries K)
    rwa [mul_assoc, PowerSeries.inv_mul_cancel _ hcb, mul_one] at h2
  have hdvd' : (X ^ E : K[X]) ∣ a := by
    rw [Polynomial.X_pow_dvd_iff]
    intro m hm
    rw [PowerSeries.X_pow_dvd_iff] at hdvd
    have := hdvd m hm
    rwa [Polynomial.coeff_coe] at this
  obtain ⟨a', rfl⟩ := hdvd'
  refine ⟨zMap K (RatFunc K) a' * (zMap K (RatFunc K) b)⁻¹, ?_, ?_⟩
  · exact (infRing K (RatFunc K)).mul_mem (zMap_mem_infRing a') (inv_zMap_mem_infRing hb)
  · rw [map_mul] at hab
    field_simp
    linear_combination hab

end VerifiedRisch.R2
