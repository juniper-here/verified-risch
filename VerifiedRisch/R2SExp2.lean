import VerifiedRisch.R2SExp

/-!
# Expansion of `infRing` elements in powers of `1/s` (milestone S5)

`infRing_expand`: `f = Σ_{k<E} c_k εᵏ + εᴱ f'` with `c_k` the coefficients of `expF f`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

lemma expF_infRing {f : RatFunc K} (hf : f ∈ infRing K (RatFunc K)) :
    ∃ g : PowerSeries K, expF f = ofPS g := by
  obtain ⟨a, b, hb, hab⟩ := hf
  have hcb : PowerSeries.constantCoeff (b : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; exact hb
  have hex : expF f * ofPS (b : PowerSeries K) = ofPS (a : PowerSeries K) := by
    rw [← expF_zMap, ← expF_zMap, ← hab, map_mul]
  refine ⟨(a : PowerSeries K) * (b : PowerSeries K)⁻¹, ?_⟩
  have hbl : ofPS (b : PowerSeries K) ≠ 0 := by
    intro h
    have := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) (h.trans (map_zero _).symm)
    exact hcb (by rw [this]; simp)
  refine mul_right_cancel₀ hbl ?_
  rw [hex, map_mul, mul_assoc, ← map_mul, PowerSeries.inv_mul_cancel _ hcb]
  simp

lemma coeff_zMap_pow_mul {f : RatFunc K} (hf : f ∈ infRing K (RatFunc K)) (E : ℕ) (m : ℕ)
    (hm : m < E) : (expF (zMap K (RatFunc K) (X ^ E) * f)).coeff (m : ℤ) = 0 := by
  obtain ⟨g, hg⟩ := expF_infRing hf
  have hX : expF (zMap K (RatFunc K) (X ^ E : K[X])) = HahnSeries.single (E : ℤ) (1 : K) := by
    rw [expF_zMap]
    simp [HahnSeries.ofPowerSeries_X_pow]
  rw [map_mul, hX, hg, HahnSeries.coeff_single_mul, coeff_ofPS]
  rw [ite_eq_right_iff.2 fun h ↦ by omega, mul_zero]

lemma coeff_zero_expF {f : RatFunc K} (hf : f ∈ infRing K (RatFunc K)) :
    (expF f).coeff 0 = infVal K f := by
  obtain ⟨a, b, hb, hab⟩ := hf
  rw [infVal_eq hb hab]
  obtain ⟨g, hg⟩ := expF_infRing (⟨a, b, hb, hab⟩ : f ∈ infRing K (RatFunc K))
  have hcb : PowerSeries.constantCoeff (b : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; exact hb
  have hex : expF f * ofPS (b : PowerSeries K) = ofPS (a : PowerSeries K) := by
    rw [← expF_zMap, ← expF_zMap, ← hab, map_mul]
  rw [hg] at hex ⊢
  rw [coeff_ofPS]
  simp only [le_refl, ↓reduceIte, Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff]
  have h2 : g * (b : PowerSeries K) = (a : PowerSeries K) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [map_mul]; exact hex
  have h3 := congrArg PowerSeries.constantCoeff h2
  rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe] at h3
  rw [eq_div_iff hb]
  exact h3

/-- **`f = Σ_{k<E} cₖ εᵏ + εᴱ f'`.** -/
lemma infRing_expand (E : ℕ) : ∀ {f : RatFunc K}, f ∈ infRing K (RatFunc K) →
    ∃ f' ∈ infRing K (RatFunc K), f = ∑ k ∈ Finset.range E,
      algebraMap K[X] (RatFunc K) (C ((expF f).coeff (k : ℤ))) * zMap K (RatFunc K) (X ^ k) +
        zMap K (RatFunc K) (X ^ E) * f' := by
  induction E with
  | zero => intro f hf; exact ⟨f, hf, by simp⟩
  | succ E ih =>
    intro f hf
    obtain ⟨g, hg, hfg⟩ := exists_const_add hf
    obtain ⟨f', hf', hgf⟩ := ih hg
    refine ⟨f', hf', ?_⟩
    have hinv : (tE K (RatFunc K))⁻¹ = zMap K (RatFunc K) X := by
      rw [zMap, coe_eval₂RingHom, eval₂_X, Ring.inverse_eq_inv']
    obtain ⟨c, hcdef⟩ : ∃ c, c = infVal K f := ⟨_, rfl⟩
    rw [← hcdef] at hfg
    have hexp : expF f = HahnSeries.C c +
        HahnSeries.single (1 : ℤ) (1 : K) * expF g := by
      conv_lhs => rw [hfg]
      rw [map_add, map_mul, map_inv₀, expF_tE, expF_algebraMap]
      congr 1
      · simp [polyInf, HahnSeries.C_apply]
      · congr 1
        refine inv_eq_of_mul_eq_one_right ?_
        rw [HahnSeries.single_mul_single]; simp
    have hc : ∀ k : ℕ, (expF f).coeff ((k + 1 : ℕ) : ℤ) = (expF g).coeff (k : ℤ) := fun k ↦ by
      rw [hexp, HahnSeries.coeff_add, HahnSeries.coeff_single_mul]
      simp [HahnSeries.C_apply, HahnSeries.coeff_single]
      intro h; omega
    have hc0 : (expF f).coeff ((0 : ℕ) : ℤ) = c := hcdef ▸ coeff_zero_expF hf
    rw [Finset.sum_range_succ', hc0]
    simp only [hc, pow_zero, map_one, mul_one]
    conv_lhs => rw [hfg, hinv, hgf]
    simp only [pow_succ, map_mul]
    rw [mul_add, Finset.mul_sum]
    simp only [mul_left_comm _ (zMap K (RatFunc K) X), mul_comm _ (zMap K (RatFunc K) X)]
    ring

end VerifiedRisch.R2
