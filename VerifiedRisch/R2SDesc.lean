import VerifiedRisch.R2SIota
import VerifiedRisch.R2SDvd
import VerifiedRisch.R2InfLoop

/-!
# Descent of integrality at infinity along `t ↦ sᴱ` (milestone S5)

`intInf_descent`: for an injective `ι : L → B` with `ι (p(t)) = p(sᴱ)`, if `ι y` is integral at
infinity so is `y`. (`1/s` is integral over `K[1/t]`, and `σ ∣ τ(sᴱ)` for some `τ(0) ≠ 0`.)
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Range

variable {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B] (g : A →+* B)

lemma isIntegralElem_of_range {x : B} (h : IsIntegral g.range x) : g.IsIntegralElem x := by
  obtain ⟨p, hm, hp⟩ := h
  have hl : p ∈ Polynomial.lifts g.rangeRestrict :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n ↦ by
      obtain ⟨a, ha⟩ := g.rangeRestrict_surjective (p.coeff n)
      exact ⟨a, ha⟩
  obtain ⟨q, hq, -, hmq⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
  refine ⟨q, hmq, ?_⟩
  rw [← hq] at hp
  rw [Polynomial.eval₂_map] at hp
  exact hp

lemma isIntegral_range_of_elem {x : B} (h : g.IsIntegralElem x) : IsIntegral g.range x := by
  obtain ⟨q, hm, hq⟩ := h
  refine ⟨q.map g.rangeRestrict, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hq

end Range

variable {K : Type*} [Field K] {L B : Type*} [CommRing L] [CommRing B] [Algebra K[X] L]
  [Algebra K[X] B] {E : ℕ} {ι : L →+* B}

/-- `zMap B g` is integral over `ι (K[1/t])`. -/
lemma zMap_isIntegral_ram [Nontrivial B] (hE : 0 < E)
    (hι : ∀ p : K[X], ι (algebraMap K[X] L p) = algebraMap K[X] B (p.comp (X ^ E)))
    (hu : IsUnit (tE K L)) (g : K[X]) :
    IsIntegral (ι.comp (zMap K L)).range (zMap K B g) := by
  set R0 := (ι.comp (zMap K L)).range with hR0
  have hmem : ∀ a : K[X], ι (zMap K L a) ∈ R0 := fun a ↦ ⟨a, rfl⟩
  have hε : (zMap K B X) ^ E = ι (zMap K L X) := by
    have := zMap_ram E ι hι hu X
    rw [X_comp] at this
    rw [this, map_pow]
  have hεi : IsIntegral R0 (zMap K B X) :=
    ⟨X ^ E - C ⟨ι (zMap K L X), hmem X⟩, monic_X_pow_sub_C _ hE.ne', by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, hε]
      exact sub_eq_zero.2 rfl⟩
  have hC : ∀ c : K, IsIntegral R0 (zMap K B (C c)) := fun c ↦ by
    have h1 : zMap K B (C c) = ι (zMap K L (C c)) := by
      rw [zMap_C, zMap_C, hι, C_comp]
    rw [h1]
    exact isIntegral_algebraMap (R := R0) (A := B) (x := ⟨ι (zMap K L (C c)), hmem _⟩)
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact (hC c).mul (hεi.pow n)

/-- Integral over `K[1/s]` is integral over `ι (K[1/t])`. -/
lemma isIntegral_range_of_zMap [Nontrivial B] (hE : 0 < E)
    (hι : ∀ p : K[X], ι (algebraMap K[X] L p) = algebraMap K[X] B (p.comp (X ^ E)))
    (hu : IsUnit (tE K L)) {w : B} (hw : (zMap K B).IsIntegralElem w) :
    IsIntegral (ι.comp (zMap K L)).range w := by
  set R0 := (ι.comp (zMap K L)).range
  obtain ⟨p, hm, hp⟩ := hw
  let W := integralClosure R0 B
  let r : K[X] →+* W := (zMap K B).codRestrict W fun g ↦ zMap_isIntegral_ram hE hι hu g
  have hW : IsIntegral W w := ⟨p.map r, hm.map _, by
    rw [eval₂_map]; exact hp⟩
  exact isIntegral_trans (R := R0) (A := W) w hW

/-- **Descent of integrality at infinity.** -/
theorem intInf_descent [Nontrivial B] (hE : 0 < E) (hinj : Function.Injective ι)
    (hι : ∀ p : K[X], ι (algebraMap K[X] L p) = algebraMap K[X] B (p.comp (X ^ E)))
    (hu : IsUnit (tE K L)) {y : L} (h : IntInf K B (ι y)) : IntInf K L y := by
  obtain ⟨σ, hσ, hy⟩ := h
  obtain ⟨τ, hτ, h, hh⟩ := exists_dvd_comp_X_pow σ hσ E
  refine ⟨τ, hτ, ?_⟩
  have hu' : ι (zMap K L τ * y) = zMap K B h * (zMap K B σ * ι y) := by
    rw [map_mul, zMap_ram E ι hι hu, hh, map_mul]
    ring
  have hint : IsIntegral (ι.comp (zMap K L)).range (zMap K B h * (zMap K B σ * ι y)) :=
    (zMap_isIntegral_ram hE hι hu h).mul (isIntegral_range_of_zMap hE hι hu hy)
  rw [← hu'] at hint
  obtain ⟨q, hm, hq⟩ := isIntegralElem_of_range _ hint
  refine ⟨q, hm, hinj ?_⟩
  rw [map_zero, ← hq, Polynomial.hom_eval₂]

end VerifiedRisch.R2
