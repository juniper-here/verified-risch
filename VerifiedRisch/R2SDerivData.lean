import VerifiedRisch.R2SEmbD
import VerifiedRisch.R2SLevD

/-!
# `DerivData` for `D₀` (milestone S5)

`derivData_of`: for `D = SB.diff g` with `g ε² = w ε − εᴱ⁺¹ a` (`a ∈ O_∞`), the data `DerivData`
used by the level derivation.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] {k E : ℕ} {P : ℕ → K[X]}

lemma mapCoeffs_X : mapCoeffs (X : K[X]) = 0 := by
  ext n
  rw [coeff_mapCoeffs, coeff_X]
  split_ifs <;> simp

lemma diff_tE (g : RatFunc K) (hsep : (sPoly K k E P).Separable) :
    (SB.diff g hsep).deriv (tE K (SB K k E P)) = algebraMap (RatFunc K) (SB K k E P) g := by
  rw [tE, diff_poly, mapCoeffs_X, map_zero, zero_add, derivative_X, map_one, mul_one]

/-- `ε′ = −g ε²`. -/
lemma diff_eps (g : RatFunc K) (hsep : (sPoly K k E P).Separable) :
    (SB.diff g hsep).deriv (zMap K (SB K k E P) X) =
      -(algebraMap (RatFunc K) (SB K k E P) g * zMap K (SB K k E P) X ^ 2) := by
  let D := (SB.diff g hsep).deriv
  have hu : IsUnit (tE K (SB K k E P)) := tE_isUnit
  have h1 : zMap K (SB K k E P) X * tE K (SB K k E P) = 1 := by
    rw [zMap, coe_eval₂RingHom, eval₂_X]; exact Ring.inverse_mul_cancel _ hu
  have h2 := congrArg D h1
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul] at h2
  have h3 : D (tE K (SB K k E P)) = _ := diff_tE g hsep
  rw [h3] at h2
  linear_combination (zMap K (SB K k E P) X) * h2 - D (zMap K (SB K k E P) X) * h1

lemma mapCoeffs_C (y : K) : mapCoeffs (C y) = C y′ := by
  ext n
  rw [coeff_mapCoeffs, coeff_C, coeff_C]
  split_ifs <;> simp

theorem derivData_of (g : RatFunc K) (hsep : (sPoly K k E P).Separable) (w : K)
    {a : SB K k E P} (ha : a ∈ oInf K (SB K k E P))
    (hgε : algebraMap (RatFunc K) (SB K k E P) g * zMap K (SB K k E P) X ^ 2 =
      algebraMap K[X] (SB K k E P) (C w) * zMap K (SB K k E P) X -
        zMap K (SB K k E P) (X ^ (E + 1)) * a)
    (hD : ∀ x ∈ oInf K (SB K k E P), (SB.diff g hsep).deriv x ∈ oInf K (SB K k E P)) :
    letI := SB.diff g hsep
    DerivData (K := K) (B := SB K k E P) E w := by
  let _ := SB.diff g hsep
  refine ⟨fun y ↦ ?_, ⟨a, ha, ?_⟩, hD⟩
  · show (SB.diff g hsep).deriv _ = _
    rw [diff_poly, mapCoeffs_C, derivative_C, map_zero, mul_zero, add_zero]
  · show (SB.diff g hsep).deriv _ = _
    rw [diff_eps, hgε]; ring

end VerifiedRisch.R2
