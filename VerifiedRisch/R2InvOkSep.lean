import VerifiedRisch.R2InvOk
import VerifiedRisch.R2CheckSpec
import VerifiedRisch.R2ElDeriv

/-!
# The inverse check passes on a separable curve (milestone 2, step 8(a))

`invOk_of_sep`: if `L = F(θ)` is separable over `F = K(t)`, the check `invOk` of `F_Y(θ)` that the
curve's code runs (`thetaD`, `derivMat`, `rdeAuto`, `hermite`) passes. So the completeness
theorems need no `hinv` hypothesis on a separable curve.

The proof: the powers `1, θ, …, θᵏ` are independent over `F` (over `K[t]`, then over the fraction
field), so the minimal polynomial of `θ` is the defining polynomial `F_Y`'s antiderivative
`curvePolyF` itself; it is separable, so `F_Y(θ) = curvePolyF′(θ) ≠ 0`, a unit in the field `L`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
  {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] {θ : L} {k : ℕ}
  (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]

/-- The defining polynomial of the curve, over `F`: `Yᵏ⁺¹ + Σ_{j ≤ k} fsⱼ Yʲ`. -/
noncomputable def curvePolyF (k : ℕ) (fs : Row α) : F[X] :=
  X ^ (k + 1) + ∑ j ∈ Finset.range (k + 1), C (algebraMap K[X] F (rsem M fs j)) * X ^ j

lemma curvePolyF_monic (fs : Row α) : (curvePolyF M F k fs).Monic := by
  refine monic_X_pow_add ?_
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j hj ↦ ?_
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast Finset.mem_range.1 hj

lemma curvePolyF_natDegree (fs : Row α) : (curvePolyF M F k fs).natDegree = k + 1 := by
  unfold curvePolyF
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j hj ↦ ?_
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast Finset.mem_range.1 hj

lemma alg_tower (p : K[X]) :
    algebraMap F L (algebraMap K[X] F p) = algebraMap K[X] L p :=
  (IsScalarTower.algebraMap_apply K[X] F L p).symm

lemma aeval_curvePolyF {fs : Row α} (S : Setup M θ k fs) : aeval θ (curvePolyF M F k fs) = 0 := by
  simp only [curvePolyF, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C, alg_tower]
  rw [S.hθ]; ring

lemma aeval_derivative_curvePolyF {fs : Row α} (hfs : rsem M fs ∈ supp (k + 1)) :
    aeval θ (derivative (curvePolyF M F k fs)) = ev M θ (k + 1) (fYRow O (k + 1) fs) := by
  have hA : ∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * ((j : L) * θ ^ (j - 1)) =
      ∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M (rowY O k fs) j) * θ ^ j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, rsem_rowY]
    simp only [show k < k + 1 by omega, ↓reduceIte]
    rw [hfs (k + 1) le_rfl]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, map_zero, zero_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [rsem_rowY]
    simp only [show j < k + 1 by simp at hj; omega, ↓reduceIte]
    simp only [map_mul, map_natCast, Nat.add_sub_cancel]
    push_cast; ring
  have hFY : ev M θ (k + 1) (fYRow O (k + 1) fs) =
      ev M θ (k + 1) (rowY O k fs) + ((k + 1 : ℕ) : L) * θ ^ k := by
    simp only [ev]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [rsem_fYRow M k (O := O) fs hfs j
      (Finset.mem_range.mp hj)], ]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  rw [hFY, ev, ← hA]
  simp only [curvePolyF, derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul_X_pow,
    map_add, map_sum, map_mul, aeval_C, map_natCast, map_pow, aeval_X, alg_tower]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast; ring

/-- The minimal polynomial of `θ` over `F` is `curvePolyF`. -/
lemma minpoly_eq_curvePolyF {fs : Row α} (S : Setup M θ k fs) :
    minpoly F θ = curvePolyF M F k fs := by
  have hli : LinearIndependent F fun j : Fin (k + 1) ↦ θ ^ (j : ℕ) :=
    (LinearIndependent.iff_fractionRing K[X] F).1 S.hli
  have hint : IsIntegral F θ := ⟨_, curvePolyF_monic M F fs, by
    rw [← aeval_def]; exact aeval_curvePolyF M F S⟩
  have hdvd : minpoly F θ ∣ curvePolyF M F k fs := minpoly.dvd F θ (aeval_curvePolyF M F S)
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (curvePolyF_monic M F fs) hdvd
    ?_).symm
  rw [curvePolyF_natDegree]
  by_contra hlt
  push Not at hlt
  have h0 := minpoly.aeval F θ
  rw [aeval_eq_sum_range' hlt] at h0
  have h1 := Fintype.linearIndependent_iff.1 hli
    (fun j ↦ (minpoly F θ).coeff j) (by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (minpoly F θ).coeff j • θ ^ j)]
      exact h0)
  have hlead := (minpoly.monic hint).leadingCoeff
  rw [leadingCoeff] at hlead
  have := h1 ⟨(minpoly F θ).natDegree, hlt⟩
  rw [hlead] at this
  exact one_ne_zero this

variable [NzUnit K L]

/-- **The inverse check passes on a separable curve.** -/
theorem invOk_of_sep [Algebra.IsSeparable F L] {fs : Row α} (S : Setup M θ k fs) :
    invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true := by
  have h1 : ElOk M k (([O.one], fYRow O (k + 1) fs) : El α) :=
    ⟨by simp [M.sem_one], mkRow_supp M k _⟩
  refine invOk_of_isUnit M S _ h1 ?_
  rw [isUnit_iff_ne_zero, ← aeval_derivative_curvePolyF M F S.hfs, ← minpoly_eq_curvePolyF M F S]
  exact (Algebra.IsSeparable.isSeparable F θ).aeval_derivative_ne_zero (minpoly.aeval F θ)

end VerifiedRisch.R2
