import VerifiedRisch.R2NormSemL

/-!
# A basis normal at infinity: `P` and `R` are nonsingular (milestone 2, step 4e)

`pMat_det_ne`: from the independence of the basis at infinity over `K(t)`.
`rMat_det_ne`: from the independence of the finite basis over `K[t]`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable {fs : Row α} (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))

omit [Algebra.IsSeparable F L] in
/-- **`P` is nonsingular** when the basis at infinity is independent over `K(t)`. -/
lemma pMat_det_ne_of {oI : Ord α} (hd : toPoly M oI.1 ≠ 0)
    (hli : ∀ g : Fin (k + 1) → F,
      ∑ j, algebraMap F L (g j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j = 0 →
        ∀ j, g j = 0) : (pMat M fs k oI.2).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hx' : ∀ l, ∑ j, x j * pMat M fs k oI.2 j l = 0 := fun l ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun hx l
  have hterm : ∀ j, algebraMap F L (algebraMap K[X] F (x j) *
      (zMap K F (toPoly M oI.1) * tE K F ^ bigE fs k oI.2)) *
        vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j =
      algebraMap K[X] L (x j) * (zMap K L (toPoly M oI.1) * tE K L ^ bigE fs k oI.2 *
        vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j) := by
    intro j
    rw [map_mul, ← IsScalarTower.algebraMap_apply, map_mul, zMap_tower, map_pow, tE_tower]
    ring
  have key : ∑ j, algebraMap F L (algebraMap K[X] F (x j) *
      (zMap K F (toPoly M oI.1) * tE K F ^ bigE fs k oI.2)) *
        vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j = 0 := by
    simp_rw [hterm, v_eq oI hd, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, hx', map_zero, zero_mul, Finset.sum_const_zero]
  apply hx0
  funext j
  rcases mul_eq_zero.1 (hli _ key j) with h | h
  · exact (map_eq_zero_iff _ (IsFractionRing.injective K[X] F)).1 h
  · exact absurd h (mul_ne_zero (zMap_ne_zero hd) (pow_ne_zero _ tE_ne_zero))

include S hsp in
/-- **`P` is nonsingular.** -/
lemma pMat_det_ne {oI : Ord α} {Ob : Subalgebra K[X] (AtInf L)}
    (I : Inv M (etaInf K θ (mC (k + 1) fs)) k oI Ob) : (pMat M fs k oI.2).det ≠ 0 :=
  pMat_det_ne_of F I.good.d0 fun g h j ↦ vInf_li F S hsp I g h j

/-- **`R = N_W adj(P)` is nonsingular.** -/
lemma rMat_det_ne (oI oW : Ord α) (hd : toPoly M oI.1 ≠ 0) (hW : toPoly M oW.1 ≠ 0)
    (hP : (pMat M fs k oI.2).det ≠ 0)
    (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k oW i) :
    (matOf M (k + 1) oW.2 * (pMat M fs k oI.2).adjugate).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  set R := matOf M (k + 1) oW.2 * (pMat M fs k oI.2).adjugate
  have hx' : ∀ j, ∑ i, x i * R i j = 0 := fun j ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun hx j
  have key : ∑ i, (x i * (toPoly M oW.1 * (pMat M fs k oI.2).det)) • wv M θ k oW i = 0 := by
    have hterm : ∀ i, (x i * (toPoly M oW.1 * (pMat M fs k oI.2).det)) • wv M θ k oW i =
        algebraMap K[X] L (x i) * (cL M (fs := fs) (k := k) oI * ∑ j, algebraMap K[X] L (R i j) *
          vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j) := by
      intro i
      rw [← w_eq oI oW hd hW, Algebra.smul_def, map_mul, mul_assoc]
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, algebraMap K[X] L (x i) * (cL M (fs := fs) (k := k) oI *
        (algebraMap K[X] L (R i j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j)) =
        cL M (fs := fs) (k := k) oI * algebraMap K[X] L (∑ i, x i * R i j) *
          vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j := by
      intro j
      rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]; ring
    simp_rw [this, hx', map_zero, mul_zero, zero_mul, Finset.sum_const_zero]
  apply hx0
  funext i
  have := Fintype.linearIndependent_iff.1 hli _ key i
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h (mul_ne_zero hW hP)

end VerifiedRisch.R2
