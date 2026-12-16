import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# A unimodular change of basis (milestone 2, step 4e)

If `w' = U w` with `det U` a unit, then `w'` spans what `w` spans, and `w'` is independent when
`w` is.
-/

namespace VerifiedRisch.R2

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] {n : ℕ}

lemma span_eq_of_unimod {w w' : Fin n → V} (U : Matrix (Fin n) (Fin n) A) (hU : IsUnit U.det)
    (h : ∀ i, w' i = ∑ k, U i k • w k) :
    Submodule.span A (Set.range w') = Submodule.span A (Set.range w) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    rw [h]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rintro _ ⟨k, rfl⟩
    have hk : w k = ∑ i, U⁻¹ k i • w' i := by
      simp_rw [h, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul U hU, Matrix.one_apply,
        ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hk]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma li_of_unimod {w w' : Fin n → V} (U : Matrix (Fin n) (Fin n) A) (hU : IsUnit U.det)
    (h : ∀ i, w' i = ∑ k, U i k • w k) (hli : LinearIndependent A w) : LinearIndependent A w' := by
  refine Fintype.linearIndependent_iff.2 fun a ha ↦ ?_
  have h0 : Matrix.vecMul a U = 0 := by
    funext m
    have hsum : ∑ m, (∑ i, a i * U i m) • w m = 0 := by
      rw [← ha]
      simp_rw [h, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    simpa [Matrix.vecMul, dotProduct] using Fintype.linearIndependent_iff.1 hli _ hsum m
  have : a = Matrix.vecMul (Matrix.vecMul a U) U⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv U hU, Matrix.vecMul_one]
  rw [this, h0, Matrix.zero_vecMul]
  intro i; rfl

end VerifiedRisch.R2
