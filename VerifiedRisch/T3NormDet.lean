import VerifiedRisch.T3NormR2

/-!
# The normalized Round 2 basis has a nonzero coefficient determinant (milestone 2, T3a)

RTB's cover polynomial is `disc · D · det [Bⱼ,ᵢ]`, which must be nonzero. A zero determinant
gives polynomials `cⱼ`, not all zero, with `∑ cⱼ Bⱼ = 0` (`coeffMat_det_ne_zero`), hence a
relation `∑ cⱼ(x) Bⱼ(x, y) = 0`; for the normalized basis that is a relation among Round 2's
`wᵢ` over `K[t]`, which are independent (`Setup.normB_det`).
-/

open Polynomial Curves Differential IntermediateField

namespace Curves.CurveData

variable {C L : Type*} [Field C] [Field L] [Algebra C L] {S : CurveData C L}

lemma evXY_finsetSum {ι : Type*} (s : Finset ι) (Q : ι → C[X][X]) :
    S.evXY (∑ i ∈ s, Q i) = ∑ i ∈ s, S.evXY (Q i) := by
  simp [evXY, Polynomial.map_sum, eval_finsetSum]

/-- **Independent numerators have a nonzero coefficient determinant.** -/
theorem coeffMat_det_ne_zero (B : Fin S.F.natDegree → C[X][X])
    (hdeg : ∀ j, (B j).natDegree < S.F.natDegree)
    (hind : ∀ c : Fin S.F.natDegree → C[X], ∑ j, aeval S.x (c j) * S.evXY (B j) = 0 → c = 0) :
    (coeffMat B).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hv
  apply hind
  have hP : ∑ j, Polynomial.C (v j) * B j = 0 := by
    ext i : 1
    rw [finsetSum_coeff, coeff_zero]
    simp only [coeff_C_mul]
    by_cases hi : i < S.F.natDegree
    · have := congrFun hmul ⟨i, hi⟩
      simpa [Matrix.mulVec, dotProduct, coeffMat, mul_comm] using this
    · exact Finset.sum_eq_zero fun j _ ↦ by
        rw [coeff_eq_zero_of_natDegree_lt (by have := hdeg j; omega), mul_zero]
  have := congrArg S.evXY hP
  rw [evXY_finsetSum] at this
  simpa [S.evXY_mul, evXY_CC', evXY] using this

lemma natDegree_normB {B : Fin S.F.natDegree → C[X][X]} (D : C[X]) (i₀ : Fin S.F.natDegree)
    (hdeg : ∀ j, (B j).natDegree < S.F.natDegree) (j : Fin S.F.natDegree) :
    (normB B D i₀ j).natDegree < S.F.natDegree := by
  unfold normB
  split_ifs
  · rw [natDegree_C]; exact Nat.pos_of_ne_zero S.natDegree_F_ne_zero
  · exact (natDegree_mul_C_le _ _).trans_lt (hdeg _)

end Curves.CurveData

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  (fs : Row α) (S : Setup M θ k fs)

lemma natDegree_rowB (r : Row α) : (rowB M k r).natDegree < k + 1 := by
  rw [rowB]
  refine (natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_).trans_lt (Nat.lt_succ_self k)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]
variable (o : Ord α) (es : List ℤ) (hO : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
  (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
  (hli : LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i))

include hO hnorm hli in
/-- **The normalized Round 2 basis has a nonzero coefficient determinant.** -/
theorem Setup.normB_det (hD : toPoly M o.1 ≠ 0) (τ : (S.curve fs).InfSys)
    (i₀ : Fin (S.curve fs).F.natDegree) (hi₀ : es.getD i₀ 0 = 0) :
    (CurveData.coeffMat (CurveData.normB (S.rB fs o) (toPoly M o.1) i₀)).det ≠ 0 := by
  have hn : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  obtain ⟨a, ha, hai⟩ := S.fnWQ_rowB_const fs F o es hO hnorm τ (finCongr hn i₀) hi₀
    (hli.ne_zero _)
  have hfn := CurveData.fnWQ_normB (S.rB fs o) (toPoly M o.1) i₀ hD a ha hai
  set e := Equiv.swap (S.curve fs).idx0 i₀
  set D' := CurveData.normD (toPoly M o.1)
  have hD' : D' ≠ 0 := CurveData.normD_ne_zero _ hD
  have hxD : aeval (S.curve fs).x D' ≠ 0 := CurveData.aeval_x_ne_zero₀ (S := S.curve fs) hD'
  have hx : ∀ p : K[X], aeval (S.curve fs).x p = algebraMap K[X] L p := fun p ↦ by
    rw [Setup.curve_x, aeval_t]
  refine CurveData.coeffMat_det_ne_zero _ (CurveData.natDegree_normB _ _ fun j ↦ by
    rw [hn]; exact natDegree_rowB _) fun c hc ↦ ?_
  have hev : ∀ j, (S.curve fs).evXY (CurveData.normB (S.rB fs o) (toPoly M o.1) i₀ j) =
      algebraMap K[X] L (Polynomial.C (CurveData.normc a j)) * wv M θ k o (e j) *
        aeval (S.curve fs).x D' := fun j ↦ by
    have h1 := congrArg Subtype.val (hfn j)
    rw [CurveData.coe_fnWQ, IntermediateField.coe_mul, CurveData.coe_polyF, aeval_C,
      show ((S.curve fs).fnWQ (S.rB fs o (e j)) (toPoly M o.1) : L) = wv M θ k o (e j) from
        S.coe_fnWQ_rowB fs o _, IsScalarTower.algebraMap_apply K K[X] L] at h1
    have h2 := congrArg (· * aeval (S.curve fs).x D') h1
    simp only [mul_assoc, inv_mul_cancel₀ hxD, mul_one] at h2
    rw [h2, Polynomial.algebraMap_eq, mul_assoc]
  simp only [hev, hx] at hc
  have hc' : ∑ j, algebraMap K[X] L (c j * Polynomial.C (CurveData.normc a j)) *
      wv M θ k o (e j) = 0 := by
    have hx0 : algebraMap K[X] L D' ≠ 0 := by rw [← hx]; exact hxD
    refine (mul_eq_zero.1 ?_).resolve_right hx0
    rw [Finset.sum_mul, ← hc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]; ring
  rw [← Equiv.sum_comp e.symm] at hc'
  simp only [Equiv.apply_symm_apply] at hc'
  have hc'' := Fintype.linearIndependent_iff.1 hli
    (fun i ↦ c (e.symm (finCongr hn.symm i)) *
      Polynomial.C (CurveData.normc a (e.symm (finCongr hn.symm i)))) (by
      rw [← hc']
      refine (Fintype.sum_equiv (finCongr hn) _ _ fun j ↦ ?_).symm
      simp only [Algebra.smul_def, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast])
  funext j
  have := hc'' (finCongr hn (e j))
  rw [show (finCongr hn.symm) ((finCongr hn) (e j)) = e j from Fin.ext rfl,
    Equiv.symm_apply_apply, mul_eq_zero, Polynomial.C_eq_zero] at this
  exact this.resolve_right (CurveData.normc_ne_zero ha j)

end VerifiedRisch.R2
