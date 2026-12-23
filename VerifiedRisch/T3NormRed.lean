import VerifiedRisch.T3IBR2
import VerifiedRisch.T3NormDet

/-!
# The normalized basis of a reduced fraction (N7b, step 5)

`T3NormR2` and `T3IBR2` normalize Round 2's own `(D, Bⱼ)`. After dividing `D` and all the
numerators by their gcd `g`, the functions are the same (`fnWQ`), only the representation
changes. Here the same results for any representation `(Dk, Bk)` of Round 2's basis: the
functions `fnWQ (Bk j) Dk` equal the original ones (`hfnk`).
-/

open Polynomial Curves Differential IntermediateField CPoly Sup

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

variable {α K : Type*} [Field K] [CharZero K] [DecidableEq K] [Differential K] {O : COps α}
  {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  (fs : Row α) (S : Setup M θ k fs)
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]
variable (o : Ord α) (es : List ℤ) (hO : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
  (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
  (hli : LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i))
variable (Dk : K[X]) (Bk : Fin (S.curve fs).F.natDegree → K[X][X])
  (hfnk : ∀ j, (S.curve fs).fnWQ (Bk j) Dk =
    (S.curve fs).fnWQ (S.rB fs o j) (toPoly M o.1))

include hO hnorm hli hfnk in
/-- **The normalized Round 2 basis meets RTB's local conditions everywhere**, with `B₀ = D`,
`D` monic, `δ₀ = 0` and `δⱼ ≥ 1` otherwise. `i₀` is the index with exponent `0`. -/
theorem Setup.normB_conds_red (hDk : Dk ≠ 0) (τ : (S.curve fs).InfSys)
    (i₀ : Fin (S.curve fs).F.natDegree) (hi₀ : es.getD i₀ 0 = 0) :
    (∀ σ : (S.curve fs).LocSys,
      CurveData.RegAt σ (CurveData.normB Bk Dk i₀)
        (CurveData.normD Dk) ∧
      CurveData.IndepAt σ (CurveData.normB Bk Dk i₀)
        (CurveData.normD Dk)) ∧
    (∀ τ' : (S.curve fs).InfSys,
      CurveData.PoleBd τ' (CurveData.normB Bk Dk i₀)
        (CurveData.normD Dk) (CurveData.normδ i₀ (S.rδ fs es)) ∧
      CurveData.IndepInf τ' (CurveData.normB Bk Dk i₀)
        (CurveData.normD Dk) (CurveData.normδ i₀ (S.rδ fs es))) ∧
    (CurveData.normD Dk).Monic ∧
    CurveData.normB Bk Dk i₀ (S.curve fs).idx0 =
      Polynomial.C (CurveData.normD Dk) ∧
    CurveData.normδ i₀ (S.rδ fs es) (S.curve fs).idx0 = 0 ∧
    ∀ j, j ≠ (S.curve fs).idx0 → 1 ≤ CurveData.normδ i₀ (S.rδ fs es) j := by
  have hn : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  obtain ⟨a, ha, hai⟩ := S.fnWQ_rowB_const fs F o es hO hnorm τ (finCongr hn i₀) hi₀
    (hli.ne_zero _)
  have hfn0 := CurveData.fnWQ_normB Bk Dk i₀ hDk a ha ((hfnk i₀).trans hai)
  have hfn : ∀ j, (S.curve fs).fnWQ (CurveData.normB Bk Dk i₀ j) (CurveData.normD Dk) =
      (S.curve fs).polyF (Polynomial.C (CurveData.normc a j)) *
        (S.curve fs).fnWQ (S.rB fs o (Equiv.swap (S.curve fs).idx0 i₀ j)) (toPoly M o.1) :=
    fun j ↦ by rw [hfn0 j, hfnk]
  have hpos : ∀ j, j ≠ i₀ → 1 ≤ S.rδ fs es j := fun j hj ↦ by
    have he := S.es_nonpos fs F o es hO hnorm hli (finCongr hn j)
    have hne : es.getD j 0 ≠ 0 := fun h0 ↦ hj ((finCongr hn).injective
      (S.es_zero_unique fs F o es hO hnorm hli τ _ _ h0 hi₀))
    simp only [Setup.rδ]
    simp only [finCongr_apply, Fin.val_cast] at he
    omega
  refine ⟨fun σ ↦ ?_, fun τ' ↦ ?_, CurveData.normD_monic _ hDk, CurveData.normB_idx0 _ _ _, ?_,
    CurveData.one_le_normδ i₀ _ hpos⟩
  · have h := S.regAt_indepAt fs o hO hli σ
    exact ⟨CurveData.regAt_reindex _ _ hfn σ h.1,
      CurveData.indepAt_reindex _ _ hfn (CurveData.normc_ne_zero ha) σ h.2⟩
  · exact ⟨CurveData.poleBd_reindex _ _ hfn τ' (fun _ ↦ rfl)
      (S.poleBd_rowB fs F o es hO hnorm hli τ'),
      CurveData.indepInf_reindex _ _ hfn (CurveData.normc_ne_zero ha) τ' (fun _ ↦ rfl)
        (S.indepInf_rowB fs F o es hO hnorm hli τ')⟩
  · rw [CurveData.normδ_idx0]
    simp only [Setup.rδ, hi₀, neg_zero, Int.toNat_zero]


include hO hnorm hli hfnk in
/-- **The normalized Round 2 basis has a nonzero coefficient determinant.** -/
theorem Setup.normB_det_red (hDk : Dk ≠ 0)
    (hdegk : ∀ j, (Bk j).natDegree < (S.curve fs).F.natDegree) (τ : (S.curve fs).InfSys)
    (i₀ : Fin (S.curve fs).F.natDegree) (hi₀ : es.getD i₀ 0 = 0) :
    (CurveData.coeffMat (CurveData.normB Bk Dk i₀)).det ≠ 0 := by
  have hn : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  obtain ⟨a, ha, hai⟩ := S.fnWQ_rowB_const fs F o es hO hnorm τ (finCongr hn i₀) hi₀
    (hli.ne_zero _)
  have hfn0 := CurveData.fnWQ_normB Bk Dk i₀ hDk a ha ((hfnk i₀).trans hai)
  have hfn : ∀ j, (S.curve fs).fnWQ (CurveData.normB Bk Dk i₀ j) (CurveData.normD Dk) =
      (S.curve fs).polyF (Polynomial.C (CurveData.normc a j)) *
        (S.curve fs).fnWQ (S.rB fs o (Equiv.swap (S.curve fs).idx0 i₀ j)) (toPoly M o.1) :=
    fun j ↦ by rw [hfn0 j, hfnk]
  set e := Equiv.swap (S.curve fs).idx0 i₀
  set D' := CurveData.normD Dk
  have hD' : D' ≠ 0 := CurveData.normD_ne_zero _ hDk
  have hxD : aeval (S.curve fs).x D' ≠ 0 := CurveData.aeval_x_ne_zero₀ (S := S.curve fs) hD'
  have hx : ∀ p : K[X], aeval (S.curve fs).x p = algebraMap K[X] L p := fun p ↦ by
    rw [Setup.curve_x, aeval_t]
  refine CurveData.coeffMat_det_ne_zero _ (CurveData.natDegree_normB _ _ hdegk) fun c hc ↦ ?_
  have hev : ∀ j, (S.curve fs).evXY (CurveData.normB Bk Dk i₀ j) =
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


include hO hnorm hli hfnk in
/-- **Round 2's certificate passes RTB's integral-basis checks.** -/
theorem Setup.ibCert_check_red (hDk : Dk ≠ 0)
    (hdegk : ∀ j, (Bk j).natDegree < (S.curve fs).F.natDegree) (τ : (S.curve fs).InfSys)
    (i₀ : Fin (S.curve fs).F.natDegree) (hi₀ : es.getD i₀ 0 = 0)
    (Fc : BPoly K) (hSF : (S.curve fs).F = toB Fc) (kI : ℕ)
    (hsh : shapeCheck Fc (S.curve fs).F.natDegree kI = true)
    (pts : List (K × BranchCert K))
    (hpts : ∀ p ∈ pts, certCheck Fc (S.curve fs).F.natDegree p.1 p.2 = true)
    (hprec : ∀ p ∈ pts,
      muD (CurveData.dcOf (CurveData.normD Dk)) p.1 p.2.N + p.2.N ≤ p.2.prec)
    (infc : BranchCert K)
    (hinf : certCheck (invB Fc kI (kI * (S.curve fs).F.natDegree)) (S.curve fs).F.natDegree 0
      infc = true)
    (hprecI : ∀ j, infc.N * synDelta kI (CurveData.dcOf (CurveData.normD Dk))
      (ofB (CurveData.normB Bk Dk i₀ j)) + infc.N ≤ infc.prec)
    (G : CPoly K) (hcov : coverCheck G (pts.map Prod.fst) = true) :
    let I := ibCertOf (S.curve fs).F.natDegree kI
      (CurveData.bcOf (CurveData.normB Bk Dk i₀))
      (CurveData.dcOf (CurveData.normD Dk))
      (List.ofFn (CurveData.normδ i₀ (S.rδ fs es))) pts infc
    ibCheck Fc (S.curve fs).F.natDegree kI I G = true ∧
      normCheck (S.curve fs).F.natDegree I = true ∧ I.Dc.getLast? = some 1 ∧
      (CurveData.coeffMat (CurveData.normB Bk Dk i₀)).det ≠ 0 := by
  have hn : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  obtain ⟨hloc, hinfC, hmon, hone, hδ0, hpos⟩ :=
    S.normB_conds_red fs F o es hO hnorm hli Dk Bk hfnk hDk τ i₀ hi₀
  obtain ⟨h1, h2, h3⟩ := CurveData.ibCertOf_check Fc hSF kI hsh _ _ _
    (CurveData.natDegree_normB _ _ hdegk) hmon hone hδ0
    hpos hloc hinfC pts hpts hprec infc hinf hprecI G hcov
  exact ⟨h1, h2, h3, S.normB_det_red fs F o es hO hnorm hli Dk Bk hfnk hDk hdegk τ i₀ hi₀⟩

end VerifiedRisch.R2
