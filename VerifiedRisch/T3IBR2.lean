import VerifiedRisch.T3NormDet
import VerifiedRisch.T3IBCert

/-!
# Round 2's integral-basis certificate passes RTB's checks (milestone 2, T3a)

`Setup.ibCert_check`: for the curve of a Round 2 setup, given branch certificates at the special
points and above infinity at precisions above RTB's bounds, the certificate `ibCertOf` built from
the normalized Round 2 basis (`normB`, `normD`, `normδ`) passes `ibCheck` (given its cover check)
and `normCheck`, its denominator is monic, and its coefficient determinant is nonzero (so RTB's
cover polynomial `disc · D · det` is nonzero when the discriminant is).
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

include hO hnorm hli in
/-- **Round 2's certificate passes RTB's integral-basis checks.** -/
theorem Setup.ibCert_check (hD : toPoly M o.1 ≠ 0) (τ : (S.curve fs).InfSys)
    (i₀ : Fin (S.curve fs).F.natDegree) (hi₀ : es.getD i₀ 0 = 0)
    (Fc : BPoly K) (hSF : (S.curve fs).F = toB Fc) (kI : ℕ)
    (hsh : shapeCheck Fc (S.curve fs).F.natDegree kI = true)
    (pts : List (K × BranchCert K))
    (hpts : ∀ p ∈ pts, certCheck Fc (S.curve fs).F.natDegree p.1 p.2 = true)
    (hprec : ∀ p ∈ pts,
      muD (CurveData.dcOf (CurveData.normD (toPoly M o.1))) p.1 p.2.N + p.2.N ≤ p.2.prec)
    (infc : BranchCert K)
    (hinf : certCheck (invB Fc kI (kI * (S.curve fs).F.natDegree)) (S.curve fs).F.natDegree 0
      infc = true)
    (hprecI : ∀ j, infc.N * synDelta kI (CurveData.dcOf (CurveData.normD (toPoly M o.1)))
      (ofB (CurveData.normB (S.rB fs o) (toPoly M o.1) i₀ j)) + infc.N ≤ infc.prec)
    (G : CPoly K) (hcov : coverCheck G (pts.map Prod.fst) = true) :
    let I := ibCertOf (S.curve fs).F.natDegree kI
      (CurveData.bcOf (CurveData.normB (S.rB fs o) (toPoly M o.1) i₀))
      (CurveData.dcOf (CurveData.normD (toPoly M o.1)))
      (List.ofFn (CurveData.normδ i₀ (S.rδ fs es))) pts infc
    ibCheck Fc (S.curve fs).F.natDegree kI I G = true ∧
      normCheck (S.curve fs).F.natDegree I = true ∧ I.Dc.getLast? = some 1 ∧
      (CurveData.coeffMat (CurveData.normB (S.rB fs o) (toPoly M o.1) i₀)).det ≠ 0 := by
  have hn : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  obtain ⟨hloc, hinfC, hmon, hone, hδ0, hpos⟩ :=
    S.normB_conds fs F o es hO hnorm hli hD τ i₀ hi₀
  obtain ⟨h1, h2, h3⟩ := CurveData.ibCertOf_check Fc hSF kI hsh _ _ _
    (CurveData.natDegree_normB _ _ fun j ↦ by rw [hn]; exact natDegree_rowB _) hmon hone hδ0
    hpos hloc hinfC pts hpts hprec infc hinf hprecI G hcov
  exact ⟨h1, h2, h3, S.normB_det fs F o es hO hnorm hli hD τ i₀ hi₀⟩

end VerifiedRisch.R2
