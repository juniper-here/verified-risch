import VerifiedRisch.R2AutoComplete
import VerifiedRisch.R2BoundInfPrim
import VerifiedRisch.R2PrimK

/-!
# `rdeAuto` is complete at exponential and primitive levels

`rdeAuto_complete_exp` proves the bound at infinity (`rdeAuto_intInf_exp`).
`rdeAuto_complete_prim` assumes it, as the open gap `PrimInf`, through `rdeAuto_intInf_prim`: the
`N` of `rdeBounds` satisfies `PrimInfBound`'s conditions by `primK_eq`.
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Poly

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

/-- `coefM1` is the coefficient of `t⁻¹` of `fa / fq` at infinity (`fq` monic). -/
lemma sem_coefM1_inf (fa fq : GPoly α) (hq : (tp fq).Monic) :
    M.sem (coefM1 O fa fq) = coefM1Inf K (tp fa) (tp fq) := by
  have hr : tp (GPoly.trim O (GPoly.divMod O fa fq).2) = tp fa %ₘ tp fq := by
    rw [toPoly_trim, toPoly_rem M fq fa hq]
  have hdq := degZ_of_ne M fq hq.ne_zero
  unfold coefM1 coefM1Inf
  dsimp only
  rcases eq_or_ne (tp fa %ₘ tp fq) 0 with h0 | h0
  · rw [degZ_of_eq M (GPoly.trim O (GPoly.divMod O fa fq).2) (hr.trans h0), h0,
      Polynomial.coeff_zero, hdq]
    split_ifs with hc
    · omega
    · exact M.sem_zero
  · have hlt : (tp fa %ₘ tp fq).natDegree < (tp fq).natDegree := by
      refine natDegree_lt_natDegree h0 (degree_modByMonic_lt _ hq)
    rw [degZ_of_ne M (GPoly.trim O (GPoly.divMod O fa fq).2) (by rwa [hr]), hr, hdq]
    split_ifs with hc
    · rw [sem_lcP, hr, Polynomial.leadingCoeff]; congr 1; omega
    · rw [M.sem_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

end Poly

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α}
  (R : RischField K P) {L : Type*} [Field L] [Algebra K[X] L] [Differential L]
  [FaithfulSMul K[X] L] {θ : L} {k : ℕ}

local notation "alg" => algebraMap K[X] L
local notation "tp" => GPoly.toPoly R.M

/-- **`rdeAuto`'s bound at infinity at a primitive level**, assuming the open gap `PrimInf`. -/
theorem rdeAuto_intInf_prim (hgap : OpenGap "PrimInf" (PrimInfBound K L))
    (halg : Algebra.IsAlgebraic K[X] L) (η : α) (o : Ord α)
    (e : List ℤ) (fr : GPoly α × GPoly α) (gs : List (El α))
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (C (R.M.sem η)) p))
    (hW : NoNewConst (C (R.M.sem η)))
    (hw : ∀ i < k + 1, IntInf K L (tE K L ^ e.getD i 0 * wv R.M θ k o i))
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem R.M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hdet : (matOf R.M (k + 1) o.2).det ≠ 0) (hgs : ∀ g ∈ gs, ElOk R.M k g) (c : ℕ → K)
    {Z : L} (hZ : Z′ + alg (tp (fracF P.O false fr).1) / alg (tp (fracF P.O false fr).2.1) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], []))) :
    IntInf K L (zMap K L X ^ (rdeBounds (k + 1) P false η o e fr gs).1.toNat * Z) := by
  have hq : (tp (fracF P.O false fr).2.1).Monic := (normFrac_spec R.M fr).2.1
  have hη := (noNewConst_prim_iff _).1 hW
  set wg := (gs.map (toW P.O (k + 1) o)).foldl (fun m q ↦ max m (wdegEl P.O (k + 1) e q)) 0
  have hwg0 : 0 ≤ wg := (le_foldl_max _ _ 0).1
  set a := coefM1 P.O (fracF P.O false fr).1 (fracF P.O false fr).2.1 with ha
  set cc : ℤ := if P.O.isZero a then 0 else match primK P η a with
    | some r => ⌈-r⌉
    | none => 0 with hcc
  have hN : (rdeBounds (k + 1) P false η o e fr gs).1 = max (wg + 1) cc := rfl
  refine intInf_prim hgap halg (R.M.sem η) hD hη hq wg.toNat _ (by rw [hN]; omega)
    (fun r v hrv ↦ ?_) hZ (intInf_rhs R.M o e hw hl hs hd hdet gs hgs c wg.toNat
      (Int.self_le_toNat _))
  rw [← sem_coefM1_inf R.M _ _ hq, ← ha] at hrv
  have hNc : (cc : ℚ) ≤ (((max (wg + 1) cc).toNat : ℕ) : ℚ) := by
    have : cc ≤ ((max (wg + 1) cc).toNat : ℤ) := (le_max_right _ _).trans (Int.self_le_toNat _)
    exact_mod_cast this
  have hN0 : (0 : ℚ) ≤ (((max (wg + 1) cc).toNat : ℕ) : ℚ) := Nat.cast_nonneg _
  rw [hN]
  by_cases hz : P.O.isZero a = true
  · have h0 : R.M.sem a = 0 := (R.M.isZero_iff _).1 hz
    by_cases hr : r = 0
    · rw [hr, neg_zero]; exact hN0
    · exfalso
      apply hη (v / r)
      have hr' : (r : K) ≠ 0 := by exact_mod_cast hr
      rw [Derivation.leibniz_div, deriv_ratCast, smul_zero, sub_zero, smul_eq_mul, smul_eq_mul]
      rw [h0] at hrv
      rw [show v′ = r * R.M.sem η by linear_combination hrv]
      field_simp
  · have hp := primK_eq R η a hη r v hrv
    have hc : cc = ⌈-r⌉ := by simp [hcc, hz, hp]
    rw [hc] at hNc ⊢
    exact (Int.le_ceil _).trans hNc

variable [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [CharZero L]
  [DifferentialAlgebra K L]
  [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]
  (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]

/-- **`rdeAuto` is complete at an exponential level.** -/
theorem rdeAuto_complete_exp (fs : Row α)
    (prdeR : α → List (List α) → List (List α) × List (List α)) (η : α)
    (o : Ord α) (e : List ℤ)
    (fr : GPoly α × GPoly α) (gs : List (El α)) (hfs : rsem R.M fs ∈ supp (k + 1))
    (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), alg (rsem R.M fs j) * θ ^ j)
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (tp (ktW P.O true η)) p))
    (hW : NoNewConst (tp (ktW P.O true η))) (hηok : R.ldrOk (R.M.sem η))
    (hinv : invOk P.O (k + 1) fs ([P.O.one], fYRow P.O (k + 1) fs) = true)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem R.M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv R.M θ k o i)
    (hint : ∀ x, x ∈ ordOf R.M θ k o ↔ IsIntegral K[X] x)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv R.M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-e.getD i 0) ∈ infRing K F)
    (hgs : ∀ g ∈ gs, ElOk R.M k g) (hfr : tp fr.2 ≠ 0)
    (hM : ∀ i < k + 1, ∀ j < k + 1,
      DegLe (tp (mat (derivMat P.O (k + 1) fs (ktW P.O true η) o).2 i j))
        ((tp (derivMat P.O (k + 1) fs (ktW P.O true η) o).1).natDegree + e.getD j 0 - e.getD i 0))
    (hO : OSpec R.M (k + 1) prdeR (dTop (R.M.sem (ktW1 P.O true η))
      (tp (derivMat P.O (k + 1) fs (ktW P.O true η) o).1)
      (fun i j ↦ tp (mat (derivMat P.O (k + 1) fs (ktW P.O true η) o).2 i j)) e))
    (he : e.length = k + 1) (Z : L) (c : ℕ → K) (hc' : ∀ m < gs.length, (c m)′ = 0)
    (hZ : Z′ + alg (tp fr.1) / alg (tp fr.2) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], []))) :
    AutoFinds R (θ := θ) (k := k) fs prdeR true η o e fr gs Z c := by
  have hdet := det_ne_zero_of_li R.M hl hs hd hli
  have hZ' : Z′ + alg (tp (fracF P.O true fr).1) / alg (tp (fracF P.O true fr).2.1) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], [])) := by
    rw [← hZ, show (fracF P.O true fr).1 = (normFrac P.O fr).1 from rfl,
      show (fracF P.O true fr).2.1 = (normFrac P.O fr).2 from rfl, normFrac_div R.M fr hfr]
  have hD' := hD
  have hW' := hW
  rw [tp_ktW] at hD' hW'
  simp only [↓reduceIte, ] at hD' hW'
  exact rdeAuto_complete_of R F fs prdeR true η o e fr gs hfs hθ hD hW (fun _ ↦ hηok) hinv hl hs hd
    hli hint hnorm hgs hfr hM hO he Z c hc' hZ (rdeAuto_intInf_exp R η o e fr gs hηok hD' hW'
      (intInf_basis F o R.M e hnorm) hl hs hd hdet hgs c hZ')

/-- **`rdeAuto` is complete at a primitive level**, assuming the open gap `PrimInf`. -/
theorem rdeAuto_complete_prim (hgap : OpenGap "PrimInf" (PrimInfBound K L)) (fs : Row α)
    (prdeR : α → List (List α) → List (List α) × List (List α)) (η : α)
    (o : Ord α) (e : List ℤ)
    (fr : GPoly α × GPoly α) (gs : List (El α)) (hfs : rsem R.M fs ∈ supp (k + 1))
    (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), alg (rsem R.M fs j) * θ ^ j)
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (tp (ktW P.O false η)) p))
    (hW : NoNewConst (tp (ktW P.O false η)))
    (hinv : invOk P.O (k + 1) fs ([P.O.one], fYRow P.O (k + 1) fs) = true)
    (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem R.M r ∈ supp (k + 1)) (hd : tp o.1 ≠ 0)
    (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv R.M θ k o i)
    (hint : ∀ x, x ∈ ordOf R.M θ k o ↔ IsIntegral K[X] x)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv R.M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-e.getD i 0) ∈ infRing K F)
    (hgs : ∀ g ∈ gs, ElOk R.M k g) (hfr : tp fr.2 ≠ 0)
    (hM : ∀ i < k + 1, ∀ j < k + 1,
      DegLe (tp (mat (derivMat P.O (k + 1) fs (ktW P.O false η) o).2 i j))
        ((tp (derivMat P.O (k + 1) fs (ktW P.O false η) o).1).natDegree + e.getD j 0 - e.getD i 0))
    (hO : OSpec R.M (k + 1) prdeR (dTop (R.M.sem (ktW1 P.O false η))
      (tp (derivMat P.O (k + 1) fs (ktW P.O false η) o).1)
      (fun i j ↦ tp (mat (derivMat P.O (k + 1) fs (ktW P.O false η) o).2 i j)) e))
    (he : e.length = k + 1) (Z : L) (c : ℕ → K) (hc' : ∀ m < gs.length, (c m)′ = 0)
    (hZ : Z′ + alg (tp fr.1) / alg (tp fr.2) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], []))) :
    AutoFinds R (θ := θ) (k := k) fs prdeR false η o e fr gs Z c := by
  have hdet := det_ne_zero_of_li R.M hl hs hd hli
  have hZ' : Z′ + alg (tp (fracF P.O false fr).1) / alg (tp (fracF P.O false fr).2.1) * Z =
      ∑ m ∈ Finset.range gs.length, alg (C (c m)) * esem R.M θ k (gs.getD m ([], [])) := by
    rw [← hZ, show (fracF P.O false fr).1 = (normFrac P.O fr).1 from rfl,
      show (fracF P.O false fr).2.1 = (normFrac P.O fr).2 from rfl, normFrac_div R.M fr hfr]
  have hD' := hD
  have hW' := hW
  rw [tp_ktW] at hD' hW'
  simp only [↓reduceIte, Bool.false_eq_true] at hD' hW'
  exact rdeAuto_complete_of R F fs prdeR false η o e fr gs hfs hθ hD hW (fun h ↦ absurd h (by simp))
    hinv hl hs hd hli hint hnorm hgs hfr hM hO he Z c hc' hZ (rdeAuto_intInf_prim R hgap
      (isAlgebraic_of_isFractionRing K L) η o e fr gs hD' hW' (intInf_basis F o R.M e hnorm) hl hs
      hd hdet hgs c hZ')

end VerifiedRisch.R2
