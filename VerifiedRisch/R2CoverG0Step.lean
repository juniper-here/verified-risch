import VerifiedRisch.R2CoverG0Prog
import VerifiedRisch.R2CoverG0Ext

/-!
# The computed covering logarithms in a step

`covFunG0 P X` is the `CovFun` of `covG0` over each `K₂ = K[y]/(G)`, and `covChkF P X` its check.

* **`covChk_complete`**: on a curve of genus `0` (`G0Check`) the check passes for every `e`: `splitH` ends with the
  residue constants split (`splitH_spec`), its `H` passes `hChk`, and the genus test is the one over `K₂`.
* `covAt_covG0`: for one `K₂`, one curve and one `e`, if the check passes, the computed `H` and logarithms meet `CovAt`.
* **`covAt_covG0_g0`**, **`covOk_covG0`**: on a curve of genus `0`, `CovAt` for every `e`, hence `CovOk`; so a root whose
  curve has genus `0` is `Covered` (`stepSet`) when the step lists its logarithms with `covFunG0`. The lists ignore the
  elements of the call and cover all units, which is more than the steps ask (`CovOk.on`: `CovOkOn`, `covOkOn_covG0`).
-/

open Polynomial Differential

namespace VerifiedRisch

open R2 Ech

variable {α : Type}

/-- **The computed covering logarithms**, over each `K₂ = K[y]/(G)`. -/
def covFunG0 (P : RischOps α) (X : ExtOps α) : CovFun α := fun G n fs e _ ↦ covG0 (P.O.algExt G) (X.alg P.O G) n fs e

/-- The check of `covFunG0`. -/
def covChkF (P : RischOps α) (X : ExtOps α) (G : GPoly α) (n : ℕ) (fs : Row (GPoly α)) (e : GPoly (GPoly α)) : Bool :=
  covChk (P.O.algExt G) (X.alg P.O G) n fs e

section Complete

variable {K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  {L : Type} [Field L] [Differential L] [CharZero L] [Algebra K L] [DifferentialAlgebra K L]
  [Algebra K[X] L] [IsScalarTower K K[X] L] [FaithfulSMul K[X] L] [Algebra (RatFunc K) L]
  [IsScalarTower K[X] (RatFunc K) L] [FiniteDimensional (RatFunc K) L]

local notation "tp" => GPoly.toPoly M

/-- **The check is complete on genus `0`**: for a curve over `K` passing the genus-`0` check, `covChk` passes for every
`e`. -/
theorem covChk_complete {X : ExtOps α} (hfac : FacCl M X.fac) (hsol : PrdeCl M X.sol) {θ : L} {k : ℕ} {fs : Row α}
    (S : Setup M θ k fs) (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (e : GPoly α) (hg0 : G0Check O (k + 1) fs) : covChk O X (k + 1) fs e = true := by
  classical
  have : NzUnit K L := nzUnit_field
  have : NoZeroSMulDivisors K[X] L := NzUnit.noZeroSMulDivisors (K := K)
  have : Algebra.IsSeparable (RatFunc K) L := Algebra.IsSeparable.of_integral _ _
  have := (intClosure_insts (K := K) (L := L) (RatFunc K)).1
  have := (intClosure_insts (K := K) (L := L) (RatFunc K)).2.2
  have := (atInf_inst (K := K) (RatFunc K) (E := L)).1
  have := (atInf_inst (K := K) (RatFunc K) (E := L)).2.1
  have := (atInf_inst (K := K) (RatFunc K) (E := L)).2.2
  obtain ⟨oW₀, hoW₀, G₀, hOW₀⟩ := intBasisT_spec (RatFunc K) S hsp
  have hoW0 : oW0 O (k + 1) fs = oW₀ := by rw [oW0, hoW₀]; rfl
  have hO₀ : ∀ x, x ∈ integralClosure K[X] L ↔ x ∈ ordOf M θ k oW₀ :=
    fun x ↦ (mem_integralClosure_iff _ _).trans (hOW₀ x).symm
  have hirr := resW_irr (codeOf M) S hsp G₀ hO₀ hfac e
  rw [← hoW0] at hirr
  obtain ⟨hP, hPc, -⟩ := cstPoly_spec M hfac hsol hirr
  set Ps := cstPolys O X (k + 1) fs e
  have hX : tp [O.zero, O.one] = Polynomial.X := by simp [GPoly.toPoly_cons, M.sem_zero, M.sem_one]
  have : Fact (Irreducible (tp [O.zero, O.one])) := ⟨hX ▸ irreducible_X⟩
  have : Fact (tp [O.zero, O.one]).Monic := ⟨hX ▸ monic_X⟩
  have hXc : ∀ n, ((tp [O.zero, O.one]).coeff n)′ = 0 := fun n ↦ by
    rw [hX, coeff_X]; split_ifs <;> simp
  have hlen : (tp (prodC O Ps)).natDegree <
      rootsCard M [O.zero, O.one] (prodC O Ps) + ((Ps.map fun q ↦ (GPoly.trim O q).length).sum + 1) := by
    have h1 : (tp (prodC O Ps)).natDegree ≤ ((Ps.map tp).map natDegree).sum := by
      rw [toPoly_foldr_mul]; exact natDegree_list_prod_le _
    have h2 : ((Ps.map tp).map natDegree).sum ≤ (Ps.map fun q ↦ (GPoly.trim O q).length).sum := by
      rw [List.map_map]
      refine List.sum_le_sum fun q _ ↦ ?_
      have := natDegree_toPoly_le M (GPoly.trim O q)
      rw [GPoly.toPoly_trim] at this
      simp only [Function.comp_apply]; omega
    omega
  obtain ⟨hi, hm, hc, hs⟩ := splitH_spec M hfac hP hPc _ [O.zero, O.one] hXc hlen
  obtain ⟨oI, o, es, hI, hr, hgen⟩ := hg0
  simp only [covChk, Bool.and_eq_true]
  refine ⟨⟨hChk_complete M hfac hi hm hc, hs⟩, ?_⟩
  simp only [g0Chk, oW0, hI, hr, decide_eq_true_eq]
  exact hgen

end Complete

variable {K : Type} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

/-- **`CovAt` on a curve of genus `0`**, over `K₂ = K[y]/(G)` with `A G`, for the curve `K₂(t)[Z]/(F)` and every polynomial
`e`, when `D.cov` is `covFunG0` over `K₂` and the curve passes the genus-`0` check over `K₂`: the check `covChkF` passes
(`covChk_complete`) and the computed logarithms cover (`constCovers_covG0`). -/
theorem covAt_covG0 {X : ExtOps α} {A : GPoly α → Prop} (hX : ExtSpec R X A) (exp : Bool) (D : StepData α) (G : GPoly α)
    [Fact (Irreducible (GPoly.toPoly R.M G))] [Fact (GPoly.toPoly R.M G).Monic] (hA : A G) (hD : D.cov G = covFunG0 P X G)
    (Fc : GPoly (GFrac (GPoly α)))
    (hg0 : G0Check (P.O.algExt G) (degOf ((P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))) Fc)
      (scaleRow (degOf ((P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))) Fc) (algOps P X G)
        ((P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G)))
        (scaleDen (degOf ((P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))) Fc) (algOps P X G)
          ((P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))) Fc) Fc))
    (e : GPoly (GPoly α)) : CovAt R X exp D G Fc e := by
  intro hG hW
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
  intro Q O₂ M₂ _ i2 k hk hcl he gs
  have hn : degOf O₂ Fc = k + 1 := (natDegree_eq_degOf M₂ Fc i2.out.ne_zero).symm.trans hk
  have hg0' : G0Check (P.O.algExt G) (k + 1) (scaleRow (k + 1) Q O₂ (scaleDen (k + 1) Q O₂ Fc) Fc) := by
    rw [← hn]; exact hg0
  show ConstCovers _ _ k e (D.cov G _ _ e gs).1 (D.cov G _ _ e gs).2
  rw [hD]
  have : NzUnit (AL R.M G) (AL M₂ Fc) := nzUnit_field
  have hc := algCurveOk (algField R hX G hA hG) M₂ (fun _ ↦ rfl) Fc hk
  have hDer := algCurve_deriv M₂ Fc fun p ↦
    ratFuncOfDeriv_algebraMap (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))) p
  have hKL : ∀ c : AL R.M G, algebraMap (AL R.M G) (AL M₂ Fc) c = algebraMap (AL R.M G)[X] (AL M₂ Fc) (C c) :=
    fun c ↦ IsScalarTower.algebraMap_apply (AL R.M G) (AL R.M G)[X] (AL M₂ Fc) c
  have : DifferentialAlgebra (AL R.M G) (AL M₂ Fc) := ⟨fun c ↦ by rw [hKL, hKL, hDer, implicitDeriv_C]⟩
  have hc0 : ∀ a : RatFunc (AL R.M G), a′ = 0 → a ∈ Set.range (algebraMap (AL R.M G) (RatFunc (AL R.M G))) :=
    fun a ha ↦ by
      obtain ⟨c, hc⟩ := const_ratFunc hW a ha
      exact ⟨c, by rw [hc, IsScalarTower.algebraMap_apply (AL R.M G) (AL R.M G)[X] (RatFunc (AL R.M G))]; rfl⟩
  have hconstL := constL_of (L := AL M₂ Fc) hc0 hcl
  have hS := hX.alg R G hA hG
  have hchk := covChk_complete (algM R.M G) hS.fac hS.sol hc.setup hc.span e hg0'
  exact constCovers_covG0 (algM R.M G) hS.fac hS.sol _ k hconstL hcl hc.setup hc.span e he hchk

/-- **`CovOk` on a curve of genus `0`**: when the step lists its logarithms with `covFunG0` over `K₂`, the closure of
`K(t)` in `K(t)[Z]/(F)` is in `A`, and the curve over `K₂(t)` passes the genus-`0` check, `CovOk` holds; with `A` it is
the `stepSet` that `RootLevel.alg` asks as `Covered`. -/
theorem covOk_covG0 {X : ExtOps α} {A : GPoly α → Prop} (hX : ExtSpec R X A) (exp : Bool) (η : α) (D : StepData α)
    (Fc : GPoly (GFrac α)) (hA : A (closExt P exp η Fc).1)
    (hD : D.cov (closExt P exp η Fc).1 = covFunG0 P X (closExt P exp η Fc).1)
    (hg0 : let G := (closExt P exp η Fc).1
      let O₂ := (P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))
      let F₂ := stepPoly P X exp η D Fc
      G0Check (P.O.algExt G) (degOf O₂ F₂)
        (scaleRow (degOf O₂ F₂) (algOps P X G) O₂ (scaleDen (degOf O₂ F₂) (algOps P X G) O₂ F₂) F₂)) :
    CovOk R X exp η D Fc :=
  fun e ↦ covAt_covG0 R hX exp D _ hA hD _ hg0 e

/-- **`CovOkOn` on a curve of genus `0`**: the computed lists cover all units (`covOk_covG0`), so they cover the units of every
call. -/
theorem covOkOn_covG0 {X : ExtOps α} {A : GPoly α → Prop} (hX : ExtSpec R X A) (exp : Bool) (η : α) (D : StepData α)
    (Fc : GPoly (GFrac α)) (hA : A (closExt P exp η Fc).1)
    (hD : D.cov (closExt P exp η Fc).1 = covFunG0 P X (closExt P exp η Fc).1)
    (hg0 : let G := (closExt P exp η Fc).1
      let O₂ := (P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))
      let F₂ := stepPoly P X exp η D Fc
      G0Check (P.O.algExt G) (degOf O₂ F₂)
        (scaleRow (degOf O₂ F₂) (algOps P X G) O₂ (scaleDen (degOf O₂ F₂) (algOps P X G) O₂ F₂) F₂)) :
    CovOkOn R X exp η D Fc :=
  CovOk.on R (covOk_covG0 R hX exp η D Fc hA hD hg0)

/-- **A genus-`0` root is covered**: `stepSet` from `A` and the genus-`0` check, as in `covOk_covG0`. -/
theorem stepSet_covG0 {X : ExtOps α} {A : GPoly α → Prop} (hX : ExtSpec R X A) (exp : Bool) (η : α) (D : StepData α)
    (Fc : GPoly (GFrac α)) (hA : A (closExt P exp η Fc).1)
    (hD : D.cov (closExt P exp η Fc).1 = covFunG0 P X (closExt P exp η Fc).1)
    (hg0 : let G := (closExt P exp η Fc).1
      let O₂ := (P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))
      let F₂ := stepPoly P X exp η D Fc
      G0Check (P.O.algExt G) (degOf O₂ F₂)
        (scaleRow (degOf O₂ F₂) (algOps P X G) O₂ (scaleDen (degOf O₂ F₂) (algOps P X G) O₂ F₂) F₂)) :
    stepSet R X A exp η D Fc :=
  ⟨hA, covOkOn_covG0 R hX exp η D Fc hA hD hg0⟩

end VerifiedRisch
