import VerifiedRisch.ExtStep
import VerifiedRisch.Tower

/-!
# The levels of a tower, with procedures for all their finite extensions

The cases of `ExtSpec.step`: `t = log u`, `t = exp u` (`ExtSpec.kt`) and `t = x` over constants (`ExtSpec.x`), each given the covering logarithms
(`CovAll`; `ExtCovers` shows that they exist).
The base: a field of constants (`ExtSpec.const`), `ℚ` in particular (`extSpec_rat`). With `ExtSpec.alg` these are all the steps of a tower:
`RootLevel`, with `Level.decide` for the decision.
-/

open Polynomial Differential

namespace VerifiedRisch

section Code

variable {α : Type*}

/-- The data of a step `t = log u` or `t = exp u`. -/
def ktStep (P : RischOps α) (X : ExtOps α) (exp : Bool) (u : α) (cov : CovFun α) :
    StepData α where
  eta G := ktEta (P.O.algExt G) exp [u]
  int G := (ktOps (algOps P X G) exp [u]).integrate
  cov := cov

/-- The data of the step `t = x`. -/
def xStep (P : RischOps α) (X : ExtOps α) (cov : CovFun α) : StepData α where
  eta G := (P.O.algExt G).one
  int G := (xOps (algOps P X G)).integrate
  cov := cov

/-- The procedures over the finite extensions of a field of constants. -/
def constExt (P : RischOps α) (fac : GPoly α → List (GPoly α)) : ExtOps α where
  fac := fac
  sol := constSol P.O
  int Fc := (constOpsOf (P.O.algExt Fc) (algRatNull P Fc) (algRatRoots P Fc) (algCRoots P Fc)).integrate
  ldr Fc := constLdr (P.O.algExt Fc) (algRatNull P Fc)

end Code

variable {α K : Type} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

variable {X : ExtOps α} (hX : ExtSpec R X) (cov : CovFun α)

lemma ktStep_ok (exp : Bool) (u : α) (hu : exp = false → R.M.sem u ≠ 0) (G : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M G))]
    [Fact (GPoly.toPoly R.M G).Monic] (hG : NoNewAlg R.M G) (hcov : CovOk R X hX exp (ktStep P X exp u cov) G hG) :
    StepOk R X hX exp (ktEta P.O exp u) (ktStep P X exp u cov) G hG where
  eta := by
    change (algM R.M G).sem (ktEta (P.O.algExt G) exp [u]) = _
    rw [sem_ktEta, sem_ktEta, sem_singleton]
    cases exp
    · exact (by rw [Differential.logDeriv, Differential.logDeriv, map_div₀, deriv_algebraMap] :
        Differential.logDeriv (algebraMap K (AL R.M G) (R.M.sem u)) = algebraMap K _ (Differential.logDeriv (R.M.sem u)))
    · exact deriv_algebraMap _
  good := by
    change LdrGood _ ((algM R.M G).sem (ktEta (P.O.algExt G) exp [u]))
    rw [sem_ktEta]
    cases exp
    · exact .inr (isEC_logDeriv _)
    · exact .inr (isEC_deriv _)
  int h := ktIntegrate_spec (algField R hX G hG) exp [u] (fun he ↦ by
    change (algM R.M G).sem [u] ≠ 0
    rw [sem_singleton]
    exact (_root_.map_ne_zero _).2 (hu he)) h
  cov := hcov

lemma xStep_ok (hK : ∀ a : K, a′ = 0) (G : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M G))] [Fact (GPoly.toPoly R.M G).Monic] (hG : NoNewAlg R.M G)
    (hcov : CovOk R X hX false (xStep P X cov) G hG) : StepOk R X hX false P.O.one (xStep P X cov) G hG where
  eta := by
    change (algM R.M G).sem (P.O.algExt G).one = _
    rw [(algM R.M G).sem_one, R.M.sem_one, map_one]
  good := .inl (alg_deriv_zero R.M G hK)
  int _ := xOps_integrate_spec (algField R hX G hG) (alg_deriv_zero R.M G hK)
  cov := hcov

/-- **A logarithm or an exponential over a level with roots.** -/
theorem ExtSpec.kt (exp : Bool) (u : α) (hu : exp = false → R.M.sem u ≠ 0) (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u))))
    (hcov : CovAll R X hX exp (ktStep P X exp u cov)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp (ktEta P.O exp u)))
    ExtSpec (ktField R exp u hu hW (ktEta_ok R exp u)) (X.step P exp (ktEta P.O exp u) (ktStep P X exp u cov)) :=
  ExtSpec.step R hX hW (ktEta_ok R exp u) (fun G _ _ hG ↦ ktStep_ok R hX cov exp u hu G hG (hcov G hG)) (ktIntegrate_spec R exp u hu hW)

/-- **The variable `x` over constants**, with roots. -/
theorem ExtSpec.x (hK : ∀ a : K, a′ = 0) (hcov : CovAll R X hX false (xStep P X cov)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (xW P.O))
    ExtSpec (xField R hK (hX.good 1 (.inl hK))) (X.step P false P.O.one (xStep P X cov)) := by
  have h1 : R.ldrOk (R.M.sem P.O.one) := by rw [R.M.sem_one]; exact hX.good 1 (.inl hK)
  have hW : NoNewConst (GPoly.toPoly R.M (ktW P.O false P.O.one)) := xConst R.M hK
  exact ExtSpec.step R hX hW h1 (fun G _ _ hG ↦ xStep_ok R hX cov hK G hG (hcov G hG)) (xOps_integrate_spec R hK)

/-- **A field of constants**, with its roots. -/
theorem ExtSpec.const (hK : ∀ a : K, a′ = 0) (hok : ∀ a, R.ldrOk a) {fac : GPoly α → List (GPoly α)} (hfac : FacCl R.M fac) :
    ExtSpec R (constExt P fac) where
  good a _ := hok a
  fac := hfac
  sol := constSol_spec R.M hK
  int Fc _ _ _ f := by
    have h0 := alg_deriv_zero R.M Fc hK
    simp only [constExt, constOpsOf]
    split_ifs with hf
    · simp only [IntSpec, List.map_nil, holds_nil_iff, h0, ((algM R.M Fc).isZero_iff f).1 hf]
    · exact not_hasElementaryIntegral_of_deriv_eq_zero h0 fun h ↦ hf (((algM R.M Fc).isZero_iff f).2 h)
  ldr Fc _ _ _ f ws _ := constLdr_spec (alg_deriv_zero R.M Fc hK) (algM R.M Fc) _ (algRatNull_spec R Fc) f ws

theorem extSpec_rat : ExtSpec ratRischField (constExt ratOps facRat) :=
  ExtSpec.const ratRischField rat_deriv (fun _ ↦ trivial) facRat_spec

/-- A level of a tower with roots: every finite extension of its field has correct procedures too. `spec` holds only when the lists of
logarithms used below cover (`CovAll`, an argument of `RootLevel.x` and `RootLevel.ext`), so `Level.decide_iff` on a `RootLevel` rests on that. -/
structure RootLevel extends Level where
  X : ExtOps α
  spec : ExtSpec R X

/-- The rational numbers. -/
noncomputable def RootLevel.rat : RootLevel where
  α := ℚ
  K := ℚ
  P := ratOps
  R := ratRischField
  X := constExt ratOps facRat
  spec := extSpec_rat

/-- **Adjoin a root** of a monic irreducible polynomial that brings no new constants. -/
noncomputable def RootLevel.alg (L : RootLevel) (Fc : GPoly L.α) (h1 : Irreducible (GPoly.toPoly L.R.M Fc)) (h2 : (GPoly.toPoly L.R.M Fc).Monic)
    (hF : haveI := Fact.mk h1; haveI := Fact.mk h2; NoNewAlg L.R.M Fc) : RootLevel :=
  haveI := Fact.mk h1
  haveI := Fact.mk h2
  { α := GPoly L.α
    K := AL L.R.M Fc
    P := algOps L.P L.X Fc
    R := algField L.R L.spec Fc hF
    X := L.X.alg L.P.O Fc
    spec := L.spec.alg L.R Fc hF }

/-- **Adjoin `x`** to a level of constants. -/
noncomputable def RootLevel.x (L : RootLevel) (hK : ∀ a : L.K, a′ = 0)
    (cov : CovFun L.α) (hcov : CovAll L.R L.X L.spec false (xStep L.P L.X cov)) :
    RootLevel where
  α := GFrac L.α
  K := RatFunc L.K
  diff := ratFuncOfDeriv (GPoly.toPoly L.R.M (xW L.P.O))
  P := xOps L.P
  R := xField L.R hK (L.spec.good 1 (.inl hK))
  X := L.X.step L.P false L.P.O.one (xStep L.P L.X cov)
  spec := ExtSpec.x L.R L.spec cov hK hcov

/-- **Adjoin `t = log u` or `t = exp u`.** -/
noncomputable def RootLevel.ext (L : RootLevel) (exp : Bool) (u : L.α) (hu : exp = false → L.R.M.sem u ≠ 0)
    (hW : NoNewConst (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u))))
    (cov : CovFun L.α) (hcov : CovAll L.R L.X L.spec exp (ktStep L.P L.X exp u cov)) :
    RootLevel where
  toLevel := L.toLevel.ext exp u hu hW
  X := L.X.step L.P exp (ktEta L.P.O exp u) (ktStep L.P L.X exp u cov)
  spec := ExtSpec.kt L.R L.spec cov exp u hu hW hcov

end VerifiedRisch
