import VerifiedRisch.CurveClosure
import VerifiedRisch.ExtBase
import VerifiedRisch.ExtInt
import VerifiedRisch.ExtLdr
import VerifiedRisch.ExtLevel
import VerifiedRisch.FactorKt
import VerifiedRisch.NewAlg

/-!
# An exponential or a logarithm over a level with roots

`ExtOps.step`, `ExtSpec.step`: from the procedures for the finite extensions of `K` to those for the finite extensions of `K(t)`, `t′ = η` or `t′ = η t`.
An extension `E` of `K(t)` is rewritten over `K₂(t)`, `K₂` the algebraic closure of `K` in `E` (`closK`, `upPoly`), where `extInt` and `extLdr` apply.
What the step needs over every `K₂` is in `StepData`: `η`, an integrator of `K₂(t)` and the covering logarithms, over the constants that they need.
-/

open Polynomial Differential

namespace VerifiedRisch

open R2 Ech FKt

-- unification must not run Round 2
attribute [local irreducible] R2.intBasisT

section Code

variable {α : Type*}

/-- Logarithms for the curves over `K₂(t)`, `K₂ = K[y]/(G)`: from `G`, the degree and coefficients of the curve, a polynomial over `K₂` and the
elements of the call (`[f]` for the integration of `f`, `f :: ws` for the logarithmic derivative test), a polynomial `H` over `K₂` and a list of
polynomials `S` over the curve; the logarithms are those of `S(γ)`, `γ` a root of `H`. -/
abbrev CovFun (α : Type*) :=
  GPoly α → ℕ → Row (GPoly α) → GPoly (GPoly α) → List (El (GPoly α)) → GPoly (GPoly α) × List (List (El (GPoly α)))

/-- What a step `K → K(t)` needs over the finite extensions `K₂ = K[y]/(G)`. -/
structure StepData (α : Type*) where
  /-- `η` as an element of `K₂`. -/
  eta : GPoly α → GPoly α
  /-- An integrator of `K₂(t)`. -/
  int : GPoly α → GFrac (GPoly α) → IntResult (GFrac (GPoly α))
  /-- Logarithms that cover the units away from the polynomial, over a constant extension. -/
  cov : CovFun α

/-- The algebraic closure of `K` in `K(t)[Z]/(F)`. -/
def closExt (P : RischOps α) (exp : Bool) (η : α) (Fc : GPoly (GFrac α)) : GPoly α × GPoly (GFrac α) :=
  let O₁ := P.O.nmonomial (ktW P.O exp η)
  let n := degOf O₁ Fc
  let l := scaleDen n P O₁ Fc
  closK P.O n (scaleRow n P O₁ l Fc) (ktLin P.O O₁ Fc) (algEl P O₁ Fc n l)

/-- `K(t)[Z]/(F)` over `K₂(t)`: the polynomial. -/
def stepPoly (P : RischOps α) (X : ExtOps α) (exp : Bool) (η : α) (D : StepData α) (Fc : GPoly (GFrac α)) : GPoly (GFrac (GPoly α)) :=
  let G := (closExt P exp η Fc).1
  upPoly P.O (ktW P.O exp η) (closExt P exp η Fc).2 (facKt (P.O.algExt G) (X.alg P.O G).fac) Fc

/-- The polynomial over `K₂` for which integration of `f` over `K(t)[Z]/(F)` asks for logarithms. -/
def stepPole (P : RischOps α) (X : ExtOps α) (exp : Bool) (η : α) (D : StepData α) (Fc f : GPoly (GFrac α)) : GPoly (GPoly α) :=
  extPole (algOps P X (closExt P exp η Fc).1) exp (D.eta (closExt P exp η Fc).1) (stepPoly P X exp η D Fc) (upCode f)

/-- The procedures over the finite extensions of `K(t)`. -/
def ExtOps.step (P : RischOps α) (X : ExtOps α) (exp : Bool) (η : α) (D : StepData α) : ExtOps (GFrac α) where
  fac := facKt P.O X.fac
  sol := extSol P (P.O.nmonomial (ktW P.O exp η)) X.fac X.sol exp η
  int Fc f :=
    let G := (closExt P exp η Fc).1
    let Y := X.alg P.O G
    (extInt (algOps P X G) Y.fac Y.sol exp (D.eta G) (D.int G) (D.cov G) (stepPoly P X exp η D Fc) (upCode f)).map
      (downCode P.O (ktW P.O exp η) (closExt P exp η Fc).2 Fc)
  ldr Fc f ws :=
    let G := (closExt P exp η Fc).1
    (extLdr (algOps P X G) (stepOps (algOps P X G) exp (D.eta G) (D.int G)) exp (D.cov G) (stepPoly P X exp η D Fc) (upCode f) (ws.map upCode)).map
      fun r ↦ (r.1, r.2.1, downCode P.O (ktW P.O exp η) (closExt P exp η Fc).2 Fc r.2.2)

end Code

section Spec

variable {α K : Type} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

/-- **A list of logarithms that covers all units**: over `K₂ = K[y]/(G)`, the list `D.cov` gives for the curve `K₂(t)[Z]/(F)`, the polynomial `e` and
any elements covers every unit away from `e`. This is more than the steps use (`CovAtOn`, `CovAt.on`). -/
def CovAt (X : ExtOps α) (exp : Bool) (D : StepData α) (G : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M G))] [Fact (GPoly.toPoly R.M G).Monic]
    (Fc : GPoly (GFrac (GPoly α))) (e : GPoly (GPoly α)) : Prop :=
  NoNewAlg R.M G → NoNewConst (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))) →
    letI := ratFuncOfDeriv (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
    let Q := algOps P X G
    let O₂ := (P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))
    let M₂ := CField.nmonomial (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))
    ∀ [Fact (Irreducible (GPoly.toPoly M₂ Fc))] [Fact (GPoly.toPoly M₂ Fc).Monic] (k : ℕ), (GPoly.toPoly M₂ Fc).natDegree = k + 1 →
      (∀ x : AL M₂ Fc, IsIntegral (AL R.M G) x → ∃ c : AL R.M G, x = algebraMap (AL R.M G)[X] (AL M₂ Fc) (C c)) →
      GPoly.toPoly (algM R.M G) e ≠ 0 → ∀ gs : List (El (GPoly α)),
        let us := D.cov G (k + 1) (scaleRow (k + 1) Q O₂ (scaleDen (k + 1) Q O₂ Fc) Fc) e gs
        ConstCovers (algM R.M G) (algTheta Q M₂ Fc k (algM R.M G)) k e us.1 us.2

/-- **What a list of logarithms has to do in one call**: over `K₂ = K[y]/(G)`, the list `D.cov` gives for the curve `K₂(t)[Z]/(F)`, the
polynomial `e` and the elements `gs` (codes over `K₂(t)[Z]/(F)`) covers the units away from `e` that the call with `gs` uses (`useSel`): the
logarithms of the Liouville forms of the first element, and the `v` of the relations `n f = v′/v + Σ cᵢ wᵢ` for `gs = f :: ws`. -/
def CovAtOn (X : ExtOps α) (exp : Bool) (D : StepData α) (G : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M G))] [Fact (GPoly.toPoly R.M G).Monic]
    (Fc : GPoly (GFrac (GPoly α))) (e : GPoly (GPoly α)) (gs : List (GPoly (GFrac (GPoly α)))) : Prop :=
  NoNewAlg R.M G → NoNewConst (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))) →
    letI := ratFuncOfDeriv (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
    let Q := algOps P X G
    let O₂ := (P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))
    let M₂ := CField.nmonomial (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))
    ∀ [Fact (Irreducible (GPoly.toPoly M₂ Fc))] [Fact (GPoly.toPoly M₂ Fc).Monic] (k : ℕ), (GPoly.toPoly M₂ Fc).natDegree = k + 1 →
      (∀ x : AL M₂ Fc, IsIntegral (AL R.M G) x → ∃ c : AL R.M G, x = algebraMap (AL R.M G)[X] (AL M₂ Fc) (C c)) →
      GPoly.toPoly (algM R.M G) e ≠ 0 →
        let T := algEl Q O₂ Fc (k + 1) (scaleDen (k + 1) Q O₂ Fc)
        let us := D.cov G (k + 1) (scaleRow (k + 1) Q O₂ (scaleDen (k + 1) Q O₂ Fc) Fc) e (gs.map T.toEl)
        ConstCoversOn (algM R.M G) (algTheta Q M₂ Fc k (algM R.M G)) k e us.1 us.2 (useSel (gs.map (algM M₂ Fc).sem))

/-- **Covering all units covers the units of every call.** -/
lemma CovAt.on {X : ExtOps α} {exp : Bool} {D : StepData α} {G : GPoly α} [Fact (Irreducible (GPoly.toPoly R.M G))]
    [Fact (GPoly.toPoly R.M G).Monic] {Fc : GPoly (GFrac (GPoly α))} {e : GPoly (GPoly α)} (h : CovAt R X exp D G Fc e)
    (gs : List (GPoly (GFrac (GPoly α)))) : CovAtOn R X exp D G Fc e gs := by
  intro hG hW
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
  intro Q O₂ M₂ _ _ k hk hcl he T
  exact (h hG hW k hk hcl he _).on _

/-- The list `D.cov` gives over `K₂ = K[y]/(G)` for the curve `K₂(t)[Z]/(F)`, the polynomial `e` and the elements `gs` is usable; it needn't
cover. -/
def UsableAt (X : ExtOps α) (exp : Bool) (D : StepData α) (G : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M G))] [Fact (GPoly.toPoly R.M G).Monic]
    (Fc : GPoly (GFrac (GPoly α))) (e : GPoly (GPoly α)) (gs : List (GPoly (GFrac (GPoly α)))) : Prop :=
  let Q := algOps P X G
  let O₂ := (P.O.algExt G).nmonomial (ktW (P.O.algExt G) exp (D.eta G))
  ∀ k, degOf O₂ Fc = k + 1 →
    let T := algEl Q O₂ Fc (k + 1) (scaleDen (k + 1) Q O₂ Fc)
    let us := D.cov G (k + 1) (scaleRow (k + 1) Q O₂ (scaleDen (k + 1) Q O₂ Fc) Fc) e (gs.map T.toEl)
    ListOk (algM R.M G) k us.1 us.2

/-- The lists `D.cov` cover all units on the curve `K(t)[Z]/(F)`, for every polynomial `e`: the curve is taken over the algebraic closure `K₂(t)` of
`K(t)`. This can always be met (`exists_covOk`), and it is more than the steps use (`CovOkOn`, `CovOk.on`). -/
def CovOk (X : ExtOps α) (exp : Bool) (η : α) (D : StepData α) (Fc : GPoly (GFrac α)) : Prop :=
  ∀ [Fact (Irreducible (GPoly.toPoly R.M (closExt P exp η Fc).1))] [Fact (GPoly.toPoly R.M (closExt P exp η Fc).1).Monic] (e : GPoly (GPoly α)),
    CovAt R X exp D (closExt P exp η Fc).1 (stepPoly P X exp η D Fc) e

/-- **The lists `D.cov` cover in every call** on the curve `K(t)[Z]/(F)`, taken over `K₂(t)`: for every polynomial `e` and elements `gs`, the units
of `useSel` (`CovAtOn`). -/
def CovOkOn (X : ExtOps α) (exp : Bool) (η : α) (D : StepData α) (Fc : GPoly (GFrac α)) : Prop :=
  ∀ [Fact (Irreducible (GPoly.toPoly R.M (closExt P exp η Fc).1))] [Fact (GPoly.toPoly R.M (closExt P exp η Fc).1).Monic] (e : GPoly (GPoly α))
    (gs : List (GPoly (GFrac (GPoly α)))), CovAtOn R X exp D (closExt P exp η Fc).1 (stepPoly P X exp η D Fc) e gs

lemma CovOk.on {X : ExtOps α} {exp : Bool} {η : α} {D : StepData α} {Fc : GPoly (GFrac α)} (h : CovOk R X exp η D Fc) : CovOkOn R X exp η D Fc :=
  fun e gs ↦ (h e).on R gs

/-- The extensions `K(t)[Z]/(F)` for which covering logarithms are known: those of `F` itself (in every call, `CovOkOn`), and those of the extension
`K₂` of `K` that it contains. -/
def stepSet (X : ExtOps α) (A : GPoly α → Prop) (exp : Bool) (η : α) (D : StepData α) (Fc : GPoly (GFrac α)) : Prop :=
  A (closExt P exp η Fc).1 ∧ CovOkOn R X exp η D Fc

/-- **What `StepData` means**, over one extension `K₂ = K[y]/(G)`. -/
structure StepOk (exp : Bool) (η : α) (D : StepData α) (G : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M G))]
    [Fact (GPoly.toPoly R.M G).Monic] : Prop where
  eta : (algM R.M G).sem (D.eta G) = algebraMap K (AL R.M G) (R.M.sem η)
  good : LdrGood (AL R.M G) ((algM R.M G).sem (D.eta G))
  int : NoNewConst (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))) →
    letI := ratFuncOfDeriv (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
    let M₂ := CField.nmonomial (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))
    ∀ g, IntSpec M₂.sem (GPoly.toPoly M₂) (M₂.sem g) (D.int G g)

variable {X : ExtOps α} {A : GPoly α → Prop} (hX : ExtSpec R X A) {exp : Bool} {η : α} (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η)))
  (hη : R.ldrOk (R.M.sem η)) {D : StepData α}
  (hD : ∀ (G : GPoly α) [Fact (Irreducible (GPoly.toPoly R.M G))] [Fact (GPoly.toPoly R.M G).Monic] (_ : A G) (_ : NoNewAlg R.M G),
    StepOk R exp η D G)

include hX hW hD in
/-- **The extension over `K₂(t)`**: `extInt` and `extLdr` apply to it. -/
lemma step_base : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    let M₁ := CField.nmonomial R.M (ktW P.O exp η)
    ∀ (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))] [Fact (GPoly.toPoly M₁ Fc).Monic] (_ : A (closExt P exp η Fc).1) (_ : NoNewAlg M₁ Fc),
      let G := (closExt P exp η Fc).1
      ∃ (_ : Fact (Irreducible (GPoly.toPoly R.M G))) (_ : Fact (GPoly.toPoly R.M G).Monic) (_ : NoNewAlg R.M G)
        (_ : NoNewConst (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))),
        letI := ratFuncOfDeriv (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
        let M₂ := CField.nmonomial (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))
        ∃ (_ : Fact (Irreducible (GPoly.toPoly M₂ (stepPoly P X exp η D Fc)))) (_ : Fact (GPoly.toPoly M₂ (stepPoly P X exp η D Fc)).Monic)
          (e : AL M₁ Fc ≃+* AL M₂ (stepPoly P X exp η D Fc)), (∀ x, e x′ = (e x)′) ∧
          (∀ z, (algM M₂ (stepPoly P X exp η D Fc)).sem (upCode z) = e ((algM M₁ Fc).sem z)) ∧
          (∀ z, e ((algM M₁ Fc).sem (downCode P.O (ktW P.O exp η) (closExt P exp η Fc).2 Fc z)) = (algM M₂ (stepPoly P X exp η D Fc)).sem z) ∧
          ∀ x : AL M₂ (stepPoly P X exp η D Fc), IsIntegral (AL R.M G) x → ∃ c : AL R.M G, x = algebraMap (AL R.M G)[X] _ (C c) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  intro M₁ Fc h1 h2 hA hF G
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : Irreducible (GPoly.toPoly M₁ Fc)).natDegree_pos.ne'
  have hn : degOf (P.O.nmonomial (ktW P.O exp η)) Fc = k + 1 := (natDegree_eq_degOf M₁ Fc h2.out.ne_zero).symm.trans hk
  have : DifferentialAlgebra K (AL M₁ Fc) := algDiffAlg M₁ Fc
  have hKF : DifferentialAlgebra K (RatFunc K) := differentialAlgebra_ratFuncOfDeriv _
  have : NzUnit K (AL M₁ Fc) := nzUnit_field
  have hc := algCurveOk R M₁ (fun _ ↦ rfl) Fc hk
  have hcl := closK_spec R.M hc
  rw [show closK P.O (k + 1) _ (ktLin P.O (P.O.nmonomial (ktW P.O exp η)) Fc) _ = closExt P exp η Fc by
    simp only [closExt, hn]] at hcl
  obtain ⟨hGm, hGi, hγ, hgen⟩ := hcl
  have i1 : Fact (Irreducible (GPoly.toPoly R.M G)) := ⟨hGi⟩
  have i2 : Fact (GPoly.toPoly R.M G).Monic := ⟨hGm⟩
  set γ := (algM M₁ Fc).sem (closExt P exp η Fc).2 with hγd
  -- no new constants
  have hKc : ∀ a : AL M₁ Fc, a′ = 0 → ∃ c : K, a = algebraMap K _ c := fun a ha ↦ by
    obtain ⟨b, rfl⟩ := hF a ha
    obtain ⟨c, rfl⟩ := hW b ((algebraMap (RatFunc K) (AL M₁ Fc)).injective (by rw [← deriv_algebraMap, ha, map_zero]))
    exact ⟨c, (IsScalarTower.algebraMap_apply K (RatFunc K) (AL M₁ Fc) c).symm⟩
  have : FiniteDimensional K (AL R.M G) := (AdjoinRoot.powerBasis hGm.ne_zero).finite
  let j : AL R.M G →ₐ[K] AL M₁ Fc := AdjoinRoot.liftAlgHom _ (Algebra.ofId K _) γ hγ
  have hG : NoNewAlg R.M G := fun a ha ↦ by
    obtain ⟨c, hc⟩ := hKc (j a) (by rw [← algHom_deriv' j j.toRingHom.injective, ha, map_zero])
    exact ⟨c, j.toRingHom.injective ((j.commutes c).trans hc.symm)⟩
  have hS := hD G hA hG
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
  set M₂ := CField.nmonomial (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))
  have hw₂ : GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)) =
      (GPoly.toPoly R.M (ktW P.O exp η)).map (algebraMap K (AL R.M G)) := by
    cases exp
    · rw [toPoly_ktW_false, toPoly_ktW_false, hS.eta]; simp
    · rw [toPoly_ktW_true, toPoly_ktW_true, hS.eta]; simp
  obtain ⟨i3, i4, e, he, hup, hdown, hcl₂⟩ := upPoly_spec R.M (ktW P.O exp η) G (ktW (P.O.algExt G) exp (D.eta G)) hw₂ Fc
    (closExt P exp η Fc).2 hγ hgen
    (facKt_spec (algM R.M G) (facAlg_spec R.M hX.fac G) (ktW (P.O.algExt G) exp (D.eta G)))
  refine ⟨i1, i2, hG, ?_, i3, i4, e, he, hup, hdown, hcl₂⟩
  have hW' := noNewConst_map (E := AL R.M G) exp (R.M.sem η) (by
    cases exp <;> simpa [toPoly_ktW_false, toPoly_ktW_true] using hW)
  rw [hw₂]
  cases exp <;> simpa [toPoly_ktW_false, toPoly_ktW_true] using hW'

omit [CharZero K] in
/-- The derivation of `K(t)` is not zero. -/
lemma LdrGood.isEC_step {W : K[X]} (h : NoNewConst W) : letI := ratFuncOfDeriv W
    ∀ {L : Type} [Field L] [Differential L] [Algebra (RatFunc K) L] [DifferentialAlgebra (RatFunc K) L] {a : L}, LdrGood L a → IsEC L a := by
  let _ := ratFuncOfDeriv W
  intro L _ _ _ _ a ha
  refine ha.resolve_left fun h0 ↦ ?_
  obtain ⟨c, hc⟩ := h RatFunc.X ((algebraMap (RatFunc K) L).injective (by rw [← deriv_algebraMap, h0, map_zero]))
  rw [← algebraMap_C_eq, ← RatFunc.algebraMap_X] at hc
  exact X_ne_C c (RatFunc.algebraMap_injective K hc).symm

include hX hW hD in
/-- Integration over `K(t)[Z]/(F)` is integration over `K₂(t)`. -/
lemma step_int_of : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    let M₁ := CField.nmonomial R.M (ktW P.O exp η)
    ∀ (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))] [Fact (GPoly.toPoly M₁ Fc).Monic] (_ : A (closExt P exp η Fc).1) (_ : NoNewAlg M₁ Fc)
      (f : GPoly (GFrac α)),
      let G := (closExt P exp η Fc).1
      let r := extInt (algOps P X G) (X.alg P.O G).fac (X.alg P.O G).sol exp (D.eta G) (D.int G) (D.cov G) (stepPoly P X exp η D Fc) (upCode f)
      (∀ [Fact (Irreducible (GPoly.toPoly R.M G))] [Fact (GPoly.toPoly R.M G).Monic] (_ : NoNewAlg R.M G)
          (_ : NoNewConst (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))),
        letI := ratFuncOfDeriv (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
        let M₂ := CField.nmonomial (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G))
        ∀ [Fact (Irreducible (GPoly.toPoly M₂ (stepPoly P X exp η D Fc)))] [Fact (GPoly.toPoly M₂ (stepPoly P X exp η D Fc)).Monic] (k : ℕ)
          (_ : (GPoly.toPoly M₂ (stepPoly P X exp η D Fc)).natDegree = k + 1)
          (_ : ∀ x : AL M₂ (stepPoly P X exp η D Fc), IsIntegral (AL R.M G) x → ∃ c : AL R.M G, x = algebraMap (AL R.M G)[X] _ (C c)),
          IntSpec (algM M₂ (stepPoly P X exp η D Fc)).sem (GPoly.toPoly (algM M₂ (stepPoly P X exp η D Fc)))
            ((algM M₂ (stepPoly P X exp η D Fc)).sem (upCode f)) r) →
      IntSpec (algM M₁ Fc).sem (GPoly.toPoly (algM M₁ Fc)) ((algM M₁ Fc).sem f) ((X.step P exp η D).int Fc f) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  intro M₁ Fc h1 h2 hA hF f G r hr
  obtain ⟨i1, i2, hG, hW₂, i3, i4, e, he, hup, hdown, hcl⟩ := step_base R hX hW hD Fc hA hF
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM R.M G) (ktW (P.O.algExt G) exp (D.eta G)))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero i3.out.natDegree_pos.ne'
  have h := hr hG hW₂ k hk hcl
  have hd : ∀ z, (algM (R.M.nmonomial (ktW P.O exp η)) Fc).sem (downCode P.O (ktW P.O exp η) (closExt P exp η Fc).2 Fc z) =
      e.symm ((algM _ (stepPoly P X exp η D Fc)).sem z) := fun z ↦ by rw [← hdown z, e.symm_apply_apply]
  have h' := h.transport (tp' := GPoly.toPoly (algM (R.M.nmonomial (ktW P.O exp η)) Fc)) e.symm (deriv_symm e he) hd
    (toPoly_map_hom _ _ (RingHomClass.toRingHom e.symm) hd)
  have hu := hup f
  erw [hu, e.symm_apply_apply] at h'
  exact h'

include hX hW hD in
/-- **Integration of one `f` over `K(t)[Z]/(F)`** needs the logarithms for one call: the polynomial `stepPole` and the element `f`. -/
theorem step_int : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    let M₁ := CField.nmonomial R.M (ktW P.O exp η)
    ∀ (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))] [Fact (GPoly.toPoly M₁ Fc).Monic] (_ : A (closExt P exp η Fc).1) (_ : NoNewAlg M₁ Fc)
      (f : GPoly (GFrac α)) (_ : ∀ [Fact (Irreducible (GPoly.toPoly R.M (closExt P exp η Fc).1))] [Fact (GPoly.toPoly R.M (closExt P exp η Fc).1).Monic],
        CovAtOn R X exp D (closExt P exp η Fc).1 (stepPoly P X exp η D Fc) (stepPole P X exp η D Fc f) [upCode f]),
      IntSpec (algM M₁ Fc).sem (GPoly.toPoly (algM M₁ Fc)) ((algM M₁ Fc).sem f) ((X.step P exp η D).int Fc f) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  intro M₁ Fc h1 h2 hA hF f hcov
  have h0 := step_int_of R hX hW hD
  refine @h0 Fc h1 h2 hA hF f ?_
  intro i1 i2 hG hW₂
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM R.M (closExt P exp η Fc).1) (ktW (P.O.algExt (closExt P exp η Fc).1) exp (D.eta (closExt P exp η Fc).1)))
  intro M₂ i3 i4 k hk hcl
  have hS := hD _ hA hG
  have hY := hX.alg R _ hA hG
  have h := extInt_spec (algField R hX _ hA hG) hY.fac hY.sol hW₂ hS.good
    (int := D.int (closExt P exp η Fc).1) (cov := D.cov (closExt P exp η Fc).1)
  exact @h (hS.int hW₂) (stepPoly P X exp η D Fc) i3 i4 k hk hcl (upCode f) (hcov hG hW₂ k hk hcl)

include hX hW hD in
/-- The integral of `f` over `K(t)[Z]/(F)` is elementary exactly when the program finds one, given the logarithms for `stepPole`. -/
theorem step_int_iff : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    let M₁ := CField.nmonomial R.M (ktW P.O exp η)
    ∀ (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))] [Fact (GPoly.toPoly M₁ Fc).Monic] (_ : A (closExt P exp η Fc).1) (_ : NoNewAlg M₁ Fc)
      (f : GPoly (GFrac α)) (e : GPoly (GPoly α)) (_ : stepPole P X exp η D Fc f = e)
      (_ : ∀ [Fact (Irreducible (GPoly.toPoly R.M (closExt P exp η Fc).1))] [Fact (GPoly.toPoly R.M (closExt P exp η Fc).1).Monic],
        CovAtOn R X exp D (closExt P exp η Fc).1 (stepPoly P X exp η D Fc) e [upCode f]),
      HasElementaryIntegral ((algM M₁ Fc).sem f) ↔ (X.step P exp η D).int Fc f ≠ .nonElem := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  intro M₁ Fc h1 h2 hA hF f e he hcov
  subst he
  have h := step_int R hX hW hD
  exact (@h Fc h1 h2 hA hF f hcov).hasElementaryIntegral_iff

include hX hW hD in
/-- **An answer "elementary" over `K(t)[Z]/(F)` is right** for every usable list for the one call (`stepPole`, `f`), also one that doesn't cover. -/
theorem step_int_sound : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    let M₁ := CField.nmonomial R.M (ktW P.O exp η)
    ∀ (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))] [Fact (GPoly.toPoly M₁ Fc).Monic] (_ : A (closExt P exp η Fc).1) (_ : NoNewAlg M₁ Fc)
      (f : GPoly (GFrac α)) (_ : ∀ [Fact (Irreducible (GPoly.toPoly R.M (closExt P exp η Fc).1))] [Fact (GPoly.toPoly R.M (closExt P exp η Fc).1).Monic],
        UsableAt R X exp D (closExt P exp η Fc).1 (stepPoly P X exp η D Fc) (stepPole P X exp η D Fc f) [upCode f])
      (_ : (X.step P exp η D).int Fc f ≠ .nonElem),
      IntSpec (algM M₁ Fc).sem (GPoly.toPoly (algM M₁ Fc)) ((algM M₁ Fc).sem f) ((X.step P exp η D).int Fc f) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  intro M₁ Fc h1 h2 hA hF f hl hne
  have h0 := step_int_of R hX hW hD
  refine @h0 Fc h1 h2 hA hF f ?_
  intro i1 i2 hG hW₂
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM R.M (closExt P exp η Fc).1) (ktW (P.O.algExt (closExt P exp η Fc).1) exp (D.eta (closExt P exp η Fc).1)))
  intro M₂ i3 i4 k hk hcl
  have hS := hD _ hA hG
  have hY := hX.alg R _ hA hG
  have h := extInt_sound (algField R hX _ hA hG) hY.fac hY.sol hW₂ hS.good
    (int := D.int (closExt P exp η Fc).1) (cov := D.cov (closExt P exp η Fc).1)
  exact @h (hS.int hW₂) (stepPoly P X exp η D Fc) i3 i4 k hk hcl (upCode f)
    (hl k ((natDegree_eq_degOf _ _ i4.out.ne_zero).symm.trans hk)) fun h ↦ hne (by simp only [ExtOps.step]; erw [h]; rfl)

include hX hW hD in
lemma step_ldr : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    let M₁ := CField.nmonomial R.M (ktW P.O exp η)
    ∀ (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))] [Fact (GPoly.toPoly M₁ Fc).Monic] (_ : stepSet R X A exp η D Fc) (_ : NoNewAlg M₁ Fc) (f : GPoly (GFrac α))
      (ws : List (GPoly (GFrac α))) (_ : ∀ w ∈ ws, LdrGood (AL M₁ Fc) ((algM M₁ Fc).sem w)),
      LogDerivRelSpec ((algM M₁ Fc).sem f) (ws.map (algM M₁ Fc).sem)
        (((X.step P exp η D).ldr Fc f ws).map fun r ↦ (r.1, r.2.1, (algM M₁ Fc).sem r.2.2)) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  intro M₁ Fc h1 h2 ⟨hA, hcov⟩ hF f ws hws
  obtain ⟨i1, i2, hG, hW₂, i3, i4, e, he, hup, hdown, hcl⟩ := step_base R hX hW hD Fc hA hF
  have hS := hD _ hA hG
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM R.M (closExt P exp η Fc).1) (ktW (P.O.algExt (closExt P exp η Fc).1) exp (D.eta (closExt P exp η Fc).1)))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero i3.out.natDegree_pos.ne'
  have h0 := extLdr_spec (algField R hX _ hA hG) exp (D.eta _) hW₂ (cov := D.cov (closExt P exp η Fc).1)
    (stepField (algField R hX _ hA hG) exp (D.eta _) hW₂ hS.good (hS.int hW₂)) (fun _ ↦ rfl)
    (fun _ h ↦ h)
  have h := @h0 (stepPoly P X exp η D Fc) i3 i4 k hk hcl (upCode f) (ws.map upCode) (fun he ↦ hcov _ (upCode f :: ws.map upCode) hG hW₂ k hk hcl he) (by
      intro w hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have := ((hws w hw).isEC_step hW).transport e he
      rw [← hup w] at this
      exact this)
  have hd : ∀ z, (algM (R.M.nmonomial (ktW P.O exp η)) Fc).sem (downCode P.O (ktW P.O exp η) (closExt P exp η Fc).2 Fc z) =
      e.symm ((algM _ (stepPoly P X exp η D Fc)).sem z) := fun z ↦ by rw [← hdown z, e.symm_apply_apply]
  have h' := h.transport e.symm (deriv_symm e he)
  have hl : ((ws.map upCode).map (algM _ (stepPoly P X exp η D Fc)).sem).map e.symm = ws.map (algM (R.M.nmonomial (ktW P.O exp η)) Fc).sem := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w _ ↦ by rw [Function.comp_apply, Function.comp_apply, hup w, e.symm_apply_apply]
  have hu := hup f
  erw [hu, e.symm_apply_apply, hl] at h'
  convert h' using 1
  simp only [ExtOps.step]
  generalize extLdr _ _ _ _ _ _ _ = r
  cases r with
  | none => rfl
  | some r => exact congrArg some (Prod.ext rfl (Prod.ext rfl (hd r.2.2)))

include hX hD in
/-- **An exponential or a logarithm over a level with roots.** -/
theorem ExtSpec.step {int : GFrac α → IntResult (GFrac α)} (hint : letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
      ∀ f, IntSpec (GFrac.sem R.M) (GPoly.toPoly (CField.nmonomial R.M (ktW P.O exp η))) (GFrac.sem R.M f) (int f)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
    ExtSpec (stepField R exp η hW hη hint) (X.step P exp η D) (stepSet R X A exp η D) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (ktW P.O exp η))
  exact
    { good := fun a ha ↦ ha.isEC_step hW
      fac := facKt_spec R.M hX.fac _
      sol := extSol_spec R hX.fac hX.sol hW hη
      int := fun Fc i1 i2 hA hF f ↦ by
        have h := step_int R hX hW hD
        exact @h Fc i1 i2 hA.1 hF f (hA.2 _ _)
      ldr := step_ldr R hX hW hD }

end Spec

end VerifiedRisch
