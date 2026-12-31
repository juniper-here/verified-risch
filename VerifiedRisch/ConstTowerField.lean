import VerifiedRisch.ConstTowerLevel
import VerifiedRisch.XField

/-!
# The tower of constants as the integrator's field of constants

For constants written as expressions (`CExpr`), the field of constants is built from the expressions
themselves: the field of their roots (`rootsFor`, `rcModel`) with the tower of their logarithms and
exponentials over it (`towerR`). The integrator sees an ordinary parameter field, `ops P r`.

* `cfOps es`: the operations of the field of constants for the constants `es`, a `RischOps` like any other.
* `cfCode es e`: the code of the constant `e` in it, or `none` when `e` can't be placed (the tower has no
  code for it). Nothing is guessed: with `none`, no answer is given.
* `cfOk es`: the check that the field means what it says (each root has its factor, the tower's check).
* `cfLevel hS h`: the field of constants as a `ConstLevel` (`Tower.level`, which factors), with its embedding
  `Tower.levelEv` into `ℂ` and the value `cfVal` of a code, assuming Schanuel's conjecture (`hS`) as a hypothesis. `cfCode_val`: the code of `e` has the
  value of `e`. `cfIsZero_iff`: the zero test on codes is right, and `cfCode_isZero_iff` the same for a constant that has a code.
* Adding a constant is building again with one more expression: `cfCode (es ++ [c]) e` reads each earlier
  constant again in the new field. No map of arbitrary codes from one field to the next is given.
* `XRat`: a rational function of `x` with constants written as expressions, the constants read off it,
  and `XRat.integrate_spec`: the answer is right for its codes, whose values are those of the expressions.
-/

open Polynomial Differential

namespace VerifiedRisch.CTower

/-- The roots of the field of constants for the constants `es`. -/
def cfRoots (es : List CExpr) : List RStep := rootsFor (es.map piNorm)

/-- **The field of constants for the constants `es`**: the tower over the field of their roots. -/
def cfTower (es : List CExpr) : Tower (RC (cfRoots es).length) := towerR (cfRoots es) (es.map piNorm)

/-- The codes of its elements. -/
abbrev CFCode (es : List CExpr) : Type := PT (RC (cfRoots es).length) (cfTower es).r

/-- **Its operations**, for the integrator. -/
abbrev cfOps (es : List CExpr) : RischOps (CFCode es) := ops (cfTower es).P (cfTower es).r

/-- **The check** that the field of constants means what it says. -/
def cfOk (es : List CExpr) : Bool := rcOk (cfRoots es) && (cfTower es).check

/-- **The code of a constant**, or `none` when it can't be placed. -/
def cfCode (es : List CExpr) (e : CExpr) : Option (CFCode es) := (cfTower es).code (piNorm e)

lemma cfOk_spec {es : List CExpr} (h : cfOk es = true) : rcOk (cfRoots es) = true ∧ (cfTower es).check = true := by
  simpa [cfOk] using h

lemma cfSound {es : List CExpr} (h : cfOk es = true) :
    (cfTower es).Sound (rcω (cfRoots es)) (rcModel (cfRoots es) (cfOk_spec h).1).M :=
  soundR _ (cfOk_spec h).1 _ (cfOk_spec h).2

/-- **The field of constants as a level** (`Tower.level`: it factors), assuming Schanuel's conjecture. -/
noncomputable abbrev cfLevel (hS : RTB.Schanuel.Statement) {es : List CExpr} (h : cfOk es = true) : ConstLevel :=
  Tower.level (cfSound h) hS (rcModel (cfRoots es) (cfOk_spec h).1).hfac (rcModel_ok (cfRoots es) (cfOk_spec h).1)

/-- The value of a code: the field's embedding into `ℂ` (`Tower.levelEv`), applied to the code. -/
noncomputable def cfVal (hS : RTB.Schanuel.Statement) {es : List CExpr} (h : cfOk es = true) (c : CFCode es) : ℂ :=
  Tower.V hS (cfSound h) c

/-- **The code of a constant has its value.** -/
theorem cfCode_val (hS : RTB.Schanuel.Statement) {es : List CExpr} (h : cfOk es = true) {e : CExpr}
    {c : CFCode es} (hc : cfCode es e = some c) : cfVal hS h c = e.val := by
  rw [cfVal, ← piNorm_val e]
  exact Tower.code_val hS (cfSound h) (piNorm e) hc

/-- **The zero test on codes is right**: a code is `0` exactly when its value is. -/
theorem cfIsZero_iff (hS : RTB.Schanuel.Statement) {es : List CExpr} (h : cfOk es = true) (c : CFCode es) :
    (cfOps es).O.isZero c = true ↔ cfVal hS h c = 0 :=
  (Tower.V_eq_zero_iff hS (cfSound h) c).symm

/-- A constant is `0` exactly when its code is. -/
theorem cfCode_isZero_iff (hS : RTB.Schanuel.Statement) {es : List CExpr} (h : cfOk es = true) {e : CExpr}
    {c : CFCode es} (hc : cfCode es e = some c) : (cfOps es).O.isZero c = true ↔ e.val = 0 := by
  rw [cfIsZero_iff hS h, cfCode_val hS h hc]

/-! ### Rational functions of `x` with constants written as expressions -/

/-- A rational function of `x`: the coefficients of its numerator and denominator, lowest first. -/
structure XRat where
  num : List CExpr
  den : List CExpr

/-- Its constants. -/
def XRat.consts (f : XRat) : List CExpr := f.num ++ f.den

/-- The codes of a list of constants. -/
def cfCodes (es : List CExpr) : List CExpr → Option (List (CFCode es))
  | [] => some []
  | e :: l => do
    let c ← cfCode es e
    let cs ← cfCodes es l
    return c :: cs

lemma cfCodes_val (hS : RTB.Schanuel.Statement) {es : List CExpr} (h : cfOk es = true) :
    ∀ {l : List CExpr} {cs : List (CFCode es)}, cfCodes es l = some cs →
      List.Forall₂ (fun c e ↦ cfVal hS h c = e.val) cs l
  | [], cs, hc => by cases hc; exact .nil
  | e :: l, cs, hc => by
    simp only [cfCodes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨c, hc1, cs', hc2, rfl⟩ := hc
    exact .cons (cfCode_val hS h hc1) (cfCodes_val hS h hc2)

/-- The code of `f` in `C(x)`, `C` the field of constants read off `f`. -/
def XRat.code (f : XRat) : Option (GFrac (CFCode f.consts)) := do
  let n ← cfCodes f.consts f.num
  let d ← cfCodes f.consts f.den
  return (n, d)

/-- **`∫ f dx`** over `C(x)`, `C` the field of constants read off `f`; `none` when a constant can't be
placed or the check fails. -/
def XRat.integrate (f : XRat) : Option (IntResult (GFrac (CFCode f.consts))) :=
  if cfOk f.consts then f.code.map (xOps (cfOps f.consts)).integrate else none

/-- **The answer is right**, assuming Schanuel's conjecture: over the field of constants read off `f`, with
the coefficients of `f`'s code sent to the values of `f`'s coefficients, the answer meets the
specification of an integral (for `.elem g logs`, `g + Σ c log v` is an antiderivative; for `.nonElem`,
there is no elementary one). -/
theorem XRat.integrate_spec (hS : RTB.Schanuel.Statement) {f : XRat} {r : IntResult (GFrac (CFCode f.consts))}
    (hr : f.integrate = some r) :
    ∃ (h : cfOk f.consts = true) (F : GFrac (CFCode f.consts)), f.code = some F ∧
      List.Forall₂ (fun c e ↦ cfVal hS h c = e.val) F.1 f.num ∧
      List.Forall₂ (fun c e ↦ cfVal hS h c = e.val) F.2 f.den ∧
      letI := ratFuncOfDeriv (GPoly.toPoly (cfLevel hS h).R.M (xW (cfOps f.consts).O))
      IntSpec (GFrac.sem (cfLevel hS h).R.M)
        (GPoly.toPoly (CField.nmonomial (cfLevel hS h).R.M (xW (cfOps f.consts).O)))
        (GFrac.sem (cfLevel hS h).R.M F) r := by
  unfold XRat.integrate at hr
  split_ifs at hr with h
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.1 hr
  refine ⟨h, F, hF, ?_, ?_, xOps_integrate_spec (cfLevel hS h).R (cfLevel hS h).const F⟩
  all_goals
    simp only [XRat.code, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hF
    obtain ⟨n, hn, d, hd, rfl⟩ := hF
  · exact cfCodes_val hS h hn
  · exact cfCodes_val hS h hd

end VerifiedRisch.CTower
