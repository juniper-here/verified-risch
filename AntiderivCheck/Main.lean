import AntiderivCheck.Plan

/-!
# The antiderivative checker

`check F f` is a computable test. If it returns `true`, then `F` has derivative `f` at every
real `x` where `F` and `f` are good (`Expr.Good`: divisors and `log` arguments nonzero, root
arguments positive, arguments of table functions in their domain). This is `hasDerivAt_of_check`.

The test differentiates `F` symbolically and rewrites `F′` and `f` (`Expr.rw`) so that equal functions get the same atoms:
common arguments for `exp`, `sin` and `cos`, independent arguments for `log`, one index for the roots of a radicand. It writes
`F′ − f` as a quotient of polynomials in the atoms, uses `r ^ q = u` for each root and `cos² = 1 - sin²`, and checks that the
numerator is zero. It is sound for every input. It is not complete: it answers `false` when `F′ − f` is zero only through a relation
it does not find, such as an addition theorem for `arctan`, a nested root that is a power in the field below, or `exp (log a) = a` when
`a` is not known to be positive (`Cfg.pos`).
-/

namespace AntiderivCheck

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

/-- Is `a = b`? Both are rewritten with the choices `g` and compared; `fuel` bounds the last passes of the zero test. -/
def checkEq (g : Cfg) (a b : Expr) (fuel : ℕ := 4) (lim : ℕ := 0) : Bool := eqv (rw g.close a) (rw g.close b) fuel lim

/-- Does `F` have derivative `f`? -/
def checkWith (g : Cfg) (F f : Expr) (fuel : ℕ := 4) : Bool := checkEq g (D F) f fuel

/-- `checkWith` without positivity assumptions, the other choices made by `plan`: first without relations between logs, which
take time and are needed only where a log is multiplied by a function. -/
def check (F f : Expr) (fuel : ℕ := 4) : Bool :=
  checkWith { plan [] F f false with pos := [] } F f fuel || checkWith { plan [] F f true with pos := [] } F f fuel

theorem eval_eq_of_checkEq {g : Cfg} {a b : Expr} {fuel lim : ℕ} (h : checkEq g a b fuel lim = true) {x : ℝ} (hP : PosOK g x)
    (ha : Good a x) (hb : Good b x) : eval a x = eval b x := by
  obtain ⟨g₁, r₁⟩ := rw_sound g.close a x hP.close ha
  obtain ⟨g₂, r₂⟩ := rw_sound g.close b x hP.close hb
  rw [← r₁, eqv_sound h g₁ g₂, r₂]

/-- **Soundness.** If `checkWith g F f` succeeds, `F′ = f` wherever `F` and `f` are good and the expressions of
`g.pos` are positive. -/
theorem hasDerivAt_of_checkWith {g : Cfg} {F f : Expr} {fuel : ℕ} (h : checkWith g F f fuel = true) {x : ℝ}
    (hP : PosOK g x) (hF : Good F x) (hf : Good f x) : HasDerivAt (fun y => eval F y) (eval f x) x :=
  eval_eq_of_checkEq h hP (good_D F x hF) hf ▸ hasDerivAt_D F x hF

/-- **Soundness**, default choices. If `check F f` succeeds, `F′ = f` wherever `F` and `f` are good. -/
theorem hasDerivAt_of_check {F f : Expr} {fuel : ℕ} (h : check F f fuel = true) {x : ℝ}
    (hF : Good F x) (hf : Good f x) : HasDerivAt (fun y => eval F y) (eval f x) x :=
  (Bool.or_eq_true _ _ ▸ h).elim (hasDerivAt_of_checkWith · (by simp [PosOK]) hF hf)
    (hasDerivAt_of_checkWith · (by simp [PosOK]) hF hf)

end AntiderivCheck
