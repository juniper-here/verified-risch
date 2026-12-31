import AntiderivCheck.Main

/-!
# Examples of the checker

Each `check` is evaluated by the Lean kernel (`decide +kernel`), so the resulting theorem rests on
the kernel and the standard axioms only, not on compiled code.
-/

namespace AntiderivCheck.Examples

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

/-- `√x`. -/
def sx : Expr := root var 2

/-- `exp(√x) / √(√x + 1)`, the integral FriCAS leaves unevaluated. -/
def F₁ : Expr := div (exp sx) (root (add sx (const 1)) 2)

/-- Its integrand, `(2√x + 1) exp(√x) / (4 √x (√x + 1)^(3/2))`. -/
def f₁ : Expr :=
  div (mul (add (mul (const 2) sx) (const 1)) (exp sx))
    (mul (mul (const 4) sx) (pow (root (add sx (const 1)) 2) 3))

example : check F₁ f₁ = true := by decide +kernel

theorem F₁_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => eval F₁ y) (eval f₁ x) x := by
  have h1 : (0 : ℝ) < x ^ (1 / 2 : ℝ) := by positivity
  have h2 : (0 : ℝ) < (x ^ (1 / 2 : ℝ) + 1) ^ (1 / 2 : ℝ) := by positivity
  refine hasDerivAt_of_check (fuel := 4) (by decide +kernel) ?_ ?_
  · simp only [F₁, sx, Good, eval]; norm_num
    exact ⟨hx, ⟨hx, by positivity⟩, h2.ne'⟩
  · simp only [f₁, sx, Good, eval]; norm_num
    exact ⟨hx, ⟨hx, by positivity⟩, h1.ne', h2.ne'⟩

/-- FriCAS's answer once its ODE solver is patched: `(√x − 1) e^√x √(√x + 1) / (x − 1)`. -/
def G₁ : Expr :=
  div (mul (mul (add sx (const (-1))) (exp sx)) (root (add sx (const 1)) 2))
    (add var (const (-1)))

example : check G₁ f₁ = true := by decide +kernel

/-- A wrong answer is not accepted: `exp(√x) / √(√x + 2)` against `f₁`. -/
example : check (div (exp sx) (root (add sx (const 2)) 2)) f₁ = false := by decide +kernel

/-- The `exp` rewrite does not make wrong answers pass: `exp(2x)/2` is not an antiderivative of
`exp(x) exp(x + 1)` (it is off by the factor `e`). -/
example : check (div (exp (mul (const 2) var)) (const 2)) (mul (exp var) (exp (add var (const 1))))
    = false := by decide +kernel

/-- Nor does the `log` rewrite: `log(x)^2 / 2` is not an antiderivative of `log(x^2) / x`. -/
example : check (div (pow (log var) 2) (const 2)) (div (log (pow var 2)) var) = false := by
  decide +kernel

end AntiderivCheck.Examples
