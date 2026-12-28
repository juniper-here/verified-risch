import VerifiedRisch.TowerMap
import VerifiedRisch.RelBasis

/-!
# Examples: logarithms and exponentials that are not new

On `ℚ(x)(log x)`, `t = log x`:

* `log 2x` is `t` and `log x²` is `2 t`, up to a constant;
* `log (x + 1)` is new;
* `exp 2t` is `x²` up to a constant;
* `exp (t/2)` is a proper root: its square is `x` up to a constant.

The rational relations between the derivatives of `t`, `t/2 + x` and `x` modulo logarithmic
derivatives are spanned by `(5, −2, 2)` and `(0, 2, −2)`, that is by `(1, 0, 0)` and `(0, 1, −1)`.

On `ℚ(x)(exp x)`, `exp (x/2)` is a proper root of `exp x`. In the tower with `s = exp (x/2)` in the
place of `exp x`, the old exponential is `s²`, and `exp (x/2)` is in the field.
-/

namespace VerifiedRisch.Examples.Dependent

open VerifiedRisch

private abbrev Q1 := GFrac ℚ
private def x1 : Q1 := ([0, 1], [1])
private def o1 : Q1 := ([1], [1])
private def L : RischOps (GFrac Q1) := ktOps (xOps ratOps) false x1

/-- `a + b t`. -/
private def lin (a b : Q1) : GFrac Q1 := ([a, b], [o1])
private def z1 : Q1 := ([], [1])
private def q1 (q : ℚ) : Q1 := ([q], [1])

/-- `f` and `g` have the same derivative. -/
private def sameDeriv (f g : GFrac Q1) : Bool :=
  L.O.isZero (L.O.add (L.O.deriv f) (L.O.neg (L.O.deriv g)))

/-- `g/f` is a constant. -/
private def sameUpToConst (f g : GFrac Q1) : Bool :=
  !L.O.isZero f && L.O.isZero (L.O.deriv (L.O.mul g (L.O.inv f)))

theorem log_two_x :
    (logIn L (lin ([0, 2], [1]) z1)).any (sameDeriv · (lin z1 o1)) = true := by native_decide

theorem log_sq :
    (logIn L (lin ([0, 0, 1], [1]) z1)).any (sameDeriv · (lin z1 (q1 2))) = true := by
  native_decide

theorem log_succ : (logIn L (lin ([1, 1], [1]) z1)).isNone = true := by native_decide

theorem exp_two_log : (expIn L (lin z1 (q1 2))).any (fun r ↦
    r.1 == 1 && sameUpToConst r.2 (lin ([0, 0, 1], [1]) z1)) = true := by native_decide

theorem exp_half_log : (expIn L (lin z1 (q1 (1 / 2)))).any (fun r ↦
    r.1 == 2 && sameUpToConst r.2 (lin x1 z1)) = true := by native_decide

theorem relations :
    relBasis L ([lin z1 o1, lin x1 (q1 (1 / 2)), lin x1 z1].map L.O.deriv) =
      [[5, -2, 2], [0, 2, -2]] := by native_decide

section Root

private def X0 : RischOps Q1 := xOps ratOps
/-- `ℚ(x)(exp x)`. -/
private def E : RischOps (GFrac Q1) := ktOps X0 true x1
/-- `ℚ(x)(exp (x/2))`. -/
private def S : RischOps (GFrac Q1) := ktOps X0 true (divNat X0.O x1 2)
private def eq (f g : GFrac Q1) : Bool := S.O.isZero (S.O.add f (S.O.neg g))

theorem exp_half : (expIn E (divNat E.O (inclCode X0.O x1) 2)).any (·.1 == 2) = true := by
  native_decide

/-- `exp x ↦ s²`. -/
theorem root_code : eq (extCode S.O (inclCode X0.O) (powCode X0.O 2) (powCode X0.O 1))
    (powCode X0.O 2) = true := by native_decide

theorem exp_half_new : (expIn S (divNat S.O (inclCode X0.O x1) 2)).any (·.1 == 1) = true := by
  native_decide

end Root

end VerifiedRisch.Examples.Dependent
