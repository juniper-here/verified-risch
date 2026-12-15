import VerifiedRisch.Tower

/-!
# Examples: the complete decision on `ℚ(x)` and one level above

On `ℚ(x)` (`Level.base`, whose procedures are `xOps ratOps`) every answer below is proved
correct by `Level.decide`. One level up, `ℚ(x)(exp x²)` and `ℚ(x)(log x)` use `ktOps`; that
these levels add no new constants (the condition of `Level.ext`) is not proved here.

* `∫ (x² + 1) = x + x³/3`; `∫ dx/(x² + 1)²` is elementary (with a log part, here `atan`);
* `∫ exp x²` is not elementary; `∫ 2x exp x² = exp x²`;
* `∫ dx / log x` is not elementary; `∫ log x = x log x − x`.
-/

namespace VerifiedRisch.Examples

open VerifiedRisch

private def X0 : RischOps (GFrac ℚ) := xOps ratOps

/-- The kind of answer, in words. -/
def answerTag {α : Type} : IntResult α → String
  | .nonElem => "not elementary"
  | .elem _ _ => "elementary"

/-- The rational part of an answer over `ℚ(x)`. -/
def ratPart : IntResult (GFrac ℚ) → Option (GFrac ℚ)
  | .nonElem => none
  | .elem g _ => some g

theorem base_poly : ratPart (X0.integrate ([1, 0, 1], [1])) = some ([0, 1, 0, 1/3], [1]) := by
  native_decide

theorem base_inv_sq : answerTag (X0.integrate ([1], [1, 0, 2, 0, 1])) = "elementary" := by
  native_decide

private def E : RischOps (GFrac (GFrac ℚ)) := ktOps X0 true ([0, 0, 1], [1])
private def L : RischOps (GFrac (GFrac ℚ)) := ktOps X0 false ([0, 1], [1])

theorem exp_sq : answerTag (E.integrate ([X0.O.zero, X0.O.one], [X0.O.one])) = "not elementary" := by
  native_decide

theorem two_x_exp_sq :
    answerTag (E.integrate ([X0.O.zero, ([0, 2], [1])], [X0.O.one])) = "elementary" := by
  native_decide

theorem inv_log : answerTag (L.integrate ([X0.O.one], [X0.O.zero, X0.O.one])) = "not elementary" := by
  native_decide

theorem log_x : answerTag (L.integrate ([X0.O.zero, X0.O.one], [X0.O.one])) = "elementary" := by
  native_decide

end VerifiedRisch.Examples
