import VerifiedRisch.ParLevel
import VerifiedRisch.ParamField

/-!
# Examples with a parameter

The constants are `ℚ(a)`, `a` an indeterminate (`paramField`).

* The roots in `ℚ(a)` of `z² − a²`, and of `a z² − (a² + 1) z + a` (they are `a` and `1/a`);
  `z² − a` has none.
* On `ℚ(a)(x)(exp (a x))`: `∫ e^(a x)` is elementary, `∫ e^(a x)/x` is not, and
  `∫ (e^(a x)/x² − d e^(a x)/x)` is elementary for `d = a`.
-/

namespace VerifiedRisch.Examples.Params

open VerifiedRisch

private abbrev Qa := GFrac ℚ
private def C : RischOps Qa := paramOps ratOps

/-- `n / d` in `ℚ(a)`. -/
private def c (n : List ℚ) (d : List ℚ := [1]) : Qa := (n, d)

/-- The two lists have the same elements. -/
private def sameElems (l m : List Qa) : Bool :=
  let eq := fun u v ↦ C.O.isZero (C.O.add u (C.O.neg v))
  l.all (fun u ↦ m.any (eq u)) && m.all fun u ↦ l.any (eq u)

theorem roots_sq :
    sameElems (C.cRoots [c [0, 0, -1], c [], c [1]]) [c [0, 1], c [0, -1]] = true := by
  native_decide

theorem roots_inv : sameElems (C.cRoots [c [0, 1], c [-1, 0, -1], c [0, 1]])
    [c [0, 1], c [1] [0, 1]] = true := by
  native_decide

theorem roots_none : (C.cRoots [c [0, -1], c [], c [1]]).isEmpty = true := by native_decide

private abbrev Kx := GFrac Qa
private def X : RischOps Kx := xOps C

/-- `a x`. -/
private def ax : Kx := ([c [], c [0, 1]], [c [1]])
private def E : RischOps (GFrac Kx) := ktOps X true ax

/-- `q t`, `t = e^(a x)`. -/
private def tm (q : Kx) : GFrac Kx := ([([], [c [1]]), q], [([c [1]], [c [1]])])

/-- `1 / xⁿ`. -/
private def xinv (n : ℕ) : Kx := ([c [1]], List.replicate n (c []) ++ [c [1]])

private def isElem {α : Type} : IntResult α → Bool
  | .nonElem => false
  | .elem _ _ => true

theorem new_exp : newLevelOk X true ax = true := by native_decide

theorem int_exp : isElem (E.integrate (tm (xinv 0))) = true := by native_decide

theorem int_exp_div : isElem (E.integrate (tm (xinv 1))) = false := by native_decide

/-- The constant `d` is `a`. -/
theorem exp_div_sq : (match elemModCode E (ktPe X (xPe C) true ax) (tm (xinv 2)) [tm (xinv 1)] with
    | some ([d], _) =>
      E.O.isZero (E.O.add d (E.O.neg ([([c [0, 1]], [c [1]])], [([c [1]], [c [1]])])))
    | _ => false) = true := by
  native_decide

end VerifiedRisch.Examples.Params
