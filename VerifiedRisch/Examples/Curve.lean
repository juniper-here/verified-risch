import VerifiedRisch.Milestone

/-!
# Examples on the curve `y² = x` over `ℚ`, and one level above

The curve level `curveOps hS habs` (`y = √x`): its shape is checked (`hS`) and it is absolutely
irreducible by Eisenstein's criterion at `x = 0` (`absIrr_of_eisCheck`). Every answer here is
proved correct by `Level.decide` on the curve level and on the exp or log level above it. The
curve integrals use certificates built directly and checked (`autoCertK`, `CurveFirst`); the
exhaustive search is not reached.

* `∫ dx/√x` is elementary (`2 √x`);
* `∫ exp(√x)/√x` is elementary (`2 exp(√x)`), one of DESIGN.md's examples;
* `∫ exp(√x)/x` is not elementary (it is `2 Ei(√x)`);
* `∫ √x / log x` is not elementary.

That the exp and log levels add no new constants (the condition of `Level.ext`) is not proved
here. Measured 2026-12-15 (interpreter): the two exp examples take about two minutes each, the
others a few seconds.
-/

namespace VerifiedRisch.Examples.Curve

open VerifiedRisch CPoly CurveBar Nf

private def f1 : CPoly ℚ := [0, 1]
private instance : Fact (Irreducible (toPoly f1)) := ⟨Kron.irredQ_sound f1 (by decide +kernel)⟩

/-- `y² − x = 0`. -/
private def Csq : Curves.CurveProb (NFC.NF f1) :=
  { Fc := [[0, -1], [], [1]], n := 2, k := 1, A := [], D := [1], pts := [], inf := ⟨1, [], 0⟩ }

private theorem hS : Csq.shapeOK = true := by native_decide
private theorem habs : AbsIrr f1 Csq := absIrr_of_eisCheck hS 0 (by native_decide)

private def N : RischOps (NFK.NF f1) := nfOps f1
private def C : RischOps (GPoly (GFrac (NFK.NF f1))) := curveOps hS habs

/-- `0`, `1`, `1/x` and `x` in `ℚ(x)`. -/
private def zr : GFrac (NFK.NF f1) := ([N.O.zero], [N.O.one])
private def one : GFrac (NFK.NF f1) := ([N.O.one], [N.O.one])
private def ix : GFrac (NFK.NF f1) := ([N.O.one], [N.O.zero, N.O.one])
private def xx : GFrac (NFK.NF f1) := ([N.O.zero, N.O.one], [N.O.one])

/-- The kind of answer, in words. -/
private def tag {α : Type} : IntResult α → String
  | .nonElem => "not elementary"
  | .elem _ _ => "elementary"

/-- `1/√x = y/x`. -/
theorem inv_sqrt : tag (C.integrate [zr, ix]) = "elementary" := by native_decide

/-- `ℚ(x)(√x)(exp √x)`. -/
private def E : RischOps (GFrac (GPoly (GFrac (NFK.NF f1)))) := ktOps C true [zr, one]

/-- `log x` over the curve. -/
private def Lg : RischOps (GFrac (GPoly (GFrac (NFK.NF f1)))) := ktOps C false [xx]

theorem exp_sqrt_div_sqrt :
    tag (E.integrate ([C.O.zero, [zr, ix]], [C.O.one])) = "elementary" := by native_decide

theorem exp_sqrt_div_x :
    tag (E.integrate ([C.O.zero, [ix]], [C.O.one])) = "not elementary" := by native_decide

theorem sqrt_div_log :
    tag (Lg.integrate ([[zr, one]], [C.O.zero, C.O.one])) = "not elementary" := by native_decide

end VerifiedRisch.Examples.Curve
