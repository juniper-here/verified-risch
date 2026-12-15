import VerifiedRisch.NfField
import VerifiedRisch.TowerCheck
import VerifiedRisch.Examples.Tower

/-!
# Examples: towers over `ℚ(√2)(x)`

The base level `ℚ(√2)(x)` (`Level.baseNf`, procedures `xOps (Nf.nfOps f2)`), proved correct by
`Level.decide`. Elements of `ℚ(√2)` print as coefficient lists in `θ = √2`.

* `∫ √2 x = (√2/2) x²`; `∫ dx/(x − √2)` is elementary (a log part);
* checking new levels (`newLevelOk`, exact by `newLevelOk_iff`): `log x` is new over `ℚ(√2)(x)`,
  and over `ℚ(√2)(x)(log x)`, `exp (√2 log x)` (that is `x^√2`) is new while `exp (2 log x)`
  (that is `x²`) is not. The first needs residues outside `ℚ`: `n √2 / x` is never a
  logarithmic derivative, because its residue `n √2` is not an integer.

Integrating over `ℚ(√2)(x)(log x)(x^√2)` is decided too, but the arithmetic is too slow to run
here (the coefficients are never reduced; see PROGRESS.md).
-/

namespace VerifiedRisch.Examples

open VerifiedRisch CPoly Polynomial

private def f2 : CPoly ℚ := [-2, 0, 1]
private instance : Fact (Irreducible (toPoly f2)) := ⟨Kron.irredQ_sound f2 (by decide +kernel)⟩

private def B : RischOps (GFrac (NFK.NF f2)) := xOps (Nf.nfOps f2)
private def θ : NFK.NF f2 := Nf.theta f2

/-- The rational part of an answer over `ℚ(√2)(x)`, as coefficient lists. -/
def nfRatPart : IntResult (GFrac (NFK.NF f2)) → Option (List (List ℚ) × List (List ℚ))
  | .nonElem => none
  | .elem g _ => some (g.1.map (·.1), g.2.map (·.1))

theorem nf_poly : nfRatPart (B.integrate ([0, θ], [1])) = some ([[], [], [0, 1/2]], [[1]]) := by
  native_decide

theorem nf_inv_lin : answerTag (B.integrate ([1], [-θ, 1])) = "elementary" := by native_decide

private def xB : GFrac (NFK.NF f2) := ([0, 1], [1])
private def L : RischOps (GFrac (GFrac (NFK.NF f2))) := ktOps B false xB

theorem nf_new_log_x : newLevelOk B false xB = true := by native_decide

/-- `exp (√2 log x)`, that is `x^√2`, is a new level over `ℚ(√2)(x)(log x)`. -/
theorem nf_new_exp_sqrt2_log :
    newLevelOk L true ([B.O.zero, ([θ], [1])], [B.O.one]) = true := by native_decide

/-- `exp (2 log x)`, that is `x²`, is not. -/
theorem nf_not_new_exp_two_log :
    newLevelOk L true ([B.O.zero, ([2], [1])], [B.O.one]) = false := by native_decide

end VerifiedRisch.Examples
