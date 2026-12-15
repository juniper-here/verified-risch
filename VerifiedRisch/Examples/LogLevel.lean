import VerifiedRisch.NormMono
import VerifiedRisch.NormalPart

/-!
# Examples at a second level: `ℚ(x)(t)`, `t = log x` (`t′ = 1/x`)

The base `ℚ(x)` is RTB's fraction model (in lowest terms, `COps.nmonomial`) over `ℚ` with `x′ = 1`.

* `∫ dx / log x`: the residue at `t = 0` is `x`, not a constant, so `normalPart` answers "a
  residue is not constant". By `normalPart_nonElem` that answer means "not elementary" once the
  level is known to add no new constants (not proved for this example here).
* `∫ dx / (x log x)`: the residue is `1`, and the answer is `log (log x)`.
-/

namespace VerifiedRisch.Examples

open VerifiedRisch

private def Q0 : COps ℚ := COps.ofDecidableField ℚ
private def Qx : COps (GFrac ℚ) := COps.nmonomial Q0 [1]

/-- `normalPart` at `t = log x`, reported in words. -/
def runLog (A D : GPoly (GFrac ℚ)) : String :=
  match normalPart Qx [([1], [0, 1])] A D ([Qx.one], [Qx.one]) with
  | none => "an internal check failed"
  | some none => "a residue is not constant"
  | some (some _) => "elementary log part"

theorem normalPart_inv_log : runLog [Qx.one] [Qx.zero, Qx.one] = "a residue is not constant" := by
  native_decide

theorem normalPart_inv_x_log :
    runLog [Qx.one] [Qx.zero, ([0, 1], [1])] = "elementary log part" := by
  native_decide

end VerifiedRisch.Examples
