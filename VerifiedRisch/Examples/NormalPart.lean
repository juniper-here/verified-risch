import VerifiedRisch.NormalPart

/-!
# Examples: one step at the level `ℚ(x)` (`x′ = 1`)

`normalPart` on a few rational functions. The log part is in residue form: `s` and the residue
polynomial `r`, so `∫ = g + Σ_{s(β)=0} r(β) log(x − β)` plus the integral of the polynomial `q`.
-/

namespace VerifiedRisch.Examples

open VerifiedRisch

private def O0 : COps ℚ := COps.ofDecidableField ℚ

/-- Runs one step on `A / D` (coefficient lists, constant term first). -/
def runQx (A D : List ℚ) : String :=
  match normalPart O0 [1] A D ([1], [1]) with
  | none => "an internal check failed"
  | some none => "a residue is not constant"
  | some (some (g, logs, q)) =>
    s!"g = {g.1}/{g.2}, q = {q}, s = {(logs.head?.map (·.R.map (·.1)))}, " ++
      s!"r = {(logs.head?.map (·.C.map (·.1)))}"

/-- `1 / (x² − 2)`: `s = x² − 2`, `r = x / 4`, so `∫ = Σ_{β² = 2} (β/4) log(x − β)`. -/
theorem normalPart_inv_x2_sub_2 : runQx [1] [-2, 0, 1] =
    "g = []/[-2], q = [], s = (some [[-2], [0], [1]]), r = (some [[0], [1/4]])" := by
  native_decide

/-- `x³ / (x² + 1)`: `q = x` and `r = −1/2`, so `∫ = x²/2 − ½ Σ_{β² = −1} log(x − β)`. -/
theorem normalPart_x3_div_x2_add_1 : runQx [0, 0, 0, 1] [1, 0, 1] =
    "g = []/[1], q = [0, 1], s = (some [[1], [0], [1]]), r = (some [[-1/2]])" := by
  native_decide

end VerifiedRisch.Examples
