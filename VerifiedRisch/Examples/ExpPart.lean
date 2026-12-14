import VerifiedRisch.ExpPart

/-!
# Example: one exponential step over `ℚ(t)`, `t′ = t` (so `t = eˣ`)

`(t + 1) / (t (t − 1))` splits as `2 / (t − 1) − 1 / t`. The normal part gives the log part
`Σ_{β = 1} 2 log(t − β)` (with the trace term `−2 log t = −2x`, from `θ = t`), and the Laurent
remainder `−1 / t` is left for the Risch-differential-equation steps.
-/

namespace VerifiedRisch.Examples

open VerifiedRisch

private def Oq : COps ℚ := COps.ofDecidableField ℚ

/-- `expNormalPart` at `t′ = t`, `θ = t`, printed as `g, q, v, k, s, r`. -/
def runExpQ (A D : List ℚ) : String :=
  match expNormalPart Oq [0, 1] A D ([0, 1], [1]) with
  | none => "an internal check failed"
  | some none => "a residue is not constant"
  | some (some (g, logs, q, v, k)) =>
    s!"g = {g.1}/{g.2}, q = {q}, v = {v}, k = {k}, " ++
      s!"s = {logs.head?.map fun l ↦ (LogTerm.R l).map fun c : GFrac ℚ ↦ c.1}, " ++
      s!"r = {logs.head?.map fun l ↦ (LogTerm.C l).map fun c : GFrac ℚ ↦ c.1}"

theorem expNormalPart_example : runExpQ [1, 1] [0, -1, 1] =
    "g = []/[1], q = [], v = [-1], k = 1, s = (some [[-1], [1]]), r = (some [[2]])" := by
  native_decide

end VerifiedRisch.Examples
