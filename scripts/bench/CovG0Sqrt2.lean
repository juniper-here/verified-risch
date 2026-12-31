import VerifiedRisch.R2CoverG0Step
import VerifiedRisch.FactorRatFast

/-!
# Timing the covering logarithms of `∫ dx/((x² − 2)√(x + 1))` (a benchmark, not part of the library)

Run with `lake env lean scripts/bench/CovG0Sqrt2.lean`. The curve is `y² = x + 1` over `ℚ(x)`, the denominator of the
poles `e = (x + 1)(x² − 2)`. Over `x = ±√2` the residue fields are `ℚ(√(1 ± √2))`, and the residue constants have the
splitting field of degree `8` (`H`, two roots adjoined by `splitH`). Factors over `ℚ` are `facRatZ`'s.

Measured 2026-12-29 in the interpreter: `covFunG0` about 260 s (6 logarithms), giving `H = γ⁸ − 88γ⁶ + 2016γ⁴ − 3008γ² + 1600`.
With Kronecker's search (`facRat`), the squarefree part in `facAlg` not made monic and the primitive element
`Σ bᵢ` in `towerPrim`, the search for `H` did not finish in 20 minutes.
-/

open VerifiedRisch VerifiedRisch.R2 Ech

namespace CovG0Sqrt2

def X0 : ExtOps ℚ := constExt ratOps facRatZ
def Dx : StepData ℚ := xStep ratOps X0 fun _ _ _ _ _ ↦ ([], [])
/-- `y² − (x + 1)`. -/
abbrev Fa : GPoly (GFrac ℚ) := sqrtC (ratOps.O.nmonomial (ktW ratOps.O false ratOps.O.one)) ([1, 1], [1])
abbrev Ga : GPoly ℚ := (closExt ratOps false ratOps.O.one Fa).1
def Fa2 : GPoly (GFrac (GPoly ℚ)) := stepPoly ratOps X0 false ratOps.O.one Dx Fa
def Oa2 : COps (GFrac (GPoly ℚ)) := (ratOps.O.algExt Ga).nmonomial (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga))
def fsa : Row (GPoly ℚ) := scaleRow 2 (algOps ratOps X0 Ga) Oa2 (scaleDen 2 (algOps ratOps X0 Ga) Oa2 Fa2) Fa2
/-- `√(x + 1)/((x + 1)(x² − 2))`. -/
def fa : GPoly (GFrac ℚ) := [([], [1]), ([1], [-2, -2, 1, 1])]
def ea : GPoly (GPoly ℚ) :=
  poleDen (algOps ratOps X0 Ga).O false ((algEl (algOps ratOps X0 Ga) Oa2 Fa2 2 (scaleDen 2 (algOps ratOps X0 Ga) Oa2 Fa2)).toEl (upCode fa))

def main : IO Unit := do
  let t0 ← IO.monoMsNow
  IO.println s!"e = {ea}"
  let r := covFunG0 ratOps X0 Ga 2 fsa ea []
  IO.println s!"H = {r.1}"
  IO.println s!"logarithms: {r.2.length}"
  IO.println s!"{(← IO.monoMsNow) - t0} ms"

end CovG0Sqrt2

#eval CovG0Sqrt2.main
