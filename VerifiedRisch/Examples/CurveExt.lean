import VerifiedRisch.R2Ext

/-!
# The curve integrator with residues outside `ℚ`, on `y² = x³ + 1`

`curveIntQ` finds the residue polynomial over `ℚ`, a number field `ℚ[γ]/(M)` where it splits, and
runs the integrator there; the answer is checked by differentiation (`curveCheckS`; by
`curveCheckS_sound`, `true` means the answer is an antiderivative). Each example records
`(M, number of log terms, check)`.

* `∫ dx/(x² − 2) = c log((x − √2)/(x + √2))` with `c = ±1/(2√2)`: `M = 1 − 8γ²`;
* `∫ dx/(x² + 1)`, with residues `±i/2`: `M = 1 + 4γ²`;
* `∫ 3x² dx/((x³ − 1) y) = (1/√2) log((y − √2)/(y + √2))`, a log of a function on the curve
  itself: `M = 1 − 2γ²`;
* `∫ dx/(x³ − 2)`: the residues `1/(3 ∛4)` and their conjugates need a field of degree 6.

`∫ dx/(x⁴ − 2)` needs a field of degree 8, and the root finder runs out of memory there
(Kronecker factoring of a degree-8 norm); faster factoring is for later.

These are computations checked with `native_decide`.
-/

namespace VerifiedRisch.Examples.CurveExt

open VerifiedRisch.R2 VerifiedRisch.Ech

/-- `y² − (x³ + 1)`. -/
private def fs : Row ℚ := [[-1, 0, 0, -1], []]

/-- `(M, number of log terms, check)`, with `x = 2 + 1/u` for infinity. -/
private def found (f : El ℚ) : Option (CPoly ℚ × ℕ × Bool) :=
  (curveIntQ 2 fs 2 10 f).map fun s ↦ (s.1.1, s.2.1.2.length, s.2.2)

theorem ext_sqrt2 : found ([-2, 0, 1], [[1], []]) = some ([1, 0, -8], 1, true) := by
  native_decide

theorem ext_i : found ([1, 0, 1], [[1], []]) = some ([1, 0, 4], 1, true) := by native_decide

theorem ext_curve :
    found ([-1, 0, 0, 0, 0, 0, 1], [[], [0, 0, 3]]) = some ([1, 0, -2], 1, true) := by
  native_decide

theorem ext_cbrt : found ([-2, 0, 0, 1], [[1], []]) =
    some ([-1, 0, 0, 0, 0, 0, -432], 2, true) := by
  native_decide

end VerifiedRisch.Examples.CurveExt
