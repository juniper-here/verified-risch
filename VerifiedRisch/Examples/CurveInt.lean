import VerifiedRisch.R2Moeb
import VerifiedRisch.Base

/-!
# The curve integrator on `y² = x³ + 1` over `ℚ`

`curveInt` moves infinity to `x = 1` (`x = 1 + 1/u`), runs Hermite reduction, the log part and the
test that nothing is left on the new curve, and maps the answer back; `curveCheckS` then checks
`f = g′ + Σ c u′/u` by differentiation on the original curve (sound: `curveCheckS_sound`).
Integrands are in the powers of `y`: `(h, [c₀, c₁])` stands for `(c₀ + c₁ y)/h`.

* `∫ 3x²/(2y) dx = y` (a pole at infinity only);
* `∫ dx/(x y) = (1/3) log u`;
* `∫ ((y/x)′ + 1/(x y)) dx = y/x + (1/3) log u`;
* `∫ dx/y` and `∫ (y/(x(x − 2)(x³ + 1))) dx`: `none` (what is left after the log part is not
  zero). That these have no elementary antiderivative is not proved here (step 6e).

These are computations checked with `native_decide`.
-/

namespace VerifiedRisch.Examples.CurveInt

open VerifiedRisch.R2 VerifiedRisch.Ech

private def Qc := COps.ofDecidableField ℚ

/-- `y² − (x³ + 1)`. -/
private def fs : Row ℚ := [[-1, 0, 0, -1], []]

/-- The divisors of `m`, by trial division up to `√m`. -/
private def divs (m : ℕ) : List ℕ :=
  let s := (List.range (Nat.sqrt m + 1)).filter fun d ↦ d ≠ 0 ∧ m % d = 0
  s ++ s.map (m / ·)

/-- Rational roots: the candidates of the rational root test, kept when they are roots. -/
private def crQ (p : List ℚ) : List ℚ :=
  let p := ((p.reverse.dropWhile (· == 0)).reverse).dropWhile (· == 0)
  let den := p.foldl (fun a q ↦ Nat.lcm a q.den) 1
  let z0 : List ℤ := p.map fun q ↦ (q * (den : ℚ)).num
  let g := z0.foldl (fun g a ↦ Nat.gcd g a.natAbs) 0
  let z : List ℤ := z0.map (· / (g : ℤ))
  if p.length ≤ 1 then [0] else
  let c := (divs (z.headD 0).natAbs).flatMap fun a ↦ (divs (z.getLastD 0).natAbs).flatMap
    fun d ↦ [(a : ℚ) / d, -((a : ℚ) / d)]
  0 :: c.filter fun q ↦ VerifiedRisch.evalList p q = 0

private def int (f : El ℚ) := curveInt Qc 2 VerifiedRisch.ratOps.ratNull crQ fs 1 10 f

/-- The answer is found and checked: `(number of log terms, check)`. -/
private def found (f : El ℚ) : Option (ℕ × Bool) :=
  (int f).map fun r ↦ (r.2.length, curveCheckS Qc 2 fs f r)

theorem int_dy : found ([2, 0, 0, 2], [[], [0, 0, 3]]) = some (0, true) := by native_decide

theorem int_dx_xy : found ([0, 1, 0, 0, 1], [[], [1]]) = some (1, true) := by native_decide

theorem int_hermite_log : found ([0, 0, 2, 0, 0, 2], [[], [-2, 2, 0, 1]]) = some (1, true) := by
  native_decide

theorem int_dx_y : found ([1, 0, 0, 1], [[], [1]]) = none := by native_decide

theorem int_four : found ([0, -2, 1, 0, -2, 1], [[], [1]]) = none := by native_decide

end VerifiedRisch.Examples.CurveInt
