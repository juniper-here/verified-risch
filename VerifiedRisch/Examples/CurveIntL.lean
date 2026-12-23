import VerifiedRisch.R2IntL
import VerifiedRisch.XField
import VerifiedRisch.Base

/-!
# The integrator on `L = K(t)(θ)` (step 8(a)) on `θ² = t² + 1` over `ℚ(x)`

`integrateL` with no log derivatives proposed (`vs = []`, the log part's hook left empty), so it
answers whether `∫ f ∈ L`. The oracle at infinity is the one of `XLevel.base` (`xOracle` over
`ℚ(x)` with `constR` below). Answers are `(G, c)` with `f = G′` (`G` as `(h, c)`: the
coefficients of `1, θ` over `h`).

* `t = eˣ`: `∫ 3t²θ = (1 + t²)θ`; `∫ −θ/(t³ + t) = θ/t` (the special part `t` is split off
  before Hermite reduction); `∫ θ` is not in `L` (it needs a logarithm), so `none`.
* `t = log x`: `∫ tθ/(x(t² + 1)) = θ`.

These are computations checked with `native_decide`.
-/

namespace VerifiedRisch.Examples.CurveIntL

open VerifiedRisch VerifiedRisch.R2 VerifiedRisch.Ech

private def X0 : RischOps (GFrac ℚ) := xOps ratOps

private def xc (p : List ℚ) : GFrac ℚ := (p, [1])

/-- `θ² = t² + 1`. -/
private def fs : Row (GFrac ℚ) := [[xc [-1], xc [], xc [-1]], []]

/-- The oracle at infinity of `XLevel.base`, for `t′ = η` or `η t`. -/
private def orc (exp : Bool) (η : GFrac ℚ) : ℕ → Row (GFrac ℚ) → R2.Ord (GFrac ℚ) → List ℤ →
    GFrac ℚ → List (List (GFrac ℚ)) → List (List (GFrac ℚ)) × List (List (GFrac ℚ)) :=
  fun n fs o e ↦ xOracle n ratOps X0.O exp η false ratOps.O.one
    (fun n fs o e ↦ constR ratOps.O n false ratOps.O.one fs o e) fs o e

/-- An answer: the denominator `h` and numerators `num` of `G`, and the `cᵢ`. -/
private structure Ans where
  h : List (GFrac ℚ)
  num : List (List (GFrac ℚ))
  cs : List (GFrac ℚ)
deriving DecidableEq

private def plain (r : Option (El (GFrac ℚ) × List (GFrac ℚ))) : Option Ans :=
  r.map fun a ↦ ⟨a.1.1, a.1.2, a.2⟩

private def intExp (f : El (GFrac ℚ)) : Option Ans :=
  plain (integrateL 2 fs X0 (orc true (xc [1])) true (xc [1]) f [])

private def intLog (f : El (GFrac ℚ)) : Option Ans :=
  plain (integrateL 2 fs X0 (orc false ([1], [0, 1])) false ([1], [0, 1]) f [])

/-- `∫ 3t²θ = (1 + t²)θ`, `t = eˣ`. -/
theorem int_3t2 : intExp ([xc [1]], [[], [xc [], xc [], xc [3]]]) =
    some ⟨[xc [1]], [[], [xc [1], xc [], xc [1]]], []⟩ := by
  native_decide

/-- `∫ θ` needs a logarithm: not in `L`. -/
theorem int_theta : intExp ([xc [1]], [[], [xc [1]]]) = none := by
  native_decide

/-- `∫ −θ/(t³ + t) = θ/t`, `t = eˣ`: the special part. -/
theorem int_over_t : intExp ([xc [], xc [1], xc [], xc [1]], [[], [xc [-1]]]) =
    some ⟨[xc [], xc [1]], [[], [xc [1]]], []⟩ := by
  native_decide

/-- `∫ tθ/(x(t² + 1)) = θ`, `t = log x`. -/
theorem int_log : intLog ([xc [1], xc [], xc [1]], [[], [xc [], ([1], [0, 1])]]) =
    some ⟨[xc [1]], [[], [xc [1]]], []⟩ := by
  native_decide

end VerifiedRisch.Examples.CurveIntL
