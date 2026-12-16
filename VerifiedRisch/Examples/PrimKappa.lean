import VerifiedRisch.NfField
import VerifiedRisch.R2InfRde

/-!
# `κ(a)` at a primitive level over `ℚ(√2)(x)`

`primK B η a` is the rational `c` with `a = c η − v′` for some `v ∈ ℚ(√2)(x)`, where `η = 1/x`
(the level `t = log x`). It reads `c` off the constant solutions of `prde 0 [a, η]`.

* `a = 1/x − √2 = η − (√2 x)′`: `c = 1`. Here `v = √2 x` needs the irrational constant `√2`, so
  the constant solutions have no rational basis vector; an earlier version searched only rational
  ones and missed `c`.
* `a = √2/x`: `c = √2` is not rational, so there is no answer (no bound from `κ` is needed).
* `a = −5/(2x) − 1 = −5/2 η − x′`: `c = −5/2`.

These are computations checked with `native_decide`.
-/

namespace VerifiedRisch.Examples.PrimKappa

open VerifiedRisch CPoly Polynomial VerifiedRisch.R2

private def f2 : CPoly ℚ := [-2, 0, 1]
private instance : Fact (Irreducible (toPoly f2)) := ⟨Kron.irredQ_sound f2 (by decide +kernel)⟩

private def B : RischOps (GFrac (NFK.NF f2)) := xOps (Nf.nfOps f2)
private def θ : NFK.NF f2 := Nf.theta f2

/-- `(log x)′ = 1/x`. -/
private def η : GFrac (NFK.NF f2) := ([1], [0, 1])

theorem kappa_irr_v : primK B η ([1, -θ], [0, 1]) = some 1 := by native_decide

theorem kappa_irr_c : primK B η ([θ], [0, 1]) = none := by native_decide

theorem kappa_rat : primK B η ([-5/2, -1], [0, 1]) = some (-5/2) := by native_decide

end VerifiedRisch.Examples.PrimKappa
