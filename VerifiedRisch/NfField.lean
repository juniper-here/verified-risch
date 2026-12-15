import VerifiedRisch.NfRat
import VerifiedRisch.ConstField
import VerifiedRisch.Tower

/-!
# The base field `ℚ(θ)` and towers over `ℚ(θ)(x)` (step 1.3)

`NF f = ℚ[y]/(f)` with the zero derivation is a field of constants, so `constRischField` makes
it a `RischField` from three operations: rational null spaces (`nfRatNull`) and rational roots
(`nfRatRoots`) through rational coordinates, and roots in `NF f` by Trager's method
(`nfRoots`). `Level.baseNf f` is then `ℚ(θ)(x)` with `x′ = 1`, and `Level.ext` builds exp/log
towers over it, with the same complete decision (`Level.decide`) as over `ℚ(x)`.
-/

open Polynomial CPoly Differential

namespace VerifiedRisch.Nf

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

/-- The zero derivation on `NF f`. Scoped, so that it cannot clash with another choice. -/
scoped instance nfDifferential : Differential (NFK.NF f) := ⟨0⟩

lemma nf_deriv (a : NFK.NF f) : a′ = 0 := rfl

/-- **The procedures over `ℚ(θ)`.** -/
def nfOps : RischOps (NFK.NF f) := constOps (nfRatNull f) (nfRatRoots f) (nfRoots f)

/-- **`ℚ(θ)` is a `RischField`.** -/
def nfRischField : RischField (NFK.NF f) (nfOps f) :=
  constRischField (nf_deriv f) (nfRatNull f) (nfRatRoots f) (nfRoots f) (nfRatNull_spec f)
    (nfRatRoots_spec f) (nfRoots_spec f)

end VerifiedRisch.Nf

namespace VerifiedRisch

open Nf in
/-- The base level `ℚ(θ)(x)`, `x′ = 1`, for `θ` a root of the irreducible `f`. -/
noncomputable def Level.baseNf (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] : Level where
  α := GFrac (NFK.NF f)
  K := RatFunc (NFK.NF f)
  diff := ratFuncOfDeriv (GPoly.toPoly (nfRischField f).M (xW (nfOps f).O))
  P := xOps (nfOps f)
  R := xField (nfRischField f) (nf_deriv f) trivial

end VerifiedRisch
