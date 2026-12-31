import VerifiedRisch.R2CoverG0C
import VerifiedRisch.ExtTower

/-!
# Instances and the genus-`0` check over the finite extensions of `K(t)`

For the curves `K(t)[Z]/(F)` that the integrator of a level with roots works on (`AL M₁ Fc`):

* the integral closures of `K[t]` and of `K[1/t]` in `K(t)[Z]/(F)` are Dedekind domains with
  fraction field `K(t)[Z]/(F)` (resp. its completion at infinity), the latter finite over `K[1/t]`;
* **`G0Check`**: the genus-`0` check on the computed exponents of the curve: `rrLat` on the unit
  ideal has exponents with `Σ (eᵢ + 1) ≥ 1`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

open R2 GPoly Ech Round2

section Insts

variable {α K : Type} [Field K] [Differential K] [CharZero K] [Differential (RatFunc K)] {O : COps (GFrac α)}
  (M : CField (GFrac α) (RatFunc K) O) (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M Fc))]
  [Fact (GPoly.toPoly M Fc).Monic]

/-- The integral closure of `K[t]` in `K(t)[Z]/(F)` is a Dedekind domain. -/
instance : IsDedekindDomain (integralClosure K[X] (AL M Fc)) :=
  (intClosure_insts (K := K) (L := AL M Fc) (RatFunc K)).1

instance : IsFractionRing (integralClosure K[X] (AL M Fc)) (AL M Fc) :=
  (intClosure_insts (K := K) (L := AL M Fc) (RatFunc K)).2.2

/-- The integral closure of `K[1/t]` in `K(t)[Z]/(F)` is a Dedekind domain. -/
instance : IsDedekindDomain (integralClosure K[X] (AtInf (AL M Fc))) :=
  (atInf_inst (K := K) (RatFunc K) (E := AL M Fc)).1

instance : IsFractionRing (integralClosure K[X] (AtInf (AL M Fc))) (AtInf (AL M Fc)) :=
  (atInf_inst (K := K) (RatFunc K) (E := AL M Fc)).2.1

instance : Module.Finite K[X] (integralClosure K[X] (AtInf (AL M Fc))) :=
  (atInf_inst (K := K) (RatFunc K) (E := AL M Fc)).2.2

end Insts

section Alg

variable {α K : Type} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

local notation "tp" => GPoly.toPoly R.M

/-- **The genus-`0` check** on the computed exponents of the curve `fs`: `rrLat` on the unit
ideal has exponents with `Σ (eᵢ + 1) ≥ 1`. -/
def G0Check {β : Type*} (O : COps β) (n : ℕ) (fs : Row β) : Prop :=
  ∃ (oI o : R2.Ord β) (es : List ℤ), infBasis O n fs = some oI ∧
    rrLat O n fs ((intBasisT O n fs).getD ([], [])) oI (idOne O n) = some (o, es) ∧
    1 ≤ ∑ i : Fin n, (es.getD i 0 + 1)

end Alg

end VerifiedRisch
