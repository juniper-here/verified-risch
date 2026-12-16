import VerifiedRisch.NewConst
import RischTragerBronstein.Liouville.HermitePrimitive
import RischTragerBronstein.Liouville.HermiteExponential

/-!
# Every place of a new level is normal

If `K(t)` has no new constants, every irreducible `p ∈ K[t]` (other than `t` at an exponential
level) is *normal*: `p ∤ Dp`, where `D` is the derivation of `K[t]`. These are the
places at which Bronstein's pole bound (`R2BoundPlace`) applies directly. The work is RTB's
(`not_dvd_deriv_of_irreducible_primitive`, `dvd_X_of_irreducible_special`); here we only feed
it the "no new polynomial constants" facts that `NoNewConst` gives.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K] [Differential K] [CharZero K]

/-- **Primitive level**: every irreducible polynomial is normal. -/
theorem normal_of_noNewConst_prim (η : K) (h : NoNewConst (C η)) {p : K[X]}
    (hp : Irreducible p) : ¬ p ∣ implicitDeriv (C η) p := by
  let _ : Differential K[X] := polynomialOfDeriv (C η)
  have hη := (noNewConst_prim_iff η).1 h
  exact not_dvd_deriv_of_irreducible_primitive η (fun _ ↦ rfl)
    (fun P hP ↦ const_of_implicitDeriv_eq_zero η hη hP) hp

/-- **Exponential level**: every irreducible polynomial not divisible by `t` is normal. -/
theorem normal_of_noNewConst_exp (η : K) (h : NoNewConst (C η * X)) {p : K[X]}
    (hp : Irreducible p) (hX : ¬ X ∣ p) : ¬ p ∣ implicitDeriv (C η * X) p := by
  let _ : Differential K[X] := polynomialOfDeriv (C η * X)
  have hη := (noNewConst_exp_iff η).1 h
  have hD : ∀ P : K[X], P′ = implicitDeriv (C η * X) P := fun _ ↦ rfl
  have hconstP := exp_polyConst η hη
  exact fun hsp ↦ hX (dvd_X_of_irreducible_special η hD hconstP hp hsp)

end VerifiedRisch
