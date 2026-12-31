import VerifiedRisch.R2CoverPrime

/-!
# Enumerating the places over the roots of `e`

* `rootsOf fac e`: the roots in `K` of `e`, read off its monic factors `X + c` (each once);
* `CodesP F v`: `F` is a prime ideal code of the place `v`; such a place is unique
  (`CodesP.unique`).
-/

open Polynomial IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

section Code

variable {α : Type*} (O : COps α) (n : ℕ)

/-- Whether `q` is `X + q(0)`. -/
def isLin (q : GPoly α) : Bool := GPoly.isZero O (GPoly.sub O q [q.getD 0 O.zero, O.one])

/-- **The roots of `e` in `K`**: `−q(0)` for the factors `q = X + q(0)` of `e`. -/
def rootsOf (fac : GPoly α → List (GPoly α)) (e : GPoly α) : List α :=
  ((ResF.dedupP O (fac e)).filter (isLin O)).map fun q ↦ O.neg (q.getD 0 O.zero)

end Code

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] [FaithfulSMul K[X] L]
  {θ : L} {k : ℕ} {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (hO : ∀ x, x ∈ integralClosure K[X] L ↔ x ∈ ordOf M θ k o)
  [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]

local notation "Bc" => integralClosure K[X] L

/-- `F` is a prime ideal code of `v`. -/
def CodesP (F : Idl α) (v : HeightOneSpectrum Bc) : Prop :=
  ∀ x, x ∈ fracI M S G Bc hO F ↔ x ∈ Bc ∧ v.valuation L x < 1

lemma CodesP.unique {F : Idl α} {v v' : HeightOneSpectrum Bc} (h : CodesP S G hO F v)
    (h' : CodesP S G hO F v') : v = v' :=
  hs_eq_of_lt_one fun x ↦ (h x).symm.trans (h' x)

variable {fac : GPoly α → List (GPoly α)}

end VerifiedRisch.R2
