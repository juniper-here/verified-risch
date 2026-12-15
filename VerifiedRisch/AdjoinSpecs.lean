import VerifiedRisch.AdjoinModel
import VerifiedRisch.AlgRat
import VerifiedRisch.AlgConst

/-!
# The constant procedures for `adjoinVia`

`adjoinVia M Pc p hP` is `algM M Pc` once `p` is replaced by `toPoly Pc`, so the specifications
of `algRatNull`, `algRatRoots`, `algIntRoots` and `algCRoots` hold for it as they are.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α}
  (R : RischField K P) (Pc : GPoly α) (p : K[X]) [Fact (Irreducible p)] [Fact p.Monic]
  (hP : GPoly.toPoly R.M Pc = p)

omit [Fact p.Monic] in
instance adjoinRoot_charZero : CharZero (AdjoinRoot p) :=
  charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot p)).injective

include hP

theorem adjoinVia_ratNull_spec (N : ℕ) (rows : List (List (GPoly α))) :
    RatNullSpec N (rows.map fun ρ ↦ ρ.map (adjoinVia R.M Pc p hP).sem) (algRatNull P Pc N rows) := by
  subst hP
  exact algRatNull_spec R Pc N rows

theorem adjoinVia_ratRoots_spec (q : List (GPoly α)) :
    GPoly.toPoly (adjoinVia R.M Pc p hP) q ≠ 0 →
      ∀ r : ℚ, r ∈ algRatRoots P Pc q ↔
        (GPoly.toPoly (adjoinVia R.M Pc p hP) q).eval (r : AdjoinRoot p) = 0 := by
  subst hP
  exact algRatRoots_spec R Pc q

variable (hconst : ∀ a : AdjoinRoot p, a′ = 0 → a ∈ Set.range (algebraMap K (AdjoinRoot p)))
include hconst

theorem adjoinVia_intRoots_spec (q : List (GPoly α))
    (hc : ∀ a ∈ q, ((adjoinVia R.M Pc p hP).sem a)′ = 0)
    (hq : GPoly.toPoly (adjoinVia R.M Pc p hP) q ≠ 0) (n : ℤ) :
    n ∈ algIntRoots P Pc q ↔ (GPoly.toPoly (adjoinVia R.M Pc p hP) q).eval (n : AdjoinRoot p) = 0 := by
  subst hP
  exact algIntRoots_spec R Pc hconst q hc hq n

theorem adjoinVia_cRoots_spec (q : List (GPoly α))
    (hc : ∀ a ∈ q, ((adjoinVia R.M Pc p hP).sem a)′ = 0)
    (hq : GPoly.toPoly (adjoinVia R.M Pc p hP) q ≠ 0) :
    (∀ u ∈ algCRoots P Pc q, ((adjoinVia R.M Pc p hP).sem u)′ = 0 ∧
        (GPoly.toPoly (adjoinVia R.M Pc p hP) q).eval ((adjoinVia R.M Pc p hP).sem u) = 0) ∧
      ∀ c : AdjoinRoot p, c′ = 0 → (GPoly.toPoly (adjoinVia R.M Pc p hP) q).eval c = 0 →
        ∃ u ∈ algCRoots P Pc q, (adjoinVia R.M Pc p hP).sem u = c := by
  subst hP
  exact algCRoots_spec R Pc hconst q hc hq

end VerifiedRisch
