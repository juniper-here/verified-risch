import VerifiedRisch.R2BoundInf
import VerifiedRisch.OpenGap

/-!
# The degree bound at infinity, primitive levels (an open gap)

At a primitive level `t′ = η` (`η` not a derivative in `K`), a solution `Z` of
`Z′ + (fa/fq) Z = G` (`fq` monic) with `t^{-wg} G` integral at infinity has `t^{-N} Z` integral at
infinity, for `N ≥ wg + 1` and `N ≥ −r` whenever `a = r η − v′` with `r ∈ ℚ`, `v ∈ K`, where `a` is
the coefficient of `t⁻¹` in `fa/fq` at infinity (Bronstein 1990, Prop. 3.5). With `z = 1/t`,
`z′ = −η z²`, so infinity is not a place of the same kind as `t = 0` and the bound at `t` does not
apply. The planned proof: at a place `v` over `z = 0` with ramification `e`, a pole of order `m`
cancels only if the trace over `K` of the leading coefficient's relation gives
`a = (m/e) η − w′` with `w ∈ K`, through norms over `K[ε]/ε²` on `O_v/z²O_v`.

`PrimInfBound` is that statement, for `L` algebraic over `K(t)` (without that it fails: a new
transcendental constant `u` solves `u′ = 0` and is not integral at infinity); `intInf_prim`
assumes it as the open gap `PrimInf`.
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable (K : Type*) [Field K] [Differential K] [CharZero K] (L : Type*) [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]

/-- The coefficient of `t⁻¹` in `fa / fq` at infinity, for `fq` monic. -/
noncomputable def coefM1Inf (fa fq : K[X]) : K := (fa %ₘ fq).coeff (fq.natDegree - 1)

/-- `L` is algebraic over `K[X]` when it is the fraction field of its integral closure. -/
lemma isAlgebraic_of_isFractionRing [IsFractionRing (integralClosure K[X] L) L] :
    Algebra.IsAlgebraic K[X] L := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure K[X] L) z
  rw [div_eq_mul_inv]
  exact (a.2.isAlgebraic).mul (b.2.isAlgebraic.inv)

/-- **The degree bound at infinity at a primitive level** (Bronstein 1990, Prop. 3.5), stated for
the open gap `PrimInf`, for `L` algebraic over `K[X]`. -/
def PrimInfBound : Prop :=
  Algebra.IsAlgebraic K[X] L → ∀ (η : K),
    (∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (C η) p)) →
    (∀ y : K, y′ ≠ η) →
    ∀ (fa fq : K[X]), fq.Monic → ∀ (wg N : ℕ), wg + 1 ≤ N →
    (∀ (r : ℚ) (v : K), coefM1Inf K fa fq = (r : K) * η - v′ → -r ≤ N) →
    ∀ (Z G : L), Z′ + algebraMap K[X] L fa / algebraMap K[X] L fq * Z = G →
      IntInf K L (zMap K L X ^ wg * G) → IntInf K L (zMap K L X ^ N * Z)

variable {K L}

/-- The degree bound at infinity at a primitive level, assuming the open gap `PrimInf`. -/
theorem intInf_prim (hgap : OpenGap "PrimInf" (PrimInfBound K L))
    (halg : Algebra.IsAlgebraic K[X] L) (η : K)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (C η) p))
    (hη : ∀ y : K, y′ ≠ η) {fa fq : K[X]} (hfq : fq.Monic) (wg N : ℕ) (hN : wg + 1 ≤ N)
    (hc : ∀ (r : ℚ) (v : K), coefM1Inf K fa fq = (r : K) * η - v′ → -r ≤ N)
    {Z G : L} (hZG : Z′ + algebraMap K[X] L fa / algebraMap K[X] L fq * Z = G)
    (hG : IntInf K L (zMap K L X ^ wg * G)) : IntInf K L (zMap K L X ^ N * Z) :=
  hgap.out halg η hD hη fa fq hfq wg N hN hc Z G hZG hG

end VerifiedRisch.R2
