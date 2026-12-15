import VerifiedRisch.R2Code
import RischTragerBronstein.Rational.SquarefreePart
import RischTragerBronstein.Computable.GBezout
import Mathlib.RingTheory.Radical.Basic

/-!
# Round 2: the prime to work at (milestone 2, step 4a)

`sqf_spec`: for `D ≠ 0`, the code's `p = D / gcd (D, D′)` is nonzero and squarefree, and `D`
divides a power of `p`. So `K[t] ⧸ (p)` is reduced (`isReduced_quot`), and `p`-maximal orders
contain everything that `D` puts into them.
-/

open Polynomial UniqueFactorizationMonoid

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)

/-- **The squarefree part.** -/
theorem sqf_spec (D : GPoly α) (hD : toPoly M D ≠ 0) :
    toPoly M (GPoly.div O D (GPoly.gcd O D (derivX O D))) ≠ 0 ∧
      Squarefree (toPoly M (GPoly.div O D (GPoly.gcd O D (derivX O D)))) ∧
      ∃ s, toPoly M D ∣ toPoly M (GPoly.div O D (GPoly.gcd O D (derivX O D))) ^ s := by
  classical
  set G := GPoly.gcd O D (derivX O D)
  set Q := GPoly.div O D G
  have hGP : toPoly M G ∣ toPoly M D := by
    rw [toPoly_gcd]; exact (egcd_dvd M D (derivX O D)).1
  have hGP' : toPoly M G ∣ derivative (toPoly M D) := by
    rw [toPoly_gcd, ← toPoly_derivX]; exact (egcd_dvd M D (derivX O D)).2
  have hG0 : toPoly M G ≠ 0 := fun h0 ↦ hD (by simpa [h0] using hGP)
  have hPQ := div_mul_of_dvd M D G hG0 hGP
  change toPoly M D = toPoly M Q * _ at hPQ
  have hQ0 : toPoly M Q ≠ 0 := fun h0 ↦ hD (by rw [hPQ, h0, zero_mul])
  refine ⟨hQ0, Differential.squarefree_of_gcd_derivative hD (by rw [hPQ]; ring) hGP'
    fun q h1 h2 ↦ by
      rw [toPoly_gcd]; exact dvd_egcd M D (derivX O D) h1 (by rwa [toPoly_derivX]), ?_⟩
  rw [exists_dvd_pow_iff_radical_dvd hD, radical_dvd_iff_primeFactors_subset hQ0]
  intro q hq
  rw [mem_primeFactors, mem_normalizedFactors_iff' hD] at hq
  rw [mem_primeFactors, mem_normalizedFactors_iff' hQ0]
  exact ⟨hq.1, hq.2.1, Differential.irreducible_dvd_sqfreePart hD (by rw [hPQ]; ring) hGP'
    hq.1 hq.2.2⟩

lemma isReduced_quot {p : K[X]} (hp : Squarefree p) : IsReduced (K[X] ⧸ Ideal.span {p}) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_iff_span_singleton.mp hp.isRadical)

end VerifiedRisch.R2
