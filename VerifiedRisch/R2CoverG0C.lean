import VerifiedRisch.R2CoverInfCode
import VerifiedRisch.R2CoverG0

/-!
# Helpers for the genus-`0` codes

* `oBInf`: the integral basis at infinity (`intBasisT` of the curve at infinity, the integral
  closure of `K[1/t]`);
* `DivCode.of_eq`: a code of a divisor codes every divisor with the same values;
* `exists_prime_X`: some prime of `Ō` contains `t`.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

section Code

variable {α : Type*} (O : COps α) (n : ℕ)

/-- The integral basis at infinity (the integral closure of `K[1/t]`). -/
def oBInf (fs : Row α) : Ord α := (intBasisT O n (infFs O n fs)).getD ([], [])

end Code

/-! ### Divisor codes of equal divisors -/

section Of

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α} [IsDedekindDomain (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]
  {S : Setup M θ k fs} {oW : Ord α} {G : Good M k oW} {Ob : Subalgebra K[X] L}
  {hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW}

/-- A code of `r` codes every divisor with the same values. -/
lemma DivCode.of_eq {r r' : HeightOneSpectrum (integralClosure K[X] L) → ℤ} (h : ∀ w, r w = r' w)
    {I : Idl α} (hc : DivCode S G Ob hO r I) : DivCode S G Ob hO r' I := fun x ↦
  (hc x).trans (forall_congr' fun v ↦ by rw [h v])

end Of

/-! ### A prime over `t = 0` -/

section PrimeX

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] [FaithfulSMul K[X] L]
  {θ : L} {k : ℕ} {fs : Row α} [IsDedekindDomain (integralClosure K[X] L)]

/-- **Some prime of `Ō` contains `t`.** `Ō / t Ō` has a basis of `k + 1 > 0` elements, so `t Ō ≠ Ō`. -/
theorem exists_prime_X (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
    (hO : ∀ x, x ∈ integralClosure K[X] L ↔ x ∈ ordOf M θ k o) :
    ∃ w : HeightOneSpectrum (integralClosure K[X] L), algebraMap K[X] (integralClosure K[X] L) X ∈ w.asIdeal := by
  have hne : idX (integralClosure K[X] L) (0 : K) ≠ ⊤ := by
    intro h
    have : Subsingleton (QX (integralClosure K[X] L) (0 : K)) :=
      (Ideal.Quotient.subsingleton_iff (I := idX _ (0 : K))).2 h
    exact (qxBasis (obasis S G _ hO) (a := (0 : K))).ne_zero ⟨0, Nat.succ_pos k⟩ (Subsingleton.elim _ _)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have hXm : algebraMap K[X] (integralClosure K[X] L) X ∈ m := by
    have := hle (Ideal.subset_span rfl : algebraMap K[X] _ (X - C (0 : K)) ∈ idX _ (0 : K))
    rwa [C_0, sub_zero] at this
  have hX0 : algebraMap K[X] (integralClosure K[X] L) X ≠ 0 := fun h ↦
    X_ne_zero (algebraMap_Bc_injective (L := L) (by rw [h, map_zero]))
  exact ⟨⟨m, hm.isPrime, fun h ↦ hX0 (by rw [← Ideal.mem_bot, ← h]; exact hXm)⟩, hXm⟩

end PrimeX

end VerifiedRisch.R2
