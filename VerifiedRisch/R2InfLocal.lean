import VerifiedRisch.R2InfSetup

/-!
# Integral at infinity is membership in the order at infinity (milestone 2, step 4e)

`intInf_iff`: with `Ob` an order of the curve of `η` that is maximal at `z` (what `infBasis`
returns), `x` is integral at infinity exactly when some `s(z)`, `s(0) ≠ 0`, puts `x` into `Ob`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable {fs : Row α} (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))

include S hsp in
/-- **Integral at infinity** means: put into the order at infinity by some `s(z)`, `s(0) ≠ 0`. -/
theorem intInf_iff {o : Ord α} {Ob : Subalgebra K[X] (AtInf L)}
    (I : Inv M (etaInf K θ (mC (k + 1) fs)) k o Ob) (hP : PMax Ob X) (x : L) :
    IntInf K L x ↔ ∃ s : K[X], s.coeff 0 ≠ 0 ∧ toInf (zMap K L s * x) ∈ Ob := by
  constructor
  · rintro ⟨s, hs, hint⟩
    have hy : IsIntegral K[X] (toInf (zMap K L s * x)) := hint
    have hD := disc_mul_mem (AtInf F) (setupInf M F S) (span_inf M F S hsp) hy
    have hD0 := disc_ne_zero (AtInf F) (setupInf M F S) (span_inf M F S hsp)
    have hadj : Algebra.adjoin K[X] {etaInf K θ (mC (k + 1) fs)} ≤ Ob :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 I.hθ)
    obtain ⟨u, hu, hXu⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hD0 0
    rw [map_zero, sub_zero] at hu hXu
    set a := rootMultiplicity 0 (toPoly M (disc O (k + 1) (infFs O (k + 1) fs)))
    have hmem : algebraMap K[X] (AtInf L) (X ^ a) *
        (algebraMap K[X] (AtInf L) u * toInf (zMap K L s * x)) ∈ Ob := by
      rw [← mul_assoc, ← map_mul, ← hu]
      exact hadj hD
    have hu' := mem_of_pMax hP (dvd_refl (X ^ a)) ((isIntegral_algebraMap).mul hy) hmem
    refine ⟨u * s, ?_, ?_⟩
    · rw [mul_coeff_zero]
      exact mul_ne_zero (fun h ↦ hXu (X_dvd_iff.2 h)) hs
    · convert hu' using 1
      show toInf (zMap K L (u * s) * x) = toInf (zMap K L u * (zMap K L s * x))
      rw [map_mul, mul_assoc]
  · rintro ⟨s, hs, hmem⟩
    exact ⟨s, hs, I.int _ hmem⟩

end VerifiedRisch.R2
