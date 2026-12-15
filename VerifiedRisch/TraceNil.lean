import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Traces of powers and nilpotence in characteristic zero (milestone 2, step 4d)

**`isNilpotent_of_trace_pow`**: over a field of characteristic zero, an endomorphism of a
finite-dimensional space whose powers `fᵏ` (`k ≥ 1`) all have trace zero is nilpotent. This is
what makes the kernel of the trace form the radical in Trager's algorithm.

Proof, without eigenvalues: write the characteristic polynomial as `Xᵐ h` with `h(0) ≠ 0`.
If `m = 0`, the trace of Cayley–Hamilton gives `h(0) · dim V = 0`, so `V = 0`. Otherwise
`u Xᵐ + v h = 1`, and `e = u(f) fᵐ` is an idempotent with trace zero (a combination of traces
of positive powers), so `e = 0`; then `h(f)` is invertible and `fᵐ = 0`.
-/

open Polynomial LinearMap Module

namespace VerifiedRisch.TraceNil

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [CharZero K] [FiniteDimensional K V] in
/-- The trace of `P(f)` from the traces of the powers of `f`. -/
lemma trace_aeval (f : V →ₗ[K] V) (P : K[X]) :
    trace K V (aeval f P) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * trace K V (f ^ k) := by
  rw [aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- **Traces of positive powers all zero implies nilpotent** (characteristic zero). -/
theorem isNilpotent_of_trace_pow (f : V →ₗ[K] V)
    (h : ∀ k, 1 ≤ k → trace K V (f ^ k) = 0) : IsNilpotent f := by
  set χ := f.charpoly
  have hχ : χ ≠ 0 := f.charpoly_monic.ne_zero
  obtain ⟨hq, hχq, hX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ hχ 0
  set m := rootMultiplicity 0 χ
  simp only [map_zero, sub_zero] at hχq hX
  have hCH : aeval f χ = 0 := aeval_self_charpoly f
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have htr : trace K V (aeval f χ) = 0 := by rw [hCH, map_zero]
    rw [trace_aeval, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ ↦ by
      rw [h (k + 1) (by omega), mul_zero], zero_add, pow_zero, trace_one] at htr
    have hc : χ.coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero]
      intro h0
      exact hχ ((rootMultiplicity_eq_zero_iff.1 hm) h0)
    have hd : finrank K V = 0 := by
      have := (mul_eq_zero.1 htr).resolve_left hc
      exact_mod_cast this
    have : Subsingleton V := finrank_zero_iff.1 hd
    exact ⟨1, Subsingleton.elim _ _⟩
  · have hcop : IsCoprime (X ^ m) hq :=
      ((irreducible_X.coprime_iff_not_dvd).2 hX).pow_left
    obtain ⟨u, v, huv⟩ := hcop
    set e := aeval f (u * X ^ m)
    have he_def : e = aeval f (u * X ^ m) := rfl
    have hve : aeval f (v * hq) = 1 - e := by
      have := congrArg (aeval f) huv
      rw [map_add, map_one, ← he_def] at this
      rw [← this, add_sub_cancel_left]
    have he : IsIdempotentElem e := by
      show e * e = e
      have : e * (1 - e) = 0 := by
        rw [← hve, he_def, ← map_mul,
          show u * X ^ m * (v * hq) = u * v * (X ^ m * hq) by ring, ← hχq, map_mul, hCH, mul_zero]
      rw [mul_sub, mul_one, sub_eq_zero] at this
      exact this.symm
    have htr : trace K V e = 0 := by
      rw [he_def, trace_aeval]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases Nat.lt_or_ge k m with hk | hk
      · rw [coeff_mul_X_pow']; simp [show ¬ m ≤ k by omega]
      · rw [h k (by omega), mul_zero]
    have he0 : e = 0 := he.eq_zero_of_trace_eq_zero htr
    rw [he0, sub_zero] at hve
    refine ⟨m, ?_⟩
    calc f ^ m = f ^ m * aeval f (v * hq) := by rw [hve, mul_one]
      _ = aeval f (X ^ m * (v * hq)) := by rw [map_mul (aeval f) (X ^ m), map_pow, aeval_X]
      _ = aeval f (v * χ) := by rw [hχq, show X ^ m * (v * hq) = v * (X ^ m * hq) by ring]
      _ = 0 := by rw [map_mul, hCH, mul_zero]

end VerifiedRisch.TraceNil
