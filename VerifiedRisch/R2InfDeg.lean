import VerifiedRisch.R2InfRing

/-!
# Degrees at infinity (milestone 2, step 6c)

`tE_zpow_mem_infRing_iff`: `t^m` has no pole at infinity exactly when `m ≤ 0`.
`poly_mul_mem_infRing_iff`: for a polynomial `p`, `p t^(-e)` has no pole at infinity exactly when
`p = 0` or `deg p ≤ e`. With a basis normal at infinity with exponents `e_i`, this makes the
elements of an ideal with no pole at infinity the `Σ p_i w_i` with `deg p_i ≤ e_i`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K[X] E] [FaithfulSMul K[X] E]

lemma zMap_mul_tE_pow (N : ℕ) (f : K[X]) (hf : f.natDegree ≤ N) :
    zMap K E f * tE K E ^ N = algebraMap K[X] E (reflect N f) := by
  rw [← reflect_zMap N f hf, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ tE_isUnit, one_pow,
    mul_one]

lemma tE_pow_not_mem {n : ℕ} (hn : 0 < n) : tE K E ^ n ∉ infRing K E := by
  rintro ⟨a, b, hb, h⟩
  set N := max a.natDegree b.natDegree
  have h2 := congrArg (· * tE K E ^ N) h
  simp only [mul_assoc, zMap_mul_tE_pow N b (le_max_right _ _),
    zMap_mul_tE_pow N a (le_max_left _ _)] at h2
  rw [tE, ← map_pow, ← map_mul] at h2
  have h3 := congrArg (fun p ↦ p.coeff (n + N)) (FaithfulSMul.algebraMap_injective K[X] E h2)
  rw [mul_comm, show n + N = N + n by omega, coeff_mul_X_pow, coeff_reflect, revAt_le (le_refl N),
    Nat.sub_self, coeff_reflect] at h3
  rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (p := a)
    (lt_of_le_of_lt (le_max_left a.natDegree b.natDegree) (by omega))] at h3
  exact hb h3

/-- **`t^m` has no pole at infinity exactly when `m ≤ 0`.** -/
lemma tE_zpow_mem_infRing_iff (m : ℤ) : tE K E ^ m ∈ infRing K E ↔ m ≤ 0 := by
  constructor
  · intro h
    by_contra hm
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, by omega⟩
    exact tE_pow_not_mem (n := n) (by omega) (by simpa using h)
  · intro hm
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -n := ⟨(-m).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← Ring.inverse_eq_inv', ← zMap_X]
    exact (infRing K E).pow_mem (zMap_mem_infRing X) n

/-- **A polynomial times `t^(-e)` has no pole at infinity** exactly when it is `0` or has degree
at most `e`. -/
lemma poly_mul_mem_infRing_iff (p : K[X]) (e : ℤ) :
    algebraMap K[X] E p * tE K E ^ (-e) ∈ infRing K E ↔ p = 0 ∨ (p.natDegree : ℤ) ≤ e := by
  by_cases hp : p = 0
  · simp [hp, zero_mem]
  set d := p.natDegree
  have hc : (reflect d p).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.2 hp
  set g := zMap K E (reflect d p)
  have hg0 : g ≠ 0 := zMap_ne_zero (ne_zero_of_coeff hc)
  have hrefl : algebraMap K[X] E p = g * tE K E ^ d := by
    rw [zMap_reflect d p le_rfl]
  have heq : algebraMap K[X] E p * tE K E ^ (-e) = tE K E ^ ((d : ℤ) - e) * g := by
    rw [hrefl, sub_eq_add_neg, zpow_add₀ tE_ne_zero, zpow_natCast]
    ring
  rw [heq, mul_unit_mem_iff hg0 (zMap_mem_infRing _) (inv_zMap_mem_infRing hc),
    tE_zpow_mem_infRing_iff]
  simp only [hp, false_or]
  omega

end VerifiedRisch.R2
