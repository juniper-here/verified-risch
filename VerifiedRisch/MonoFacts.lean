import RischTragerBronstein.Differential.Monomial
import Mathlib.FieldTheory.Differential.Basic

/-!
# Two consequences of "no new constants"

For `K(t)` with `t′ = w₀ + b t` (`ratFuncOfDeriv (C w₀ + C b X)`) and no new constants:

* `prim_not_deriv`: at a primitive level (`b = 0`), `w₀` is not a derivative in `K`
  (else `t − u` would be a new constant);
* `exp_hom_ne`: at an exponential level (`w₀ = 0`), `z′ + j b z = 0` has no nonzero solution in
  `K` for an integer `j ≠ 0` (else `z tʲ` or `t⁻ʲ / z` would be a new constant).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K] [Differential K]

local notation "φ" => algebraMap K[X] (RatFunc K)

omit [Differential K] in
lemma X_pow_ne_algebraMap (k : ℕ) (hk : k ≠ 0) (c : K) :
    (RatFunc.X : RatFunc K) ^ k ≠ algebraMap K (RatFunc K) c := by
  intro h
  rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C] at h
  have := congrArg natDegree ((IsFractionRing.injective K[X] (RatFunc K)) h)
  simp at this
  exact hk this

/-- **At a primitive level, `w₀` is not a derivative.** -/
theorem prim_not_deriv (w0 : K)
    (hconst : letI := ratFuncOfDeriv (C w0 + C 0 * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K))) (u : K) : u′ ≠ w0 := by
  let _ := ratFuncOfDeriv (C w0 + C 0 * X)
  have _ := differentialAlgebra_ratFuncOfDeriv (C w0 + C 0 * X)
  intro hu
  have hd : (RatFunc.X - algebraMap K (RatFunc K) u)′ = 0 := by
    rw [map_sub, ratFuncOfDeriv_X, DifferentialAlgebra.deriv_algebraMap, hu, map_zero, zero_mul,
      add_zero, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, sub_self]
  obtain ⟨c, hc⟩ := hconst _ hd
  have : (RatFunc.X : RatFunc K) ^ 1 = algebraMap K (RatFunc K) (c + u) := by
    rw [pow_one, map_add, hc, sub_add_cancel]
  exact X_pow_ne_algebraMap 1 one_ne_zero _ this

/-- **At an exponential level, `z′ + j b z = 0` has only the zero solution for `j ≠ 0`.** -/
theorem exp_hom_ne (b : K)
    (hconst : letI := ratFuncOfDeriv (C 0 + C b * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (z : K) (hz : z ≠ 0) (j : ℤ) (hj : j ≠ 0) : z′ + (j : K) * b * z ≠ 0 := by
  let _ := ratFuncOfDeriv (C 0 + C b * X)
  have _ := differentialAlgebra_ratFuncOfDeriv (C 0 + C b * X)
  intro h0
  have hX0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hz0 : algebraMap K (RatFunc K) z ≠ 0 := (_root_.map_ne_zero _).mpr hz
  have hlX : logDeriv (RatFunc.X : RatFunc K) = algebraMap K (RatFunc K) b := by
    rw [logDeriv, ratFuncOfDeriv_X, C_0, zero_add, map_mul, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, RatFunc.algebraMap_X]
    field_simp
  have hlz : logDeriv (algebraMap K (RatFunc K) z) = -algebraMap K (RatFunc K) ((j : K) * b) := by
    rw [logDeriv_algebraMap, eq_neg_iff_add_eq_zero, ← map_add]
    convert map_zero (algebraMap K (RatFunc K))
    unfold logDeriv
    field_simp
    linear_combination h0
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg j
  · subst hk
    have hk0 : k ≠ 0 := by exact_mod_cast hj
    have hd : logDeriv (algebraMap K (RatFunc K) z * RatFunc.X ^ k) = 0 := by
      rw [logDeriv_mul _ _ hz0 (pow_ne_zero _ hX0), logDeriv_pow, hlz, hlX, map_mul]
      simp
    obtain ⟨c, hc⟩ := hconst _ ((logDeriv_eq_zero _).mp hd)
    refine X_pow_ne_algebraMap k hk0 (c / z) ?_
    rw [map_div₀, hc]; field_simp
  · subst hk
    have hk0 : k ≠ 0 := by simpa using hj
    have hd : logDeriv (RatFunc.X ^ k / algebraMap K (RatFunc K) z) = 0 := by
      rw [logDeriv_div _ _ (pow_ne_zero _ hX0) hz0, logDeriv_pow, hlz, hlX, map_mul]
      simp
    obtain ⟨c, hc⟩ := hconst _ ((logDeriv_eq_zero _).mp hd)
    refine X_pow_ne_algebraMap k hk0 (c * z) ?_
    rw [map_mul, hc]; field_simp

end VerifiedRisch
