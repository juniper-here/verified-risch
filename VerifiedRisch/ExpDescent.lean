import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Descent of an exponential along an algebraic extension

If `W ≠ 0` is algebraic over a differential field `K` with `W′ = a·W` (`a ∈ K`), and `p` is its
minimal polynomial of degree `k`, then `pᵟ(X) + a·X·p′(X) − k·a·p(X)` (with `pᵟ` the coefficientwise
derivative) has degree `< k` and vanishes at `W`, so it is `0`. Its constant coefficient says that
`p₀ = p(0) ≠ 0` has `p₀′ = k·a·p₀` (`exp_descent`): a solution of `y′ = a·y` in an algebraic extension
gives one of `y′ = k·a·y` in `K`.
-/

open Polynomial Differential

namespace VerifiedRisch

/-- **Descent of an exponential**: for `W ≠ 0` algebraic over `K` with `W′ = a·W`, the constant
coefficient `p₀` of `minpoly W` (of degree `k ≥ 1`) is nonzero and has `p₀′ = k·a·p₀`. -/
theorem exp_descent {K E : Type*} [Field K] [Field E] [Differential K] [Differential E]
    [Algebra K E] [DifferentialAlgebra K E] {W : E} (hW : IsIntegral K W) (hW0 : W ≠ 0) (a : K)
    (hd : W′ = algebraMap K E a * W) :
    0 < (minpoly K W).natDegree ∧ (minpoly K W).coeff 0 ≠ 0 ∧
      ((minpoly K W).coeff 0)′ = ((minpoly K W).natDegree : K) * a * (minpoly K W).coeff 0 := by
  set p := minpoly K W with hp
  set k := p.natDegree
  have hmon : p.Monic := minpoly.monic hW
  have hk : 0 < k := minpoly.natDegree_pos hW
  have hpW : aeval W p = 0 := minpoly.aeval K W
  set q := mapCoeffs p + C a * (X * derivative p) - C ((k : K) * a) * p with hq
  have hqW : aeval W q = 0 := by
    have h0 := deriv_aeval_eq W p
    rw [hpW, Derivation.map_zero, hd] at h0
    simp only [hq, map_sub, map_add, map_mul, aeval_C, aeval_X, hpW, mul_zero, sub_zero]
    linear_combination -h0
  have hqk : q.coeff k = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : p.coeff k = 1 := hmon.coeff_natDegree
    rw [hq, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_mapCoeffs, h1,
      Derivation.map_one_eq_zero, hj, coeff_X_mul, coeff_derivative, ← hj, h1, hj]
    push_cast; ring
  have hqd : q.natDegree ≤ k := by
    rw [hq]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_))
      ((natDegree_C_mul_le _ _)))
    · exact natDegree_le_iff_coeff_eq_zero.2 fun m hm ↦ by
        rw [coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hm, map_zero]
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
      rw [natDegree_X]
      have := natDegree_derivative_le p
      omega
  have hq0 : q = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero K W hne hqW
    have hlt : q.degree < p.degree := by
      rw [degree_eq_natDegree hmon.ne_zero, degree_lt_iff_coeff_zero]
      intro m hm
      rcases (Nat.cast_le.1 hm).lt_or_eq with h | h
      · exact coeff_eq_zero_of_natDegree_lt (hqd.trans_lt h)
      · rw [← h]; exact hqk
    exact absurd hle (not_le.2 hlt)
  refine ⟨hk, fun h0 ↦ ?_, ?_⟩
  · obtain ⟨r, hr⟩ := X_dvd_iff.2 h0
    have hr0 : r ≠ 0 := by rintro rfl; exact hmon.ne_zero (by rw [hr, mul_zero])
    have hrW : aeval W r = 0 := by
      rw [hr, map_mul, aeval_X] at hpW
      exact (mul_eq_zero.1 hpW).resolve_left hW0
    have hle := minpoly.degree_le_of_ne_zero K W hr0 hrW
    rw [← hp, hr, degree_mul, degree_X, degree_eq_natDegree hr0] at hle
    norm_cast at hle; omega
  · have := congrArg (fun r ↦ r.coeff 0) hq0
    simp only [hq, coeff_sub, coeff_add, coeff_mapCoeffs, mul_coeff_zero, coeff_X_zero,
      zero_mul, mul_zero, add_zero, coeff_zero, coeff_C_zero] at this
    exact sub_eq_zero.1 this

end VerifiedRisch
