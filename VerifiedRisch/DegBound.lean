import RischTragerBronstein.Computable.SysLoop

/-!
# Degree bounds for `A W′ + B W = G` over `K[t]`

`t′ = w₀ + b t`, so `deg W′ ≤ deg W`. `G` vanishes from degree `N` on.

* `coeff_top_DzL`: the coefficient of `t^(δ+D)` in `A W′ + B W` when `deg A, deg B ≤ δ`, `deg W ≤ D`;
* `deg_bound_gt`: if `deg A < deg B`, then `deg W ≤ N − 1 − deg B` (any level);
* `deg_bound_hom`: if `deg B ≤ deg A` and `t′ = b t`, then `deg W ≤ max S (N − 1 − deg A)`
  for any `S` above which `e′ + (B_δ/A_δ + r b) e = 0` has no nonzero solution.
-/

open Polynomial Differential

namespace VerifiedRisch

open Tower.Sys

variable {K : Type*} [Field K] [Differential K] [CharZero K]

lemma coeff_top_DzL (w0 b : K) (A B W : K[X]) (δ D : ℕ) (hA : A.natDegree ≤ δ)
    (hB : B.natDegree ≤ δ) (hW : W.natDegree ≤ D) :
    (A * DzL w0 b W + B * W).coeff (δ + D) =
      A.coeff δ * ((W.coeff D)′ + (D : K) * b * W.coeff D) + B.coeff δ * W.coeff D := by
  rw [coeff_add, coeff_mul_add_eq_of_natDegree_le hA (natDegree_DzL_le w0 b W D hW),
    coeff_mul_add_eq_of_natDegree_le hB hW, coeff_DzL_top w0 b W D hW]

/-- **`deg A < deg B`**: the top coefficient is `B_δ W_D`. -/
theorem deg_bound_gt (w0 b : K) (A B W G : K[X]) (hAB : A.natDegree < B.natDegree) (N : ℕ)
    (hG : ∀ d, N ≤ d → G.coeff d = 0) (h : A * DzL w0 b W + B * W = G) :
    W.natDegree ≤ N - 1 - B.natDegree := by
  by_contra hlt
  push Not at hlt
  have hW0 : W ≠ 0 := by rintro rfl; simp at hlt
  have hB0 : B ≠ 0 := by rintro rfl; simp at hAB
  have ht := coeff_top_DzL w0 b A B W B.natDegree W.natDegree hAB.le le_rfl le_rfl
  rw [h, hG _ (by omega), coeff_eq_zero_of_natDegree_lt hAB, zero_mul, zero_add] at ht
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hB0) (leadingCoeff_ne_zero.mpr hW0) ht.symm

/-- **`deg B ≤ deg A` at an exponential level**: above `N − 1 − deg A` the top coefficient `w`
satisfies `w′ + (B_δ/A_δ + D b) w = 0`. -/
theorem deg_bound_hom (b : K) (A B W G : K[X]) (hBA : B.natDegree ≤ A.natDegree) (hA : A ≠ 0)
    (N : ℕ) (hG : ∀ d, N ≤ d → G.coeff d = 0) (S : ℕ)
    (hS : ∀ r : ℕ, S < r → ∀ e : K, e ≠ 0 →
      e′ + (B.coeff A.natDegree / A.coeff A.natDegree + r * b) * e ≠ 0)
    (h : A * DzL 0 b W + B * W = G) : W.natDegree ≤ max S (N - 1 - A.natDegree) := by
  by_contra hlt
  push Not at hlt
  have hW0 : W ≠ 0 := by rintro rfl; simp at hlt
  have hA0 : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hA
  have ht := coeff_top_DzL 0 b A B W A.natDegree W.natDegree le_rfl hBA le_rfl
  rw [h, hG _ (by omega)] at ht
  apply hS W.natDegree (by omega) (W.coeff W.natDegree) (leadingCoeff_ne_zero.mpr hW0)
  field_simp
  linear_combination -ht

end VerifiedRisch
