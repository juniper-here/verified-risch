import VerifiedRisch.R2SD0Inst

/-!
# The identities for `D₀` (milestone S5)

For `s′ = c s` (exp) or `c s^(1−E)` (prim), `c = η/E`: `E s^(E−1) s′ = W(sᴱ)` for `t′ = W(t)`, and
`m s′ = w` for the code polynomials `m, w`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {E : ℕ}

lemma emb_hg_exp (hE : 0 < E) (hEK : (E : K) ≠ 0) (η : K) :
    algebraMap K[X] (RatFunc K) (C (E : K) * X ^ (E - 1)) *
        algebraMap K[X] (RatFunc K) (C (η / E) * X) =
      algebraMap K[X] (RatFunc K) ((C η * X).comp (X ^ E)) := by
  rw [← map_mul]
  congr 1
  obtain ⟨j, rfl⟩ : ∃ j, E = j + 1 := ⟨E - 1, by omega⟩
  simp only [mul_comp, C_comp, X_comp, Nat.add_sub_cancel]
  rw [show C (((j + 1 : ℕ) : K)) * X ^ j * (C (η / ((j + 1 : ℕ) : K)) * X) =
    C (((j + 1 : ℕ) : K) * (η / ((j + 1 : ℕ) : K))) * X ^ (j + 1) by
    rw [C_mul, pow_succ]; ring, mul_div_cancel₀ _ hEK]

lemma emb_hg_prim (hEK : (E : K) ≠ 0) (η : K) :
    algebraMap K[X] (RatFunc K) (C (E : K) * X ^ (E - 1)) *
        (algebraMap K[X] (RatFunc K) (C (η / E)) /
          algebraMap K[X] (RatFunc K) (X ^ (E - 1))) =
      algebraMap K[X] (RatFunc K) ((C η).comp (X ^ E)) := by
  have hX : algebraMap K[X] (RatFunc K) (X ^ (E - 1)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (pow_ne_zero _ X_ne_zero)
  have hab : algebraMap K[X] (RatFunc K) (C (E : K)) * algebraMap K[X] (RatFunc K) (C (η / E)) =
      algebraMap K[X] (RatFunc K) (C η) := by
    rw [← map_mul, ← C_mul, mul_div_cancel₀ _ hEK]
  rw [map_mul, C_comp, ← hab]
  field_simp

end VerifiedRisch.R2
