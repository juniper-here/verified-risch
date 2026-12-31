import Mathlib

/-!
# Counting conditions at places with residue field `K`

Let `v_s` (`s : σ`, finitely many) be discrete valuations of a field `L ⊇ K`, trivial on `K`, whose
residue fields are `K` (`ResK`: an element without pole is congruent to a constant).
`ResK.val_smul`: multiplying by a constant does not raise the valuation. The degree bounds that use
these valuations are in `R2CoverDeg` and `R2CoverDegD`.
-/

open WithZero Module

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

/-- In `ℤᵐ⁰`, `x < exp (−i)` is `x ≤ exp (−(i + 1))`. -/
lemma lt_exp_neg_iff {x : ℤᵐ⁰} (i : ℤ) : x < exp (-i) ↔ x ≤ exp (-(i + 1)) := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [zero_lt_iff]
  rw [← exp_log h0, exp_lt_exp, exp_le_exp]; omega

section Count

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]

/-- **The valuations `v_s` have residue field `K`**: nonzero constants have valuation `1`, and an
element without pole is congruent to a constant. -/
def ResK (v : σ → Valuation L ℤᵐ⁰) : Prop :=
  (∀ s (a : K), a ≠ 0 → v s (algebraMap K L a) = 1) ∧
    ∀ s x, v s x ≤ 1 → ∃ a : K, v s (x - algebraMap K L a) < 1

variable {v : σ → Valuation L ℤᵐ⁰}

lemma ResK.val_smul (h : ResK (K := K) v) (s : σ) (c : K) (x : L) : v s (c • x) ≤ v s x := by
  rw [Algebra.smul_def, map_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [h.1 s c hc, one_mul]

end Count

end VerifiedRisch.R2
