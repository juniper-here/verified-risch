import VerifiedRisch.R2InfComplete

/-!
# The change of variables `Y = Q Z` in `rdeT` (milestone 2, step 7 proofs)

`rdeT` multiplies the denominator bound `Q = D F^Bi tᵘ` into the unknown. `QZ_eq`: for
`D ∣ H`, `F ∣ fq` and `δ P = c P`, the equation `fq Z′ + fa Z = …` becomes
`(H fq) (Q Z)′ + b (Q Z) = H Q (fq Z′ + fa Z)` with
`b = H fa − (fq (H/D) δD + Bi H (fq/F) δF + H fq c)`.
`trim_last`: a trimmed code is `[]` or has a non-zero last coefficient.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K]

/-- **The logarithmic derivative of `Q = D F^Bi P`**, cleared of denominators. -/
lemma Q_deriv (δ : Derivation ℤ K[X] K[X]) (H fq F D hd ff P : K[X]) (Bi : ℕ) (c : K)
    (hH : H = hd * D) (hfq : fq = ff * F) (hP : δ P = C c * P) :
    H * fq * δ (D * F ^ Bi * P) =
      D * F ^ Bi * P * (fq * hd * δ D + (Bi : K[X]) * H * ff * δ F + H * fq * C c) := by
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hP, hH, hfq]
  simp only [smul_eq_mul, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos Bi with h0 | hpos
  · subst h0; simp; ring
  · obtain ⟨m, rfl⟩ : ∃ m, Bi = m + 1 := ⟨Bi - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast; ring

variable {L : Type*} [CommRing L] [Algebra K[X] L] [Differential L]

local notation "alg" => algebraMap K[X] L

/-- **`Y = Q Z` turns the equation for `Z` into one for `Y`.** -/
lemma QZ_eq (δ : Derivation ℤ K[X] K[X]) (hD : ∀ p : K[X], (alg p)′ = alg (δ p))
    (H fq F D hd ff P fa : K[X]) (Bi : ℕ) (c : K)
    (hH : H = hd * D) (hfq : fq = ff * F) (hP : δ P = C c * P) (Z : L) :
    alg (H * fq) * (alg (D * F ^ Bi * P) * Z)′ +
      alg (H * fa - (fq * hd * δ D + (Bi : K[X]) * H * ff * δ F + H * fq * C c)) *
        (alg (D * F ^ Bi * P) * Z) =
      alg (H * (D * F ^ Bi * P)) * (alg fq * Z′ + alg fa * Z) := by
  have h := congrArg alg (Q_deriv δ H fq F D hd ff P Bi c hH hfq hP)
  rw [Derivation.leibniz, hD, smul_eq_mul, smul_eq_mul]
  simp only [map_mul, map_add, map_sub] at h ⊢
  linear_combination Z * h

section Trim

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

/-- **A trimmed code is `[]` or has a non-zero last coefficient.** -/
lemma trim_last (p : GPoly α) : GPoly.trim O p = [] ∨
    M.sem ((GPoly.trim O p).getD ((GPoly.trim O p).length - 1) O.zero) ≠ 0 := by
  unfold GPoly.trim
  rcases h : p.reverse.dropWhile O.isZero with _ | ⟨a, t⟩
  · simp
  · right
    have ha : O.isZero a = false := by
      have := List.head_dropWhile_not O.isZero (l := p.reverse) (by simp [h])
      simpa [h] using this
    have hg : (a :: t).reverse.getD ((a :: t).reverse.length - 1) O.zero = a := by simp
    rw [hg, Ne, ← M.isZero_iff, ha]
    simp

end Trim

end VerifiedRisch.R2
