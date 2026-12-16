import VerifiedRisch.R2AnsBi
import VerifiedRisch.NormFrac
import VerifiedRisch.KtFacts

/-!
# The polynomial side of the denominator bound

`rdeT` takes `Q₀ = gcd(H₀, H₀′) F^Bi`. `pow_dvd_gcd_derivX`: `p₀ᵏ⁺¹ ∣ H₀` gives
`p₀ᵏ ∣ gcd(H₀, H₀′)`;
`neg_le_mul_Bi`: an indicial relation `p₀ ∣ a fa + b fq′` at a simple pole gives `−b ≤ a Bi` and
`p₀ ∣ F`. These are the two hypotheses of `val_mul_le_one_of_normal`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

/-- `gcd(H, H′)` keeps all but one factor `p₀` of each `p₀ᵏ ∣ H`. -/
lemma pow_dvd_gcd_derivX (H : GPoly α) {p0 : K[X]} {k : ℕ} (h : p0 ^ (k + 1) ∣ tp H) :
    p0 ^ k ∣ tp (GPoly.gcd O H (GPoly.derivX O H)) := by
  rw [toPoly_gcd, ← egcd_spec M]
  have h1 : p0 ^ k ∣ tp H := (pow_dvd_pow p0 (Nat.le_succ k)).trans h
  have h2 : p0 ^ k ∣ tp (GPoly.derivX O H) := by
    rw [toPoly_derivX]; simpa using pow_sub_one_dvd_derivative_of_pow_dvd h
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

/-- Removing the factor `tˢ` keeps every factor prime to `t`. -/
lemma dvd_splitX {p0 : K[X]} (hp : Irreducible p0) (hX : ¬ p0 ∣ X) (H : GPoly α) {j : ℕ}
    (h : p0 ^ j ∣ tp H) : p0 ^ j ∣ tp (GPoly.splitX O H).2 := by
  rw [toPoly_splitX M H] at h
  have hc : IsCoprime (p0 ^ j) (X ^ (GPoly.splitX O H).1) :=
    ((hp.coprime_iff_not_dvd).2 hX).pow
  exact hc.dvd_of_dvd_mul_left h

lemma monic_splitX (H : GPoly α) (h : (tp H).Monic) : (tp (GPoly.splitX O H).2).Monic := by
  rw [toPoly_splitX M H] at h
  exact (monic_X_pow _).of_mul_monic_left h

lemma coprime_splitX (a H : GPoly α) (h : IsCoprime (tp a) (tp H)) :
    IsCoprime (tp a) (tp (GPoly.splitX O H).2) := by
  rw [toPoly_splitX M H] at h
  exact h.of_mul_right_right

section Ind

variable [CharZero K] {P : RischOps α} (R : RischField K P)

/-- **The indicial bound at a simple pole.** If `p₀` (prime to `t` at an exponential level)
divides the denominator of `f` and `p₀ ∣ a fa + b fq′` with `a > 0`, then `−b ≤ a Bi`, where
`Bi = ratRootBound (indNorm F fa fq′)` is the bound `rdeBounds` computes; also `p₀ ∣ F`. -/
theorem neg_le_mul_Bi (exp : Bool) (w : GPoly α) (fr : GPoly α × GPoly α) {p0 : K[X]}
    (hp : Irreducible p0) (hX : exp = true → ¬ p0 ∣ X)
    (hpq : p0 ∣ GPoly.toPoly R.M (fracF P.O exp fr).2.1) (a b : ℤ) (ha : 0 < a)
    (hdv : p0 ∣ C (a : K) * GPoly.toPoly R.M (fracF P.O exp fr).1 +
      C (b : K) * implicitDeriv (GPoly.toPoly R.M w) (GPoly.toPoly R.M (fracF P.O exp fr).2.1)) :
    -b ≤ a * ratRootBound P (indNorm P.O (fracF P.O exp fr).2.2 (fracF P.O exp fr).1
      (GPoly.derivT P.O w (fracF P.O exp fr).2.1)) ∧
      p0 ∣ GPoly.toPoly R.M (fracF P.O exp fr).2.2 := by
  obtain ⟨-, hmon, hcop⟩ := normFrac_spec R.M fr
  have hF : p0 ∣ GPoly.toPoly R.M (fracF P.O exp fr).2.2 ∧
      (GPoly.toPoly R.M (fracF P.O exp fr).2.2).Monic ∧
      IsCoprime (GPoly.toPoly R.M (fracF P.O exp fr).1)
        (GPoly.toPoly R.M (fracF P.O exp fr).2.2) := by
    cases exp
    · exact ⟨hpq, hmon, hcop⟩
    · refine ⟨?_, monic_splitX R.M _ hmon, coprime_splitX R.M _ _ hcop⟩
      have := dvd_splitX R.M hp (hX rfl) (normFrac P.O fr).2 (j := 1) (by rw [pow_one]; exact hpq)
      rw [pow_one] at this; exact this
  obtain ⟨hpF, hFm, hFc⟩ := hF
  refine ⟨?_, hpF⟩
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha.ne'
  set e : ℚ := -b / a with he
  have hpP : p0 ∣ GPoly.toPoly R.M (fracF P.O exp fr).1 -
      C (e : K) * GPoly.toPoly R.M (GPoly.derivT P.O w (fracF P.O exp fr).2.1) := by
    have h1 : C ((a : K)⁻¹) * C (a : K) = 1 := by rw [← C_mul, inv_mul_cancel₀ ha', C_1]
    have h2 : C ((a : K)⁻¹) * C (b : K) + C (e : K) = 0 := by
      rw [← C_mul, ← C_add, he]; push_cast; rw [neg_div, mul_comm, ← div_eq_mul_inv, add_neg_cancel,
        C_0]
    have : GPoly.toPoly R.M (fracF P.O exp fr).1 -
        C (e : K) * GPoly.toPoly R.M (GPoly.derivT P.O w (fracF P.O exp fr).2.1) =
        C ((a : K)⁻¹) * (C (a : K) * GPoly.toPoly R.M (fracF P.O exp fr).1 + C (b : K) *
          implicitDeriv (GPoly.toPoly R.M w) (GPoly.toPoly R.M (fracF P.O exp fr).2.1)) := by
      rw [toPoly_derivT]
      linear_combination (-GPoly.toPoly R.M (fracF P.O exp fr).1) * h1 +
        (-implicitDeriv (GPoly.toPoly R.M w) (GPoly.toPoly R.M (fracF P.O exp fr).2.1)) * h2
    rw [this]; exact dvd_mul_of_dvd_right hdv _
  have hle := le_ratRootBound R _ (indNorm_ne_zero R.M _ _ _ hFm hFc) e
    (indNorm_eval_eq_zero R.M _ _ _ hFm (e : K) p0 hp hpF hpP)
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  rw [he, div_le_iff₀ haq] at hle
  have : ((-b : ℤ) : ℚ) ≤ (a * ratRootBound P (indNorm P.O (fracF P.O exp fr).2.2
      (fracF P.O exp fr).1 (GPoly.derivT P.O w (fracF P.O exp fr).2.1)) : ℤ) := by
    push_cast; linarith
  exact_mod_cast this

end Ind

end VerifiedRisch.R2
