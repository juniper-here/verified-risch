import VerifiedRisch.R2BoundAssemble
import VerifiedRisch.R2BoundQ0
import VerifiedRisch.LdrKtAssemble

/-!
# The algorithm's denominator, at the polynomial level

`rdeT` multiplies the solution by `Q = gcd(H₀, H₀′) F^Bi (tᵘ)`. Here `denH` and `denD` name its
`H` and `gcd(H₀, H₀′)`, `rdeT_fst` and `rdeBounds_Bi` unfold `Q` and `Bi`, and `not_X_dvd_splitX`,
`le_splitX` give the order of `H` at `t`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Defs

variable {α : Type*} (O : COps α) (n : ℕ)

/-- The common denominator `H` of the right-hand sides, as `rdeT` computes it. -/
def denH (o : Ord α) (gs : List (El α)) : GPoly α :=
  (gs.map (toW O n o)).foldl (fun h q ↦ lcmP O h q.1) [O.one]

/-- `gcd(H₀, H₀′)` with `H₀` the part of `H` prime to `t` at exponential levels. -/
def denD (exp : Bool) (H : GPoly α) : GPoly α :=
  GPoly.gcd O (if exp then (GPoly.splitX O H).2 else H)
    (GPoly.derivX O (if exp then (GPoly.splitX O H).2 else H))

lemma rdeT_fst (fs : Row α) (prdeR : α → List (List α) → List (List α) × List (List α))
    (exp : Bool) (η : α) (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α) (gs : List (El α))
    (N : ℤ) (μ Bi : ℕ) :
    (rdeT O n fs prdeR exp η o e fr gs N μ Bi).1 =
      if exp then GPoly.mul O (GPoly.mul O (denD O exp (denH O n o gs))
        (gpow O (fracF O exp fr).2.2 Bi)) (GPoly.monomial O μ O.one)
      else GPoly.mul O (denD O exp (denH O n o gs)) (gpow O (fracF O exp fr).2.2 Bi) := by
  cases exp <;> rfl

lemma rdeBounds_Bi (P : RischOps α) (exp : Bool) (η : α) (o : Ord α) (e : List ℤ)
    (fr : GPoly α × GPoly α) (gs : List (El α)) :
    (rdeBounds n P exp η o e fr gs).2.2 = ratRootBound P (indNorm P.O (fracF P.O exp fr).2.2
      (fracF P.O exp fr).1 (GPoly.derivT P.O (ktW P.O exp η) (fracF P.O exp fr).2.1)) := by
  cases exp <;> rfl

lemma rdeBounds_μ (P : RischOps α) (η : α) (o : Ord α) (e : List ℤ)
    (fr : GPoly α × GPoly α) (gs : List (El α)) :
    (rdeBounds n P true η o e fr gs).2.1 = max (GPoly.splitX P.O (denH P.O n o gs)).1
      (if (expS P (if (GPoly.splitX P.O (fracF P.O true fr).2.1).1 = 0 then
          P.O.mul ((fracF P.O true fr).1.headD P.O.zero)
            (P.O.inv ((fracF P.O true fr).2.1.headD P.O.one)) else P.O.zero) η).getD 0 < 0
        then (⌈-(expS P (if (GPoly.splitX P.O (fracF P.O true fr).2.1).1 = 0 then
          P.O.mul ((fracF P.O true fr).1.headD P.O.zero)
            (P.O.inv ((fracF P.O true fr).2.1.headD P.O.one)) else P.O.zero) η).getD 0⌉ + 1).toNat
        else 0) := rfl

end Defs

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma tp_ktW (exp : Bool) (η : α) :
    tp (ktW O exp η) = if exp then C (M.sem η) * X else C (M.sem η) := by
  cases exp
  · simpa using toPoly_ktW_prim M η
  · simpa using toPoly_ktW_exp M η

/-- What `splitX` leaves is prime to `t`. -/
lemma not_X_dvd_splitX (H : GPoly α) (h : tp (GPoly.splitX O H).2 ≠ 0) :
    ¬ X ∣ tp (GPoly.splitX O H).2 := by
  induction H with
  | nil => simp [GPoly.splitX] at h
  | cons a p ih =>
    unfold GPoly.splitX at h ⊢
    by_cases ha : O.isZero a = true
    · simp only [ha, ↓reduceIte] at h ⊢
      exact ih h
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [X_dvd_iff, coeff_toPoly_sem]
      exact fun h0 ↦ ha ((M.isZero_iff _).2 (by simpa using h0))

lemma splitX_ne_zero (H : GPoly α) (h : tp H ≠ 0) : tp (GPoly.splitX O H).2 ≠ 0 := by
  rw [toPoly_splitX M H] at h
  exact right_ne_zero_of_mul h

/-- `tᵏ ∣ H` only for `k` up to the count `splitX` strips. -/
lemma le_splitX (H : GPoly α) (h : tp H ≠ 0) {k : ℕ} (hk : X ^ k ∣ tp H) :
    k ≤ (GPoly.splitX O H).1 := by
  rw [toPoly_splitX M H] at hk
  exact le_of_pow_dvd X_ne_zero (not_X_dvd_splitX M H (splitX_ne_zero M H h)) hk

lemma splitX_fst_eq_zero (H : GPoly α) (h : ¬ X ∣ tp H) : (GPoly.splitX O H).1 = 0 := by
  by_contra h0
  rw [toPoly_splitX M H] at h
  exact h (dvd_mul_of_dvd_left (dvd_pow_self X h0) _)

end VerifiedRisch.R2
