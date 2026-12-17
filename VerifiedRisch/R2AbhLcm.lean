import VerifiedRisch.R2InfRam

/-!
# Abhyankar, part A0: `lcm(1, …, n)`

`lcmUpTo n = lcm(1, …, n)`: every `a` with `0 < a ≤ n` divides it. It is the `E` of `eCands n`.
-/

namespace VerifiedRisch.R2

/-- `lcm(1, …, n)`. -/
def lcmUpTo (n : ℕ) : ℕ := (List.range n).foldl (fun a i ↦ Nat.lcm a (i + 1)) 1

lemma lcmUpTo_zero : lcmUpTo 0 = 1 := rfl

lemma lcmUpTo_succ (n : ℕ) : lcmUpTo (n + 1) = Nat.lcm (lcmUpTo n) (n + 1) := by
  simp only [lcmUpTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma lcmUpTo_pos (n : ℕ) : 0 < lcmUpTo n := by
  induction n with
  | zero => simp [lcmUpTo_zero]
  | succ n ih => rw [lcmUpTo_succ]; exact Nat.lcm_pos ih (Nat.succ_pos n)

lemma dvd_lcmUpTo {a n : ℕ} (ha : 0 < a) (h : a ≤ n) : a ∣ lcmUpTo n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lcmUpTo_succ]
    rcases Nat.lt_or_ge n a with h' | h'
    · have : a = n + 1 := by omega
      subst this
      exact Nat.dvd_lcm_right _ _
    · exact (ih h').trans (Nat.dvd_lcm_left _ _)

lemma eCands_eq (n : ℕ) :
    eCands n = (List.range (lcmUpTo n + 1)).filter fun E ↦ 1 < E && lcmUpTo n % E == 0 := rfl

lemma lcmUpTo_mem_eCands {n : ℕ} (hn : 2 ≤ n) : lcmUpTo n ∈ eCands n := by
  have h2 : 2 ≤ lcmUpTo n := Nat.le_of_dvd (lcmUpTo_pos n) (dvd_lcmUpTo (by omega) hn)
  rw [eCands_eq, List.mem_filter, List.mem_range]
  simp only [Nat.mod_self, beq_self_eq_true, Bool.and_true, decide_eq_true_eq]
  omega

end VerifiedRisch.R2
