import VerifiedRisch.R2InfRam
import VerifiedRisch.LcmUpTo

/-!
# Abhyankar, part A0: `lcm(1, …, n)` and the candidates `eCands`

`lcmUpTo` is in `LcmUpTo.lean`; `lcmUpTo n` is the largest element of `eCands n`.
-/

namespace VerifiedRisch.R2

lemma eCands_eq (n : ℕ) :
    eCands n = (List.range (lcmUpTo n + 1)).filter fun E ↦ 1 < E && lcmUpTo n % E == 0 := rfl

lemma lcmUpTo_mem_eCands {n : ℕ} (hn : 2 ≤ n) : lcmUpTo n ∈ eCands n := by
  have h2 : 2 ≤ lcmUpTo n := Nat.le_of_dvd (lcmUpTo_pos n) (dvd_lcmUpTo (by omega) hn)
  rw [eCands_eq, List.mem_filter, List.mem_range]
  simp only [Nat.mod_self, beq_self_eq_true, Bool.and_true, decide_eq_true_eq]
  omega

end VerifiedRisch.R2
