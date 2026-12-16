import VerifiedRisch.T3PlComp

/-!
# T3b (3): the computed places are the places

Under `Fits Φ c` and a primitive `N`-th root of unity `ζ`: the computed period, representative and
list of representatives are `Φ.period`, `Φ.rep` and `Φ.repL` (`per_eq`, `rep_eq`, `reps_eq`), and
`cexp k` takes the representative of `k` to `k` (`cexp_spec`).
-/

open Polynomial

namespace Curves

open CPoly Sup

namespace SplitFibre

variable {F : Type*} [Field F] [DecidableEq F] {Fc : BPoly F} {n : ℕ}
variable {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n} {c : BranchCert F} (hF : Φ.Fits c)
  {ζ : F} (hζ : IsPrimitiveRoot ζ Φ.N)
include hF hζ

lemma period_le_N (k : Fin n) : Φ.period hζ k ≤ c.N := by
  rw [← hF.N]; exact Nat.le_of_dvd Φ.hN (Φ.period_dvd hζ k)

/-- **The computed period is the period.** -/
lemma Fits.per_eq (k : Fin n) : PlComp.per Fc n Φ.a c ζ k = Φ.period hζ k := by
  have hp := Φ.period_pos hζ k
  have hle := period_le_N hF hζ k
  set p : ℕ → Bool := fun q ↦ PlComp.cj Fc n Φ.a c ζ (q + 1) k k with hpdef
  have hcj : ∀ q, p q = true ↔ (Φ.conjPerm hζ)^[q + 1] k = k := fun q ↦ hF.cj_iff hζ _ k k
  have hmp : p (Φ.period hζ k - 1) = true := by
    rw [hcj, Nat.sub_add_cancel hp]
    exact Function.isPeriodicPt_minimalPeriod _ _
  have h1 : firstB p c.N ≤ Φ.period hζ k - 1 := firstB_le_of p hmp
  have h2 : firstB p c.N < c.N := by omega
  have h3 := (hcj _).mp (firstB_spec p c.N h2)
  have h4 : Φ.period hζ k ≤ firstB p c.N + 1 :=
    Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos _) h3
  show firstB p c.N + 1 = _
  omega

lemma iter_lt_N (l k : Fin n) :
    (∃ i < c.N, (Φ.conjPerm hζ)^[i] l = k) ↔ ∃ i, (Φ.conjPerm hζ)^[i] l = k := by
  refine ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun h ↦ ?_⟩
  obtain ⟨i, hi, h⟩ := Φ.exists_iter_lt hζ l k h
  exact ⟨i, lt_of_lt_of_le hi (period_le_N hF hζ l), h⟩

/-- **The computed representative is the representative.** -/
lemma Fits.rep_eq (k : Fin n) : PlComp.rep Fc n Φ.a c ζ k = (Φ.rep hζ k : ℕ) := by
  set p : ℕ → Bool := fun l ↦ (List.range c.N).any fun i ↦ PlComp.cj Fc n Φ.a c ζ i l k
  have hcj : ∀ l : Fin n, p l = true ↔ ∃ i, (Φ.conjPerm hζ)^[i] l = k := by
    intro l
    simp only [p, List.any_eq_true, List.mem_range, hF.cj_iff hζ]
    exact iter_lt_N hF hζ l k
  have h1 : firstB p n ≤ Φ.rep hζ k := firstB_le_of p ((hcj _).mpr (Φ.rep_mem hζ k))
  have h2 : firstB p n < n := lt_of_le_of_lt h1 (Φ.rep hζ k).2
  have h3 := (hcj ⟨_, h2⟩).mp (firstB_spec p n h2)
  have h4 := Φ.rep_le hζ k ⟨_, h2⟩ h3
  show firstB p n = _
  exact le_antisymm h1 (by simpa [Fin.le_def] using h4)

/-- **The computed exponent takes the representative to the root.** -/
lemma Fits.cexp_spec (k : Fin n) : PlComp.cexp Fc n Φ.a c ζ k < c.N ∧
    (Φ.conjPerm hζ)^[PlComp.cexp Fc n Φ.a c ζ k] (Φ.rep hζ k) = k := by
  set p : ℕ → Bool := fun i ↦ PlComp.cj Fc n Φ.a c ζ i (PlComp.rep Fc n Φ.a c ζ k) k
  have hcj : ∀ i, p i = true ↔ (Φ.conjPerm hζ)^[i] (Φ.rep hζ k) = k := fun i ↦ by
    simp only [p, hF.rep_eq hζ k]; exact hF.cj_iff hζ i _ k
  have hlt : firstB p c.N < c.N := by
    obtain ⟨i, hi, h⟩ := (iter_lt_N hF hζ (Φ.rep hζ k) k).mpr (Φ.rep_mem hζ k)
    exact firstB_lt p ⟨i, hi, (hcj i).mpr h⟩
  exact ⟨hlt, (hcj _).mp (firstB_spec p c.N hlt)⟩

/-- **The computed representatives are the representatives.** -/
lemma Fits.reps_eq : PlComp.reps Fc n Φ.a c ζ = (Φ.repL hζ).map Fin.val := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _) ?_ ?_
  · exact List.pairwise_map.mpr ((Finset.sortedLT_sort _).pairwise.imp fun h ↦ h)
  · intro m
    simp only [PlComp.reps, List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map,
      Φ.mem_repL hζ]
    constructor
    · rintro ⟨hm, h⟩
      refine ⟨⟨m, hm⟩, ?_, rfl⟩
      rw [hF.rep_eq hζ ⟨m, hm⟩] at h
      exact Fin.ext h
    · rintro ⟨π, h, rfl⟩
      exact ⟨π.2, by rw [hF.rep_eq hζ π, h]⟩

end SplitFibre

end Curves
