import VerifiedRisch.T3LeftInv

/-!
# T3c (11): the non-speciality and determinant certificates by linear solving

At a prime `p`, RTB's `primeCheck` asks for two linear-algebra certificates at the base points:
`lam` for `nsCheck` (each row at `(xᵢ, y_{i0})` is a combination of the rows at the other roots)
and `Ls` for `detCheck` (left inverses of the matrices `[Bⱼ(xᵢ, y_{ik})]`). We compute both with
RTB's verified solver `linSolve`:

* `nsCheck_lamOf`: if any `lam` passes `nsCheck`, the computed `lamOf` passes;
* `detCheck_lsOf`: if any `Ls` passes `detCheck`, the computed `lsOf` passes.

So the base search only has to choose the base points and the order of the roots.
-/

open Polynomial

namespace Curves

open CPoly Sup

variable {F : Type*} [Field F] [DecidableEq F]

section NS

variable (g n : ℕ) (δL : List ℕ) (Bc : List (BPoly F)) (xs : List F) (ys : List (List F))

/-- The rows of the non-speciality system: row `r = i n + k` (`k ≠ 0`), column `c = j (g + 1) + d`
(entries with `d + δⱼ > g` are zero, so they impose nothing). -/
def nsMat (r c : ℕ) : F :=
  if r % n ≠ 0 ∧ c % (g + 1) + δL.getD (c / (g + 1)) 0 ≤ g then
    nsRow Bc xs ys (r / n) (r % n) (c / (g + 1)) (c % (g + 1)) else 0

/-- The right-hand side for the base point `i0`: its row at the first root. -/
def nsRhs (i0 : ℕ) : CPoly F :=
  (List.range (n * (g + 1))).map fun c ↦
    if c % (g + 1) + δL.getD (c / (g + 1)) 0 ≤ g then
      nsRow Bc xs ys i0 0 (c / (g + 1)) (c % (g + 1)) else 0

/-- **The non-speciality certificate by linear solving.** -/
def lamOf : List (List F) :=
  (List.range g).map fun i0 ↦
    (linSolve (matRows (nsMat g n δL Bc xs ys) (g * n) (n * (g + 1)))
      (nsRhs g n δL Bc xs ys i0)).getD []

omit [DecidableEq F] in
lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (h : ℕ → M) (g n : ℕ) :
    ∑ r ∈ Finset.range (g * n), h r =
      ∑ i ∈ Finset.range g, ∑ k ∈ Finset.range n, h (i * n + k) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma div_mod_pair {n i k : ℕ} (hk : k < n) : (i * n + k) / n = i ∧ (i * n + k) % n = k := by
  have hn : 0 < n := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hk, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

omit [DecidableEq F] in
lemma coeff_nsRhs (i0 c : ℕ) : (toPoly (nsRhs g n δL Bc xs ys i0)).coeff c =
    if c < n * (g + 1) ∧ c % (g + 1) + δL.getD (c / (g + 1)) 0 ≤ g then
      nsRow Bc xs ys i0 0 (c / (g + 1)) (c % (g + 1)) else 0 := by
  rw [coeff_toPoly, nsRhs]
  by_cases hc : c < n * (g + 1)
  · rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]
    simp only [hc, true_and]
  · rw [List.getD_eq_default _ _ (by simpa using hc)]
    simp [hc]

/-- The column `c = j (g + 1) + d` of the system is the `(j, d)` entry of `nsCheck`. -/
lemma lcomb_col (cs : List F) (hcs : cs.length = g * n) {j d : ℕ} (hj : j < n) (hd : d < g + 1) :
    (lcomb cs (matRows (nsMat g n δL Bc xs ys) (g * n) (n * (g + 1)))).coeff (j * (g + 1) + d) =
      if d + δL.getD j 0 ≤ g then ∑ i ∈ Finset.range g, ∑ k ∈ Finset.range n,
        (if k = 0 then 0 else cs.getD (i * n + k) 0) * nsRow Bc xs ys i k j d else 0 := by
  have hjd := div_mod_pair (i := j) hd
  have hc : j * (g + 1) + d < n * (g + 1) := by nlinarith
  rw [coeff_lcomb_matRows _ _ _ _ hcs, sum_range_mul_split]
  simp only [hc, ↓reduceIte, nsMat, hjd.1, hjd.2]
  split_ifs with hδ
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hik := div_mod_pair (i := i) (Finset.mem_range.1 hk)
    rw [hik.1, hik.2]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, ne_eq, not_false_eq_true, hδ, and_self]
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    have hik := div_mod_pair (i := i) (Finset.mem_range.1 hk)
    simp only [hik.1, hik.2, List.getD_eq_getElem?_getD] at hδ ⊢
    simp [hδ]

lemma coeff_lcomb_ns_ge (cs : List F) (hcs : cs.length = g * n) {c : ℕ} (hc : ¬c < n * (g + 1)) :
    (lcomb cs (matRows (nsMat g n δL Bc xs ys) (g * n) (n * (g + 1)))).coeff c = 0 := by
  rw [coeff_lcomb_matRows _ _ _ _ hcs]
  simp [hc]

/-- A combination solves the system for `i0` iff it is a non-speciality row for `i0`. -/
lemma lcomb_eq_rhs_iff (cs : List F) (hcs : cs.length = g * n) (i0 : ℕ) :
    lcomb cs (matRows (nsMat g n δL Bc xs ys) (g * n) (n * (g + 1))) =
        toPoly (nsRhs g n δL Bc xs ys i0) ↔
      ∀ j < n, ∀ d < g + 1, d + δL.getD j 0 ≤ g → nsRow Bc xs ys i0 0 j d =
        ∑ i ∈ Finset.range g, ∑ k ∈ Finset.range n,
          (if k = 0 then 0 else cs.getD (i * n + k) 0) * nsRow Bc xs ys i k j d := by
  constructor
  · intro h j hj d hd hδ
    have := congrArg (fun q ↦ q.coeff (j * (g + 1) + d)) h
    have hjd := div_mod_pair (i := j) hd
    have hc : j * (g + 1) + d < n * (g + 1) := by nlinarith
    simp only [lcomb_col g n δL Bc xs ys cs hcs hj hd, coeff_nsRhs, hjd.1, hjd.2, hc, hδ,
      and_self, ↓reduceIte] at this
    exact this.symm
  · intro h
    ext c
    by_cases hc : c < n * (g + 1)
    · have hg : 0 < g + 1 := Nat.succ_pos g
      have hj : c / (g + 1) < n := (Nat.div_lt_iff_lt_mul hg).2 hc
      have hd : c % (g + 1) < g + 1 := Nat.mod_lt _ hg
      have hcj : c = c / (g + 1) * (g + 1) + c % (g + 1) := (Nat.div_add_mod' c (g + 1)).symm
      rw [hcj, lcomb_col g n δL Bc xs ys cs hcs hj hd, coeff_nsRhs, ← hcj]
      simp only [hc, true_and]
      split_ifs with hδ
      · exact (h _ hj _ hd hδ).symm
      · rfl
    · rw [coeff_lcomb_ns_ge g n δL Bc xs ys cs hcs hc, coeff_nsRhs]
      simp [hc]

lemma nsCheck_iff (lam : List (List F)) : nsCheck n g δL Bc xs ys lam = true ↔
    ∀ i0 < g, ∀ j < n, ∀ d < g + 1, d + δL.getD j 0 ≤ g → nsRow Bc xs ys i0 0 j d =
      ∑ i ∈ Finset.range g, ∑ k ∈ Finset.range n,
        (if k = 0 then 0 else (lam.getD i0 []).getD (i * n + k) 0) * nsRow Bc xs ys i k j d := by
  simp only [nsCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not, decide_eq_true_eq]
  refine forall₂_congr fun i0 _ ↦ forall₂_congr fun j _ ↦ forall₂_congr fun d _ ↦ ?_
  exact or_iff_not_imp_left.trans (by simp only [not_not])

/-- **If any `lam` passes `nsCheck`, the computed one does.** -/
theorem nsCheck_lamOf {lam : List (List F)} (h : nsCheck n g δL Bc xs ys lam = true) :
    nsCheck n g δL Bc xs ys (lamOf g n δL Bc xs ys) = true := by
  rw [nsCheck_iff] at h ⊢
  intro i0 hi0
  set vs := matRows (nsMat g n δL Bc xs ys) (g * n) (n * (g + 1))
  set cs0 := (List.range (g * n)).map fun r ↦ (lam.getD i0 []).getD r 0
  have hcs0 : cs0.length = g * n := by simp [cs0]
  have hsol : linSolve vs (nsRhs g n δL Bc xs ys i0) ≠ none := by
    refine linSolve_complete_map (RingHom.id F) _ _ cs0 (by rw [hcs0, matRows_length]) ?_
    rw [Jac.lcombS_id, Polynomial.map_id, lcomb_eq_rhs_iff g n δL Bc xs ys cs0 hcs0]
    intro j hj d hd hδ
    rw [h i0 hi0 j hj d hd hδ]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hr : i * n + k < g * n := by
      have := Finset.mem_range.1 hi; have := Finset.mem_range.1 hk; nlinarith
    have : cs0.getD (i * n + k) 0 = (lam.getD i0 []).getD (i * n + k) 0 := by
      rw [List.getD_eq_getElem cs0 _ (by rw [hcs0]; exact hr)]
      simp [cs0]
    rw [this]
  obtain ⟨cs, hcs⟩ := Option.ne_none_iff_exists'.1 hsol
  obtain ⟨hlen, hl⟩ := linSolve_sound _ _ _ hcs
  rw [matRows_length] at hlen
  have hget : (lamOf g n δL Bc xs ys).getD i0 [] = cs := by
    rw [lamOf, List.getD_eq_getElem _ _ (by simpa using hi0), List.getElem_map,
      List.getElem_range, hcs, Option.getD_some]
  rw [hget]
  exact (lcomb_eq_rhs_iff g n δL Bc xs ys cs hlen i0).1 hl

end NS

section Det

variable (g n : ℕ) (Bc : List (BPoly F)) (xs : List F) (ys : List (List F))

/-- **The determinant certificate by linear solving.** -/
def lsOf : List (List (List F)) :=
  (List.range g).map fun i ↦ (leftInvL (matRows (detMat Bc xs ys i) n n) n).getD []

/-- **If any `Ls` passes `detCheck`, the computed one does.** -/
theorem detCheck_lsOf {Ls : List (List (List F))} (h : detCheck n g Bc xs ys Ls = true) :
    detCheck n g Bc xs ys (lsOf g n Bc xs ys) = true := by
  simp only [detCheck, List.all_eq_true, List.mem_range] at h ⊢
  intro i hi
  obtain ⟨Lm, hLm⟩ := Option.isSome_iff_exists.1 (leftInvL_complete _ n n (h i hi))
  rw [lsOf, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
    hLm, Option.getD_some]
  exact leftInvL_sound _ n n hLm

end Det

end Curves
