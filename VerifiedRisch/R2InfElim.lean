import VerifiedRisch.R2InfStepInv

/-!
# The loop at infinity: elimination keeps the true solution

`elimOne_sem`, `elimC_sem`: eliminating a parameter by a condition with constant coefficients
(dropping `π_q`) keeps the invariants, and the remaining parameters still reproduce the true
solution and meet the conditions.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (n : ℕ)

/-- `π` without the parameter `q`. -/
def dropP (q : ℕ) (π : ℕ → K) : ℕ → K := fun p ↦ if p < q then π p else π (p + 1)

lemma ev_eraseIdx (u : List α) (π : ℕ → K) (q N : ℕ) (hu : u.length ≤ N) (hq : q < N) :
    VerifiedRisch.ev M (u.eraseIdx q) (dropP q π) =
      VerifiedRisch.ev M u π - M.sem (u.getD q O.zero) * π q := by
  obtain ⟨m, rfl⟩ : ∃ m, N = q + 1 + m := ⟨N - q - 1, by omega⟩
  have hl : (u.eraseIdx q).length ≤ q + m := by
    rw [List.length_eraseIdx]; split_ifs <;> omega
  rw [ev_eq_sum M _ _ (q + m) hl, ev_eq_sum M u π (q + 1 + m) hu,
    Finset.sum_range_add _ q m, Finset.sum_range_add _ (q + 1) m, Finset.sum_range_succ]
  have h1 : ∑ p ∈ Finset.range q, M.sem ((u.eraseIdx q).getD p O.zero) * dropP q π p =
      ∑ p ∈ Finset.range q, M.sem (u.getD p O.zero) * π p :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hp := Finset.mem_range.1 hp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx_of_lt hp,
        ← List.getD_eq_getElem?_getD, dropP, ite_eq_left hp]
  have h2 : ∑ x ∈ Finset.range m, M.sem ((u.eraseIdx q).getD (q + x) O.zero) * dropP q π (q + x) =
      ∑ x ∈ Finset.range m, M.sem (u.getD (q + 1 + x) O.zero) * π (q + 1 + x) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx_of_ge (by omega),
        ← List.getD_eq_getElem?_getD, dropP, ite_eq_right (by omega),
        show q + x + 1 = q + 1 + x by omega]
  rw [h1, h2]; ring


lemma sem_getD_fSmul (a : α) (u : List α) (q : ℕ) :
    M.sem ((fSmul O a u).getD q O.zero) = M.sem a * M.sem (u.getD q O.zero) := by
  by_cases hq : q < u.length
  · rw [fSmul, List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map, M.sem_mul,
      List.getD_eq_getElem _ _ hq]
  · rw [List.getD_eq_default _ _ (by simpa [fSmul] using hq),
      List.getD_eq_default _ _ (by omega), M.sem_zero, mul_zero]

omit [Differential K] in
lemma length_substF_le (q N : ℕ) (r f : List α) (hq : q < N) (hr : r.length ≤ N)
    (hf : f.length ≤ N) : (substF O q r f).length ≤ N - 1 := by
  rw [substF, List.length_eraseIdx, length_fAdd, length_fSmul]
  split_ifs <;> omega

/-- **Substituting a parameter.** If `r_q = 1` and `r` vanishes at `π`, then dropping `π_q`
after the substitution changes no value. -/
lemma ev_substF (q N : ℕ) (r f : List α) (π : ℕ → K) (hq : q < N) (hr : r.length ≤ N)
    (hf : f.length ≤ N) (h1 : M.sem (r.getD q O.zero) = 1) (h0 : VerifiedRisch.ev M r π = 0) :
    VerifiedRisch.ev M (substF O q r f) (dropP q π) = VerifiedRisch.ev M f π := by
  rw [substF, ev_eraseIdx M _ π q N (by rw [length_fAdd, length_fSmul]; omega) hq,
    ev_fAdd, ev_fSmul, h0, sem_getD_fAdd, sem_getD_fSmul, h1, M.sem_neg]
  ring


lemma pivotFrom_spec (k q : ℕ) (ρ : List α) (h : pivotFrom O k ρ = some q) :
    k ≤ q ∧ q < ρ.length ∧ M.sem (ρ.getD q O.zero) ≠ 0 := by
  have hm := List.mem_of_getLast? h
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hm
  refine ⟨hm.2.1, hm.1, fun h0 ↦ ?_⟩
  rw [← M.isZero_iff] at h0; rw [h0] at hm; exact absurd hm.2.2 (by simp)

omit [Differential K] in
lemma constRow_spec (q : ℕ) (ρ r : List α) (h : constRow O q ρ = some r) :
    r = fSmul O (O.inv (ρ.getD q O.zero)) ρ := by
  simp only [constRow] at h; split_ifs at h; exact (Option.some.inj h).symm

/-- **One elimination keeps the true solution**: with `π_q` dropped. -/
theorem elimOne_sem (Gs : List (Row α)) (e : List ℤ) (y : ℕ → K[X]) (c : ℕ → K) (j : ℤ)
    (k : ℕ) (hk : Gs.length ≤ k) (st st' : ISt α) (h : elimOne O k st = some st')
    (hI : IInv n Gs st) (π : ℕ → K) (hS : ISem M n Gs e y c j st π) :
    IInv n Gs st' ∧ ∃ π', ISem M n Gs e y c j st' π' := by
  obtain ⟨hc, hm, hy, hr⟩ := hS
  simp only [elimOne] at h
  split at h
  · exact absurd h (by simp)
  rename_i i hi
  have hiR := List.mem_range.1 (List.mem_of_find?_eq_some hi)
  set ρ := st.rows.getD i [] with hρ
  have hρm : ρ ∈ st.rows := by rw [hρ, List.getD_eq_getElem _ _ hiR]; exact List.getElem_mem _
  split at h
  · exact absurd h (by simp)
  rename_i q hq
  split at h
  · exact absurd h (by simp)
  rename_i r hr'
  obtain ⟨hkq, hqρ, hρq⟩ := pivotFrom_spec M k q ρ hq
  have hrr := constRow_spec q ρ r hr'
  have hρn := hI.rlen ρ hρm
  have hrn : r.length ≤ st.np := by rw [hrr, length_fSmul]; exact hρn
  have hq1 : M.sem (r.getD q O.zero) = 1 := by
    rw [hrr, sem_getD_fSmul, M.sem_inv, inv_mul_cancel₀ hρq]
  have hr0 : VerifiedRisch.ev M r π = 0 := by rw [hrr, ev_fSmul, hr ρ hρm, mul_zero]
  have hqN : q < st.np := by omega
  simp only [Option.some.injEq] at h; subst h
  have hsub : ∀ f : List α, f.length ≤ st.np →
      VerifiedRisch.ev M (substF O q r f) (dropP q π) = VerifiedRisch.ev M f π :=
    fun f hf ↦ ev_substF M q st.np r f π hqN hrn hf hq1 hr0
  have hys : ∀ i', (st.ys.map (·.map (substF O q r))).getD i' [] =
      (st.ys.getD i' []).map (substF O q r) := fun i' ↦ by
    by_cases hi' : i' < st.ys.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map,
        List.getD_eq_getElem _ _ hi']
    · rw [List.getD_eq_default _ _ (by simpa using hi'), List.getD_eq_default _ _ (by omega),
        List.map_nil]
  have hco : ∀ (p : List (List α)), FL st.np p → ∀ l,
      (p.map (substF O q r)).getD l [] = [] ∧ (p.getD l []) = [] ∨
      (p.map (substF O q r)).getD l [] = substF O q r (p.getD l []) := fun p hp l ↦ by
    by_cases hl : l < p.length
    · right; rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
        List.getD_eq_getElem _ _ hl]
    · left
      exact ⟨List.getD_eq_default _ _ (by simpa using hl), List.getD_eq_default _ _ (by omega)⟩
  have hFL : ∀ (p : List (List α)), FL st.np p → FL (st.np - 1) (p.map (substF O q r)) :=
    fun p hp l ↦ by
      rcases hco p hp l with ⟨h1, -⟩ | h1 <;> rw [h1]
      · simp
      · exact length_substF_le q st.np r _ hqN hrn (hp l)
  have hpo : ∀ (p : List (List α)), FL st.np p →
      polyOf M (p.map (substF O q r)) (dropP q π) = polyOf M p π := fun p hp ↦ by
    ext l; rw [coeff_polyOf, coeff_polyOf]
    rcases hco p hp l with ⟨h1, h2⟩ | h1 <;> rw [h1]
    · rw [h2, ev_nil, ev_nil]
    · exact hsub _ (hp l)
  have hrow : ∀ ρ' ∈ ((st.rows.eraseIdx i).map (substF O q r)).filter fun ρ ↦ !ρ.all O.isZero,
      ∃ ρ0 ∈ st.rows, ρ' = substF O q r ρ0 := fun ρ' h' ↦ by
    obtain ⟨ρ0, h0, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h').1
    exact ⟨ρ0, List.mem_of_mem_eraseIdx h0, rfl⟩
  refine ⟨⟨by simp [hI.ylen], fun i' ↦ ?_, fun ρ' h' ↦ ?_, show Gs.length ≤ st.np - 1 by omega⟩,
    dropP q π, fun p ↦ ?_, fun m hm' ↦ ?_, fun i' hi' ↦ ?_, fun ρ' h' ↦ ?_⟩
  · rw [hys]; exact hFL _ (hI.qlen i')
  · obtain ⟨ρ0, h0, rfl⟩ := hrow ρ' h'
    exact length_substF_le q st.np r _ hqN hrn (hI.rlen ρ0 h0)
  · simp only [dropP]; split_ifs <;> exact hc _
  · rw [dropP, ite_eq_left (by omega)]; exact hm m hm'
  · rw [hys, hpo _ (hI.qlen i')]; exact hy i' hi'
  · obtain ⟨ρ0, h0, rfl⟩ := hrow ρ' h'
    rw [hsub _ (hI.rlen ρ0 h0)]; exact hr ρ0 h0

theorem elimC_sem (Gs : List (Row α)) (e : List ℤ) (y : ℕ → K[X]) (c : ℕ → K) (j : ℤ)
    (k : ℕ) (hk : Gs.length ≤ k) : ∀ (m : ℕ) (st : ISt α), IInv n Gs st → ∀ π : ℕ → K,
    ISem M n Gs e y c j st π →
      IInv n Gs (elimC O k m st) ∧ ∃ π', ISem M n Gs e y c j (elimC O k m st) π'
  | 0, st, hI, π, hS => ⟨hI, π, hS⟩
  | m + 1, st, hI, π, hS => by
    simp only [elimC]
    split
    · rename_i st' h
      obtain ⟨hI', π', hS'⟩ := elimOne_sem M n Gs e y c j k hk st st' h hI π hS
      exact elimC_sem Gs e y c j k hk m st' hI' π' hS'
    · exact ⟨hI, π, hS⟩

end VerifiedRisch.R2
