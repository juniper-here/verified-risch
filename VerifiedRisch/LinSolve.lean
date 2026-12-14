import VerifiedRisch.Spec

/-!
# Linear systems over the constants: checked answers

The `prde` of a `RischField` describes its solutions by a spanning family `hs` and linear
conditions `rows` on the constants. Asking for one particular equation, say `c₀ = 1`, needs the
solvability of a linear system `Σₖ ρₖ₊₁ dₖ = −ρ₀` (one per row `ρ`) in constants `dₖ`.

`linSolve` runs an untrusted Gauss–Jordan elimination, then checks its answer:

* a solution `ds`: every row vanishes at `1 :: ds`, and every `dₖ` is a constant
  (`linSolve_sound_some`);
* or a certificate of unsolvability: a combination of the rows whose first entry is non-zero and
  whose other entries vanish (`linSolve_sound_none`); then no `ds` at all works.

A failed check gives `none` ("gave up"), so both answers are proved whatever the elimination
does.
-/

open Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- `Σ aₖ xₖ` on codes, over the first `n` entries (missing entries count as `0`). -/
def dotC : ℕ → List α → List α → α
  | 0, _, _ => O.zero
  | n + 1, a, x => O.add (dotC n a x) (O.mul (a.getD n O.zero) (x.getD n O.zero))

/-- `Σᵣ λᵣ ρᵣ` on codes, entries `0, …, n − 1`. -/
def combRowsC (n : ℕ) (lam : List α) (rows : List (List α)) : List α :=
  (List.range n).map fun k ↦ dotC O rows.length lam (rows.map fun ρ ↦ ρ.getD k O.zero)

/-- One elimination step on the augmented rows `(A | b | track)`: pivot on column `j`. -/
def elimStep (j : ℕ) (st : List (ℕ × List α) × List (List α)) :
    List (ℕ × List α) × List (List α) :=
  match st.2.findIdx? (fun r ↦ !O.isZero (r.getD j O.zero)) with
  | none => st
  | some i =>
    let r := st.2.getD i []
    let r' := r.map fun a ↦ O.mul (O.inv (r.getD j O.zero)) a
    let red := fun (x : List α) ↦
      (List.zip x r').map fun p ↦ O.add p.1 (O.mul (O.neg (x.getD j O.zero)) p.2)
    ((j, r') :: st.1.map (fun p ↦ (p.1, red p.2)), (st.2.eraseIdx i).map red)

/-- The untrusted elimination. Unknowns `d₀, …, d_{m−1}`; each row `ρ` gives
`Σₖ ρₖ₊₁ dₖ = −ρ₀`. Returns `inl ds` (a candidate solution) or `inr λ` (a candidate certificate). -/
def linElim (m : ℕ) (rows : List (List α)) : List α ⊕ List α :=
  let nr := rows.length
  let aug := (List.range nr).map fun i ↦
    let ρ := rows.getD i []
    (List.range m).map (fun k ↦ ρ.getD (k + 1) O.zero) ++ [O.neg (ρ.getD 0 O.zero)] ++
      (List.range nr).map fun i' ↦ if i' = i then O.one else O.zero
  let st := (List.range m).foldl (fun st j ↦ elimStep O j st) ([], aug)
  match st.2.find? (fun r ↦ !O.isZero (r.getD m O.zero)) with
  | some r => .inr (r.drop (m + 1))
  | none => .inl ((List.range m).map fun k ↦
      match st.1.find? (·.1 == k) with
      | some p => p.2.getD m O.zero
      | none => O.zero)

/-- **Checked solution of the system**: `some (some ds)` (checked solution in constants),
`some none` (checked: no solution), `none` (the checks failed). -/
def linSolve (m : ℕ) (rows : List (List α)) : Option (Option (List α)) :=
  match linElim O m rows with
  | .inl ds =>
    if ds.length = m ∧ rows.all (fun ρ ↦ O.isZero (dotC O (m + 1) ρ (O.one :: ds))) ∧
        ds.all (fun d ↦ O.isZero (O.deriv d)) then some (some ds) else none
  | .inr lam =>
    let v := combRowsC O (m + 1) lam rows
    if !O.isZero (v.getD 0 O.zero) ∧ (List.range m).all (fun k ↦ O.isZero (v.getD (k + 1) O.zero))
    then some none else none

section Semantics

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

/-- `Σ_{k < n} aₖ xₖ`. -/
def dotN (n : ℕ) (a x : List K) : K := ∑ k ∈ Finset.range n, a.getD k 0 * x.getD k 0

lemma getD_map_sem (l : List α) (k : ℕ) : (l.map M.sem).getD k 0 = M.sem (l.getD k O.zero) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[k]? <;> simp [M.sem_zero]

lemma sem_dotC (n : ℕ) (a x : List α) :
    M.sem (dotC O n a x) = dotN n (a.map M.sem) (x.map M.sem) := by
  induction n with
  | zero => simp [dotC, dotN, M.sem_zero]
  | succ n ih =>
    rw [dotC, M.sem_add, M.sem_mul, ih, dotN, dotN, Finset.sum_range_succ, getD_map_sem,
      getD_map_sem]

omit [Differential K] in
/-- `combo` is `dotN` over any bound at least the length of the variables. -/
lemma combo_eq_dotN (a x : List K) (n : ℕ) (hn : x.length ≤ n) : combo a x = dotN n a x := by
  induction x generalizing a n with
  | nil => simp [combo, dotN]
  | cons y x ih =>
    cases a with
    | nil => simp [combo, dotN]
    | cons b a =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
      rw [combo_cons, ih a n (by simp at hn; omega), dotN, dotN, Finset.sum_range_succ']
      simp [add_comm]

/-- **A solution is checked.** -/
theorem linSolve_sound_some {m : ℕ} {rows : List (List α)} {ds : List α}
    (h : linSolve O m rows = some (some ds)) :
    ds.length = m ∧ (∀ ρ ∈ rows, combo (ρ.map M.sem) (1 :: ds.map M.sem) = 0) ∧
      ∀ d ∈ ds, (M.sem d)′ = 0 := by
  unfold linSolve at h
  split at h
  · split_ifs at h with hc
    obtain ⟨hl, hr, hd⟩ := hc
    cases h
    refine ⟨hl, fun ρ hρ ↦ ?_, fun d hd' ↦ ?_⟩
    · have := (M.isZero_iff _).1 (List.all_eq_true.1 hr ρ hρ)
      rw [sem_dotC] at this
      rw [combo_eq_dotN _ _ (m + 1) (by simp [hl])]
      simpa [M.sem_one] using this
    · have := (M.isZero_iff _).1 (List.all_eq_true.1 hd d hd')
      rwa [M.sem_deriv] at this
  · dsimp only at h
    split_ifs at h; simp at h

/-- **Unsolvability is checked.** -/
theorem linSolve_sound_none {m : ℕ} {rows : List (List α)}
    (h : linSolve O m rows = some none) (ds : List K) (hds : ds.length = m) :
    ∃ ρ ∈ rows, combo (ρ.map M.sem) (1 :: ds) ≠ 0 := by
  unfold linSolve at h
  split at h
  · split_ifs at h
    simp at h
  rename_i lam _
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨h0, hk⟩ := hc
  by_contra hall
  push Not at hall
  set v := combRowsC O (m + 1) lam rows
  -- the entries of `v`
  have hv : ∀ k < m + 1, M.sem (v.getD k O.zero) =
      ∑ r ∈ Finset.range rows.length, M.sem (lam.getD r O.zero) *
        M.sem ((rows.getD r []).getD k O.zero) := by
    intro k hk'
    simp only [v, combRowsC]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk']
    simp only [Option.map_some, Option.getD_some]
    rw [sem_dotC, dotN]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r < rows.length := by simpa using hr
    rw [getD_map_sem, getD_map_sem]
    congr 2
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr',
      List.getD_eq_getElem?_getD (l := rows), List.getElem?_eq_getElem hr']
    rfl
  set x : List K := 1 :: ds
  have hx : x.length = m + 1 := by simp [x, hds]
  -- `Σ_k v_k x_k = Σ_r λ_r (Σ_k ρ_{r,k} x_k) = 0`
  have hsum : ∑ k ∈ Finset.range (m + 1), M.sem (v.getD k O.zero) * x.getD k 0 = 0 := by
    rw [Finset.sum_congr rfl fun k hk' ↦ by rw [hv k (Finset.mem_range.1 hk')]]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hρ : rows.getD r [] ∈ rows := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hr)]
      exact List.getElem_mem _
    have := hall _ hρ
    rw [combo_eq_dotN _ _ (m + 1) hx.le, dotN] at this
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    convert mul_zero (M.sem (lam.getD r O.zero)) using 2
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans this
    rw [getD_map_sem]
  rw [Finset.sum_range_succ'] at hsum
  have hrest : ∑ k ∈ Finset.range m, M.sem (v.getD (k + 1) O.zero) * x.getD (k + 1) 0 = 0 :=
    Finset.sum_eq_zero fun k hk' ↦ by
      rw [(M.isZero_iff _).1 (List.all_eq_true.1 hk k (by simpa using hk')), zero_mul]
  rw [hrest, zero_add] at hsum
  simp only [x, List.getD_cons_zero, mul_one] at hsum
  exact (by simpa using h0 : ¬O.isZero (v.getD 0 O.zero) = true) ((M.isZero_iff _).2 hsum)

end Semantics

/-! ### The Risch equation from the parametric one -/

/-- `y′ + a y = b` in `K`, from the `prde` of a `RischField` and `linSolve`: `some (some y)`
(a solution), `some none` (no solution), `none` (gave up). -/
def rdeSolve (P : RischOps α) (a b : α) : Option (Option α) :=
  let hr := P.prde a [b]
  match linSolve P.O hr.1.length hr.2 with
  | some (some ds) => some (some (dotC P.O hr.1.length ds hr.1))
  | some none => some none
  | none => none

section Rde

variable {P : RischOps α} {K : Type*} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- **A returned solution solves the Risch equation.** -/
theorem rdeSolve_some {a b y : α} (h : rdeSolve P a b = some (some y)) :
    (R.M.sem y)′ + R.M.sem a * R.M.sem y = R.M.sem b := by
  have hspec := R.prde_spec a [b]
  unfold rdeSolve at h
  dsimp only at h
  generalize P.prde a [b] = hr at h hspec
  obtain ⟨hs, rows⟩ := hr
  dsimp only at h hspec
  split at h
  · rename_i ds hds
    cases h
    obtain ⟨hl, hrows, hcst⟩ := linSolve_sound_some R.M hds
    have := (hspec (R.M.sem (dotC P.O hs.length ds hs)) [1] rfl (by simp)).2
      ⟨ds.map R.M.sem, by simp [hl], by simpa using hcst, ?_, ?_⟩
    · simpa [combo] using this
    · rw [sem_dotC, combo_eq_dotN _ _ hs.length (by simp)]
    · intro ρ hρ
      obtain ⟨ρ, hρ', rfl⟩ := List.mem_map.1 hρ
      simpa using hrows ρ hρ'
  · simp at h
  · simp at h

/-- **`some none` is correct**: the Risch equation has no solution in `K`. -/
theorem rdeSolve_none {a b : α} (h : rdeSolve P a b = some none) (y : K) :
    y′ + R.M.sem a * y ≠ R.M.sem b := by
  have hspec := R.prde_spec a [b]
  unfold rdeSolve at h
  dsimp only at h
  generalize P.prde a [b] = hr at h hspec
  obtain ⟨hs, rows⟩ := hr
  dsimp only at h hspec
  intro hy
  split at h
  · simp at h
  · rename_i hn
    obtain ⟨ds, hl, -, -, hrows⟩ := (hspec y [1] rfl (by simp)).1 (by simpa [combo] using hy)
    obtain ⟨ρ, hρ, hne⟩ := linSolve_sound_none R.M hn ds (by simpa using hl)
    exact hne (by simpa using hrows (ρ.map R.M.sem) (List.mem_map.2 ⟨ρ, hρ, rfl⟩))
  · simp at h

end Rde

end VerifiedRisch
