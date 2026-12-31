import VerifiedRisch.KtEch

/-!
# Echelon form over K[t] with a modulus for each column

`echMod O qs rows` is an echelon form of `rows` together with the vectors `q_j e_j`, `qs = [q_0, q_1, …]` (`spanR_echMod`, `isEch_echMod`). The vectors
`q_j e_j` are not stored: column `j` is cleared against `q_j e_j` when its turn comes, and the entries of the later columns are reduced modulo their `q_i`
after each column. So no entry grows past its modulus, and the number of rows stays the same.
-/

open Polynomial Submodule

set_option linter.unusedSectionVars false

namespace VerifiedRisch.Ech

open GPoly

variable {α K : Type*} [Field K] [Differential K]

section Ops

variable (O : COps α)

/-- The row `a e_j`. -/
def unitRow (j : ℕ) (a : GPoly α) : Row α := List.replicate j [] ++ [a]

/-- The entries from column `k` on reduced modulo the `qs`. -/
def redRow : ℕ → List (GPoly α) → Row α → Row α
  | k + 1, qs, a :: r => a :: redRow k qs r
  | 0, q :: qs, a :: r => (divMod O a q).2 :: redRow 0 qs r
  | _, _, _ => []

/-- Echelon form from column `j` on, of the rows and the `q e_j, …`. -/
def echModAux : List (GPoly α) → ℕ → List (Row α) → List (Row α)
  | [], _, _ => []
  | q :: qs, j, rows =>
    let e := elimCol O j (unitRow j q) rows
    if GPoly.isZero O (ent j e.1) then echModAux qs (j + 1) ((e.1 :: e.2).map (redRow O (j + 1) qs))
    else redRow O (j + 1) qs e.1 :: echModAux qs (j + 1) (e.2.map (redRow O (j + 1) qs))

/-- **Echelon form** of rows with `qs.length` columns together with the `q_j e_j`. -/
def echMod (qs : List (GPoly α)) (rows : List (Row α)) : List (Row α) := echModAux O qs 0 rows

end Ops

variable {O : COps α} (M : CField α K O)

lemma rsem_unitRow (j : ℕ) (a : GPoly α) (i : ℕ) : rsem M (unitRow j a) i = if i = j then toPoly M a else 0 := by
  rw [rsem, ent, unitRow, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate]
  split_ifs with h1 h2 h2
  · omega
  · simp [h1]
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp

/-- The span of the `q e_j, …`. -/
noncomputable def modR : ℕ → List (GPoly α) → Submodule K[X] (ℕ → K[X])
  | _, [] => ⊥
  | j, q :: qs => (K[X] ∙ rsem M (unitRow j q)) ⊔ modR (j + 1) qs

lemma modR_le_iff {P : Submodule K[X] (ℕ → K[X])} : ∀ {qs : List (GPoly α)} {j : ℕ},
    modR M j qs ≤ P ↔ ∀ i (hi : i < qs.length), rsem M (unitRow (j + i) qs[i]) ∈ P
  | [], j => by simp [modR]
  | q :: qs, j => by
    rw [modR, sup_le_iff, span_singleton_le_iff_mem, modR_le_iff]
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun h ↦ ⟨h 0 (Nat.succ_pos _), fun i hi ↦ ?_⟩⟩
    · cases i with
      | zero => simpa using h1
      | succ i => rw [← add_assoc, add_right_comm]; exact h2 i (Nat.lt_of_succ_lt_succ hi)
    · rw [add_right_comm]; exact h (i + 1) (Nat.succ_lt_succ hi)

/-- The vectors that vanish outside of the columns and are divisible by the `q`s there. -/
lemma mem_modR : ∀ {qs : List (GPoly α)} {j : ℕ} {v : ℕ → K[X]}, v ∈ lowZero j ⊓ supp (j + qs.length) →
    (∀ i (hi : i < qs.length), toPoly M qs[i] ∣ v (j + i)) → v ∈ modR M j qs
  | [], j, v, h, _ => by rwa [List.length_nil, add_zero, lowZero_inf_supp] at h
  | q :: qs, j, v, h, hd => by
    obtain ⟨c, hc⟩ := hd 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at hc
    have e : v = c • rsem M (unitRow j q) + (v - c • rsem M (unitRow j q)) := by abel
    rw [e]
    refine add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self _))) (mem_sup_right (mem_modR ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ fun i hi ↦ ?_))
    · rw [Pi.sub_apply, Pi.smul_apply, rsem_unitRow]
      split_ifs with h1
      · subst h1; rw [hc, smul_eq_mul]; ring
      · rw [h.1 i (by omega)]; simp
    · rw [Pi.sub_apply, Pi.smul_apply, rsem_unitRow, h.2 i (by simp; omega), ite_eq_right (by omega)]; simp
    · rw [Pi.sub_apply, Pi.smul_apply, rsem_unitRow, ite_eq_right (by omega), smul_zero, sub_zero]
      rw [add_right_comm]; exact hd (i + 1) (Nat.succ_lt_succ hi)

lemma modR_le (j : ℕ) (qs : List (GPoly α)) : modR M j qs ≤ lowZero j ⊓ supp (j + qs.length) :=
  (modR_le_iff M).2 fun i hi ↦ ⟨fun k hk ↦ by rw [rsem_unitRow, ite_eq_right (by omega)], fun k hk ↦ by rw [rsem_unitRow, ite_eq_right (by omega)]⟩

lemma redRow_spec : ∀ (k : ℕ) (qs : List (GPoly α)) (r : Row α), (∀ i < k, rsem M (redRow O k qs r) i = rsem M r i) ∧
    (∀ i (hi : i < qs.length), toPoly M qs[i] ∣ rsem M r (k + i) - rsem M (redRow O k qs r) (k + i)) ∧ ∀ i, k + qs.length ≤ i → rsem M (redRow O k qs r) i = 0
  | k, qs, [] => by
    have : redRow O k qs [] = [] := by cases k <;> cases qs <;> rfl
    simp [this]
  | 0, [], a :: r => by simp [redRow]
  | 0, q :: qs, a :: r => by
    obtain ⟨-, h2, h3⟩ := redRow_spec 0 qs r
    simp only [zero_add] at h2 h3 ⊢
    refine ⟨by simp, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · cases i with
      | zero =>
        have := divMod_spec M a q
        exact ⟨toPoly M (divMod O a q).1, by rw [redRow, rsem_cons_zero, rsem_cons_zero, this, List.getElem_cons_zero]; ring⟩
      | succ i => exact h2 i (Nat.lt_of_succ_lt_succ hi)
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by simp at hi; omega⟩
      exact h3 i (by simpa using hi)
  | k + 1, qs, a :: r => by
    obtain ⟨h1, h2, h3⟩ := redRow_spec k qs r
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · cases i with
      | zero => simp [redRow]
      | succ i => exact h1 i (Nat.lt_of_succ_lt_succ hi)
    · rw [add_right_comm]; exact h2 i hi
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact h3 i (by omega)

/-- Reduction changes a row by an element of the span of the later `q e`. -/
lemma redRow_sub {j : ℕ} {qs : List (GPoly α)} {r : Row α} (h : rsem M r ∈ supp (j + qs.length)) :
    rsem M r - rsem M (redRow O j qs r) ∈ modR M j qs := by
  obtain ⟨h1, h2, h3⟩ := redRow_spec M j qs r
  exact mem_modR M ⟨fun i hi ↦ by rw [Pi.sub_apply, h1 i hi, sub_self], fun i hi ↦ by rw [Pi.sub_apply, h i hi, h3 i hi, sub_zero]⟩ h2

lemma spanR_map_redRow {j : ℕ} {qs : List (GPoly α)} {L : List (Row α)} (h : ∀ r ∈ L, rsem M r ∈ supp (j + qs.length)) :
    spanR M (L.map (redRow O j qs)) ⊔ modR M j qs = spanR M L ⊔ modR M j qs := by
  refine le_antisymm (sup_le ((spanR_le_iff M _ _).2 fun r hr ↦ ?_) le_sup_right) (sup_le ((spanR_le_iff M _ _).2 fun r hr ↦ ?_) le_sup_right)
  · obtain ⟨r, hm, rfl⟩ := List.mem_map.1 hr
    rw [← sub_sub_cancel (rsem M r) (rsem M (redRow O j qs r))]
    exact sub_mem (mem_sup_left (mem_spanR M _ hm)) (mem_sup_right (redRow_sub M (h r hm)))
  · rw [← sub_add_cancel (rsem M r) (rsem M (redRow O j qs r))]
    exact add_mem (mem_sup_right (redRow_sub M (h r hr))) (mem_sup_left (mem_spanR M _ (List.mem_map_of_mem hr)))

/-- What one column does. -/
lemma column {q : GPoly α} {qs : List (GPoly α)} {j : ℕ} {rows : List (Row α)} (h : ∀ r ∈ rows, rsem M r ∈ lowZero j ⊓ supp (j + (q :: qs).length)) :
    let e := elimCol O j (unitRow j q) rows
    (∀ r ∈ e.1 :: e.2, rsem M r ∈ lowZero j ⊓ supp (j + (q :: qs).length)) ∧ (∀ r ∈ (e.1 :: e.2).map (redRow O (j + 1) qs), rsem M r ∈ lowZero j ⊓ supp (j + (q :: qs).length)) ∧
      (∀ r ∈ e.2.map (redRow O (j + 1) qs), rsem M r j = 0) ∧ rsem M (redRow O (j + 1) qs e.1) j = rsem M e.1 j ∧
      spanR M ((e.1 :: e.2).map (redRow O (j + 1) qs)) ⊔ modR M (j + 1) qs = spanR M rows ⊔ modR M j (q :: qs) := by
  intro e
  have hE := elimCol_spanR (O := O) M j (unitRow j q) rows
  have hl : j + (q :: qs).length = j + 1 + qs.length := by simp; omega
  have h1 : ∀ r ∈ e.1 :: e.2, rsem M r ∈ lowZero j ⊓ supp (j + (q :: qs).length) := (spanR_le_iff M _ _).1 (hE.le.trans ((spanR_le_iff M _ _).2 fun r hr ↦ by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact (modR_le_iff M (qs := q :: qs)).1 (modR_le M j _) 0 (Nat.succ_pos _)
    · exact h r hr))
  have h2 : ∀ r, ∀ i < j + 1, rsem M (redRow O (j + 1) qs r) i = rsem M r i := fun r ↦ (redRow_spec M (j + 1) qs r).1
  refine ⟨h1, fun r hr ↦ ?_, fun r hr ↦ ?_, h2 _ j (by omega), ?_⟩
  · obtain ⟨r, hm, rfl⟩ := List.mem_map.1 hr
    exact ⟨fun i hi ↦ by rw [h2 r i (by omega)]; exact (h1 r hm).1 i hi, fun i hi ↦ (redRow_spec M (j + 1) qs r).2.2 i (by omega)⟩
  · obtain ⟨r, hm, rfl⟩ := List.mem_map.1 hr
    rw [h2 r j (by omega)]; exact elimCol_zero M j _ _ r hm
  · rw [spanR_map_redRow M fun r hr ↦ hl ▸ (h1 r hr).2, hE, spanR, modR, sup_comm (K[X] ∙ _) (spanR M rows), sup_assoc]

lemma lowZero_succ {j : ℕ} {v : ℕ → K[X]} (h : v ∈ lowZero j) (h0 : v j = 0) : v ∈ lowZero (j + 1) := fun i hi ↦
  (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h i) fun h ↦ h ▸ h0

lemma echModAux_spec : ∀ (qs : List (GPoly α)) (j : ℕ) (rows : List (Row α)), (∀ r ∈ rows, rsem M r ∈ lowZero j ⊓ supp (j + qs.length)) →
    spanR M (echModAux O qs j rows) = spanR M rows ⊔ modR M j qs ∧ IsEch M j (echModAux O qs j rows)
  | [], j, rows, h => by
    have := (spanR_le_iff M _ _).2 h
    rw [List.length_nil, add_zero, lowZero_inf_supp, le_bot_iff] at this
    rw [this]; exact ⟨by simp [echModAux, spanR, modR], trivial⟩
  | q :: qs, j, rows, h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := column M h
    have hl : j + (q :: qs).length = j + 1 + qs.length := by simp; omega
    rw [hl] at h2
    rw [echModAux]
    split_ifs with hz
    · obtain ⟨a, b⟩ := echModAux_spec qs (j + 1) ((_ :: _).map (redRow O (j + 1) qs)) fun r hr ↦ ⟨lowZero_succ (h2 r hr).1 (by
        rcases List.mem_cons.1 hr with rfl | hr
        · rw [h4]; exact (isZero_iff M _).1 hz
        · exact h3 r hr), (h2 r hr).2⟩
      exact ⟨a.trans h5, b.mono M (Nat.le_succ j)⟩
    · obtain ⟨a, b⟩ := echModAux_spec qs (j + 1) (List.map (redRow O (j + 1) qs) _) fun r hr ↦
        ⟨lowZero_succ (h2 r (List.mem_cons_of_mem _ hr)).1 (h3 r hr), (h2 r (List.mem_cons_of_mem _ hr)).2⟩
      refine ⟨?_, j, le_rfl, (h2 _ (List.mem_cons_self ..)).1, ?_, b⟩
      · rw [spanR, a, ← h5, List.map_cons, spanR, sup_assoc]
      · rw [h4]; exact fun h0 ↦ hz ((isZero_iff M _).2 h0)

/-- **The span of `echMod`.** -/
theorem spanR_echMod {qs : List (GPoly α)} {rows : List (Row α)} (h : ∀ r ∈ rows, rsem M r ∈ supp qs.length) :
    spanR M (echMod O qs rows) = spanR M rows ⊔ modR M 0 qs :=
  (echModAux_spec M qs 0 rows fun r hr ↦ ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by rw [zero_add]; exact h r hr⟩).1

/-- **The output is in echelon form.** -/
theorem isEch_echMod {qs : List (GPoly α)} {rows : List (Row α)} (h : ∀ r ∈ rows, rsem M r ∈ supp qs.length) : IsEch M 0 (echMod O qs rows) :=
  (echModAux_spec M qs 0 rows fun r hr ↦ ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by rw [zero_add]; exact h r hr⟩).2

end VerifiedRisch.Ech
