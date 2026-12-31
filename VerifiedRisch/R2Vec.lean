import VerifiedRisch.R2Code

/-!
# Round 2: semantics of the row helpers (milestone 2, step 4b)
-/

open Polynomial Submodule

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma rsem_mkRow (len : ℕ) (f : ℕ → GPoly α) (j : ℕ) :
    rsem M (mkRow len f) j = if j < len then toPoly M (f j) else 0 := by
  simp only [rsem, ent, mkRow]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma toPoly_sumN (f : ℕ → GPoly α) (n : ℕ) :
    toPoly M (sumN O f n) = ∑ i ∈ Finset.range n, toPoly M (f i) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp [sumN, ih, Finset.sum_range_succ]

lemma rsem_tail (r : Row α) (j : ℕ) : rsem M r.tail j = rsem M r (j + 1) := by
  cases r <;> simp [rsem, ent]

lemma rsem_drop (m : ℕ) (r : Row α) (j : ℕ) : rsem M (r.drop m) j = rsem M r (j + m) := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    cases r with
    | nil => simp [rsem, ent]
    | cons a r => simp only [List.drop_succ_cons, ih]; rfl

lemma rsem_take (m : ℕ) (r : Row α) (j : ℕ) :
    rsem M (r.take m) j = if j < m then rsem M r j else 0 := by
  induction m generalizing r j with
  | zero => simp [rsem, ent]
  | succ m ih =>
    cases r with
    | nil => simp [rsem, ent]
    | cons a r =>
      cases j with
      | zero => simp
      | succ j => simp only [List.take_succ_cons, rsem_cons_succ, ih]; split_ifs <;> first | rfl | omega

lemma rsem_eq_sum_getD (c : Row α) (rs : List (Row α)) :
    rsem M (lcomb O c rs) =
      ∑ k ∈ Finset.range rs.length, rsem M c k • rsem M (rs.getD k []) := by
  induction rs generalizing c with
  | nil => cases c <;> funext j <;> simp [lcomb]
  | cons r rs ih =>
    cases c with
    | nil =>
      simp only [lcomb]
      ext j; simp [rsem, ent]
    | cons a c =>
      simp only [lcomb, rsem_rAdd, rsem_rSmul, ih, List.length_cons, Finset.sum_range_succ']
      simp [add_comm]

/-- The span of a list of rows is the span of their vectors. -/
lemma spanR_eq_span (L : List (Row α)) : spanR M L = span K[X] {v | ∃ r ∈ L, rsem M r = v} := by
  induction L with
  | nil => simp [spanR]
  | cons r L ih =>
    have : {v | ∃ s ∈ r :: L, rsem M s = v} = {rsem M r} ∪ {v | ∃ s ∈ L, rsem M s = v} := by
      ext v; simp [eq_comm]
    rw [spanR, ih, this, span_union]

lemma spanR_append (L L' : List (Row α)) : spanR M (L ++ L') = spanR M L ⊔ spanR M L' := by
  induction L with
  | nil => simp [spanR]
  | cons r L ih => simp [spanR, ih, sup_assoc]

lemma spanR_map_range (n : ℕ) (f : ℕ → Row α) :
    spanR M ((List.range n).map f) = span K[X] (Set.range fun i : Fin n ↦ rsem M (f i)) := by
  rw [spanR_eq_span]
  congr 1
  ext v
  simp only [List.mem_map, List.mem_range, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨r, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, i.2, rfl⟩, rfl⟩

lemma mem_spanR_map_range (n : ℕ) (f : ℕ → Row α) (v : ℕ → K[X]) :
    v ∈ spanR M ((List.range n).map f) ↔
      ∃ c : ℕ → K[X], v = ∑ i ∈ Finset.range n, c i • rsem M (f i) := by
  rw [spanR_map_range, mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i ↦ if h : i < n then c ⟨i, h⟩ else 0, ?_⟩
    rw [Finset.sum_range (fun i ↦ (if h : i < n then c ⟨i, h⟩ else 0) • rsem M (f i))]
    simp
  · rintro ⟨c, rfl⟩
    exact ⟨fun i ↦ c i, by rw [Finset.sum_range (fun i ↦ c i • rsem M (f i))]⟩

/-- A product of codes is the product of the polynomials. -/
lemma toPoly_foldr_mul (l : List (GPoly α)) : toPoly M (prodC O l) = (l.map (toPoly M)).prod := by
  induction l with
  | nil => simp [prodC, toPoly_cons, M.sem_one]
  | cons a l ih => simp only [prodC] at ih ⊢; simp [ih]

lemma toPoly_prodC_replicate (p : GPoly α) (j : ℕ) : toPoly M (prodC O (List.replicate j p)) = toPoly M p ^ j := by
  rw [toPoly_foldr_mul, List.map_replicate, List.prod_replicate]

end VerifiedRisch.R2
