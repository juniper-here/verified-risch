import VerifiedRisch.KtFacts

/-!
# The conditions reported by `prdeKt`, read over `K(t)`

`prdeKt` reports two kinds of linear condition on `(c, d)`: `cᵢ = dᵢ` for each of the `k`
right-hand sides, and the conditions of `polyPrde`, shifted past the `cᵢ`. At constants
`c = ι κ`, `d = ι δ` (`ι : K → K(t)`), they say exactly `κᵢ = δᵢ` and `polyPrde`'s conditions
on `δ` (`kt_rows_iff`).
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- The condition rows of `prdeKt`, as codes over `K`. -/
def ktRows (O : COps α) (k : ℕ) (rows : List (List α)) : List (List (GFrac α)) :=
  (List.range k).map (fun i ↦
      (fAdd O (fUnit O i) (fSmul O (O.neg O.one) (fUnit O (k + i)))).map (liftC O)) ++
    rows.map fun ρ ↦ (List.replicate k O.zero ++ ρ).map (liftC O)

lemma getD_append_eq {β : Type*} (l₁ l₂ : List β) (p : ℕ) (d : β) :
    (l₁ ++ l₂).getD p d = if p < l₁.length then l₁.getD p d else l₂.getD (p - l₁.length) d := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      ← List.getD_eq_getElem?_getD]

lemma le_foldr_max' (l : List ℕ) (k x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max k := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

lemma le_foldr_max_init (l : List ℕ) (k : ℕ) : k ≤ l.foldr max k := by
  induction l with
  | nil => simp
  | cons y l ih => exact ih.trans (le_max_right _ _)

variable {O : COps α} {K : Type u} [Field K] [Differential K] (M : CField α K O)

local notation "ι" => algebraMap K (RatFunc K)

lemma ev_replicate_append (k : ℕ) (ρ : List α) (π : ℕ → K) :
    ev M (List.replicate k O.zero ++ ρ) π = ev M ρ fun p ↦ π (k + p) := by
  rw [ev, List.length_append, List.length_replicate, Finset.sum_range_add, ev,
    Finset.sum_eq_zero fun p hp ↦ ?_, zero_add]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [getD_append_eq, ite_eq_right_of_eq_false _ _ (eq_false (by simp)), List.length_replicate,
      Nat.add_sub_cancel_left]
  · rw [Finset.mem_range] at hp
    rw [getD_append_eq, ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hp)),
      List.getD_replicate, M.sem_zero, zero_mul]
    exact hp

lemma sem_liftC_map (ρ : List α) :
    (ρ.map (liftC O)).map (GFrac.sem M) = ρ.map fun a ↦ ι (M.sem a) := by
  rw [List.map_map]
  exact List.map_congr_left fun a _ ↦ sem_liftC M a

/-- **The conditions, read over `K(t)`.** -/
theorem kt_rows_iff (k : ℕ) (rows : List (List α)) (cs ds : List (RatFunc K)) (hk : cs.length = k)
    (κ δ : ℕ → K) (hκ : ∀ p, cs.getD p 0 = ι (κ p)) (hδ : ∀ p, ds.getD p 0 = ι (δ p)) :
    (∀ ρ ∈ (ktRows O k rows).map (·.map (GFrac.sem M)), combo ρ (cs ++ ds) = 0) ↔
      (∀ i < k, κ i = δ i) ∧ ∀ ρ ∈ rows, ev M ρ δ = 0 := by
  set χ : ℕ → K := fun p ↦ if p < k then κ p else δ (p - k)
  have hχ : ∀ p, (cs ++ ds).getD p 0 = ι (χ p) := fun p ↦ by
    rw [getD_append_eq, hk]
    simp only [χ]
    split_ifs
    · exact hκ p
    · exact hδ _
  have hrow : ∀ ρ : List α, combo (ρ.map (GFrac.sem M ∘ liftC O)) (cs ++ ds) =
      ι (ev M ρ χ) := fun ρ ↦ by
    rw [← List.map_map, sem_liftC_map, combo_map_sem M ρ _ χ hχ]
  have hshift : (fun p ↦ χ (k + p)) = δ := funext fun p ↦ by simp [χ]
  simp only [ktRows, List.map_append, List.map_map, List.mem_append, List.mem_map,
    List.mem_range, Function.comp]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun ρ hρ ↦ ?_⟩
    · have := h _ (Or.inl ⟨i, hi, rfl⟩)
      rw [hrow, ev_fAdd, ev_fSmul, ev_fUnit, ev_fUnit, M.sem_neg, M.sem_one] at this
      simp only [χ, hi, show ¬k + i < k by omega, ite_true, ite_false, Nat.add_sub_cancel_left] at this
      have := (algebraMap K (RatFunc K)).injective (this.trans (map_zero _).symm)
      linear_combination this
    · have := h _ (Or.inr ⟨ρ, hρ, rfl⟩)
      rw [← List.map_append, hrow, ev_replicate_append, hshift] at this
      exact (algebraMap K (RatFunc K)).injective (this.trans (map_zero _).symm)
  · rintro ⟨h1, h2⟩ ρ (⟨i, hi, rfl⟩ | ⟨ρ, hρ, rfl⟩)
    · rw [hrow, ev_fAdd, ev_fSmul, ev_fUnit, ev_fUnit, M.sem_neg, M.sem_one]
      simp only [χ, hi, show ¬k + i < k by omega, ite_true, ite_false, Nat.add_sub_cancel_left, h1 i hi]
      simp
    · rw [← List.map_append, hrow, ev_replicate_append, hshift, h2 ρ hρ, map_zero]

end VerifiedRisch
