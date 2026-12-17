import VerifiedRisch.R2InfCurve
import VerifiedRisch.R2InfStepInv
import VerifiedRisch.R2PrimEltSpec

/-!
# Specs of the oracles at infinity (milestone 2, step 7)

`OSpec` (`R2InfStepInv`) says what an oracle for the residue algebra at infinity must do.

* `constPrde_spec`: the oracle over the constants (`K`'s derivation zero) meets it.

`ramPrde_spec` (`R2RamSpec`) is the ramified case in coordinates. `curvePrde` and
`splitPrde` have no proofs yet.
-/

namespace VerifiedRisch.R2

open Ech Differential

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (n : ℕ)

lemma getD_append_left' {β : Type*} (l₁ l₂ : List β) (d : β) (i : ℕ) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

lemma getD_append_right' {β : Type*} (l₁ l₂ : List β) (d : β) (i : ℕ) :
    (l₁ ++ l₂).getD (l₁.length + i) d = l₂.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

/-- **`constPrde` meets the oracle spec** when `K`'s derivation is zero and `R` is the matrix of
the derivation (`d i k`). -/
theorem constPrde_spec (hK : ∀ x : K, x′ = 0) (R : List (List α)) (d : ℕ → ℕ → K)
    (hd : ∀ i < n, ∀ k < n, d i k = M.sem ((R.getD i []).getD k O.zero)) :
    OSpec M n (constPrde O n R) d := by
  intro f hs π V _ hV
  refine ⟨V, fun l ↦ hK _, fun k hk ↦ ?_, fun ρ hρ ↦ ?_⟩
  · simp only [constPrde, List.length_map, List.length_range]
    rw [Finset.sum_eq_single k]
    · rw [List.getD_eq_getElem _ ([] : List α) (by simpa using hk), List.getElem_map,
        List.getElem_range, sem_unitK M n k k hk]
      simp
    · intro l hl hlk
      rw [List.getD_eq_getElem _ ([] : List α) (by simpa using Finset.mem_range.1 hl),
        List.getElem_map, List.getElem_range, sem_unitK M n l k hk]
      simp [Ne.symm hlk]
    · intro h; exact absurd (Finset.mem_range.2 hk) h
  · simp only [constPrde, List.mem_map, List.mem_range, List.length_map, List.length_range] at hρ ⊢
    obtain ⟨j, hj, rfl⟩ := hρ
    have hlen : (hs.map fun h ↦ O.neg (h.getD j O.zero)).length = hs.length := List.length_map _
    have h1 : ∀ p ∈ Finset.range hs.length,
        π p * M.sem (((hs.map fun h ↦ O.neg (h.getD j O.zero)) ++ (List.range n).map fun i ↦
          O.add ((R.getD i []).getD j O.zero) (if i = j then f else O.zero)).getD p O.zero) =
        -(π p * M.sem ((hs.getD p []).getD j O.zero)) := by
      intro p hp
      have hp := Finset.mem_range.1 hp
      rw [getD_append_left' _ _ _ _ (by rwa [hlen]), List.getD_eq_getElem _ _ (by simpa using hp),
        List.getElem_map, M.sem_neg, List.getD_eq_getElem _ _ hp]
      ring
    have h2 : ∀ l ∈ Finset.range n,
        V l * M.sem (((hs.map fun h ↦ O.neg (h.getD j O.zero)) ++ (List.range n).map fun i ↦
          O.add ((R.getD i []).getD j O.zero) (if i = j then f else O.zero)).getD
            (hs.length + l) O.zero) =
        d l j * V l + if l = j then M.sem f * V j else 0 := by
      intro l hl
      have hl := Finset.mem_range.1 hl
      rw [← hlen, getD_append_right', List.getD_eq_getElem _ _ (by simpa using hl),
        List.getElem_map, List.getElem_range, M.sem_add, hd l hl j hj]
      split_ifs with h
      · subst h; ring
      · rw [M.sem_zero]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (Finset.range n) j, Finset.sum_neg_distrib]
    simp only [Finset.mem_range.2 hj, ↓reduceIte]
    have := hV j hj
    rw [hK (V j), zero_add] at this
    linear_combination this

end VerifiedRisch.R2
