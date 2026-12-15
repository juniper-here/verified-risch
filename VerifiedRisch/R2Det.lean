import VerifiedRisch.R2Vec
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Round 2: the determinant by expansion along the first row (milestone 2, step 4b)
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

/-- The matrix of the first `k` rows and columns. -/
noncomputable def matOf (k : ℕ) (rows : List (Row α)) : Matrix (Fin k) (Fin k) K[X] :=
  Matrix.of fun i j ↦ rsem M (rows.getD i []) j

lemma rsem_delCol (k j : ℕ) (r : Row α) (i : ℕ) :
    rsem M (delCol k j r) i = if i < k then (if i < j then rsem M r i else rsem M r (i + 1))
      else 0 := by
  rw [delCol, rsem_mkRow]
  split_ifs <;> rfl

lemma rsem_getD_map_delCol (k j : ℕ) (L : List (Row α)) (i i' : ℕ) (hi' : i' < k) :
    rsem M ((L.map (delCol k j)).getD i []) i' =
      if i' < j then rsem M (L.getD i []) i' else rsem M (L.getD i []) (i' + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases L[i]? with
  | none => simp [rsem, ent]
  | some r => simp [rsem_delCol, hi']

/-- **`detL` is the determinant.** -/
theorem toPoly_detL (k : ℕ) (rows : List (Row α)) :
    toPoly M (detL O k rows) = (matOf M k rows).det := by
  induction k generalizing rows with
  | zero => simp [detL, M.sem_one]
  | succ k ih =>
    rw [detL, toPoly_sumN, Matrix.det_succ_row_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toPoly_mul, ih]
    have hm : matOf M k ((rows.tail).map (delCol k j)) =
        (matOf M (k + 1) rows).submatrix Fin.succ j.succAbove := by
      ext i i'
      simp only [matOf, Matrix.of_apply, Matrix.submatrix_apply]
      rw [rsem_getD_map_delCol M k j _ i i' i'.2, Fin.succAbove]
      have : rows.tail.getD i [] = rows.getD (i + 1) [] := by
        cases rows <;> simp
      rw [this]
      split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]
      · omega
    rw [hm]
    have h0 : toPoly M (ent j (rows.headD [])) = matOf M (k + 1) rows 0 j := by
      cases rows <;> rfl
    split_ifs with hj
    · rw [h0, Even.neg_one_pow (Nat.even_iff.2 hj), one_mul]
    · rw [toPoly_neg, h0, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]; ring

end VerifiedRisch.R2
