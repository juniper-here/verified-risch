import VerifiedRisch.R2NormCodeB
import VerifiedRisch.R2InfSetup
import VerifiedRisch.R2Det
import VerifiedRisch.R2NormStep

/-!
# A basis normal at infinity: what the matrices denote (milestone 2, step 4e)

`matOf_pRows`: `P_jl = reflect_(E - m l) N∞_jl`. `toPoly_adjEnt`: `adjEnt` is the adjugate.
`rsem_aug_left` / `rsem_aug_right`: the rows `[N_W adj(P) | N_W]`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma getD_map_range {β : Type*} (n : ℕ) (f : ℕ → β) (d : β) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]

lemma length_pRows (m n E : ℕ) (NI : List (Row α)) : (pRows O m n E NI).length = n := by
  simp [pRows]

lemma length_augRows (n : ℕ) (NW P : List (Row α)) : (augRows O n NW P).length = n := by
  simp [augRows]

lemma mInf_le_sum (NI : List (Row α)) (j : ℕ) : mInf (NI.getD j []) ≤ (NI.map mInf).sum := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : NI[j]? with _ | r
  · simp [mInf]
  · exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h))

/-- The degrees in row `j` of `N∞` stay below `E - m l`. -/
lemma natDegree_le_E (m n : ℕ) (NI : List (Row α)) {j l : ℕ} (hl : l < n) :
    (rsem M (NI.getD j []) l).natDegree ≤ m * n + (NI.map mInf).sum - m * l := by
  have h1 := natDegree_le_mInf M (NI.getD j []) l
  have h2 := mInf_le_sum NI j
  have h3 : m * l ≤ m * n := Nat.mul_le_mul_left _ hl.le
  omega

/-- **`P_jl = reflect_(E - m l) N∞_jl`.** -/
lemma matOf_pRows (m n : ℕ) (NI : List (Row α)) :
    matOf M n (pRows O m n (m * n + (NI.map mInf).sum) NI) = Matrix.of fun j l : Fin n ↦
      reflect (m * n + (NI.map mInf).sum - m * l) (rsem M (NI.getD j []) l) := by
  refine Matrix.ext fun j l ↦ ?_
  simp only [matOf, Matrix.of_apply, pRows, getD_map_range _ _ _ j.2, rsem_mkRow, l.2, ite_true]
  exact toPoly_revPad M _ _ (natDegree_le_E M m n NI l.2)

/-- **`adjEnt` is the adjugate.** -/
lemma toPoly_adjEnt {n : ℕ} {P : List (Row α)} (hP : P.length = n) (l j : Fin n) :
    toPoly M (adjEnt O n P l j) = (matOf M n P).adjugate l j := by
  rw [adjEnt, toPoly_detL, Matrix.adjugate_apply]
  congr 1
  refine Matrix.ext fun a b ↦ ?_
  simp only [matOf, Matrix.of_apply, Matrix.updateRow_apply]
  rw [getD_set _ _ _ _ (hP ▸ j.2)]
  by_cases h : a = j
  · subst h
    simp only [ite_true, rsem_mkRow, b.2, Pi.single_apply]
    by_cases hb : b = l
    · subst hb; simp [M.sem_one]
    · simp [hb, Fin.val_ne_of_ne hb]
  · simp [h, Fin.val_ne_of_ne h]

variable {n : ℕ} {NW P : List (Row α)}

lemma rsem_aug_left (hP : P.length = n) (i c : Fin n) :
    rsem M ((augRows O n NW P).getD i []) c = (matOf M n NW * (matOf M n P).adjugate) i c := by
  rw [augRows, getD_map_range _ _ _ i.2, rsem_mkRow]
  simp only [show (c : ℕ) < 2 * n by omega, c.2, ↓reduceIte]
  rw [toPoly_sumN, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun l ↦ toPoly M (GPoly.mul O _ (adjEnt O n P l c)))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [toPoly_mul, toPoly_adjEnt M hP]
  rfl

lemma rsem_aug_right (i c : Fin n) :
    rsem M ((augRows O n NW P).getD i []) (n + c) = rsem M (NW.getD i []) c := by
  rw [augRows, getD_map_range _ _ _ i.2, rsem_mkRow]
  simp only [show n + (c : ℕ) < 2 * n by omega, show ¬ (n + (c : ℕ) < n) by omega, ↓reduceIte]
  simp [rsem]

lemma matOf_aug (hP : P.length = n) :
    matOf M n (augRows O n NW P) = matOf M n NW * (matOf M n P).adjugate := by
  exact Matrix.ext fun i c ↦ rsem_aug_left M hP i c

end VerifiedRisch.R2
