import VerifiedRisch.R2IdealSpec
import VerifiedRisch.R2Det
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The reduced echelon form is triangular at full rank (milestone 2, step 6e, bridge T2g)

`hnf` keeps the echelon shape (`isEch_hnf`): dropping zero rows and trimming change nothing a row
denotes, and reducing a row by a later one only changes it from the later row's start on. So when
the rows span a module of full rank (for every column a vector that starts there), `hnf` returns
a triangular list (`hnf_isTri`) of exactly `n` rows (`hnf_length`) whose determinant is not zero
(`detL_hnf_ne_zero`). These are the code-level conditions that `mem_fracI_idInv` asks of an ideal.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma isEch_zero_of_mem {j : ℕ} {L : List (Row α)} (h : IsEch M j L) {s : Row α} (hs : s ∈ L) :
    ∀ i < j, rsem M s i = 0 :=
  fun i hi ↦ h.spanR_le M (mem_spanR M L hs) i hi

lemma isEch_ne_zero_of_mem {j : ℕ} {L : List (Row α)} (h : IsEch M j L) {s : Row α} (hs : s ∈ L) :
    rsem M s ≠ 0 := by
  induction L generalizing j with
  | nil => simp at hs
  | cons r L ih =>
    obtain ⟨c, -, -, h2, h3⟩ := h
    rcases List.mem_cons.1 hs with rfl | hs
    · exact fun h0 ↦ h2 (by rw [h0]; rfl)
    · exact ih h3 hs

lemma isEch_map_trim {j : ℕ} {L : List (Row α)} (h : IsEch M j L) :
    IsEch M j (L.map fun r ↦ r.map (GPoly.trim O)) := by
  induction L generalizing j with
  | nil => trivial
  | cons r L ih =>
    obtain ⟨c, hc, h1, h2, h3⟩ := h
    exact ⟨c, hc, by rwa [rsem_map_trim], by rwa [rsem_map_trim], ih h3⟩

lemma filter_nz_of_isEch {j : ℕ} {L : List (Row α)} (h : IsEch M j L) :
    L.filter (fun r ↦ !(r.all (GPoly.isZero O))) = L := by
  refine List.filter_eq_self.2 fun r hr ↦ ?_
  cases hz : r.all (GPoly.isZero O)
  · rfl
  · exact absurd (rsem_eq_zero_of_all M hz) (isEch_ne_zero_of_mem M h hr)

/-- Reducing the rows before `s` by `s` keeps the echelon shape. -/
lemma isEch_map_redBy {j : ℕ} (s : Row α) (R : List (Row α)) :
    ∀ A : List (Row α), IsEch M j (A ++ s :: R) → IsEch M j (A.map (redBy O s) ++ s :: R)
  | [], h => h
  | r :: A, h => by
    obtain ⟨c, hc, h1, h2, h3⟩ := h
    have hs : ∀ i < c + 1, rsem M s i = 0 :=
      isEch_zero_of_mem M h3 (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨q, hq⟩ := rsem_redBy M s r
    have he : ∀ i < c + 1, rsem M (redBy O s r) i = rsem M r i := fun i hi ↦ by
      rw [hq, Pi.sub_apply, Pi.smul_apply, hs i hi, smul_zero, sub_zero]
    refine ⟨c, hc, fun i hi ↦ by rw [he i (by omega)]; exact h1 i hi,
      (by rw [he c (by omega)]; exact h2), isEch_map_redBy s R A h3⟩

lemma isEch_redAll {j : ℕ} : ∀ (rest acc : List (Row α)), IsEch M j (acc ++ rest) →
    IsEch M j (redAll O acc rest)
  | [], acc, h => by simpa [redAll] using h
  | s :: rest, acc, h => by
    rw [redAll]
    refine isEch_redAll rest _ ?_
    rw [List.append_assoc, List.singleton_append]
    exact isEch_map_redBy M s rest acc h

/-- **`hnf` returns an echelon form.** -/
theorem isEch_hnf (n : ℕ) (rows : List (Row α)) : IsEch M 0 (hnf O n rows) := by
  rw [hnf]
  refine isEch_redAll M _ [] ?_
  rw [List.nil_append, filter_nz_of_isEch M (isEch_ech M n rows)]
  exact isEch_map_trim M (isEch_ech M n rows)

/-- **Full rank gives a triangular `hnf`.** -/
theorem hnf_isTri (n : ℕ) (rows : List (Row α)) (hS : ∀ r ∈ rows, rsem M r ∈ supp n)
    (hR : ∀ i < n, ∃ v ∈ spanR M rows, v ∈ lowZero i ∧ v i ≠ 0) : IsTri M n 0 (hnf O n rows) :=
  (isEch_hnf M n rows).isTri M ((spanR_le_iff M _ _).2 (hnf_supp M n rows hS))
    fun i _ hi ↦ by rw [spanR_hnf M n rows hS]; exact hR i hi

theorem hnf_length (n : ℕ) (rows : List (Row α)) (hS : ∀ r ∈ rows, rsem M r ∈ supp n)
    (hR : ∀ i < n, ∃ v ∈ spanR M rows, v ∈ lowZero i ∧ v i ≠ 0) : (hnf O n rows).length = n := by
  simpa using length_of_tri (hnf_isTri M n rows hS hR) (hnf_supp M n rows hS) (Nat.zero_le _)

lemma IsTri.getD_low {n j : ℕ} {L : List (Row α)} (h : IsTri M n j L) (k : ℕ) (hk : k < L.length) :
    (∀ i < j + k, rsem M (L.getD k []) i = 0) ∧ rsem M (L.getD k []) (j + k) ≠ 0 := by
  induction L generalizing j k with
  | nil => simp at hk
  | cons r L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    cases k with
    | zero => exact ⟨by simpa using h1, by simpa using h2⟩
    | succ k =>
      have := ih h3 k (by simpa using hk)
      simp only [List.getD_cons_succ]
      exact ⟨fun i hi ↦ this.1 i (by omega),
        (by rw [show j + (k + 1) = j + 1 + k by omega]; exact this.2)⟩

/-- **A triangular list of `n` rows has a nonzero determinant.** -/
theorem detL_ne_zero_of_tri {n : ℕ} {L : List (Row α)} (h : IsTri M n 0 L)
    (hl : L.length = n) : toPoly M (detL O n L) ≠ 0 := by
  rw [toPoly_detL, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
    have := (IsTri.getD_low M h i (by omega)).2
    simpa [matOf] using this
  · intro i j hij
    have := (IsTri.getD_low M h i (by omega)).1 j (by simpa using hij)
    simpa [matOf] using this

theorem detL_hnf_ne_zero (n : ℕ) (rows : List (Row α)) (hS : ∀ r ∈ rows, rsem M r ∈ supp n)
    (hR : ∀ i < n, ∃ v ∈ spanR M rows, v ∈ lowZero i ∧ v i ≠ 0) :
    toPoly M (detL O n (hnf O n rows)) ≠ 0 :=
  detL_ne_zero_of_tri M (hnf_isTri M n rows hS hR) (hnf_length M n rows hS hR)

end VerifiedRisch.R2
