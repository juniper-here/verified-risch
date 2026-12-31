import VerifiedRisch.R2Vec
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Round 2: the determinant (milestone 2, step 4b)

`detLap` expands along the first row; `detB` eliminates without fractions (Bareiss), and checks that its divisions are exact (`detB_spec`, from
`pivot_det`). `detL` is the second, and the first if a check fails (`toPoly_detL`).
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

lemma toPoly_detLap (k : ℕ) (rows : List (Row α)) :
    toPoly M (detLap O k rows) = (matOf M k rows).det := by
  induction k generalizing rows with
  | zero => simp [detLap, M.sem_one]
  | succ k ih =>
    rw [detLap, toPoly_sumN, Matrix.det_succ_row_zero, ← Fin.sum_univ_eq_sum_range]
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

lemma getD_map_range {β : Type*} (n : ℕ) (f : ℕ → β) (d : β) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]

/-- **One step of the elimination without fractions.** -/
lemma pivot_det {R : Type*} [CommRing R] [IsDomain R] {k : ℕ} {N : Matrix (Fin (k + 1)) (Fin (k + 1)) R} {Q : Matrix (Fin k) (Fin k) R} {q : R}
    (hp : N 0 0 ≠ 0) (h : ∀ a b, N 0 0 * N a.succ b.succ - N a.succ 0 * N 0 b.succ = q * Q a b) : N 0 0 * (q ^ k * Q.det) = N 0 0 ^ k * N.det := by
  set v : Fin (k + 1) → R := Fin.cons 1 fun _ ↦ N 0 0
  set c : Fin (k + 1) → R := Fin.cons 0 fun a ↦ -N a.succ 0
  have h1 : (Matrix.of fun i j ↦ v i * N i j).det = N 0 0 ^ k * N.det := by rw [Matrix.det_mul_column, Fin.prod_univ_succ]; simp [v]
  have h2 : (Matrix.of fun i j ↦ v i * N i j + c i * (v 0 * N 0 j)).det = (Matrix.of fun i j ↦ v i * N i j).det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun _ _ ↦ rfl
  rw [← h1, ← h2, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · have : (Matrix.of fun i j ↦ v i * N i j + c i * (v 0 * N 0 j)).submatrix (Fin.succAbove 0) Fin.succ = q • Q := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.zero_succAbove, Matrix.smul_apply, smul_eq_mul, ← h, v, c, Fin.cons_succ, Fin.cons_zero]
      ring
    rw [this, Matrix.det_smul, Fintype.card_fin]
    simp [v, c]
  · intro a _
    simp only [Matrix.of_apply, v, c, Fin.cons_succ, Fin.cons_zero]
    ring

lemma detB_spec : ∀ (k : ℕ) {q : GPoly α} {rows : List (Row α)} {d : GPoly α}, detB O k q rows = some d → toPoly M q ≠ 0 →
    toPoly M d * toPoly M q ^ k = (matOf M (k + 1) rows).det
  | 0, q, rows, d, h, _ => by
    obtain rfl := Option.some.inj h
    rw [Matrix.det_fin_one]; simp [matOf, rsem]
  | k + 1, q, rows, d, h, hq => by
    rw [detB] at h
    split at h
    · rename_i hz
      obtain rfl := Option.some.inj h
      rw [List.find?_eq_none] at hz
      rw [toPoly_nil, zero_mul, Matrix.det_eq_zero_of_column_eq_zero 0]
      intro i
      exact (isZero_iff M _).1 (by simpa using hz i (List.mem_range.2 i.2))
    · rename_i i hi
      have hp0 : toPoly M (ent 0 (rows.getD i [])) ≠ 0 := fun h0 ↦ by
        have h1 := List.find?_some hi
        beta_reduce at h1
        rw [(isZero_iff M _).2 h0] at h1; cases h1
      have hik := List.mem_range.1 (List.mem_of_find?_eq_some hi)
      dsimp only at h
      rw [Option.ite_none_right_eq_some] at h
      obtain ⟨hall, h⟩ := h
      set r0 := rows.getD i []
      set L := (List.range (k + 1)).map fun a ↦ (List.range (k + 1)).map fun b ↦ divMod O (GPoly.sub O
        (GPoly.mul O (ent 0 r0) (ent (b + 1) (rows.getD (if a + 1 = i then 0 else a + 1) []))) (GPoly.mul O (ent 0 (rows.getD (if a + 1 = i then 0 else a + 1) []))
          (ent (b + 1) r0))) q with hL
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
      have ih := detB_spec k he hp0
      -- the rows after the exchange
      set σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 ⟨i, hik⟩
      set N := (matOf M (k + 2) rows).submatrix σ id
      have hN0 : ∀ j, N 0 j = rsem M r0 j := fun j ↦ by simp [N, σ, matOf, r0]
      have hN1 : ∀ (a : Fin (k + 1)) j, N a.succ j = rsem M (rows.getD (if (a : ℕ) + 1 = i then 0 else a + 1) []) j := fun a j ↦ by
        simp only [N, σ, matOf, Matrix.submatrix_apply, Matrix.of_apply, id]
        rcases eq_or_ne ((a : ℕ) + 1) i with h1 | h1
        · rw [show a.succ = ⟨i, hik⟩ from Fin.ext h1, Equiv.swap_apply_right]; simp [h1]
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a) fun h2 : a.succ = ⟨i, hik⟩ ↦ h1 (Fin.ext_iff.1 h2)]; simp [h1]
      obtain ⟨s, hs⟩ : ∃ s : K[X], s = if i = 0 then 1 else -1 := ⟨_, rfl⟩
      have hdet : N.det = s * (matOf M (k + 2) rows).det := by
        rw [hs]
        rw [Matrix.det_permute]
        rcases eq_or_ne i 0 with h1 | h1
        · subst h1; simp [σ]
        · rw [Equiv.Perm.sign_swap fun h2 ↦ h1 (congrArg Fin.val h2).symm]; simp [h1]
      have hent : ∀ (a b : Fin (k + 1)), N 0 0 * N a.succ b.succ - N a.succ 0 * N 0 b.succ = toPoly M q * matOf M (k + 1) (L.map (·.map Prod.fst)) a b := by
        intro a b
        have h0 := List.all_eq_true.1 (List.all_eq_true.1 hall _ (List.mem_map_of_mem (List.mem_range.2 a.2))) _ (List.mem_map_of_mem (List.mem_range.2 b.2))
        have h1 := divMod_spec M (GPoly.sub O (GPoly.mul O (ent 0 r0) (ent (b + 1) (rows.getD (if (a : ℕ) + 1 = i then 0 else a + 1) [])))
          (GPoly.mul O (ent 0 (rows.getD (if (a : ℕ) + 1 = i then 0 else a + 1) [])) (ent (b + 1) r0))) q
        rw [(isZero_iff M _).1 h0, add_zero, toPoly_sub, toPoly_mul, toPoly_mul] at h1
        rw [hN0, hN0, hN1, hN1]
        simp only [matOf, Matrix.of_apply]
        have h2 : rsem M ((L.map (·.map Prod.fst)).getD a []) b = toPoly M (divMod O (GPoly.sub O (GPoly.mul O (ent 0 r0)
            (ent (b + 1) (rows.getD (if (a : ℕ) + 1 = i then 0 else a + 1) []))) (GPoly.mul O (ent 0 (rows.getD (if (a : ℕ) + 1 = i then 0 else a + 1) []))
            (ent (b + 1) r0))) q).1 := by
          rw [hL, List.map_map, getD_map_range _ _ _ a.2, Function.comp_apply, List.map_map, rsem, ent, getD_map_range _ _ _ b.2]; rfl
        rw [h2]
        exact h1.trans (mul_comm _ _)
      have h3 := pivot_det (by rw [hN0]; exact hp0) hent
      rw [hN0, ← ih, hdet] at h3
      have h4 : toPoly M (if i = 0 then e else GPoly.neg O e) = s * toPoly M e := by rw [hs]; split_ifs <;> simp [toPoly_neg]
      have h5 : s * s = 1 := by rw [hs]; split_ifs <;> ring
      rw [h4]
      refine mul_left_cancel₀ (pow_ne_zero (k + 1) hp0) ?_
      change toPoly M (ent 0 r0) * (_ * (_ * toPoly M (ent 0 r0) ^ k)) = toPoly M (ent 0 r0) ^ (k + 1) * _ at h3
      linear_combination s * h3 + toPoly M (ent 0 r0) ^ (k + 1) * (matOf M (k + 2) rows).det * h5

/-- **`detL` is the determinant.** -/
theorem toPoly_detL (k : ℕ) (rows : List (Row α)) : toPoly M (detL O k rows) = (matOf M k rows).det := by
  cases k with
  | zero => simp [detL, M.sem_one]
  | succ k =>
    rw [detL]
    rcases h : detB O k [O.one] rows with - | d
    · exact toPoly_detLap M _ _
    · have h1 : toPoly M [O.one] = 1 := by simp [M.sem_one]
      have := detB_spec M k h (by rw [h1]; exact one_ne_zero)
      rwa [h1, one_pow, mul_one] at this

end VerifiedRisch.R2
