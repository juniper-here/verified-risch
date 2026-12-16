import VerifiedRisch.R2InfPrim
import Mathlib.LinearAlgebra.Lagrange

/-!
# Determinants, interpolation and characteristic polynomials over a computable field

Correctness of the linear algebra behind the residue polynomial (`resPoly`) and the primitive
element at infinity (`primElt`):

* `sem_detK`: `detK` (elimination with a pivot search) is the determinant;
* `eval_interp`, `degree_interp_lt`: `interp` (Lagrange at `0, 1, …, N − 1`) takes the given
  values and has degree `< N`;
* `toPoly_charPolyK`: `charPolyK` is the characteristic polynomial.
-/

namespace VerifiedRisch.R2

open GPoly Ech Polynomial

variable {α : Type*} {O : COps α} {K : Type*} [Field K]

/-- `Π_{l < N, l ≠ k} (X − l)`. -/
noncomputable def lagNum (K : Type*) [Field K] (N k : ℕ) : K[X] :=
  ∏ l ∈ Finset.range N, if l = k then 1 else (X - C (l : K))

/-- `Π_{l < N, l ≠ k} (k − l)`. -/
noncomputable def lagDen (K : Type*) [Field K] (N k : ℕ) : K :=
  ∏ l ∈ Finset.range N, if l = k then 1 else ((k : K) - l)

lemma lagDen_ne_zero [CharZero K] (N k : ℕ) : lagDen K N k ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun l _ ↦ ?_
  split_ifs with h
  · exact one_ne_zero
  · exact sub_ne_zero.2 (Nat.cast_injective.ne (Ne.symm h))

lemma eval_lagNum (N k j : ℕ) (hj : j < N) :
    eval (j : K) (lagNum K N k) = if j = k then lagDen K N k else 0 := by
  rw [lagNum, eval_prod]
  split_ifs with h
  · subst h; rw [lagDen]
    exact Finset.prod_congr rfl fun l _ ↦ by split_ifs <;> simp
  · exact Finset.prod_eq_zero (Finset.mem_range.2 hj) (by simp [h])

lemma natDegree_lagNum (N k : ℕ) (hk : k < N) : (lagNum K N k).natDegree ≤ N - 1 := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ l ∈ Finset.range N, (if l = k then (1 : K[X]) else X - C (l : K)).natDegree
      ≤ ∑ l ∈ Finset.range N, if l ≠ k then 1 else 0 :=
        Finset.sum_le_sum fun l _ ↦ by
          by_cases h : l = k
          · simp [h]
          · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, natDegree_X_sub_C, le_refl]
    _ = N - 1 := by
        rw [Finset.sum_boole, Nat.cast_id, Finset.filter_ne', Finset.card_erase_of_mem
          (Finset.mem_range.2 hk), Finset.card_range]

variable [Differential K] (M : CField α K O)

/-- The matrix of a list of rows (entries `getD`, so short rows are padded with zeros). -/
noncomputable def matK (m : ℕ) (rows : List (List α)) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ M.sem ((rows.getD i []).getD j O.zero)

lemma sem_sign (i : ℕ) (a : α) :
    M.sem (if i % 2 = 0 then a else O.neg a) = (-1) ^ i * M.sem a := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h, M.sem_neg]

/-- **`detK` is the determinant** (of the first `m` columns, for `m` rows). -/
theorem sem_detK (m : ℕ) (rows : List (List α)) (hl : rows.length = m) :
    M.sem (detK O m rows) = (matK M m rows).det := by
  induction m generalizing rows with
  | zero => simp [detK, M.sem_one]
  | succ m ih =>
    simp only [detK]
    cases hf : rows.findIdx? (fun r ↦ !O.isZero (r.getD 0 O.zero)) with
    | none =>
      rw [List.findIdx?_eq_none_iff] at hf
      refine (M.sem_zero).trans (Matrix.det_eq_zero_of_column_eq_zero 0 fun r ↦ ?_).symm
      have hr : (r : ℕ) < rows.length := by omega
      have h0 := hf _ (List.getElem_mem hr)
      rw [Bool.not_eq_false'] at h0
      show M.sem ((rows.getD r []).getD 0 O.zero) = 0
      rw [List.getD_eq_getElem _ _ hr]
      exact (M.isZero_iff _).1 h0
    | some i =>
      obtain ⟨hi, hpi, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
      set A := matK M (m + 1) rows with hA
      have hi' : i < m + 1 := by omega
      set i' : Fin (m + 1) := ⟨i, hi'⟩
      have hent : ∀ (r : Fin (m + 1)) (j : Fin (m + 1)),
          A r j = M.sem (rows[(r : ℕ)].getD j O.zero) := fun r j ↦ by
        show M.sem ((rows.getD r []).getD j O.zero) = _
        rw [List.getD_eq_getElem rows [] (by omega : (r : ℕ) < rows.length)]
      have ha : A i' 0 ≠ 0 := by
        rw [hent]; intro h
        rw [← M.isZero_iff] at h
        rw [Bool.not_eq_eq_eq_not, Bool.not_true] at hpi
        exact Bool.false_ne_true (hpi.symm.trans h)
      set B : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun r j ↦
        if r = i' then A r j else A r j - A r 0 / A i' 0 * A i' j with hB
      have hAB : A.det = B.det := by
        refine Matrix.det_eq_of_forall_row_eq_smul_add_const
          (fun r ↦ if r = i' then 0 else A r 0 / A i' 0) i' (by simp) fun r j ↦ ?_
        by_cases h : r = i' <;> simp [B, h]
      have hB0 : B.det = (-1) ^ i * A i' 0 * (B.submatrix i'.succAbove Fin.succ).det := by
        rw [Matrix.det_succ_column_zero, Finset.sum_eq_single i']
        · simp [B, i']
        · intro r _ hr
          simp [B, hr, div_mul_cancel₀ _ ha]
        · simp
      have hlr : (rows.eraseIdx i).length = m := by
        rw [List.length_eraseIdx_of_lt hi]; omega
      have hrow : ∀ k : Fin m, ∀ hk : (k : ℕ) < (rows.eraseIdx i).length,
          (rows.eraseIdx i)[(k : ℕ)] = rows[(i'.succAbove k : ℕ)]'(by omega) := by
        intro k hk
        rw [List.getElem_eraseIdx]
        by_cases hki : (k : ℕ) < i
        · have hv : (i'.succAbove k : ℕ) = k := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using hki)]; rfl
          simp [hki, hv]
        · have hv : (i'.succAbove k : ℕ) = k + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp [i']; omega)]; rfl
          simp [hki, hv]
      simp only [M.sem_mul]
      rw [sem_sign, ih _ (by rw [List.length_map, hlr]), hAB, hB0,
        List.getD_eq_getElem rows [] hi]
      congr 2
      · exact (hent i' 0).symm
      ext k j
      show M.sem ((List.getD _ k []).getD j O.zero) = B (i'.succAbove k) j.succ
      rw [List.getD_eq_getElem _ ([] : List α) (by simp [hlr]), List.getElem_map, hrow,
        List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
      simp only [B, Matrix.of_apply, Fin.succAbove_ne, ↓reduceIte, hent, M.sem_add, M.sem_neg,
        M.sem_mul, M.sem_inv, Fin.val_succ, Fin.val_zero]
      rw [div_eq_mul_inv]; ring

lemma toPoly_lagNum (N k : ℕ) (p0 : GPoly α) :
    toPoly M ((List.range N).foldl (fun p l ↦
      if l = k then p else GPoly.mul O p [O.neg (O.natCast l), O.one]) p0) =
      toPoly M p0 * lagNum K N k := by
  induction N with
  | zero => simp [lagNum]
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lagNum,
      Finset.prod_range_succ, ← lagNum, ← mul_assoc, ← ih]
    split_ifs with h
    · simp
    · rw [toPoly_mul]
      simp only [toPoly_cons, toPoly_nil, M.sem_neg, M.sem_natCast, M.sem_one, map_neg, map_one,
        map_natCast]
      ring

lemma sem_lagDen (N k : ℕ) (d0 : α) :
    M.sem ((List.range N).foldl (fun d l ↦ if l = k then d else
      O.mul d (if l < k then O.natCast (k - l) else O.neg (O.natCast (l - k)))) d0) =
      M.sem d0 * lagDen K N k := by
  induction N with
  | zero => simp [lagDen]
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lagDen,
      Finset.prod_range_succ, ← lagDen, ← mul_assoc, ← ih]
    split_ifs with h h'
    · simp
    · simp [M.sem_mul, M.sem_natCast, Nat.cast_sub h'.le]
    · simp [M.sem_mul, M.sem_neg, M.sem_natCast, Nat.cast_sub (not_lt.1 h')]

lemma toPoly_interp (vs : List α) :
    toPoly M (interp O vs) = ∑ k ∈ Finset.range vs.length,
      C (M.sem (vs.getD k O.zero) * (lagDen K vs.length k)⁻¹) * lagNum K vs.length k := by
  unfold interp
  generalize vs.length = N
  suffices h : ∀ L : ℕ, L ≤ N → toPoly M ((List.range L).foldl (fun acc k ↦
      GPoly.add O acc (GPoly.smul O (O.mul (vs.getD k O.zero) (O.inv ((List.range N).foldl
        (fun d l ↦ if l = k then d else O.mul d (if l < k then O.natCast (k - l) else
          O.neg (O.natCast (l - k)))) O.one))) ((List.range N).foldl (fun p l ↦
        if l = k then p else GPoly.mul O p [O.neg (O.natCast l), O.one]) [O.one]))) []) =
      ∑ k ∈ Finset.range L, C (M.sem (vs.getD k O.zero) * (lagDen K N k)⁻¹) * lagNum K N k from
    h N le_rfl
  intro L _
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, toPoly_add, ih (by omega), toPoly_smul, toPoly_lagNum, M.sem_mul,
      M.sem_inv, sem_lagDen]
    simp [M.sem_one]

/-- **`interp` interpolates**: its value at `j` (`j <` the number of values) is the `j`-th
value. -/
theorem eval_interp [CharZero K] (vs : List α) (j : ℕ) (hj : j < vs.length) :
    eval (j : K) (toPoly M (interp O vs)) = M.sem (vs.getD j O.zero) := by
  rw [toPoly_interp, eval_finsetSum, Finset.sum_eq_single j]
  · rw [eval_mul, eval_C, eval_lagNum _ _ _ hj]
    simp only [↓reduceIte]
    rw [inv_mul_cancel_right₀ (lagDen_ne_zero _ _)]
  · intro k _ hk
    rw [eval_mul, eval_lagNum _ _ _ hj]
    simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

/-- **`interp` has degree below the number of values.** -/
theorem degree_interp_lt (vs : List α) : (toPoly M (interp O vs)).degree < vs.length := by
  rw [toPoly_interp, ← mem_degreeLT]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (mem_degreeLT.2 ?_)
  have hk := Finset.mem_range.1 hk
  refine (degree_le_natDegree).trans_lt ?_
  have := natDegree_lagNum (K := K) _ _ hk
  exact_mod_cast (show (lagNum K vs.length k).natDegree < vs.length by omega)

variable (n : ℕ)

/-- **`charPolyK` is the characteristic polynomial** `det(Z − A)` of the matrix of `rows`. -/
theorem toPoly_charPolyK [CharZero K] (rows : List (List α)) :
    toPoly M (charPolyK O n rows) = (matK M n rows).charpoly := by
  set A := matK M n rows
  set s : Finset K := (Finset.range (n + 1)).map (Nat.castEmbedding (R := K))
  have hs : s.card = n + 1 := by rw [Finset.card_map, Finset.card_range]
  refine eq_of_degree_sub_lt_of_eval_finset_eq s ?_ fun x hx ↦ ?_
  · rw [hs]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · have := degree_interp_lt M ((List.range (n + 1)).map fun z ↦ detK O n
        ((List.range n).map fun i ↦ (List.range n).map fun j ↦
          O.add (if i = j then O.natCast z else O.zero) (O.neg ((rows.getD i []).getD j O.zero))))
      simpa [charPolyK] using this
    · rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_self n
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
    have hz := Finset.mem_range.1 hz
    rw [show (Nat.castEmbedding z : K) = (z : K) from rfl]
    rw [Matrix.eval_charpoly, charPolyK, eval_interp _ _ _ (by simpa using hz),
      List.getD_eq_getElem _ _ (by simpa using hz), List.getElem_map, List.getElem_range,
      sem_detK _ _ _ (by simp)]
    congr 1
    ext i j
    show M.sem ((List.getD _ i ([] : List α)).getD j O.zero) = _
    rw [List.getD_eq_getElem _ ([] : List α) (by simp), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp [A, matK, M.sem_add, M.sem_neg, M.sem_natCast, sub_eq_add_neg]
    · have h' : (i : ℕ) ≠ j := fun e ↦ h (Fin.ext e)
      simp [A, matK, h, h', M.sem_add, M.sem_neg, M.sem_zero]

end VerifiedRisch.R2
