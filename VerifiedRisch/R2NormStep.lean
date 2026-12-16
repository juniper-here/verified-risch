import VerifiedRisch.R2NormLead
import VerifiedRisch.R2Det

/-!
# Row reduction: one step (milestone 2, step 4e)

`nrmStep_spec`: one step multiplies the rows by a matrix of unit determinant and lowers `Σ ℓ_i`.
`nrmStep_none`: when it stops, the leading matrix is nonsingular.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma rsem_foldr (f : ℕ → GPoly α) (g : ℕ → Row α) (n : ℕ) :
    rsem M ((List.range n).foldr (fun k acc ↦ rAdd O (rSmul O (f k) (g k)) acc) []) =
      ∑ k ∈ Finset.range n, toPoly M (f k) • rsem M (g k) := by
  have h0 : rsem M ([] : Row α) = 0 := by funext j; simp [rsem, ent]
  suffices h : ∀ (l : List ℕ) (acc : Row α), rsem M (l.foldr (fun k acc ↦ rAdd O (rSmul O (f k) (g k)) acc) acc) =
      (l.map fun k ↦ toPoly M (f k) • rsem M (g k)).sum + rsem M acc by
    rw [h, h0, add_zero, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  intro l acc
  induction l with
  | nil => simp
  | cons k l ih => simp [rsem_rAdd, rsem_rSmul, ih, add_assoc]

/-- The row `i` of `rows`. -/
abbrev rw' (rows : List (Row α)) (i : ℕ) : Row α := rows.getD i []

lemma rsem_newRow (n : ℕ) (rows : List (Row α)) (c : List α) (i : ℕ) :
    rsem M (newRow O n rows c i) = ∑ k ∈ Finset.range n,
      (C (M.sem (c.getD k O.zero)) * X ^ (rlen O (rw' rows i) n - rlen O (rw' rows k) n)) •
        rsem M (rw' rows k) := by
  rw [newRow, rsem_foldr]
  simp

/-- The coefficient of `t^N`, `N ≥ ℓ_i - 1`, in one term of the new row. -/
lemma coeff_term {li lk N : ℕ} (a : K) (r : K[X]) (hk : lk ≤ li) (hr : r.degree < lk)
    (hN : li ≤ N + 1) :
    (C a * X ^ (li - lk) * r).coeff N = if N + 1 = li then a * r.coeff (lk - 1) else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rcases Nat.eq_zero_or_pos lk with h0 | hpos
  · subst h0
    have : r = 0 := by simpa using hr
    simp [this]
  · simp only [show li - lk ≤ N by omega, ↓reduceIte]
    split_ifs with h
    · congr 2; omega
    · rw [coeff_eq_zero_of_degree_lt (hr.trans_le (by exact_mod_cast (by omega : lk ≤ N - (li - lk)))),
        mul_zero]

lemma degree_lt_pred {p : K[X]} {m : ℕ} (h : p.degree < (m + 1 : ℕ)) (h0 : p.coeff m = 0) : p.degree < m := by
  rw [degree_lt_iff_coeff_zero] at h ⊢
  intro N hN
  rcases Nat.lt_or_ge m N with h1 | h1
  · exact h N (by omega)
  · rw [show N = m by omega]; exact h0

lemma sum_rlen (n : ℕ) (rows : List (Row α)) :
    (rows.map fun r ↦ rlen O r n).sum = ∑ k ∈ Finset.range rows.length, rlen O (rw' rows k) n := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma getD_set (rows : List (Row α)) (i m : ℕ) (v : Row α) (hi : i < rows.length) :
    (rows.set i v).getD m [] = if m = i then v else rows.getD m [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h : m = i
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

lemma coeff_newRow (n : ℕ) (rows : List (Row α)) (c : List α) (i : ℕ)
    (hle : ∀ k < n, M.sem (c.getD k O.zero) ≠ 0 → rlen O (rw' rows k) n ≤ rlen O (rw' rows i) n)
    {j N : ℕ} (hj : j < n) (hN : rlen O (rw' rows i) n ≤ N + 1) :
    (rsem M (newRow O n rows c i) j).coeff N = ∑ k ∈ Finset.range n,
      if N + 1 = rlen O (rw' rows i) n then M.sem (c.getD k O.zero) * lc M n rows k j else 0 := by
  rw [rsem_newRow, Finset.sum_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hc : M.sem (c.getD k O.zero) = 0
  · rw [hc]; simp
  · rw [coeff_term _ _ (hle k (Finset.mem_range.1 hk) hc) (degree_lt_rlen M _ n hj) hN, lc]

/-- **One step**: the rows are multiplied by a matrix of unit determinant, and `Σ ℓ_i` drops. -/
theorem nrmStep_some {n : ℕ} {rows rows' : List (Row α)} (hl : rows.length = n)
    (hdet : (matOf M n rows).det ≠ 0) (h : nrmStep O n rows = some rows') :
    rows'.length = n ∧
    (∃ E : Matrix (Fin n) (Fin n) K[X], IsUnit E.det ∧
      ∀ m : Fin n, rsem M (rw' rows' m) = ∑ k : Fin n, E m k • rsem M (rw' rows k)) ∧
    ∑ k ∈ Finset.range n, rlen O (rw' rows' k) n < ∑ k ∈ Finset.range n, rlen O (rw' rows k) n := by
  rw [nrmStep] at h
  rcases hk : leadKer O n rows with _ | c
  · rw [hk] at h; simp at h
  rw [hk] at h
  dsimp only at h
  have hcA := (leadKer_some M n rows hk).2
  rcases ha : ((List.range n).filter fun k ↦ !O.isZero (c.getD k O.zero)).argmax
      (fun k ↦ rlen O (rows.getD k []) n) with _ | i
  · rw [ha] at h; simp at h
  rw [ha] at h
  simp only [Option.some.injEq] at h
  subst h
  have hmem := List.argmax_mem ha
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true'] at hmem
  obtain ⟨hi, hci⟩ := hmem
  have hci' : M.sem (c.getD i O.zero) ≠ 0 := by
    intro h0; rw [(M.isZero_iff _).2 h0] at hci; exact absurd hci (by decide)
  have hle : ∀ k < n, M.sem (c.getD k O.zero) ≠ 0 → rlen O (rw' rows k) n ≤ rlen O (rw' rows i) n := by
    intro k hk hck
    have : O.isZero (c.getD k O.zero) = false := by
      cases h : O.isZero (c.getD k O.zero)
      · rfl
      · exact absurd ((M.isZero_iff _).1 h) hck
    exact List.le_of_mem_argmax (List.mem_filter.2 ⟨List.mem_range.2 hk, by rw [this]; rfl⟩) ha
  set li := rlen O (rw' rows i) n with hli
  have hpos : 1 ≤ li := by
    by_contra h0
    apply hdet
    apply Matrix.det_eq_zero_of_row_eq_zero ⟨i, hi⟩
    intro j
    have h00 : rlen O (rw' rows i) n = 0 := by omega
    exact rlen_eq_zero M _ n h00 j.2
  set v := newRow O n rows c i
  have hv : rlen O v n ≤ li - 1 := by
    refine rlen_le M v n _ fun j hj ↦ degree_lt_pred ?_ ?_
    · rw [show li - 1 + 1 = li by omega, degree_lt_iff_coeff_zero]
      intro N hN
      rw [coeff_newRow M n rows c i hle hj (by omega)]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.2 fun h ↦ absurd h (by omega)
    · rw [coeff_newRow M n rows c i hle hj (by omega)]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hcA j hj)
      simp only [show li - 1 + 1 = rlen O (rw' rows i) n by omega, ite_true]
  have hgs := fun m ↦ getD_set rows i m v (by omega)
  refine ⟨by simp [hl], ?_, ?_⟩
  · let e : Fin n → K[X] := fun k ↦ C (M.sem (c.getD k O.zero)) * X ^ (li - rlen O (rw' rows k) n)
    refine ⟨(1 : Matrix (Fin n) (Fin n) K[X]).updateRow ⟨i, hi⟩ e, ?_, fun m ↦ ?_⟩
    · have he : e = ∑ k, e k • (1 : Matrix (Fin n) (Fin n) K[X]) k := by
        funext j; simp [Matrix.one_apply]
      rw [he, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]
      show IsUnit (C (M.sem (c.getD i O.zero)) * X ^ (li - rlen O (rw' rows i) n))
      rw [← hli, Nat.sub_self, pow_zero, mul_one]
      exact isUnit_C.2 (isUnit_iff_ne_zero.2 hci')
    · rw [rw', hgs]
      by_cases hm : (m : ℕ) = i
      · have hm' : m = ⟨i, hi⟩ := Fin.ext hm
        subst hm'
        simp only [↓reduceIte, Matrix.updateRow_self, v, rsem_newRow]
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (C (M.sem (c.getD k O.zero)) *
          X ^ (li - rlen O (rw' rows k) n)) • rsem M (rw' rows k))]
      · have hm' : m ≠ ⟨i, hi⟩ := fun h ↦ hm (by rw [h])
        simp only [hm, ↓reduceIte, Matrix.updateRow_ne hm', Matrix.one_apply, ite_smul, one_smul,
          zero_smul, Finset.sum_ite_eq, Finset.mem_univ]
  · apply Finset.sum_lt_sum
    · intro k _
      rw [rw', hgs]
      split_ifs with hk
      · subst hk; exact hv.trans (by omega)
      · rfl
    · refine ⟨i, Finset.mem_range.2 hi, ?_⟩
      rw [rw', hgs]
      simp only [↓reduceIte]
      omega

/-- **When the step stops, the leading matrix is nonsingular.** -/
theorem nrmStep_none {n : ℕ} {rows : List (Row α)} (h : nrmStep O n rows = none) :
    (leadMat M n rows).det ≠ 0 := by
  rw [nrmStep] at h
  rcases hk : leadKer O n rows with _ | c
  · exact leadKer_none M n rows hk
  rw [hk] at h
  dsimp only at h
  obtain ⟨⟨k, hkn, hck⟩, -⟩ := leadKer_some M n rows hk
  rcases ha : ((List.range n).filter fun k ↦ !O.isZero (c.getD k O.zero)).argmax
      (fun k ↦ rlen O (rows.getD k []) n) with _ | i
  · rw [List.argmax_eq_none, List.filter_eq_nil_iff] at ha
    have := ha k (List.mem_range.2 hkn)
    have h1 : O.isZero (c.getD k O.zero) = false := by
      cases h2 : O.isZero (c.getD k O.zero)
      · rfl
      · exact absurd ((M.isZero_iff _).1 h2) hck
    rw [h1] at this
    exact absurd rfl this
  · rw [ha] at h; simp at h

lemma matOf_eq_mul {n : ℕ} {rows rows' : List (Row α)} (E : Matrix (Fin n) (Fin n) K[X])
    (h : ∀ m : Fin n, rsem M (rw' rows' m) = ∑ k : Fin n, E m k • rsem M (rw' rows k)) :
    matOf M n rows' = E * matOf M n rows := by
  refine Matrix.ext fun m j ↦ ?_
  simp only [matOf, Matrix.of_apply, Matrix.mul_apply, h m, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

/-- **What `nrm` returns**: the rows times a matrix of unit determinant, with a nonsingular
leading matrix. -/
theorem nrm_spec {n : ℕ} (fuel : ℕ) {rows rows' : List (Row α)} (hl : rows.length = n)
    (hdet : (matOf M n rows).det ≠ 0) (h : nrm O n fuel rows = some rows') :
    rows'.length = n ∧
    (∃ U : Matrix (Fin n) (Fin n) K[X], IsUnit U.det ∧
      ∀ m : Fin n, rsem M (rw' rows' m) = ∑ k : Fin n, U m k • rsem M (rw' rows k)) ∧
    (leadMat M n rows').det ≠ 0 := by
  induction fuel generalizing rows with
  | zero => simp [nrm] at h
  | succ fuel ih =>
    rw [nrm] at h
    rcases hs : nrmStep O n rows with _ | r1
    · rw [hs] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hl, ⟨1, by simp, fun m ↦ by simp [Matrix.one_apply, ite_smul]⟩, nrmStep_none M hs⟩
    · rw [hs] at h
      dsimp only at h
      obtain ⟨hl1, ⟨E, hE, hE'⟩, -⟩ := nrmStep_some M hl hdet hs
      have hdet1 : (matOf M n r1).det ≠ 0 := by
        rw [matOf_eq_mul M E hE', Matrix.det_mul]
        exact mul_ne_zero hE.ne_zero hdet
      obtain ⟨hl', ⟨U, hU, hU'⟩, hA⟩ := ih hl1 hdet1 h
      refine ⟨hl', ⟨U * E, by rw [Matrix.det_mul]; exact hU.mul hE, fun m ↦ ?_⟩, hA⟩
      rw [hU']
      simp only [hE', Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]

/-- **`nrm` halts** once the fuel exceeds `Σ ℓ_i`. -/
theorem nrm_isSome {n : ℕ} (fuel : ℕ) {rows : List (Row α)} (hl : rows.length = n)
    (hdet : (matOf M n rows).det ≠ 0)
    (hf : ∑ k ∈ Finset.range n, rlen O (rw' rows k) n < fuel) :
    ∃ rows', nrm O n fuel rows = some rows' := by
  induction fuel generalizing rows with
  | zero => omega
  | succ fuel ih =>
    rw [nrm]
    rcases hs : nrmStep O n rows with _ | r1
    · exact ⟨rows, rfl⟩
    · dsimp only
      obtain ⟨hl1, ⟨E, hE, hE'⟩, hlt⟩ := nrmStep_some M hl hdet hs
      have hdet1 : (matOf M n r1).det ≠ 0 := by
        rw [matOf_eq_mul M E hE', Matrix.det_mul]
        exact mul_ne_zero hE.ne_zero hdet
      exact ih hl1 hdet1 (by omega)

/-- **`nrmT` always returns**, for `n` rows whose first `n` columns are nonsingular. -/
theorem nrmT_isSome {n : ℕ} {rows : List (Row α)} (hl : rows.length = n)
    (hdet : (matOf M n rows).det ≠ 0) : ∃ rows', nrmT O n rows = some rows' :=
  nrm_isSome M _ hl hdet (by rw [sum_rlen, hl]; omega)

end VerifiedRisch.R2
