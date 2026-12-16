import VerifiedRisch.R2HermCode
import VerifiedRisch.R2IdealInv
import VerifiedRisch.R2ElSpec

/-!
# Coordinates in an integral basis, proved (milestone 2)

`toW o e` writes the element `e` (a row in the powers of `θ` over a denominator) in the basis
`w` of the order `o`: `adjL` is the adjugate (`rsem_adjL`, by cofactors), and `toW_spec`:
`e · D = Σᵢ Aᵢ wᵢ` with `D ≠ 0`, for `(D, A) = toW o e`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma getD_eraseIdx {β : Type*} (l : List β) (i i' : ℕ) (d : β) :
    (l.eraseIdx i).getD i' d = if i' < i then l.getD i' d else l.getD (i' + 1) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  split_ifs <;> rfl

lemma rsem_eraseIdx (r : Row α) (i i' : ℕ) :
    rsem M (r.eraseIdx i) i' = if i' < i then rsem M r i' else rsem M r (i' + 1) := by
  simp only [rsem, ent, getD_eraseIdx]; split_ifs <;> rfl

/-- The minor: rows and columns removed by `eraseIdx`. -/
lemma matOf_minor (k : ℕ) (rows : List (Row α)) (i j : Fin (k + 1)) :
    matOf M k ((rows.eraseIdx j).map (·.eraseIdx i)) =
      (matOf M (k + 1) rows).submatrix j.succAbove i.succAbove := by
  ext a b
  simp only [matOf, Matrix.of_apply, Matrix.submatrix_apply]
  have hm : ((rows.eraseIdx j).map (·.eraseIdx i)).getD a [] =
      ((rows.eraseIdx j).getD a []).eraseIdx i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases (rows.eraseIdx j)[(a : ℕ)]? <;> rfl
  rw [hm, rsem_eraseIdx, getD_eraseIdx, Fin.succAbove, Fin.succAbove]
  split_ifs <;> simp_all [Fin.lt_def] <;> omega

/-- **`adjL` is the adjugate.** -/
lemma rsem_adjL (k : ℕ) (rows : List (Row α)) (i j : Fin (k + 1)) :
    rsem M ((adjL O (k + 1) rows).getD i []) j = (matOf M (k + 1) rows).adjugate i j := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, ← matOf_minor, ← toPoly_detL]
  simp only [adjL, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, rsem_mkRow]
  simp only [j.2, ↓reduceIte]
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.2 (by omega)), one_mul]
  · rw [toPoly_neg, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]; ring

/-- `det R · v = Σᵢ (v adj R)ᵢ Rᵢ`. -/
lemma det_smul_eq {k : ℕ} (rows : List (Row α)) (hl : rows.length = k + 1)
    (hr : ∀ r ∈ rows, rsem M r ∈ supp (k + 1)) {v : ℕ → K[X]} (hv : v ∈ supp (k + 1)) :
    (matOf M (k + 1) rows).det • v = ∑ i ∈ Finset.range (k + 1),
      (∑ l ∈ Finset.range (k + 1), v l * rsem M ((adjL O (k + 1) rows).getD l []) i) •
        rsem M (rows.getD i []) := by
  set A := matOf M (k + 1) rows
  have hmem : ∀ i : Fin (k + 1), rows.getD i [] ∈ rows := fun i ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact i.2)]; exact List.getElem_mem _
  have key : A.det • v = ∑ i : Fin (k + 1),
      (∑ l : Fin (k + 1), v l * A.adjugate l i) • rsem M (rows.getD i []) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rcases lt_or_ge j (k + 1) with hj | hj
    · have hA : ∀ i : Fin (k + 1), rsem M (rows.getD i []) j = A i ⟨j, hj⟩ := fun i ↦ rfl
      simp only [hA, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ⟨j, hj⟩ (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp [mul_comm]
    · rw [hv j hj, mul_zero]
      exact (Finset.sum_eq_zero fun i _ ↦ by rw [hr _ (hmem i) j hj, mul_zero]).symm
  rw [key, ← Fin.sum_univ_eq_sum_range (fun i ↦ (∑ l ∈ Finset.range (k + 1),
    v l * rsem M ((adjL O (k + 1) rows).getD l []) i) • rsem M (rows.getD i []))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l ↦ v l * rsem M ((adjL O (k + 1) rows).getD l []) i)]
  simp only [rsem_adjL]; rfl

/-- `normQ` divides both parts by a common non-zero factor. -/
lemma normQ_spec (q : GPoly α × Row α) (hq : toPoly M q.1 ≠ 0) :
    ∃ g : K[X], g ≠ 0 ∧ toPoly M (normQ O q).1 * g = toPoly M q.1 ∧
      ∀ i, rsem M (normQ O q).2 i * g = rsem M q.2 i := by
  obtain ⟨hg1, hg2⟩ := foldl_gcd_dvd M q.2 q.1
  set g := q.2.foldl (fun g p ↦ GPoly.gcd O g p) q.1
  have hg0 : toPoly M g ≠ 0 := fun h0 ↦ hq (by simpa [h0] using hg1)
  refine ⟨toPoly M g, hg0, (GPoly.div_mul_of_dvd M q.1 g hg0 hg1).symm, fun i ↦ ?_⟩
  have : (normQ O q).2 = q.2.map fun p ↦ GPoly.trim O (GPoly.div O p g) := rfl
  have h0 : toPoly M (GPoly.trim O (GPoly.div O [] g)) = 0 := by
    have := GPoly.div_mul_of_dvd M [] g hg0 (by simp)
    rw [toPoly_trim]
    simpa [hg0, GPoly.div] using this.symm
  rw [this, rsem_map M (fun p ↦ GPoly.trim O (GPoly.div O p g)) h0, toPoly_trim]
  exact (GPoly.div_mul_of_dvd M _ g hg0 (dvd_rsem M hg2 i)).symm

lemma isTri_getD {n j : ℕ} {L : List (Row α)} (h : IsTri M n j L) (m : ℕ) (hm : m < L.length) :
    (∀ i < j + m, rsem M (L.getD m []) i = 0) ∧ rsem M (L.getD m []) (j + m) ≠ 0 := by
  induction L generalizing j m with
  | nil => simp at hm
  | cons r L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rcases m with _ | m
    · simpa using ⟨h1, h2⟩
    · have := ih h3 m (by simpa using hm)
      simp only [List.getD_cons_succ]
      refine ⟨fun i hi ↦ this.1 i (by omega), ?_⟩
      rw [show j + (m + 1) = j + 1 + m by omega]; exact this.2

variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] {θ : L} {k : ℕ}

/-- The matrix of a good order is invertible (triangular, non-zero diagonal). -/
lemma det_ne_zero_of_good {o : Ord α} (G : Good M k o) : (matOf M (k + 1) o.2).det ≠ 0 := by
  have hl := G.length
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_ne_zero_iff.2 fun i _ ↦ by
      simpa [matOf] using (isTri_getD M G.tri i (by rw [hl]; exact i.2)).2
  · intro i j hij
    exact (isTri_getD M G.tri i (by rw [hl]; exact i.2)).1 j (by simpa using hij)

/-- `toW` for an order whose rows have non-zero determinant. -/
theorem toW_spec' {o : Ord α} (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (hd : toPoly M o.1 ≠ 0) (hdet : (matOf M (k + 1) o.2).det ≠ 0) (e : El α) (he : ElOk M k e) :
    toPoly M (toW O (k + 1) o e).1 ≠ 0 ∧
      esem M θ k e * algebraMap K[X] L (toPoly M (toW O (k + 1) o e).1) =
        ∑ i ∈ Finset.range (k + 1),
          algebraMap K[X] L (rsem M (toW O (k + 1) o e).2 i) * wv M θ k o i := by
  have : NoZeroSMulDivisors K[X] L := ⟨fun {c x} h ↦ by
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).1 h)
    · exact Or.inr h⟩
  set A := matOf M (k + 1) o.2
  set q0 : GPoly α × Row α := (GPoly.mul O (detL O (k + 1) o.2) e.1,
    rSmul O o.1 (lcomb O e.2 (adjL O (k + 1) o.2))) with hq0d
  have hq0 : toPoly M q0.1 = A.det * toPoly M e.1 := by
    simp only [q0, toPoly_mul, toPoly_detL]; rfl
  have hq00 : toPoly M q0.1 ≠ 0 := by rw [hq0]; exact mul_ne_zero hdet he.1
  have hB : ∀ i, rsem M q0.2 i = toPoly M o.1 * ∑ l ∈ Finset.range (k + 1),
      rsem M e.2 l * rsem M ((adjL O (k + 1) o.2).getD l []) i := by
    intro i
    simp only [q0, rsem_rSmul, rsem_eq_sum_getD, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    simp [adjL]
  have hraw : esem M θ k e * algebraMap K[X] L (toPoly M q0.1) =
      ∑ i ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M q0.2 i) * wv M θ k o i := by
    have hw := d_mul_sum_wv (M := M) (θ := θ) (k := k) o hd (fun i ↦ ∑ l ∈ Finset.range (k + 1),
      rsem M e.2 l * rsem M ((adjL O (k + 1) o.2).getD l []) i)
    rw [← det_smul_eq M o.2 hl hs he.2] at hw
    simp only [Algebra.smul_def] at hw
    simp_rw [hB, map_mul, mul_assoc, ← Finset.mul_sum, hw]
    have hev : evF θ k (algebraMap K[X] (ℕ → K[X]) A.det * rsem M e.2) =
        algebraMap K[X] L A.det * ev M θ (k + 1) e.2 := by
      simp [evF, ev_eq_evF, Finset.mul_sum, mul_assoc, A]
    rw [hev, esem, hq0, map_mul]
    field_simp [alg_ne_zero (L := L) he.1]
  obtain ⟨g, hg0, hg1, hg2⟩ := normQ_spec M q0 hq00
  have htoW : toW O (k + 1) o e = normQ O q0 := rfl
  rw [htoW]
  refine ⟨fun h0 ↦ hq00 (by rw [← hg1, h0, zero_mul]), ?_⟩
  have hG := alg_ne_zero (L := L) hg0
  apply mul_right_cancel₀ hG
  rw [Finset.sum_mul, mul_assoc, ← map_mul, hg1, hraw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_right_comm, ← map_mul, hg2]

/-- **`toW` gives the coordinates in the basis `w`**: `e · D = Σᵢ Aᵢ wᵢ`, `D ≠ 0`. -/
theorem toW_spec {o : Ord α} (G : Good M k o) (e : El α) (he : ElOk M k e) :
    toPoly M (toW O (k + 1) o e).1 ≠ 0 ∧
      esem M θ k e * algebraMap K[X] L (toPoly M (toW O (k + 1) o e).1) =
        ∑ i ∈ Finset.range (k + 1),
          algebraMap K[X] L (rsem M (toW O (k + 1) o e).2 i) * wv M θ k o i :=
  toW_spec' M G.length G.supp G.d0 (det_ne_zero_of_good M G) e he

/-- Independent basis vectors: the rows have non-zero determinant. -/
lemma det_ne_zero_of_li {o : Ord α} (hl : o.2.length = k + 1)
    (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) (hd : toPoly M o.1 ≠ 0)
    (hli : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k o i) :
    (matOf M (k + 1) o.2).det ≠ 0 := by
  have : NoZeroSMulDivisors K[X] L := ⟨fun {c x} h ↦ by
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).1 h)
    · exact Or.inr h⟩
  classical
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hmem : ∀ i : ℕ, i < k + 1 → o.2.getD i [] ∈ o.2 := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hi)]; exact List.getElem_mem _
  set c : ℕ → K[X] := fun i ↦ if h : i < k + 1 then v ⟨i, h⟩ else 0
  have hsum : ∑ i ∈ Finset.range (k + 1), c i • rsem M (o.2.getD i []) = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rcases lt_or_ge j (k + 1) with hj | hj
    · have := congrFun hv ⟨j, hj⟩
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      rw [← this, ← Fin.sum_univ_eq_sum_range (fun i ↦ c i * rsem M (o.2.getD i []) j)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [c, i.2, ↓reduceDIte]; rfl
    · exact Finset.sum_eq_zero fun i hi ↦ by
        rw [hs _ (hmem i (Finset.mem_range.1 hi)) j hj, mul_zero]
  have hw := d_mul_sum_wv (M := M) (θ := θ) (k := k) o hd c
  rw [hsum] at hw
  have hz : ∑ i : Fin (k + 1), v i • wv M θ k o i = 0 := by
    have hb : algebraMap K[X] L (toPoly M o.1) ≠ 0 := alg_ne_zero hd
    have h1 : ∑ i ∈ Finset.range (k + 1), c i • wv M θ k o i = 0 := by
      have : evF θ k (0 : ℕ → K[X]) = 0 := by simp [evF]
      rw [this] at hw
      exact (mul_eq_zero.1 hw).resolve_left hb
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ c i • wv M θ k o i)] at h1
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
    simp only [c, i.2, ↓reduceDIte]
  exact hv0 (funext fun i ↦ Fintype.linearIndependent_iff.1 hli v hz i)

end VerifiedRisch.R2
