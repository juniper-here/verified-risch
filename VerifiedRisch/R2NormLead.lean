import VerifiedRisch.R2NormCode
import VerifiedRisch.R2StepCode
import VerifiedRisch.R2Ker

/-!
# Row reduction: degrees and the leading matrix (milestone 2, step 4e)

`rlen` bounds the degrees of a row (`degree_lt_rlen`, `rlen_le`); `lc` is the leading matrix.
`leadKer_none`: when `leadKer` finds nothing, the leading matrix is nonsingular.
`leadKer_some`: otherwise it returns a constant `c ≠ 0` with `c · A = 0`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma degree_lt_trim_length (p : GPoly α) : (toPoly M p).degree < (trim O p).length := by
  simpa [toPoly_trim] using degree_toPoly_lt M (trim O p)

lemma trim_length_le (p : GPoly α) {m : ℕ} (h : (toPoly M p).degree < m) :
    (trim O p).length ≤ m := by
  by_cases ht : trim O p = []
  · simp [ht]
  · have h0 : toPoly M p ≠ 0 := fun h0 ↦ ht ((trim_eq_nil_iff M p).2 h0)
    have h1 := (natDegree_toPoly_of_trim_ne_nil M ht).1
    have h2 := (natDegree_lt_iff_degree_lt h0).2 h
    have h3 : (trim O p).length ≠ 0 := by simpa using ht
    omega

/-- Every entry of the first `n` has degree below `rlen`. -/
lemma degree_lt_rlen (r : Row α) (n : ℕ) {j : ℕ} (hj : j < n) :
    (rsem M r j).degree < rlen O r n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rlen]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact (ih hj).trans_le (by exact_mod_cast le_max_left _ _)
    · exact (degree_lt_trim_length M _).trans_le (by exact_mod_cast le_max_right _ _)

lemma rlen_le (r : Row α) (n m : ℕ) (h : ∀ j < n, (rsem M r j).degree < m) : rlen O r n ≤ m := by
  induction n with
  | zero => simp [rlen]
  | succ n ih =>
    rw [rlen]
    exact max_le (ih fun j hj ↦ h j (by omega)) (trim_length_le M _ (h n (by omega)))

lemma rlen_eq_zero (r : Row α) (n : ℕ) (h : rlen O r n = 0) {j : ℕ} (hj : j < n) : rsem M r j = 0 := by
  have := degree_lt_rlen M r n hj
  rw [h] at this
  simpa using this

/-- The leading coefficient `A_ij` (coefficient of `t^(ℓ_i - 1)`). -/
noncomputable def lc (n : ℕ) (rows : List (Row α)) (i j : ℕ) : K :=
  (rsem M (rows.getD i []) j).coeff (rlen O (rows.getD i []) n - 1)

/-- The leading matrix. -/
noncomputable def leadMat (n : ℕ) (rows : List (Row α)) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ lc M n rows i j

lemma sem_getD (p : GPoly α) (m : ℕ) : M.sem (p.getD m O.zero) = (toPoly M p).coeff m := by
  rw [coeff_toPoly, ← M.sem_zero, List.getD_map]

lemma toPoly_mat_leadRows (n : ℕ) (rows : List (Row α)) (i : ℕ) {j : ℕ} (hj : j < n) :
    toPoly M (mat (leadRows O n rows) i j) = C (lc M n rows i j) := by
  rw [mat, leadRows, lc, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases rows[i]? with
  | none => simp [ent, rsem]
  | some r =>
    simp only [Option.map_some, Option.getD_some]
    rw [show ent j (mkRow n fun j ↦ [(ent j r).getD (rlen O r n - 1) O.zero]) =
      [(ent j r).getD (rlen O r n - 1) O.zero] from by
        rw [ent, mkRow, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hj]; rfl]
    simp [rsem, ← sem_getD]

lemma toPoly_tPoly : toPoly M (tPoly O) = X := by simp [tPoly, M.sem_zero, M.sem_one]

lemma X_dvd_C_iff (a : K) : X ∣ C a ↔ a = 0 := by
  rw [X_dvd_iff, coeff_C_zero]

/-- **`leadKer` finds nothing only for a nonsingular leading matrix.** -/
theorem leadKer_none (n : ℕ) (rows : List (Row α)) (h : leadKer O n rows = none) :
    (leadMat M n rows).det ≠ 0 := by
  rw [leadKer, Option.map_eq_none_iff, List.find?_eq_none] at h
  have hX : toPoly M (tPoly O) ≠ 0 := by rw [toPoly_tPoly]; exact X_ne_zero
  have hall := (all_dvd_iff M _ (tPoly O) hX).1 (by
    simp only [List.all_eq_true]
    intro g hg
    simpa using h g hg)
  rw [toPoly_tPoly] at hall
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  apply hc0
  funext k
  let v : ℕ → K[X] := fun k ↦ if hk : k < n then C (c ⟨k, hk⟩) else 0
  have hv : v ∈ spanR M (kerMod O n n (leadRows O n rows) fun _ ↦ tPoly O) := by
    rw [mem_kerMod]
    refine ⟨fun k hk ↦ by simp [v, show ¬k < n by omega], fun j hj ↦ ?_⟩
    rw [toPoly_tPoly]
    have : ∑ i ∈ Finset.range n, v i * toPoly M (mat (leadRows O n rows) i j) =
        C (Matrix.vecMul c (leadMat M n rows) ⟨j, hj⟩) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ v i * toPoly M (mat (leadRows O n rows) i j))]
      simp only [v, Fin.is_lt, dite_true, toPoly_mat_leadRows M n rows _ hj, ← C_mul,
        Matrix.vecMul, dotProduct, leadMat, Matrix.of_apply, map_sum]
    rw [this, hc]
    simp
  have := hall v hv k
  simpa [v, X_dvd_C_iff] using this

/-- **What `leadKer` returns**: a constant `c ≠ 0` with `c · A = 0`. -/
theorem leadKer_some (n : ℕ) (rows : List (Row α)) {c : List α} (h : leadKer O n rows = some c) :
    (∃ k < n, M.sem (c.getD k O.zero) ≠ 0) ∧
      ∀ j < n, ∑ k ∈ Finset.range n, M.sem (c.getD k O.zero) * lc M n rows k j = 0 := by
  rw [leadKer, Option.map_eq_some_iff] at h
  obtain ⟨g, hg, rfl⟩ := h
  have hgp := List.find?_some hg
  have hgm := List.mem_of_find?_eq_some hg
  have hX : toPoly M (tPoly O) ≠ 0 := by rw [toPoly_tPoly]; exact X_ne_zero
  have hk := (mem_kerMod M n n _ _ (rsem M g)).1 (mem_spanR M _ hgm)
  rw [toPoly_tPoly] at hk
  have hc : ∀ k < n, M.sem (((List.range n).map fun k ↦ (ent k g).headD O.zero).getD k O.zero) =
      (rsem M g k).coeff 0 := by
    intro k hk'
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk', Option.map_some,
      Option.getD_some, rsem, ← sem_getD]
    cases ent k g <;> rfl
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp only [List.all_eq_false, isZero_mod_iff M _ _ hX, toPoly_tPoly,
      Bool.not_eq_eq_eq_not, Bool.not_true] at hgp
    obtain ⟨a, ha, hna⟩ := hgp
    obtain ⟨k, hkl, rfl⟩ := List.getElem_of_mem ha
    have hrs : rsem M g k = toPoly M g[k] := by
      simp [rsem, ent, List.getD_eq_getElem?_getD, hkl]
    have hkn : k < n := by
      by_contra hkn
      apply hna
      rw [← hrs, hk.1 k (by omega)]
      exact dvd_zero _
    refine ⟨k, hkn, ?_⟩
    rw [hc k hkn]
    intro h0
    exact hna (hrs ▸ X_dvd_iff.2 h0)
  · have := X_dvd_iff.1 (hk.2 j hj)
    rw [finsetSum_coeff] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k hk' ↦ ?_
    rw [toPoly_mat_leadRows M n rows k hj, coeff_mul_C, hc k (Finset.mem_range.1 hk')]

end VerifiedRisch.R2
