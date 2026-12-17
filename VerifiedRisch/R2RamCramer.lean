import VerifiedRisch.R2RamPivotSpec
import VerifiedRisch.R2LinAlgSpec
import VerifiedRisch.R2PrimEltSpec

/-!
# Cramer's rule on the pivot columns (milestone 2, step 7)

`vOf_spec`: for the pivot columns `P` of an embedding `ι` (`n` rows, invertible minor on `P`),
`cramer` returns the coefficients `a` with `Σₖ aₖ ι_{k,Pⱼ} = X_{Pⱼ}`; `vOf_unique`: they are
the only ones.
-/

namespace VerifiedRisch.R2

open Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (n : ℕ)

/-- Entry `(i, a)` of an embedding given by rows of codes. -/
noncomputable def ioS (iota : List (List α)) (i a : ℕ) : K :=
  M.sem ((iota.getD i []).getD a O.zero)

variable {M n}

lemma sem_getD_map_pivot (iota : List (List α)) (P : List ℕ) (i j : ℕ) (hi : i < iota.length)
    (hj : j < P.length) :
    M.sem (((iota.map fun row ↦ P.map fun a ↦ row.getD a O.zero).getD i []).getD j O.zero) =
      ioS M iota i (P.getD j 0) := by
  have e1 : (iota.map fun row ↦ P.map fun a ↦ row.getD a O.zero).getD i [] =
      P.map fun a ↦ (iota.getD i []).getD a O.zero := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  rw [e1, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, ioS,
    List.getD_eq_getElem _ _ hj]

lemma matK_set (m : ℕ) (rows : List (List α)) (k : Fin m) (u : List α)
    (hk : (k : ℕ) < rows.length) :
    matK M m (rows.set k u) = (matK M m rows).updateRow k (fun j ↦ M.sem (u.getD j O.zero)) := by
  ext i j
  simp only [matK, Matrix.of_apply, Matrix.updateRow_apply]
  by_cases h : i = k
  · subst h
    simp [List.getD_eq_getElem?_getD, hk]
  · have : (k : ℕ) ≠ i := fun h' ↦ h (Fin.ext h'.symm)
    simp [List.getD_eq_getElem?_getD, this, h]

/-- The minor of the embedding on the columns `P`. -/
noncomputable def minor (iota : List (List α)) (P : List ℕ) :
    Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ ioS M iota i (P.getD j 0)

lemma matK_pivot (iota : List (List α)) (P : List ℕ) (hl : iota.length = n)
    (hP : P.length = n) :
    matK M n (iota.map fun row ↦ P.map fun a ↦ row.getD a O.zero) = minor (M := M) iota P := by
  ext i j
  simp only [matK, minor, Matrix.of_apply]
  exact sem_getD_map_pivot iota P i j (by omega) (by omega)

/-- **Cramer's rule on the pivot columns.** -/
theorem vOf_spec (iota : List (List α)) (P : List ℕ) (hl : iota.length = n) (hP : P.length = n)
    (hdet : (minor (M := M) (n := n) iota P).det ≠ 0) (X : List α) (j : ℕ) (hj : j < n) :
    ∑ k ∈ Finset.range n, M.sem ((cramer O n (iota.map fun row ↦ P.map fun a ↦ row.getD a O.zero)
      (P.map fun a ↦ X.getD a O.zero)).getD k O.zero) * ioS M iota k (P.getD j 0) =
      M.sem (X.getD (P.getD j 0) O.zero) := by
  set iP := iota.map fun row ↦ P.map fun a ↦ row.getD a O.zero with hiP
  set u := P.map fun a ↦ X.getD a O.zero with hu
  set A := minor (M := M) (n := n) iota P with hA
  have hlen : iP.length = n := by simp [hiP, hl]
  have hdK : M.sem (detK O n iP) = A.det := by
    rw [sem_detK M n iP hlen, hiP, matK_pivot iota P hl hP]
  set b : Fin n → K := fun j ↦ M.sem (u.getD j O.zero) with hb
  have hcr : ∀ k (hk : k < n), M.sem ((cramer O n iP u).getD k O.zero) =
      (A.updateRow ⟨k, hk⟩ b).det * (A.det)⁻¹ := by
    intro k hk
    have hset := matK_set (M := M) n iP ⟨k, hk⟩ u (by simp [hlen, hk])
    rw [hiP, matK_pivot iota P hl hP] at hset
    simp only [cramer]
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      List.getElem_range, M.sem_mul, M.sem_inv, hdK,
      sem_detK M n _ (by simp [hlen]), hset]
  have hmul := congrFun (Matrix.mulVec_cramer A.transpose b) ⟨j, hj⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply,
    Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at hmul
  have hbj : b ⟨j, hj⟩ = M.sem (X.getD (P.getD j 0) O.zero) := by
    simp only [hb, hu]
    rw [List.getD_eq_getElem _ _ (by simpa [hP] using hj), List.getElem_map,
      List.getD_eq_getElem P 0 (by omega)]
  rw [← hbj, Finset.sum_range]
  have h3 : ∀ k : Fin n, M.sem ((cramer O n iP u).getD k O.zero) * ioS M iota k (P.getD j 0) =
      (A.updateRow k b).det * (A.det)⁻¹ * A k ⟨j, hj⟩ := fun k ↦ by
    rw [hcr k k.2]; rfl
  rw [Finset.sum_congr rfl fun k _ ↦ h3 k]
  have h4 : ∑ k : Fin n, (A.updateRow k b).det * (A.det)⁻¹ * A k ⟨j, hj⟩ =
      (∑ k : Fin n, A k ⟨j, hj⟩ * (A.updateRow k b).det) * (A.det)⁻¹ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h4, hmul]
  field_simp

/-- **Uniqueness**: the coefficients on the pivot columns determine the combination. -/
theorem unique_of_minor (iota : List (List α)) (P : List ℕ)
    (hdet : (minor (M := M) (n := n) iota P).det ≠ 0) (W V : ℕ → K)
    (h : ∀ j < n, ∑ k ∈ Finset.range n, W k * ioS M iota k (P.getD j 0) =
      ∑ k ∈ Finset.range n, V k * ioS M iota k (P.getD j 0)) : ∀ k < n, W k = V k := by
  have hv : Matrix.vecMul (fun k : Fin n ↦ W k - V k) (minor (M := M) (n := n) iota P) = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, minor, Matrix.of_apply, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    have := h j j.2
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ W k * ioS M iota k (P.getD j 0)),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ V k * ioS M iota k (P.getD j 0))] at this
    exact this
  have := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  intro k hk
  have := congrFun this ⟨k, hk⟩
  simpa [sub_eq_zero] using this

end VerifiedRisch.R2
