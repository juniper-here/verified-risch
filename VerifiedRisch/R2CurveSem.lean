import VerifiedRisch.R2CurvePres
import VerifiedRisch.R2NormSemP

/-!
# Semantics of the residue algebra's code (milestone H6)

`eltB_rMul`: `rMul` multiplies; `eltB_powsK`: the rows of `powsK` hold the powers of `v`;
`eltB_toPowers`: `toPowers` (Cramer's rule) gives the coordinates of `u` in these powers.
-/

open Polynomial Differential

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)
  (n : ℕ) {A : Type*} [CommRing A] [Algebra K A] (b : Module.Basis (Fin n) K A)

/-- **`rMul` multiplies.** -/
lemma eltB_rMul {c : List (List (List α))} (hc : IsTable M n b c) (u v : List α) :
    eltB M n b (rMul O n c u v) = eltB M n b u * eltB M n b v := by
  have hl : ∀ l : Fin n, M.sem ((rMul O n c u v).getD l O.zero) = ∑ i : Fin n, ∑ j : Fin n,
      M.sem (u.getD i O.zero) * M.sem (v.getD j O.zero) * b.repr (b i * b j) l := by
    intro l
    rw [rMul, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, sem_sumA,
      Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sem_sumA, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [M.sem_mul, M.sem_mul, hc]
  have hb : ∀ i j : Fin n, b i * b j = ∑ l : Fin n, b.repr (b i * b j) l • b l := fun i j ↦
    (b.sum_repr _).symm
  have h2 : ∀ i j : Fin n, ∑ l : Fin n, (M.sem (u.getD i O.zero) * M.sem (v.getD j O.zero) *
      b.repr (b i * b j) l) • b l =
      (M.sem (u.getD i O.zero) * M.sem (v.getD j O.zero)) • (b i * b j) := fun i j ↦ by
    conv_rhs => rw [← b.sum_repr (b i * b j)]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_smul]
  have h3 : ∑ l : Fin n, (∑ i : Fin n, ∑ j : Fin n, M.sem (u.getD i O.zero) *
      M.sem (v.getD j O.zero) * b.repr (b i * b j) l) • b l = ∑ i : Fin n, ∑ j : Fin n,
      ∑ l : Fin n, (M.sem (u.getD i O.zero) * M.sem (v.getD j O.zero) *
        b.repr (b i * b j) l) • b l := by
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  have h4 : eltB M n b (rMul O n c u v) = ∑ l : Fin n, (∑ i : Fin n, ∑ j : Fin n,
      M.sem (u.getD i O.zero) * M.sem (v.getD j O.zero) * b.repr (b i * b j) l) • b l := by
    simp only [eltB, hl]
  rw [h4, h3]
  simp only [h2, eltB, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  exact Finset.sum_comm

lemma eltB_one {one : List α} (hone : ∀ l : Fin n, M.sem (one.getD l O.zero) = b.repr 1 l) :
    eltB M n b one = 1 := by
  simp only [eltB, hone]
  exact b.sum_repr 1

/-- The rows of `powsK` hold the powers of `v`. -/
lemma eltB_powsK {c : List (List (List α))} (hc : IsTable M n b c) {one : List α}
    (hone : ∀ l : Fin n, M.sem (one.getD l O.zero) = b.repr 1 l) (v : List α) (k : ℕ)
    (hk : k < n) : eltB M n b ((powsK O n c one v).getD k []) = eltB M n b v ^ k := by
  rw [powsK, getD_map_range _ _ _ hk]
  clear hk
  induction k with
  | zero => simpa using eltB_one M n b hone
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, eltB_rMul M n b hc,
      ih, pow_succ]

section Cramer

variable {c : List (List (List α))} (hc : IsTable M n b c) {one : List α}
  (hone : ∀ l : Fin n, M.sem (one.getD l O.zero) = b.repr 1 l) (v : List α)

lemma powsK_length : (powsK O n c one v).length = n := by simp [powsK]

include hc hone in
/-- The matrix of the powers of `v`: its rows are their coordinates. -/
lemma matK_powsK (k l : Fin n) :
    matK M n (powsK O n c one v) k l = b.repr (eltB M n b v ^ (k : ℕ)) l := by
  rw [← eltB_powsK M n b hc hone v k k.2]
  simp only [matK, Matrix.of_apply, eltB]
  rw [map_sum, Finset.sum_apply']
  simp [Finsupp.single_apply]

include hc hone in
lemma det_powsK_ne_zero (hli : LinearIndependent K fun k : Fin n ↦ eltB M n b v ^ (k : ℕ)) :
    (matK M n (powsK O n c one v)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  have := hli.map' b.equivFun.toLinearMap (LinearMap.ker_eq_bot.2 b.equivFun.injective)
  convert this using 1
  funext k
  ext l
  have := matK_powsK M n b hc hone v k l
  simpa [Matrix.row_apply] using this

include hc hone in
/-- **`toPowers` is Cramer's rule**: `u = Σ aₖ vᵏ`. -/
lemma eltB_toPowers (hli : LinearIndependent K fun k : Fin n ↦ eltB M n b v ^ (k : ℕ))
    (u : List α) :
    eltB M n b u = ∑ k : Fin n, M.sem ((toPowers O n c one v u).getD k O.zero) •
      eltB M n b v ^ (k : ℕ) := by
  classical
  set P := powsK O n c one v with hP
  set Pm := matK M n P with hPm
  have hd := det_powsK_ne_zero M n b hc hone v hli
  have hdK : M.sem (detK O n P) = Pm.det := sem_detK M n P (powsK_length n v)
  set uv : Fin n → K := fun l ↦ M.sem (u.getD l O.zero) with huv
  have ha : ∀ k : Fin n, M.sem ((toPowers O n c one v u).getD k O.zero) =
      Matrix.det (Pm.updateRow k uv) * (Pm.det)⁻¹ := by
    intro k
    rw [toPowers, getD_map_range _ _ _ k.2, M.sem_mul, M.sem_inv, hdK]
    congr 1
    rw [sem_detK M n _ (by simp [powsK_length])]
    congr 1
    ext i l
    simp only [matK, Matrix.of_apply, Matrix.updateRow_apply, hPm]
    split_ifs with h
    · subst h
      have hlen : (i : ℕ) < (powsK O n c one v).length := by simp [powsK_length]
      simp [huv, List.getD_eq_getElem?_getD, hlen]
    · simp [List.getD_eq_getElem?_getD, Ne.symm (Fin.val_ne_of_ne h), hP]
  have e : ∀ i : Fin n, (Pm.transpose.updateCol i uv).det = (Pm.updateRow i uv).det :=
    fun i ↦ by
      rw [← Matrix.det_transpose, Matrix.updateCol_transpose, Matrix.transpose_transpose]
  have hcr : ∀ l : Fin n, ∑ k : Fin n, Matrix.det (Pm.updateRow k uv) * Pm k l =
      Pm.det * uv l := by
    intro l
    have h := congrFun (Matrix.mulVec_cramer Pm.transpose uv) l
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_apply, e,
      Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at h
    simpa [mul_comm] using h
  have hsum : ∀ l : Fin n, ∑ k : Fin n, (Matrix.det (Pm.updateRow k uv) * Pm.det⁻¹) * Pm k l =
      uv l := by
    intro l
    calc _ = (∑ k : Fin n, Matrix.det (Pm.updateRow k uv) * Pm k l) * Pm.det⁻¹ := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = uv l := by rw [hcr, ← div_eq_mul_inv]; exact mul_div_cancel_left₀ _ hd
  have hrow : ∀ k : Fin n, ∑ l : Fin n, Pm k l • b l = eltB M n b v ^ (k : ℕ) := fun k ↦ by
    simp only [matK_powsK M n b hc hone v k, hPm, hP]
    exact b.sum_repr _
  simp only [ha]
  calc eltB M n b u = ∑ l : Fin n, uv l • b l := rfl
    _ = ∑ l : Fin n, (∑ k : Fin n, (Matrix.det (Pm.updateRow k uv) * Pm.det⁻¹) * Pm k l) • b l :=
        Finset.sum_congr rfl fun l _ ↦ by rw [hsum]
    _ = ∑ k : Fin n, (Matrix.det (Pm.updateRow k uv) * Pm.det⁻¹) • eltB M n b v ^ (k : ℕ) := by
        simp only [Finset.sum_smul, ← hrow, Finset.smul_sum, mul_smul]
        exact Finset.sum_comm

end Cramer

section Pres

variable [CharZero K] [Module.Finite K A] {c : List (List (List α))} {cands : List (List α)}
  {v : List α} {m : GPoly α}

/-- **The powers `1, v, …, vⁿ⁻¹` of a primitive element are independent.** -/
lemma powers_linearIndependent (hc : IsTable M n b c)
    (h : primEltC n O c cands (n ^ 3) = some (v, m)) :
    LinearIndependent K fun k : Fin n ↦ eltB M n b v ^ (k : ℕ) := by
  obtain ⟨h1, -⟩ := charpoly_of_primEltC M n b hc h
  have hmon : (toPoly M m).Monic := h1 ▸ LinearMap.charpoly_monic _
  have hdeg : (toPoly M m).natDegree = n := by
    rw [← h1, ← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  let pb := (AdjoinRoot.powerBasis' hmon).map (presEquiv M n b hc h)
  have hdim : pb.dim = n := by simp [pb, hdeg]
  have hgen : pb.gen = eltB M n b v := by
    simp [pb, presEquiv_root M n b hc h]
  have := pb.basis.linearIndependent
  have h2 := this.comp (Fin.cast hdim.symm) (Fin.cast_injective _)
  convert h2 using 1
  funext k
  simp [PowerBasis.coe_basis, hgen]

end Pres

end VerifiedRisch.R2
