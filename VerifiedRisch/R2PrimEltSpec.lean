import VerifiedRisch.R2LinAlgSpec
import VerifiedRisch.R2PrimEltAlg
import VerifiedRisch.R2NormLead
import VerifiedRisch.R2InfCurve
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# The primitive element search at infinity succeeds (milestone 2, step 7)

`primElt_isSome`: when the table `c` holds the structure constants of a reduced `K`-algebra `A`
(`IsTable`), the search over `v_s`, `s ≤ n³`, finds a `v_s` whose characteristic polynomial is
squarefree. The algebra is `R2PrimEltAlg.exists_squarefree_charpoly`; this file connects it to
the code (`mulMatK`, `charPolyK`, `sqfreeP`). Whether `resTable` is such a table is not proved
yet.
-/

namespace VerifiedRisch.R2

open GPoly Ech Polynomial

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)

lemma sem_sumA (f : ℕ → α) (N : ℕ) :
    M.sem (sumA O f N) = ∑ k ∈ Finset.range N, M.sem (f k) := by
  induction N with
  | zero => simp [sumA, M.sem_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [sumA, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      M.sem_add]

/-- **`sqfreeP` accepts every squarefree polynomial** (characteristic zero). -/
lemma sqfreeP_of_squarefree [CharZero K] (m : GPoly α) (h : Squarefree (toPoly M m)) :
    sqfreeP O m = true := by
  have hsep : (toPoly M m).Separable := PerfectField.separable_iff_squarefree.2 h
  obtain ⟨h1, h2⟩ := egcd_dvd M m (derivX O m)
  rw [toPoly_derivX] at h2
  have hu : IsUnit (toPoly M (egcd O m (derivX O m)).1) := hsep.isUnit_of_dvd' h1 h2
  simp only [sqfreeP, decide_eq_true_eq]
  refine trim_length_le M _ ?_
  rw [toPoly_gcd, degree_eq_zero_of_isUnit hu]
  exact_mod_cast Nat.zero_lt_one

variable (n : ℕ) {A : Type*} [CommRing A] [Algebra K A] (b : Module.Basis (Fin n) K A)

/-- The table `c` holds the structure constants of `A` in the basis `b`. -/
def IsTable (c : List (List (List α))) : Prop :=
  ∀ (i j l : Fin n), M.sem (((c.getD i []).getD j []).getD l O.zero) = b.repr (b i * b j) l

/-- The element of `A` with coordinates `v`. -/
noncomputable def eltB (v : List α) : A := ∑ j : Fin n, M.sem (v.getD j O.zero) • b j

lemma sem_unitK (i j : ℕ) (hj : j < n) :
    M.sem ((unitK O n i).getD j O.zero) = if j = i then 1 else 0 := by
  rw [unitK, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  split_ifs <;> simp [M.sem_one, M.sem_zero]

lemma sem_rMul_unitK (c : List (List (List α))) (v : List α) (i l : ℕ) (hi : i < n)
    (hl : l < n) :
    M.sem ((rMul O n c (unitK O n i) v).getD l O.zero) = ∑ j ∈ Finset.range n,
      M.sem (v.getD j O.zero) * M.sem (((c.getD i []).getD j []).getD l O.zero) := by
  rw [rMul, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_range,
    sem_sumA, Finset.sum_eq_single i]
  · rw [sem_sumA]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [M.sem_mul, M.sem_mul, sem_unitK M n i i hi]
    simp
  · intro i' hi' hne
    rw [sem_sumA]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [M.sem_mul, M.sem_mul, sem_unitK M n i i' (Finset.mem_range.1 hi')]
    simp [hne]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

/-- **`mulMatK` is the transpose of the matrix of multiplication.** -/
lemma matK_mulMatK (c : List (List (List α))) (hc : IsTable M n b c) (v : List α) :
    matK M n (mulMatK O n c v) = (Algebra.leftMulMatrix b (eltB M n b v)).transpose := by
  ext i l
  simp only [matK, Matrix.of_apply, Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [mulMatK, List.getD_eq_getElem _ ([] : List α) (by simp), List.getElem_map,
    List.getElem_range, sem_rMul_unitK M n c v i l i.2 l.2, eltB, Finset.sum_mul, map_sum,
    Finset.sum_apply', ← Fin.sum_univ_eq_sum_range
      (fun j ↦ M.sem (v.getD j O.zero) * M.sem (((c.getD i []).getD j []).getD l O.zero))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm (b j), hc]

lemma toPoly_charPolyK_mulMatK [CharZero K] [Module.Finite K A] (c : List (List (List α)))
    (hc : IsTable M n b c) (v : List α) :
    toPoly M (charPolyK O n (mulMatK O n c v)) = (Algebra.lmul K A (eltB M n b v)).charpoly := by
  rw [toPoly_charPolyK M n, matK_mulMatK M n b c hc, Matrix.charpoly_transpose,
    Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]

lemma eltB_vS (s : ℕ) : eltB M n b (vS O n s) = ∑ i : Fin n, ((s : K) ^ (i : ℕ)) • b i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vS, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    M.sem_natCast, Nat.cast_pow]

/-- **`primElt` with `n³` tries succeeds on a reduced algebra**: `c` the structure constants of
a reduced `K`-algebra `A` with basis `b` (`n` elements, characteristic zero). -/
theorem primElt_isSome [CharZero K] [Module.Finite K A] [IsReduced A] (c : List (List (List α)))
    (hc : IsTable M n b c) : (primElt O n c (n ^ 3)).isSome := by
  obtain ⟨s, hs, hsq⟩ := exists_squarefree_charpoly K A b
  rw [primElt, List.find?_isSome]
  refine ⟨(vS O n s, charPolyK O n (mulMatK O n c (vS O n s))),
    List.mem_map.2 ⟨s, List.mem_range.2 (by omega), rfl⟩, sqfreeP_of_squarefree M _ ?_⟩
  rw [toPoly_charPolyK_mulMatK M n b c hc, eltB_vS]
  exact hsq

/-- `primEltC`, which tries some candidates first, succeeds too. -/
theorem primEltC_isSome [CharZero K] [Module.Finite K A] [IsReduced A] (c : List (List (List α)))
    (hc : IsTable M n b c) (cands : List (List α)) : (primEltC n O c cands (n ^ 3)).isSome := by
  unfold primEltC
  split
  · rfl
  · exact primElt_isSome M n b c hc

end VerifiedRisch.R2
