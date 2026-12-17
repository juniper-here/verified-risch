import VerifiedRisch.R2RamPivot

/-!
# `pivots` finds an invertible minor (milestone 2, step 7)

`pivots_spec`: for `n` independent rows, `pivots` returns `n` columns `< N` on which the
`n × n` minor is invertible (the pivot rows are a triangular basis of the span of the rows).
-/

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open Ech Submodule

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O} {N : ℕ}

lemma getD_map_fst (acc : List (ℕ × List α)) (j : ℕ) :
    (acc.map (·.1)).getD j 0 = (acc.getD j (0, [])).1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases acc[j]? <;> simp

/-- **`pivots` finds `n` columns on which `n` independent rows have an invertible minor.** -/
theorem pivots_spec (L : List (List α))
    (hind : ∀ V : ℕ → K, (∀ a < N, ∑ i ∈ Finset.range L.length,
      V i * M.sem ((L.getD i []).getD a O.zero) = 0) → ∀ i < L.length, V i = 0) :
    (pivots O L N).length = L.length ∧ (∀ a ∈ pivots O L N, a < N) ∧
    (Matrix.of fun (i j : Fin L.length) ↦
      M.sem ((L.getD i []).getD ((pivots O L N).getD j 0) O.zero)).det ≠ 0 := by
  obtain ⟨hT, hN, hS⟩ : InvP (M := M) (N := N) L (L.foldl (pivStep O N) []) := by
    simpa using fold_inv (M := M) (N := N) L [] []
      ⟨⟨List.Pairwise.nil, by simp⟩, by simp, by simp [spn, spR]⟩
  generalize hacc : L.foldl (pivStep O N) [] = acc at hT hN hS
  have hP : pivots O L N = acc.map (·.1) := by rw [pivots, hacc]
  rw [hP]
  set m := acc.length with hm
  set n := L.length with hn
  have hacc' : ∀ j (hj : j < m), acc.getD j (0, []) = acc[j] := fun j hj ↦
    List.getD_eq_getElem _ _ hj
  have hLg : ∀ i (hi : i < n), L.getD i [] = L[i] := fun i hi ↦ List.getD_eq_getElem _ _ hi
  -- the triangular structure
  have htri : ∀ i j, i < j → j < m →
      M.sem (((acc.getD j (0, [])).2).getD (acc.getD i (0, [])).1 O.zero) = 0 := by
    intro i j hij hj
    rw [hacc' i (by omega), hacc' j hj]
    exact List.pairwise_iff_getElem.1 hT.1 i j (by omega) hj hij
  have hone : ∀ j < m, M.sem (((acc.getD j (0, [])).2).getD (acc.getD j (0, [])).1 O.zero) = 1 := by
    intro j hj
    rw [hacc' j hj]; exact hT.2 _ (List.getElem_mem hj)
  have hpcN : ∀ j < m, (acc.getD j (0, [])).1 < N := by
    intro j hj; rw [hacc' j hj]; exact hN _ (List.getElem_mem hj)
  have hTz := tri_zero (m := m)
    (fun i j ↦ M.sem (((acc.getD i (0, [])).2).getD (acc.getD j (0, [])).1 O.zero)) hone htri
  -- independence of the pivot rows
  have hLIu : LinearIndependent K (fun j : Fin m ↦ vv M N (acc.getD j (0, [])).2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hz := hTz (fun i ↦ if h : i < m then g ⟨i, h⟩ else 0) (fun j hj ↦ by
      have := congrFun hg ⟨(acc.getD j (0, [])).1, hpcN j hj⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [← sum_fin_range g (fun i ↦ M.sem (((acc.getD i (0, [])).2).getD
        (acc.getD j (0, [])).1 O.zero))] at *
      exact this) j j.2
    simpa using hz
  have hLIv : LinearIndependent K (fun i : Fin n ↦ vv M N (L.getD i [])) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := hind (fun i ↦ if h : i < n then g ⟨i, h⟩ else 0) (fun a ha ↦ by
      have := congrFun hg ⟨a, ha⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [← sum_fin_range g (fun i ↦ M.sem ((L.getD i []).getD a O.zero))] at *
      exact this) i i.2
    simpa using this
  have hspu : spn M N acc = span K (Set.range fun j : Fin m ↦ vv M N (acc.getD j (0, [])).2) := by
    unfold spn; congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
      exact ⟨⟨j, hj⟩, by rw [hacc' j hj]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨acc.getD j (0, []), by rw [hacc' j j.2]; exact List.getElem_mem _, rfl⟩
  have hspv : spR M N L = span K (Set.range fun i : Fin n ↦ vv M N (L.getD i [])) := by
    unfold spR; congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
      exact ⟨⟨j, hj⟩, by rw [hLg j hj]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨L.getD j [], by rw [hLg j j.2]; exact List.getElem_mem _, rfl⟩
  have hmn : m = n := by
    have h1 := finrank_span_eq_card hLIu
    have h2 := finrank_span_eq_card hLIv
    rw [← hspu, hS, hspv] at h1
    simpa [h1] using h2
  refine ⟨by simpa using hmn, fun a ha ↦ ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    exact hN q hq
  · intro hdet
    obtain ⟨v, hv, hvA⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    apply hv
    set x : Fin N → K := ∑ i : Fin n, v i • vv M N (L.getD i []) with hx
    have hxm : x ∈ spn M N acc := by
      rw [hS, hspv]; exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i, rfl⟩)
    rw [hspu, mem_span_range_iff_exists_fun] at hxm
    obtain ⟨g, hg⟩ := hxm
    have hgz := hTz (fun i ↦ if h : i < m then g ⟨i, h⟩ else 0) (fun j hj ↦ by
      have h1 := congrFun hg ⟨(acc.getD j (0, [])).1, hpcN j hj⟩
      have h2 := congrFun hvA ⟨j, by omega⟩
      simp only [hx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vv] at h1
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, getD_map_fst, Pi.zero_apply] at h2
      show ∑ i ∈ Finset.range m, (if h : i < m then g ⟨i, h⟩ else 0) *
        M.sem (((acc.getD i (0, [])).2).getD (acc.getD j (0, [])).1 O.zero) = 0
      rw [← sum_fin_range g (fun i ↦ M.sem (((acc.getD i (0, [])).2).getD
        (acc.getD j (0, [])).1 O.zero)), h1]
      exact h2)
    have hg0 : ∀ j : Fin m, g j = 0 := fun j ↦ by simpa using hgz j j.2
    have hx0 : ∑ i : Fin n, v i • vv M N (L.getD i []) = 0 := by
      rw [← hx, ← hg]; simp [hg0]
    funext i
    exact Fintype.linearIndependent_iff.1 hLIv v hx0 i

end VerifiedRisch.R2
