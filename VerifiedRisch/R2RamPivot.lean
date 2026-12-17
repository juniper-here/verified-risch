import VerifiedRisch.R2InfRam
import VerifiedRisch.Forms
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The pivot columns of the embedding (milestone 2, step 7)

`pivots` (Gaussian elimination, `R2InfRam`) finds columns `P` such that the `n × n` minor of
`n` independent rows on `P` is invertible (`pivots_spec`), which is what `ramPrde` needs to
read the coordinates in `R̄` off the first `N` coordinates (Cramer's rule, `R2RamCramer`).
-/

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open Ech Submodule

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (N : ℕ)

/-- The first `N` coordinates of a code, as a vector. -/
noncomputable def vv (r : List α) : Fin N → K := fun a ↦ M.sem (r.getD a O.zero)

lemma vv_fAdd (u v : List α) : vv M N (fAdd O u v) = vv M N u + vv M N v := by
  funext a; exact sem_getD_fAdd M u v a

lemma vv_fSmul (c : α) (u : List α) : vv M N (fSmul O c u) = M.sem c • vv M N u := by
  funext a; exact sem_getD_fSmul M c u a

/-- The span of the vectors of a list of pivot rows. -/
noncomputable def spn (l : List (ℕ × List α)) : Submodule K (Fin N → K) :=
  span K ((fun q : ℕ × List α ↦ vv M N q.2) '' {q | q ∈ l})

/-- The span of the vectors of a list of rows. -/
noncomputable def spR (L : List (List α)) : Submodule K (Fin N → K) :=
  span K ((fun r : List α ↦ vv M N r) '' {r | r ∈ L})

/-- Pivot rows: `1` at their own pivot, `0` at the earlier pivots. -/
def Tri (l : List (ℕ × List α)) : Prop :=
  l.Pairwise (fun q0 q ↦ M.sem (q.2.getD q0.1 O.zero) = 0) ∧
    ∀ q ∈ l, M.sem (q.2.getD q.1 O.zero) = 1

variable {M N}

lemma mem_spn {l : List (ℕ × List α)} {q : ℕ × List α} (h : q ∈ l) : vv M N q.2 ∈ spn M N l :=
  subset_span ⟨q, h, rfl⟩

lemma spn_append (l l' : List (ℕ × List α)) : spn M N (l ++ l') = spn M N l ⊔ spn M N l' := by
  simp only [spn, ← span_union]
  congr 1
  ext v; simp only [List.mem_append, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨q, h | h, rfl⟩
    exacts [Or.inl ⟨q, h, rfl⟩, Or.inr ⟨q, h, rfl⟩]
  · rintro (⟨q, h, rfl⟩ | ⟨q, h, rfl⟩)
    exacts [⟨q, Or.inl h, rfl⟩, ⟨q, Or.inr h, rfl⟩]

/-- The reduction of a row by pivot rows (the fold of `pivStep`). -/
def redF (O : COps α) (r : List α) (p : ℕ × List α) : List α :=
  fAdd O r (fSmul O (O.neg (r.getD p.1 O.zero)) p.2)

lemma vv_redF (r : List α) (p : ℕ × List α) :
    vv M N (redF O r p) = vv M N r - M.sem (r.getD p.1 O.zero) • vv M N p.2 := by
  rw [redF, vv_fAdd, vv_fSmul, M.sem_neg, neg_smul, sub_eq_add_neg]

lemma foldl_redF_keep (l : List (ℕ × List α)) (a : ℕ) (h : ∀ q ∈ l, M.sem (q.2.getD a O.zero) = 0)
    (r : List α) : M.sem ((l.foldl (redF O) r).getD a O.zero) = M.sem (r.getD a O.zero) := by
  induction l generalizing r with
  | nil => rfl
  | cons q l ih =>
    simp only [List.foldl_cons]
    rw [ih (fun q' hq' ↦ h q' (List.mem_cons_of_mem _ hq')), redF, sem_getD_fAdd,
      sem_getD_fSmul, h q (List.mem_cons_self), mul_zero, add_zero]

lemma foldl_redF_spec (l : List (ℕ × List α)) (hl : Tri M l) (r : List α) :
    vv M N (l.foldl (redF O) r) - vv M N r ∈ spn M N l ∧
      ∀ q ∈ l, M.sem ((l.foldl (redF O) r).getD q.1 O.zero) = 0 := by
  induction l generalizing r with
  | nil => simp
  | cons q l ih =>
    have hl' : Tri M l := ⟨(List.pairwise_cons.1 hl.1).2,
      fun q' hq' ↦ hl.2 _ (List.mem_cons_of_mem _ hq')⟩
    obtain ⟨ih1, ih2⟩ := ih hl' (redF O r q)
    simp only [List.foldl_cons]
    refine ⟨?_, fun q' hq' ↦ ?_⟩
    · have h2 : vv M N (redF O r q) - vv M N r ∈ spn M N (q :: l) := by
        rw [vv_redF, sub_sub_cancel_left]
        exact neg_mem (smul_mem _ _ (mem_spn List.mem_cons_self))
      have h1 : vv M N (l.foldl (redF O) (redF O r q)) - vv M N (redF O r q) ∈ spn M N (q :: l) :=
        span_mono (Set.image_mono fun x hx ↦ List.mem_cons_of_mem _ hx) ih1
      simpa using add_mem h1 h2
    · rcases List.mem_cons.1 hq' with rfl | hq'
      · rw [foldl_redF_keep l _ (fun q' hq' ↦ (List.pairwise_cons.1 hl.1).1 q' hq'), redF,
          sem_getD_fAdd, sem_getD_fSmul, M.sem_neg, hl.2 _ List.mem_cons_self]
        ring
      · exact ih2 q' hq'

/-- The invariant of the elimination after the rows `L`. -/
def InvP (L : List (List α)) (acc : List (ℕ × List α)) : Prop :=
  Tri M acc ∧ (∀ q ∈ acc, q.1 < N) ∧ spn M N acc = spR M N L

lemma sup_span_smul_add {V : Type*} [AddCommGroup V] [Module K V] (S : Submodule K V)
    (y w : V) (c : K) (hc : c ≠ 0) (hw : w ∈ S) :
    S ⊔ span K {c • (y + w)} = S ⊔ span K {y} := by
  apply le_antisymm
  · refine sup_le le_sup_left (span_le.2 (Set.singleton_subset_iff.2 ?_))
    rw [smul_add]
    exact add_mem (mem_sup_right (smul_mem _ _ (mem_span_singleton_self y)))
      (mem_sup_left (S.smul_mem c hw))
  · refine sup_le le_sup_left (span_le.2 (Set.singleton_subset_iff.2 ?_))
    have hmem : c⁻¹ • (c • (y + w)) - w ∈ S ⊔ span K {c • (y + w)} :=
      sub_mem (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _))) (mem_sup_left hw)
    have e : c⁻¹ • (c • (y + w)) - w = y := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]; abel
    rwa [e] at hmem

lemma spR_append_singleton (L : List (List α)) (r : List α) :
    spR M N (L ++ [r]) = spR M N L ⊔ span K {vv M N r} := by
  simp only [spR, ← span_union]
  congr 1
  ext v
  simp only [List.mem_append, List.mem_singleton, Set.mem_image, Set.mem_ofPred_eq,
    Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, h | rfl, rfl⟩
    exacts [Or.inl ⟨x, h, rfl⟩, Or.inr rfl]
  · rintro (⟨x, h, rfl⟩ | rfl)
    exacts [⟨x, Or.inl h, rfl⟩, ⟨r, Or.inr rfl, rfl⟩]

lemma pivStep_inv (L : List (List α)) (acc : List (ℕ × List α)) (r : List α)
    (h : InvP (M := M) (N := N) L acc) :
    InvP (M := M) (N := N) (L ++ [r]) (pivStep O N acc r) := by
  obtain ⟨hT, hN, hS⟩ := h
  have hfold : ∀ r' : List α, acc.foldl (redF O) r = r' → InvP (M := M) (N := N) (L ++ [r])
      (match (List.range N).find? (fun a ↦ !O.isZero (r'.getD a O.zero)) with
        | none => acc
        | some a => acc ++ [(a, fSmul O (O.inv (r'.getD a O.zero)) r')]) := by
    intro r' hr'
    obtain ⟨h1, h2⟩ := foldl_redF_spec (M := M) (N := N) acc hT r
    rw [hr'] at h1 h2
    rcases hf : (List.range N).find? (fun a ↦ !O.isZero (r'.getD a O.zero)) with _ | a
    · have hz : vv M N r' = 0 := by
        funext a
        have := List.find?_eq_none.1 hf a.1 (List.mem_range.2 a.2)
        simp only [Bool.not_eq_eq_eq_not] at this
        exact (M.isZero_iff _).1 (by simpa using this)
      rw [hz, zero_sub, neg_mem_iff] at h1
      refine ⟨hT, hN, ?_⟩
      rw [spR_append_singleton, ← hS]
      exact (sup_eq_left.2 (span_le.2 (Set.singleton_subset_iff.2 h1))).symm
    · have ha := List.find?_some hf
      have haN := List.mem_range.1 (List.mem_of_find?_eq_some hf)
      have hne : M.sem (r'.getD a O.zero) ≠ 0 := by
        intro h0
        have h1 := (M.isZero_iff _).2 h0
        rw [h1] at ha
        exact absurd ha (by decide)
      have hvq : vv M N (fSmul O (O.inv (r'.getD a O.zero)) r') =
          (M.sem (r'.getD a O.zero))⁻¹ • vv M N r' := by rw [vv_fSmul, M.sem_inv]
      refine ⟨⟨List.pairwise_append.2 ⟨hT.1, List.pairwise_singleton _ _, fun q0 hq0 q hq ↦ ?_⟩,
        fun q hq ↦ ?_⟩, fun q hq ↦ ?_, ?_⟩
      · rw [List.mem_singleton.1 hq, sem_getD_fSmul, M.sem_inv, h2 q0 hq0, mul_zero]
      · rcases List.mem_append.1 hq with hq | hq
        · exact hT.2 q hq
        · rw [List.mem_singleton.1 hq, sem_getD_fSmul, M.sem_inv, inv_mul_cancel₀ hne]
      · rcases List.mem_append.1 hq with hq | hq
        · exact hN q hq
        · rw [List.mem_singleton.1 hq]; exact haN
      · rw [spn_append, spR_append_singleton, ← hS]
        have hq1 : spn M N [(a, fSmul O (O.inv (r'.getD a O.zero)) r')] =
            span K {vv M N (fSmul O (O.inv (r'.getD a O.zero)) r')} := by
          simp only [spn, List.mem_singleton, Set.ofPred_eq_eq_singleton, Set.image_singleton]
        rw [hq1, hvq]
        have := sup_span_smul_add (spn M N acc) (vv M N r) (vv M N r' - vv M N r)
          (M.sem (r'.getD a O.zero))⁻¹ (inv_ne_zero hne) h1
        rwa [add_sub_cancel] at this
  exact hfold _ rfl

lemma fold_inv (rows L0 : List (List α)) (acc : List (ℕ × List α))
    (h : InvP (M := M) (N := N) L0 acc) :
    InvP (M := M) (N := N) (L0 ++ rows) (rows.foldl (pivStep O N) acc) := by
  induction rows generalizing L0 acc with
  | nil => simpa using h
  | cons r rows ih =>
    have := ih (L0 ++ [r]) _ (pivStep_inv L0 acc r h)
    simpa [List.foldl_cons, List.append_assoc] using this

lemma sum_fin_range {m : ℕ} (g : Fin m → K) (f : ℕ → K) :
    ∑ i : Fin m, g i * f i =
      ∑ i ∈ Finset.range m, (if h : i < m then g ⟨i, h⟩ else 0) * f i := by
  rw [Finset.sum_range]
  simp

/-- A row family with the pivot structure: coefficients vanish if the pivot columns do. -/
lemma tri_zero {m : ℕ} (c : ℕ → ℕ → K) (h1 : ∀ j < m, c j j = 1)
    (h0 : ∀ i j, i < j → j < m → c j i = 0) (b : ℕ → K)
    (hb : ∀ j < m, ∑ i ∈ Finset.range m, b i * c i j = 0) : ∀ j < m, b j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have := hb j hj
    rw [Finset.sum_eq_single j] at this
    · rw [h1 j hj, mul_one] at this; exact this
    · intro i hi hij
      have hi := Finset.mem_range.1 hi
      rcases lt_or_gt_of_ne hij with h | h
      · rw [ih i h hi, zero_mul]
      · rw [h0 j i h hi, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 hj) h

end VerifiedRisch.R2
