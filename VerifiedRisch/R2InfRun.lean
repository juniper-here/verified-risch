import VerifiedRisch.R2InfStep
import VerifiedRisch.R2InfElim

/-!
# The loop at infinity is complete

`iRun_complete`: the steps and eliminations keep the true solution. `infPrde_complete`: every
true solution of bounded weighted degree is reproduced by constant parameters that meet every
condition (given Seidenberg's bound `hM` and an oracle meeting `OSpec`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (n : ℕ)

local notation "tp" => GPoly.toPoly M

/-- **The loop keeps the true solution**: after `s` steps from `N`, above weighted degree
`N − s`. -/
theorem iRun_complete (prdeR : α → List (List α) → List (List α) × List (List α))
    (w0 w1 : α) (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α) (Gs : List (Row α))
    (y : ℕ → K[X]) (c : ℕ → K)
    (hy : ∀ k < n, Lop (M.sem w0) (M.sem w1) (tp a) (tp b) (tp EM.1)
      (fun i k ↦ tp (mat EM.2 i k)) n y k =
        ∑ m ∈ Finset.range Gs.length, tp EM.1 * tp (Ech.ent k (Gs.getD m [])) * C (c m))
    (hE : tp EM.1 ≠ 0)
    (hM : ∀ i < n, ∀ k < n, DegLe (tp (mat EM.2 i k))
      ((tp EM.1).natDegree + e.getD k 0 - e.getD i 0))
    (ha : M.sem (a.getD (a.length - 1) O.zero) ≠ 0)
    (hb : b = [] ∨ M.sem (b.getD (b.length - 1) O.zero) ≠ 0)
    (hO : OSpec M n prdeR (dTop (M.sem w1) (tp EM.1) (fun i k ↦ tp (mat EM.2 i k)) e)) :
    ∀ (s : ℕ) (N : ℤ) (st : ISt α) (π : ℕ → K), IInv n Gs st →
    ISem M n Gs e y c N st π →
      IInv n Gs (iRun O n prdeR w0 w1 EM e a b Gs N s st) ∧
        ∃ π', ISem M n Gs e y c (N - s) (iRun O n prdeR w0 w1 EM e a b Gs N s st) π'
  | 0, N, st, π, hI, hS => by
    simp only [iRun, Nat.cast_zero, sub_zero]; exact ⟨hI, π, hS⟩
  | s + 1, N, st, π, hI, hS => by
    have h1 := iStep_complete M n prdeR w0 w1 EM e a b Gs y c hy hE hM ha hb hO N st π hI hS
    set st1 := iStep O n prdeR w0 w1 EM e a b Gs N st with hst1
    obtain ⟨hI1, π1, hS1⟩ := h1
    have h2 := elimC_sem M n Gs e y c (N - 1) Gs.length le_rfl st1.rows.length st1 hI1 π1 hS1
    set st2 := elimC O Gs.length st1.rows.length st1 with hst2
    obtain ⟨hI2, π2, hS2⟩ := h2
    obtain ⟨hI3, π3, hS3⟩ :=
      iRun_complete prdeR w0 w1 EM e a b Gs y c hy hE hM ha hb hO s (N - 1) st2 π2 hI2 hS2
    have he : iRun O n prdeR w0 w1 EM e a b Gs N (s + 1) st =
        iRun O n prdeR w0 w1 EM e a b Gs (N - 1) s st2 := rfl
    rw [he]
    refine ⟨hI3, π3, ?_⟩
    rw [show N - ((s + 1 : ℕ) : ℤ) = N - 1 - s by push_cast; ring]
    exact hS3


lemma foldr_min_le : ∀ (l : List ℤ) (N : ℤ), l.foldr min N ≤ N ∧ ∀ x ∈ l, l.foldr min N ≤ x
  | [], N => ⟨le_rfl, by simp⟩
  | x :: l, N => by
    obtain ⟨h1, h2⟩ := foldr_min_le l N
    refine ⟨(min_le_right _ _).trans h1, fun z hz ↦ ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h2 z hz)

/-- **The loop at infinity is complete.** Every true solution `y` (with constant `c`) of weighted
degree `≤ N` is reproduced by some constant parameters, which meet every condition. -/
theorem infPrde_complete (prdeR : α → List (List α) → List (List α) × List (List α))
    (w0 w1 : α) (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α) (Gs : List (Row α))
    (y : ℕ → K[X]) (c : ℕ → K)
    (hy : ∀ k < n, Lop (M.sem w0) (M.sem w1) (tp a) (tp b) (tp EM.1)
      (fun i k ↦ tp (mat EM.2 i k)) n y k =
        ∑ m ∈ Finset.range Gs.length, tp EM.1 * tp (Ech.ent k (Gs.getD m [])) * C (c m))
    (hE : tp EM.1 ≠ 0)
    (hM : ∀ i < n, ∀ k < n, DegLe (tp (mat EM.2 i k))
      ((tp EM.1).natDegree + e.getD k 0 - e.getD i 0))
    (ha : M.sem (a.getD (a.length - 1) O.zero) ≠ 0)
    (hb : b = [] ∨ M.sem (b.getD (b.length - 1) O.zero) ≠ 0)
    (hO : OSpec M n prdeR (dTop (M.sem w1) (tp EM.1) (fun i k ↦ tp (mat EM.2 i k)) e))
    (N : ℤ) (hc' : ∀ m < Gs.length, (c m)′ = 0) (he : e.length = n)
    (hN : ∀ i < n, DegLe (y i) (N + e.getD i 0)) :
    ∃ π : ℕ → K, (∀ p, (π p)′ = 0) ∧ (∀ m < Gs.length, π m = c m) ∧
      (∀ i < n, y i = polyOf M ((infPrde O n prdeR w0 w1 EM e a b Gs N).ys.getD i []) π) ∧
      ∀ ρ ∈ (infPrde O n prdeR w0 w1 EM e a b Gs N).rows, VerifiedRisch.ev M ρ π = 0 := by
  set jmin := (e.map (fun x ↦ -x)).foldr min N with hjmin
  obtain ⟨hj1, hj2⟩ := foldr_min_le (e.map (fun x ↦ -x)) N
  have hje : ∀ i < n, jmin ≤ -e.getD i 0 := fun i hi ↦ hj2 _ (List.mem_map.2
    ⟨e.getD i 0, by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _, rfl⟩)
  have hrep : ∀ i, (List.replicate n ([] : List (List α))).getD i [] = [] := fun i ↦ by
    by_cases hi : i < n
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
    · rw [List.getD_eq_default _ _ (by simpa using hi)]
  set st0 : ISt α := ⟨List.replicate n [], [], Gs.length⟩
  have hI0 : IInv n Gs st0 := ⟨by simp [st0], fun i ↦ by simp only [st0, hrep]; exact FL_nil _,
    by simp [st0], le_rfl⟩
  set π0 : ℕ → K := fun p ↦ if p < Gs.length then c p else 0
  have hS0 : ISem M n Gs e y c N st0 π0 := by
    refine ⟨fun p ↦ ?_, fun m hm ↦ ite_eq_left hm, fun i hi ↦ ?_, by simp [st0]⟩
    · simp only [π0]; split_ifs with h
      · exact hc' p h
      · exact map_zero _
    · simp only [st0, hrep, polyOf_nil, sub_zero]; exact hN i hi
  set steps := (N - jmin + 1).toNat
  obtain ⟨-, π, hπ, hc, hd, hr⟩ := iRun_complete M n prdeR w0 w1 EM e a b Gs y c hy hE hM ha hb
    hO steps N st0 π0 hI0 hS0
  set stF := iRun O n prdeR w0 w1 EM e a b Gs N steps st0
  have hinf : infPrde O n prdeR w0 w1 EM e a b Gs N =
      { stF with rows := stF.rows ++ (resid O n w0 w1 EM a b Gs stF.ys).flatten } := rfl
  have hst : (N : ℤ) - steps = jmin - 1 := by
    simp only [steps]; rw [Int.toNat_of_nonneg (by omega)]; ring
  have hz : ∀ i < n, y i - polyOf M (stF.ys.getD i []) π = 0 := fun i hi ↦
    (hd i hi).eq_zero (by rw [hst]; linarith [hje i hi])
  rw [hinf]
  refine ⟨π, hπ, hc, fun i hi ↦ sub_eq_zero.1 (hz i hi), fun ρ hρ ↦ ?_⟩
  rcases List.mem_append.1 hρ with h | h
  · exact hr ρ h
  obtain ⟨L, hL, hρL⟩ := List.mem_flatten.1 h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hL
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hρL
  have hkn : k < n := by simpa [resid] using hk
  have h1 := congrArg (fun p ↦ Polynomial.coeff p l)
    (polyOf_resid_true M n w0 w1 EM a b Gs stF.ys π hπ y c hc hy k hkn)
  simp only [coeff_polyOf] at h1
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl] at h1
  rw [h1]
  simp only [Lop, hz k hkn, mul_zero, map_zero, add_zero, zero_add]
  rw [Finset.sum_eq_zero fun i hi ↦ by rw [hz i (Finset.mem_range.1 hi), mul_zero]]
  simp

end VerifiedRisch.R2
