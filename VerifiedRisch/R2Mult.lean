import VerifiedRisch.R2Rad

/-!
# Round 2: the multiplier conditions from the code (milestone 2, step 4c)

With `I` the radical of `pŌ` and `G` the rows that span it, `mem_U_iff`: `c` lies in the span of
`kerMod (multRows …)` exactly when `z = elt c` maps every element of `I` into `pI`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}

lemma ent_append (j : ℕ) (a b : Row α) :
    ent j (a ++ b) = if j < a.length then ent j a else ent (j - a.length) b := by
  simp only [ent]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]

lemma ent_flatMap {β : Type*} (w : ℕ) (f : β → Row α) (hf : ∀ g, (f g).length = w)
    (Gs : List β) {t s : ℕ} (ht : t < Gs.length) (hs : s < w) :
    ent (w * t + s) (Gs.flatMap f) = ent s (f Gs[t]) := by
  induction Gs generalizing t with
  | nil => simp at ht
  | cons g Gs ih =>
    rw [List.flatMap_cons, ent_append, hf]
    cases t with
    | zero => simp [hs]
    | succ t =>
      have hn : ¬ (w * (t + 1) + s < w) := by nlinarith
      simp only [hn, ite_false]
      rw [show w * (t + 1) + s - w = w * t + s by rw [Nat.mul_succ]; omega]
      exact ih (by simpa using ht)

variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

lemma elt_sum {ι : Type*} (s : Finset ι) (c : ι → K[X]) (f : ι → ℕ → K[X]) :
    elt S G Ob hO (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • elt S G Ob hO (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [elt]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, elt_add, elt_smul, ih]

/-- The table row `tab(i, l)` is `w_i w_l`. -/
lemma elt_tab (i l : Fin (k + 1)) : elt S G Ob hO (rsem M (tab (table O (k + 1) fs o) i l)) =
    obasis S G Ob hO i * obasis S G Ob hO l := by
  rw [obasis_mul S G Ob hO i l]; rfl

/-- `mulW` gives the coordinates of `w_i · elt g`. -/
lemma elt_mulW (i : Fin (k + 1)) (g : Row α) :
    elt S G Ob hO (rsem M (mulW O (k + 1) (table O (k + 1) fs o) i g)) =
      obasis S G Ob hO i * elt S G Ob hO (rsem M g) := by
  rw [mulW, rsem_eq_sum_getD, List.length_map, List.length_range, elt_sum,
    ← Fin.sum_univ_eq_sum_range (fun l ↦ rsem M g l • elt S G Ob hO (rsem M
      ((List.map (tab (table O (k + 1) fs o) ↑i) (List.range (k + 1))).getD l [])))]
  rw [elt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_smul_comm, ← elt_tab S G Ob hO i l]
  congr 3
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range l.2]
  rfl

/-- `p I` as a set of `Ō`. -/
def pRad (p : K[X]) : Set Ob := {x | ∃ u ∈ rad Ob p, x = p • u}

variable (p : K[X]) [IsReduced (K[X] ⧸ Ideal.span {p})] [Algebra ℚ (K[X] ⧸ Ideal.span {p})]

/-- `x ∈ pI` in coordinates: `p` divides the coordinates and `p²` the traces against `w_j`. -/
lemma mem_pRad_iff (hp : p ≠ 0) (y : ℕ → K[X]) (hy : y ∈ supp (k + 1)) :
    elt S G Ob hO y ∈ pRad Ob p ↔ (∀ s < k + 1, p ∣ y s) ∧
      ∀ j < k + 1, p * p ∣ ∑ i ∈ Finset.range (k + 1),
        y i * trP (M := M) (fs := fs) (k := k) o i j := by
  constructor
  · rintro ⟨u, hu, hxu⟩
    have hc : y = p • crd S G Ob hO u := by
      rw [← crd_elt S G Ob hO hy, hxu]
      funext i; simp [crd, map_smul]
    refine ⟨fun s _ ↦ ⟨crd S G Ob hO u s, by rw [hc]; rfl⟩, fun j hj ↦ ?_⟩
    rw [← elt_crd S G Ob hO u, mem_rad_iff_coords] at hu
    obtain ⟨e, he⟩ := hu j hj
    refine ⟨e, ?_⟩
    rw [hc]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he]
  · rintro ⟨h1, h2⟩
    choose! e he using h1
    set y' : ℕ → K[X] := fun i ↦ if i < k + 1 then e i else 0
    have hy' : y = p • y' := by
      funext i
      rcases lt_or_ge i (k + 1) with hi | hi
      · simp only [y', hi, ite_true, Pi.smul_apply, smul_eq_mul, he i hi]
      · simp only [y', show ¬ i < k + 1 by omega, ite_false, Pi.smul_apply, smul_zero, hy i hi]
    refine ⟨elt S G Ob hO y', ?_, by rw [hy', elt_smul]⟩
    rw [mem_rad_iff_coords]
    intro j hj
    obtain ⟨f, hf⟩ := h2 j hj
    refine ⟨f, mul_left_cancel₀ hp ?_⟩
    rw [hy'] at hf
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hf
    linear_combination hf

end VerifiedRisch.R2
