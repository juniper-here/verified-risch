import VerifiedRisch.LdrKey
import VerifiedRisch.LdrBasic

/-!
# Representations with a rational part

`RatRep C h P`: `h = G′ + Σ eⱼ·Uⱼ′/Uⱼ` with constants `eⱼ ∈ C` and `Uⱼ ≠ 0`, and `P = Σ π(eⱼ)·Uⱼ′/Uⱼ`
is its rational part (`π` the normalized trace to `ℚ`). Representations add and scale by rationals
(`ratRep_add`, `ratRep_qsmul`, `ratRep_sub`), every derivative has one with `P = 0`. A rational part
is `1/D` times one logarithmic derivative (`ratRep_exists_exp`). On a curve with constants `C`,
algebraically closed and algebraic over `ℚ`, a logarithmic derivative `h` (up to a nonzero integer)
equals the rational part of any of its representations (`ratRep_eq`, from `logDeriv_rat_part`).
-/

set_option linter.unusedSectionVars false

open Polynomial Differential Curves

namespace VerifiedRisch

section Rep

variable {C L : Type*} [Field C] [CharZero C] [Algebra.IsAlgebraic ℚ C]
  [Field L] [CharZero L] [Algebra C L] [Differential C] [Differential L] [DifferentialAlgebra C L]

variable (C) in
/-- `h = G′ + Σ eⱼ·Uⱼ′/Uⱼ` with `eⱼ ∈ C`, `Uⱼ ≠ 0`, and `P = Σ π(eⱼ)·Uⱼ′/Uⱼ` its rational part. -/
def RatRep (h P : L) : Prop :=
  ∃ (G : L) (l : List (C × L)), (∀ x ∈ l, x.2 ≠ 0) ∧
    h = G′ + (l.map fun x ↦ algebraMap C L x.1 * logDeriv x.2).sum ∧
    P = (l.map fun x ↦ ((piQ x.1 : ℚ) : L) * logDeriv x.2).sum

lemma ratRep_add {h₁ h₂ P₁ P₂ : L} (e₁ : RatRep C h₁ P₁) (e₂ : RatRep C h₂ P₂) :
    RatRep C (h₁ + h₂) (P₁ + P₂) := by
  obtain ⟨G₁, l₁, h1, rfl, rfl⟩ := e₁
  obtain ⟨G₂, l₂, h2, rfl, rfl⟩ := e₂
  refine ⟨G₁ + G₂, l₁ ++ l₂, fun x hx ↦ ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx
  · rw [map_add, List.map_append, List.sum_append]; ring
  · rw [List.map_append, List.sum_append]

lemma ratRep_qsmul (q : ℚ) {h P : L} (e : RatRep C h P) : RatRep C ((q : L) * h) ((q : L) * P) := by
  obtain ⟨G, l, hl, rfl, rfl⟩ := e
  refine ⟨(q : L) * G, l.map fun x ↦ ((q : C) * x.1, x.2), fun x hx ↦ ?_, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hl y hy
  · rw [Derivation.leibniz, deriv_ratCast, smul_zero, add_zero, smul_eq_mul, mul_add, List.map_map,
      ← List.sum_map_mul_left]
    simp only [Function.comp_def, map_mul, map_ratCast, mul_assoc]
  · rw [List.map_map, ← List.sum_map_mul_left]
    simp only [Function.comp_def]
    congr 1
    refine List.map_congr_left fun x _ ↦ ?_
    rw [show (q : C) * x.1 = q • x.1 by rw [Rat.smul_def], map_smul, smul_eq_mul]
    push_cast; ring

lemma ratRep_deriv (G : L) : RatRep C G′ 0 := ⟨G, [], by simp, by simp, by simp⟩

lemma ratRep_zero : RatRep C (0 : L) 0 := by simpa using ratRep_deriv (C := C) (0 : L)

lemma ratRep_sub {h₁ h₂ P₁ P₂ : L} (e₁ : RatRep C h₁ P₁) (e₂ : RatRep C h₂ P₂) :
    RatRep C (h₁ - h₂) (P₁ - P₂) := by
  have := ratRep_add e₁ (ratRep_qsmul (-1) e₂)
  simpa [sub_eq_add_neg] using this

lemma ratRep_single (e : C) (U : L) (hU : U ≠ 0) :
    RatRep C (algebraMap C L e * logDeriv U) (((piQ e : ℚ) : L) * logDeriv U) :=
  ⟨0, [(e, U)], by simpa using hU, by simp, by simp⟩

lemma ratRep_multiset_sum {ι : Type*} (s : Multiset ι) (F Pf : ι → L)
    (h : ∀ i ∈ s, RatRep C (F i) (Pf i)) : RatRep C (s.map F).sum (s.map Pf).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using ratRep_zero (C := C) (L := L)
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ratRep_add (h a (Multiset.mem_cons_self a s))
      (ih fun i hi ↦ h i (Multiset.mem_cons_of_mem hi))

lemma ratRep_finset_sum {ι : Type*} (s : Finset ι) (F Pf : ι → L)
    (h : ∀ i ∈ s, RatRep C (F i) (Pf i)) : RatRep C (∑ i ∈ s, F i) (∑ i ∈ s, Pf i) :=
  ratRep_multiset_sum s.val F Pf h

lemma ratRep_congr {h h' P P' : L} (e : RatRep C h P) (hh : h = h') (hP : P = P') :
    RatRep C h' P' := hh ▸ hP ▸ e

/-- A rational combination of logarithmic derivatives is `1/D` times one. -/
lemma exists_logDeriv_of_rat (l : List (ℚ × L)) (hl : ∀ x ∈ l, x.2 ≠ 0) :
    ∃ (D : ℕ) (W : L), D ≠ 0 ∧ W ≠ 0 ∧
      (D : L) * (l.map fun x ↦ (x.1 : L) * logDeriv x.2).sum = logDeriv W := by
  have h1 : ∃ (q : ℚ) (V : L), V ≠ 0 ∧ (l.map fun x ↦ (x.1 : L) * logDeriv x.2).sum =
      (q : L) * logDeriv V := by
    induction l with
    | nil => exact ⟨0, 1, one_ne_zero, by simp⟩
    | cons x l ih =>
      obtain ⟨q, V, hV, he⟩ := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
      obtain ⟨q', V', hV', he'⟩ := qlog_add x.1 q x.2 V (hl x List.mem_cons_self) hV
      exact ⟨q', V', hV', by rw [List.map_cons, List.sum_cons, he, he']⟩
  obtain ⟨q, V, hV, he⟩ := h1
  refine ⟨q.den, V ^ q.num, q.den_nz, zpow_ne_zero _ hV, ?_⟩
  rw [he, logDeriv_zpowZ, ← mul_assoc]
  congr 1
  have : (q.den : ℚ) * q = q.num := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  exact_mod_cast this

/-- **The rational part of a representation is `1/D` times a logarithmic derivative.** -/
lemma ratRep_exists_exp {h P : L} (e : RatRep C h P) :
    ∃ (D : ℕ) (W : L), D ≠ 0 ∧ W ≠ 0 ∧ (D : L) * P = logDeriv W := by
  obtain ⟨G, l, hl, -, rfl⟩ := e
  have := exists_logDeriv_of_rat (l.map fun x ↦ (piQ x.1, x.2)) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hl y hy)
  simpa [List.map_map, Function.comp_def] using this

variable [IsAlgClosed C] (S : CurveData C L)

/-- **A log derivative with a representation is its rational part** (on a curve generated by
`x, y`, with constants `C`). -/
theorem ratRep_eq (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1)
    (hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L))
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (IntermediateField.adjoin C {S.x}) {S.y})
    {h P : L} (e : RatRep C h P) (m : ℕ) (hm : m ≠ 0) (V : L) (hV0 : V ≠ 0)
    (h2 : (m : L) * h = logDeriv V) : h = P := by
  obtain ⟨G, l, hl, h1, rfl⟩ := e
  have := logDeriv_rat_part S hC hx hconst (Finset.univ : Finset (Fin l.length))
    (fun i ↦ l[i.1].1) (fun i ↦ l[i.1].2) (fun i ↦ hgen _) (fun i ↦ hl _ (List.getElem_mem _))
    h G (hgen h) (hgen G) (by
      rw [h1, ← Fin.sum_univ_fun_getElem l (fun x ↦ algebraMap C L x.1 * logDeriv x.2)]; rfl)
    m hm V (hgen V) hV0 h2
  rw [this, ← Fin.sum_univ_fun_getElem l (fun x ↦ ((piQ x.1 : ℚ) : L) * logDeriv x.2)]; rfl

end Rep

end VerifiedRisch
