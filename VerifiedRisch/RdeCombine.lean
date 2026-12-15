import VerifiedRisch.RdePoles
import VerifiedRisch.Spec

/-!
# A constant combination of fractions `Wⱼ(x, y)/Qⱼ(x)` on a curve

`Σ cⱼ wⱼ`, with `wⱼ Qⱼ(x) = Wⱼ(x, y)` and constants `cⱼ`, is `W(x, y)/∏ Qⱼ(x)` for some `W`
whose coefficients keep the degree bound of the `Wⱼ` raised by `Σ deg Qⱼ` (`combo_frac_curve`).
-/

open Polynomial IntermediateField Curves

namespace VerifiedRisch

variable {C L : Type*} [Field C] [Field L] [Algebra C L] (S : CurveData C L)

lemma evXY_C (q : C[X]) : S.evXY (Polynomial.C q) = aeval S.x q := by
  simp [CurveData.evXY]

/-- **A combination of fractions over the product of the denominators.** -/
theorem combo_frac_curve (kF D : ℕ) :
    ∀ (l : List (L × C[X][X] × C[X])) (cs : List C),
      (∀ t ∈ l, t.1 * aeval S.x t.2.2 = S.evXY t.2.1) →
      (∀ t ∈ l, ∀ i, t.2.1.coeff i ≠ 0 → (t.2.1.coeff i).natDegree + kF * i ≤ D) →
      ∃ W : C[X][X], combo (cs.map (algebraMap C L)) (l.map (·.1)) *
          aeval S.x (l.map (·.2.2)).prod = S.evXY W ∧
        ∀ i, W.coeff i ≠ 0 →
          (W.coeff i).natDegree + kF * i ≤ D + (l.map fun t ↦ t.2.2.natDegree).sum
  | [], cs, _, _ => ⟨0, by cases cs <;> simp [combo, CurveData.evXY], fun i h ↦ by simp at h⟩
  | t :: l, [], _, _ => ⟨0, by simp [combo, CurveData.evXY], fun i h ↦ by simp at h⟩
  | t :: l, c :: cs, h1, h2 => by
    obtain ⟨Wr, hWr, hbd⟩ := combo_frac_curve kF D l cs (fun u hu ↦ h1 u (List.mem_cons_of_mem _ hu))
      (fun u hu ↦ h2 u (List.mem_cons_of_mem _ hu))
    set P := (l.map (·.2.2)).prod
    refine ⟨Polynomial.C (Polynomial.C c) * t.2.1 * Polynomial.C P + Polynomial.C t.2.2 * Wr, ?_, ?_⟩
    · simp only [List.map_cons, combo_cons, List.prod_cons, map_mul, S.evXY_add, S.evXY_mul,
        evXY_C, aeval_C]
      rw [← hWr, ← h1 t List.mem_cons_self]
      ring
    · intro i hi
      have hP : P.natDegree ≤ (l.map fun t ↦ t.2.2.natDegree).sum := by
        refine (natDegree_list_prod_le _).trans ?_
        simp [Function.comp_def]
      simp only [List.map_cons, List.sum_cons]
      rw [coeff_add, coeff_mul_C, coeff_C_mul, coeff_C_mul] at hi ⊢
      have hA : t.2.1.coeff i ≠ 0 → (Polynomial.C c * t.2.1.coeff i * P).natDegree + kF * i ≤
          D + (t.2.2.natDegree + (l.map fun t ↦ t.2.2.natDegree).sum) := fun h ↦ by
        have h3 := h2 t List.mem_cons_self i h
        have h4 := natDegree_mul_le (p := Polynomial.C c * t.2.1.coeff i) (q := P)
        have h5 := natDegree_C_mul_le c (t.2.1.coeff i)
        omega
      have hB : Wr.coeff i ≠ 0 → (t.2.2 * Wr.coeff i).natDegree + kF * i ≤
          D + (t.2.2.natDegree + (l.map fun t ↦ t.2.2.natDegree).sum) := fun h ↦ by
        have h3 := hbd i h
        have h4 := natDegree_mul_le (p := t.2.2) (q := Wr.coeff i)
        omega
      by_cases ha : t.2.1.coeff i = 0
      · have hb : Wr.coeff i ≠ 0 := fun hb ↦ hi (by rw [ha, hb]; simp)
        rw [ha, mul_zero, zero_mul, zero_add]
        exact hB hb
      by_cases hb : Wr.coeff i = 0
      · rw [hb, mul_zero, add_zero]
        exact hA ha
      have h6 := natDegree_add_le (Polynomial.C c * t.2.1.coeff i * P) (t.2.2 * Wr.coeff i)
      have h7 := hA ha
      have h8 := hB hb
      rcases le_total (Polynomial.C c * t.2.1.coeff i * P).natDegree
        (t.2.2 * Wr.coeff i).natDegree with h9 | h9
      · rw [max_eq_right h9] at h6; omega
      · rw [max_eq_left h9] at h6; omega

end VerifiedRisch
