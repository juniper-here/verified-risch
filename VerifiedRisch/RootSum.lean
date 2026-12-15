import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div

/-!
# A sum over the roots of a polynomial, without a trace

For a monic `R` of degree `d` that splits as `∏ᵢ (z − γᵢ)` and any polynomial `h`,
`Σᵢ h(γᵢ)` (roots with multiplicity) is the coefficient of `z^(d−1)` in `h·R′ mod R`:
`R′ = Σᵢ ∏_{j≠i} (z − γⱼ)`, and `h(z)·∏_{j≠i}(z − γⱼ) ≡ h(γᵢ)·∏_{j≠i}(z − γⱼ)` modulo `R`.
No irreducibility or separability is needed (`sum_roots_eval`). Computed over a field `L` and read
in an extension `E` where `R` splits (`sum_roots_eval_map`), this gives the sum of `h` over the
roots in `E` as an element of `L`.
-/

open Polynomial

namespace VerifiedRisch

variable {E : Type*} [Field E]

/-- The remainder of `h·R′` modulo a split monic `R`, as a sum over its roots. -/
lemma modByMonic_derivative_eq [DecidableEq E] (R h : E[X]) (hR : R.Monic)
    (hc : Multiset.card R.roots = R.natDegree) :
    (h * derivative R) %ₘ R = (R.roots.map fun a ↦
      C (h.eval a) * (R.roots.erase a |>.map fun b ↦ X - C b).prod).sum := by
  set s := R.roots
  have hRs : R = (s.map fun b ↦ X - C b).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hR hc).symm
  have hQ : ∀ a ∈ s, (X - C a) * ((s.erase a).map fun b ↦ X - C b).prod = R := fun a ha ↦ by
    rw [hRs]
    conv_rhs => rw [← Multiset.cons_erase ha]
    rw [Multiset.map_cons, Multiset.prod_cons]
  have hd : derivative R = (s.map fun a ↦ ((s.erase a).map fun b ↦ X - C b).prod).sum := by
    conv_lhs => rw [hRs]
    rw [derivative_prod]
    simp
  have hdeg : ∀ a ∈ s, (((s.erase a).map fun b ↦ X - C b).prod).natDegree = R.natDegree - 1 :=
    fun a ha ↦ by
      rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_erase_of_mem ha, hc]
      rfl
  set S := (s.map fun a ↦ C (h.eval a) * ((s.erase a).map fun b ↦ X - C b).prod).sum with hS
  have hdvd : R ∣ h * derivative R - S := by
    rw [hd, ← Multiset.sum_map_mul_left, hS, ← Multiset.sum_map_sub]
    refine Multiset.dvd_sum fun q hq ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq
    rw [← sub_mul, ← hQ a ha]
    exact mul_dvd_mul_right (by simpa using X_sub_C_dvd_sub_C_eval (a := a) (p := h)) _
  rw [modByMonic_eq_of_dvd_sub hR hdvd]
  refine (modByMonic_eq_self_iff hR).2 ?_
  rcases Nat.eq_zero_or_pos R.natDegree with h0 | hpos
  · have : s = 0 := Multiset.card_eq_zero.mp (by rw [hc, h0])
    simp [S, this, degree_eq_natDegree hR.ne_zero, h0]
  refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := R.natDegree - 1) ?_) ?_
  · refine Multiset.sum_induction (fun p : E[X] ↦ p.natDegree ≤ R.natDegree - 1) _
      (fun p q hp hq ↦ natDegree_add_le_of_degree_le hp hq) (by simp) fun q hq ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq
    exact (natDegree_C_mul_le _ _).trans (hdeg a ha).le
  · rw [degree_eq_natDegree hR.ne_zero]
    exact_mod_cast Nat.sub_lt hpos one_pos

/-- **The sum of `h` over the roots of a split monic `R`**: the coefficient of `z^(d−1)` in
`h·R′ mod R`. -/
theorem sum_roots_eval (R h : E[X]) (hR : R.Monic) (hc : Multiset.card R.roots = R.natDegree) :
    (R.roots.map h.eval).sum = ((h * derivative R) %ₘ R).coeff (R.natDegree - 1) := by
  classical
  rw [modByMonic_derivative_eq R h hR hc, ← lcoeff_apply, map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a ha ↦ ?_
  simp only [Function.comp_apply, lcoeff_apply, coeff_C_mul]
  have hm : (((R.roots.erase a).map fun b ↦ X - C b).prod).Monic :=
    monic_multiset_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b
  have : ((R.roots.erase a).map fun b ↦ X - C b).prod.natDegree = R.natDegree - 1 := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_erase_of_mem ha, hc]; rfl
  rw [← this, hm.coeff_natDegree, mul_one]

/-- **Computed below, read above**: for `φ : L → E` and a monic `R` over `L` that splits in `E`,
the sum over its roots in `E` of `h` is the image of an element of `L`. -/
theorem sum_roots_eval_map {L : Type*} [Field L] (φ : L →+* E) (R h : L[X]) (hR : R.Monic)
    (hc : Multiset.card (R.map φ).roots = R.natDegree) :
    ((R.map φ).roots.map (h.map φ).eval).sum =
      φ (((h * derivative R) %ₘ R).coeff (R.natDegree - 1)) := by
  have hRm : (R.map φ).Monic := hR.map φ
  have hn : (R.map φ).natDegree = R.natDegree := hR.natDegree_map φ
  rw [sum_roots_eval _ _ hRm (by rw [hc, hn]), derivative_map, ← Polynomial.map_mul,
    ← map_modByMonic φ hR, coeff_map, hn]

end VerifiedRisch
