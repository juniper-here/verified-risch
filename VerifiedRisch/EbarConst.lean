import VerifiedRisch.CurveNoConst

/-!
# No new constants on the curve over `K̄`

The constants of `Ebar = K̄(x)[y]/(F)` are `K̄` (`ebar_hconst`): the minimal polynomial of a
constant over `K̄(x)` has constant coefficients (`minpoly_coeff_deriv`), which lie in `K̄`, so the
constant is algebraic over the algebraically closed `K̄`.
-/

open Polynomial CPoly Differential

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
  [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic]

/-- Constants of `K̄(x)` are `K̄`. -/
lemma ratFunc_const_bar (r : RatFunc (Kbar f)) (hr : r′ = 0) :
    ∃ c, algebraMap (Kbar f) (RatFunc (Kbar f)) c = r := by
  have h := (Differential.ratFunc_constants (F := Kbar f) (kbar_deriv f) r).1
  have e : (inferInstance : Differential (RatFunc (Kbar f))) = ratFuncOfDeriv (1 : (Kbar f)[X])
    := by rw [← vb_eq f]; rfl
  obtain ⟨c, hc⟩ := h (by rw [← e]; exact hr)
  exact ⟨c, hc⟩

/-- **The constants of `Ebar` are `K̄`.** -/
theorem ebar_hconst (z : Ebar f C0) (hd : z′ = 0) :
    z ∈ Set.range (algebraMap (Kbar f) (Ebar f C0)) := by
  have hint : IsIntegral (RatFunc (Kbar f)) z := by
    have := (AdjoinRoot.powerBasis (Fact.out : Irreducible (FbarX f C0)).ne_zero).finite
    exact IsIntegral.of_finite _ z
  have hc : ∀ n, ∃ c, algebraMap (Kbar f) (RatFunc (Kbar f)) c =
      (minpoly (RatFunc (Kbar f)) z).coeff n := fun n ↦
    ratFunc_const_bar f _ (minpoly_coeff_deriv hint hd n)
  choose c hc using hc
  set m := minpoly (RatFunc (Kbar f)) z
  set p := ∑ n ∈ Finset.range (m.natDegree + 1), Polynomial.monomial n (c n)
  have hp : m = p.map (algebraMap (Kbar f) (RatFunc (Kbar f))) := by
    ext n
    rw [coeff_map, finsetSum_coeff]
    simp only [coeff_monomial]
    by_cases hn : n ≤ m.natDegree
    · rw [Finset.sum_eq_single n (fun b _ hb ↦ ite_eq_right hb) (fun h ↦ absurd
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) h), ite_eq_left rfl, hc]
    · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right (by
        intro h; subst h; exact hn (Nat.le_of_lt_succ (Finset.mem_range.1 hb)))), map_zero,
        coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
  have hK : IsIntegral (Kbar f) z := by
    refine ⟨p, ?_, ?_⟩
    · have hmon : m.Monic := minpoly.monic hint
      rw [hp] at hmon
      exact monic_map_iff.1 hmon
    · have h : aeval z m = 0 := minpoly.aeval (RatFunc (Kbar f)) z
      rw [hp, aeval_map_algebraMap, aeval_def] at h
      exact h
  obtain ⟨k, hk⟩ := minpoly.mem_range_of_degree_eq_one (Kbar f) z
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hK))
  exact ⟨k, hk⟩

end CurveBar

end VerifiedRisch
