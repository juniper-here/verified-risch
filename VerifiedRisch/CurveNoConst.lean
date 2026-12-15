import VerifiedRisch.CurveLR

/-!
# The curve field has no new constants

A constant `a` of a differential field extension is a root of `minpoly K a`, and differentiating
`minpoly(a) = 0` shows the coefficientwise derivative of `minpoly` (of smaller degree, as
`minpoly` is monic) also vanishes at `a`, so it is zero: the coefficients of `minpoly` are
constants (`minpoly_coeff_deriv`). On the curve the constants of `K(x)` are `K`, so a constant of
`L` is integral over `K`, and `intClosed` puts it in `K` (`curve_hconst`).
-/

open Polynomial CPoly Differential

namespace VerifiedRisch

/-- **The minimal polynomial of a constant has constant coefficients.** -/
lemma minpoly_coeff_deriv {K L : Type*} [Field K] [Field L] [Differential K] [Differential L]
    [Algebra K L] [DifferentialAlgebra K L] {a : L} (ha : IsIntegral K a) (hd : a′ = 0) (n : ℕ) :
    ((minpoly K a).coeff n)′ = 0 := by
  set m := minpoly K a with hm
  have hmon : m.Monic := minpoly.monic ha
  have h0 := deriv_aeval_eq a m
  rw [minpoly.aeval, hd, mul_zero, add_zero] at h0
  have hz : Differential.mapCoeffs m = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero K a hne (h0.symm.trans (map_zero _))
    have hlt : (Differential.mapCoeffs m).degree < m.degree := by
      rw [degree_eq_natDegree hmon.ne_zero, degree_lt_iff_coeff_zero]
      intro k hk
      rw [Differential.coeff_mapCoeffs]
      rcases hk.lt_or_eq with h | h
      · rw [coeff_eq_zero_of_natDegree_lt h, map_zero]
      · rw [← h, ← leadingCoeff, hmon.leadingCoeff, Derivation.map_one_eq_zero]
    exact absurd hle (not_le.2 hlt)
  have := congrArg (fun p ↦ p.coeff n) hz
  simpa [Differential.coeff_mapCoeffs] using this

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
  [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (Irreducible (FbarX f C0))]

/-- **No new constants on the curve**: a constant of `L` lies in `K(x)` (indeed in `K`). -/
theorem curve_hconst (a : LC f C0) (hd : a′ = 0) :
    a ∈ Set.range (algebraMap (RatFunc (NFK.NF f)) (LC f C0)) := by
  have hint : IsIntegral (RatFunc (NFK.NF f)) a := by
    have := (AdjoinRoot.powerBasis (Fact.out : Irreducible (FX f C0)).ne_zero).finite
    exact IsIntegral.of_finite _ a
  have hc : ∀ n, ∃ c, algebraMap (NFK.NF f) (RatFunc (NFK.NF f)) c =
      (minpoly (RatFunc (NFK.NF f)) a).coeff n := fun n ↦
    ratFunc_const_nf _ (minpoly_coeff_deriv hint hd n)
  choose c hc using hc
  have hp : minpoly (RatFunc (NFK.NF f)) a =
      (∑ n ∈ Finset.range ((minpoly (RatFunc (NFK.NF f)) a).natDegree + 1),
        Polynomial.monomial n (c n)).map (algebraMap (NFK.NF f) (RatFunc (NFK.NF f))) := by
    ext n
    rw [coeff_map, finsetSum_coeff]
    simp only [coeff_monomial]
    by_cases hn : n ≤ (minpoly (RatFunc (NFK.NF f)) a).natDegree
    · rw [Finset.sum_eq_single n (fun b _ hb ↦ ite_eq_right hb) (fun h ↦ absurd
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) h), ite_eq_left rfl, hc]
    · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right (by
        intro h; subst h; exact hn (Nat.le_of_lt_succ (Finset.mem_range.1 hb)))), map_zero,
        coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
  have hK : IsIntegral (NFK.NF f) a := by
    refine ⟨∑ n ∈ Finset.range ((minpoly (RatFunc (NFK.NF f)) a).natDegree + 1),
      Polynomial.monomial n (c n), ?_, ?_⟩
    · have hmon := minpoly.monic hint
      rw [hp] at hmon
      exact monic_map_iff.1 hmon
    · have h := minpoly.aeval (RatFunc (NFK.NF f)) a
      rw [hp, aeval_map_algebraMap, aeval_def] at h
      exact h
  obtain ⟨k, hk⟩ := intClosed f C0 a hK
  exact ⟨algebraMap _ _ k, by rw [← hk, ← IsScalarTower.algebraMap_apply]⟩

end CurveBar

end VerifiedRisch
