import VerifiedRisch.FinExt
import VerifiedRisch.KtRoots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Factors over `K(t)` from factors over `K`

Monic divisors of a monic `P ∈ K[t][Y]` over `K(t)` have coefficients in `K[t]` (Gauss) and degree in `t` at most
that of `P`. So they are determined by their values at `t = 0, …, B`, which are monic divisors of `P(a, Y)` over `K`.
This file proves the part about the degree in `t`; the procedure follows.
-/

open Polynomial Polynomial.Bivariate

namespace VerifiedRisch.FKt

section Math

variable {K : Type*} [Field K]

/-- The degree of a bivariate polynomial in `t`, the outer variable of `K[t][Y]` being `Y`. -/
noncomputable def tdeg (F : K[X][X]) : ℕ := (swap F).natDegree

lemma coeff_swap_coeff (F : K[X][X]) (i j : ℕ) : ((swap F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial m r =>
      rw [swap_monomial_monomial, coeff_monomial, coeff_monomial]
      by_cases h1 : n = j <;> by_cases h2 : m = i <;> simp [h1, h2, coeff_monomial]

lemma natDegree_coeff_le_tdeg (F : K[X][X]) (j : ℕ) : (F.coeff j).natDegree ≤ tdeg F := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
  rw [← coeff_swap_coeff]
  simp [coeff_eq_zero_of_natDegree_lt (show (swap F).natDegree < i from hi)]

lemma tdeg_le_of_coeff {F : K[X][X]} {B : ℕ} (h : ∀ j, (F.coeff j).natDegree ≤ B) : tdeg F ≤ B := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
  ext j
  rw [coeff_swap_coeff, coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h j) hi)

lemma tdeg_mul {F G : K[X][X]} (hF : F ≠ 0) (hG : G ≠ 0) : tdeg (F * G) = tdeg F + tdeg G := by
  unfold tdeg
  rw [map_mul, natDegree_mul]
  · exact (swap.injective.ne_iff' (map_zero _)).2 hF
  · exact (swap.injective.ne_iff' (map_zero _)).2 hG

/-- **A monic divisor of a monic polynomial over `K[t]`** has coefficients in `K[t]`, and its degree in `t` is at most that of the
polynomial. -/
theorem exists_integral_divisor (P : K[X][X]) (hP : P.Monic) (G : (RatFunc K)[X]) (hG : G.Monic)
    (hd : G ∣ P.map (algebraMap K[X] (RatFunc K))) :
    ∃ G0 H0 : K[X][X], G0.Monic ∧ G0.map (algebraMap K[X] (RatFunc K)) = G ∧ P = G0 * H0 ∧
      tdeg G0 ≤ tdeg P := by
  obtain ⟨H, hH⟩ := hd
  have hPm : (P.map (algebraMap K[X] (RatFunc K))).Monic := hP.map _
  have hHm : H.Monic := by
    have := hPm
    rw [hH] at this
    exact (Monic.of_mul_monic_left hG this)
  obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc K) hP (g := G) ⟨H, hH⟩
  obtain ⟨h', hh'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc K) hP (g := H) ⟨G, by rw [hH, mul_comm]⟩
  rw [hG.leadingCoeff, C_1, mul_one] at hg'
  rw [hHm.leadingCoeff, C_1, mul_one] at hh'
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) := IsFractionRing.injective _ _
  have hprod : P = g' * h' := by
    refine Polynomial.map_injective _ hinj ?_
    rw [Polynomial.map_mul, hg', hh', hH]
  have hgm : g'.Monic := by
    refine Monic.def.2 ?_
    have := hG.leadingCoeff
    rw [← hg', leadingCoeff_map_of_injective hinj] at this
    exact hinj (by simpa using this)
  have hhm : h'.Monic := by
    refine Monic.def.2 ?_
    have := hHm.leadingCoeff
    rw [← hh', leadingCoeff_map_of_injective hinj] at this
    exact hinj (by simpa using this)
  refine ⟨g', h', hgm, hg', hprod, ?_⟩
  rw [hprod, tdeg_mul hgm.ne_zero hhm.ne_zero]
  exact Nat.le_add_right _ _

variable [CharZero K]

/-- **A polynomial of degree at most `B` in `t` is determined by its values at `0, …, B`.** -/
theorem eq_of_eval_eq {F G : K[X][X]} {B : ℕ} (hF : tdeg F ≤ B) (hG : tdeg G ≤ B)
    (h : ∀ a ≤ B, F.map (evalRingHom (a : K)) = G.map (evalRingHom (a : K))) : F = G := by
  classical
  ext j i
  have hz : (F.coeff j - G.coeff j) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((Finset.range (B + 1)).image fun a : ℕ ↦ (a : K)) ?_ ?_
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := congrArg (fun q : K[X] ↦ q.coeff j) (h a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)))
      simp only [coeff_map, coe_evalRingHom] at this
      rw [eval_sub, this, sub_self]
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans
        (max_le ((natDegree_coeff_le_tdeg F j).trans hF) ((natDegree_coeff_le_tdeg G j).trans hG)))
  have := congrArg (fun q : K[X] ↦ q.coeff i) hz
  simpa [sub_eq_zero] using this

omit [CharZero K] in
/-- The value at `a` of a monic divisor is a monic divisor of the value. -/
lemma map_eval_dvd {P G H : K[X][X]} (hG : G.Monic) (hP : P = G * H) (a : K) :
    (G.map (evalRingHom a)).Monic ∧ G.map (evalRingHom a) ∣ P.map (evalRingHom a) :=
  ⟨hG.map _, ⟨H.map (evalRingHom a), by rw [hP, Polynomial.map_mul]⟩⟩

end Math

end VerifiedRisch.FKt
