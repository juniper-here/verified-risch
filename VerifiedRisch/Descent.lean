import RischTragerBronstein.Elementary.Closed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Adjoining constants creates no new solutions of a Risch equation

`rde_descent`: let `F₀ ⊆ E` be differential fields and `y` lie in `F₀(C)`, `C` the constants of
`E`. If `y′ + f y = g` with `f, g ∈ F₀`, the same equation has a solution in `F₀`.

This is the "descent" half of RTB's lift property (`ExpLift`): the Risch equations that an
elementary integral forces over `F₁ = F₀(C)` are then solvable over `F₀` itself. RTB proves it
only for its own towers, through the completeness of its solvers in every realization; here it
holds for any `F₀`, so the black-box solver of a `RischField` is enough.

The proof adjoins one constant `x` at a time (`rde_descent_simple`), with `(P(x))′ = P^D(x)`
(`P^D` the coefficientwise derivative):
* `x` algebraic: `y = R(x)` with `deg R < deg (minpoly x)`, so the identity
  `R^D + f R − g = 0` holds in `K[X]`, and its constant coefficient gives a solution;
* `x` transcendental: `y = P(x)/Q(x)` with `P, Q` coprime and `Q` monic. Clearing denominators,
  `Q ∣ Q^D`, so `Q^D = 0`; then `P^D + f P = g Q`, and the coefficient of `P` at `deg Q` is a
  solution.
-/

open Polynomial Differential IntermediateField

namespace VerifiedRisch

variable {E : Type*} [Field E] [Differential E]

section Simple

variable {K : Type*} [Field K] [Differential K] [Algebra K E] [DifferentialAlgebra K E]

/-- At a constant, the derivative of `P(x)` is `P^D(x)`. -/
lemma deriv_aeval_const {x : E} (hx : x′ = 0) (P : K[X]) :
    (aeval x P)′ = aeval x (mapCoeffs P) := by
  rw [deriv_aeval_eq, hx, mul_zero, add_zero]

lemma natDegree_mapCoeffs_le (P : K[X]) : (mapCoeffs P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ by
    rw [coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hn, map_zero]

/-- Algebraic case of `rde_descent_simple`. -/
lemma rde_descent_algebraic {x : E} (hx : x′ = 0) (halg : IsAlgebraic K x) (f g : K) (P : K[X])
    (h : (aeval x P)′ + algebraMap K E f * aeval x P = algebraMap K E g) :
    ∃ y : K, y′ + f * y = g := by
  have hint := halg.isIntegral
  set m := minpoly K x
  have hm : m.Monic := minpoly.monic hint
  have hdm : 0 < m.natDegree := minpoly.natDegree_pos hint
  set R := P %ₘ m
  have hR : aeval x R = aeval x P := by
    conv_rhs => rw [← modByMonic_add_div P m]
    rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero]
  have hRd : R.natDegree < m.natDegree := natDegree_modByMonic_lt _ hm (minpoly.ne_one K x)
  set F := mapCoeffs R + C f * R - C g
  have hF : aeval x F = 0 := by
    simp only [F, map_sub, map_add, map_mul, aeval_C, ← deriv_aeval_const hx, hR]
    rw [h, sub_self]
  have hFd : F.natDegree < m.natDegree := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (lt_of_le_of_lt
      (natDegree_add_le _ _) (max_lt (lt_of_le_of_lt (natDegree_mapCoeffs_le R) hRd)
        (lt_of_le_of_lt (natDegree_C_mul_le _ _) hRd))) (by rw [natDegree_C]; exact hdm))
  have hF0 : F = 0 := by
    by_contra hne
    have := minpoly.degree_le_of_ne_zero K x hne hF
    rw [degree_eq_natDegree (minpoly.ne_zero hint), degree_eq_natDegree hne] at this
    exact absurd (WithBot.coe_le_coe.1 this) (not_le.2 hFd)
  refine ⟨R.coeff 0, ?_⟩
  have := congrArg (coeff · 0) hF0
  simpa [F, coeff_mapCoeffs, coeff_C_mul, sub_eq_zero] using this

/-- Transcendental case of `rde_descent_simple`. -/
lemma rde_descent_transcendental {x : E} (hx : x′ = 0) (htr : Transcendental K x) (f g : K)
    (P Q : K[X]) (hQ : Q.Monic) (hcop : IsCoprime P Q)
    (h : (aeval x P / aeval x Q)′ + algebraMap K E f * (aeval x P / aeval x Q) =
      algebraMap K E g) :
    ∃ y : K, y′ + f * y = g := by
  have hinj : ∀ p : K[X], aeval x p = 0 → p = 0 := fun p hp ↦ by
    by_contra hne; exact htr ⟨p, hne, hp⟩
  have hQx : aeval x Q ≠ 0 := fun h0 ↦ hQ.ne_zero (hinj _ h0)
  -- clear denominators
  have hid : mapCoeffs P * Q - P * mapCoeffs Q + C f * P * Q - C g * Q ^ 2 = 0 := by
    apply hinj
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      deriv_aeval_const hx, deriv_aeval_const hx] at h
    simp only [map_sub, map_add, map_mul, map_pow, aeval_C]
    field_simp at h
    linear_combination h
  -- `Q ∣ Q^D`, so `Q^D = 0`
  have hdvd : Q ∣ P * mapCoeffs Q := by
    refine ⟨mapCoeffs P - C g * Q + C f * P, ?_⟩
    linear_combination -hid
  have hQD : mapCoeffs Q = 0 := by
    have hlc : (mapCoeffs Q).coeff Q.natDegree = 0 := by
      rw [coeff_mapCoeffs, hQ.coeff_natDegree, Derivation.map_one_eq_zero]
    rcases Nat.eq_zero_or_pos Q.natDegree with h0 | hpos
    · ext n
      rw [coeff_zero]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [← h0, hlc]
      · rw [coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    refine eq_zero_of_dvd_of_natDegree_lt (hcop.symm.dvd_of_dvd_mul_left hdvd) ?_
    refine lt_of_le_of_ne (natDegree_mapCoeffs_le Q) fun heq ↦ ?_
    by_cases hz : mapCoeffs Q = 0
    · rw [hz, natDegree_zero] at heq; omega
    · exact (leadingCoeff_ne_zero.2 hz) (by rw [leadingCoeff, heq, hlc])
  rw [hQD, mul_zero, sub_zero] at hid
  have hid' : Q * (mapCoeffs P + C f * P - C g * Q) = 0 := by linear_combination hid
  have h2 := (mul_eq_zero.1 hid').resolve_left hQ.ne_zero
  refine ⟨P.coeff Q.natDegree, ?_⟩
  have := congrArg (coeff · Q.natDegree) h2
  simpa [coeff_mapCoeffs, coeff_C_mul, hQ.coeff_natDegree, sub_eq_zero] using this

/-- **Adjoining one constant creates no new solutions.** -/
theorem rde_descent_simple [CharZero K] {x : E} (hx : x′ = 0) (f g : K) {y : E} (hy : y ∈ K⟮x⟯)
    (h : y′ + algebraMap K E f * y = algebraMap K E g) : ∃ y₀ : K, y₀′ + f * y₀ = g := by
  classical
  by_cases halg : IsAlgebraic K x
  · rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
      Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨P, rfl⟩ := hy
    exact rde_descent_algebraic hx halg f g P h
  · obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K y).1 hy
    have htr : Transcendental K x := halg
    by_cases hs : s = 0
    · refine ⟨0, ?_⟩
      simp only [hs, map_zero, div_zero, mul_zero, zero_add] at h
      have : g = 0 := (algebraMap K E).injective (by rw [← h, map_zero])
      simp [this]
    -- coprime numerator and monic denominator
    set d := GCDMonoid.gcd r s
    have hd0 : d ≠ 0 := gcd_ne_zero_of_right hs
    set r₁ := r / d
    set s₁ := s / d
    have hcop : IsCoprime r₁ s₁ := isCoprime_div_gcd_div_gcd hs
    have hr : r = d * r₁ := (EuclideanDomain.mul_div_cancel' hd0 (gcd_dvd_left r s)).symm
    have hs' : s = d * s₁ := (EuclideanDomain.mul_div_cancel' hd0 (gcd_dvd_right r s)).symm
    have hs₁ : s₁ ≠ 0 := fun h0 ↦ hs (by rw [hs', h0, mul_zero])
    have hdx : aeval x d ≠ 0 := fun h0 ↦ hd0 (by by_contra hne; exact htr ⟨d, hne, h0⟩)
    set u := s₁.leadingCoeff
    have hu : u ≠ 0 := leadingCoeff_ne_zero.2 hs₁
    have heq : aeval x r / aeval x s = aeval x (C u⁻¹ * r₁) / aeval x (C u⁻¹ * s₁) := by
      rw [hr, hs', map_mul, map_mul, map_mul, map_mul, mul_div_mul_left _ _ hdx, aeval_C,
        mul_div_mul_left _ _ (by simpa using hu)]
    rw [heq] at h
    refine rde_descent_transcendental hx htr f g _ _ (monic_C_mul_of_mul_leadingCoeff_eq_one
      (inv_mul_cancel₀ hu)) ?_ h
    exact (isCoprime_mul_unit_left (isUnit_C.2 (Ne.isUnit (inv_ne_zero hu))) _ _).2 hcop

end Simple

section Many

variable {F₀ : Type*} [Field F₀] [Differential F₀] [Algebra F₀ E] [DifferentialAlgebra F₀ E]
  [CharZero E]

omit [CharZero E] in
/-- Adjoining a constant keeps an intermediate field closed under the derivation. -/
lemma derivClosed_adjoin_const {M : IntermediateField F₀ E} (hM : DerivClosed M) {x : E}
    (hx : x′ = 0) : DerivClosed (M⟮x⟯.restrictScalars F₀) := by
  let _ := differentialOfDerivClosed hM
  have := differentialAlgebra_of_derivClosed hM
  intro y hy
  rw [IntermediateField.mem_restrictScalars] at hy ⊢
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff M y).1 hy
  have hmem : ∀ P : M[X], aeval x P ∈ M⟮x⟯ := fun P ↦ by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ ↦ by
      rw [Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (pow_mem (mem_adjoin_simple_self M x) i)
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, deriv_aeval_const hx,
    deriv_aeval_const hx]
  exact mul_mem (pow_mem (inv_mem (hmem s)) 2)
    (sub_mem (mul_mem (hmem s) (hmem _)) (mul_mem (hmem r) (hmem _)))

/-- **Adjoining constants creates no new solutions of a Risch equation**: a solution in
`F₀(C)` (`C` the constants of `E`) of `y′ + f y = g` with `f, g ∈ F₀` gives one in `F₀`. -/
theorem rde_descent [CharZero F₀] (f g : F₀) {y : E}
    (hy : y ∈ IntermediateField.adjoin F₀ {c : E | c′ = 0})
    (h : y′ + algebraMap F₀ E f * y = algebraMap F₀ E g) : ∃ y₀ : F₀, y₀′ + f * y₀ = g := by
  classical
  obtain ⟨T, hT, hyT⟩ := exists_finset_of_mem_adjoin hy
  let P : IntermediateField F₀ E → Prop := fun M ↦ DerivClosed M ∧
    ∀ y ∈ M, y′ + algebraMap F₀ E f * y = algebraMap F₀ E g → ∃ y₀ : F₀, y₀′ + f * y₀ = g
  have hP : P (IntermediateField.adjoin F₀ (T : Set E)) := by
    refine IntermediateField.induction_on_adjoin_finset T P ⟨derivClosed_bot, ?_⟩ ?_
    · intro y hy h
      obtain ⟨y₀, rfl⟩ := IntermediateField.mem_bot.1 hy
      refine ⟨y₀, (algebraMap F₀ E).injective ?_⟩
      rw [map_add, map_mul, ← deriv_algebraMap, h]
    · intro M x hxT ⟨hM, hdesc⟩
      have hx : x′ = 0 := hT hxT
      refine ⟨derivClosed_adjoin_const hM hx, fun y hy h ↦ ?_⟩
      let _ := differentialOfDerivClosed hM
      have := differentialAlgebra_of_derivClosed hM
      have : CharZero M := charZero_of_injective_algebraMap (algebraMap F₀ M).injective
      rw [IntermediateField.mem_restrictScalars] at hy
      obtain ⟨y₁, hy₁⟩ := rde_descent_simple hx (algebraMap F₀ M f) (algebraMap F₀ M g) hy h
      have := congrArg (algebraMap M E) hy₁
      simp only [map_add, map_mul, IntermediateField.algebraMap_apply] at this
      exact hdesc y₁ y₁.2 this
  exact hP.2 y hyT h

end Many

end VerifiedRisch
