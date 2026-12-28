import VerifiedRisch.R2BoundFin
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Logarithms away from the poles of the integrand

Let `E` be a finite extension of `K(t)` (`t′ = w`) and `e ∈ K[t]` a polynomial that contains every
irreducible `p` with `p ∣ p′` (at an exponential level: `t ∣ e`). An element of `E` is *integral
away from `e`* if a power of `e` times it is integral over `K[t]` (`AwayInt`), and a *unit away
from `e`* if this holds for it and its inverse (`AwayUnit`).

`awayUnit_of_liouville`: if `f = Z′ + Σ cᵢ uᵢ′/uᵢ` with `f` integral away from `e` and constants
`cᵢ` that are linearly independent over `ℤ`, then every `uᵢ` is a unit away from `e`. So the
logarithms of an elementary integral only involve the poles of the integrand, the special places
and the places at infinity: no residue has to be computed to know where they live.

At a place `v ∤ e` over `p₀`, `p₀ D` maps integral elements into the maximal ideal and
`p₀ y′/y` is a unit when `v(y) ≠ 1` (`normal_logDeriv`), so `Z` has no pole at `v`; then
`(Σ cᵢ ord_v(uᵢ)) p₀′` lies in the maximal ideal, so the constant `Σ cᵢ ord_v(uᵢ)` is zero.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

/-- `x` is integral over `R` after multiplication by a power of `e`. -/
def AwayInt {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A) (e : R) (x : A) : Prop :=
  ∃ N : ℕ, φ.IsIntegralElem (φ e ^ N * x)

/-- `u ≠ 0`, and `u` and `u⁻¹` are integral away from `e`. -/
def AwayUnit {R A : Type*} [CommRing R] [Field A] (φ : R →+* A) (e : R) (u : A) : Prop :=
  u ≠ 0 ∧ AwayInt φ e u ∧ AwayInt φ e u⁻¹

section Closure

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]

lemma awayInt_map (f : R →+* S) (g : S →+* A) (e : R) {x : S} (h : AwayInt f e x) :
    AwayInt (g.comp f) e (g x) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, by simpa using hN.map g⟩

lemma awayInt_of_map (f : R →+* S) (g : S →+* A) (hg : Function.Injective g) (e : R) {x : S}
    (h : AwayInt (g.comp f) e (g x)) : AwayInt f e x := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, .of_map hg (by simpa using hN)⟩

variable (φ : R →+* A) (e : R)

lemma awayInt_base (c : R) : AwayInt φ e (φ c) := ⟨0, by simpa using φ.isIntegralElem_map⟩

lemma awayInt_mul {x y : A} (hx : AwayInt φ e x) (hy : AwayInt φ e y) : AwayInt φ e (x * y) := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨M, hM⟩ := hy
  refine ⟨N + M, ?_⟩
  rw [show φ e ^ (N + M) * (x * y) = (φ e ^ N * x) * (φ e ^ M * y) by ring]
  exact RingHom.IsIntegralElem.mul _ hN hM

lemma awayInt_add {x y : A} (hx : AwayInt φ e x) (hy : AwayInt φ e y) : AwayInt φ e (x + y) := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨M, hM⟩ := hy
  have hp : ∀ M, φ.IsIntegralElem (φ e ^ M) := fun M ↦ by
    rw [← map_pow]; exact φ.isIntegralElem_map
  refine ⟨N + M, ?_⟩
  rw [show φ e ^ (N + M) * (x + y) = φ e ^ M * (φ e ^ N * x) + φ e ^ N * (φ e ^ M * y) by ring]
  exact .add φ (.mul φ (hp M) hN) (.mul φ (hp N) hM)

lemma awayInt_prod {ι : Type*} (s : Finset ι) (x : ι → A) (h : ∀ i ∈ s, AwayInt φ e (x i)) :
    AwayInt φ e (∏ i ∈ s, x i) :=
  Finset.prod_induction x (AwayInt φ e) (fun _ _ ↦ awayInt_mul φ e)
    (by simpa using awayInt_base φ e 1) h

lemma awayInt_sum {ι : Type*} (s : Finset ι) (x : ι → A) (h : ∀ i ∈ s, AwayInt φ e (x i)) :
    AwayInt φ e (∑ i ∈ s, x i) :=
  Finset.sum_induction x (AwayInt φ e) (fun _ _ ↦ awayInt_add φ e)
    (by simpa using awayInt_base φ e 0) h

end Closure

private lemma mul_lt_one_of_le_of_lt' {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  mul_comm b a ▸ mul_lt_one_of_lt_of_le hb ha

variable {K : Type*} [Field K] [Differential K] [CharZero K] {E : Type*} [Field E]
  [Algebra K[X] E] [Differential E] [FaithfulSMul K[X] E]

attribute [local instance] algKL towerKL

local notation "alg" => algebraMap K[X] E
local notation "BE" => integralClosure K[X] E

variable [IsDedekindDomain (integralClosure K[X] E)]
  [IsFractionRing (integralClosure K[X] E) E]

/-- `v(x) ≤ 1` at every place not over `e` means integral away from `e`. -/
lemma awayInt_of_val {e : K[X]} (he : e ≠ 0) {x : E}
    (h : ∀ v : HeightOneSpectrum BE, algebraMap K[X] BE e ∉ v.asIdeal → v.valuation E x ≤ 1) :
    AwayInt alg e x := by
  classical
  have hinj : Function.Injective (algebraMap K[X] E) := FaithfulSMul.algebraMap_injective K[X] E
  have he' : algebraMap K[X] BE e ≠ 0 := fun h0 ↦ he (hinj (by
    have := congrArg (algebraMap BE E) h0
    rwa [map_zero, ← IsScalarTower.algebraMap_apply, ← map_zero (algebraMap K[X] E)] at this))
  have hfin : {v : HeightOneSpectrum BE | algebraMap K[X] BE e ∈ v.asIdeal}.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {algebraMap K[X] BE e})
      (by simpa using he')).subset fun v hv ↦ ?_
    simpa [Ideal.dvd_span_singleton] using hv
  set N : ℕ := ∑ v ∈ hfin.toFinset, (log (v.valuation E x)).toNat with hN
  refine ⟨N, ?_⟩
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := BE) E (alg e ^ N * x)
    fun v ↦ by
      rw [Valuation.map_mul, map_pow]
      by_cases hv : algebraMap K[X] BE e ∈ v.asIdeal
      · by_cases hx : x = 0
        · simp [hx]
        have h1 : v.valuation E (alg e) ≤ exp (-1) := by
          have hlt : v.valuation E (alg e) < 1 :=
            (HeightOneSpectrum.valuation_lt_one_iff_mem (K := E) v _).2 hv
          have hne : v.valuation E (alg e) ≠ 0 :=
            (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff _ hinj).2 he)
          rw [← exp_log hne, ← exp_zero, exp_lt_exp] at hlt
          rw [← exp_log hne, exp_le_exp]; omega
        have hle : (log (v.valuation E x)).toNat ≤ N :=
          Finset.single_le_sum (f := fun v : HeightOneSpectrum BE ↦ (log (v.valuation E x)).toNat)
            (fun _ _ ↦ Nat.zero_le _) (hfin.mem_toFinset.2 hv)
        calc v.valuation E (alg e) ^ N * v.valuation E x
            ≤ exp (-1) ^ N * exp (log (v.valuation E x)) := by
              rw [exp_log ((Valuation.ne_zero_iff _).2 hx)]
              exact mul_le_mul_left (pow_le_pow_left' h1 N) _
          _ ≤ 1 := by
              rw [← exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp, smul_neg, nsmul_eq_mul]
              omega
      · exact mul_le_one' (pow_le_one' (v.valuation_le_one (K := E) (algebraMap K[X] BE e)) _)
          (h v hv)
  rw [← hb]; exact b.2

/-- Integral away from `e` gives `v(x) ≤ 1` at every place not over `e`. -/
lemma AwayInt.val_le_one {e : K[X]} {x : E} (h : AwayInt alg e x) (v : HeightOneSpectrum BE)
    (hv : algebraMap K[X] BE e ∉ v.asIdeal) : v.valuation E x ≤ 1 := by
  obtain ⟨N, hN⟩ := h
  have h1 : v.valuation E (alg e) = 1 := (v.valuation_eq_one_iff_notMem (K := E)).2 hv
  have := v.valuation_le_one (K := E) (⟨_, hN⟩ : BE)
  change v.valuation E (alg e ^ N * x) ≤ 1 at this
  rwa [Valuation.map_mul, map_pow, h1, one_pow, one_mul] at this

variable [Module.Finite K[X] (integralClosure K[X] E)] (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] E p)′ = algebraMap K[X] E (implicitDeriv w p))
include hD

section Place

variable (v : HeightOneSpectrum (integralClosure K[X] E)) {p0 : K[X]}
  (hp : Irreducible p0)
  (hcomap : ∀ q : K[X], algebraMap K[X] (integralClosure K[X] E) q ∈ v.asIdeal ↔ p0 ∣ q)
  (hnorm : ¬ p0 ∣ implicitDeriv w p0)
include hp hcomap hnorm

/-- At a normal place a nonzero constant is a unit. -/
lemma val_eq_one_of_const {c : E} (hc : c′ = 0) (hc0 : c ≠ 0) : v.valuation E c = 1 := by
  have hv := (hcomap p0).2 dvd_rfl
  obtain ⟨r, hr0, hr⟩ := exists_ram v p0 hp.ne_zero hv
  have hne : v.valuation E c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  by_contra h
  have h1 := normal_logDeriv v w hD p0 hp.ne_zero hv r hr hc0 (-log (v.valuation E c))
    (by rw [neg_neg, exp_log hne]) (fun h0 ↦ h (by
      rw [← exp_log hne, neg_eq_zero.1 h0, exp_zero])) hr0.ne'
    (val_poly_unit v p0 hv hcomap hnorm)
  simp [logDeriv, hc] at h1

/-- `v(p₀ u′/u) ≤ 1` at a normal place over `p₀`. -/
lemma val_logDeriv_le {u : E} (hu : u ≠ 0) : v.valuation E (alg p0 * logDeriv u) ≤ 1 := by
  have hv := (hcomap p0).2 dvd_rfl
  obtain ⟨r, hr0, hr⟩ := exists_ram v p0 hp.ne_zero hv
  have hne : v.valuation E u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  by_cases h : v.valuation E u = 1
  · have := place_twist w hD p0 hp.ne_zero v hv u h.le
    rw [logDeriv, ← mul_div_assoc, map_div₀, h, div_one]
    exact this.le
  · exact (normal_logDeriv v w hD p0 hp.ne_zero hv r hr hu (-log (v.valuation E u))
      (by rw [neg_neg, exp_log hne]) (fun h0 ↦ h (by
        rw [← exp_log hne, neg_eq_zero.1 h0, exp_zero])) hr0.ne'
      (val_poly_unit v p0 hv hcomap hnorm)).le

variable {ι : Type*} (s : Finset ι) (c u : ι → E) (hc : ∀ i ∈ s, (c i)′ = 0)
  (hu : ∀ i ∈ s, u i ≠ 0) {f Z : E} (hf : v.valuation E f ≤ 1)
  (heq : f = Z′ + ∑ i ∈ s, c i * logDeriv (u i))
include hc hu hf heq

/-- Where `f = Z′ + Σ cᵢ uᵢ′/uᵢ` is integral, so is `Z`. -/
lemma val_primitive_le_one : v.valuation E Z ≤ 1 := by
  have hv := (hcomap p0).2 dvd_rfl
  obtain ⟨r, hr0, hr⟩ := exists_ram v p0 hp.ne_zero hv
  have hvp : v.valuation E (alg p0) ≤ 1 := v.valuation_le_one (K := E) (algebraMap K[X] BE p0)
  have hsum : v.valuation E (alg p0 * Z′) ≤ 1 := by
    have h1 : alg p0 * Z′ = alg p0 * f - ∑ i ∈ s, c i * (alg p0 * logDeriv (u i)) := by
      rw [heq, mul_add, Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ mul_left_comm (c i) _ _]
      ring
    rw [h1]
    have h2 : v.valuation E (alg p0 * f) ≤ 1 := by
      rw [Valuation.map_mul]; exact mul_le_one' hvp hf
    refine Valuation.map_sub_le _ h2 (Valuation.map_sum_le _ fun i hi ↦ ?_)
    rw [Valuation.map_mul]
    refine mul_le_one' ?_ (val_logDeriv_le w hD v hp hcomap hnorm (hu i hi))
    by_cases h0 : c i = 0
    · simp [h0]
    · exact (val_eq_one_of_const w hD v hp hcomap hnorm (hc i hi) h0).le
  by_contra hZ
  have hZ0 : Z ≠ 0 := by rintro rfl; simp at hZ
  have hne : v.valuation E Z ≠ 0 := (Valuation.ne_zero_iff _).2 hZ0
  have h1 := normal_logDeriv v w hD p0 hp.ne_zero hv r hr hZ0 (-log (v.valuation E Z))
    (by rw [neg_neg, exp_log hne]) (fun h0 ↦ hZ (by
      rw [← exp_log hne, neg_eq_zero.1 h0, exp_zero])) hr0.ne'
    (val_poly_unit v p0 hv hcomap hnorm)
  rw [logDeriv, ← mul_div_assoc, map_div₀, div_eq_one_iff_eq hne] at h1
  exact hZ (h1 ▸ hsum)

/-- Where `f = Z′ + Σ cᵢ uᵢ′/uᵢ` is integral and the `cᵢ` are independent over `ℤ`, every `uᵢ`
is a unit. -/
lemma val_log_eq_one (hli : ∀ m : ι → ℤ, ∑ i ∈ s, (m i : E) * c i = 0 → ∀ i ∈ s, m i = 0) :
    ∀ i ∈ s, v.valuation E (u i) = 1 := by
  have hv := (hcomap p0).2 dvd_rfl
  obtain ⟨r, hr0, hr⟩ := exists_ram v p0 hp.ne_zero hv
  have hvp : v.valuation E (alg p0) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := E) v _).2 hv
  have hZ := place_twist w hD p0 hp.ne_zero v hv Z
    (val_primitive_le_one w hD v hp hcomap hnorm s c u hc hu hf heq)
  set m : ι → ℤ := fun i ↦ -log (v.valuation E (u i)) with hm
  have hmu : ∀ i ∈ s, v.valuation E (u i) = exp (-m i) := fun i hi ↦ by
    rw [hm, neg_neg, exp_log ((Valuation.ne_zero_iff _).2 (hu i hi))]
  have hA := fun i (hi : i ∈ s) ↦
    order_identity v w hD p0 hp.ne_zero hv r hr (hu i hi) (m i) (hmu i hi)
  choose! A hA1 hA2 using hA
  have hvr : v.valuation E (r : E) ≤ 1 := by
    simpa using v.valuation_le_one (K := E) (r : BE)
  have hvc : ∀ i ∈ s, v.valuation E (c i) ≤ 1 := fun i hi ↦ by
    by_cases h0 : c i = 0
    · simp [h0]
    · exact (val_eq_one_of_const w hD v hp hcomap hnorm (hc i hi) h0).le
  set S : E := ∑ i ∈ s, (m i : E) * c i with hS
  have hSc : S′ = 0 := by
    rw [hS, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Derivation.leibniz, hc i hi, Derivation.map_intCast, smul_zero, smul_zero, add_zero]
  have hid : S * alg (implicitDeriv w p0) =
      r * (alg p0 * f) - r * (alg p0 * Z′) - ∑ i ∈ s, c i * A i := by
    have h1 : ∑ i ∈ s, c i * (r * (alg p0 * logDeriv (u i))) =
        ∑ i ∈ s, c i * A i + S * alg (implicitDeriv w p0) := by
      rw [hS, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hA2 i hi]; ring
    have h2 : ∑ i ∈ s, c i * (r * (alg p0 * logDeriv (u i))) =
        r * (alg p0 * ∑ i ∈ s, c i * logDeriv (u i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, mul_add, mul_add, ← h2, h1]; ring
  have hlt : v.valuation E (S * alg (implicitDeriv w p0)) < 1 := by
    rw [hid]
    refine Valuation.map_sub_lt _ (Valuation.map_sub_lt _ ?_ ?_) ?_
    · rw [Valuation.map_mul, Valuation.map_mul]
      exact mul_lt_one_of_le_of_lt' hvr (mul_lt_one_of_lt_of_le hvp hf)
    · rw [Valuation.map_mul]; exact mul_lt_one_of_le_of_lt' hvr hZ
    · refine Valuation.map_sum_lt _ one_ne_zero fun i hi ↦ ?_
      rw [Valuation.map_mul]
      exact mul_lt_one_of_le_of_lt' (hvc i hi) (hA1 i hi)
  rw [Valuation.map_mul, val_poly_unit v p0 hv hcomap hnorm, mul_one] at hlt
  have hS0 : S = 0 := by
    by_contra h0
    exact hlt.ne (val_eq_one_of_const w hD v hp hcomap hnorm hSc h0)
  intro i hi
  rw [hmu i hi, hli m hS0 i hi, neg_zero, exp_zero]

end Place

/-- **The logarithms of an elementary integral live over the poles.** If
`f = Z′ + Σ cᵢ uᵢ′/uᵢ` is integral away from `e`, `e` contains every special irreducible, and the
constants `cᵢ` are independent over `ℤ`, then every `uᵢ` is a unit away from `e`. -/
theorem awayUnit_of_liouville {e : K[X]} (he : e ≠ 0)
    (hnorm : ∀ p : K[X], Irreducible p → ¬ p ∣ e → ¬ p ∣ implicitDeriv w p)
    {ι : Type*} (s : Finset ι) (c u : ι → E) (hc : ∀ i ∈ s, (c i)′ = 0)
    (hu : ∀ i ∈ s, u i ≠ 0) {f Z : E} (hf : AwayInt alg e f)
    (heq : f = Z′ + ∑ i ∈ s, c i * logDeriv (u i))
    (hli : ∀ m : ι → ℤ, ∑ i ∈ s, (m i : E) * c i = 0 → ∀ i ∈ s, m i = 0) :
    ∀ i ∈ s, AwayUnit alg e (u i) := by
  have key : ∀ v : HeightOneSpectrum BE, algebraMap K[X] BE e ∉ v.asIdeal →
      ∀ i ∈ s, v.valuation E (u i) = 1 := fun v hv ↦ by
    obtain ⟨p0, hp, hcomap⟩ := exists_prime_below v
    exact val_log_eq_one w hD v hp hcomap (hnorm p0 hp fun h ↦ hv ((hcomap e).2 h)) s c u hc hu
      (hf.val_le_one v hv) heq hli
  exact fun i hi ↦ ⟨hu i hi, awayInt_of_val he fun v hv ↦ (key v hv i hi).le,
    awayInt_of_val he fun v hv ↦ by rw [map_inv₀, key v hv i hi, inv_one]⟩

end VerifiedRisch.R2
