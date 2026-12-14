import VerifiedRisch.DenBound
import RischTragerBronstein.Liouville.HermitePrimitive
import RischTragerBronstein.Liouville.HermiteExponential
import RischTragerBronstein.Liouville.LocalRing

/-!
# The special part of the denominator over `K(t)`

`den_bound` needs a polynomial `S` that covers the special part of a solution's denominator: the
factors `p` with `p ∣ D p`. Here, with no new constants in `K(t)`:

* `prim_not_special`: at a primitive level no irreducible polynomial is special, so `S = 1`;
* `exp_special_dvd`: at an exponential level the special irreducibles are the associates of `t`,
  and if `y tᴺ` is regular at `t` then `tᴺ` covers them (`S = tᴺ`).
-/

open Polynomial Differential

namespace VerifiedRisch

open Tower.Sys

variable {K : Type*} [Field K] [Differential K]

local notation "φ" => algebraMap K[X] (RatFunc K)

omit [Differential K] in
/-- If `y tᴺ` is regular at `t`, the multiplicity of `t` in the denominator of `y` is at most `N`. -/
lemma le_of_regularAt (y : RatFunc K) (N : ℕ)
    (hy : y * φ X ^ N ∈ regularAt (RatFunc K) (X : K[X]) prime_X) (e : ℕ)
    (he : (X : K[X]) ^ e ∣ y.denom) : e ≤ N := by
  obtain ⟨a, c, hc, h⟩ := hy
  have inj : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  have hd0 : φ y.denom ≠ 0 := (map_ne_zero_iff _ inj).mpr y.denom_ne_zero
  have hpoly : y.num * X ^ N * c = a * y.denom := by
    apply inj
    rw [← RatFunc.num_div_denom y] at h
    simp only [map_mul, map_pow] at h ⊢
    rw [← h]; field_simp
  by_contra hlt
  push Not at hlt
  have hX1 : (X : K[X]) ∣ y.denom := (dvd_pow_self X (by omega)).trans he
  have hXN : (X : K[X]) ^ N * X ∣ X ^ N * (y.num * c) := by
    rw [← pow_succ]
    calc (X : K[X]) ^ (N + 1) ∣ X ^ e := pow_dvd_pow X hlt
      _ ∣ y.denom := he
      _ ∣ a * y.denom := dvd_mul_left _ _
      _ = X ^ N * (y.num * c) := by rw [← hpoly]; ring
  have hXnc : (X : K[X]) ∣ y.num * c := (mul_dvd_mul_iff_left (pow_ne_zero N X_ne_zero)).mp hXN
  have hXn : (X : K[X]) ∣ y.num := (prime_X.dvd_or_dvd hXnc).resolve_right hc
  exact not_isUnit_X ((RatFunc.isCoprime_num_denom y).isUnit_of_dvd' hXn hX1)

/-- No new constants in `K(t)` gives no new polynomial constants: `P′ = 0 ⇒ P ∈ K`. -/
lemma poly_const_of_hconst (v : K[X])
    (hconst : letI := ratFuncOfDeriv v
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (P : K[X]) (hP : implicitDeriv v P = 0) : ∃ e : K, P = C e := by
  let _ := ratFuncOfDeriv v
  have h0 : (φ P)′ = 0 := by rw [ratFuncOfDeriv_algebraMap, hP, map_zero]
  obtain ⟨c, hc⟩ := hconst _ h0
  refine ⟨c, IsFractionRing.injective K[X] (RatFunc K) ?_⟩
  rw [← hc, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]

/-- No new constants in `K(t)` gives: `P′ tⁿ = P (tⁿ)′ ⇒ P = e tⁿ`. -/
lemma poly_constX_of_hconst (v : K[X])
    (hconst : letI := ratFuncOfDeriv v
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (P : K[X]) (n : ℕ) (hP : implicitDeriv v P * X ^ n = P * implicitDeriv v (X ^ n)) :
    ∃ e : K, P = C e * X ^ n := by
  let _ : Differential K[X] := polynomialOfDeriv v
  let _ := ratFuncOfDeriv v
  have h0 : (φ P / φ (X ^ n))′ = 0 :=
    (ofFractionRing_deriv_div_eq_zero_iff K[X] (RatFunc K) P (X ^ n)
      (pow_ne_zero _ X_ne_zero)).mpr hP
  obtain ⟨e, he⟩ := hconst _ h0
  refine ⟨e, IsFractionRing.injective K[X] (RatFunc K) ?_⟩
  have hX : φ (X ^ n) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, he]
  field_simp

variable [CharZero K]

/-- **At a primitive level no irreducible polynomial is special.** -/
theorem prim_not_special (w0 : K)
    (hconst : letI := ratFuncOfDeriv (C w0 + C 0 * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (p : K[X]) (hp : Irreducible p) : ¬p ∣ DzL w0 0 p := by
  have hv : (C w0 + C 0 * X : K[X]) = C w0 := by simp
  let _ : Differential K[X] := polynomialOfDeriv (C w0)
  have h := not_dvd_deriv_of_irreducible_primitive w0 (fun _ ↦ rfl)
    (fun P hP ↦ poly_const_of_hconst _ hconst P (by rw [hv]; exact hP)) hp
  rw [DzL, hv]
  exact h

/-- **At an exponential level the special irreducibles are the associates of `t`.** -/
theorem exp_special_X (b : K)
    (hconst : letI := ratFuncOfDeriv (C 0 + C b * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (p : K[X]) (hp : Irreducible p) (hsp : p ∣ DzL 0 b p) : X ∣ p := by
  have hv : (C 0 + C b * X : K[X]) = C b * X := by simp
  let _ : Differential K[X] := polynomialOfDeriv (C b * X)
  have hsp' : p ∣ implicitDeriv (C b * X) p := by rw [DzL, hv] at hsp; exact hsp
  exact dvd_X_of_irreducible_special b (fun _ ↦ rfl)
    (fun P n hP ↦ poly_constX_of_hconst _ hconst P n (by rw [hv]; exact hP)) hp hsp'

/-- **The special part at an exponential level**: if `y tᴺ` is regular at `t`, `tᴺ` covers the
special part of the denominator of `y` (the hypothesis `hS` of `den_bound`). -/
theorem exp_special_dvd (b : K)
    (hconst : letI := ratFuncOfDeriv (C 0 + C b * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (y : RatFunc K) (N : ℕ) (hy : y * φ X ^ N ∈ regularAt (RatFunc K) (X : K[X]) prime_X)
    (p : K[X]) (e : ℕ) (hp : Irreducible p) (hsp : p ∣ DzL 0 b p) (he : p ^ e ∣ y.denom) :
    p ^ e ∣ X ^ N := by
  have ha : Associated (X : K[X]) p :=
    irreducible_X.associated_of_dvd hp (exp_special_X b hconst p hp hsp)
  have hae := ha.pow_pow (n := e)
  have hle := le_of_regularAt y N hy e (hae.dvd_iff_dvd_left.mpr he)
  exact hae.dvd_iff_dvd_left.mp (pow_dvd_pow X hle)

end VerifiedRisch
