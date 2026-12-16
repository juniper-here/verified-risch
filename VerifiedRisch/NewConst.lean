import VerifiedRisch.StepComplete
import RischTragerBronstein.Liouville.PrimitiveCore
import RischTragerBronstein.Liouville.PrimitiveConstants
import RischTragerBronstein.Liouville.ExponentialCore

/-!
# When does a new log or exp add new constants? (step 1.7, D4)

For `K(t)` with `t′ = η` (a logarithm) or `t′ = η t` (an exponential), `K` of characteristic
zero:

* `noNewConst_prim_iff`: `K(t)` has no new constants iff `η` is not a derivative in `K`;
* `noNewConst_exp_iff`: `K(t)` has no new constants iff no `n η` (`n ≠ 0` an integer) is a
  logarithmic derivative in `K`.

These are Risch's structure theorem in the form the tower needs: a new `log u` is a genuine
level unless `log u` is already an element of `K` plus a constant, and a new `exp u` unless a
power of it is an element of `K` times a constant. The "no new constants" directions come from
RTB (`const_of_implicitDeriv_eq_zero`, `liouville_primitive_structure`,
`constant_of_exponential`); the converses exhibit the new constant.
-/

open Polynomial Differential

universe u

namespace VerifiedRisch

variable {K : Type u} [Field K] [Differential K] [CharZero K]

/-- No new constants in `K(t)`, `t′ = W(t)`. -/
def NoNewConst (W : K[X]) : Prop :=
  letI := ratFuncOfDeriv W
  ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K))

omit [Differential K] [CharZero K] in
lemma algebraMap_C_eq (e : K) :
    algebraMap K[X] (RatFunc K) (C e) = algebraMap K (RatFunc K) e := RatFunc.algebraMap_C e

/-- **Logarithmic level, no new constants.** -/
theorem noNewConst_prim (η : K) (hη : ∀ y : K, y′ ≠ η) : NoNewConst (C η) := by
  let _ : Differential K[X] := polynomialOfDeriv (C η)
  let _ := ratFuncOfDeriv (C η)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  intro f hf
  have hD : ∀ P : K[X], P′ = implicitDeriv (C η) P := fun _ ↦ rfl
  have hconstP : ∀ P : K[X], P′ = 0 → ∃ e : K, P = C e := fun P hP ↦
    const_of_implicitDeriv_eq_zero η hη (by rw [← hD]; exact hP)
  obtain ⟨_, P, _, hv, hP⟩ := liouville_primitive_structure (K := RatFunc K) η hD hconstP
    (∅ : Finset Empty) (fun _ ↦ 0) (fun _ ↦ 1) (by simp) f 0 (by simp [hf])
  have hP' : implicitDeriv (C η) P = 0 := by simpa using hP
  obtain ⟨e, rfl⟩ := hconstP P (by rw [hD]; exact hP')
  exact ⟨e, by rw [hv, algebraMap_C_eq]⟩

omit [CharZero K] in
/-- **Logarithmic level, a new constant.** If `c′ = η`, then `t − c` is a new constant. -/
theorem not_noNewConst_prim (η c : K) (hc : c′ = η) : ¬NoNewConst (C η) := by
  let _ := ratFuncOfDeriv (C η)
  intro h
  have hd : (algebraMap K[X] (RatFunc K) (X - C c))′ = 0 := by
    rw [ratFuncOfDeriv_algebraMap, map_sub, implicitDeriv_X, implicitDeriv_C, hc, sub_self,
      map_zero]
  obtain ⟨k, hk⟩ := h _ hd
  rw [← algebraMap_C_eq] at hk
  have := congrArg natDegree (RatFunc.algebraMap_injective K hk)
  rw [natDegree_C, natDegree_X_sub_C] at this
  exact one_ne_zero this.symm

lemma noNewConst_prim_iff (η : K) : NoNewConst (C η) ↔ ∀ y : K, y′ ≠ η :=
  ⟨fun h y hy ↦ not_noNewConst_prim η y hy h, noNewConst_prim η⟩

omit [CharZero K] in
/-- At an exponential level with no `n η` a logarithmic derivative, the only polynomials `P`
with `P / tⁿ` constant are `c tⁿ`. -/
lemma exp_polyConst (η : K)
    (hη : ∀ (m : ℤ) (y : K), m ≠ 0 → y ≠ 0 → logDeriv y ≠ m * η) :
    letI : Differential K[X] := polynomialOfDeriv (C η * X)
    ∀ (P : K[X]) (n : ℕ), P′ * X ^ n = P * (X ^ n)′ → ∃ e : K, P = C e * X ^ n := by
  let _ : Differential K[X] := polynomialOfDeriv (C η * X)
  have hD : ∀ P : K[X], P′ = implicitDeriv (C η * X) P := fun _ ↦ rfl
  intro P n h
  refine ⟨P.coeff n, ?_⟩
  have hP : implicitDeriv (C η * X) P = C (n * η) * P := by
    rw [hD, hD, deriv_X_pow] at h
    apply mul_right_cancel₀ (pow_ne_zero n (X_ne_zero (R := K)))
    rw [h]; ring
  ext j
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs with hjn
  · rw [hjn, mul_one]
  rw [mul_zero]
  by_contra hne
  have hc := congrArg (fun Q : K[X] ↦ Q.coeff j) hP
  simp only [coeff_implicitDeriv_C_mul_X, coeff_C_mul] at hc
  refine hη ((n : ℤ) - j) (P.coeff j) (sub_ne_zero.2 (by exact_mod_cast Ne.symm hjn)) hne ?_
  rw [logDeriv, div_eq_iff hne]
  push_cast
  linear_combination hc

/-- **Exponential level, no new constants.** -/
theorem noNewConst_exp (η : K)
    (hη : ∀ (m : ℤ) (y : K), m ≠ 0 → y ≠ 0 → logDeriv y ≠ m * η) : NoNewConst (C η * X) := by
  let _ : Differential K[X] := polynomialOfDeriv (C η * X)
  let _ := ratFuncOfDeriv (C η * X)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  intro f hf
  have hD : ∀ P : K[X], P′ = implicitDeriv (C η * X) P := fun _ ↦ rfl
  have hconstP := exp_polyConst η hη
  obtain ⟨e, he⟩ := constant_of_exponential (K := RatFunc K) η hD hconstP f hf
  exact ⟨e, by rw [he, algebraMap_C_eq]⟩

omit [Differential K] [CharZero K] in
lemma X_pow_ne_const {m : ℕ} (hm : m ≠ 0) (c : K) :
    algebraMap K[X] (RatFunc K) (X ^ m) ≠ algebraMap K (RatFunc K) c := fun h ↦ by
  rw [← algebraMap_C_eq] at h
  have := congrArg natDegree (RatFunc.algebraMap_injective K h)
  rw [natDegree_X_pow, natDegree_C] at this
  exact hm this

omit [CharZero K] in
/-- **Exponential level, a new constant.** If `n η = v′/v`, then `tⁿ / v` is a new constant. -/
theorem not_noNewConst_exp (η v : K) (n : ℤ) (hn : n ≠ 0) (hv : v ≠ 0)
    (h : logDeriv v = n * η) : ¬NoNewConst (C η * X) := by
  let _ := ratFuncOfDeriv (C η * X)
  have _ := differentialAlgebra_ratFuncOfDeriv (C η * X)
  intro hc
  have ht0 : algebraMap K[X] (RatFunc K) X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hv0 : algebraMap K (RatFunc K) v ≠ 0 := (_root_.map_ne_zero _).2 hv
  have hlt : logDeriv (algebraMap K[X] (RatFunc K) X) = algebraMap K (RatFunc K) η := by
    rw [logDeriv, ratFuncOfDeriv_algebraMap, implicitDeriv_X, map_mul, algebraMap_C_eq,
      mul_div_assoc, div_self ht0, mul_one]
  have hlv : logDeriv (algebraMap K (RatFunc K) v) = algebraMap K (RatFunc K) (n * η) := by
    rw [logDeriv_algebraMap, h]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · have hm : m ≠ 0 := by exact_mod_cast hn
    set f := algebraMap K[X] (RatFunc K) (X ^ m) / algebraMap K (RatFunc K) v with hf
    have hX0 : algebraMap K[X] (RatFunc K) (X ^ m) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ht0
    have hlf : logDeriv f = 0 := by
      rw [hf, logDeriv_div _ _ hX0 hv0, map_pow, logDeriv_pow, hlt, hlv, map_mul, map_intCast]
      push_cast; ring
    obtain ⟨k, hk⟩ := hc f ((logDeriv_eq_zero _).1 hlf)
    refine X_pow_ne_const hm (k * v) ?_
    rw [map_mul, hk, hf, div_mul_cancel₀ _ hv0]
  · have hm : m ≠ 0 := by simpa using hn
    set f := algebraMap K[X] (RatFunc K) (X ^ m) * algebraMap K (RatFunc K) v with hf
    have hX0 : algebraMap K[X] (RatFunc K) (X ^ m) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ht0
    have hlf : logDeriv f = 0 := by
      rw [hf, logDeriv_mul _ _ hX0 hv0, map_pow, logDeriv_pow, hlt, hlv, map_mul, map_intCast]
      push_cast; ring
    obtain ⟨k, hk⟩ := hc f ((logDeriv_eq_zero _).1 hlf)
    refine X_pow_ne_const hm (k / v) ?_
    rw [map_div₀, hk, hf, mul_div_cancel_right₀ _ hv0]

lemma noNewConst_exp_iff (η : K) : NoNewConst (C η * X) ↔
    ∀ (m : ℤ) (y : K), m ≠ 0 → y ≠ 0 → logDeriv y ≠ m * η :=
  ⟨fun h m y hm hy hl ↦ not_noNewConst_exp η y m hm hy hl h, noNewConst_exp η⟩

end VerifiedRisch
