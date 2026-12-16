import VerifiedRisch.R2ResPlace
import VerifiedRisch.ExpSpecBound
import VerifiedRisch.R2BoundFin

/-!
# Bronstein's bound at `t` for an exponential level

`val_mul_le_one_at_t`: at a place over `t` (`t′ = η t`), `tᵘ Z` is integral when `μ` bounds the
power of `t` in the denominator of the right-hand side and the special pole order `−c/n` that
`logDerivRel (−f(0)) [η]` reports. The special case uses `logDeriv_special` (a unit `u` with
`u′/u = r Z′/Z − m η`), `res_logDeriv_rel` (descent to `K` by the norm) and `logDerivRel_ratio`.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]

attribute [local instance] algKL towerKL

local notation "alg" => algebraMap K[X] L

variable [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]

/-- **Bronstein's bound at `t` for an exponential level.** At a place `v` over `t` (`t′ = η t`, no
`j η` a logarithmic derivative), `tᵘ Z` is integral for a solution `Z` of `Z′ + (fa/fq) Z = G`
with `H G` integral, if `μ` bounds the power of `t` in `H` and, when `t ∤ fq`, the ratio `c/n`
of the relation `n (−f(0)) = y′/y + c η` that `logDerivRel` returns, when that ratio is
negative. -/
theorem val_mul_le_one_at_t (η : K)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (C η * X) p))
    (hη : ∀ (j : ℤ) (y : K), j ≠ 0 → y ≠ 0 → logDeriv y ≠ j * η)
    (v : HeightOneSpectrum (integralClosure K[X] L))
    (hcomap : ∀ q : K[X], algebraMap K[X] (integralClosure K[X] L) q ∈ v.asIdeal ↔ X ∣ q)
    {fa fq H : K[X]} (hcop : IsCoprime fa fq) (hfq : fq ≠ 0) (hH : H ≠ 0)
    (res : Option (ℤ × List ℚ × K))
    (hres : ¬ X ∣ fq → LogDerivRelSpec (-(fa.coeff 0 / fq.coeff 0)) [η] res)
    {Z G : L} (hZG : Z′ + alg fa / alg fq * Z = G) (hHG : v.valuation L (alg H * G) ≤ 1)
    (μ : ℕ) (hμ1 : ∀ k : ℕ, X ^ k ∣ H → k ≤ μ)
    (hμ2 : ∀ x, res = some x → x.2.1.headD 0 / (x.1 : ℚ) < 0 →
      -(x.2.1.headD 0 / (x.1 : ℚ)) < μ) :
    v.valuation L (alg (X ^ μ) * Z) ≤ 1 := by
  have hv : algebraMap K[X] (integralClosure K[X] L) X ∈ v.asIdeal := (hcomap X).2 dvd_rfl
  obtain ⟨r, hr0, hr⟩ := exists_ram v X X_ne_zero hv
  have hc0 : implicitDeriv (C η * X) X = X * C η := by rw [implicitDeriv_X]; ring
  rcases eq_or_ne Z 0 with rfl | hZ0
  · simp
  have hne : v.valuation L Z ≠ 0 := (Valuation.ne_zero_iff _).2 hZ0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v.valuation L Z = exp (-m) :=
    ⟨-(log (v.valuation L Z)), by rw [neg_neg, exp_log hne]⟩
  have hXp : Irreducible (X : K[X]) := irreducible_X
  rw [Valuation.map_mul, map_pow, map_pow, hr, hm, ← exp_nsmul, ← exp_add, ← exp_zero,
    exp_le_exp]
  simp only [nsmul_eq_mul]
  rcases le_or_gt 0 m with hm0 | hm0
  · nlinarith
  -- the logarithmic derivative of `Z` is integral
  obtain ⟨u, hu0, hu, hlog, hlu⟩ :=
    logDeriv_special (C η * X) hD X X_ne_zero (C η) hc0 v hv r hr hZ0 m hm
  have hη1 : v.valuation L (alg (C η)) ≤ 1 :=
    v.valuation_le_one (K := L) (algebraMap K[X] (integralClosure K[X] L) (C η))
  have hrL : v.valuation L (logDeriv Z) ≤ 1 := by
    have h1 : (r : L) * logDeriv Z = logDeriv u + m * alg (C η) := by rw [hlog]; ring
    have h2 : v.valuation L ((r : L) * logDeriv Z) ≤ 1 := by
      rw [h1]
      refine (Valuation.map_add _ _ _).trans (max_le hlu ?_)
      rw [Valuation.map_mul]
      exact mul_le_one' (by rcases eq_or_ne m 0 with rfl | h <;> simp [val_intCast v, *]) hη1
    rwa [Valuation.map_mul, val_intCast v hr0.ne', one_mul] at h2
  -- the power of `t` in `H`
  obtain ⟨kH, ht, hht, rfl⟩ := WfDvdMonoid.max_power_factor hH hXp
  have hkH : (kH : ℤ) ≤ μ := by exact_mod_cast hμ1 kH (dvd_mul_right _ _)
  set f := alg fa / alg fq with hf
  have hfq0 : alg fq ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hfq
  have hGZ : alg (X ^ kH * ht) * G = alg (X ^ kH * ht) * Z * (logDeriv Z + f) := by
    rw [← hZG, logDeriv]; field_simp
  rw [hGZ, Valuation.map_mul, Valuation.map_mul, val_poly v X hv r hr hcomap kH hht, hm,
    ← exp_add] at hHG
  -- if `Z′/Z + f` is not in the maximal ideal, the power of `t` in `H` suffices
  rcases le_or_gt 1 (v.valuation L (logDeriv Z + f)) with hS | hS
  · have : exp (-(kH * r) + -m) ≤ 1 :=
      (le_mul_of_one_le_right' hS).trans hHG
    rw [← exp_zero, exp_le_exp] at this
    nlinarith
  -- otherwise `t ∤ fq`
  have hX : ¬ X ∣ fq := by
    intro hdv
    obtain ⟨kq, qt, hqt, rfl⟩ := WfDvdMonoid.max_power_factor hfq hXp
    have hk : kq ≠ 0 := by
      rintro rfl; simp only [pow_zero, one_mul] at hdv; exact hqt hdv
    have hfa : ¬ X ∣ fa := fun h ↦ hXp.not_isUnit (hcop.isUnit_of_dvd' h
      (dvd_mul_of_dvd_left (dvd_pow_self X hk) _))
    have hvf : v.valuation L f = exp (kq * r) := by
      rw [hf, map_div₀, val_poly v X hv r hr hcomap kq hqt, val_poly_unit v X hv hcomap hfa,
        one_div, ← exp_neg, neg_neg]
    have h1 : v.valuation L (logDeriv Z) < v.valuation L f := by
      rw [hvf]; refine hrL.trans_lt ?_; rw [← exp_zero, exp_lt_exp]; positivity
    rw [Valuation.map_add_eq_of_lt_right _ h1, hvf, ← exp_zero, exp_lt_exp] at hS
    have : (0 : ℤ) ≤ kq * r := by positivity
    omega
  -- the residue of `f` at `t`
  have hq0 : fq.coeff 0 ≠ 0 := fun h ↦ hX (X_dvd_iff.2 h)
  set f0 := fa.coeff 0 / fq.coeff 0 with hf0
  have hff : v.valuation L (f - alg (C f0)) < 1 := by
    have hdv : X ∣ fa - C f0 * fq := by
      rw [X_dvd_iff, coeff_sub, coeff_C_mul, hf0, div_mul_cancel₀ _ hq0, sub_self]
    have : f - alg (C f0) = alg (fa - C f0 * fq) / alg fq := by
      rw [hf, map_sub, map_mul]; field_simp
    rw [this, map_div₀, val_poly_unit v X hv hcomap hX, div_one]
    exact (v.valuation_lt_one_iff_mem (K := L) _).2 ((hcomap _).2 hdv)
  have hE : v.valuation L (logDeriv u + alg (C (m * η + r * f0))) < 1 := by
    have : logDeriv u + alg (C (m * η + r * f0)) =
        r * (logDeriv Z + f) - r * (f - alg (C f0)) := by
      rw [hlog]; simp only [map_add, map_mul, map_intCast]; ring
    rw [this]
    refine Valuation.map_sub_lt _ ?_ ?_ <;>
      rw [Valuation.map_mul, val_intCast v hr0.ne', one_mul] <;> assumption
  obtain ⟨d, hd, y, hy, hrel⟩ := res_logDeriv_rel η hD v hv r hr0 hr hu _ hE
  have hdr : (d : ℤ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hd.ne') hr0.ne'
  obtain ⟨x, hx, hratio⟩ := logDerivRel_ratio η hη f0 res (hres hX) (d * r) (d * m) hdr y hy
    (by push_cast; linear_combination -hrel)
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr0
  have hmq : (m : ℚ) < 0 := by exact_mod_cast hm0
  have hratio' : x.2.1.headD 0 / (x.1 : ℚ) = m / r := by
    rw [hratio]; push_cast; field_simp
  have := hμ2 x hx (by rw [hratio']; exact div_neg_of_neg_of_pos hmq hrq)
  rw [hratio', ← neg_div, div_lt_iff₀ hrq] at this
  have : (-m : ℚ) < (μ * r : ℤ) := by push_cast; linarith
  have : -m < μ * r := by exact_mod_cast this
  linarith

end VerifiedRisch.R2
