import VerifiedRisch.R2BoundInf
import VerifiedRisch.R2BoundT

/-!
# The degree bound at infinity, exponential levels

`intInf_exp`: at `t′ = η t`, a solution `Z` of `Z′ + (fa/fq) Z = G` with `t^{-wg} G` integral at
infinity has `t^{-N} Z` integral at infinity, for `N ≥ wg` above the special value `s` of a
relation `n (−f(∞)) = v′/v + n s η`. With `z = 1/t`, infinity is the place over `z` of an
exponential level `z′ = −η z`, so this is `val_mul_le_one_at_t` for the reflected `fa`, `fq`.
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]

local notation "alg" => algebraMap K[X] L
local notation "algI" => algebraMap K[X] (AtInf L)

variable [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]

omit [CharZero K] [Differential K] in
lemma headD_map_neg (l : List ℚ) : (l.map Neg.neg).headD 0 = -(l.headD 0) := by
  cases l <;> simp

/-- **The degree bound at infinity at an exponential level.** -/
theorem intInf_exp (η : K)
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (C η * X) p))
    (hη : ∀ (j : ℤ) (y : K), j ≠ 0 → y ≠ 0 → logDeriv y ≠ j * η)
    {fa fq : K[X]} (hfq : fq ≠ 0) (res : Option (ℤ × List ℚ × K))
    (hres : fa.natDegree ≤ fq.natDegree →
      LogDerivRelSpec (-(fa.coeff fq.natDegree / fq.leadingCoeff)) [η] res)
    (wg N : ℕ) (hwg : wg ≤ N)
    (hN : ∀ x, res = some x → 0 < x.2.1.headD 0 / (x.1 : ℚ) → x.2.1.headD 0 / (x.1 : ℚ) < N)
    {Z G : L} (hZG : Z′ + alg fa / alg fq * Z = G) (hG : IntInf K L (zMap K L X ^ wg * G)) :
    IntInf K L (zMap K L X ^ N * Z) := by
  set d := max fa.natDegree fq.natDegree with hd
  have hfa0 : (reflect d fa).coeff 0 = fa.coeff d := by simp [coeff_reflect]
  have hfq0 : (reflect d fq).coeff 0 = fq.coeff d := by simp [coeff_reflect]
  have hfq' : reflect d fq ≠ 0 := fun h ↦ hfq (reflect_eq_zero_iff.1 h)
  have hdiv : alg fa / alg fq = zMap K L (reflect d fa) / zMap K L (reflect d fq) := by
    rw [← zMap_reflect d fa (le_max_left _ _), ← zMap_reflect d fq (le_max_right _ _)]
    exact mul_div_mul_right _ _ (pow_ne_zero _ tE_ne_zero)
  apply intInf_of_val
  intro v hv
  have hηi : ∀ (j : ℤ) (y : K), j ≠ 0 → y ≠ 0 → logDeriv y ≠ j * -η := fun j y hj hy h ↦
    hη (-j) y (neg_ne_zero.2 hj) hy (by rw [h]; push_cast; ring)
  have hcop : X ∣ reflect d fq → ¬ X ∣ reflect d fa := by
    intro h1 h2
    rw [X_dvd_iff, hfq0] at h1
    rw [X_dvd_iff, hfa0] at h2
    rcases max_choice fa.natDegree fq.natDegree with hm | hm
    · rw [← hd] at hm
      rw [hm] at h2
      have hfa : fa = 0 := leadingCoeff_eq_zero.1 h2
      have hdq : d = fq.natDegree := by rw [hd, hfa, natDegree_zero, max_eq_right (Nat.zero_le _)]
      rw [hdq] at h1
      exact hfq (leadingCoeff_eq_zero.1 h1)
    · rw [← hd] at hm
      rw [hm] at h1
      exact hfq (leadingCoeff_eq_zero.1 h1)
  have hres' : ¬ X ∣ reflect d fq → LogDerivRelSpec
      (-((reflect d fa).coeff 0 / (reflect d fq).coeff 0)) [-η]
      (res.map fun x ↦ (x.1, x.2.1.map Neg.neg, x.2.2)) := by
    intro h
    rw [X_dvd_iff, hfq0] at h
    have hdq : d = fq.natDegree := le_antisymm (le_natDegree_of_ne_zero h) (le_max_right _ _)
    have hle : fa.natDegree ≤ fq.natDegree := hdq ▸ le_max_left _ _
    rw [hfa0, hfq0, hdq]
    exact logDerivRelSpec_neg (hres hle)
  have hHG : v.valuation (AtInf L) (algI (X ^ wg) * toInf G) ≤ 1 := by
    have := val_le_one_of_intInf hG v hv
    rwa [map_pow]
  have hZG' : (toInf Z)′ + algI (reflect d fa) / algI (reflect d fq) * toInf Z = toInf G := by
    show Z′ + zMap K L (reflect d fa) / zMap K L (reflect d fq) * Z = G
    rw [← hdiv]; exact hZG
  have h := val_mul_le_one_at_t (L := AtInf L) (-η) (deriv_atInf_exp η hD) hηi v hv hcop hfq'
    (pow_ne_zero wg X_ne_zero) _ hres' hZG' hHG N
    (fun k hk ↦ (le_of_pow_dvd X_ne_zero (q := 1)
      (fun h ↦ not_isUnit_X (isUnit_of_dvd_one h)) (by rwa [mul_one])).trans hwg)
    (fun x hx hneg ↦ ?_)
  · rwa [map_pow] at h
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    simp only [headD_map_neg, neg_div, neg_neg, Left.neg_neg_iff] at hneg ⊢
    exact hN y hy hneg

end VerifiedRisch.R2
