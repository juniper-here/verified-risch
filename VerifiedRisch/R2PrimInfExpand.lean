import VerifiedRisch.R2Rel2
import VerifiedRisch.R2BoundInf

/-!
# Expansions at infinity at a primitive level

With `z = 1/t`, a primitive level `t′ = η` has `z′ = −η z²` (`deriv_atInf_prim`). At a place over
`z`, `fa/fq` (`fq` monic) is its polynomial part, a pole when of positive degree
(`one_lt_val_pole`), plus a proper part `a z + O(z²)`, with `a = coefM1Inf K fa fq` the
coefficient of `t⁻¹` (`val_proper_sub`).
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

/-- The coefficient of `t⁻¹` in `fa / fq` at infinity, for `fq` monic. -/
noncomputable def coefM1Inf (K : Type*) [Field K] (fa fq : K[X]) : K :=
  (fa %ₘ fq).coeff (fq.natDegree - 1)

variable {K : Type*} [Field K] [Differential K] {L : Type*} [Field L] [Algebra K[X] L]
  [Differential L] [FaithfulSMul K[X] L]

local notation "algI" => algebraMap K[X] (AtInf L)

/-- **A primitive level seen from infinity**: `z = 1/t` has `z′ = −η z²`. -/
lemma deriv_atInf_prim (η : K)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (C η) p))
    (p : K[X]) : (algI p)′ = algI (implicitDeriv (-C η * X ^ 2) p) := by
  have hw : (C η).natDegree ≤ 1 := natDegree_C η ▸ zero_le_one
  have h1 := zMap_deriv (C η) hD p
  have h2 := zInf_deriv (C η) hD hw
  simp only [coeff_C, one_ne_zero, ↓reduceIte, C_0, zero_add] at h2
  rw [algebraMap_atInf, algebraMap_atInf]
  show (zMap K L p)′ = zMap K L _
  rw [h1, h2]
  simp only [implicitDeriv, Derivation.coe_add, Pi.add_apply, Derivation.smul_apply,
    smul_eq_mul, map_add, map_mul, map_neg, map_pow]
  rw [show (Derivation.restrictScalars ℤ derivative') p = derivative p from rfl]
  ring

variable [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "alg" => algebraMap K[X] L

omit [Differential K] [Differential L] in
lemma val_algI_unit (v : HeightOneSpectrum BI) (hv : AtZ v) {q : K[X]} (hq : q.coeff 0 ≠ 0) :
    v.valuation (AtInf L) (algI q) = 1 :=
  (v.valuation_eq_one_iff_notMem (K := AtInf L)).2 fun h ↦ hq (X_dvd_iff.1 ((hv q).1 h))

omit [Differential K] [Differential L] in
lemma val_algI_le (v : HeightOneSpectrum BI) (q : K[X]) : v.valuation (AtInf L) (algI q) ≤ 1 :=
  v.valuation_le_one (K := AtInf L) (algebraMap K[X] BI q)

omit [Differential K] [Differential L] in
/-- `t = 1/z` and a polynomial in `t` in terms of its reflection. -/
lemma toInf_alg (N : ℕ) (p : K[X]) (hp : p.natDegree ≤ N) :
    toInf (alg p) = algI (reflect N p) * (algI X)⁻¹ ^ N := by
  show alg p = zMap K L (reflect N p) * (zMap K L X)⁻¹ ^ N
  rw [zMap_X, Ring.inverse_eq_inv', inv_inv, zMap_reflect N p hp]

omit [Differential K] [Differential L] in
/-- **The proper part of `fa/fq` at infinity is `a z + O(z²)`.** -/
lemma val_proper_sub (v : HeightOneSpectrum BI) (hv : AtZ v) {fa fq : K[X]} (hfq : fq.Monic) :
    v.valuation (AtInf L) (toInf (alg (fa %ₘ fq) / alg fq) - algI (C (coefM1Inf K fa fq) * X)) ≤
      v.valuation (AtInf L) (algI X) ^ 2 := by
  set n := fq.natDegree
  set R := fa %ₘ fq
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h1 : fq = 1 := Polynomial.eq_one_of_monic_natDegree_zero hfq hn
    have hR : R = 0 := by simp [R, h1]
    have ha : coefM1Inf K fa fq = 0 := by simp [coefM1Inf, h1]
    have h0 : toInf (alg R / alg fq) - algI (C (coefM1Inf K fa fq) * X) = 0 := by
      rw [hR, ha, map_zero, zero_div, C_0, zero_mul, map_zero, sub_zero]; rfl
    rw [h0, map_zero]; exact zero_le
  have hRd : R.natDegree ≤ n - 1 := by
    rcases eq_or_ne R 0 with h0 | h0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := natDegree_lt_natDegree h0 (degree_modByMonic_lt fa hfq)
      omega
  set Rr := reflect (n - 1) R
  set Fr := reflect n fq
  have hFr0 : Fr.coeff 0 = 1 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]; exact hfq
  have hRr0 : Rr.coeff 0 = coefM1Inf K fa fq := by
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]; rfl
  obtain ⟨H, hH⟩ : X ∣ Rr - C (coefM1Inf K fa fq) * Fr := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, hRr0, hFr0, mul_one, sub_self]
  have hz0 : algI X ≠ 0 := by
    show zMap K L X ≠ 0
    rw [zMap_X, Ring.inverse_eq_inv']; exact inv_ne_zero tE_ne_zero
  have hFv := val_algI_unit v hv (q := Fr) (by rw [hFr0]; exact one_ne_zero)
  have hF0 : algI Fr ≠ 0 := fun h ↦ by rw [h, map_zero] at hFv; exact zero_ne_one hFv
  have he : toInf (alg R / alg fq) - algI (C (coefM1Inf K fa fq) * X) =
      algI X ^ 2 * algI H / algI Fr := by
    have hR' : toInf (alg R) = algI Rr * (algI X)⁻¹ ^ (n - 1) := toInf_alg (L := L) (n - 1) R hRd
    have hF' := toInf_alg (L := L) n fq le_rfl
    have hF'' : toInf (alg fq) = algI Fr * (algI X)⁻¹ ^ (n - 1) * (algI X)⁻¹ := by
      rw [hF', mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    have hH' := congrArg algI hH
    rw [map_sub, map_mul, map_mul] at hH'
    have hw : (algI X)⁻¹ ^ (n - 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hz0)
    change toInf (alg R) / toInf (alg fq) - _ = _
    rw [hR', hF'', map_mul]
    generalize (algI X)⁻¹ ^ (n - 1) = w at hw ⊢
    field_simp
    linear_combination hH'
  rw [he, map_div₀, Valuation.map_mul, hFv, div_one, map_pow]
  exact mul_le_of_le_one_right' (val_algI_le v H)

omit [Differential K] [Differential L] in
lemma algI_X_ne_zero : algI X ≠ 0 := by
  show zMap K L X ≠ 0
  rw [zMap_X, Ring.inverse_eq_inv']; exact inv_ne_zero tE_ne_zero

omit [Differential K] [Differential L] in
lemma val_X_lt_one (v : HeightOneSpectrum BI) (hv : AtZ v) :
    v.valuation (AtInf L) (algI X) < 1 :=
  (v.valuation_lt_one_iff_mem (K := AtInf L) (algebraMap K[X] BI X)).2 ((hv X).2 dvd_rfl)

omit [Differential K] [Differential L] in
/-- **A polynomial part of positive degree is a pole at every place over `z`.** -/
lemma one_lt_val_pole (v : HeightOneSpectrum BI) (hv : AtZ v) {Q : K[X]} (hQ : 1 ≤ Q.natDegree) :
    1 < v.valuation (AtInf L) (toInf (alg Q)) := by
  have hr : (reflect Q.natDegree Q).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hQ)
  rw [toInf_alg Q.natDegree Q le_rfl, Valuation.map_mul, val_algI_unit v hv hr, one_mul, map_pow,
    map_inv₀]
  have h0 : 0 < v.valuation (AtInf L) (algI X) := by
    rw [zero_lt_iff, Ne, map_eq_zero]; exact algI_X_ne_zero
  exact one_lt_pow₀ ((one_lt_inv₀ h0).2 (val_X_lt_one v hv)) (by omega)

omit [Differential K] [Differential L] in
/-- The proper part of `fa/fq` has order at least one at every place over `z`. -/
lemma val_proper_le (v : HeightOneSpectrum BI) (hv : AtZ v) {fa fq : K[X]} (hfq : fq.Monic) :
    v.valuation (AtInf L) (toInf (alg (fa %ₘ fq) / alg fq)) ≤ v.valuation (AtInf L) (algI X) := by
  have hz1 := val_X_lt_one v hv
  have h1 := val_proper_sub v hv (fa := fa) hfq (L := L)
  rw [← sub_add_cancel (toInf (alg (fa %ₘ fq) / alg fq)) (algI (C (coefM1Inf K fa fq) * X))]
  refine Valuation.map_add_le _ (h1.trans ?_) ?_
  · rw [pow_two]; exact mul_le_of_le_one_left' hz1.le
  · rw [map_mul, Valuation.map_mul]; exact mul_le_of_le_one_left' (val_algI_le v _)

end VerifiedRisch.R2
