import VerifiedRisch.R2NormBound
import VerifiedRisch.PlaceInfRes
import VerifiedRisch.R2PrimInfExpand

/-!
# The largest order at one place over infinity

`L` is a finite extension of `K(t)`. If `D y` is integral over `K[t]` for some `D ≠ 0` in `K[t]`, and `zᴺ y` has no pole over infinity (`z = 1/t`), then a high order of `y`
at one place over infinity forces `y = 0` (`eq_zero_of_val_le`): compare degrees in the norm of `y`.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))] [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "aX" => algebraMap K[X] (integralClosure K[X] (AtInf L)) X
local notation "alg" => algebraMap K[X] L
local notation "algI" => algebraMap K[X] (AtInf L)

/-- The value of a polynomial in `t` at a place over infinity. -/
lemma val_toInf_alg (v : HeightOneSpectrum BI) (hv : AtZ v) {p : K[X]} (hp : p ≠ 0) :
    v.valuation (AtInf L) (toInf (alg p)) = (v.valuation (AtInf L) (algI X) ^ p.natDegree)⁻¹ := by
  have hr : (reflect p.natDegree p).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.2 hp
  rw [toInf_alg p.natDegree p le_rfl, Valuation.map_mul, val_algI_unit v hv hr, one_mul, map_pow, map_inv₀, inv_pow]

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [FaithfulSMul K[X] F] [Algebra F L] [IsScalarTower K[X] F L]

include F in
/-- **A high order at one place over infinity forces `y = 0`.** -/
theorem eq_zero_of_val_le (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) (hvz : AtZ v) {y : L} {D : K[X]} (hD : D ≠ 0) (hDy : IsIntegral K[X] (alg D * y))
    {N m : ℕ} (hN : ∀ w ∈ placesX (K := K) (F := AtInf L), w.valuation (AtInf L) (algI X ^ N * toInf y) ≤ 1)
    (hm : Module.finrank F L * (N + D.natDegree) < m) (h : v.valuation (AtInf L) (toInf y) ≤ v.valuation (AtInf L) (algI X) ^ m) : y = 0 := by
  by_contra hy
  have hfd : FiniteDimensional F L := finDim_kz (K := K) (F := AtInf L) (Kz := AtInf F)
  set n := Module.finrank F L
  have hX0 : 0 < v.valuation (AtInf L) (algI X) := by rw [zero_lt_iff, Ne, map_eq_zero]; exact algI_X_ne_zero
  have hX1 : v.valuation (AtInf L) (algI X) < 1 := val_X_lt_one v hvz
  -- the norm, read in `t`
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm F hDy)
  have hp' : algebraMap K[X] F p = algebraMap K[X] F D ^ n * Algebra.norm F y := by
    rw [hp, map_mul, IsScalarTower.algebraMap_apply K[X] F L, Algebra.norm_algebraMap]
  have hD0 : algebraMap K[X] F D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective K[X] F)).2 hD
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp'
    exact mul_ne_zero (pow_ne_zero _ hD0) (Algebra.norm_ne_zero_iff.2 hy) hp'.symm
  -- the norm, read in `1/t`
  obtain ⟨s, g, hs, hg⟩ := norm_of_val_le (Kz := AtInf F) (K := K) (F := AtInf L) v hv (y := algI X ^ N * toInf y) hN m (by
    rw [Valuation.map_mul, map_pow]; exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le hX1.le)).trans h)
  have h1 : Algebra.norm (AtInf F) (algI X ^ N * toInf y) = algebraMap K[X] (AtInf F) X ^ (N * n) * toInf (Algebra.norm F y) := by
    rw [map_mul, map_pow, IsScalarTower.algebraMap_apply K[X] (AtInf F) (AtInf L), Algebra.norm_algebraMap, ← pow_mul, mul_comm _ N]
    rfl
  have h2 := congrArg (algebraMap F L) hp'
  rw [h1] at hg
  have h3 := congrArg (algebraMap (AtInf F) (AtInf L)) hg
  rw [map_mul (algebraMap F L), map_pow, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h2
  simp only [map_mul (algebraMap (AtInf F) (AtInf L)), map_pow (algebraMap (AtInf F) (AtInf L)), ← IsScalarTower.algebraMap_apply] at h3
  set ν := algebraMap (AtInf F) (AtInf L) (toInf (Algebra.norm F y))
  have h4 := congrArg (v.valuation (AtInf L)) (show toInf (alg p) = toInf (alg D) ^ n * ν from h2)
  have h5 := congrArg (v.valuation (AtInf L)) h3
  rw [val_toInf_alg v hvz hp0, Valuation.map_mul, map_pow, val_toInf_alg v hvz hD] at h4
  rw [Valuation.map_mul, val_algI_unit v hvz hs, one_mul, Valuation.map_mul, map_pow, map_mul, map_pow, Valuation.map_mul, map_pow] at h5
  set x := v.valuation (AtInf L) (algI X)
  have h6 : x ^ (N * n + D.natDegree * n) ≤ x ^ m * x ^ p.natDegree := by
    have hx : x ≠ 0 := hX0.ne'
    have e : x ^ (N * n + D.natDegree * n) = x ^ m * v.valuation (AtInf L) (algI g) * x ^ p.natDegree := by
      have h9 : v.valuation (AtInf L) ν = (x ^ p.natDegree)⁻¹ * (x ^ D.natDegree) ^ n := by
        rw [h4, inv_pow, mul_comm _ (v.valuation (AtInf L) ν), mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hx)), mul_one]
      rw [← h5, h9, pow_add, pow_mul x D.natDegree, mul_assoc, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hx), one_mul]
    rw [e, mul_right_comm]
    exact mul_le_of_le_one_right' (val_algI_le v g)
  have h7 : x ^ (N * n + D.natDegree * n) ≤ x ^ m := h6.trans (mul_le_of_le_one_right' (pow_le_one₀ zero_le hX1.le))
  have h8 := (pow_le_pow_iff_right_of_lt_one₀ hX0 hX1).1 h7
  nlinarith

end VerifiedRisch.R2
