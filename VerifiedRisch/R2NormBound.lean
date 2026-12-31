import VerifiedRisch.R2TraceRel
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# Elements of high order at one place over `X`

`BI` is the integral closure of `K[X]` in a finite extension `F` of `K(X)`. An element `y` without poles over `X` whose order at one place `v` over `X` is at
least that of `Xᵐ` has a norm over `K(X)` divisible by `Xᵐ` at `0` (`norm_of_val_le`).
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {F : Type*} [Field F] [Differential F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  [IsDedekindDomain (integralClosure K[X] F)] [IsFractionRing (integralClosure K[X] F) F] [Module.Finite K[X] (integralClosure K[X] F)]
  {Kz : Type*} [Field Kz] [Algebra K[X] Kz] [IsFractionRing K[X] Kz] [Algebra Kz F] [IsScalarTower K[X] Kz F]

local notation "BI" => integralClosure K[X] F
local notation "ιB" => algebraMap (integralClosure K[X] F) F
local notation "aX" => algebraMap K[X] (integralClosure K[X] F) X
local notation "alg" => algebraMap K[X] F
local notation "ι" => algebraMap K[X] Kz

/-- The norm of an element of a place over `X` vanishes at `0`. -/
lemma X_dvd_norm (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {x : BI} (hx : x ∈ v.asIdeal) : X ∣ Algebra.norm K[X] x :=
  (mem_iff_X_dvd v hv _).1 (Ideal.spanNorm_le_comap K[X] v.asIdeal (Ideal.norm_mem_spanNorm K[X] x hx))

/-- The norm of an element without poles over `X` has no pole over `X`. -/
lemma norm_val_le_one {Y : F} (hY : ∀ w' ∈ placesX (K := K) (F := F), w'.valuation F Y ≤ 1) :
    ∃ s g : K[X], s.coeff 0 ≠ 0 ∧ ι s * Algebra.norm Kz Y = ι g := by
  obtain ⟨s, b, hs, hb⟩ := exists_clear_X hY
  have h := congrArg (Algebra.norm Kz) hb
  rw [map_mul, IsScalarTower.algebraMap_apply K[X] Kz F, Algebra.norm_algebraMap, show Algebra.norm Kz (ιB b) = _ from norm_BI b,
    ← map_pow] at h
  exact ⟨_, _, by rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]; exact pow_ne_zero _ hs, h⟩

/-- **An element of high order at one place over `X`**, without poles over `X`: its norm is divisible by `Xᵐ` at `0`. -/
theorem norm_of_val_le (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {y : F} (hy : ∀ w' ∈ placesX (K := K) (F := F), w'.valuation F y ≤ 1)
    (m : ℕ) (h : v.valuation F y ≤ v.valuation F (alg X) ^ m) :
    ∃ s g : K[X], s.coeff 0 ≠ 0 ∧ ι s * Algebra.norm Kz y = ι (X ^ m * g) := by
  -- `V` has the order of `X` at `v` and is a unit at the other places
  obtain ⟨e, he⟩ := exists_val_X (F := F) v
  obtain ⟨V, hVv, hVw⟩ := exists_crt (K := K) (F := F) v (fun _ ↦ e + 1) aX 1
  have hV : v.valuation F (ιB V) = v.valuation F (alg X) := by
    have h1 := val_le_of_mem_pow (F := F) v hVv
    rw [show ιB V = ιB aX + ιB (V - aX) by rw [map_sub]; ring, Valuation.map_add_eq_of_lt_left]
    · rfl
    · refine h1.trans_lt ?_
      rw [he, exp_lt_exp]; simp
  have hV' : ∀ w' ∈ placesX (K := K) (F := F), w' ≠ v → w'.valuation F (ιB V) = 1 := fun w' hw' hne ↦ by
    have h1 := val_le_of_mem_pow (F := F) w' (hVw w' hw' hne)
    rw [show ιB V = 1 + ιB (V - 1) by rw [map_sub, map_one]; ring, Valuation.map_add_eq_of_lt_left, map_one]
    rw [map_one]
    refine h1.trans_lt ?_
    rw [← exp_zero, exp_lt_exp]; push_cast; omega
  have hX0 : 0 < v.valuation F (alg X) := by
    rw [zero_lt_iff, Ne, map_eq_zero, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] F)]; exact X_ne_zero
  have hV0 : ιB V ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hV; exact hX0.ne hV
  obtain ⟨s, g, hs, hg⟩ := norm_val_le_one (Kz := Kz) (K := K) (F := F) (Y := y / ιB V ^ m) fun w' hw' ↦ by
    rw [map_div₀, map_pow]
    by_cases hw : w' = v
    · rw [hw, hV]; exact (div_le_one₀ (pow_pos hX0 m)).2 h
    · rw [hV' w' hw' hw, one_pow, div_one]; exact hy w' hw'
  have hVX : V ∈ v.asIdeal := by
    rw [← v.valuation_lt_one_iff_mem (K := F)]; exact hV.trans_lt ((v.valuation_lt_one_iff_mem (K := F) aX).2 hv)
  obtain ⟨g', hg'⟩ := X_dvd_norm v hv hVX
  refine ⟨s, g' ^ m * g, hs, ?_⟩
  have h1 : y = ιB V ^ m * (y / ιB V ^ m) := by field_simp
  conv_lhs => rw [h1, map_mul, map_pow, show Algebra.norm Kz (ιB V) = _ from norm_BI V, hg']
  rw [mul_left_comm, hg]
  simp only [map_mul, map_pow]; ring

end VerifiedRisch.R2
