import VerifiedRisch.R2TraceRel

/-!
# Reading the trace relation at `X = 0` to first and second order
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Coeff

variable {K : Type*} [Field K] [Differential K] {w : K[X]}

lemma coeff_implicitDeriv_of_dvd (hw : X ^ 2 ∣ w) (p : K[X]) {i : ℕ} (hi : i < 2) :
    (implicitDeriv w p).coeff i = (p.coeff i)′ := by
  obtain ⟨r, rfl⟩ := hw
  simp only [implicitDeriv, Derivation.coe_add, Derivation.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, coeff_add, Derivation.coe_restrictScalars]
  rw [mul_assoc, coeff_X_pow_mul', ite_eq_right_iff.2 (fun h ↦ by omega), add_zero]
  exact coeff_mapCoeffs _ _

lemma coeff_one_mul (f g : K[X]) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero,
    Finset.sum_map, Finset.sum_singleton]
  simp

/-- **The relation to first order**: `P(0)′ + d b P(0) = 0`. -/
lemma rel_first (hw : X ^ 2 ∣ w) {s P T g : K[X]} {b : K} {d : ℕ} (hs : s.coeff 0 ≠ 0)
    (hT : T.coeff 0 = d) (h : s * implicitDeriv w P + s * C b * T * P = X ^ (0 + 1) * g * P) :
    (P.coeff 0)′ + d * b * P.coeff 0 = 0 := by
  have := congrArg (coeff · 0) h
  simp only [mul_coeff_zero, coeff_add, coeff_C_zero, zero_add, pow_one, coeff_X_zero, zero_mul,
    hT, coeff_implicitDeriv_of_dvd hw P (by norm_num : 0 < 2)] at this
  apply (mul_right_injective₀ hs)
  simp only [mul_zero]
  linear_combination this

/-- **The relation to second order**: `P(0)′ = 0` and `P(1)′ + d c P(0) = 0`. -/
lemma rel_second (hw : X ^ 2 ∣ w) {s P T g : K[X]} {c : K} {d : ℕ} (hs : s.coeff 0 ≠ 0)
    (hT : T.coeff 0 = d)
    (h : s * implicitDeriv w P + s * (C c * X) * T * P = X ^ (1 + 1) * g * P) :
    (P.coeff 0)′ = 0 ∧ (P.coeff 1)′ + d * c * P.coeff 0 = 0 := by
  have h0 := congrArg (coeff · 0) h
  have h1 := congrArg (coeff · 1) h
  have hD0 := coeff_implicitDeriv_of_dvd hw P (by norm_num : 0 < 2)
  have hD1 := coeff_implicitDeriv_of_dvd hw P (by norm_num : 1 < 2)
  simp only [mul_coeff_zero, coeff_add, coeff_C_zero, coeff_X_zero, mul_zero, zero_mul,
    add_zero, hD0, coeff_X_pow] at h0
  have hp0 : (P.coeff 0)′ = 0 := by
    simp only [show ¬ (0 : ℕ) = 1 + 1 by norm_num, ↓reduceIte, zero_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left hs
  refine ⟨hp0, ?_⟩
  have e1 : (X ^ (1 + 1) * g * P).coeff 1 = 0 := by
    rw [mul_assoc, coeff_X_pow_mul', ite_eq_right_iff.2 (fun h ↦ by omega)]
  have e2 : (s * (C c * X) * T * P).coeff 1 = s.coeff 0 * c * T.coeff 0 * P.coeff 0 := by
    rw [show s * (C c * X) * T * P = X * (C c * s * T * P) by ring, coeff_X_mul]
    simp only [mul_coeff_zero, coeff_C_zero]; ring
  simp only [coeff_add, coeff_one_mul s, hD0, hD1, hp0, e1, e2, hT] at h1
  apply (mul_right_injective₀ hs)
  simp only [mul_zero]
  linear_combination h1

end Coeff

end VerifiedRisch.R2

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  [IsDedekindDomain (integralClosure K[X] F)] [IsFractionRing (integralClosure K[X] F) F]
  [Differential K] [CharZero K] [Differential F] [Module.Finite K[X] (integralClosure K[X] F)]
  (w : K[X]) (hw : X ^ 2 ∣ w)
  (hD : ∀ p : K[X], (algebraMap K[X] F p)′ = algebraMap K[X] F (implicitDeriv w p))
include hw hD

local notation "BI" => integralClosure K[X] F
local notation "ιB" => algebraMap (integralClosure K[X] F) F
local notation "aX" => algebraMap K[X] (integralClosure K[X] F) X
local notation "alg" => algebraMap K[X] F

/-- **A logarithmic-derivative relation to second order at a place over `X`** (`X² ∣ X′`): if
`u′/u + b + c X` has order `> ord(X)` at `v` for a unit `u` and `b, c ∈ K`, then `n c` is a
derivative in `K` for some integer `n > 0`. -/
theorem deriv_of_rel2 (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {u : F}
    (hu : v.valuation F u = 1) (b c : K)
    (h : v.valuation F (logDeriv u + alg (C b + C c * X)) < v.valuation F (alg X)) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : K, y′ = n * c := by
  obtain ⟨r, hr⟩ := hw
  have hc0 : implicitDeriv w X = X * (X * r) := by rw [implicitDeriv_X, hr]; ring
  have hX1 : v.valuation F (alg X) < 1 := (v.valuation_lt_one_iff_mem (K := F) aX).2 hv
  have hK1 : ∀ a : K, v.valuation F (alg (C a)) ≤ 1 := fun a ↦
    v.valuation_le_one (K := F) (algebraMap K[X] BI (C a))
  have hcX : v.valuation F (alg (C c * X)) ≤ v.valuation F (alg X) := by
    rw [map_mul, Valuation.map_mul]; exact mul_le_of_le_one_left' (hK1 c)
  -- first order
  have h0 : v.valuation F (logDeriv u + alg (C b)) < v.valuation F (alg X) ^ 0 := by
    rw [pow_zero, show logDeriv u + alg (C b) =
      (logDeriv u + alg (C b + C c * X)) - alg (C c * X) by rw [map_add]; ring]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt (h.trans hX1) (hcX.trans_lt hX1))
  obtain ⟨s, P, T, g, d, hs, hP, hd, hT, hrel⟩ :=
    trace_rel_at w hD (X * r) hc0 v hv 0 (C b) hu h0
  have hr1 := rel_first ⟨r, hr⟩ hs hT hrel
  -- twist `u` by `1/P(0)` to remove `b`
  set p := (P.coeff 0)⁻¹
  have hp : p ≠ 0 := inv_ne_zero hP
  have hpd : p′ = d * b * p := by
    rw [Derivation.leibniz_inv, show (P.coeff 0)′ = -(d * b * P.coeff 0) by
      linear_combination hr1]
    simp only [smul_eq_mul, p]; field_simp
  have hp0u : v.valuation F (alg (C p)) = 1 := by
    have h1 : alg (C p) * alg (C p⁻¹) = 1 := by
      rw [← map_mul, ← C_mul, mul_inv_cancel₀ hp, C_1, map_one]
    refine le_antisymm (hK1 _) ?_
    have := congrArg (v.valuation F) h1
    rw [Valuation.map_mul, map_one] at this
    rw [← this]; exact mul_le_of_le_one_right' (hK1 _)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hp0' : alg (C p) ≠ 0 := by intro h0; rw [h0, map_zero] at hp0u; exact zero_ne_one hp0u
  set u1 := u ^ d * alg (C p)
  have hu1 : v.valuation F u1 = 1 := by rw [Valuation.map_mul, map_pow, hu, hp0u, one_pow, one_mul]
  have hlog : logDeriv u1 + alg (C (d * c) * X) =
      (d : F) * (logDeriv u + alg (C b + C c * X)) := by
    have hlp : logDeriv (alg (C p)) = (d : F) * alg (C b) := by
      rw [logDeriv, hD, implicitDeriv_C, div_eq_iff hp0', hpd]
      simp only [map_mul, map_natCast]
    rw [logDeriv_mul _ _ (pow_ne_zero _ hu0) hp0', logDeriv_pow, hlp]
    simp only [map_mul, map_add, map_natCast]; ring
  have h1 : v.valuation F (logDeriv u1 + alg (C (d * c) * X)) < v.valuation F (alg X) ^ 1 := by
    rw [hlog, pow_one, Valuation.map_mul]
    refine (mul_le_of_le_one_left' ?_).trans_lt h
    have : (d : F) = alg (C (d : K)) := by simp
    rw [this]; exact hK1 _
  obtain ⟨s2, P2, T2, g2, d2, hs2, hP2, hd2, hT2, hrel2⟩ :=
    trace_rel_at w hD (X * r) hc0 v hv 1 (C (d * c) * X) hu1 h1
  obtain ⟨hq0, hq1⟩ := rel_second ⟨r, hr⟩ hs2 hT2 hrel2
  refine ⟨d2 * d, Nat.mul_pos hd2 hd, -(P2.coeff 1 / P2.coeff 0), ?_⟩
  rw [Derivation.map_neg, Derivation.leibniz_div_const _ _ _ hq0, smul_eq_mul,
    show (P2.coeff 1)′ = -(d2 * (d * c) * P2.coeff 0) by linear_combination hq1]
  field_simp
  push_cast; ring

end VerifiedRisch.R2
