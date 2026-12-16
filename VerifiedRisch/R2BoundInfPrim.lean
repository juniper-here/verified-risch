import VerifiedRisch.R2PrimInfExpand

/-!
# The degree bound at infinity, primitive levels

At a primitive level `t′ = η`, a solution `Z` of `Z′ + (fa/fq) Z = G` (`fq` monic) with
`t^{-wg} G` integral at infinity has `t^{-N} Z` integral at infinity, for `N ≥ wg + 1` and
`N ≥ −r` whenever `a = r η − v′` with `r ∈ ℚ`, `v ∈ K`, where `a` is the coefficient of `t⁻¹` in
`fa/fq` at infinity (Bronstein 1990, Prop. 3.5).

Proof (`intInf_prim`): with `z = 1/t`, `z′ = −η z²`. At a place over `z` with `ord(z) = e`,
suppose `ord(Z) = −k < −eN`. Then `u = Z^e z^k` is a unit with
`u′/u = e (G/Z − fa/fq) − k η z`, and `ord(G/Z) > e`. A polynomial part of positive degree in
`fa/fq` is a pole that nothing else cancels. Otherwise `u′/u + e f₀ + (e a + k η) z` has order
`> e`, so `n (e a + k η)` is a derivative in `K` for some `n > 0` (`deriv_of_rel2`, by traces
down to `K[X]`): `a = (−k/e) η − w′`, and the hypothesis gives `k ≤ eN`.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]
  [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]
  [Module.Finite K[X] (integralClosure K[X] (AtInf L))]

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "alg" => algebraMap K[X] L
local notation "algI" => algebraMap K[X] (AtInf L)

omit [Differential K] [Differential L] [Module.Finite K[X] BI] in
lemma val_natCast_le_atInf (v : HeightOneSpectrum BI) (n : ℕ) :
    v.valuation (AtInf L) (n : AtInf L) ≤ 1 := by
  have : (n : AtInf L) = algI (C (n : K)) := by simp
  rw [this]; exact val_algI_le v _

omit [Differential K] [Differential L] [Module.Finite K[X] BI] in
lemma val_natCast_atInf (v : HeightOneSpectrum BI) (hv : AtZ v) {n : ℕ} (hn : n ≠ 0) :
    v.valuation (AtInf L) (n : AtInf L) = 1 := by
  have : (n : AtInf L) = algI (C (n : K)) := by simp
  rw [this]; exact val_algI_unit v hv (by simpa using hn)

/-- **The degree bound at infinity at a primitive level** (Bronstein 1990, Prop. 3.5). -/
theorem intInf_prim (η : K)
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (C η) p))
    {fa fq : K[X]} (hfq : fq.Monic) (wg N : ℕ) (hN : wg + 1 ≤ N)
    (hc : ∀ (r : ℚ) (v : K), coefM1Inf K fa fq = (r : K) * η - v′ → -r ≤ N)
    {Z G : L} (hZG : Z′ + alg fa / alg fq * Z = G)
    (hG : IntInf K L (zMap K L X ^ wg * G)) : IntInf K L (zMap K L X ^ N * Z) := by
  apply intInf_of_val
  intro v hv
  have hvX : algebraMap K[X] BI X ∈ v.asIdeal := (hv X).2 dvd_rfl
  have hz0 : algI X ≠ 0 := algI_X_ne_zero
  have hz1 := val_X_lt_one v hv
  obtain ⟨e, he⟩ := exists_val_X (K := K) (F := AtInf L) v
  change v.valuation (AtInf L) (algI X) = exp (-(e : ℤ)) at he
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, neg_zero, exp_zero] at he; exact hz1.ne he
  have hGv := val_le_one_of_intInf hG v hv
  change v.valuation (AtInf L) (algI X ^ wg * toInf G) ≤ 1 at hGv
  by_contra hcon
  rw [not_le] at hcon
  change 1 < v.valuation (AtInf L) (algI X ^ N * toInf Z) at hcon
  have hZ0 : toInf Z ≠ 0 := by
    rintro h; rw [h, mul_zero, map_zero] at hcon; exact not_lt_of_ge zero_le_one hcon
  set Zi := toInf Z
  set Gi := toInf G
  set k := log (v.valuation (AtInf L) Zi)
  have hZv : v.valuation (AtInf L) Zi = exp k := (exp_log (by simpa using hZ0)).symm
  rw [Valuation.map_mul, map_pow, he, hZv, ← exp_nsmul, ← exp_add, ← exp_zero,
    exp_lt_exp, nsmul_eq_mul] at hcon
  have hNe : (e : ℤ) * (wg + 1) ≤ e * N := by
    exact_mod_cast Nat.mul_le_mul_left e hN
  -- `ν(G/Z) < ν(z)`
  have hGZ : v.valuation (AtInf L) (Gi / Zi) < v.valuation (AtInf L) (algI X) := by
    rcases eq_or_ne Gi 0 with hG0 | hG0
    · rw [hG0, zero_div, map_zero, zero_lt_iff, Ne, map_eq_zero]; exact hz0
    set g := log (v.valuation (AtInf L) Gi)
    have hGv' : v.valuation (AtInf L) Gi = exp g := (exp_log (by simpa using hG0)).symm
    rw [Valuation.map_mul, map_pow, he, hGv', ← exp_nsmul, ← exp_add, exp_le_one_iff,
      nsmul_eq_mul] at hGv
    rw [map_div₀, hGv', hZv, he, ← exp_sub, exp_lt_exp]
    nlinarith
  -- `u = Z^e z^m` is a unit at `v`
  obtain ⟨m, hmk⟩ : ∃ m : ℕ, (m : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg (by nlinarith)⟩
  set u := Zi ^ e * algI X ^ m
  have hu : v.valuation (AtInf L) u = 1 := by
    rw [Valuation.map_mul, map_pow, map_pow, hZv, he, ← exp_nsmul, ← exp_nsmul, ← exp_add,
      exp_eq_one, nsmul_eq_mul, nsmul_eq_mul, ← hmk]
    ring
  set f := toInf (alg fa / alg fq)
  have hZd : Zi′ = Gi - f * Zi := by
    have : Zi′ + f * Zi = Gi := hZG
    rw [← this]; ring
  have hzd : (algI X)′ = -(algI (C η) * algI X ^ 2) := by
    rw [deriv_atInf_prim η hD, implicitDeriv_X]; simp only [map_mul, map_neg, map_pow, neg_mul]
  have hlog : logDeriv u = (e : AtInf L) * (Gi / Zi) - e * f - m * (algI (C η) * algI X) := by
    rw [logDeriv_mul _ _ (pow_ne_zero _ hZ0) (pow_ne_zero _ hz0), logDeriv_pow, logDeriv_pow]
    simp only [logDeriv, hZd, hzd]
    field_simp; ring
  have hc0w : implicitDeriv (-C η * X ^ 2) X = X * (-C η * X) := by rw [implicitDeriv_X]; ring
  have hlogle : v.valuation (AtInf L) (logDeriv u) ≤ 1 := by
    rw [logDeriv, map_div₀, hu, div_one, ← hu]
    exact val_deriv_le (-C η * X ^ 2) (deriv_atInf_prim η hD) (-C η * X) hc0w v hvX u
  -- `fa / fq = Q + proper part`
  have hq0 : alg fq ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hfq.ne_zero
  set P := toInf (alg (fa %ₘ fq) / alg fq)
  have hf : f = toInf (alg (fa /ₘ fq)) + P := by
    show alg fa / alg fq = alg (fa /ₘ fq) + alg (fa %ₘ fq) / alg fq
    conv_lhs => rw [← modByMonic_add_div fa fq]
    rw [map_add, map_mul]; field_simp; ring
  have hPz : v.valuation (AtInf L) P ≤ v.valuation (AtInf L) (algI X) :=
    val_proper_le v hv (fa := fa) hfq
  by_cases hQ : 1 ≤ (fa /ₘ fq).natDegree
  · -- a pole of `fa/fq` at infinity cannot be cancelled
    have h1 := one_lt_val_pole v hv hQ (L := L)
    have hfv : v.valuation (AtInf L) f = v.valuation (AtInf L) (toInf (alg (fa /ₘ fq))) := by
      rw [hf]; exact Valuation.map_add_eq_of_lt_left _ ((hPz.trans hz1.le).trans_lt h1)
    have hef : (e : AtInf L) * f =
        e * (Gi / Zi) - m * (algI (C η) * algI X) - logDeriv u := by
      rw [hlog]; ring
    have hle : v.valuation (AtInf L) ((e : AtInf L) * f) ≤ 1 := by
      rw [hef]
      refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) hlogle
      · rw [Valuation.map_mul]
        exact mul_le_one' (val_natCast_le_atInf v e) (hGZ.trans hz1).le
      · rw [Valuation.map_mul, Valuation.map_mul]
        exact mul_le_one' (val_natCast_le_atInf v m)
          (mul_le_one' (val_algI_le v _) hz1.le)
    rw [Valuation.map_mul, val_natCast_atInf v hv he0, one_mul, hfv] at hle
    exact not_lt_of_ge hle h1
  -- no pole: the relation at `v` to second order
  have hQ0 : (fa /ₘ fq).natDegree = 0 := by omega
  set f0 := (fa /ₘ fq).coeff 0
  set a := coefM1Inf K fa fq
  have hQp : toInf (alg (fa /ₘ fq)) = algI (C f0) := by
    rw [eq_C_of_natDegree_eq_zero hQ0, algebraMap_atInf, zMap_C]
  have hid : logDeriv u + algI (C ((e : K) * f0) + C ((e : K) * a + m * η) * X) =
      (e : AtInf L) * (Gi / Zi) - e * (P - algI (C a * X)) := by
    rw [hlog, hf, hQp]
    simp only [map_add, map_mul, map_natCast]; ring
  have hPa := val_proper_sub v hv (fa := fa) hfq (L := L)
  have hrel : v.valuation (AtInf L)
      (logDeriv u + algI (C ((e : K) * f0) + C ((e : K) * a + m * η) * X)) <
        v.valuation (AtInf L) (algI X) := by
    rw [hid]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [Valuation.map_mul, val_natCast_atInf v hv he0, one_mul]; exact hGZ
    · rw [Valuation.map_mul, val_natCast_atInf v hv he0, one_mul]
      refine hPa.trans_lt ?_
      rw [pow_two]
      exact mul_lt_of_lt_one_left (by rw [zero_lt_iff, Ne, map_eq_zero]; exact hz0) hz1
  obtain ⟨n, hn, y, hy⟩ := deriv_of_rel2 (F := AtInf L) (-C η * X ^ 2) ⟨-C η, by ring⟩
    (deriv_atInf_prim η hD) v hvX hu _ _ hrel
  have hconst : ((n : K) * e)′ = 0 := by rw [← Nat.cast_mul, Derivation.map_natCast]
  have hne : ((n : K) * e) ≠ 0 := by
    rw [← Nat.cast_mul]; exact_mod_cast Nat.mul_ne_zero hn.ne' he0
  have hr := hc (-(m / e : ℚ)) (-(y / ((n : K) * e))) (by
    rw [Derivation.map_neg, Derivation.leibniz_div_const _ _ _ hconst, hy, smul_eq_mul]
    have he' : (e : K) ≠ 0 := by exact_mod_cast he0
    have hn' : (n : K) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp; ring)
  rw [neg_neg, div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero he0)] at hr
  have hr' : (m : ℤ) ≤ N * e := by exact_mod_cast hr
  nlinarith

end VerifiedRisch.R2
