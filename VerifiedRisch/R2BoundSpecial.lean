import VerifiedRisch.R2BoundPlace

/-!
# Seidenberg at a special place

At a place `v` over `p₀` with `p₀ ∣ p₀′` (the place `t` of an exponential level), the derivation
`D` itself satisfies Seidenberg's local hypotheses with `z = p₀`, so `place_special`: `D` maps the
valuation ring of `v` into itself. `logDeriv_special`: `r y′/y − m p₀′/p₀` is the logarithmic
derivative of a unit. `deriv_lt_one_special`: `D` maps the maximal ideal into itself.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open Seid

variable {K : Type*} [Field K] [Differential K] {L : Type*} [Field L] [Algebra K[X] L]
  [Differential L] [FaithfulSMul K[X] L]

attribute [local instance] algKL towerKL

local notation "BF" => integralClosure K[X] L
local notation "ιBF" => algebraMap (integralClosure K[X] L) L
local notation "alg" => algebraMap K[X] L

variable (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
include hD

/-- **Seidenberg at a special place.** At a place `v` over `p₀` with `p₀ ∣ p₀′` (as `t` at an
exponential level), the derivation itself maps the valuation ring of `v` into itself. -/
theorem place_special [CharZero K] [IsDedekindDomain BF] [Module.Finite K[X] BF]
    [IsFractionRing BF L] (p0 : K[X]) (hp0 : p0 ≠ 0) (hsp : p0 ∣ implicitDeriv w p0)
    (v : HeightOneSpectrum BF)
    (hv : algebraMap K[X] BF p0 ∈ v.asIdeal) (x : L) (hx : v.valuation L x ≤ 1) :
    v.valuation L x′ ≤ 1 := by
  have hinj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have : CharZero L := charZero_of_injective_algebraMap hinj
  have hmax := v.isMaximal
  obtain ⟨d, hd0, hd⟩ := exists_den_fin w hD
  have hres : Module.Finite K (BF ⧸ v.asIdeal) := finite_res w hD p0 hp0 v.asIdeal hv
  obtain ⟨α, g, hgα, hg', hgen⟩ := exists_res_gen (k := K) v.asIdeal
  have hev : ∀ p : K[X], (p.map (algebraMap K L)).eval (ιBF α) = ιBF (aeval α p) :=
    fun p ↦ by rw [eval_map_algebraMap, aeval_algebraMap_apply]
  set K0 := (algebraMap K L).fieldRange
  have hK0 : ∀ p : K[X], ∀ i, (p.map (algebraMap K L)).coeff i ∈ K0 := fun p i ↦ by
    rw [coeff_map]; exact ⟨_, rfl⟩
  set z : BF := algebraMap K[X] BF p0
  have hz0 : z ≠ 0 := fun h ↦ hp0 (FaithfulSMul.algebraMap_injective K[X] L (by
    have := congrArg ιBF h; rw [map_zero] at this; rw [map_zero]; exact this))
  obtain ⟨c0, hc0⟩ := hsp
  set c : BF := algebraMap K[X] BF c0
  have hzc : (ιBF z)′ = ιBF z * ιBF c := by
    show (alg p0)′ = alg p0 * alg c0
    rw [hD, hc0, map_mul]
  have hKd : ∀ a : K, (algebraMap K L a)′ = ιBF (algebraMap K[X] BF (C a′)) := fun a ↦
    (hD (C a)).trans (by rw [implicitDeriv_C]; rfl)
  refine val_deriv_le_one v K0 ?_ ?_ hv hz0 hzc (d := d) hd0 hd
    (g := g.map (algebraMap K L)) (hK0 g) ⟨_, hgα, hev g⟩ ⟨_, hg', by rw [derivative_map, hev]⟩
    (fun b ↦ ?_) x hx
  · rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap K BF a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    rw [hKd]; exact v.valuation_le_one (K := L) _
  · obtain ⟨h, hh⟩ := hgen b
    exact ⟨_, hK0 h, _, hh, by rw [hev, ← map_add, add_sub_cancel]⟩

variable [CharZero K] [IsDedekindDomain (integralClosure K[X] L)]
  [Module.Finite K[X] (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  (p0 : K[X]) (hp0 : p0 ≠ 0) (c0 : K[X]) (hc0 : implicitDeriv w p0 = p0 * c0)
  (v : HeightOneSpectrum (integralClosure K[X] L))
  (hv : algebraMap K[X] (integralClosure K[X] L) p0 ∈ v.asIdeal)
  (r : ℤ) (hr : v.valuation L (algebraMap K[X] L p0) = exp (-r))
include hp0 hc0 hv hr

/-- **The logarithmic derivative at a special place**: `r y′/y − m c₀` (with `p₀′ = p₀ c₀`) is
the logarithmic derivative of the unit `yʳ p₀⁻ᵐ`, so it is integral at `v`. -/
theorem logDeriv_special {y : L} (hy0 : y ≠ 0) (m : ℤ) (hm : v.valuation L y = exp (-m)) :
    ∃ u : L, u ≠ 0 ∧ v.valuation L u = 1 ∧
      logDeriv u = r * logDeriv y - m * alg c0 ∧ v.valuation L (logDeriv u) ≤ 1 := by
  have hp0' : alg p0 ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hp0
  set u := y ^ r * (alg p0) ^ (-m)
  have hu0 : u ≠ 0 := mul_ne_zero (zpow_ne_zero _ hy0) (zpow_ne_zero _ hp0')
  have hvu : v.valuation L u = 1 := by
    rw [Valuation.map_mul, map_zpow₀, map_zpow₀, hm, hr, ← exp_zsmul, ← exp_zsmul, ← exp_add,
      ← exp_zero]
    congr 1; simp only [smul_eq_mul]; ring
  have hlog : logDeriv u = r * logDeriv y - m * alg c0 := by
    have hl : logDeriv (alg p0) = alg c0 := by
      rw [logDeriv, hD, hc0, map_mul, mul_div_cancel_left₀ _ hp0']
    rw [logDeriv_mul _ _ (zpow_ne_zero _ hy0) (zpow_ne_zero _ hp0'), logDeriv_zpow' hy0,
      logDeriv_zpow' hp0', hl]
    push_cast; ring
  refine ⟨u, hu0, hvu, hlog, ?_⟩
  rw [logDeriv, map_div₀, hvu, div_one]
  exact place_special w hD p0 hp0 ⟨c0, hc0⟩ v hv u hvu.le

/-- **At a special place the derivation keeps the maximal ideal.** -/
theorem deriv_lt_one_special (hr0 : 0 < r) {x : L} (hx : v.valuation L x < 1) :
    v.valuation L x′ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hne : v.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v.valuation L x = exp (-m) :=
    ⟨-(log (v.valuation L x)), by rw [neg_neg, exp_log hne]⟩
  obtain ⟨u, -, -, hlog, hle⟩ := logDeriv_special w hD p0 hp0 c0 hc0 v hv r hr hx0 m hm
  have hc : v.valuation L (alg c0) ≤ 1 := v.valuation_le_one (K := L) (algebraMap K[X] BF c0)
  have h1 : v.valuation L (r * logDeriv x) ≤ 1 := by
    have : (r : L) * logDeriv x = logDeriv u + m * alg c0 := by rw [hlog]; ring
    rw [this]
    refine (Valuation.map_add _ _ _).trans (max_le hle ?_)
    rw [Valuation.map_mul]
    exact mul_le_one' (v.valuation_le_one (K := L) (algebraMap ℤ BF m) |>.trans_eq'
      (by simp)) hc
  rw [Valuation.map_mul, val_intCast v hr0.ne', one_mul] at h1
  have : x′ = x * logDeriv x := by rw [logDeriv]; field_simp
  rw [this, Valuation.map_mul]
  exact mul_lt_one_of_lt_of_le hx h1

end VerifiedRisch.R2
