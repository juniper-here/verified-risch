import VerifiedRisch.R2BoundSpecial
import VerifiedRisch.ResDeriv
import RischTragerBronstein.Elementary.TraceDeriv

/-!
# The residue field at the place `t` of an exponential level

`resBF_surj`: `BF → k_v` is onto. `res_logDeriv_rel`: if `u′/u + a ∈ 𝔪_v` for a unit `u` and
`a ∈ K`, then `y′/y + d a = 0` in `K` (`d` the residue degree, `y` the norm of the residue of
`u`), using the residue derivation (`ResDeriv`) and RTB's `trace_logDeriv`.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open Res

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]

attribute [local instance] algKL towerKL

local notation "BF" => integralClosure K[X] L
local notation "ιBF" => algebraMap (integralClosure K[X] L) L
local notation "alg" => algebraMap K[X] L

variable [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]

/-- The residue map from `BF`. -/
noncomputable def resBF (v : HeightOneSpectrum (integralClosure K[X] L)) :
    integralClosure K[X] L →+* ResF (v.valuation L) :=
  (IsLocalRing.residue _).comp
    (RingHom.codRestrict ιBF (v.valuation L).valuationSubring
      fun b ↦ v.valuation_le_one (K := L) b)

lemma resBF_surj (v : HeightOneSpectrum (integralClosure K[X] L)) :
    Function.Surjective (resBF v) := by
  intro q
  obtain ⟨⟨a, ha⟩, rfl⟩ := residue_surj (v.valuation L) q
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer a ha
  have := v.isMaximal
  have hd' : Ideal.Quotient.mk v.asIdeal d ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨e', he'⟩ := Ideal.Quotient.exists_inv hd'
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e'
  have hde : 1 - d * e ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, he', sub_self]
  refine ⟨n * e, ?_⟩
  rw [eq_comm, ← sub_eq_zero]
  change IsLocalRing.residue (v.valuation L).valuationSubring ⟨a, ha⟩ -
    IsLocalRing.residue (v.valuation L).valuationSubring
      ⟨ιBF (n * e), v.valuation_le_one (K := L) _⟩ = 0
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, mem_max_iff]
  have : a - ιBF (n * e) = a * ιBF (1 - d * e) := by
    simp only [map_mul, map_sub, map_one] at hnd ⊢
    rw [← hnd]; ring
  show v.valuation L (a - ιBF (n * e)) < 1
  rw [this, Valuation.map_mul]
  rw [mul_comm]
  exact mul_lt_one_of_lt_of_le ((v.valuation_lt_one_iff_mem (K := L) _).2 hde) ha

/-- `K` in the residue field. -/
noncomputable def resK (v : HeightOneSpectrum (integralClosure K[X] L)) :
    K →+* ResF (v.valuation L) :=
  (resBF v).comp (algebraMap K (integralClosure K[X] L))

/-- **A logarithmic-derivative relation at a special place descends to `K`.** At a place `v`
over `t` (`t′ = η t`), if `u′/u + a` lies in the maximal ideal for a unit `u` and `a ∈ K`, then
`y′/y + d a = 0` for some `y ∈ K*` and `d > 0` (the residue degree): take the norm of the
residue of `u`. -/
theorem res_logDeriv_rel (η : K)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (C η * X) p))
    (v : HeightOneSpectrum (integralClosure K[X] L))
    (hv : algebraMap K[X] (integralClosure K[X] L) X ∈ v.asIdeal)
    (r : ℤ) (hr0 : 0 < r) (hr : v.valuation L (algebraMap K[X] L X) = exp (-r))
    {u : L} (hu : v.valuation L u = 1) (a : K)
    (h : v.valuation L (logDeriv u + alg (C a)) < 1) :
    ∃ d : ℕ, 0 < d ∧ ∃ y : K, y ≠ 0 ∧ logDeriv y + d * a = 0 := by
  have hc0 : implicitDeriv (C η * X) X = X * C η := by rw [implicitDeriv_X]; ring
  set ν := v.valuation L
  have h1 : ∀ x, ν x ≤ 1 → ν x′ ≤ 1 := fun x hx ↦
    place_special (C η * X) hD X X_ne_zero ⟨C η, hc0⟩ v hv x hx
  have h2 : ∀ x, ν x < 1 → ν x′ < 1 := fun x hx ↦
    deriv_lt_one_special (C η * X) hD X X_ne_zero (C η) hc0 v hv r hr hr0 hx
  let _ : Differential (ResF ν) := ⟨Res.resDeriv ν h1 h2⟩
  let _ : Algebra K (ResF ν) := (resK v).toAlgebra
  have hKmk : ∀ c : K, algebraMap K (ResF ν) c =
      IsLocalRing.residue _ ⟨alg (C c),
        v.valuation_le_one (K := L) (algebraMap K[X] (integralClosure K[X] L) (C c))⟩ :=
    fun _ ↦ rfl
  have : DifferentialAlgebra K (ResF ν) := ⟨fun c ↦ by
    rw [hKmk, hKmk]
    change Res.resDeriv ν h1 h2 _ = _
    rw [Res.resDeriv_mk]
    congr 1; ext
    show (alg (C c))′ = alg (C c′)
    rw [hD, implicitDeriv_C]⟩
  have : Module.Finite K (ResF ν) := by
    have := finite_res (C η * X) hD X X_ne_zero v.asIdeal hv
    let f : (integralClosure K[X] L ⧸ v.asIdeal) →ₗ[K] ResF ν :=
      { toFun := Ideal.Quotient.lift v.asIdeal (resBF v) fun b hb ↦ by
          change IsLocalRing.residue _ _ = 0
          rw [IsLocalRing.residue_eq_zero_iff, mem_max_iff]
          exact (v.valuation_lt_one_iff_mem (K := L) b).2 hb
        map_add' := map_add _
        map_smul' := fun c x ↦ by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap,
            ← map_mul, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk, map_mul]
          rfl }
    refine Module.Finite.of_surjective f fun q ↦ ?_
    obtain ⟨b, rfl⟩ := resBF_surj v q
    exact ⟨Ideal.Quotient.mk _ b, rfl⟩
  -- the residue of `u` and its logarithmic derivative
  set ub : ResF ν := IsLocalRing.residue _ ⟨u, hu.le⟩ with hub
  have hub0 : ub ≠ 0 := by
    rw [hub, Ne, IsLocalRing.residue_eq_zero_iff, mem_max_iff]
    show ¬ ν u < 1
    rw [hu]; exact lt_irrefl 1
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hlu : ν (logDeriv u) ≤ 1 := by
    rw [logDeriv, map_div₀, hu, div_one]; exact h1 u hu.le
  have hlog : logDeriv ub = IsLocalRing.residue _ ⟨logDeriv u, hlu⟩ := by
    rw [logDeriv, div_eq_iff hub0, hub, ← map_mul]
    change Res.resDeriv ν h1 h2 _ = _
    rw [Res.resDeriv_mk]
    congr 1; ext
    show u′ = logDeriv u * u
    rw [logDeriv]; field_simp
  have hrel : logDeriv ub + algebraMap K (ResF ν) a = 0 := by
    rw [hlog, hKmk, ← map_add, IsLocalRing.residue_eq_zero_iff, mem_max_iff]
    exact h
  -- take the trace
  have htr := congrArg (Algebra.trace K (ResF ν)) hrel
  rw [map_add, logDeriv, trace_logDeriv ub hub0, Algebra.trace_algebraMap, map_zero] at htr
  refine ⟨Module.finrank K (ResF ν), Module.finrank_pos, Algebra.norm K ub,
    (Algebra.norm_ne_zero_iff).2 hub0, ?_⟩
  rw [logDeriv, ← htr, nsmul_eq_mul]

end VerifiedRisch.R2
