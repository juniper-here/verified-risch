import VerifiedRisch.SeidPlace
import VerifiedRisch.R2InfMBound
import VerifiedRisch.SeidGen
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.MapCoeffs


/-!
# Seidenberg at the finite places, for `p₀ D`

`B` is the integral closure of `K[t]` in `L` (`t′ = w`). At a place `v` of `B` over `p₀`, the
derivation `p₀ D` satisfies Seidenberg's local hypotheses with `z = p₀` (`(p₀ D) p₀ = p₀ · p₀′`)
and maps `K` into the maximal ideal, so `place_twist`: `v(x) ≤ 1` implies `v(p₀ x′) < 1`.
`logDeriv_place`: if `v(p₀) = e^{-r}` and `v(y) = e^{-m}`, then
`v(p₀ (r y′/y − m p₀′/p₀)) < 1`; this is Bronstein's order formula at normal places.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open Seid

variable {K : Type*} [Field K] [Differential K] {L : Type*} [Field L] [Algebra K[X] L]
  [Differential L] [FaithfulSMul K[X] L]

variable (K L) in
/-- `K` acting on `L` through `K[X]`. -/
@[instance_reducible] noncomputable def algKL : Algebra K L :=
  ((algebraMap K[X] L).comp C).toAlgebra

attribute [local instance] algKL

lemma towerKL : IsScalarTower K K[X] L :=
  IsScalarTower.of_algebraMap_eq fun a ↦ by rw [Polynomial.algebraMap_eq]; rfl

attribute [local instance] towerKL

local notation "BF" => integralClosure K[X] L
local notation "ιBF" => algebraMap (integralClosure K[X] L) L
local notation "alg" => algebraMap K[X] L

variable (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
include hD

/-- **A common denominator for derivatives in `BF`.** -/
theorem exists_den_fin [Module.Finite K[X] BF] [IsFractionRing BF L] :
    ∃ d : BF, d ≠ 0 ∧ ∀ b : BF, ∃ b' : BF, ιBF d * (ιBF b)′ = ιBF b' := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K[X]) (M := BF)
  obtain ⟨⟨d, hd⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors BF) (s.image fun g ↦ (ιBF g)′)
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun b ↦ ?_⟩
  have hb : b ∈ Submodule.span K[X] (s : Set BF) := hs ▸ Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b', hb'⟩ := hint _ (Finset.mem_image_of_mem _ hg)
    exact ⟨b', by rw [hb', Algebra.smul_def]⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', by rw [map_add, map_add, mul_add, ha, hb, map_add]⟩
  | smul p g _ hg =>
    obtain ⟨g', hg⟩ := hg
    refine ⟨algebraMap K[X] BF (implicitDeriv w p) * d * g + algebraMap K[X] BF p * g', ?_⟩
    have hpg : ιBF (p • g) = alg p * ιBF g := by
      rw [Algebra.smul_def, map_mul]; rfl
    rw [hpg, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      ← hg, hD]
    show _ = alg (implicitDeriv w p) * _ * _ + alg p * _
    ring

/-- **The residue fields of `BF` are finite over `K`.** -/
lemma finite_res [IsDedekindDomain BF] [Module.Finite K[X] BF] (p0 : K[X]) (hp0 : p0 ≠ 0)
    (v : Ideal BF)
    (hv : algebraMap K[X] BF p0 ∈ v) : Module.Finite K (BF ⧸ v) := by
  classical
  set q := p0 * C (p0.leadingCoeff)⁻¹
  have hq : q.Monic := monic_mul_leadingCoeff_inv hp0
  refine finiteDim_res' (A := K[X]) v ((Finset.range q.natDegree).image fun i ↦ X ^ i) fun a ↦ ?_
  refine ⟨fun t ↦ (a %ₘ q).coeff t.natDegree, ?_⟩
  have hsum : a %ₘ q = ∑ i ∈ Finset.range q.natDegree, C ((a %ₘ q).coeff i) * X ^ i := by
    by_cases hq1 : q = 1
    · simp [hq1]
    · exact as_sum_range_C_mul_X_pow' _ (natDegree_modByMonic_lt a hq hq1)
  have hqv : algebraMap K[X] BF q ∈ v := by
    rw [map_mul]; exact v.mul_mem_right _ hv
  have hdiv := modByMonic_add_div a q
  convert v.mul_mem_right (algebraMap K[X] BF (a /ₘ q)) hqv using 1
  have ha : algebraMap K[X] BF a = algebraMap K[X] BF (a %ₘ q) +
      algebraMap K[X] BF q * algebraMap K[X] BF (a /ₘ q) := by rw [← map_mul, ← map_add, hdiv]
  rw [ha]
  nth_rw 1 [hsum]
  rw [map_sum, Finset.sum_image (fun i _ j _ h ↦ by
    simpa using congrArg natDegree h)]
  simp only [natDegree_X_pow, map_mul, IsScalarTower.algebraMap_apply K K[X] BF,
    Polynomial.algebraMap_eq]
  ring

/-- **Seidenberg at a finite place, for `p₀ D`.** At a place `v` over `p₀`, `p₀ x′` lies in the
maximal ideal whenever `v(x) ≤ 1`. -/
theorem place_twist [CharZero K] [IsDedekindDomain BF] [Module.Finite K[X] BF]
    [IsFractionRing BF L] (p0 : K[X]) (hp0 : p0 ≠ 0) (v : HeightOneSpectrum BF)
    (hv : algebraMap K[X] BF p0 ∈ v.asIdeal) (x : L) (hx : v.valuation L x ≤ 1) :
    v.valuation L (algebraMap K[X] L p0 * x′) < 1 := by
  have hinj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have : CharZero L := charZero_of_injective_algebraMap hinj
  have hmax := v.isMaximal
  obtain ⟨d, hd0, hd⟩ := exists_den_fin w hD
  have hres : Module.Finite K (BF ⧸ v.asIdeal) := finite_res w hD p0 hp0 v.asIdeal hv
  obtain ⟨α, g, hgα, hg', hgen⟩ := exists_res_gen (k := K) v.asIdeal
  set D0 : Derivation ℤ L L := Differential.deriv
  set δ : Derivation ℤ L L := algebraMap K[X] L p0 • D0 with hδ
  have hδx : ∀ y, δ y = algebraMap K[X] L p0 * D0 y := fun y ↦ rfl
  rw [show algebraMap K[X] L p0 * x′ = δ x from rfl]
  let : Differential L := ⟨δ⟩
  have hev : ∀ p : K[X], (p.map (algebraMap K L)).eval (ιBF α) = ιBF (aeval α p) :=
    fun p ↦ by rw [eval_map_algebraMap, aeval_algebraMap_apply]
  set K0 := (algebraMap K L).fieldRange
  have hK0 : ∀ p : K[X], ∀ i, (p.map (algebraMap K L)).coeff i ∈ K0 := fun p i ↦ by
    rw [coeff_map]; exact ⟨_, rfl⟩
  set z : BF := algebraMap K[X] BF p0
  have hz0 : z ≠ 0 := fun h ↦ hp0 (FaithfulSMul.algebraMap_injective K[X] L (by
    have := congrArg ιBF h; rw [map_zero] at this; rw [map_zero]; exact this))
  set c : BF := algebraMap K[X] BF (implicitDeriv w p0)
  have hzc : δ (ιBF z) = ιBF z * ιBF c := by
    rw [hδx]; exact congrArg (algebraMap K[X] L p0 * ·) (hD p0)
  have hKd : ∀ a : K, δ (algebraMap K L a) = ιBF (z * algebraMap K[X] BF (C a′)) := fun a ↦ by
    rw [hδx, map_mul]
    exact congrArg (algebraMap K[X] L p0 * ·) ((hD (C a)).trans (by rw [implicitDeriv_C]; rfl))
  refine val_deriv_lt_one v K0 ?_ ?_ hv hz0 hzc (d := d) hd0 (fun b ↦ ?_)
    (g := g.map (algebraMap K L)) (hK0 g) ⟨_, hgα, hev g⟩ ⟨_, hg', by rw [derivative_map, hev]⟩
    (fun b ↦ ?_) ?_ x hx
  · rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap K BF a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    show v.valuation L (δ _) ≤ 1
    rw [hKd]; exact v.valuation_le_one (K := L) _
  · obtain ⟨b', hb'⟩ := hd b
    refine ⟨z * b', ?_⟩
    show ιBF d * δ (ιBF b) = _
    rw [hδx, map_mul, ← hb']
    show _ = algebraMap K[X] L p0 * _
    ring
  · obtain ⟨h, hh⟩ := hgen b
    exact ⟨_, hK0 h, _, hh, by rw [hev, ← map_add, add_sub_cancel]⟩
  · rintro _ ⟨a, rfl⟩
    show v.valuation L (δ _) < 1
    rw [hKd, map_mul, Valuation.map_mul]
    exact mul_lt_one_of_lt_of_le ((v.valuation_lt_one_iff_mem (K := L) z).2 hv)
      (v.valuation_le_one (K := L) _)

/-- **The logarithmic derivative at a finite place.** If `v(p₀) = e^{-r}` and `v(y) = e^{-m}`,
then `p₀ (r y′/y − m p₀′/p₀)` lies in the maximal ideal. -/
theorem logDeriv_place [CharZero K] [IsDedekindDomain BF] [Module.Finite K[X] BF]
    [IsFractionRing BF L] (p0 : K[X]) (hp0 : p0 ≠ 0) (v : HeightOneSpectrum BF)
    (hv : algebraMap K[X] BF p0 ∈ v.asIdeal) (r m : ℤ)
    (hr : v.valuation L (algebraMap K[X] L p0) = exp (-r)) {y : L} (hy0 : y ≠ 0)
    (hm : v.valuation L y = exp (-m)) :
    v.valuation L (algebraMap K[X] L p0 *
      (r * logDeriv y - m * logDeriv (algebraMap K[X] L p0))) < 1 := by
  have hp0' : algebraMap K[X] L p0 ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hp0
  set u := y ^ r * (algebraMap K[X] L p0) ^ (-m)
  have hu0 : u ≠ 0 := mul_ne_zero (zpow_ne_zero _ hy0) (zpow_ne_zero _ hp0')
  have hvu : v.valuation L u = 1 := by
    rw [Valuation.map_mul, map_zpow₀, map_zpow₀, hm, hr, ← exp_zsmul, ← exp_zsmul, ← exp_add,
      ← exp_zero]
    congr 1; simp only [smul_eq_mul]; ring
  have h1 := place_twist w hD p0 hp0 v hv u hvu.le
  have hlog : logDeriv u = r * logDeriv y - m * logDeriv (algebraMap K[X] L p0) := by
    rw [logDeriv_mul _ _ (zpow_ne_zero _ hy0) (zpow_ne_zero _ hp0'), logDeriv_zpow' hy0,
      logDeriv_zpow' hp0']
    push_cast; ring
  rw [← hlog, logDeriv, ← mul_div_assoc, map_div₀, hvu, div_one]
  exact h1

end VerifiedRisch.R2
