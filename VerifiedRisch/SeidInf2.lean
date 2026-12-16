import VerifiedRisch.SeidInf

/-!
# Seidenberg at infinity: each place over `z = 0`

`BI` is the integral closure of `K[z]` in `L` (at infinity). `exists_den`: one `d ≠ 0` with
`d b′ ∈ BI` for every `b ∈ BI` (`BI` is finite over `K[z]`). `place_step`: at every place of `BI`
over `z = 0`, `v(x) ≤ 1` implies `v(x′) ≤ 1` (`val_deriv_le_one` with the residue generator of
`exists_res_gen`).
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open Seid

variable {K : Type*} [Field K] [Differential K] {L : Type*} [Field L] [Algebra K[X] L]
  [Differential L] [FaithfulSMul K[X] L]

attribute [local instance] algKInf towerKInf

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "ιB" => algebraMap (integralClosure K[X] (AtInf L)) (AtInf L)

lemma ιB_algebraMap (p : K[X]) : ιB (algebraMap K[X] BI p) = toInf (zMap K L p) := rfl

variable (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
  (hw : w.natDegree ≤ 1)
include hD hw

lemma zMap_deriv' (p : K[X]) : ∃ q : K[X], (zMap K L p)′ = zMap K L q := by
  refine ⟨mapCoeffs p + derivative p * (X * -(C (w.coeff 1) + C (w.coeff 0) * X)), ?_⟩
  rw [zMap_deriv w hD, zInf_deriv w hD hw, map_add, map_mul, map_mul]

/-- **A common denominator for derivatives in `BI`.** -/
theorem exists_den [Module.Finite K[X] BI] [IsFractionRing BI (AtInf L)] :
    ∃ d : BI, d ≠ 0 ∧ ∀ b : BI, ∃ b' : BI, ιB d * (ιB b)′ = ιB b' := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K[X]) (M := BI)
  obtain ⟨⟨d, hd⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors BI) (s.image fun g ↦ (ιB g)′)
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun b ↦ ?_⟩
  have hb : b ∈ Submodule.span K[X] (s : Set BI) := hs ▸ Submodule.mem_top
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
    obtain ⟨q, hq⟩ := zMap_deriv' w hD hw p
    refine ⟨algebraMap K[X] BI q * d * g + algebraMap K[X] BI p * g', ?_⟩
    have hpg : ιB (p • g) = toInf (zMap K L p) * ιB g := by
      rw [Algebra.smul_def, map_mul, ιB_algebraMap]
    rw [hpg, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      ιB_algebraMap, ιB_algebraMap, ← hg]
    rw [show (toInf (zMap K L p))′ = toInf (zMap K L q) from hq]
    ring

/-- **Seidenberg at a place over `z = 0`.** -/
theorem place_step [CharZero K] [IsDedekindDomain BI] [Module.Finite K[X] BI]
    [IsFractionRing BI (AtInf L)] (v : HeightOneSpectrum BI)
    (hv : v.asIdeal.comap (algebraMap K[X] BI) = Ideal.span {X}) (x : AtInf L)
    (hx : v.valuation (AtInf L) x ≤ 1) : v.valuation (AtInf L) x′ ≤ 1 := by
  have hdiff := diffAlgInf w hD
  have hinj : Function.Injective (algebraMap K (AtInf L)) := (algebraMap K (AtInf L)).injective
  have : CharZero (AtInf L) := charZero_of_injective_algebraMap hinj
  have hmax := v.isMaximal
  set z : BI := algebraMap K[X] BI X
  have hz : z ∈ v.asIdeal := by
    rw [← Ideal.mem_comap, hv]; exact Ideal.mem_span_singleton_self X
  have hzi : ιB z = toInf (zMap K L X) := rfl
  have hz0 : z ≠ 0 := fun h ↦ by
    have := congrArg ιB h
    rw [hzi, map_zero] at this
    exact zMap_ne_zero (E := L) X_ne_zero this
  set c : BI := algebraMap K[X] BI (-(C (w.coeff 1) + C (w.coeff 0) * X))
  have hzc : (ιB z)′ = ιB z * ιB c := zInf_deriv (L := L) w hD hw
  obtain ⟨d, hd0, hd⟩ := exists_den w hD hw
  have hres : Module.Finite K (BI ⧸ v.asIdeal) := finiteDim_res (A := K[X]) v.asIdeal fun a ↦ by
    refine ⟨a.coeff 0, ?_⟩
    obtain ⟨q, hq⟩ := X_dvd_sub_C (p := a)
    rw [IsScalarTower.algebraMap_apply K K[X] BI, Polynomial.algebraMap_eq, ← map_sub, hq,
      map_mul]
    exact v.asIdeal.mul_mem_right _ hz
  obtain ⟨α, g, hgα, hg', hgen⟩ := exists_res_gen (k := K) v.asIdeal
  have hev : ∀ p : K[X], (p.map (algebraMap K (AtInf L))).eval (ιB α) = ιB (aeval α p) :=
    fun p ↦ by rw [eval_map_algebraMap, aeval_algebraMap_apply]
  set K0 := (algebraMap K (AtInf L)).fieldRange
  have hK0 : ∀ p : K[X], ∀ i, (p.map (algebraMap K (AtInf L))).coeff i ∈ K0 := fun p i ↦ by
    rw [coeff_map]; exact ⟨_, rfl⟩
  refine val_deriv_le_one v K0 ?_ ?_ hz hz0 hzc hd0 hd (g := g.map (algebraMap K (AtInf L)))
    (hK0 g) ⟨_, hgα, hev g⟩ ⟨_, hg', by rw [derivative_map, hev]⟩ (fun b ↦ ?_) x hx
  · rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap K BI a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    rw [deriv_algebraMap]
    exact v.valuation_le_one (K := AtInf L) (algebraMap K BI a′)
  · obtain ⟨h, hh⟩ := hgen b
    exact ⟨_, hK0 h, _, hh, by rw [hev, ← map_add, add_sub_cancel]⟩

end VerifiedRisch.R2
