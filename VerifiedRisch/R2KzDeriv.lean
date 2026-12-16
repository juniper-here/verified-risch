import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import RischTragerBronstein.Elementary.TraceDeriv
import Mathlib.RingTheory.Localization.Finiteness

/-!
# The derivation on `K(X)` below a differential field, and traces of logarithmic derivatives

For a field `F` over `K[X]` with `p′ = implicitDeriv w p` on `K[X]`, the derivation of `F`
restricts to any fraction field `Kz` of `K[X]` inside `F` (`diffKz`). When `F` is finite over
`Kz` with integral closure `BI`, the trace of `U′/U` for `U ∈ BI` is the logarithmic derivative
of the norm of `U` (`trace_logDeriv_BI`, from RTB's `trace_logDeriv`).
-/

open Polynomial Differential
open scoped nonZeroDivisors

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] {F : Type*} [Field F] [Algebra K[X] F]
  [Differential F] (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] F p)′ = algebraMap K[X] F (implicitDeriv w p))
  {Kz : Type*} [Field Kz] [Algebra K[X] Kz] [IsFractionRing K[X] Kz] [Algebra Kz F]
  [IsScalarTower K[X] Kz F]

include hD in
lemma exists_deriv_kz (q : Kz) : ∃ r : Kz, algebraMap Kz F r = (algebraMap Kz F q)′ := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) q
  set ι := algebraMap K[X] Kz
  refine ⟨(ι b)⁻¹ ^ 2 * (ι b * ι (implicitDeriv w a) - ι a * ι (implicitDeriv w b)), ?_⟩
  simp only [map_div₀, map_sub, map_mul, map_pow, map_inv₀, ι,
    ← IsScalarTower.algebraMap_apply, ← hD]
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]

/-- The derivation of `K(z)`, pulled back from `F`. -/
noncomputable def derKz (q : Kz) : Kz := (exists_deriv_kz (F := F) w hD q).choose

lemma derKz_spec (q : Kz) : algebraMap Kz F (derKz w hD q) = (algebraMap Kz F q)′ :=
  (exists_deriv_kz w hD q).choose_spec

omit [Differential K] [Differential F] [IsFractionRing K[X] Kz] [IsScalarTower K[X] Kz F] in
lemma kz_inj : Function.Injective (algebraMap Kz F) := (algebraMap Kz F).injective

/-- `K(z)` as a differential field. -/
@[instance_reducible] noncomputable def diffKz : Differential Kz where
  deriv :=
  { toFun := derKz w hD
    map_add' := fun x y ↦ kz_inj (F := F) (by simp only [map_add, derKz_spec])
    map_smul' := fun n x ↦ kz_inj (F := F) (by
      simp only [zsmul_eq_mul, map_mul, map_intCast, derKz_spec, Derivation.leibniz,
        RingHom.id_apply, smul_eq_mul, Derivation.map_intCast, mul_zero, add_zero])
    map_one_eq_zero' := kz_inj (F := F) (by simp [derKz_spec])
    leibniz' := fun x y ↦ kz_inj (F := F) (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul, derKz_spec,
        Derivation.leibniz, smul_eq_mul]) }

lemma diffAlgKz : @DifferentialAlgebra Kz F _ _ _ (diffKz w hD) _ :=
  @DifferentialAlgebra.mk Kz F _ _ _ (diffKz w hD) _ fun q ↦ (derKz_spec w hD q).symm

lemma deriv_kz_algebraMap (p : K[X]) :
    (diffKz w hD).deriv (algebraMap K[X] Kz p) = algebraMap K[X] Kz (implicitDeriv w p) := by
  apply kz_inj (F := F)
  rw [show (diffKz w hD).deriv (algebraMap K[X] Kz p) = derKz w hD _ from rfl, derKz_spec,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hD]

end VerifiedRisch.R2

namespace VerifiedRisch.R2

section Trace

variable {K : Type*} [Field K] [Differential K] [CharZero K] {F : Type*} [Field F]
  [Algebra K[X] F] [Differential F] [FaithfulSMul K[X] F] (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] F p)′ = algebraMap K[X] F (implicitDeriv w p))
  {Kz : Type*} [Field Kz] [Algebra K[X] Kz] [IsFractionRing K[X] Kz] [Algebra Kz F]
  [IsScalarTower K[X] Kz F]
  [IsFractionRing (integralClosure K[X] F) F] [Module.Finite K[X] (integralClosure K[X] F)]

local notation "BI" => integralClosure K[X] F

include K in
lemma isAlg_kz : Algebra.IsAlgebraic Kz F := by
  have : Algebra.IsAlgebraic K[X] F := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := BI) z
    rw [div_eq_mul_inv]
    exact (a.2.isAlgebraic).mul (b.2.isAlgebraic.inv)
  exact Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective K[X] Kz)

include K Kz in
lemma isLoc_kz : IsLocalization (Algebra.algebraMapSubmonoid BI K[X]⁰) F :=
  have := isAlg_kz (K := K) (F := F) (Kz := Kz)
  IsIntegralClosure.isLocalization K[X] Kz F BI

include K in
lemma free_BI : Module.Free K[X] BI := inferInstance

include K in
lemma finDim_kz : FiniteDimensional Kz F :=
  have := isLoc_kz (K := K) (F := F) (Kz := Kz)
  Module.Finite.of_isLocalization K[X] BI K[X]⁰

lemma trace_BI (U : BI) :
    Algebra.trace Kz F (U : F) = algebraMap K[X] Kz (Algebra.trace K[X] BI U) :=
  have := isLoc_kz (K := K) (F := F) (Kz := Kz)
  Algebra.trace_localization K[X] K[X]⁰ U

lemma norm_BI (U : BI) :
    Algebra.norm Kz (U : F) = algebraMap K[X] Kz (Algebra.norm K[X] U) :=
  have := isLoc_kz (K := K) (F := F) (Kz := Kz)
  Algebra.norm_localization K[X] K[X]⁰ U

/-- **The trace over `K(z)` of `U′/U` for `U` integral.** -/
theorem trace_logDeriv_BI (U : BI) (hU : U ≠ 0) :
    Algebra.trace Kz F ((U : F)′ / U) =
      (diffKz w hD).deriv (algebraMap K[X] Kz (Algebra.norm K[X] U)) /
        algebraMap K[X] Kz (Algebra.norm K[X] U) := by
  let _ := diffKz (Kz := Kz) w hD
  have := diffAlgKz (Kz := Kz) w hD
  have : CharZero Kz := charZero_of_injective_ringHom (f := (algebraMap K[X] Kz).comp C)
    ((IsFractionRing.injective K[X] Kz).comp C_injective)
  have := finDim_kz (K := K) (F := F) (Kz := Kz)
  have hU' : (U : F) ≠ 0 := fun h ↦ hU (Subtype.ext h)
  rw [trace_logDeriv (U : F) hU', norm_BI]

end Trace

end VerifiedRisch.R2
