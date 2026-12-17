import VerifiedRisch.R2RedFac
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field

/-!
# The factor fields of a reduced finite algebra (milestone H1)

`Fac L 𝔪` is `L ⧸ 𝔪`, a field, with the instances the field-case lemmas need: the algebra
structure over every `R` that acts on `L`, finite dimension and separability over `F`,
faithfulness of `K[X]`, and the derivation (`Fac.deriv_mk`).
-/

open Polynomial Differential

namespace VerifiedRisch.R2

/-- The factor field `L ⧸ 𝔪` of a commutative ring `L` at a maximal ideal. -/
def Fac (L : Type*) [CommRing L] (I : MaximalSpectrum L) : Type _ := L ⧸ I.asIdeal

namespace Fac

variable {L : Type*} [CommRing L] (I : MaximalSpectrum L)

noncomputable instance : CommRing (Fac L I) := inferInstanceAs (CommRing (L ⧸ I.asIdeal))

/-- The field structure over the quotient's own ring structure (so that the module structures
over a subfield agree with the ones from the ring). -/
noncomputable instance : Field (Fac L I) :=
  { (inferInstance : CommRing (Fac L I)) with
    inv := (Ideal.Quotient.field I.asIdeal).inv
    mul_inv_cancel := (Ideal.Quotient.field I.asIdeal).mul_inv_cancel
    inv_zero := (Ideal.Quotient.field I.asIdeal).inv_zero
    exists_pair_ne := (Ideal.Quotient.field I.asIdeal).exists_pair_ne
    nnqsmul := _
    nnqsmul_def := fun _ _ ↦ rfl
    qsmul := _
    qsmul_def := fun _ _ ↦ rfl }

/-- The projection `L → L ⧸ 𝔪`. -/
def mk : L →+* Fac L I := Ideal.Quotient.mk I.asIdeal

lemma mk_surjective : Function.Surjective (mk I) := Ideal.Quotient.mk_surjective

lemma mk_eq_zero {x : L} : mk I x = 0 ↔ x ∈ I.asIdeal := Ideal.Quotient.eq_zero_iff_mem

variable (R : Type*) [CommSemiring R] [Algebra R L]

noncomputable instance : Algebra R (Fac L I) := ((mk I).comp (algebraMap R L)).toAlgebra

instance {S : Type*} [CommSemiring S] [Algebra S L] [Algebra R S] [IsScalarTower R S L] :
    IsScalarTower R S (Fac L I) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    simp only [algebraMap, RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply R S L]

lemma algebraMap_eq : algebraMap R (Fac L I) = (mk I).comp (algebraMap R L) := rfl

/-- The projection as an algebra map. -/
def mkₐ : L →ₐ[R] Fac L I := { mk I with commutes' := fun _ ↦ rfl }

lemma mkₐ_apply (x : L) : mkₐ I R x = mk I x := rfl

lemma mkₐ_surjective : Function.Surjective (mkₐ I R) := mk_surjective I

section FiniteSep

variable (F : Type*) [Field F] [Algebra F L]

instance [Module.Finite F L] : Module.Finite F (Fac L I) := by
  have := Module.Finite.of_surjective (mkₐ I F).toLinearMap (mkₐ_surjective I F)
  exact this

instance [Algebra.IsSeparable F L] : Algebra.IsSeparable F (Fac L I) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := mk_surjective I y
  have hx : IsSeparable F x := Algebra.IsSeparable.isSeparable F x
  refine Polynomial.Separable.of_dvd hx (minpoly.dvd F _ ?_)
  rw [← mkₐ_apply I F, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

/-- `R → L ⧸ 𝔪` is injective when `R → F` is. -/
lemma faithfulSMul (R : Type*) [CommSemiring R] [Algebra R F] [Algebra R L]
    [IsScalarTower R F L] [FaithfulSMul R F] : FaithfulSMul R (Fac L I) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  have : algebraMap R (Fac L I) = (algebraMap F (Fac L I)).comp (algebraMap R F) := by
    rw [← IsScalarTower.algebraMap_eq]
  rw [this]
  exact (algebraMap F (Fac L I)).injective.comp (FaithfulSMul.algebraMap_injective R F)

end FiniteSep

section Deriv

variable [IsReduced L] [IsArtinianRing L] [Differential L]

noncomputable instance : Differential (Fac L I) :=
  ⟨quotDeriv I.asIdeal (fun _ hx ↦ deriv_mem_maxIdeal I hx)⟩

lemma deriv_mk (x : L) : (mk I x)′ = mk I x′ :=
  quotDerivFun_mk I.asIdeal (fun _ hx ↦ deriv_mem_maxIdeal I hx) x

end Deriv

end Fac

end VerifiedRisch.R2
