import VerifiedRisch.R2RedProj
import Mathlib.RingTheory.Discriminant

/-!
# Discriminant theory for reduced finite algebras (milestone H2)

The trace form of a reduced finite algebra in characteristic zero is nondegenerate, so the
field-case discriminant arguments of Round 2 carry over.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {F : Type*} [Field F] [CharZero F] {L : Type*} [CommRing L] [IsReduced L]
  [IsArtinianRing L] [Algebra F L] [Module.Finite F L]

/-- **The trace form of a reduced finite algebra in characteristic zero is nondegenerate.** -/
lemma trace_form_separating (x : L) (h : ∀ y, Algebra.trace F L (x * y) = 0) : x = 0 := by
  classical
  by_contra hx
  obtain ⟨I, hI⟩ : ∃ I : MaximalSpectrum L, Fac.mk I x ≠ 0 := by
    by_contra! H
    exact hx (eq_of_forall_mk x 0 fun I ↦ (H I).trans (map_zero _).symm)
  set y : L := (facEquiv (F := F) (R := L)).symm (Pi.single I (Fac.mk I x)⁻¹) with hy
  have hy' : ∀ J, Fac.mk J y = Pi.single I (Fac.mk I x)⁻¹ J := fun J ↦ by
    have := (facEquiv (F := F) (R := L)).apply_symm_apply (Pi.single I (Fac.mk I x)⁻¹)
    exact congrFun this J
  have := h y
  rw [trace_eq_sum_factors] at this
  simp only [map_mul, hy'] at this
  rw [Finset.sum_eq_single I] at this
  · simp only [Pi.single_eq_same] at this
    rw [mul_inv_cancel₀ hI, ← map_one (algebraMap F (Fac L I)),
      Algebra.trace_algebraMap] at this
    simp at this
    exact absurd this (Module.finrank_pos (R := F) (M := Fac L I)).ne'
  · intro J _ hJ
    simp [Pi.single_eq_of_ne hJ]
  · simp


lemma traceForm_nondegenerate_red : (Algebra.traceForm F L).Nondegenerate := by
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft ?_ 
  intro x hx
  exact trace_form_separating x fun y ↦ hx y

/-- The discriminant of a basis of a reduced algebra is nonzero. -/
theorem discr_ne_zero_red {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F L) :
    Algebra.discr F b ≠ 0 := by
  rw [Algebra.discr_def, Algebra.traceMatrix_of_basis,
    ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
  exact traceForm_nondegenerate_red

section
variable {A : Type*} [CommRing A] [Algebra A F] [Algebra A L] [IsScalarTower A F L]

/-- The trace of an integral element of a reduced algebra is integral. -/
theorem isIntegral_trace_red {x : L} (hx : IsIntegral A x) :
    IsIntegral A (Algebra.trace F L x) := by
  rw [trace_eq_sum_factors]
  refine IsIntegral.sum _ fun I _ ↦ ?_
  exact Algebra.isIntegral_trace ((isIntegral_iff_forall_factor x).1 hx I)

end


section Adjoin

open Algebra Matrix

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra R F]
  [Algebra R L] [IsScalarTower R F L] [IsFractionRing R F]

/-- **`discr • z ∈ R[θ]` for integral `z` in a reduced algebra.** -/
theorem discr_mul_isIntegral_mem_adjoin_red {B : PowerBasis F L} (hint : IsIntegral R B.gen)
    {z : L} (hz : IsIntegral R z) : discr F B.basis • z ∈ adjoin R ({B.gen} : Set L) := by
  have hinv : IsUnit (traceMatrix F B.basis).det := by
    simpa [← discr_def] using IsUnit.mk0 _ (discr_ne_zero_red B.basis)
  have H :
    (traceMatrix F B.basis).det • (traceMatrix F B.basis) *ᵥ (B.basis.equivFun z) =
      (traceMatrix F B.basis).det • fun i => trace F L (z * B.basis i) := by
    congr; exact traceMatrix_of_basis_mulVec _ _
  have cramer := mulVec_cramer (traceMatrix F B.basis) fun i => trace F L (z * B.basis i)
  suffices ∀ i, ((traceMatrix F B.basis).det • B.basis.equivFun z) i ∈
      (⊥ : Subalgebra R F) by
    rw [← B.basis.sum_repr z, Finset.smul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    replace this := this i
    rw [← discr_def, Pi.smul_apply, mem_bot] at this
    obtain ⟨r, hr⟩ := this
    rw [Module.Basis.equivFun_apply] at hr
    rw [← smul_assoc, ← hr, algebraMap_smul]
    refine Subalgebra.smul_mem _ ?_ _
    rw [B.basis_eq_pow i]
    exact Subalgebra.pow_mem _ (subset_adjoin (Set.mem_singleton _)) _
  intro i
  rw [← H, ← mulVec_smul] at cramer
  replace cramer := congr_arg (mulVec (traceMatrix F B.basis)⁻¹) cramer
  rw [mulVec_mulVec, nonsing_inv_mul _ hinv, mulVec_mulVec, nonsing_inv_mul _ hinv, one_mulVec,
    one_mulVec] at cramer
  rw [← congr_fun cramer i, cramer_apply, det_apply]
  refine
    Subalgebra.sum_mem _ fun σ _ => Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun j _ => ?_) _
  by_cases hji : j = i
  · simp only [updateCol_apply, hji, PowerBasis.coe_basis]
    exact mem_bot.2 (IsIntegrallyClosed.isIntegral_iff.1 <|
      isIntegral_trace_red (hz.mul <| hint.pow _))
  · simp only [updateCol_apply, hji, PowerBasis.coe_basis]
    exact mem_bot.2 (IsIntegrallyClosed.isIntegral_iff.1 <|
      isIntegral_trace_red <| (hint.pow _).mul (hint.pow _))

end Adjoin


section Noeth

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {L : Type*} [CommRing L] [Algebra R L]

/-- **The integral closure is Noetherian** if a unit `d` of `R` pushes integral elements into
`R[θ]`. -/
theorem isNoetherian_integralClosure_red {θ : L} (hθ : IsIntegral R θ) {d : R}
    (hd : IsUnit (algebraMap R L d))
    (h : ∀ x, IsIntegral R x → algebraMap R L d * x ∈ Algebra.adjoin R {θ}) :
    IsNoetherian R (integralClosure R L) := by
  have := Algebra.finite_adjoin_simple_of_isIntegral hθ
  let f : integralClosure R L →ₗ[R] Algebra.adjoin R {θ} :=
    { toFun := fun x ↦ ⟨algebraMap R L d * x, h x x.2⟩
      map_add' := fun x y ↦ by ext; simp [mul_add]
      map_smul' := fun r x ↦ by ext; simp [Algebra.smul_def]; ring }
  have hf : Function.Injective f := fun x y hxy ↦ by
    have := congrArg Subtype.val hxy
    exact Subtype.ext (hd.mul_left_cancel (by simpa [f] using this))
  have := Module.Finite.of_injective f hf
  exact isNoetherian_of_isNoetherianRing_of_finite R _

end Noeth

end VerifiedRisch.R2
