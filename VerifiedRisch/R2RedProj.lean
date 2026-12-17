import VerifiedRisch.R2RedInst
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Integrality is checked factor by factor (milestone H1)

For a reduced Artinian algebra `R` over `A`, `x ∈ R` is integral over `A` exactly when its image
in every factor field `Fac R 𝔪` is (`isIntegral_iff_forall_factor`): the product of the monic
polynomials of the factors kills `x`.
-/

open Polynomial

namespace VerifiedRisch.R2

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [IsReduced R] [IsArtinianRing R]

/-- The maximal spectrum of an Artinian ring is finite. -/
noncomputable instance : Fintype (MaximalSpectrum R) := Fintype.ofFinite _

/-- **An element of a reduced Artinian algebra is integral iff it is in every factor.** -/
theorem isIntegral_iff_forall_factor (x : R) :
    IsIntegral A x ↔ ∀ I : MaximalSpectrum R, IsIntegral A (Fac.mk I x) := by
  classical
  refine ⟨fun h I ↦ h.map (Fac.mkₐ I A), fun h ↦ ?_⟩
  choose p hp hpx using h
  refine ⟨∏ I, p I, monic_prod_of_monic _ _ fun I _ ↦ hp I, ?_⟩
  refine eq_of_forall_mk _ _ fun J ↦ ?_
  rw [map_zero]
  change Fac.mk J _ = 0
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_finsetProd]
  exact Finset.prod_eq_zero (Finset.mem_univ J) (hpx J)

section Trace

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
  {B : ι → Type*} [∀ i, CommRing (B i)] [∀ i, Algebra F (B i)]
  [∀ i, Module.Free F (B i)] [∀ i, Module.Finite F (B i)]

/-- The trace on a finite product of algebras is the sum of the traces. -/
theorem trace_pi_apply (y : ∀ i, B i) :
    Algebra.trace F (∀ i, B i) y = ∑ i, Algebra.trace F (B i) (y i) := by
  classical
  let b := fun i ↦ Module.Free.chooseBasis F (B i)
  rw [Algebra.trace_eq_matrix_trace (Pi.basis b)]
  simp only [Matrix.trace, Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.trace_eq_matrix_trace (b i)]
  simp only [Matrix.trace, Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.basis_repr, Pi.basis_apply]
  simp

end Trace

section FacTrace

variable {F : Type*} [Field F] [Algebra F R] [Module.Finite F R]

/-- `R` as the product of its factor fields, over `F`. -/
noncomputable def facEquiv : R ≃ₐ[F] ∀ I : MaximalSpectrum R, Fac R I :=
  { (IsArtinianRing.equivPi R).toRingEquiv with
    commutes' := fun _ ↦ rfl }

/-- **The trace is the sum of the traces in the factors.** -/
theorem trace_eq_sum_factors (x : R) :
    Algebra.trace F R x = ∑ I : MaximalSpectrum R, Algebra.trace F (Fac R I) (Fac.mk I x) := by
  classical
  rw [← Algebra.trace_eq_of_algEquiv (facEquiv (F := F)) x, trace_pi_apply]
  rfl

end FacTrace

end VerifiedRisch.R2
