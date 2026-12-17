import VerifiedRisch.R2RedInst
import VerifiedRisch.R2Zmap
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

/-- **Ring-hom form**: `x` is integral over `ι` iff its image in every factor is. -/
theorem isIntegralElem_iff_forall_factor {B : Type*} [CommRing B] (ι : B →+* R) (x : R) :
    ι.IsIntegralElem x ↔
      ∀ I : MaximalSpectrum R, ((Fac.mk I).comp ι).IsIntegralElem (Fac.mk I x) := by
  classical
  refine ⟨fun ⟨p, hp, h⟩ I ↦ ⟨p, hp, ?_⟩, fun h ↦ ?_⟩
  · rw [← Polynomial.hom_eval₂, h, map_zero]
  · choose p hp hpx using h
    refine ⟨∏ I, p I, monic_prod_of_monic _ _ fun I _ ↦ hp I, ?_⟩
    refine eq_of_forall_mk _ _ fun J ↦ ?_
    rw [map_zero]
    change Fac.mk J _ = 0
    rw [Polynomial.eval₂_finsetProd, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ J) ?_
    rw [Polynomial.hom_eval₂]
    exact hpx J

section InfFactor

variable {K : Type*} [Field K]

/-- A ring map over `K[X]` carries `zMap` to `zMap` when `t` is a unit. -/
lemma zMap_map {E E' : Type*} [CommRing E] [CommRing E'] [Algebra K[X] E] [Algebra K[X] E']
    (f : E →+* E') (hf : ∀ p, f (algebraMap K[X] E p) = algebraMap K[X] E' p)
    (hu : IsUnit (tE K E)) (p : K[X]) : f (zMap K E p) = zMap K E' p := by
  have ht : f (tE K E) = tE K E' := hf X
  have i1 := hu.nonempty_invertible.some
  have i2 : Invertible (f (tE K E)) := i1.map f
  rw [zMap, coe_eval₂RingHom, Polynomial.hom_eval₂, Ring.inverse_invertible, map_invOf,
    ← Ring.inverse_invertible, ht, zMap, coe_eval₂RingHom]
  congr 1
  ext a
  simp [hf]

variable [Algebra K[X] R] [FaithfulSMul K[X] R] [NzUnit K R]

lemma zMap_mk (I : MaximalSpectrum R) (p : K[X]) :
    Fac.mk I (zMap K R p) = zMap K (Fac R I) p :=
  zMap_map (Fac.mk I) (fun _ ↦ rfl) tE_isUnit p

lemma zMap_comp_mk (I : MaximalSpectrum R) :
    (Fac.mk I).comp (zMap K R) = zMap K (Fac R I) :=
  RingHom.ext (zMap_mk I)

/-- **Integrality at infinity is checked factor by factor.** -/
theorem intInf_iff_forall_factor (x : R) :
    IntInf K R x ↔ ∀ I : MaximalSpectrum R, IntInf K (Fac R I) (Fac.mk I x) := by
  classical
  constructor
  · rintro ⟨s, hs, h⟩ I
    refine ⟨s, hs, ?_⟩
    have := (isIntegralElem_iff_forall_factor _ _).1 h I
    rwa [map_mul, zMap_mk, zMap_comp_mk] at this
  · intro H
    choose s hs h using H
    refine ⟨∏ I, s I, ?_, ?_⟩
    · rw [coeff_zero_eq_eval_zero, eval_prod]
      exact Finset.prod_ne_zero_iff.2 fun I _ ↦ by
        have := hs I
        rwa [coeff_zero_eq_eval_zero] at this
    · rw [isIntegralElem_iff_forall_factor]
      intro J
      rw [zMap_comp_mk, map_mul, zMap_mk,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ J), map_mul]
      have := RingHom.IsIntegralElem.mul (zMap K (Fac R J))
        ((zMap K (Fac R J)).isIntegralElem_map (x := ∏ I ∈ Finset.univ.erase J, s I)) (h J)
      convert this using 1
      ring

end InfFactor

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
