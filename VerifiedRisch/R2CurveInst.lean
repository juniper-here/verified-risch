import VerifiedRisch.R2CurveSem
import VerifiedRisch.R2InfSetup

/-!
# The inner algebra of a reduced residue algebra: instances (milestone H6)

`A`, a finite reduced `K`-algebra with `K = k(x)`, is a `k[X]`-algebra through `K`
(`algKX`), with the derivation `δ` as a `Differential` (`mkDiff`); it is separable over `K`
(`isSeparable_of_reduced`), and the instances of `rdeAuto_complete_nb_red` hold.
-/

open Polynomial Differential

namespace VerifiedRisch.R2


/-- **A finite reduced algebra over a perfect field is separable.** -/
theorem isSeparable_of_reduced (F : Type*) [Field F] [PerfectField F] (A : Type*) [CommRing A]
    [IsReduced A] [Algebra F A] [FiniteDimensional F A] : Algebra.IsSeparable F A := by
  refine ⟨fun x ↦ ?_⟩
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hne : minpoly F x ≠ 0 := (minpoly.monic hint).ne_zero
  rw [IsSeparable, PerfectField.separable_iff_squarefree]
  intro q ⟨r, hr⟩
  have h0 : aeval x (q * r) ^ 2 = 0 := by
    have : aeval x (minpoly F x * r) = 0 := by rw [map_mul, minpoly.aeval, zero_mul]
    rw [← this, hr]; simp only [map_mul]; ring
  have h1 := IsReduced.eq_zero _ ⟨2, h0⟩
  obtain ⟨s, hs⟩ := minpoly.dvd F x h1
  have hr0 : r ≠ 0 := fun h ↦ hne (by rw [hr, h, mul_zero])
  have hq0 : q ≠ 0 := fun h ↦ hne (by rw [hr, h]; simp)
  rw [hr] at hs
  have hqr : q * r ≠ 0 := mul_ne_zero hq0 hr0
  have h2 : q * r * 1 = q * r * (q * s) := by linear_combination hs
  exact IsUnit.of_mul_eq_one s (mul_left_cancel₀ hqr h2).symm


section Inst

variable (k : Type*) [Field k] (A : Type*) [CommRing A] [Algebra (RatFunc k) A]
  [Algebra k[X] A] [IsScalarTower k[X] (RatFunc k) A]

omit [Algebra (RatFunc k) A] [Algebra k[X] A] [IsScalarTower k[X] (RatFunc k) A] in
/-- The derivation `δ` of a ring, as a `Differential`. -/
@[instance_reducible] noncomputable def mkDiff (δ : A → A) (hadd : ∀ x y, δ (x + y) = δ x + δ y)
    (hl : ∀ x y, δ (x * y) = δ x * y + x * δ y) : Differential A :=
  ⟨Derivation.mk' (AddMonoidHom.mk' δ hadd).toIntLinearMap fun x y ↦ by
    simp only [smul_eq_mul]
    show δ (x * y) = x * δ y + y * δ x
    rw [hl]; ring⟩

lemma algKX_faithful [Nontrivial A] : FaithfulSMul k[X] A := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k[X] (RatFunc k) A]
  exact (algebraMap (RatFunc k) A).injective.comp (IsFractionRing.injective k[X] (RatFunc k))

end Inst

end VerifiedRisch.R2
