import VerifiedRisch.R2SDeriv

/-!
# The derivation of the `s`-curve ring is affine in `s′` (milestone S4b)

`SB.diff g` is the derivation with `c′` on `K` and `s′ = g`: `D_g = D₀ + g (D₁ − D₀)`
(`SB.diff_lin`). So `D_g − D_g' = (g − g') ∂` with `∂ = D₁ − D₀` (`∂ s = 1`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

lemma derivation_ext_adjoinRoot {F : Type*} [CommRing F] {P : F[X]}
    [Algebra ℤ (AdjoinRoot P)]
    (D₁ D₂ : Derivation ℤ (AdjoinRoot P) (AdjoinRoot P))
    (hF : ∀ a : F, D₁ (algebraMap F (AdjoinRoot P) a) = D₂ (algebraMap F (AdjoinRoot P) a))
    (hr : D₁ (AdjoinRoot.root P) = D₂ (AdjoinRoot.root P)) : D₁ = D₂ := by
  ext x
  induction x using AdjoinRoot.induction_on with
  | _ q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      have : AdjoinRoot.mk P (monomial n a) = algebraMap F (AdjoinRoot P) a *
          AdjoinRoot.root P ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        rfl
      rw [this, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
        Derivation.leibniz_pow, hF, hr]

variable {K : Type*} [Field K] [Differential K] {k E : ℕ} {p : ℕ → K[X]}

lemma ratDiff_zero : (ratDiff (0 : RatFunc K)).deriv = (ratFuncOfDeriv (0 : K[X])).deriv := by
  show _ + (0 : RatFunc K) • _ = _
  simp

lemma ratDiff_one : (ratDiff (1 : RatFunc K)).deriv = (ratFuncOfDeriv (1 : K[X])).deriv := by
  show _ + (1 : RatFunc K) • _ = _
  simp

lemma ratDiff_lin (g a : RatFunc K) :
    (ratDiff g).deriv a = (ratDiff 0).deriv a +
      g * ((ratDiff 1).deriv a - (ratDiff 0).deriv a) := by
  rw [ratDiff_zero, ratDiff_one]
  show ((ratFuncOfDeriv (0 : K[X])).deriv + g • ((ratFuncOfDeriv (1 : K[X])).deriv -
    (ratFuncOfDeriv (0 : K[X])).deriv)) a = _
  simp only [Derivation.add_apply, Derivation.smul_apply, Derivation.sub_apply, smul_eq_mul]

namespace SB

lemma diff_algebraMap (g : RatFunc K) (hsep : (sPoly K k E p).Separable) (a : RatFunc K) :
    (diff g hsep).deriv (algebraMap (RatFunc K) (SB K k E p) a) =
      algebraMap (RatFunc K) (SB K k E p) ((ratDiff g).deriv a) := by
  letI := ratDiff g
  exact rootDiff_algebraMap (sPoly K k E p) hsep a

lemma diff_root (g : RatFunc K) (hsep : (sPoly K k E p).Separable) :
    (letI := ratDiff g
     aeval (AdjoinRoot.root (sPoly K k E p)) (mapCoeffs (sPoly K k E p))) +
      aeval (AdjoinRoot.root (sPoly K k E p)) (derivative (sPoly K k E p)) *
        (diff g hsep).deriv (AdjoinRoot.root (sPoly K k E p)) = 0 := by
  letI := ratDiff g
  exact rootDiff_root (sPoly K k E p) hsep

lemma aeval_mapCoeffs_lin (g : RatFunc K) (P : (RatFunc K)[X]) {B : Type*} [CommRing B]
    [Algebra (RatFunc K) B] (y : B) :
    aeval y (@mapCoeffs _ _ (ratDiff g) P) =
      aeval y (@mapCoeffs _ _ (ratDiff 0) P) + algebraMap (RatFunc K) B g *
        (aeval y (@mapCoeffs _ _ (ratDiff 1) P) - aeval y (@mapCoeffs _ _ (ratDiff 0) P)) := by
  have : @mapCoeffs _ _ (ratDiff g) P = @mapCoeffs _ _ (ratDiff 0) P +
      C g * (@mapCoeffs _ _ (ratDiff 1) P - @mapCoeffs _ _ (ratDiff 0) P) := by
    ext i
    simp only [coeff_add, coeff_C_mul, coeff_sub, @coeff_mapCoeffs _ _ (ratDiff g),
      @coeff_mapCoeffs _ _ (ratDiff 0), @coeff_mapCoeffs _ _ (ratDiff 1)]
    exact ratDiff_lin g _
  rw [this]
  simp [map_add, map_mul, map_sub, aeval_C]

/-- **`D_g = D₀ + g (D₁ − D₀)`.** -/
theorem diff_lin (g : RatFunc K) (hsep : (sPoly K k E p).Separable) (x : SB K k E p) :
    (diff g hsep).deriv x = (diff 0 hsep).deriv x + algebraMap (RatFunc K) (SB K k E p) g *
      ((diff 1 hsep).deriv x - (diff 0 hsep).deriv x) := by
  have hD : (diff g hsep).deriv = (diff 0 hsep).deriv + algebraMap (RatFunc K) (SB K k E p) g •
      ((diff 1 hsep).deriv - (diff 0 hsep).deriv) := by
    refine @derivation_ext_adjoinRoot _ _ _ (Ring.toIntAlgebra _) _ _ (fun a ↦ ?_) ?_
    · simp only [Derivation.add_apply, Derivation.smul_apply, Derivation.sub_apply, smul_eq_mul,
        diff_algebraMap, ratDiff_lin g a, map_add, map_mul, map_sub]
    · have hg := diff_root g hsep
      have h0 := diff_root 0 hsep
      have h1 := diff_root 1 hsep
      have hm := aeval_mapCoeffs_lin g (sPoly K k E p) (AdjoinRoot.root (sPoly K k E p))
      have hu := derivInv_mul (sPoly K k E p) hsep
      simp only [Derivation.add_apply, Derivation.smul_apply, Derivation.sub_apply, smul_eq_mul]
      set T := aeval (AdjoinRoot.root (sPoly K k E p)) (derivative (sPoly K k E p))
      set u := derivInv (sPoly K k E p) hsep
      set rg := (diff g hsep).deriv (AdjoinRoot.root (sPoly K k E p))
      set r0 := (diff 0 hsep).deriv (AdjoinRoot.root (sPoly K k E p))
      set r1 := (diff 1 hsep).deriv (AdjoinRoot.root (sPoly K k E p))
      have : T * (rg - (r0 + algebraMap (RatFunc K) (SB K k E p) g * (r1 - r0))) = 0 := by
        linear_combination hg - h0 - algebraMap (RatFunc K) (SB K k E p) g * (h1 - h0) - hm
      have h2 := congrArg (u * ·) this
      simp only [mul_zero] at h2
      rw [← mul_assoc, hu, one_mul] at h2
      exact sub_eq_zero.1 h2
  rw [hD]
  simp

end SB

end VerifiedRisch.R2
