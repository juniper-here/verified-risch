import VerifiedRisch.SeidPlace
import VerifiedRisch.SeidGen
import VerifiedRisch.R2Zmap
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Seidenberg at infinity: the setting

`AtInf L` carries the derivation of `L` and the constants `K` (through `K[X]`, `X ↦ z = 1/t`).
For `t′ = w` with `deg w ≤ 1` (`hD`, `hw`): `z′ = z c` with `c` a polynomial in `z`
(`zInf_deriv`), and `p(z)′ = p^D(z) + p′(z) z′` (`zMap_deriv`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] {L : Type*} [Field L] [Algebra K[X] L]
  [Differential L]

instance : Differential (AtInf L) := inferInstanceAs (Differential L)

variable (K L) in
/-- `K` acting on `L` at infinity, through `K[X]`. -/
@[instance_reducible] noncomputable def algKInf : Algebra K (AtInf L) :=
  ((algebraMap K[X] (AtInf L)).comp C).toAlgebra

attribute [local instance] algKInf

lemma towerKInf : IsScalarTower K K[X] (AtInf L) :=
  IsScalarTower.of_algebraMap_eq fun a ↦ by rw [Polynomial.algebraMap_eq]; rfl

attribute [local instance] towerKInf

lemma algebraMap_K_inf (a : K) : algebraMap K (AtInf L) a = toInf (algebraMap K[X] L (C a)) := by
  show zMap K L (C a) = _
  rw [zMap_C]; rfl

lemma zMap_eq_aeval (p : K[X]) :
    toInf (zMap K L p) = aeval (algebraMap K[X] (AtInf L) X) p := by
  rw [aeval_algebraMap_apply, aeval_X_left_apply]; rfl

variable (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
include hD

lemma diffAlgInf : DifferentialAlgebra K (AtInf L) :=
  ⟨fun a ↦ by
    rw [algebraMap_K_inf, algebraMap_K_inf]
    show (algebraMap K[X] L (C a))′ = algebraMap K[X] L (C a′)
    rw [hD, implicitDeriv_C]⟩

lemma zMap_deriv (p : K[X]) : (zMap K L p)′ =
    zMap K L (mapCoeffs p) + zMap K L (derivative p) * (zMap K L X)′ := by
  have := diffAlgInf w hD
  have h := deriv_aeval_eq (A := K) (algebraMap K[X] (AtInf L) X) p
  rw [← zMap_eq_aeval, ← zMap_eq_aeval, ← zMap_eq_aeval] at h
  exact h

variable [FaithfulSMul K[X] L]

lemma zInf_deriv (hw : w.natDegree ≤ 1) : (zMap K L X)′ =
    zMap K L X * zMap K L (-(C (w.coeff 1) + C (w.coeff 0) * X)) := by
  have ht : tE K L ≠ 0 := tE_ne_zero
  have htd : (tE K L)′ = algebraMap K[X] L (C (w.coeff 1)) * tE K L +
      algebraMap K[X] L (C (w.coeff 0)) := by
    rw [tE, hD, implicitDeriv_X]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hw]
    rw [map_add, map_mul]
  rw [zMap_X, Ring.inverse_eq_inv', Derivation.leibniz_inv, htd, map_neg, map_add, map_mul, zMap_C,
      zMap_C, zMap_X,
    smul_eq_mul]
  simp only [Ring.inverse_eq_inv']
  field_simp

end VerifiedRisch.R2
