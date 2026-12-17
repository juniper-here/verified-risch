import VerifiedRisch.R2Sem
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.Separable

/-!
# The variable at infinity (milestone 2, step 4e)

For a field `E` over `K[t]` (`t` sent to `tE`), `zMap : K[X] → E` sends `X` to `z = 1/t`.
`AtInf E` is `E` with `K[X]` acting through `zMap`; Round 2 runs there at the prime `z`.
`zMap_reflect`: a polynomial in `t` of degree `≤ N` is `t^N` times its reflection in `z`.
`InfInt f`: `f = a(z)/b(z)` with `b(0) ≠ 0` (`f` has no pole at infinity).
`IntInf x`: some `s(z)` with `s(0) ≠ 0` makes `x` integral over `K[z]`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable (K : Type*) [Field K] (E : Type*) [CommRing E] [Algebra K[X] E]

/-- The image of `t`. -/
noncomputable def tE : E := algebraMap K[X] E X

/-- `K[X] → E`, `X ↦ 1/t`. -/
noncomputable def zMap : K[X] →+* E := eval₂RingHom ((algebraMap K[X] E).comp C) (Ring.inverse
    (tE K E))

/-- `f` has no pole at infinity: `f = a(1/t)/b(1/t)` with `b(0) ≠ 0`. -/
def InfInt (f : E) : Prop := ∃ a b : K[X], b.coeff 0 ≠ 0 ∧ f * zMap K E b = zMap K E a

/-- `x` is integral at infinity: some `s(1/t)` with `s(0) ≠ 0` makes it integral over `K[1/t]`. -/
def IntInf (x : E) : Prop := ∃ s : K[X], s.coeff 0 ≠ 0 ∧ (zMap K E).IsIntegralElem (zMap K E s * x)

variable {K E}

lemma algebraMap_eq_eval₂ (f : K[X]) :
    algebraMap K[X] E f = eval₂ ((algebraMap K[X] E).comp C) (tE K E) f := by
  conv_lhs => rw [← eval₂_C_X (p := f)]
  rw [hom_eval₂]; rfl

lemma zMap_C (a : K) : zMap K E (C a) = algebraMap K[X] E (C a) := by simp [zMap]

lemma zMap_X : zMap K E X = Ring.inverse (tE K E) := by simp [zMap]

variable [FaithfulSMul K[X] E] [NzUnit K E]

lemma tE_ne_zero : tE K E ≠ 0 := by
  rw [tE, ← map_zero (algebraMap K[X] E)]
  exact (FaithfulSMul.algebraMap_injective K[X] E).ne X_ne_zero

lemma tE_isUnit : IsUnit (tE K E) := NzUnit.isUnit_algebraMap X_ne_zero

lemma zMap_eq_inv (f : K[X]) : letI := tE_isUnit (K := K) (E := E) |>.nonempty_invertible.some
    zMap K E f = eval₂ ((algebraMap K[X] E).comp C) (⅟(tE K E)) f := by
  letI := tE_isUnit (K := K) (E := E) |>.nonempty_invertible.some
  rw [zMap, coe_eval₂RingHom, Ring.inverse_invertible]

/-- **A polynomial in `t` is `t^N` times its reflection in `1/t`.** -/
lemma zMap_reflect (N : ℕ) (f : K[X]) (hf : f.natDegree ≤ N) :
    zMap K E (reflect N f) * tE K E ^ N = algebraMap K[X] E f := by
  let := tE_isUnit (K := K) (E := E) |>.nonempty_invertible.some
  rw [algebraMap_eq_eval₂, ← eval₂_reflect_mul_pow _ _ N f hf, zMap_eq_inv]

/-- **The reverse**: a polynomial in `1/t` is `(1/t)^N` times its reflection in `t`. -/
lemma reflect_zMap (N : ℕ) (f : K[X]) (hf : f.natDegree ≤ N) :
    algebraMap K[X] E (reflect N f) * Ring.inverse (tE K E) ^ N = zMap K E f := by
  let := tE_isUnit (K := K) (E := E) |>.nonempty_invertible.some
  rw [zMap_eq_inv, ← eval₂_reflect_mul_pow _ _ N f hf, invOf_invOf, algebraMap_eq_eval₂,
    Ring.inverse_invertible]

lemma zMap_injective : Function.Injective (zMap K E) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h := reflect_zMap (E := E) f.natDegree f le_rfl
  rw [hf] at h
  have hu : IsUnit (Ring.inverse (tE K E) ^ f.natDegree) := tE_isUnit.ringInverse.pow _
  have h' : algebraMap K[X] E (reflect f.natDegree f) = 0 := hu.mul_left_eq_zero.1 ?_
  · have := (FaithfulSMul.algebraMap_injective K[X] E) (h'.trans (map_zero _).symm)
    have h2 := congrArg (reflect f.natDegree) this
    rwa [reflect_reflect, reflect_zero] at h2
  · exact h

lemma zMap_ne_zero {f : K[X]} (hf : f ≠ 0) : zMap K E f ≠ 0 :=
  fun h ↦ hf (zMap_injective (h.trans (map_zero _).symm))

lemma zMap_isUnit {f : K[X]} (hf : f ≠ 0) : IsUnit (zMap K E f) := by
  have h := reflect_zMap (E := E) f.natDegree f le_rfl
  rw [← h]
  refine (NzUnit.isUnit_algebraMap fun h0 ↦ hf ?_).mul (tE_isUnit.ringInverse.pow _)
  have h2 := congrArg (reflect f.natDegree) h0
  rwa [reflect_reflect, reflect_zero] at h2

/-! ### `E` with `K[X]` acting through `1/t` -/

variable (E) in
/-- `E`, with `K[X]` acting through `X ↦ 1/t`. -/
def AtInf : Type _ := E

instance : CommRing (AtInf E) := ‹CommRing E›

instance {E : Type*} [Field E] : Field (AtInf E) := ‹Field E›

noncomputable instance : Algebra K[X] (AtInf E) := (zMap K E).toAlgebra

/-- The identity map into `AtInf E`. -/
def toInf (x : E) : AtInf E := x

/-- The identity map out of `AtInf E`. -/
def ofInf (x : AtInf E) : E := x

@[simp] lemma ofInf_toInf (x : E) : ofInf (toInf x) = x := rfl
@[simp] lemma toInf_ofInf (x : AtInf E) : toInf (ofInf x) = x := rfl

lemma algebraMap_atInf (f : K[X]) : algebraMap K[X] (AtInf E) f = toInf (zMap K E f) := rfl

instance : FaithfulSMul K[X] (AtInf E) :=
  (faithfulSMul_iff_algebraMap_injective K[X] (AtInf E)).2
    (show Function.Injective (zMap K E) from zMap_injective)

instance [IsReduced E] : IsReduced (AtInf E) := ‹IsReduced E›

instance : NzUnit K (AtInf E) :=
  ⟨fun _ hp ↦ (zMap_isUnit (K := K) (E := E) hp : _)⟩

instance : NoZeroSMulDivisors K[X] (AtInf E) := NzUnit.noZeroSMulDivisors (K := K)

lemma smul_atInf (c : K[X]) (x : AtInf E) : c • x = toInf (zMap K E c * ofInf x) := rfl

/-! ### A tower `K[X] → F → L` at infinity -/

section Tower

variable {F L : Type*} [Field F] [CommRing L] [Algebra K[X] F] [Algebra K[X] L] [Algebra F L]
  [IsScalarTower K[X] F L] [FaithfulSMul K[X] F]

instance : Algebra (AtInf F) (AtInf L) := inferInstanceAs (Algebra F L)

lemma algebraMap_atInf_tower (x : AtInf F) :
    algebraMap (AtInf F) (AtInf L) x = toInf (algebraMap F L (ofInf x)) := rfl

lemma tE_tower : algebraMap F L (tE K F) = tE K L := by
  rw [tE, tE, ← IsScalarTower.algebraMap_apply]

lemma tE_inv_tower : algebraMap F L (tE K F)⁻¹ = Ring.inverse (tE K L) := by
  have i1 := (tE_isUnit (K := K) (E := F)).nonempty_invertible.some
  have i2 : Invertible (algebraMap F L (tE K F)) := i1.map (algebraMap F L)
  rw [← Ring.inverse_eq_inv', Ring.inverse_invertible, map_invOf, ← Ring.inverse_invertible,
    tE_tower]

lemma zMap_tower (f : K[X]) : algebraMap F L (zMap K F f) = zMap K L f := by
  have i1 := (tE_isUnit (K := K) (E := F)).nonempty_invertible.some
  have i2 : Invertible (algebraMap F L (tE K F)) := i1.map (algebraMap F L)
  rw [zMap, coe_eval₂RingHom, hom_eval₂, Ring.inverse_invertible, map_invOf,
    ← Ring.inverse_invertible, tE_tower, zMap, coe_eval₂RingHom]
  congr 1
  ext a
  simp [← IsScalarTower.algebraMap_apply]

instance : IsScalarTower K[X] (AtInf F) (AtInf L) :=
  IsScalarTower.of_algebraMap_eq (R := K[X]) (S := AtInf F) (A := AtInf L) fun f ↦ by
    show zMap K L f = algebraMap F L (zMap K F f)
    exact (zMap_tower (F := F) (L := L) f).symm

instance [Algebra.IsSeparable F L] : Algebra.IsSeparable (AtInf F) (AtInf L) :=
  inferInstanceAs (Algebra.IsSeparable F L)

instance [IsFractionRing K[X] F] : IsFractionRing K[X] (AtInf F) := by
  refine IsFractionRing.of_field K[X] (AtInf F) fun z ↦ ?_
  obtain ⟨p, q, hq, h⟩ := IsFractionRing.div_surjective K[X] (ofInf z)
  set N := max p.natDegree q.natDegree
  refine ⟨reflect N p, reflect N q, ?_⟩
  rw [algebraMap_atInf, algebraMap_atInf]
  show ofInf z = zMap K F (reflect N p) / zMap K F (reflect N q)
  have ht := pow_ne_zero N (tE_ne_zero (K := K) (E := F))
  rw [← h, ← zMap_reflect N p (le_max_left _ _), ← zMap_reflect N q (le_max_right _ _),
    mul_div_mul_right _ _ ht]

end Tower

end VerifiedRisch.R2
