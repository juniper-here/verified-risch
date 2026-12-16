import VerifiedRisch.SeidInf2

/-!
# Seidenberg at infinity

`intInf_deriv`: for `t′ = w` with `deg w ≤ 1`, the derivative of an element of `L` integral at
infinity is integral at infinity. The integral closure of `K[z]` (`z = 1/t`) in `L` is a Dedekind
domain finite over `K[z]`; `place_step` holds at every place over `z = 0`, and
`deriv_of_places` (lying over) turns that into a denominator `s(z)` with `s(0) ≠ 0`.
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open Seid

variable {K : Type*} [Field K] [Differential K] {L : Type*} [Field L] [Algebra K[X] L]
  [Differential L] [FaithfulSMul K[X] L]
variable {F : Type*} [Field F] [Algebra K[X] F] [Algebra F L] [IsScalarTower K[X] F L]
  [FaithfulSMul K[X] F] [IsFractionRing K[X] F] [FiniteDimensional F L] [Algebra.IsSeparable F L]

attribute [local instance] algKInf towerKInf

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "ιB" => algebraMap (integralClosure K[X] (AtInf L)) (AtInf L)

lemma not_mem_span_X_iff (s : K[X]) : s ∉ Ideal.span {X} ↔ s.coeff 0 ≠ 0 := by
  rw [Ideal.mem_span_singleton, X_dvd_iff]

variable (F) in
include F in
/-- **Seidenberg at infinity.** For `t′ = w` with `deg w ≤ 1`, the derivative of an element
integral at infinity is integral at infinity. -/
theorem intInf_deriv [CharZero K] (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hw : w.natDegree ≤ 1) (x : L) (hx : IntInf K L x) : IntInf K L x′ := by
  have : FiniteDimensional (AtInf F) (AtInf L) := inferInstanceAs (FiniteDimensional F L)
  have : IsDedekindDomain BI := integralClosure.isDedekindDomain K[X] (AtInf F) (AtInf L)
  have : IsFractionRing BI (AtInf L) :=
    integralClosure.isFractionRing_of_finite_extension (AtInf F) (AtInf L)
  have : Module.Finite K[X] BI := IsIntegralClosure.finite K[X] (AtInf F) (AtInf L) BI
  have hinj : Function.Injective (algebraMap K[X] BI) := fun p q h ↦
    zMap_injective (E := L) (congrArg ιB h)
  have hP : Ideal.span {(X : K[X])} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact X_ne_zero
  have : (Ideal.span {(X : K[X])}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  obtain ⟨s, hs0, hsx⟩ := hx
  obtain ⟨s', hs', b, hb⟩ := deriv_of_places (B := BI) (L := AtInf L) hinj (Ideal.span {X}) hP
    (place_step w hD hw) ⟨s, (not_mem_span_X_iff s).2 hs0, ⟨toInf (zMap K L s * x), hsx⟩, rfl⟩
  refine ⟨s', (not_mem_span_X_iff s').1 hs', ?_⟩
  have hb' : toInf (zMap K L s' * x′) = ιB b := hb
  rw [show zMap K L s' * x′ = ιB b from hb']
  exact b.2

end VerifiedRisch.R2
