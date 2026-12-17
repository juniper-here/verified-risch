import VerifiedRisch.R2RedInfD
import VerifiedRisch.R2BoundAuto

/-!
# The bound lemmas for a reduced curve algebra (milestone H4)

Each field-case bound lemma is applied factor by factor: `L` is the product of the fields
`Fac L 𝔪` (`R2RedProj`), the data descends to every factor (`R2RedInst`), and integrality,
and integrality at infinity, are checked factor by factor.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [CommRing L] [IsReduced L]
  [Algebra K[X] L] [Differential L] [IsArtinianRing L] [FaithfulSMul K[X] L] [NzUnit K L]
  (F : Type*) [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F] [IsFractionRing K[X] F]
  [Algebra F L] [IsScalarTower K[X] F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]

include F in
/-- **Seidenberg at infinity for a reduced `L`**: the derivative of an element integral at
infinity is integral at infinity. -/
theorem intInf_deriv_red (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hw : w.natDegree ≤ 1) {x : L} (hx : IntInf K L x) : IntInf K L x′ := by
  refine (intInf_iff_forall_factor _).2 fun I ↦ ?_
  rw [← Fac.deriv_mk]
  exact intInf_deriv_fac F w hD hw I x ((intInf_iff_forall_factor x).1 hx I)

omit [CharZero K] [FiniteDimensional F L] [Algebra.IsSeparable F L] in
lemma mk_ringInverse (I : MaximalSpectrum L) {u : L} (hu : IsUnit u) :
    Fac.mk I (Ring.inverse u) = (Fac.mk I u)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]

section Auto

open GPoly Ech IsDedekindDomain

variable {α : Type*} {P : RischOps α} (R : RischField K P)

attribute [local instance] algKL towerKL

local notation "alg" => algebraMap K[X] L
local notation "tp" => GPoly.toPoly R.M

include F in
/-- **`rdeAuto`'s denominator bound for a reduced `L`**: `Q Z` is integral over `K[t]`. -/
theorem rdeAuto_QZ_integral_red (n : ℕ) (fs : Row α)
    (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α)
    (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α) (gs : List (El α))
    (hηok : exp = true → R.ldrOk (R.M.sem η))
    (hD : ∀ p : K[X], (alg p)′ = alg (implicitDeriv (tp (ktW P.O exp η)) p))
    (hW : NoNewConst (tp (ktW P.O exp η))) (hH : tp (denH P.O n o gs) ≠ 0) {Z G : L}
    (hZG : Z′ + alg (tp (fracF P.O exp fr).1) * Ring.inverse (alg (tp (fracF P.O exp fr).2.1)) * Z
      = G)
    (hHG : IsIntegral K[X] (alg (tp (denH P.O n o gs)) * G)) :
    IsIntegral K[X] (alg (tp (rdeAuto n fs P prdeR exp η o e fr gs).1) * Z) := by
  have hfq : tp (fracF P.O exp fr).2.1 ≠ 0 := (normFrac_spec R.M fr).2.1.ne_zero
  have hu : IsUnit (alg (tp (fracF P.O exp fr).2.1)) := NzUnit.isUnit_algebraMap hfq
  have hmk : ∀ (I : MaximalSpectrum L) (q : K[X]),
      algebraMap K[X] (Fac L I) q = Fac.mk I (algebraMap K[X] L q) := fun _ _ ↦ rfl
  rw [isIntegral_iff_forall_factor]
  intro I
  have := Fac.faithfulSMul I F K[X]
  have : IsDedekindDomain (integralClosure K[X] (Fac L I)) :=
    integralClosure.isDedekindDomain K[X] F (Fac L I)
  have : IsFractionRing (integralClosure K[X] (Fac L I)) (Fac L I) :=
    integralClosure.isFractionRing_of_finite_extension F (Fac L I)
  have : Module.Finite K[X] (integralClosure K[X] (Fac L I)) :=
    IsIntegralClosure.finite K[X] F (Fac L I) (integralClosure K[X] (Fac L I))
  have hZ' := congrArg (Fac.mk I) hZG
  rw [map_add, map_mul, map_mul, mk_ringInverse I hu, ← Fac.deriv_mk, ← hmk, ← hmk] at hZ'
  have hi : IsIntegral K[X] (algebraMap K[X] (Fac L I) (tp (denH P.O n o gs)) * Fac.mk I G) := by
    rw [hmk, ← map_mul]; exact hHG.map (Fac.mkₐ I K[X])
  obtain ⟨y, hy⟩ := rdeAuto_QZ_integral R n fs prdeR exp η o e fr gs hηok (hD_fac _ hD I) hW
    hH
    (Z := Fac.mk I Z) (G := Fac.mk I G) (by rw [← div_eq_mul_inv] at hZ'; exact hZ')
    fun v ↦ by
      simpa using v.valuation_le_one (K := Fac L I) (⟨_, hi⟩ : integralClosure K[X] (Fac L I))
  rw [map_mul, ← hmk, ← hy]
  exact y.2

end Auto

end VerifiedRisch.R2
