import VerifiedRisch.R2RedProj
import VerifiedRisch.SeidInf3

/-!
# Seidenberg at infinity in a factor field (milestone H1)

For a reduced Artinian `L` over `F = Frac K[X]` with a derivation, every factor field `Fac L 𝔪`
satisfies the hypotheses of the field-case lemmas (`R2RedInst`). `intInf_deriv_fac` is
`SeidInf3.intInf_deriv` for the image of `x ∈ L` in a factor: the instances of the Dedekind
domains `integralClosure K[X] (Fac L 𝔪)` and `integralClosure K[X] (AtInf (Fac L 𝔪))` it uses
are found by inference.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [CommRing L] [IsReduced L]
  [Algebra K[X] L] [Differential L] [IsArtinianRing L]
  (F : Type*) [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F] [IsFractionRing K[X] F]
  [Algebra F L] [IsScalarTower K[X] F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]

/-- The structure `hD` (`t′ = w`) descends to every factor. -/
lemma hD_fac (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (I : MaximalSpectrum L) (p : K[X]) :
    (algebraMap K[X] (Fac L I) p)′ = algebraMap K[X] (Fac L I) (implicitDeriv w p) := by
  have e : ∀ q : K[X], algebraMap K[X] (Fac L I) q = Fac.mk I (algebraMap K[X] L q) :=
    fun _ ↦ rfl
  rw [e, e, Fac.deriv_mk, hD]

include F in
/-- **Seidenberg at infinity in a factor**: for `t′ = w`, `deg w ≤ 1`, the derivative of an
element integral at infinity in `Fac L 𝔪` is integral at infinity. -/
theorem intInf_deriv_fac (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hw : w.natDegree ≤ 1) (I : MaximalSpectrum L) (x : L)
    (hx : IntInf K (Fac L I) (Fac.mk I x)) : IntInf K (Fac L I) (Fac.mk I x)′ := by
  have := Fac.faithfulSMul I F K[X]
  exact intInf_deriv F w (hD_fac w hD I) hw _ hx

end VerifiedRisch.R2
