import VerifiedRisch.R2RbarDeriv

/-!
# `d` in terms of `O_∞` (milestone S5)

`deriv_wt_rep`: if `d` is the matrix of `δ` on `R̄` then `(w̃ₘ)′ = Σᵢ dₘᵢ w̃ᵢ + ε y` with `y ∈ O_∞`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K]
  {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F] [IsFractionRing K[X] F]
  {L : Type*} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L] [Algebra K[X] L]
  [FaithfulSMul K[X] L] [NzUnit K L] [Algebra F L]
  [IsScalarTower K[X] F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Algebra K L] [IsScalarTower K K[X] L] {n : ℕ}
  (w : K[X]) (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
  (hw : w.natDegree ≤ 1) (N : ND K F L n)

theorem deriv_wt_rep (d : Fin n → Fin n → K)
    (hd : ∀ i j, d i j = N.rbarBasis.repr (rbarDeriv F w hD hw (N.rbarBasis i)) j) (m : Fin n) :
    ∃ y ∈ oInf K L, (N.wt m)′ = ∑ i, algebraMap K[X] L (C (d m i)) * N.wt i +
      zMap K L X * y := by
  have key : rbarDeriv F w hD hw (N.rbarBasis m) = N.toR (d m) := by
    refine N.rbarBasis.repr.injective (Finsupp.ext fun l ↦ ?_)
    rw [← hd, ND.repr_toR]
  rw [ND.rbarBasis_apply, rbarDeriv_mk] at key
  have key2 : Ideal.Quotient.mk (Ideal.span {zO K L}) (oDeriv F w hD hw ⟨N.wt m, N.wt_mem m⟩) =
      Ideal.Quotient.mk (Ideal.span {zO K L}) (N.lin (d m)) := key
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at key2
  obtain ⟨a, ha⟩ := key2
  refine ⟨a, a.2, ?_⟩
  have := congrArg Subtype.val ha
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, ND.lin_coe, zO] at this
  have h2 : (N.wt m)′ = ((oDeriv F w hD hw ⟨N.wt m, N.wt_mem m⟩ : oInf K L) : L) := rfl
  have h3 : (N.wt m)′ = ∑ i, algebraMap K L (d m i) * N.wt i + (a : L) * zMap K L X := by
    rw [h2]; linear_combination (-1 : L) * this
  rw [h3, mul_comm (zMap K L X)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [IsScalarTower.algebraMap_apply K K[X] L, Polynomial.algebraMap_apply]
  rfl

end VerifiedRisch.R2
