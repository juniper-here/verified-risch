import VerifiedRisch.R2Decide
import VerifiedRisch.NewConst

open Polynomial Differential

/-! ## Piece 8: denominators at the finite places -/

namespace VerifiedRisch.R2
open GPoly Ech

/-- **A denominator for the solutions of `y′ + a y = Σ cⱼ gⱼ` on the curve**, at the finite places: `a` and the `gⱼ` are elements of the
curve `θⁿ + Σ fsᵢ θⁱ = 0` over `K(t)`. -/
def rdeDenL {α : Type*} (P : RischOps α) (n : ℕ) (fs : Row α) (exp : Bool) (η : α) (a : El α) (gs : List (El α)) : GPoly α :=
  sorry

theorem rdeDenL_spec {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P) {L F : Type*} [Field L]
    [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L] [Field F] [Algebra K[X] F]
    [IsFractionRing K[X] F] [Algebra F L] [IsScalarTower K[X] F L] [FiniteDimensional F L] {θ : L} {k : ℕ} {fs : Row α}
    (S : Setup R.M θ k fs) (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) (exp : Bool) (η : α)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (GPoly.toPoly R.M (ktW P.O exp η)) p))
    (hW : NoNewConst (GPoly.toPoly R.M (ktW P.O exp η))) (a : El α) (ha : ElOk R.M k a) (gs : List (El α))
    (hgs : ∀ g ∈ gs, ElOk R.M k g) (c : ℕ → K) (y : L)
    (hy : y′ + esem R.M θ k a * y = ∑ j ∈ Finset.range gs.length, algebraMap K L (c j) * esem R.M θ k (gs.getD j ([P.O.one], []))) :
    GPoly.toPoly R.M (rdeDenL P (k + 1) fs exp η a gs) ≠ 0 ∧ ∃ N : ℕ, (exp = false → N = 0) ∧
      IsIntegral K[X] (algebraMap K[X] L (GPoly.toPoly R.M (rdeDenL P (k + 1) fs exp η a gs) * X ^ N) * y) := by
  sorry
end VerifiedRisch.R2
