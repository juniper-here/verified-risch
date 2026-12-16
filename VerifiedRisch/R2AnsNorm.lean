import VerifiedRisch.R2AnsSpec
import VerifiedRisch.R2NormFinal

/-!
# Step 7: the parametric Risch equation on a curve over the constants, end to end

`prdeNB` computes the basis normal at infinity (`normBasis`) and runs `prdeAns` on it;
`prdeNB_spec`: it meets `PRDESpec`, with no hypothesis on the basis left.
-/

open Polynomial Differential

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

/-- **The parametric Risch equation `y′ + (fr.1/fr.2) y = Σ cₘ gₘ` on the curve `fs` over the
constants**: the ansatz basis and the linear conditions, on the basis normal at infinity. -/
def prdeNB {α : Type*} (n : ℕ) (fs : Row α) (P : RischOps α) (fr : GPoly α × GPoly α)
    (gs : List (El α)) : List (El α) × List (List α) :=
  match normBasis P.O n fs with
  | some (o, es) => prdeAns n fs P o es fr gs
  | none => ([], [])

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {P : RischOps α}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L]
  [IsScalarTower K K[X] L] [CharZero L] [Differential L] [DifferentialAlgebra K L]
  {θ : L} {k : ℕ} {fs : Row α}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]

/-- **`prdeNB` meets its specification.** `L = F(θ)` with `θ` integral over `K[x]` of degree
`k + 1` (`Setup`), constants `K`, `x′ = 1`, `L / F` separable. -/
theorem prdeNB_spec (R : RischField K P) (S : Setup R.M θ k fs) (hC : ∀ c : K, c′ = 0)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (derivative p))
    (hK : ∀ y : L, y′ = 0 → ∃ c : K, y = algebraMap K L c)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk P.O (k + 1) fs ([P.O.one], fYRow P.O (k + 1) fs) = true)
    (fr : GPoly α × GPoly α) (hfr : toPoly R.M fr.2 ≠ 0) (gs : List (El α))
    (hgs : ∀ g ∈ gs, ElOk R.M k g) :
    PRDESpec (algebraMap K[X] L (toPoly R.M fr.1) / algebraMap K[X] L (toPoly R.M fr.2))
      (gs.map (esem R.M θ k)) ((prdeNB (k + 1) fs P fr gs).1.map (esem R.M θ k))
      ((prdeNB (k + 1) fs P fr gs).2.map fun ρ ↦ ρ.map fun a ↦ algebraMap K L (R.M.sem a)) := by
  obtain ⟨o, es, hN, hd, -, ⟨hl, hs⟩, hint, hli, hnorm⟩ := normBasis_spec F S hsp
  simp only [prdeNB, hN]
  exact prdeAns_spec' F R S hC hD hK hsp hinv o hl hs hd (det_ne_zero_of_li R.M hl hs hd hli) hint
    es hnorm fr hfr gs hgs

end VerifiedRisch.R2
