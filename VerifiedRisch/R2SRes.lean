import VerifiedRisch.R2SSetup
import VerifiedRisch.R2InfOne
import VerifiedRisch.KtDeg

/-!
# The residue algebra of the `s`-curve (milestone S4, first half)

For the ring `B = K(s)[Y]/(P)` of the `s`-curve with the derivation `D₁` (`D₁|K = ′`,
`D₁ s = w̃` of degree `≤ 1`: `w̃ = ktW O exp ηE`), `resAlg_one_spec` applies: `R̄ₛ = RBar K B` is a
residue algebra for `resTableG … fsS oS eS` with the matrix `resDeriv … w̃ oS eS` of `δ₁`, and
`resOne` is the coordinates of `1` (`sResAlg`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)

lemma natDegree_ktW_le (exp : Bool) (η : α) : (GPoly.toPoly M (ktW O exp η)).natDegree ≤ 1 := by
  refine (natDegree_toPoly_le M _).trans ?_
  cases exp <;> simp [ktW]

/-- **`R̄ₛ` for `D₁`.** -/
theorem sResAlg {k E : ℕ} (hE : 0 < E) (fs : Row α) (S : rsem M fs ∈ supp (k + 1))
    (hsep : (sPoly K k E (rsem M fs)).Separable) (exp : Bool) (η : α) :
    letI := SB.diff (algebraMap K[X] (RatFunc K) (GPoly.toPoly M (ktW O exp η))) hsep
    haveI : IsReduced (SB K k E (rsem M fs)) := SB.isReduced_of_squarefree _ hsep.squarefree
    ∃ o es, normBasis O (k + 1) (fs.map (spread O E)) = some (o, es) ∧
      ∃ N : ND K (RatFunc K) (SB K k E (rsem M fs)) (k + 1),
      IsResAlg M (k + 1) N.rbarBasis (rbarDeriv (RatFunc K) (GPoly.toPoly M (ktW O exp η))
        (SB.diff_hD _ hsep) (natDegree_ktW_le M exp η))
        (resTableG O (k + 1) (fs.map (spread O E)) o es)
        (resDeriv O (k + 1) (fs.map (spread O E)) (ktW O exp η) o es) ∧
      ∀ l : Fin (k + 1), M.sem ((resOne O (k + 1) o es).getD l O.zero) = N.rbarBasis.repr 1 l := by
  let := SB.diff (algebraMap K[X] (RatFunc K) (GPoly.toPoly M (ktW O exp η))) hsep
  have : IsReduced (SB K k E (rsem M fs)) := SB.isReduced_of_squarefree _ hsep.squarefree
  have S' := sSetup M hE fs S
  exact resAlg_one_spec S' SB.powBasis_span (sInvOk M hE fs S hsep) (ktW O exp η)
    (SB.diff_hD _ hsep) (natDegree_ktW_le M exp η)

end VerifiedRisch.R2
