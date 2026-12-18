import VerifiedRisch.R2SDerivLin
import VerifiedRisch.R2SDerivM
import VerifiedRisch.R2SSetup

/-!
# The true derivation `D₀` of the `s`-curve (milestone S4b)

`D₀ = SB.diff g₀` with `m g₀ = w` (`D₀ s = w / m`). Then `m D₀` on `K[s]` is `dPs m w`
(`hdP_dPs`), the hypothesis of `elDerivM_spec`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
  {k E : ℕ} {P : ℕ → K[X]}

local notation "tp" => GPoly.toPoly M

/-- **`m D₀ c = dPs m w c`** on polynomials in `s`. -/
lemma hdP_dPs (m w : GPoly α) (g : RatFunc K) (hsep : (sPoly K k E P).Separable)
    (hg : algebraMap K[X] (RatFunc K) (tp m) * g = algebraMap K[X] (RatFunc K) (tp w))
    (c : GPoly α) :
    algebraMap K[X] (SB K k E P) (tp (dPs O m w c)) =
      algebraMap K[X] (SB K k E P) (tp m) *
        (SB.diff g hsep).deriv (algebraMap K[X] (SB K k E P) (tp c)) := by
  have hA : ∀ q : K[X], (SB.diff g hsep).deriv (algebraMap K[X] (SB K k E P) q) =
      algebraMap K[X] (SB K k E P) (mapCoeffs q) +
        algebraMap (RatFunc K) (SB K k E P) g * algebraMap K[X] (SB K k E P) (derivative q) := by
    intro q
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E P), SB.diff_algebraMap]
    let _ := ratDiff g
    rw [ratDiff_algebraMap, map_add, map_mul,
      ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E P),
      ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E P)]
  have hg' := congrArg (algebraMap (RatFunc K) (SB K k E P)) hg
  rw [map_mul, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E P),
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E P)] at hg'
  rw [hA, dPs, GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_mul, GPoly.toPoly_mapD,
    GPoly.toPoly_derivX, map_add, map_mul, map_mul]
  linear_combination (-(algebraMap K[X] (SB K k E P) (derivative (tp c)))) * hg'

end VerifiedRisch.R2
