import VerifiedRisch.R2SSetup

/-!
# The polynomials of the `s`-curve derivation (milestone S5)

`tp (ramM)`, `tp (ramW)`, `tp (ktW)` as polynomials: `s′ = (η/E) s` (exp) or `(η/E) s^(1−E)`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma tp_ramM (exp : Bool) (E : ℕ) :
    tp (ramM O exp E) = if exp then 1 else X ^ (E - 1) := by
  cases exp <;> simp [ramM, GPoly.toPoly_monomial, M.sem_one, GPoly.toPoly_cons,
    GPoly.toPoly_nil]

lemma tp_ramW (exp : Bool) (η : α) (E : ℕ) :
    tp (ramW O exp η E) = if exp then C (M.sem η / E) * X else C (M.sem η / E) := by
  cases exp <;> simp [ramW, GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_mul, M.sem_inv,
    M.sem_natCast, M.sem_zero, div_eq_mul_inv, mul_comm]

lemma tp_ktW (exp : Bool) (η : α) :
    tp (ktW O exp η) = if exp then C (M.sem η) * X else C (M.sem η) := by
  cases exp <;> simp [ktW, GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_zero]

end VerifiedRisch.R2
