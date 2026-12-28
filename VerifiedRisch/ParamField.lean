import VerifiedRisch.ConstField
import VerifiedRisch.KtRoots
import VerifiedRisch.ParSpan

/-!
# Parameters: `C(a)` as a field of constants

Let `C` be a field of constants with procedures (`ℚ`, a number field, or again a field built here).
`paramField` makes `C(a)`, `a` an indeterminate with `a′ = 0`, a field of constants with
procedures: rational null spaces and rational roots by expanding in powers of `a` (`ktRatNull`,
`ktRatRoots`), and roots in `C(a)` by `ktRoots`. So `ℚ(a)(x)`, `ℚ(a, b)(x)`, … are base levels, and
towers over them are decided by the same procedures.

The parameter is an indeterminate: an answer "not elementary" is about the generic `a`, and says
nothing about particular values of `a`.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- **The procedures over `C(a)`**, from those over `C`. -/
def paramOps (P : RischOps α) : RischOps (GFrac α) :=
  constOpsOf (P.O.nmonomial []) (ktRatNull P) (ktRatRoots P) (ktRoots P.O P.cRoots)

variable {K : Type u} [Field K] [Differential K]

/-- If `K` consists of constants and `t′ = 0`, then `K(t)` consists of constants. -/
lemma param_deriv {O : COps α} (M : CField α K O) (hK : ∀ a : K, a′ = 0) :
    letI := ratFuncOfDeriv (GPoly.toPoly M ([] : GPoly α))
    ∀ f : RatFunc K, f′ = 0 := by
  let _ := ratFuncOfDeriv (GPoly.toPoly M ([] : GPoly α))
  have hpoly : ∀ p : K[X], (algebraMap K[X] (RatFunc K) p)′ = 0 := fun p ↦ by
    rw [ratFuncOfDeriv_algebraMap, GPoly.toPoly_nil]
    have : implicitDeriv (0 : K[X]) p = 0 := by
      ext n; simp [implicitDeriv, hK]
    rw [this, map_zero]
  intro f
  rw [← RatFunc.num_div_denom f, div_eq_mul_inv, deriv_const_mul (hpoly _),
    deriv_inv_eq_zero (hpoly _), mul_zero]

/-- **`C(a)` is a `RischField`**, for a field `C` of constants that is one. -/
noncomputable def paramField [CharZero K] {P : RischOps α} (R : RischField K P)
    (hK : ∀ a : K, a′ = 0) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M ([] : GPoly α))
    RischField (RatFunc K) (paramOps P) :=
  letI := ratFuncOfDeriv (GPoly.toPoly R.M ([] : GPoly α))
  constRischFieldOf (param_deriv R.M hK) (CField.nmonomial R.M []) _ _ _ (ktRatNull_spec R [])
    (ktRatRoots_spec R [])
    (ktRoots_spec R (fun p hp c hc ↦ (R.cRoots_spec p (fun _ _ ↦ hK _) hp).2 c (hK c) hc) [])

end VerifiedRisch
