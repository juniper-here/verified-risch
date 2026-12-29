import VerifiedRisch.ConstBase

/-!
# Towers with roots over `ℚ(√2)`, `ℚ(a)` and `ℚ(√2)(a)`

The bases come from `ConstLevel.rat` by `ConstLevel.root` and `ConstLevel.param`; nothing here is special to them. `shiftLevel L c` is `K(x, √(x + c))`
over any such base, with every hypothesis proved; its lists of logarithms are chosen, not computed.
-/

open Polynomial Differential

namespace VerifiedRisch.Examples

open ConstLevel

section Shift

variable (L : ConstLevel) (hM : Function.Surjective L.R.M.sem) (c : L.α)

/-- `K(x, √(x + c))`, `K` a field of constants. -/
noncomputable def shiftLevel : RootLevel :=
  (L.ratFunc hM).sqrt ([c, L.P.O.one], [L.P.O.one]) (not_const_mul_sq_ratFunc (K := L.K) (xConst L.R.M L.const) (odd_degree_linear L.R.M c))
    (L.ratFunc_covered hM _)

/-- The integrator there answers `nonElem` exactly when there is no elementary integral. -/
theorem shiftLevel_decide (f : (shiftLevel L hM c).α) :
    HasElementaryIntegral ((shiftLevel L hM c).R.M.sem f) ↔ (shiftLevel L hM c).P.integrate f ≠ .nonElem := (shiftLevel L hM c).decide_iff f

end Shift

/-! ### `ℚ(√2)` -/

/-- `Z² − 2`. -/
def two : GPoly ℚ := sqrtC ratOps.O 2

lemma sqrtTwo_irr : Irreducible (GPoly.toPoly ratRischField.M two) := by
  rw [two, toPoly_sqrtC]
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb ↦ irrational_sqrt_two ⟨|b|, ?_⟩
  have h : (b : ℝ) ^ 2 = 2 := by exact_mod_cast (hb : b ^ 2 = (2 : ℚ))
  rw [Rat.cast_abs, ← h, Real.sqrt_sq_eq_abs]

/-- `ℚ(√2)`. -/
noncomputable def sqrtTwo : ConstLevel := rat.root two sqrtTwo_irr (monic_sqrt ratRischField.M 2)

lemma sqrtTwo_surjective : Function.Surjective sqrtTwo.R.M.sem := root_surjective _ rat_surjective _ _ _

/-- `ℚ(√2)(x, √(x + √2))`. -/
noncomputable def sqrtTwoTower : RootLevel := shiftLevel sqrtTwo sqrtTwo_surjective ([0, 1] : List ℚ)

/-! ### `ℚ(a)` and `ℚ(√2)(a)` -/

/-- `ℚ(a)(x, √(x + a))`. -/
noncomputable def paramTower : RootLevel := shiftLevel rat.param (param_surjective _ rat_surjective) (([0, 1], [1]) : List ℚ × List ℚ)

/-- `ℚ(√2)(a)(x, √(x + a))`. -/
noncomputable def sqrtTwoParamTower : RootLevel :=
  shiftLevel sqrtTwo.param (param_surjective _ sqrtTwo_surjective) (([[0], [1]], [[1]]) : List (List ℚ) × List (List ℚ))

end VerifiedRisch.Examples
