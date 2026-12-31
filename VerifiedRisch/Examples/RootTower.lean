import VerifiedRisch.ExtCovers

/-!
# Towers with roots over `ℚ`

`sqrtLevel` is `ℚ(x, √(x + 1))` and `expSqrtLevel` is `ℚ(x, √x, exp x, √(exp x + 1))`, both from `RootLevel.rat` by the steps of `ExtTower`, with
every hypothesis proved. The covering logarithms come from `exists_covOk`, which does not compute them. In the first, `1/((x² − 2)√(x + 1))` has its
poles where `x² = 2`: the logarithms that cover the units there need constants that `ℚ` does not have. `sqrtF_answer` runs the integrator with a list
given by hand.
-/

open Polynomial Differential

namespace VerifiedRisch.Examples

/-! ### `ℚ(x)` -/

/-- `ℚ(x)`. -/
noncomputable def xLevel : RootLevel := RootLevel.rat.adjoinX RootLevel.rat_surjective rat_deriv

lemma xLevel_surjective : Function.Surjective xLevel.R.M.sem := RootLevel.adjoinX_surjective _ _ _

lemma xLevel_covered : ∀ Fc, xLevel.Covered Fc := RootLevel.rat.adjoinX_covered RootLevel.rat_surjective rat_deriv fun _ ↦ trivial

/-! ### `ℚ(x, √(x + 1))` -/

/-- `x + 1`. -/
def xa : GFrac ℚ := ([1, 1], [1])

lemma xa_ok : ∀ c b : xLevel.K, c′ = 0 → c * b ^ 2 ≠ xLevel.R.M.sem xa :=
  not_const_mul_sq_ratFunc (K := ℚ) (xConst ratRischField.M rat_deriv) (odd_degree_linear ratRischField.M 1)

/-- `ℚ(x, √(x + 1))`. -/
noncomputable def sqrtLevel : RootLevel := xLevel.sqrt xa xa_ok (xLevel_covered _)

/-- `1/((x² − 2)√(x + 1))`, written `√(x + 1)/((x² − 2)(x + 1))`. -/
def sqrtF : GPoly (GFrac ℚ) := [([], [1]), ([1], [-2, -2, 1, 1])]

/-- The integrator of `sqrtLevel` is right on `1/((x² − 2)√(x + 1))`. Its lists of logarithms are chosen, not computed. -/
theorem sqrtF_decide : HasElementaryIntegral (sqrtLevel.R.M.sem sqrtF) ↔ sqrtLevel.P.integrate sqrtF ≠ .nonElem := sqrtLevel.decide_iff sqrtF

/-- `log(√(x + 1) − γ)`, `γ⁴ − 2γ² − 1 = 0`, for every denominator. -/
def sqrtLogs : CovFun ℚ := fun _ _ _ _ _ ↦ ([[-1], [], [-2], [], [1]], [[([[1]], [[], [[1]]]), ([[1]], [[[-1]], []])]])

/-- The coefficients `C` of the log terms with a coefficient `≠ 0`: polynomials in `γ`, their coefficients (here numbers) as numerators. -/
def coeffs : IntResult (GPoly (GFrac ℚ)) → List (List (List (List ℚ)))
  | .nonElem => []
  | .elem _ l => (l.map fun l ↦ l.C.map (List.map Prod.fst)).filter fun c ↦ c.any fun c ↦ c.any fun a ↦ !a.isEmpty

/-- The coefficients the integrator finds with the list `sqrtLogs`: only `(3γ − γ³)/4`, which stands for
`∫ dx/((x² − 2)√(x + 1)) = Σ (3γ − γ³)/4 · log(√(x + 1) − γ)` over the roots of `γ⁴ − 2γ² − 1`. The theorem is about the output of the run;
that `sqrtLogs` covers is not proved. -/
theorem sqrtF_answer : coeffs (((constExt ratOps facRatZ).step ratOps false ratOps.O.one (xStep ratOps (constExt ratOps facRatZ) sqrtLogs)).int
    (sqrtC (xOps ratOps).O xa) sqrtF) = [[[], [[3 / 4]]], [[], [], [], [[-1 / 4]]]] := by
  native_decide

/-! ### `ℚ(x, √x, exp x, √(exp x + 1))` -/

/-- `x`. -/
def xc : GFrac ℚ := ([0, 1], [1])

lemma xc_ok : ∀ c b : xLevel.K, c′ = 0 → c * b ^ 2 ≠ xLevel.R.M.sem xc :=
  not_const_mul_sq_ratFunc (K := ℚ) (xConst ratRischField.M rat_deriv) (odd_degree_linear ratRischField.M 0)

/-- `ℚ(x, √x)`. -/
noncomputable def rootXLevel : RootLevel := xLevel.sqrt xc xc_ok (xLevel_covered _)

lemma rootXLevel_surjective : Function.Surjective rootXLevel.R.M.sem := xLevel.sqrt_surjective xLevel_surjective _ _ _

lemma rootXLevel_covered : ∀ Fc, rootXLevel.Covered Fc := fun _ _ H _ ↦ xLevel_covered H

lemma xc_deriv : (xLevel.R.M.sem xc)′ = 1 := by
  let _ := ratFuncOfDeriv (GPoly.toPoly ratRischField.M (xW ratOps.O))
  have h : GFrac.sem ratRischField.M ([ratOps.O.zero, ratOps.O.one], [ratOps.O.one]) = algebraMap ℚ[X] (RatFunc ℚ) X := by
    simp [GFrac.sem, CField.sem_one, CField.sem_zero]
  change (GFrac.sem ratRischField.M ([ratOps.O.zero, ratOps.O.one], [ratOps.O.one]))′ = 1
  rw [h, ratFuncOfDeriv_algebraMap, toPoly_xW, implicitDeriv_X, map_one]

/-- `exp x` brings no new constants. -/
lemma expX_const : NoNewConst (GPoly.toPoly rootXLevel.R.M (ktW rootXLevel.P.O true (ktEta rootXLevel.P.O true [xc]))) := by
  have := Fact.mk (irreducible_sqrt xc_ok)
  have := Fact.mk (monic_sqrt xLevel.R.M xc)
  have h : (rootXLevel.R.M.sem [xc])′ = 1 :=
    ((congrArg (·′) (sem_singleton xLevel.R.M (sqrtC xLevel.P.O xc) xc)).trans (deriv_algebraMap _)).trans
      ((congrArg _ xc_deriv).trans (map_one _))
  have key : ∀ (A : Type) [Field A] [Differential A] [Algebra xLevel.K A] [DifferentialAlgebra xLevel.K A] [FiniteDimensional xLevel.K A],
      NoNewConst (C (1 : A) * X) := noNewConst_exp_x (K := ℚ) rat_deriv (toPoly_xW _)
  exact (toPoly_exp_of_deriv rootXLevel.R.M _ h).symm ▸ key (AL xLevel.R.M (sqrtC xLevel.P.O xc))

/-- `ℚ(x, √x, exp x)`. -/
noncomputable def expLevel : RootLevel := rootXLevel.adjoinExt rootXLevel_surjective true [xc] (by simp) expX_const

/-- `exp x + 1`. -/
noncomputable def ea : GFrac (GPoly (GFrac ℚ)) := ([rootXLevel.P.O.one, rootXLevel.P.O.one], [rootXLevel.P.O.one])

lemma ea_ok : ∀ c b : expLevel.K, c′ = 0 → c * b ^ 2 ≠ expLevel.R.M.sem ea :=
  not_const_mul_sq_ratFunc (K := rootXLevel.K) expX_const (odd_degree_linear rootXLevel.R.M _)

/-- `ℚ(x, √x, exp x, √(exp x + 1))`. -/
noncomputable def expSqrtLevel : RootLevel :=
  expLevel.sqrt ea ea_ok (rootXLevel.adjoinExt_covered rootXLevel_surjective true [xc] (by simp) expX_const rootXLevel_covered _)

/-- The integrator there answers `nonElem` exactly when there is no elementary integral. Its lists of logarithms are chosen, not computed. -/
theorem expSqrtLevel_decide (f : expSqrtLevel.α) : HasElementaryIntegral (expSqrtLevel.R.M.sem f) ↔ expSqrtLevel.P.integrate f ≠ .nonElem :=
  expSqrtLevel.decide_iff f

end VerifiedRisch.Examples
