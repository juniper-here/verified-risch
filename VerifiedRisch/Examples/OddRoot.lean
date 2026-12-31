import VerifiedRisch.ExtCovers
import VerifiedRisch.OddCurve

/-!
# A run with a list of logarithms that is proved to cover

`√(x³ + 1)` has no elementary integral. The integrator over `ℚ(x, √(x³ + 1))` asks for logarithms that cover the units away from `1`; as `x³ + 1` has odd
degree, only constants are units, and the empty list covers (`constCovers_odd`). So the answer `nonElem` of the run is a proof (`sqrtCube_nonElem`), with no
hypothesis left: `step_int` asks for the list of this one curve and this one polynomial.
-/

open Polynomial Differential

namespace VerifiedRisch.Examples

open R2

/-- The empty list, for every curve. -/
def noLogs : CovFun ℚ := fun _ _ _ _ _ ↦ ([[], [1]], [])

/-- `ℚ(x)`, with the lists `noLogs`. -/
noncomputable def xLevel₀ : RootLevel := RootLevel.rat.x rat_deriv noLogs

/-- `x³ + 1`. -/
def cube : GFrac ℚ := ([1, 0, 0, 1], [1])

/-- `Z² − (x³ + 1)`. -/
abbrev cubeF : GPoly (GFrac ℚ) := sqrtC (xOps ratOps).O cube

/-- `√(x³ + 1)`. -/
def sqrtCube : GPoly (GFrac ℚ) := [([], [1]), ([1], [1])]

lemma cube_ok : ∀ c b : xLevel₀.K, c′ = 0 → c * b ^ 2 ≠ xLevel₀.R.M.sem cube := by
  refine not_const_mul_sq_ratFunc (K := ℚ) (xConst ratRischField.M rat_deriv) ?_
  have h : GFrac.sem ratRischField.M cube = algebraMap ℚ[X] (RatFunc ℚ) (X ^ 3 + C 1) := by
    have h1 : ∀ a : ℚ, ratRischField.M.sem a = a := fun _ ↦ rfl
    simp only [GFrac.sem, cube, GPoly.toPoly_cons, GPoly.toPoly_nil, h1]
    rw [show (C 1 + X * 0 : ℚ[X]) = 1 by simp, (algebraMap ℚ[X] (RatFunc ℚ)).map_one, div_one]
    congr 1
    simp; ring
  change Odd (GFrac.sem ratRischField.M cube).intDegree
  rw [h, RatFunc.intDegree_polynomial, natDegree_X_pow_add_C]
  decide

instance cube_irr : Fact (Irreducible (GPoly.toPoly xLevel₀.R.M cubeF)) := ⟨irreducible_sqrt cube_ok⟩

instance cube_monic : Fact (GPoly.toPoly xLevel₀.R.M cubeF).Monic := ⟨monic_sqrt _ _⟩

lemma cube_noNew : NoNewAlg xLevel₀.R.M cubeF :=
  @noNewAlg_sqrt _ _ _ _ _ _ _ cube_ok _ cube_irr cube_monic

/-! ### What the programs compute -/

/-- The data of the step `x` over `ℚ` with `noLogs`. -/
abbrev stepD : StepData ℚ := xStep ratOps (constExt ratOps facRatZ) noLogs

/-- The equation `θ² = x³ + 1`. -/
def cubeRow : List (List (List ℚ)) := [[[-1], [], [], [-1]], []]

theorem pole_eq : stepPole ratOps (constExt ratOps facRatZ) false ratOps.O.one stepD cubeF sqrtCube = [[1]] := by native_decide

theorem curve_eq : let G := (closExt ratOps false ratOps.O.one cubeF).1
    let Q := algOps ratOps (constExt ratOps facRatZ) G
    let O₂ := (ratOps.O.algExt G).nmonomial (ktW (ratOps.O.algExt G) false (stepD.eta G))
    let F₂ := stepPoly ratOps (constExt ratOps facRatZ) false ratOps.O.one stepD cubeF
    degOf O₂ F₂ = 2 ∧ scaleRow 2 Q O₂ (scaleDen 2 Q O₂ F₂) F₂ = cubeRow := by native_decide

/-- The run answers `nonElem`. -/
theorem run_eq : (match ((constExt ratOps facRatZ).step ratOps false ratOps.O.one stepD).int cubeF sqrtCube with
    | .nonElem => true | .elem _ _ => false) = true := by
  native_decide

/-! ### The empty list covers -/

lemma covAt_cube (G : GPoly ℚ) [Fact (Irreducible (GPoly.toPoly ratRischField.M G))] [Fact (GPoly.toPoly ratRischField.M G).Monic]
    (F₂ : GPoly (GFrac (GPoly ℚ))) (h1 : degOf ((ratOps.O.algExt G).nmonomial (ktW (ratOps.O.algExt G) false (stepD.eta G))) F₂ = 2)
    (h2 : scaleRow 2 (algOps ratOps (constExt ratOps facRatZ) G) ((ratOps.O.algExt G).nmonomial (ktW (ratOps.O.algExt G) false (stepD.eta G)))
      (scaleDen 2 (algOps ratOps (constExt ratOps facRatZ) G) ((ratOps.O.algExt G).nmonomial (ktW (ratOps.O.algExt G) false (stepD.eta G))) F₂) F₂ =
        cubeRow) :
    CovAt ratRischField (constExt ratOps facRatZ) false stepD G F₂ [[1]] := by
  intro hG hW
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM ratRischField.M G) (ktW (ratOps.O.algExt G) false (stepD.eta G)))
  intro Q O₂ M₂ i3 i4 k hk hcl he gs us
  obtain rfl : k = 1 := by
    have h := (natDegree_eq_degOf M₂ _ i4.out.ne_zero).symm.trans hk
    exact Nat.succ.inj (h.symm.trans h1)
  have : NzUnit (AL ratRischField.M G) (AL M₂ F₂) := nzUnit_field
  have hc := algCurveOk (algField ratRischField extSpec_rat G trivial hG) M₂ (fun _ ↦ rfl) _ hk
  have e1 : (algM ratRischField.M G).sem [-1] = -1 := by rw [sem_singleton]; exact (map_neg _ _).trans (congrArg _ (map_one _))
  have e2 : (algM ratRischField.M G).sem [1] = 1 := by rw [sem_singleton]; exact map_one _
  have e3 : (algM ratRischField.M G).sem [] = 0 := (algM ratRischField.M G).sem_zero
  have h0 : Ech.rsem (algM ratRischField.M G) cubeRow 0 = -(X ^ 3 + C 1) := by
    change GPoly.toPoly _ [[-1], [], [], [-1]] = _
    simp only [GPoly.toPoly_cons, GPoly.toPoly_nil, e1, e3]
    simp; ring
  have hodd : Odd (Ech.rsem (algM ratRischField.M G) cubeRow 0).natDegree := by rw [h0, natDegree_neg, natDegree_X_pow_add_C]; decide
  have he1 : GPoly.toPoly (algM ratRischField.M G) [[1]] = C 1 := by simp [e2]
  exact constCovers_odd (h2 ▸ hc.setup) hc.span hW (algCurve_deriv M₂ _ fun p ↦ ratFuncOfDeriv_algebraMap _ p) rfl hodd one_ne_zero he1

lemma stepD_ok : ∀ (G : GPoly ℚ) [Fact (Irreducible (GPoly.toPoly ratRischField.M G))] [Fact (GPoly.toPoly ratRischField.M G).Monic] (_ : True)
    (_ : NoNewAlg ratRischField.M G), StepOk ratRischField false ratOps.O.one stepD G := fun G _ _ hA hG ↦
  xStep_ok ratRischField extSpec_rat noLogs rat_deriv G hA hG

/-- **`√(x³ + 1)` has no elementary integral**: the answer of the run, with every hypothesis proved. -/
theorem sqrtCube_nonElem : ¬ HasElementaryIntegral ((algM xLevel₀.R.M cubeF).sem sqrtCube) := by
  have h := step_int_iff ratRischField extSpec_rat (exp := false) (η := ratOps.O.one) (D := stepD) (xConst ratRischField.M rat_deriv) stepD_ok
  have h := @h cubeF cube_irr cube_monic trivial cube_noNew sqrtCube _ pole_eq ((covAt_cube _ _ curve_eq.1 curve_eq.2).on _ _)
  refine fun he ↦ h.1 he ?_
  have hr := run_eq
  split at hr
  · assumption
  · cases hr

end VerifiedRisch.Examples
