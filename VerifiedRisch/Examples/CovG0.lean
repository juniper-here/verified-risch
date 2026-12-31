import VerifiedRisch.R2CoverG0Step
import VerifiedRisch.Examples.RootTower

/-!
# Covering logarithms computed by `covG0`

The output of `covFunG0` and the genus-`0` check are evaluated by the kernel (`decide +kernel`), split into small
lemmas so that each evaluation stays within memory; `covAt_covG0` then gives `CovAt` for the computed logarithms
(`covAt_a`), and `ConstCovers` with every premise of `CovAt` proved (`cov_a`).

**`∫ dx/((x + 2)√(x + 1))`** over `ℚ(x)`, the curve `y² = x + 1` (the step `ℚ → ℚ(x)`, `K₂ = ℚ`). The denominator
of the poles is `e = (x + 1)(x + 2)`. Over `x = −2`, `y² = −1`: the residue field is `ℚ(i)`, with the constant `1 + i`;
the residue constants are `z − 1` and `z² − 2z + 2`, and the search adjoins a root of `z² − 2z + 2` in its first round,
after which they split: `H = γ² − 2γ + 2` (`γ = 1 ± i`). The logarithms are those of `y`, `y + (γ − 1)`, `y − (γ − 1)`
and `1`, i.e. `√(x + 1)` and `√(x + 1) ± i`.
-/

open Polynomial Differential

namespace VerifiedRisch.Examples.CovG0

open R2 Ech

/-! ### `ℚ → ℚ(x)`, the curve `y² = x + 1` -/

/-- The procedures over the finite extensions of `ℚ`. -/
def X0 : ExtOps ℚ := constExt ratOps facRat

lemma spec_X0 : ExtSpec ratRischField X0 fun _ ↦ True := ExtSpec.const ratRischField rat_deriv (fun _ ↦ trivial) facRat_spec

/-- The step `t = x`; its logarithms do not enter the curve or the check. -/
def Dx : StepData ℚ := xStep ratOps X0 fun _ _ _ _ _ ↦ ([], [])

/-- `y² − (x + 1)`. -/
abbrev Fa : GPoly (GFrac ℚ) := sqrtC (ratOps.O.nmonomial (ktW ratOps.O false ratOps.O.one)) xa

/-- `K₂`, the algebraic closure of `ℚ` in `ℚ(x, y)`: `ℚ` itself. -/
abbrev Ga : GPoly ℚ := (closExt ratOps false ratOps.O.one Fa).1

/-- The curve over `K₂(x)`. -/
def Fa2 : GPoly (GFrac (GPoly ℚ)) := stepPoly ratOps X0 false ratOps.O.one Dx Fa

/-- `K₂(x)`. -/
def Oa2 : COps (GFrac (GPoly ℚ)) := (ratOps.O.algExt Ga).nmonomial (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga))

/-- The row of the curve. -/
def fsa : Row (GPoly ℚ) := scaleRow 2 (algOps ratOps X0 Ga) Oa2 (scaleDen 2 (algOps ratOps X0 Ga) Oa2 Fa2) Fa2

/-- `1/((x + 2)√(x + 1))`, written `√(x + 1)/((x + 1)(x + 2))`. -/
def fa : GPoly (GFrac ℚ) := [([], [1]), ([1], [2, 3, 1])]

/-- The denominator of its poles, as the integrator computes it. -/
def ea : GPoly (GPoly ℚ) :=
  poleDen (algOps ratOps X0 Ga).O false ((algEl (algOps ratOps X0 Ga) Oa2 Fa2 2 (scaleDen 2 (algOps ratOps X0 Ga) Oa2 Fa2)).toEl (upCode fa))

lemma ea_eq : ea = [[2], [3], [1]] := by decide +kernel

/-- `K₂ = ℚ[y]/(y − 1)`, and its procedures. -/
abbrev OA : COps (GPoly ℚ) := ratOps.O.algExt Ga
abbrev XA : ExtOps (GPoly ℚ) := X0.alg ratOps.O Ga

/-- `H = γ² − 2γ + 2`. -/
def Ha : GPoly (GPoly ℚ) := [[2], [-2], [1]]

/-! The search for `H`, each step a separate kernel evaluation. -/

/-- The residue constants: `z − 1` at the places of degree `1`, `z² − 2z + 2` (of `1 + i`) over `x = −2`. -/
def Pa : List (GPoly (GPoly ℚ)) := [[[-1], [1]], [[-1], [1]], [[2], [-2], [1]], [[-1], [1]]]

lemma cst_a : cstPolys OA XA 2 fsa ea = Pa := by decide +kernel

lemma big0 : bigFac OA XA [OA.zero, OA.one] Pa = some [[[2]], [[-2]], [[1]]] := by decide +kernel

lemma tp0 : towerPrim OA [OA.zero, OA.one] [[[2]], [[-2]], [[1]]] = some ([[], [1]], Ha) := by decide +kernel

lemma big1 : bigFac OA XA Ha Pa = none := by decide +kernel

lemma covH_a : covH OA XA 2 fsa ea = Ha := by
  rw [covH, cst_a, show (Pa.map fun q ↦ (GPoly.trim OA q).length).sum + 1 = 9 + 1 by decide +kernel, splitH, big0]
  simp only [tp0]
  rw [show (9 : ℕ) = 8 + 1 from rfl, splitH, big1]

/-- The order over `K' = ℚ(γ)`. -/
def Wa : R2.Ord (GPoly (GPoly ℚ)) := ([[[1]]], [[[[[1]]], []], [[], [[[1]]]]])

lemma oW_a : oWH OA 2 fsa Ha = Wa := by decide +kernel

lemma fac_a : ResF.dedupP (OA.algExt Ha) ((XA.alg OA Ha).fac (liftK ea)) = [[[[1]], [[1]]], [[[2]], [[1]]]] := by
  decide +kernel

/-- **The genus-`0` check** over `K₂ = ℚ`. -/
lemma g0Chk_a : g0Chk 2 OA fsa ((intBasisT OA 2 fsa).getD ([], [])) = true := by
  decide +kernel

/-- `y`, `y + (γ − 1)`, `y − (γ − 1)`, `1`, as polynomials in `γ` with coefficients in `L`. -/
def usa : List (List (El (GPoly ℚ))) :=
  [[([[1]], [[], [[1]]]), ([[1]], [[], []])], [([[1]], [[[-1]], [[1]]]), ([[1]], [[[1]], []])],
    [([[1]], [[[1]], [[1]]]), ([[1]], [[[-1]], []])], [([[1]], [[[1]], []]), ([[1]], [[], []])]]

/-- Instance search does not find this one by itself. -/
instance : DecidableEq (Idl (GPoly (GPoly ℚ))) := instDecidableEqProd

/-- The weighted divisors, as codes. -/
def Js_a : List (Idl (GPoly (GPoly ℚ)) × R2.Ord (GPoly (GPoly ℚ))) :=
  [(([[[1]], [[1]]], [[[[[1]], [[2]], [[1]]], []], [[], [[[1]], [[1]]]]]), [[], [[1]]], [[[[], [[1]]], [[], []]], [[[]], [[[1]]]]]),
  (([[[2]], [[1]]], [[[[[-2], [2]], [[-1], [1]]], [[[2]], [[1]]]], [[], [[[-4]], [[-4]], [[-1]]]]]),
    [[], [[1]]], [[[[], [[1]]], [[], []]], [[[]], [[[1]]]]]),
  (([[[2]], [[1]]], [[[[[2], [-2]], [[1], [-1]]], [[[2]], [[1]]]], [[], [[[-4]], [[-4]], [[-1]]]]]),
    [[], [[1]]], [[[[], [[1]]], [[], []]], [[[]], [[[1]]]]]),
  (([[[1]]], [[[[[1]]], []], [[], [[[1]]]]]), [[], [], [], [], [], [], [[-1]]],
    [[[[], [], [], [], [], [], [[1]]], [[], [], [], [], [], [], []]], [[[], [], [], [], [], [], []], [[], [], [], [], [], [], [[1]]]]])]

lemma pc_a0 : placeCodesP (OA.algExt Ha) 2 (XA.alg OA Ha).fac (fsa.map liftK) Wa [[[2]], [[1]]] =
    [(([[[1]]], [[[[[-1], [1]]], [[[1]]]], [[], [[[-2], [2]], [[-1], [1]]]]]), 1),
      (([[[1]]], [[[[[1], [-1]]], [[[1]]]], [[], [[[2], [-2]], [[1], [-1]]]]]), 1)] := by decide +kernel

lemma pc_a1 : placeCodesP (OA.algExt Ha) 2 (XA.alg OA Ha).fac (fsa.map liftK) Wa [[[1]], [[1]]] =
    [(([[[1]]], [[[[[1]], [[1]]], []], [[], [[[1]]]]]), 1)] := by decide +kernel

lemma finW_a : finW (OA.algExt Ha) 2 (XA.alg OA Ha).fac (fsa.map liftK) Wa (liftK ea) =
    [(([[[1]]], [[[[[1]], [[1]]], []], [[], [[[1]]]]]), 1),
      (([[[1]]], [[[[[-1], [1]]], [[[1]]]], [[], [[[-2], [2]], [[-1], [1]]]]]), 1),
      (([[[1]]], [[[[[1], [-1]]], [[[1]]]], [[], [[[2], [-2]], [[1], [-1]]]]]), 1)] := by
  rw [finW, fac_a, codesOverP, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, pc_a1, pc_a0]
  rfl

lemma infW_a : infW (OA.algExt Ha) 2 (XA.alg OA Ha).fac (fsa.map liftK) =
    ([(([[[1]]], [[[[], [[1]]], []], [[], [[[1]]]]]), 1)] : List (Idl (GPoly (GPoly ℚ)) × ℕ)) := by
  decide +kernel

lemma wJs_a : wJs (OA.algExt Ha) 2 (XA.alg OA Ha).fac (fsa.map liftK) Wa (liftK ea) = Js_a := by
  rw [wJs, finW_a, infW_a]
  decide +kernel

lemma us_a : (wUs (OA.algExt Ha) 2 (XA.alg OA Ha).fac (fsa.map liftK) (oWH OA 2 fsa Ha) (liftK ea)).map (splitEl OA 2 Ha) = usa := by
  rw [wUs, oW_a, wJs_a]
  decide +kernel

/-- **What `covG0` computes.** -/
theorem val_a : covFunG0 ratOps X0 Ga 2 fsa ea [] = (Ha, usa) := by
  simp only [covFunG0, covG0, covH_a]
  rw [us_a]

/-! ### `ConstCovers`, every hypothesis proved -/

lemma deg_a : degOf Oa2 Fa2 = 1 + 1 := by decide +kernel

lemma ea_ne [Fact (Irreducible (GPoly.toPoly ratRischField.M Ga))] [Fact (GPoly.toPoly ratRischField.M Ga).Monic] :
    GPoly.toPoly (algM ratRischField.M Ga) ea ≠ 0 := by
  intro h
  have h2 := Polynomial.ext_iff.1 h 2
  rw [coeff_toPoly_sem, ea_eq, coeff_zero] at h2
  have h1 : ([[2], [3], [1]] : GPoly (GPoly ℚ)).getD 2 (ratOps.O.algExt Ga).zero = (ratOps.O.algExt Ga).one := by
    decide +kernel
  rw [h1, (algM ratRischField.M Ga).sem_one] at h2
  exact one_ne_zero h2

/-- The step `t = x` with the computed logarithms. -/
def Dg : StepData ℚ := xStep ratOps X0 (covFunG0 ratOps X0)

/-- **`CovAt` for `y² = x + 1` and `e = (x + 1)(x + 2)`**, for the computed logarithms, from the genus-`0` check. -/
theorem covAt_a [Fact (Irreducible (GPoly.toPoly ratRischField.M Ga))] [Fact (GPoly.toPoly ratRischField.M Ga).Monic] :
    CovAt ratRischField X0 false Dg Ga Fa2 ea := by
  refine covAt_covG0 ratRischField spec_X0 false Dg Ga trivial rfl Fa2 ?_ ea
  have hd : degOf ((ratOps.O.algExt Ga).nmonomial (ktW (ratOps.O.algExt Ga) false (Dg.eta Ga))) Fa2 = 1 + 1 := deg_a
  rw [hd]
  exact g0Chk_spec g0Chk_a

/-- **`ConstCovers` for `y² = x + 1` and `e = (x + 1)(x + 2)`**, with `H = γ² − 2γ + 2` and the logarithms of
`y`, `y ± (γ − 1)`, `1`: every premise of `CovAt` proved, the computation checked by the kernel. -/
theorem cov_a :
    ∃ (_ : Fact (Irreducible (GPoly.toPoly ratRischField.M Ga))) (_ : Fact (GPoly.toPoly ratRischField.M Ga).Monic)
      (_ : NoNewAlg ratRischField.M Ga)
      (_ : NoNewConst (GPoly.toPoly (algM ratRischField.M Ga) (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga)))),
      letI := ratFuncOfDeriv (GPoly.toPoly (algM ratRischField.M Ga) (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga)))
      ∃ (_ : Fact (Irreducible (GPoly.toPoly (CField.nmonomial (algM ratRischField.M Ga) (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga))) Fa2)))
        (_ : Fact (GPoly.toPoly (CField.nmonomial (algM ratRischField.M Ga) (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga))) Fa2).Monic),
        ConstCovers (algM ratRischField.M Ga)
          (algTheta (algOps ratOps X0 Ga)
            (CField.nmonomial (algM ratRischField.M Ga) (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga))) Fa2 1 (algM ratRischField.M Ga))
          1 ea Ha usa := by
  let _ := ratFuncOfDeriv (GPoly.toPoly ratRischField.M (ktW ratOps.O false ratOps.O.one))
  have hxa : ∀ c b : RatFunc ℚ, c′ = 0 → c * b ^ 2 ≠ (CField.nmonomial ratRischField.M (ktW ratOps.O false ratOps.O.one)).sem xa :=
    not_const_mul_sq_ratFunc (K := ℚ) (xConst ratRischField.M rat_deriv) (odd_degree_linear ratRischField.M 1)
  have i1 : Fact (Irreducible (GPoly.toPoly (CField.nmonomial ratRischField.M (ktW ratOps.O false ratOps.O.one)) Fa)) :=
    ⟨irreducible_sqrt hxa⟩
  have i2 : Fact (GPoly.toPoly (CField.nmonomial ratRischField.M (ktW ratOps.O false ratOps.O.one)) Fa).Monic :=
    ⟨monic_sqrt _ _⟩
  have hF : NoNewAlg (CField.nmonomial ratRischField.M (ktW ratOps.O false ratOps.O.one)) Fa := noNewAlg_sqrt hxa
  have hD : ∀ (G : GPoly ℚ) [Fact (Irreducible (GPoly.toPoly ratRischField.M G))] [Fact (GPoly.toPoly ratRischField.M G).Monic]
      (_ : True) (_ : NoNewAlg ratRischField.M G), StepOk ratRischField false ratOps.O.one Dx G :=
    fun G _ _ hA hG ↦ xStep_ok ratRischField spec_X0 _ rat_deriv G hA hG
  have hW : NoNewConst (GPoly.toPoly ratRischField.M (ktW ratOps.O false ratOps.O.one)) := xConst ratRischField.M rat_deriv
  obtain ⟨j1, j2, hG, hW₂, j3, j4, -, -, -, -, hcl⟩ := step_base ratRischField spec_X0 hW hD Fa trivial hF
  have hW₃ : NoNewConst (GPoly.toPoly (algM ratRischField.M Ga) (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga))) := hW₂
  let _ := ratFuncOfDeriv (GPoly.toPoly (algM ratRischField.M Ga) (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga)))
  have j5 : Fact (Irreducible (GPoly.toPoly (CField.nmonomial (algM ratRischField.M Ga) (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga)))
    Fa2)) := j3
  have j6 : Fact (GPoly.toPoly (CField.nmonomial (algM ratRischField.M Ga) (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga)))
    Fa2).Monic := j4
  refine ⟨j1, j2, hG, hW₃, j5, j6, ?_⟩
  have hk := (natDegree_eq_degOf _ Fa2 j6.out.ne_zero).trans deg_a
  have h : ConstCovers (algM ratRischField.M Ga)
      (algTheta (algOps ratOps X0 Ga)
        (CField.nmonomial (algM ratRischField.M Ga) (ktW (ratOps.O.algExt Ga) false (Dx.eta Ga))) Fa2 1 (algM ratRischField.M Ga))
      1 ea (Dg.cov Ga 2 fsa ea []).1 (Dg.cov Ga 2 fsa ea []).2 := @covAt_a j1 j2 hG hW₃ j5 j6 1 hk hcl ea_ne []
  rw [show Dg.cov Ga 2 fsa ea [] = (Ha, usa) from val_a] at h
  exact h

end VerifiedRisch.Examples.CovG0
