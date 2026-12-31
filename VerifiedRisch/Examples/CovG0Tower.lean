import VerifiedRisch.Examples.CovG0

/-!
# A tower whose root is covered by the computed logarithms

`ℚ(x)` is built with the computed covering logarithms `covFunG0` as its list (`xLevelG`). The root `√(x + 1)` is then
`Covered` by `stepSet_covG0`: its premises are the genus-`0` check of `Examples.CovG0` (`g0Chk_a`), evaluated by the
kernel. So `sqrtLevelG = ℚ(x, √(x + 1))` and `expLevelG = ℚ(x, √(x + 1), exp x)` are built with no list chosen by hand
and no hypothesis left, and `Level.decide_iff` holds on both (`sqrtLevelG_decide`, `expLevelG_decide`).

The runs (`runs`, evaluated in the interpreter by `scripts/bench/CovG0Tower.lean`, about 15 s for both). The first is also a theorem:
`run_eq` evaluates it in the kernel, in pieces, and `fa_holds` is its answer with the specification of the integrator; the second is not:

* over `sqrtLevelG`, `∫ dx/((x + 2)√(x + 1)) = Σ_{γ² − 2γ + 2 = 0} γ log(√(x + 1) + γ − 1) − log(x + 2)`: `g = 0`, and among the
  log terms `(R, C, S)` the ones with `C ≠ 0` are `(Z + 2, −1, x − Z)`, `(Z + 2, 1, 1)` and `(Z² − 2Z + 2, Z, √(x + 1) − 1 + Z)`.
  The residues `γ = 1 ± i` are not in `ℚ`; the constants `ℚ(i)` come from `covFunG0` (`H = γ² − 2γ + 2` in `Examples.CovG0`).
  Summed, `(1 ± i)` give `log(x + 2) + i log((√(x + 1) + i)/(√(x + 1) − i))`, whose derivative with `−log(x + 2)` is the integrand.
* over `expLevelG`, `∫ (exp x + 1/((x + 2)√(x + 1))) dx`: `g = exp x` and the same log terms (as constants of `expLevelG`).
-/

open Polynomial Differential

namespace VerifiedRisch.Examples.CovG0Tower

open R2 Ech CovG0

/-! ### `ℚ(x)` with the computed logarithms, and `√(x + 1)` above it -/

/-- The rational numbers with Kronecker's factoriser, which the kernel can run. -/
noncomputable def rat₀ : RootLevel := { RootLevel.rat with X := X0, spec := spec_X0 }

/-- `ℚ(x)`, whose curves get their logarithms from `covFunG0`. -/
noncomputable def xLevelG : RootLevel := rat₀.x rat_deriv (covFunG0 ratOps X0)

lemma xa_okG : ∀ c b : xLevelG.K, c′ = 0 → c * b ^ 2 ≠ xLevelG.R.M.sem xa :=
  not_const_mul_sq_ratFunc (K := ℚ) (xConst ratRischField.M rat_deriv) (odd_degree_linear ratRischField.M 1)

/-- **`√(x + 1)` is covered by the computed logarithms**: `stepSet_covG0`, with the genus-`0` check `g0Chk_a`. -/
theorem sqrt_covered : xLevelG.Covered (sqrtC xLevelG.P.O xa) := by
  refine stepSet_covG0 ratRischField spec_X0 false ratOps.O.one Dg Fa trivial rfl ?_
  show G0Check OA (degOf Oa2 Fa2) (scaleRow (degOf Oa2 Fa2) (algOps ratOps X0 Ga) Oa2 (scaleDen (degOf Oa2 Fa2)
    (algOps ratOps X0 Ga) Oa2 Fa2) Fa2)
  rw [deg_a]
  exact g0Chk_spec g0Chk_a

/-- `ℚ(x, √(x + 1))`, every hypothesis proved, the logarithms computed. -/
noncomputable def sqrtLevelG : RootLevel := xLevelG.sqrt xa xa_okG sqrt_covered

/-- The integrator of `sqrtLevelG` decides. -/
theorem sqrtLevelG_decide (f : sqrtLevelG.α) :
    HasElementaryIntegral (sqrtLevelG.R.M.sem f) ↔ sqrtLevelG.P.integrate f ≠ .nonElem :=
  sqrtLevelG.decide_iff f

/-- The procedures of `sqrtLevelG`, as code. -/
def sqrtOps : RischOps (GPoly (GFrac ℚ)) :=
  algOps (xOps ratOps) (X0.step ratOps false ratOps.O.one Dg) (sqrtC (xOps ratOps).O xa)

lemma sqrtOps_eq : sqrtLevelG.P = sqrtOps := rfl

/-! ### `exp x` above `ℚ(x, √(x + 1))` -/

lemma sqrt_irr : Irreducible (GPoly.toPoly xLevelG.R.M (sqrtC xLevelG.P.O xa)) := irreducible_sqrt xa_okG

lemma sqrt_monic : (GPoly.toPoly xLevelG.R.M (sqrtC xLevelG.P.O xa)).Monic := monic_sqrt xLevelG.R.M xa

lemma xc_derivG : (xLevelG.R.M.sem xc)′ = 1 := by
  let _ := ratFuncOfDeriv (GPoly.toPoly ratRischField.M (xW ratOps.O))
  have h : GFrac.sem ratRischField.M ([ratOps.O.zero, ratOps.O.one], [ratOps.O.one]) = algebraMap ℚ[X] (RatFunc ℚ) X := by
    simp [GFrac.sem, CField.sem_one, CField.sem_zero]
  change (GFrac.sem ratRischField.M ([ratOps.O.zero, ratOps.O.one], [ratOps.O.one]))′ = 1
  rw [h, ratFuncOfDeriv_algebraMap, toPoly_xW, implicitDeriv_X, map_one]

/-- `exp x` brings no new constants over `ℚ(x, √(x + 1))`. -/
lemma expX_constG : NoNewConst (GPoly.toPoly sqrtLevelG.R.M (ktW sqrtLevelG.P.O true (ktEta sqrtLevelG.P.O true [xc]))) := by
  have := Fact.mk sqrt_irr
  have := Fact.mk sqrt_monic
  have h : (sqrtLevelG.R.M.sem [xc])′ = 1 :=
    ((congrArg (·′) (sem_singleton xLevelG.R.M (sqrtC xLevelG.P.O xa) xc)).trans (deriv_algebraMap _)).trans
      ((congrArg _ xc_derivG).trans (map_one _))
  have key : ∀ (A : Type) [Field A] [Differential A] [Algebra xLevelG.K A] [DifferentialAlgebra xLevelG.K A]
      [FiniteDimensional xLevelG.K A], NoNewConst (C (1 : A) * X) := noNewConst_exp_x (K := ℚ) rat_deriv (toPoly_xW _)
  exact (toPoly_exp_of_deriv sqrtLevelG.R.M _ h).symm ▸ key (AL xLevelG.R.M (sqrtC xLevelG.P.O xa))

/-- `ℚ(x, √(x + 1), exp x)`, whose curves get their logarithms from `covFunG0` too. -/
noncomputable def expLevelG : RootLevel :=
  sqrtLevelG.ext true [xc] (by simp) expX_constG (covFunG0 sqrtLevelG.P sqrtLevelG.X)

/-- The integrator of `expLevelG` decides. -/
theorem expLevelG_decide (f : expLevelG.α) :
    HasElementaryIntegral (expLevelG.R.M.sem f) ↔ expLevelG.P.integrate f ≠ .nonElem :=
  expLevelG.decide_iff f

/-- The procedures of `expLevelG`, as code. -/
def expOps : RischOps (GFrac (GPoly (GFrac ℚ))) := ktOps sqrtOps true [xc]

lemma expOps_eq : expLevelG.P = expOps := rfl

/-! ### The run over `sqrtLevelG`, as a theorem

`sqrtOps.integrate fa`, evaluated by the kernel in pieces (`decide +kernel`, each piece a lemma, so that no evaluation runs out of memory):
the degree and the pole denominator of the curve, the covering logarithms (`val_a` of `Examples.CovG0`), the log items over `ℚ(γ)`, the
traceless part and its solution, the answer on the curve and its translation into the codes of `sqrtLevelG`. `run_eq` puts them together,
and `fa_holds` is the answer with the specification of the integrator (`integrate_spec` of `sqrtLevelG.R`). -/

section Run

set_option maxRecDepth 100000

deriving instance DecidableEq for LogTerm
deriving instance DecidableEq for IntResult

instance : DecidableEq (LogItem (GPoly ℚ)) := instDecidableEqProd

/-! The pieces of the step `ℚ(x) → ℚ(x, √(x + 1))` that `ExtOps.step` runs: `K₂ = ℚ`, the curve `Fa2` over `K₂(x)`. -/

abbrev Qa : RischOps (GPoly ℚ) := algOps ratOps X0 Ga
abbrev Ya : ExtOps (GPoly ℚ) := X0.alg ratOps.O Ga
abbrev ηa : GPoly ℚ := Dg.eta Ga
abbrev Oa1 : COps (GFrac (GPoly ℚ)) := Qa.O.nmonomial (ktW Qa.O false ηa)
abbrev la := scaleDen 2 Qa Oa1 Fa2
abbrev fsx : Row (GPoly ℚ) := scaleRow 2 Qa Oa1 la Fa2
abbrev Ta := algEl Qa Oa1 Fa2 2 la
abbrev Ea := ktLin Qa.O Oa1 Fa2
/-- From the codes of the curve back to those of `sqrtLevelG`. -/
abbrev dca := downCode ratOps.O (ktW ratOps.O false ratOps.O.one) (closExt ratOps false ratOps.O.one Fa).2 Fa

/-- The log items `conjItems` makes from `H` and `usa`. -/
def tsL : List (LogItem (GPoly ℚ)) := [
  (⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[[1]], []])], [([[1]], [[], [[1]]]), ([[1]], [[], []])]⟩,
    ([[1], [1]], [[[1]], []])),
  (⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []]), ([[1]], [[[1]], []])], [([[1]], [[], [[1]]]), ([[1]], [[], []])]⟩,
    ([[1], [1]], [[[1]], []])),
  (⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[[1]], []])], [([[1]], [[[-1]], [[1]]]), ([[1]], [[[1]], []])]⟩,
    ([[2], [1]], [[[1]], []])),
  (⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []]), ([[1]], [[[1]], []])], [([[1]], [[[-1]], [[1]]]), ([[1]], [[[1]], []])]⟩,
    ([[2], [3], [1]], [[[1], [1]], [[1]]])),
  (⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[[1]], []])], [([[1]], [[[1]], [[1]]]), ([[1]], [[[-1]], []])]⟩,
    ([[2], [1]], [[[1]], []])),
  (⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []]), ([[1]], [[[1]], []])], [([[1]], [[[1]], [[1]]]), ([[1]], [[[-1]], []])]⟩,
    ([[2], [3], [1]], [[[1], [1]], [[-1]]])),
  (⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[[1]], []])], [([[1]], [[[1]], []]), ([[1]], [[], []])]⟩,
    ([[1]], [[], []])),
  (⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []]), ([[1]], [[[1]], []])], [([[1]], [[[1]], []]), ([[1]], [[], []])]⟩,
    ([[1]], [[], []]))]

/-- The answer on the curve, before the codes are translated. -/
def resL : IntResult (El (GPoly ℚ)) := .elem ([[1]], [[], []]) [
  ⟨[([[1]], [[[2]], []]), ([[1]], [[[1]], []])], [([[1]], [[[-1]], []])], [([[1]], [[[], [1]], []]), ([[1]], [[[-1]], []])]⟩,
  ⟨[([[1]], [[[2]], []]), ([[1]], [[[1]], []])], [([[1]], [[[1]], []])], [([[1]], [[[1]], []])]⟩,
  ⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []])], [([[1]], [[], [[1]]]), ([[1]], [[], []])]⟩,
  ⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []]), ([[1]], [[], []])], [([[1]], [[], [[1]]]), ([[1]], [[], []])]⟩,
  ⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []])], [([[1]], [[[-1]], [[1]]]), ([[1]], [[[1]], []])]⟩,
  ⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []]), ([[1]], [[[1]], []])], [([[1]], [[[-1]], [[1]]]), ([[1]], [[[1]], []])]⟩,
  ⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []])], [([[1]], [[[1]], [[1]]]), ([[1]], [[[-1]], []])]⟩,
  ⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []]), ([[1]], [[], []])], [([[1]], [[[1]], [[1]]]), ([[1]], [[[-1]], []])]⟩,
  ⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []])], [([[1]], [[[1]], []]), ([[1]], [[], []])]⟩,
  ⟨[([[1]], [[[2]], []]), ([[1]], [[[-2]], []]), ([[1]], [[[1]], []])], [([[1]], [[], []]), ([[1]], [[], []])], [([[1]], [[[1]], []]), ([[1]], [[], []])]⟩]

/-- The answer of the run. -/
def ansL : IntResult (GPoly (GFrac ℚ)) := .elem [] [
  ⟨[[([2], [1])], [([1], [1])]], [[([-1], [1])]], [[([0, 1], [1])], [([-1], [1])]]⟩,
  ⟨[[([2], [1])], [([1], [1])]], [[([1], [1])]], [[([1], [1])]]⟩,
  ⟨[[([2], [1])], [([-2], [1])], [([1], [1])]], [[]], [[([], [1]), ([1], [1])], []]⟩,
  ⟨[[([2], [1])], [([-2], [1])], [([1], [1])]], [[], []], [[([], [1]), ([1], [1])], []]⟩,
  ⟨[[([2], [1])], [([-2], [1])], [([1], [1])]], [[]], [[([-1], [1]), ([1], [1])], [([1], [1])]]⟩,
  ⟨[[([2], [1])], [([-2], [1])], [([1], [1])]], [[], [([1], [1])]], [[([-1], [1]), ([1], [1])], [([1], [1])]]⟩,
  ⟨[[([2], [1])], [([-2], [1])], [([1], [1])]], [[]], [[([1], [1]), ([1], [1])], [([-1], [1])]]⟩,
  ⟨[[([2], [1])], [([-2], [1])], [([1], [1])]], [[], []], [[([1], [1]), ([1], [1])], [([-1], [1])]]⟩,
  ⟨[[([2], [1])], [([-2], [1])], [([1], [1])]], [[]], [[([1], [1])], []]⟩,
  ⟨[[([2], [1])], [([-2], [1])], [([1], [1])]], [[], []], [[([1], [1])], []]⟩]

/-- `f` on the curve. -/
def fL : El (GPoly ℚ) := ([[2], [3], [1]], [[], [[1]]])

/-- The traceless parts of the log items. -/
def tlvL : List (El (GPoly ℚ)) := [([[1]], [[], []]), ([[1]], [[], []]), ([[1]], [[], []]), ([[2], [3], [1]], [[], [[1]]]),
  ([[1]], [[], []]), ([[2], [3], [1]], [[], [[-1]]]), ([[1]], [[], []]), ([[1]], [[], []])]

/-- The solution of the traceless part: `Z = 0` and the coefficient `1` on the fourth item. -/
def tlL : El (GPoly ℚ) × List (GPoly ℚ) := (([[1]], [[], []]), [[], [], [], [1], [], [], [], []])

lemma run_unfold : sqrtOps.integrate fa = (extInt Qa Ya.fac Ya.sol false ηa (Dg.int Ga) (covFunG0 ratOps X0 Ga) Fa2 (upCode fa)).map dca :=
  rfl

lemma deg_run : degOf Oa1 Fa2 = 2 := by decide +kernel

lemma pole_run : extPole Qa false ηa Fa2 (upCode fa) = [[2], [3], [1]] := by decide +kernel

lemma cov_run (gs) : covFunG0 ratOps X0 Ga 2 fsx (extPole Qa false ηa Fa2 (upCode fa)) gs = (Ha, usa) := by
  rw [pole_run, ← ea_eq]
  exact val_a

lemma items_run : conjItems Ea Ta Ha usa = tsL := by decide +kernel

lemma f_run : Ta.toEl (upCode fa) = fL := by decide +kernel

lemma tlf_run : elTl Qa.O 2 fsx fL = fL := by decide +kernel

lemma tlv_run : tsL.map (fun t ↦ elTl Qa.O 2 fsx t.2) = tlvL := by decide +kernel

lemma tl_run : tlSolve Qa.O Ea Ta (curveSol Qa Ya.fac Ya.sol false ηa 2 fsx Ea Ta) fL tlvL = some tlL := by decide +kernel

lemma fin_run : finishL Qa.O 2 fsx Oa1 (Dg.int Ga) tsL fL (some tlL) = resL := by decide +kernel

lemma ans_run : (resL.map Ta.ofEl).map dca = ansL := by decide +kernel

/-- **The run of the integrator of `sqrtLevelG` on `1/((x + 2)√(x + 1))`**, evaluated by the kernel: `g = 0` and ten log terms `(R, C, S)`. The ones with
`C ≠ 0` are `(Z + 2, −1, x − Z)`, `(Z + 2, 1, 1)` and `(Z² − 2Z + 2, Z, √(x + 1) − 1 + Z)`. -/
theorem run_eq : sqrtOps.integrate fa = ansL := by
  rw [run_unfold, extInt]
  simp only [deg_run]
  rw [cov_run, intL]
  dsimp only
  rw [items_run, f_run, tlf_run, tlv_run, tl_run, fin_run, ans_run]

/-- The log terms of `ansL`. -/
def logsL : List (LogTerm (GPoly (GFrac ℚ))) := match ansL with
  | .elem _ l => l
  | .nonElem => []

/-- **`∫ dx/((x + 2)√(x + 1)) = Σ_{γ² − 2γ + 2 = 0} γ log(√(x + 1) + γ − 1) − log(x + 2)`**, in `sqrtLevelG`: the answer of `run_eq` with the
specification of the integrator. In every differential extension `E` of `ℚ(x, √(x + 1))` in which the polynomials `R` split, every `C(γ)` is a constant
and `1/((x + 2)√(x + 1)) = 0′ + Σ_l Σ_{R_l(γ) = 0} C_l(γ) · logDeriv (S_l(γ))`; the terms with `C ≠ 0` are those of `run_eq`, the residues `γ = 1 ± i`. -/
theorem fa_holds : Holds (sqrtLevelG.R.M.sem fa) (sqrtLevelG.R.M.sem [])
    (logsL.map fun l ↦ ⟨GPoly.toPoly sqrtLevelG.R.M l.R, GPoly.toPoly sqrtLevelG.R.M l.C, GPoly.toPoly sqrtLevelG.R.M l.S⟩) := by
  have h := sqrtLevelG.R.integrate_spec fa
  change IntSpec _ _ _ (sqrtOps.integrate fa) at h
  rw [run_eq] at h
  exact h

end Run

/-! ### The runs -/

/-- `exp x + 1/((x + 2)√(x + 1))`. -/
def fe : GFrac (GPoly (GFrac ℚ)) := ([fa, sqrtOps.O.one], [sqrtOps.O.one])

/-- An answer, printed: the antiderivative's part `g` and the log terms `(R, C, S)`. -/
def showRes {β : Type} [ToString β] : IntResult β → String
  | .nonElem => "nonElem"
  | .elem g l => s!"elem g = {g}, logs = {l.map fun t ↦ (t.R, t.C, t.S)}"

/-- Prints both answers. -/
def runs : IO Unit := do
  let t0 ← IO.monoMsNow
  IO.println s!"sqrtLevelG, 1/((x + 2)√(x + 1)): {showRes (sqrtOps.integrate fa)}  [{(← IO.monoMsNow) - t0} ms]"
  let t1 ← IO.monoMsNow
  IO.println s!"expLevelG, exp x + 1/((x + 2)√(x + 1)): {showRes (expOps.integrate fe)}  [{(← IO.monoMsNow) - t1} ms]"

end VerifiedRisch.Examples.CovG0Tower
