import VerifiedRisch.ConstTowerSem
import VerifiedRisch.ConstTowerZero
import VerifiedRisch.ConstRootChain
import VerifiedRisch.ConstTowerField
import VerifiedRisch.ConstParams
import VerifiedRisch.ConstFunctions
import VerifiedRisch.NfField
import VerifiedRisch.TowerCheck
import VerifiedRisch.Examples.Tower

/-!
# Examples: integrands with constants read into a tower

The constants are read into a tower `C(a₁, …, a_r)` (`CTower.mkTower`, `CTower.Tower.code`), and VR's integrator
runs over that field as it does over any field of parameters.

* `∫ log(6) x`, `∫ e^(log(6) x)` and `∫ 1/(x² − log 6)` are elementary;
* in `(log 2 + log 3 − log 6) / log x` the constant is written over the base `2, 3`, where it is `0`,
  so the integral is elementary. With `log 2`, `log 3`, `log 6` as three independent parameters it would
  wrongly come out as not elementary, which the next example shows;
* over `ℚ(√2)`: `∫ x^√2 = ∫ exp(√2 log x)`, `∫ e^√2 x`, and `(e^(2√2) − (e^√2)²) / log x`, whose constant is `0`;
* `(e − (e^(1/2))²) / log x`: the exponents `1/2` and `1` give the one parameter `e^(1/2)`, and the constant is `0`;
* `∫ log(−2) x`, with `log(−2) = log 2 + πi`; over `ℚ(i)`: `∫ π x` and `∫ 1/(x² + π)`, with `π = −i · πi`;
* exponentials of earlier parameters: `∫ e^π x`, `∫ e^(log 2 · log 3) x`; `e^π − (e^(π/2))²` and `e^(πi) + 1` are `0`;
* logarithms of earlier parameters: `∫ log(e² − 1) x`; `log(e² − 1)` and `log(e² + 1)` are two new parameters, while
  `log((e² − 1)²)` is not new and has no code yet; `log(log 2)` is new;
* logarithms of monomials, with their branch: `log(e²) = 2`, `log(−e) = 1 + πi`, and over `ℚ(i)` `log i = πi/2`
  and `log(e^(4i)) = 4i − 2πi`;
* given Schanuel's conjecture (a hypothesis), the codes of `log 6`, `log(−2)`, `√2`, `π`, `e^π`, `e^(log 2 · log 3)`, `log(e² − 1)`, `log(−e)`,
  `log(e^(4i))` and the zero constants mean their values (`mean_*`);
* the zero test on the tower, given Schanuel's conjecture: `log(−e) = 1 + log(−1)`, `log 2 · log 3 ≠ 1`,
  `π ≠ 355/113`, `log(e^(4i)) = 4i − 2πi`.

The programs that run the integrator take the code with a literal number of parameters (`Tower.codeIn`), so that
compiling them does not compute the tower.
-/

namespace VerifiedRisch.Examples.ConstTowerEx

open VerifiedRisch VerifiedRisch.CTower

private def q (a : ℚ) : CExpr := .num (a, 0)
private def lg (a : ℚ) : CExpr := (q a).log
private def sub (a b : CExpr) : CExpr := a.add b.neg

private def root (a : CExpr) (q : ℚ) : CExpr := (a.log.mul (.num (q, 0))).exp

/-- The tower over `ℚ` for `e`, and the code of `e` in it. -/
private def codeQ (e : CExpr) : (T : Tower ℚ) × PT ℚ T.r :=
  let T := towerQ [e]
  ⟨T, (T.code e).getD (cst T.P T.r 0)⟩

/-- A constant, and `x`, in `C(x)`. -/
private def xc {β : Type} (P : RischOps β) (r : ℕ) (c : PT β r) : GFrac (PT β r) := ([c], [(ops P r).O.one])
private def xB {β : Type} (P : RischOps β) (r : ℕ) : GFrac (PT β r) :=
  ([(ops P r).O.zero, (ops P r).O.one], [(ops P r).O.one])

/-- `∫ c / log x` over `C(x)(log x)`. -/
private def intDivLog {β : Type} (P : RischOps β) (r : ℕ) (c : PT β r) : String :=
  let X := xOps (ops P r)
  answerTag ((ktOps X false (xB P r)).integrate ([xc P r c], [X.O.zero, X.O.one]))

private def L6 := codeQ (lg 6)
private def X6 : RischOps (GFrac (PT ℚ L6.1.r)) := xOps (ops ratOps L6.1.r)
/-- `log(6) x`. -/
private def ax : GFrac (PT ℚ L6.1.r) := ([(ops ratOps L6.1.r).O.zero, L6.2], [(ops ratOps L6.1.r).O.one])

theorem base_log6 : L6.1.logB = [6] := by native_decide

theorem int_log6_x : answerTag (X6.integrate ax) = "elementary" := by native_decide

theorem new_exp_log6_x : newLevelOk X6 true ax = true := by native_decide

theorem int_exp_log6_x :
    answerTag ((ktOps X6 true ax).integrate ([X6.O.zero, X6.O.one], [X6.O.one])) = "elementary" := by
  native_decide

theorem int_inv_sq_sub_log6 : answerTag (X6.integrate
    ([(ops ratOps L6.1.r).O.one], [(ops ratOps L6.1.r).O.neg L6.2, (ops ratOps L6.1.r).O.zero,
      (ops ratOps L6.1.r).O.one])) = "elementary" := by
  native_decide

private def e4 : CExpr := sub ((lg 2).add (lg 3)) (lg 6)
private def L4 := codeQ e4

theorem base_e4 : L4.1.logB = [2, 3] ∧ okBase L4.1.logB = true := by native_decide

theorem zero_e4 : (ops ratOps L4.1.r).O.isZero L4.2 = true := by native_decide

theorem int_e4_div_log : intDivLog ratOps L4.1.r L4.2 = "elementary" := by native_decide

/-- With three independent parameters in place of `log 2`, `log 3`, `log 6`. -/
private def c3 : PT ℚ 3 := (ops ratOps 3).O.add ((ops ratOps 3).O.add (gen ratOps 3 0) (gen ratOps 3 1))
  ((ops ratOps 3).O.neg (gen ratOps 3 2))

theorem int_indep_div_log : intDivLog ratOps 3 c3 = "not elementary" := by native_decide

/-! ### Over `ℚ(√2)` -/

private def f2 : CPoly ℚ := [-2, 0, 1]
open CPoly Polynomial in
private instance : Fact (Irreducible (toPoly f2)) := ⟨Kron.irredQ_sound f2 (by decide +kernel)⟩

/-- The tower over `ℚ(√2)`, `θ = √2`. -/
private def towerS (es : List CExpr) : Tower (NFK.NF f2) :=
  mkTower (Nf.nfOps f2) (fun b ↦ b.1) (NFK.mk f2) 2 [(2, 2, Nf.theta f2)] none es

private def sqrt2 : CExpr := root (q 2) (1 / 2)

theorem root_for : rootFor [sqrt2] = some (2, 2) := by native_decide

private def T_int_x_pow_sqrt2 : Tower (NFK.NF f2) := towerS [sqrt2]

/-- `x^√2 = exp (√2 log x)` over `ℚ(√2)(x)(log x)`. -/
theorem int_x_pow_sqrt2 :
    let T := T_int_x_pow_sqrt2
    let c := (T.codeIn 0 sqrt2).getD (cst T.P 0 0)
    let X := xOps (ops T.P 0)
    let L := ktOps X false (xB T.P 0)
    let u : GFrac (GFrac (PT (NFK.NF f2) 0)) := ([X.O.zero, xc T.P 0 c], [X.O.one])
    T.r = 0 ∧ newLevelOk L true u = true ∧
      answerTag ((ktOps L true u).integrate ([L.O.zero, L.O.one], [L.O.one])) = "elementary" := by
  native_decide

private def eS : CExpr := sqrt2.exp

private def T_int_exp_sqrt2_x : Tower (NFK.NF f2) := towerS [eS]

/-- `∫ e^√2 x`, with `e^√2` the one parameter. -/
theorem int_exp_sqrt2_x :
    let T := T_int_exp_sqrt2_x
    let c := (T.codeIn 1 eS).getD (cst T.P 1 0)
    T.r = 1 ∧ answerTag ((xOps (ops T.P 1)).integrate ([(ops T.P 1).O.zero, c], [(ops T.P 1).O.one])) =
      "elementary" := by
  native_decide

private def e7 : CExpr := sub ((q 2).mul sqrt2).exp (eS.mul eS)

private def T_int_e7_div_log : Tower (NFK.NF f2) := towerS [e7]

theorem int_e7_div_log :
    let T := T_int_e7_div_log
    let c := (T.codeIn 1 e7).getD (cst T.P 1 1)
    T.r = 1 ∧ (ops T.P 1).O.isZero c = true ∧ intDivLog T.P 1 c = "elementary" := by
  native_decide

/-! ### Refined generators -/

private def e8 : CExpr := sub (q 1).exp ((q (1 / 2)).exp.mul (q (1 / 2)).exp)

private def T_int_e8_div_log : Tower ℚ := towerQ [e8]

theorem int_e8_div_log :
    let T := T_int_e8_div_log
    let c := (T.codeIn 1 e8).getD (cst T.P 1 1)
    T.expB = [[1 / 2]] ∧ T.r = 1 ∧ (ops T.P 1).O.isZero c = true ∧ intDivLog T.P 1 c = "elementary" := by
  native_decide

/-! ### What the codes mean

Assuming Schanuel's conjecture (a hypothesis), each tower above embeds into `ℂ` with every parameter
sent to its value, and the code of the constant is sent to the constant (`Tower.code_val`). -/

open RTB.Schanuel in
theorem mean_log6 (hS : Statement) :
    Tower.V hS (soundQ [lg 6] (by native_decide))
      (((towerQ [lg 6]).code (lg 6)).get (by native_decide)) = Complex.log 6 := by
  refine (Tower.code_val_get hS _ _).trans ?_
  simp [lg, q, CExpr.val, toC_of_im]

open RTB.Schanuel in
theorem mean_e8 (hS : Statement) :
    Tower.V hS (soundQ [e8] (by native_decide)) (((towerQ [e8]).code e8).get (by native_decide)) =
      Complex.exp 1 - Complex.exp (1 / 2) * Complex.exp (1 / 2) := by
  refine (Tower.code_val_get hS _ _).trans ?_
  simp [e8, sub, q, CExpr.val, toC_of_im, sub_eq_add_neg]

open CPoly Polynomial in
private lemma toPoly_f2 : toPoly f2 = X ^ 2 - C 2 := by
  simp [f2]; ring

open CPoly Polynomial in
private lemma natDegree_f2 : (toPoly f2).natDegree = 2 := by
  rw [toPoly_f2]; exact natDegree_X_pow_sub_C

/-- `√2 = exp (log 2 / 2)` in `ℂ`. -/
private noncomputable def s2 : ℂ := Complex.exp (Complex.log 2 / 2)

open CPoly Polynomial in
private lemma aeval_s2 : aeval s2 (toPoly f2) = 0 := by
  have : s2 ^ 2 = 2 := by
    rw [s2, ← Complex.exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log two_ne_zero]
  rw [toPoly_f2]; simp [this]

private lemma s2_eq : s2 = Complex.exp (Complex.log ((2 : ℚ) : ℂ) / ((2 : ℕ) : ℂ)) := by
  simp [s2]

open RTB.Schanuel in
theorem mean_sqrt2 (hS : Statement) :
    Tower.V hS (soundNf f2 s2 aeval_s2 (by norm_num) s2_eq natDegree_f2 none (by simp) [sqrt2]
      (by native_decide))
      (((towerS [sqrt2]).code sqrt2).get (by native_decide)) =
      Complex.exp (Complex.log 2 * (1 / 2)) := by
  refine (Tower.code_val_get hS _ _).trans ?_
  simp [sqrt2, root, q, CExpr.val, toC_of_im]

open RTB.Schanuel in
theorem mean_e7 (hS : Statement) :
    Tower.V hS (soundNf f2 s2 aeval_s2 (by norm_num) s2_eq natDegree_f2 none (by simp) [e7]
      (by native_decide))
      (((towerS [e7]).code e7).get (by native_decide)) = e7.val :=
  Tower.code_val_get hS _ _

/-! ### `log` of a negative rational, and `π` over `ℚ(i)` -/

/-- `log(−2) = log 2 + πi`, with `πi` a parameter. -/
private def Lm2 := codeQ (lg (-2))

theorem int_logm2_x :
    Lm2.1.logB = [2] ∧ Lm2.1.pi = true ∧
      answerTag ((xOps (ops ratOps Lm2.1.r)).integrate
        ([(ops ratOps Lm2.1.r).O.zero, Lm2.2], [(ops ratOps Lm2.1.r).O.one])) = "elementary" := by
  native_decide

open RTB.Schanuel in
theorem mean_logm2 (hS : Statement) :
    Tower.V hS (soundQ [lg (-2)] (by native_decide))
      (((towerQ [lg (-2)]).code (lg (-2))).get (by native_decide)) = Complex.log (-2) := by
  refine (Tower.code_val_get hS _ _).trans ?_
  simp [lg, q, CExpr.val, toC_of_im]

private def T_int_pi_x : Tower (NFK.NF fI) := towerI [CExpr.pi]

/-- `π = −i log(−1)`: one parameter, `πi`. -/
theorem int_pi_x :
    let T := T_int_pi_x
    let c := (T.codeIn 1 CExpr.pi).getD (cst T.P 1 0)
    T.r = 1 ∧ answerTag ((xOps (ops T.P 1)).integrate ([(ops T.P 1).O.zero, c],
      [(ops T.P 1).O.one])) = "elementary" := by
  native_decide

private def T_int_inv_sq_add_pi : Tower (NFK.NF fI) := towerI [CExpr.pi]

theorem int_inv_sq_add_pi :
    let T := T_int_inv_sq_add_pi
    let c := (T.codeIn 1 CExpr.pi).getD (cst T.P 1 0)
    T.r = 1 ∧ answerTag ((xOps (ops T.P 1)).integrate ([(ops T.P 1).O.one],
      [c, (ops T.P 1).O.zero, (ops T.P 1).O.one])) = "elementary" := by
  native_decide

/-! ### Exponentials of earlier parameters -/

private def ePi : CExpr := CExpr.pi.exp
private def eLL : CExpr := ((lg 2).mul (lg 3)).exp


private def T_int_epi_x : Tower (NFK.NF fI) := towerI [ePi]

/-- `∫ e^π x` over `ℚ(i)(πi, e^π)`. -/
theorem int_epi_x :
    let T := T_int_epi_x
    let c := (T.codeIn 2 ePi).getD (cst T.P 2 0)
    T.r = 2 ∧ answerTag ((xOps (ops T.P 2)).integrate ([(ops T.P 2).O.zero, c],
      [(ops T.P 2).O.one])) = "elementary" := by
  native_decide

private def T_int_eLL_x : Tower ℚ := towerQ [eLL]

/-- `e^(log 2 · log 3)` is a third parameter. -/
theorem int_eLL_x :
    let T := T_int_eLL_x
    let c := (T.codeIn 3 eLL).getD (cst T.P 3 0)
    T.r = 3 ∧ answerTag ((xOps (ops T.P 3)).integrate ([(ops T.P 3).O.zero, c],
      [(ops T.P 3).O.one])) = "elementary" := by
  native_decide

/-- `e^π − (e^(π/2))²` is `0`, and `e^(πi) = −1`. -/
private def e9 : CExpr := sub ePi ((CExpr.pi.mul (q (1 / 2))).exp.mul (CExpr.pi.mul (q (1 / 2))).exp)
private def e10 : CExpr := (CExpr.pi.mul (.num (0, 1))).exp.add (q 1)

private def T_zero_e9_e10 : Tower (NFK.NF fI) := towerI [e9, e10]

theorem zero_e9_e10 :
    let T := T_zero_e9_e10
    T.r = 2 ∧ (T.codeIn 2 e9).isSome ∧ (ops T.P 2).O.isZero ((T.codeIn 2 e9).getD (cst T.P 2 1)) = true ∧
      (ops T.P 2).O.isZero ((T.codeIn 2 e10).getD (cst T.P 2 1)) = true := by
  native_decide

open RTB.Schanuel in
theorem mean_eLL (hS : Statement) :
    Tower.V hS (soundQ [eLL] (by native_decide)) (((towerQ [eLL]).code eLL).get (by native_decide)) =
      Complex.exp (Complex.log 2 * Complex.log 3) := by
  refine (Tower.code_val_get hS _ _).trans ?_
  simp [eLL, lg, q, CExpr.val, toC_of_im]

open RTB.Schanuel in
theorem mean_pi (hS : Statement) :
    Tower.V hS (soundI [CExpr.pi] (by native_decide))
      (((towerI [CExpr.pi]).code CExpr.pi).get (by native_decide)) = Real.pi := by
  refine (Tower.code_val_get hS _ _).trans ?_
  exact CExpr.val_pi

open RTB.Schanuel in
theorem mean_epi (hS : Statement) :
    Tower.V hS (soundI [ePi] (by native_decide))
      (((towerI [ePi]).code ePi).get (by native_decide)) = Complex.exp Real.pi := by
  refine (Tower.code_val_get hS _ _).trans ?_
  simp [ePi, CExpr.val]

/-! ### Logarithms of earlier parameters -/

/-- `log(e² − 1)` and `log(e² + 1)`: new parameters, since no product of powers of `e² − 1` and
`e² + 1` is a monomial in `e²`. `log((e² − 1)²)` is not new: it is `2 log(e² − 1)`; `log(e²)` is `2`. -/
private def e2 : CExpr := (q 2).exp
private def eL : CExpr := (sub e2 (q 1)).log
private def eL' : CExpr := (e2.add (q 1)).log
private def eLsq : CExpr := ((sub e2 (q 1)).mul (sub e2 (q 1))).log

private def T_int_eL_x : Tower ℚ := towerQ [eL]

/-- `∫ log(e² − 1) x` over `ℚ(e², log(e² − 1))`. -/
theorem int_eL_x :
    let T := T_int_eL_x
    let c := (T.codeIn 2 eL).getD (cst T.P 2 0)
    T.r = 2 ∧ answerTag ((xOps (ops T.P 2)).integrate ([(ops T.P 2).O.zero, c],
      [(ops T.P 2).O.one])) = "elementary" := by
  native_decide

private def T_logs3 : Tower ℚ := towerQ [eL, eL', eLsq, e2.log]

theorem logs3 :
    let T := T_logs3
    T.r = 3 ∧ (T.codeIn 3 eL).isSome ∧ (T.codeIn 3 eL').isSome ∧
      ((T.codeIn 3 eLsq).bind fun c ↦ (T.codeIn 3 eL).map fun l ↦ (ops T.P 3).O.isZero
        ((ops T.P 3).O.add c ((ops T.P 3).O.neg ((ops T.P 3).O.mul (cst T.P 3 2) l)))) = some true ∧
      (T.codeIn 3 e2.log).map (fun c ↦ (ops T.P 3).O.isZero
        ((ops T.P 3).O.add c ((ops T.P 3).O.neg (cst T.P 3 2)))) = some true := by
  native_decide

/-- `log(log 2)` is a new parameter, though its argument is one. -/
private def eLlog : CExpr := (lg 2).log

private def T_logLog2 : Tower ℚ := towerQ [eLlog]

/-- `∫ log(log 2) x` over `ℚ(log 2, log(log 2))`. -/
theorem int_logLog2_x :
    let T := T_logLog2
    let c := (T.codeIn 2 eLlog).getD (cst T.P 2 0)
    T.r = 2 ∧ answerTag ((xOps (ops T.P 2)).integrate ([(ops T.P 2).O.zero, c],
      [(ops T.P 2).O.one])) = "elementary" := by
  native_decide

private theorem check_eLlog : (towerQ [eLlog]).check = true := by native_decide
private theorem some_eLlog : ((towerQ [eLlog]).codeIn 2 eLlog).isSome = true := by native_decide

open RTB.Schanuel in
theorem mean_eLlog (hS : Statement) :
    Tower.V hS (soundQ [eLlog] check_eLlog)
      (((towerQ [eLlog]).code eLlog).get (Tower.isSome_of_codeIn _ some_eLlog)) =
      Complex.log (Complex.log 2) := by
  refine (Tower.code_val_get hS _ _).trans ?_
  simp [eLlog, lg, q, CExpr.val, toC_of_im]

private theorem check_eL : (towerQ [eL]).check = true := by native_decide
/-- Stated with a literal number of parameters, so that compiling it does not compute the tower. -/
private theorem some_eL : ((towerQ [eL]).codeIn 2 eL).isSome = true := by native_decide

set_option maxHeartbeats 2000000 in
open RTB.Schanuel in
theorem mean_eL (hS : Statement) :
    Tower.V hS (soundQ [eL] check_eL) (((towerQ [eL]).code eL).get (Tower.isSome_of_codeIn _ some_eL)) =
      Complex.log (Complex.exp 2 - 1) := by
  refine (Tower.code_val_get hS _ _).trans ?_
  simp [eL, e2, sub, q, CExpr.val, toC_of_im]
  ring_nf

/-! ### Logarithms of monomials

The logarithm of `q θᵏ ∏ (exp βⱼ)^nⱼ` is `log|q| + (k/n) log|a| + Σ nⱼ βⱼ + σ πi`, with the branch `σ`
fixed by `3.141592 < π < 3.141593`. -/

private def lnegE : CExpr := (q 1).exp.neg.log
private def li : CExpr := (CExpr.num (0, 1)).log
private def l4i : CExpr := ((q 4).mul (.num (0, 1))).exp.log

/-- `log(−e) = 1 + πi`; over `ℚ(i)`, `log i = πi/2` and `log(e^(4i)) = 4i − 2πi`. -/
theorem logs_mono :
    (let T := towerQ [lnegE]
     T.r = 2 ∧ (T.codeIn 2 lnegE).map (fun c ↦ (ops T.P 2).O.isZero ((ops T.P 2).O.add c
       ((ops T.P 2).O.neg ((ops T.P 2).O.add (cst T.P 2 1) (gen T.P 2 0))))) = some true) ∧
    (let T := towerI [li]
     T.r = 1 ∧ (T.codeIn 1 li).map (fun c ↦ (ops T.P 1).O.isZero ((ops T.P 1).O.add c
       ((ops T.P 1).O.neg ((ops T.P 1).O.mul (cst T.P 1 (1 / 2)) (gen T.P 1 0))))) = some true) ∧
    (let T := towerI [l4i]
     T.r = 2 ∧ (T.codeIn 2 l4i).map (fun c ↦ (ops T.P 2).O.isZero ((ops T.P 2).O.add c
       ((ops T.P 2).O.neg ((ops T.P 2).O.add ((ops T.P 2).O.mul (cst T.P 2 4) (up T.P 2 (Nf.theta fI)))
         ((ops T.P 2).O.mul (cst T.P 2 (-2)) (gen T.P 2 0)))))) = some true) := by
  native_decide

private theorem check_lnegE : (towerQ [lnegE]).check = true := by native_decide
private theorem some_lnegE : ((towerQ [lnegE]).codeIn 2 lnegE).isSome = true := by native_decide

set_option maxHeartbeats 2000000 in
open RTB.Schanuel in
theorem mean_lnegE (hS : Statement) :
    Tower.V hS (soundQ [lnegE] check_lnegE)
      (((towerQ [lnegE]).code lnegE).get (Tower.isSome_of_codeIn _ some_lnegE)) =
      Complex.log (-Complex.exp 1) := by
  refine (Tower.code_val_get hS _ _).trans ?_
  simp [lnegE, q, CExpr.val, toC_of_im]

private theorem check_l4i : (towerI [l4i]).check = true := by native_decide
private theorem some_l4i : ((towerI [l4i]).codeIn 2 l4i).isSome = true := by native_decide

set_option maxHeartbeats 2000000 in
open RTB.Schanuel in
theorem mean_l4i (hS : Statement) :
    Tower.V hS (soundI [l4i] check_l4i)
      (((towerI [l4i]).code l4i).get (Tower.isSome_of_codeIn _ some_l4i)) =
      Complex.log (Complex.exp (4 * Complex.I)) := by
  refine (Tower.code_val_get hS _ _).trans ?_
  simp only [l4i, q, CExpr.val, QI.toC]
  congr 3 <;> apply Complex.ext <;> simp

/-! ### The zero test on the tower

Assuming Schanuel's conjecture, `zeroQ` and `zeroI` decide whether a constant is `0` whenever the tower has
a code for it, with no digits for `≠ 0`. -/

private def z1 : CExpr := sub lnegE ((q 1).add (lg (-1)))
private def z2 : CExpr := sub ((lg 2).mul (lg 3)) (q 1)
private def z3 : CExpr := sub CExpr.pi (q (355 / 113))
private def z4 : CExpr := sub l4i ((CExpr.num (0, 4)).add ((q (-2)).mul (CExpr.pi.mul (.num (0, 1)))))

open RTB.Schanuel in
/-- `log(−e) = 1 + log(−1)`. -/
theorem zero_z1 (hS : Statement) : z1.val = 0 := zeroQ_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `log 2 · log 3 ≠ 1`. -/
theorem ne_z2 (hS : Statement) : z2.val ≠ 0 := zeroQ_ne_zero hS (by native_decide)

open RTB.Schanuel in
/-- `π ≠ 355/113`. -/
theorem ne_z3 (hS : Statement) : z3.val ≠ 0 := zeroI_ne_zero hS (by native_decide)

open RTB.Schanuel in
/-- `log(e^(4i)) = 4i − 2πi`. -/
theorem zero_z4 (hS : Statement) : z4.val = 0 := zeroI_eq_zero hS (by native_decide)

/-! ### Logarithms that depend on earlier ones

`log b` for `b` with `b^d = ∏ wₖ^(nₖ) · q`, `wₖ` the arguments of the earlier logarithms and `q` a
monomial: `d log b = Σ nₖ log wₖ + log q + 2πi j`, with the integer `j` read off balls. -/

private def e1 : CExpr := (q 1).exp
private def em : CExpr := sub e1 (q 1)
private def ep : CExpr := e1.add (q 1)

private def z5 : CExpr := sub ep.log (sub (sub e2 (q 1)).log em.log)
private def z6 : CExpr := sub (sub (q 1) e1).log (em.log.add (lg (-1)))
private def z7 : CExpr := sub ((em.mul em).log.mul (q (1 / 2))) em.log
private def z8 : CExpr := sub (sub (sub e2 (q 1)).log em.log) (q 1)
private def z9 : CExpr := sub (ep.mul (.num (0, 1))).log
  (ep.log.add ((q (1 / 2)).mul (CExpr.pi.mul (.num (0, 1)))))

open RTB.Schanuel in
/-- `log(e + 1) = log(e² − 1) − log(e − 1)`. -/
theorem zero_z5 (hS : Statement) : z5.val = 0 := zeroQ_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `log(1 − e) = log(e − 1) + log(−1)`. -/
theorem zero_z6 (hS : Statement) : z6.val = 0 := zeroQ_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `log((e − 1)²) / 2 = log(e − 1)`. -/
theorem zero_z7 (hS : Statement) : z7.val = 0 := zeroQ_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `log(e² − 1) − log(e − 1) ≠ 1`. -/
theorem ne_z8 (hS : Statement) : z8.val ≠ 0 := zeroQ_ne_zero hS (by native_decide)

open RTB.Schanuel in
/-- `log(i(e + 1)) = log(e + 1) + πi/2`. -/
theorem zero_z9 (hS : Statement) : z9.val = 0 := zeroI_eq_zero hS (by native_decide)

/-! ### The base field read off the expression

`zeroAuto` takes `C = ℚ(a^(1/n))` for the root `a^(1/n)` in the expression, after Kronecker's test that
`Xⁿ − a` is irreducible. -/

private def s3 : CExpr := root (q (-3)) (1 / 2)
private def c2 : CExpr := root (q 2) (1 / 3)

private def z10 : CExpr := sub (sqrt2.mul sqrt2) (q 2)
private def z11 : CExpr := sub sqrt2 (q (1414 / 1000))
private def z12 : CExpr := sub sqrt2.log ((lg 2).mul (q (1 / 2)))
private def z13 : CExpr := sub (sqrt2.exp.mul sqrt2.exp) ((q 2).mul sqrt2).exp
private def z14 : CExpr := (s3.mul s3).add (q 3)
private def z15 : CExpr := sub ((c2.mul c2).mul c2) (q 2)

open RTB.Schanuel in
/-- `√2 · √2 = 2`, over `ℚ(√2)`. -/
theorem zero_z10 (hS : Statement) : z10.val = 0 := zeroAuto_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `√2 ≠ 1.414`. -/
theorem ne_z11 (hS : Statement) : z11.val ≠ 0 := zeroAuto_ne_zero hS (by native_decide)

open RTB.Schanuel in
/-- `log √2 = log 2 / 2`. -/
theorem zero_z12 (hS : Statement) : z12.val = 0 := zeroAuto_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `e^√2 · e^√2 = e^(2√2)`. -/
theorem zero_z13 (hS : Statement) : z13.val = 0 := zeroAuto_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `√−3 · √−3 = −3`, over `ℚ(√−3)`. -/
theorem zero_z14 (hS : Statement) : z14.val = 0 := zeroAuto_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `(2^(1/3))³ = 2`, over `ℚ(2^(1/3))`. -/
theorem zero_z15 (hS : Statement) : z15.val = 0 := zeroAuto_eq_zero hS (by native_decide)

/-! ### Several roots

`zeroRoots` takes `C = ℚ(b₁^(1/n₁), …)` for a coprime base `bⱼ` of the positive radicands, one root at a
time, each checked irreducible over the field before it with that field's factors. -/

private def s6 : CExpr := root (q 6) (1 / 2)
private def s3' : CExpr := root (q 3) (1 / 2)
private def r12 : CExpr := root (q 12) (1 / 4)

private def z16 : CExpr := sub (sqrt2.mul s3') s6
private def z17 : CExpr := sub ((sqrt2.add s3').mul (sqrt2.add s3')) ((q 5).add ((q 2).mul s6))
private def z18 : CExpr := sub (sqrt2.add s3') (q (3146 / 1000))
private def z19 : CExpr := sub ((r12.mul r12).mul (r12.mul r12)) (q 12)
private def z20 : CExpr := sub (sqrt2.mul c2) (root (q 32) (1 / 6))

open RTB.Schanuel in
/-- `√2 · √3 = √6`, over `ℚ(√2, √3)`. -/
theorem zero_z16 (hS : Statement) : z16.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `(√2 + √3)² = 5 + 2√6`. -/
theorem zero_z17 (hS : Statement) : z17.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `√2 + √3 ≠ 3.146`. -/
theorem ne_z18 (hS : Statement) : z18.val ≠ 0 := zeroRoots_ne_zero hS (by native_decide)

open RTB.Schanuel in
/-- `(12^(1/4))⁴ = 12`, over `ℚ(2^(1/2), 3^(1/4))`. -/
theorem zero_z19 (hS : Statement) : z19.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `√2 · 2^(1/3) = 32^(1/6)`, over `ℚ(2^(1/6))`. -/
theorem zero_z20 (hS : Statement) : z20.val = 0 := zeroRoots_eq_zero hS (by native_decide)

/-! ### Perfect powers, and logarithms of real numbers made with `π` -/

private def z21 : CExpr := sub (root (q 4) (1 / 2)) (q 2)
private def z22 : CExpr := sub (root (q 8) (1 / 2)) ((q 2).mul sqrt2)
private def z23 : CExpr := sub (sub (q 1) CExpr.pi).log ((sub CExpr.pi (q 1)).log.add (lg (-1)))
private def z24 : CExpr := sub CExpr.pi.neg.log (CExpr.pi.log.add (lg (-1)))
private def z25 : CExpr := sub (sub CExpr.pi (q 1)).log ((sub (q 1) CExpr.pi).log.add (lg (-1)))

open RTB.Schanuel in
/-- `√4 = 2`: the root of a perfect power is reduced first. -/
theorem zero_z21 (hS : Statement) : z21.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `√8 = 2√2`. -/
theorem zero_z22 (hS : Statement) : z22.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `log(1 − π) = log(π − 1) + log(−1)`: `π − 1` is a real code in `πi` (even powers real, odd ones
imaginary), so the branch is read off its sign. -/
theorem zero_z23 (hS : Statement) : z23.val = 0 := zeroI_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `log(−π) = log π + log(−1)`. -/
theorem zero_z24 (hS : Statement) : z24.val = 0 := zeroI_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `log(π − 1) ≠ log(1 − π) + log(−1)`: the two differ by `2πi`. -/
theorem ne_z25 (hS : Statement) : z25.val ≠ 0 := zeroI_ne_zero hS (by native_decide)

/-! ### Nested roots

A root `exp (q log b)` of an element `b` of `C` is looked for in `C`: a root `u` of `yⁿ − b` there, checked,
with `n log u = log b` shown by balls (`nestedRoot`). -/

private def z26 : CExpr := sub (root ((q 5).add ((q 2).mul s6)) (1 / 2)) (sqrt2.add s3')
private def z27 : CExpr := sub (root ((q 3).add ((q 2).mul sqrt2)) (1 / 2)) ((q 1).add sqrt2)
private def z28 : CExpr := sub (root ((q 3).add ((q 2).mul sqrt2)) (1 / 2)) ((q 1).add s3')

open RTB.Schanuel in
/-- `√(5 + 2√6) = √2 + √3`. -/
theorem zero_z26 (hS : Statement) : z26.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `√(3 + 2√2) = 1 + √2`. -/
theorem zero_z27 (hS : Statement) : z27.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `√(3 + 2√2) ≠ 1 + √3`. -/
theorem ne_z28 (hS : Statement) : z28.val ≠ 0 := zeroRoots_ne_zero hS (by native_decide)

/-! ### Roots of `−1` and other negative rationals

`exp (c log (−1))` with `c` rational is written as a root of `−1` (`piNorm`), and each root of `C` is
adjoined by the factor of `yⁿ − a` that its principal value is a root of. -/

private def piQ (a : ℚ) : CExpr := (q a).mul CExpr.pi

private def z29 : CExpr := sub (CExpr.cos (piQ (1 / 5))) (((q 1).add (root (q 5) (1 / 2))).mul (q (1 / 4)))
private def z30 : CExpr := sub (CExpr.cos (piQ (1 / 4))) (sqrt2.mul (q (1 / 2)))
private def z31 : CExpr := sub (CExpr.sin (piQ (1 / 6))) (q (1 / 2))
private def z32 : CExpr := sub (root (q (-4)) (1 / 4)) (.num (1, 1))
private def z33 : CExpr := sub (CExpr.cos (piQ (1 / 5))) (((root (q 5) (1 / 2)).add (q (-1))).mul (q (1 / 4)))

open RTB.Schanuel in
/-- `cos (π/5) = (1 + √5)/4`. -/
theorem zero_z29 (hS : Statement) : z29.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `cos (π/4) = √2/2`: `√2` is a root of `y² − 2` of degree `1` over `ℚ(exp (πi/4))`. -/
theorem zero_z30 (hS : Statement) : z30.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `sin (π/6) = 1/2`. -/
theorem zero_z31 (hS : Statement) : z31.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `(−4)^(1/4) = 1 + i`: `y⁴ + 4` splits over `ℚ(i)`. -/
theorem zero_z32 (hS : Statement) : z32.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `cos (π/5) ≠ (√5 − 1)/4` (that is `cos (2π/5)`). -/
theorem ne_z33 (hS : Statement) : z33.val ≠ 0 := zeroRoots_ne_zero hS (by native_decide)

/-! ### Roots of elements of `C` as levels

A root `exp (q log w)` with `w` a sum of products of rationals and roots of rationals is a level of its own
(`RStep`, its radicand written in the roots before it), so `√(1 + √2)` is in `C`. -/

private def w12 : CExpr := (q 1).add sqrt2
private def z34 : CExpr := sub ((root w12 (1 / 2)).mul (root w12 (1 / 2))) w12
private def z35 : CExpr := sub ((root ((q 2).add sqrt2) (1 / 2)).mul (root ((q 2).add sqrt2.neg) (1 / 2))) sqrt2
private def z36 : CExpr := sub (root w12 (1 / 2)) (q (14 / 9))

open RTB.Schanuel in
/-- `√(1 + √2)² = 1 + √2`, over `ℚ(√2, √(1 + √2))`. -/
theorem zero_z34 (hS : Statement) : z34.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `√(2 + √2) √(2 − √2) = √2`. -/
theorem zero_z35 (hS : Statement) : z35.val = 0 := zeroRoots_eq_zero hS (by native_decide)

open RTB.Schanuel in
/-- `√(1 + √2) ≠ 14/9`. -/
theorem ne_z36 (hS : Statement) : z36.val ≠ 0 := zeroRoots_ne_zero hS (by native_decide)

/-! ### The field of constants read off the integrand

`XRat.integrate` builds the field of constants from the integrand's own constants (`cfOps`), so
`∫ log(6) x` and `∫ √2 x` go the same way; `XRat.integrate_spec` says the answer is right. -/

/-- `∫ f = k e x²` over the field of constants read off `f`: the log terms have coefficient `0`. -/
private def antiOk (f : XRat) (e : CExpr) (k : ℚ) : Bool :=
  match f.integrate, cfCode f.consts e with
  | some (.elem g logs), some c =>
    let C := cfOps f.consts
    let X := xOps C
    logs.all (fun t ↦ t.C.all X.O.isZero) &&
      X.O.isZero (X.O.add g (X.O.neg ([C.O.zero, C.O.zero, C.O.mul (cst (cfTower f.consts).P _ k) c], [C.O.one])))
  | _, _ => false

private def fLog6 : XRat := ⟨[q 0, lg 6], [q 1]⟩
private def fSqrt2 : XRat := ⟨[q 0, sqrt2], [q 1]⟩

/-- `∫ log(6) x dx = log(6) x² / 2`. -/
theorem int_log6_x_read : antiOk fLog6 (lg 6) (1 / 2) = true := by native_decide

/-- `∫ √2 x dx = √2 x² / 2`. -/
theorem int_sqrt2_x_read : antiOk fSqrt2 sqrt2 (1 / 2) = true := by native_decide

/-- The field of constants for `log 6` is `ℚ(log 6)`, and for `√2` it is `ℚ(√2)`. -/
theorem fields_read : (cfTower fLog6.consts).r = 1 ∧ cfRoots fLog6.consts = [] ∧
    (cfTower fSqrt2.consts).r = 0 ∧ cfRoots fSqrt2.consts = [RStep.ofQ 2 2] := by native_decide

/-! ### Symbolic parameters

`PRat.integrate` works over `C(a₀, …, a_{m−1})(x)`, `C` read off the constants and the `aᵢ` free parameters;
`PRat.integrate_spec` says the answer is right for every value of them that is free (`ParamsFree`). -/

private def pq (a : ℚ) : PExpr := .const (q a)
private def pa : PExpr := .var 0
private def pb : PExpr := .var 1

/-- `∫ f = g` over the field with parameters, `g` given by its coefficients; the log terms have coefficient `0`. -/
private def pAntiOk (f : PRat) (g : List PExpr) : Bool :=
  match f.integrate, pfCodes f.consts f.m g with
  | some (.elem G logs), some gs =>
    let X := xOps (pfOps f.consts f.m)
    logs.all (fun t ↦ t.C.all X.O.isZero) && X.O.isZero (X.O.add G (X.O.neg (gs, [(pfOps f.consts f.m).O.one])))
  | _, _ => false

/-- `∫ a x² dx = a x³ / 3`. -/
theorem int_a_x2 : pAntiOk ⟨[pq 0, pq 0, pa], [pq 1], 1⟩ [pq 0, pq 0, pq 0, .mul pa (pq (1 / 3))] = true := by
  native_decide

/-- `∫ dx / (x² + a)` is elementary over `ℚ(a)`. -/
theorem int_inv_x2_a : (PRat.integrate ⟨[pq 1], [pa, pq 0, pq 1], 1⟩).map answerTag = some "elementary" := by
  native_decide

/-- `∫ (a + b x) dx = a x + b x² / 2`, two parameters. -/
theorem int_a_bx : pAntiOk ⟨[pa, pb], [pq 1], 2⟩ [pq 0, pa, .mul pb (pq (1 / 2))] = true := by
  native_decide

/-- `∫ √2 a x dx = √2 a x² / 2`, a parameter over `ℚ(√2)`. -/
theorem int_sqrt2_a_x : pAntiOk ⟨[pq 0, .mul (.const sqrt2) pa], [pq 1], 1⟩
    [pq 0, pq 0, .mul (.mul (.const sqrt2) pa) (pq (1 / 2))] = true := by
  native_decide

/-- `∫ dx / (x − a)` is elementary, a logarithm. -/
theorem int_inv_x_a : (PRat.integrate ⟨[pq 1], [.neg pa, pq 1], 1⟩).map answerTag = some "elementary" := by
  native_decide

end VerifiedRisch.Examples.ConstTowerEx
