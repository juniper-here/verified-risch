import VerifiedRisch.TowerRootSupply
import VerifiedRisch.Examples.Tower

/-!
# Towers built from lists of steps

`answer x₀ steps f` builds the tower of the steps near `x₀` (`towerAt`), reads the integrand `f` into it and runs the integrator. `towerAt_decide` says that
the answer is exact, given Schanuel's conjecture.
The runs are in `scripts/bench/TowerAt.lean`; they are evaluated in the interpreter and are not theorems.
-/

namespace VerifiedRisch.Examples.TowerAt

open VerifiedRisch

/-- An expression as text. -/
def showC : CExpr → String
  | .num a => if a.2 = 0 then toString a.1 else s!"({a.1} + {a.2}i)"
  | .add a b => s!"({showC a} + {showC b})"
  | .neg a => s!"-{showC a}"
  | .mul a b => s!"{showC a}*{showC b}"
  | .inv a => s!"1/{showC a}"
  | .exp a => s!"exp({showC a})"
  | .log a => s!"log({showC a})"

def showEx : Ex CExpr → String
  | .x => "x"
  | .rat q => toString q
  | .const c => showC c
  | .step i => s!"s{i}"
  | .add a b => s!"({showEx a} + {showEx b})"
  | .neg a => s!"-{showEx a}"
  | .mul a b => s!"{showEx a}*{showEx b}"
  | .inv a => s!"1/{showEx a}"

def showStop : Stop CExpr → String
  | .later => "a step refers to a later one"
  | .logZero => "log 0"
  | .rootZero => "a root of the zero polynomial"
  | .factor => "not shown which factor belongs to the root"
  | .genus => "the curve of the root has genus 1 or more"
  | .noCode e => s!"no code for the constant {showEx e}"
  | .noField e => s!"no field with the constant {showEx e}"

/-- The answer for the integrand `f`, or the reason why there is no tower. -/
def answer (x₀ : CExpr) (steps : List (TStep CExpr)) (f : Ex CExpr) : String :=
  match towerAt x₀ steps [f] with
  | .noValue => "a step has no value at the point"
  | .noConsts => "no field for the constants of the input"
  | .stop w => showStop w
  | .ok B => match B.code f with
    | none => "the integrand has a constant or a step that is not in the tower"
    | some a => answerTag (B.T.P.integrate a)

/-- Is the integrand `f` zero in the tower of the steps? -/
def isZeroAt (x₀ : CExpr) (steps : List (TStep CExpr)) (f : Ex CExpr) : Option Bool :=
  match towerAt x₀ steps [f] with
  | .ok B => (B.code f).map B.T.P.O.isZero
  | _ => none

/-! ### Notation for the examples -/

def one : CExpr := .num (1, 0)
def r (q : ℚ) : Ex CExpr := .rat q
def lg (q : ℚ) : Ex CExpr := .const (.log (.num (q, 0)))
def x : Ex CExpr := .x
def s (i : ℕ) : Ex CExpr := .step i
def div (a b : Ex CExpr) : Ex CExpr := .mul a (.inv b)
def sub (a b : Ex CExpr) : Ex CExpr := .add a (.neg b)
/-- The root of `yⁿ = a`. -/
def rt (n : ℕ) (a : Ex CExpr) : TStep CExpr := .root (.neg a :: (List.replicate (n - 1) (.rat 0) ++ [.rat 1]))

end VerifiedRisch.Examples.TowerAt
