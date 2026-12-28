import VerifiedRisch.ConstExpr
import AntiderivCheck.Expr
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Statements for the open pieces of the zero test for constants

Not part of the library. The definitions of piece 1 are given in full; `sorry` marks what is to be proved
(and, in piece 2, the body of `toConst`).
-/

namespace VerifiedRisch

namespace CExpr

/-! ## Piece 1: `ConstFunctions.lean` -/

def ofRat (q : ℚ) : CExpr := .num (q, 0)
def I : CExpr := .num (0, 1)
def sub (a b : CExpr) : CExpr := a.add b.neg
def div (a b : CExpr) : CExpr := a.mul b.inv

/-- `aⁿ`. -/
def npow (a : CExpr) : ℕ → CExpr
  | 0 => ofRat 1
  | n + 1 => (npow a n).mul a

/-- `a ^ b` for `a ≠ 0`. -/
def cpow (a b : CExpr) : CExpr := (a.log.mul b).exp

/-- `a ^ (1 / n)` for `a ≠ 0`, principal value. -/
def nthRoot (a : CExpr) (n : ℕ) : CExpr := a.cpow (ofRat (1 / n))

def pi : CExpr := (ofRat (-1)).log.mul (.num (0, -1))

def cosh (a : CExpr) : CExpr := (a.exp.add a.neg.exp).mul (ofRat (1 / 2))
def sinh (a : CExpr) : CExpr := (a.exp.sub a.neg.exp).mul (ofRat (1 / 2))
def tanh (a : CExpr) : CExpr := a.sinh.div a.cosh
def cos (a : CExpr) : CExpr := (I.mul a).cosh
def sin (a : CExpr) : CExpr := (I.mul a).sinh.mul (.num (0, -1))
def tan (a : CExpr) : CExpr := a.sin.div a.cos

/-- As in Mathlib: `-i/2 log ((1 + a i) / (1 - a i))`. -/
def arctan (a : CExpr) : CExpr :=
  (((ofRat 1).add (a.mul I)).div ((ofRat 1).sub (a.mul I))).log.mul (.num (0, -1 / 2))

/-- `log (a + √(1 + a²))`, for real `a`. -/
def arsinh (a : CExpr) : CExpr := (a.add (((ofRat 1).add (a.mul a)).nthRoot 2)).log

/-- `-i log (i a + √(1 - a²))`, for real `a` with `|a| < 1`. -/
def arcsin (a : CExpr) : CExpr :=
  ((I.mul a).add (((ofRat 1).sub (a.mul a)).nthRoot 2)).log.mul (.num (0, -1))

variable (a b : CExpr)

@[simp] lemma val_ofRat (q : ℚ) : (ofRat q).val = q := sorry
@[simp] lemma val_I : I.val = Complex.I := sorry
@[simp] lemma val_sub : (a.sub b).val = a.val - b.val := sorry
@[simp] lemma val_div : (a.div b).val = a.val / b.val := sorry
@[simp] lemma val_npow (n : ℕ) : (a.npow n).val = a.val ^ n := sorry
lemma val_cpow (h : a.val ≠ 0) : (a.cpow b).val = a.val ^ b.val := sorry
lemma val_nthRoot (h : a.val ≠ 0) (n : ℕ) : (a.nthRoot n).val = a.val ^ ((n : ℂ)⁻¹) := sorry
@[simp] lemma val_pi : pi.val = Real.pi := sorry
@[simp] lemma val_cosh : a.cosh.val = Complex.cosh a.val := sorry
@[simp] lemma val_sinh : a.sinh.val = Complex.sinh a.val := sorry
@[simp] lemma val_tanh : a.tanh.val = Complex.tanh a.val := sorry
@[simp] lemma val_cos : a.cos.val = Complex.cos a.val := sorry
@[simp] lemma val_sin : a.sin.val = Complex.sin a.val := sorry
@[simp] lemma val_tan : a.tan.val = Complex.tan a.val := sorry
@[simp] lemma val_arctan : a.arctan.val = Complex.arctan a.val := sorry
lemma val_arctan_real {r : ℝ} (h : a.val = r) : a.arctan.val = Real.arctan r := sorry
lemma val_arsinh {r : ℝ} (h : a.val = r) : a.arsinh.val = Real.arsinh r := sorry
lemma val_arcsin {r : ℝ} (h : a.val = r) (h1 : |r| < 1) : a.arcsin.val = Real.arcsin r := sorry

/-! ## Piece 2: `ConstOfExpr.lean` -/

open AntiderivCheck in
/-- A constant expression of the checker as a `CExpr`; nothing if the variable occurs. `log a` is
`log (a²) / 2`, since `Real.log a = log |a|`; `root a q` is `exp (log a / q)`. -/
def ofExpr : Expr → Option CExpr := sorry

/-- The value is the real value, wherever the rules of the checker apply. -/
theorem val_ofExpr {e : AntiderivCheck.Expr} {c : CExpr} {x : ℝ} (h : ofExpr e = some c)
    (hg : e.Good x) : c.val = (e.eval x : ℂ) := sorry

/-- Everything without the variable is translated. -/
theorem ofExpr_isSome {e : AntiderivCheck.Expr} (h : AntiderivCheck.Expr.var ∉ e.atoms) :
    (ofExpr e).isSome = true := sorry

/-- The zero test for constant expressions of the checker. -/
theorem isZero_ofExpr (hS : RTB.Schanuel.Statement) (G : ExpLog.Guess) {e : AntiderivCheck.Expr}
    {c : CExpr} {x : ℝ} (h : ofExpr e = some c) (hg : e.Good x) :
    c.isZero hS G = true ↔ e.eval x = 0 := sorry

end CExpr

end VerifiedRisch
