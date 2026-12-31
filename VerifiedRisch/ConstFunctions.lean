import VerifiedRisch.ConstExpr
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Functions at constants

Powers, roots, `π`, and the trigonometric and hyperbolic functions and their inverses, written with
the constructors of `CExpr`, and their values. With these the zero test of `ConstExpr` covers them.
-/

namespace VerifiedRisch

namespace CExpr

/-- A rational number. -/
def ofRat (q : ℚ) : CExpr := .num (q, 0)
/-- `i`. -/
def I : CExpr := .num (0, 1)
/-- `a - b`. -/
def sub (a b : CExpr) : CExpr := a.add b.neg
/-- `a / b`. -/
def div (a b : CExpr) : CExpr := a.mul b.inv

/-- `aⁿ`. -/
def npow (a : CExpr) : ℕ → CExpr
  | 0 => ofRat 1
  | n + 1 => (npow a n).mul a

/-- `a ^ b` for `a ≠ 0`. -/
def cpow (a b : CExpr) : CExpr := (a.log.mul b).exp

/-- `a ^ (1 / n)` for `a ≠ 0`, principal value. -/
def nthRoot (a : CExpr) (n : ℕ) : CExpr := a.cpow (ofRat (1 / n))

/-- `π = -i log (-1)`. -/
def pi : CExpr := (ofRat (-1)).log.mul (.num (0, -1))

/-- `cosh a`. -/
def cosh (a : CExpr) : CExpr := (a.exp.add a.neg.exp).mul (ofRat (1 / 2))
/-- `sinh a`. -/
def sinh (a : CExpr) : CExpr := (a.exp.sub a.neg.exp).mul (ofRat (1 / 2))
/-- `tanh a`. -/
def tanh (a : CExpr) : CExpr := a.sinh.div a.cosh
/-- `cos a`. -/
def cos (a : CExpr) : CExpr := (I.mul a).cosh
/-- `sin a`. -/
def sin (a : CExpr) : CExpr := (I.mul a).sinh.mul (.num (0, -1))
/-- `tan a`. -/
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

@[simp] lemma val_ofRat (q : ℚ) : (ofRat q).val = q := QI.toC_rat q

@[simp] lemma val_I : I.val = Complex.I := by
  apply Complex.ext <;> simp [I, val, QI.toC]

/-- A rational multiple of `i`. -/
private lemma toC_zero_mk (q : ℚ) : QI.toC (0, q) = q * Complex.I := by
  apply Complex.ext <;> simp [QI.toC]

@[simp] lemma val_sub : (a.sub b).val = a.val - b.val := (sub_eq_add_neg _ _).symm

@[simp] lemma val_div : (a.div b).val = a.val / b.val := (div_eq_mul_inv _ _).symm

@[simp] lemma val_npow (n : ℕ) : (a.npow n).val = a.val ^ n := by
  induction n with
  | zero => simp [npow]
  | succ n ih => rw [pow_succ, ← ih]; rfl

lemma val_cpow (h : a.val ≠ 0) : (a.cpow b).val = a.val ^ b.val :=
  (Complex.cpow_def_of_ne_zero h _).symm

lemma val_nthRoot (h : a.val ≠ 0) (n : ℕ) : (a.nthRoot n).val = a.val ^ ((n : ℂ)⁻¹) := by
  rw [nthRoot, val_cpow _ _ h, val_ofRat]; push_cast; rw [one_div]

@[simp] lemma val_pi : pi.val = Real.pi := by
  simp only [pi, val, val_ofRat, toC_zero_mk]
  push_cast
  rw [Complex.log_neg_one]
  linear_combination (-(Real.pi : ℂ)) * Complex.I_mul_I

@[simp] lemma val_cosh : a.cosh.val = Complex.cosh a.val := by
  simp only [cosh, val, val_ofRat, Complex.cosh]; push_cast; ring

@[simp] lemma val_sinh : a.sinh.val = Complex.sinh a.val := by
  simp only [sinh, val, val_sub, val_ofRat, Complex.sinh]; push_cast; ring

@[simp] lemma val_tanh : a.tanh.val = Complex.tanh a.val := by
  rw [tanh, val_div, val_sinh, val_cosh, Complex.tanh]

@[simp] lemma val_cos : a.cos.val = Complex.cos a.val := by
  simp only [cos, val, val_cosh, val_I]
  rw [mul_comm, Complex.cosh_mul_I]

@[simp] lemma val_sin : a.sin.val = Complex.sin a.val := by
  simp only [sin, val, val_sinh, val_I, toC_zero_mk]
  rw [mul_comm Complex.I, Complex.sinh_mul_I]
  push_cast
  linear_combination (-Complex.sin a.val) * Complex.I_mul_I

@[simp] lemma val_tan : a.tan.val = Complex.tan a.val := by
  rw [tan, val_div, val_sin, val_cos, Complex.tan]

@[simp] lemma val_arctan : a.arctan.val = Complex.arctan a.val := by
  simp only [arctan, val, val_div, val_sub, val_ofRat, val_I, toC_zero_mk, Complex.arctan]
  push_cast; ring

lemma val_arctan_real {r : ℝ} (h : a.val = r) : a.arctan.val = Real.arctan r := by
  rw [val_arctan, h, Complex.ofReal_arctan]

/-- The square root of a positive real number. -/
lemma val_nthRoot_two {s : ℝ} (h : a.val = s) (hs : 0 < s) : (a.nthRoot 2).val = √s := by
  rw [val_nthRoot _ (by rw [h]; exact_mod_cast hs.ne'), h, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow hs.le]
  norm_num

lemma val_arsinh {r : ℝ} (h : a.val = r) : a.arsinh.val = Real.arsinh r := by
  have hs : 0 < 1 + r ^ 2 := by positivity
  have h1 : ((ofRat 1).add (a.mul a)).val = (1 + r ^ 2 : ℝ) := by
    simp only [val, val_ofRat, h]; push_cast; ring
  simp only [arsinh, val]
  rw [val_nthRoot_two _ h1 hs, h, ← Complex.ofReal_add, ← Real.exp_arsinh,
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]

lemma val_arcsin {r : ℝ} (h : a.val = r) (h1 : |r| < 1) : a.arcsin.val = Real.arcsin r := by
  have hs : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.1 h1]
  have h2 : ((ofRat 1).sub (a.mul a)).val = (1 - r ^ 2 : ℝ) := by
    simp only [val_sub, val, val_ofRat, h]; push_cast; ring
  have h3 : (I.mul a).val + (√(1 - r ^ 2) : ℝ) = Complex.exp (Real.arcsin r * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arcsin,
      Real.sin_arcsin (abs_lt.1 h1).1.le (abs_lt.1 h1).2.le,
      show (I.mul a).val = I.val * a.val from rfl, val_I, h]; ring
  have hb := Real.neg_pi_div_two_le_arcsin r
  have hb' := Real.arcsin_le_pi_div_two r
  have hp := Real.pi_pos
  change Complex.log ((I.mul a).val + (nthRoot _ 2).val) * QI.toC (0, -1) = _
  rw [toC_zero_mk, val_nthRoot_two _ h2 hs, h3,
    Complex.log_exp (by simp; linarith) (by simp; linarith)]
  push_cast
  linear_combination (-(Real.arcsin r : ℂ)) * Complex.I_mul_I

end CExpr

end VerifiedRisch
