import VerifiedRisch.ConstFunctions
import AntiderivCheck.Expr

/-!
# The zero test for constant expressions of the antiderivative checker

`CExpr.ofExpr` translates an expression of `AntiderivCheck` without the variable into a `CExpr` with
the same value (`CExpr.val_ofExpr`), so `CExpr.isZero` decides whether it is `0`
(`CExpr.isZero_ofExpr`). Symbolic parameters are not translated.
-/

namespace VerifiedRisch

namespace CExpr

/-- `log |a| = log (a²) / 2` for real `a`, which is `Real.log a`. -/
def logAbs (a : CExpr) : CExpr := (a.npow 2).log.mul (ofRat (1 / 2))

lemma val_logAbs {a : CExpr} {r : ℝ} (h : a.val = r) : a.logAbs.val = Real.log r := by
  simp only [logAbs, val, val_npow, val_ofRat, h]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_log (sq_nonneg _), Real.log_pow]
  push_cast; ring

/-- The elementary functions of the checker. -/
def isElem : AntiderivCheck.Fn → Bool
  | .sin | .cos | .sinh | .cosh | .arctan | .arcsin | .arsinh | .artanh => true
  | _ => false

/-- An elementary function of the checker at a constant. -/
def ofFn : AntiderivCheck.Fn → CExpr → Option CExpr
  | .sin, a => some a.sin
  | .cos, a => some a.cos
  | .sinh, a => some a.sinh
  | .cosh, a => some a.cosh
  | .arctan, a => some a.arctan
  | .arcsin, a => some a.arcsin
  | .arsinh, a => some a.arsinh
  | .artanh, a => some ((((ofRat 1).add a).div ((ofRat 1).sub a)).logAbs.mul (ofRat (1 / 2)))
  | _, _ => none

lemma ofFn_isSome (f : AntiderivCheck.Fn) (a : CExpr) : (ofFn f a).isSome = isElem f := by
  cases f <;> rfl

variable [AntiderivCheck.ParVal]

theorem val_ofFn {f : AntiderivCheck.Fn} {a c : CExpr} {r : ℝ} (h : ofFn f a = some c)
    (ha : a.val = r) (hd : f.Dom r) : c.val = (f.val r : ℂ) := by
  cases f <;> simp only [ofFn, Option.some.injEq, reduceCtorEq] at h <;> subst h
  case sin => rw [val_sin, ha]; exact (Complex.ofReal_sin r).symm
  case cos => rw [val_cos, ha]; exact (Complex.ofReal_cos r).symm
  case sinh => rw [val_sinh, ha]; exact (Complex.ofReal_sinh r).symm
  case cosh => rw [val_cosh, ha]; exact (Complex.ofReal_cosh r).symm
  case arctan => exact val_arctan_real _ ha
  case arcsin =>
    refine val_arcsin _ ha ?_
    have hd : 0 < 1 - r ^ 2 := hd
    exact (sq_lt_one_iff_abs_lt_one r).1 (by linarith)
  case arsinh => exact val_arsinh _ ha
  case artanh =>
    have h1 : (((ofRat 1).add a).div ((ofRat 1).sub a)).val = ((1 + r) / (1 - r) : ℝ) := by
      simp only [val_div, val_sub, val, val_ofRat, ha]; push_cast; ring
    change (logAbs _).val * (ofRat (1 / 2)).val = ((Real.log ((1 + r) / (1 - r)) / 2 : ℝ) : ℂ)
    rw [val_logAbs h1, val_ofRat]; push_cast; ring

open AntiderivCheck in
/-- A constant expression of the checker as a `CExpr`; nothing if the variable or a symbolic
parameter occurs. `root a q` is `exp (log a / q)`. -/
def ofExpr : Expr → Option CExpr
  | .const c => some (ofRat c)
  | .var => none
  | .add a b => do return (← ofExpr a).add (← ofExpr b)
  | .mul a b => do return (← ofExpr a).mul (← ofExpr b)
  | .neg a => do return (← ofExpr a).neg
  | .div a b => do return (← ofExpr a).div (← ofExpr b)
  | .pow a n => do return (← ofExpr a).npow n
  | .exp a => do return (← ofExpr a).exp
  | .log a => do return (← ofExpr a).logAbs
  | .root a q => do return (← ofExpr a).nthRoot q
  | .pi => some pi
  | .fn f a => do ofFn f (← ofExpr a)

/-- The value is the real value, wherever the rules of the checker apply. -/
theorem val_ofExpr {e : AntiderivCheck.Expr} {c : CExpr} {x : ℝ} (h : ofExpr e = some c)
    (hg : e.Good x) : c.val = (e.eval x : ℂ) := by
  induction e generalizing c with
  | const q => cases h; simp [AntiderivCheck.Expr.eval]
  | var => cases h
  | add a b iha ihb =>
    simp only [ofExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, b', hb, h⟩ := h
    cases h
    simp [val, AntiderivCheck.Expr.eval, iha ha hg.1, ihb hb hg.2]
  | mul a b iha ihb =>
    simp only [ofExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, b', hb, h⟩ := h
    cases h
    simp [val, AntiderivCheck.Expr.eval, iha ha hg.1, ihb hb hg.2]
  | neg a ih =>
    simp only [ofExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, h⟩ := h
    cases h
    simp [val, AntiderivCheck.Expr.eval, ih ha hg]
  | div a b iha ihb =>
    simp only [ofExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, b', hb, h⟩ := h
    cases h
    simp [AntiderivCheck.Expr.eval, iha ha hg.1, ihb hb hg.2.1]
  | pow a n ih =>
    simp only [ofExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, h⟩ := h
    cases h
    simp [AntiderivCheck.Expr.eval, ih ha hg]
  | exp a ih =>
    simp only [ofExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, h⟩ := h
    cases h
    simp [val, AntiderivCheck.Expr.eval, ih ha hg]
  | log a ih =>
    simp only [ofExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, h⟩ := h
    cases h
    exact val_logAbs (ih ha hg.1)
  | root a q ih =>
    simp only [ofExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, h⟩ := h
    cases h
    have hv := ih ha hg.1
    rw [val_nthRoot _ (by rw [hv]; exact_mod_cast hg.2.1.ne'), hv, AntiderivCheck.Expr.eval,
      Complex.ofReal_cpow hg.2.1.le]
    push_cast; rfl
  | pi => cases h; exact val_pi
  | fn f a ih =>
    simp only [ofExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, h⟩ := h
    exact val_ofFn h (ih ha hg.1) hg.2

/-- Everything without the variable and with elementary functions only is translated. -/
theorem ofExpr_isSome {e : AntiderivCheck.Expr} (h : AntiderivCheck.Expr.var ∉ e.atoms)
    (h' : e.hasFn (!isElem ·) = false) : (ofExpr e).isSome = true := by
  induction e with
  | const q | pi => rfl
  | var => simp [AntiderivCheck.Expr.atoms] at h
  | add a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    simp only [AntiderivCheck.Expr.atoms, List.mem_append, not_or] at h
    simp only [AntiderivCheck.Expr.hasFn, Bool.or_eq_false_iff] at h'
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (iha h.1 h'.1)
    obtain ⟨b', hb⟩ := Option.isSome_iff_exists.1 (ihb h.2 h'.2)
    simp [ofExpr, ha, hb]
  | neg a ih | pow a _ ih =>
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (ih h h')
    simp [ofExpr, ha]
  | exp a ih | log a ih | root a _ ih =>
    simp only [AntiderivCheck.Expr.atoms, List.mem_cons, not_or] at h
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (ih h.2 h')
    simp [ofExpr, ha]
  | fn f a ih =>
    simp only [AntiderivCheck.Expr.atoms, List.mem_cons, not_or] at h
    simp only [AntiderivCheck.Expr.hasFn, Bool.or_eq_false_iff, Bool.not_eq_false'] at h'
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (ih h.2 h'.2)
    simpa [ofExpr, ha, ofFn_isSome] using h'.1

/-- The zero test for constant expressions of the checker. -/
theorem isZero_ofExpr (hS : RTB.Schanuel.Statement) (G : ExpLog.Guess) {e : AntiderivCheck.Expr}
    {c : CExpr} {x : ℝ} (h : ofExpr e = some c) (hg : e.Good x) :
    c.isZero hS G = true ↔ e.eval x = 0 := by
  rw [isZero_iff, val_ofExpr h hg, Complex.ofReal_eq_zero]

end CExpr

end VerifiedRisch
