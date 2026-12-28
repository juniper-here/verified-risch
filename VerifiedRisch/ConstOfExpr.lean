import VerifiedRisch.ConstFunctions
import AntiderivCheck.Expr

/-!
# The zero test for constant expressions of the antiderivative checker

`CExpr.ofExpr` translates an expression of `AntiderivCheck` without the variable into a `CExpr` with
the same value (`CExpr.val_ofExpr`), so `CExpr.isZero` decides whether it is `0`
(`CExpr.isZero_ofExpr`).
-/

namespace VerifiedRisch

namespace CExpr

open AntiderivCheck in
/-- A constant expression of the checker as a `CExpr`; nothing if the variable occurs. `log a` is
`log (a²) / 2`, since `Real.log a = log |a|`; `root a q` is `exp (log a / q)`. -/
def ofExpr : Expr → Option CExpr
  | .const c => some (ofRat c)
  | .var => none
  | .add a b => do return (← ofExpr a).add (← ofExpr b)
  | .mul a b => do return (← ofExpr a).mul (← ofExpr b)
  | .neg a => do return (← ofExpr a).neg
  | .div a b => do return (← ofExpr a).div (← ofExpr b)
  | .pow a n => do return (← ofExpr a).npow n
  | .exp a => do return (← ofExpr a).exp
  | .log a => do return ((← ofExpr a).npow 2).log.mul (ofRat (1 / 2))
  | .root a q => do return (← ofExpr a).nthRoot q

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
    simp only [val, val_npow, val_ofRat, AntiderivCheck.Expr.eval, ih ha hg.1]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_log (sq_nonneg _), Real.log_pow]
    push_cast; ring
  | root a q ih =>
    simp only [ofExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, h⟩ := h
    cases h
    have hv := ih ha hg.1
    rw [val_nthRoot _ (by rw [hv]; exact_mod_cast hg.2.1.ne'), hv, AntiderivCheck.Expr.eval,
      Complex.ofReal_cpow hg.2.1.le]
    push_cast; rfl

/-- Everything without the variable is translated. -/
theorem ofExpr_isSome {e : AntiderivCheck.Expr} (h : AntiderivCheck.Expr.var ∉ e.atoms) :
    (ofExpr e).isSome = true := by
  induction e with
  | const q => rfl
  | var => simp [AntiderivCheck.Expr.atoms] at h
  | add a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    simp only [AntiderivCheck.Expr.atoms, List.mem_append, not_or] at h
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (iha h.1)
    obtain ⟨b', hb⟩ := Option.isSome_iff_exists.1 (ihb h.2)
    simp [ofExpr, ha, hb]
  | neg a ih | pow a _ ih =>
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (ih h)
    simp [ofExpr, ha]
  | exp a ih | log a ih | root a _ ih =>
    simp only [AntiderivCheck.Expr.atoms, List.mem_cons, not_or] at h
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (ih h.2)
    simp [ofExpr, ha]

/-- The zero test for constant expressions of the checker. -/
theorem isZero_ofExpr (hS : RTB.Schanuel.Statement) (G : ExpLog.Guess) {e : AntiderivCheck.Expr}
    {c : CExpr} {x : ℝ} (h : ofExpr e = some c) (hg : e.Good x) :
    c.isZero hS G = true ↔ e.eval x = 0 := by
  rw [isZero_iff, val_ofExpr h hg, Complex.ofReal_eq_zero]

end CExpr

end VerifiedRisch
