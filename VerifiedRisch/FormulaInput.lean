import VerifiedRisch.ChangeSound
import AntiderivCheck.Principal

/-!
# What the complex formula says about the input

`IsGerm` and `NotElemAt` are about formulas with complex exponentials, logarithms and roots. The input is an `Expr`, and `complexify` writes its sines,
arctangents and so on with these. `IsGerm.input`: at a real point where the input has a value, the germ of its complex formula has that value, `Expr.evalC`,
with principal logarithms, roots and inverse functions.
-/

namespace VerifiedRisch.Formula

open AntiderivCheck Complex CTower RTB.Germ RTB.Germ.Mer

/-- The principal value of a formula at `z`. -/
noncomputable def value (z : ℂ) : Cx → ℂ
  | .const c => c
  | .I => I
  | .pi => Real.pi
  | .var => z
  | .add a b => value z a + value z b
  | .mul a b => value z a * value z b
  | .neg a => -value z a
  | .div a b => value z a / value z b
  | .pow a n => value z a ^ n
  | .root a n => value z a ^ ((n : ℂ)⁻¹)
  | .exp a => exp (value z a)
  | .log a => log (value z a)
  | .fn (.par i) _ => (parConst i).elim 0 CExpr.val
  | _ => 0

/-- No divisor is `0` at `z`, and there are no other functions. -/
def Reg (z : ℂ) : Cx → Prop
  | .const _ | .I | .pi | .var | .fn (.par _) _ => True
  | .add a b | .mul a b => Reg z a ∧ Reg z b
  | .neg a | .pow a _ | .root a _ | .exp a | .log a => Reg z a
  | .div a b => Reg z a ∧ Reg z b ∧ value z b ≠ 0
  | _ => False

/-- The germ of a formula has its principal value. -/
theorem IsGerm.at_value {z : ℂ} {f : Cx} {g : Mer z} (h : IsGerm z f g) : Reg z f → At g (value z f) := by
  induction h with
  | const c => exact fun _ ↦ .cst _
  | I => exact fun _ ↦ .cst _
  | pi => exact fun _ ↦ .cst _
  | var => exact fun _ ↦ germX_at
  | par a h => intro _; rw [value, h]; exact .cst _
  | add _ _ iha ihb => exact fun r ↦ (iha r.1).add (ihb r.2)
  | mul _ _ iha ihb => exact fun r ↦ (iha r.1).mul (ihb r.2)
  | neg _ ih => exact fun r ↦ (ih r).neg
  | div _ _ iha ihb => exact fun r ↦ (iha r.1).mul ((ihb r.2.1).inv r.2.2)
  | pow n _ ih => exact fun r ↦ (ih r).pow n
  | exp _ hz hg _ ih => intro r; rw [value, (ih r).unique hz]; exact hg
  | log _ hz _ hg _ ih => intro r; rw [value, (ih r).unique hz]; exact hg
  | root _ hz _ _ hg _ ih => intro r; rw [value, (ih r).unique hz]; exact hg

variable [ParVal]

/-- At the real point `x` the input has a value: no divisor is `0`, arctangents have real arguments, and the functions are elementary. -/
def Input (x : ℝ) : Expr → Prop
  | .const _ | .pi | .var => True
  | .add a b | .mul a b => Input x a ∧ Input x b
  | .neg a | .pow a _ | .root a _ | .exp a | .log a => Input x a
  | .div a b => Input x a ∧ Input x b ∧ b.evalC x ≠ 0
  | .fn f a => Input x a ∧ match f with
    | .sin | .cos | .sinh | .cosh | .arcsin | .arsinh | .artanh => True
    | .arctan => (a.evalC x).im = 0
    | .par i => ∃ c, parConst i = some c ∧ (ParVal.val i : ℂ) = c.val

omit [ParVal] in
lemma log_sub_log (u : ℝ) : log (1 + I * u) - log (1 - I * u) = 2 * I * arctan u := by
  have h (v : ℝ) : 0 < (1 + I * v).re := by simp
  have ha (v : ℝ) := abs_arg_lt_pi_div_two_iff.2 (.inl (h v))
  have h0 (v : ℝ) : (1 + I * v : ℂ) ≠ 0 := fun e ↦ by have := h v; rw [e] at this; simp at this
  have e : (1 - I * u : ℂ) = 1 + I * ((-u : ℝ) : ℂ) := by push_cast; ring
  have h1 := abs_lt.1 (ha u)
  have h2 := abs_lt.1 (ha (-u))
  rw [arctan, e, mul_comm (u : ℂ) I]
  have h3 : (1 - I * u : ℂ) ≠ 0 := e ▸ h0 (-u)
  have h4 : log ((1 + I * u) / (1 - I * u)) = log (1 + I * u) - log (1 + I * ((-u : ℝ) : ℂ)) := by
    rw [div_eq_mul_inv, e, log_mul (h0 u) (inv_ne_zero (h0 _)), log_inv _ (by have := h2.2; intro h; rw [h] at this; linarith [Real.pi_pos]), sub_eq_add_neg]
    rw [arg_inv, ite_eq_right (by have := h2.2; intro h; rw [h] at this; linarith [Real.pi_pos])]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [h4]
  linear_combination (log (1 + I * u) - log (1 + I * ((-u : ℝ) : ℂ))) * I_mul_I

/-- **`complexify` keeps the value.** -/
theorem complexify_value {x : ℝ} : ∀ {f : Expr}, Input x f → Reg x (RealForm.CExpr.complexify f) ∧ value x (RealForm.CExpr.complexify f) = f.evalC x := by
  intro f
  induction f with
  | const | pi | var => exact fun _ ↦ ⟨trivial, rfl⟩
  | add a b iha ihb | mul a b iha ihb =>
    intro h
    exact ⟨⟨(iha h.1).1, (ihb h.2).1⟩, by simp only [RealForm.CExpr.complexify, value, Expr.evalC, (iha h.1).2, (ihb h.2).2]⟩
  | neg a ih | pow a n ih | root a n ih | exp a ih | log a ih =>
    intro h; exact ⟨(ih h).1, by simp only [RealForm.CExpr.complexify, value, Expr.evalC, (ih h).2]⟩
  | div a b iha ihb =>
    intro h
    exact ⟨⟨(iha h.1).1, (ihb h.2.1).1, by rw [(ihb h.2.1).2]; exact h.2.2⟩,
      by simp only [RealForm.CExpr.complexify, value, Expr.evalC, (iha h.1).2, (ihb h.2.1).2]⟩
  | fn f a ih =>
    intro h
    obtain ⟨r, e⟩ := ih h.1
    have h2 := h.2
    cases f <;> simp only at h2 <;> simp only [RealForm.CExpr.complexify, RealForm.CExpr.ofFn, RealForm.CExpr.sub, Reg, value,
      Expr.evalC, Fn.valC, e, r, and_true, true_and]
    case sin => exact ⟨by simp, by rw [sin]; push_cast; field_simp; ring_nf; simp; ring⟩
    case cos => rw [cos]; push_cast; ring_nf
    case sinh => rw [sinh]; push_cast; ring_nf
    case cosh => rw [cosh]; push_cast; ring_nf
    case arctan =>
      obtain ⟨u, hu⟩ : ∃ u : ℝ, a.evalC x = u := ⟨_, (Complex.ext rfl (by simpa using h2) : a.evalC x = ((a.evalC x).re : ℂ))⟩
      refine ⟨by simp, ?_⟩
      rw [hu]
      have := log_sub_log u
      push_cast
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, this]
      field_simp
    case arcsin => push_cast; ring_nf
    case arsinh => push_cast; ring_nf
    case artanh => push_cast; ring_nf
    case par i =>
      obtain ⟨c, hc, h2⟩ := h2
      rw [hc]; exact h2.symm

/-- **The germ of the input**: at a real point where the input has a value, the germ of its complex formula has that value. -/
theorem IsGerm.input {x : ℝ} {f : Expr} {g : Mer (x : ℂ)} (h : IsGerm x (RealForm.CExpr.complexify f) g) (hf : Input x f) : At g (f.evalC x) :=
  (complexify_value hf).2 ▸ h.at_value (complexify_value hf).1

end VerifiedRisch.Formula
