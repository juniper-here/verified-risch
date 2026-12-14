import VerifiedRisch.Check.Expr

/-!
# A value-preserving rewrite for `exp` and `log`

`Expr.rw` pushes `log` through products, quotients, powers, negation, roots and `exp`, and `exp`
through sums, negation and integer multiples, so that the zero test sees fewer, independent
atoms: `log (x ^ 2)` becomes `2 * log x`, `exp (2 * x + 1)` becomes `exp x ^ 2 * exp 1`.
`Expr.rw_sound`: wherever `e` is good, `rw e` is good and has the same value.
Each rule is an identity of `Real.log` (which is `log |·|`) or `Real.exp` on that domain.
-/

namespace VerifiedRisch.Check

namespace Expr

/-- `log a`, pushed into `a`. -/
def rlog : Expr → Expr
  | mul a b => add (rlog a) (rlog b)
  | div a b => add (rlog a) (neg (rlog b))
  | pow _ 0 => const 0
  | pow a (n + 1) => mul (const (n + 1)) (rlog a)
  | neg a => rlog a
  | exp a => a
  | root a q => mul (const (q : ℚ)⁻¹) (rlog a)
  | a => log a

/-- `exp a`, pushed into `a`. -/
def rexp : Expr → Expr
  | add a b => mul (rexp a) (rexp b)
  | neg a => div (const 1) (rexp a)
  | mul (const c) a =>
    if c.den = 1 then
      (if 0 ≤ c.num then pow (rexp a) c.num.toNat else div (const 1) (pow (rexp a) c.num.natAbs))
    else exp (mul (const c) a)
  | const c =>
    if c.den = 1 then
      (if 0 ≤ c.num then pow (exp (const 1)) c.num.toNat
        else div (const 1) (pow (exp (const 1)) c.num.natAbs))
    else exp (const c)
  | a => exp a

/-- Rewrite bottom-up. -/
def rw : Expr → Expr
  | const c => const c
  | var => var
  | add a b => add (rw a) (rw b)
  | mul a b => mul (rw a) (rw b)
  | neg a => neg (rw a)
  | div a b => div (rw a) (rw b)
  | pow a n => pow (rw a) n
  | exp a => rexp (rw a)
  | log a => rlog (rw a)
  | root a q => root (rw a) q

theorem rlog_sound (a : Expr) (x : ℝ) (ha : Good a x) (h0 : eval a x ≠ 0) :
    Good (rlog a) x ∧ eval (rlog a) x = Real.log (eval a x) := by
  induction a with
  | mul a b iha ihb =>
    simp only [eval, ne_eq, mul_eq_zero, not_or] at h0
    obtain ⟨g1, e1⟩ := iha ha.1 h0.1
    obtain ⟨g2, e2⟩ := ihb ha.2 h0.2
    exact ⟨⟨g1, g2⟩, by simp [rlog, eval, e1, e2, Real.log_mul h0.1 h0.2]⟩
  | div a b iha ihb =>
    have hb := ha.2.2
    have ha0 : eval a x ≠ 0 := by
      intro h; apply h0; simp [eval, h]
    obtain ⟨g1, e1⟩ := iha ha.1 ha0
    obtain ⟨g2, e2⟩ := ihb ha.2.1 hb
    refine ⟨⟨g1, g2⟩, ?_⟩
    simp only [rlog, eval, e1, e2, Real.log_div ha0 hb]; ring
  | pow a n iha =>
    cases n with
    | zero => exact ⟨trivial, by simp [rlog, eval]⟩
    | succ m =>
      have ha0 : eval a x ≠ 0 := fun h => h0 (by simp [eval, h])
      obtain ⟨g1, e1⟩ := iha ha ha0
      exact ⟨⟨trivial, g1⟩, by simp [rlog, eval, e1, Real.log_pow]⟩
  | neg a iha =>
    have ha0 : eval a x ≠ 0 := fun h => h0 (by simp [eval, h])
    obtain ⟨g1, e1⟩ := iha ha ha0
    exact ⟨g1, by simp [rlog, eval, e1, Real.log_neg_eq_log]⟩
  | exp a _ => exact ⟨ha, by simp [rlog, eval]⟩
  | root a q iha =>
    obtain ⟨g, hpos, hq⟩ := ha
    obtain ⟨g1, e1⟩ := iha g hpos.ne'
    exact ⟨⟨trivial, g1⟩, by simp [rlog, eval, e1, Real.log_rpow hpos]⟩
  | const c => exact ⟨⟨trivial, h0⟩, rfl⟩
  | var => exact ⟨⟨trivial, h0⟩, rfl⟩
  | add a b _ _ => exact ⟨⟨ha, h0⟩, rfl⟩
  | log a _ => exact ⟨⟨ha, h0⟩, rfl⟩

theorem rexp_sound (a : Expr) (x : ℝ) (ha : Good a x) :
    Good (rexp a) x ∧ eval (rexp a) x = Real.exp (eval a x) := by
  induction a with
  | add a b iha ihb =>
    obtain ⟨g1, e1⟩ := iha ha.1
    obtain ⟨g2, e2⟩ := ihb ha.2
    exact ⟨⟨g1, g2⟩, by simp [rexp, eval, e1, e2, Real.exp_add]⟩
  | neg a iha =>
    obtain ⟨g1, e1⟩ := iha ha
    refine ⟨⟨trivial, g1, by simp [e1, Real.exp_ne_zero]⟩, ?_⟩
    simp [rexp, eval, e1, Real.exp_neg]
  | mul b a ihb iha =>
    cases b with
    | const c =>
      obtain ⟨g1, e1⟩ := iha ha.2
      have hc : c.den = 1 → (c : ℝ) = (c.num : ℝ) := fun h => by
        rw [← Rat.num_div_den c]; simp [h]
      simp only [rexp]
      split_ifs with h1 h2
      · refine ⟨g1, ?_⟩
        simp only [eval, e1, hc h1]
        rw [← Real.exp_nat_mul]; congr 1
        have h3 : ((c.num.toNat : ℤ) : ℝ) = (c.num : ℝ) := by rw [Int.toNat_of_nonneg h2]
        rw [← h3]; push_cast; ring
      · refine ⟨⟨trivial, g1, by simp [eval, e1, Real.exp_ne_zero]⟩, ?_⟩
        simp only [eval, e1, hc h1, Rat.cast_one]
        rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]; congr 1
        have : (c.num.natAbs : ℤ) = -c.num := by omega
        have h4 : ((c.num.natAbs : ℕ) : ℝ) = -(c.num : ℝ) := by
          rw [← Int.cast_natCast, this, Int.cast_neg]
        rw [h4]; ring
      · exact ⟨ha, rfl⟩
    | _ => exact ⟨ha, rfl⟩
  | const c =>
    have hc : c.den = 1 → (c : ℝ) = (c.num : ℝ) := fun h => by
      rw [← Rat.num_div_den c]; simp [h]
    simp only [rexp]
    split_ifs with h1 h2
    · refine ⟨trivial, ?_⟩
      simp only [eval, hc h1, Rat.cast_one]
      rw [← Real.exp_nat_mul, mul_one]; congr 1
      have h3 : ((c.num.toNat : ℤ) : ℝ) = (c.num : ℝ) := by rw [Int.toNat_of_nonneg h2]
      rw [← h3]; push_cast; ring
    · refine ⟨⟨trivial, trivial, by simp [eval, Real.exp_ne_zero]⟩, ?_⟩
      simp only [eval, hc h1, Rat.cast_one]
      rw [← Real.exp_nat_mul, mul_one, one_div, ← Real.exp_neg]; congr 1
      have : (c.num.natAbs : ℤ) = -c.num := by omega
      have h4 : ((c.num.natAbs : ℕ) : ℝ) = -(c.num : ℝ) := by
        rw [← Int.cast_natCast, this, Int.cast_neg]
      rw [h4]; ring
    · exact ⟨trivial, rfl⟩
  | var => exact ⟨trivial, rfl⟩
  | div a b _ _ => exact ⟨ha, rfl⟩
  | pow a n _ => exact ⟨ha, rfl⟩
  | exp a _ => exact ⟨ha, rfl⟩
  | log a _ => exact ⟨ha, rfl⟩
  | root a q _ => exact ⟨ha, rfl⟩

/-- **Soundness of the rewrite.** -/
theorem rw_sound (e : Expr) (x : ℝ) (h : Good e x) : Good (rw e) x ∧ eval (rw e) x = eval e x := by
  induction e with
  | const c => exact ⟨trivial, rfl⟩
  | var => exact ⟨trivial, rfl⟩
  | add a b iha ihb =>
    obtain ⟨g1, e1⟩ := iha h.1; obtain ⟨g2, e2⟩ := ihb h.2
    exact ⟨⟨g1, g2⟩, by simp [rw, eval, e1, e2]⟩
  | mul a b iha ihb =>
    obtain ⟨g1, e1⟩ := iha h.1; obtain ⟨g2, e2⟩ := ihb h.2
    exact ⟨⟨g1, g2⟩, by simp [rw, eval, e1, e2]⟩
  | neg a iha =>
    obtain ⟨g1, e1⟩ := iha h
    exact ⟨g1, by simp [rw, eval, e1]⟩
  | div a b iha ihb =>
    obtain ⟨g1, e1⟩ := iha h.1; obtain ⟨g2, e2⟩ := ihb h.2.1
    exact ⟨⟨g1, g2, by rw [e2]; exact h.2.2⟩, by simp [rw, eval, e1, e2]⟩
  | pow a n iha =>
    obtain ⟨g1, e1⟩ := iha h
    exact ⟨g1, by simp [rw, eval, e1]⟩
  | exp a iha =>
    obtain ⟨g1, e1⟩ := iha h
    obtain ⟨g2, e2⟩ := rexp_sound (rw a) x g1
    exact ⟨g2, by simp [rw, eval, e2, e1]⟩
  | log a iha =>
    obtain ⟨g1, e1⟩ := iha h.1
    obtain ⟨g2, e2⟩ := rlog_sound (rw a) x g1 (by rw [e1]; exact h.2)
    exact ⟨g2, by simp [rw, eval, e2, e1]⟩
  | root a q iha =>
    obtain ⟨g1, e1⟩ := iha h.1
    exact ⟨⟨g1, by rw [e1]; exact h.2.1, h.2.2⟩, by simp [rw, eval, e1]⟩

end Expr

end VerifiedRisch.Check
