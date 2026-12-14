import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Expressions in one real variable, and their symbolic derivative

`Expr` is the syntax that antiderivatives from other tools are translated into: rational
constants, the variable `x`, field operations, natural powers, `exp`, `log` and positive roots
`u ^ (1 / q)`.

* `Expr.eval e x` is the real value of `e` at `x`.
* `Expr.Good e x` collects the conditions under which `e` is differentiable at `x` by the usual
  rules: every divisor and every `log` argument is nonzero, every root argument is positive.
* `Expr.D e` is the symbolic derivative.

The main result, `Expr.hasDerivAt_D`, says that `D e` is the derivative of `e` at every point
where `Good e` holds.
-/

namespace VerifiedRisch.Check

/-- Real expressions in one variable `x`. `root a q` is `a ^ (1 / q)`. -/
inductive Expr where
  | const (c : ℚ)
  | var
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | div (a b : Expr)
  | pow (a : Expr) (n : ℕ)
  | exp (a : Expr)
  | log (a : Expr)
  | root (a : Expr) (q : ℕ)
  deriving DecidableEq, Repr

namespace Expr

/-- The value of an expression at a real point. `Real.log` is `log |·|`, so `log` needs only a
nonzero argument. -/
noncomputable def eval : Expr → ℝ → ℝ
  | const c, _ => c
  | var, x => x
  | add a b, x => eval a x + eval b x
  | mul a b, x => eval a x * eval b x
  | neg a, x => -eval a x
  | div a b, x => eval a x / eval b x
  | pow a n, x => eval a x ^ n
  | exp a, x => Real.exp (eval a x)
  | log a, x => Real.log (eval a x)
  | root a q, x => eval a x ^ ((q : ℝ)⁻¹)

/-- Where the differentiation rules apply: divisors and `log` arguments are nonzero, root
arguments are positive, and root indices are positive. -/
def Good : Expr → ℝ → Prop
  | const _, _ => True
  | var, _ => True
  | add a b, x => Good a x ∧ Good b x
  | mul a b, x => Good a x ∧ Good b x
  | neg a, x => Good a x
  | div a b, x => Good a x ∧ Good b x ∧ eval b x ≠ 0
  | pow a _, x => Good a x
  | exp a, x => Good a x
  | log a, x => Good a x ∧ eval a x ≠ 0
  | root a q, x => Good a x ∧ 0 < eval a x ∧ 0 < q

/-- The symbolic derivative with respect to `x`. -/
def D : Expr → Expr
  | const _ => const 0
  | var => const 1
  | add a b => add (D a) (D b)
  | mul a b => add (mul (D a) b) (mul a (D b))
  | neg a => neg (D a)
  | div a b => div (add (mul (D a) b) (neg (mul a (D b)))) (pow b 2)
  | pow _ 0 => const 0
  | pow a (n + 1) => mul (mul (const (n + 1)) (pow a n)) (D a)
  | exp a => mul (exp a) (D a)
  | log a => div (D a) a
  | root a q => div (mul (root a q) (D a)) (mul (const q) a)

/-- `D e` is the derivative of `e` wherever `Good e` holds. -/
theorem hasDerivAt_D (e : Expr) (x : ℝ) (h : Good e x) :
    HasDerivAt (fun y => eval e y) (eval (D e) x) x := by
  induction e with
  | const c => simpa [eval, D] using hasDerivAt_const x (c : ℝ)
  | var =>
    simp only [eval, D, Rat.cast_one]
    exact hasDerivAt_id' x
  | add a b iha ihb => exact (iha h.1).add (ihb h.2)
  | mul a b iha ihb => exact (iha h.1).mul (ihb h.2)
  | neg a iha => exact (iha h).neg
  | div a b iha ihb =>
    have := (iha h.1).div (ihb h.2.1) h.2.2
    simp only [eval, D]
    convert this using 1
  | pow a n iha =>
    have := (iha h).pow n
    cases n with
    | zero => simpa [eval, D] using hasDerivAt_const x (1 : ℝ)
    | succ m =>
      simp only [eval, D]
      convert this using 1
      push_cast
      simp
  | exp a iha => simpa [eval, D, mul_comm] using (iha h).exp
  | log a iha => exact (iha h.1).log h.2
  | root a q iha =>
    obtain ⟨ha, hpos, hq⟩ := h
    have hne : eval a x ≠ 0 := hpos.ne'
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have := (iha ha).rpow_const (p := (q : ℝ)⁻¹) (Or.inl hne)
    simp only [eval, D]
    convert this using 1
    rw [Real.rpow_sub_one hne]
    push_cast
    field_simp

/-- The derivative of a good expression is good. -/
theorem good_D (e : Expr) (x : ℝ) (h : Good e x) : Good (D e) x := by
  induction e with
  | const c => trivial
  | var => trivial
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb => exact ⟨⟨iha h.1, h.2⟩, ⟨h.1, ihb h.2⟩⟩
  | neg a iha => exact iha h
  | div a b iha ihb =>
    refine ⟨⟨⟨iha h.1, h.2.1⟩, ⟨h.1, ihb h.2.1⟩⟩, h.2.1, ?_⟩
    simpa [eval] using h.2.2
  | pow a n iha =>
    cases n with
    | zero => trivial
    | succ m => exact ⟨⟨trivial, h⟩, iha h⟩
  | exp a iha => exact ⟨h, iha h⟩
  | log a iha => exact ⟨iha h.1, h.1, h.2⟩
  | root a q iha =>
    obtain ⟨ha, hpos, hq⟩ := h
    refine ⟨⟨⟨ha, hpos, hq⟩, iha ha⟩, ⟨trivial, ha⟩, ?_⟩
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    simp [eval, hq', hpos.ne']

/-- The atoms of an expression: the variable and every `exp`, `log` and root subterm. -/
def atoms : Expr → List Expr
  | const _ => []
  | var => [var]
  | add a b => atoms a ++ atoms b
  | mul a b => atoms a ++ atoms b
  | neg a => atoms a
  | div a b => atoms a ++ atoms b
  | pow a _ => atoms a
  | exp a => exp a :: atoms a
  | log a => log a :: atoms a
  | root a q => root a q :: atoms a

/-- Every atom of a good expression is good. -/
theorem good_of_mem_atoms {e a : Expr} {x : ℝ} (h : Good e x) (ha : a ∈ atoms e) : Good a x := by
  induction e with
  | const c => simp [atoms] at ha
  | var => simp only [atoms, List.mem_singleton] at ha; subst ha; trivial
  | add b c ihb ihc | mul b c ihb ihc =>
    simp only [atoms, List.mem_append] at ha
    exact ha.elim (ihb h.1) (ihc h.2)
  | div b c ihb ihc =>
    simp only [atoms, List.mem_append] at ha
    exact ha.elim (ihb h.1) (ihc h.2.1)
  | neg b ih | pow b _ ih => exact ih h ha
  | exp b ih =>
    simp only [atoms, List.mem_cons] at ha
    exact ha.elim (fun e => e ▸ h) (ih h)
  | log b ih =>
    simp only [atoms, List.mem_cons] at ha
    exact ha.elim (fun e => e ▸ h) (ih h.1)
  | root b q ih =>
    simp only [atoms, List.mem_cons] at ha
    exact ha.elim (fun e => e ▸ h) (ih h.1)

end Expr

end VerifiedRisch.Check
