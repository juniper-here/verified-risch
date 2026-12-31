import AntiderivCheck.Witness
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Principal complex values along the real line

In `eval`, `log` is `Real.log`, so `log (-x)` and `log x` have the same value. `evalC` uses the principal complex values instead: there
they differ by `iπ` at every real `x`. `reim` writes `evalC e` near a point as `u + i v` with two real expressions `u`, `v`, given the
signs of the arguments of logs and roots, so a statement about `evalC` becomes two real ones.
-/

namespace AntiderivCheck

open Complex (I)

set_option linter.unusedSectionVars false
variable [ParVal]

/-- The function with principal complex values; a parameter is real. -/
noncomputable def Fn.valC : Fn → ℂ → ℂ
  | sin => Complex.sin
  | cos => Complex.cos
  | sinh => Complex.sinh
  | cosh => Complex.cosh
  | arctan => Complex.arctan
  | arcsin => fun z => -I * Complex.log (I * z + (1 - z ^ 2) ^ (2⁻¹ : ℂ))
  | arsinh => fun z => Complex.log (z + (1 + z ^ 2) ^ (2⁻¹ : ℂ))
  | artanh => fun z => (Complex.log (1 + z) - Complex.log (1 - z)) / 2
  | f => fun z => f.val z.re

theorem log_ofReal (u : ℝ) : Complex.log u = Real.log u + (if u < 0 then Real.pi else 0 : ℝ) * I := by
  split_ifs with h1
  · rw [show (u : ℂ) = ((-u : ℝ) : ℂ) * (-1) by push_cast; ring, Complex.log_ofReal_mul (by linarith) (by norm_num),
      Complex.log_neg_one, Real.log_neg_eq_log]
  · rw [Complex.ofReal_log (not_lt.1 h1)]; simp

/-- The imaginary part at a real argument, a multiple of `π`: with `s₁`, `s₂` for `1 + u < 0`, `1 - u < 0`. -/
def Fn.turns (s₁ s₂ : Bool) : Fn → ℚ
  | artanh => (if s₁ then 1 / 2 else 0) - if s₂ then 1 / 2 else 0
  | _ => 0

theorem Fn.valC_ofReal (f : Fn) {u : ℝ} (h : f.Dom u) {s₁ s₂ : Bool} (h₁ : f = .artanh → (s₁ = true ↔ 1 + u < 0))
    (h₂ : f = .artanh → (s₂ = true ↔ 1 - u < 0)) :
    f.valC u = f.val u + (f.turns s₁ s₂ * Real.pi : ℝ) * I := by
  have sq {v : ℝ} (hv : 0 < v) : ((v : ℂ)) ^ (2⁻¹ : ℂ) = (√v : ℝ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hv.le]; norm_num
  cases f with
  | sin => simp [valC, val, turns]
  | cos => simp [valC, val, turns]
  | sinh => simp [valC, val, turns]
  | cosh => simp [valC, val, turns]
  | arctan => simp [valC, val, turns]
  | arcsin =>
    have h' : 0 < 1 - u ^ 2 := h
    have hu : |u| < 1 := (sq_lt_one_iff_abs_lt_one u).1 (by linarith)
    have hb := Real.neg_pi_div_two_le_arcsin u
    have hb' := Real.arcsin_le_pi_div_two u
    have hp := Real.pi_pos
    have h3 : I * u + (√(1 - u ^ 2) : ℝ) = Complex.exp (Real.arcsin u * I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arcsin,
        Real.sin_arcsin (abs_lt.1 hu).1.le (abs_lt.1 hu).2.le]; ring
    have h4 := sq h'
    push_cast at h4
    simp only [valC, val, turns, h4]
    rw [h3, Complex.log_exp (by simp; linarith) (by simp; linarith)]
    push_cast; linear_combination (-(Real.arcsin u : ℂ)) * Complex.I_mul_I
  | arsinh =>
    have h4 := sq (show (0 : ℝ) < 1 + u ^ 2 by positivity)
    push_cast at h4
    simp only [valC, val, turns, h4]
    rw [← Complex.ofReal_add, ← Real.exp_arsinh, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]; simp
  | artanh =>
    have e1 := log_ofReal (1 + u)
    have e2 := log_ofReal (1 - u)
    push_cast at e1 e2
    have h₁ := h₁ rfl
    have h₂ := h₂ rfl
    simp only [valC, val, turns, e1, e2, Real.log_div (one_add_ne h) (one_sub_ne h)]
    simp only [← h₁, ← h₂]
    cases s₁ <;> cases s₂ <;> simp <;> ring
  | par i => simp [valC, turns]

namespace Expr

/-- The value at a real point with principal complex values: `Complex.log`, principal roots, and `Fn.valC`. -/
noncomputable def evalC : Expr → ℝ → ℂ
  | const c, _ => c
  | var, x => x
  | pi, _ => Real.pi
  | add a b, x => evalC a x + evalC b x
  | mul a b, x => evalC a x * evalC b x
  | neg a, x => -evalC a x
  | div a b, x => evalC a x / evalC b x
  | pow a n, x => evalC a x ^ n
  | exp a, x => Complex.exp (evalC a x)
  | log a, x => Complex.log (evalC a x)
  | root a q, x => evalC a x ^ ((q : ℂ)⁻¹)
  | fn f a, x => f.valC (evalC a x)

/-! ## Pairs of real expressions as complex ones -/

/-- `u + i v` for the pair `(u, v)`. -/
noncomputable def cval (p : Expr × Expr) (x : ℝ) : ℂ := eval p.1 x + eval p.2 x * I

/-- Products, quotients and negatives without zeros. -/
def times (a b : Expr) : Expr := if a = const 0 ∨ b = const 0 then const 0 else mul a b
def over (a b : Expr) : Expr := if a = const 0 then const 0 else div a b
def minus (a : Expr) : Expr := if a = const 0 then const 0 else neg a

theorem eval_times (a b : Expr) (x : ℝ) : eval (times a b) x = eval a x * eval b x := by
  unfold times; split_ifs with h
  · rcases h with h | h <;> simp [eval, h]
  · rfl
theorem eval_over (a b : Expr) (x : ℝ) : eval (over a b) x = eval a x / eval b x := by
  unfold over; split_ifs with h <;> simp [eval, h]
theorem eval_minus (a : Expr) (x : ℝ) : eval (minus a) x = -eval a x := by
  unfold minus; split_ifs with h <;> simp [eval, h]

def mulP (a b : Expr × Expr) : Expr × Expr :=
  (plus (times a.1 b.1) (minus (times a.2 b.2)), plus (times a.1 b.2) (times a.2 b.1))

theorem cval_mulP (a b : Expr × Expr) (x : ℝ) : cval (mulP a b) x = cval a x * cval b x := by
  simp only [cval, mulP, eval_plus, eval_times, eval_minus]; push_cast
  linear_combination (-(eval a.2 x : ℂ) * eval b.2 x) * Complex.I_mul_I

def divP (a b : Expr × Expr) : Expr × Expr :=
  if b.2 = const 0 then (over a.1 b.1, over a.2 b.1) else if b.1 = const 0 then (over a.2 b.2, minus (over a.1 b.2)) else
    let n := mulP a (b.1, minus b.2)
    let d := add (pow b.1 2) (pow b.2 2)
    (over n.1 d, over n.2 d)

theorem cval_divP (a b : Expr × Expr) (x : ℝ) : cval (divP a b) x = cval a x / cval b x := by
  unfold divP
  split_ifs with h h'
  · simp only [cval, eval_over, h, eval]; push_cast; simp; ring
  · simp only [cval, eval_over, eval_minus, h', eval]; push_cast
    rcases eq_or_ne (eval b.2 x : ℂ) 0 with h0 | h0
    · simp [h0]
    · field_simp; linear_combination (-(eval a.1 x : ℂ) * eval b.2 x) * Complex.I_sq
  · have hn := cval_mulP a (b.1, minus b.2) x
    have hd : (eval b.1 x : ℂ) ^ 2 + (eval b.2 x : ℂ) ^ 2 = cval b x * cval (b.1, minus b.2) x := by
      simp only [cval, eval_minus]; push_cast; linear_combination (eval b.2 x : ℂ) ^ 2 * Complex.I_sq
    have e : cval (over (mulP a (b.1, minus b.2)).1 (add (pow b.1 2) (pow b.2 2)),
        over (mulP a (b.1, minus b.2)).2 (add (pow b.1 2) (pow b.2 2))) x =
        cval (mulP a (b.1, minus b.2)) x / ((eval b.1 x : ℂ) ^ 2 + (eval b.2 x : ℂ) ^ 2) := by
      simp only [cval, eval_over, eval]; push_cast; ring
    refine e.trans ?_
    rw [hn, hd]
    rcases eq_or_ne (cval (b.1, minus b.2) x) 0 with h0 | h0
    · have : cval b x = 0 := by
        have h1 := congrArg Complex.re h0
        have h2 := congrArg Complex.im h0
        simp [cval, eval_minus] at h1 h2
        simp [cval, h1, h2]
      simp [this]
    · exact mul_div_mul_right _ _ h0

def powP (a : Expr × Expr) (n : ℕ) : Expr × Expr :=
  if a.2 = const 0 then (pow a.1 n, const 0) else if a.1 = const 0 then
    let e := if 2 ≤ n % 4 then neg (pow a.2 n) else pow a.2 n
    if n % 2 = 1 then (const 0, e) else (e, const 0)
  else n.rec (const 1, const 0) fun _ p => mulP p a

theorem cval_powP (a : Expr × Expr) (n : ℕ) (x : ℝ) : cval (powP a n) x = cval a x ^ n := by
  unfold powP
  by_cases h : a.2 = const 0
  · rw [ite_eq_left h]; simp [cval, h, eval]
  rw [ite_eq_right h]
  by_cases h' : a.1 = const 0
  · rw [ite_eq_left h']
    have hI : I ^ n = I ^ (n % 4) := by
      conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    have h2 : n % 2 = n % 4 % 2 := by omega
    have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    simp only [h2]
    rw [show cval a x ^ n = (eval a.2 x : ℂ) ^ n * I ^ (n % 4) by simp only [cval, h', eval]; rw [← hI, ← mul_pow]; simp]
    generalize n % 4 = r at h4 ⊢
    interval_cases r <;> simp [cval, eval, pow_succ]
  · rw [ite_eq_right h']
    induction n with
    | zero => simp [cval, eval]
    | succ n ih => rw [pow_succ, ← ih]; exact cval_mulP _ _ x

/-! ## Real and imaginary part -/

/-- `e = u + i v`, where the expressions `pos` are positive and those in `dom` are good. -/
structure ReIm where
  u : Expr
  v : Expr
  pos : List Expr
  dom : List Expr

/-- `a` or `-a`, the positive one if `s` holds for negative ones. -/
def signed (s : Expr → Bool) (a : Expr) : Expr := if s a then neg a else a

/-- The imaginary part of `log a`. -/
def logTurn (s : Expr → Bool) (a : Expr) : Expr := if s a then pi else const 0

/-- The positive expressions that fix the logs in `Fn.valC` at `a`. -/
def fnPos (s : Expr → Bool) (f : Fn) (a : Expr) : List Expr :=
  if f = .artanh then [signed s (add (const 1) a), signed s (add (const 1) (neg a))] else []

/-- `r` is `z` at `x`, where its conditions hold. -/
def ReIm.Rep (r : ReIm) (z : ℂ) (x : ℝ) : Prop := (∀ p ∈ r.pos, 0 < eval p x) → (∀ d ∈ r.dom, Good d x) → z = cval (r.u, r.v) x

namespace ReIm

def ofE (e : Expr) : ReIm := ⟨e, const 0, [], []⟩
def plus (a b : ReIm) : ReIm := ⟨Expr.plus a.u b.u, Expr.plus a.v b.v, a.pos ++ b.pos, a.dom ++ b.dom⟩
def minus (a : ReIm) : ReIm := ⟨Expr.minus a.u, Expr.minus a.v, a.pos, a.dom⟩
def pow (a : ReIm) (n : ℕ) : ReIm := let p := powP (a.u, a.v) n; ⟨p.1, p.2, a.pos, a.dom⟩
def over (a b : ReIm) : ReIm := let p := divP (a.u, a.v) (b.u, b.v); ⟨p.1, p.2, a.pos ++ b.pos, a.dom ++ b.dom⟩
/-- Times `i`. -/
def turn (a : ReIm) : ReIm := ⟨Expr.minus a.v, a.u, a.pos, a.dom⟩
def half (a : ReIm) : ReIm := ⟨times (const (1 / 2)) a.u, times (const (1 / 2)) a.v, a.pos, a.dom⟩

variable {x : ℝ} {a b : ReIm} {z w : ℂ}

theorem Rep.ofE (e : Expr) : (ofE e).Rep (eval e x) x := fun _ _ => by simp [ReIm.ofE, cval, eval]
theorem Rep.plus (ha : a.Rep z x) (hb : b.Rep w x) : (a.plus b).Rep (z + w) x := fun hp hd => by
  simp only [ReIm.plus, List.mem_append] at hp hd
  rw [ha (fun e he => hp e (.inl he)) (fun e he => hd e (.inl he)), hb (fun e he => hp e (.inr he)) (fun e he => hd e (.inr he))]
  simp only [cval, ReIm.plus, eval_plus]; push_cast; ring
theorem Rep.minus (ha : a.Rep z x) : a.minus.Rep (-z) x := fun hp hd => by
  rw [ha hp hd]; simp only [cval, ReIm.minus, eval_minus]; push_cast; ring
theorem Rep.pow (ha : a.Rep z x) (n : ℕ) : (a.pow n).Rep (z ^ n) x := fun hp hd => by rw [ha hp hd, ← cval_powP]; rfl
theorem Rep.over (ha : a.Rep z x) (hb : b.Rep w x) : (a.over b).Rep (z / w) x := fun hp hd => by
  simp only [ReIm.over, List.mem_append] at hp hd
  rw [ha (fun e he => hp e (.inl he)) (fun e he => hd e (.inl he)), hb (fun e he => hp e (.inr he)) (fun e he => hd e (.inr he)),
    ← cval_divP]
  rfl
theorem Rep.turn (ha : a.Rep z x) : a.turn.Rep (I * z) x := fun hp hd => by
  rw [ha hp hd]; simp only [cval, ReIm.turn, eval_minus]; push_cast; linear_combination (eval a.v x : ℂ) * Complex.I_mul_I
theorem Rep.half (ha : a.Rep z x) : a.half.Rep (z / 2) x := fun hp hd => by
  rw [ha hp hd]; simp only [cval, ReIm.half, eval_times, eval]; push_cast; ring

/-- The principal log. -/
def log (s : Expr → Bool) (a : ReIm) : ReIm :=
  if a.v = const 0 then ⟨Expr.log a.u, logTurn s a.u, signed s a.u :: a.pos, a.dom⟩ else
    let c := mul (const (if s a.v then -1 / 2 else 1 / 2)) pi
    if a.u = const 0 then ⟨Expr.log a.v, c, signed s a.v :: a.pos, a.dom⟩ else
      ⟨mul (const (1 / 2)) (Expr.log (add (Expr.pow a.u 2) (Expr.pow a.v 2))), add c (neg (fn .arctan (div a.u a.v))), signed s a.v :: a.pos, a.dom⟩

/-- The principal root of a real value. -/
def root (s : Expr → Bool) (q : ℕ) (a : ReIm) : Option ReIm :=
  if a.v ≠ const 0 then none else
    if !s a.u then some ⟨Expr.root a.u q, const 0, a.pos, Expr.root a.u q :: a.dom⟩ else
    if q = 2 then some ⟨const 0, Expr.root (neg a.u) 2, a.pos, Expr.root (neg a.u) 2 :: a.dom⟩ else none

/-- The elementary functions of a value that need not be real. -/
def func (s : Expr → Bool) (a : ReIm) : Fn → Option ReIm
  | .artanh => some (((ofE (const 1)).plus a |>.log s).plus (((ofE (const 1)).plus a.minus |>.log s).minus)).half
  | .arctan => some (((ofE (const 1)).plus a.turn).over ((ofE (const 1)).plus a.turn.minus) |>.log s).turn.minus.half
  | .arsinh => do some ((a.plus (← ((ofE (const 1)).plus (a.pow 2)).root s 2)).log s)
  | .arcsin => do some ((a.turn.plus (← ((ofE (const 1)).plus (a.pow 2).minus).root s 2)).log s).turn.minus
  | .sin => some ⟨times (fn .sin a.u) (fn .cosh a.v), times (fn .cos a.u) (fn .sinh a.v), a.pos, a.dom⟩
  | .cos => some ⟨times (fn .cos a.u) (fn .cosh a.v), Expr.minus (times (fn .sin a.u) (fn .sinh a.v)), a.pos, a.dom⟩
  | .sinh => some ⟨times (fn .sinh a.u) (fn .cos a.v), times (fn .cosh a.u) (fn .sin a.v), a.pos, a.dom⟩
  | .cosh => some ⟨times (fn .cosh a.u) (fn .cos a.v), times (fn .sinh a.u) (fn .sin a.v), a.pos, a.dom⟩
  | _ => none

end ReIm

/-- Real and imaginary part of `evalC e`, if the arguments of roots are real; `s u`: is `u` negative? -/
def reim (s : Expr → Bool) : Expr → Option ReIm
  | const c => some ⟨const c, const 0, [], []⟩
  | var => some ⟨var, const 0, [], []⟩
  | pi => some ⟨pi, const 0, [], []⟩
  | add a b => do let a ← reim s a; let b ← reim s b; some ⟨plus a.u b.u, plus a.v b.v, a.pos ++ b.pos, a.dom ++ b.dom⟩
  | neg a => do let a ← reim s a; some ⟨minus a.u, minus a.v, a.pos, a.dom⟩
  | mul a b => do let a ← reim s a; let b ← reim s b; let p := mulP (a.u, a.v) (b.u, b.v); some ⟨p.1, p.2, a.pos ++ b.pos, a.dom ++ b.dom⟩
  | div a b => do let a ← reim s a; let b ← reim s b; let p := divP (a.u, a.v) (b.u, b.v); some ⟨p.1, p.2, a.pos ++ b.pos, a.dom ++ b.dom⟩
  | pow a n => do let a ← reim s a; let p := powP (a.u, a.v) n; some ⟨p.1, p.2, a.pos, a.dom⟩
  | exp a => do
    let a ← reim s a
    some (if a.v = const 0 then ⟨exp a.u, const 0, a.pos, a.dom⟩ else
      ⟨mul (exp a.u) (fn .cos a.v), mul (exp a.u) (fn .sin a.v), a.pos, a.dom⟩)
  | log a => do let a ← reim s a; some (a.log s)
  | root a q => do let a ← reim s a; a.root s q
  | fn f a => do
    let a ← reim s a
    if a.v ≠ const 0 ∨ f = .arcsin ∧ s (add (const 1) (neg (pow a.u 2))) then a.func s f else
      some ⟨fn f a.u, times (const (f.turns (s (add (const 1) a.u)) (s (add (const 1) (neg a.u))))) pi, fnPos s f a.u ++ a.pos,
        fn f a.u :: a.dom⟩

theorem neg_iff_of_signed {s : Expr → Bool} {a : Expr} {x : ℝ} (h : 0 < eval (signed s a) x) : s a = true ↔ eval a x < 0 := by
  unfold signed at h
  split_ifs at h with h1
  · simp only [eval] at h; simp only [h1, true_iff]; linarith
  · simp only [h1, Bool.false_eq_true, false_iff, not_lt]; exact h.le

theorem log_exp_ofReal {a b : ℝ} (h1 : -Real.pi < b) (h2 : b ≤ Real.pi) : Complex.log (Complex.exp (a + b * I)) = a + b * I :=
  Complex.log_exp (by simpa using h1) (by simpa using h2)

/-- The log of a value that is not real. -/
theorem log_of_im_ne {u v : ℝ} (hv : v ≠ 0) : Complex.log (u + v * I) =
    (Real.log (u ^ 2 + v ^ 2) / 2 : ℝ) + ((if v < 0 then -(Real.pi / 2) else Real.pi / 2) - Real.arctan (u / v) : ℝ) * I := by
  have key : ∀ {u v : ℝ}, 0 < v →
      Complex.log (u + v * I) = (Real.log (u ^ 2 + v ^ 2) / 2 : ℝ) + (Real.pi / 2 - Real.arctan (u / v) : ℝ) * I := by
    intro u v hv
    have hr : 0 < u ^ 2 + v ^ 2 := by positivity
    have h1 := Real.neg_pi_div_two_lt_arctan (u / v)
    have h2 := Real.arctan_lt_pi_div_two (u / v)
    have hs : √(1 + (u / v) ^ 2) = √(u ^ 2 + v ^ 2) / v := by
      rw [show 1 + (u / v) ^ 2 = (u ^ 2 + v ^ 2) / v ^ 2 by field_simp; ring, Real.sqrt_div hr.le, Real.sqrt_sq hv.le]
    have hq := Real.sqrt_pos.2 hr
    have e : (u + v * I : ℂ) = Complex.exp ((Real.log (u ^ 2 + v ^ 2) / 2 : ℝ) + (Real.pi / 2 - Real.arctan (u / v) : ℝ) * I) := by
      rw [Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Real.log_sqrt hr.le, Real.exp_log hq, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan, hs]
      have e1 : √(u ^ 2 + v ^ 2) * (u / v / (√(u ^ 2 + v ^ 2) / v)) = u := by field_simp
      have e2 : √(u ^ 2 + v ^ 2) * (1 / (√(u ^ 2 + v ^ 2) / v)) = v := by field_simp
      rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, e1, e2]
    rw [e, log_exp_ofReal] <;> linarith
  split_ifs with h
  · have h2 : (u + v * I : ℂ) = (starRingEnd ℂ) (u + ((-v : ℝ) : ℂ) * I) := by apply Complex.ext <;> simp
    rw [h2, Complex.log_conj, key (by linarith : 0 < -v), div_neg, Real.arctan_neg, neg_sq]
    · generalize Real.log (u ^ 2 + v ^ 2) / 2 = p
      rw [show Real.pi / 2 - -Real.arctan (u / v) = -(-(Real.pi / 2) - Real.arctan (u / v)) by ring]
      generalize -(Real.pi / 2) - Real.arctan (u / v) = q
      apply Complex.ext <;> simp
    · intro h3
      have := (Complex.arg_eq_pi_iff.1 h3).2
      simp at this; exact hv this
  · exact key (lt_of_le_of_ne (not_lt.1 h) hv.symm)

namespace ReIm

variable {x : ℝ} {a : ReIm} {z : ℂ} {s : Expr → Bool}

theorem Rep.log (ha : a.Rep z x) : (a.log s).Rep (Complex.log z) x := by
  unfold ReIm.log
  by_cases h0 : a.v = const 0
  · rw [ite_eq_left h0]
    intro hp hd
    simp only [List.mem_cons, forall_eq_or_imp] at hp
    have hs := neg_iff_of_signed hp.1
    rw [ha hp.2 hd]
    simp only [cval, h0, eval]
    push_cast
    rw [zero_mul, add_zero, log_ofReal]
    simp only [← hs, logTurn]
    split_ifs <;> simp [eval]
  rw [ite_eq_right h0]
  have hc : eval (mul (const (if s a.v then -1 / 2 else 1 / 2)) pi) x = if s a.v then -(Real.pi / 2) else Real.pi / 2 := by
    split_ifs <;> simp only [eval] <;> push_cast <;> ring
  generalize mul (const (if s a.v then -1 / 2 else 1 / 2)) pi = c at hc
  have key : 0 < eval (signed s a.v) x → (∀ p ∈ a.pos, 0 < eval p x) → (∀ d ∈ a.dom, Good d x) → Complex.log z =
      (Real.log (eval a.u x ^ 2 + eval a.v x ^ 2) / 2 : ℝ) + (eval c x - Real.arctan (eval a.u x / eval a.v x) : ℝ) * I := by
    intro h1 hp hd
    have hv : eval a.v x ≠ 0 := by
      intro h; unfold signed at h1
      split_ifs at h1 <;> simp [eval, h] at h1
    rw [ha hp hd, show cval (a.u, a.v) x = eval a.u x + eval a.v x * I from rfl, log_of_im_ne hv, hc]
    simp only [← neg_iff_of_signed h1]
  dsimp only
  by_cases h1 : a.u = const 0
  · rw [ite_eq_left h1]
    intro hp hd
    simp only [List.mem_cons, forall_eq_or_imp] at hp
    rw [key hp.1 hp.2 hd, h1]
    simp [cval, eval, Real.log_pow]
  · rw [ite_eq_right h1]
    intro hp hd
    simp only [List.mem_cons, forall_eq_or_imp] at hp
    rw [key hp.1 hp.2 hd]
    simp only [cval, eval, Fn.val]
    push_cast; ring

theorem Rep.root (ha : a.Rep z x) {q : ℕ} {r : ReIm} (h : a.root s q = some r) : r.Rep (z ^ ((q : ℂ)⁻¹)) x := by
  intro hp hd
  unfold ReIm.root at h
  split_ifs at h with h0 h2 h3
  all_goals
    cases h
    simp only [List.mem_cons, forall_eq_or_imp] at hd
    simp only [ne_eq, not_not] at h0
    rw [ha hp hd.2]
    simp only [cval, h0, eval]
    push_cast
    rw [zero_mul, add_zero]
  · rw [Complex.ofReal_cpow hd.1.2.1.le]; push_cast; simp
  · have hpos : 0 < -eval a.u x := hd.1.2.1
    subst h3
    have hexp : Complex.exp (Real.pi * I * ((2 : ℕ) : ℂ)⁻¹) = I := by
      rw [show (Real.pi : ℂ) * I * ((2 : ℕ) : ℂ)⁻¹ = Real.pi / 2 * I by push_cast; ring, Complex.exp_mul_I]
      simp
    rw [Complex.ofReal_cpow_of_nonpos (by linarith), hexp, ← Complex.ofReal_neg, Complex.ofReal_cpow hpos.le]
    push_cast; ring

theorem Rep.func (ha : a.Rep z x) {f : Fn} {r : ReIm} (h : a.func s f = some r) : r.Rep (f.valC z) x := by
  have one : (ReIm.ofE (const 1)).Rep 1 x := by simpa [eval] using Rep.ofE (x := x) (const 1)
  cases f
  case artanh => cases h; simpa [Fn.valC, sub_eq_add_neg] using ((one.plus ha).log.plus (one.plus ha.minus).log.minus).half
  case arctan =>
    cases h
    have := ((one.plus ha.turn).over (one.plus ha.turn.minus)).log (s := s) |>.turn.minus.half
    convert this using 1
    simp only [Fn.valC, Complex.arctan, sub_eq_add_neg, mul_comm z]; ring
  case arsinh =>
    obtain ⟨r, h1, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    simpa [Fn.valC] using (ha.plus ((one.plus (ha.pow 2)).root h1)).log
  case arcsin =>
    obtain ⟨r, h1, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have := (ha.turn.plus ((one.plus (ha.pow 2).minus).root h1)).log (s := s) |>.turn.minus
    simpa [Fn.valC, sub_eq_add_neg] using this
  case sin | cos | sinh | cosh =>
    cases h
    intro hp hd
    rw [ha hp hd]
    simp only [cval, Fn.valC, Complex.sin_add_mul_I, Complex.cos_add_mul_I, Complex.sinh_add, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, eval_times, eval_minus,
      eval, Fn.val]
    push_cast; ring
  all_goals cases h

end ReIm

theorem reim_sound (s : Expr → Bool) (x : ℝ) : ∀ (e : Expr) {r : ReIm}, reim s e = some r → (∀ p ∈ r.pos, 0 < eval p x) →
    (∀ d ∈ r.dom, Good d x) → evalC e x = cval (r.u, r.v) x
  | const c, r, h, _, _ => by cases h; simp [evalC, cval, eval]
  | var, r, h, _, _ => by cases h; simp [evalC, cval, eval]
  | pi, r, h, _, _ => by cases h; simp [evalC, cval, eval]
  | add a b, r, h, hp, hd => by
    simp only [reim, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, h⟩ := h
    cases h
    simp only [List.mem_append] at hp hd
    rw [evalC, reim_sound s x a h1 (fun e he => hp e (.inl he)) (fun e he => hd e (.inl he)),
      reim_sound s x b h2 (fun e he => hp e (.inr he)) (fun e he => hd e (.inr he))]
    simp only [cval, eval_plus]; push_cast; ring
  | neg a, r, h, hp, hd => by
    simp only [reim, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, h⟩ := h
    cases h
    rw [evalC, reim_sound s x a h1 hp hd]
    simp only [cval, eval_minus]; push_cast; ring
  | mul a b, r, h, hp, hd => by
    simp only [reim, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, h⟩ := h
    cases h
    simp only [List.mem_append] at hp hd
    rw [evalC, reim_sound s x a h1 (fun e he => hp e (.inl he)) (fun e he => hd e (.inl he)),
      reim_sound s x b h2 (fun e he => hp e (.inr he)) (fun e he => hd e (.inr he)), ← cval_mulP]
  | div a b, r, h, hp, hd => by
    simp only [reim, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, h⟩ := h
    cases h
    simp only [List.mem_append] at hp hd
    rw [evalC, reim_sound s x a h1 (fun e he => hp e (.inl he)) (fun e he => hd e (.inl he)),
      reim_sound s x b h2 (fun e he => hp e (.inr he)) (fun e he => hd e (.inr he)), ← cval_divP]
  | pow a n, r, h, hp, hd => by
    simp only [reim, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, h⟩ := h
    cases h
    rw [evalC, reim_sound s x a h1 hp hd, ← cval_powP]
  | exp a, r, h, hp, hd => by
    simp only [reim, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, h⟩ := h
    cases h
    split_ifs at hp hd ⊢ with h0
    · rw [evalC, reim_sound s x a h1 hp hd]; simp [cval, eval, h0]
    · rw [evalC, reim_sound s x a h1 hp hd]
      simp only [cval, eval, Fn.val, Complex.exp_add_mul_I]; push_cast; ring
  | log a, r, h, hp, hd => by
    simp only [reim, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, h⟩ := h
    cases h
    exact ReIm.Rep.log (fun hp hd => reim_sound s x a h1 hp hd) hp hd
  | root a q, r, h, hp, hd => by
    simp only [reim, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, h⟩ := h
    exact ReIm.Rep.root (fun hp hd => reim_sound s x a h1 hp hd) h hp hd
  | fn f a, r, h, hp, hd => by
    simp only [reim, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, h⟩ := h
    split_ifs at h with h0
    · exact ReIm.Rep.func (fun hp hd => reim_sound s x a h1 hp hd) h hp hd
    cases h
    simp only [List.mem_cons, forall_eq_or_imp] at hd
    simp only [ne_eq, not_or, not_not] at h0
    replace h0 := h0.1
    rw [evalC, reim_sound s x a h1 (fun e he => hp e (List.mem_append_right _ he)) hd.2]
    simp only [cval, h0, eval, eval_times]
    push_cast
    rw [zero_mul, add_zero, f.valC_ofReal hd.1.2 (s₁ := s (add (const 1) p.u)) (s₂ := s (add (const 1) (neg p.u)))]
    · push_cast; ring
    · intro hf
      have := neg_iff_of_signed (hp _ (List.mem_append_left _ (by rw [fnPos, ite_eq_left hf]; exact List.mem_cons_self)))
      simpa [eval] using this
    · intro hf
      have := neg_iff_of_signed (hp _ (List.mem_append_left _
        (by rw [fnPos, ite_eq_left hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
      simpa [eval, ← sub_eq_add_neg] using this

end Expr

end AntiderivCheck
