import AntiderivCheck.RealForm.LogValue
import AntiderivCheck.RealForm.Sides
import AntiderivCheck.Simplify.Answer

/-!
# Exact intervals for real printing

Is `F` defined wherever `f` is? The conditions of `f` are divisors that are not zero, radicands that are positive, and the like. `goodBy` derives
the conditions of `F` from them. The sign of an expression comes from the signs of its parts (`sg`), from bounds for `sin` and `cos`, or
from a second way of writing it (`forms`, untrusted: the zero test compares the two): in factors that also occur in the conditions of `f`, or
as a sum of squares. `Answer.Exact` then says `F′ = f` at every real point where `f` is defined.
-/

namespace AntiderivCheck

open Expr RealForm

set_option linter.unusedSectionVars false
variable [ParVal]

namespace Exact

/-! ### Signs -/

/-- What is known about a number `y`: `0 < y`, `y < 0`, `0 ≤ y`, `y ≤ 0`, `y ≠ 0`. -/
structure Sg where
  pos : Bool := false
  neg : Bool := false
  nn : Bool := false
  np : Bool := false
  ne : Bool := false

namespace Sg

structure Ok (s : Sg) (y : ℝ) : Prop where
  pos : s.pos → 0 < y
  neg : s.neg → y < 0
  nn : s.nn → 0 ≤ y
  np : s.np → y ≤ 0
  ne : s.ne → y ≠ 0

/-- With all consequences. -/
def close (s : Sg) : Sg :=
  let p := s.pos || s.nn && s.ne
  let n := s.neg || s.np && s.ne
  ⟨p, n, s.nn || p, s.np || n, s.ne || p || n⟩

theorem Ok.close {s : Sg} {y : ℝ} (h : s.Ok y) : s.close.Ok y := by
  have hp : (s.pos || s.nn && s.ne) = true → 0 < y := fun h' => by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    exact h'.elim h.pos fun h' => lt_of_le_of_ne (h.nn h'.1) (h.ne h'.2).symm
  have hn : (s.neg || s.np && s.ne) = true → y < 0 := fun h' => by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    exact h'.elim h.neg fun h' => lt_of_le_of_ne (h.np h'.1) (h.ne h'.2)
  refine ⟨hp, hn, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> simp only [Sg.close, Bool.or_eq_true (s.nn), Bool.or_eq_true (s.np), Bool.or_eq_true (_ || _), Bool.or_eq_true (s.ne)] at h'
  · exact h'.elim h.nn fun h' => (hp h').le
  · exact h'.elim h.np fun h' => (hn h').le
  · exact h'.elim (fun h' => h'.elim h.ne fun h' => (hp h').ne') fun h' => (hn h').ne

def or (s t : Sg) : Sg := ⟨s.pos || t.pos, s.neg || t.neg, s.nn || t.nn, s.np || t.np, s.ne || t.ne⟩

theorem Ok.or {s t : Sg} {y : ℝ} (h : s.Ok y) (h' : t.Ok y) : (s.or t).Ok y := by
  constructor <;> intro k <;> simp only [Sg.or, Bool.or_eq_true] at k
  exacts [k.elim h.pos h'.pos, k.elim h.neg h'.neg, k.elim h.nn h'.nn, k.elim h.np h'.np, k.elim h.ne h'.ne]

def add (s t : Sg) : Sg := ⟨s.pos && t.nn || s.nn && t.pos, s.neg && t.np || s.np && t.neg, s.nn && t.nn, s.np && t.np, false⟩

theorem Ok.add {s t : Sg} {y z : ℝ} (h : s.Ok y) (h' : t.Ok z) : (s.add t).Ok (y + z) := by
  constructor <;> intro k <;> simp only [Sg.add, Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true] at k
  · exact k.elim (fun k => add_pos_of_pos_of_nonneg (h.pos k.1) (h'.nn k.2)) fun k => add_pos_of_nonneg_of_pos (h.nn k.1) (h'.pos k.2)
  · exact k.elim (fun k => add_neg_of_neg_of_nonpos (h.neg k.1) (h'.np k.2)) fun k => add_neg_of_nonpos_of_neg (h.np k.1) (h'.neg k.2)
  · exact add_nonneg (h.nn k.1) (h'.nn k.2)
  · exact add_nonpos (h.np k.1) (h'.np k.2)

def minus (s : Sg) : Sg := ⟨s.neg, s.pos, s.np, s.nn, s.ne⟩

theorem Ok.minus {s : Sg} {y : ℝ} (h : s.Ok y) : s.minus.Ok (-y) :=
  ⟨fun k => neg_pos.2 (h.neg k), fun k => neg_lt_zero.2 (h.pos k), fun k => neg_nonneg.2 (h.np k), fun k => neg_nonpos.2 (h.nn k),
    fun k => neg_ne_zero.2 (h.ne k)⟩

def mul (s t : Sg) : Sg :=
  ⟨s.pos && t.pos || s.neg && t.neg, s.pos && t.neg || s.neg && t.pos, s.nn && t.nn || s.np && t.np, s.nn && t.np || s.np && t.nn, s.ne && t.ne⟩

theorem Ok.mul {s t : Sg} {y z : ℝ} (h : s.Ok y) (h' : t.Ok z) : (s.mul t).Ok (y * z) := by
  constructor <;> intro k <;> simp only [Sg.mul, Bool.or_eq_true, Bool.and_eq_true] at k
  · exact k.elim (fun k => mul_pos (h.pos k.1) (h'.pos k.2)) fun k => mul_pos_of_neg_of_neg (h.neg k.1) (h'.neg k.2)
  · exact k.elim (fun k => mul_neg_of_pos_of_neg (h.pos k.1) (h'.neg k.2)) fun k => mul_neg_of_neg_of_pos (h.neg k.1) (h'.pos k.2)
  · exact k.elim (fun k => mul_nonneg (h.nn k.1) (h'.nn k.2)) fun k => mul_nonneg_of_nonpos_of_nonpos (h.np k.1) (h'.np k.2)
  · exact k.elim (fun k => mul_nonpos_of_nonneg_of_nonpos (h.nn k.1) (h'.np k.2)) fun k => mul_nonpos_of_nonpos_of_nonneg (h.np k.1) (h'.nn k.2)
  · exact mul_ne_zero (h.ne k.1) (h'.ne k.2)

theorem Ok.inv {s : Sg} {y : ℝ} (h : s.Ok y) : s.Ok y⁻¹ :=
  ⟨fun k => inv_pos.2 (h.pos k), fun k => inv_lt_zero.2 (h.neg k), fun k => inv_nonneg.2 (h.nn k), fun k => inv_nonpos.2 (h.np k),
    fun k => inv_ne_zero (h.ne k)⟩

def pow (s : Sg) (n : ℕ) : Sg :=
  let e : Bool := n % 2 = 0
  ⟨s.pos || s.ne && e, s.neg && !e, s.nn || e, s.np && !e, s.ne⟩

theorem Ok.pow {s : Sg} {y : ℝ} (h : s.Ok y) (n : ℕ) : (s.pow n).Ok (y ^ n) := by
  constructor <;> intro k <;> simp only [Sg.pow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at k
  · exact k.elim (fun k => pow_pos (h.pos k) n) fun k => (Nat.even_iff.2 k.2).pow_pos (h.ne k.1)
  · exact (Nat.odd_iff.2 (by omega)).pow_neg (h.neg k.1)
  · exact k.elim (fun k => pow_nonneg (h.nn k) n) fun k => (Nat.even_iff.2 k).pow_nonneg y
  · exact (Nat.odd_iff.2 (by omega)).pow_nonpos (h.np k.1)
  · exact pow_ne_zero n (h.ne k)

/-- From a lower bound. -/
def lower : Option ℚ → Sg
  | some c => { pos := 0 < c, nn := 0 ≤ c }
  | none => {}

theorem lower_ok {l : Option ℚ} {y : ℝ} (h : ∀ c ∈ l, (c : ℝ) ≤ y) : (lower l).Ok y := by
  cases l with
  | none => constructor <;> intro k <;> cases k
  | some c =>
    have hc := h c rfl
    constructor <;> intro k <;> simp only [lower, decide_eq_true_eq, Bool.false_eq_true] at k
    · exact lt_of_lt_of_le (by exact_mod_cast k) hc
    · exact le_trans (by exact_mod_cast k) hc

end Sg

/-- A condition: `e` is defined and not zero, or, with `true`, positive. -/
abbrev Cond := Expr × Bool

def Cond.Holds (x : ℝ) (s : Cond) : Prop := Good s.1 x ∧ if s.2 then 0 < eval s.1 x else eval s.1 x ≠ 0

/-- A range that does not depend on `x`: constants, `sin` and `cos`. -/
def range : Expr → Option Iv
  | add a b => Option.map₂ Iv.add (range a) (range b)
  | mul a b => Option.map₂ Iv.mul (range a) (range b)
  | neg a => (range a).map Iv.neg
  | pow a n => (range a).map (Iv.pow · n)
  | fn .sin _ | fn .cos _ => some (-1, 1)
  | e => if e.hasVar then none else ival 0 e

theorem mem_range {x : ℝ} : ∀ {e : Expr} {I : Iv}, range e = some I → Iv.Mem I (eval e x) := by
  intro e
  fun_induction range e with
  | case1 a b iha ihb =>
    intro I h; obtain ⟨J, K, hJ, hK, rfl⟩ := Option.map₂_eq_some_iff.1 h; exact Iv.mem_add (iha hJ) (ihb hK)
  | case2 a b iha ihb =>
    intro I h; obtain ⟨J, K, hJ, hK, rfl⟩ := Option.map₂_eq_some_iff.1 h; exact Iv.mem_mul (iha hJ) (ihb hK)
  | case3 a iha => intro I h; obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.1 h; exact Iv.mem_neg (iha hJ)
  | case4 a n iha => intro I h; obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.1 h; exact Iv.mem_pow (iha hJ) n
  | case5 a => intro I h; cases h; exact ⟨by simpa [eval, Fn.val] using Real.neg_one_le_sin _, by simpa [eval, Fn.val] using Real.sin_le_one _⟩
  | case6 a => intro I h; cases h; exact ⟨by simpa [eval, Fn.val] using Real.neg_one_le_cos _, by simpa [eval, Fn.val] using Real.cos_le_one _⟩
  | case7 e => intro I h; cases h
  | case8 e _ _ _ _ _ _ hv =>
    intro I h
    rw [(eval_const_expr (by simpa using hv) x ((0 : ℚ) : ℝ)).1]
    exact (good_of_ival e h).2

/-- The sign of `e`, and a lower bound, given the conditions `N`. -/
def sg (N : List Cond) (e : Expr) : Sg × Option ℚ :=
  let (s, l) : Sg × Option ℚ := match e with
    | const c => ({ pos := 0 < c, neg := c < 0, nn := 0 ≤ c, np := c ≤ 0 }, some c)
    | pi => ({ pos := true }, none)
    | add a b => let A := sg N a; let B := sg N b; (A.1.add B.1, Option.map₂ (· + ·) A.2 B.2)
    | mul a b => ((sg N a).1.mul (sg N b).1, none)
    | div a b => ((sg N a).1.mul (sg N b).1, none)
    | neg a => ((sg N a).1.minus, none)
    | pow a n => ((sg N a).1.pow n, none)
    | exp _ | root _ _ | fn .cosh _ => ({ pos := true }, none)
    | _ => ({}, none)
  let r := range e
  let l := match l, r with
    | some a, some I => some (max a I.1)
    | some a, none => some a
    | none, some I => some I.1
    | none, none => none
  let s := ((s.or (Sg.lower l)).or { pos := N.contains (e, true), ne := N.contains (e, false), neg := r.any (·.2 < 0) }).close
  (s, if s.nn then some (max 0 (l.getD 0)) else l)

theorem sg_ok {N : List Cond} {x : ℝ} (hN : ∀ s ∈ N, s.Holds x) : ∀ {e : Expr}, Good e x →
    (sg N e).1.Ok (eval e x) ∧ ∀ c ∈ (sg N e).2, (c : ℝ) ≤ eval e x := by
  have none_ok : ∀ y : ℝ, ({} : Sg).Ok y := fun y => by constructor <;> intro k <;> cases k
  have pos_ok : ∀ {y : ℝ}, 0 < y → ({ pos := true } : Sg).Ok y := fun h => by constructor <;> intro k <;> first | exact h | cases k
  -- the last steps are the same for every expression
  have fin : ∀ {e : Expr} {s : Sg} {l : Option ℚ}, Good e x → s.Ok (eval e x) → (∀ c ∈ l, (c : ℝ) ≤ eval e x) →
      ∀ l', l' = (match l, range e with
        | some a, some I => some (max a I.1)
        | some a, none => some a
        | none, some I => some I.1
        | none, none => none) →
      ∀ t, t = ((s.or (Sg.lower l')).or { pos := N.contains (e, true), ne := N.contains (e, false), neg := (range e).any (·.2 < 0) }).close →
      t.Ok (eval e x) ∧ ∀ c ∈ (if t.nn then some (max 0 (l'.getD 0)) else l'), (c : ℝ) ≤ eval e x := by
    intro e s l he hs hl l' hl' t ht
    have h1 : ∀ c ∈ l', (c : ℝ) ≤ eval e x := by
      intro c hc
      rw [hl'] at hc
      split at hc <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hc <;> subst hc
      · rename_i a I hI; push_cast; exact max_le (hl a rfl) (mem_range hI).1
      · exact hl _ rfl
      · rename_i I hI; exact (mem_range hI).1
    have h2 : t.Ok (eval e x) := by
      rw [ht]
      refine ((hs.or (Sg.lower_ok h1)).or ⟨fun k => ?_, fun k => ?_, fun k => (by cases k), fun k => (by cases k), fun k => ?_⟩).close
      · simpa using (hN _ (List.contains_iff_mem.1 k)).2
      · obtain ⟨I, hI, hk⟩ := (Option.any_eq_true _ _).1 k
        exact lt_of_le_of_lt (mem_range hI).2 (by exact_mod_cast of_decide_eq_true hk)
      · simpa using (hN _ (List.contains_iff_mem.1 k)).2
    refine ⟨h2, fun c hc => ?_⟩
    split_ifs at hc with h3
    · simp only [Option.mem_def, Option.some.injEq] at hc
      subst hc
      push_cast
      refine max_le (h2.nn h3) ?_
      cases l' with
      | none => simpa using h2.nn h3
      | some c => simpa using h1 c rfl
    · exact h1 c hc
  intro e
  induction e with
  | const c =>
    intro he
    refine fin he (s := { pos := 0 < c, neg := c < 0, nn := 0 ≤ c, np := c ≤ 0 }) (l := some c) ?_ (fun d hd => by cases hd; exact le_rfl) _ rfl _ rfl
    constructor <;> intro k <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at k <;> simp only [eval] <;> exact_mod_cast k
  | var => exact fun he => fin he (l := none) (none_ok _) (by simp) _ rfl _ rfl
  | pi => exact fun he => fin he (l := none) (pos_ok Real.pi_pos) (by simp) _ rfl _ rfl
  | log a _ => exact fun he => fin he (l := none) (none_ok _) (by simp) _ rfl _ rfl
  | exp a _ => exact fun he => fin he (l := none) (pos_ok (Real.exp_pos _)) (by simp) _ rfl _ rfl
  | root a q _ => exact fun he => fin he (l := none) (pos_ok (Real.rpow_pos_of_pos he.2.1 _)) (by simp) _ rfl _ rfl
  | fn f a _ =>
    intro he
    by_cases hf : f = .cosh
    · subst hf; exact fin he (l := none) (pos_ok (Real.cosh_pos _)) (by simp) _ rfl _ rfl
    · cases f <;> first | exact absurd rfl hf | exact fin he (l := none) (none_ok _) (by simp) _ rfl _ rfl
  | neg a ih => exact fun he => fin he (l := none) (ih he).1.minus (by simp) _ rfl _ rfl
  | pow a n ih => exact fun he => fin he (l := none) ((ih he).1.pow n) (by simp) _ rfl _ rfl
  | mul a b iha ihb => exact fun he => fin he (l := none) ((iha he.1).1.mul (ihb he.2).1) (by simp) _ rfl _ rfl
  | div a b iha ihb =>
    exact fun he => fin he (l := none) (by rw [eval, div_eq_mul_inv]; exact (iha he.1).1.mul (ihb he.2.1).1.inv) (by simp) _ rfl _ rfl
  | add a b iha ihb =>
    refine fun he => fin he ((iha he.1).1.add (ihb he.2).1) (fun c hc => ?_) _ rfl _ rfl
    obtain ⟨u, v, hu, hv, rfl⟩ := Option.map₂_eq_some_iff.1 hc
    push_cast; exact add_le_add ((iha he.1).2 u hu) ((ihb he.2).2 v hv)

/-! ### Conditions -/

/-- Conditions under which `fn f a` is defined, for a defined `a`. -/
def domConds (f : Fn) (a : Expr) : List Cond :=
  match f with
  | .arcsin => [(add (const 1) (neg (pow a 2)), true)]
  | .artanh => [(add (const 1) (neg (pow a 2)), false)]
  | _ => []

theorem dom_iff {f : Fn} {a : Expr} {x : ℝ} (ha : Good a x) : f.Dom (eval a x) ↔ ∀ s ∈ domConds f a, s.Holds x := by
  cases f <;> simp [domConds, Cond.Holds, Good, ha, Fn.Dom, eval, ← sub_eq_add_neg]
  · rw [← not_or, not_iff_not]
    refine ⟨fun h => by rcases h with h | h <;> rw [h] <;> norm_num, fun h => ?_⟩
    have : (eval a x - 1) * (eval a x + 1) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 this).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

/-- All conditions under which `e` is defined, the inner ones first. -/
def conds : Expr → List Cond
  | const _ | var | pi => []
  | add a b | mul a b => conds a ++ conds b
  | neg a | pow a _ | exp a => conds a
  | div a b => conds a ++ conds b ++ [(b, false)]
  | log a => conds a ++ [(a, false)]
  | root a _ => conds a ++ [(a, true)]
  | fn f a => conds a ++ domConds f a

theorem holds_of_mem_conds {e : Expr} {x : ℝ} (h : Good e x) {s : Cond} (hs : s ∈ conds e) : s.Holds x := by
  induction e with
  | const _ | var | pi => cases hs
  | add a b iha ihb | mul a b iha ihb => exact (List.mem_append.1 hs).elim (iha h.1) (ihb h.2)
  | neg a ih | pow a _ ih | exp a ih => exact ih h hs
  | div a b iha ihb =>
    rcases List.mem_append.1 hs with hs | hs
    · exact (List.mem_append.1 hs).elim (iha h.1) (ihb h.2.1)
    · obtain rfl := List.mem_singleton.1 hs; exact ⟨h.2.1, h.2.2⟩
  | log a ih | root a _ ih =>
    rcases List.mem_append.1 hs with hs | hs
    · exact ih h.1 hs
    · obtain rfl := List.mem_singleton.1 hs; first | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2⟩
  | fn f a ih =>
    rcases List.mem_append.1 hs with hs | hs
    · exact ih h.1 hs
    · exact (dom_iff h.1).1 h.2 s hs

/-- Is `e` defined, if the expressions in `A` are and `t` shows its conditions? -/
def goodBy (A : List Expr) (t : Cond → Bool) : Expr → Bool
  | const _ | var | pi => true
  | add a b | mul a b => goodBy A t a && goodBy A t b
  | neg a | pow a _ | exp a => goodBy A t a
  | div a b => A.contains (div a b) || goodBy A t a && goodBy A t b && t (b, false)
  | log a => A.contains (log a) || goodBy A t a && t (a, false)
  | root a q => A.contains (root a q) || goodBy A t a && t (a, true) && 0 < q
  | fn f a => A.contains (fn f a) || goodBy A t a && (domConds f a).all t

theorem goodBy_sound {A : List Expr} {t : Cond → Bool} {x : ℝ} (hA : ∀ e ∈ A, Good e x) (ht : ∀ s, t s = true → Good s.1 x → s.Holds x) :
    ∀ {e : Expr}, goodBy A t e = true → Good e x := by
  intro e
  induction e with
  | const _ | var | pi => exact fun _ => trivial
  | add a b iha ihb | mul a b iha ihb => intro h; simp only [goodBy, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | neg a ih | pow a _ ih | exp a ih => exact fun h => ih h
  | div a b iha ihb =>
    intro h
    simp only [goodBy, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact hA _ (List.contains_iff_mem.1 h)
    · exact ⟨iha h.1.1, ihb h.1.2, (ht _ h.2 (ihb h.1.2)).2⟩
  | log a ih =>
    intro h
    simp only [goodBy, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact hA _ (List.contains_iff_mem.1 h)
    · exact ⟨ih h.1, (ht _ h.2 (ih h.1)).2⟩
  | root a q ih =>
    intro h
    simp only [goodBy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact hA _ (List.contains_iff_mem.1 h)
    · exact ⟨ih h.1.1, (ht _ h.1.2 (ih h.1.1)).2, h.2⟩
  | fn f a ih =>
    intro h
    simp only [goodBy, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact hA _ (List.contains_iff_mem.1 h)
    · have ha := ih h.1
      have h2 := List.all_eq_true.1 h.2
      refine ⟨ha, (dom_iff ha).2 fun s hs => ht s (h2 s hs) ?_⟩
      -- the conditions are about defined expressions
      cases f <;> simp only [domConds, List.not_mem_nil, List.mem_cons, or_false] at hs <;> subst hs <;> exact ⟨trivial, ha⟩

/-! ### Proofs of conditions -/

/-- By the signs of the parts. -/
def direct (N : List Cond) (s : Cond) : Bool := let r := (sg N s.1).1; if s.2 then r.pos else r.ne

theorem direct_sound {N : List Cond} {x : ℝ} (hN : ∀ s ∈ N, s.Holds x) {s : Cond} (h : direct N s = true) (hs : Good s.1 x) : s.Holds x := by
  have := (sg_ok hN hs).1
  refine ⟨hs, ?_⟩
  unfold direct at h
  simp only at h
  split_ifs at h ⊢ with h1
  exacts [this.pos h, this.ne h]

/-- `a = b`, and `b` is defined because of the conditions `N`. -/
def same (N : List Cond) (A : List Expr) (fuel : ℕ) (a b : Expr) : Bool := goodBy A (direct N) b && (settingsEq a b fuel [] 300).isSome

theorem same_sound {N : List Cond} {A : List Expr} {fuel : ℕ} {a b : Expr} {x : ℝ} (hN : ∀ s ∈ N, s.Holds x) (hA : ∀ e ∈ A, Good e x)
    (h : same N A fuel a b = true) (ha : Good a x) : Good b x ∧ eval a x = eval b x := by
  simp only [same, Bool.and_eq_true] at h
  have hb := goodBy_sound hA (fun s h hs => direct_sound hN h hs) h.1
  obtain ⟨⟨g, h1, h2⟩, _⟩ := Option.isSome_iff_exists.1 h.2
  exact ⟨hb, eval_eq_of_checkEq h1 (fun e he => by rw [h2] at he; cases he) ha hb⟩

/-- Suggestions for a condition: other forms of its expression `e`, and pairs `(w, u)` with `e w = u ≠ 0`. -/
abbrev Forms := Cond → List Expr × List (Expr × Expr)

/-- Directly, or for one of the other forms, or as a factor. -/
def shows (N : List Cond) (A : List Expr) (fuel : ℕ) (forms : Forms) (s : Cond) : Bool :=
  direct N s || (forms s).1.any (fun e => direct N (e, s.2) && same N A fuel s.1 e) ||
    !s.2 && (forms s).2.any fun wu => goodBy A (direct N) wu.1 && direct N (wu.2, false) && same N A fuel (mul s.1 wu.1) wu.2

theorem shows_sound {N : List Cond} {A : List Expr} {fuel : ℕ} {forms : Forms} {x : ℝ} (hN : ∀ s ∈ N, s.Holds x) (hA : ∀ e ∈ A, Good e x)
    {s : Cond} (h : shows N A fuel forms s = true) (hs : Good s.1 x) : s.Holds x := by
  simp only [shows, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h | ⟨e, _, h1, h2⟩) | ⟨hp, ⟨w, u⟩, _, ⟨h1, h2⟩, h3⟩
  · exact direct_sound hN h hs
  · obtain ⟨g, k⟩ := same_sound hN hA h2 hs
    have := (direct_sound hN h1 g).2
    exact ⟨hs, by simpa only [k] using this⟩
  · have hw := goodBy_sound hA (fun s h hs => direct_sound hN h hs) h1
    obtain ⟨g, k⟩ := same_sound hN hA h3 ⟨hs, hw⟩
    have hu : eval u x ≠ 0 := (direct_sound hN h2 g).2
    rw [← k, eval] at hu
    refine ⟨hs, ?_⟩
    rw [Bool.not_eq_true'] at hp
    rw [hp]; exact left_ne_zero_of_mul hu

theorem good_of_mem_parts {e p : Expr} {x : ℝ} (h : Good e x) (hp : p ∈ parts e) : Good p x := by
  fun_induction parts e with
  | case1 a b iha ihb =>
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    exacts [h, iha h.1 hp, ihb h.2 hp]
  | case2 a n ih | case3 a ih =>
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    exacts [h, ih h hp]
  | case4 a => obtain rfl := List.mem_singleton.1 hp; exact h

/-- The factors of a numerator. -/
def nums : Expr → List Expr
  | div a _ => parts a
  | a => parts a

/-- `e` at the point `r`. -/
def atPoint (r : ℚ) : Expr → Expr
  | const c => const c
  | var => const r
  | pi => pi
  | add a b => add (atPoint r a) (atPoint r b)
  | mul a b => mul (atPoint r a) (atPoint r b)
  | div a b => div (atPoint r a) (atPoint r b)
  | neg a => neg (atPoint r a)
  | pow a n => pow (atPoint r a) n
  | root a q => root (atPoint r a) q
  | exp a => exp (atPoint r a)
  | log a => log (atPoint r a)
  | fn f a => fn f (atPoint r a)

theorem atPoint_spec (r : ℚ) (e : Expr) (y : ℝ) : eval (atPoint r e) y = eval e (r : ℝ) ∧ (Good (atPoint r e) y ↔ Good e (r : ℝ)) := by
  induction e with
  | const _ | var | pi => simp [atPoint, eval, Good]
  | add a b iha ihb | mul a b iha ihb | div a b iha ihb => simp only [atPoint, eval, Good, iha.1, ihb.1, iha.2, ihb.2, true_and]
  | neg a ih | pow a n ih | root a q ih | exp a ih | log a ih | fn f a ih => simp only [atPoint, eval, Good, ih.1, ih.2, true_and]

/-- A suggested step to more conditions. -/
inductive Step
  /-- `u` and `w` are not zero, so neither are the factors of `v = u w`. -/
  | split (u w v : Expr)
  /-- `u = v > 0`. -/
  | pos (u v : Expr)
  /-- `p` is zero only at `r`, where `u = v` against the condition `s = (u, _)`. -/
  | point (p : Expr) (c r : ℚ) (s : Cond) (v : ℚ)

/-- More conditions by the steps in the list, as far as they hold. -/
def more (A : List Expr) (fuel : ℕ) (N : List Cond) : List Step → List Cond
  | [] => N
  | .pos u v :: l => more A fuel (if goodBy A (direct N) u && direct N (v, true) && same N A fuel u v then N ++ [(u, true)] else N) l
  | .point p c r s v :: l => more A fuel (if c ≠ 0 ∧ N.contains s ∧ (v = 0 ∨ s.2 ∧ v < 0) ∧ goodBy A (direct N) p ∧
      same N A fuel p (mul (const c) (add var (const (-r)))) ∧ (settingsEq (atPoint r s.1) (const v) fuel [] 300).isSome then N ++ [(p, false)] else N) l
  | .split u w v :: l => more A fuel (if (N.contains (u, true) || N.contains (u, false)) && goodBy A (direct N) w && direct N (w, false) &&
      same N A fuel (if w = const 1 then u else mul u w) v then N ++ (nums v).map (·, false) else N) l

theorem more_sound {A : List Expr} {fuel : ℕ} {x : ℝ} (hA : ∀ e ∈ A, Good e x) : ∀ {l : List Step} {N : List Cond},
    (∀ s ∈ N, s.Holds x) → ∀ s ∈ more A fuel N l, s.Holds x
  | [], _, hN => hN
  | .pos u v :: l, N, hN => by
    unfold more
    refine more_sound hA ?_
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      have hu := goodBy_sound hA (fun s h hs => direct_sound hN h hs) h.1.1
      obtain ⟨g, k⟩ := same_sound hN hA h.2 hu
      have hv := (direct_sound hN h.1.2 g).2
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hN s hs
      · obtain rfl := List.mem_singleton.1 hs
        exact ⟨hu, by simpa only [k] using hv⟩
    · exact hN
  | .point p c r t v :: l, N, hN => by
    unfold more
    refine more_sound hA ?_
    split_ifs with h
    · obtain ⟨hc, h1, h0', h2, h3, h4⟩ := h
      have hp := goodBy_sound hA (fun s h hs => direct_sound hN h hs) h2
      obtain ⟨_, k⟩ := same_sound hN hA h3 hp
      obtain ⟨⟨g, h5, h6⟩, _⟩ := Option.isSome_iff_exists.1 h4
      have hu := hN _ (List.contains_iff_mem.1 h1)
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hN s hs
      · obtain rfl := List.mem_singleton.1 hs
        refine ⟨hp, fun h0 => ?_⟩
        have hx : x = (r : ℝ) := by
          rw [k] at h0
          simp only [eval, mul_eq_zero, Rat.cast_eq_zero, hc, false_or] at h0
          push_cast at h0; linarith
        subst hx
        have h7 := eval_eq_of_checkEq h5 (fun e he => by rw [h6] at he; cases he) ((atPoint_spec r t.1 r).2.2 hu.1) (show Good (const v) _ from trivial)
        rw [(atPoint_spec r t.1 r).1, eval] at h7
        have h8 := hu.2
        rw [h7] at h8
        split_ifs at h8 with ht
        · exact absurd h8 (not_lt.2 (by exact_mod_cast h0'.elim (·.le) (·.2.le)))
        · exact h8 (by exact_mod_cast h0'.resolve_right fun h => ht h.1)
    · exact hN
  | .split u w v :: l, N, hN => by
    unfold more
    refine more_sound hA ?_
    by_cases h : ((N.contains (u, true) || N.contains (u, false)) && goodBy A (direct N) w && direct N (w, false) &&
      same N A fuel (if w = const 1 then u else mul u w) v) = true
    swap; · rw [ite_eq_right h]; exact hN
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have hw := direct_sound hN h3 (goodBy_sound hA (fun s h hs => direct_sound hN h hs) h2)
      have hu : Good u x ∧ eval u x ≠ 0 := h1.elim (fun h => ⟨(hN _ h).1, (show 0 < eval u x from (hN _ h).2).ne'⟩) fun h => ⟨(hN _ h).1, (hN _ h).2⟩
      have huw : Good (if w = const 1 then u else mul u w) x ∧ eval (if w = const 1 then u else mul u w) x ≠ 0 := by
        split_ifs
        exacts [hu, ⟨⟨hu.1, hw.1⟩, mul_ne_zero hu.2 hw.2⟩]
      obtain ⟨g, k⟩ := same_sound hN hA h4 huw.1
      have hv : eval v x ≠ 0 := k ▸ huw.2
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hN s hs
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
        unfold nums at hp
        split at hp
        · exact ⟨good_of_mem_parts g.1 hp, ne_of_mem_parts (fun h0 => hv (by rw [eval, h0, zero_div])) hp⟩
        · exact ⟨good_of_mem_parts g hp, ne_of_mem_parts hv hp⟩

/-- The conditions of `f`, with the factors in `l`. -/
def known (f : Expr) (fuel : ℕ) (l : List Step) : List Cond := more (atoms f) fuel (conds f) l

/-- Is `s` a consequence of `f` being defined? -/
def implied (f : Expr) (fuel : ℕ) (N : List Cond) (forms : Forms) (e : Expr) : Bool := goodBy (atoms f) (shows N (atoms f) fuel forms) e

/-- **Where `f` is defined, `e` is.** -/
theorem good_of_implied {f : Expr} {fuel : ℕ} {l : List Step} {forms : Forms} {e : Expr}
    (h : implied f fuel (known f fuel l) forms e = true) {x : ℝ} (hf : Good f x) : Good e x := by
  have hA : ∀ e ∈ atoms f, Good e x := fun e he => good_of_mem_atoms hf he
  exact goodBy_sound hA (fun s h hs => shows_sound (more_sound hA fun s hs => holds_of_mem_conds hf hs) hA h hs) h

/-! ### Suggestions: factors and sums of squares -/

namespace Suggest

/-- `c ∏ pᵢ ^ kᵢ`. -/
abbrev Prod := ℚ × List (Poly × ℕ)

def factor (p : Poly) : Prod :=
  let F := Short.factorize none [] p
  let l := F.m.zipIdx.filterMap fun ei => if ei.1 = 0 then none else some (Poly.atom ei.2, ei.1)
  (F.c, l ++ if F.is = [] ∧ F.q ≠ PP.one then [(F.q, 1)] else F.is)

/-- `factor` over the table; a polynomial in `sin a`, `cos a` of one parity is made homogeneous with `1 = sin² a + cos² a` first, so that
`5 + 3 cos (2 b) + 4 sin (2 b)` is `2 (sin b + 2 cos b) ^ 2`. -/
def factorOver (at_ : ℕ → Expr) (p : Poly) : Prod :=
  let vs := (PP.vars p).filter fun i => (at_ i).hasVar
  let arg : List (Bool × Expr) := vs.filterMap fun i => match at_ i with
    | fn .sin a => some (true, a)
    | fn .cos a => some (false, a)
    | _ => none
  let plain := factor p
  if arg.length ≠ vs.length || (arg.map (·.2)).dedup.length ≠ 1 || 40 < p.length then plain else
    match arg.head? with
    | none => plain
    | some (_, a) =>
      let find (e : Expr) : Option ℕ := (List.range 400).find? fun i => at_ i = e
      match find (fn .sin a), find (fn .cos a) with
      | some i, some j =>
        let deg (m : Mono) : ℕ := m.getD i 0 + m.getD j 0
        let D := p.foldl (fun d t => max d (deg t.2)) 0
        let S := Poly.atom i
        let C := Poly.atom j
        if p.any fun t => (D - deg t.2) % 2 = 1 then
          -- `sin² a = 1 - cos² a`, or the other way round
          let put (i : ℕ) (y : Poly) : Poly := p.foldl (fun e t => PP.add e (PP.mul [(t.1, Mono.trim (t.2.set i 0))] (PP.pow y (t.2.getD i 0 / 2)))) []
          if p.all fun t => t.2.getD i 0 % 2 = 0 then factor (put i (PP.sub PP.one (PP.mul C C))) else
          if p.all fun t => t.2.getD j 0 % 2 = 0 then factor (put j (PP.sub PP.one (PP.mul S S))) else plain
        else
          -- `cos a = 1` in the homogeneous polynomial
          let one := PP.add (PP.mul S S) PP.one
          let q := p.foldl (fun e t => PP.add e (PP.mul [(t.1, Mono.trim (t.2.set j 0))] (PP.pow one ((D - deg t.2) / 2)))) []
          let (c, l) := factor q
          let back (q : Poly) : Poly := let d := PP.degree i q
            PP.nz (q.map fun t => (t.1, Mono.mul t.2 (List.replicate j 0 ++ [d - t.2.getD i 0])))
          let rest := D - (l.map fun qk => PP.degree i qk.1 * qk.2).sum
          (c, l.map (fun qk => (back qk.1, qk.2)) ++ if rest = 0 then [] else [(Poly.atom j, rest)])
      | _, _ => plain

def prodE (c : ℚ) (l : List (Expr × ℕ)) : Expr := l.foldl (fun e f => if f.2 = 0 then e else smulE e (if f.2 = 1 then f.1 else pow f.1 f.2)) (const c)

/-- Positive forms of an irreducible polynomial: a completed square in a power of one atom, and squares for `N + C cos u + S sin u`. -/
def squares (at_ : ℕ → Expr) (p : Poly) : List Expr :=
  let P (q : Poly) : Expr := polyE at_ q
  let f (e : Expr) : Float := evalF 1 e
  match (PP.vars p).filter fun i => (at_ i).hasVar with
  | [i] =>
    let l := PP.coeffs i p
    let g := (l.zipIdx.filterMap fun ck => if ck.1 = [] then none else some ck.2).foldl Nat.gcd 0
    if l.length ≠ 2 * g + 1 then [] else
      let y := if g = 1 then at_ i else pow (at_ i) g
      match (l.map PP.rat?).reduceOption with
      | l' => if l'.length = l.length then
            let a := l'.getD (2 * g) 1; let b := l'.getD g 0; let c := l'.getD 0 0
            [sadd (smulE (const a) (pow (sadd y (const (b / (2 * a)))) 2)) (const (c - b ^ 2 / (4 * a)))]
          else
            let a := P (l.getD (2 * g) []); let b := P (l.getD g []); let c := P (l.getD 0 [])
            [add (mul a (pow (add y (div b (mul (const 2) a))) 2)) (add c (neg (div (pow b 2) (mul (const 4) a))))]
  | [i, j] =>
    let (i, j) := match at_ i with
      | fn .cos _ => (i, j)
      | _ => (j, i)
    match at_ i, at_ j with
    | fn .cos u, fn .sin v => if u ≠ v then quadratic i ++ quadratic j else
      match PP.coeffs i p, PP.coeffs j p with
      | [_, c], [_, s] =>
        let n := P (p.filter fun t => t.2.getD i 0 = 0 ∧ t.2.getD j 0 = 0)
        let (c, s) := (P c, P s)
        let ρ := Float.sqrt (f c * f c + f s * f s) / 2
        if ρ - ρ != 0 || ρ < 1e-6 then [] else
          let a := const (Sides.simplest 30 (ρ * 0.99) (ρ * 1.01))
          let a := if f n < 0 then neg a else a
          let sq (y b : Expr) : Expr := mul a (pow (add y (div b (mul (const 2) a))) 2)
          [add (add (sq (at_ i) c) (sq (at_ j) s)) (add (add n (neg a)) (neg (div (add (pow c 2) (pow s 2)) (mul (const 4) a))))]
      | _, _ => quadratic i ++ quadratic j
    | _, _ => quadratic i ++ quadratic j
  | _ => []
where
  /-- `A (y + B / 2 A) ^ 2 + (4 A C - B ^ 2) / 4 A` with a number `A`. -/
  quadratic (i : ℕ) : List Expr := match PP.coeffs i p with
    | [c, b, a] => match PP.rat? a with
      | some a =>
        let (k, l) := factor (PP.sub (PP.smul (4 * a) c) (PP.mul b b))
        [add (mul (const a) (pow (add (at_ i) (polyE at_ (PP.smul (1 / (2 * a)) b))) 2)) (prodE (k / (4 * a)) (l.map fun pk => (polyE at_ pk.1, pk.2)))]
      | none => []
    | _ => []

/-- `p / d` for polynomials in the atom `i` over the others, if it is one. -/
def quotient (i : ℕ) (p d : Poly) : M (Option Poly) := do
  let d := (PP.coeffs i d).map Frac.ofPoly
  let some ld := d.getLast? | return none
  let inv ← finv ld
  let rec go : ℕ → List Frac → List Frac → M (Option (List Frac))
    | 0, _, _ => return none
    | n + 1, a, q =>
      if a.length < d.length then return if a.all (·.1 = []) then some q else none else do
      let c ← fmul (a.getLastD fzero) inv
      let k := a.length - d.length
      let a ← a.zipIdx.mapM fun (u, j) => do if j < k then pure u else fadd u (Frac.neg (← fmul c (d.getD (j - k) fzero)))
      go n a.dropLast (c :: q)
  let some q ← go 60 ((PP.coeffs i p).map Frac.ofPoly) [] | return none
  return if q.all (·.2 = PP.one) then some (PP.ofCoeffs i (q.map (·.1))) else none

/-- For `p = a + b y` with a root `y ^ q = r`: `w = ∑ a ^ (q - 1 - k) (-b y) ^ k` and `p w = a ^ q - (-b) ^ q r`, in factors. -/
def conj (p : Poly) : M (List (Poly × Prod)) := do
  let s ← get
  let l ← (PP.vars p).mapM fun i => do
    match s.rels.getD i none, PP.coeffs i p with
    | some (q, n, d), [a, b] =>
      let A := Frac.ofPoly a
      let B := Frac.neg (Frac.ofPoly b)
      let y := Frac.ofPoly (Poly.atom i)
      let w ← (List.range q).foldlM (init := fzero) fun e k => do fadd e (← fmul (← fpow A (q - 1 - k)) (← fpow (← fmul B y) k))
      let v ← fsub (← fpow A q) (← fmul (← fpow B q) (← fdiv (Frac.ofPoly n) (Frac.ofPoly d)))
      pure (if q ≤ 6 && w.2 = PP.one && v.2 = PP.one && v.1 ≠ [] then some (w.1, factor v.1) else none)
    | _, _ => pure none
  return l.reduceOption

/-- `p` in factors after `u = y ^ q` for a root `y` of the atom `u`. -/
def inRoot (p : Poly) : M (List Prod) := do
  let s ← get
  return (List.range s.rels.size).filterMap fun i => match s.rels.getD i none with
    | some (q, [(c, m)], [(d, [])]) =>
      match PP.vars [(c, m)] with
      | [j] => if m.sum ≠ 1 ∨ PP.vars p ≠ [j] then none else
        let y := PP.smul (d / c) (PP.pow (Poly.atom i) q)
        some (factor ((PP.coeffs j p).zipIdx.foldl (fun e ck => PP.add e (PP.mul ck.1 (PP.pow y ck.2))) []))
      | _ => none
    | _ => none

/-- `p` in factors, where a root `y ^ q = c x + b` gives `x = (y ^ q - b) / c`: `x - √(x + 2) = (y - 2) (y + 1)`. -/
def byRoot (p : Poly) : M (List Prod) := do
  let s ← get
  return (List.range s.rels.size).flatMap fun i => match s.rels.getD i none with
    | some (q, n, [(d, [])]) => if 3 < q then [] else (PP.vars n).filterMap fun j => match PP.coeffs j n with
      | [b, [(c, [])]] => if !(PP.vars p).contains j then none else
        let y := PP.smul (1 / c) (PP.sub (PP.smul d (PP.pow (Poly.atom i) q)) b)
        let f := factor ((PP.coeffs j p).zipIdx.foldl (fun e ck => PP.add e (PP.mul ck.1 (PP.pow y ck.2))) [])
        if f.2.length < 2 then none else some f
      | _ => none
    | _ => []

/-- The coefficient of the one power in a linear polynomial. -/
def slope (q : Poly) : ℚ := match q.filter fun t => !t.2.isEmpty with
  | [t] => t.1
  | _ => 0

/-- From `u = n / d > 0`: linear polynomials `σ p` that are positive, with a form that shows it. -/
def consequences (at_ : ℕ → Expr) (u : Expr) (n d : Prod) : List ((ℚ × Poly) × Expr) :=
  let k := n.1 / d.1
  -- `p + l r = c` for `r` of slope `s`
  let sum (p r : Poly) : Option (ℚ × ℚ) :=
    let l := -(slope p) / slope r
    if slope r = 0 then none else (PP.rat? (PP.add p (PP.smul l r))).bind fun c => if c = 0 then none else some (l, c)
  match n.2, d.2 with
  | [(a, 1), (b, 1)], [] =>
    -- `u = k p r`: `p = ((l / k) u + p ^ 2) / c`
    let one (p r : Poly) : List ((ℚ × Poly) × Expr) := match sum p r with
      | some (l, c) => [((if 0 < c then 1 else -1, p), smulE (const (1 / |c|)) (add (smulE (const (l / k)) u) (pow (polyE at_ p) 2)))]
      | none => []
    one a b ++ one b a
  | n, [(b, 1)] =>
    -- `u = k p / r`: `r = c k / (u + l k)`
    let p : Poly := match n with
      | [(a, 1)] => a
      | _ => PP.one
    if 1 < n.length then [] else match sum p b with
      | some (l, c) => [((if 0 < c * k then 1 else -1, b), div (const |c * k|) (sadd u (const (l * k))))]
      | none => []
  | _, _ => []

/-- One spelling for equal arguments. -/
def normal : Expr → Expr
  | const c => const c
  | var => var
  | pi => pi
  | add a b => add (normal a) (normal b)
  | mul a b => mul (normal a) (normal b)
  | div a b => div (normal a) (normal b)
  | neg a => neg (normal a)
  | pow a n => pow (normal a) n
  | root u q => root (canon (normal u)) q
  | exp u => exp (canon (normal u))
  | log u => log (canon (normal u))
  | fn f u => fn f (canon (normal u))

/-- For `f` and `F`: the conditions of `f` in factors, and for each condition of `F` other forms of the expression. -/
def make (f F : Expr) : List Step × List (Cond × List Expr × List (Expr × Expr)) :=
  let value (s : Cond) : M (Option (Cond × Prod × Prod)) := fun st =>
    match (ev (CExpr.complexify s.1)).run st with
    | .ok (v, st) => let at_ (i : ℕ) : Expr := st.atoms.getD i var
      .ok (if v.2.1 = [] ∧ v.1.1 ≠ [] then some (s, factorOver at_ v.1.1, factorOver at_ v.1.2) else none, st)
    | .error _ => .ok (none, st)
  let run : M (List (Option (Cond × Prod × Prod)) × List (Option (Cond × Prod × Prod))) := do
    pure (← (conds f).dedup.mapM value, ← (conds F).dedup.mapM value)
  let try_ {α : Type} (m : M (Option α)) (st : St) : Option α := match m.run st with
    | .ok (q, _) => q
    | .error _ => none
  match run.run { atoms := #[var], rels := #[none], args := commonArgs f (CExpr.complexify F) [] } with
  | .error _ => ([], [])
  | .ok ((l, m), st) =>
    -- the atoms as they are written in `f` or `F`
    let own := (atoms f ++ atoms F).dedup.map fun e => (normal e, e)
    let ats := st.atoms.map fun e => ((own.find? (·.1 = normal e)).map (·.2)).getD e
    let at_ (i : ℕ) : Expr := ats.getD i var
    let l := l.reduceOption
    let E (ps : List (Poly × ℕ)) : List (Expr × ℕ) := ps.map fun pk => (polyE at_ pk.1, pk.2)
    let conjs (p : Poly) : List (Poly × Prod) := (try_ (do return some (← conj p)) st).getD []
    -- linear polynomials in `x` with a zero where `f` is not defined
    let points : List Step := ((m.reduceOption.flatMap fun t => (t.2.1.2 ++ t.2.2.2).flatMap fun pk =>
        pk.1 :: (conjs pk.1).flatMap fun t => t.2.2.map (·.1)).dedup).filterMap fun p =>
      match PP.vars p with
      | [i] => match at_ i, (PP.coeffs i p).map PP.rat? with
        | var, [some b, some a] => (conds f).findSome? fun s =>
            ((try_ (do return (← ev (CExpr.complexify (atPoint (-b / a) s.1))).1.rat?) st).filter fun v => v = 0 ∨ s.2 ∧ v < 0).map
              fun v => .point (polyE at_ p) a (-b / a) s v
        | _, _ => none
      | _ => none
    let facts : List Step := l.map fun t => .split t.1.1 (const 1) (let n := prodE t.2.1.1 (E t.2.1.2)
      if t.2.2.2 = [] then prodE (t.2.1.1 / t.2.2.1) (E t.2.1.2) else div n (prodE t.2.2.1 (E t.2.2.2)))
    let polys := (l.flatMap fun t => t.2.1.2.map (·.1)).dedup
    let N := conds f ++ polys.map fun p => (polyE at_ p, false)
    let (facts, N, _polys) := polys.foldl (fun (r : List Step × List Cond × List Poly) p =>
      match (conjs p).find? fun t => (sg r.2.1 (polyE at_ t.1)).1.ne with
      | some (w, c, ps) => (r.1 ++ [.split (polyE at_ p) (polyE at_ w) (prodE c (E ps))], r.2.1 ++ ps.map (fun pk => (polyE at_ pk.1, false)),
          r.2.2 ++ ps.map (·.1))
      | none => r) (facts, N, polys)
    let (facts, N) := polys.foldl (fun (r : List Step × List Cond) p => ((try_ (do return some (← byRoot p)) st).getD []).foldl (fun r cl =>
      (r.1 ++ [.split (polyE at_ p) (const 1) (prodE cl.1 (E cl.2))], r.2 ++ cl.2.map fun pk => (polyE at_ pk.1, false))) r) (facts, N)
    -- a factor in a form that shows its sign, if there is one
    let signed (p : Poly) : Option Expr := (polyE at_ p :: squares at_ p).find? fun e => let r := (sg N e).1; r.pos || r.neg
    let nonzero (p : Poly) : Expr := if N.contains (polyE at_ p, false) then polyE at_ p else (signed p).getD (polyE at_ p)
    let pos := (l.filter (·.1.2)).take 6
    let new := (pos.flatMap fun u => consequences at_ u.1.1 u.2.1 u.2.2)
    let new := new.filter fun t => (sg N t.2).1.pos
    let signs (c : ℚ) (p : Poly) : Expr := polyE at_ (PP.smul c p)
    let facts := facts ++ new.map fun t => .pos (signs t.1.1 t.1.2) t.2
    let N := N ++ (new.map fun t => (signs t.1.1 t.1.2, true)) ++ points.filterMap fun s => match s with
      | .point p _ _ _ _ => some (p, false)
      | _ => none
    let pos := pos ++ new.map fun t => ((signs t.1.1 t.1.2, true), (t.1.1, [(t.1.2, 1)]), (1, []))
    -- `1 - (a / b) ^ 2` as `k w ^ q / b ^ 2` for a factor `w` of a condition of `f`
    let squared (e : Expr) : List Expr := match e with
      | add (const 1) (neg (pow (div _ b) 2)) =>
        let vy := (try_ (do
          let v ← ev (CExpr.complexify e)
          let y ← ev (CExpr.complexify b)
          return some (← fmul v.1 (← fmul y.1 y.1), y.1)) st).toList
        let q := factorOver at_ ((vy.map (·.2.1)).headD [])
        let b := if (sg N b).1.ne || vy.any (·.2.2 ≠ PP.one) then b else prodE q.1 (q.2.map fun pk => (nonzero pk.1, pk.2))
        (vy.flatMap fun v => polys.flatMap fun w => [2, 1].filterMap fun q =>
          (try_ (do return (← fdiv v.1 (← fpow (Frac.ofPoly w) q)).rat?) st).map fun k => div (prodE k [(polyE at_ w, q)]) (pow b 2)).take 2
      | _ => []
    let forms (t : Cond × Prod × Prod) : List Expr :=
      let (s, (c, n), (d, m)) := t
      if !s.2 then (match n with
          | [(p, 1)] => ((try_ (do return some (← inRoot p)) st).getD []).map fun cl => prodE cl.1 (E cl.2)
          | _ => []) ++ squared s.1 ++ [if m = [] then prodE (c / d) (n.map fun pk => (nonzero pk.1, pk.2)) else
          div (prodE c (n.map fun pk => (nonzero pk.1, pk.2))) (prodE d (m.map fun pk => (nonzero pk.1, pk.2)))] else
        -- a product of positive conditions of `f`, and even powers and positive factors
        (List.range (2 ^ pos.length)).filterMap fun k =>
          let S := (pos.zipIdx.filter fun ti => k / 2 ^ ti.2 % 2 = 1).map (·.1)
          let ps := (n ++ m ++ S.flatMap fun u => u.2.1.2 ++ u.2.2.2).map (·.1) |>.dedup
          let ex (l : List (Poly × ℕ)) (p : Poly) : ℤ := ((l.filter (·.1 = p)).map fun pk => (pk.2 : ℤ)).sum
          let k (p : Poly) : ℤ := ex n p - ex m p - (S.map fun u => ex u.2.1.2 p - ex u.2.2.2 p).sum
          let c := c / d / (S.map fun u => u.2.1.1 / u.2.2.1).prod
          let l := ps.map fun p => ((if k p % 2 = 0 then nonzero p else (signed p).getD var), k p)
          if l.any fun pk => pk.2 % 2 ≠ 0 && pk.1 = var then none else
            let num := prodE c (l.filterMap fun pk => if 0 < pk.2 then some (pk.1, pk.2.toNat) else none)
            let den := l.filterMap fun pk => if pk.2 < 0 then some (pk.1, (-pk.2).toNat) else none
            let e := S.foldl (fun e u => smulE e u.1.1) (if den = [] then num else div num (prodE 1 den))
            if (sg N e).1.pos then some e else none
    -- factors with algebraic coefficients
    -- `(w, v)` with `p w = v`, where `v` shows its sign: `p ^ 2 = l u + c` for a positive condition `u`; the conjugate; a factor with
    -- algebraic coefficients
    let partner (p : Poly) : List (Expr × Expr) :=
      let vs := PP.vars p
      (pos.filterMap fun u =>
        let q := u.2.1.2.foldl (fun a pk => PP.mul a (PP.pow pk.1 pk.2)) (PP.ofRat (u.2.1.1 / u.2.2.1))
        match vs with
        | [i] => if PP.vars q ≠ [i] ∨ u.2.2.2 ≠ [] then none else
            match (PP.coeffs i (PP.mul p p)).map PP.rat?, (PP.coeffs i q).map PP.rat? with
            | [_, _, some a], [_, _, some b] => match PP.rat? (PP.sub (PP.mul p p) (PP.smul (a / b) q)) with
              | some c => if 0 < a / b ∧ 0 ≤ c then some (polyE at_ p, sadd (smulE (const (a / b)) u.1.1) (const c)) else none
              | none => none
            | _, _ => none
        | _ => none) ++
      ((conjs p).flatMap fun t => (polyE at_ t.1, prodE t.2.1 (E t.2.2)) ::
        -- the product with the conjugate as a product of factors of `f`, up to `cos ^ 2 + sin ^ 2 = 1`
        l.flatMap fun u => (((u.2.1.2.map (·.1)).take 4).foldr (fun p r => r ++ r.map (p :: ·)) [[]]).filterMap fun qs => if qs = [] then none else
          (try_ (do return (← fdiv (Frac.ofPoly (t.2.2.foldl (fun a pk => PP.mul a (PP.pow pk.1 pk.2)) (PP.ofRat t.2.1)))
            (Frac.ofPoly (qs.foldl PP.mul PP.one))).rat?) st).map fun k => (polyE at_ t.1, prodE k (E (qs.map (·, 1))))) ++
      match vs.filter fun i => (at_ i).hasVar with
      | [i] => l.filterMap fun u =>
          let qs := u.2.1.2.filter fun qk => (PP.vars qk.1).contains i
          if qs = [] ∨ vs = [i] then none else
            (try_ (quotient i (qs.foldl (fun a qk => PP.mul a qk.1) PP.one) p) st).map fun w =>
              (polyE at_ w, prodE 1 (E (qs.map fun qk => (qk.1, 1))))
      | _ => []
    let cofactors (t : Cond × Prod × Prod) : List (Expr × Expr) :=
      if t.1.2 then [] else match t.2.1.2.partition fun pk => (sg N (polyE at_ pk.1)).1.ne with
        | (others, [(p, k)]) => (partner p).map fun wv =>
            (prodE t.2.2.1 (E t.2.2.2 ++ [(wv.1, k)]), prodE t.2.1.1 (E others ++ [(wv.2, k)]))
        | _ => []
    (facts ++ points, m.reduceOption.map fun t => (t.1, forms t, cofactors t))

end Suggest

/-- Does `F′ = f` hold wherever `f` is defined, and `F` with it? -/
def holds (f : Expr) (l : List Expr) (pos : List Expr) (fuel : ℕ) : Bool :=
  let e := l.foldr add (pos.foldr (fun p e => add (root p 1) e) (const 0))
  let S := Suggest.make f e
  let N := known f fuel S.1
  implied f fuel N (fun s => ((S.2.find? (·.1 = s)).map (·.2)).getD ([], [])) e

theorem holds_sound {f : Expr} {l pos : List Expr} {fuel : ℕ} (h : holds f l pos fuel = true) {x : ℝ} (hf : Good f x) :
    (∀ e ∈ l, Good e x) ∧ PosOK { pos := pos } x := by
  have := good_of_implied h hf
  clear h
  have key : ∀ l : List Expr, Good (l.foldr add (pos.foldr (fun p e => add (root p 1) e) (const 0))) x →
      (∀ e ∈ l, Good e x) ∧ Good (pos.foldr (fun p e => add (root p 1) e) (const 0)) x := by
    intro l
    induction l with
    | nil => exact fun h => ⟨by simp, h⟩
    | cons a l ih => exact fun h => ⟨by simpa using ⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩
  obtain ⟨h1, h2⟩ := key l this
  refine ⟨h1, ?_⟩
  clear this key h1
  unfold PosOK
  simp only
  induction pos with
  | nil => simp
  | cons p pos ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    exacts [⟨h2.1.1, h2.1.2.1⟩, ih h2.2 e he]

end Exact

/-- `artanh (2 a b / (a ^ 2 + b ^ 2))` for `log |b + a| - log |b - a|`. For `b ≠ 0` this is `2 artanh (a / b)`. -/
def oneArtanh : Expr → Expr
  | add (log (add b a)) (neg (log (add d (neg c)))) =>
    if a = c ∧ b = d then fn .artanh (div (mul (const 2) (mul a b)) (add (pow a 2) (pow b 2))) else add (log (add b a)) (neg (log (add d (neg c))))
  | add a b => add (oneArtanh a) (oneArtanh b)
  | mul a b => mul (oneArtanh a) (oneArtanh b)
  | div a b => div (oneArtanh a) b
  | neg a => neg (oneArtanh a)
  | pow a n => pow (oneArtanh a) n
  | e => e

theorem artanh_of_logs {a b : ℝ} (h : b + a ≠ 0) (h' : b - a ≠ 0) :
    a ^ 2 + b ^ 2 ≠ 0 ∧ Fn.artanh.Dom (2 * (a * b) / (a ^ 2 + b ^ 2)) ∧
      Fn.artanh.val (2 * (a * b) / (a ^ 2 + b ^ 2)) = Real.log (b + a) - Real.log (b - a) := by
  have h1 : 0 < (b + a) ^ 2 + (b - a) ^ 2 := by positivity
  have h2 : a ^ 2 + b ^ 2 ≠ 0 := by nlinarith
  obtain ⟨k1, k2⟩ := Short.artanh_quot (pow_ne_zero 2 h) (pow_ne_zero 2 h') h1.ne'
  rw [show ((b + a) ^ 2 - (b - a) ^ 2) / ((b + a) ^ 2 + (b - a) ^ 2) = 2 * (a * b) / (a ^ 2 + b ^ 2) by
    rw [div_eq_div_iff h1.ne' h2]; ring] at k1 k2
  refine ⟨h2, k1, ?_⟩
  simp only [Fn.val]
  rw [k2, ← div_pow, Real.log_pow, Real.log_div h h']; push_cast; ring

/-- **One `artanh` holds wherever the two logs hold**, with the same value. -/
theorem is_oneArtanh {x y : ℝ} {e : Expr} (h : Is x e y) : Is x (oneArtanh e) y := by
  obtain ⟨h, rfl⟩ := h
  fun_induction oneArtanh e with
  | case1 b a c d hc =>
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨⟨⟨hb, ha⟩, h1⟩, ⟨_, h2⟩⟩ := h
    simp only [eval, ← sub_eq_add_neg] at h1 h2
    obtain ⟨k1, k2, k3⟩ := artanh_of_logs h1 h2
    exact ⟨⟨⟨⟨trivial, ha, hb⟩, ⟨ha, hb⟩, k1⟩, k2⟩, by simpa only [eval, ← sub_eq_add_neg, Rat.cast_ofNat] using k3⟩
  | case2 => exact ⟨h, rfl⟩
  | case3 a b _ iha ihb => exact ⟨⟨(iha h.1).1, (ihb h.2).1⟩, by rw [eval, eval, (iha h.1).2, (ihb h.2).2]⟩
  | case4 a b iha ihb => exact ⟨⟨(iha h.1).1, (ihb h.2).1⟩, by rw [eval, eval, (iha h.1).2, (ihb h.2).2]⟩
  | case5 a b iha => exact ⟨⟨(iha h.1).1, h.2⟩, by rw [eval, eval, (iha h.1).2]⟩
  | case6 a iha => exact ⟨(iha h).1, by rw [eval, eval, (iha h).2]⟩
  | case7 a n iha => exact ⟨(iha h).1, by rw [eval, eval, (iha h).2]⟩
  | case8 => exact ⟨h, rfl⟩

/-- For `log |a| - log |b|`: `p a + q b` is a number, or `a + b` or `a - b` is positive by its terms. There are such `p` and `q` for linear polynomials
with rational slopes, and for `b ± a` where the sign of `b` can be seen. -/
def scale? (a b : Expr) : Option (ℚ × ℚ) :=
  let N := Exact.conds a
  match (do
      let a ← Short.read a
      let b ← Short.read b
      let at_ ← Short.look
      let deg (p : Poly) : ℕ := p.foldl (fun d t => max d (t.2.zipIdx.map fun ei => if (at_ ei.2).hasVar then ei.1 else 0).sum) 0
      let top (p : Poly) : Poly := p.filter fun t => deg [t] = deg p
      if a.2 ≠ PP.one ∨ b.2 ≠ PP.one then return none
      let visible : Option (ℚ × ℚ) := [1, -1].findSome? fun q =>
        let d := PP.add a.1 (PP.smul q b.1)
        let k := PP.content d
        if deg d ≠ 0 && (Exact.sg N (polyE at_ d)).1.pos then some (1 / k, q / k) else none
      let some r := (← fdiv (Frac.ofPoly (top a.1)) (Frac.ofPoly (top b.1))).rat? | return visible
      let d := PP.sub a.1 (PP.smul r b.1)
      let k := PP.content (d ++ PP.add a.1 (PP.smul r b.1))
      return if deg d = 0 ∧ 0 < deg a.1 then some (1 / k, -r / k) else visible : M (Option (ℚ × ℚ))).run
      { atoms := #[var], rels := #[none] } with
  | .ok (r, _) => r
  | .error _ => none

/-- `artanh ((p a - q b) / (p a + q b))` for `log |a| - log |b|`, with the numbers of `scale?`, up to a constant; `oneArtanh` where there are none, or
where a constant is not enough. -/
def scaled : Expr → Expr
  | add (log a) (neg (log b)) => match scale? a b with
    | some (p, q) => if p = 0 ∨ q = 0 then oneArtanh (add (log a) (neg (log b))) else
        mul (const 2) (fn .artanh (div (add (mul (const p) a) (mul (const (-q)) b)) (add (mul (const p) a) (mul (const q) b))))
    | none => oneArtanh (add (log a) (neg (log b)))
  | add a b => add (scaled a) (scaled b)
  | neg a => neg (scaled a)
  | mul a b => if a.hasVar then oneArtanh (mul a b) else mul a (scaled b)
  | e => oneArtanh e

/-- The denominators in `scaled e`. -/
def scaledDens : Expr → List Expr
  | add (log a) (neg (log b)) => match scale? a b with
    | some (p, q) => [div (const 1) (add (mul (const p) a) (mul (const q) b))]
    | none => []
  | add a b => scaledDens a ++ scaledDens b
  | neg a => scaledDens a
  | mul a b => if a.hasVar then [] else scaledDens b
  | _ => []

/-- A constant factor in one of two logs: `log |a| - log |b|` is an `artanh`, up to a constant, wherever `p a + q b ≠ 0`. With `q = - p` this is
`artanh (1 / u)` for `artanh u`. -/
theorem artanh_scaled {a b p q : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hd : p * a + q * b ≠ 0) :
    Fn.artanh.Dom ((p * a + -q * b) / (p * a + q * b)) ∧
      2 * Fn.artanh.val ((p * a + -q * b) / (p * a + q * b)) = Real.log a - Real.log b + (Real.log p - Real.log q) := by
  obtain ⟨k1, k2⟩ := Short.artanh_quot (mul_ne_zero hp ha) (mul_ne_zero hq hb) hd
  rw [show p * a + -q * b = p * a - q * b by ring]
  refine ⟨k1, ?_⟩
  simp only [Fn.val]
  rw [k2, Real.log_div (mul_ne_zero hp ha) (mul_ne_zero hq hb), Real.log_mul hp ha, Real.log_mul hq hb]; ring

/-- **One `artanh` for two logs, up to a constant**, wherever the logs hold and the denominators are not zero. -/
theorem is_scaled (e : Expr) : ∃ k : ℝ, ∀ x, Good e x → (∀ d ∈ scaledDens e, Good d x) → Is x (scaled e) (eval e x + k) := by
  have one (e : Expr) : ∃ k : ℝ, ∀ x, Good e x → Is x (oneArtanh e) (eval e x + k) := ⟨0, fun x h => by rw [add_zero]; exact is_oneArtanh ⟨h, rfl⟩⟩
  fun_induction scaled e with
  | case1 a b p q hs h => exact (one _).imp fun _ h x hx _ => h x hx
  | case2 a b p q hs h =>
    push Not at h
    refine ⟨Real.log p - Real.log q, fun x hx hd => ?_⟩
    have hd := hd (div (const 1) (add (mul (const p) a) (mul (const q) b))) (by simp [scaledDens, hs])
    obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := hx
    have hp : ((p : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h.1
    have hq : ((q : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h.2
    obtain ⟨k1, k2⟩ := artanh_scaled ha' hb' hp hq hd.2.2
    refine ⟨⟨trivial, ⟨⟨⟨trivial, ha⟩, trivial, hb⟩, hd.2.1, hd.2.2⟩, by simpa only [eval, Rat.cast_neg] using k1⟩, ?_⟩
    simpa only [eval, Rat.cast_neg, Rat.cast_ofNat, sub_eq_add_neg] using k2
  | case3 a b hs => exact (one _).imp fun _ h x hx _ => h x hx
  | case4 a b hab iha ihb =>
    obtain ⟨k, hk⟩ := iha
    obtain ⟨l, hl⟩ := ihb
    refine ⟨k + l, fun x hx hd => ?_⟩
    have hd' : ∀ d ∈ scaledDens a ++ scaledDens b, Good d x := by
      intro d hm; refine hd d ?_
      rw [scaledDens]; exacts [hm, hab]
    obtain ⟨h1, h2⟩ := hk x hx.1 fun d hm => hd' d (List.mem_append_left _ hm)
    obtain ⟨h3, h4⟩ := hl x hx.2 fun d hm => hd' d (List.mem_append_right _ hm)
    exact ⟨⟨h1, h3⟩, by rw [eval, eval, h2, h4]; ring⟩
  | case5 a ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨-k, fun x hx hd => ?_⟩
    obtain ⟨h1, h2⟩ := hk x hx hd
    exact ⟨h1, by rw [eval, eval, h2]; ring⟩
  | case6 a b h => exact (one _).imp fun _ h x hx _ => h x hx
  | case7 a b h ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨eval a 0 * k, fun x hx hd => ?_⟩
    obtain ⟨h1, h2⟩ := hk x hx.2 (by simpa [scaledDens, h] using hd)
    exact ⟨⟨hx.1, h1⟩, by rw [eval, eval, h2, mul_add, (eval_const_expr (by simpa using h) x 0).1]⟩
  | case8 e => exact (one _).imp fun _ h x hx _ => h x hx

/-- An answer with one `artanh` for two logs, from the answer with the logs. -/
def Answer.oneArtanh? {f : Expr} (a : Answer f) : Option (Answer f) :=
  Answer.mk? a.pts (order (scaled a.F)) a.pos (a.F :: scaledDens a.F ++ a.dom) fun x hP hd _ hf => by
    have h1 : Good a.F x := hd _ List.mem_cons_self
    have h2 : ∀ d ∈ scaledDens a.F, Good d x := fun d hm => hd d (List.mem_append_left _ (List.mem_cons_of_mem _ hm))
    obtain ⟨k, hk⟩ := is_scaled a.F
    refine ((a.correct x hP (fun e he => hd e (List.mem_append_right _ he)) h1 hf).add_const k).congr_of_eventuallyEq ?_
    have : ∀ᶠ y in nhds x, ∀ d ∈ scaledDens a.F, Good d y := 
      (Filter.eventually_all_finite (scaledDens a.F).finite_toSet).2 fun d hm => eventually_good d (h2 d hm)
    filter_upwards [eventually_good a.F h1, this] with y h3 h4 using (hk y h3 h4).order.2

/-- **Exact intervals**: `F′ = f` at every real point where `f` is defined. An answer from `Answer.oneArtanh?` is exact if the one with the logs is, and
the denominators are not zero. -/
def Answer.exact {f : Expr} (a : Answer f) (fuel : ℕ := 12) : Bool :=
  if a.dom.any fun e => a.F = order (scaled e) && (scaledDens e).all a.dom.contains then Exact.holds f a.dom a.pos fuel else
    Exact.holds f (a.F :: a.dom) a.pos fuel

theorem Answer.hasDerivAt_of_exact {f : Expr} (a : Answer f) {fuel : ℕ} (h : a.exact fuel = true) {x : ℝ} (hf : Good f x) :
    HasDerivAt (fun y => eval a.F y) (eval f x) x := by
  unfold exact at h
  split_ifs at h with h0
  · obtain ⟨h1, h2⟩ := Exact.holds_sound h hf
    obtain ⟨e, he, hF⟩ := List.any_eq_true.1 h0
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at hF
    obtain ⟨k, hk⟩ := is_scaled e
    exact a.correct x h2 h1 (hF.1 ▸ (hk x (h1 e he) fun d hd => h1 d (hF.2 d hd)).order.1) hf
  · obtain ⟨h1, h2⟩ := Exact.holds_sound h hf
    exact a.correct x h2 (fun e he => h1 e (List.mem_cons_of_mem _ he)) (h1 _ List.mem_cons_self) hf

/-- The conditions that `exact` does not find, for the tests. -/
def Answer.missing {f : Expr} (a : Answer f) (fuel : ℕ := 12) : List Exact.Cond :=
  let e := (a.F :: a.dom).foldr add (a.pos.foldr (fun p e => add (root p 1) e) (const 0))
  let S := Exact.Suggest.make f e
  let N := Exact.known f fuel S.1
  (Exact.conds e).dedup.filter fun s => !Exact.shows N (atoms f) fuel (fun s => ((S.2.find? (·.1 = s)).map (·.2)).getD ([], [])) s

/-- `u`, or `1 / u` with `turn`, as numerator and denominator over the table, and as one fraction in factors. A square root of a constant goes from the
denominator to the numerator where that is shorter: `√2 y` for `2 y / √2`. -/
def ratio (u : Expr) (turn : Bool := false) : Option (Expr × Expr × Expr) :=
  match (do
      let v ← Short.read u
      let v : Frac := if turn then (v.2, v.1) else v
      let at_ ← Short.look
      let P (p : Poly) : Expr := let f := Exact.Suggest.factorOver at_ p
        Exact.Suggest.prodE f.1 (f.2.map fun qk => (polyE at_ qk.1, qk.2))
      let out (e : Poly → Expr) (w : Frac) : Expr × Expr × Expr := (e w.1, e w.2, if w.2 = PP.one then polyE at_ w.1 else div (P w.1) (P w.2))
      let len (e : Expr × Expr × Expr) : ℕ := Short.size (order (div e.1 e.2.1))
      ((PP.vars [(1, PP.monoContent v.2)]).filter fun i => !(at_ i).hasVar).foldlM (fun e i => do
        match ← Short.try_ (Short.timesRoot i v) with
        | some (w, _) => let e' := out P w; return if len e' < len e then e' else e
        | none => return e) (out (polyE at_) v) : M (Expr × Expr × Expr)).run
      { atoms := #[var], rels := #[none] } with
  | .ok (e, _) => some e
  | .error _ => none

/-- `g` at every function under sums, products, quotients and powers. -/
def atFns (g : Fn → Expr → Expr) : Expr → Expr
  | fn f u => g f u
  | add a b => add (atFns g a) (atFns g b)
  | mul a b => mul (atFns g a) (atFns g b)
  | div a b => div (atFns g a) (atFns g b)
  | neg a => neg (atFns g a)
  | pow a n => pow (atFns g a) n
  | e => e

/-- `artanh (1 / u)` for `artanh u` and `-arctan (1 / u)` for `arctan u` where `t` finds a pole of `u`: the derivatives are the same. -/
def turned (t : Expr → Bool) : Expr → Expr := atFns fun f u =>
  if (f ≠ .artanh && f ≠ .arctan) || t (fn f u) then fn f u else match f, ratio u true with
    | .artanh, some (a, b, _) => fn .artanh (div a b)
    | .arctan, some (a, b, _) => neg (fn .arctan (div a b))
    | _, _ => fn f u

/-- One fraction for every part in which `t` finds a pole: `cos u / (sin u + 2 cos u)` for `1 / (tan u + 2)`. -/
def cleared (t : Expr → Bool) (e : Expr) : Expr := if t e then e else match e with
  | add a b => add (cleared t a) (cleared t b)
  | neg a => neg (cleared t a)
  | log u => log (one u)
  | fn f u => fn f (one u)
  | mul (const c) a => mul (const c) (cleared t a)
  | e => one e
where
  one (u : Expr) : Expr := ((ratio u).map (·.2.2)).getD u

/-- `arctan u`, or with `h` `artanh u`, without a pole of the argument, where `u` is `(r + s t) / (p + q t)` for `t = tan (w / 2)`: `w / 2` plus an arctangent, or half
an `artanh`, whose denominator is positive (`TanHalf.lean`). -/
def smooth? (h : Bool) (u : Expr) : Option Expr :=
  let run : M (Option Expr) := do
    let v ← Short.read u
    let at_ ← Short.look
    match ((PP.vars v.1 ++ PP.vars v.2).filterMap fun i => match at_ i with
      | fn .sin a | fn .cos a => some a
      | a => if a.hasVar then some var else none).dedup with
    | [a] =>
      if a = var ∧ (PP.vars v.1 ++ PP.vars v.2).any (at_ · = var) then return none
      let i ← atomIdx (fn .sin a)
      let S := Poly.atom i
      let j ← atomIdx (fn .cos a) (some (2, PP.sub PP.one (PP.mul S S), PP.one))
      let (i, j, w, g) ← Short.maxTrig 3 i j a v
      let t ← Short.push (div (fn .sin w) (fn .cos w))
      let T := Poly.atom t
      let T2 := PP.mul T T
      let d := PP.add PP.one T2
      let g ← Short.substF [(i, (PP.smul 2 T, d)), (j, (PP.sub PP.one T2, d))] g
      let co (l : Poly) : Option (Frac × Frac) := match PP.coeffs t l with
        | [a] => some (Frac.ofPoly a, fzero)
        | [a, b] => some (Frac.ofPoly a, Frac.ofPoly b)
        | _ => none
      match co g.1, co g.2 with
      | some (r, s), some (p, q) =>
        if (PP.vars g.1 ++ PP.vars g.2).any fun k => k ≠ t && (at_ k).hasVar then return none
        let D ← fsub (← fmul p s) (← fmul q r)
        let up := h || 0 < evalF 1 (← toE D)
        let (D, r, s) := if up then (D, r, s) else (Frac.neg D, Frac.neg r, Frac.neg s)
        let [pp, qq, rr, ss] ← [p, q, r, s].mapM fun a => fmul a a | return none
        let x := Frac.ofPoly (Poly.atom i)
        let y := Frac.ofPoly (Poly.atom j)
        if h then
          -- `(p + q t) ^ 2 - (r + s t) ^ 2` is `a + b cos w + c sin w` up to `2 cos (w / 2) ^ 2`
          let a ← fsub (← fadd pp qq) (← fadd rr ss)
          let b ← fsub (← fadd pp ss) (← fadd qq rr)
          let c := Frac.smul 2 (← fsub (← fmul p q) (← fmul r s))
          let d ← fadd (← fadd (← fmul b b) (← fmul c c)) (← fmul a (← fadd (← fmul b y) (← fmul c x)))
          let n ← fmul (Frac.smul 2 D) (← fsub (← fmul b x) (← fmul c y))
          return some (mul (const (1 / 2)) (fn .artanh (← toE (← fdiv n d))))
        let N ← fadd (← fadd (← fadd pp qq) (← fadd rr ss)) (Frac.smul 2 D)
        let C ← fsub (← fadd pp rr) (← fadd qq ss)
        let S := Frac.smul 2 (← fadd (← fmul p q) (← fmul r s))
        let e ← fdiv (← fsub (← fmul S y) (← fmul C x)) (← fadd N (← fadd (← fmul C y) (← fmul S x)))
        let e := add (mul (const (1 / 2)) w) (fn .arctan (← toE e))
        return some (if up then e else neg e)
      | _, _ => return none
    | _ => return none
  match run.run { atoms := #[var], rels := #[none] } with
  | .ok (e, _) => e
  | .error _ => none

/-- `smooth?` for each `arctan` and `artanh` where `t` finds a pole. -/
def smooth (t : Expr → Bool) : Expr → Expr := atFns fun f u =>
  if (f ≠ .arctan && f ≠ .artanh) || t u then fn f u else (smooth? (f = .artanh) u).getD (fn f u)

/-- `artanh (1 / u)` for `artanh u` where `t` finds a pole of `u` itself. -/
def turnedPole (t : Expr → Bool) : Expr → Expr := atFns fun f u =>
  if f ≠ .artanh || t u then fn f u else match ratio u true with
    | some (a, b, _) => fn .artanh (div a b)
    | none => fn f u

/-- `artanh u` as two logs where `t` finds a pole of `u` or `u = ± 1`, for `Answer.oneArtanh?`. -/
def twoLogs (t : Expr → Bool) : Expr → Expr := atFns fun f u =>
  if f ≠ .artanh || t (fn f u) then fn f u else match ratio u with
    | some (a, b, _) => mul (const (1 / 2)) (add (log (add b a)) (neg (log (add b (neg a)))))
    | none => fn f u

/-- Two logs with opposite coefficients, for which an `artanh` stands, in a sum or in a factor of one of its terms. -/
def logPair (e : Expr) : Bool :=
  let isLog (s : Expr × ℕ) : Bool := match s.1 with
    | log u => u.hasVar
    | _ => false
  let terms (e : Expr) : List Order.Term := (Order.sum (Order.terms e)).1
  let pair (l : List Order.Term) : Bool :=
    let l : List Order.Term := l.filterMap fun t => match t.num.filter isLog with
      | [(_, 1)] => some { t with num := t.num.filter (!isLog ·) }
      | _ => none
    l.any fun s => l.any fun t => s.c = -t.c ∧ s.num = t.num ∧ s.den = t.den
  pair (terms e) || (terms e).any fun t => t.num.any fun s => match s.1 with
    | add _ _ => pair (terms s.1)
    | _ => false

/-- `order` with the roots of positive constants in the numerators, as in the printer's own forms: `√3 y / 3` for `y / √3`. -/
def orderUp (e : Expr) : Expr := order <| Order.sumE <| (Order.sum (Order.terms e)).1.map fun t => t.den.foldl (fun t s => match s with
  | (root (const q) n, k) => if 0 < q ∧ k < n then { c := t.c / q, num := (root (const q) n, n - k) :: t.num, den := t.den } else { t with den := s :: t.den }
  | _ => { t with den := s :: t.den }) { t with den := [] }

/-- The forms for real printing: the shortest one; then those with the roots of `f` alone, the forms `given`, and each of them with a repair where a
condition is missing: one fraction, `turned`, `smooth`, or an `artanh` that is defined wherever the two logs are (`is_scaled`, `is_oneArtanh`); then the
forms `given` as they stand, with the same repairs. -/
def Answer.candidates (f : Expr) (A : CExpr) (given : List Expr) (fuel : ℕ) (c : Conv) : List (List (Thunk (Option (Answer f)))) :=
  let c := { c with upright := false }
  let make (F : Expr) : Option (Answer f) := (settings f F fuel []).bind fun g =>
    Answer.mk? c.pts F g.1.pos [] fun _ hP _ hF hf => hasDerivAt_of_checkWith g.2.1 hP hF hf
  let forms (l : List (Thunk (Option (Answer f)))) : List (Thunk (Option (Answer f))) := l.flatMap fun a =>
    let known : Thunk (List Exact.Cond) := Thunk.mk fun _ => (a.get.map (·.missing fuel)).getD []
    let changed (g : (Expr → Bool) → Expr → Expr) : Option Expr := a.get.bind fun a =>
      let F := g (fun u => !(Exact.conds u).any known.get.contains) a.F
      if F = a.F then none else some F
    let change (g : (Expr → Bool) → Expr → Expr) : Thunk (Option (Answer f)) := Thunk.mk fun _ => (changed g).bind fun F => make (orderUp F)
    let tanh (t : Expr → Bool) (u : Expr) : Bool := match u with
      | fn .arctan _ => true
      | _ => t u
    [change cleared, change turned, change fun t e => turned (tanh t) (smooth t e), change turnedPole,
      Thunk.mk fun _ => ((changed twoLogs).bind make).bind Answer.oneArtanh?]
  let own : List (Thunk (Option (Answer f))) := (Thunk.mk fun _ => (Answer.ofRealForm f A fuel c).toOption) ::
    [2, 3, 1].map fun own => Thunk.mk fun _ => (candidate f A false { c with own := own }).toOption.bind fun Fp => make Fp.1
  let given (g : Expr → Expr) : List (Thunk (Option (Answer f))) := given.map fun F => Thunk.mk fun _ => make (g F)
  [own.take 1, own.drop 1 ++ given orderUp ++ forms (own ++ given orderUp), given id ++ forms (given id)]

/-- The first form with exact intervals; the same form is not tried twice. -/
def Answer.firstExact {f : Expr} (fuel : ℕ) : List (Expr × List Expr × List Expr) → List (Thunk (Option (Answer f))) → Option (Answer f)
  | _, [] => none
  | seen, t :: l => match t.get with
    | none => firstExact fuel seen l
    | some a =>
      let key := (a.F, a.pos, a.dom)
      if seen.contains key then firstExact fuel seen l else if a.exact fuel then some a else firstExact fuel (key :: seen) l

/-- The forms with a pair of logs, or those without, the shortest first. -/
def Answer.byLength {f : Expr} (pairs : Bool) (l : List (Thunk (Option (Answer f)))) : List (Thunk (Option (Answer f))) :=
  let l := (l.filterMap Thunk.get).filterMap fun a => if logPair a.F = pairs then some (Short.size a.F, a) else none
  (l.mergeSort fun a b => a.1 ≤ b.1).map fun a => Thunk.pure (some a.2)

/-- For real printing: the shortest form if its intervals are exact, or else the shortest exact one of the others, without a pair of logs if there is one,
or else the first form; `true`: the intervals are exact. -/
def Answer.ofExact (f : Expr) (A : CExpr) (fuel : ℕ := 12) (c : Conv := {}) (given : List Expr := []) : Option (Answer f × Bool) :=
  let forms := candidates f A given fuel c
  let try_ (g : List (Thunk (Option (Answer f))) → List (Thunk (Option (Answer f)))) (l : List (Thunk (Option (Answer f)))) :=
    Thunk.mk fun _ => firstExact fuel [] (g l)
  match ((forms.take 1).map (try_ id) ++ (forms.drop 1).map (try_ (byLength false)) ++ (forms.drop 1).map (try_ (byLength true))).findSome? Thunk.get with
  | some a => some (a, a.exact fuel)
  | none => (forms.flatten.findSome? Thunk.get).map (·, false)

/-- Real printing: where the intervals are not exact, the conditions that do not follow from those of `f` are listed. -/
def Answer.printExact {f : Expr} (a : Answer f × Bool) (c : Conv := {}) (fuel : ℕ := 12) : String :=
  let c := { c with real := true }
  let l := if a.2 then [] else (a.1.missing fuel).map fun s =>
    toStr (Order.argE (Order.sum (Order.terms s.1)).1) c ++ if s.2 then " > 0" else " /= 0"
  printWith a.1.F [] c ++ if l = [] then "" else "  for " ++ ", ".intercalate l.dedup

theorem Answer.exact_of_ofExact {f : Expr} {A : CExpr} {fuel : ℕ} {c : Conv} {given : List Expr} {a : Answer f}
    (h : ofExact f A fuel c given = some (a, true)) {x : ℝ} (hf : Good f x) : HasDerivAt (fun y => eval a.F y) (eval f x) x := by
  unfold ofExact at h
  dsimp only at h
  split at h
  · obtain ⟨h1, h⟩ := Prod.mk.inj (Option.some.inj h); rw [h1] at h; exact a.hasDerivAt_of_exact h hf
  · obtain ⟨b, _, hb⟩ := Option.map_eq_some_iff.1 h
    cases hb

end AntiderivCheck
