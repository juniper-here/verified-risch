import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Sparse polynomials over ℚ in numbered atoms

A monomial is a list of exponents (entry `i` is the exponent of atom `i`); a polynomial is a list
of terms `(coefficient, monomial)`, with no invariant. `Poly.eval v p` evaluates under a valuation
`v : ℕ → ℝ` of the atoms. Every operation comes with its evaluation lemma, so `Poly.isZero p`
implies `Poly.eval v p = 0` for every `v`. Completeness is not claimed: `isZero` only finds
cancellation between equal monomials.
-/

namespace VerifiedRisch.Check

abbrev Mono := List ℕ

namespace Mono

/-- `∏ i, v i ^ m[i]`. -/
noncomputable def eval : (ℕ → ℝ) → Mono → ℝ
  | _, [] => 1
  | v, k :: ks => v 0 ^ k * eval (fun i => v (i + 1)) ks

/-- Monomial product: add exponents. -/
def mul : Mono → Mono → Mono
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: mul xs ys

/-- Drop trailing zero exponents, so that equal monomials are equal lists. -/
def trim : Mono → Mono
  | [] => []
  | k :: ks => if k = 0 ∧ trim ks = [] then [] else k :: trim ks

/-- The atom `i` alone. -/
def single : ℕ → Mono
  | 0 => [1]
  | i + 1 => 0 :: single i

/-- Lower the exponent of atom `i` by `q`, if it is at least `q`. -/
def lower : ℕ → ℕ → Mono → Option Mono
  | _, _, [] => none
  | 0, q, k :: ks => if q ≤ k then some ((k - q) :: ks) else none
  | i + 1, q, k :: ks => (lower i q ks).map (k :: ·)

theorem eval_mul (a b : Mono) (v : ℕ → ℝ) : eval v (mul a b) = eval v a * eval v b := by
  induction a generalizing b v with
  | nil => simp [mul, eval]
  | cons x xs ih =>
    cases b with
    | nil => simp [mul, eval]
    | cons y ys => simp only [mul, eval, ih, pow_add]; ring

theorem eval_trim (m : Mono) (v : ℕ → ℝ) : eval v (trim m) = eval v m := by
  induction m generalizing v with
  | nil => rfl
  | cons k ks ih =>
    simp only [trim]
    split_ifs with h
    · obtain ⟨rfl, h2⟩ := h
      have := ih (fun i => v (i + 1))
      rw [h2] at this
      simp [eval, ← this]
    · simp [eval, ih]

theorem eval_single (i : ℕ) (v : ℕ → ℝ) : eval v (single i) = v i := by
  induction i generalizing v with
  | zero => simp [single, eval]
  | succ i ih => simp [single, eval, ih]

theorem eval_lower {i q : ℕ} {m m' : Mono} (h : lower i q m = some m') (v : ℕ → ℝ) :
    eval v m = v i ^ q * eval v m' := by
  induction i generalizing m m' v with
  | zero =>
    cases m with
    | nil => simp [lower] at h
    | cons k ks =>
      simp only [lower] at h
      split_ifs at h with hk
      cases h
      simp only [eval]
      rw [← Nat.add_sub_cancel' hk, pow_add, Nat.add_sub_cancel_left]
      ring
  | succ i ih =>
    cases m with
    | nil => simp [lower] at h
    | cons k ks =>
      simp only [lower, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      simp only [eval, ih ht]
      ring

end Mono

abbrev Poly := List (ℚ × Mono)

namespace Poly

noncomputable def eval (v : ℕ → ℝ) (p : Poly) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * Mono.eval v t.2).sum

def const (c : ℚ) : Poly := [(c, [])]
def atom (i : ℕ) : Poly := [(1, Mono.single i)]
def add (p q : Poly) : Poly := p ++ q
def neg (p : Poly) : Poly := p.map fun t => (-t.1, t.2)
def mul (p q : Poly) : Poly := p.flatMap fun s => q.map fun t => (s.1 * t.1, Mono.mul s.2 t.2)
def pow (p : Poly) : ℕ → Poly
  | 0 => const 1
  | n + 1 => mul (pow p n) p

/-- Add one term, merging it with a term of the same monomial. -/
def ins (t : ℚ × Mono) : Poly → Poly
  | [] => [t]
  | s :: ss => if s.2 = t.2 then (s.1 + t.1, s.2) :: ss else s :: ins t ss

/-- Collect like terms. -/
def normalize (p : Poly) : Poly := p.foldr (fun t acc => ins (t.1, Mono.trim t.2) acc) []

/-- A sufficient test for being zero. -/
def isZero (p : Poly) : Bool := (normalize p).all fun t => t.1 == 0

@[simp] theorem eval_nil (v : ℕ → ℝ) : eval v [] = 0 := rfl
@[simp] theorem eval_cons (v : ℕ → ℝ) (t : ℚ × Mono) (p : Poly) :
    eval v (t :: p) = t.1 * Mono.eval v t.2 + eval v p := by simp [eval]

@[simp] theorem eval_const (c : ℚ) (v : ℕ → ℝ) : eval v (const c) = c := by
  simp [const, Mono.eval]

@[simp] theorem eval_atom (i : ℕ) (v : ℕ → ℝ) : eval v (atom i) = v i := by
  simp [atom, Mono.eval_single]

@[simp] theorem eval_add (p q : Poly) (v : ℕ → ℝ) : eval v (add p q) = eval v p + eval v q := by
  simp [add, eval]

@[simp] theorem eval_neg (p : Poly) (v : ℕ → ℝ) : eval v (neg p) = -eval v p := by
  induction p with
  | nil => simp [neg]
  | cons t p ih => simp only [neg, List.map_cons, eval_cons] at *; rw [ih]; push_cast; ring

theorem eval_map_mul (s : ℚ × Mono) (q : Poly) (v : ℕ → ℝ) :
    eval v (q.map fun t => (s.1 * t.1, Mono.mul s.2 t.2)) = s.1 * Mono.eval v s.2 * eval v q := by
  induction q with
  | nil => simp
  | cons t q ihq => simp only [List.map_cons, eval_cons, ihq, Mono.eval_mul]; push_cast; ring

@[simp] theorem eval_append (p q : Poly) (v : ℕ → ℝ) : eval v (p ++ q) = eval v p + eval v q := by
  simp [eval]

@[simp] theorem eval_mul (p q : Poly) (v : ℕ → ℝ) : eval v (mul p q) = eval v p * eval v q := by
  induction p with
  | nil => simp [mul]
  | cons s p ih =>
    simp only [mul, List.flatMap_cons] at *
    rw [eval_append, eval_map_mul, ih, eval_cons]
    ring

@[simp] theorem eval_pow (p : Poly) (n : ℕ) (v : ℕ → ℝ) : eval v (pow p n) = eval v p ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, ih, pow_succ]

theorem eval_ins (t : ℚ × Mono) (p : Poly) (v : ℕ → ℝ) :
    eval v (ins t p) = t.1 * Mono.eval v t.2 + eval v p := by
  induction p with
  | nil => simp [ins]
  | cons s p ih =>
    simp only [ins]
    split_ifs with h
    · simp only [eval_cons, h]; push_cast; ring
    · simp only [eval_cons, ih]; ring

@[simp] theorem eval_normalize (p : Poly) (v : ℕ → ℝ) : eval v (normalize p) = eval v p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [normalize, List.foldr_cons] at *
    rw [eval_ins, ih, Mono.eval_trim, eval_cons]

theorem eval_eq_zero_of_all {r : Poly} (h : (r.all fun t => t.1 == 0) = true) (v : ℕ → ℝ) :
    eval v r = 0 := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2]

theorem eval_eq_zero_of_isZero {p : Poly} (h : isZero p = true) (v : ℕ → ℝ) : eval v p = 0 := by
  rw [← eval_normalize]
  exact eval_eq_zero_of_all h v

end Poly

end VerifiedRisch.Check
