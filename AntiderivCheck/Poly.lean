import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Sparse polynomials over ℚ in numbered atoms

A monomial is a list of exponents (entry `i` is the exponent of atom `i`); a polynomial is a list
of terms `(coefficient, monomial)`, with no invariant. `Poly.eval v p` evaluates under a valuation
`v : ℕ → K` of the atoms. Every operation comes with its evaluation lemma. Sorted polynomials, for which zero is the empty
list, are in `Frac.lean`.
-/

namespace AntiderivCheck

abbrev Mono := List ℕ

variable {K : Type*} [Field K]

namespace Mono

/-- `∏ i, v i ^ m[i]`. -/
noncomputable def eval : (ℕ → K) → Mono → K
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
  | k :: ks => let l := trim ks; if k = 0 ∧ l = [] then [] else k :: l

/-- The atom `i` alone. -/
def single : ℕ → Mono
  | 0 => [1]
  | i + 1 => 0 :: single i

/-- Lower the exponent of atom `i` by `q`, if it is at least `q`. -/
def lower : ℕ → ℕ → Mono → Option Mono
  | _, _, [] => none
  | 0, q, k :: ks => if q ≤ k then some ((k - q) :: ks) else none
  | i + 1, q, k :: ks => (lower i q ks).map (k :: ·)

theorem eval_mul (a b : Mono) (v : ℕ → K) : eval v (mul a b) = eval v a * eval v b := by
  induction a generalizing b v with
  | nil => simp [mul, eval]
  | cons x xs ih =>
    cases b with
    | nil => simp [mul, eval]
    | cons y ys => simp only [mul, eval, ih, pow_add]; ring

theorem eval_trim (m : Mono) (v : ℕ → K) : eval v (trim m) = eval v m := by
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

theorem eval_single (i : ℕ) (v : ℕ → K) : eval v (single i) = v i := by
  induction i generalizing v with
  | zero => simp [single, eval]
  | succ i ih => simp [single, eval, ih]

theorem eval_lower {i q : ℕ} {m m' : Mono} (h : lower i q m = some m') (v : ℕ → K) :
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

noncomputable def eval (v : ℕ → K) (p : Poly) : K :=
  (p.map fun t => (t.1 : K) * Mono.eval v t.2).sum

def const (c : ℚ) : Poly := [(c, [])]
def atom (i : ℕ) : Poly := [(1, Mono.single i)]
def add (p q : Poly) : Poly := p ++ q
def neg (p : Poly) : Poly := p.map fun t => (-t.1, t.2)
def mul (p q : Poly) : Poly := p.flatMap fun s => q.map fun t => (s.1 * t.1, Mono.mul s.2 t.2)
def pow (p : Poly) : ℕ → Poly
  | 0 => const 1
  | n + 1 => mul (pow p n) p

@[simp] theorem eval_nil (v : ℕ → K) : eval v [] = 0 := rfl
@[simp] theorem eval_cons (v : ℕ → K) (t : ℚ × Mono) (p : Poly) :
    eval v (t :: p) = t.1 * Mono.eval v t.2 + eval v p := by simp [eval]

@[simp] theorem eval_const (c : ℚ) (v : ℕ → K) : eval v (const c) = c := by
  simp [const, Mono.eval]

@[simp] theorem eval_atom (i : ℕ) (v : ℕ → K) : eval v (atom i) = v i := by
  simp [atom, Mono.eval_single]

@[simp] theorem eval_add (p q : Poly) (v : ℕ → K) : eval v (add p q) = eval v p + eval v q := by
  simp [add, eval]

@[simp] theorem eval_append (p q : Poly) (v : ℕ → K) : eval v (p ++ q) = eval v p + eval v q := by
  simp [eval]

@[simp] theorem eval_neg (p : Poly) (v : ℕ → K) : eval v (neg p) = -eval v p := by
  induction p with
  | nil => simp [neg]
  | cons t p ih => simp only [neg, List.map_cons, eval_cons] at *; rw [ih]; push_cast; ring

variable [CharZero K]

theorem eval_map_mul (s : ℚ × Mono) (q : Poly) (v : ℕ → K) :
    eval v (q.map fun t => (s.1 * t.1, Mono.mul s.2 t.2)) = s.1 * Mono.eval v s.2 * eval v q := by
  induction q with
  | nil => simp
  | cons t q ihq => simp only [List.map_cons, eval_cons, ihq, Mono.eval_mul]; push_cast; ring

@[simp] theorem eval_mul (p q : Poly) (v : ℕ → K) : eval v (mul p q) = eval v p * eval v q := by
  induction p with
  | nil => simp [mul]
  | cons s p ih =>
    simp only [mul, List.flatMap_cons] at *
    rw [eval_append, eval_map_mul, ih, eval_cons]
    ring

@[simp] theorem eval_pow (p : Poly) (n : ℕ) (v : ℕ → K) : eval v (pow p n) = eval v p ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, ih, pow_succ]

end Poly

end AntiderivCheck
