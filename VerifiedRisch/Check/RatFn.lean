import VerifiedRisch.Check.Expr
import VerifiedRisch.Check.Poly

/-!
# Expressions as quotients of polynomials in their atoms

Given a table `A` of atoms (the variable, `exp`, `log` and root subterms), `toRF A e` writes `e`
as `n / d` with `n d : Poly` over the atom numbers. `val A x` evaluates atom `i` as `A[i]` at `x`.
`eval_toRF` says that, wherever `e` is good, `d` does not vanish and `e = n / d`.
-/

namespace VerifiedRisch.Check

open Expr

/-- Position of an atom in the table. -/
def idx : List Expr → Expr → Option ℕ
  | [], _ => none
  | b :: bs, a => if b = a then some 0 else (idx bs a).map (· + 1)

theorem getD_of_idx {A : List Expr} {a : Expr} {i : ℕ} (h : idx A a = some i) (d : Expr) :
    A.getD i d = a := by
  induction A generalizing i with
  | nil => simp [idx] at h
  | cons b bs ih =>
    simp only [idx] at h
    split_ifs at h with hb
    · cases h; simp [hb]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      simpa using ih hj

/-- The valuation of the atoms at `x`. -/
noncomputable def val (A : List Expr) (x : ℝ) (i : ℕ) : ℝ := eval (A.getD i (const 0)) x

/-- Combine two optional quotients. -/
def lift2 (f : Poly × Poly → Poly × Poly → Poly × Poly) :
    Option (Poly × Poly) → Option (Poly × Poly) → Option (Poly × Poly)
  | some p, some q => some (f p q)
  | _, _ => none

theorem lift2_eq_some {f a b r} (h : lift2 f a b = some r) :
    ∃ p q, a = some p ∧ b = some q ∧ r = f p q := by
  cases a <;> cases b <;> simp [lift2] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

/-- An atom as a quotient. -/
def atomRF (A : List Expr) (a : Expr) : Option (Poly × Poly) :=
  (idx A a).map fun i => (Poly.atom i, Poly.const 1)

/-- `e` as numerator and denominator over the atom table `A`. -/
def toRF (A : List Expr) : Expr → Option (Poly × Poly)
  | const c => some (Poly.const c, Poly.const 1)
  | var => atomRF A var
  | add a b => lift2 (fun p q => (Poly.add (Poly.mul p.1 q.2) (Poly.mul q.1 p.2),
      Poly.mul p.2 q.2)) (toRF A a) (toRF A b)
  | mul a b => lift2 (fun p q => (Poly.mul p.1 q.1, Poly.mul p.2 q.2)) (toRF A a) (toRF A b)
  | neg a => (toRF A a).map fun p => (Poly.neg p.1, p.2)
  | div a b => lift2 (fun p q => (Poly.mul p.1 q.2, Poly.mul p.2 q.1)) (toRF A a) (toRF A b)
  | pow a n => (toRF A a).map fun p => (Poly.pow p.1 n, Poly.pow p.2 n)
  | exp a => atomRF A (exp a)
  | log a => atomRF A (log a)
  | root a q => atomRF A (root a q)

theorem eval_atomRF {A : List Expr} {a : Expr} {r : Poly × Poly} (h : atomRF A a = some r)
    (x : ℝ) : Poly.eval (val A x) r.2 ≠ 0 ∧ eval a x = Poly.eval (val A x) r.1 / Poly.eval (val A x) r.2 := by
  simp only [atomRF, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨by simp, ?_⟩
  simp only [Poly.eval_atom, Poly.eval_const, Rat.cast_one, div_one, val, getD_of_idx hi]

/-- Soundness of `toRF`. -/
theorem eval_toRF {A : List Expr} (e : Expr) {r : Poly × Poly} (x : ℝ) (he : Good e x)
    (h : toRF A e = some r) : Poly.eval (val A x) r.2 ≠ 0 ∧
      eval e x = Poly.eval (val A x) r.1 / Poly.eval (val A x) r.2 := by
  induction e generalizing r with
  | const c => cases h; simp [eval]
  | var => exact eval_atomRF h x
  | exp a _ => exact eval_atomRF h x
  | log a _ => exact eval_atomRF h x
  | root a q _ => exact eval_atomRF h x
  | add a b iha ihb =>
    obtain ⟨p, q, hp, hq, rfl⟩ := lift2_eq_some h
    obtain ⟨hp1, hp2⟩ := iha he.1 hp
    obtain ⟨hq1, hq2⟩ := ihb he.2 hq
    refine ⟨by simp [hp1, hq1], ?_⟩
    simp only [eval, hp2, hq2, Poly.eval_add, Poly.eval_mul]
    field_simp
  | mul a b iha ihb =>
    obtain ⟨p, q, hp, hq, rfl⟩ := lift2_eq_some h
    obtain ⟨hp1, hp2⟩ := iha he.1 hp
    obtain ⟨hq1, hq2⟩ := ihb he.2 hq
    refine ⟨by simp [hp1, hq1], ?_⟩
    simp only [eval, hp2, hq2, Poly.eval_mul]
    field_simp
  | neg a iha =>
    simp only [toRF, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨hp1, hp2⟩ := iha he hp
    refine ⟨hp1, ?_⟩
    simp only [eval, hp2, Poly.eval_neg]
    ring
  | div a b iha ihb =>
    obtain ⟨p, q, hp, hq, rfl⟩ := lift2_eq_some h
    obtain ⟨hp1, hp2⟩ := iha he.1 hp
    obtain ⟨hq1, hq2⟩ := ihb he.2.1 hq
    have hb := he.2.2
    rw [hq2] at hb
    have hqn : Poly.eval (val A x) q.1 ≠ 0 := fun h0 => hb (by simp [h0])
    refine ⟨by simp [hp1, hqn], ?_⟩
    simp only [eval, hp2, hq2, Poly.eval_mul]
    field_simp
  | pow a n iha =>
    simp only [toRF, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨hp1, hp2⟩ := iha he hp
    refine ⟨by simp [hp1], ?_⟩
    simp [eval, hp2, div_pow]

end VerifiedRisch.Check
