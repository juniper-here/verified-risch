import AntiderivCheck.Expr
import AntiderivCheck.Frac

/-!
# Expressions as quotients of polynomials in their atoms

Given a table `A` of atoms (the variable, `π`, `exp`, `log`, root and table-function subterms), `toRF A e` writes `e`
as `n / d` with `n d : Poly` over the atom numbers. `val A x` evaluates atom `i` as `A[i]` at `x`.
`eval_toRF` says that, wherever `e` is good, `d` does not vanish and `e = n / d`.
-/

namespace AntiderivCheck

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

namespace Poly

/-- Lowest terms: the untrusted `Frac.mk` proposes `n'`, `d'` and `g`, and `n = n' g`, `d = d' g` is tested. -/
def cancel (r : Poly × Poly) : Poly × Poly :=
  let f := Frac.mk r.1 r.2
  match PP.div? r.2 f.2 with
  | none => r
  | some g => if r.1 = PP.mul f.1 g ∧ r.2 = PP.mul f.2 g then f else r

theorem eval_cancel (r : Poly × Poly) (v : ℕ → ℝ) (h : eval v r.2 ≠ 0) :
    eval v (cancel r).2 ≠ 0 ∧ eval v (cancel r).1 / eval v (cancel r).2 = eval v r.1 / eval v r.2 := by
  unfold cancel
  simp only
  split
  · exact ⟨h, rfl⟩
  · next g _ =>
    split_ifs with hz
    · have h4 := congrArg (eval v) hz.1
      have h3 := congrArg (eval v) hz.2
      rw [PP.eval_mul] at h3 h4
      set f := Frac.mk r.1 r.2
      rw [h3] at h
      have h5 := left_ne_zero_of_mul h
      have h6 := right_ne_zero_of_mul h
      exact ⟨h5, by rw [h3, h4]; field_simp⟩
    · exact ⟨h, rfl⟩

/-- `cancel`, for denominators that have become large. -/
def cancelBig (r : Poly × Poly) : Poly × Poly := if 6 < r.2.length then cancel r else r

theorem eval_cancelBig (r : Poly × Poly) (v : ℕ → ℝ) (h : eval v r.2 ≠ 0) :
    eval v (cancelBig r).2 ≠ 0 ∧ eval v (cancelBig r).1 / eval v (cancelBig r).2 = eval v r.1 / eval v r.2 := by
  unfold cancelBig
  split_ifs
  · exact eval_cancel r v h
  · exact ⟨h, rfl⟩

/-- `(g, a, b)` with `d = a g` and `e = b g`, tested; `g = 1` if the proposal fails. -/
def common (d e : Poly) : Poly × Poly × Poly :=
  let g := PP.gcd 30 d e
  match PP.div? d g, PP.div? e g with
  | some a, some b => if d = PP.mul a g ∧ e = PP.mul b g then (g, a, b) else (PP.one, d, e)
  | _, _ => (PP.one, d, e)

theorem eval_common (d e : Poly) (v : ℕ → ℝ) :
    eval v d = eval v (common d e).2.1 * eval v (common d e).1 ∧
      eval v e = eval v (common d e).2.2 * eval v (common d e).1 := by
  unfold common
  simp only
  split
  · split_ifs with hz
    · exact ⟨(congrArg (eval v) hz.1).trans (PP.eval_mul v _ _), (congrArg (eval v) hz.2).trans (PP.eval_mul v _ _)⟩
    · simp [PP.eval_one]
  · simp [PP.eval_one]

end Poly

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

/-- The sum of two quotients, over the common denominator when the denominators are equal. -/
def addRF (p q : Poly × Poly) : Poly × Poly :=
  if p.2 = q.2 then (PP.add p.1 q.1, p.2)
  else
    let c := Poly.common p.2 q.2
    (PP.add (PP.mul p.1 c.2.2) (PP.mul q.1 c.2.1), PP.mul c.2.1 q.2)

theorem eval_addRF {v : ℕ → ℝ} {p q : Poly × Poly} (hp : Poly.eval v p.2 ≠ 0) (hq : Poly.eval v q.2 ≠ 0) :
    Poly.eval v (addRF p q).2 ≠ 0 ∧ Poly.eval v p.1 / Poly.eval v p.2 + Poly.eval v q.1 / Poly.eval v q.2 =
      Poly.eval v (addRF p q).1 / Poly.eval v (addRF p q).2 := by
  unfold addRF
  split_ifs with h
  · refine ⟨hp, ?_⟩
    simp only [PP.eval_add, h, add_div]
  · obtain ⟨h1, h2⟩ := Poly.eval_common p.2 q.2 v
    simp only
    generalize Poly.common p.2 q.2 = c at h1 h2 ⊢
    rw [h1] at hp
    rw [h2] at hq
    have ha := left_ne_zero_of_mul hp
    have hg := right_ne_zero_of_mul hp
    have hb := left_ne_zero_of_mul hq
    simp only [PP.eval_add, PP.eval_mul, h1, h2]
    refine ⟨mul_ne_zero ha (mul_ne_zero hb hg), ?_⟩
    field_simp

/-- An atom as a quotient. -/
def atomRF (A : List Expr) (a : Expr) : Option (Poly × Poly) :=
  (idx A a).map fun i => (Poly.atom i, PP.one)

/-- `e` as numerator and denominator over the atom table `A`. -/
def toRF (A : List Expr) : Expr → Option (Poly × Poly)
  | const c => some (PP.ofRat c, PP.one)
  | var => atomRF A var
  | add a b => Option.map₂ addRF (toRF A a) (toRF A b)
  | mul a b => Option.map₂ (fun p q => Poly.cancelBig (PP.mul p.1 q.1, PP.mul p.2 q.2))
      (toRF A a) (toRF A b)
  | neg a => (toRF A a).map fun p => (PP.neg p.1, p.2)
  | div a b => Option.map₂ (fun p q => Poly.cancelBig (PP.mul p.1 q.2, PP.mul p.2 q.1))
      (toRF A a) (toRF A b)
  | pow a n => (toRF A a).map fun p => (PP.pow p.1 n, PP.pow p.2 n)
  | exp a => atomRF A (exp a)
  | log a => atomRF A (log a)
  | root a q => atomRF A (root a q)
  | pi => atomRF A pi
  | fn f a => atomRF A (fn f a)

theorem val_idx (A : List Expr) (x : ℝ) {a : Expr} {i : ℕ} : idx A a = some i → val A x i = eval a x := fun h => by simp only [val, getD_of_idx h]

theorem eval_atomRF {A : List Expr} {a : Expr} {r : Poly × Poly} {x : ℝ} {v : ℕ → ℝ} (hv : ∀ {a : Expr} {i : ℕ}, idx A a = some i → v i = eval a x) (h : atomRF A a = some r) :
    Poly.eval v r.2 ≠ 0 ∧ eval a x = Poly.eval v r.1 / Poly.eval v r.2 := by
  simp only [atomRF, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨by simp [PP.eval_one], ?_⟩
  simp only [Poly.eval_atom, PP.eval_one, div_one, hv hi]

/-- Soundness of `toRF`. -/
theorem eval_toRF_of {A : List Expr} (e : Expr) {r : Poly × Poly} {x : ℝ} {v : ℕ → ℝ} (hv : ∀ {a : Expr} {i : ℕ}, idx A a = some i → v i = eval a x) (he : Good e x)
    (h : toRF A e = some r) : Poly.eval v r.2 ≠ 0 ∧ eval e x = Poly.eval v r.1 / Poly.eval v r.2 := by
  induction e generalizing r with
  | const c => cases h; simp [eval, PP.eval_one, PP.eval_ofRat]
  | var => exact eval_atomRF hv h
  | exp a _ => exact eval_atomRF hv h
  | log a _ => exact eval_atomRF hv h
  | root a q _ => exact eval_atomRF hv h
  | pi => exact eval_atomRF hv h
  | fn f a _ => exact eval_atomRF hv h
  | add a b iha ihb =>
    obtain ⟨p, q, hp, hq, rfl⟩ := Option.map₂_eq_some_iff.1 h
    obtain ⟨hp1, hp2⟩ := iha he.1 hp
    obtain ⟨hq1, hq2⟩ := ihb he.2 hq
    obtain ⟨h1, h2⟩ := eval_addRF hp1 hq1
    exact ⟨h1, by simp only [eval, hp2, hq2]; exact h2⟩
  | mul a b iha ihb =>
    obtain ⟨p, q, hp, hq, rfl⟩ := Option.map₂_eq_some_iff.1 h
    obtain ⟨hp1, hp2⟩ := iha he.1 hp
    obtain ⟨hq1, hq2⟩ := ihb he.2 hq
    obtain ⟨h1, h2⟩ := Poly.eval_cancelBig (PP.mul p.1 q.1, PP.mul p.2 q.2)
      v (by simp [PP.eval_mul, hp1, hq1])
    refine ⟨h1, ?_⟩
    rw [h2]
    simp only [eval, hp2, hq2, PP.eval_mul]
    field_simp
  | neg a iha =>
    simp only [toRF, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨hp1, hp2⟩ := iha he hp
    refine ⟨hp1, ?_⟩
    simp only [eval, hp2, PP.eval_neg]
    ring
  | div a b iha ihb =>
    obtain ⟨p, q, hp, hq, rfl⟩ := Option.map₂_eq_some_iff.1 h
    obtain ⟨hp1, hp2⟩ := iha he.1 hp
    obtain ⟨hq1, hq2⟩ := ihb he.2.1 hq
    have hb := he.2.2
    rw [hq2] at hb
    have hqn : Poly.eval v q.1 ≠ 0 := fun h0 => hb (by simp [h0])
    obtain ⟨h1, h2⟩ := Poly.eval_cancelBig (PP.mul p.1 q.2, PP.mul p.2 q.1)
      v (by simp [PP.eval_mul, hp1, hqn])
    refine ⟨h1, ?_⟩
    rw [h2]
    simp only [eval, hp2, hq2, PP.eval_mul]
    field_simp
  | pow a n iha =>
    simp only [toRF, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨hp1, hp2⟩ := iha he hp
    refine ⟨by simp [PP.eval_pow, hp1], ?_⟩
    simp [eval, hp2, div_pow, PP.eval_pow]

theorem eval_toRF {A : List Expr} (e : Expr) {r : Poly × Poly} (x : ℝ) (he : Good e x)
    (h : toRF A e = some r) : Poly.eval (val A x) r.2 ≠ 0 ∧
      eval e x = Poly.eval (val A x) r.1 / Poly.eval (val A x) r.2 := eval_toRF_of e (val_idx A x) he h

end AntiderivCheck
