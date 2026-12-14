import VerifiedRisch.Check.RatFn

/-!
# Using the relations `r ^ q = u` of root atoms

For a root atom `r = u ^ (1 / q)` at position `i` with `u = nu / du`, the relation is
`r ^ q * du = nu`. `rstep` multiplies a polynomial by `du` and rewrites `r ^ q * du` as `nu`
wherever `r ^ q` divides a term, so its value is `du` times the old value. Since `du ≠ 0`,
a zero after rewriting means a zero before.
-/

namespace VerifiedRisch.Check

open Expr

/-- The rewriting of one term. -/
def tstep (i q : ℕ) (nu du : Poly) (t : ℚ × Mono) : Poly :=
  match Mono.lower i q t.2 with
  | some m' => Poly.mul [(t.1, m')] nu
  | none => Poly.mul [t] du

/-- One rewriting pass with one relation. -/
def rstep (i q : ℕ) (nu du : Poly) (p : Poly) : Poly := p.flatMap (tstep i q nu du)

theorem eval_tstep {v : ℕ → ℝ} {i q : ℕ} {nu du : Poly}
    (hrel : v i ^ q * Poly.eval v du = Poly.eval v nu) (t : ℚ × Mono) :
    Poly.eval v (tstep i q nu du t) = Poly.eval v du * (t.1 * Mono.eval v t.2) := by
  unfold tstep
  split
  · next m' hl =>
    rw [Poly.eval_mul, ← hrel, Mono.eval_lower hl]
    simp only [Poly.eval_cons, Poly.eval_nil, add_zero]
    ring
  · simp only [Poly.eval_mul, Poly.eval_cons, Poly.eval_nil, add_zero]
    ring

theorem eval_rstep {v : ℕ → ℝ} {i q : ℕ} {nu du : Poly}
    (hrel : v i ^ q * Poly.eval v du = Poly.eval v nu) (p : Poly) :
    Poly.eval v (rstep i q nu du p) = Poly.eval v du * Poly.eval v p := by
  induction p with
  | nil => simp [rstep]
  | cons t p ih =>
    simp only [rstep, List.flatMap_cons] at *
    rw [Poly.eval_append, eval_tstep hrel, ih, Poly.eval_cons]
    ring

/-- A relation `(i, q, nu, du)` holds under `v` with a nonzero `du`. -/
def RelOK (v : ℕ → ℝ) (r : ℕ × ℕ × Poly × Poly) : Prop :=
  v r.1 ^ r.2.1 * Poly.eval v r.2.2.2 = Poly.eval v r.2.2.1 ∧ Poly.eval v r.2.2.2 ≠ 0

/-- One pass with every relation. -/
def reduceOnce (rs : List (ℕ × ℕ × Poly × Poly)) (p : Poly) : Poly :=
  rs.foldl (fun acc r => Poly.normalize (rstep r.1 r.2.1 r.2.2.1 r.2.2.2 acc)) p

/-- `fuel` passes. -/
def reduce (rs : List (ℕ × ℕ × Poly × Poly)) : ℕ → Poly → Poly
  | 0, p => p
  | n + 1, p => reduce rs n (reduceOnce rs p)

theorem eval_eq_zero_of_reduceOnce {v : ℕ → ℝ} {rs : List (ℕ × ℕ × Poly × Poly)}
    (hrs : ∀ r ∈ rs, RelOK v r) {p : Poly} (h : Poly.eval v (reduceOnce rs p) = 0) :
    Poly.eval v p = 0 := by
  induction rs generalizing p with
  | nil => simpa [reduceOnce] using h
  | cons r rs ih =>
    simp only [reduceOnce, List.foldl_cons] at h
    have h1 := ih (fun s hs => hrs s (List.mem_cons_of_mem _ hs)) h
    obtain ⟨hrel, hdu⟩ := hrs r List.mem_cons_self
    rw [Poly.eval_normalize, eval_rstep hrel] at h1
    exact (mul_eq_zero.mp h1).resolve_left hdu

theorem eval_eq_zero_of_reduce {v : ℕ → ℝ} {rs : List (ℕ × ℕ × Poly × Poly)}
    (hrs : ∀ r ∈ rs, RelOK v r) (n : ℕ) {p : Poly} (h : Poly.eval v (reduce rs n p) = 0) :
    Poly.eval v p = 0 := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih => exact eval_eq_zero_of_reduceOnce hrs (ih h)

/-- The relation of atom `i`, if it is a root whose argument converts. -/
def relOf (A : List Expr) (i : ℕ) : Expr → Option (ℕ × ℕ × Poly × Poly)
  | root u q => (toRF A u).map fun r => (i, q, r.1, r.2)
  | _ => none

/-- The relations of all root atoms in the table. -/
def rels (A : List Expr) : List (ℕ × ℕ × Poly × Poly) :=
  (List.range A.length).filterMap fun i => relOf A i (A.getD i (const 0))

theorem relOK_of_mem_rels {A : List Expr} {x : ℝ} (hA : ∀ a ∈ A, Good a x)
    {r : ℕ × ℕ × Poly × Poly} (hr : r ∈ rels A) : RelOK (val A x) r := by
  simp only [rels, List.mem_filterMap, List.mem_range] at hr
  obtain ⟨i, hi, h⟩ := hr
  have hmem : A.getD i (const 0) ∈ A := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have hgood := hA _ hmem
  have hval : val A x i = eval (A.getD i (const 0)) x := rfl
  generalize A.getD i (const 0) = e at h hgood hval
  cases e <;> simp only [relOf, reduceCtorEq, Option.map_eq_some_iff] at h
  rename_i u q
  obtain ⟨⟨n, d⟩, hnd, rfl⟩ := h
  obtain ⟨hu, hpos, hq⟩ := hgood
  obtain ⟨hd, he⟩ := eval_toRF u x hu hnd
  refine ⟨?_, hd⟩
  simp only at hd he ⊢
  rw [hval, eval, Real.rpow_inv_natCast_pow hpos.le hq.ne', he]
  field_simp

end VerifiedRisch.Check
