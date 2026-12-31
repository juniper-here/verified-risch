import AntiderivCheck.RatFn

/-!
# Using the relations `r ^ q = u` of root atoms and `cos² = 1 - sin²`

For a root atom `r = u ^ (1 / q)` at position `i` with `u = nu / du`, the relation is
`r ^ q * du = nu`. `rstep` multiplies a polynomial by `du` and rewrites `r ^ q * du` as `nu`
wherever `r ^ q` divides a term, so its value is `du` times the old value. Since `du ≠ 0`,
a zero after rewriting means a zero before. For `cos u` with `sin u` also in the table, the
relation is `(cos u) ^ 2 * 1 = 1 - (sin u) ^ 2`.
-/

namespace AntiderivCheck

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

/-- One rewriting pass with one relation: the terms with `r ^ q` are lowered and multiplied by `nu`, the others by `du`. Both parts
stay sorted. -/
def rstep (i q : ℕ) (nu du : Poly) (p : Poly) : Poly :=
  let hi := p.filterMap fun t => (Mono.lower i q t.2).map fun m => (t.1, Mono.trim m)
  let lo := p.filter fun t => (Mono.lower i q t.2).isNone
  PP.add (if du = PP.one then lo else PP.mul lo du) (PP.mul hi nu)

theorem eval_rstep {v : ℕ → ℝ} {i q : ℕ} {nu du : Poly}
    (hrel : v i ^ q * Poly.eval v du = Poly.eval v nu) (p : Poly) :
    Poly.eval v (rstep i q nu du p) = Poly.eval v du * Poly.eval v p := by
  have key : Poly.eval v (p.filter fun t => (Mono.lower i q t.2).isNone) +
      v i ^ q * Poly.eval v (p.filterMap fun t => (Mono.lower i q t.2).map fun m => (t.1, Mono.trim m)) = Poly.eval v p := by
    induction p with
    | nil => simp
    | cons t p ih =>
      cases h : Mono.lower i q t.2 with
      | none => simp [h, ← ih]; ring
      | some m => simp [h, ← ih, Mono.eval_trim, Mono.eval_lower h v]; ring
  have h1 : Poly.eval v (if du = PP.one then p.filter fun t => (Mono.lower i q t.2).isNone
      else PP.mul (p.filter fun t => (Mono.lower i q t.2).isNone) du) =
      Poly.eval v (p.filter fun t => (Mono.lower i q t.2).isNone) * Poly.eval v du := by
    split_ifs with h
    · rw [h, PP.eval_one, mul_one]
    · rw [PP.eval_mul]
  rw [rstep, PP.eval_add, PP.eval_mul, h1, ← key, ← hrel]; ring

/-- A relation `(i, q, nu, du)` holds under `v` with a nonzero `du`. -/
def RelOK (v : ℕ → ℝ) (r : ℕ × ℕ × Poly × Poly) : Prop :=
  v r.1 ^ r.2.1 * Poly.eval v r.2.2.2 = Poly.eval v r.2.2.1 ∧ Poly.eval v r.2.2.2 ≠ 0

/-- One pass with every relation that applies. -/
def reduceOnce (rs : List (ℕ × ℕ × Poly × Poly)) (p : Poly) : Poly :=
  rs.foldl (fun acc r => if acc.any (fun t => r.2.1 ≤ t.2.getD r.1 0) then
    rstep r.1 r.2.1 r.2.2.1 r.2.2.2 acc else acc) p

/-- At most `fuel` passes. -/
def reduce (rs : List (ℕ × ℕ × Poly × Poly)) : ℕ → Poly → Poly
  | 0, p => p
  | n + 1, p => let p' := reduceOnce rs p; if p' = p then p else reduce rs n p'

theorem eval_eq_zero_of_reduceOnce {v : ℕ → ℝ} {rs : List (ℕ × ℕ × Poly × Poly)}
    (hrs : ∀ r ∈ rs, RelOK v r) {p : Poly} (h : Poly.eval v (reduceOnce rs p) = 0) :
    Poly.eval v p = 0 := by
  induction rs generalizing p with
  | nil => simpa [reduceOnce] using h
  | cons r rs ih =>
    simp only [reduceOnce, List.foldl_cons] at h
    have h1 := ih (fun s hs => hrs s (List.mem_cons_of_mem _ hs)) h
    obtain ⟨hrel, hdu⟩ := hrs r List.mem_cons_self
    split_ifs at h1
    swap
    · exact h1
    rw [eval_rstep hrel] at h1
    exact (mul_eq_zero.mp h1).resolve_left hdu

theorem eval_eq_zero_of_reduce {v : ℕ → ℝ} {rs : List (ℕ × ℕ × Poly × Poly)}
    (hrs : ∀ r ∈ rs, RelOK v r) (n : ℕ) {p : Poly} (h : Poly.eval v (reduce rs n p) = 0) :
    Poly.eval v p = 0 := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    simp only [reduce] at h
    split_ifs at h
    · exact h
    · exact eval_eq_zero_of_reduceOnce hrs (ih h)

/-- The relation of atom `i`, if it is a root whose argument converts, or a cosine with its sine. -/
def relOf (A : List Expr) (i : ℕ) : Expr → Option (ℕ × ℕ × Poly × Poly)
  | root u q => (toRF A u).map fun r => (i, q, r.1, r.2)
  | fn .cos u => (idx A (fn .sin u)).map fun j =>
      (i, 2, PP.sub PP.one (PP.pow (Poly.atom j) 2), PP.one)
  | _ => none

/-- The relations of all atoms in the table. -/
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
  cases e
  case root u q =>
    simp only [relOf, Option.map_eq_some_iff] at h
    obtain ⟨⟨n, d⟩, hnd, rfl⟩ := h
    obtain ⟨hu, hpos, hq⟩ := hgood
    obtain ⟨hd, he⟩ := eval_toRF u x hu hnd
    refine ⟨?_, hd⟩
    simp only at hd he ⊢
    rw [hval, eval, Real.rpow_inv_natCast_pow hpos.le hq.ne', he]
    field_simp
  case fn f u =>
    cases f
    case cos =>
      simp only [relOf, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      have hs : val A x j = Real.sin (eval u x) := by
        simp only [val, getD_of_idx hj]; rfl
      have hc : val A x i = Real.cos (eval u x) := hval
      refine ⟨?_, by simp [PP.eval_one]⟩
      simp only [PP.eval_sub, PP.eval_pow, PP.eval_one, Poly.eval_atom, hs, hc, mul_one]
      rw [Real.cos_sq']
    all_goals simp [relOf] at h
  all_goals simp [relOf] at h

end AntiderivCheck
