import AntiderivCheck.Reduce
import Mathlib.Data.List.Sort

/-!
# One spelling for equal arguments

The zero test compares the arguments of `exp`, `log`, roots and table functions as expressions. `Expr.canon` writes an
argument as a sorted sum of terms over a common denominator, so that `x * (x + 1)` and `x + x ^ 2` become the same
expression. `Expr.canon_sound`: the result is good and has the same value wherever the argument is good.
-/

namespace AntiderivCheck

set_option linter.unusedSectionVars false
variable [ParVal]

namespace Expr

/-- Position of the constructor. -/
def ctor : Expr → ℕ
  | var => 0 | const _ => 1 | pi => 2 | root _ _ => 3 | exp _ => 4 | log _ => 5 | fn _ _ => 6
  | pow _ _ => 7 | mul _ _ => 8 | div _ _ => 9 | neg _ => 10 | add _ _ => 11

/-- A total order used only to sort atoms. -/
def cmp : Expr → Expr → Ordering
  | const a, const b => compare a b
  | add a b, add c d | mul a b, mul c d | div a b, div c d => (cmp a c).then (cmp b d)
  | neg a, neg b | exp a, exp b | log a, log b => cmp a b
  | pow a n, pow b m | root a n, root b m => (cmp a b).then (compare n m)
  | fn f a, fn g b => (compare f.ctorIdx g.ctorIdx).then (cmp a b)
  | a, b => compare a.ctor b.ctor

end Expr

namespace Poly

/-- Order of monomials. -/
def monoCmp : Mono → Mono → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else monoCmp as bs

/-- Sorted, collected, without zero terms. -/
def tidy (p : Poly) : Poly := (PP.nz p).insertionSort fun s t => monoCmp s.2 t.2 = true

theorem eval_perm {p q : Poly} (h : p.Perm q) (v : ℕ → ℝ) : eval v p = eval v q :=
  (h.map _).sum_eq

@[simp] theorem eval_tidy (p : Poly) (v : ℕ → ℝ) : eval v (tidy p) = eval v p := by
  unfold tidy
  rw [eval_perm (List.perm_insertionSort _ _), PP.eval_nz]

/-- One relation on numerator and denominator, if it applies to one of them; both are multiplied by the same non-zero
value. -/
def pairStep (r : ℕ × ℕ × Poly × Poly) (p : Poly × Poly) : Poly × Poly :=
  if (p.1 ++ p.2).any (fun t => r.2.1 ≤ t.2.getD r.1 0) then
    (rstep r.1 r.2.1 r.2.2.1 r.2.2.2 p.1, rstep r.1 r.2.1 r.2.2.1 r.2.2.2 p.2) else p

/-- At most `n` passes of the relations. -/
def redPair (rs : List (ℕ × ℕ × Poly × Poly)) : ℕ → Poly × Poly → Poly × Poly
  | 0, r => r
  | n + 1, r => let r' := rs.foldl (fun p r => pairStep r p) r; if r' = r then r else redPair rs n r'

/-- Same value, denominator still non-zero. -/
def Same (v : ℕ → ℝ) (p r : Poly × Poly) : Prop :=
  eval v r.2 ≠ 0 → eval v p.2 ≠ 0 ∧ eval v p.1 / eval v p.2 = eval v r.1 / eval v r.2

theorem same_pairStep {v : ℕ → ℝ} {r : ℕ × ℕ × Poly × Poly} (hr : RelOK v r) (p : Poly × Poly) :
    Same v (pairStep r p) p := by
  intro h
  unfold pairStep
  split_ifs
  · simp only [eval_rstep hr.1]
    exact ⟨mul_ne_zero hr.2 h, mul_div_mul_left _ _ hr.2⟩
  · exact ⟨h, rfl⟩

theorem eval_redPair {v : ℕ → ℝ} {rs : List (ℕ × ℕ × Poly × Poly)} (hrs : ∀ r ∈ rs, RelOK v r) (n : ℕ)
    (r : Poly × Poly) : Same v (redPair rs n r) r := by
  have key : ∀ l : List (ℕ × ℕ × Poly × Poly), (∀ r ∈ l, RelOK v r) → ∀ p, Same v (l.foldl (fun p r => pairStep r p) p) p := by
    intro l
    induction l with
    | nil => intro _ p h; exact ⟨h, rfl⟩
    | cons r l ih =>
      intro hl p h
      obtain ⟨h1, h2⟩ := same_pairStep (hl r List.mem_cons_self) p h
      obtain ⟨h3, h4⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) _ h1
      exact ⟨h3, h4.trans h2⟩
  induction n generalizing r with
  | zero => intro h; exact ⟨h, rfl⟩
  | succ n ih =>
    intro h
    rw [redPair]
    split_ifs
    · exact ⟨h, rfl⟩
    obtain ⟨h1, h2⟩ := key rs hrs r h
    obtain ⟨h3, h4⟩ := ih _ h1
    exact ⟨h3, h4.trans h2⟩

end Poly

namespace Expr

/-- A monomial in the atoms `A` as an expression (`none` for `1`). -/
def monoE : List Expr → Mono → Option Expr
  | _, [] => none
  | [], k :: ks => if k = 0 ∧ monoE [] ks = none then none else some (pow (const 0) (k + 1))
  | a :: A, k :: ks =>
    if k = 0 then monoE A ks else
      let h := if k = 1 then a else pow a k
      match monoE A ks with
      | none => some h
      | some r => some (mul h r)

/-- A term. -/
def termE (A : List Expr) (t : ℚ × Mono) : Expr :=
  match monoE A t.2 with
  | none => const t.1
  | some m => if t.1 = 1 then m else mul (const t.1) m

/-- A polynomial in the atoms `A` as an expression. -/
def polyE (A : List Expr) : Poly → Expr
  | [] => const 0
  | [t] => termE A t
  | t :: p => add (termE A t) (polyE A p)

/-- The value of an optional factor. -/
noncomputable def evalO (x : ℝ) : Option Expr → ℝ
  | none => 1
  | some m => eval m x

theorem monoE_sound {A : List Expr} {x : ℝ} (hA : ∀ a ∈ A, Good a x) (m : Mono) (hm : m.length ≤ A.length) :
    (∀ e, monoE A m = some e → Good e x) ∧ evalO x (monoE A m) = Mono.eval (val A x) m := by
  induction m generalizing A with
  | nil => cases A <;> simp [monoE, evalO, Mono.eval]
  | cons k ks ih =>
    cases A with
    | nil => simp at hm
    | cons a A =>
      obtain ⟨ih1, ih2⟩ := ih (A := A) (fun b hb => hA b (List.mem_cons_of_mem _ hb)) (by simpa using hm)
      have ha : Good a x := hA a List.mem_cons_self
      have hv : Mono.eval (val (a :: A) x) (k :: ks) = eval a x ^ k * Mono.eval (val A x) ks := by
        simp only [Mono.eval]
        congr 1
      rw [hv, ← ih2]
      by_cases hk : k = 0
      · simp only [monoE, hk, if_true, pow_zero, one_mul]
        exact ⟨ih1, trivial⟩
      · have hg : Good (if k = 1 then a else pow a k) x := by split_ifs <;> exact ha
        have hh : eval (if k = 1 then a else pow a k) x = eval a x ^ k := by
          split_ifs with h1
          · rw [h1, pow_one]
          · rfl
        simp only [monoE, hk, if_false]
        cases hr : monoE A ks with
        | none => exact ⟨fun e he => by cases he; exact hg, by simp only [evalO, hh, mul_one]⟩
        | some r =>
          exact ⟨fun e he => by cases he; exact ⟨hg, ih1 r hr⟩, by simp only [evalO, eval, hh]⟩

theorem termE_sound {A : List Expr} {x : ℝ} (hA : ∀ a ∈ A, Good a x) (t : ℚ × Mono) (ht : t.2.length ≤ A.length) :
    Good (termE A t) x ∧ eval (termE A t) x = t.1 * Mono.eval (val A x) t.2 := by
  obtain ⟨h1, h2⟩ := monoE_sound hA t.2 ht
  unfold termE
  rw [← h2]
  cases hm : monoE A t.2 with
  | none => exact ⟨trivial, by simp [eval, evalO]⟩
  | some m =>
    simp only
    split_ifs with h
    · exact ⟨h1 m hm, by simp [evalO, h]⟩
    · exact ⟨⟨trivial, h1 m hm⟩, rfl⟩

theorem polyE_sound {A : List Expr} {x : ℝ} (hA : ∀ a ∈ A, Good a x) (p : Poly)
    (hp : ∀ t ∈ p, t.2.length ≤ A.length) : Good (polyE A p) x ∧ eval (polyE A p) x = Poly.eval (val A x) p := by
  induction p with
  | nil => exact ⟨trivial, by simp [polyE, eval]⟩
  | cons t p ih =>
    obtain ⟨h1, h2⟩ := termE_sound hA t (hp t List.mem_cons_self)
    obtain ⟨h3, h4⟩ := ih fun s hs => hp s (List.mem_cons_of_mem _ hs)
    cases p with
    | nil => exact ⟨h1, by simp [polyE, h2]⟩
    | cons s p =>
      refine ⟨⟨h1, h3⟩, ?_⟩
      have : eval (polyE A (t :: s :: p)) x = eval (termE A t) x + eval (polyE A (s :: p)) x := rfl
      rw [this, h2, h4, Poly.eval_cons _ t]

/-- `(m, a', b')` with `a = m a'`, `b = m b'` and `m` the common monomial. -/
def monoSplit : Mono → Mono → Mono × Mono × Mono
  | [], b => ([], [], b)
  | a, [] => ([], a, [])
  | a :: as, b :: bs => let r := monoSplit as bs
    (min a b :: r.1, (a - min a b) :: r.2.1, (b - min a b) :: r.2.2)

theorem eval_monoSplit (a b : Mono) (v : ℕ → ℝ) :
    Mono.eval v a = Mono.eval v (monoSplit a b).1 * Mono.eval v (monoSplit a b).2.1 ∧
      Mono.eval v b = Mono.eval v (monoSplit a b).1 * Mono.eval v (monoSplit a b).2.2 := by
  induction a generalizing b v with
  | nil => simp [monoSplit, Mono.eval]
  | cons a as ih =>
    cases b with
    | nil => simp [monoSplit, Mono.eval]
    | cons b bs =>
      obtain ⟨h1, h2⟩ := ih bs (fun i => v (i + 1))
      simp only [monoSplit, Mono.eval]
      have e1 : v 0 ^ a = v 0 ^ min a b * v 0 ^ (a - min a b) := by rw [← pow_add]; congr 1; omega
      have e2 : v 0 ^ b = v 0 ^ min a b * v 0 ^ (b - min a b) := by rw [← pow_add]; congr 1; omega
      rw [e1, e2, h1, h2]
      constructor <;> ring

theorem monoSplit_length (a b : Mono) :
    (monoSplit a b).2.1.length = a.length ∧ (monoSplit a b).2.2.length = b.length := by
  induction a generalizing b with
  | nil => simp [monoSplit]
  | cons a as ih => cases b with
    | nil => simp [monoSplit]
    | cons b bs => simp [monoSplit, ih bs]

/-- `c a / b` for monomials, in lowest terms. -/
def monoDivE (A : List Expr) (c : ℚ) (a b : Mono) : Expr :=
  let r := monoSplit a b
  match monoE A r.2.2 with
  | none => termE A (c, r.2.1)
  | some d => let q := div (termE A (1, r.2.1)) d
    if c = 1 then q else mul (const c) q

theorem monoDivE_sound {A : List Expr} {x : ℝ} (hA : ∀ a ∈ A, Good a x) (c : ℚ) (a b : Mono)
    (ha : a.length ≤ A.length) (hb : b.length ≤ A.length) (h0 : Mono.eval (val A x) b ≠ 0) :
    Good (monoDivE A c a b) x ∧
      eval (monoDivE A c a b) x = c * Mono.eval (val A x) a / Mono.eval (val A x) b := by
  obtain ⟨l1, l2⟩ := monoSplit_length a b
  obtain ⟨e1, e2⟩ := eval_monoSplit a b (val A x)
  obtain ⟨m1, m2⟩ := monoE_sound hA (monoSplit a b).2.2 (by omega)
  rw [e2] at h0
  have hm := left_ne_zero_of_mul h0
  have hd := right_ne_zero_of_mul h0
  rw [e1, e2]
  unfold monoDivE
  simp only
  rw [← m2] at hd ⊢
  cases h : monoE A (monoSplit a b).2.2 with
  | none =>
    obtain ⟨g1, g2⟩ := termE_sound hA (c, (monoSplit a b).2.1) (by simp only; omega)
    refine ⟨g1, ?_⟩
    simp only [g2, evalO, mul_one]; field_simp
  | some d =>
    rw [h] at hd
    obtain ⟨g1, g2⟩ := termE_sound hA (1, (monoSplit a b).2.1) (by simp only; omega)
    have hg : Good (div (termE A (1, (monoSplit a b).2.1)) d) x := ⟨g1, m1 d h, hd⟩
    simp only [evalO] at hd ⊢
    split_ifs with hc
    · refine ⟨hg, ?_⟩
      simp only [eval, g2, hc]; push_cast; field_simp
    · refine ⟨⟨trivial, hg⟩, ?_⟩
      simp only [eval, g2]; push_cast; field_simp

/-- `∑ tᵢ / d` for a monomial `d`, term by term. -/
def sumDiv (A : List Expr) (d : Mono) : Poly → Expr
  | [] => const 0
  | [t] => monoDivE A t.1 t.2 d
  | t :: p => add (monoDivE A t.1 t.2 d) (sumDiv A d p)

theorem sumDiv_sound {A : List Expr} {x : ℝ} {d : Mono} (hA : ∀ a ∈ A, Good a x) (hd : d.length ≤ A.length)
    (h0 : Mono.eval (val A x) d ≠ 0) (p : Poly) (hp : ∀ t ∈ p, t.2.length ≤ A.length) :
    Good (sumDiv A d p) x ∧ eval (sumDiv A d p) x = Poly.eval (val A x) p / Mono.eval (val A x) d := by
  induction p with
  | nil => exact ⟨trivial, by simp [sumDiv, eval]⟩
  | cons t p ih =>
    obtain ⟨h1, h2⟩ := monoDivE_sound hA t.1 t.2 d (hp t List.mem_cons_self) hd h0
    obtain ⟨h3, h4⟩ := ih fun s hs => hp s (List.mem_cons_of_mem _ hs)
    cases p with
    | nil => exact ⟨h1, by simp [sumDiv, h2]⟩
    | cons s p =>
      refine ⟨⟨h1, h3⟩, ?_⟩
      have : eval (sumDiv A d (t :: s :: p)) x =
        eval (monoDivE A t.1 t.2 d) x + eval (sumDiv A d (s :: p)) x := rfl
      rw [this, h2, h4, Poly.eval_cons _ t]; ring

/-- The sign of the last coefficient. -/
def lastSign (p : Poly) : ℚ := if (p.getLast?.map (·.1)).getD 1 < 0 then -1 else 1

theorem lastSign_ne (p : Poly) : lastSign p ≠ 0 := by
  unfold lastSign; split_ifs <;> norm_num

/-- For a fraction whose denominator has a root atom `r` as a factor, `r ^ q = u`: a monomial in the roots that turns
this factor into a power of `u`, so that `1 / √x` and `√x / x` get one spelling. -/
def rootMono (A : List Expr) (d : Poly) : Mono :=
  Mono.trim ((PP.monoContent (PP.nz d)).zipIdx.map fun ei => match A.getD ei.2 (const 0) with
    | root _ q => if ei.1 % q = 0 then 0 else q - ei.1 % q
    | _ => 0)

/-- Is `m` a monomial in the roots of `A`? -/
def onlyRoots : List Expr → Mono → Bool
  | _, [] => true
  | [], k :: m => k = 0 && onlyRoots [] m
  | a :: A, k :: m => (k = 0 || match a with | root _ _ => true | _ => false) && onlyRoots A m

theorem ne_zero_of_onlyRoots {A : List Expr} {x : ℝ} (hA : ∀ a ∈ A, Good a x) (m : Mono) (h : onlyRoots A m = true) :
    Mono.eval (val A x) m ≠ 0 := by
  induction m generalizing A with
  | nil => simp [Mono.eval]
  | cons k m ih =>
    cases A with
    | nil =>
      simp only [onlyRoots, Bool.and_eq_true, decide_eq_true_eq] at h
      have := ih (A := []) (by simp) h.2
      simp only [Mono.eval, h.1, pow_zero, one_mul]
      exact this
    | cons a A =>
      simp only [onlyRoots, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have h1 := ih (fun b hb => hA b (List.mem_cons_of_mem _ hb)) h.2
      have hv : Mono.eval (val (a :: A) x) (k :: m) = eval a x ^ k * Mono.eval (val A x) m := by
        simp only [Mono.eval]; congr 1
      rw [hv]
      refine mul_ne_zero ?_ h1
      rcases h.1 with h2 | h2
      · simp [h2]
      · refine pow_ne_zero _ ?_
        have ha := hA a List.mem_cons_self
        cases a <;> simp only [Bool.false_eq_true] at h2
        exact (Real.rpow_pos_of_pos ha.2.1 _).ne'

/-- Multiply numerator and denominator by `rootMono`. -/
def ratMono (A : List Expr) (r : Poly × Poly) : Poly × Poly :=
  let m := rootMono A r.2
  if m ≠ [] ∧ onlyRoots A m = true then (PP.mul r.1 [(1, m)], PP.mul r.2 [(1, m)]) else r

theorem same_ratMono {A : List Expr} {x : ℝ} (hA : ∀ a ∈ A, Good a x) (r : Poly × Poly) :
    Poly.Same (val A x) (ratMono A r) r := by
  intro h
  unfold ratMono
  simp only
  split_ifs with hm
  · have h0 := ne_zero_of_onlyRoots hA _ hm.2
    simp only [PP.eval_mul, Poly.eval_cons, Poly.eval_nil, Rat.cast_one, one_mul, add_zero]
    exact ⟨mul_ne_zero h h0, mul_div_mul_right _ _ h0⟩
  · exact ⟨h, rfl⟩

/-- Lowest terms with the relations used. -/
def low (A : List Expr) (r : Poly × Poly) : Poly × Poly :=
  Poly.cancel (Poly.redPair (rels A) 40 (ratMono A (Poly.cancel (Poly.redPair (rels A) 40 r))))

theorem same_low {A : List Expr} {x : ℝ} (hA : ∀ a ∈ A, Good a x) (r : Poly × Poly) :
    Poly.Same (val A x) (low A r) r := by
  intro h
  have hr := fun r hr => relOK_of_mem_rels (A := A) (x := x) hA (r := r) hr
  obtain ⟨h1, e1⟩ := Poly.eval_redPair hr 40 r h
  obtain ⟨h2, e2⟩ := Poly.eval_cancel _ (val A x) h1
  obtain ⟨h3, e3⟩ := same_ratMono hA _ h2
  obtain ⟨h4, e4⟩ := Poly.eval_redPair hr 40 _ h3
  obtain ⟨h5, e5⟩ := Poly.eval_cancel _ (val A x) h4
  exact ⟨h5, e5.trans (e4.trans (e3.trans (e2.trans e1)))⟩

/-- The canonical spelling. A constant denominator is multiplied in, a one-term denominator is put under each term, any
other fraction gets coprime integer coefficients and one rational factor. -/
def canon (e : Expr) : Expr :=
  let A := (atoms e).dedup.insertionSort fun a b => (cmp a b).isLE = true
  match (toRF A e).map (low A) with
  | none => e
  | some r =>
    let n := Poly.tidy r.1
    let d := Poly.tidy r.2
    if (n ++ d).all (fun t => t.2.length ≤ A.length) then
      match d with
      | [(c, [])] => polyE A (PP.smul (1 / c) n)
      | [t] => sumDiv A t.2 (PP.smul (1 / t.1) n)
      | _ =>
        let c := PP.content d * lastSign d
        let b := PP.content n
        mul (const (b / c)) (div (polyE A (PP.smul (1 / b) n)) (polyE A (PP.smul (1 / c) d)))
    else e

theorem canon_sound (e : Expr) (x : ℝ) (h : Good e x) : Good (canon e) x ∧ eval (canon e) x = eval e x := by
  unfold canon
  simp only
  set A := (atoms e).dedup.insertionSort fun a b => (cmp a b).isLE = true with hAdef
  have hA : ∀ a ∈ A, Good a x := fun a ha =>
    good_of_mem_atoms h (List.mem_dedup.1 ((List.perm_insertionSort _ _).mem_iff.1 ha))
  cases hr0 : toRF A e with
  | none => exact ⟨h, rfl⟩
  | some r0 =>
    obtain ⟨hd1, he1⟩ := eval_toRF e x h hr0
    obtain ⟨hd0, he2⟩ := same_low hA r0 hd1
    simp only [Option.map_some]
    rw [← he2] at he1
    generalize low A r0 = r at hd0 he1 ⊢
    have he := he1
    by_cases hl : ((Poly.tidy r.1 ++ Poly.tidy r.2).all fun t => t.2.length ≤ A.length) = true
    swap
    · rw [if_neg hl]; exact ⟨h, rfl⟩
    rw [if_pos hl]
    simp only [List.all_eq_true, List.mem_append, decide_eq_true_eq] at hl
    have hn : ∀ (c : ℚ), ∀ t ∈ PP.smul c (Poly.tidy r.1), t.2.length ≤ A.length := by
      intro c t ht
      obtain ⟨s, hs, e⟩ := PP.mem_smul ht
      exact e ▸ hl s (Or.inl hs)
    have hdl : ∀ (c : ℚ), ∀ t ∈ PP.smul c (Poly.tidy r.2), t.2.length ≤ A.length := by
      intro c t ht
      obtain ⟨s, hs, e⟩ := PP.mem_smul ht
      exact e ▸ hl s (Or.inr hs)
    have hd' : Poly.eval (val A x) (Poly.tidy r.2) ≠ 0 := by simpa using hd0
    rw [he]
    split
    · next c hc =>
      obtain ⟨h1, h2⟩ := polyE_sound hA _ (hn (1 / c))
      refine ⟨h1, ?_⟩
      have h3 : Poly.eval (val A x) r.2 = c := by
        rw [← Poly.eval_tidy, hc]; simp [Mono.eval]
      rw [h2, PP.eval_smul, Poly.eval_tidy, h3]; push_cast; ring
    · next t _ hc =>
      have h3 : Poly.eval (val A x) r.2 = t.1 * Mono.eval (val A x) t.2 := by
        rw [← Poly.eval_tidy, hc]; simp
      have ht : t.2.length ≤ A.length := hl t (Or.inr (by rw [hc]; exact List.mem_singleton_self t))
      rw [h3] at hd0
      obtain ⟨h5, h6⟩ := sumDiv_sound hA ht (right_ne_zero_of_mul hd0) _ (hn (1 / t.1))
      refine ⟨h5, ?_⟩
      have h7 := left_ne_zero_of_mul hd0
      have h8 := right_ne_zero_of_mul hd0
      rw [h6, PP.eval_smul, Poly.eval_tidy, h3]; push_cast; field_simp
    · have hb := PP.content_pos (Poly.tidy r.1)
      have hc := PP.content_pos (Poly.tidy r.2)
      set b := PP.content (Poly.tidy r.1)
      set c := PP.content (Poly.tidy r.2) * lastSign (Poly.tidy r.2) with hcdef
      have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero hc.ne' (lastSign_ne _)
      have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      obtain ⟨h1, h2⟩ := polyE_sound hA _ (hn (1 / b))
      obtain ⟨h3, h4⟩ := polyE_sound hA _ (hdl (1 / c))
      have h5 : eval (polyE A (PP.smul (1 / c) (Poly.tidy r.2))) x ≠ 0 := by
        rw [h4, PP.eval_smul]; push_cast
        exact mul_ne_zero (by simpa using hc0) hd'
      refine ⟨⟨trivial, h1, h3, h5⟩, ?_⟩
      simp only [eval, h2, h4, PP.eval_smul, Poly.eval_tidy]
      push_cast; field_simp

/-- `1 * a` as `a`. -/
def unit : Expr → Expr
  | mul (const 1) a => a
  | a => a

theorem unit_sound {e : Expr} {x : ℝ} (h : Good e x) : Good (unit e) x ∧ eval (unit e) x = eval e x := by
  unfold unit
  split
  · exact ⟨h.2, by simp [eval]⟩
  · exact ⟨h, rfl⟩

/-- A sum with rational coefficients, with its content as a factor: `4 x + 8` becomes `4 * (x + 2)`. -/
def factor (e : Expr) : Expr :=
  let c := cont e
  if c = 1 ∨ c ≤ 0 ∨ isConst e = true then e else mul (const c) (unit (canon (mul (const (1 / c)) e)))
where
  /-- Is it a number? -/
  isConst : Expr → Bool
    | const _ => true
    | _ => false
  /-- The content of the coefficients. -/
  cont : Expr → ℚ
    | const c => |c|
    | mul (const c) _ => |c|
    | add a b => let p := cont a; let q := cont b
      (Nat.gcd (p.num.natAbs * q.den) (q.num.natAbs * p.den) : ℚ) / (p.den * q.den)
    | _ => 1

theorem factor_sound (e : Expr) (x : ℝ) (h : Good e x) : Good (factor e) x ∧ eval (factor e) x = eval e x := by
  unfold factor
  simp only
  split_ifs with hc
  · exact ⟨h, rfl⟩
  · push Not at hc
    have h0 : ((factor.cont e : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hc.2.1.ne'
    obtain ⟨g1, e1⟩ := canon_sound (mul (const (1 / factor.cont e)) e) x ⟨trivial, h⟩
    obtain ⟨g2, e2⟩ := unit_sound g1
    refine ⟨⟨trivial, g2⟩, ?_⟩
    simp only [eval, e2, e1]; push_cast; field_simp

end Expr

end AntiderivCheck
