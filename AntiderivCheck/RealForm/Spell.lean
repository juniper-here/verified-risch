import AntiderivCheck.RealForm.OrderValue

/-!
# The spellings of one fraction

`spell` writes a fraction `g` over the table of atoms in several ways: in factors, multiplied out, split by its terms, in powers of a factor,
in partial fractions. For each way there is a theorem that it keeps the value, and `is_spell` puts them together: at every point where the
atoms are defined and the denominator of `g` is not zero, every spelling is defined and has the value of `g`.
-/

namespace AntiderivCheck.RealForm.Short

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

/-! ### Length -/

/-- The length of a coefficient: one for every three digits begun. -/
def digits (c : ℚ) : ℕ := (2 + (toString c.num.natAbs).length + if c.den = 1 then 0 else (toString c.den).length) / 3

/-- The number of numbers, variables and function names; a fraction is one number, and a long number counts more than once. -/
def size : Expr → ℕ
  | const c => digits c
  | var | pi => 1
  | mul (const c) a => if |c| = 1 then size a else digits c + size a
  | div (fn .sin a) (fn .cos b) | div (fn .cos a) (fn .sin b) | div (fn .sinh a) (fn .cosh b) | div (fn .cosh a) (fn .sinh b) =>
    if a = b then 1 + size a else 2 + size a + size b
  | div (const 1) (fn _ a) => 1 + size a
  | add (mul (const _) pi) (neg (fn _ a)) => 1 + size a
  | add a b | mul a b | div a b => size a + size b
  | neg a => size a
  | pow (root a _) _ => size a + 1
  | pow a _ | exp a | log a | root a _ => size a + 1
  | fn _ a => size a + 1

/-- A spelling with its length. -/
abbrev Sp := ℕ × List Order.Term

def sp (e : Expr) : Sp := let l := (Order.sum (Order.terms e)).1; (size (Order.sumE l), l)

def str (s : Sp) : String := toStr (Order.sumE s.2)

/-- By length, then by spelling. -/
def earlier (a b : String) : Bool := a.length < b.length || a.length = b.length && a < b

/-- The first shortest one. -/
def best : List Sp → Option Sp
  | [] => none
  | s :: l => some (l.foldl (fun a b => if b.1 < a.1 then b else a) s)

/-- A spelling with its kind; the smaller one tells more about the function:
`0` one fraction with factors, `1` only the denominator in factors, `2` a sum of powers of one factor, `3` the numerator split,
`4` partial fractions, `5` multiplied out, `6` powers of one factor in a numerator. -/
abbrev Way := ℕ × Sp

/-- How many numbers have seven digits or more. -/
def long : Expr → ℕ
  | const c => if 6 < max (toString c.num.natAbs).length (toString c.den).length then 1 else 0
  | var | pi => 0
  | add a b | mul a b | div a b => long a + long b
  | neg a | pow a _ | exp a | log a | root a _ | fn _ a => long a

/-- The spellings that are at most `slack` percent longer than the shortest one count as equally long. Of these the one with the fewest long
numbers, then by length, kind and spelling. Powers of a factor inside a numerator count only where nothing is shorter. -/
def choose (slack : ℕ) (l : List Way) : Option Sp :=
  let m := (l.map (·.2.1)).min?.getD 0
  let l := (l.filter fun w => if w.1 = 6 then w.2.1 = m else 100 * w.2.1 ≤ (100 + slack) * m).map fun w => ((long (Order.sumE w.2.2), w.2.1, w.1), w.2)
  let lt (a b : ℕ × ℕ × ℕ) : Bool := a.1 < b.1 || a.1 = b.1 && (a.2.1 < b.2.1 || a.2.1 = b.2.1 && a.2.2 < b.2.2)
  match l with
  | [] => none
  | w :: r => some (r.foldl (fun a b => if lt b.1 a.1 || b.1 = a.1 && earlier (str b.2) (str a.2) then b else a) w).2

theorem best_mem {l : List Sp} {s : Sp} (h : best l = some s) : s ∈ l := by
  cases l with
  | nil => cases h
  | cons a l =>
    simp only [best, Option.some.injEq] at h
    have key : ∀ (l : List Sp) (a : Sp), l.foldl (fun a b => if b.1 < a.1 then b else a) a ∈ a :: l := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        intro a
        rw [List.foldl_cons]
        have := ih (if b.1 < a.1 then b else a)
        split_ifs at this ⊢ <;> simp only [List.mem_cons] at this ⊢ <;> tauto
    exact h ▸ key l a

theorem choose_mem {k : ℕ} {l : List Way} {s : Sp} (h : choose k l = some s) : ∃ w ∈ l, w.2 = s := by
  have key : ∀ (f : ((ℕ × ℕ × ℕ) × Sp) → ((ℕ × ℕ × ℕ) × Sp) → Bool) (l : List ((ℕ × ℕ × ℕ) × Sp)) (a : (ℕ × ℕ × ℕ) × Sp),
      l.foldl (fun a b => if f a b then b else a) a ∈ a :: l := by
    intro f l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro a
      rw [List.foldl_cons]
      have := ih (if f a b then b else a)
      split_ifs at this ⊢ <;> simp only [List.mem_cons] at this ⊢ <;> tauto
  unfold choose at h
  simp only at h
  split at h
  · cases h
  · next w r hl =>
    simp only [Option.some.injEq] at h
    have := h ▸ (List.mem_map_of_mem (f := Prod.snd) (key _ r w))
    rw [← hl, List.map_map] at this
    obtain ⟨u, hu, e⟩ := List.mem_map.1 this
    exact ⟨u, List.mem_of_mem_filter hu, e⟩

/-! ### Factors -/

/-- `v² = r(u)`, for the two atoms of a normal form. -/
structure Sys where
  u : ℕ
  v : ℕ
  r : Poly

/-- Two factors with one multiplicity as one, as long as that is shorter: `(x + 1) (x - 1)` is `x² - 1`. -/
def join (at_ : ℕ → Expr) : ℕ → List (Poly × ℕ) → List (Poly × ℕ)
  | 0, fs => fs
  | n + 1, fs =>
    let len (p : Poly) : ℕ := size (polyE at_ p)
    let l := fs.zipIdx.flatMap fun (f, i) => (fs.drop (i + 1)).filterMap fun g => if f.2 ≠ g.2 then none else
      let p := PP.mul f.1 g.1
      if len p < len f.1 + len g.1 then some (len p, f, g, p) else none
    match l with
    | [] => fs
    | a :: l =>
      let (_, f, g, p) := l.foldl (fun a b => if b.1 < a.1 then b else a) a
      join at_ n ((p, f.2) :: fs.filter fun h => h ≠ f && h ≠ g)

/-- `p = c · m · v ^ (2 k) · q`, and the factors of `q`: as found, and, with `full`, the irreducible ones. -/
structure Factors where
  c : ℚ
  m : Mono
  k : ℕ
  q : Poly
  fs : List (Poly × ℕ)
  is : List (Poly × ℕ)

def factorize (S : Option Sys) (hints : List Poly) (p : Poly) (full : Bool := true) : Factors :=
  let c := PP.content p * (if (p.head?.map (·.1)).getD 1 < 0 then -1 else 1)
  let m := PP.monoContent p
  let (m, q) := match PP.div? (PP.smul (1 / c) p) [(1, m)] with
    | some q => (m, q)
    | none => ([], PP.smul (1 / c) p)
  let (k, q) := match S with
    | some S => count S.r 30 q
    | none => (0, q)
  let fs := if q.length < 2 ∨ 60 < q.length then [] else factorsOf hints q
  ⟨c, m, k, q, fs, if full then irreducible fs else fs⟩

/-- The value of `r` in `v² = r`. -/
noncomputable def relVal (v : ℕ → ℝ) (S : Option Sys) : ℝ := S.elim 1 fun S => Poly.eval v S.r

/-- **Splitting off a constant, a monomial and powers of `v²`.** -/
theorem factorize_spec (S : Option Sys) (hints : List Poly) (p : Poly) (full : Bool) (v : ℕ → ℝ) :
    (factorize S hints p full).c ≠ 0 ∧ (S = none → (factorize S hints p full).k = 0) ∧
    Poly.eval v p = (factorize S hints p full).c * Mono.eval v (factorize S hints p full).m *
      relVal v S ^ (factorize S hints p full).k * Poly.eval v (factorize S hints p full).q := by
  have hc : PP.content p * (if (p.head?.map (·.1)).getD 1 < 0 then -1 else 1) ≠ 0 :=
    mul_ne_zero (PP.content_pos p).ne' (by split_ifs <;> norm_num)
  unfold factorize
  simp only
  generalize PP.content p * (if (p.head?.map (·.1)).getD 1 < 0 then -1 else 1) = c at *
  have hp : Poly.eval v p = c * Poly.eval v (PP.smul (1 / c) p) := by
    have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    rw [PP.eval_smul]; push_cast; field_simp
  have key : ∀ q : Poly, Poly.eval v q = relVal v S ^ (match S with
      | some S => count S.r 30 q
      | none => (0, q)).1 * Poly.eval v (match S with
      | some S => count S.r 30 q
      | none => (0, q)).2 := by
    intro q
    cases S with
    | none => simp
    | some S => exact count_spec S.r v 30 q
  refine ⟨hc, fun h => by subst h; rfl, ?_⟩
  split
  · next q hq =>
    rw [hp, PP.eval_div? hq v, key q]; simp; ring
  · rw [hp, key (PP.smul (1 / c) p)]; simp [Mono.eval]; ring

/-- The constant, the monomial and the powers of `v`. -/
def front (at_ : ℕ → Expr) (S : Option Sys) (F : Factors) : Expr := match S with
  | some S => if F.k = 0 then termE at_ (F.c, F.m) else smulE (termE at_ (F.c, F.m)) (pow (at_ S.v) (2 * F.k))
  | none => termE at_ (F.c, F.m)

/-- `e · q` with `q` as the product of `fs`. -/
def inFactors (at_ : ℕ → Expr) (e : Expr) (q : Poly) (fs : List (Poly × ℕ)) : Option Expr :=
  if fs = [] ∨ fs.map (·.2) = [1] then none else (constant fs q).map fun k =>
    fs.foldl (fun e f => smulE e (if f.2 = 1 then polyE at_ f.1 else pow (polyE at_ f.1) f.2)) (smulE (const k) e)

/-- `e · q` with `q` in powers of `r`. -/
def inPowers (at_ : ℕ → Expr) (e : Expr) (q r : Poly) : Option Expr :=
  let l := powersOf r q
  if l = [] then none else
    let a := l.foldl (fun a ck => min a ck.2) 99
    let s := l.foldl (fun e ck => sadd e (smulE (polyE at_ ck.1) (if ck.2 = a then const 1 else pow (polyE at_ r) (ck.2 - a)))) (const 0)
    some (smulE (if a = 0 then e else smulE e (pow (polyE at_ r) a)) s)

/-- The spellings of a polynomial `p` as one product: its monomial factor, powers of `v`, and the rest multiplied out, in factors, or in
powers of one of `qs`; with `0` for a product of factors, `1` for multiplied out, `6` for powers. -/
def products (at_ : ℕ → Expr) (S : Option Sys) (qs : List Poly) (p : Poly) (F : Factors) : List (ℕ × Expr) :=
  let e := front at_ S F
  let split (fs : List (Poly × ℕ)) : List (ℕ × Expr) := (inFactors at_ e F.q fs).toList.map (0, ·)
  let one : ℕ := if (F.is.map (·.2)).sum ≤ 1 then 0 else 1
  let whole := if F.k = 0 then none else (PP.div? (PP.smul (1 / F.c) p) [(1, F.m)]).map fun q => smulE (termE at_ (F.c, F.m)) (polyE at_ q)
  (one, smulE e (polyE at_ F.q)) :: (if F.m = [] then [] else [(1, polyE at_ p)]) ++ whole.toList.map (1, ·) ++ split F.fs ++
    (if F.is.length = F.fs.length then [] else split F.is ++ split (join at_ 8 F.is)) ++ qs.flatMap fun r => (inPowers at_ e F.q r).toList.map (6, ·)

theorem foldl_min_le {α : Type} (f : α → ℕ) : ∀ (l : List α) (n : ℕ), l.foldl (fun a c => min a (f c)) n ≤ n ∧
    ∀ c ∈ l, l.foldl (fun a c => min a (f c)) n ≤ f c
  | [], n => by simp
  | c :: l, n => by
    have := foldl_min_le f l (min n (f c))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨this.1.trans (min_le_left _ _), this.1.trans (min_le_right _ _), this.2⟩

section
variable {at_ : ℕ → Expr} {x : ℝ} (h : ∀ i, Good (at_ i) x)
include h

/-- **A product of factors.** -/
theorem is_inFactors {e e' : Expr} {y : ℝ} {q : Poly} {fs : List (Poly × ℕ)} (he : Is x e y) (h1 : inFactors at_ e q fs = some e') :
    Is x e' (y * Poly.eval (vals at_ x) q) := by
  unfold inFactors at h1
  split_ifs at h1
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h1
  have := Is.prod (l := fs) (f := fun f => if f.2 = 1 then polyE at_ f.1 else pow (polyE at_ f.1) f.2)
    (g := fun f => Poly.eval (vals at_ x) f.1 ^ f.2) ((Is.const x k).smulE he) fun f _ => by
      split_ifs with h1
      · rw [h1, pow_one]; exact is_polyE h _
      · exact (is_polyE h _).pow _
  rw [constant_spec _ hk]
  convert this using 1
  rw [prodVal]; ring

/-- **A sum over the powers of a factor.** -/
theorem is_inPowers {e e' : Expr} {y : ℝ} {q r : Poly} (he : Is x e y) (h1 : inPowers at_ e q r = some e') :
    Is x e' (y * Poly.eval (vals at_ x) q) := by
  unfold inPowers at h1
  simp only at h1
  split_ifs at h1 with hne
  all_goals
    rw [← Option.some.inj h1]
    have hq := powersOf_spec hne (vals at_ x)
    generalize powersOf r q = l at *
    have hmin := (foldl_min_le (·.2) l 99).2
    generalize l.foldl (fun a ck => min a ck.2) 99 = a at *
    have hsum := Is.sum (l := l) (f := fun ck => smulE (polyE at_ ck.1) (if ck.2 = a then const 1 else pow (polyE at_ r) (ck.2 - a)))
      (g := fun ck => Poly.eval (vals at_ x) ck.1 * Poly.eval (vals at_ x) r ^ (ck.2 - a)) (Is.const x 0) fun ck hck => by
        refine (is_polyE h _).smulE ?_
        split_ifs with h0
        · rw [h0, Nat.sub_self, pow_zero]; simpa using Is.const x 1
        · exact (is_polyE h _).pow _
    have key : powVal (vals at_ x) (Poly.eval (vals at_ x) r) l = Poly.eval (vals at_ x) r ^ a *
        (((0 : ℚ) : ℝ) + (l.map fun ck => Poly.eval (vals at_ x) ck.1 * Poly.eval (vals at_ x) r ^ (ck.2 - a)).sum) := by
      rw [powVal, Rat.cast_zero, zero_add, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun ck hck => ?_
      rw [← Nat.sub_add_cancel (hmin ck hck), pow_add, Nat.add_sub_cancel]; ring
    rw [hq, key, ← mul_assoc]
  · next h0 => rw [h0, pow_zero, mul_one]; subst h0; exact he.smulE hsum
  · exact (he.smulE ((is_polyE h _).pow _)).smulE hsum

/-- **Products.** Every spelling of a polynomial as a product has its value. -/
theorem is_products {S : Option Sys} (hS : ∀ s ∈ S, vals at_ x s.v ^ 2 = Poly.eval (vals at_ x) s.r) (qs : List Poly) (hints : List Poly)
    (p : Poly) (full : Bool) :
    ∀ w ∈ products at_ S qs p (factorize S hints p full), Is x w.2 (Poly.eval (vals at_ x) p) := by
  obtain ⟨hc, hk, hF⟩ := factorize_spec S hints p full (vals at_ x)
  generalize factorize S hints p full = F at *
  have h1 : Is x (termE at_ (F.c, F.m)) (F.c * Mono.eval (vals at_ x) F.m) := is_termE h _
  have h2 : Is x (front at_ S F) (F.c * Mono.eval (vals at_ x) F.m * relVal (vals at_ x) S ^ F.k) := by
    unfold front
    split
    · next s =>
      split_ifs with h0
      · simpa [h0] using h1
      · have := h1.smulE (Is.pow ⟨h s.v, rfl⟩ (2 * F.k))
        rw [pow_mul, show eval (at_ s.v) x ^ 2 = _ from hS s rfl] at this
        exact this
    · simpa [relVal] using h1
  have hsplit : ∀ fs : List (Poly × ℕ), ∀ w ∈ (inFactors at_ (front at_ S F) F.q fs).toList.map (0, ·), Is x w.2 (Poly.eval (vals at_ x) p) := by
    intro fs w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
    rw [hF]; exact is_inFactors h h2 (Option.mem_toList.1 he)
  intro w hw
  unfold products at hw
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap] at hw
  rcases hw with rfl | (((hw | hw) | hw) | hw) | hw
  · rw [hF]; exact h2.smulE (is_polyE h _)
  · split_ifs at hw
    · cases hw
    · rw [List.mem_singleton.1 hw]; exact is_polyE h p
  · split_ifs at hw
    · cases hw
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 he)
      have e := PP.eval_div? hq (vals at_ x)
      rw [PP.eval_smul] at e
      have hc' : (F.c : ℝ) ≠ 0 := by exact_mod_cast hc
      convert h1.smulE (is_polyE h q) using 1
      push_cast at e
      simp only [Poly.eval_cons, Poly.eval_nil, Rat.cast_one, one_mul, add_zero] at e
      field_simp at e
      rw [e]; ring
  · exact hsplit _ w hw
  · split_ifs at hw
    · cases hw
    · exact (List.mem_append.1 hw).elim (hsplit _ w) (hsplit _ w)
  · obtain ⟨r, _, hw⟩ := hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
    rw [hF]; exact is_inPowers h h2 (Option.mem_toList.1 he)

end

/-- The terms of `n` by their part in the atoms outside `vs`. -/
def groups (vs : List ℕ) (n : Poly) : List Poly := (n.map part).dedup.map fun m => n.filter (part · = m)
where
  part (t : ℚ × Mono) : Mono := Mono.trim (t.2.zipIdx.map fun ei => if vs.contains ei.2 then 0 else ei.1)

theorem sum_map_div {α : Type} (f : α → ℝ) (d : ℝ) (l : List α) : (l.map fun a => f a / d).sum = (l.map f).sum / d := by
  simp only [div_eq_mul_inv, List.sum_map_mul_right]

theorem sum_groups {α β : Type} [DecidableEq β] (k : α → β) (f : α → ℝ) (n : List α) :
    ((n.map k).dedup.map fun m => ((n.filter (k · = m)).map f).sum).sum = (n.map f).sum := by
  have key : ∀ (ks : List β), ks.Nodup → ∀ n : List α, (∀ a ∈ n, k a ∈ ks) →
      (ks.map fun m => ((n.filter (k · = m)).map f).sum).sum = (n.map f).sum := by
    intro ks hks n
    induction n with
    | nil => intro _; simp
    | cons a n ih =>
      intro h
      have h1 : ∀ m, (((a :: n).filter (k · = m)).map f).sum = (if m = k a then f a else 0) + ((n.filter (k · = m)).map f).sum := by
        intro m
        by_cases hm : k a = m
        · simp [hm]
        · simp [hm, Ne.symm hm]
      simp only [h1, List.sum_map_add, ih fun b hb => h b (List.mem_cons_of_mem _ hb), List.map_cons, List.sum_cons]
      congr 1
      have h2 := h a List.mem_cons_self
      clear h h1 ih
      induction ks with
      | nil => cases h2
      | cons m ks ih =>
        rw [List.nodup_cons] at hks
        rw [List.map_cons, List.sum_cons]
        by_cases hm : m = k a
        · have : ∀ b ∈ ks, (if b = k a then f a else 0) = 0 := fun b hb => ite_eq_right fun hb' => hks.1 (by rw [hm, ← hb']; exact hb)
          rw [ite_eq_left hm, List.map_congr_left this]; simp
        · rw [ite_eq_right hm, zero_add]
          exact ih hks.2 ((List.mem_cons.1 h2).resolve_left (Ne.symm hm))
  exact key _ (List.nodup_dedup _) n fun a ha => List.mem_dedup.2 (List.mem_map_of_mem ha)

/-- **Collecting.** The groups add up to the polynomial. -/
theorem sum_groups_eq (vs : List ℕ) (n : Poly) (v : ℕ → ℝ) : ((groups vs n).map (Poly.eval v)).sum = Poly.eval v n := by
  rw [groups, List.map_map]
  exact sum_groups (groups.part vs) (fun t : ℚ × Mono => (t.1 : ℝ) * Mono.eval v t.2) n

/-! ### Fractions -/

/-- One fraction. -/
def oneFrac (at_ : ℕ → Expr) (S : Option Sys) (qs : List Poly) (g : Frac) (N D : Factors) : List Way :=
  let n := pick (products at_ S qs g.1 N)
  if g.2 = PP.one then n.map fun w => (if w.1 = 1 then 5 else w.1, w.2) else
    let d := pick (products at_ S [] g.2 D)
    n.flatMap fun a => d.map fun b => (if b.1 = 1 then 5 else a.1, sp (div (Order.sumE a.2.2) (Order.sumE b.2.2)))
where
  /-- The shortest one of each kind. -/
  pick (l : List (ℕ × Expr)) : List Way := [0, 1, 6].filterMap fun k =>
    (best ((l.filter (·.1 = k)).map (sp ·.2))).map fun s => (k, s)

/-- The shortest spelling as one fraction. -/
def short (at_ : ℕ → Expr) (S : Option Sys) (hints : List Poly) (g : Frac) : Expr :=
  match choose 0 (oneFrac at_ S [] g (factorize S hints g.1) (factorize S hints g.2)) with
  | some s => Order.sumE s.2
  | none => fracE at_ g

/-- The fractions with the numerators `ns` and one denominator. -/
def splitE (at_ : ℕ → Expr) (S : Option Sys) (hints : List Poly) (ns : List Poly) (d : Poly) : Expr :=
  ns.foldl (fun e p => sadd e (short at_ S hints (Frac.mk p d))) (const 0)

/-- `n / d` as a sum over the powers of `q`. -/
def powersE (at_ : ℕ → Expr) (S : Option Sys) (hints : List Poly) (q : Poly) (g : Frac) : Option Expr :=
  let l := powersOf q g.1
  if l = [] then none else
    let m := (count q 60 g.2).1
    let r := (count q 60 g.2).2
    some (l.foldl (fun e ck =>
      let a := short at_ S hints (Frac.mk ck.1 r)
      sadd e (if ck.2 = m then a else if m < ck.2 then smulE a (pow (polyE at_ q) (ck.2 - m)) else div a (pow (polyE at_ q) (m - ck.2)))) (const 0))

/-- Partial fractions. -/
def partsE (at_ : ℕ → Expr) (S : Option Sys) (hints : List Poly) (ds : List (Poly × ℕ)) (g : Frac) : Option Expr :=
  (partialFractions g.1 g.2 ds).map fun r =>
    r.2.foldl (fun e t => sadd e (div (short at_ S hints (t.1, PP.one)) (pow (polyE at_ t.2.1) t.2.2))) (polyE at_ r.1)

/-- Only the polynomial split off. -/
def quotE (at_ : ℕ → Expr) (S : Option Sys) (hints : List Poly) (g : Frac) : Option Expr :=
  match PP.vars g.2 with
  | [i] => match divMod i g.1 g.2 with
    | some r => if r.1 = [] ∨ r.2 = [] then none else some (sadd (polyE at_ r.1) (short at_ S hints (Frac.mk r.2 g.2)))
    | none => none
  | _ => none

/-- The spellings of `g` as a sum, over the powers of one of `qs` or with the denominator in the factors `ds`. -/
def sums (at_ : ℕ → Expr) (S : Option Sys) (hints qs : List Poly) (ds : List (Poly × ℕ)) (g : Frac) : List (ℕ × Expr) :=
  -- the terms with one power of `x` and the other functions together, or with one product of the other functions
  let inner := PP.vars g.2 ++ S.elim [] fun S => [S.u, S.v]
  let split (vs : List ℕ) : List (ℕ × Expr) :=
    let gs := groups vs g.1
    if gs.length < 2 ∨ gs.length = g.1.length then [] else [(if g.2 = PP.one then 0 else 3, splitE at_ S hints gs g.2)]
  let mono := (S.elim g.2 fun S => (count S.r 30 g.2).2).length = 1
  split inner ++ split (0 :: inner) ++
    (if g.2 = PP.one then [(5, polyE at_ g.1)] else if mono then [(3, splitE at_ S hints (g.1.map ([·])) g.2)] else []) ++
    qs.filterMap (fun q => (powersE at_ S hints q g).map fun e => (if g.2 = PP.one then 2 else 4, e)) ++
    (if ds = [] then [] else (partsE at_ S hints ds g).toList.map (4, ·)) ++ (quotE at_ S hints g).toList.map (4, ·)

/-- The spellings of `g`; the numerator has a multiple factor if `full` does not hold. -/
def spell (at_ : ℕ → Expr) (S : Option Sys) (hints : List Poly) (full : Bool) (g : Frac) : List Way :=
  let N := factorize S hints g.1 full
  let D := factorize S hints g.2
  let ds := (D.m.zipIdx.filterMap fun ei => if ei.1 = 0 then none else some (Poly.atom ei.2, ei.1)) ++
    (match S with
      | some S => if D.k = 0 then [] else irreducible [(S.r, D.k)]
      | none => []) ++ D.is
  let qs := ((D.is ++ N.is).map (·.1) ++ hints.flatMap fun h => if h.length < 2 ∨ 8 < h.length then [] else Factor.irreducible h).dedup
  let qs := (qs.filter fun q => 1 < q.length && (PP.vars q).length = 1).take 6
  oneFrac at_ S qs g N D ++ (if g.1.length < 2 then [] else sums at_ S hints qs ds g).map fun w => (w.1, sp w.2)

/-- The order keeps the value. -/
theorem is_sp {x : ℝ} {e : Expr} {y : ℝ} (h : Is x e y) : Order.Sums x (sp e).2 y := Order.sum_sums (Order.terms_sums h)

section
variable {at_ : ℕ → Expr} {x : ℝ} (h : ∀ i, Good (at_ i) x) {S : Option Sys}
  (hS : ∀ s ∈ S, vals at_ x s.v ^ 2 = Poly.eval (vals at_ x) s.r) (hints : List Poly)
include h hS

omit h hS in
theorem is_pick {l : List (ℕ × Expr)} {y : ℝ} (hl : ∀ w ∈ l, Is x w.2 y) : ∀ w ∈ oneFrac.pick l, Order.Sums x w.2.2 y := by
  intro w hw
  obtain ⟨k, _, hw⟩ := List.mem_filterMap.1 hw
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (best_mem hs)
  exact is_sp (hl e (List.mem_of_mem_filter he))

/-- **One fraction.** -/
theorem is_oneFrac (qs : List Poly) (full : Bool) {g : Frac} (hg : Poly.eval (vals at_ x) g.2 ≠ 0) :
    ∀ w ∈ oneFrac at_ S qs g (factorize S hints g.1 full) (factorize S hints g.2),
      Order.Sums x w.2.2 (Poly.eval (vals at_ x) g.1 / Poly.eval (vals at_ x) g.2) := by
  have hn := is_pick (is_products h hS qs hints g.1 full)
  have hd := is_pick (is_products h hS [] hints g.2 true)
  intro w hw
  unfold oneFrac at hw
  simp only at hw
  split_ifs at hw with h1
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    rw [h1, PP.eval_one, div_one]; exact hn a ha
  · obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hw
    exact is_sp ((Order.sumE_is (hn a ha)).div (Order.sumE_is (hd b hb)) hg)

theorem is_short {g : Frac} (hg : Poly.eval (vals at_ x) g.2 ≠ 0) :
    Is x (short at_ S hints g) (Poly.eval (vals at_ x) g.1 / Poly.eval (vals at_ x) g.2) := by
  unfold short
  split
  · next s hs =>
    obtain ⟨w, hw, rfl⟩ := choose_mem hs
    exact Order.sumE_is (is_oneFrac h hS hints [] true hg w hw)
  · unfold fracE
    split_ifs with h1
    · rw [h1, PP.eval_one, div_one]; exact is_polyE h _
    · exact (is_polyE h _).div (is_polyE h _) hg

theorem is_short_mk {n d : Poly} (hd : Poly.eval (vals at_ x) d ≠ 0) :
    Is x (short at_ S hints (Frac.mk n d)) (Poly.eval (vals at_ x) n / Poly.eval (vals at_ x) d) := by
  have := Frac.mk_spec (n := n) hd
  rw [← this.2]; exact is_short h hS hints this.1

/-- **Splitting a fraction** by the terms of its numerator. -/
theorem is_splitE (ns : List Poly) {d : Poly} (hd : Poly.eval (vals at_ x) d ≠ 0) :
    Is x (splitE at_ S hints ns d) ((ns.map (Poly.eval (vals at_ x))).sum / Poly.eval (vals at_ x) d) := by
  have := Is.sum (l := ns) (Is.const x 0) fun p _ => is_short_mk h hS hints (n := p) hd
  rw [Rat.cast_zero, zero_add] at this
  rwa [sum_map_div] at this

/-- **Powers of a factor**, over a denominator. -/
theorem is_powersE {q : Poly} {g : Frac} {e : Expr} (he : powersE at_ S hints q g = some e) (hg : Poly.eval (vals at_ x) g.2 ≠ 0) :
    Is x e (Poly.eval (vals at_ x) g.1 / Poly.eval (vals at_ x) g.2) := by
  unfold powersE at he
  simp only at he
  split_ifs at he with h1
  rw [← Option.some.inj he, powersOf_spec h1 (vals at_ x)]
  have hc := count_spec q (vals at_ x) 60 g.2
  generalize powersOf q g.1 = l
  generalize (count q 60 g.2).1 = m at *
  generalize (count q 60 g.2).2 = r at *
  rw [hc] at hg ⊢
  obtain ⟨hq, hr⟩ := mul_ne_zero_iff.1 hg
  have := Is.sum (l := l) (Is.const x 0) (f := fun ck => if ck.2 = m then short at_ S hints (Frac.mk ck.1 r) else
      if m < ck.2 then smulE (short at_ S hints (Frac.mk ck.1 r)) (pow (polyE at_ q) (ck.2 - m)) else
        div (short at_ S hints (Frac.mk ck.1 r)) (pow (polyE at_ q) (m - ck.2)))
      (g := fun ck => Poly.eval (vals at_ x) ck.1 * Poly.eval (vals at_ x) q ^ ck.2 / (Poly.eval (vals at_ x) q ^ m * Poly.eval (vals at_ x) r))
      fun ck _ => by
    have ha := is_short_mk h hS hints (n := ck.1) hr
    have hp := is_polyE h q
    split_ifs with h2 h3
    · convert ha using 1; rw [h2]; field_simp
    · convert ha.smulE (hp.pow (ck.2 - m)) using 1
      rw [← pow_mul_pow_sub _ h3.le]; field_simp
    · have h4 : ck.2 ≤ m := not_lt.1 h3
      rw [← pow_mul_pow_sub _ h4] at hq ⊢
      obtain ⟨hq2, hq1⟩ := mul_ne_zero_iff.1 hq
      convert ha.div (hp.pow (m - ck.2)) hq1 using 1
      field_simp
  rw [Rat.cast_zero, zero_add] at this
  rwa [sum_map_div] at this

/-- **Partial fractions.** -/
theorem is_partsE {ds : List (Poly × ℕ)} {g : Frac} {e : Expr} (he : partsE at_ S hints ds g = some e) (hg : Poly.eval (vals at_ x) g.2 ≠ 0) :
    Is x e (Poly.eval (vals at_ x) g.1 / Poly.eval (vals at_ x) g.2) := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 he
  obtain ⟨h1, h2⟩ := partialFractions_spec hr hg
  rw [h1]
  refine Is.sum (is_polyE h _) (f := fun t : Poly × Poly × ℕ => div (short at_ S hints (t.1, PP.one)) (pow (polyE at_ t.2.1) t.2.2))
    (g := fun t => Poly.eval (vals at_ x) t.1 / Poly.eval (vals at_ x) t.2.1 ^ t.2.2) fun t ht => ?_
  have := is_short h hS hints (g := (t.1, PP.one)) (by simp [PP.eval_one])
  simp only [PP.eval_one, div_one] at this
  exact this.div ((is_polyE h _).pow _) (h2 t ht)

/-- **Splitting off the polynomial part.** -/
theorem is_quotE {g : Frac} {e : Expr} (he : quotE at_ S hints g = some e) (hg : Poly.eval (vals at_ x) g.2 ≠ 0) :
    Is x e (Poly.eval (vals at_ x) g.1 / Poly.eval (vals at_ x) g.2) := by
  unfold quotE at he
  split at he
  · split at he
    · next r hr =>
      split_ifs at he
      cases he
      have := (is_polyE h r.1).sadd (is_short_mk h hS hints (n := r.2) hg)
      convert this using 1
      rw [divMod_spec hr (vals at_ x)]; field_simp
    · cases he
  · cases he

theorem is_sums (qs : List Poly) (ds : List (Poly × ℕ)) {g : Frac} (hg : Poly.eval (vals at_ x) g.2 ≠ 0) :
    ∀ w ∈ sums at_ S hints qs ds g, Is x w.2 (Poly.eval (vals at_ x) g.1 / Poly.eval (vals at_ x) g.2) := by
  have hsplit : ∀ vs, Is x (splitE at_ S hints (groups vs g.1) g.2) (Poly.eval (vals at_ x) g.1 / Poly.eval (vals at_ x) g.2) := fun vs => by
    have := is_splitE h hS hints (groups vs g.1) hg
    rwa [sum_groups_eq] at this
  intro w hw
  unfold sums at hw
  simp only [List.mem_append] at hw
  rcases hw with ((((hw | hw) | hw) | hw) | hw) | hw
  · split_ifs at hw <;> simp only [List.not_mem_nil, List.mem_singleton] at hw <;> subst hw <;> exact hsplit _
  · split_ifs at hw <;> simp only [List.not_mem_nil, List.mem_singleton] at hw <;> subst hw <;> exact hsplit _
  · split_ifs at hw with h2 h3
    · rw [List.mem_singleton.1 hw, h2, PP.eval_one, div_one]; exact is_polyE h _
    · rw [List.mem_singleton.1 hw]
      have := is_splitE h hS hints (g.1.map ([·])) hg
      rw [List.map_map] at this
      convert this using 2
      simp [Poly.eval, Function.comp_def]
    · cases hw
  · obtain ⟨q, _, hq⟩ := List.mem_filterMap.1 hw
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact is_powersE h hS hints he hg
  · split_ifs at hw
    · cases hw
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
      exact is_partsE h hS hints (Option.mem_toList.1 he) hg
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
    exact is_quotE h hS hints (Option.mem_toList.1 he) hg

/-- **Every spelling of a fraction** is defined and has the value of the fraction wherever the atoms are defined and the denominator is not
zero. -/
theorem is_spell (full : Bool) {g : Frac} (hg : Poly.eval (vals at_ x) g.2 ≠ 0) :
    ∀ w ∈ spell at_ S hints full g, Order.Sums x w.2.2 (Poly.eval (vals at_ x) g.1 / Poly.eval (vals at_ x) g.2) := by
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · exact is_oneFrac h hS hints _ full hg w hw
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    refine is_sp ?_
    by_cases h1 : g.1.length < 2
    · rw [ite_eq_left h1] at hu; cases hu
    · rw [ite_eq_right h1] at hu; exact is_sums h hS hints _ _ hg u hu

end

end AntiderivCheck.RealForm.Short
