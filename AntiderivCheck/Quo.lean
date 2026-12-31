import AntiderivCheck.Reduce

/-!
# Quotients with factored denominators

`Quo` is a numerator with a list of factors `p ^ e`, `e` an integer. Sums need no gcd, products and inverses only move
exponents, and numerators are kept in normal form for the relations `r ^ q = nu`. `toQ A rs e` writes `e` this way and
`eval_toQ` is its soundness: the factors do not vanish and the value is that of `e`, wherever `e` is good.
-/

namespace AntiderivCheck

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

/-- `(i, q, nu)`: the value of atom `i` to the power `q` is `nu`. -/
abbrev MRel := ℕ × ℕ × Poly

def MRelOK (v : ℕ → ℝ) (r : MRel) : Prop := v r.1 ^ r.2.1 = Poly.eval v r.2.2

/-- Use one relation where it applies. -/
def mstep (r : MRel) (p : Poly) : Poly :=
  if p.any (fun t => r.2.1 ≤ t.2.getD r.1 0) then rstep r.1 r.2.1 r.2.2 PP.one p else p

/-- Normal form for the relations. -/
def mred (rs : List MRel) : ℕ → Poly → Poly
  | 0, p => p
  | n + 1, p => let p' := rs.foldl (fun a r => mstep r a) p; if p' = p then p else mred rs n p'

theorem eval_mstep {v : ℕ → ℝ} {r : MRel} (h : MRelOK v r) (p : Poly) : Poly.eval v (mstep r p) = Poly.eval v p := by
  unfold mstep
  split_ifs
  · rw [eval_rstep (by simpa [MRelOK, PP.eval_one] using h), PP.eval_one, one_mul]
  · rfl

theorem eval_mred {v : ℕ → ℝ} {rs : List MRel} (h : ∀ r ∈ rs, MRelOK v r) (n : ℕ) (p : Poly) :
    Poly.eval v (mred rs n p) = Poly.eval v p := by
  have key : ∀ (l : List MRel), (∀ r ∈ l, MRelOK v r) → ∀ p, Poly.eval v (l.foldl (fun a r => mstep r a) p) = Poly.eval v p := by
    intro l
    induction l with
    | nil => intro _ p; rfl
    | cons r l ih =>
      intro hl p
      rw [List.foldl_cons, ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)), eval_mstep (hl r List.mem_cons_self)]
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [mred]
    split_ifs
    · rfl
    · rw [ih, key rs h]

/-- Product in normal form. -/
def mmul (rs : List MRel) (a b : Poly) : Poly := mred rs 40 (PP.mul a b)

def mpow (rs : List MRel) (a : Poly) : ℕ → Poly
  | 0 => PP.one
  | 1 => a
  | n + 2 => mmul rs (mpow rs a (n + 1)) a

theorem eval_mmul {v : ℕ → ℝ} {rs : List MRel} (h : ∀ r ∈ rs, MRelOK v r) (a b : Poly) :
    Poly.eval v (mmul rs a b) = Poly.eval v a * Poly.eval v b := by rw [mmul, eval_mred h, PP.eval_mul]

theorem eval_mpow {v : ℕ → ℝ} {rs : List MRel} (h : ∀ r ∈ rs, MRelOK v r) (a : Poly) :
    ∀ n, Poly.eval v (mpow rs a n) = Poly.eval v a ^ n
  | 0 => by simp [mpow, PP.eval_one]
  | 1 => by simp [mpow]
  | n + 2 => by rw [mpow, eval_mmul h, eval_mpow h a (n + 1)]; ring

/-- A list of factors `p ^ e`. -/
abbrev Facs := List (Poly × ℤ)

namespace Facs

noncomputable def eval (v : ℕ → ℝ) (l : Facs) : ℝ := (l.map fun t => Poly.eval v t.1 ^ t.2).prod

/-- No factor vanishes. -/
def NZ (v : ℕ → ℝ) (l : Facs) : Prop := ∀ t ∈ l, Poly.eval v t.1 ≠ 0

@[simp] theorem eval_nil (v : ℕ → ℝ) : eval v [] = 1 := rfl
@[simp] theorem eval_cons (v : ℕ → ℝ) (t : Poly × ℤ) (l : Facs) :
    eval v (t :: l) = Poly.eval v t.1 ^ t.2 * eval v l := by simp [eval]

/-- Take the factor `p` out: its exponent (`0` if absent) and the rest. -/
def take (p : Poly) : Facs → ℤ × Facs
  | [] => (0, [])
  | t :: l => if t.1 = p then (t.2, l) else let r := take p l; (r.1, t :: r.2)

theorem take_spec {v : ℕ → ℝ} (p : Poly) {l : Facs} (h : NZ v l) :
    NZ v (take p l).2 ∧ eval v l = Poly.eval v p ^ (take p l).1 * eval v (take p l).2 := by
  induction l with
  | nil => simp [take, NZ]
  | cons t l ih =>
    have hl : NZ v l := fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨h1, h2⟩ := ih hl
    unfold take
    split_ifs with hp
    · exact ⟨hl, by rw [eval_cons, hp]⟩
    · refine ⟨?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact h _ List.mem_cons_self
        · exact h1 s hs
      · simp only [eval_cons, h2]; ring

/-- Product of factor lists. -/
def mul : Facs → Facs → Facs
  | [], m => m
  | t :: l, m => let r := take t.1 m; if t.2 + r.1 = 0 then mul l r.2 else (t.1, t.2 + r.1) :: mul l r.2

theorem mul_spec {v : ℕ → ℝ} {l : Facs} : ∀ {m : Facs}, NZ v l → NZ v m →
    NZ v (mul l m) ∧ eval v (mul l m) = eval v l * eval v m := by
  induction l with
  | nil => intro m _ hm; exact ⟨hm, by simp [mul]⟩
  | cons t l ih =>
    intro m hl hm
    obtain ⟨h1, h2⟩ := take_spec t.1 hm
    have ht : Poly.eval v t.1 ≠ 0 := hl t List.mem_cons_self
    obtain ⟨h3, h4⟩ := ih (m := (take t.1 m).2) (fun s hs => hl s (List.mem_cons_of_mem _ hs)) h1
    unfold mul
    simp only
    split_ifs with h0
    · refine ⟨h3, ?_⟩
      rw [h4, h2, eval_cons]
      have : Poly.eval v t.1 ^ t.2 * Poly.eval v t.1 ^ (take t.1 m).1 = 1 := by rw [← zpow_add₀ ht, h0, zpow_zero]
      linear_combination (-(eval v l * eval v (take t.1 m).2)) * this
    · refine ⟨?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact ht
        · exact h3 s hs
      · rw [eval_cons, eval_cons, h4, h2, zpow_add₀ ht]; ring

/-- `(a, b, m)` with `l₁ = a m` and `l₂ = b m`, `a` and `b` polynomials. -/
def common (rs : List MRel) : Facs → Facs → Poly × Poly × Facs
  | [], m => right m
  | t :: l, m =>
    let u := take t.1 m
    let r := common rs l u.2
    if t.2 ≤ u.1 then (r.1, mmul rs (mpow rs t.1 (u.1 - t.2).toNat) r.2.1, t :: r.2.2)
    else (mmul rs (mpow rs t.1 (t.2 - u.1).toNat) r.1, r.2.1, (t.1, u.1) :: r.2.2)
where
  /-- The case `l₁ = 1`. -/
  right : Facs → Poly × Poly × Facs
    | [] => (PP.one, PP.one, [])
    | t :: l =>
      let r := right l
      if 0 ≤ t.2 then (r.1, mmul rs (mpow rs t.1 t.2.toNat) r.2.1, r.2.2)
      else (mmul rs (mpow rs t.1 (-t.2).toNat) r.1, r.2.1, t :: r.2.2)

theorem common_spec {v : ℕ → ℝ} {rs : List MRel} (h : ∀ r ∈ rs, MRelOK v r) {l : Facs} : ∀ {m : Facs}, NZ v l → NZ v m →
    NZ v (common rs l m).2.2 ∧ eval v l = Poly.eval v (common rs l m).1 * eval v (common rs l m).2.2 ∧
      eval v m = Poly.eval v (common rs l m).2.1 * eval v (common rs l m).2.2 := by
  have cz : ∀ {t : Poly × ℤ} {l : Facs}, Poly.eval v t.1 ≠ 0 → NZ v l → NZ v (t :: l) := by
    intro t l h1 h2 s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h1
    · exact h2 s hs
  have pz : ∀ {y : ℝ} {a b : ℤ}, y ≠ 0 → a ≤ b → y ^ b = y ^ (b - a).toNat * y ^ a := by
    intro y a b hy hab
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ hy]; congr 1; ring
  induction l with
  | nil =>
    intro m _ hm
    induction m with
    | nil => simp [common, common.right, NZ, PP.eval_one]
    | cons t m ih =>
      have ht := hm t List.mem_cons_self
      obtain ⟨h1, h2, h3⟩ := ih fun s hs => hm s (List.mem_cons_of_mem _ hs)
      simp only [common] at h1 h2 h3 ⊢
      unfold common.right
      simp only
      split_ifs with h0
      · refine ⟨h1, h2, ?_⟩
        rw [eval_cons, h3, eval_mmul h, eval_mpow h, ← zpow_natCast, Int.toNat_of_nonneg h0]; ring
      · refine ⟨cz ht h1, ?_, ?_⟩
        · have := pz (a := t.2) (b := 0) ht (by omega)
          rw [zero_sub, zpow_zero] at this
          rw [eval_cons, eval_mmul h, eval_mpow h, h2]
          linear_combination (Poly.eval v (common.right rs m).1 * eval v (common.right rs m).2.2) * this
        · rw [eval_cons, eval_cons, h3]; ring
  | cons t l ih =>
    intro m hl hm
    have ht := hl t List.mem_cons_self
    obtain ⟨g1, g2⟩ := take_spec t.1 hm
    obtain ⟨h1, h2, h3⟩ := ih (m := (take t.1 m).2) (fun s hs => hl s (List.mem_cons_of_mem _ hs)) g1
    unfold common
    simp only
    split_ifs with h0
    · refine ⟨cz ht h1, ?_, ?_⟩
      · rw [eval_cons, eval_cons, h2]; ring
      · rw [g2, eval_cons, eval_mmul h, eval_mpow h, h3, pz ht h0]; ring
    · refine ⟨cz ht h1, ?_, ?_⟩
      · rw [eval_cons, eval_cons, eval_mmul h, eval_mpow h, h2, pz ht (by omega : (take t.1 m).1 ≤ t.2)]; ring
      · rw [g2, eval_cons, h3]; ring

end Facs

/-- `n * ∏ p ^ e`. -/
abbrev Quo := Poly × Facs

namespace Quo

/-- `q` has the value `y`, and its factors do not vanish. -/
def Is (v : ℕ → ℝ) (q : Quo) (y : ℝ) : Prop := Facs.NZ v q.2 ∧ y = Poly.eval v q.1 * Facs.eval v q.2

def add (rs : List MRel) (a b : Quo) : Quo :=
  if a.1 = [] then b else if b.1 = [] then a else
  let c := Facs.common rs a.2 b.2
  (PP.add (mmul rs a.1 c.1) (mmul rs b.1 c.2.1), c.2.2)

def mul (rs : List MRel) (a b : Quo) : Quo := (mmul rs a.1 b.1, Facs.mul a.2 b.2)

/-- `1 / a`: content and monomial content are split off (tested), the rest is one factor. -/
def inv (a : Quo) : Quo :=
  let c := PP.content a.1
  let m := PP.monoContent a.1
  let r := (PP.div? (PP.smul (1 / c) a.1) [(1, m)]).getD a.1
  let l : Facs := m.zipIdx.filterMap fun ei => if ei.1 = 0 then none else some (Poly.atom ei.2, -(ei.1 : ℤ))
  let neg : Facs := a.2.map fun t => (t.1, -t.2)
  if c ≠ 0 ∧ a.1 = PP.smul c (PP.mul [(1, m)] r) then
    (PP.ofRat (1 / c), Facs.mul (if r = PP.one then l else (r, -1) :: l) neg)
  else (PP.one, Facs.mul [(a.1, -1)] neg)

def pow (rs : List MRel) (a : Quo) (n : ℕ) : Quo := (mpow rs a.1 n, a.2.map fun t => (t.1, t.2 * n))

theorem add_is {v : ℕ → ℝ} {rs : List MRel} (h : ∀ r ∈ rs, MRelOK v r) {a b : Quo} {y z : ℝ} (ha : Is v a y)
    (hb : Is v b z) : Is v (add rs a b) (y + z) := by
  unfold add
  split_ifs with h0 h0'
  · rwa [ha.2, h0, Poly.eval_nil, zero_mul, zero_add]
  · rwa [hb.2, h0', Poly.eval_nil, zero_mul, add_zero]
  obtain ⟨h1, h2, h3⟩ := Facs.common_spec h ha.1 hb.1
  refine ⟨h1, ?_⟩
  simp only [PP.eval_add, eval_mmul h]
  rw [ha.2, hb.2, h2, h3]; ring

theorem mul_is {v : ℕ → ℝ} {rs : List MRel} (h : ∀ r ∈ rs, MRelOK v r) {a b : Quo} {y z : ℝ} (ha : Is v a y)
    (hb : Is v b z) : Is v (mul rs a b) (y * z) := by
  obtain ⟨h1, h2⟩ := Facs.mul_spec ha.1 hb.1
  refine ⟨h1, ?_⟩
  simp only [mul, eval_mmul h, h2]
  rw [ha.2, hb.2]; ring

theorem neg_facs {v : ℕ → ℝ} {l : Facs} (h : Facs.NZ v l) :
    Facs.NZ v (l.map fun t => (t.1, -t.2)) ∧ Facs.eval v (l.map fun t => (t.1, -t.2)) = (Facs.eval v l)⁻¹ := by
  induction l with
  | nil => simp [Facs.NZ]
  | cons t l ih =>
    obtain ⟨h1, h2⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    refine ⟨?_, ?_⟩
    · intro s hs
      simp only [List.map_cons, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact h t List.mem_cons_self
      · exact h1 s hs
    · simp only [List.map_cons, Facs.eval_cons, h2, zpow_neg, mul_inv]

theorem pow_facs {v : ℕ → ℝ} {l : Facs} (h : Facs.NZ v l) (n : ℕ) :
    Facs.NZ v (l.map fun t => (t.1, t.2 * n)) ∧ Facs.eval v (l.map fun t => (t.1, t.2 * n)) = Facs.eval v l ^ n := by
  induction l with
  | nil => simp [Facs.NZ]
  | cons t l ih =>
    obtain ⟨h1, h2⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    refine ⟨?_, ?_⟩
    · intro s hs
      simp only [List.map_cons, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact h t List.mem_cons_self
      · exact h1 s hs
    · simp only [List.map_cons, Facs.eval_cons, h2, zpow_mul, zpow_natCast, mul_pow]

theorem mono_facs (v : ℕ → ℝ) (m : Mono) (k : ℕ) (h : Mono.eval (fun i => v (i + k)) m ≠ 0) :
    let l : Facs := (m.zipIdx k).filterMap fun ei => if ei.1 = 0 then none else some (Poly.atom ei.2, -(ei.1 : ℤ))
    Facs.NZ v l ∧ Facs.eval v l = (Mono.eval (fun i => v (i + k)) m)⁻¹ := by
  induction m generalizing k with
  | nil => simp [Facs.NZ, Mono.eval]
  | cons e m ih =>
    simp only [Mono.eval, zero_add, ne_eq, mul_eq_zero, not_or] at h
    have e1 : (fun i => v (i + 1 + k)) = fun i => v (i + (k + 1)) := by funext i; congr 1; ring
    rw [e1] at h
    obtain ⟨h1, h2⟩ := ih (k + 1) h.2
    simp only [List.zipIdx_cons, List.filterMap_cons, Mono.eval, zero_add, e1]
    by_cases h0 : e = 0
    · simp only [h0, ite_true, pow_zero, one_mul]; exact ⟨h1, h2⟩
    · simp only [h0, ite_false]
      refine ⟨?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · rw [Poly.eval_atom]; exact fun h3 => h.1 (by rw [h3, zero_pow h0])
        · exact h1 s hs
      · rw [Facs.eval_cons, h2, Poly.eval_atom, zpow_neg, zpow_natCast, mul_inv]

theorem inv_is {v : ℕ → ℝ} {a : Quo} {y : ℝ} (ha : Is v a y) (hy : y ≠ 0) : Is v (inv a) y⁻¹ := by
  obtain ⟨h1, h2⟩ := ha
  have hn : Poly.eval v a.1 ≠ 0 := fun h => hy (by rw [h2, h, zero_mul])
  obtain ⟨g1, g2⟩ := neg_facs h1
  unfold inv
  simp only
  split_ifs with h
  all_goals try
    obtain ⟨hc, he⟩ := h
    have hv := congrArg (Poly.eval v) he
    rw [PP.eval_smul, PP.eval_mul] at hv
    generalize (PP.div? (PP.smul (1 / PP.content a.1) a.1) [(1, PP.monoContent a.1)]).getD a.1 = r at *
    generalize PP.monoContent a.1 = m at *
    generalize PP.content a.1 = c at *
    have hm0 : Poly.eval v [((1 : ℚ), m)] = Mono.eval v m := by simp
    rw [hm0] at hv
    have hm : Mono.eval v m ≠ 0 := by intro h0; apply hn; rw [hv, h0]; ring
    have hr : Poly.eval v r ≠ 0 := by intro h0; apply hn; rw [hv, h0]; ring
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    obtain ⟨k1, k2⟩ := mono_facs v m 0 (by simpa using hm)
    simp only [add_zero] at k2
  · next hr1 =>
    obtain ⟨p1, p2⟩ := Facs.mul_spec k1 g1
    refine ⟨p1, ?_⟩
    simp only [p2, k2, g2, PP.eval_ofRat]
    rw [h2, hv, hr1, PP.eval_one]; push_cast; field_simp
  · have k3 : Facs.NZ v ((r, (-1 : ℤ)) :: (m.zipIdx 0).filterMap fun ei => if ei.1 = 0 then none else some (Poly.atom ei.2, -(ei.1 : ℤ))) := by
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact hr
      · exact k1 s hs
    obtain ⟨p1, p2⟩ := Facs.mul_spec k3 g1
    refine ⟨p1, ?_⟩
    simp only [p2, Facs.eval_cons, k2, g2, PP.eval_ofRat, zpow_neg, zpow_one]
    rw [h2, hv]; push_cast; field_simp
  · have k3 : Facs.NZ v [(a.1, (-1 : ℤ))] := by simpa [Facs.NZ] using hn
    obtain ⟨p1, p2⟩ := Facs.mul_spec k3 g1
    refine ⟨p1, ?_⟩
    simp only [p2, Facs.eval_cons, Facs.eval_nil, g2, PP.eval_one, zpow_neg, zpow_one]
    rw [h2, mul_inv]; ring

theorem pow_is {v : ℕ → ℝ} {rs : List MRel} (h : ∀ r ∈ rs, MRelOK v r) {a : Quo} {y : ℝ} (ha : Is v a y) (n : ℕ) :
    Is v (pow rs a n) (y ^ n) := by
  obtain ⟨h1, h2⟩ := pow_facs ha.1 n
  exact ⟨h1, by simp only [pow, eval_mpow h, h2, ← mul_pow, ← ha.2]⟩

end Quo

/-- An atom. -/
def atomQ (A : List Expr) (a : Expr) : Option Quo := (idx A a).map fun i => (Poly.atom i, [])

/-- `none` for a numerator with more than `lim` terms; no limit for `lim = 0`. -/
def Quo.upTo (lim : ℕ) (o : Option Quo) : Option Quo := o.filter fun q => lim = 0 || q.1.length ≤ lim

theorem Quo.of_upTo {lim : ℕ} {o : Option Quo} {q : Quo} (h : Quo.upTo lim o = some q) : o = some q :=
  (Option.filter_eq_some_iff.1 h).1

/-- `e` over the atom table `A`; it gives up when a numerator gets more than `lim` terms (`0`: no limit). -/
def toQ (A : List Expr) (rs : List MRel) (lim : ℕ) : Expr → Option Quo
  | const c => some (PP.ofRat c, [])
  | add a b => Quo.upTo lim (Option.map₂ (Quo.add rs) (toQ A rs lim a) (toQ A rs lim b))
  | mul a b => Quo.upTo lim (Option.map₂ (Quo.mul rs) (toQ A rs lim a) (toQ A rs lim b))
  | neg a => (toQ A rs lim a).map fun p => (Poly.neg p.1, p.2)
  | div a b => Quo.upTo lim (Option.map₂ (fun p q => Quo.mul rs p q.inv) (toQ A rs lim a) (toQ A rs lim b))
  | pow a n => Quo.upTo lim ((toQ A rs lim a).map fun p => p.pow rs n)
  | var => atomQ A var
  | exp a => atomQ A (exp a)
  | log a => atomQ A (log a)
  | root a q => atomQ A (root a q)
  | pi => atomQ A pi
  | fn f a => atomQ A (fn f a)

theorem atomQ_is {A : List Expr} {a : Expr} {r : Quo} (h : atomQ A a = some r) (x : ℝ) :
    Quo.Is (val A x) r (eval a x) := by
  simp only [atomQ, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨by simp [Facs.NZ], by simp only [Poly.eval_atom, Facs.eval_nil, mul_one, val, getD_of_idx hi]⟩

/-- Soundness of `toQ`. -/
theorem toQ_is {A : List Expr} {rs : List MRel} {lim : ℕ} {x : ℝ} (hrs : ∀ r ∈ rs, MRelOK (val A x) r) (e : Expr) {r : Quo}
    (he : Good e x) (h : toQ A rs lim e = some r) : Quo.Is (val A x) r (eval e x) := by
  induction e generalizing r with
  | const c => cases h; exact ⟨by simp [Facs.NZ], by simp [PP.eval_ofRat, eval]⟩
  | var => exact atomQ_is h x
  | exp a _ => exact atomQ_is h x
  | log a _ => exact atomQ_is h x
  | root a q _ => exact atomQ_is h x
  | pi => exact atomQ_is h x
  | fn f a _ => exact atomQ_is h x
  | add a b iha ihb =>
    obtain ⟨p, q, hp, hq, rfl⟩ := Option.map₂_eq_some_iff.1 (Quo.of_upTo h)
    exact Quo.add_is hrs (iha he.1 hp) (ihb he.2 hq)
  | mul a b iha ihb =>
    obtain ⟨p, q, hp, hq, rfl⟩ := Option.map₂_eq_some_iff.1 (Quo.of_upTo h)
    exact Quo.mul_is hrs (iha he.1 hp) (ihb he.2 hq)
  | neg a iha =>
    simp only [toQ, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨h1, h2⟩ := iha he hp
    exact ⟨h1, by simp only [eval, h2, Poly.eval_neg]; ring⟩
  | div a b iha ihb =>
    obtain ⟨p, q, hp, hq, rfl⟩ := Option.map₂_eq_some_iff.1 (Quo.of_upTo h)
    exact Quo.mul_is hrs (iha he.1 hp) (Quo.inv_is (ihb he.2.1 hq) he.2.2)
  | pow a n iha =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (Quo.of_upTo h)
    exact Quo.pow_is hrs (iha he hp) n

/-- The relations with a rational denominator, as `r ^ q = nu`. -/
def mrels (rs : List (ℕ × ℕ × Poly × Poly)) : List MRel :=
  rs.filterMap fun r => match PP.rat? (PP.nz r.2.2.2) with
    | some c => if c = 0 then none else some (r.1, r.2.1, PP.nz (PP.smul (1 / c) r.2.2.1))
    | none => none

theorem eval_rat? {p : Poly} {c : ℚ} (h : PP.rat? p = some c) (v : ℕ → ℝ) : Poly.eval v p = c := by
  unfold PP.rat? at h
  split at h
  · cases h; simp
  · cases h; simp [Mono.eval]
  · cases h

theorem mrelOK_of_mem {v : ℕ → ℝ} {rs : List (ℕ × ℕ × Poly × Poly)} (h : ∀ r ∈ rs, RelOK v r) :
    ∀ r ∈ mrels rs, MRelOK v r := by
  intro r hr
  simp only [mrels, List.mem_filterMap] at hr
  obtain ⟨s, hs, h1⟩ := hr
  split at h1
  · next c hc =>
    split_ifs at h1 with h0
    cases h1
    have h2 := eval_rat? hc v
    rw [PP.eval_nz] at h2
    have h3 := (h s hs).1
    have h4 : (c : ℝ) ≠ 0 := by exact_mod_cast h0
    rw [h2] at h3
    simp only [MRelOK, PP.eval_nz, PP.eval_smul]
    push_cast; field_simp; linarith
  · cases h1

end AntiderivCheck
