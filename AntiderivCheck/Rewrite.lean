import AntiderivCheck.Bounds
import AntiderivCheck.Eqv
import AntiderivCheck.Lattice
import AntiderivCheck.MQPoly

/-!
# A value-preserving rewrite

`Expr.rw` gives equal functions the same atoms, so that the zero test sees few and independent ones. It pushes `log`
through products, powers, roots and `exp`; writes `exp`, `sin` and `cos` of an argument with those of a few common
arguments; writes `sinh`, `cosh` with `exp`, `arsinh`, `artanh` with `log`, and `arcsin` with `arctan`; gives all roots of one radicand a common index; and
splits roots at positive factors. Arguments are first written in one spelling (`Expr.canon`).

`Cfg` holds choices that somebody else has to make (`AntiderivCheck.Plan` does). All but `pos` are tested, so none can
make the check unsound:
* `pos`: expressions taken to be positive, a hypothesis of the soundness theorem. `exp (r * log a)` becomes a power of `a`
  only for `a` in this list, and roots of products are split at its members;
* `args`: the common arguments; an argument that is an integer combination of them is expanded;
* `idx`: the common index of the roots of a radicand;
* `sub`: other forms of roots of constants, such as `√(3 + 2√2) = 1 + √2`;
* `base`: products of primes that stay together under a root, such as `962 = 2 · 13 · 37` when no other root has one of them;
* `logs`: `|a| ^ n = |b|`, for `log a = log b / n`.

`Expr.rw_sound`: wherever `e` is good, `rw e` is good and has the same value.
-/

namespace AntiderivCheck

set_option linter.unusedSectionVars false
variable [ParVal]

/-- Choices for the rewrite. -/
structure Cfg where
  pos : List Expr := []
  args : List Expr := []
  idx : List (Expr × ℕ) := []
  sub : List (Expr × Expr) := []
  /-- Products of primes kept together under a root. -/
  base : List ℕ := []
  /-- `(a, n, b)`: `a ^ n = b`, for `log a = log b / n`. -/
  logs : List (Expr × ℕ × Expr) := []

namespace Expr

/-! ## Integer powers and combinations -/

/-- `b ^ n` for an integer `n`. -/
def zpw (b : Expr) (n : ℤ) : Expr :=
  if 0 ≤ n then pow b n.toNat else div (const 1) (pow b n.natAbs)

/-- `∑ nᵢ bᵢ`, terms with `nᵢ = 0` left out. -/
def lin : List Expr → List ℤ → Expr
  | b :: l, n :: ns => if n = 0 then lin l ns else add (mul (const n) b) (lin l ns)
  | _, _ => const 0

/-- `a = ∑ nᵢ bᵢ` for the common arguments `bᵢ`, tested. -/
def split (g : Cfg) (a : Expr) : Option (List ℤ) :=
  match combo g.args a with
  | some ns => if okIn a (lin g.args ns) && eqv a (lin g.args ns) then some ns else none
  | none => none

/-- `∏ (exp bᵢ) ^ nᵢ`. -/
def expL : List Expr → List ℤ → Expr
  | b :: l, n :: ns => if n = 0 then expL l ns else mul (zpw (exp b) n) (expL l ns)
  | _, _ => const 1

/-- `exp a`. -/
def expA (g : Cfg) (a : Expr) : Expr :=
  match a with
  | const 0 => const 1
  | a => match split g a with
    | some ns => expL g.args ns
    | none => exp a

/-! ## Roots -/

/-- Is `b` another form of `a`, a root of a constant? -/
def okSub : Expr → Expr → Bool
  | root a q, b => constPos b && eqv (pow b q) a
  | _, _ => false

/-- The form that `Cfg.sub` gives. -/
def subst (g : Cfg) (a : Expr) : Expr :=
  match g.sub.lookup a with
  | some b => if okSub a b then b else a
  | none => a

/-- `a ^ (1 / q)` with the common index of `a`. -/
def rootA (g : Cfg) (q : ℕ) (a : Expr) : Expr :=
  match g.idx.lookup a with
  | some n => if n ≠ 0 ∧ q ∣ n then (if n = q then subst g (root a q) else pow (subst g (root a n)) (n / q))
    else subst g (root a q)
  | none => subst g (root a q)

/-- `p ^ (1 / q)` for a factor `p`. -/
def rootP (g : Cfg) (q : ℕ) : Expr → Expr
  | root b r => rootA g (r * q) b
  | exp c => expA g (canon (div c (const q)))
  | p => rootA g q p

/-- `∏ p ^ (1 / q)` over a list. -/
def rootL (g : Cfg) (q : ℕ) : List ℕ → Expr
  | [] => const 1
  | p :: l => mul (rootA g q (const p)) (rootL g q l)

/-- `c ^ (1 / q)` for a positive rational `c`, by the primes of `num * den ^ (q - 1)`. -/
def rootC (g : Cfg) (c : ℚ) (q : ℕ) : Expr :=
  mul (const (1 / c.den)) (rootL g q (MQ.factorOver g.base (c.num.natAbs * c.den ^ (q - 1))))

/-- The argument of a cosine, up to sign. -/
def cosArg : Expr → Option Expr
  | fn .cos b | neg (fn .cos b) => some b
  | mul (const c) (fn .cos b) => if c = -1 then some b else none
  | _ => none

/-- An atom as the power of its root, `x = (x ^ (1 / 3)) ^ 3`, where both are among the atoms (untrusted). -/
def byRoots (A : List Expr) (v : Poly) : Poly :=
  A.zipIdx.foldl (fun v ei => match ei.1 with
    | root b q => match idx A b with
      | some j => if v.all fun t => t.2.getD j 0 = 0 then v else PP.nz (v.map fun t => (t.1, Mono.mul (t.2.set j 0) (Mono.trim
          (List.replicate ei.2 0 ++ [q * t.2.getD j 0]))))
      | none => v
    | _ => v) v

/-- `sin² = 1 - cos²` (untrusted). Polynomials in a sine and a cosine have no unique factorisation: `1 + cos - sin²` is `cos (1 + cos)`. -/
def byCos (A : List Expr) (v : Poly) : Poly :=
  A.zipIdx.foldl (fun v ei => match ei.1 with
    | fn .cos b => match idx A (fn .sin b) with
      | some j => if v.all fun t => t.2.getD j 0 < 2 then v else
          let c : Poly := PP.sub PP.one (PP.mul (Poly.atom ei.2) (Poly.atom ei.2))
          PP.nz (v.foldl (fun s t => PP.add s ((List.range (t.2.getD j 0 / 2)).foldl (fun p _ => PP.mul p c) [(t.1, Mono.trim (t.2.set j (t.2.getD j 0 % 2)))])) [])
      | none => v
    | _ => v) v

/-- The multiplicity of `p` in `u` (untrusted). If a root of an atom occurs, the atom counts as its power; for a cosine,
`1 - sin²` counts as its square. If it is 0, squares of sines are written with cosines. -/
def multOf (u p : Expr) : ℤ :=
  let A := (atoms u ++ atoms p ++ (cosArg p).toList.map (fn .sin)).dedup
  match toRF A u, toRF A p with
  | some u, some r =>
    if r.2 ≠ PP.one ∧ (PP.rat? (PP.nz r.2)).isNone then 0 else
    let r := byRoots A (PP.nz r.1)
    if (PP.rat? r).isSome then 0 else
    let cos (v : Poly) : Poly := byCos A (byRoots A (PP.nz v))
    let sq : Option Poly := (cosArg p).bind fun b =>
      (idx A (fn .sin b)).map fun i => PP.sub PP.one (PP.mul (Poly.atom i) (Poly.atom i))
    let deg (v : Poly) : ℕ :=
      let v := byRoots A (PP.nz v)
      count r 40 v + match sq with
        | some s => 2 * count s 20 v
        | none => 0
    let m : ℤ := (deg u.1 : ℤ) - deg u.2
    if m = 0 then (count (cos r) 40 (cos u.1) : ℤ) - count (cos r) 40 (cos u.2) else m
  | _, _ => 0
where
  count (p : Poly) : ℕ → Poly → ℕ
    | 0, _ => 0
    | n + 1, r => if r = [] then 0 else match PP.div? r p with
      | some r' => 1 + count p n r'
      | none => 0

/-- `p ^ (m / q)`, the fraction in lowest terms. -/
def rootZ (g : Cfg) (q : ℕ) (p : Expr) (m : ℤ) : Expr :=
  let d := Int.gcd m q
  zpw (if q / d = 1 then p else rootP g (q / d) p) (m / d)

/-- `multOf`, over the rational or else over the multi-quadratic numbers. -/
def mult (u p : Expr) : ℤ := let m := multOf u p; if m = 0 then multU u p else m

/-- A quotient in lowest terms with atoms as powers of their roots, or with squares of sines written with cosines (untrusted). -/
def lowR (a : Expr) : Option Expr := do
  let A := (atoms a).dedup
  let (p, q) ← toRF A a
  let (p, q) := (PP.nz p, PP.nz q)
  [byRoots A, byCos A ∘ byRoots A].findSome? fun h => do
    let (p', q') := (h p, h q)
    if p' = p ∧ q' = q then none else
    let g := PP.gcd 30 p' q'
    if (PP.rat? g).isSome then none else
    pure (canon (div (polyE A (← PP.div? p' g)) (polyE A (← PP.div? q' g))))

/-- `a` in lowest terms over the multi-quadratic numbers, or with roots of atoms. -/
def lowest (a : Expr) : Expr :=
  match (lowE a).orElse fun _ => lowR a with
  | some b => if okIn a b ∧ eqv a b then b else a
  | none => a

/-- `a ^ (1 / q)`: rational factors by primes, the listed positive expressions as factors. -/
def rrootL (g : Cfg) (q : ℕ) : List Expr → Expr → Expr
  | p :: l, a =>
    let m := mult a p
    if m = 0 then rrootL g q l a
    else mul (rootZ g q p m) (rrootL g q l (lowest (canon (mul a (zpw p (-m))))))
  | [], a => match factor a with
    | const c => if 0 < c then rootC g c q else root (const c) q
    | mul (const c) a => if 0 < c then mul (rootC g c q) (rootA g q a) else root (mul (const c) a) q
    | a => rootA g q a

/-- Is an atom positive wherever it is good? -/
def isPos : Expr → Bool
  | root _ _ | exp _ | pi => true
  | _ => false

/-- `a ^ (1 / q)`, split at the expressions declared positive, then at positive atoms, which may only then be factors. -/
def rroot (g : Cfg) (q : ℕ) (a : Expr) : Expr := let a := lowest a; rrootL g q (g.pos ++ (atoms a).filter isPos) a

/-! ## Exponentials -/

/-- `|a| = b ^ k` for a positive number or a declared positive expression `b`: `a`, `-a`, or the cosine for `1 - sin²`. -/
def posOf (g : Cfg) (a : Expr) : Option (Expr × ℕ) :=
  if a ∈ g.pos ∨ isPosC a then some (a, 1) else if canon (neg a) ∈ g.pos then some (canon (neg a), 1) else
    (g.pos.find? fun b => isCos b && eqv (pow b 2) a).map (·, 2)
where
  isPosC : Expr → Bool
    | const c => 0 < c
    | _ => false
  isCos : Expr → Bool
    | fn .cos _ | neg (fn .cos _) | mul (const _) (fn .cos _) => true
    | _ => false

/-- `(u, b)` with `exp (r * a) = u * exp b`, the multiples of logs being in `u`. -/
def strip (g : Cfg) : ℚ → Expr → Expr × Expr
  | r, add a b => let p := strip g r a; let q := strip g r b
    (mul p.1 q.1, add p.2 q.2)
  | r, neg a => strip g (-r) a
  | r, mul (const c) a => strip g (r * c) a
  | r, mul a (const c) => strip g (r * c) a
  | r, div a (const c) => strip g (r / c) a
  | r, log a => match posOf g a with
    | some (b, k) => let r := r * k
      (if r.den = 1 then zpw b r.num else zpw (rootP g r.den b) r.num, const 0)
    | none => (const 1, mul (const r) (log a))
  | r, a => (const 1, mul (const r) a)

/-- `exp (r * a)`. -/
def rexp (g : Cfg) (r : ℚ) (a : Expr) : Expr := let p := strip g r a; mul p.1 (expA g (canon p.2))

/-! ## Sine and cosine -/

/-- `(sin (n t), cos (n t))` from `s = sin t`, `c = cos t`. -/
def nsc (s c : Expr) : ℕ → Expr × Expr
  | 0 => (const 0, const 1)
  | 1 => (s, c)
  | n + 2 => let p := nsc s c (n + 1)
    -- one polynomial each time: as a tree, `p` twice in the next step would double the size
    (canon (add (mul s p.2) (mul c p.1)), canon (add (mul c p.2) (neg (mul s p.1))))

/-- `(sin b, cos b)`: exact at some multiples of `π`, algebraic for `arcsin` and `arctan`. -/
def scAtom (g : Cfg) : Expr → Expr × Expr
  | pi => (const 0, const (-1))
  | mul (const r) pi =>
    if r = 1 / 2 then (const 1, const 0)
    else if r = 1 / 3 then (mul (const (1 / 2)) (rootA g 2 (const 3)), const (1 / 2))
    else if r = 1 / 4 then (mul (const (1 / 2)) (rootA g 2 (const 2)), mul (const (1 / 2)) (rootA g 2 (const 2)))
    else if r = 1 / 6 then (const (1 / 2), mul (const (1 / 2)) (rootA g 2 (const 3)))
    else (fn .sin (mul (const r) pi), fn .cos (mul (const r) pi))
  | fn .arcsin u => (u, rroot g 2 (canon (add (const 1) (neg (pow u 2)))))
  | fn .arctan u => let s := rroot g 2 (canon (add (const 1) (pow u 2)))
    (div u s, div (const 1) s)
  | b => (fn .sin b, fn .cos b)

/-- `(sin, cos)` of `n t` from those of `t`. -/
def scMul (u : Expr × Expr) (n : ℤ) : Expr × Expr :=
  let p := nsc u.1 u.2 n.natAbs
  if 0 ≤ n then p else (neg p.1, p.2)

/-- `(sin, cos)` of `∑ nᵢ bᵢ`. -/
def scL (g : Cfg) : List Expr → List ℤ → Expr × Expr
  | b :: l, n :: ns => if n = 0 then scL g l ns else
    let p := scMul (scAtom g b) n
    let q := scL g l ns
    (add (mul p.1 q.2) (mul p.2 q.1), add (mul p.2 q.2) (neg (mul p.1 q.1)))
  | _, _ => (const 0, const 1)

/-- `(sin a, cos a)`. -/
def rsc (g : Cfg) (a : Expr) : Expr × Expr :=
  match split g a with
  | some ns => scL g g.args ns
  | none => scAtom g a

/-! ## Logarithms -/

/-- `∑ log p` over a list. -/
def logL : List ℕ → Expr
  | [] => const 0
  | p :: l => add (log (const p)) (logL l)

/-- `log |c|` for a rational `c ≠ 0`, by the primes of numerator and denominator. -/
def logC (c : ℚ) : Expr :=
  if c = 0 then log (const c) else add (logL (MQ.factorList c.num.natAbs)) (neg (logL (MQ.factorList c.den)))

/-- `a` or `-a`, with a positive first coefficient. -/
def absE (a : Expr) : Expr := if neg1 a then canon (neg a) else a
where
  /-- Is the first coefficient negative? -/
  neg1 : Expr → Bool
    | const c => c < 0
    | mul b c => neg1 b != neg1 c
    | add b _ => neg1 b
    | div b c => neg1 b != neg1 c
    | _ => false

/-- `log |a|` with the first coefficient of `a` positive. -/
def logS (a : Expr) : Expr := log (absE a)

/-- For `a = u + v √w` with `v` negative and `u` positive, or the reverse, and `u² - v² w` a rational `c`: `(u - v √w, c)`. -/
def conj (a : Expr) : Option (Expr × ℚ) := do
  let (A, ps, D) ← commonNum [a]
  let p ← ps.head?
  if D ≠ PP.one then none else
  let i ← (PP.vars p).find? fun i => match A.getD i var with
    | root u 2 => u.hasVar
    | _ => false
  let u := p.filter fun t => t.2.getD i 0 % 2 = 0
  let v := p.filter fun t => t.2.getD i 0 % 2 = 1
  let s (p : Poly) : Bool := (p.head?.map (·.1)).getD 1 < 0
  if u = [] ∨ v = [] ∨ s u = s v then none else
  let q := polyE A (PP.sub u v)
  match canon (mul a q) with
  | const c => some (q, c)
  | _ => none

/-- `log |a|` for an `a` that is no product. -/
def logB (a : Expr) : Expr :=
  match conj a with
  | some (b, c) => if c ≠ 0 ∧ okIn a b ∧ eqv (mul a b) (const c) then add (logC c) (neg (logS b)) else logS a
  | none => logS a

/-- `log |a|`, pushed into the products, quotients and powers of `a`; `leaf` is used for the factors. -/
def logU (leaf : Expr → Expr) : Expr → Expr
  | const c => logC c
  | mul a b => add (logU leaf a) (logU leaf b)
  | div a b => add (logU leaf a) (neg (logU leaf b))
  | pow _ 0 => const 0
  | pow a (n + 1) => mul (const (n + 1)) (logU leaf a)
  | neg a => logU leaf a
  | exp a => a
  | root a q => mul (const (q : ℚ)⁻¹) (logU leaf a)
  | fn .cos a => mul (const (1 / 2)) (leaf (canon (add (const 1) (neg (pow (fn .sin a) 2)))))
  | a => leaf a

/-- `log |a|` for a factor `a`, with the relation `|a| ^ n = |b|` if there is one in `g`, `m` times. -/
def logR (g : Cfg) : ℕ → Expr → Expr
  | 0, a => logB a
  | m + 1, a => match g.logs.lookup (absE a) with
    | some (n, b) =>
      if n ≠ 0 ∧ okIn (absE a) b ∧ eqv (pow (absE a) n) b then mul (const (n : ℚ)⁻¹) (logU (logR g m) b) else logB a
    | none => logB a

/-- `log |a|`, with factors found by `factorE`. -/
def rlog (g : Cfg) (a : Expr) : Expr :=
  match factorE a with
  | some b => if okIn a b ∧ eqv a b then logU (logR g 3) b else logU (logR g 3) a
  | none => logU (logR g 3) a

/-- `arctan a` with the first coefficient of `a` positive. -/
def ratan (a : Expr) : Expr := if absE.neg1 a then neg (fn .arctan (canon (neg a))) else fn .arctan a

/-- Rewrite bottom-up. -/
def rw (g : Cfg) : Expr → Expr
  | const c => const c
  | var => var
  | add a b => add (rw g a) (rw g b)
  | mul a b => mul (rw g a) (rw g b)
  | neg a => neg (rw g a)
  | div a b => div (rw g a) (rw g b)
  | pow a n => pow (rw g a) n
  | exp a => rexp g 1 (canon (rw g a))
  | log a => rlog g (canon (rw g a))
  | root a q => rroot g q (canon (rw g a))
  | pi => pi
  | fn .sin a => (rsc g (canon (rw g a))).1
  | fn .cos a => (rsc g (canon (rw g a))).2
  | fn .sinh a => mul (const (1 / 2)) (add (rexp g 1 (canon (rw g a))) (neg (rexp g (-1) (canon (rw g a)))))
  | fn .cosh a => mul (const (1 / 2)) (add (rexp g 1 (canon (rw g a))) (rexp g (-1) (canon (rw g a))))
  | fn .arctan a => ratan (canon (rw g a))
  | fn .arcsin a => let b := canon (rw g a)
    ratan (canon (div b (rroot g 2 (canon (add (const 1) (neg (pow b 2)))))))
  | fn .arsinh a => let b := canon (rw g a)
    rlog g (canon (add b (rroot g 2 (canon (add (pow b 2) (const 1))))))
  | fn .artanh a => let b := canon (rw g a)
    mul (const (1 / 2)) (add (rlog g (canon (add (const 1) b))) (neg (rlog g (canon (add (const 1) (neg b))))))
  | fn f a => fn f (canon (rw g a))

/-- The positive expressions in the rewrite's own spelling first. -/
def _root_.AntiderivCheck.Cfg.close (g : Cfg) : Cfg :=
  { g with pos := (g.pos.map (fun p => canon (rw { g with pos := [] } p)) ++ g.pos).dedup }

/-! ## Soundness -/

theorem zpw_sound {b : Expr} {x : ℝ} (hb : Good b x) (h0 : eval b x ≠ 0) (n : ℤ) :
    Good (zpw b n) x ∧ eval (zpw b n) x = eval b x ^ n := by
  unfold zpw
  split_ifs with h
  · refine ⟨hb, ?_⟩
    simp only [eval]
    rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · refine ⟨⟨trivial, hb, by simp [eval, h0]⟩, ?_⟩
    have : (n.natAbs : ℤ) = -n := by omega
    simp only [eval, Rat.cast_one]
    rw [← zpow_natCast, this, zpow_neg, one_div, inv_inv]

/-- `exp (n t) = (exp t) ^ n`. -/
theorem exp_int_mul (n : ℤ) (t : ℝ) : Real.exp (n * t) = Real.exp t ^ n := by
  rw [mul_comm, Real.exp_mul, Real.rpow_intCast]

theorem expL_sound {x : ℝ} : ∀ (l : List Expr) (ns : List ℤ), Good (lin l ns) x →
    Good (expL l ns) x ∧ eval (expL l ns) x = Real.exp (eval (lin l ns) x)
  | [], ns => fun _ => by cases ns <;> exact ⟨trivial, by simp [expL, lin, eval]⟩
  | b :: l, [] => fun _ => ⟨trivial, by simp [expL, lin, eval]⟩
  | b :: l, n :: ns => by
    intro h
    unfold lin at h
    unfold expL lin
    split_ifs with h0
    · simp only [h0, ite_true] at h; exact expL_sound l ns h
    · simp only [h0, ite_false] at h
      obtain ⟨g1, e1⟩ := expL_sound l ns h.2
      obtain ⟨g2, e2⟩ := zpw_sound (b := exp b) (x := x) h.1.2 (Real.exp_ne_zero _) n
      refine ⟨⟨g2, g1⟩, ?_⟩
      simp only [eval, e1, e2, Real.exp_add, Rat.cast_intCast, exp_int_mul]

theorem split_sound {g : Cfg} {a : Expr} {ns : List ℤ} (h : split g a = some ns) {x : ℝ} (ha : Good a x) :
    Good (lin g.args ns) x ∧ eval a x = eval (lin g.args ns) x := by
  unfold split at h
  split at h
  · split_ifs at h with h1
    cases h
    rw [Bool.and_eq_true] at h1
    have h2 := okIn_sound ha h1.1
    exact ⟨h2, eqv_sound h1.2 ha h2⟩
  · cases h

theorem expA_sound (g : Cfg) {a : Expr} {x : ℝ} (ha : Good a x) :
    Good (expA g a) x ∧ eval (expA g a) x = Real.exp (eval a x) := by
  unfold expA
  split
  · exact ⟨trivial, by simp [eval]⟩
  · split
    · next ns h =>
      obtain ⟨h1, h2⟩ := split_sound h ha
      rw [h2]; exact expL_sound _ _ h1
    · exact ⟨ha, rfl⟩

theorem subst_sound (g : Cfg) {a : Expr} {q : ℕ} {x : ℝ} (h : Good (root a q) x) :
    Good (subst g (root a q)) x ∧ eval (subst g (root a q)) x = eval (root a q) x := by
  unfold subst
  split
  · next b _ =>
    split_ifs with h1
    · simp only [okSub, Bool.and_eq_true] at h1
      obtain ⟨g1, p1⟩ := constPos_sound h1.1 x
      have h2 := eqv_sound h1.2 (x := x) g1 h.1
      refine ⟨g1, ?_⟩
      simp only [eval] at h2 ⊢
      rw [← h2, Real.pow_rpow_inv_natCast p1.le h.2.2.ne']
    · exact ⟨h, rfl⟩
  · exact ⟨h, rfl⟩

theorem rootA_sound (g : Cfg) {a : Expr} {q : ℕ} {x : ℝ} (h : Good (root a q) x) :
    Good (rootA g q a) x ∧ eval (rootA g q a) x = eval a x ^ ((q : ℝ)⁻¹) := by
  unfold rootA
  split
  · next n _ =>
    split_ifs with h1 h2
    · exact subst_sound g h
    · obtain ⟨m, hm⟩ := h1.2
      have hq : 0 < q := h.2.2
      have hm0 : m ≠ 0 := by rintro rfl; exact h1.1 (by simpa using hm)
      obtain ⟨g1, e1⟩ := subst_sound g (a := a) (q := n) (x := x) ⟨h.1, h.2.1, Nat.pos_of_ne_zero h1.1⟩
      refine ⟨g1, ?_⟩
      have h3 : n / q = m := by rw [hm]; exact Nat.mul_div_cancel_left m hq
      simp only [eval, e1, h3]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h.2.1.le, hm]
      congr 1
      have h4 : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
      have h5 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      push_cast; field_simp
    · exact subst_sound g h
  · exact subst_sound g h

theorem rootP_sound (g : Cfg) {p : Expr} {q : ℕ} {x : ℝ} (h : Good (root p q) x) :
    Good (rootP g q p) x ∧ eval (rootP g q p) x = eval p x ^ ((q : ℝ)⁻¹) := by
  have hq := h.2.2
  unfold rootP
  split
  · next b r =>
    obtain ⟨g1, h1, hr⟩ := h.1
    obtain ⟨g2, e2⟩ := rootA_sound g (a := b) (q := r * q) (x := x) ⟨g1, h1, Nat.mul_pos hr hq⟩
    refine ⟨g2, ?_⟩
    rw [e2]; simp only [eval]
    rw [← Real.rpow_mul h1.le]; congr 1; push_cast; rw [mul_inv]
  · next c =>
    have h0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hc : Good (div c (const (q : ℚ))) x := ⟨h.1, trivial, by simpa [eval] using h0⟩
    obtain ⟨g1, e1⟩ := canon_sound _ x hc
    obtain ⟨g2, e2⟩ := expA_sound g g1
    refine ⟨g2, ?_⟩
    rw [e2, e1]; simp only [eval]
    rw [← Real.exp_mul]; congr 1
  · exact rootA_sound g h

theorem rootL_sound (g : Cfg) (x : ℝ) {q : ℕ} (hq : 0 < q) (l : List ℕ) (hl : ∀ p ∈ l, 0 < p) :
    Good (rootL g q l) x ∧ eval (rootL g q l) x = (l.prod : ℝ) ^ ((q : ℝ)⁻¹) := by
  induction l with
  | nil => exact ⟨trivial, by simp [rootL, eval]⟩
  | cons p l ih =>
    obtain ⟨g1, e1⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hp : (0 : ℝ) < p := by exact_mod_cast hl p List.mem_cons_self
    obtain ⟨g2, e2⟩ := rootA_sound g (a := const (p : ℚ)) (q := q) (x := x) ⟨trivial, by simpa [eval] using hp, hq⟩
    refine ⟨⟨g2, g1⟩, ?_⟩
    have h1 : eval (rootL g q (p :: l)) x = eval (rootA g q (const (p : ℚ))) x * eval (rootL g q l) x := rfl
    have h2 : eval (const (p : ℚ)) x = (p : ℝ) := by simp [eval]
    rw [h1, e1, e2, h2, List.prod_cons, Nat.cast_mul, Real.mul_rpow hp.le (Nat.cast_nonneg _)]

theorem rootC_sound (g : Cfg) (x : ℝ) {c : ℚ} (hc : 0 < c) {q : ℕ} (hq : 0 < q) :
    Good (rootC g c q) x ∧ eval (rootC g c q) x = (c : ℝ) ^ ((q : ℝ)⁻¹) := by
  have hn : 0 < c.num := Rat.num_pos.2 hc
  have h0 : c.num.natAbs * c.den ^ (q - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (pow_ne_zero _ c.den_nz)
  obtain ⟨g1, e1⟩ := rootL_sound g x hq (MQ.factorOver g.base (c.num.natAbs * c.den ^ (q - 1)))
    fun p hp => Nat.pos_of_ne_zero (MQ.ne_zero_of_mem_factorOver h0 hp)
  refine ⟨⟨trivial, g1⟩, ?_⟩
  have hd : (0 : ℝ) < c.den := by exact_mod_cast c.den_pos
  have h1 : ((c.num.natAbs : ℕ) : ℝ) = (c.num : ℝ) := by
    have : ((c.num.natAbs : ℕ) : ℤ) = c.num := by omega
    rw [← Int.cast_natCast, this]
  have h2 : (c : ℝ) = (c.num : ℝ) / c.den := by exact_mod_cast (Rat.num_div_den c).symm
  have h3 : ((c.num.natAbs * c.den ^ (q - 1) : ℕ) : ℝ) = (c : ℝ) * (c.den : ℝ) ^ q := by
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    push_cast; rw [h1, h2, pow_succ]; field_simp
  have h4 : eval (rootC g c q) x = ((1 / c.den : ℚ) : ℝ) *
      eval (rootL g q (MQ.factorOver g.base (c.num.natAbs * c.den ^ (q - 1)))) x := rfl
  rw [h4, e1, MQ.prod_factorOver, h3, Real.mul_rpow (by exact_mod_cast hc.le) (by positivity),
    Real.pow_rpow_inv_natCast hd.le hq.ne']
  push_cast; field_simp

theorem rootZ_sound (g : Cfg) {p : Expr} {q : ℕ} {m : ℤ} {x : ℝ} (h : Good (root p q) x) (hm : m ≠ 0) :
    Good (rootZ g q p m) x ∧ eval (rootZ g q p m) x = eval p x ^ ((m : ℝ) * (q : ℝ)⁻¹) := by
  obtain ⟨gp, hp, hq⟩ := h
  have hd : 0 < Int.gcd m q := Int.gcd_pos_of_ne_zero_left _ hm
  have hdq : Int.gcd m q ∣ q := by exact_mod_cast Int.gcd_dvd_right m (q : ℤ)
  have hdm : (Int.gcd m q : ℤ) ∣ m := Int.gcd_dvd_left _ _
  unfold rootZ
  simp only
  set d := Int.gcd m q
  have hq' : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  obtain ⟨g5, h5⟩ : Good (if q / d = 1 then p else rootP g (q / d) p) x ∧
      eval (if q / d = 1 then p else rootP g (q / d) p) x = eval p x ^ (((q / d : ℕ) : ℝ)⁻¹) := by
    split_ifs with h1
    · exact ⟨gp, by rw [h1]; simp⟩
    · exact rootP_sound g ⟨gp, hp, hq'⟩
  have hr : 0 < eval (if q / d = 1 then p else rootP g (q / d) p) x := by rw [h5]; exact Real.rpow_pos_of_pos hp _
  obtain ⟨g4, e4⟩ := zpw_sound g5 hr.ne' (m / d)
  refine ⟨g4, ?_⟩
  rw [e4, h5, ← Real.rpow_intCast, ← Real.rpow_mul hp.le]
  congr 1
  have h0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h2 : ((m / d : ℤ) : ℝ) = (m : ℝ) / d := by
    obtain ⟨k, hk⟩ := hdm
    rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]; push_cast; field_simp
  rw [Nat.cast_div hdq h0, h2]; field_simp

theorem lowest_sound {a : Expr} {x : ℝ} (ha : Good a x) : Good (lowest a) x ∧ eval (lowest a) x = eval a x := by
  unfold lowest
  split
  · split_ifs with h
    · have g1 := okIn_sound ha h.1
      exact ⟨g1, (eqv_sound h.2 ha g1).symm⟩
    · exact ⟨ha, rfl⟩
  · exact ⟨ha, rfl⟩

theorem rrootL_sound (g : Cfg) {q : ℕ} {x : ℝ} (hq : 0 < q) (l : List Expr) (hl : ∀ e ∈ l, Good e x ∧ 0 < eval e x)
    (a : Expr) (ha : Good a x) (h0 : 0 < eval a x) :
    Good (rrootL g q l a) x ∧ eval (rrootL g q l a) x = eval a x ^ ((q : ℝ)⁻¹) := by
  induction l generalizing a with
  | cons p l ih =>
    obtain ⟨gp, hp⟩ := hl p List.mem_cons_self
    have ih := ih fun e he => hl e (List.mem_cons_of_mem _ he)
    simp only [rrootL]
    split_ifs with hm
    · exact ih a ha h0
    · obtain ⟨g1, e1⟩ := zpw_sound gp hp.ne' (-mult a p)
      obtain ⟨g2, e2⟩ := canon_sound (mul a (zpw p (-mult a p))) x ⟨ha, g1⟩
      obtain ⟨g2, e2'⟩ := lowest_sound g2
      rw [← e2'] at e2
      have h1 : eval (mul a (zpw p (-mult a p))) x = eval a x * eval p x ^ (-mult a p) := by rw [eval, e1]
      have h2 : 0 < eval a x * eval p x ^ (-mult a p) := mul_pos h0 (zpow_pos hp _)
      obtain ⟨g3, e3⟩ := ih _ g2 (by rw [e2, h1]; exact h2)
      obtain ⟨g4, e4⟩ := rootZ_sound g ⟨gp, hp, hq⟩ hm
      refine ⟨⟨g4, g3⟩, ?_⟩
      rw [eval, e4, e3, e2, h1, Real.mul_rpow h0.le (zpow_pos hp _).le, ← Real.rpow_intCast, ← Real.rpow_mul hp.le, mul_left_comm, ← Real.rpow_add hp]
      have : ((mult a p : ℤ) : ℝ) * (q : ℝ)⁻¹ + ((-mult a p : ℤ) : ℝ) * (q : ℝ)⁻¹ = 0 := by push_cast; ring
      rw [this, Real.rpow_zero, mul_one]
  | nil =>
    obtain ⟨g1, e1⟩ := factor_sound a x ha
    rw [← e1] at h0 ⊢
    simp only [rrootL]
    generalize factor a = b at g1 h0
    split
    · next c =>
      split_ifs with hc
      · exact rootC_sound g x hc hq
      · exact ⟨⟨g1, h0, hq⟩, rfl⟩
    · next c b =>
      split_ifs with hc
      · obtain ⟨g2, e2⟩ := rootC_sound g x hc hq
        have hc' : (0 : ℝ) < c := by exact_mod_cast hc
        have h2 : 0 < (c : ℝ) * eval b x := h0
        have h3 : 0 < eval b x := pos_of_mul_pos_right h2 hc'.le
        obtain ⟨g3, e3⟩ := rootA_sound g (a := b) (q := q) (x := x) ⟨g1.2, h3, hq⟩
        refine ⟨⟨g2, g3⟩, ?_⟩
        simp only [eval]
        rw [e2, e3, ← Real.mul_rpow hc'.le h3.le]
      · exact ⟨⟨g1, h0, hq⟩, rfl⟩
    · exact rootA_sound g ⟨g1, h0, hq⟩

/-- The positivity hypotheses of a configuration at `x`. -/
def PosOK (g : Cfg) (x : ℝ) : Prop := ∀ e ∈ g.pos, Good e x ∧ 0 < eval e x

theorem rroot_sound {g : Cfg} {q : ℕ} {x : ℝ} (hP : PosOK g x) (hq : 0 < q) {a : Expr} (ha : Good a x)
    (h0 : 0 < eval a x) : Good (rroot g q a) x ∧ eval (rroot g q a) x = eval a x ^ ((q : ℝ)⁻¹) := by
  obtain ⟨ha, e⟩ := lowest_sound ha
  rw [← e] at h0 ⊢
  refine rrootL_sound g hq _ ?_ _ ha h0
  intro e he
  rcases (List.mem_append.1 he).symm with he | he
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 he
    have h3 := good_of_mem_atoms ha h1
    refine ⟨h3, ?_⟩
    cases e <;> simp only [isPos, Bool.false_eq_true] at h2
    · exact Real.exp_pos _
    · exact Real.rpow_pos_of_pos h3.2.1 _
    · exact Real.pi_pos
  · exact hP e he

theorem posOf_sound {g : Cfg} {x : ℝ} (hP : PosOK g x) {a b : Expr} {k : ℕ} (ha : Good a x) (h : posOf g a = some (b, k)) :
    Good b x ∧ 0 < eval b x ∧ k * Real.log (eval b x) = Real.log (eval a x) := by
  unfold posOf at h
  split_ifs at h with h1 h2
  · cases h
    rcases h1 with h1 | h1
    · exact ⟨(hP a h1).1, (hP a h1).2, by simp⟩
    · unfold posOf.isPosC at h1
      split at h1
      · next c => exact ⟨ha, by simpa [eval] using h1, by simp⟩
      · cases h1
  · cases h
    refine ⟨(hP _ h2).1, (hP _ h2).2, ?_⟩
    rw [(canon_sound (neg a) x ha).2, eval, Real.log_neg_eq_log]; simp
  · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    have h3 := hP _ (List.mem_of_find?_eq_some hc)
    have h4 := (Bool.and_eq_true _ _ ▸ List.find?_some hc).2
    refine ⟨h3.1, h3.2, ?_⟩
    rw [← eqv_sound h4 h3.1 ha, eval, Real.log_pow]

theorem strip_sound (g : Cfg) {x : ℝ} (hP : PosOK g x) (r : ℚ) (a : Expr) (ha : Good a x) :
    (Good (strip g r a).1 x ∧ Good (strip g r a).2 x) ∧
      eval (strip g r a).1 x * Real.exp (eval (strip g r a).2 x) = Real.exp (r * eval a x) := by
  fun_induction strip g r a with
  | case1 r a b p q iha ihb =>
    obtain ⟨⟨g1, g2⟩, e1⟩ := iha ha.1
    obtain ⟨⟨g3, g4⟩, e2⟩ := ihb ha.2
    refine ⟨⟨⟨g1, g3⟩, g2, g4⟩, ?_⟩
    simp only [eval, p, q, mul_add, Real.exp_add]
    rw [← e1, ← e2]; ring
  | case2 r a iha =>
    obtain ⟨g1, e1⟩ := iha ha
    exact ⟨g1, by rw [e1]; simp only [eval]; push_cast; ring_nf⟩
  | case3 r c a iha =>
    obtain ⟨g1, e1⟩ := iha ha.2
    exact ⟨g1, by rw [e1]; simp only [eval]; push_cast; ring_nf⟩
  | case4 r a c _ iha =>
    obtain ⟨g1, e1⟩ := iha ha.1
    exact ⟨g1, by rw [e1]; simp only [eval]; push_cast; ring_nf⟩
  | case5 r a c iha =>
    obtain ⟨g1, e1⟩ := iha ha.1
    exact ⟨g1, by rw [e1]; simp only [eval]; push_cast; ring_nf⟩
  | case6 r' a b k hm r =>
    obtain ⟨gb, h0, hl⟩ := posOf_sound hP ha.1 hm
    have hr' : (r' : ℝ) * Real.log (eval a x) = r * Real.log (eval b x) := by rw [← hl]; simp only [r]; push_cast; ring
    simp only [eval] at hr' ⊢
    rw [hr']
    split_ifs with hd
    · obtain ⟨g1, e1⟩ := zpw_sound gb h0.ne' r.num
      refine ⟨⟨g1, trivial⟩, ?_⟩
      have hr : (r : ℝ) = (r.num : ℝ) := by
        have : ((r.num : ℚ)) = r := (Rat.den_eq_one_iff r).1 hd
        exact_mod_cast (congrArg (fun q : ℚ => (q : ℝ)) this).symm
      simp only [eval, Rat.cast_zero, Real.exp_zero, mul_one]
      rw [e1, hr, exp_int_mul, Real.exp_log h0]
    · obtain ⟨g2, e2⟩ := rootP_sound g (p := b) (q := r.den) (x := x) ⟨gb, h0, r.den_pos⟩
      have hr0 : 0 < eval (rootP g r.den b) x := by rw [e2]; positivity
      obtain ⟨g1, e1⟩ := zpw_sound g2 hr0.ne' r.num
      refine ⟨⟨g1, trivial⟩, ?_⟩
      simp only [eval, Rat.cast_zero, Real.exp_zero, mul_one]
      rw [e1, e2, ← Real.rpow_intCast, ← Real.rpow_mul h0.le, Real.rpow_def_of_pos h0]
      congr 1
      have : (r : ℝ) = (r.num : ℝ) / r.den := by exact_mod_cast (Rat.num_div_den r).symm
      rw [this]; ring
  | case7 r a hm => exact ⟨⟨trivial, trivial, ha⟩, by simp [eval]⟩
  | case8 => exact ⟨⟨trivial, trivial, ha⟩, by simp [eval]⟩

theorem rexp_sound (g : Cfg) {x : ℝ} (hP : PosOK g x) (r : ℚ) (a : Expr) (ha : Good a x) :
    Good (rexp g r a) x ∧ eval (rexp g r a) x = Real.exp (r * eval a x) := by
  obtain ⟨⟨g1, g2⟩, e1⟩ := strip_sound g hP r a ha
  obtain ⟨g3, e3⟩ := canon_sound _ x g2
  obtain ⟨g4, e4⟩ := expA_sound g g3
  exact ⟨⟨g1, g4⟩, by simp only [rexp, eval]; rw [e4, e3, e1]⟩

theorem nsc_sound {s c : Expr} {x t : ℝ} (hs : Good s x) (hc : Good c x) (es : eval s x = Real.sin t)
    (ec : eval c x = Real.cos t) (n : ℕ) :
    (Good (nsc s c n).1 x ∧ Good (nsc s c n).2 x) ∧
      eval (nsc s c n).1 x = Real.sin (n * t) ∧ eval (nsc s c n).2 x = Real.cos (n * t) := by
  fun_induction nsc s c n with
  | case1 => exact ⟨⟨trivial, trivial⟩, by simp [eval], by simp [eval]⟩
  | case2 => exact ⟨⟨hs, hc⟩, by simp [es], by simp [ec]⟩
  | case3 n p ih =>
    obtain ⟨⟨g1, g2⟩, e1, e2⟩ := ih
    obtain ⟨k1, r1⟩ := canon_sound (add (mul s p.2) (mul c p.1)) x ⟨⟨hs, g2⟩, hc, g1⟩
    obtain ⟨k2, r2⟩ := canon_sound (add (mul c p.2) (neg (mul s p.1))) x ⟨⟨hc, g2⟩, hs, g1⟩
    have : ((n + 2 : ℕ) : ℝ) * t = t + ((n + 1 : ℕ) : ℝ) * t := by push_cast; ring
    refine ⟨⟨k1, k2⟩, ?_, ?_⟩
    · simp only [r1, eval, es, ec, p, e1, e2]
      rw [this, Real.sin_add]
    · simp only [r2, eval, es, ec, p, e1, e2]
      rw [this, Real.cos_add]; ring

/-- `p` is a good pair with the values `(sin t, cos t)`. -/
def SC (p : Expr × Expr) (x t : ℝ) : Prop :=
  (Good p.1 x ∧ Good p.2 x) ∧ eval p.1 x = Real.sin t ∧ eval p.2 x = Real.cos t

theorem scAtom_sound {g : Cfg} {x : ℝ} (hP : PosOK g x) {b : Expr} (hb : Good b x) : SC (scAtom g b) x (eval b x) := by
  have r2 : ∀ {n : ℕ}, 0 < n → Good (rootA g 2 (const n)) x ∧ eval (rootA g 2 (const n)) x = √n := by
    intro n hn
    obtain ⟨g1, e1⟩ := rootA_sound g (a := const (n : ℚ)) (q := 2) (x := x)
      ⟨trivial, by simpa [eval] using hn, by norm_num⟩
    exact ⟨g1, by rw [e1, Real.sqrt_eq_rpow]; simp [eval]⟩
  obtain ⟨g3, e3⟩ := r2 (n := 3) (by norm_num)
  obtain ⟨g2, e2⟩ := r2 (n := 2) (by norm_num)
  push_cast at g3 e3 g2 e2
  unfold scAtom
  split
  · exact ⟨⟨trivial, trivial⟩, by simp [eval], by simp [eval]⟩
  · next r =>
    split_ifs with h1 h2 h3 h4
    · have : eval (mul (const r) pi) x = Real.pi / 2 := by simp only [eval, h1]; push_cast; ring
      rw [this]; exact ⟨⟨trivial, trivial⟩, by simp [eval], by simp [eval]⟩
    · have : eval (mul (const r) pi) x = Real.pi / 3 := by simp only [eval, h2]; push_cast; ring
      rw [this]
      exact ⟨⟨⟨trivial, g3⟩, trivial⟩, by simp only [eval, e3, Real.sin_pi_div_three]; push_cast; ring,
        by simp only [eval, Real.cos_pi_div_three]; push_cast; ring⟩
    · have : eval (mul (const r) pi) x = Real.pi / 4 := by simp only [eval, h3]; push_cast; ring
      rw [this]
      exact ⟨⟨⟨trivial, g2⟩, trivial, g2⟩, by simp only [eval, e2, Real.sin_pi_div_four]; push_cast; ring,
        by simp only [eval, e2, Real.cos_pi_div_four]; push_cast; ring⟩
    · have : eval (mul (const r) pi) x = Real.pi / 6 := by simp only [eval, h4]; push_cast; ring
      rw [this]
      exact ⟨⟨trivial, trivial, g3⟩, by simp only [eval, Real.sin_pi_div_six]; push_cast; ring,
        by simp only [eval, e3, Real.cos_pi_div_six]; push_cast; ring⟩
    · exact ⟨⟨⟨hb, trivial⟩, hb, trivial⟩, rfl, rfl⟩
  · next u =>
    obtain ⟨g1, h1⟩ := hb
    have h1 : 0 < 1 - eval u x ^ 2 := h1
    obtain ⟨g4, e4⟩ := canon_sound (add (const 1) (neg (pow u 2))) x ⟨trivial, g1⟩
    have h2 : eval (canon (add (const 1) (neg (pow u 2)))) x = 1 - eval u x ^ 2 := by
      rw [e4]; simp only [eval]; push_cast; ring
    obtain ⟨g5, e5⟩ := rroot_sound hP (q := 2) (by norm_num) g4 (by rw [h2]; exact h1)
    refine ⟨⟨g1, g5⟩, ?_, ?_⟩
    · simp only [eval, Fn.val]; exact (Real.sin_arcsin (by nlinarith) (by nlinarith)).symm
    · simp only [e5, h2, eval, Fn.val, Real.cos_arcsin, Real.sqrt_eq_rpow]; norm_num
  · next u =>
    obtain ⟨g1, -⟩ := hb
    have h1 : 0 < 1 + eval u x ^ 2 := by positivity
    obtain ⟨g4, e4⟩ := canon_sound (add (const 1) (pow u 2)) x ⟨trivial, g1⟩
    have h2 : eval (canon (add (const 1) (pow u 2))) x = 1 + eval u x ^ 2 := by
      rw [e4]; simp only [eval]; push_cast; ring
    obtain ⟨g5, e5⟩ := rroot_sound hP (q := 2) (by norm_num) g4 (by rw [h2]; exact h1)
    have e6 : eval (rroot g 2 (canon (add (const 1) (pow u 2)))) x = √(1 + eval u x ^ 2) := by
      rw [e5, h2, Real.sqrt_eq_rpow]; norm_num
    have h3 : eval (rroot g 2 (canon (add (const 1) (pow u 2)))) x ≠ 0 := by rw [e6]; exact (Real.sqrt_pos.2 h1).ne'
    refine ⟨⟨⟨g1, g5, h3⟩, trivial, g5, h3⟩, ?_, ?_⟩
    · simp only [eval, e6, Fn.val, Real.sin_arctan]
    · simp only [eval, e6, Fn.val, Real.cos_arctan]; push_cast; ring
  · exact ⟨⟨⟨hb, trivial⟩, hb, trivial⟩, rfl, rfl⟩

theorem scMul_sound {u : Expr × Expr} {x t : ℝ} (h : SC u x t) (n : ℤ) : SC (scMul u n) x (n * t) := by
  obtain ⟨⟨g3, g4⟩, e3, e4⟩ := h
  obtain ⟨h1, h2, h3⟩ := nsc_sound g3 g4 e3 e4 n.natAbs
  unfold scMul
  split_ifs with hn
  · have : ((n.natAbs : ℕ) : ℝ) = n := by rw [Nat.cast_natAbs, abs_of_nonneg hn]
    rw [this] at h2 h3
    exact ⟨h1, h2, h3⟩
  · have : ((n.natAbs : ℕ) : ℝ) = -n := by rw [Nat.cast_natAbs, abs_of_neg (not_le.1 hn)]; push_cast; rfl
    rw [this, neg_mul] at h2 h3
    rw [Real.sin_neg] at h2
    rw [Real.cos_neg] at h3
    exact ⟨h1, by simp only [eval, h2, neg_neg], h3⟩

theorem scL_sound {g : Cfg} {x : ℝ} (hP : PosOK g x) : ∀ (l : List Expr) (ns : List ℤ), Good (lin l ns) x →
    SC (scL g l ns) x (eval (lin l ns) x)
  | [], ns => fun _ => by cases ns <;> exact ⟨⟨trivial, trivial⟩, by simp [scL, lin, eval], by simp [scL, lin, eval]⟩
  | b :: l, [] => fun _ => ⟨⟨trivial, trivial⟩, by simp [scL, lin, eval], by simp [scL, lin, eval]⟩
  | b :: l, n :: ns => by
    intro h
    unfold lin at h
    unfold scL lin
    split_ifs with h0
    · simp only [h0, ite_true] at h; exact scL_sound hP l ns h
    · simp only [h0, ite_false] at h
      obtain ⟨⟨g1, g2⟩, e1, e2⟩ := scL_sound hP l ns h.2
      obtain ⟨⟨g5, g6⟩, e5, e6⟩ := scMul_sound (scAtom_sound hP h.1.2) n
      refine ⟨⟨⟨⟨g5, g2⟩, g6, g1⟩, ⟨g6, g2⟩, g5, g1⟩, ?_, ?_⟩
      · simp only [eval, e1, e2, e5, e6, Rat.cast_intCast, Real.sin_add]
      · simp only [eval, e1, e2, e5, e6, Rat.cast_intCast, Real.cos_add]; ring

theorem rsc_sound {g : Cfg} {x : ℝ} (hP : PosOK g x) (a : Expr) (ha : Good a x) : SC (rsc g a) x (eval a x) := by
  unfold rsc
  split
  · next ns h =>
    obtain ⟨h1, h2⟩ := split_sound h ha
    rw [h2]; exact scL_sound hP _ _ h1
  · exact scAtom_sound hP ha

theorem logL_sound (x : ℝ) (l : List ℕ) (hl : ∀ p ∈ l, p ≠ 0) :
    Good (logL l) x ∧ eval (logL l) x = Real.log (l.prod : ℝ) := by
  induction l with
  | nil => exact ⟨trivial, by simp [logL, eval]⟩
  | cons p l ih =>
    obtain ⟨g1, e1⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast hl p List.mem_cons_self
    have h0 : ((l.prod : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast List.prod_ne_zero fun h => hl 0 (List.mem_cons_of_mem _ h) rfl
    have h2 : eval (const (p : ℚ)) x = (p : ℝ) := by simp [eval]
    refine ⟨⟨⟨trivial, by rw [h2]; exact hp⟩, g1⟩, ?_⟩
    have h3 : eval (logL (p :: l)) x = Real.log (eval (const (p : ℚ)) x) + eval (logL l) x := rfl
    rw [h3, h2, e1, List.prod_cons, Nat.cast_mul, Real.log_mul hp h0]

theorem logC_sound (x : ℝ) {c : ℚ} (hc : c ≠ 0) : Good (logC c) x ∧ eval (logC c) x = Real.log c := by
  have hn : c.num.natAbs ≠ 0 := by simpa using hc
  obtain ⟨g1, e1⟩ := logL_sound x (MQ.factorList c.num.natAbs)
    fun p hp => MQ.ne_zero_of_mem_factorList hn hp
  obtain ⟨g2, e2⟩ := logL_sound x (MQ.factorList c.den)
    fun p hp => MQ.ne_zero_of_mem_factorList c.den_nz hp
  unfold logC
  rw [if_neg hc]
  refine ⟨⟨g1, g2⟩, ?_⟩
  simp only [eval, e1, e2, MQ.prod_factorList]
  have h1 : (c : ℝ) = (c.num : ℝ) / c.den := by exact_mod_cast (Rat.num_div_den c).symm
  have h2 : Real.log ((c.num.natAbs : ℕ) : ℝ) = Real.log (c.num : ℝ) := by
    rw [← Real.log_abs (c.num : ℝ), Nat.cast_natAbs, Int.cast_abs]
  rw [h2, h1, Real.log_div (by exact_mod_cast Rat.num_ne_zero.2 hc) (by exact_mod_cast c.den_nz)]; ring

theorem absE_sound {a : Expr} {x : ℝ} (ha : Good a x) :
    Good (absE a) x ∧ (eval (absE a) x = eval a x ∨ eval (absE a) x = -eval a x) := by
  unfold absE
  split_ifs
  · obtain ⟨g1, e1⟩ := canon_sound (neg a) x ha
    exact ⟨g1, .inr e1⟩
  · exact ⟨ha, .inl rfl⟩

theorem logS_sound {a : Expr} {x : ℝ} (ha : Good a x) (h0 : eval a x ≠ 0) :
    Good (logS a) x ∧ eval (logS a) x = Real.log (eval a x) := by
  obtain ⟨g1, e | e⟩ := absE_sound ha
  · exact ⟨⟨g1, by rwa [e]⟩, by simp only [logS, eval, e]⟩
  · exact ⟨⟨g1, by rw [e]; exact neg_ne_zero.2 h0⟩, by simp only [logS, eval, e, Real.log_neg_eq_log]⟩

theorem logB_sound {a : Expr} {x : ℝ} (ha : Good a x) (h0 : eval a x ≠ 0) :
    Good (logB a) x ∧ eval (logB a) x = Real.log (eval a x) := by
  unfold logB
  split
  · next b c _ =>
    split_ifs with h
    · obtain ⟨hc, h1, h2⟩ := h
      have g1 := okIn_sound ha h1
      have e1 := eqv_sound h2 (x := x) ⟨ha, g1⟩ trivial
      simp only [eval] at e1
      have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      have hb : eval b x ≠ 0 := fun h => hc' (by rw [← e1, h, mul_zero])
      obtain ⟨g2, e2⟩ := logC_sound x hc
      obtain ⟨g3, e3⟩ := logS_sound g1 hb
      refine ⟨⟨g2, g3⟩, ?_⟩
      simp only [eval, e2, e3, ← e1, Real.log_mul h0 hb]; ring
    · exact logS_sound ha h0
  · exact logS_sound ha h0

theorem logU_sound {leaf : Expr → Expr} {x : ℝ} (hl : ∀ a, Good a x → eval a x ≠ 0 →
    Good (leaf a) x ∧ eval (leaf a) x = Real.log (eval a x)) (a : Expr) (ha : Good a x) (h0 : eval a x ≠ 0) :
    Good (logU leaf a) x ∧ eval (logU leaf a) x = Real.log (eval a x) := by
  induction a with
  | mul a b iha ihb =>
    simp only [eval, ne_eq, mul_eq_zero, not_or] at h0
    obtain ⟨g1, e1⟩ := iha ha.1 h0.1
    obtain ⟨g2, e2⟩ := ihb ha.2 h0.2
    exact ⟨⟨g1, g2⟩, by simp [logU, eval, e1, e2, Real.log_mul h0.1 h0.2]⟩
  | div a b iha ihb =>
    have hb := ha.2.2
    have ha0 : eval a x ≠ 0 := by
      intro h; apply h0; simp [eval, h]
    obtain ⟨g1, e1⟩ := iha ha.1 ha0
    obtain ⟨g2, e2⟩ := ihb ha.2.1 hb
    refine ⟨⟨g1, g2⟩, ?_⟩
    simp only [logU, eval, e1, e2, Real.log_div ha0 hb]; ring
  | pow a n iha =>
    cases n with
    | zero => exact ⟨trivial, by simp [logU, eval]⟩
    | succ m =>
      have ha0 : eval a x ≠ 0 := fun h => h0 (by simp [eval, h])
      obtain ⟨g1, e1⟩ := iha ha ha0
      exact ⟨⟨trivial, g1⟩, by simp [logU, eval, e1, Real.log_pow]⟩
  | neg a iha =>
    have ha0 : eval a x ≠ 0 := fun h => h0 (by simp [eval, h])
    obtain ⟨g1, e1⟩ := iha ha ha0
    exact ⟨g1, by simp [logU, eval, e1, Real.log_neg_eq_log]⟩
  | exp a _ => exact ⟨ha, by simp [logU, eval]⟩
  | root a q iha =>
    obtain ⟨g, hpos, hq⟩ := ha
    obtain ⟨g1, e1⟩ := iha g hpos.ne'
    exact ⟨⟨trivial, g1⟩, by simp [logU, eval, e1, Real.log_rpow hpos]⟩
  | const c => exact logC_sound x (by simpa [eval] using h0)
  | var => exact hl _ ha h0
  | add a b _ _ => exact hl _ ha h0
  | log a _ => exact hl _ ha h0
  | pi => exact hl _ ha h0
  | fn f a _ =>
    cases f
    case cos =>
      have h1 : 1 - Real.sin (eval a x) ^ 2 = Real.cos (eval a x) ^ 2 := by
        rw [Real.cos_sq']
      obtain ⟨g1, e1⟩ := canon_sound (add (const 1) (neg (pow (fn .sin a) 2))) x ⟨trivial, ha.1, trivial⟩
      have e2 : eval (canon (add (const 1) (neg (pow (fn .sin a) 2)))) x = Real.cos (eval a x) ^ 2 := by
        rw [e1, ← h1]; simp only [eval, Fn.val]; push_cast; ring
      obtain ⟨g2, e3⟩ := hl _ g1 (by rw [e2]; exact pow_ne_zero 2 h0)
      refine ⟨⟨trivial, g2⟩, ?_⟩
      simp only [logU, eval, e3, e2, Real.log_pow, Fn.val]
      push_cast; ring
    all_goals exact hl _ ha h0

theorem logR_sound (g : Cfg) {x : ℝ} : ∀ (m : ℕ) {a : Expr}, Good a x → eval a x ≠ 0 →
    Good (logR g m a) x ∧ eval (logR g m a) x = Real.log (eval a x)
  | 0, _, ha, h0 => logB_sound ha h0
  | m + 1, a, ha, h0 => by
    unfold logR
    obtain ⟨ga, ea⟩ := absE_sound ha
    have ha0 : eval (absE a) x ≠ 0 := by rcases ea with e | e <;> rw [e] <;> simpa using h0
    have hl : Real.log (eval (absE a) x) = Real.log (eval a x) := by rcases ea with e | e <;> simp [e, Real.log_neg_eq_log]
    split
    · next n b _ =>
      split_ifs with h
      · obtain ⟨hn, h1, h2⟩ := h
        have g1 := okIn_sound ga h1
        have e1 := eqv_sound h2 (x := x) ga g1
        simp only [eval] at e1
        obtain ⟨g2, e2⟩ := logU_sound (fun _ => logR_sound g m) b g1 (by rw [← e1]; exact pow_ne_zero n ha0)
        refine ⟨⟨trivial, g2⟩, ?_⟩
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        simp only [eval, e2, ← e1, Real.log_pow, ← hl]
        push_cast; field_simp
      · exact logB_sound ha h0
    · exact logB_sound ha h0

theorem rlog_sound (g : Cfg) (a : Expr) (x : ℝ) (ha : Good a x) (h0 : eval a x ≠ 0) :
    Good (rlog g a) x ∧ eval (rlog g a) x = Real.log (eval a x) := by
  unfold rlog
  split
  · next b _ =>
    split_ifs with h
    · have g1 := okIn_sound ha h.1
      have e1 := eqv_sound h.2 ha g1
      rw [e1] at h0 ⊢
      exact logU_sound (fun _ => logR_sound g 3) b g1 h0
    · exact logU_sound (fun _ => logR_sound g 3) a ha h0
  · exact logU_sound (fun _ => logR_sound g 3) a ha h0

theorem ratan_sound {a : Expr} {x : ℝ} (ha : Good a x) :
    Good (ratan a) x ∧ eval (ratan a) x = Real.arctan (eval a x) := by
  unfold ratan
  split_ifs
  · obtain ⟨g1, e1⟩ := canon_sound (neg a) x ha
    exact ⟨⟨g1, trivial⟩, by simp only [eval, Fn.val, e1, Real.arctan_neg, neg_neg]⟩
  · exact ⟨⟨ha, trivial⟩, rfl⟩

/-- **Soundness of the rewrite.** -/
theorem rw_sound (g : Cfg) (e : Expr) (x : ℝ) (hP : PosOK g x) (h : Good e x) :
    Good (rw g e) x ∧ eval (rw g e) x = eval e x := by
  induction e with
  | const c => exact ⟨trivial, rfl⟩
  | var => exact ⟨trivial, rfl⟩
  | pi => exact ⟨trivial, rfl⟩
  | add a b iha ihb =>
    obtain ⟨g1, e1⟩ := iha h.1; obtain ⟨g2, e2⟩ := ihb h.2
    exact ⟨⟨g1, g2⟩, by simp [rw, eval, e1, e2]⟩
  | mul a b iha ihb =>
    obtain ⟨g1, e1⟩ := iha h.1; obtain ⟨g2, e2⟩ := ihb h.2
    exact ⟨⟨g1, g2⟩, by simp [rw, eval, e1, e2]⟩
  | neg a iha =>
    obtain ⟨g1, e1⟩ := iha h
    exact ⟨g1, by simp [rw, eval, e1]⟩
  | div a b iha ihb =>
    obtain ⟨g1, e1⟩ := iha h.1; obtain ⟨g2, e2⟩ := ihb h.2.1
    exact ⟨⟨g1, g2, by rw [e2]; exact h.2.2⟩, by simp [rw, eval, e1, e2]⟩
  | pow a n iha =>
    obtain ⟨g1, e1⟩ := iha h
    exact ⟨g1, by simp [rw, eval, e1]⟩
  | exp a iha =>
    obtain ⟨g1, e1⟩ := iha h
    obtain ⟨g0, e0⟩ := canon_sound _ x g1
    obtain ⟨g2, e2⟩ := rexp_sound g hP 1 _ g0
    exact ⟨g2, by simp [rw, eval, e2, e0, e1]⟩
  | log a iha =>
    obtain ⟨g1, e1⟩ := iha h.1
    obtain ⟨g0, e0⟩ := canon_sound _ x g1
    obtain ⟨g2, e2⟩ := rlog_sound g (canon (rw g a)) x g0 (by rw [e0, e1]; exact h.2)
    exact ⟨g2, by simp [rw, eval, e2, e0, e1]⟩
  | root a q iha =>
    obtain ⟨g1, e1⟩ := iha h.1
    obtain ⟨g0, e0⟩ := canon_sound _ x g1
    have h2 : eval (canon (rw g a)) x = eval a x := by rw [e0, e1]
    obtain ⟨g4, e4⟩ := rroot_sound hP h.2.2 g0 (by rw [h2]; exact h.2.1)
    exact ⟨g4, by simp only [rw, e4, eval, h2]⟩
  | fn f a iha =>
    obtain ⟨g', e'⟩ := iha h.1
    obtain ⟨g1, e0⟩ := canon_sound _ x g'
    have e1 : eval (canon (rw g a)) x = eval a x := by rw [e0, e']
    cases f
    case sin =>
      obtain ⟨⟨g2, -⟩, e2, -⟩ := rsc_sound hP _ g1
      exact ⟨g2, by simp [rw, eval, e2, e1, Fn.val]⟩
    case cos =>
      obtain ⟨⟨-, g2⟩, -, e2⟩ := rsc_sound hP _ g1
      exact ⟨g2, by simp [rw, eval, e2, e1, Fn.val]⟩
    case sinh =>
      obtain ⟨g2, e2⟩ := rexp_sound g hP 1 _ g1
      obtain ⟨g3, e3⟩ := rexp_sound g hP (-1) _ g1
      refine ⟨⟨trivial, g2, g3⟩, ?_⟩
      simp only [rw, eval, e2, e3, e1, Fn.val, Real.sinh_eq]; push_cast; ring_nf
    case cosh =>
      obtain ⟨g2, e2⟩ := rexp_sound g hP 1 _ g1
      obtain ⟨g3, e3⟩ := rexp_sound g hP (-1) _ g1
      refine ⟨⟨trivial, g2, g3⟩, ?_⟩
      simp only [rw, eval, e2, e3, e1, Fn.val, Real.cosh_eq]; push_cast; ring_nf
    case arctan =>
      obtain ⟨g2, e2⟩ := ratan_sound g1
      exact ⟨g2, by simp only [rw, e2, e1, eval, Fn.val]⟩
    case arcsin =>
      have h1 : 0 < 1 - eval a x ^ 2 := h.2
      obtain ⟨g4, e4⟩ := canon_sound (add (const 1) (neg (pow (canon (rw g a)) 2))) x ⟨trivial, g1⟩
      have h2 : eval (canon (add (const 1) (neg (pow (canon (rw g a)) 2)))) x = 1 - eval a x ^ 2 := by
        rw [e4]; simp only [eval, e1]; push_cast; ring
      obtain ⟨g5, e5⟩ := rroot_sound hP (q := 2) (by norm_num) g4 (by rw [h2]; exact h1)
      have e6 : eval (rroot g 2 (canon (add (const 1) (neg (pow (canon (rw g a)) 2))))) x = √(1 - eval a x ^ 2) := by
        rw [e5, h2, Real.sqrt_eq_rpow]; norm_num
      obtain ⟨g6, e7⟩ := canon_sound (div (canon (rw g a))
        (rroot g 2 (canon (add (const 1) (neg (pow (canon (rw g a)) 2)))))) x
        ⟨g1, g5, by rw [e6]; exact (Real.sqrt_pos.2 h1).ne'⟩
      obtain ⟨g7, e8⟩ := ratan_sound g6
      refine ⟨g7, ?_⟩
      simp only [rw]
      rw [e8, e7]
      simp only [eval, e6, e1, Fn.val]
      exact (Real.arcsin_eq_arctan ⟨by nlinarith, by nlinarith⟩).symm
    case arsinh =>
      have h1 : 0 < eval a x ^ 2 + 1 := by positivity
      obtain ⟨g4, e4⟩ := canon_sound (add (pow (canon (rw g a)) 2) (const 1)) x ⟨g1, trivial⟩
      have h2 : eval (canon (add (pow (canon (rw g a)) 2) (const 1))) x = eval a x ^ 2 + 1 := by
        rw [e4]; simp only [eval, e1]; push_cast; ring
      obtain ⟨g5, e5⟩ := rroot_sound hP (q := 2) (by norm_num) g4 (by rw [h2]; exact h1)
      have e6 : eval (add (canon (rw g a)) (rroot g 2 (canon (add (pow (canon (rw g a)) 2) (const 1))))) x =
          eval a x + √(1 + eval a x ^ 2) := by
        simp only [eval, e1, e5, h2, Real.sqrt_eq_rpow, add_comm (1 : ℝ)]; norm_num
      have h3 : 0 < eval a x + √(1 + eval a x ^ 2) := by
        have := Real.lt_sqrt_of_sq_lt (show (-eval a x) ^ 2 < 1 + eval a x ^ 2 by nlinarith)
        linarith
      obtain ⟨g7, e8⟩ := canon_sound
        (add (canon (rw g a)) (rroot g 2 (canon (add (pow (canon (rw g a)) 2) (const 1))))) x ⟨g1, g5⟩
      rw [← e8] at e6
      obtain ⟨g6, e7⟩ := rlog_sound g _ x g7 (by rw [e6]; exact h3.ne')
      exact ⟨g6, by simp only [rw]; rw [e7, e6]; simp only [eval, Fn.val, Real.arsinh]⟩
    case artanh =>
      have h2 := Fn.one_add_ne h.2
      have h3 := Fn.one_sub_ne h.2
      obtain ⟨g2, e2⟩ := canon_sound (add (const 1) (canon (rw g a))) x ⟨trivial, g1⟩
      obtain ⟨g3, e3⟩ := canon_sound (add (const 1) (neg (canon (rw g a)))) x ⟨trivial, g1⟩
      have e4 : eval (canon (add (const 1) (canon (rw g a)))) x = 1 + eval a x := by
        rw [e2]; simp only [eval, e1]; push_cast; ring
      have e5 : eval (canon (add (const 1) (neg (canon (rw g a))))) x = 1 - eval a x := by
        rw [e3]; simp only [eval, e1]; push_cast; ring
      obtain ⟨g4, e6⟩ := rlog_sound g _ x g2 (by rw [e4]; exact h2)
      obtain ⟨g5, e7⟩ := rlog_sound g _ x g3 (by rw [e5]; exact h3)
      refine ⟨⟨trivial, g4, g5⟩, ?_⟩
      simp only [rw, eval, e6, e7, e4, e5, Fn.val]
      rw [Real.log_div h2 h3]
      push_cast; ring
    all_goals exact ⟨⟨g1, by rw [e1]; exact h.2⟩, by simp only [rw, eval, e1]⟩

theorem PosOK.close {g : Cfg} {x : ℝ} (h : PosOK g x) : PosOK g.close x := by
  intro e he
  simp only [Cfg.close, List.mem_dedup, List.mem_append, List.mem_map] at he
  rcases he.symm with he | ⟨p, hp, rfl⟩
  · exact h e he
  · obtain ⟨g1, e1⟩ := rw_sound { g with pos := [] } p x (by simp [PosOK]) (h p hp).1
    obtain ⟨g2, e2⟩ := canon_sound _ x g1
    exact ⟨g2, by rw [e2, e1]; exact (h p hp).2⟩

end Expr

end AntiderivCheck
