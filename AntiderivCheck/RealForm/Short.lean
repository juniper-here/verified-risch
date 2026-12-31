import AntiderivCheck.RealForm.Spell

/-!
# The shortest spelling

An answer is a sum of products `g · h`, with `g` a fraction over the table of atoms and `h` a product of logs and
arctangents. Each `g` is written in every way of a fixed finite list, and the shortest is kept:

* numerator and denominator multiplied out, or with their multiple factors as powers; one fraction, or a sum of fractions;
* for `sin` and `cos` of one argument `b`: a normal form `(A(u) + B(u) v) / Q(u)` for each of the pairs `(u, v)` = `(sin, cos)`,
  `(cos, sin)`, `(tan, sec)`, `(cot, csc)`, `(sec, tan)`, `(csc, cot)`, with the argument `b` or `b / 2`; the same for `exp b` with
  `sinh` and `cosh`;
* the inverse of the normal form of `1 / g`;
* for `h = 1`, the additive constants that cancel a term of the numerator or give it a multiple factor.

The list depends only on the value of `g`, not on how it was entered, and lengths do not count rational coefficients of the terms, so the
choice is the same for every spelling of the integrand and for every rational multiple of it. The ways of writing
one fraction are in `Spell.lean`. Every step keeps the value: `StageValue.lean`.
-/

namespace AntiderivCheck.RealForm.Short

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

/-! ### Additive constants -/

/-- `c` with `p - c = a q ^ k` for a polynomial `q` and `k > 1`: the coefficients of `q` from the highest ones of `p`. -/
def perfect (p : UP) : List ℚ :=
  let n := p.length - 1
  let F := UP.smul (MQ.inv (UP.lead p)) p
  ((List.range (n + 1)).drop 2).filterMap fun k => if n % k ≠ 0 ∨ 40 < n then none else
    let m := n / k
    let pow (q : UP) : UP := (List.range k).foldl (fun a _ => UP.mul a q) [MQ.one]
    let q := ((List.range m).map (· + 1)).foldl (fun q j =>
      q.set (m - j) (MQ.mul [(1 / (k : ℚ), 1)] (MQ.sub (F.getD (n - j) []) ((pow q).getD (n - j) []))))
      (List.replicate m [] ++ [MQ.one])
    match UP.smul (UP.lead p) (UP.sub F (pow q)) with
    | [[(c, 1)]] => some c
    | _ => none

/-- `c = (n / d)(root)` for the factors of the derivative of `n / d`: then `n - c d` has a multiple factor. -/
def critical (at_ : ℕ → Expr) (g : Frac) : List Poly :=
  match (PP.vars g.1 ++ PP.vars g.2).dedup with
  | [i] => match UP.ofPoly at_ i g.1, UP.ofPoly at_ i g.2 with
    | some n, some d =>
      let der (p : Poly) : Poly := PP.nz (p.map fun t => (t.1 * t.2.getD i 0, t.2.set i (t.2.getD i 0 - 1)))
      let w := PP.sub (PP.mul (der g.1) g.2) (PP.mul g.1 (der g.2))
      let qs := (if 60 < PP.degree i w then [] else irreducible (factorsOf [] w)).filterMap fun q => UP.ofPoly at_ i q.1
      (if d.length = 1 then (perfect (UP.smul (MQ.inv (UP.lead d)) n)).map PP.ofRat else []) ++ qs.filterMap fun q =>
        if q.length < 2 then none else
        let a := (UP.divMod n q).2
        let b := (UP.divMod d q).2
        if b = [] then none else if a = [] then some [] else if a.length ≠ b.length then none else
          let c := MQ.mul (UP.lead a) (MQ.inv (UP.lead b))
          if UP.sub a (UP.smul c b) ≠ [] then none else match c with
            | [(c, 1)] => some (PP.ofRat c)
            | _ => none
    | _, _ => []
  | _ => []

/-- The constants to subtract from `g`: those that cancel a term of the numerator, and, with `true`, those that give it a multiple factor. -/
def shifts (at_ : ℕ → Expr) (g : Frac) : List (Bool × Poly) :=
  let isC (i : ℕ) : Bool := !(at_ i).hasVar
  if (PP.vars g.2).any isC then [(false, [])] else
    let part (c : Bool) (m : Mono) : Mono := Mono.trim (m.zipIdx.map fun ei => if isC ei.2 = c then ei.1 else 0)
    let l := g.2.map fun d => PP.nz (g.1.filterMap fun t => if part false t.2 = d.2 then some (t.1 / d.1, part true t.2) else none)
    l.dedup.map (false, ·) ++ ((critical at_ g).dedup.filter (!l.contains ·)).map (true, ·)

/-! ### Normal forms -/

/-- The value of `p` with atoms replaced; powers are shared by collecting in the first atom. -/
def subst : List (ℕ × Frac) → Poly → M Frac
  | [], p => do if inTable (← get) p then pure (Frac.ofPoly p) else throw "atom"
  | (i, f) :: σ, p => (PP.coeffs i p).reverse.foldlM (fun out c => do fadd (← fmul out f) (← subst σ c)) fzero

def substF (σ : List (ℕ × Frac)) (g : Frac) : M Frac := do fdiv (← subst σ g.1) (← subst σ g.2)

/-- A new entry of the table, also for an expression that has one. -/
def push (e : Expr) (rel : Option (ℕ × Poly × Poly) := none) : M ℕ := do
  let s ← get
  set { s with atoms := s.atoms.push e, rels := s.rels.push rel, need := .good e :: s.need }
  pure s.atoms.size

/-- The pair `(u, v)` number `j` for `S = sin b`, `C = cos b` (or `sinh b`, `cosh b`), and `S`, `C` in it. -/
def pair (hyp : Bool) (b : Expr) (j : ℕ) : M (Sys × Frac × Frac) := do
  let S := fn (if hyp then .sinh else .sin) b
  let C := fn (if hyp then .cosh else .cos) b
  let sgn (x : ℤ) : ℚ := if hyp then x else -x
  -- `(u, v, r₀, r₂)` with `v² = r₀ + r₂ u²`
  let (U, V, r0, r2) : Expr × Expr × ℚ × ℚ := match j with
    | 0 => (S, C, 1, sgn 1)
    | 1 => (C, S, -sgn 1, sgn 1)
    | 2 => (div S C, div (const 1) C, 1, -sgn 1)
    | 3 => (div C S, div (const 1) S, -sgn 1, 1)
    | 4 => (div (const 1) C, div S C, sgn 1, -sgn 1)
    | _ => (div (const 1) S, div C S, sgn 1, 1)
  let u ← push U
  let r := PP.nz [(r2, Mono.mul (Mono.single u) (Mono.single u)), (r0, [])]
  let v ← push V (some (2, r, PP.one))
  let a (i : ℕ) : Frac := Frac.ofPoly (Poly.atom i)
  let (s, c) ← match j with
    | 0 => pure (a u, a v)
    | 1 => pure (a v, a u)
    | 2 => do pure (← fdiv (a u) (a v), ← finv (a v))
    | 3 => do pure (← finv (a v), ← fdiv (a u) (a v))
    | 4 => do pure (← fdiv (a v) (a u), ← finv (a u))
    | _ => do pure (← finv (a u), ← fdiv (a v) (a u))
  pure (⟨u, v, r⟩, s, c)

/-- `N(t) / D(t)` with `t = tan (b / 2)` (or `tanh`), atom `t`, as a quotient of polynomials in `sin b` and `cos b`: both are multiplied by
`cos (b / 2) ^ (2 m)`, `2 m` the smallest even bound for the degrees. The pair is `(sin, cos)` or `(cos, sin)`. -/
def homog (hyp : Bool) (b : Expr) (t j : ℕ) (g : Frac) : M (Sys × Frac) := do
  let (S, x, y) ← pair hyp b j
  let m := (max (PP.degree t g.1) (PP.degree t g.2) + 1) / 2
  let h : ℚ := 1 / 2
  -- `cos² (b / 2)`, `sin² (b / 2)`, `sin (b / 2) cos (b / 2)`
  let c2 := PP.smul h (PP.add y.1 PP.one)
  let s2 := if hyp then PP.smul h (PP.sub y.1 PP.one) else PP.smul h (PP.sub PP.one y.1)
  let sc := PP.smul h x.1
  let f (p : Poly) : Poly := (PP.coeffs t p).zipIdx.foldl (fun acc ck =>
      let q := PP.mul (PP.pow s2 (ck.2 / 2)) (PP.pow c2 (m - (ck.2 + 1) / 2))
      PP.add acc (PP.mul ck.1 (if ck.2 % 2 = 1 then PP.mul q sc else q))) []
  if (PP.coeffs t g.1).length ≤ 2 * m + 1 ∧ (PP.coeffs t g.2).length ≤ 2 * m + 1 then pure (S, ← mkF (f g.1) (f g.2)) else throw "degree"

/-- `r b` for a rational `r`. -/
def scaled (r : ℚ) (b : Expr) : Expr := if r = 1 then b else order (mul (const r) b)

/-- `g` in `exp a` (atom `i`) as `g'` in `exp (k a)` with the largest `k`. -/
def maxExp (i : ℕ) (a : Expr) (g : Frac) : M (ℕ × Expr × Frac) := do
  let k := (g.1 ++ g.2).foldl (fun k t => Nat.gcd k (t.2.getD i 0)) 0
  if k < 2 then pure (i, a, g) else
    let b := scaled k a
    let j ← push (exp b)
    let f (p : Poly) : Poly := PP.nz (p.map fun t => (t.1, Mono.mul (t.2.set i 0) (List.replicate j 0 ++ [t.2.getD i 0 / k])))
    if (g.1 ++ g.2).all fun t => t.2.getD i 0 % k = 0 then pure (j, b, (f g.1, f g.2)) else throw "power"

/-- `p`, times the atom `i` for `e = 1`. -/
def timesAtom (e i : ℕ) (p : Poly) : Poly := if e = 1 then PP.mul p (Poly.atom i) else p

/-- In every term the exponents of the atoms `i` and `j` have the same parity. -/
def sameParity (i j : ℕ) (p : Poly) : Bool := p.all fun t => t.2.getD i 0 % 2 = t.2.getD j 0 % 2

/-- `g` in `sin a`, `cos a` (atoms `i`, `j`) as `g'` in `sin (2ⁿ a)`, `cos (2ⁿ a)` with the largest `n`. -/
def maxTrig : ℕ → ℕ → ℕ → Expr → Frac → M (ℕ × ℕ × Expr × Frac)
  | 0, i, j, a, g => pure (i, j, a, g)
  | n + 1, i, j, a, g => do
    let par (p : Poly) : List ℕ := (p.map fun t => (t.2.getD i 0 + t.2.getD j 0) % 2).dedup
    match par g.1, par g.2 with
    | [e], [e'] => if e ≠ e' ∨ i = j then pure (i, j, a, g) else do
      let b := scaled 2 a
      let i' ← push (fn .sin b)
      let s := Poly.atom i'
      let j' ← push (fn .cos b) (some (2, PP.sub PP.one (PP.mul s s), PP.one))
      let c := Poly.atom j'
      let h : ℚ := 1 / 2
      -- `sin² a`, `cos² a`, `sin a cos a`
      let s2 := PP.smul h (PP.sub PP.one c)
      let c2 := PP.smul h (PP.add PP.one c)
      let sc := PP.smul h s
      assumeNe (timesAtom e i PP.one)
      let f (p : Poly) : Poly := (timesAtom e i p).foldl (fun acc t =>
          let x := t.2.getD i 0
          let y := t.2.getD j 0
          let m := Mono.trim ((t.2.set i 0).set j 0)
          let q := PP.mul (PP.pow s2 (x / 2)) (PP.pow c2 (y / 2))
          PP.add acc (PP.mul [(t.1, m)] (if x % 2 = 1 then PP.mul q sc else q))) []
      if sameParity i j (timesAtom e i g.1) && sameParity i j (timesAtom e i g.2) then maxTrig n i' j' b (← mkF (f g.1) (f g.2)) else throw "parity"
    | _, _ => pure (i, j, a, g)

/-- The table entry. -/
def look : M (ℕ → Expr) := do let s ← get; pure fun i => s.atoms.getD i var

/-- `∑ p cos (k b) + ∑ p sin (k b)`, or with `cosh` and `sinh`: the `p` for each `k`, with `true` for `sin`. -/
abbrev Harm := List ((ℤ × Bool) × Poly)

def Harm.put (t : (ℤ × Bool) × Poly) : Harm → Harm
  | [] => [t]
  | u :: l => if u.1 = t.1 then (u.1, PP.add u.2 t.2) :: l else u :: put t l

/-- Times `cos b`: `cos b f (k b) = (f ((k + 1) b) + f ((k - 1) b)) / 2`. -/
def Harm.mulC (h : Harm) : Harm :=
  h.foldl (fun a t => Harm.put ((t.1.1 + 1, t.1.2), PP.smul (1 / 2) t.2) (Harm.put ((t.1.1 - 1, t.1.2), PP.smul (1 / 2) t.2) a)) []

/-- Times `sin b`. -/
def Harm.mulS (hyp : Bool) (h : Harm) : Harm :=
  h.foldl (fun a t =>
    let c : ℚ := if t.1.2 && !hyp then -1 / 2 else 1 / 2
    Harm.put ((t.1.1 + 1, !t.1.2), PP.smul c t.2) (Harm.put ((t.1.1 - 1, !t.1.2), PP.smul (-c) t.2) a)) []

/-- `cos (-k b) = cos (k b)`, `sin (-k b) = - sin (k b)`. -/
def Harm.flip (t : (ℤ × Bool) × Poly) : (ℤ × Bool) × Poly := if t.1.1 < 0 then ((-t.1.1, t.1.2), if t.1.2 then PP.neg t.2 else t.2) else t

/-- A polynomial in `S = sin b`, `C = cos b` (or `sinh`, `cosh`; atoms `i`, `j`) as a sum over the functions of `k b`. -/
def fourier (hyp : Bool) (b : Expr) (i j : ℕ) (p : Poly) : M Expr := do
  if i = j then throw "atom"
  let at_ ← look
  let one (t : ℚ × Mono) : Harm := Nat.repeat Harm.mulC (t.2.getD j 0)
    (Nat.repeat (Harm.mulS hyp) (t.2.getD i 0) [((0, false), [(t.1, Mono.trim ((t.2.set i 0).set j 0))])])
  let sum : Harm := (p.flatMap one).foldl (fun a t => Harm.put (Harm.flip t) a) []
  pure (sum.foldl (fun e t => if t.2 = [] then e else sadd e (smulE (polyE at_ t.2) (
    if t.1.1 = 0 then const (if t.1.2 then 0 else 1) else
      fn (if t.1.2 then (if hyp then .sinh else .sin) else if hyp then .cosh else .cos) (scaled t.1.1 b)))) (const 0))

/-- The value of `m` with the table restored, `none` for an error. -/
def try_ {α : Type} (m : M α) : M (Option (α × St)) := fun s => match m.run s with
  | .ok r => .ok (some r, s)
  | .error _ => .ok (none, s)

/-- The value of `m`, only to decide what is tried. -/
def peek {α : Type} (m : M α) : M (Option α) := fun s => match m.run s with
  | .ok r => .ok (some r.1, s)
  | .error _ => .ok (none, s)

/-- `m`, and then the table as before; only what was assumed stays. -/
def scratch {α : Type} (m : M α) : M α := fun s => match m.run s with
  | .ok (a, t) => .ok (a, { s with need := t.need })
  | .error e => .error e

/-- What a spelling is for: an argument (the shortest one, no partial fractions), a coefficient, or a summand (up to an additive constant). -/
inductive Use
  | arg | coef | summand
  deriving DecidableEq

/-- Numerator and denominator of `h` times the atom `i`, a square root of a constant. -/
def timesRoot (i : ℕ) (h : Frac) : M Frac := do
  let p := PP.mul h.1 (Poly.atom i)
  let q := PP.mul h.2 (Poly.atom i)
  let s ← get
  if !(inTable s p && inTable s q) then throw "atom"
  let n ← mkF p PP.one
  let d ← mkF q PP.one
  let c := PP.content d.1 * if negLead d then -1 else 1
  if n.2 = PP.one ∧ d.2 = PP.one then pure (PP.smul (1 / c) n.1, PP.smul (1 / c) d.1) else throw "denominator"

/-- `g` with numerator and denominator times square roots of integers. -/
def rootWays (g : Frac) : M (List Frac) := do
  let at_ ← look
  if g.2.length ≤ 1 then return [g]
  let is := ((PP.vars g.1 ++ PP.vars g.2).dedup.filter fun i => match at_ i with
      | root (const _) 2 => true
      | _ => false).take 3
  is.foldlM (fun alt i => alt.foldlM (fun acc h => do
    match ← try_ (timesRoot i h) with
    | some (h, s) => do set s; pure (if acc.contains h then acc else acc ++ [h])
    | none => pure acc) alt) [g]

/-- `x ^ (4 / 3)` in place of `x x ^ (1 / 3)`. -/
def unfoldRoot (rs : Array (Option (ℕ × Poly × Poly))) (g : Frac) : Option Frac := do
  let vs := (PP.vars g.1 ++ PP.vars g.2).dedup
  let (i, q, j) ← vs.findSome? fun i => match rs.getD i none with
    | some (q, n, d) =>
      let j := PP.nvars n - 1
      if n = Poly.atom j ∧ d = PP.one ∧ vs.contains j then some (i, q, j) else none
    | none => none
  let f (p : Poly) : Poly := PP.nz (p.map fun t => (t.1, Mono.trim (Mono.mul (t.2.set j 0) (List.replicate i 0 ++ [q * t.2.getD j 0]))))
  pure (Frac.mk (f g.1) (f g.2))

/-- Without the constant terms. -/
def Sp.free (s : Sp) : Sp :=
  let l := s.2.filter fun t => (t.num ++ t.den).any (·.1.hasVar)
  if l.length = s.2.length then s else (size (Order.sumE l), l)

/-- The spellings of `g`; those found for `1 / g`, inverted. -/
def waysOf (S : Option Sys) (hints : List Poly) (full : Bool) (g : Frac) : M (List Way) := do
  if g.1 = [] then return [(0, (0, []))]
  let at_ ← look
  let a := spell at_ S hints full g
  match S with
  | none => pure a
  | some S =>
    if 10 < g.1.length + g.2.length then pure a else
      match ← try_ (do rational S.v (← finv g)) with
      | none => pure a
      | some (h, s) => do
        set s
        let at_ ← look
        pure (a ++ (oneFrac at_ (some S) [] h (factorize S hints h.1) (factorize S hints h.2)).map fun w =>
          (w.1, sp (div (const 1) (Order.sumE w.2.2))))

/-- The shortest spelling of `g` in the present table, with an additive constant for a summand, and the inverse of the one for `1 / g`. -/
def spellings (S : Option Sys) (hints : List Poly) (use : Use) (g : Frac) : M (Sp × Frac) := do
  let alt ← rootWays g
  let at_ ← look
  let rels := (← get).rels
  let alt := alt ++ (alt.filterMap (unfoldRoot rels)).filter (!alt.contains ·)
  -- radicands are tried as factors
  let hints := hints ++ (PP.vars g.1 ++ PP.vars g.2).filterMap fun i => match rels.getD i none, at_ i with
    | some (_, n, d), root _ _ => if d = PP.one then some n else none
    | _, _ => none
  let gs : List (Bool × Frac) := if use = .summand then
    alt.flatMap fun g => ((shifts at_ g).filter fun c => (PP.vars c.2).all fun i => !(at_ i).hasVar).map
      fun c => (c.1, PP.sub g.1 (PP.mul c.2 g.2), g.2) else alt.map (false, ·)
  let l ← gs.foldlM (fun (l : List Way) cg => do
    -- a constant is added only for a shorter form
    pure (l ++ (← waysOf S hints (!cg.1) cg.2).map fun w => (if cg.1 then w.1 + 7 else w.1, if use = .summand then Sp.free w.2 else w.2))) []
  let l := if use = .arg then l.filter (·.1 ≠ 4) else l
  match choose (if use = .arg then 0 else 10) l with
  | some s => pure (s, g)
  | none => throw "no spelling"

/-- The functions to be rewritten: `exp a`, or `sin a` and `cos a`. -/
def gens (at_ : ℕ → Expr) (g : Frac) : List (Bool × Expr) :=
  let l := ((PP.vars g.1 ++ PP.vars g.2).filterMap fun i => match at_ i with
    | exp a => some (true, a)
    | fn .sin a | fn .cos a => some (false, a)
    | _ => none).dedup
  ((l.map fun t => (Order.key t.2, t)).mergeSort fun a b => Order.le a.1 b.1).map (·.2)

/-- A function of the table that is rewritten: the new argument `b`, the fraction, and the fraction again from the values of `sin b` and `cos b` (or
`sinh b` and `cosh b`). -/
abbrev Gen := Expr × Frac × (Frac → Frac → M Frac)

/-- `cos a` with its relation to `sin a`, atom `i`. -/
def cosRel (i : ℕ) : Option (ℕ × Poly × Poly) := some (2, PP.sub PP.one (PP.mul (Poly.atom i) (Poly.atom i)), PP.one)

def startGen (hyp : Bool) (a : Expr) (g : Frac) : M Gen := do
  match (← get).atoms.idxOf? (if hyp then exp a else fn .sin a) with
  | none => throw "atom"
  | some i =>
    if hyp then do
      let (i, b, g) ← maxExp i a g
      pure (b, g, fun s c => do substF [(i, ← fadd s c)] g)
    else do
      let j ← atomIdx (fn .cos a) (cosRel i)
      let (i, j, b, g) ← maxTrig 3 i j a g
      pure (b, g, fun s c => substF [(i, s), (j, c)] g)

/-- `sin (2 u)` and `cos (2 u)`. -/
def double (hyp : Bool) (x y : Frac) : M (Frac × Frac) := do
  let xy ← fmul x y
  let y2 ← fmul y y
  let x2 ← fmul x x
  pure (Frac.smul 2 xy, ← if hyp then fadd x2 y2 else fsub y2 x2)

/-- In the pair number `j` for the argument `b` or `b / 2`. -/
def byPair (hints : List Poly) (use : Use) (lim : ℕ) (hyp half : Bool) (j : ℕ) (t : Gen) : M (Sp × Frac) := do
  let (S, x, y) ← pair hyp (if half then scaled (1 / 2) t.1 else t.1) j
  let (x, y) ← if half then double hyp x y else pure (x, y)
  let h ← rational S.v (← t.2.2 x y)
  if lim < h.1.length + h.2.length then throw "too long"
  spellings (some S) hints use h

/-- In `sin b` and `cos b`, by way of `tan (b / 2)`. -/
def byHalf (hints : List Poly) (use : Use) (lim : ℕ) (hyp : Bool) (k : ℕ) (t : Gen) : M (Sp × Frac) := do
  let (S, x, y) ← pair hyp (scaled (1 / 2) t.1) 2
  let (x, y) ← double hyp x y
  let h ← t.2.2 x y
  let (S, h) ← homog hyp t.1 S.u k h
  if lim < h.1.length + h.2.length then throw "too long"
  spellings (some S) hints use h

/-- In the functions of the multiples of `b`. -/
def byMultiples (use : Use) (hyp : Bool) (t : Gen) : M (Sp × Frac) := do
  let (S, x, y) ← pair hyp t.1 0
  let h ← rational S.v (← t.2.2 x y)
  if h.2 ≠ PP.one then throw "no polynomial"
  let e ← fourier hyp t.1 S.u S.v h.1
  let l := (Order.sum (Order.terms e)).1
  let l := if use = .summand then l.filter fun t => (t.num ++ t.den).any (·.1.hasVar) else l
  pure ((size (Order.sumE l), l), h)

/-- The first shortest result, with its table. -/
def firstBest (l : List (M (Sp × Frac))) : M (Option ((Sp × Frac) × St)) :=
  l.foldlM (fun found m => do match ← try_ m with
    | none => pure found
    | some r => pure (if found.all fun t => r.1.1.1 < t.1.1.1 then some r else found)) none

def deg (g : Frac) : ℕ := (g.1 ++ g.2).foldl (fun n t => max n t.2.sum) 0
def bits (g : Frac) : ℕ := (g.1 ++ g.2).foldl (fun n t => n + Nat.log2 (t.1.num.natAbs * t.1.den)) 0

/-- For high degrees only the functions of multiples of the argument. -/
def large (g : Frac) : Bool := 40 < g.1.length + g.2.length || 12 < deg g || 600 < bits g

def trials (hints : List Poly) (use : Use) (lim : ℕ) (hyp : Bool) (t : Gen) : List (M (Sp × Frac)) :=
  let g := t.2.1
  let large := large g
  let small := deg g ≤ 8
  -- then only `tan`, `cot`, `sec` and `csc`
  let high := deg g ≤ 40 && g.1.length + g.2.length ≤ 60 && (PP.vars g.1 ++ PP.vars g.2).dedup.length ≤ if hyp then 1 else 2
  [false, true].flatMap fun half =>
    (if !large && (small || !half) then [0, 1, 2, 3, 4, 5] else (if high then [2, 3, 4] else []) ++ if half || high then [5] else []).flatMap fun j =>
      (if !large && small || !half && !large || high then [byPair hints use lim hyp half j t] else []) ++
      (if half && j = 5 then (if !large && small then [byHalf hints use lim hyp 0 t, byHalf hints use lim hyp 1 t] else []) ++ [byMultiples use hyp t] else [])

/-- Is there a `tan`, `cot`, `sec` or `csc`? -/
def quotient : Expr → Bool
  | div (fn _ _) (fn _ _) | div (const _) (fn _ _) => true
  | add a b | mul a b | div a b => quotient a || quotient b
  | neg a | pow a _ | exp a | log a | root a _ | fn _ a => quotient a
  | const _ | var | pi => false

/-- One function rewritten, where that is shorter; `sin a` and `cos a` also at the same length, but not by `tan`, `cot`, `sec` or `csc`. -/
def rewriteGen (hints : List Poly) (use : Use) (out : Sp × Frac) (a : Bool × Expr) : M (Sp × Frac) := do
  if 60 < out.2.1.length + out.2.2.length then return out
  match ← try_ (do
      let t ← startGen a.1 a.2 out.2
      pure (large t.2.1, ← firstBest (trials hints use (out.1.1 + 8) a.1 t))) with
  | some ((big, some (r, s)), _) =>
    if r.1.1 < out.1.1 || !a.1 && !big && (quotient (Order.sumE out.1.2) || !quotient (Order.sumE r.1.2)) then do set s; pure r else pure out
  | _ => pure out

/-- For `sin` and `cos` of one argument: `1 - sin²` is `cos²`. -/
def baseOf (s : St) : List (Bool × Expr) → Option Sys
  | [(false, a)] => match s.atoms.idxOf? (fn .sin a), s.atoms.idxOf? (fn .cos a) with
    | some i, some j => some ⟨i, j, PP.sub PP.one (PP.mul (Poly.atom i) (Poly.atom i))⟩
    | _, _ => none
  | _ => none

/-- The shortest spelling of `g`, its functions rewritten one after the other, with `rev` from the last one. A summand counts up to an
additive constant. -/
def shortestBy (rev : Bool) (use : Use) (hints : List Poly) (g : Frac) : M Sp := scratch do
  if g.1 = [] then return (0, [])
  let s ← get
  let fs := gens (← look) g
  let r ← (if rev then fs.reverse else fs).foldlM (rewriteGen hints use) (← spellings (baseOf s fs) hints use g)
  pure r.1

/-- The shortest spelling of `g`. -/
def shortest (use : Use) (hints : List Poly) (g : Frac) : M Sp := do
  let a ← shortestBy false use hints g
  if (gens (← look) g).length < 2 then return a
  let b ← shortestBy true use hints g
  return if b.1 < a.1 then b else a

/-! ### Logs -/

/-- An expression read with its functions as entries of the table. -/
def readE : Expr → M Frac
  | const c => pure (Frac.ofRat c)
  | add a b => do fadd (← readE a) (← readE b)
  | mul a b => do fmul (← readE a) (← readE b)
  | div a b => do fdiv (← readE a) (← readE b)
  | neg a => do pure (Frac.neg (← readE a))
  | pow a n => do fpow (← readE a) n
  | root a q => do
    match (← get).atoms.idxOf? (root a q) with
    | some i => pure (Frac.ofPoly (Poly.atom i))
    | none =>
      let r ← readE a
      match Frac.rat? r with
      | some c => if 0 < c ∧ 0 < q then rootRat c q else throw "root"
      | none => fatom (root (← toE r) q) (some (q, r.1, r.2))
  | e => fatom e

/-- The value of an expression in the table. -/
def read (e : Expr) : M Frac := do
  match toRF (← get).atoms.toList e with
  | some r => mkF r.1 r.2
  | none => readE e

def isConst (at_ : ℕ → Expr) (g : Frac) : Bool := (PP.vars g.1 ++ PP.vars g.2).all fun i => !(at_ i).hasVar

/-- Has it a constant value, but for `log (-1)`? -/
def constBut (w : ℕ) (g : Frac) : M Bool := do
  let at_ ← look
  let has (p : Poly) : Bool := (PP.vars p).contains w
  if has g.2 then return false
  ((PP.coeffs w g.1).drop 1).allM fun p => do if p = [] then pure true else pure (isConst at_ (← mkF p g.2))

/-- `log (-1)` in `log u = log (-u) + log (-1)` for the entry `i`, with atom `w` for `log (-1)`; `arsinh u = - log (√(u² + 1) - u)`. -/
def flipLog (w i : ℕ) : M (ℕ × Frac) := do
  let W : Frac := Frac.ofPoly (Poly.atom w)
  match (← look) i with
  | log u => do pure (i, ← fsub (← fatom (log (← toE (Frac.neg (← read u))))) W)
  | fn .arsinh u => do pure (i, ← fsub W (← fatom (log (sadd u (neg (root (sadd (pow u 2) (const 1)) 2))))))
  | _ => throw "log"

/-- The first of the runs that succeeds, with its table. -/
def firstOf {α : Type} : List (M α) → M (Option α)
  | [] => pure none
  | m :: l => do match ← try_ m with
    | some (a, s) => do set s; pure (some a)
    | none => firstOf l

/-- Signs of the arguments of logs: if `log (-1)` is multiplied by a function, `log p = log (-p) - log (-1)` is used for as few logs as
possible so that it is left only in a constant. If that is not possible, it is dropped. -/
def orient (f : Frac) : M Frac := do
  let s ← get
  match s.atoms.idxOf? logNeg with
  | none => pure f
  | some w =>
    if !((PP.vars f.1 ++ PP.vars f.2).contains w) then pure f else
      if (← peek (constBut w f)) = some true then pure (dropNeg s f) else
        let logs := ((PP.vars f.1 ++ PP.vars f.2).dedup.filter fun i => match s.atoms.getD i var with
          | log u | fn .arsinh u => u.hasVar
          | _ => false).map fun i => (Order.key (s.atoms.getD i var), i)
        let logs := ((logs.mergeSort fun a b => Order.le a.1 b.1).map (·.2)).take 6
        let subsets := logs.foldr (fun a (ls : List (List ℕ)) => ls ++ ls.map (a :: ·)) [[]]
        match ← firstOf ((subsets.mergeSort fun a b => a.length ≤ b.length).filterMap fun l => if l = [] then none else some do
            let g ← substF (← l.mapM (flipLog w)) f
            if (← peek (constBut w g)) = some true then pure (dropNeg (← get) g) else throw "") with
        | some g => pure g
        | none => pure (dropNeg s f)

/-- `log g` in the shortest spelling, without the constant factor of `g` if `up` holds; `- log u` for `log (1 / u)`, also for a constant `1 / u < 1`. -/
def logOf (up : Bool) (hints : List Poly) (g : Frac) : M Sp := do
  let l ← shortest .arg hints g
  let t := Order.single l.2
  let t := if up then { t with c := 1 } else t
  let u (t : Order.Term) : Expr := log (Order.sumE (Order.sum [t]).1)
  pure (sp (if t.num.any (·.1.hasVar) || (1 ≤ t.c && !t.den.any (·.1.hasVar)) then u t else neg (u ⟨1 / t.c, t.den, t.num⟩)))

/-- `c artanh u`. -/
def artanhE (hints : List Poly) (c : ℚ) (u : Frac) : M Sp := do pure (sp (mul (const c) (fn .artanh (Order.sumE (← shortest .arg hints u).2))))

/-- Is it positive everywhere, by its form? -/
def posE : Expr → Bool
  | const c => 0 < c
  | pi | exp _ | fn .cosh _ => true
  | add a b => posE a && (posE b || even b) || even a && posE b
  | mul a b | div a b => posE a && posE b
  | pow a _ | root a _ => posE a
  | _ => false
where
  even : Expr → Bool
    | pow _ n => n % 2 = 0
    | mul (const c) (pow _ n) => 0 < c && n % 2 = 0
    | _ => false

/-- No denominator that can vanish, by its form. -/
def noPole : Expr → Bool
  | const _ | var | pi => true
  | add a b | mul a b => noPole a && noPole b
  | neg a | pow a _ | exp a | root a _ => noPole a
  | div a b => noPole a && noPole b && posE b
  | fn .sin a | fn .cos a | fn .sinh a | fn .cosh a => noPole a
  | _ => false

/-- No argument of an `artanh` in `a` has a pole. -/
def noPoleIn (a : Sp) : Bool := a.2.all fun t => t.num.all fun s => match s.1 with
  | fn .artanh u => noPole u
  | _ => true

/-- `c artanh u`, `u = (P - Q) / (P + Q)`, and also with `1 / u` if `up` holds; if only one of them has no denominator that can vanish, only that. -/
def artanhOne (up : Bool) (hints : List Poly) (c : ℚ) (P Q : Frac) : M (List Sp) := do
  let u ← fdiv (← fsub P Q) (← fadd P Q)
  if u.1 = [] then pure [] else
    let a ← artanhE hints c u
    if !up then pure [a] else
      let b ← artanhE hints c (← finv u)
      pure (if noPoleIn a && !noPoleIn b then [a] else if noPoleIn b && !noPoleIn a then [b] else [a, b])

/-- `log (P / Q)` as `2 artanh u`, `u = (P - Q) / (P + Q)`, or as `artanh w`, `w = (P² - Q²) / (P² + Q²)`, or, if `up` holds, with the
inverse of `u` or `w`: `artanh u` and `artanh (1 / u)` have the same derivative. -/
def artanhOf (up : Bool) (hints : List Poly) (P Q : Frac) : M (List Sp) := do
  match (← artanhOne up hints 2 P Q) ++ (← artanhOne up hints 1 (← fmul P P) (← fmul Q Q)) with
  | [] => pure []
  | s :: l => pure [l.foldl (fun a b => if b.1 < a.1 || b.1 = a.1 && earlier (str b) (str a) then b else a) s]

/-- `log (α + β v)` with a square root `v`, atom `i`, and `α² - β² v² = - c` for a rational `c > 0`: `± arsinh (α / √c)`, up to a constant. The sign
of `β` is the one at the sample point. -/
def arsinhE (hints : List Poly) (G : Frac) (i : ℕ) : M Sp := do
  let G ← rational i G
  match PP.coeffs i G.1 with
  | [c0, c1] =>
    if (PP.vars G.2).contains i || !(inTable (← get) c0 && inTable (← get) c1 && inTable (← get) G.2) then throw "a root in the denominator" else
    let a ← mkF c0 G.2
    let b ← mkF c1 G.2
    let v := Frac.ofPoly (Poly.atom i)
    let bv ← fmul b v
    let N ← fsub (← fmul a a) (← fmul bv bv)
    match Frac.rat? N with
    | none => throw "not constant"
    | some N =>
      if 0 ≤ N then throw "not negative" else
      let u := Order.sumE (← shortest .arg hints (← fdiv a (← sqrtRat (-N)))).2
      let e ← toE b
      let neg_ := evalF ((← get).pt.getD 0) e < 0
      assume (.pos (if neg_ then neg e else e))
      pure (sp (if neg_ then neg (fn .arsinh u) else fn .arsinh u))
  | _ => throw "no root"

def arsinhOf (hints : List Poly) (P Q : Frac) : M (List Sp) := do
  let G ← fdiv P Q
  let s ← get
  if !s.conv.arsinh then return []
  let is := (PP.vars G.1 ++ PP.vars G.2).dedup.filter fun i => match s.rels.getD i none, s.atoms.getD i var with
    | some (2, _, _), root _ _ => true
    | _, _ => false
  is.foldlM (fun out i => do match ← try_ (arsinhE hints G i) with
    | some (e, s) => do set s; pure (out ++ [e])
    | none => pure out) []

/-- For `P` in `exp a` (atom `i`) with the same coefficients from both ends, up to sign: `2 k`, where `P = exp (k a) P'` and `P'` is a
polynomial in `sinh`, `cosh`. -/
def symm (i : ℕ) (P : Frac) : Option ℤ :=
  let half (p : Poly) : Option ℤ :=
    let c := PP.coeffs i p
    if c.reverse = c ∨ c.reverse = c.map PP.neg then some ((c.length : ℤ) - 1) else none
  match half P.1, half P.2 with
  | some a, some b => some (a - b)
  | _, _ => none

/-- Times a function. -/
def times (g : Sp) (h : Expr) : Expr := smulE (Order.sumE g.2) h

/-- `arcsin u = π/2 - arccos u` and `arctan u = π/2 - arccot u`, where that leaves fewer terms with `π` times a function. A constant multiple of `π` is
no reason: it is left out of an antiderivative. -/
def coFns (f : Frac) : M Frac := do
  let s ← get
  match s.atoms.idxOf? pi with
  | none => pure f
  | some p =>
    let isFn (s : St) (t : ℚ × Mono) : Bool := t.2.zipIdx.any fun ei => ei.1 ≠ 0 && (s.atoms.getD ei.2 var).hasVar
    let count (s : St) (g : Frac) : ℕ := let d := g.2.any (isFn s); (g.1 ++ g.2).countP fun t => t.2.getD p 0 ≠ 0 && (d || isFn s t)
    let co (i : ℕ) : Bool := match s.atoms.getD i var with
      | fn .arcsin _ | fn .arctan _ => !(PP.vars f.2).contains i
      | _ => false
    ((PP.vars f.1).filter co).foldlM (fun f i => do
      let j ← push (add (mul (const (1 / 2)) pi) (neg (s.atoms.getD i var)))
      match ← try_ (substF [(i, (PP.nz [(1 / 2, Mono.single p), (-1, Mono.single j)], PP.one))] f) with
      | some (g, t) => if count t g < count s f then do set t; pure g else pure f
      | none => pure f) f

/-- `c arctan (n / d)`, if it has no denominator that can vanish. -/
def arctanOne (c : ℚ) (n d : Frac) : M (List Sp) := do
  if d.1 = [] then pure [] else
    let u ← fdiv n d
    if u.1 = [] then pure [sp (const 0)] else
      let e := Order.sumE (← shortest .arg [] u).2
      pure (if noPole e then [sp (mul (const c) (fn .arctan e))] else [])

/-- `∑ arctan uᵢ` as one `arctan w` or as `- arctan (1 / w)`, where `w` or `1 / w` has no denominator that can vanish. -/
def arctanOf (us : List Frac) : M (List Sp) := do
  -- `tan (a + b) = (tan a + tan b) / (1 - tan a tan b)`
  let (n, d) ← us.foldlM (fun (nd : Frac × Frac) u => do pure (← fadd nd.1 (← fmul u nd.2), ← fsub nd.2 (← fmul u nd.1))) (fzero, fone)
  pure ((← arctanOne 1 n d) ++ (← arctanOne (-1) d n))

/-- Subexpressions replaced. -/
def replace (σ : List (Expr × Expr)) (e : Expr) : Expr := (σ.lookup e).getD (match e with
  | const c => const c
  | var => var
  | pi => pi
  | add a b => add (replace σ a) (replace σ b)
  | mul a b => mul (replace σ a) (replace σ b)
  | div a b => div (replace σ a) (replace σ b)
  | neg a => neg (replace σ a)
  | pow a n => pow (replace σ a) n
  | exp a => exp (replace σ a)
  | log a => log (replace σ a)
  | fn f a => fn f (replace σ a)
  | root a q => root (replace σ a) q)

/-- The heads in an expression, outer ones only. -/
def inner : Expr → List Expr
  | add a b | mul a b | div a b => inner a ++ inner b
  | neg a | pow a _ => inner a
  | e => if Order.isHead e then [e] else []

/-- A head with `h` done to its argument. -/
def inArg (h : Expr → M Expr) : Expr → M Expr
  | log u => do pure (log (← h u))
  | add b (neg (fn f u)) => do pure (add b (neg (fn f (← h u))))
  | fn f u => do pure (fn f (← h u))
  | a => pure a

/-- An argument in the shortest spelling, with `h` done to the heads in it. -/
def respellArg (h : Expr → M Expr) (u : Expr) : M Expr := do
  let σ ← (inner u).dedup.mapM fun a => do pure (a, ← h a)
  let σ := σ.filter fun s => s.1 ≠ s.2
  -- new heads are entries of the table as they stand
  (σ.flatMap fun s => inner s.2).dedup.foldlM (fun _ h => do let _ ← atomIdx h; pure ()) ()
  let v ← read (replace σ u)
  pure (Order.sumE (← shortest .arg [] v).2)

/-- A head with its argument in the shortest spelling, inner arguments first. -/
def respell : ℕ → Expr → M Expr
  | 0, e => pure e
  | n + 1, e => inArg (respellArg (respell n)) e

/-- `arctan (tan u)` is `u` and `arctan (cot u)` is `-u`, up to a constant. -/
def untan : Expr → Expr
  | fn .arctan (div (fn .sin a) (fn .cos b)) => if a = b then a else fn .arctan (div (fn .sin a) (fn .cos b))
  | fn .arctan (div (fn .cos a) (fn .sin b)) => if a = b then neg a else fn .arctan (div (fn .cos a) (fn .sin b))
  | e => e

/-- The roots in an expression, outer ones only. -/
def roots : Expr → List Expr
  | const _ | var | pi => []
  | add a b | mul a b | div a b => roots a ++ roots b
  | neg a | pow a _ | exp a | log a | fn _ a => roots a
  | root a q => [root a q]

/-- All radicands, also inside others. -/
def allRadicands : Expr → List Expr
  | const _ | var | pi => []
  | add a b | mul a b | div a b => allRadicands a ++ allRadicands b
  | neg a | pow a _ | exp a | log a | fn _ a => allRadicands a
  | root a _ => a :: allRadicands a

/-- `w / v` for `v'`, where `v`, `v'`, `w` are the atoms `i`, `j`, `w`; then neither `v` nor `v'` may be left. -/
def oneRoot (i j w : ℕ) (g : Frac) : M Frac := do
  let g ← substF [(j, ← fdiv (Frac.ofPoly (Poly.atom w)) (Frac.ofPoly (Poly.atom i)))] g
  if (PP.vars g.1 ++ PP.vars g.2).any fun k => k = i || k = j then throw "a single root" else pure g

/-- The same in an argument. -/
def oneArg (i j w : ℕ) (p q u : Expr) : M Expr := do
  if (allRadicands u).any fun r => r = p || r = q then toE (← oneRoot i j w (← read u)) else pure u

/-- A product of atoms with `h` done to the arguments. -/
def atomsTo (h : Expr → M Expr) (m : Mono) : M Mono := do
  if (← get).atoms.size < m.length then throw "atom"
  m.zipIdx.foldlM (fun m' (nk : ℕ × ℕ) => if nk.1 = 0 then pure m' else do
    let a := (← look) nk.2
    let e ← inArg h a
    let k ← if e = a then pure nk.2 else push e
    pure (Mono.mul m' (List.replicate k 0 ++ [nk.1]))) []

/-- `√(p q)` for `√p √q` in `l`, if both roots are gone then. -/
def mergeTwo (rs : List Expr) (l : List (Frac × Mono)) (p q : Expr) : M (List (Frac × Mono)) := do
  if rs.any fun r => (allRadicands r).any fun u => u = p || u = q then throw "a nested root"
  let s ← get
  match s.atoms.idxOf? (root p 2), s.atoms.idxOf? (root q 2) with
  | some i, some j =>
    let pq ← fmul (← read p) (← read q)
    if 1 < s.conv.own && !s.own.contains (canon (← toE pq)) then throw "not a root of the integrand"
    let w ← push (root (order (← toE pq)) 2) (some (2, pq.1, pq.2))
    l.mapM fun gh => do
      let h ← atomsTo (oneArg i j w p q) gh.2
      pure (← oneRoot i j w gh.1, h)
  | _, _ => throw "root"

/-- `√p √q` is written `√(p q)` when the two roots occur only together: `σ` replaces `√q` by `√(p q) / √p`, and the result counts if both
roots are gone. -/
def mergeRoots : ℕ → List (Frac × Mono) → M (List (Frac × Mono))
  | 0, l => pure l
  | n + 1, l => do
    let at_ ← look
    let used := (l.flatMap fun t => [t.1.1, t.1.2, [(1, t.2)]]).flatMap PP.vars |>.dedup
    let rs := (used.flatMap fun i => allRadicands (at_ i)).dedup.filter fun u => u.hasVar && (allRadicands u) = []
    let rs := ((rs.map fun u => (Order.key u, u)).mergeSort fun a b => Order.le a.1 b.1).map (·.2)
    match ← firstOf (rs.zipIdx.flatMap fun pk => (rs.drop (pk.2 + 1)).map (mergeTwo rs l pk.1)) with
    | some l => mergeRoots n l
    | none => pure l

def isLog (at_ : ℕ → Expr) (i : ℕ) : Bool := match at_ i with
  | log u => u.hasVar
  | _ => false

/-- `u₁ ^ |n₁| u₂ ^ |n₂| …` for `n₁ log u₁ + n₂ log u₂ + …`. -/
def logArg (at_ : ℕ → Expr) (p : Poly) : M Frac := p.foldlM (fun u t => do match at_ (t.2.length - 1) with
    | log a => if t.2 = Mono.single (t.2.length - 1) ∧ t.1.den = 1 then fmul u (← fpow (← read a) t.1.num.natAbs) else throw "power"
    | _ => throw "log") fone

/-- `log (Q / P)`, if `even` holds. -/
def flipped (even : Bool) (P Q : Frac) : M (List Sp) := if even then do pure [← logOf false [] (← fdiv Q P)] else pure []

def artanhIf (P Q : Frac) : M (List Sp) := if Q ≠ fone ∧ (P.rat?.isNone ∨ Q.rat?.isNone) then artanhOf false [] P Q else pure []

/-- `n₁ log u₁ + n₂ log u₂ + …` as one log or `artanh`: for even powers `log tan` rather than `log cot`, as the sign plays no part. -/
def oneLog (at_ : ℕ → Expr) (even : Bool) (p : Poly) : M Sp := do
  let P ← logArg at_ (p.filter fun t => 0 < t.1)
  let Q ← logArg at_ (p.filter fun t => !(0 < t.1))
  let a ← logOf false [] (← fdiv P Q)
  let b ← flipped even P Q
  let c ← artanhIf P Q
  pure ((b ++ c).foldl (fun a b => if b.1 < a.1 || b.1 = a.1 && str a < str b then b else a) a)

/-- The terms of degree `k` in logs: `c (n₁ log u₁ + n₂ log u₂ + …) ^ k` is a power of one log. -/
def mergePower (l : List (Frac × Mono)) (k : ℕ) : M (List (Frac × Mono)) := do
  let at_ ← look
  let (t, rest) := l.partition fun gh => gh.2.sum = k && gh.2.zipIdx.all fun ei => ei.1 = 0 || isLog at_ ei.2
  match t with
  | [] | [_] => pure l
  | (c, _) :: _ =>
    if c.1 = [] then return l
    let rs ← t.mapM fun gh => do pure ((← fdiv gh.1 c).rat?.map fun r => (r, gh.2))
    if !rs.all (·.isSome) then pure l else
      let q := PP.nz (rs.filterMap id)
      match factorsOf [] q with
      | [(p, _)] =>
        let p := PP.smul (1 / PP.content p) p
        let r := count p k q
        match PP.rat? r.2 with
        | some d =>
          if r.1 ≠ k then pure l else
            match ← try_ (oneLog at_ (k % 2 = 0) p) with
            | none => pure l
            | some (b, s) => do
              set s
              let t := Order.single b.2
              let j ← push (Order.sumE [{ t with c := 1 }])
              pure ((Frac.smul (d * t.c ^ k) c, List.replicate j 0 ++ [k]) :: rest)
        | none => pure l
      | _ => pure l

def mergeLogs (l : List (Frac × Mono)) : M (List (Frac × Mono)) := [2, 3, 4].foldlM mergePower l

/-- The one atom of a power. -/
def powerOf (h : Mono) : Option ℕ := if h ≠ [] ∧ h.sum = h.getLastD 0 then some (h.length - 1) else none

/-- The sum of `ts` as one polynomial, with `a` for `b`. -/
def writeSum (b a : Expr) (ts : List (Frac × Mono)) : M Sp := do
  let g ← ts.foldlM (fun g t => do fadd g (← fmul t.1 (Frac.ofPoly [(1, t.2)]))) fzero
  pure (sp (replace [(b, a)] (Order.sumE (← shortest .summand [] g).2)))

/-- The terms with `keep` as one polynomial, if that is shorter; the other terms, and the new ones. -/
def joinSome (b a : Expr) (keep : Frac × Mono → Bool) (l : List (Frac × Mono)) : M (Option (List (Frac × Mono) × Expr)) := do
  let ts := l.filter keep
  if ts.length < 2 then return none
  let alone ← peek (ts.foldlM (fun n t => do pure (n + (← writeSum b a [t]).1)) 0)
  let s ← writeSum b a ts
  pure (if s.1 < alone.getD 0 then some (l.filter (!keep ·), Order.sumE s.2) else none)

/-- The powers of one log or arctangent `a`, with or without the part that has no function, as one polynomial in `a`, where that is
shorter: `(log x + 1) ^ 6 / 6`. The other terms, and the new ones. -/
def together (l : List (Frac × Mono)) : M (List (Frac × Mono) × List Expr) := do
  let at_ ← look
  (l.filterMap fun t => powerOf t.2).dedup.foldlM (fun (lo : List (Frac × Mono) × List Expr) i => do
    let l := lo.1
    let mine (t : Frac × Mono) : Bool := powerOf t.2 = some i
    -- one term alone stays for the pairs of logs and arctangents
    let pair : Bool := match l.filter mine with
      | [t] => isConst at_ t.1 || (l.filter fun u => u.2 ≠ [] && (u.1 = t.1 || u.1 = Frac.neg t.1)).length ≠ 1
      | _ => false
    if pair then pure lo else
      let a ← respell 3 (at_ i)
      match ← joinSome (at_ i) a (fun t => mine t || t.2 = []) l with
      | some (l, e) => pure (l, e :: lo.2)
      | none => match ← joinSome (at_ i) a mine l with
        | some (l, e) => pure (l, e :: lo.2)
        | none => pure lo) (l, [])

/-! ### All terms -/

inductive Kind
  | log (u : Expr) | tan (u : Expr) | free | other

/-- A log; an arctangent with a constant coefficient; no function; anything else. -/
def kind (at_ : ℕ → Expr) (t : Frac × Mono) : Kind :=
  if t.2 = [] then .free else if t.2 ≠ Mono.single (t.2.length - 1) then .other else match at_ (t.2.length - 1) with
    | log u => .log u
    | fn .arctan u => if isConst at_ t.1 then .tan u else .other
    | _ => .other

/-- Coefficients up to sign, with the arguments, `true` for those with the same sign. -/
abbrev Groups := List (Frac × List (Bool × Expr))

def Groups.put? (t : Frac × Expr) : Groups → Option Groups
  | [] => none
  | s :: l => if s.1 = t.1 then some ((s.1, (true, t.2) :: s.2) :: l) else if s.1 = Frac.neg t.1 then some ((s.1, (false, t.2) :: s.2) :: l) else
    (put? t l).map (s :: ·)

def Groups.of (l : List (Frac × Expr)) : Groups := l.foldl (fun a t => (a.put? t).getD ((t.1, [(true, t.2)]) :: a)) []

/-- The product of the arguments with sign `s`. -/
def prodOf (s : Bool) (us : List (Bool × Expr)) : M Frac := (us.filter (·.1 = s)).foldlM (fun p u => do fmul p (← read u.2)) fone

/-- A log that waits for the part without a function. -/
abbrev Rest := Frac × List Poly × Frac

def arsinhIf (up : Bool) (hints : List Poly) (P Q : Frac) : M (List Sp) := if up then arsinhOf hints P Q else pure []

/-- `g ∑ ± log u`: a term, or `g log P`. -/
def logGroup (t : Frac × List (Bool × Expr)) : M (Expr ⊕ Rest) := do
  let (g, us) := t
  let hints ← us.foldlM (fun h u => do let u ← read u.2; pure (h ++ [u.1, u.2])) []
  let P ← prodOf true us
  let Q ← prodOf false us
  let up := isConst (← look) g
  let c ← shortest .coef [] g
  let sinh := (← arsinhIf up hints P Q).map fun a => sp (times c (Order.sumE a.2))
  if us.all (·.1) then
    let one := sp (times c (Order.sumE (← logOf up hints P).2))
    match best sinh with
    | some a => pure (if a.1 < one.1 then .inl (Order.sumE a.2) else .inr (g, hints, P))
    | none => pure (.inr (g, hints, P))
  else
    let two := sp (sadd (times c (Order.sumE (← logOf up hints P).2)) (neg (times c (Order.sumE (← logOf up hints Q).2))))
    let tanh := (← artanhOf up hints P Q).map fun a => sp (times c (Order.sumE a.2))
    pure (.inl (Order.sumE ((best (tanh ++ sinh ++ [two])).getD two).2))

/-- `∑ ± arctan u`. -/
def arctans (us : List (Bool × Expr)) : M (List Sp) := do
  arctanOf (← us.mapM fun u => do let v ← read u.2; pure (if u.1 then v else Frac.neg v))

/-- `arctan (1 / u)` is `- arctan u`, up to a constant around every point: one of them for both, so that equal terms meet. -/
def sameTan (us : List (Bool × Expr)) : M (List (Bool × Expr)) := us.foldlM (fun (out : List (Bool × Expr)) v => do
  let w ← firstOf (out.map fun u => do
    match (← fmul (← read u.2) (← read v.2)).rat? with
    | some c => if c = 1 then pure (!v.1, u.2) else if c = -1 then pure (v.1, u.2) else throw "other arguments"
    | none => throw "other arguments")
  pure (w.getD v :: out)) []

/-- `g ∑ ± arctan u`; also as twice as many arctangents with half the coefficient. -/
def tanSum (t : Frac × List (Bool × Expr)) : M Expr := do
  let (g, us) := t
  let c ← shortest .coef [] g
  let each ← us.mapM fun u => do
    let a ← respell 3 (fn .arctan u.2)
    pure (if u.1 then untan a else neg (untan a))
  let all := if us.length = 1 then sp (times c (Order.sumE (sp (each.foldl sadd (const 0))).2)) else
    sp (each.foldl (fun e a => sadd e (times c a)) (const 0))
  let half ← shortest .coef [] (Frac.smul (1 / 2) g)
  let l ← [(c, us), (half, us ++ us)].foldlM (fun (l : List Sp) cu => do
    match ← try_ (arctans cu.2) with
    | some (m, s) => do set s; pure (l ++ m.map fun a => sp (times cu.1 (Order.sumE a.2)))
    | none => pure l) []
  pure (Order.sumE ((best (l ++ [all])).getD all).2)

def tanGroup (t : Frac × List (Bool × Expr)) : M Expr := do tanSum (t.1, ← sameTan t.2)

/-- `P` in `exp a` (atom `i`) as `exp (m a / 2)` times a polynomial in `exp (a / 2)` and its inverse, which is returned. -/
def balance (i : ℕ) (a : Expr) (m : ℤ) (P : Frac) : M Frac := do
  let j ← atomIdx (exp (scaled (1 / 2) a))
  let dbl (p : Poly) : Poly := PP.nz (p.map fun t => (t.1, Mono.mul (t.2.set i 0) (List.replicate j 0 ++ [2 * t.2.getD i 0])))
  fmul (dbl P.1, dbl P.2) (← fzpow (Frac.ofPoly (Poly.atom j)) (-m))

/-- `log P (exp a) = k a + log P' (sinh, cosh)`: `P'` and `g k a + g0`. -/
def balanced (g P g0 : Frac) : M (Frac × Frac) := do
  match ((gens (← look) P).find? (·.1)).map (·.2) with
  | none => pure (P, g0)
  | some a => match (← get).atoms.idxOf? (exp a) with
    | none => throw "atom"
    | some i => match symm i P with
      | none => pure (P, g0)
      | some m => if m = 0 then pure (P, g0) else do
        pure (← balance i a m P, ← fadd g0 (← fmul g (Frac.smul (m / 2) (← read a))))

def balancedIf (b : Bool) (g P g0 : Frac) : M (Frac × Frac) := if b then balanced g P g0 else pure (P, g0)

/-- The remaining logs with the part `g0` without a function, `balanced` if `sh` holds. -/
def sumRest (sh : Bool) (rest : List Rest) (g0 : Frac) : M (ℕ × Expr) := do
  let (es, g0) ← rest.foldlM (fun (acc : List Expr × Frac) (r : Rest) => do
    let up := isConst (← look) r.1
    let (P, g0) ← balancedIf (sh && up) r.1 r.2.2 acc.2
    pure (times (← shortest .coef [] r.1) (Order.sumE (← logOf up r.2.1 P).2) :: acc.1, g0)) ([], g0)
  let r0 ← shortest .summand [] g0
  let e := es.foldl sadd (Order.sumE r0.2)
  pure ((sp e).1, e)

/-- The shorter one of the two ways. -/
def restOf (rest : List Rest) (g0 : Frac) : M Expr := do
  let a ← sumRest false rest g0
  match ← try_ (sumRest true rest g0) with
  | some (b, s) => if b.1 < a.1 then do set s; pure b.2 else pure a.2
  | none => pure a.2

/-- A coefficient times a product of powers of functions. -/
def otherE (t : Frac × Mono) : M Expr := do
  if (← get).atoms.size < t.2.length then throw "atom"
  let c ← shortest .coef [] t.1
  let e ← t.2.zipIdx.foldlM (fun (e : Expr) (ni : ℕ × ℕ) => if ni.1 = 0 then pure e else do
    let a ← respell 3 ((← look) ni.2)
    pure (smulE e (if ni.1 = 1 then a else pow a ni.1))) (const 1)
  pure (times c e)

def shortRad (u : Expr) : M Sp := do
  let g ← read u
  if gens (← look) g = [] then throw "" else shortest .arg [] g

/-- The radicands in the shortest spelling. -/
def shortRoots (e : Expr) : M Expr := do
  let σ ← (roots e).dedup.foldlM (fun (σ : List (Expr × Expr)) r => match r with
    | root u q => do match ← try_ (shortRad u) with
      | some (l, s) => if l.1 < size u then do set s; pure ((r, root (Order.sumE l.2) q) :: σ) else pure σ
      | none => pure σ
    | _ => pure σ) []
  pure (replace σ e)

/-- `∑ g · h` in the shortest spelling, up to a constant: one log for each coefficient, `artanh` for two opposite coefficients, all other
coefficients and arguments one by one. -/
def assemble (l : List (Frac × Mono)) : M Expr := do
  let l ← mergeRoots 6 l
  let l ← mergeLogs l
  let (l, joint) ← together l
  let at_ ← look
  let logs ← (Groups.of (l.filterMap fun t => match kind at_ t with | .log u => some (t.1, u) | _ => none)).mapM logGroup
  let tans ← (Groups.of (l.filterMap fun t => match kind at_ t with | .tan u => some (t.1, u) | _ => none)).mapM tanGroup
  let rest := (logs.filterMap fun r => r.elim (fun _ => none) some).reverse
  let g0 ← (l.filter fun t => t.2 = []).foldlM (fun g t => fadd g t.1) fzero
  let b ← restOf rest g0
  let others ← (l.filter fun t => match kind at_ t with | .other => true | _ => false).mapM otherE
  let out := others.reverse ++ b :: (tans.reverse ++ (logs.filterMap fun r => r.elim some fun _ => none).reverse ++ joint)
  shortRoots (out.foldl sadd (const 0))

end AntiderivCheck.RealForm.Short
