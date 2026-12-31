import AntiderivCheck.RealForm.CExpr
import AntiderivCheck.Frac
import AntiderivCheck.RealForm.Rioboo
import AntiderivCheck.Reduce
import AntiderivCheck.Witness

/-!
# Real and imaginary parts

`ReIm.ev` computes a complex expression as `(P + iQ) / D`, with `P`, `Q`, `D` polynomials in a growing table of *real*
atoms: `x`, `π`, roots, real exponentials, `sin`, `cos`, logs and arctangents of real arguments. It
fails (with a reason) when a term has no such form, e.g. a cube root of a complex number.
Logs and arctangents are taken up to an additive constant.

Unverified: the result is accepted only through `checkWith`.
-/

namespace AntiderivCheck.RealForm

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

/-- Printing conventions. None affects what is accepted, only which of several equal forms is tried. -/
structure Conv where
  /-- Polynomial arctangents (Rioboo) first; `false`: always `arctan (Q / P)`. -/
  rioboo : Bool := true
  /-- `arsinh` for the log of a surd with positive constant norm; `false`: keep the log. -/
  arsinh : Bool := true
  /-- `arcsin` for the argument of a point on a circle of constant radius; `false`: `arctan`. -/
  arcsin : Bool := true
  /-- The shortest spelling; `false`: fractions multiplied out, logs one by one. -/
  short : Bool := true
  /-- Real reading: print `log |u|` with bars, and the expressions that have to be positive. By default an answer is an
  element of a differential field, and these expressions are listed as choices of root branches. -/
  real : Bool := false
  /-- Allow a sample point where some radicands are negative, with `√u = i √(-u)`. -/
  signs : Bool := false
  /-- A form that holds on every interval of the integrand comes first, though it is longer. By default an element of the field with the chosen
  roots is enough, and the choices are printed. -/
  exact : Bool := false
  /-- No choice of root branches: `0` off; `1`, `2` every root as it is; `3` radicands split into factors. With `2` and `3` a product of
  roots becomes one root only if that is a root of the integrand. -/
  own : ℕ := 0
  /-- Rewrite arguments with a pole where the integrand has a value (`upright`). Real printing looks for such forms itself. -/
  upright : Bool := true
  /-- Sample points, in order of preference. -/
  pts : List ℚ := samplePts
  deriving DecidableEq, Repr

/-- What is assumed where a table is used: an atom is defined, a polynomial over the atoms is not zero, an expression is positive. The rewrites keep
the value wherever these hold (`Table.lean`); most hold at all but isolated points. -/
inductive Need
  | good (e : Expr)
  | ne (atoms : Array Expr) (p : Poly)
  | pos (e : Expr)

/-- The table of atoms. -/
structure St where
  conv : Conv := {}
  atoms : Array Expr := #[]
  /-- `(q, n, d)`: `atom ^ q = n / d`. -/
  rels : Array (Option (ℕ × Poly × Poly)) := #[]
  /-- Common arguments of `exp`, `sin` and `cos`. -/
  args : List Expr := []
  /-- Arguments that are no integer combinations of `args`. -/
  seen : List Expr := []
  /-- Keep `arctan (Q / P)` instead of Rioboo's polynomials, whose sum can differ by a constant on some intervals; needed when
  the log is multiplied by a function. -/
  exact_ : Bool := false
  /-- Expressions taken to be positive. -/
  pos : List Expr := []
  /-- Products of primes kept together under a root. -/
  base : List ℕ := []
  /-- The radicands of the integrand, with `conv.own`. -/
  own : List Expr := []
  /-- A point where `pos` are positive, to choose the sign of new ones. -/
  pt : Option Float := none
  need : List Need := []

abbrev M := StateT St (Except String)

/-! ## From polynomials to expressions -/

def sadd : Expr → Expr → Expr
  | const 0, b => b
  | a, const 0 => a
  | a, b => add a b

def smulE : Expr → Expr → Expr
  | const c, const d => const (c * d)
  | const 1, b => b
  | a, const 1 => a
  | a, b => mul a b

/-- The square roots of integers, collected. -/
def intStep (at_ : ℕ → Expr) (a : ℚ) (ei : ℕ × ℕ) : ℚ := match at_ ei.2 with
  | root (const p) 2 => if ei.1 = 1 ∧ p.den = 1 then a * p else a
  | _ => a

/-- The other factors. -/
def atomStep (at_ : ℕ → Expr) (e : Expr) (ei : ℕ × ℕ) : Expr :=
  if ei.1 = 0 then e else match at_ ei.2, ei.1 with
    | root (const p) 2, 1 => if p.den = 1 then e else smulE e (root (const p) 2)
    | a, 1 => smulE e a
    | a, n => smulE e (pow a n)

/-- A term `c * m`; square roots of integers are collected. -/
def termE (at_ : ℕ → Expr) (t : ℚ × Mono) : Expr :=
  let r := t.2.zipIdx.foldl (intStep at_) 1
  t.2.zipIdx.foldl (atomStep at_) (if r = 1 then const t.1 else smulE (const t.1) (root (const r) 2))

def polyE (at_ : ℕ → Expr) (p : Poly) : Expr := p.foldl (fun acc t => sadd acc (termE at_ t)) (const 0)

def fracE (at_ : ℕ → Expr) (f : Frac) : Expr :=
  if f.2 = PP.one then polyE at_ f.1 else div (polyE at_ f.1) (polyE at_ f.2)

/-- A fraction with the common factor of the numerator's terms in front. -/
def fracF (at_ : ℕ → Expr) (f : Frac) : Expr :=
  let c := PP.content f.1 * (if (f.1.head?.map (·.1)).getD 1 < 0 then -1 else 1)
  let m := PP.monoContent f.1
  let e := if c = 0 then polyE at_ f.1 else match PP.div? (PP.smul (1 / c) f.1) [(1, m)] with
    | some n => smulE (termE at_ (c, m)) (polyE at_ n)
    | none => polyE at_ f.1
  if f.2 = PP.one then e else div e (polyE at_ f.2)

/-- `log (-1)`. A log of a negative multiple of `p` is `log p + log (-1)`; this constant is kept as a formal one, so that `x log x` is not
taken for an antiderivative of `log (-x) + 1`. The check does not see it, as its logs are `log |·|`. -/
def logNeg : Expr := log (const (-1))

/-- Without `log (-1)`: for arguments, and where it only adds a constant. -/
def dropNeg (s : St) (f : Frac) : Frac := match s.atoms.idxOf? logNeg with
  | none => f
  | some w => let p (l : Poly) : Poly := if l.all fun t => t.2.getD w 0 = 0 then l else l.filter fun t => t.2.getD w 0 = 0
    (p f.1, p f.2)

def toE (f : Frac) : M Expr := do
  let s ← get
  pure (fracE (fun i => s.atoms.getD i var) (dropNeg s f))

/-! ## Atoms -/

/-- One more assumption. -/
def assume (n : Need) : M Unit := modify fun s => { s with need := n :: s.need }

/-- No atoms beyond the table. -/
def inTable (s : St) (p : Poly) : Bool := p.all (·.2.length ≤ s.atoms.size)

/-- `p` is assumed not to be zero. -/
def assumeNe (p : Poly) : M Unit := do
  let s ← get
  if inTable s p then assume (.ne s.atoms p) else throw "atom"

/-- The index of an atom, new if needed. -/
def atomIdx (e : Expr) (rel : Option (ℕ × Poly × Poly) := none) : M ℕ := do
  let s ← get
  match s.atoms.idxOf? e with
  | some i => pure i
  | none =>
    set { s with atoms := s.atoms.push e, rels := s.rels.push rel, need := .good e :: s.need }
    pure s.atoms.size

/-- Replace `atom ^ q` by `n / d` in `p`: the result is `(p', e)` with `p = p' / e`. -/
def redPoly (rels : Array (Option (ℕ × Poly × Poly))) (p : Poly) : Poly × Poly :=
  let rec go : ℕ → Poly → Poly → Poly × Poly
    | 0, p, e => (p, e)
    | n + 1, p, e =>
      match (List.range rels.size).find? (fun i => match rels.getD i none with
        | some (q, _, _) => p.any fun t => q ≤ t.2.getD i 0
        | none => false) with
      | none => (p, e)
      | some i => match rels.getD i none with
        | none => (p, e)
        | some (q, nu, du) => go n (rstep i q nu du p) (if du = PP.one then e else PP.mul e du)
  go 60 p PP.one

/-- `n / d` reduced with the relations and in lowest terms. -/
def mkF (n d : Poly) : M Frac := do
  let s ← get
  let (n', e) := redPoly s.rels n
  let (d', e') := redPoly s.rels d
  if d' = [] then throw "division by zero"
  let f := if e = PP.one ∧ e' = PP.one then Frac.mk n' d' else Frac.mk (PP.mul n' e') (PP.mul d' e)
  -- a square root of a constant that divides the denominator goes to the numerator
  let m := (PP.monoContent f.2).zipIdx.map fun ei =>
    if ei.1 = 1 then match s.atoms.getD ei.2 var with
      | root (const _) 2 => 1
      | _ => 0
    else 0
  if m.all (· = 0) then pure f else
    let r : Poly := [(1, Mono.trim m)]
    let (n1, e1) := redPoly s.rels (PP.mul f.1 r)
    let (d1, e2) := redPoly s.rels (PP.mul f.2 r)
    pure (Frac.mk (PP.mul n1 e2) (PP.mul d1 e1))

/-- `a / g` and `b / g` for `g = gcd a b`, and `g`. -/
def split2 (a b : Poly) : Poly × Poly × Poly :=
  let g := PP.gcd 30 a b
  if (PP.rat? g).isSome then (a, b, PP.one) else match PP.div? a g, PP.div? b g with
    | some a', some b' => (a', b', g)
    | _, _ => (a, b, PP.one)

/-- `n / d`, only the relations used: for coprime `n` and `d`. -/
def relF (n d : Poly) : M Frac := do
  let s ← get
  let (n', e) := redPoly s.rels n
  let (d', e') := redPoly s.rels d
  if n' = n ∧ d' = d ∧ (PP.monoContent d).zipIdx.all (fun ei => ei.1 = 0 || match s.atoms.getD ei.2 var with
      | root (const _) 2 => false
      | _ => true) then
    let c := PP.content d * (if (d.head?.map (·.1)).getD 1 < 0 then -1 else 1)
    if n = [] then pure ([], PP.one) else if d = [] then throw "division by zero" else
      pure (PP.smul (1 / c) n, PP.smul (1 / c) d)
  else if d' = [] then throw "division by zero" else mkF (PP.mul n' e') (PP.mul d' e)

/-- `v` out of the denominator. -/
def rational (v : ℕ) (g : Frac) : M Frac := do
  match PP.coeffs v g.2 with
  | [a, b] =>
    let c := PP.sub a (PP.mul b (Poly.atom v))
    assumeNe c
    mkF (PP.mul g.1 c) (PP.mul g.2 c)
  | _ => pure g

/-- A long fraction without square roots and cosines in the denominator, if that makes it much shorter. So common factors show: the polynomials in a
sine and a cosine have no unique factorisation. -/
def slim (f : Frac) : M Frac := do
  if f.1.length + f.2.length ≤ 40 ∨ f.2.length ≤ 2 then return f
  let s ← get
  let is := (PP.vars f.2).filter fun i => match s.rels.getD i none with
    | some (2, _, _) => true
    | _ => false
  let g ← is.foldlM (fun g i => rational i g) f
  pure (if 2 * (g.1.length + g.2.length) < f.1.length + f.2.length then g else f)

def fadd (a b : Frac) : M Frac :=
  if a.1 = [] then pure b else if b.1 = [] then pure a else
  if a.2 = b.2 then (if a.2 = PP.one then pure (PP.add a.1 b.1, PP.one) else mkF (PP.add a.1 b.1) a.2)
  else
    -- only the common part of the denominators can cancel
    let (da, db, g) := split2 a.2 b.2
    let n := PP.add (PP.mul a.1 db) (PP.mul b.1 da)
    let (n, g, _) := split2 n g
    relF n (PP.mul (PP.mul da db) g) >>= slim
def fsub (a b : Frac) : M Frac := fadd a (Frac.neg b)
def fmul (a b : Frac) : M Frac :=
  if a.1 = [] ∨ b.1 = [] then pure ([], PP.one) else
  if a.1 = PP.one ∧ a.2 = PP.one then pure b else if b.1 = PP.one ∧ b.2 = PP.one then pure a else
  let (n1, d2, _) := split2 a.1 b.2
  let (n2, d1, _) := split2 b.1 a.2
  relF (PP.mul n1 n2) (PP.mul d1 d2) >>= slim
def finv (a : Frac) : M Frac := do
  if a.1 = [] then throw "division by zero"
  assume (.ne (← get).atoms a.1)
  relF a.2 a.1
def fdiv (a b : Frac) : M Frac := do fmul a (← finv b)
def fpow (a : Frac) : ℕ → M Frac
  | 0 => pure (Frac.ofRat 1)
  | 1 => pure a
  | n + 1 => do fmul (← fpow a n) a

def fzero : Frac := Frac.ofRat 0
def fone : Frac := Frac.ofRat 1
def fatom (e : Expr) (rel : Option (ℕ × Poly × Poly) := none) : M Frac := do
  pure (Frac.ofPoly (Poly.atom (← atomIdx e rel)))

/-- Integer power. -/
def fzpow (a : Frac) (n : ℤ) : M Frac := do
  let p ← fpow a n.natAbs
  if 0 ≤ n then pure p else finv p

/-! ## Roots -/

/-- The square root of a positive rational, over the atoms `√p`, `p` a prime or a product in `St.base`. -/
def sqrtRat (c : ℚ) : M Frac := do
  let (s, r) := MQ.powFree 2 (c.num.natAbs * c.den)
  (MQ.factorOver (← get).base r).foldlM (fun out (p : ℕ) => do fmul out (← fatom (root (const p) 2) (some (2, PP.ofRat p, PP.one))))
    (Frac.ofRat ((s : ℚ) / c.den))

/-- The `q`-th root of a positive rational. -/
def rootRat (c : ℚ) (q : ℕ) : M Frac :=
  if c = 1 then pure fone else if q = 2 then sqrtRat c else
    let r := MQ.powFree q (c.num.natAbs * c.den ^ (q - 1))
    let out := Frac.ofRat ((r.1 : ℚ) / c.den)
    if r.2 = 1 then pure out else do fmul out (← fatom (root (const r.2) q) (some (q, PP.ofRat r.2, PP.one)))

/-- `f`, with entries of the table only and a denominator that is assumed not to be zero. -/
def settle (f : Frac) : M Frac := do
  if !inTable (← get) f.1 then throw "atom"
  if f.2 ≠ PP.one then assumeNe f.2
  pure f

/-- The `q`-th root of `f` as an entry of its own. -/
def rootAtom (f : Frac) (q : ℕ) : M Frac := do
  let f ← settle f
  fatom (root (← toE f) q) (some (q, f.1, f.2))

/-- Is the atom positive everywhere? -/
def posAtom : Expr → Bool
  | exp _ | pi | root _ _ => true
  | _ => false

/-- The positive `q`-th root of a real fraction. -/
def fracRootAux : ℕ → Frac → ℕ → M Frac
  | 0, f, q => rootAtom f q
  | fuel + 1, f, q => do
    if q = 1 then return f
    if q = 0 then throw "root of index 0"
    if f.1 = [] then return fzero
    match Frac.rat? f with
    | some c =>
      if 0 < c then return ← rootRat c q
      else throw "root of a negative constant"
    | none =>
    let s ← get
    let c := PP.content f.1 / PP.content f.2
    -- positive atoms (exponentials, roots, declared positive) come out in `q`-th powers
    let split (p : Poly) : Mono × Mono :=
      let m := PP.monoContent p
      let l := m.zipIdx.map fun ei =>
        let a := s.atoms.getD ei.2 var
        if posAtom a || s.pos.contains a then (ei.1 / q, ei.1 / q * q) else (0, 0)
      (Mono.trim (l.map (·.1)), Mono.trim (l.map (·.2)))
    let (on, inn) := split f.1
    let (od, ind) := split f.2
    let n := (PP.div? (PP.smul (1 / PP.content f.1) f.1) [(1, inn)]).getD f.1
    let d := (PP.div? (PP.smul (1 / PP.content f.2) f.2) [(1, ind)]).getD f.2
    let r ← rootRat c q
    let out ← fmul r (← mkF [(1, on)] [(1, od)])
    if n = PP.one ∧ d = PP.one then return out
    -- factors declared positive, and `π`
    for p in (if s.atoms.contains pi then [pi] else []) ++ s.pos do
      if let some rp := toRF s.atoms.toList p then
        let rp ← mkF rp.1 rp.2
        if rp.2 = PP.one ∧ (PP.rat? rp.1).isNone then
          let count (rp u : Poly) : ℕ × Poly := ((List.range 40).foldl (fun (a : ℕ × Poly × Bool) _ =>
            if a.2.2 then match PP.div? a.2.1 rp with
              | some r => (a.1 + 1, r, true)
              | none => (a.1, a.2.1, false)
            else a) (0, u, true)) |> fun a => (a.1, a.2.1)
          -- `1 - sin²` is the square of a cosine declared positive
          let sq : Option Poly := match p, rp.1 with
            | fn .cos _, [(1, m)] => match s.rels.getD (m.length - 1) none with
              | some (2, nu, _) => some nu
              | _ => none
            | _, _ => none
          let count (u : Poly) : ℕ × Poly := match sq with
            | none => count rp.1 u
            | some nu => let a := count nu u; let b := count rp.1 a.2; (2 * a.1 + b.1, b.2)
          let (a, n') := count n
          let (b, d') := count d
          if 0 < a + b ∧ (n, d) ≠ rp then
            let r ← fatom (root p q) (some (q, rp.1, PP.one))
            let rest ← mkF n' d'
            return ← fmul (← fmul out (← fzpow r ((a : ℤ) - b))) (← fracRootAux fuel rest q)
    -- a single atom that is itself a root: combine the indices
    let e ← toE (n, d)
    match e with
    | root b p => fmul out (← fatom (root b (p * q)) none)
    | _ => fmul out (← rootAtom (n, d) q)

def fracRoot (f : Frac) (q : ℕ) : M Frac := fracRootAux 12 f q

/-! ## Logs and arguments -/

def isPiConst (e : Expr) : Bool := !e.hasVar

/-- `log p` for a polynomial: sign, content, monomial factors, remaining factor. -/
def logPoly (p : Poly) : M Frac := do
  let s ← get
  let p' := PP.smul ((if (p.head?.map (·.1)).getD 1 < 0 then -1 else 1) / PP.content p) p
  let m := PP.monoContent p'
  let mut out ← if PP.content p = 1 then pure fzero else fatom (log (const (PP.content p)))
  if (p.head?.map (·.1)).getD 1 < 0 then out ← fadd out (← fatom logNeg)
  for ei in m.zipIdx do
    if ei.1 ≠ 0 then
      let t : Frac ← match s.atoms.getD ei.2 var with
        | exp a => do
          -- the argument was built from atoms, so it can be read back
          match toRF s.atoms.toList a with
          | some r => mkF r.1 r.2
          | none => throw "log of an exponential"
        | root a q => do
          match toRF s.atoms.toList a with
          | some r => do
            let f ← mkF r.1 r.2
            let e ← toE f
            pure (Frac.smul (1 / q) (← fatom (log e)))
          | none => throw "log of a root"
        | a => fatom (log a)
      out ← fadd out (Frac.smul ei.1 t)
  let r := (PP.div? p' [(1, m)]).getD p'
  if r = PP.one then pure out
  else fadd out (← fatom (log (← toE (r, PP.one))))

def logFrac (f : Frac) : M Frac := do fsub (← logPoly f.1) (← logPoly f.2)

def mqF (a : MQ) : M Frac := a.foldlM (init := fzero) fun acc t => if t.2 = 0 then throw "a zero radicand" else do
  fadd acc (Frac.smul t.1 (← sqrtRat t.2))

def upF (i : ℕ) (p : UP) : M Frac := do
  let x := Frac.ofPoly (Poly.atom i)
  p.reverse.foldlM (init := fzero) fun acc c => do fadd (← fmul acc x) (← mqF c)

/-- Lowest terms over the multi-quadratic numbers. -/
def lowF (f : Frac) : M Frac := do
  let A := (← get).atoms.toList
  let at_ (i : ℕ) : Expr := A.getD i var
  -- a common factor, such as a nested root, is set aside
  let m := PP.monoContent f.1
  let r := (PP.div? f.1 [(1, m)]).getD f.1
  match soleVar A [r, f.2] with
  | none => pure f
  | some i => if A.length ≤ i ∨ A.length < m.length then throw "atom" else match UP.ofPoly at_ i r, UP.ofPoly at_ i f.2 with
    | some p, some q =>
      let g := UP.gcd p q
      let c := UP.lead (UP.divMod q g).1
      -- also when the denominator has an irrational leading coefficient
      if g.length < 2 ∧ (c.all (·.2 = 1) ∨ q.length < 2) then pure f else
        fmul (← mkF [(1, m)] PP.one)
          (← fdiv (← upF i (UP.smul (MQ.inv c) (UP.divMod p g).1)) (← upF i (UP.smul (MQ.inv c) (UP.divMod q g).1)))
    | _, _ => pure f

/-- Leading coefficient negative? -/
def negLead (f : Frac) : Bool := (f.1.head?.map (·.1)).getD 1 < 0

/-- An odd function of `f`, with the sign normalised. -/
def oddFn (g : Fn) (f : Frac) : M Frac := do
  let f := dropNeg (← get) f
  if f.1 = [] then return fzero
  if negLead f then pure (Frac.neg (← fatom (fn g (← toE (Frac.neg f))))) else fatom (fn g (← toE f))

/-- Atoms that are not constants. -/
def varAtoms (s : St) (p : Poly) : List ℕ := (PP.vars p).filter fun i => !isPiConst (s.atoms.getD i var)

/-- Is `p` a positive multiple of a product of positive atoms? -/
def posPoly (s : St) (p : Poly) : Bool :=
  p ≠ [] && p.all fun t => 0 < t.1 && t.2.zipIdx.all fun ei => ei.1 % 2 = 0 || posAtom (s.atoms.getD ei.2 var)
    || s.pos.contains (s.atoms.getD ei.2 var)

/-- An argument of `(P + iQ) / D`, up to a constant multiple of `π`. -/
def argF (P Q : Poly) (D : Poly) : M Frac := do
  if Q = [] then return fzero
  if P = [] then return ← fmul (Frac.ofRat (1 / 2)) (← fatom pi)
  let s ← get
  -- a point of a circle of constant radius: arcsin
  let n2 ← mkF (PP.add (PP.mul P P) (PP.mul Q Q)) (PP.mul D D)
  let circle := (varAtoms (← get) n2.1).isEmpty && (varAtoms (← get) n2.2).isEmpty && posPoly s D
  if s.conv.arcsin && circle && posPoly s P && !(varAtoms s P).isEmpty then
    return ← oddFn .arcsin (← fdiv (← mkF Q D) (← fracRoot n2 2))
  let g := PP.gcd 30 P Q
  let P := (PP.div? P g).getD P
  let Q := (PP.div? Q g).getD Q
  let vs := (varAtoms s (PP.add (PP.mul P P) (Q.map fun t => (1, t.2)))
    ++ varAtoms s P ++ varAtoms s Q).dedup
  -- one free atom, multi-quadratic coefficients: Rioboo
  match vs with
  | [i] =>
    if !s.exact_ && (s.rels.getD i none).isNone then
      match UP.ofPoly (s.atoms.getD · var) i P, UP.ofPoly (s.atoms.getD · var) i Q with
      | some p, some q =>
        let l ← (logToAtan p q).foldlM (init := fzero) fun acc a => do
          fsub acc (← oddFn .arctan (← upF i a))
        return l
      | _, _ => pure ()
  | _ => pure ()
  if s.conv.arcsin && circle && posPoly (← get) Q then
    return ← fsub (← fmul (Frac.ofRat (1 / 2)) (← fatom pi)) (← oddFn .arcsin (← fdiv (← mkF (PP.mul P g) D) (← fracRoot n2 2)))
  if !posPoly (← get) P && (posPoly (← get) Q || posPoly (← get) (PP.neg Q)) then
    fsub (← fmul (Frac.ofRat (if posPoly (← get) Q then 1 / 2 else -1 / 2)) (← fatom pi)) (← oddFn .arctan (← mkF P Q))
  else oddFn .arctan (← mkF Q P)

/-- `log` of a real fraction; `a + b √u` with constant norm `a² - b² u < 0` gives `arsinh`. -/
def logReal (f : Frac) : M Frac := do
  let s ← get
  let rootAtoms := (PP.vars f.1).filter fun i => match s.atoms.getD i var with
    | root (const _) _ => false
    | root _ 2 => true
    | _ => false
  match rootAtoms with
  | [i] =>
    if s.conv.arsinh && (varAtoms s f.2).isEmpty then
      match PP.coeffs i f.1 with
      | [a, b] =>
        let y : Frac := Frac.ofPoly (Poly.atom i)
        let b2 ← fmul (← fmul (Frac.ofPoly b) y) (← fmul (Frac.ofPoly b) y)
        let nrm ← fsub b2 (← fmul (Frac.ofPoly a) (Frac.ofPoly a))
        if a ≠ [] && (varAtoms (← get) nrm.1).isEmpty && (varAtoms (← get) nrm.2).isEmpty then
          match Frac.rat? nrm with
          | some c =>
            if 0 < c then
              let r ← rootRat c 2
              let sg : ℚ := if posPoly (← get) b then 1 else -1
              let l ← fsub (Frac.smul sg (← oddFn .arsinh (← fdiv (Frac.ofPoly a) r))) (← logFrac (← fdiv (Frac.ofPoly f.2) r))
              return ← if sg < 0 then fadd l (← fatom logNeg) else pure l
          | none => pure ()
      | _ => pure ()
  | _ => pure ()
  logFrac f

/-! ## Exponentials -/

/-- `f = ∑ c · g` with `g` a fraction of content 1 and positive leading coefficient; one summand per term when the
denominator is constant or a monomial. -/
def splitArg (f : Frac) : List (ℚ × Frac) :=
  if f.2.length = 1 then
    f.1.map fun t =>
      let m := Frac.mk [(1, t.2)] f.2
      let c := PP.content m.1 / PP.content m.2
      (t.1 * c, (PP.smul (1 / PP.content m.1) m.1, PP.smul (1 / PP.content m.2) m.2))
  else
    let c := PP.content f.1 / PP.content f.2 * (if negLead f then -1 else 1)
    [(c, Frac.smul (1 / c) f)]

/-- The integers `nᵢ` with `f = ∑ nᵢ aᵢ` for the common arguments `aᵢ`, zeros left out; `f` itself if there are none. -/
def argOf (f : Frac) : M (List (Expr × ℤ)) := do
  let e := canon (← toE f)
  let s ← get
  match combo s.args e with
  | some ns => pure ((s.args.zip ns).filter fun t => t.2 ≠ 0)
  | none => do
    let e' := canon (neg e)
    if s.seen.contains e' then pure [(e', -1)] else
      set { s with seen := if s.seen.contains e then s.seen else e :: s.seen }
      pure [(e, 1)]

def ratF (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- A floating-point value, used only to choose signs. -/
def evalF (x : Float) : Expr → Float
  | const c => ratF c
  | var => x
  | pi => 3.141592653589793
  | add a b => evalF x a + evalF x b
  | mul a b => evalF x a * evalF x b
  | neg a => -evalF x a
  | div a b => evalF x a / evalF x b
  | pow a n => (List.range n).foldl (fun acc _ => acc * evalF x a) 1
  | exp a => Float.exp (evalF x a)
  | log a => Float.log (Float.abs (evalF x a))
  | root a q => Float.pow (evalF x a) (1 / Float.ofNat q)
  | fn .sin a => Float.sin (evalF x a)
  | fn .cos a => Float.cos (evalF x a)
  | fn .sinh a => Float.sinh (evalF x a)
  | fn .cosh a => Float.cosh (evalF x a)
  | fn .arctan a => Float.atan (evalF x a)
  | fn .arcsin a => Float.asin (evalF x a)
  | fn .arsinh a => Float.asinh (evalF x a)
  | fn .artanh a => Float.atanh (evalF x a)
  | fn (.par i) _ => parFloat i

/-- `b = |a|` for the argument `a` of a log, with `a` or `-a` among the positive expressions; the sign is the one at the sample
point. -/
def absBase (a : Expr) : M Frac := do
  let s ← get
  match toRF s.atoms.toList a with
  | none => throw "power of a log's argument"
  | some r =>
    let b ← mkF r.1 r.2
    let p := canon a
    let n := canon (neg a)
    if s.pos.any (canon · = p) then return b
    if s.pos.any (canon · = n) then return Frac.neg b
    if s.pt.any fun x => evalF x a < 0 then
      set { s with pos := n :: s.pos }
      return Frac.neg b
    set { s with pos := p :: s.pos }
    return b

/-- `exp f` for a real `f`. -/
def expReal (f : Frac) : M Frac := do
  let f := dropNeg (← get) f
  let mut out := fone
  let mut rest := fzero
  for cg in splitArg f do
    let g ← toE cg.2
    match g with
    | log a =>
      let b' ← fracRoot (← absBase a) cg.1.den
      out ← fmul out (← fzpow b' cg.1.num)
    | _ => rest ← fadd rest (Frac.smul cg.1 cg.2)
  if rest.1 ≠ [] then
    for t in ← argOf rest do
      out ← fmul out (← fzpow (← fatom (exp t.1)) t.2)
  pure out

/-- `(sin b, cos b)` for a common argument. -/
def scOf (b : Expr) : M (Frac × Frac) := do
  let h := Frac.ofRat (1 / 2)
  match b with
  | .pi => pure (fzero, Frac.ofRat (-1))
  | mul (const r) .pi =>
    if r = 1 / 2 then return (fone, fzero)
    if r = 1 / 3 then return (← fmul h (← sqrtRat 3), h)
    if r = 1 / 4 then return (← fmul h (← sqrtRat 2), ← fmul h (← sqrtRat 2))
    if r = 1 / 6 then return (h, ← fmul h (← sqrtRat 3))
    atom b
  | _ => atom b
where
  atom (b : Expr) : M (Frac × Frac) := do
    let si ← atomIdx (fn .sin b)
    let s := Poly.atom si
    pure (Frac.ofPoly s, ← fatom (fn .cos b) (some (2, PP.sub PP.one (PP.mul s s), PP.one)))

/-- `(sin f, cos f)` for a real `f`. -/
def sinCos (f : Frac) : M (Frac × Frac) := do
  let f := dropNeg (← get) f
  let mut out : Frac × Frac := (fzero, fone)
  if f.1 = [] then return out
  for t in ← argOf f do
    let (sn, cs) ← scOf t.1
    let sg : ℚ := if t.2 < 0 then -1 else 1
    for _ in [0:t.2.natAbs] do
      let a ← fadd (← fmul out.1 cs) (Frac.smul sg (← fmul out.2 sn))
      let b ← fsub (← fmul out.2 cs) (Frac.smul sg (← fmul out.1 sn))
      out := (a, b)
  pure out

/-! ## Complex values -/

/-- A complex value, real and imaginary part. -/
abbrev C := Frac × Frac

def cadd (a b : C) : M C := do pure (← fadd a.1 b.1, ← fadd a.2 b.2)
def cneg (a : C) : C := (Frac.neg a.1, Frac.neg a.2)
def cmul (a b : C) : M C := do
  if a.2.1 = [] ∧ b.2.1 = [] then return (← fmul a.1 b.1, fzero)
  pure (← fsub (← fmul a.1 b.1) (← fmul a.2 b.2), ← fadd (← fmul a.1 b.2) (← fmul a.2 b.1))
def cinv (a : C) : M C := do
  if a.2.1 = [] then return (← finv a.1, fzero)
  let n ← fadd (← fmul a.1 a.1) (← fmul a.2 a.2)
  pure (← fdiv a.1 n, ← fdiv (Frac.neg a.2) n)
def cpow (a : C) : ℕ → M C
  | 0 => pure (fone, fzero)
  | 1 => pure a
  | n + 1 => do cmul (← cpow a n) a

/-- `log` of a complex value. -/
def clog (a : C) : M C := do
  let a := (dropNeg (← get) a.1, dropNeg (← get) a.2)
  if a.2.1 = [] then
    if a.1.1 = [] then throw "log 0"
    return (← logReal a.1, fzero)
  -- common denominator
  let P := PP.mul a.1.1 a.2.2
  let Q := PP.mul a.2.1 a.1.2
  let D := PP.mul a.1.2 a.2.2
  let n2 ← mkF (PP.add (PP.mul P P) (PP.mul Q Q)) (PP.mul D D)
  -- `n2` is positive, whatever its spelling
  let l ← logFrac n2
  pure (Frac.smul (1 / 2) (dropNeg (← get) l), ← argF P Q D)

/-- Evaluation. -/
def ev : CExpr → M C
  | .const c => pure (Frac.ofRat c, fzero)
  | .I => pure (fzero, fone)
  | .pi => do pure (← fatom pi, fzero)
  | .var => do pure (← fatom var, fzero)
  | .add a b => do cadd (← ev a) (← ev b)
  | .mul a b => do cmul (← ev a) (← ev b)
  | .neg a => do pure (cneg (← ev a))
  | .div a b => do cmul (← ev a) (← cinv (← ev b))
  | .pow a n => do cpow (← ev a) n
  | .root a q => do
    let v ← ev a
    if v.2.1 ≠ [] then throw "root of a complex value"
    let v := (dropNeg (← get) v.1, v.2)
    match Frac.rat? v.1 with
    | some c =>
      if c < 0 ∧ q = 2 then return (fzero, ← rootRat (-c) 2)
      pure (← fracRoot v.1 q, fzero)
    | none => do
      -- negative at the sample point: `√u = i √(-u)`
      if q = 2 && !(← get).pt.isNone && (← get).conv.own = 0 then
        let e ← toE v.1
        if (← get).pt.any fun x => evalF x e < 0 then return (fzero, ← fracRoot (Frac.neg v.1) 2)
      pure (← fracRoot v.1 q, fzero)
  | .exp (.log a) => ev a
  | .exp a => do
    let v ← ev a
    let e ← expReal v.1
    if v.2.1 = [] then return (e, fzero)
    let sc ← sinCos v.2
    pure (← fmul e sc.2, ← fmul e sc.1)
  | .log (.exp a) => ev a
  | .log a => do clog (← ev a)
  | .fn f a => do
    let v ← ev a
    if v.2.1 ≠ [] then throw "table function of a complex value"
    pure (← fatom (fn f (← toE v.1)), fzero)

end AntiderivCheck.RealForm
