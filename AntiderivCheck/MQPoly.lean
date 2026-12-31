import Mathlib.Data.List.DropRight
import AntiderivCheck.MultiQuad
import AntiderivCheck.Canon
import AntiderivCheck.Lattice

/-!
# Polynomials in one variable over real multi-quadratic numbers

Unverified helper: factors and quotients found with it are only suggestions, which the callers check with `eqv`.
-/

namespace AntiderivCheck

/-- Polynomials over `MQ`, lowest coefficient first, last coefficient non-zero. -/
abbrev UP := List MQ

namespace UP

def trim (p : UP) : UP := List.rdropWhile (· = []) p
def lead (p : UP) : MQ := p.getLast?.getD []
def smul (c : MQ) (p : UP) : UP := trim (p.map (MQ.mul c))
def neg (p : UP) : UP := p.map MQ.neg

def add : UP → UP → UP
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => MQ.add a b :: add p q

def sub (p q : UP) : UP := trim (add p (neg q))

def mul (p q : UP) : UP :=
  trim (p.foldr (fun c acc => add (q.map (MQ.mul c)) ([] :: acc)) [])

/-- Division with remainder; `fuel` at least `p.length`. -/
def divModAux (q : UP) (li : MQ) : ℕ → UP → UP → UP × UP
  | 0, quo, r => (quo, r)
  | n + 1, quo, r =>
    if r.length < q.length ∨ r = [] then (quo, r) else
      let c := MQ.mul (lead r) li
      let m : UP := List.replicate (r.length - q.length) [] ++ [c]
      let r' := sub r (mul m q)
      divModAux q li n (trim (add quo m)) (if r'.length < r.length then r' else r.dropLast)

def divMod (p q : UP) : UP × UP := divModAux q (MQ.inv (lead q)) (p.length + 1) [] (trim p)

/-- `(s, t, g)` with `s a + t b = g`. -/
def xgcdAux : ℕ → UP × UP × UP → UP × UP × UP → UP × UP × UP
  | 0, a, _ => a
  | n + 1, a, b =>
    if b.2.2 = [] then a else
      let q := (divMod a.2.2 b.2.2).1
      xgcdAux n b (sub a.1 (mul q b.1), sub a.2.1 (mul q b.2.1), sub a.2.2 (mul q b.2.2))

def xgcd (a b : UP) : UP × UP × UP :=
  xgcdAux (a.length + b.length + 2) ([MQ.one], [], a) ([], [MQ.one], b)

/-- The monic greatest common divisor. -/
def gcd (a b : UP) : UP := let g := (xgcd a b).2.2; smul (MQ.inv (lead g)) g

def derivative (p : UP) : UP := trim ((p.zipIdx.drop 1).map fun ck => MQ.mul [((ck.2 : ℚ), 1)] ck.1)

/-- Coefficients of a polynomial in the atom `i` as multi-quadratic numbers, if the other atoms are roots of integers. -/
def ofPoly (at_ : ℕ → Expr) (i : ℕ) (p : Poly) : Option UP := do
  let l ← (PP.coeffs i p).mapM fun c => c.foldlM (init := ([] : MQ)) fun acc t => do
    let q ← t.2.zipIdx.foldlM (init := (t.1, 1)) fun (a : ℚ × ℕ) ei =>
      if ei.1 = 0 then some a else match at_ ei.2 with
        | .root (.const r) q =>
          let k := 2 * ei.1 / q
          if r.den = 1 ∧ q ∣ 2 * ei.1 then
            some (if k % 2 = 1 then MQ.mulT a (r ^ (k / 2), r.num.natAbs) else (a.1 * r ^ (k / 2), a.2)) else none
        | _ => none
    pure (MQ.ins q acc)
  pure (trim l)

/-- `p` in the atom `v`, with `sq n` for `√n`. -/
def toE (sq : ℕ → Option Expr) (v : Expr) (p : UP) : Option Expr :=
  p.zipIdx.foldlM (init := .const 0) fun e ck => do
    let c ← ck.1.foldlM (init := Expr.const 0) fun e t => do pure (.add e (.mul (.const t.1) (← sq t.2)))
    pure (.add e (.mul c (.pow v ck.2)))

end UP

namespace Expr

/-- Is there a root of a constant? -/
def hasSurd (A : List Expr) : Bool := A.any fun a => match a with
  | root (const _) _ => true
  | _ => false

/-- The atom in which `ps` are polynomials over the multi-quadratic numbers, if a root of a constant occurs. -/
def soleVar (A : List Expr) (ps : List Poly) : Option ℕ :=
  let isC (i : ℕ) : Bool := match A.getD i var with
    | root (const _) _ => true
    | _ => false
  let vs := (ps.flatMap PP.vars).dedup
  match vs.filter (!isC ·) with
  | [i] => if vs.length = 1 then none else some i
  | _ => none

/-- The integers under the roots in `l`. -/
def intsOf (l : List Expr) : List ℕ := l.filterMap fun a => match a with
  | root (const c) _ => some (c.num.natAbs * c.den)
  | _ => none

/-- `√n` by the roots in `A`. -/
def sqrtIn (A : List Expr) (n : ℕ) : Option Expr :=
  (MQ.factorOver (intsOf A) n).foldlM (init := const 1) fun e p => do
    let r ← A.findSome? fun a => match a with
      | root (const r) q => if r = p ∧ q % 2 = 0 then some (if q = 2 then a else pow a (q / 2)) else none
      | _ => none
    pure (mul e r)

/-- A quotient over the multi-quadratic numbers in lowest terms, with a monic denominator. -/
def lowE (a : Expr) : Option Expr := do
  let A := (atoms a).dedup
  if !hasSurd A then none else
  let (p, q) ← toRF A a
  let (p, q) := (PP.nz p, PP.nz q)
  let i ← soleVar A [p, q]
  let at_ (i : ℕ) : Expr := A.getD i var
  let p ← UP.ofPoly at_ i p
  let q ← UP.ofPoly at_ i q
  if p = [] ∨ q = [] then none else
  let g := UP.gcd p q
  let c := MQ.inv (UP.lead (UP.divMod q g).1)
  let E (p : UP) : Option Expr := UP.toE (sqrtIn A) (at_ i) (UP.smul c (UP.divMod p g).1)
  pure (canon (div (← E p) (← E q)))

/-- The multiplicity of `p` in `u` over the multi-quadratic numbers. -/
def multU (u p : Expr) : ℤ :=
  let A := (atoms u ++ atoms p).dedup
  if !hasSurd A then 0 else
  let at_ (i : ℕ) : Expr := A.getD i var
  match toRF A u, toRF A p with
  | some u, some r =>
    let l := [u.1, u.2, r.1, r.2].map PP.nz
    match soleVar A l with
    | some i => match l.map (UP.ofPoly at_ i) with
      | [some a, some b, some p, some [_]] => if p.length < 2 then 0 else (count p 40 a : ℤ) - count p 40 b
      | _ => 0
    | none => 0
  | _, _ => 0
where
  count (p : UP) : ℕ → UP → ℕ
    | 0, _ => 0
    | n + 1, a => if a.length < p.length then 0 else
      let r := UP.divMod a p
      if r.2 = [] then 1 + count p n r.1 else 0

/-- Pairwise coprime square-free factors over the multi-quadratic numbers; expressions of another kind stay as they are. -/
def refineU (l : List Expr) : List Expr :=
  let A := (l.flatMap atoms).dedup
  let at_ (i : ℕ) : Expr := A.getD i var
  let ps := l.map fun a => (a, (toRF A a).map fun r => PP.nz r.1)
  match soleVar A (ps.filterMap (·.2)) with
  | none => l
  | some i =>
    let us := ps.map fun p => (p.1, p.2.bind (UP.ofPoly at_ i))
    let b := (us.filterMap (·.2)).foldl (fun l p => ins 12 (ins 12 l p) (UP.gcd p (UP.derivative p))) []
    let e := b.mapM fun p =>
      let p := UP.smul (MQ.inv (UP.lead p)) p
      let d := p.flatten.foldl (fun d t => Nat.lcm d t.1.den) 1
      (UP.toE (fun n => some (if n = 1 then const 1 else root (const n) 2)) (at_ i) (UP.smul [((d : ℚ), 1)] p)).map canon
    match e with
    | some e => (us.filter (·.2.isNone)).map (·.1) ++ e
    | none => l
where
  ins : ℕ → List UP → UP → List UP
    | 0, l, p => p :: l
    | _, [], p => if p.length < 2 then [] else [p]
    | n + 1, b :: l, p => if p.length < 2 then b :: l else
      let g := UP.gcd b p
      if g.length < 2 then b :: ins n l p else
        let b' := (UP.divMod b g).1
        let l1 := ins n l (UP.divMod p g).1
        ((if b'.length < 2 then [] else [b']) ++ l1).foldl (fun acc q => ins n acc q) [g]

end Expr

end AntiderivCheck
