import AntiderivCheck.MultiQuad
import AntiderivCheck.Rewrite

/-!
# Choices for the rewrite

Untrusted: `plan pos F f` looks at the atoms of `F′` and `f` and proposes common arguments of `exp`, `sin` and `cos`, common
root indices, other forms of nested roots of constants, and relations between the arguments of logs. `Expr.rw` tests all of it.
-/

namespace AntiderivCheck

open Expr

namespace Plan

/-- A constant expression in square roots of integers. -/
def mqOf : Expr → Option MQ
  | const c => some (MQ.ofRat c)
  | add a b => do pure (MQ.add (← mqOf a) (← mqOf b))
  | mul a b => do pure (MQ.mul (← mqOf a) (← mqOf b))
  | neg a => (mqOf a).map MQ.neg
  | div a b => do pure (MQ.mul (← mqOf a) (MQ.inv (← mqOf b)))
  | root (const p) 2 => root2 p
  | pow (root (const p) n) k => if 2 * k = n then root2 p else none
  | pow a n => (mqOf a).map fun a => (List.range n).foldl (fun acc _ => MQ.mul acc a) MQ.one
  | _ => none
where
  root2 (p : ℚ) : Option MQ := if p.den = 1 ∧ 0 < p then
    let r := MQ.powFree 2 p.num.natAbs
    some [((r.1 : ℚ), r.2)] else none

def mqE (g : Cfg) (a : MQ) : Expr :=
  a.foldl (fun acc t => add acc ((MQ.factorOver g.base t.2).foldl (fun e (p : ℕ) => mul e (rootA g 2 (const p))) (const t.1))) (const 0)

/-- The rewrite's choices and the nested roots in use: radicand, index, root. -/
structure State where
  g : Cfg
  known : List (MQ × ℕ × Expr) := []
  /-- The integers under roots so far; `g.base` is made from them. -/
  ints : List ℕ := []

/-- `a ^ (1 / q)`, by square roots while `q` is even; a rational is left to `rootC`. -/
def rootK (g : Cfg) : ℕ → ℕ → MQ → Option Expr
  | 0, _, _ => none
  | n + 1, q, a => match a with
    | [(c, 1)] => if 0 < c then some (rootC g c q) else none
    | _ => if q = 1 then some (mqE g a) else if q % 2 = 1 then none else
      match MQ.sqrt? 8 a with
      | some s => rootK g n (q / 2) s
      | none => none

/-- Products of powers of the known roots of index `q`, with their exponents. -/
def powers (q : ℕ) : List (MQ × ℕ × Expr) → List (MQ × Expr)
  | [] => [(MQ.one, const 1)]
  | k :: l => (powers q l).flatMap fun t => (List.range q).map fun e =>
    ((List.range e).foldl (fun w _ => MQ.mul w k.1) t.1, if e = 0 then t.2 else mul t.2 (pow k.2.2 e))

/-- `u ^ (1 / q)` by roots of integers and the nested roots in use: `s / ∏ rᵢ ^ eᵢ` when `u ∏ uᵢ ^ eᵢ = s ^ q`, up to a power
of a small prime. -/
def denest (st : State) (u : MQ) (q : ℕ) : Option Expr :=
  let ps := (2 :: u.flatMap fun t => MQ.factorOver st.g.base t.2).dedup
  ((powers q ((st.known.filter fun k => k.2.1 = q).take (if q = 2 then 5 else 2)))).findSome? fun w =>
    let v := MQ.mul u w.1
    match rootK st.g 6 q v with
    | some s => some (canon (div s w.2))
    | none => if q = 2 then (ps ++ (v.map (·.2)).filter (· ≠ 1)).dedup.findSome? fun n =>
        -- `u √n` may be a square where `u` is none
        (rootK st.g 6 2 (MQ.mul v [(1, n)])).map fun s =>
          canon (div s ((MQ.factorOver st.g.base n).foldl (fun e (p : ℕ) => mul e (rootA st.g 4 (const (p : ℚ)))) w.2))
      else ps.findSome? fun (p : ℕ) => (List.range q).findSome? fun e =>
      if e = 0 then none else (rootK st.g 6 q (v.map fun t => (t.1 * (p : ℚ) ^ e, t.2))).map fun s =>
        canon (div s (mul w.2 (pow (rootA st.g q (const (p : ℚ))) e)))

/-- `q` is an index of the radicand `u`. -/
def addIdx (g : Cfg) (u : Expr) (q : ℕ) : Cfg :=
  let n := (g.idx.lookup u).getD 1
  let m := Nat.lcm n q
  if m = n ∨ m = 0 then g else { g with idx := (u, m) :: g.idx.filter fun t => t.1 ≠ u }

def addRoot (st : State) (a : Expr) : State :=
  match a with
  | root u q =>
    let m := Nat.lcm ((st.g.idx.lookup u).getD 1) q
    let st := { st with g := addIdx st.g u q }
    if q < 2 ∨ 8 < q ∨ m ≠ q ∨ u.hasVar ∨ st.known.any (·.2.2 = a) ∨ (st.g.sub.lookup a).isSome then st else
      match u with
      | const _ => st
      | _ => match mqOf u with
        | none => st
        | some v => match denest st v q with
          | some b =>
            let g := { st.g with sub := (a, b) :: st.g.sub }
            { st with
              g := (atoms b).foldl (fun g t => match t with
                | root (const c) n => addIdx g (const c) n
                | _ => g) g
              ints := (intsOf (atoms b) ++ st.ints).dedup }
          | none => { st with known := st.known ++ [(v, q, a)] }
  | _ => st

/-! ### Relations between logs

The logs in use get independent arguments. First a list of pairwise coprime polynomials: without roots these are
multiplicatively independent. For the ones with roots, `∏ bᵢ ^ sᵢ` is constant exactly when `∑ sᵢ bᵢ′ / bᵢ = 0`, a linear system
over the rationals. With arguments of `exp` that are linearly independent modulo such logs, this is the hypothesis of Risch's
structure theorem, under which `x`, the exponentials and the logs are algebraically independent. -/

/-- Exponents of `p` over pairwise coprime polynomials, and the rational factor that is left. -/
def exponents (B : List Poly) (p : Poly) : List ℕ × Poly :=
  B.foldl (fun (acc : List ℕ × Poly) b =>
    let r := (List.range 200).foldl (fun (s : ℕ × Poly × Bool) _ => if s.2.2 then s else
      match PP.div? s.2.1 b with
      | some q => (s.1 + 1, q, false)
      | none => (s.1, s.2.1, true)) (0, acc.2, false)
    (acc.1 ++ [r.1], r.2.1)) ([], p)

/-- `c ∏ bᵢ ^ nᵢ` as a quotient of products. -/
def prodE (c : ℚ) (l : List (Expr × ℤ)) : Expr :=
  let half (l : List (Expr × ℤ)) : Expr := l.foldl (fun e t => mul e (if t.2.natAbs = 1 then t.1 else pow t.1 t.2.natAbs)) (const 1)
  mul (const c) (div (half (l.filter (0 < ·.2))) (half (l.filter (·.2 < 0))))

/-- A non-trivial rational `s` with `∑ sᵢ pᵢ = 0`. -/
def relation (ps : List Poly) : Option (List ℚ) :=
  let n := ps.length
  -- rows `(p, s)` with `p = ∑ sᵢ pᵢ`, reduced one after the other
  let rec go : List (Poly × List ℚ) → List (Poly × List ℚ) → Option (List ℚ)
    | _, [] => none
    | done, r :: l =>
      let r := done.foldl (fun (r : Poly × List ℚ) d => match d.1 with
        | t :: _ => let c := coeffOf r.1 t.2 / t.1
          if c = 0 then r else (PP.sub r.1 (PP.smul c d.1), List.zipWith (fun a b => a - c * b) r.2 d.2)
        | [] => r) r
      if r.1 = [] then some r.2 else go (done ++ [r]) l
  go [] (ps.zipIdx.map fun pi => (pi.1, (List.range n).map fun j => if j = pi.2 then 1 else 0))

/-- One relation between non-constant expressions with roots: `(a, n, b)` with `a ^ n = b`, `b` a product of the others. -/
def algRelation (l : List Expr) : Option (Expr × ℕ × Expr) := do
  let (_, ps, _) ← commonRed (l.map fun b => div (D b) b)
  let s ← relation ps
  let den := s.foldl (fun d q => Nat.lcm d q.den) 1
  let s := s.map fun q => (q * (den : ℚ)).num
  -- the last one is written with the others
  let t := ((l.zip s).filter (·.2 ≠ 0)).reverse
  match t with
  | [] => none
  | (a, n) :: t =>
    let sg : ℤ := if n < 0 then 1 else -1
    let e := prodE 1 (t.map fun bn => (bn.1, sg * bn.2))
    -- the constant
    match canon (div (pow (absE a) n.natAbs) e) with
    | c => if c.hasVar then none else some (absE a, n.natAbs, mul c e)

/-- Relations for the arguments of logs. -/
def logRelations (l : List Expr) : List (Expr × ℕ × Expr) :=
  match commonNum l with
  | none => []
  | some (A, ps, d) =>
    let prim (p : Poly) : Poly := PP.smul (1 / (PP.content p * (if (p.head?.map (·.1)).getD 1 < 0 then -1 else 1))) p
    -- short ones first, and out of the longer ones before any gcd
    let B := (((d :: ps).insertionSort fun p q => p.length ≤ q.length).foldl (fun l p =>
      Expr.refine 12 l (prim (exponents l (prim p)).2)) []).map prim
    let E := B.map fun b => canon (polyE A b)
    let ed := (exponents B d).1
    let first := (l.zip ps).filterMap fun ap =>
      let (ep, c) := exponents B ap.2
      let cd := (exponents B d).2
      match PP.rat? c, PP.rat? cd with
      | some c, some cd =>
        let t := (E.zip (List.zipWith (fun (a b : ℕ) => (a : ℤ) - b) ep ed)).filter (·.2 ≠ 0)
        if t.length = 1 ∧ t.all (·.2 = 1) then none else some (absE ap.1, 1, prodE ((if absE.neg1 ap.1 then -1 else 1) * c / cd) t)
      | _, _ => none
    -- then the relations between factors with roots
    let rec more : ℕ → List Expr → List (Expr × ℕ × Expr)
      | 0, _ => []
      | n + 1, l => if l.any hasRoot then match algRelation l with
          | some r => r :: more n (l.filter (· ≠ r.1))
          | none => []
        else []
    let E := E.filter (·.hasVar)
    let E := E.filter (!hasRoot ·) ++ E.filter hasRoot
    first ++ if E.length ≤ 12 then more 6 E else []
where
  /-- Does a root of a non-constant occur? -/
  hasRoot (e : Expr) : Bool := (atoms e).any fun a => match a with
    | root u _ => u.hasVar
    | _ => false

/-- Multiples of `π` by `π / d`, for which `scAtom` has values. -/
def piArg : Expr → Expr
  | mul (const r) pi => if r.den ∈ [1, 2, 3, 4, 6] then (if r.den = 1 then pi else mul (const (1 / r.den)) pi) else mul (const r) pi
  | a => a

/-- A lattice basis; `π / 2` is added when `π` occurs, for shifts such as `sin (x + π / 2) = cos x`. -/
def commonBasis (l : List Expr) : List Expr :=
  (latticeBasis (if (l.flatMap atoms).contains pi then mul (const (1 / 2)) pi :: l else l)).map piArg

def step (rel : Bool) (st : State) (F' f : Expr) : State :=
  let g := st.g.close
  let l := (atoms (rw g F') ++ atoms (rw g f)).dedup
  -- roots of integers also come out of the contents of other radicands
  let st := l.reverse.foldl addRoot { st with ints := (intsOf l ++ st.ints).dedup }
  let args := l.filterMap fun a => match a with
    | exp u | fn .sin u | fn .cos u => some u
    | _ => none
  let args := (args.filter (· ∉ st.g.args)).dedup
  let st := if args = [] then st else { st with g := { st.g with args := commonBasis (args ++ (st.g.args.map fun a => canon (rw g a)).dedup) } }
  let logs := l.filterMap fun a => match a with
    | log u => if u.hasVar ∧ (st.g.logs.lookup u).isNone then some u else none
    | _ => none
  if !rel || logs.length < 2 then st else { st with g := { st.g with logs := logRelations logs ++ st.g.logs } }

end Plan

/-- Choices for the comparison of `F'` with `f`, the expressions in `pos` being positive; `rel`: with relations between logs. -/
def planEq (pos : List Expr) (F' f : Expr) (rel : Bool := true) : Cfg :=
  let l := (atoms F' ++ atoms f).dedup
  (go l 8 (start l (intsOf l))).g
where
  /-- Common indices for the roots of integers in `l`, kept together as `ints` allows. -/
  start (l : List Expr) (ints : List ℕ) : Plan.State :=
    let base := MQ.groups ints
    let ps := l.flatMap fun a => match a with
      | root (const c) q => (MQ.factorOver base (c.num.natAbs * c.den)).dedup.map fun (p : ℕ) => root (const (p : ℚ)) q
      | _ => []
    ps.dedup.foldl Plan.addRoot { g := { pos := pos, base := base }, ints := ints }
  /-- To a fixed point; nested roots are found again when an index changed, since they are written with it. -/
  go (l : List Expr) : ℕ → Plan.State → Plan.State
    | 0, st => st
    | n + 1, st => let st' := Plan.step rel st F' f
      if MQ.groups st'.ints ≠ st'.g.base then go l n (start l st'.ints) else
      if st'.g.idx ≠ st.g.idx ∧ 2 < n ∧ st'.g.sub ≠ [] then go l n { st' with g := { st'.g with sub := [] }, known := [] } else
      if st'.g.idx = st.g.idx ∧ st'.g.sub = st.g.sub ∧ st'.g.args = st.g.args ∧ st'.g.logs = st.g.logs then st else go l n st'

/-- Choices for the comparison of the derivative of `F` with `f`. -/
def plan (pos : List Expr) (F f : Expr) (rel : Bool := true) : Cfg := planEq pos (D F) f rel

end AntiderivCheck
