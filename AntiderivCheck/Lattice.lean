import AntiderivCheck.Canon
import AntiderivCheck.Quo

/-!
# Integer combinations of arguments

Untrusted: `combo l a` looks for integers `nᵢ` with `a = ∑ nᵢ lᵢ`, and `latticeBasis l` for a short list `b` in echelon form
such that every member of `l` is an integer combination of `b`. The rewrite (`Expr.rw`) tests what it gets from here.
-/

namespace AntiderivCheck

namespace Expr

/-- Atoms, numerators over a common denominator, and that denominator. -/
def commonNum (l : List Expr) : Option (List Expr × List Poly × Poly) := do
  let A := (l.flatMap atoms).dedup.insertionSort fun a b => (cmp a b).isLE = true
  let fs ← l.mapM fun a => (toRF A a).map fun r => Frac.mk (PP.nz r.1) (PP.nz r.2)
  let D := fs.foldl (fun D f => if (PP.div? D f.2).isSome then D else
    let g := PP.gcd 30 D f.2
    PP.mul D ((PP.div? f.2 g).getD f.2)) PP.one
  pure (A, fs.map fun f => PP.mul f.1 ((PP.div? D f.2).getD PP.one), D)

/-- The same with the relations of roots and cosines used in the numerators, so that linear relations between the values are
linear relations between the polynomials. -/
def commonRed (l : List Expr) : Option (List Expr × List Poly × Poly) :=
  (commonNum l).map fun r => (r.1, r.2.1.map (mred (mrels (rels r.1)) 40), r.2.2)

def coeffOf (p : Poly) (m : Mono) : ℚ := ((p.find? fun t => t.2 = m).map (·.1)).getD 0

/-- `(p, a) = ∑ cᵢ (bᵢ, vᵢ) + (0, a')`, with `a'`, for independent `bᵢ`: elimination over `ℚ`, as the atoms may come in another order than in the
basis. -/
def comboP : ℕ → List (Poly × List ℚ) → Poly → List ℚ → Option (List ℚ)
  | 0, _, _, _ => none
  | _, [], p, a => if p = [] then some a else none
  | n + 1, (b, v) :: l, p, a => match b with
    | [] => comboP n l p a
    | t :: _ =>
      let c (q : Poly) : ℚ := coeffOf q t.2 / t.1
      comboP n (l.map fun q => (PP.sub q.1 (PP.smul (c q.1) b), List.zipWith (fun x y => x - c q.1 * y) q.2 v)) (PP.sub p (PP.smul (c p) b))
        (List.zipWith (fun x y => x + c p * y) a v)

/-- `a = ∑ nᵢ lᵢ` with integers `nᵢ`. -/
def combo (l : List Expr) (a : Expr) : Option (List ℤ) := do
  let (_, ps, _) ← commonRed (a :: l)
  match ps with
  | p :: bs =>
    let k := bs.length
    let c ← comboP (k + 1) (bs.zipIdx.map fun b => (b.1, (List.range k).map fun i => if i = b.2 then 1 else 0)) p (List.replicate k 0)
    c.mapM fun q => if q.den = 1 then some q.num else none
  | [] => none

/-- Echelon form of the lattice spanned by `ps`: at each leading monomial, Euclid's algorithm on the coefficients. -/
def echelon : ℕ → List Poly → List Poly
  | 0, _ => []
  | n + 1, ps =>
    let ps := ps.filter (· ≠ [])
    match ps with
    | [] => []
    | p :: _ =>
      let lead (p : Poly) : Mono := (p.head?.map (·.2)).getD []
      let m := ps.foldl (fun m p => if monoLt m (lead p) then lead p else m) (lead p)
      let top := ps.filter fun p => lead p = m
      let rest := ps.filter fun p => lead p ≠ m
      let (b, r) := top.foldl (fun (s : Poly × List Poly) p => euclid 200 m s.1 p s.2) ([], rest)
      let b := if coeffOf b m < 0 then PP.neg b else b
      let l := echelon n r
      -- smaller coefficients at the later leading monomials
      l.foldl (fun b c => match c with
        | t :: _ => PP.sub b (PP.smul (⌊coeffOf b t.2 / t.1⌋ : ℤ) c)
        | [] => b) b :: l
where
  euclid : ℕ → Mono → Poly → Poly → List Poly → Poly × List Poly
    | 0, _, a, _, r => (a, r)
    | n + 1, m, a, b, r =>
      let x := coeffOf a m; let y := coeffOf b m
      if x = 0 then (b, if a = [] then r else a :: r)
      else if y = 0 then (a, if b = [] then r else b :: r)
      else euclid n m b (PP.sub a (PP.smul (⌊x / y⌋ : ℤ) b)) r

def latticeBasis (l : List Expr) : List Expr :=
  match commonRed l with
  | none => []
  | some (A, ps, D) => (echelon 40 ps).map fun p => canon (div (polyE A p) (polyE A D))

/-- Factors with multiplicity: a rational number, atoms, square-free pieces in the last atom, each primitive with positive
first coefficient. -/
def factors (p : Poly) (gcd : Poly → Poly → Poly := PP.gcd 30) : List (Poly × ℕ) :=
  let m := PP.monoContent p
  let hd (p : Poly) : ℚ := (p.head?.map (·.1)).getD 1
  let l := (m.zipIdx.filterMap fun ei => if ei.1 = 0 then none else some (Poly.atom ei.2, ei.1)) ++
    ((go 40 ((PP.div? p [(1, m)]).getD p)).filter fun t => (PP.rat? t.1).isNone).map fun t =>
      (PP.smul (1 / (PP.content t.1 * (if hd t.1 < 0 then -1 else 1))) t.1, t.2)
  (PP.ofRat (l.foldl (fun c t => c / hd t.1 ^ t.2) (hd p)), 1) :: l
where
  prim (p : Poly) : Poly := PP.smul (1 / PP.content p) p
  /-- `p = ∏ qᵢ ^ i`, up to a constant. -/
  go : ℕ → Poly → List (Poly × ℕ)
    | 0, p => [(p, 1)]
    | n + 1, p => match (PP.vars p).getLast? with
      | none => [(p, 1)]
      | some i =>
        if p.length > 60 then [(p, 1)] else
        let d := PP.nz (p.map fun t => (t.1 * t.2.getD i 0, t.2.set i (t.2.getD i 0 - 1)))
        let g := prim (gcd p d)
        if (PP.rat? g).isSome then [(p, 1)] else
          match PP.div? p g with
          | none => [(p, 1)]
          | some w => -- `w` is the product of the distinct factors
            let y := prim (gcd w g)
            ((prim ((PP.div? w y).getD w), 1) :: (go n g).map fun t => (t.1, t.2 + 1))

/-- Refine a list of pairwise coprime polynomials by `p`. -/
def refine : ℕ → List Poly → Poly → List Poly
  | 0, l, p => p :: l
  | _, [], p => if (PP.rat? p).isSome then [] else [p]
  | n + 1, b :: l, p =>
    if (PP.rat? p).isSome then b :: l else
    let g := PP.gcd 30 b p
    if (PP.rat? g).isSome ∨ g = [] then b :: refine n l p else
      let b' := (PP.div? b g).getD b
      let p' := (PP.div? p g).getD p
      let l1 := refine n l p'
      let l2 := if (PP.rat? b').isSome then [] else [b']
      -- `g` may still share factors with `b'` or with the refined tail
      (l2 ++ l1).foldl (fun acc q => refine n acc q) [g]

/-- `x + √x` as a polynomial in `√x`: an atom is written as a power of its root, if that is an atom of `p` too. -/
def viaRoot (A : List Expr) (p : Poly) : Poly :=
  A.zipIdx.foldl (fun p ei => match ei.1 with
    | root u q => match A.idxOf? u with
      | some j => if (PP.vars p).contains ei.2 && (PP.vars p).contains j then
          PP.nz (p.map fun t => (t.1, Mono.mul (t.2.set j 0) (List.replicate ei.2 0 ++ [q * t.2.getD j 0]))) else p
      | none => p
    | _ => p) p

/-- `a` as a quotient of products. -/
def factorE (a : Expr) : Option Expr := do
  let (A, ps, D) ← commonNum [a]
  let factors (p : Poly) := factors (viaRoot A p)
  let prod (l : List (Poly × ℕ)) : Option Expr := l.foldl (fun acc t =>
    if t.1 = PP.one then acc else
      let e := canon (polyE A t.1)
      let e := if t.2 = 1 then e else pow e t.2
      some (match acc with | none => e | some b => mul b e)) none
  let n := (prod (factors (← ps.head?))).getD (const 1)
  match prod (factors D) with
  | none => some n
  | some d => some (div n d)

end Expr

end AntiderivCheck
