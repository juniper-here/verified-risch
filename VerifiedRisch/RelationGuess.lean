import VerifiedRisch.ConstAdjoin

/-!
# Suggestions for integer relations

`lllGuess` suggests integer relations `n z = Σ mⱼ zⱼ` from approximate values, by lattice reduction (LLL).
Nothing is proved about it, and nothing needs to be: `searchStep` tests every suggestion exactly and
also runs through all vectors. A good suggestion only makes the search short.

The lattice is spanned by the rows `(eⱼ, 2ᴮ Re xⱼ, 2ᴮ Im xⱼ)`, rounded, for `x = (z, z₁, …)`; a relation
is a short vector. Relations among the `zⱼ` alone are short too, so the suggestion with the
smallest `n > 0` is found by Euclid's algorithm on the first coordinates.
-/

namespace VerifiedRisch.ExpLog

/-- Rows of integers. -/
abbrev IRow := Array ℤ

namespace IRow

def dot (u v : IRow) : ℤ := (Array.zipWith (· * ·) u v).foldl (· + ·) 0

/-- `u - k v`. -/
def sub (u : IRow) (k : ℤ) (v : IRow) : IRow := if k = 0 then u else Array.zipWith (fun a b ↦ a - k * b) u v

end IRow

/-- The nearest integer to `a / b`, for `b > 0`. -/
def nearest (a b : ℤ) : ℤ := (2 * a + b) / (2 * b)

/-- The state of the integral LLL algorithm: rows, the determinants `d₀ = 1, d₁, …` and the
integral Gram–Schmidt coefficients `λᵢⱼ = dⱼ₊₁ μᵢⱼ`. -/
structure LLLState where
  b : Array IRow
  d : Array ℤ
  l : Array IRow

namespace LLLState

def lam (s : LLLState) (i j : ℕ) : ℤ := (s.l.getD i #[]).getD j 0

/-- Integral Gram–Schmidt. -/
def init (b : Array IRow) : LLLState :=
  (List.range b.size).foldl (fun s i ↦
    let r : IRow := (List.range (i + 1)).foldl (fun r j ↦
      let u := (List.range j).foldl (fun u k ↦
        (s.d.getD (k + 1) 1 * u - r.getD k 0 * (if j = i then r.getD k 0 else s.lam j k)) / s.d.getD k 1)
        (IRow.dot (b.getD i #[]) (b.getD j #[]))
      r.push u) #[]
    { s with d := s.d.push (r.getD i 1), l := s.l.push (r.pop) }) ⟨b, #[1], #[]⟩

/-- Subtract the nearest multiple of row `j` from row `i`. -/
def reduce (s : LLLState) (i j : ℕ) : LLLState :=
  let k := nearest (s.lam i j) (s.d.getD (j + 1) 1)
  if k = 0 then s else
  { s with
    b := s.b.modify i fun r ↦ r.sub k (s.b.getD j #[])
    l := s.l.modify i fun r ↦ (Array.range r.size).map fun t ↦
      if t < j then r.getD t 0 - k * s.lam j t
      else if t = j then r.getD t 0 - k * s.d.getD (j + 1) 1 else r.getD t 0 }

/-- Exchange the rows `k` and `k - 1`. -/
def swap (s : LLLState) (k : ℕ) : LLLState :=
  let m := s.lam k (k - 1)
  let dk := s.d.getD k 1
  let new := (s.d.getD (k - 1) 1 * s.d.getD (k + 1) 1 + m * m) / dk
  let l := (Array.range s.l.size).map fun i ↦
    let r := s.l.getD i #[]
    if i = k - 1 then (s.l.getD k #[]).pop
    else if i = k then (s.l.getD (k - 1) #[]).push m
    else if k < i then
      let a := r.getD (k - 1) 0
      let c := r.getD k 0
      let a' := (s.d.getD (k - 1) 1 * c + m * a) / dk
      let c' := (s.d.getD (k + 1) 1 * a - m * c) / dk
      (r.setIfInBounds (k - 1) a').setIfInBounds k c'
    else r
  ⟨(s.b.setIfInBounds k (s.b.getD (k - 1) #[])).setIfInBounds (k - 1) (s.b.getD k #[]),
    s.d.setIfInBounds k new, l⟩

/-- The main loop, with a step limit. -/
def run : ℕ → ℕ → LLLState → LLLState
  | 0, _, s => s
  | fuel + 1, k, s =>
    if s.b.size ≤ k then s else
    let s := s.reduce k (k - 1)
    let m := s.lam k (k - 1)
    let dk := s.d.getD k 1
    if 4 * (s.d.getD (k - 1) 1 * s.d.getD (k + 1) 1 + m * m) < 3 * dk * dk then
      run fuel (max 1 (k - 1)) (s.swap k)
    else run fuel (k + 1) ((List.range (k - 1)).reverse.foldl (fun s j ↦ s.reduce k j) s)

end LLLState

/-- Reduce the rows of `b`, which have to be linearly independent, with entries of about `bits` bits.
The number of exchanges is at most about `d² bits` for `d` rows, so the step limit grows with `bits`. -/
def lll (b : Array IRow) (bits : ℕ) : Array IRow :=
  ((LLLState.init b).run ((200 + 8 * bits) * b.size * b.size) 1).b

/-- Combine two rows until the first entry of the second is `0` (Euclid's algorithm). -/
def euclidRow : ℕ → IRow → IRow → IRow × IRow
  | 0, u, v => (u, v)
  | fuel + 1, u, v =>
    if v.getD 0 0 = 0 then (u, v) else euclidRow fuel v (u.sub (nearest (u.getD 0 0) (v.getD 0 0)) v)

/-- The relation `n z = Σ mⱼ zⱼ` that a row stands for, if `n ≠ 0`. -/
def rowRel (d : ℕ) (u : IRow) : Option (ℕ × List ℤ) :=
  let n := u.getD 0 0
  if n = 0 then none
  else some (n.natAbs, (List.range (d - 1)).map fun j ↦ -n.sign * u.getD (j + 1) 0)

/-- Suggestions from the values at precision `p`. -/
def lllAt (xs : List CSeq) (p : ℕ) : List (ℕ × List ℤ) :=
  let d := xs.length
  let bs := xs.filterMap (· p)
  if bs.length ≠ d then [] else
  -- all values are correct to `B` bits
  let r := bs.foldl (fun r b ↦ max r b.2) (1 / 2 ^ p)
  let B := min p ((1 / r).floor.toNat.log2)
  let rows := bs.toArray.mapIdx fun i b ↦
    ((Array.range d).map fun j ↦ if j = i then (1 : ℤ) else 0) ++
      #[⌊b.1.1 * 2 ^ B⌋, ⌊b.1.2 * 2 ^ B⌋]
  -- a relation is much shorter than a random short vector, whose size is about `2 ^ (B / d)`
  let short := (lll rows B).toList.filter fun u ↦ IRow.dot u u < 4 * 2 ^ (B / d)
  let best := short.foldl (fun (u : Option IRow) v ↦ match u with
    | none => if v.getD 0 0 = 0 then none else some v
    | some u => some (euclidRow (2 * p) u v).1) none
  (best.bind (rowRel d)).toList

/-- **Suggestions by lattice reduction**: at step `0` only `z = 0` and `z = ± zⱼ`. -/
def lllGuess : Guess := fun z zs i ↦
  let n := zs.length
  if i = 0 then
    (1, List.replicate n 0) :: (List.range n).flatMap fun j ↦
      [1, -1].map fun s ↦ (1, (List.replicate n 0).set j s)
  else lllAt (z :: zs) (prec i)

end VerifiedRisch.ExpLog
