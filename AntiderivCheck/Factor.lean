import AntiderivCheck.Lattice

/-!
# Factors over ℚ

Unverified helper for printing: a square-free polynomial in one atom with rational coefficients is factored modulo one prime of 31 or,
for large coefficients, 129 bits, and products of the factors modulo the prime are tried by division. If a factor has coefficients too
large for the prime, or there are too many factors modulo it, the polynomial stays whole.
-/

namespace AntiderivCheck.Factor

/-! ### Polynomials modulo `p`, lowest coefficient first, last coefficient non-zero -/

def trim (a : List ℕ) : List ℕ := List.rdropWhile (· = 0) a

/-- `x ^ n`. -/
def power {α : Type} (mul : α → α → α) (one x : α) (n : ℕ) : α :=
  (Nat.toDigits 2 n).foldl (fun r d => let s := mul r r; if d = '1' then mul s x else s) one

def inv (p x : ℕ) : ℕ := power (fun a b => a * b % p) 1 x (p - 2)

def sub (p : ℕ) (a b : List ℕ) : List ℕ := trim (List.zipWithAll (fun x y => (x.getD 0 + (p - y.getD 0)) % p) a b)

def monic (p : ℕ) (a : List ℕ) : List ℕ := let c := inv p (a.getLast?.getD 1); a.map (· * c % p)

def mul (p : ℕ) (a b : List ℕ) : List ℕ :=
  trim (a.foldr (fun x r => List.zipWithAll (fun y z => (x * y.getD 0 + z.getD 0) % p) b (0 :: r)) [])

/-- Quotient and remainder for a monic `b`, from lists with the highest coefficient first. -/
def divMod (p : ℕ) (a b : List ℕ) : List ℕ × List ℕ :=
  let t := b.reverse.tail
  let rec go : ℕ → List ℕ → List ℕ → List ℕ × List ℕ
    | n + 1, q, c :: r => go n (c :: q) (if c = 0 then r else List.zipWithAll (fun x y => (x.getD 0 + (p - c) * y.getD 0) % p) r t)
    | _, q, r => (q, r)
  let (q, r) := go (a.length + 1 - b.length) [] a.reverse
  (trim q, trim r.reverse)

def gcd (p : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, _ => a
  | n + 1, a, b => if b = [] then monic p a else let b := monic p b; gcd p n b (divMod p a b).2

/-- `a ^ n` modulo `f`. -/
def pow (p : ℕ) (f : List ℕ) : List ℕ → ℕ → List ℕ := power (fun a b => (divMod p (mul p a b) f).2) [1]

/-- `(d, product of the irreducible factors of degree d)` for a monic square-free `f`. -/
def byDegree (p : ℕ) (f : List ℕ) : List (ℕ × List ℕ) :=
  let rec go : ℕ → ℕ → List ℕ → List ℕ → List (ℕ × List ℕ)
    | 0, _, _, f => if f.length < 2 then [] else [(f.length - 1, f)]
    | n + 1, d, h, f => if f.length < 2 then [] else if f.length ≤ 2 * d then [(f.length - 1, f)] else
      let h := pow p f h p
      let g := gcd p f.length f (sub p h [0, 1])
      if g.length < 2 then go n (d + 1) h f else
        let f := (divMod p f g).1
        (d, g) :: go n (d + 1) (if f.length < 2 then h else (divMod p h f).2) f
  go f.length 1 (divMod p [0, 1] f).2 f

/-- The factors of `g`, all of degree `d`: `(t + a) ^ ((p ^ d - 1) / 2)` is `1` modulo about half of them. -/
def equalDegree (p d : ℕ) : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, g => [g]
  | n + 1, a, g => if g.length ≤ d + 1 then [g] else
    let h := gcd p g.length g (sub p (pow p g [a * a + 1, a, 1] ((p ^ d - 1) / 2)) [1])
    if h.length < 2 ∨ h.length = g.length then equalDegree p d n (a + 1) g else
      equalDegree p d n (a + 1) h ++ equalDegree p d n (a + 1) (divMod p g h).1

/-! ### Over ℚ, for polynomials in one atom with integer coefficients -/

def ints (i : ℕ) (F : Poly) : List ℤ := (PP.coeffs i F).map fun c => ((PP.rat? c).getD 0).num

def image (p : ℕ) (l : List ℤ) : List ℕ := monic p (trim (l.map fun c => (c % (p : ℤ)).toNat))

/-- The primitive polynomial with image `c a` that has small coefficients. -/
def lift (p i : ℕ) (c : ℤ) (a : List ℕ) : Poly :=
  let c := (c % (p : ℤ)).toNat
  let g := PP.ofCoeffs i (a.map fun x => let y := c * x % p; PP.ofRat (if 2 * y < p then (y : ℤ) else (y : ℤ) - p : ℤ))
  PP.smul (1 / PP.content g) g

def prime : ℕ := 2 ^ 128 + 51

/-- A greatest common divisor; `PP.gcd` if the one modulo the prime does not divide. -/
def gcdQ (a b : Poly) : Poly :=
  match PP.vars a, PP.vars b with
  | [i], [j] => if i ≠ j then PP.one else
    let u := ints i (PP.smul (1 / PP.content a) a)
    let v := ints i (PP.smul (1 / PP.content b) b)
    let g := lift prime i (Int.gcd (u.getLastD 1) (v.getLastD 1)) (gcd prime (u.length + v.length) (image prime u) (image prime v))
    if (PP.div? a g).isSome ∧ (PP.div? b g).isSome then g else PP.gcd 30 a b
  | _, _ => PP.gcd 30 a b

/-- Can a polynomial with these degrees of factors modulo a prime have a factor of degree `k`? -/
def sums (l : List (ℕ × List ℕ)) : List ℕ :=
  l.foldl (fun s t => (List.replicate ((t.2.length - 1) / t.1) t.1).foldl (fun s d => (s ++ s.map (· + d)).dedup) s) [0]

/-- The irreducible factors of a square-free polynomial, up to constants; a polynomial in more than one atom stays whole. -/
def irreducible (F : Poly) : List Poly :=
  match PP.vars F with
  | [i] =>
    let F := PP.smul (1 / PP.content F) F
    let l := ints i F
    let big : Bool := l.any (10000 ≤ ·.natAbs)
    if l.length < 3 ∨ (if big then 13 else 25) < l.length then [F] else
    let isSquare (z : ℤ) : Bool := 0 ≤ z && z.natAbs.sqrt ^ 2 = z.natAbs
    -- the degrees that a factor can have modulo some small primes
    let small : ℕ := 2 ^ 30 + 3
    let irr : Bool := match l with
      | [c, b, a] => !isSquare (b * b - 4 * a * c)
      | _ => ([2 ^ 30 - 35, 2 ^ 30 - 41, 2 ^ 30 + 7].foldl (fun s p => if s.length ≤ 2 then s else
          let t := sums (byDegree p (image p l)); s.filter (t.contains ·)) (sums (byDegree small (image small l)))).length ≤ 2
    if irr then [F] else
    let p : ℕ := if big then prime else small
    let fs := (byDegree p (image p l)).flatMap fun t => equalDegree p t.1 60 1 t.2
    if fs.length < 2 ∨ 10 < fs.length then [F] else
    let rec go : ℕ → ℕ → List (List ℕ) → Poly → List Poly
      | 0, _, _, F => [F]
      | m + 1, k, l, F => if l.length < 2 * k then (if (PP.rat? F).isSome then [] else [F]) else
        let c := (ints i F).getLastD 1
        match (l.sublistsLen k).findSome? fun s =>
          let g := lift p i c (s.foldl (mul p) [1])
          (PP.div? F g).map fun q => (s, g, q) with
        | some (s, g, q) => g :: go m k (l.filter (!s.contains ·)) (PP.smul (1 / PP.content q) q)
        | none => go m (k + 1) l F
    go 60 1 fs F
  | _ => [F]

end AntiderivCheck.Factor
