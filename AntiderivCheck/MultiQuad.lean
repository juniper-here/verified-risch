import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Rat.Defs

/-!
# Real multi-quadratic numbers

`MQ`: numbers `∑ q_r √r` with `r` squarefree positive integers and `q_r` rational. The arithmetic below is untrusted: it proposes
arctangents (`RealForm.logToAtan`) and other forms of nested roots (`Plan`), which are tested where they are used.
-/

namespace AntiderivCheck

/-- `∑ q √r`, sorted by `r`, no zero coefficient. -/
abbrev MQ := List (ℚ × ℕ)

namespace MQ

def ofRat (q : ℚ) : MQ := if q = 0 then [] else [(q, 1)]
def one : MQ := [(1, 1)]

/-- The integer part of the `q`-th root. -/
def natRoot (q n : ℕ) : ℕ := if q = 2 then Nat.sqrt n else Nat.nthRoot q n

/-- The prime factors of `n` below `1000`, and the rest, in one piece if it is not known to be a prime or a power of one.
Numbers in answers have small primes; a large rest comes from intermediate results, and it is not worth factoring. -/
def smallFactors (n : ℕ) : List ℕ × ℕ :=
  let rest (l : List ℕ) (m : ℕ) : List ℕ × ℕ := match [2, 3, 5, 7].find? fun k => natRoot k m ^ k = m with
    | some k => let p := natRoot k m; if p < 1000000 then (List.replicate k p ++ l, 1) else (l, m)
    | none => (l, m)
  let rec go : ℕ → ℕ → List ℕ → ℕ → List ℕ × ℕ
    | 0, _, l, m => (l, m)
    | f + 1, d, l, m =>
      if m = 1 then (l, 1) else if d * d > m then (m :: l, 1) else
      if m % d = 0 then go f d (d :: l) (m / d) else if 1000 < d then rest l m else go f (if d = 2 then 3 else d + 2) l m
  if n = 0 then ([], 0) else let r := go (n.log2 + 600) 2 [] n; (r.1.reverse, r.2)

/-- `(s, r, m)` with `n = s ^ q * r * m`: `r` is free of `q`-th powers, and `m` is a rest that is not factored. -/
def powFree' (q n : ℕ) : ℕ × ℕ × ℕ :=
  if n = 0 then (0, 1, 1) else
  let (l, m) := smallFactors n
  let (s, r) := l.dedup.foldl (fun (sr : ℕ × ℕ) p => let k := l.count p; (sr.1 * p ^ (k / q), sr.2 * p ^ (k % q))) (1, 1)
  let t := natRoot q m
  if t ^ q = m then (s * t, r, 1) else (s, r, m)

/-- `n = s ^ q * r` with `r` free of `q`-th powers of small primes. -/
def powFree (q n : ℕ) : ℕ × ℕ := let (s, r, m) := powFree' q n; if s ^ q * (r * m) = n then (s, r * m) else (1, n)

theorem powFree_spec (q n : ℕ) : (powFree q n).1 ^ q * (powFree q n).2 = n := by
  unfold powFree; dsimp only; split_ifs with h; exacts [h, by simp]

/-- `n` as a product of small primes and at most one rest, or its square root twice. -/
def factorList (n : ℕ) : List ℕ :=
  let r := smallFactors n
  let s := Nat.sqrt r.2
  let l := if r.2 ≤ 1 then r.1 else r.1 ++ if s * s = r.2 then [s, s] else [r.2]
  if l.prod = n then l else [n]

theorem prod_factorList (n : ℕ) : (factorList n).prod = n := by
  unfold factorList; dsimp only; split_ifs with h h1 <;> first | assumption | simp

theorem ne_zero_of_mem_factorList {n p : ℕ} (h : n ≠ 0) (hp : p ∈ factorList n) : p ≠ 0 := by
  rintro rfl
  exact h ((prod_factorList n).symm.trans (List.prod_eq_zero hp))

/-- `n` as a product of powers of numbers in `B`, the rest by `factorList`. -/
def factorOver (B : List ℕ) (n : ℕ) : List ℕ :=
  let r := B.foldl (fun (r : List ℕ × ℕ) b => out b 60 r.1 r.2) ([], n)
  let l := r.1.reverse ++ if r.2 = 1 then [] else factorList r.2
  if l.prod = n then l else [n]
where
  out (b : ℕ) : ℕ → List ℕ → ℕ → List ℕ × ℕ
    | 0, l, m => (l, m)
    | f + 1, l, m => if 1 < b ∧ 0 < m ∧ m % b = 0 then out b f (b :: l) (m / b) else (l, m)

theorem prod_factorOver (B : List ℕ) (n : ℕ) : (factorOver B n).prod = n := by
  unfold factorOver; dsimp only; split_ifs <;> first | assumption | simp

theorem ne_zero_of_mem_factorOver {B : List ℕ} {n p : ℕ} (h : n ≠ 0) (hp : p ∈ factorOver B n) : p ≠ 0 := by
  rintro rfl
  exact h ((prod_factorOver B n).symm.trans (List.prod_eq_zero hp))

/-- Products of the primes that occur with equal exponents in all numbers of `l`; those of two primes or more. A root of such a
product is one atom instead of one for each prime. -/
def groups (l : List ℕ) : List ℕ :=
  let fs := l.dedup.map factorList
  let ps := fs.flatten.dedup
  let sig (p : ℕ) : List ℕ := fs.map fun f => f.count p
  ((ps.map sig).dedup.map fun s => (ps.filter fun p => sig p = s)).filterMap fun g => if g.length < 2 then none else some g.prod

def ins (t : ℚ × ℕ) : MQ → MQ
  | [] => if t.1 = 0 then [] else [t]
  | s :: ss =>
    if t.2 < s.2 then (if t.1 = 0 then s :: ss else t :: s :: ss)
    else if t.2 = s.2 then (if t.1 + s.1 = 0 then ss else (t.1 + s.1, s.2) :: ss)
    else s :: ins t ss

def add (a b : MQ) : MQ := a.foldr ins b
def neg (a : MQ) : MQ := a.map fun t => (-t.1, t.2)
def sub (a b : MQ) : MQ := add a (neg b)

/-- `√r √s = g √(r s / g²)`, `g = gcd r s`, for squarefree `r`, `s`. -/
def mulT (s t : ℚ × ℕ) : ℚ × ℕ :=
  let g := Nat.gcd s.2 t.2
  (s.1 * t.1 * g, s.2 / g * (t.2 / g))

def mul (a b : MQ) : MQ := a.foldr (fun s acc => b.foldr (fun t acc => ins (mulT s t) acc) acc) []

/-- The conjugate that changes the sign of `√p`. -/
def conj (p : ℕ) (a : MQ) : MQ := a.map fun t => if p ∣ t.2 then (-t.1, t.2) else t

/-- Inverse: multiply by conjugates until the denominator is rational. -/
def invAux : ℕ → MQ → MQ → MQ
  | 0, _, _ => []
  | n + 1, num, den =>
    match den with
    | [] => []
    | [(q, 1)] => num.map fun t => (t.1 / q, t.2)
    | _ => match (den.find? (fun t => t.2 ≠ 1)).map (fun t => ((factorList t.2).head?.getD t.2)) with
      | none => []
      | some p => let c := conj p den; invAux n (mul num c) (mul den c)

def inv (a : MQ) : MQ := invAux 16 one a

/-- Bounds, from 60 bits of each square root. -/
def iv : MQ → ℚ × ℚ
  | [] => (0, 0)
  | t :: a =>
    let I := iv a
    let lo : ℚ := Nat.sqrt (t.2 * 4 ^ 60) / 2 ^ 60
    let hi : ℚ := (Nat.sqrt (t.2 * 4 ^ 60) + 1) / 2 ^ 60
    if 0 ≤ t.1 then (I.1 + t.1 * lo, I.2 + t.1 * hi) else (I.1 + t.1 * hi, I.2 + t.1 * lo)

/-- The sign (`0` when the bounds do not decide). -/
def sign (a : MQ) : Int := if 0 < (iv a).1 then 1 else if (iv a).2 < 0 then -1 else 0

/-- A square root in the field of all `√p`, positive. -/
def sqrt? : ℕ → MQ → Option MQ
  | 0, _ => none
  | n + 1, a =>
    let ps := a.flatMap fun t => factorList t.2
    match ps with
    | [] => match a with
      | [] => some []
      | t :: _ => if t.1 < 0 then none else
        let (s, r, m) := powFree' 2 (t.1.num.natAbs * t.1.den)
        if m = 1 then some [((s : ℚ) / t.1.den, r)] else none
    | p₀ :: ps =>
      let p := ps.foldl max p₀
      let x := a.filter fun t => ¬ p ∣ t.2
      let y : MQ := (a.filter fun t => p ∣ t.2).map fun t => (t.1, t.2 / p)
      let half : ℚ := 1 / 2
      match sqrt? n (sub (mul x x) (mul (ofRat p) (mul y y))) with
      | none => none
      | some m =>
        let try_ (m : MQ) : Option MQ := match sqrt? n (mul (ofRat half) (add x m)) with
          | none | some [] => none
          | some s =>
            let r := add s (mul (mul (ofRat half) (mul y (inv s))) [(1, p)])
            if mul r r = a then (if sign r < 0 then some (neg r) else some r) else none
        match try_ m with
        | some r => some r
        | none => try_ (neg m)

end MQ

end AntiderivCheck
