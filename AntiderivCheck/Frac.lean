import Mathlib.Data.List.DropRight
import Mathlib.Data.List.Sort
import AntiderivCheck.Poly

/-!
# Fractions of polynomials in atoms

Sorted sparse polynomials (`Poly`), exact division, a recursive gcd, and fractions in lowest terms. The values of sums,
products and normal forms are proved here; the results of division and gcd are checked where they are used, or not
trusted at all (the real-form stage).
-/

namespace AntiderivCheck

/-- Monomials in decreasing lexicographic order, the last atom first. -/
def monoLt (a b : Mono) : Bool :=
  if a.length ≠ b.length then a.length < b.length else
    (a.reverse.zip b.reverse).foldr (fun p acc => if p.1 < p.2 then true else if p.2 < p.1 then false else acc) false

namespace PP

/-- Merge two sorted term lists. -/
def merge : ℕ → Poly → Poly → Poly
  | 0, a, b => a ++ b
  | _, [], b => b
  | _, a, [] => a
  | n + 1, s :: a, t :: b =>
    if s.2 = t.2 then (if s.1 + t.1 = 0 then merge n a b else (s.1 + t.1, s.2) :: merge n a b)
    else if monoLt t.2 s.2 then s :: merge n a (t :: b)
    else t :: merge n (s :: a) b

def add (a b : Poly) : Poly := merge (a.length + b.length + 1) a b

/-- Sort and collect by repeated merging. -/
def nz (p : Poly) : Poly :=
  let rec go : ℕ → List Poly → Poly
    | 0, l => l.foldr add []
    | _, [] => []
    | _, [a] => a
    | n + 1, l => go n (pairs l)
  go 40 (p.filterMap fun t => if t.1 = 0 then none else some [(t.1, Mono.trim t.2)])
where
  pairs : List Poly → List Poly
    | a :: b :: l => add a b :: pairs l
    | l => l

def one : Poly := [(1, [])]
def neg (p : Poly) : Poly := p.map fun t => (-t.1, t.2)
def sub (a b : Poly) : Poly := add a (neg b)
def smul (c : ℚ) (p : Poly) : Poly := if c = 0 then [] else p.map fun t => (c * t.1, t.2)
/-- The product: each term of the shorter factor gives a sorted row, and the rows are merged. -/
def mul (a b : Poly) : Poly := if a.length ≤ b.length then rows a b else rows b a
where
  rows (a b : Poly) : Poly := nz.go 40 (a.map fun s => b.map fun t => (s.1 * t.1, Mono.mul s.2 t.2))
def pow (a : Poly) : ℕ → Poly
  | 0 => one
  | n + 1 => mul (pow a n) a
def ofRat (q : ℚ) : Poly := if q = 0 then [] else [(q, [])]

/-- The constant value of a polynomial, if it is one. -/
def rat? : Poly → Option ℚ
  | [] => some 0
  | [(q, [])] => some q
  | _ => none

/-- Largest atom index that occurs, plus one. -/
def nvars (p : Poly) : ℕ := p.foldl (fun a t => max a t.2.length) 0
/-- The atoms that occur. -/
def vars (p : Poly) : List ℕ := (List.range (nvars p)).filter fun i => p.any fun t => t.2.getD i 0 ≠ 0

def monoDiv : Mono → Mono → Option Mono
  | m, [] => some m
  | [], k :: ks => if k = 0 then monoDiv [] ks else none
  | m :: ms, k :: ks => if k ≤ m then (monoDiv ms ks).map ((m - k) :: ·) else none

/-- Exact division; `none` if it does not go. -/
def divAux (d : Poly) (lt : ℚ × Mono) : ℕ → Poly → Poly → Option Poly
  | 0, _, _ => none
  | n + 1, quo, r => match r with
    | [] => some (nz quo)
    | t :: _ => match monoDiv t.2 lt.2 with
      | none => none
      | some m =>
        let q : ℚ × Mono := (t.1 / lt.1, m)
        divAux d lt n (q :: quo) (sub r (nz (d.map fun s => (q.1 * s.1, Mono.mul m s.2))))

def div? (p d : Poly) : Option Poly := match d with
  | [] => none
  | lt :: _ => divAux d lt 400 [] p

/-- A positive rational `c` with `p / c` integer and primitive (`1` for `0`). -/
def content (p : Poly) : ℚ :=
  let l := p.foldl (fun a t => Nat.lcm a t.1.den) 1
  let g := p.foldl (fun a t => Nat.gcd a (t.1 * (l : ℚ)).num.natAbs) 0
  if g = 0 ∨ l = 0 then 1 else (g : ℚ) / l

theorem content_pos (p : Poly) : 0 < content p := by
  unfold content
  simp only
  split_ifs with h
  · exact one_pos
  · push Not at h
    exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h.1) (by exact_mod_cast Nat.pos_of_ne_zero h.2)

/-- Largest monomial dividing `p`. -/
def monoContent (p : Poly) : Mono :=
  Mono.trim ((List.range (nvars p)).map fun i => p.foldl (fun a t => min a (t.2.getD i 0)) 1000000)

/-- Coefficients in atom `i`, lowest first. -/
def coeffs (i : ℕ) (p : Poly) : List Poly :=
  let d := p.foldl (fun a t => max a (t.2.getD i 0)) 0
  (List.range (d + 1)).map fun k => nz (p.filterMap fun t => if t.2.getD i 0 = k then some (t.1, t.2.set i 0) else none)

def ofCoeffs (i : ℕ) (l : List Poly) : Poly :=
  nz ((l.zipIdx).flatMap fun ck => ck.1.map fun t =>
    (t.1, Mono.mul t.2 (if ck.2 = 0 then [] else List.replicate i 0 ++ [ck.2])))

/-- Pseudo-remainder of coefficient lists. -/
def prem (b : List Poly) (lb : Poly) : ℕ → List Poly → List Poly
  | 0, a => a
  | n + 1, a =>
    if a.length < b.length then a else
      let la := a.getLast?.getD []
      let sh := a.length - b.length
      let a' := (a.map (mul lb)).zipIdx.map fun ck => if ck.2 < sh then ck.1 else sub ck.1 (mul la (b.getD (ck.2 - sh) []))
      prem b lb n (List.rdropWhile (· = []) a'.dropLast)

/-! ### Images modulo a prime

The degree of a gcd in one atom is read off at a random point for the other atoms, modulo a prime. Most gcds that are asked for are
`1`, and this shows it without a remainder sequence. -/

def prime : ℕ := 2147483647

def powMod (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powMod x e * x % prime

/-- A point for the atoms. -/
def point (j : ℕ) : ℕ := ((j + 3) ^ 5 * 48271 + (j + 1) * 16807 + 91) % prime

/-- The value of a monomial at the point, atom `i` left out; `j` is the number of the first atom. -/
def monoMod (i : ℕ) : ℕ → Mono → ℕ
  | _, [] => 1
  | j, e :: m => if j = i ∨ e = 0 then monoMod i (j + 1) m else powMod (point j) e * monoMod i (j + 1) m % prime

def degree (i : ℕ) (p : Poly) : ℕ := p.foldl (fun a t => max a (t.2.getD i 0)) 0

/-- `p` as a polynomial in atom `i` modulo the prime, highest coefficient first. -/
def image (i : ℕ) (p : Poly) : List ℕ :=
  let l := p.foldl (fun a t => Nat.lcm a t.1.den) 1
  let v := p.foldl (fun (v : List ℕ) t =>
    let c := ((t.1.num * (l / t.1.den : ℕ)) % (prime : ℤ)).toNat * monoMod i 0 t.2 % prime
    v.modify (t.2.getD i 0) fun a => (a + c) % prime) (List.replicate (degree i p + 1) 0)
  v.reverse.dropWhile (· = 0)

/-- Remainder up to a factor, highest coefficients first. -/
def remMod (b : List ℕ) (lb : ℕ) : ℕ → List ℕ → List ℕ
  | 0, a => a
  | n + 1, a => if a.length < b.length then a else match a with
    | [] => []
    | la :: _ =>
      let k := prime - la
      let a' := List.zipWithAll (fun x y => ((x.getD 0) * lb + (y.getD 0) * k) % prime) a b
      remMod b lb n (a'.dropWhile (· = 0))

def degGcdMod : ℕ → List ℕ → List ℕ → ℕ
  | 0, a, _ => a.length - 1
  | n + 1, a, b => match b with
    | [] => a.length - 1
    | [_] => 0
    | lb :: _ => degGcdMod n b (remMod b lb (a.length + 1) a)

/-- The degree in atom `i` of the gcd of `a` and `b`, with high probability. -/
def degGcd (i : ℕ) (a b : Poly) : ℕ := let u := image i a; let v := image i b; degGcdMod (u.length + v.length) u v

/-- The coefficients of `p` as a polynomial in the atoms outside `S`. -/
def split (S : List ℕ) (p : Poly) : List Poly :=
  let l := p.map fun t => (t.2.zipIdx.map fun ei => if ei.2 ∈ S then 0 else ei.1, t.1, t.2.zipIdx.map fun ei => if ei.2 ∈ S then ei.1 else 0)
  let l := l.map fun t => (Mono.trim t.1, t.2)
  ((l.map (·.1)).dedup.map fun m => nz (l.filterMap fun t => if t.1 = m then some t.2 else none)).filter (· ≠ [])

/-! ### The gcd from one value

At a point of large integers, the gcd of the values of two polynomials is the value of their gcd, up to a small factor, and the polynomial is read off from the digits.
The result is tested at another point; it is a suggestion, as every gcd here. -/

/-- The integer point `ξ, ξ^(d₀ + 1), ξ^((d₀ + 1)(d₁ + 1)), …` for a gcd of degree `dᵢ` in atom `i`; an atom that is not in the gcd gets another number. -/
def digitPoint (ξ : ℕ) (d : List ℕ) : List ℕ :=
  (d.foldl (fun (r : List ℕ × ℕ) d => ((if d = 0 then ξ % (1009 + 97 * r.1.length) + 211 else r.2) :: r.1, r.2 ^ (d + 1))) ([], ξ)).1.reverse

/-- The value of a polynomial with integer coefficients at a point, by Horner's rule in the last atom: the terms are sorted. -/
def valueAt (x : List ℕ) (p : Poly) : ℤ :=
  let pows := p.foldl (fun (m : List ℕ) t => List.zipWithAll (fun a b => max (a.getD 0) (b.getD 0)) m t.2) []
  let tab := (x.zip pows).map fun xm => ((List.range xm.2).foldl (fun (l : Array ℕ) _ => l.push (l.back! * xm.1)) #[1])
  p.foldl (fun s t => s + t.1.num * ((tab.zip t.2).foldl (fun m e => if e.2 = 0 then m else m * e.1[e.2]!) 1 : ℕ)) 0

/-- The polynomial with the value `v` at the point: the digits of `v` for the base `ξ`, between `-ξ/2` and `ξ/2`. The digits of `v + Σ (ξ/2) ξ^i` are not negative;
they are read off by halves, and a half of zeros is left out at once. -/
def ofDigits (ξ : ℕ) (d : List ℕ) (v : ℕ) : Poly :=
  let mono (k : ℕ) : Mono := Mono.trim (d.foldl (fun (r : List ℕ × ℕ) d => (r.2 % (d + 1) :: r.1, r.2 / (d + 1))) ([], k)).1.reverse
  let levels := Nat.log2 (d.foldl (fun n d => n * (d + 1)) 1) + 1
  -- `(2^i, ξ^(2^i), the zero polynomial with 2^(i + 1) digits)`, the largest first
  let tab := (List.range levels).foldl (fun (r : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) _ =>
    let (n, q, z) := r.2
    let z' := z * (q + 1)
    ((n, q, z') :: r.1, 2 * n, q * q, z')) ([], 1, ξ, ξ / 2)
  let rec go : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Poly → Poly
    | [], k, w, p => if w = ξ / 2 then p else (((w : ℤ) - (ξ / 2 : ℕ) : ℤ), mono k) :: p
    | (n, q, z) :: t, k, w, p => if w = z then p else go t (k + n) (w / q) (go t k (w % q) p)
  go tab.1 0 (v + tab.2.2.2) []

/-- The gcd of two polynomials with integer coefficients that has degree `dᵢ` in atom `i`, if it is found. -/
def gcdValue (d : List ℕ) (a b : Poly) : Option Poly :=
  let size (p : Poly) : ℕ := p.foldl (fun m t => max m t.1.num.natAbs) 0
  let bits := Nat.log2 (min (size a) (size b)) + 24
  let digits := d.foldl (fun n d => n * (d + 1)) 1
  if digits * bits > 40000 then none else
  [2 ^ bits + 1155, 3 * 2 ^ (bits + 3) + 5005].findSome? fun ξ =>
    let x := digitPoint ξ d
    let v := Int.gcd (valueAt x a) (valueAt x b)
    if v = 0 ∨ Nat.log2 v > (digits + 1) * (bits + 5) then none else
    let g := ofDigits ξ d v
    let g := smul (1 / content g) g
    let y := x.zipIdx.map fun e => 1000003 + 7919 * e.2 * e.2 + 104729 * e.2
    let w := valueAt y g
    if w ≠ 0 ∧ valueAt y a % w = 0 ∧ valueAt y b % w = 0 then some g else none

/-- A reduced basis of the space spanned by the vectors: for each pivot the vector that is `1` there and `0` at the other pivots. It stops at full rank. -/
def basis (n : ℕ) (l : List (List ℚ)) : List (ℕ × List ℚ) :=
  let sub (c : ℚ) (r u : List ℚ) : List ℚ := if c = 0 then u else List.zipWith (fun x y => x - c * y) u r
  l.foldl (fun B u =>
    if B.length = n then B else
    let u := B.foldl (fun u r => sub (u.getD r.1 0) r.2 u) u
    match (List.range n).find? (u.getD · 0 ≠ 0) with
    | none => B
    | some i =>
      let u := u.map (· / u.getD i 1)
      (i, u) :: B.map fun r => (r.1, sub (r.2.getD i 0) u r.2)) []

/-- For two polynomials without a monomial factor: the same gcd problem in fewer atoms and smaller powers, with the way back. An atom goes if its power in
every monomial is a fixed combination of the other powers plus a constant, as in homogeneous polynomials; then `a^k` is replaced by `a` if all powers of `a`
are multiples of `k`. `none` if nothing changes. -/
def shape (a b : Poly) : Option (Poly × Poly × (Poly → Option Poly)) :=
  let n := max (nvars a) (nvars b)
  let vec (m : Mono) : List ℚ := (List.range n).map fun i => (m.getD i 0 : ℚ)
  let diffs (p : Poly) : List (List ℚ) := match p with
    | [] => []
    | t :: p => p.map fun s => List.zipWith (· - ·) (vec s.2) (vec t.2)
  let B := basis n (diffs a ++ diffs b)
  let ks := (List.range n).map fun i => if B.any (·.1 = i) then (a ++ b).foldl (fun k t => Nat.gcd k (t.2.getD i 0)) 0 else 0
  if ks.zipIdx.all fun k => k.1 = 1 ∨ k.1 = 0 ∧ (a ++ b).all (·.2.getD k.2 0 = 0) then none else
  let red (p : Poly) : Poly := p.map fun t => (t.1, Mono.trim ((List.range n).map fun i => t.2.getD i 0 / ks.getD i 0))
  let back (g : Poly) : Option Poly :=
    let up := g.map fun t => (t.1, (List.range n).map fun i => (B.map fun r => (t.2.getD r.1 0 * ks.getD r.1 0 : ℚ) * r.2.getD i 0).sum)
    let low := (List.range n).map fun i => (up.map (·.2.getD i 0)).foldl min ((up.head?.map (·.2.getD i 0)).getD 0)
    let up := up.map fun t => (t.1, List.zipWith (· - ·) t.2 low)
    if up.all fun t => t.2.all (·.den = 1) then some (up.map fun t => (t.1, Mono.trim (t.2.map (·.num.toNat)))) else none
  some (nz (red a), nz (red b), back)

/-- Greatest common divisor up to a rational factor; `[(1, [])]` if the fuel or the size limit is reached (then a fraction is
only less reduced). Powers of the atoms are taken out first, and then the gcd is read off from one value (`gcdValue`). If that fails, the atoms that do not occur
in the gcd, by the images above, are split off; the rest is a primitive pseudo-remainder sequence that stops at the known degree. -/
def gcd : ℕ → Poly → Poly → Poly
  | 0, _, _ => one
  | n + 1, a, b =>
    if a = [] then b else if b = [] then a else if a = b then a else
    let ma := monoContent a
    let mb := monoContent b
    let m : Poly := [(1, Mono.trim (List.zipWith min ma mb))]
    if a.length = 1 ∨ b.length = 1 then m else
    if ma ≠ [] ∨ mb ≠ [] then
      let over (p : Poly) (m : Mono) : Poly := if m = [] then p else p.map fun t => (t.1, Mono.trim ((monoDiv t.2 m).getD t.2))
      mul m (gcd n (over a ma) (over b mb)) else
    match (shape a b).bind fun s => s.2.2 (gcd n s.1 s.2.1) with
    | some g => nz (mul m g)
    | none =>
    let va := vars a
    let vb := vars b
    let S := (va.filter (· ∈ vb)).filterMap fun i => let d := degGcd i a b; if d = 0 then none else some (i, d)
    let gcds (l : List Poly) : Poly := l.foldl (fun g c => if g = one then one else
      let h := gcd n g c; if (rat? h).isSome then (if h = [] then [] else one) else h) []
    if S = [] then one else
    let atoms := S.map (·.1)
    let ds := (List.range (max (nvars a) (nvars b))).map fun i => ((S.find? (·.1 = i)).map (·.2)).getD 0
    match gcdValue ds (smul (1 / content a) a) (smul (1 / content b) b) with
    | some g => g
    | none =>
    if va.any (· ∉ atoms) ∨ vb.any (· ∉ atoms) then
      gcds ((split atoms a ++ split atoms b).insertionSort fun p q => p.length ≤ q.length) else
    if a.length > 200 ∨ b.length > 200 then one else
    -- the atom with the shortest sequence
    let steps (s : ℕ × ℕ) : ℕ := min (degree s.1 a) (degree s.1 b) - s.2
    match S.foldl (fun (m : Option (ℕ × ℕ)) s => match m with
        | some m => if steps m < steps s then some m else some s
        | none => some s) none with
    | none => one
    | some (i, d) =>
      let ca := coeffs i a
      let cb := coeffs i b
      let prim (l : List Poly) : List Poly × Poly := let k := gcds l; (l.map fun c => (div? c k).getD c, k)
      let (pa, ka) := prim ca
      let (pb, kb) := prim cb
      let rec loop : ℕ → List Poly → List Poly → List Poly
        | 0, _, _ => [one]
        | m + 1, u, v =>
          if v = [] ∨ u.length = d + 1 then u else if v.length = d + 1 then v else if v.length = 1 then [one] else
            loop m v (prim (prem v (v.getLast?.getD []) (u.length + 1) u)).1
      let g := if pa.length < pb.length then loop 40 pb pa else loop 40 pa pb
      mul (gcd n ka kb) (ofCoeffs i g)

/-! Values -/

variable {K : Type*} [Field K] [CharZero K]

theorem eval_merge (v : ℕ → K) : ∀ (n : ℕ) (a b : Poly), Poly.eval v (merge n a b) = Poly.eval v a + Poly.eval v b
  | 0, a, b => by simp [merge, Poly.eval_append]
  | n + 1, [], b => by simp [merge]
  | n + 1, s :: a, [] => by simp [merge]
  | n + 1, s :: a, t :: b => by
    simp only [merge]
    split_ifs with h1 h2 h3
    · rw [eval_merge v n, Poly.eval_cons, Poly.eval_cons, h1]
      have : (s.1 : K) = -t.1 := by exact_mod_cast eq_neg_of_add_eq_zero_left h2
      rw [this]; ring
    · simp only [Poly.eval_cons, eval_merge v n, h1]; push_cast; ring
    · simp only [Poly.eval_cons, eval_merge v n]; ring
    · simp only [Poly.eval_cons, eval_merge v n]; ring

theorem eval_add (v : ℕ → K) (a b : Poly) : Poly.eval v (add a b) = Poly.eval v a + Poly.eval v b := eval_merge v _ a b

theorem eval_pairs (v : ℕ → K) : ∀ l : List Poly, ((nz.pairs l).map (Poly.eval v)).sum = (l.map (Poly.eval v)).sum
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by simp only [nz.pairs, List.map_cons, List.sum_cons, eval_add, eval_pairs v l]; ring

theorem eval_go (v : ℕ → K) : ∀ (n : ℕ) (l : List Poly), Poly.eval v (nz.go n l) = (l.map (Poly.eval v)).sum
  | 0, l => by
    simp only [nz.go]
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.foldr_cons, eval_add, ih, List.map_cons, List.sum_cons]
  | n + 1, [] => by simp [nz.go]
  | n + 1, [a] => by simp [nz.go]
  | n + 1, a :: b :: l => by rw [nz.go, eval_go v n, eval_pairs] <;> simp

theorem eval_nz (v : ℕ → K) (p : Poly) : Poly.eval v (nz p) = Poly.eval v p := by
  rw [nz, eval_go]
  induction p with
  | nil => simp
  | cons t p ih =>
    by_cases h : t.1 = 0
    · simp only [List.filterMap_cons, h, ite_true, ih, Poly.eval_cons]; simp
    · simp only [List.filterMap_cons, h, ite_false, List.map_cons, List.sum_cons, ih, Poly.eval_cons, Mono.eval_trim]
      simp

theorem eval_mul (v : ℕ → K) (a b : Poly) : Poly.eval v (mul a b) = Poly.eval v a * Poly.eval v b := by
  have key : ∀ a b : Poly, Poly.eval v (mul.rows a b) = Poly.eval v a * Poly.eval v b := by
    intro a b
    rw [mul.rows, eval_go, List.map_map]
    induction a with
    | nil => simp
    | cons s a ih =>
      rw [List.map_cons, List.sum_cons, ih, Poly.eval_cons, add_mul, Function.comp_apply, Poly.eval_map_mul]
  unfold mul
  split_ifs
  · exact key a b
  · rw [key b a, mul_comm]

omit [CharZero K] in
theorem eval_one (v : ℕ → K) : Poly.eval v one = 1 := by simp [one, Mono.eval]

omit [CharZero K] in
theorem eval_ofRat (v : ℕ → K) (c : ℚ) : Poly.eval v (ofRat c) = c := by
  unfold ofRat
  split_ifs with h
  · simp [h]
  · simp [Mono.eval]

omit [CharZero K] in
theorem eval_neg (v : ℕ → K) (p : Poly) : Poly.eval v (neg p) = -Poly.eval v p := Poly.eval_neg p v

theorem eval_sub (v : ℕ → K) (a b : Poly) : Poly.eval v (sub a b) = Poly.eval v a - Poly.eval v b := by
  rw [sub, eval_add, eval_neg]; ring

theorem eval_pow (v : ℕ → K) (p : Poly) (n : ℕ) : Poly.eval v (pow p n) = Poly.eval v p ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact eval_one v
  | succ n ih => rw [pow, eval_mul, ih, pow_succ]

theorem mem_smul {c : ℚ} {p : Poly} {t : ℚ × Mono} (h : t ∈ smul c p) : ∃ s ∈ p, s.2 = t.2 := by
  unfold smul at h
  split_ifs at h
  · simp at h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    exact ⟨s, hs, rfl⟩

theorem eval_smul (v : ℕ → K) (c : ℚ) (p : Poly) : Poly.eval v (smul c p) = c * Poly.eval v p := by
  unfold smul
  split_ifs with h
  · simp [h]
  · induction p with
    | nil => simp
    | cons t p ih => simp only [List.map_cons, Poly.eval_cons, ih]; push_cast; ring

theorem eval_divAux {d : Poly} {lt : ℚ × Mono} (v : ℕ → K) : ∀ {n : ℕ} {q r p : Poly}, divAux d lt n q r = some p →
    Poly.eval v p * Poly.eval v d = Poly.eval v q * Poly.eval v d + Poly.eval v r
  | 0, _, _, _, h => by simp [divAux] at h
  | n + 1, q, [], p, h => by
    simp only [divAux, Option.some.injEq] at h
    rw [← h, eval_nz, Poly.eval_nil, add_zero]
  | n + 1, q, t :: r, p, h => by
    simp only [divAux] at h
    split at h
    · cases h
    · next m _ =>
      rw [eval_divAux v h, eval_sub, eval_nz, Poly.eval_map_mul (t.1 / lt.1, m), Poly.eval_cons]
      ring

/-- Exact division is exact. -/
theorem eval_div? {p d q : Poly} (h : div? p d = some q) (v : ℕ → K) : Poly.eval v p = Poly.eval v q * Poly.eval v d := by
  unfold div? at h
  split at h
  · cases h
  · rw [eval_divAux v h]; simp

end PP

/-- A fraction `n / d`. -/
abbrev Frac := Poly × Poly

namespace Frac

variable {K : Type*} [Field K] [CharZero K]

/-- Lowest terms; the denominator is integer, primitive, with positive leading coefficient. -/
def mk (n d : Poly) : Frac :=
  if n = [] then ([], PP.one) else
  let g := PP.gcd 30 n d
  let (n, d) := match (if g = PP.one then none else (PP.div? n g).bind fun n => (PP.div? d g).map (n, ·)) with
    | some q => q
    | none => (n, d)
  let c := PP.content d * (if (d.head?.map (·.1)).getD 1 < 0 then -1 else 1)
  (PP.smul (1 / c) n, PP.smul (1 / c) d)

/-- Lowest terms have the same value. -/
theorem mk_spec {n d : Poly} {v : ℕ → K} (hd : Poly.eval v d ≠ 0) :
    Poly.eval v (mk n d).2 ≠ 0 ∧ Poly.eval v (mk n d).1 / Poly.eval v (mk n d).2 = Poly.eval v n / Poly.eval v d := by
  have key : ∀ (n' d' : Poly) (s : ℚ), s ≠ 0 → Poly.eval v d' ≠ 0 → Poly.eval v n' / Poly.eval v d' = Poly.eval v n / Poly.eval v d →
      Poly.eval v (PP.smul (1 / (PP.content d' * s)) d') ≠ 0 ∧
      Poly.eval v (PP.smul (1 / (PP.content d' * s)) n') / Poly.eval v (PP.smul (1 / (PP.content d' * s)) d') =
        Poly.eval v n / Poly.eval v d := by
    intro n' d' s hs h h1
    have hc : ((1 / (PP.content d' * s) : ℚ) : K) ≠ 0 := by
      exact_mod_cast one_div_ne_zero (mul_ne_zero (PP.content_pos d').ne' hs)
    rw [PP.eval_smul, PP.eval_smul, mul_div_mul_left _ _ hc]
    exact ⟨mul_ne_zero hc h, h1⟩
  unfold mk
  split_ifs with h0
  · simp [h0, PP.eval_one]
  · simp only
    split
    · next q h =>
      obtain ⟨n', h1, d', h2, rfl⟩ : ∃ n', PP.div? n (PP.gcd 30 n d) = some n' ∧ ∃ d', PP.div? d (PP.gcd 30 n d) = some d' ∧ (n', d') = q := by
        split_ifs at h
        simpa [Option.bind_eq_some_iff] using h
      have e1 := PP.eval_div? h1 v
      have e2 := PP.eval_div? h2 v
      rw [e2] at hd
      have := mul_ne_zero_iff.1 hd
      exact key _ _ _ (by split_ifs <;> norm_num) this.1 (by rw [e1, e2, mul_div_mul_right _ _ this.2])
    · exact key _ _ _ (by split_ifs <;> norm_num) hd rfl

def ofPoly (p : Poly) : Frac := (p, PP.one)
def ofRat (q : ℚ) : Frac := (PP.ofRat q, PP.one)
def neg (a : Frac) : Frac := (PP.neg a.1, a.2)
def smul (c : ℚ) (a : Frac) : Frac := if c = 0 then ([], PP.one) else (PP.smul c a.1, a.2)
def rat? (a : Frac) : Option ℚ := if a.2 = PP.one then PP.rat? a.1 else none

end Frac

end AntiderivCheck
