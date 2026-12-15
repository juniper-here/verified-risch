import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Defs

/-!
# Candidate roots in a number field, by p-adic lifting (untrusted)

For `K = ℚ[θ]/(f)` and `g ∈ K[x]`, `padicCands f g ok` guesses the roots of `g` in `K`. Nothing
here is proved: every candidate is checked exactly by the caller (`RootsFast.lean`), which also
finds any root missed here with RTB's complete method. The guesses are usually all the roots.

The method: find a prime `p` such that `f` has `n = deg f` distinct simple roots `tᵢ` modulo `p`
and every `gᵢ = g(tᵢ)` reduces well. A root `α = A(θ)` of `g` in `K` (`A ∈ ℚ[X]`, degree `< n`)
gives roots `A(tᵢ)` of the `gᵢ`. So lift the `tᵢ` and the roots of each `gᵢ` to `p^k` (Newton),
interpolate `A` through one root of each `gᵢ`, and read its coefficients as fractions (rational
reconstruction). `ok` tests a coordinate list exactly; the search stops once it has as many roots
as the fewest roots of a `gᵢ` modulo `p`.
-/

namespace PadicC

/-- `a mod m`, in `[0, m)`. -/
def md (a : ℤ) (m : ℕ) : ℤ := a % (m : ℤ)

/-- The inverse of `a` modulo `m`, if it exists. -/
def inv (a : ℤ) (m : ℕ) : Option ℤ :=
  let a' := (md a m).toNat
  if Nat.gcd a' m = 1 then some (md (Nat.gcdA a' m) m) else none

/-- A rational number modulo `m`. -/
def ratM (q : ℚ) (m : ℕ) : Option ℤ := (inv q.den m).map fun i ↦ md (q.num * i) m

/-- Horner evaluation modulo `m`. -/
def evM (cs : List ℤ) (x : ℤ) (m : ℕ) : ℤ := cs.foldr (fun c acc ↦ md (c + x * acc) m) 0

/-- The derivative's coefficients. -/
def dcoef (cs : List ℤ) : List ℤ := (cs.zipIdx.drop 1).map fun (c, i) ↦ c * i

/-- Integer coefficients for a rational polynomial (clear denominators). -/
def toZ (l : List ℚ) : List ℤ :=
  let d : ℕ := l.foldr (fun q acc ↦ Nat.lcm q.den acc) 1
  l.map fun q ↦ (q * (d : ℚ)).num

/-- Drop trailing zeros modulo `m`. -/
def trimM (cs : List ℤ) (m : ℕ) : List ℤ :=
  (((cs.map fun c ↦ md c m).reverse).dropWhile (· == 0)).reverse

/-- The simple roots modulo the prime `p`, or `none` if a root is multiple. -/
def simpleRoots (cs : List ℤ) (p : ℕ) : Option (List ℤ) :=
  let rs := ((List.range p).map fun t : ℕ ↦ (t : ℤ)).filter fun t ↦ evM cs t p == 0
  if rs.all fun t ↦ evM (dcoef cs) t p != 0 then some rs else none

/-- Newton's iteration modulo `m`, `it` times. -/
def newton (cs : List ℤ) (m : ℕ) : ℕ → ℤ → ℤ
  | 0, t => t
  | it + 1, t =>
    match inv (evM (dcoef cs) t m) m with
    | none => t
    | some i => newton cs m it (md (t - evM cs t m * i) m)

/-- Polynomial product modulo `m`. -/
def mulM (a b : List ℤ) (m : ℕ) : List ℤ :=
  a.zipIdx.foldr (fun (c, i) acc ↦
    let s := List.replicate i 0 ++ b.map fun x ↦ md (c * x) m
    (List.range (max acc.length s.length)).map fun j ↦ md (acc.getD j 0 + s.getD j 0) m) []

/-- The interpolant modulo `m` through `(tᵢ, rᵢ)` (the `tᵢ` distinct modulo `p`). -/
def interp (ts rs : List ℤ) (m : ℕ) : Option (List ℤ) :=
  let n := ts.length
  (List.range n).foldr (fun i acc ↦ acc.bind fun acc ↦
    let ti := ts.getD i 0
    let others := (List.range n).filter (· ≠ i)
    let num := others.foldr (fun j p ↦ mulM p [md (-ts.getD j 0) m, 1] m) [1]
    let den := others.foldr (fun j d ↦ md (d * (ti - ts.getD j 0)) m) 1
    (inv den m).map fun di ↦
      let c := md (rs.getD i 0 * di) m
      (List.range n).map fun j ↦ md (acc.getD j 0 + c * num.getD j 0) m)
    (some (List.replicate n 0))

/-- The extended Euclidean steps of rational reconstruction. -/
def reconGo (B : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → Option ℚ
  | 0, _, _, _, _ => none
  | fuel + 1, r0, s0, r1, s1 =>
    if r1 ≤ B then
      if s1 ≠ 0 ∧ s1.natAbs ≤ B then some ((r1 : ℚ) / s1) else none
    else
      let q := r0 / r1
      reconGo B fuel r1 s1 (r0 - q * r1) (s0 - q * s1)

/-- Rational reconstruction of `a` modulo `m`: `u / v` with `|u|, |v| ≤ √(m/2)`. -/
def recon (a : ℤ) (m : ℕ) : Option ℚ :=
  reconGo ((Nat.sqrt (m / 2) : ℕ) : ℤ) (4 * Nat.log2 m + 8) m 0 (md a m) 1

/-- A coordinate list for each choice of one root per embedding. -/
def fromChoices (ts : List ℤ) (m : ℕ) (choices : List (List ℤ)) : List (List ℚ) :=
  choices.filterMap fun rs ↦ (interp ts rs m).bind fun A ↦ A.mapM fun a ↦ recon a m

/-- Data at a good prime: the roots `tᵢ` of `f` and, for each, `gᵢ`'s coefficients (in ℤ, to be
reduced) and its roots modulo `p`. -/
structure Good where
  p : ℕ
  ts : List ℤ
  gs : List (List ℤ)

/-- Trial-division primality. -/
def isPr (p : ℕ) : Bool := 2 ≤ p && (List.range (Nat.sqrt p + 1)).all fun d ↦ d < 2 || p % d != 0

/-- `gᵢ` modulo `m`, from `g`'s coordinate lists and a root `t` of `f` modulo `m`. -/
def gAt (g : List (List ℚ)) (t : ℤ) (m : ℕ) : Option (List ℤ) :=
  g.mapM fun c ↦ (c.mapM fun q ↦ ratM q m).map fun cz ↦ evM cz t m

/-- Is `p` good for `f` and `g`? -/
def goodAt (f : List ℚ) (g : List (List ℚ)) (p : ℕ) : Option Good := do
  let F := toZ f
  guard (md (F.getLast?.getD 0) p != 0)
  let ts ← simpleRoots F p
  guard (ts.length + 1 == f.length)
  let gs ← ts.mapM fun t ↦ gAt g t p
  guard (gs.all fun gi ↦ (trimM gi p).length == g.length)
  some ⟨p, ts, gs⟩

/-- The first good prime below `bound`. -/
def findGood (f : List ℚ) (g : List (List ℚ)) (bound : ℕ) : Option Good :=
  ((List.range bound).filter fun p ↦ 5 ≤ p && isPr p).findSome? (goodAt f g)

/-- Candidates at precision `p^k`. -/
def candsAt (f : List ℚ) (g : List (List ℚ)) (G : Good) (k : ℕ) : Option (List (List ℚ)) := do
  let m := G.p ^ k
  let it := Nat.log2 k + 2
  let F := toZ f
  let ts := G.ts.map (newton F m it)
  let roots ← (ts.zip G.ts).mapM fun (t, t0) ↦ do
    let gi ← gAt g t m
    let r0 ← simpleRoots (gi.map fun c ↦ md c G.p) G.p
    some (r0.map (newton gi m it))
  guard ((roots.map List.length).prod ≤ 20000)
  some (fromChoices ts m roots.sections)

/-- Try the precisions in turn until `need` roots pass `ok`. -/
def tryPrec (f : List ℚ) (g : List (List ℚ)) (G : Good) (ok : List ℚ → Bool) (need : ℕ) :
    List ℕ → List (List ℚ)
  | [] => []
  | k :: ks =>
    let found := (((candsAt f g G k).getD []).filter ok).eraseDups
    if found.length ≥ need || ks.isEmpty then found else tryPrec f g G ok need ks

/-- **The candidates.** `ok` checks one exactly. -/
def padicCands (f : List ℚ) (g0 : List (List ℚ)) (ok : List ℚ → Bool) : List (List ℚ) :=
  let g := (g0.reverse.dropWhile fun c ↦ c.all (· == 0)).reverse
  match findGood f g 3000 with
  | none => []
  | some G =>
    let need := ((G.gs.mapM fun gi ↦ simpleRoots gi G.p).map fun l ↦
      (l.map List.length).foldr min g.length).getD 0
    if need = 0 then [] else
    let bits := Nat.log2 G.p + 1
    tryPrec f g G ok need ([64, 256, 1024, 4096].map fun b ↦ b / bits + 1)

end PadicC
