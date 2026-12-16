import VerifiedRisch.R2Princ
import VerifiedRisch.R2ResCode

/-!
# The log part on a curve (milestone 2, step 6d): the code

For `ω = (G/D) dx` with simple finite poles only (`G` integral, `D ∈ K[x]` squarefree) and no
residue at infinity, Trager's method (thesis, ch. 5) finds the log part:

* the residues `r₁, …, r_m` are the distinct nonzero roots in `K` of `resPoly` (`cr`, a root finder over
  `K`);
* `qBasis` picks among them a basis `b₁, …, b_s` of the ℚ-span (`rn`: the rational relations
  among elements of `K`), and `qCoords` writes each `rᵢ = Σⱼ qᵢⱼ bⱼ`;
* the residue divisor is `Σᵢ rᵢ div(J_{rᵢ}) = Σⱼ (bⱼ / dⱼ) div(Iⱼ)` with `J_r = resIdeal`,
  `dⱼ` the common denominator of the `qᵢⱼ` and `Iⱼ = Πᵢ J_{rᵢ}^{dⱼ qᵢⱼ}`;
* `firstPrinc` looks for the least `k ≤ B` with `k div(Iⱼ)` principal: it tests `(Ō : Zⱼᵏ)`
  with `Zⱼ = Iⱼ⁻¹` (built with the signs swapped), an ideal cut out by orders along branches
  (`mem_idInv_iff`); a generator `uⱼ` gives the term `(bⱼ / (dⱼ k)) log uⱼ`.

`logPart` returns the terms, or `none` when some `Iⱼ` has no principal power up to `B` (then
either the bound is too small or the integral is not elementary; telling these apart is 6e).
A returned log part is meant to be checked by differentiation, so this file has no proofs.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α) (n : ℕ)

/-- `I^m` for an integer `m` (powers of `(Ō : I)` when `m < 0`). -/
def idZPow (T : List (List (Row α))) (I : Idl α) (m : ℤ) : Idl α :=
  if 0 ≤ m then idPow O n T I m.toNat else idPow O n T (idInv O n T I) m.natAbs

/-- `Πᵢ Iᵢ^{mᵢ}`. -/
def idProdZ (T : List (List (Row α))) (Is : List (Idl α)) (ms : List ℤ) : Idl α :=
  (Is.zip ms).foldl (fun acc p ↦ idMul O n T acc (idZPow O n T p.1 p.2)) (idOne O n)

variable (rn : ℕ → List (List α) → List (List ℚ))

/-- A ℚ-basis of the span of `rs` taken among the `rs` (greedily, after `b`). -/
def qBasis (b : List α) : List α → List α
  | [] => b
  | r :: rs => if (rn (b.length + 1) [b ++ [r]]).isEmpty then qBasis (b ++ [r]) rs else qBasis b rs

/-- The coordinates of `r` in the basis `b` (from a rational relation with a nonzero last
entry). -/
def qCoords (b : List α) (r : α) : List ℚ :=
  match (rn (b.length + 1) [b ++ [r]]).find? (fun v ↦ v.getD b.length 0 ≠ 0) with
  | some v => (List.range b.length).map fun j ↦ -(v.getD j 0) / v.getD b.length 0
  | none => b.map fun _ ↦ 0

/-- The common denominator of a list of rationals. -/
def denL (qs : List ℚ) : ℕ := qs.foldl (fun a q ↦ Nat.lcm a q.den) 1

/-- The least `k ≤ B` with `(Ō : Zᵏ)` principal, with a generator (`Z` is the inverse of the
divisor tested, so `(Ō : Zᵏ)` is cut out by orders: `mem_idInv_iff`). -/
def firstPrinc (fs : Row α) (oW oI : Ord α) (T : List (List (Row α))) (Z : Idl α) (B : ℕ) :
    Option (ℕ × GPoly α × Row α) :=
  (List.range B).findSome? fun k ↦
    match princGen O n fs oW oI (idInv O n T (idPow O n T Z (k + 1))) with
    | some (some g) => some (k + 1, g)
    | _ => none

/-- Drop repeated elements (by the zero test of the difference). -/
def dedupO (rs : List α) : List α :=
  rs.foldl (fun acc r ↦ if acc.any fun s ↦ O.isZero (O.add s (O.neg r)) then acc else acc ++ [r]) []

/-- The rational number `q` in `K`. -/
def qCast (q : ℚ) : α :=
  let a := O.natCast q.num.natAbs
  O.mul (if q.num < 0 then O.neg a else a) (O.inv (O.natCast q.den))

/-- A generator up to a constant factor: the gcd cancelled, the denominator and the first
nonzero numerator coefficient made monic. -/
def logNorm (u : GPoly α × Row α) : GPoly α × Row α :=
  let g := u.2.foldl (fun g p ↦ GPoly.gcd O g p) u.1
  let h := GPoly.trim O (GPoly.div O u.1 g)
  let c := u.2.map fun p ↦ GPoly.trim O (GPoly.div O p g)
  let lc := ((c.find? fun p ↦ !GPoly.isZero O p).getD [O.one]).getLastD O.one
  (GPoly.smul O (O.inv (h.getLastD O.one)) h, c.map (GPoly.smul O (O.inv lc)))

/-- **The log part**: a list of `(c, (h, g))` standing for `c log (g(θ)/h)`; `one` holds the
coordinates of `1` in the basis `w` (`oneW`). -/
def logPart (cr : List α → List α) (fs : Row α) (oW oI : Ord α) (T : List (List (Row α)))
    (D : GPoly α) (G : Row α) (one : Row α) (B : ℕ) : Option (List (α × GPoly α × Row α)) :=
  let rs := dedupO O ((cr (resPoly O n T D G)).filter fun r ↦ !O.isZero r)
  let Js := rs.map fun r ↦ resIdeal O n T D G r n one
  let bs := qBasis rn [] rs
  let qs := rs.map (qCoords rn bs)
  (List.range bs.length).mapM fun j ↦
    let col := qs.map fun q ↦ q.getD j 0
    let d := denL col
    let Z := idProdZ O n T Js (col.map fun q ↦ -(q * (d : ℚ)).num)
    (firstPrinc O n fs oW oI T Z B).map fun (k, g) ↦
      (O.mul (bs.getD j O.zero) (qCast O (1 / ((d * k : ℕ) : ℚ))), logNorm O g)

end VerifiedRisch.R2
