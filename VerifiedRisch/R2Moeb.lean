import VerifiedRisch.R2HermCode

/-!
# Moving infinity to a finite point, and the curve integrator (milestone 2): the code

Trager (thesis, ch. 5): with `x = a + 1/u` (`a` not a pole of the integrand), the places over
`x = ∞` become places over `u = 0`, and those over `u = ∞` lie over `x = a`, where `f dx` has no
pole. So on the new curve every pole of `f dx` is finite.

* `shiftP a p = p(x + a)`; `revAt a p = u^(deg p) p(a + 1/u)`;
* `moebCurve a fs`: `η = u^m Y` is integral over `K[u]`, root of a monic `F̃(u, η)`;
* `moebEl`: an element `f` (in the powers of `Y`) to `−f / u²` (in the powers of `η`), so that
  `f dx = −(f/u²) du`;
* `unMoebEl`: back, with `u = 1/(x − a)`, `η = Y/(x − a)^m`;
* `curveInt`: Hermite reduction, the log part and the test that nothing is left, on the new curve,
  mapped back; `curveCheck` checks the answer by differentiation on the original curve, and
  `curveCheckS` adds the tests that `curveCheckS_sound` needs (`R2CheckSpec`).

Constants only (`x′ = 1`, `K′ = 0`). No proofs yet.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α)

/-- `p(x + a)` (Horner). -/
def shiftP (a : α) (p : GPoly α) : GPoly α :=
  p.foldr (fun c q ↦ GPoly.add O [c] (GPoly.mul O q [a, O.one])) []

/-- `u^(deg p) p(a + 1/u)` (`p` trimmed): the reversed coefficients of `p(x + a)`. -/
def revAt (a : α) (p : GPoly α) : GPoly α :=
  let p := GPoly.trim O p
  let q := shiftP O a p
  (List.range p.length).map fun i ↦ q.getD (p.length - 1 - i) O.zero

/-- `u^k`. -/
def uPow (k : ℕ) : GPoly α := List.replicate k O.zero ++ [O.one]

variable (n : ℕ)

/-- The exponent `m`: least with `deg cⱼ ≤ m (n − j)` for every coefficient. -/
def moebM (fs : Row α) : ℕ :=
  (List.range n).foldl (fun m j ↦
    let d := (GPoly.trim O (ent j fs)).length - 1
    max m ((d + (n - j) - 1) / (n - j))) 0

/-- **The new curve**: `F̃(u, η) = ηⁿ + Σⱼ cⱼ(a + 1/u) u^(m(n−j)) ηʲ`. -/
def moebCurve (a : α) (fs : Row α) : ℕ × Row α :=
  let m := moebM O n fs
  (m, mkRow n fun j ↦
    let c := GPoly.trim O (ent j fs)
    if c.length = 0 then [] else
      GPoly.mul O (revAt O a c) (uPow O (m * (n - j) - (c.length - 1))))

/-- `f(a + 1/u, η/u^m) · (−1/u²)`, `f = (h, c)` in the powers of `Y`. -/
def moebEl (a : α) (m : ℕ) (f : El α) : El α :=
  let h := GPoly.trim O f.1
  let dh := h.length - 1
  let e := fun j ↦ (GPoly.trim O (ent j f.2)).length - 1 + m * j + 2
  let N := (List.range n).foldl (fun N j ↦ max N (e j - dh)) 0
  (GPoly.mul O (revAt O a h) (uPow O N), mkRow n fun j ↦
    let c := GPoly.trim O (ent j f.2)
    if c.length = 0 then [] else
      GPoly.neg O (GPoly.mul O (revAt O a c) (uPow O (N + dh - e j))))

/-- `p̂(x) = (x − a)^(deg p) p(1/(x − a))`: the reversed coefficients, shifted by `−a`. -/
def revBack (a : α) (p : GPoly α) : GPoly α :=
  let p := GPoly.trim O p
  shiftP O (O.neg a) p.reverse

/-- `(x − a)^k`. -/
def xaPow (a : α) : ℕ → GPoly α
  | 0 => [O.one]
  | k + 1 => GPoly.mul O (xaPow a k) [O.neg a, O.one]

/-- **Back to the original curve**: `u = 1/(x − a)`, `η = Y/(x − a)^m`. -/
def unMoebEl (a : α) (m : ℕ) (g : El α) : El α :=
  let h := GPoly.trim O g.1
  let dh := h.length - 1
  let e := fun j ↦ (GPoly.trim O (ent j g.2)).length - 1 + m * j
  let N := (List.range n).foldl (fun N j ↦ max N (e j)) 0
  (GPoly.mul O (revBack O a h) (xaPow O a N), mkRow n fun j ↦
    let c := GPoly.trim O (ent j g.2)
    if c.length = 0 then [] else GPoly.mul O (revBack O a c) (xaPow O a (N - e j + dh)))

/-- **The curve after `x = a + 1/u`**, reduced by Hermite: `(m, F̃, Ō's basis, the basis at
infinity, the multiplication table, Hermite's rational part, D′, A′)`, the remainder being
`(1/D′) Σ A′ⱼ wⱼ` with `D′` squarefree. -/
def curvePrep (fs : Row α) (a : α) (f : El α) :
    Option (ℕ × Row α × Ord α × Ord α × List (List (Row α)) × El α × GPoly α × Row α) :=
  let (m, fs') := moebCurve O n a fs
  match intBasisT O n fs', infBasis O n fs' with
  | some oW, some oI =>
    let T := table O n fs' oW
    let (D, A) := toW O n oW (moebEl O n a m f)
    let (gs, (A', D')) := hermite O n fs' [O.one] oW A D
    some (m, fs', oW, oI, T, gs.foldl (fun acc q ↦ elAdd O acc (ofW O oW q)) (elPoly O n []),
      D', A')
  | _, _ => none

/-- The residue polynomial of the remainder after Hermite reduction (`resPoly`). -/
def curveRes (fs : Row α) (a : α) (f : El α) : Option (GPoly α) :=
  (curvePrep O n fs a f).map fun (_, _, _, _, T, _, D, A) ↦ resPoly O n T D A

/-- The coordinates of `1` in the basis `w` of `o` (`toW`, then exact division). -/
def oneW (o : Ord α) : Row α :=
  let q := toW O n o ([O.one], mkRow n fun j ↦ if j = 0 then [O.one] else [])
  mkRow n fun i ↦ (GPoly.divMod O (ent i q.2) q.1).1

variable (rn : ℕ → List (List α) → List (List ℚ)) (cr : List α → List α)

/-- **The curve integrator** (constants only): `some (rational part, log terms)` with
`f = g′ + Σ c u′/u`, or `none` when the remainder is not zero or no principal power is found
up to `B`. `a` must not be a pole of `f`. -/
def curveInt (fs : Row α) (a : α) (B : ℕ) (f : El α) : Option (El α × List (α × El α)) :=
  (curvePrep O n fs a f).bind fun (m, fs', oW, oI, T, g, D', A') ↦
    (logPart O n rn cr fs' oW oI T D' A' (oneW O n oW) B).bind fun ts ↦
      if logCheck O n fs' [O.one] oW D' A' ts then
        some (unMoebEl O n a m g, ts.map fun (c, u) ↦ (c, unMoebEl O n a m u))
      else none

/-- **The check** on the original curve: `f = g′ + Σ c u′/u`. -/
def curveCheck (fs : Row α) (f : El α) (r : El α × List (α × El α)) : Bool :=
  let thp := thetaD O n fs [O.one]
  let rhs := r.2.foldl (fun acc (c, u) ↦
    elAdd O acc (elMul O n fs (elPoly O n [c]) (elMul O n fs (elDeriv O n fs [O.one] thp u)
      (elInv O n fs u)))) (elDeriv O n fs [O.one] thp r.1)
  elIsZero O (elAdd O f (elNeg O rhs))

/-- **The check, with the tests its proof needs**: every element has a nonzero denominator and
at most `n` coordinates, `F_Y(θ)` and every `u` are invertible (`invOk`), and `curveCheck`. -/
def curveCheckS (fs : Row α) (f : El α) (r : El α × List (α × El α)) : Bool :=
  okEl O n f && okEl O n r.1 && invOk O n fs ([O.one], fYRow O n fs) &&
    r.2.all (fun t ↦ okEl O n t.2 && invOk O n fs t.2) && curveCheck O n fs f r

end VerifiedRisch.R2
