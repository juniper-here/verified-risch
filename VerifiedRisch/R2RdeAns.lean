import VerifiedRisch.R2InfRde

/-!
# The parametric Risch equation on a curve over the constants, by an ansatz

Over the constants (`K = C`, `t = x`, `x′ = 1`) the unknown coefficients are constants, so with
the bounds of `rdeBounds` the equation `Z′ + f Z = Σ cₘ gₘ` is linear algebra over `C`:

* the bounds `N` and `Bi` (`ansBounds`, as `rdeBounds` but with `κ(a) = a`);
* `Q = gcd(H, H′) · fq^Bi` (`ansQ`), `H` the common denominator of the `gₘ` in the integral basis
  `w` and `fq` the denominator of `f`: `Q Z` is integral (Bronstein 1990, Prop. 3.3);
* `Z = Σ pᵢ wᵢ / Q` with `deg pᵢ ≤ N + deg Q + eᵢ` (`ansHs`), `w` normal at infinity with
  exponents `e`;
* the conditions on `(c, d)` for `Σ dₖ (hₖ′ + f hₖ) − Σ cₘ gₘ = 0`: the coefficients of `xᵖ θⁱ`
  over a common denominator (`elRows`).

This replaces milestone 1's ansatz (`prdeCurve`), whose denominator carries the discriminant and
whose degree bound is far larger. Proofs: `R2AnsFin`, `R2AnsInf`, `R2AnsBi`, `R2AnsSpan`,
`R2AnsOrd` so far.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α) (n : ℕ) (fs : Row α)

/-- The denominator `Q = gcd(H, H′) · fq^Bi` of the ansatz. -/
def ansQ (o : Ord α) (fr : GPoly α × GPoly α) (gs : List (El α)) (Bi : ℕ) : GPoly α :=
  let H := (gs.map (toW O n o)).foldl (fun h q ↦ lcmP O h q.1) [O.one]
  GPoly.mul O (GPoly.gcd O H (GPoly.derivX O H)) (gpow O (normFrac O fr).2 Bi)

/-- The ansatz basis `xʲ wᵢ / Q`, `j ≤ N + deg Q + eᵢ`. -/
def ansHs (o : Ord α) (e : List ℤ) (Q : GPoly α) (N : ℤ) : List (El α) :=
  (List.range n).flatMap fun i ↦
    (List.range (N + degZ O Q + e.getD i 0 + 1).toNat).map fun j ↦
      ofW O o (Q, (List.range n).map fun l ↦ if l = i then GPoly.monomial O j O.one else [])

/-- The linear conditions on the coefficients `λₖ` for `Σ λₖ colₖ = 0`: over a common
denominator, the coefficient of every `xᵖ θⁱ`. -/
def elRows (cols : List (El α)) : List (List α) :=
  let Dn := cols.foldl (fun d c ↦ lcmP O d c.1) [O.one]
  let nums := cols.map fun c ↦
    (List.range n).map fun i ↦ GPoly.mul O (ent i c.2) (GPoly.div O Dn c.1)
  let L := (nums.map fun r ↦ (r.map List.length).foldr max 0).foldr max 0
  (List.range n).flatMap fun i ↦ (List.range L).map fun p ↦
    nums.map fun r ↦ (r.getD i []).getD p O.zero

/-- The bounds over the constants: `N` at infinity (Prop. 3.5) and `Bi` at the poles of `f`.
Over the constants `κ(a) = a` (`a` the coefficient of `t⁻¹` in `f`), so the bound from `a` is the
rational root of `X + a`, found by `ratRoots`, which is complete. -/
def ansBounds (P : RischOps α) (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α)
    (gs : List (El α)) : ℤ × ℕ :=
  let O := P.O
  let r := normFrac O fr
  let wg := (gs.map (toW O n o)).foldl (fun m q ↦ max m (wdegEl O n e q)) 0
  let Bi := ratRootBound P (indNorm O r.2 r.1 (GPoly.derivT O (ktW O false O.one) r.2))
  (max (wg + 1) (ratRootBound P [coefM1 O r.1 r.2, O.one] : ℤ), Bi)

/-- **The parametric Risch equation on a curve over the constants**: the basis `hs` of the
ansatz and the conditions on `(c, d)` (`Z = Σ dₖ hₖ`). -/
def prdeAns (P : RischOps α) (o : Ord α) (e : List ℤ) (fr : GPoly α × GPoly α)
    (gs : List (El α)) : List (El α) × List (List α) :=
  let O := P.O
  let B := ansBounds n P o e fr gs
  let Q := ansQ O n o fr gs B.2
  let hs := ansHs O n o e Q B.1
  let w := ktW O false O.one
  let tD := thetaD O n fs w
  let r := normFrac O fr
  let f : El α := (r.2, [r.1])
  (hs, elRows O n (gs.map (fun g ↦ (g.1, rSmul O [O.neg O.one] g.2)) ++
    hs.map fun h ↦ elAdd O (elDeriv O n fs w tD h) (elMul O n fs f h)))

end VerifiedRisch.R2
