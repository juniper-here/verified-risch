import VerifiedRisch.R2LogCode

/-!
# Elements of the curve in the powers of `θ`, and their derivatives (milestone 2): the code

`L = F(θ)`, `F(t, θ) = θⁿ + Σ_{j<n} c_j θʲ = 0` (`fs = [c₀, …, c_{n−1}]`), `t′ = w`. An element
`(h, c)` (`El`) stands for `(1/h) Σ_j c_j θʲ`, `c_j, h ∈ K[t]`.

* `elMul`, `elAdd`, `elNeg`: arithmetic (`pmul` reduces modulo `F`; `elNorm` cancels the gcd
  and makes the denominator monic);
* `elInv`: the inverse, from the first row of the adjugate of the matrix of multiplication;
* `thetaD`: `θ′ = −F^D(θ) / F_Y(θ)` (`F^D`: the coefficients differentiated);
* `elDeriv`: `((1/h) c(θ))′ = (c^D(θ) + c_Y(θ) θ′)/h − h′ c(θ)/h²`;
* `logCheck`: whether `(G/D)` (coordinates `G` in the basis of the order `o`) minus
  `Σ c_j u_j′/u_j` is zero, for a log part from `logPart`.

These are the tools of the differentiation check. No proofs yet.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α) (n : ℕ) (fs : Row α)

/-- `(1/h) Σ_j c_j θʲ`. -/
abbrev El (α : Type*) := GPoly α × Row α

/-- The unit row `e_i`. -/
def eRow (i : ℕ) : Row α := mkRow n fun j ↦ if j = i then [O.one] else []

/-- A polynomial in `t` as an element. -/
def elPoly (p : GPoly α) : El α := ([O.one], mkRow n fun j ↦ if j = 0 then p else [])

/-- Divide by the gcd of the denominator and the numerators, and make the denominator monic. -/
def elNorm (a : El α) : El α :=
  let g := a.2.foldl (fun g p ↦ GPoly.gcd O g p) a.1
  let h := GPoly.trim O (GPoly.div O a.1 g)
  let l := O.inv (h.getLastD O.one)
  (GPoly.smul O l h, a.2.map fun p ↦ GPoly.trim O (GPoly.smul O l (GPoly.div O p g)))

/-- The product. -/
def elMul (a b : El α) : El α := elNorm O (GPoly.mul O a.1 b.1, pmul O n fs a.2 b.2)

/-- The sum. -/
def elAdd (a b : El α) : El α :=
  elNorm O (GPoly.mul O a.1 b.1, (rAdd O (rSmul O b.1 a.2) (rSmul O a.1 b.2)).map (GPoly.trim O))

/-- The negative. -/
def elNeg (a : El α) : El α := (a.1, rNeg O a.2)

/-- The inverse: `v M = e₀` for `M` the matrix of multiplication by `c(θ)` (rows: `θⁱ c(θ)`),
so `v` is the first row of `adj M` over `det M`. -/
def elInv (a : El α) : El α :=
  let Mr := (List.range n).map fun i ↦ pmul O n fs (eRow O n i) a.2
  let adj0 := mkRow n fun j ↦
    let m := detL O (n - 1) ((Mr.eraseIdx j).map (·.drop 1))
    if j % 2 = 0 then m else GPoly.neg O m
  (detL O n Mr, rSmul O a.1 adj0)

/-- `F^D(θ)`: the coefficients of `F` differentiated (`F = θⁿ + Σ fⱼ θʲ`). -/
def fDRow (w : GPoly α) : Row α := mkRow n fun j ↦ GPoly.derivT O w (ent j fs)

/-- `F_Y(θ) = n θⁿ⁻¹ + Σ (j + 1) f_{j+1} θʲ`. -/
def fYRow : Row α := mkRow n fun j ↦
  GPoly.add O (if j + 1 < n then GPoly.smul O (O.natCast (j + 1)) (ent (j + 1) fs) else [])
    (if j + 1 = n then [O.natCast n] else [])

/-- `θ′ = −F^D(θ) / F_Y(θ)`. -/
def thetaD (w : GPoly α) : El α :=
  elMul O n fs ([O.one], rNeg O (fDRow O n fs w)) (elInv O n fs ([O.one], fYRow O n fs))

/-- Whether `a` has a nonzero denominator and at most `n` coordinates. -/
def okEl (a : El α) : Bool := !(GPoly.isZero O a.1) && decide (a.2.length ≤ n)


/-- The derivative of an element, given `θ′`. -/
def elDeriv (w : GPoly α) (thp a : El α) : El α :=
  let cD := a.2.map (GPoly.derivT O w)
  let cY := mkRow n fun j ↦ GPoly.smul O (O.natCast (j + 1)) (ent (j + 1) a.2)
  let num := elAdd O ([O.one], cD) (elMul O n fs ([O.one], cY) thp)
  elAdd O (GPoly.mul O num.1 a.1, num.2)
    (GPoly.mul O a.1 a.1, rNeg O (rSmul O (GPoly.derivT O w a.1) a.2))

/-- Whether an element is zero (every coefficient tests as zero). -/
def elIsZero (a : El α) : Bool := a.2.all (GPoly.isZero O)

/-- **The checked inverse**: `elInv a` has a nonzero denominator and `a · elInv a = 1`. -/
def invOk (a : El α) : Bool :=
  !(GPoly.isZero O (elInv O n fs a).1) &&
    elIsZero O (elAdd O (elMul O n fs a (elInv O n fs a)) (elNeg O (elPoly O n [O.one])))

/-- **The differentiation check of a log part**: is `G/D − Σ c u′/u` zero? `G` has coordinates
in the basis of `o`. -/
def logCheck (w : GPoly α) (o : Ord α) (D : GPoly α) (G : Row α)
    (terms : List (α × GPoly α × Row α)) : Bool :=
  let thp := thetaD O n fs w
  let ω : El α := (GPoly.mul O D o.1, lcomb O G o.2)
  let lg := terms.foldl (fun acc (c, u) ↦
    elAdd O acc (elMul O n fs (elPoly O n [c]) (elMul O n fs (elDeriv O n fs w thp u)
      (elInv O n fs u)))) (elPoly O n [])
  elIsZero O (elAdd O ω (elNeg O lg))

end VerifiedRisch.R2
