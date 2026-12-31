import VerifiedRisch.R2InfCode

/-!
# A basis normal at infinity: the code (milestone 2, step 4e)

`normBasis` combines the finite basis `w = d_W⁻¹ N_W θ⃗` of `intBasisT` with the basis at
infinity `v = d∞(z)⁻¹ N∞(z) η⃗` of `infBasis` (`z = 1/t`, `η = z^m θ`):

* `P_jl = t^(E - m l) N∞_jl(1/t)`, so that `Σ_l P_jl θ^l = d∞(1/t) t^E v_j`;
* `R = N_W adj(P)`, so that `w_i = γ Σ_j R_ij v_j` with `γ = d∞(1/t) t^E / (d_W det P)`;
* row-reduce `[R | N_W]` (`nrmT`); the right half gives the new basis `w'`, and the row degrees
  `ℓ_i` of the left half give the exponents `e_i = -(ℓ_i - 1 + g)`, `t^g` the order of `γ`
  at infinity.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α)

/-- `P_jl = t^(E - m l) N∞_jl(1/t)`. -/
def pRows (m n E : ℕ) (NI : List (Row α)) : List (Row α) :=
  (List.range n).map fun j ↦ mkRow n fun l ↦ revPad O (E - m * l) (ent l (NI.getD j []))

/-- `adj(P)_lj`: the determinant of `P` with row `j` replaced by the unit vector `e_l`. -/
def adjEnt (n : ℕ) (P : List (Row α)) (l j : ℕ) : GPoly α :=
  detL O n (P.set j (mkRow n fun i ↦ if i = l then [O.one] else []))

/-- The rows `[R_i | N_W,i]`, `R = N_W adj(P)`. -/
def augRows (n : ℕ) (NW P : List (Row α)) : List (Row α) :=
  let A := (List.range n).map fun l ↦ mkRow n fun c ↦ adjEnt O n P l c
  (List.range n).map fun i ↦ mkRow (2 * n) fun c ↦
    if c < n then sumN O (fun l ↦ GPoly.mul O (ent l (NW.getD i [])) (ent c (A.getD l []))) n
    else ent (c - n) (NW.getD i [])

/-- The number of leading zero coefficients: the order of vanishing at `0`. -/
def zval (d : GPoly α) : ℕ := (d.takeWhile fun a ↦ O.isZero a).length

/-- **Normalize a lattice at infinity**: a new basis of the lattice `o_W = (d_W, N_W)` (over
`K[t]`) and the exponents `e_i`, relative to the lattice `o_∞ = (d_∞, N_∞)` at infinity (over
`K[z]`, in the powers of `η = θ / t^m`). -/
def normLat (n m : ℕ) (oW oI : Ord α) : Option (Ord α × List ℤ) := do
  let E := m * n + (oI.2.map mInf).sum
  let P := pRows O m n E oI.2
  let rows ← nrmT O n (augRows O n oW.2 P)
  let g : ℤ := E - zval O oI.1 - ((trim O (GPoly.mul O oW.1 (detL O n P))).length - 1 : ℕ)
  some ((oW.1, rows.map fun r ↦ mkRow n fun l ↦ ent (n + l) r),
    rows.map fun r ↦ -(((rlen O r n - 1 : ℕ) : ℤ) + g))

/-- **A basis normal at infinity**: the order `(d_W, N')` and the exponents `e_i`. -/
def normBasis (n : ℕ) (fs : Row α) : Option (Ord α × List ℤ) := do
  let oW ← intBasisT O n fs
  let oI ← infBasis O n fs
  normLat O n (mC n fs) oW oI

end VerifiedRisch.R2
