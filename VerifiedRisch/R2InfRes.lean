import VerifiedRisch.R2HermCode
import VerifiedRisch.R2NormCodeB
import VerifiedRisch.R2ToW

/-!
# The residue algebra at infinity (milestone 2, step 7): the code

Let `w` be an integral basis normal at infinity with exponents `e` (`normBasis`): the elements
integral at infinity are `Σ cᵢ w̃ᵢ`, `w̃ᵢ = t^(eᵢ) wᵢ`, with `cᵢ ∈ K(t)` free of poles at infinity.
Reducing modulo `z = 1/t` gives the residue algebra `R̄ = O_∞ / z O_∞`, of dimension `n` over
`K` with basis `w̄ᵢ`. When `t′ = w` keeps `O_∞` (exp and log monomials), the derivation induces
a derivation `δ` on `R̄`. This file computes

* `resTable`: `w̄ᵢ w̄ⱼ = Σ_l c_ijl w̄_l`, the values at infinity of `T_ijl t^(eᵢ+eⱼ−e_l)`;
* `resDeriv`: `δ(w̄ᵢ) = Σⱼ dᵢⱼ w̄ⱼ`, the values at infinity of
  `Mᵢⱼ t^(eᵢ−eⱼ) / E + [i = j] eᵢ t′ / t` (`derivMat`: `E wᵢ′ = Σⱼ Mᵢⱼ wⱼ`).

The order-`l` coefficient of the Risch equation at infinity is an equation in `R̄` (see
`docs/M2_PLAN.md`, step 7). `infOk` checks that no entry has a pole at infinity (the theory says
none has). No proofs yet.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α)

/-- The degree of a trimmed polynomial, as an integer (`-1` for zero). -/
def degZ (p : GPoly α) : ℤ := ((GPoly.trim O p).length : ℤ) - 1

/-- The leading coefficient. -/
def lcP (p : GPoly α) : α := (GPoly.trim O p).getLastD O.zero

/-- The value at infinity of `p tᵃ / q` (`q ≠ 0`), when it has no pole there. -/
def valInf (p q : GPoly α) (a : ℤ) : α :=
  if degZ O p < 0 then O.zero
  else if degZ O p + a = degZ O q then O.mul (lcP O p) (O.inv (lcP O q)) else O.zero

/-- Whether `p tᵃ / q` has no pole at infinity. -/
def noPoleInf (p q : GPoly α) (a : ℤ) : Bool := degZ O p < 0 || decide (degZ O p + a ≤ degZ O q)

variable (n : ℕ) (fs : Row α)

/-- The multiplication table of `R̄`: `resTable[i][j][l] = c_ijl`. -/
def resTable (o : Ord α) (e : List ℤ) : List (List (List α)) :=
  let T := table O n fs o
  (List.range n).map fun i ↦ (List.range n).map fun j ↦ (List.range n).map fun l ↦
    valInf O (ent l (tab T i j)) [O.one] (e.getD i 0 + e.getD j 0 - e.getD l 0)

/-- The multiplication table of `R̄` for any basis with nonzero determinant: the coordinates of
`wᵢ wⱼ` are found by `toW` (adjugate), not by `solve`, so the rows need not be in echelon form.
`resTable` is only correct for echelon orders. -/
def resTableG (o : Ord α) (e : List ℤ) : List (List (List α)) :=
  (List.range n).map fun i ↦ (List.range n).map fun j ↦
    let q := toW O n o (elMul O n fs (o.1, o.2.getD i []) (o.1, o.2.getD j []))
    (List.range n).map fun l ↦ valInf O (ent l q.2) q.1 (e.getD i 0 + e.getD j 0 - e.getD l 0)

/-- An integer in `α`. -/
def intC (a : ℤ) : α := if 0 ≤ a then O.natCast a.toNat else O.neg (O.natCast (-a).toNat)

/-- Whether every entry of the table (`resTableG`'s coordinates) and of the derivation matrix has no
pole at infinity. -/
def infOk (w : GPoly α) (o : Ord α) (e : List ℤ) : Bool :=
  let EM := derivMat O n fs w o
  (List.range n).all fun i ↦ (List.range n).all fun j ↦
    let q := toW O n o (elMul O n fs (o.1, o.2.getD i []) (o.1, o.2.getD j []))
    noPoleInf O (mat EM.2 i j) EM.1 (e.getD i 0 - e.getD j 0) &&
    (List.range n).all fun l ↦
      noPoleInf O (ent l q.2) q.1 (e.getD i 0 + e.getD j 0 - e.getD l 0)

/-- The coordinates in `w̄` of an element `c w⃗ / h` integral at infinity (`c` in the basis `w`):
the values at infinity of `cᵢ t^(−eᵢ) / h`. -/
def resOf (e : List ℤ) (q : GPoly α × Row α) : List α :=
  (List.range n).map fun i ↦ valInf O (ent i q.2) q.1 (-e.getD i 0)

/-- The unit of `R̄`. -/
def resOne (o : Ord α) (e : List ℤ) : List α := resOf O n e (toW O n o (elPoly O n [O.one]))

/-- `t′ / t` at infinity (`t′ = w`): `w(t) / t`. -/
def wOverT (w : GPoly α) : α := valInf O w [O.zero, O.one] 0

/-- The matrix of `δ` on `R̄`: `δ(w̄ᵢ) = Σⱼ dᵢⱼ w̄ⱼ`. -/
def resDeriv (w : GPoly α) (o : Ord α) (e : List ℤ) : List (List α) :=
  let EM := derivMat O n fs w o
  (List.range n).map fun i ↦ (List.range n).map fun j ↦
    let m := valInf O (mat EM.2 i j) EM.1 (e.getD i 0 - e.getD j 0)
    if i = j then O.add m (O.mul (intC O (e.getD i 0)) (wOverT O w)) else m

end VerifiedRisch.R2
