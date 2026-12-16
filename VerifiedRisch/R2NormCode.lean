import VerifiedRisch.R2Code
import Mathlib.Data.List.MinMax

/-!
# Row reduction of a polynomial matrix (milestone 2, step 4e)

`nrm` brings the first `n` columns of `n` rows over `K[t]` to *row-reduced* form by unimodular row
operations: write `ℓ_i` for one more than the largest degree in row `i`, and `A` for the matrix
of the coefficients of `t^(ℓ_i - 1)`. While `A` is singular, take a constant `c ≠ 0` with
`c · A = 0` (a kernel modulo `t`), the row `i` of largest `ℓ_i` with `c_i ≠ 0`, and replace row `i`
by `Σ_k c_k t^(ℓ_i - ℓ_k) row_k`. That lowers `ℓ_i`, so `Σ ℓ_i` bounds the number of steps.
This is Trager's normalization at infinity, on the matrix of the finite basis in a basis at
infinity. The operations apply to whole rows, so extra columns follow along.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α)

/-- One more than the largest degree among the first `j` entries of `r` (`0` if all vanish). -/
def rlen (r : Row α) : ℕ → ℕ
  | 0 => 0
  | j + 1 => max (rlen r j) (trim O (ent j r)).length

/-- The coefficients of `t^(ℓ_i - 1)` in the first `n` columns, as constant polynomials. -/
def leadRows (n : ℕ) (rows : List (Row α)) : List (Row α) :=
  rows.map fun r ↦ mkRow n fun j ↦ [(ent j r).getD (rlen O r n - 1) O.zero]

/-- The modulus `t`. -/
def tPoly : GPoly α := [O.zero, O.one]

/-- A constant vector `c ≠ 0` with `c · A = 0`, if there is one. -/
def leadKer (n : ℕ) (rows : List (Row α)) : Option (List α) :=
  ((kerMod O n n (leadRows O n rows) fun _ ↦ tPoly O).find? fun g ↦
      !(g.all fun a ↦ GPoly.isZero O (divMod O a (tPoly O)).2)).map fun g ↦
    (List.range n).map fun k ↦ (ent k g).headD O.zero

/-- `Σ_{k<n} c_k t^(ℓ_i - ℓ_k) row_k`. -/
def newRow (n : ℕ) (rows : List (Row α)) (c : List α) (i : ℕ) : Row α :=
  (List.range n).foldr (fun k acc ↦ rAdd O (rSmul O (monomial O
    (rlen O (rows.getD i []) n - rlen O (rows.getD k []) n) (c.getD k O.zero)) (rows.getD k [])) acc) []

/-- One reduction: `none` when the leading matrix is nonsingular. -/
def nrmStep (n : ℕ) (rows : List (Row α)) : Option (List (Row α)) :=
  match leadKer O n rows with
  | none => none
  | some c =>
    match ((List.range n).filter fun k ↦ !O.isZero (c.getD k O.zero)).argmax
        (fun k ↦ rlen O (rows.getD k []) n) with
    | none => none
    | some i => some (rows.set i (newRow O n rows c i))

/-- Iterate `nrmStep` at most `fuel` times. -/
def nrm (n : ℕ) : ℕ → List (Row α) → Option (List (Row α))
  | 0, _ => none
  | fuel + 1, rows => match nrmStep O n rows with
    | none => some rows
    | some rows' => nrm n fuel rows'

/-- `nrm` with the fuel the proofs show is enough: `Σ ℓ_i + 1`. -/
def nrmT (n : ℕ) (rows : List (Row α)) : Option (List (Row α)) :=
  nrm O n ((rows.map fun r ↦ rlen O r n).sum + 1) rows

end VerifiedRisch.R2
