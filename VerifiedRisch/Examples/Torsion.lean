import VerifiedRisch.R2Princ
import VerifiedRisch.R2ResCode

/-!
# The principality test on `y² = x³ + 1` over `ℚ`

`P = (0, 1)` and `Q = (0, -1)`. The divisor `k (P - Q)` is coded by the ideal `𝔭^k 𝔮^(-k)` of the
integral closure (`idGen`, `idPow`, `idInv`, `idMul`), and `princGen` tests it at infinity.
It is principal for `k = 3`, with generator a multiple of `(y - 1)/(y + 1)`; for `k = 1, 2` every
exponent is negative, so the ideal has no nonzero element without a pole at infinity
(`rr_eq_zero`). So `P - Q` has order `3` in the group of divisor classes.

The residues of `dx/(x y) = (y / (x (x³ + 1))) dx` are found by `resPoly`: `R(Z) = 729 Z⁶ (Z² − 1)`,
so `±1` at the two places over `x = 0` (and `0` at the branch places). The ideal
`J_r = (y − r D′)² Ō + D Ō` of the residue `r = 1` is `𝔭`, and that of `r = −1` is `𝔮`
(`3 (J₁ − J₋₁)` is principal below, `J₁ − J₋₁` is not). So the log
part is `(1/3) log g` with `g` the generator of `3(P − Q)`; indeed
`d/dx (1/3) log((y − 1)/(y + 1)) = 1/(x y)`.

These are computations checked with `native_decide`.
-/

namespace VerifiedRisch.Examples.Torsion

open VerifiedRisch.R2 VerifiedRisch.Ech

private def Qc := COps.ofDecidableField ℚ

/-- `y² - (x³ + 1)`. -/
private def fs : Row ℚ := [[-1, 0, 0, -1], []]
private def oW : VerifiedRisch.R2.Ord ℚ := (intBasisT Qc 2 fs).getD ([], [])
private def oI : VerifiedRisch.R2.Ord ℚ := (infBasis Qc 2 fs).getD ([], [])
private def T := table Qc 2 fs oW

/-- The ideals of `P = (0, 1)` and `Q = (0, -1)`. -/
private def P : Idl ℚ := idGen Qc 2 T [1] [[[0, 1], []], [[-1], [1]]]
private def Qp : Idl ℚ := idGen Qc 2 T [1] [[[0, 1], []], [[1], [1]]]

/-- The ideal of `k (P - Q)`. -/
private def D (k : ℕ) : Idl ℚ := idMul Qc 2 T (idPow Qc 2 T P k) (idPow Qc 2 T (idInv Qc 2 T Qp) k)

theorem three_PQ_principal : ((princGen Qc 2 fs oW oI (D 3)).map Option.isSome) = some true := by
  native_decide

theorem one_PQ_not : ((rrLat Qc 2 fs oW oI (D 1)).map fun r ↦ r.2.all (· < 0)) = some true := by
  native_decide

theorem two_PQ_not : ((rrLat Qc 2 fs oW oI (D 2)).map fun r ↦ r.2.all (· < 0)) = some true := by
  native_decide

/-- `x (x³ + 1)`. -/
private def D0 : GPoly ℚ := [0, 1, 0, 0, 1]

theorem resPoly_dx_xy : resPoly Qc 2 T D0 [[], [1]] = [0, 0, 0, 0, 0, 0, -729, 0, 729] := by
  native_decide

/-- The residue ideal `J_r = (y − r D′)² Ō + D Ō` (`resIdeal`). -/
private def Jr (r : ℚ) : Idl ℚ := resIdeal Qc 2 T D0 [[], [1]] r 2

/-- Built from the residue ideals alone, `3 (J₁ − J₋₁)` is principal: the log part of
`dx/(x y)`. -/
theorem residue_divisor_principal :
    (rrLat Qc 2 fs oW oI (idMul Qc 2 T (idPow Qc 2 T (Jr 1) 3)
      (idPow Qc 2 T (idInv Qc 2 T (Jr (-1))) 3))).map (fun r ↦ r.2.any (· == 0)) = some true := by
  native_decide

/-- `J₁ − J₋₁` itself is not principal. -/
theorem residue_divisor_one_not :
    (rrLat Qc 2 fs oW oI (idMul Qc 2 T (Jr 1) (idInv Qc 2 T (Jr (-1))))).map
      (fun r ↦ r.2.all (· < 0)) = some true := by
  native_decide

end VerifiedRisch.Examples.Torsion
