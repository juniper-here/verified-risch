import VerifiedRisch.R2Princ

/-!
# The principality test on `y² = x³ + 1` over `ℚ`

`P = (0, 1)` and `Q = (0, -1)`. The divisor `k (P - Q)` is coded by the ideal `𝔭^k 𝔮^(-k)` of the
integral closure (`idGen`, `idPow`, `idInv`, `idMul`), and `princGen` tests it at infinity.
It is principal for `k = 3`, with generator a multiple of `(y - 1)/(y + 1)`; for `k = 1, 2` every
exponent is negative, so the ideal has no nonzero element without a pole at infinity
(`rr_eq_zero`). So `P - Q` has order `3` in the group of divisor classes.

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

end VerifiedRisch.Examples.Torsion
