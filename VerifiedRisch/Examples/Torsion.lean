import VerifiedRisch.R2Moeb
import VerifiedRisch.Base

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

`logPart` finds the log parts of `dx/(x y)` and of an integrand with four residues, and
`logCheck` confirms them by differentiation.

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
private def Jr (r : ℚ) : Idl ℚ := resIdeal Qc 2 T D0 [[], [1]] r 2 (oneW Qc 2 oW)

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

/-- The divisors of `m`, by trial division up to `√m`. -/
private def divs (m : ℕ) : List ℕ :=
  let s := (List.range (Nat.sqrt m + 1)).filter fun d ↦ d ≠ 0 ∧ m % d = 0
  s ++ s.map (m / ·)

/-- Rational roots: the candidates of the rational root test, kept when they are roots. -/
private def crQ (p : List ℚ) : List ℚ :=
  let p := ((p.reverse.dropWhile (· == 0)).reverse).dropWhile (· == 0)
  let den := p.foldl (fun a q ↦ Nat.lcm a q.den) 1
  let z0 : List ℤ := p.map fun q ↦ (q * (den : ℚ)).num
  let g := z0.foldl (fun g a ↦ Nat.gcd g a.natAbs) 0
  let z : List ℤ := z0.map (· / (g : ℤ))
  if p.length ≤ 1 then [0] else
  let c := (divs (z.headD 0).natAbs).flatMap fun a ↦ (divs (z.getLastD 0).natAbs).flatMap
    fun d ↦ [(a : ℚ) / d, -((a : ℚ) / d)]
  0 :: c.filter fun q ↦ VerifiedRisch.evalList p q = 0

/-- `logPart` on `dx/(x y)`: one term, `(1/3) log u`. -/
theorem logPart_dx_xy :
    (logPart Qc 2 VerifiedRisch.ratOps.ratNull crQ fs oW oI T D0 [[], [1]] (oneW Qc 2 oW) 10).map
      (·.map (·.1)) = some [1 / 3] := by
  native_decide

/-- `x (x − 2) (x³ + 1)`. -/
private def D1 : GPoly ℚ := [0, -2, 1, 0, -2, 1]

/-- `(y / (x (x − 2) (x³ + 1))) dx` has residues `±1/2` over `x = 0` and `±1/6` over `x = 2`
(the points `(2, ±3)`). The residue divisor is `(1/6)` times a divisor whose third multiple is
principal, so `logPart` returns one term `(1/18) log u`, whose residues are those of the
integrand. -/
theorem logPart_four :
    (logPart Qc 2 VerifiedRisch.ratOps.ratNull crQ fs oW oI T D1 [[], [1]] (oneW Qc 2 oW) 10).map
      (·.map (·.1)) = some [1 / 18] := by
  native_decide

/-- The check by differentiation: `1/(x y) = (1/3) u′/u` for the log part found. -/
theorem logCheck_dx_xy :
    logCheck Qc 2 fs [1] oW D0 [[], [1]]
      ((logPart Qc 2 VerifiedRisch.ratOps.ratNull crQ fs oW oI T D0 [[], [1]] (oneW Qc 2 oW)
        10).getD []) =
      true := by
  native_decide

/-- For the four-residue integrand the log part accounts for every residue, and what is left is
`−(1/6) dx/y`, a differential with no poles (`∫ dx/y` is an elliptic integral):
`y/(x (x − 2)(x³ + 1)) + (1/6)/y = (1/18) u′/u`. -/
theorem logCheck_four :
    logCheck Qc 2 fs [1] oW D1 [[], [1, -1 / 3, 1 / 6]]
      ((logPart Qc 2 VerifiedRisch.ratOps.ratNull crQ fs oW oI T D1 [[], [1]] (oneW Qc 2 oW)
        10).getD []) =
      true := by
  native_decide

end VerifiedRisch.Examples.Torsion
