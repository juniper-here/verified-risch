import VerifiedRisch.R2HermCode

/-!
# Hermite reduction on `y² = x³ + 1` over `ℚ`

`hermite` on three integrands (coordinates in the integral basis `1, y`), each checked by
differentiation (`hermCheck`):

* `(x³ + 2x − 2) y / (2x²(x³ + 1)) = (y/x)′ + 1/(x y)`: rational part `y/x`, remainder
  `y/(x(x³ + 1))`, with a squarefree denominator;
* `−3x² y / (2(x³ + 1)²) = (1/y)′`: the pole is at the branch places; rational part
  `y/(x³ + 1) = 1/y`, remainder `0`;
* `−(x³ + 4) y / (2x³(x³ + 1)) = (y/x²)′`: two steps, rational part `y/x²`, remainder `0`.

`derivMat` finds `y′ = (3/2) x² y / (x³ + 1)`. These are computations checked with
`native_decide`.
-/

namespace VerifiedRisch.Examples.CurveHermite

open VerifiedRisch.R2 VerifiedRisch.Ech

private def Qc := COps.ofDecidableField ℚ

/-- `y² − (x³ + 1)`. -/
private def fs : Row ℚ := [[-1, 0, 0, -1], []]

private def oW : VerifiedRisch.R2.Ord ℚ := (intBasisT Qc 2 fs).getD ([], [])

private def trimQ (p : List ℚ) : List ℚ := (p.reverse.dropWhile (· == 0)).reverse

/-- The rational part (trimmed), the remainder and the check. -/
private def summ (A : Row ℚ) (D : GPoly ℚ) :
    List (List ℚ × List (List ℚ)) × List (List ℚ) × List ℚ × Bool :=
  let r := hermite Qc 2 fs [1] oW A D
  (r.1.map fun g ↦ (trimQ g.1, g.2.map trimQ), r.2.1.map trimQ, trimQ r.2.2,
    hermCheck Qc 2 fs [1] oW A D)

theorem derivMat_y :
    (let EM := derivMat Qc 2 fs [1] oW; (trimQ EM.1, EM.2.map fun r ↦ r.map trimQ)) =
      ([1, 0, 0, 1], [[[], []], [[], [0, 0, 3 / 2]]]) := by
  native_decide

theorem hermite_y_over_x :
    summ [[], [-2, 2, 0, 1]] [0, 0, 2, 0, 0, 2] =
      ([([0, 1], [[], [1]])], [[], [2]], [0, 2, 0, 0, 2], true) := by
  native_decide

theorem hermite_one_over_y :
    summ [[], [0, 0, -3]] [2, 0, 0, 4, 0, 0, 2] =
      ([([1, 0, 0, 1], [[], [1]])], [[], []], [1, 0, 0, 1], true) := by
  native_decide

theorem hermite_y_over_x2 :
    summ [[], [-4, 0, 0, -1]] [0, 0, 0, 2, 0, 0, 2] =
      ([([0, 0, 1], [[], [1]]), ([0, 1], [[], []])], [[], []], [0, 2, 0, 0, 2], true) := by
  native_decide

end VerifiedRisch.Examples.CurveHermite
