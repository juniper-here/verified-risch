import VerifiedRisch.R2RdeAns
import VerifiedRisch.Base

/-!
# The Risch equation on a curve over the constants, by the ansatz

`prdeAns` over `ℚ` (`x′ = 1`). Each example records the size of the ansatz, the number of
conditions and, for a basis of the constant solutions, `c` and `Z`:

* `Z′ + Z/x = 3x c`: `Z = 1/x` with `c = 0`, and `Z = x²` with `c = 1`;
* `Z′ + Z/(2x) = 0`: only `Z = 0` (`x^(−1/2)` is not rational);
* the same on `y² = x`: `Z = y/x = 1/y`;
* `Z′ + x Z = c (1/(2x) + x) y` on `y² = x`: `Z = y/2` with `c = 1/2`;
* `Z′ = c y` on `y² = x³ + 1`: only constants, with `c = 0` (`∫ y dx` is not algebraic);
* `Z′ = c (9/2) x² y` on `y² = x³ + 1`: `Z = (1 + x³) y = y³` with `c = 1`.

These are computations checked with `native_decide`.
-/

namespace VerifiedRisch.Examples.CurveAns

set_option synthInstance.maxSize 1000

open VerifiedRisch VerifiedRisch.R2 VerifiedRisch.Ech

/-- The size of the ansatz, the number of conditions, and a basis of the solutions `(c, Z)`. -/
private def run (n : ℕ) (fs : Row ℚ) (fr : GPoly ℚ × GPoly ℚ) (g : El ℚ) :
    Option (ℕ × ℕ × List (List ℚ × El ℚ)) :=
  (normBasis ratOps.O n fs).map fun (o, e) ↦
    let r := prdeAns n fs ratOps o e fr [g]
    (r.1.length, r.2.length, (ratOps.ratNull (1 + r.1.length) r.2).map fun (v : List ℚ) ↦
      (v.take 1, elNorm ratOps.O ((List.range r.1.length).foldl (fun (a : El ℚ) k ↦
        elAdd ratOps.O a (elMul ratOps.O n fs ([1], [[v.getD (k + 1) 0]]) (r.1.getD k ([1], []))))
        ([1], []))))

theorem pole : run 1 [[]] ([1], [0, 1]) ([1], [[0, 3]]) =
    some (4, 3, [([0], [0, 1], [[1]]), ([1], [1], [[0, 0, 1]])]) := by
  native_decide

theorem half : run 1 [[]] ([1], [0, 2]) ([1], [[]]) = some (3, 3, [([1], [1], [[]])]) := by
  native_decide

theorem sqrt : run 2 [[0, -1], []] ([1], [0, 2]) ([1], [[], []]) =
    some (5, 6, [([1], [1], [[], []]), ([0], [0, 1], [[], [1]])]) := by
  native_decide

theorem sqrt_x : run 2 [[0, -1], []] ([0, 1], [1]) ([0, 2], [[], [1, 0, 2]]) =
    some (7, 12, [([1 / 2], [1], [[], [1 / 2]])]) := by
  native_decide

theorem ell : run 2 [[-1, 0, 0, -1], []] ([], [1]) ([1], [[], [1]]) =
    some (6, 12, [([0], [1], [[1], []])]) := by
  native_decide

theorem ell_cube : run 2 [[-1, 0, 0, -1], []] ([], [1]) ([1], [[], [0, 0, 9 / 2]]) =
    some (10, 16, [([0], [1], [[1], []]), ([1], [1], [[], [1, 0, 0, 1]])]) := by
  native_decide

end VerifiedRisch.Examples.CurveAns
