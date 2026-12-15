import VerifiedRisch.NfRoots

/-!
# Examples: roots in a number field

`nfRoots` in `ℚ(√2)` and `ℚ(∛2)`. An element of `NF f` prints as its coefficient list in the
generator `θ` (constant term first).
-/

namespace VerifiedRisch.Examples

open VerifiedRisch CPoly Polynomial

private def f2 : CPoly ℚ := [-2, 0, 1]
private instance : Fact (Irreducible (toPoly f2)) := ⟨Kron.irredQ_sound f2 (by decide +kernel)⟩
private def f3 : CPoly ℚ := [-2, 0, 0, 1]
private instance : Fact (Irreducible (toPoly f3)) := ⟨Kron.irredQ_sound f3 (by decide +kernel)⟩

/-- The roots in `NF f` of a polynomial with rational coefficients, as coefficient lists. -/
def ratRootsIn (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (P : List ℚ) : List (List ℚ) :=
  (Nf.nfRoots f (P.map fun q : ℚ ↦ (q : NFK.NF f))).map (·.1)

/-- In `ℚ(√2)`, `z² − 2` has the roots `±θ`. -/
theorem roots_sqrt2 : ratRootsIn f2 [-2, 0, 1] = [[0, -1], [0, 1]] := by native_decide

/-- In `ℚ(√2)`, `z² − 3` has no roots. -/
theorem roots_sqrt3 : ratRootsIn f2 [-3, 0, 1] = [] := by native_decide

/-- In `ℚ(∛2)`, `z³ − 2` has the one root `θ` and `z³ − 4` the one root `θ²`. -/
theorem roots_cbrt : ratRootsIn f3 [-2, 0, 0, 1] = [[0, 1]] ∧
    ratRootsIn f3 [-4, 0, 0, 1] = [[0, 0, 1]] := by native_decide

/-- In `ℚ(√2)`, `(z − 1)(z − θ)²(z² + 1)` (not squarefree, coefficients not rational) has the
roots `1` and `θ`. -/
theorem roots_mixed :
    (Nf.nfRoots f2 (mul (mul (mul [-1, 1] [-(Nf.theta f2), 1]) [-(Nf.theta f2), 1])
      [1, 0, 1])).map (·.1) = [[1], [0, 1]] := by native_decide

end VerifiedRisch.Examples
