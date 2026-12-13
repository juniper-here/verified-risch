import Mathlib.Algebra.Polynomial.Derivative

/-!
# Skeleton

A placeholder theorem so that `check.sh` has something to build and audit.
-/

namespace VerifiedRisch

open Polynomial

/-- The derivative of `X ^ 2` over any commutative semiring is `2 * X`. -/
theorem derivative_X_sq {R : Type*} [CommSemiring R] :
    derivative (X ^ 2 : R[X]) = C 2 * X := by
  rw [derivative_X_pow]
  simp

end VerifiedRisch
