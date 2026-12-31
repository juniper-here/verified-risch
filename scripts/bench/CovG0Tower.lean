import VerifiedRisch.Examples.CovG0Tower

/-!
# The runs of `Examples.CovG0Tower` (not part of the library)

Run with `lake env lean scripts/bench/CovG0Tower.lean`: prints the answers of the integrators of `sqrtLevelG` and
`expLevelG`, whose logarithms come from `covFunG0`. Measured 2026-12-29: about 15 s for both in the interpreter.
-/

#eval VerifiedRisch.Examples.CovG0Tower.runs
