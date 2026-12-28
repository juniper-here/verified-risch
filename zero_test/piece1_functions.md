# Piece 1: functions at constants

**Statements:** `val_ofRat` to `val_arcsin`. The definitions in `Statements.lean` are final; copy them. **New file:** `VerifiedRisch/ConstFunctions.lean`.
**Imports:** `ConstExpr`, Mathlib's `Complex/Arctan`, `Arsinh`, `Trigonometric/Inverse`.

- `val_ofRat`: `QI.toC_rat`. `val_I`: `Complex.ext`. The rest up to `val_tan` unfolds `CExpr.val` and the definition in Mathlib (`Complex.cosh`,
  `Complex.sinh`, `Complex.cosh_mul_I`, `Complex.sinh_mul_I`).
- `val_cpow`: `Complex.cpow_def_of_ne_zero`. `val_pi`: `Complex.log_neg_one`.
- `val_arctan`: the definition of `Complex.arctan` is the same expression. `val_arctan_real`: `Complex.ofReal_arctan`.
- `val_arsinh`: `Real.arsinh` is `log (x + √(1 + x²))`; `1 + r²` and the argument of the logarithm are positive, so `Complex.ofReal_log` and
  `Complex.ofReal_cpow` apply.
- `val_arcsin`: put `θ = arcsin r`, so `cos θ = √(1 - r²) > 0` (`Real.cos_arcsin`). The argument of the logarithm is `cos θ + i sin θ = exp (i θ)`, and
  `Complex.log_exp` needs `-π < θ ≤ π`.

Then replace the local definitions in `scripts/ConstZeroTests.lean` by these, and add one test each for `tanh`, `arsinh`, `arcsin`, for example
`arcsin (3/5) + arcsin (4/5) = π/2` and `arsinh (3/4) = log 2`.
