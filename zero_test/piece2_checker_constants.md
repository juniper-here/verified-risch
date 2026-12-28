# Piece 2: constants of the antiderivative checker

**Statements:** `ofExpr` to `isZero_ofExpr`. **New file:** `VerifiedRisch/ConstOfExpr.lean`. **Imports:** `ConstExpr`, `AntiderivCheck.Expr`. If the build order of
the two libraries makes the import a problem, say so and stop; do not move files.

`ofExpr` goes through the constructors:

- `const`, `add`, `mul`, `neg`, `div`, `exp` directly; `var` gives nothing; `pow a n` is a product.
- `log a` becomes `log (a · a) / 2`. `Real.log a = log |a|`, and for real `a ≠ 0` (part of `Good`) the complex logarithm of `a² > 0` is real.
- `root a q` becomes `exp (log a / q)`. `Good` gives `0 < a`, so `Real.rpow_def_of_pos` applies.

`val_ofExpr`: induction on `e` with `x` fixed. Values are real, so push casts with `Complex.ofReal_exp`, `Complex.ofReal_log`.
`isZero_ofExpr` follows from `isZero_iff` and `Complex.ofReal_eq_zero`.

This is what a stronger check of `F′ = f` needs for coefficients with constants. How the checker calls it is not part of this piece.
