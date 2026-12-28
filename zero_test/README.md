# Zero test for constants: open pieces

Working files for the branch `zero-test` (cut from `main` 5e40717); to be removed when the pieces are proved.

## What exists

`CExpr.isZero_iff` in `VerifiedRisch/ConstExpr.lean`: for expressions in Gaussian rationals, `+ - · ⁻¹`, `exp` and the principal `log`,
`e.isZero hS G = true ↔ e.val = 0`. `hS : RTB.Schanuel.Statement` is an argument, `G : ExpLog.Guess` is a source of suggestions (`ExpLog.lllGuess`).
Read the head comments of `CNum`, `ConstTest`, `ConstExtend`, `ConstAdjoin`, `ConstLog`, `ConstExpr` in that order.

## Pieces

| Piece | Brief | New file | Size (guess, lines) | Branch |
|---|---|---|---|---|
| 1: π, roots, trigonometric and hyperbolic functions and inverses | `piece1_functions.md` | `VerifiedRisch/ConstFunctions.lean` | 150–250 | `zero-test-functions` |
| 2: constants of `AntiderivCheck.Expr` | `piece2_checker_constants.md` | `VerifiedRisch/ConstOfExpr.lean` | 100–200 | `zero-test-checker` |

They do not depend on each other. One worker can take both.

## Rules

- Lean 4.34.0, Mathlib and RTB as pinned in the repo. One branch per piece, started from `zero-test`. Do not push to `zero-test` or `main`.
- `Statements.lean` holds the exact statements and compiles with `sorry`. It is not part of the library. Do not change a statement; if one looks
  false, stop and say why.
- Search Mathlib, RTB (`.lake/packages/RischTragerBronstein`) and this library before proving a step, and import what exists. No copies.
- Do not edit `CNum`, `ConstAdjoin`, `ConstLog` or `RelationGuess`: their numerics and search are being made faster on `zero-test`. No statement used by
  the pieces changes with that.
- Programs are plain `def`s, without `noncomputable` or `Classical`; proofs are separate theorems.
- No `sorry`, `axiom`, `partial`, `native_decide` in the library; no new packages.
- Files, commit messages and branch names hold only the mathematics and code of this library. Commit trailers name no model version.
- Check a file with `lake env lean File.lean`; at the end add it to `VerifiedRisch.lean` and run `./check.sh` until it prints `== OK` (10–30 minutes; run it in
  the background if commands have a time limit).
- `lake env lean --run scripts/ConstZeroTests.lean` must still print no `WRONG`.
