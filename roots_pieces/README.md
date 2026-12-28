# Open pieces for roots above exp/log levels

Working files for the branch `roots`; to be removed when the pieces are proved.

## State

Integration on L = K(t)(θ), t a log or exp over a level K, is decided once a list of possible logarithms is given: an antiderivative, or a
proof that there is none (`decideL_spec` in `VerifiedRisch/R2Decide.lean`). The logarithms may use more algebraic constants than the
tower has; the answer is still about the original integrand (`decideCurve_constExt` in `R2CurveField.lean`).

The normalized trace Tr(f)/n is integrated one level down, in K(t). After subtracting it, nothing from K or K(t) is left on L, so no
integration over K has to be carried through the curve, and no residues are computed. An answer over larger constants does not have to
be brought back: elementary or not is the same question there (RTB, `hasElementaryIntegral_map_iff`).

**The open interface: `Covers T θ k e us` / `LogCover K e r us`** (`R2Decide.lean`, `R2Cover.lean`). e is the denominator of f, times t at
an exp level. It asks: over every finite extension E of L by constants, for a unit u of E away from e there are n ≠ 0, integers mᵢ
and a ≠ 0 algebraic over K with uⁿ = a·∏ usᵢ^mᵢ. That is a list of functions generating, up to powers and constants, all functions whose
zeros and poles lie over e and infinity. The integer relations among these points, taken over K with all algebraic constants, give it:
one function per basis relation. Torsion of one point of degree 0 is the case of one relation. Any genus.

## Pieces

| Piece | Size (guess, lines) |
|---|---|
| 1: larger constants at the base of a tower | 250–500 |
| 2: unknown constants on a curve | 350–800 |
| 3: covering logarithms from the units of L alone; the contract is met on the line | 200–450 |
| 4: one hypothesis on the small curve is enough | 80–250 |

They do not depend on each other. The relations between points are not among them.

## Rules for all pieces

- Lean 4.34.0, Mathlib and RTB as pinned in the repo. One branch per piece, started from `roots` and named for its content. Do not push to
  `roots` or `main`.
- `Statements.lean` holds the exact statements and compiles with `sorry`. It is not part of the library. Do not change a statement; if one
  looks false, stop and say why.
- Before proving a step, search RTB (`.lake/packages/RischTragerBronstein`) and this library for it and import it. No private copies.
- No `sorry`, `axiom`, `partial`, `native_decide` in the library; no new packages.
- Files, commit messages and branch names hold only the mathematics and code of this library.
- Check a file with `lake env lean File.lean`; at the end add it to `VerifiedRisch.lean` and run `./check.sh` (10–12 minutes).
- Name files by their content; check first that the name is free (`ls VerifiedRisch | grep -i NAME`), the library has over 500 files.
- If a declaration times out at `whnf` at its first line, state it for a general `CField` instead of a level `T`, and `unfold` definitions
  instead of leaving them to unification.
