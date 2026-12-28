# Exponentials and logarithms above a root: plan and open pieces

Working files for the branch `above-roots`; to be removed when the pieces are proved.

## Goal

Towers in which roots, exponentials and logarithms alternate, for example e^√(x + log x). For a curve L = K(t)[y]/(F) over a level K, L itself has to
become a `RischField`. Then `Level.ext` adds an exponential or a logarithm above it with no new work. Of the fields of `RischField`, the rational and
constant procedures over K[y]/(F) are done (`AlgRat`, `AlgConst`). Missing are `integrate`, `prde` with a general coefficient, and `logDerivRel`.

## Route

1. **All finite extensions at once** (`VerifiedRisch/FinExt.lean`). `PrdeCl M sol` says that `sol` solves z′ + a z = Σ cⱼ bⱼ over every K[y]/(F),
   `FacCl M fac` that `fac` factors polynomials over K. The recursion is on K with all its finite extensions: the residue fields of a curve over K(t) are finite over K, and a
   finite extension of L is one of K(t). So the number of roots in the tower does not matter, and a second root needs no separate treatment.
2. **From K to K(t).** Let L be finite over K(t).
   - Poles at normal places: bounded by the right-hand sides and by the rational residues of a.
   - Places over t = ∞ (and t = 0 for an exponential): their number is found by factoring over K. The order of a solution at such a place P is
     bounded through F = Tr(e·a) in K(t), e an approximate idempotent at P: the norm of the solution, cut to P, solves an equation with F. So
     K's own `logDerivRel` and `prde` decide it, as they do for a in K(t).
   - The solution then lies in a finite-dimensional K-space V. **One** place P over infinity is enough to find it. With a uniformizer π and
     ω the residue of π′/π, the leading coefficient z of a solution of order i solves z′ + (ā + iω) z = known over the residue field of P (or z is
     given directly when a has a pole at P). That field is finite over K, so `PrdeCl M` applies. Then the order goes up by one. The orders that occur in V are finite in number.
   - Every candidate is tested in the equation at the end, so only the bounds and the loop need a completeness proof.
   No Puiseux series, no ramified base change and no products of fields are needed.
3. **`integrate` on L** (done for K algebraically closed in L: `ExtInt.lean`, `ktInt_spec`). The normalized trace goes to K(t). For the rest, `prde` with coefficient 0 on L and the covering logarithms (`LogCover`)
   replace Hermite reduction. An answer over larger constants comes back as sums over the roots of a polynomial (piece 5).
   If K is not algebraically closed in L, its closure K₂ is a finite extension of K (piece 9), and L is an extension of K₂(t) in which K₂ is
   closed (piece 10).
4. **`logDerivRel` on L** (`ExtLdr.lean`, `ktLdr_spec`) from K(t)'s, given generators of the units up to powers (piece 6).
5. **Towers.** Levels closed under exp, log and roots.

This follows step 8(b) of `docs/M2_PLAN.md`, with two changes. The residue algebra at infinity is split by factoring over K instead of by dynamic
evaluation, and one place over infinity is used to build the solution instead of all of them. `Level.ext` and `newLevelOk_iff` take any
level, so they need no new version.

Interfaces that are assumed, not built here: covering logarithms and generators of units (the integer relations between points of the curve).

## Pieces

| Piece | Size (guess, lines) |
|---|---|
| 1: the equation over constants, and the two forms of its answer | done |
| 2: factors over K(t) | done |
| 3: factors over K[y]/(F) (Trager) | done |
| 4: a finite extension of a finite extension | done |
| 5: an answer over larger constants, written over the field | done |
| 6: the logarithmic derivative test over K[y]/(F) | done |
| 7: the residue fields of a finite algebra | done |
| 8: denominators at the finite places, for a coefficient on the curve | 600–1,000 |
| 9: the algebraic closure of K in an extension of K(t) | 400–700 |
| 10: an extension of K(t) as an extension of K₂(t), K₂ that closure | 500–900 |

The open pieces do not depend on each other. The core (steps 2, 3 and 5 of the route) is not among them.

## Rules for all pieces

- Lean 4.34.0, Mathlib and RTB as pinned in the repo. One branch per piece, started from `above-roots` and named for its content. Do not push to
  `above-roots` or `main`.
- `Statements.lean` holds the exact statements and compiles with `sorry`. It is not part of the library. Do not change a statement; if one
  looks false, stop and say why.
- Before proving a step, search Mathlib, RTB (`.lake/packages/RischTragerBronstein`) and this library for it and import it. No copies, also not of small
  list lemmas: `getD_map_lt`, `lin_*`, `constNull`, `RingHom.IsIntegralElem.*` exist.
- Programs are plain `def`s on codes, without `noncomputable` or `Classical`; proofs are separate theorems.
- No `sorry`, `axiom`, `partial`, `native_decide`, no unbounded search in the library; no new packages.
- Files, commit messages and branch names hold only the mathematics and code of this library. Commit trailers name no model version.
- Check a file with `lake env lean File.lean`; at the end add it to `VerifiedRisch.lean` and run `./check.sh` (10–12 minutes).
- Name files by their content; check first that the name is free (`ls VerifiedRisch | grep -i NAME`).
- If a declaration times out at `whnf` at its first line, state it for a general `CField`, and `unfold` definitions instead of leaving them to unification.

## Branches

| Piece | Brief | Branch |
|---|---|---|
| 1 | merged: `SolSpanBase.lean` | |
| 2 | merged: `FactorKt.lean` | |
| 3 | merged: `FactorAlg.lean` and the files it imports | |
| 4 | merged: `StepTable.lean`, `PrdeAlg.lean` | |
| 5 | merged: `HoldsConstExt.lean` | |
| 6 | merged: `AlgLdr.lean` | |
| 7 | merged: `ResFields.lean` | |
| 8 | `piece8_finite_denominators.md` | `above-roots-finite-den` |
| 9 | `piece9_algebraic_closure.md` | `above-roots-closure` |
| 10 | `piece10_change_of_base.md` | `above-roots-change-base` |
