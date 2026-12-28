# Flat residues: open pieces

Working files for the branch `flat-residues`; to be removed when the pieces are proved.

`VerifiedRisch/FlatResidue.lean` sets up a curve over a function field K/C (`CurveData`), places, uniformizers, orders and
residues stated through valuation subrings, flat classes, and the kernel statement `MKICurve0`: a degree-0 divisor whose
residues are those of a flat class with no flat part of the second kind is the divisor of a function, up to a multiple.
RTB's `Manin.MKT` is the case C = K with one derivation.

The three pieces below are small lemmas in the same file. All three pieces are proved; `Statements.lean` no longer holds open statements.

| Piece | Statement | New branch | Size (lines) | Brief |
|---|---|---|---|---|
| 1 | `comm_of_separable` (done, merged) | `flat-residues-commute` | 85 | `piece1_commute.md` |
| 2 | `div_dX_mem` (done, `VerifiedRisch/FlatResidueUnif.lean`) | `flat-residues-unif` | ~520 with helpers | `piece2_uniformizer.md` |
| 3 | `hasResidue_logDeriv` (done, `VerifiedRisch/FlatResidueUnif.lean`) | `flat-residues-unif` | ~45 | `piece3_log_residue.md` |

Common rules for every piece:
- Branch off `flat-residues`; add the theorem to `VerifiedRisch/FlatResidue.lean`, before `end VerifiedRisch.FlatResidue`,
  with the exact statement from `Statements.lean` (move it into the namespace; do not change hypotheses or conclusion).
- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`.
- Import and reuse Mathlib, RTB and verified-risch; no copies of existing lemmas.
- `lake build VerifiedRisch.FlatResidue` must pass; run `./check.sh` before pushing.
- Push only your own new branch; never push to `flat-residues` or `main`.
- Commit messages and files describe the mathematics only.
- Report the commit hash, line count, and anything that blocked you.

Pieces 2 and 3 are proved in `VerifiedRisch/FlatResidueUnif.lean` with the statements unchanged. Route for piece 2:
`π` is transcendental over K and L is algebraic over K(π) (transcendence degree one); each x ∈ v satisfies a primitive
relation P(π, x) = 0, whose reduction at π = 0 gives g ∈ K[S] with g(x) in the maximal ideal and g'(x) a unit; a
derivation δ with δπ = 1 is bounded on elements integral over K[π] (trace-dual basis), and every x ∈ v is b/s with
b, s integral and s a unit (partial sums of the relation), so π^N δ(v) ⊆ v; descent from g(x) = πu lowers N to 0.
The hypotheses `hXt` and `dX X = 1` are not used by the proofs.
