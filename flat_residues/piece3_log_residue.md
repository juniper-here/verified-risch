# Piece 3: a logarithmic derivative has its order as residue

**Statement:** `hasResidue_logDeriv` (see `Statements.lean`; same one-variable setting as piece 2). **Branch:** `flat-residues-logres`, based on piece 2's branch.

Route: from `OrdEq v u n` take π and w with u = πⁿ w, v.valuation w = 1. Then
dX u / u = n·dX π / π + dX w / w. Take f = 0 in `HasResidue`. The remainder is (dX w / w) / dX π = (dX w / dX π)·w⁻¹,
which lies in v by piece 2 (w ∈ v) and because w⁻¹ ∈ v (valuation 1). Also handle π from `OrdEq` versus the uniformizer
chosen in `HasResidue` (use the same one).
