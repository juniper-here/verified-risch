# Piece 2: the derivative with respect to a uniformizer is regular

**Statement:** `div_dX_mem` (see `Statements.lean`). **Branch:** `flat-residues-unif`.

For a place v of the function field L/K (a valuation subring containing K, not all of L), a uniformizer π, and x in v,
the quotient dX x / dX π lies in v. Here dX is any nonzero K-derivation of L (if dX π = 0 the quotient is 0).

Route: L/K is finitely generated of transcendence degree 1, so v is a discrete valuation ring. The K-derivations of L form a
one-dimensional L-space, so dX = (dX π)·∂π, where ∂π is the derivation with ∂π π = 1, and it is enough to show ∂π x ∈ v.
Show ∂π maps v into v: write x = a₀ + π·y with a₀ a lift of the residue of x, and use that the residue field is finite over K
(algebraic elements of L over K, separable in characteristic 0, are killed by ∂π), then argue by the valuation.

This piece may be too large for one session. If it does not close, push what is proved with the open step stated as a
separate lemma (no `sorry`: state it as a hypothesis of a helper lemma) and report where it stopped.
