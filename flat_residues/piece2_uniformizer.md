# Piece 2: the derivative with respect to a uniformizer is regular

**Statement:** `div_dX_mem` (see `Statements.lean`). **Branch:** `flat-residues-unif`.

L is a function field of one variable over K: there is X transcendental over K with L algebraic over K(X), and
dX X = 1 (so dX is d/dX). For a place v of L/K (a valuation subring containing K, not all of L), a uniformizer π, and
x in v, the quotient dX x / dX π lies in v.

The first version of this statement assumed only that L/K is finitely generated. That is false in two variables:
L = K(s, t), v the t-adic ring, π = t, dX = ∂s + t∂t, x = s gives dX x / dX π = 1/t. The present hypotheses exclude it.

Route: L/K has transcendence degree 1, so v is a discrete valuation ring. The K-derivations of L form a one-dimensional
L-space (L is separable algebraic over K(X), so a K-derivation is fixed by its value at X), and π is transcendental over K
(it has positive valuation), so dX π ≠ 0 and dX = (dX π)·∂π, where ∂π is the derivation with ∂π π = 1, and it is enough to show ∂π x ∈ v.
Show ∂π maps v into v: write x = a₀ + π·y with a₀ a lift of the residue of x, and use that the residue field is finite over K
(algebraic elements of L over K, separable in characteristic 0, are killed by ∂π), then argue by the valuation.

This piece may be too large for one session. If it does not close, push what is proved with the open step stated as a
separate lemma (no `sorry`: state it as a hypothesis of a helper lemma) and report where it stopped.
