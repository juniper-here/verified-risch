# Piece 1: commutation from separability

**Statement:** `comm_of_separable` (see `Statements.lean`). **Branch:** `flat-residues-commute`.

Two derivations that commute on K and at X commute on L, when L is separable algebraic over K(X).

Route: restrict both to ℤ-derivations of L. The bracket ⁅d, dX⁆ is a ℤ-derivation of L. It vanishes on K (hypothesis `hK`)
and on X (`hX`), hence on K(X) (it is a derivation, so it vanishes on the subring generated and on quotients). A derivation
that vanishes on the base of a separable algebraic extension vanishes: for x ∈ L with minimal polynomial p over K(X),
0 = D(p(x)) = p′(x)·D x, and p′(x) ≠ 0. Look for Mathlib lemmas on derivations and separable extensions
(`Derivation.eq_of_...`, `Algebra.IsSeparable`, `minpoly`, `aeval_derivative`) before writing your own.
