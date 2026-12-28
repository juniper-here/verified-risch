# Piece 3: factors over K[y]/(F)

**Statements:** `facAlg`, `facAlg_spec`. **New file:** `VerifiedRisch/FactorAlg.lean`. **Imports:** `FinExt`, `AlgLevel`, `NfRoots`.

Trager's method; `NfRoots.lean` has it for roots over a number field, with the same norm.

1. L = K[y]/(F), p ∈ L[Z]. Make p squarefree and monic.
2. For an integer s let N_s(Z) ∈ K[Z] be the norm of p(Z − s y). For all but finitely many s it is squarefree; bound the number of bad s by the number of pairs of
   roots, (n·deg p)², so the search is finite.
3. If N_s = Π gᵢ over K, the irreducible factors of p(Z − s y) are the gcd(p(Z − s y), gᵢ) over L (`GPoly.gcd` over `algM`); shift back and make monic.

Reuse: norms as determinants or characteristic polynomials (`charPolyK`, `mulMatK`, `R2PrimEltAlg.exists_squarefree_charpoly`), and Mathlib's `Algebra.norm`. In
Mathlib terms: for an irreducible factor q of p over L, the norm of q is a power of an irreducible polynomial over K; squarefree makes it irreducible.
