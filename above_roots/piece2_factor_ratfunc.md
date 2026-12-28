# Piece 2: factors over K(t)

**Statements:** `facKt`, `facKt_spec`. **New file:** `VerifiedRisch/FactorKt.lean`. **Imports:** `FinExt`, `KtRoots`, `R2NormStep` or RTB's polynomial gcd over fields.

Any correct total procedure will do. It has to be usable: no enumeration of all combinations of factors at many points.

**Suggested way**, for p over K(t):
1. Make p squarefree (p / gcd(p, p′)) and, as in `KtRoots` (`splitLead`, `scaleLow`), monic with coefficients in K[t]. Monic factors then have coefficients in
   K[t] (Gauss, `IsIntegrallyClosed`), of bounded degree in t.
2. Find an integer a with p(a, Y) squarefree: all but finitely many work (the discriminant is a nonzero polynomial in t; its degree bounds the search).
3. Factor p(a, Y) over K. For an irreducible factor m₁ let K₁ = K[Y]/(m₁) (`algM`). The class of Y is a simple root of p(a, Y), so it lifts to a root θ̂ of p modulo
   (t − a)^N by linear lifting, one coefficient at a time.
4. The irreducible factor g of p with m₁ | g(a, Y) is the polynomial of least degree in Y, with coefficients in K[t] of bounded degree, that θ̂ kills modulo
   (t − a)^N: linear algebra over K, after writing elements of K₁ in the basis 1, Y, …. N is larger than the degree in t of the resultant of two such polynomials.
5. Each factor is checked by division, so soundness is immediate; the statement also needs irreducibility and completeness.

A recombination of lifted factors over subsets is fine too, if it is easier to prove.
