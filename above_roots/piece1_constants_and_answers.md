# Piece 1: the equation over constants, and the two forms of its answer

**Statements:** `constSol` to `facRat_spec`. **New file:** `VerifiedRisch/SolSpanBase.lean`. **Imports:** `FinExt`, `ConstNull`, `Base`, RTB's `Computable/KronComplete`.

1. `constSol`: K has derivation zero, so K[y]/(F) has too (an algebraic element z has P(z) = 0 with P separable, so P′(z)·z′ = 0). The equation is
   a z = Σ cⱼ bⱼ. Write z = Σ_{i<n} zᵢ yⁱ with zᵢ ∈ K; all zᵢ and cⱼ are constants. Reduced modulo F (`GPoly.algRed`), the coefficients of a yⁱ and bⱼ give a linear
   system over K in m + n unknowns. `constNull` gives a basis of its solutions; each vector is a pair (c, z). `algRow_iff` (`AlgLevel`) and
   `expandRows` turn an equation in K[y]/(F) into rows over K.
2. `solRows`: one row per j < m: [−1 at j], then the codes `[cₚⱼ]` for the parameters d. The constants of K[y]/(F) come from K by `hconst`
   (`sem_singleton` for the codes).
3. `solOfPrde`: `P.prde a bs = (hs, rows)`; `constNull P.O (m + hs.length) rows`; a vector v gives the pair (first m entries, Σ v_{m+l} h_l).
4. `facRat`: `Kron.factorQ` with `factorQ_spec`; make the factors monic. Its input conditions (positive degree, integer coefficients) are met by scaling.

`SolSpan` also asks that every entry of a listed `c`, at every index, is a constant; `constNull_spec` gives this for its vectors.
