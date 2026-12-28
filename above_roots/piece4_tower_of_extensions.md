# Piece 4: a finite extension of a finite extension

**Statements:** `stepTab`, `stepTab_spec`, `algSol`, `algSol_spec`. **New files:** `VerifiedRisch/StepTable.lean` (first, piece 3 imports it) and `VerifiedRisch/PrdeAlg.lean`. **Imports:** `FinExt`, `R2PrimEltSpec`.

L = K[y]/(F), E = L[z]/(G). E is a finite separable extension of K, so E = K(v) for some v = z + s y, and E ≅ K[Y]/(H) with H the characteristic polynomial of v
over K. `PrdeCl M` applies to H.

1. `stepTab`: the table of L[z]/(G) over K in the basis yⁱ zʲ, for any monic G. The entry for two basis elements is their product, reduced modulo G and F, read in coordinates
   (compare `resTableG`). Push this file as soon as it is done. For E, `primElt` and `primElt_isSome` give v with a squarefree characteristic polynomial H, which is then the minimal
   polynomial of v: monic and irreducible.
2. Codes both ways: Σ hₖ Yᵏ ↦ Σ hₖ vᵏ, and back by linear algebra (`toPowers`, `powsK` and their specifications in the curve files, or a linear system over K).
3. The K-isomorphism respects the derivations: both are the unique extension of K's (`Differential.algHom_deriv`).
4. `SolSpan` moves along the isomorphism. The coefficients cⱼ are constants of L in the new statement and of K in the old one: the same by `hconst`; write the code
   of a constant of K as `[c]`.

`SolSpan` also asks that every entry of a listed `c`, at every index, is a constant; the old list gives it.
