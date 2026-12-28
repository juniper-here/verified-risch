# Piece 7: the residue fields of a finite algebra

**Statements:** `resFields`, `resFields_spec`. **New file:** `VerifiedRisch/ResFields.lean`. **Imports:** `FinExt`, `MixNull`, `R2PrimEltSpec`.

A is an algebra of dimension n over K, given by its table. It need not be reduced (it is the residue algebra at infinity, and ramified places make nilpotent elements).

1. The nilradical N of A is the kernel of the trace form (characteristic 0): x ∈ N exactly when Tr(x bᵢ) = 0 for all i. The traces are read off the table; `linNull` gives a spanning list of N. In
   each vector of `constNullIdx` one free index has entry 1 and the other free indices have entry 0, so the bⱼ with j not free are a basis of A/N, and the vectors tell how to rewrite the others.
   (Any other way to N is fine. Mathlib: `Matrix.isNilpotent_trace_of_isNilpotent` for one direction. For the other: over the reduced algebra the trace form is nondegenerate, for example from
   `R2PrimEltAlg.formallyEtale_of_isReduced`.)
2. The table of A/N in that basis; `primElt` with `primElt_isSome` gives v with a squarefree characteristic polynomial m, so A/N = K[Y]/(m), and coordinates convert as in `toPowers`.
3. The mⱼ ∈ fac m, each polynomial once (compare codes by the zero test on the difference), are the residue fields: ρⱼ is reduction modulo mⱼ. Every maximal ideal contains N and is the kernel of one ρⱼ.
4. u for mⱼ: a polynomial s·(m/mⱼ) in v with s·(m/mⱼ) ≡ 1 modulo mⱼ (extended gcd), lifted to A by zeros at the free indices.

n = 0 and A = 0 are allowed: then the list is empty.
