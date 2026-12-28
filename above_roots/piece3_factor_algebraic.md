# Piece 3: factors over K[y]/(F)

**Statements:** `facAlg`, `facAlg_spec`. **New file:** `VerifiedRisch/FactorAlg.lean`. **Imports:** `FinExt`, `R2PrimEltSpec`, and `StepTable` (in the library on `above-roots`).

Trager's method, with the primitive element theorem of this library in place of a norm and a shift. L = K[y]/(F), p ∈ L[Z].

1. Replace p by its monic squarefree part p₁ (p divided by gcd(p, p′), `GPoly.gcd` over `algM`). It has the same irreducible divisors.
2. A = L[Z]/(p₁) is a reduced finite K-algebra. `stepTab` gives its table, and `primElt` with `primElt_isSome` gives v ∈ A whose characteristic polynomial m over K is squarefree. Then m is
   the minimal polynomial of v and A = K[v] (compare dimensions).
3. For each m_j ∈ fac m put q_j = the monic gcd over L of p₁ and m_j(v(Z)), v written as a polynomial in Z over L, with reduction modulo p₁ in every step.

Proof of `complete`: an irreducible monic g | p₁ gives a field A/(g), in which m(v) = 0, so m_j(v) = 0 for some j, that is g | q_j. Proof of `irr`: L[Z]/(q_j) = A/(m_j(v)) = K[Y]/(m_j) is a field.
So q_j is irreducible, and g = q_j.
