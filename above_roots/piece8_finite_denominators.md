# Piece 8: denominators at the finite places, for a coefficient on the curve

**Statements:** `rdeDenL`, `rdeDenL_spec`. **New file:** `VerifiedRisch/R2DenL.lean`. **Imports:** `R2BoundFin`, `R2BoundDen`, `R2Decide`, `NewConst`.

`R2BoundFin` has this bound for a coefficient in K(t). Now a lies in L. Notation: v is a place of L over an irreducible p ∈ K[t] with p ∤ p′ (every p, except t for an exponential: `NoNewConst`),
e = v(p), y a solution of order m < 0 at v, g the right-hand side. At a normal place y′/y has order exactly −e (`normal_logDeriv`), and p·y′/y ≡ (m/e)·p′ modulo v (`order_identity`).

**The bound.**
1. v(a) < −e gives m = v(g) − v(a) > v(g). v(a) > −e gives m = v(g) + e > v(g).
2. v(a) = −e: either again m = v(g) + e, or the leading terms cancel, and then the residue of a is known: with A the squarefree kernel of the denominator of a (without t for an exponential) and A′ its
   derivative in K[t] (`implicitDeriv`), A a / A′ ≡ −m/e modulo v. So ρ = −m/e is a positive rational number and a value of h = A a / A′ at v; p^⌈ρ⌉ is enough for y at v.
3. So D = (common denominator of the gⱼ)·A^N with N at least every positive rational value of h at a place over A.

**The rational values of h.** Other places over the same p may be poles of h, so h itself has no characteristic polynomial modulo A. Take q = 1/(h − λ) for an integer λ ≤ 0 that is not a value of h over A. Then q
has no pole over A, and q ≡ 1/(ρ − λ) at v. The values of q over A are roots of a nonzero polynomial over K: either `resPoly` for the divisor A and G = q·dA/dt (`resPoly_root`, `resPoly_ne_zero`), or the resultant in t of A and
the characteristic polynomial of q over K(t), whose coefficients have no pole over A. `P.ratRoots` finds the rational ones.

**The choice of λ.** Only finitely many λ are values. Search λ = 0, −1, −2, … up to a proved bound (the number of places over A is at most n·deg A) and test that q has no pole over A (`toW` coordinates in the integral
basis, or the coefficients of the characteristic polynomial). `rdeDenL` takes no proof as an argument, so `Nat.find` with an existence proof does not fit.

Elements and their arithmetic: `elMul`, `elInv`, `elPoly` with `elMul_spec`, `elInv_spec`, `elPoly_spec`.
