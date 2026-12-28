# Piece 2: factors over K(t)

**Statements:** `facKt`, `facKt_spec`. **New file:** `VerifiedRisch/FactorKt.lean`. **Imports:** `FinExt`, `KtRoots`.

Interpolation at the points t = 0, 1, …, B. It needs no squarefree polynomial, no search for a good point, no lifting and no resultant.
Neither this library nor RTB has factoring over K(t); RTB's `Kron.factorQ` works over ℚ in the same way.

**Route**, for p ≠ 0 over K(t) of degree d in Y:
1. Clear denominators and scale, as `ktRoots` does (`comDen`, `splitLead`, `scaleLow`): P(Y) = lᵈ p(Y/l)/lead is monic with coefficients in K[t]. A monic divisor g of p of degree e
   corresponds to the monic divisor G(Y) = lᵉ g(Y/l) of P over K(t).
2. G has coefficients in K[t] (Gauss: `IsIntegrallyClosed.eq_map_mul_C_of_dvd`). With P = G·H in K[t][Y], the degree in t of G is at most that of P, call it B (degrees in t add up;
   `Polynomial.Bivariate.swap`).
3. For a = 0, …, B the value G(a, Y) is a monic divisor of P(a, Y) in K[Y]. List all monic divisors of a monic q ∈ K[Y] from `fac`: a monic divisor is 1, or f·D with f ∈ fac q and D a monic
   divisor of q/f. Recursion on the degree. No squarefree condition is needed.
4. For each e ≥ 1 and each choice of one divisor of degree e at every point, interpolate the coefficients in t (Newton: G = D₀ + t·G₁, where G₁ takes the values (Dₐ − D₀)/a at a = 1, …, B, and recursion over
   the list of points). Scale back to g and keep it if it is monic and divides p (`GPoly.divMod` over K(t)). These are **all** monic divisors of p of positive degree, up to the choice of code.
5. A divisor is irreducible exactly when no listed divisor of smaller degree divides it. Return those.

**Cost.** Only equal degrees are combined, so one point where P(a, Y) is irreducible settles the matter. In bad cases the number of choices is exponential in B. That is accepted
here; the statement does not fix the method, so a faster one can replace it. Two cheap improvements, if they stay short: leave out degrees e that
some point excludes before any interpolation, and avoid listing a divisor once per order of its factors.
