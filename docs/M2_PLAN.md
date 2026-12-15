# Milestone 2: plan and survey

Started 2026-12-15. Milestone 2 is the mixed case (A7 in DESIGN.md): an algebraic curve over an
exp or log level. First it removes the curve-certificate enumeration from milestone 1, using a
proved Puiseux layer that the mixed case needs anyway.

## Steps

1. Survey of RTB (below).
2. A proved Newton–Puiseux layer over any computable field of characteristic 0 with a complete
   root finder: truncated branches that satisfy the curve to the stated precision, all of them,
   with a precision bound computed from the input.
3. Prove that the curve certificate builder succeeds; delete `decideEnumKW`, `brSearch` and the
   fallback in `CurveFirst`.
4. Integral basis over K[t], normal at infinity.
5. Hermite reduction on a curve over K(t) (Bronstein 1990, system (S)).
6. Residues and torsion over a function field.
7. The Risch equation on a curve over K(t) (Bronstein 1990, pp. 161–170).
8. Curves over exp and log levels as levels of the tower; the milestone theorem extended.

Curve tests use `y² = x` while root finding in number fields of degree 4 and more is slow
(about 7 minutes per integral on `y² = x³ + 1`, nearly all in RTB's root finding). Root finding
is revisited at step 2 or 3, possibly with our own norm-based factoring.

## Survey of RTB (step 1)

- **The automatic pipeline is not proved to succeed.** `puiseuxAt`, `branchCert`,
  `autoCurveProb`, `autoGlobal`, `probeMissing` and `autoCoord` carry no completeness lemmas;
  `AutoPuiseux.lean` says its output is only checked. One piece is proved:
  `autoPlaceData_isSome` (`Torsion/PlaceComplete.lean`), the search for the multiplier `m_p`
  at a prime passing the global checks.
- **Existence is proved, not construction.** `exists_branchCert` (`Torsion/CertExistPt.lean`)
  gets branch certificates from `puiseux_split` (`Curves/Puiseux.lean`), which is Newton–Puiseux
  as an existence theorem in `K⟦T⟧` over an algebraically closed field, by induction with Hensel's
  lemma on a Hasse derivative. `exists_globalCert`, `exists_ibCert` and `exists_basis` give
  integral bases the same way. Our `certExistsK_of_curve` combines these, which is why
  milestone 1 needed a search.
- **Consequence for step 3.** Proving RTB's builders would mean proving properties of code with
  fixed fuel that we can't change. Our own proved Newton–Puiseux (step 2), generic over the
  field, is the better base: the mixed case needs Puiseux expansions over algebraic extensions
  of K(t) anyway (DESIGN.md, A7). The hard part is a computed precision that provably separates
  the branches (a discriminant-valuation bound).
- **RTB's mixed-case coverage.** RTB decides many special mixed cases: Kummer radicals over one
  exp or log level (`kp`, `ke`, `kq`, `kx`, `kr`, `ky`, `kv`, `kz` deciders), non-Kummer curves
  `θⁿ + Σ aᵢ(t) θⁱ = 0` over a log or exp level with restricted shapes at infinity (`NK*`),
  square roots of cubics over an exp level (the Mordell–Weil case, `kxAuto_decides`), and towers
  of exp and log over a curve over the constants (`elM_decides_any`). The general case, a curve
  given by its equation over an exp or log level, is not covered (GAPS.md, G1). Steps 4–7 check
  RTB's generic lemmas at each step before writing our own; `Mixed/NKIntBasis.lean` has an
  unproved Trager integral basis for curves over ℚ.
