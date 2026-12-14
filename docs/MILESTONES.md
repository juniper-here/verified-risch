# Milestones

2026-12-14. Milestone 1 is the input class of docs/DESIGN.md, section 3:

    C(x) ⊆ C(x, y) ⊆ C(x, y)(t₁) ⊆ … ⊆ C(x, y)(t₁, …, tₙ)

with C = ℚ or a number field, y at most one algebraic generator over C(x), each tᵢ an exp or log,
the tower reduced, and no root above any tᵢ. It is split into steps that each end in a stated and
proved Lean theorem. DESIGN.md stays the authority on methods; this file only orders the work.

Rules for every step:
- **Done means:** the step's theorem is proved, `./check.sh` passes (no `sorry`, standard axioms
  only for general theorems), and small `#eval` examples run.
- **Computable:** algorithms are executable functions on explicit data, with a theorem that they
  agree with Mathlib's mathematics (D1).
- **RTB:** used only behind our interfaces, as a lake dependency pinned to `abeb546`, importing the
  modules a step needs. No RTB code is copied into this repository, since RTB has no license yet.
  Each step says what it takes from RTB.

## Dependencies and the two guards

The user's rule (2026-12-14): reuse anything that exists, RTB included, as long as it does not
change our architecture. Dependencies are pinned in `lakefile.toml`:

| library | pinned at | license | what we take |
|---|---|---|---|
| RischTragerBronstein (RTB) | `abeb546` | none yet | the specification, Liouville, computable fields and polynomials, Kronecker factorization, null spaces, curves |
| CompPoly (Verified-zkEVM) | `572f997`, its last commit on Lean/Mathlib v4.34.0 | Apache-2.0 | polynomials with a ring isomorphism to Mathlib's, gcd, dense kernels |

Mathlib and Batteries have nothing computable here: Mathlib's `Polynomial`, `resultant`,
`gcd` and matrix rank are noncomputable.

Two guards apply to every dependency:
1. **Version fit, checked first.** A library must build against our pinned Lean and Mathlib
   (v4.34.0). If one only exists for another version, we report the porting cost before using it,
   and never fork it silently. CompPoly's current version needs v4.36.0; its pinned commit is the
   last on v4.34.0, so it builds unchanged.
2. **Axioms, in CI.** `check.sh` runs `#print axioms` on every theorem of ours and fails on
   anything beyond `propext`, `Classical.choice` and `Quot.sound` (`native_decide` only in labelled
   example modules). This is transitive, so a `sorry`, an extra axiom or `native_decide` inside a
   dependency fails it. `@[implemented_by]` and `@[extern]` change compiled code without changing
   what is proved, so `scripts/dep_scan.py` fails if any dependency file we import uses them or
   declares an axiom.

## Milestone 1

The order follows the skeleton: the interface first, then the shared tools, then the monomial
extension (which ends in a complete decision for exp/log towers over C(x)), then the curve, then
the two combined. The curve steps (1.9–1.11) depend only on 1.1–1.4, so they can start in
parallel with 1.5–1.8.

**1.1 Specification and interface.**
- *Theorem:* the field interface (`RischField`) is defined, with its four procedures and their
  specifications (arithmetic with a zero test, integration, the parametric RDE, the parametric
  log-derivative problem), and the constant field ℚ with the zero derivation is an instance.
  A "not elementary" answer implies `¬ HasElementaryIntegral`.
- *RTB:* `Elementary/Defs` (what "elementary integral" means), `Liouville/Strong` (the strong
  Liouville theorem) and `Computable/CField` (computable models of differential fields), about
  3k lines in all.
- *Done (2026-12-14):* `VerifiedRisch/Spec.lean` (`RischOps`, `RischField`, `IntSpec`,
  `PRDESpec`, `LogDerivRelSpec`) and `VerifiedRisch/Base.lean` (`ratRischField`). The log part's
  specification quantifies over every differential extension in which its polynomials split.
  For a field whose derivation is zero, `not_hasElementaryIntegral_of_deriv_eq_zero` proves the
  "not elementary" answer from the strong Liouville theorem. Not yet proved: that an answer with
  a nonempty log part is an elementary integral (needs a log extension; with step 1.5).

**1.2 Polynomials over a computable field.**
- *Theorem:* division with remainder, gcd with Bézout cofactors, Yun's squarefree factorization
  and the resultant on computable polynomials agree with Mathlib's `Polynomial`.
- *Reuse:* over the constants (a field with decidable equality): CompPoly's `CPolynomial`
  (ring isomorphism to `Polynomial`, division, `xgcd` equal to Mathlib's gcd, derivative) and RTB's
  `CPoly` (resultant equal to Mathlib's `resultant`, squarefree part). Over tower levels, whose
  codes are not canonical: RTB's `GPoly`, `GEuclid` and `GBezout`. New: Yun's factorization and glue.

**1.3 Algebraic constants by dynamic evaluation (D2).**
- *Theorem:* a computation over ℚ[z]/(p), p squarefree, that splits p when a zero test meets a
  zero divisor, returns branches whose results are correct at every root of their factor of p.
  First use: the gcd of two polynomials with algebraic coefficients.
- *Note:* this fixes how every later procedure handles constants, so it may adjust the interface
  of 1.1 (zero tests that can split).
- *Open choice, settled at the start of this step:* nothing reusable implements dynamic evaluation,
  and every library above assumes a genuine field. RTB has complete Kronecker factorization over ℚ
  with irreducibility certificates (`Kronecker`, `KronComplete`). Factoring the modulus into
  irreducibles makes each ℚ[z]/(q) a genuine field, so all the reused code applies unchanged;
  number fields then need Trager's norm method on top. That may now be less work than D2.
- *Reuse:* RTB's Kronecker factorization if factoring wins; nothing otherwise.

**1.4 Linear algebra (5c).**
- *Theorem:* Gaussian elimination returns a basis of the solution space of A·x = b over a
  computable field, under dynamic evaluation; and the solutions with rational coordinates, for
  the structure theorem.
- *Reuse:* CompPoly's dense kernel basis (`homogeneousKernelBasis`, sound and complete) and RTB's
  `NullSpace` and `LinSolve` (complete, including "no solution over any extension"). New: glue,
  and rational coordinates over a number field.

**1.5 Monomial extension, rational part and log part (M1–M3).**
- *Theorem:* for K(t) with t a monomial over a `RischField` K, the canonical split, Hermite
  reduction and Rothstein–Trager return g and a log part (a sum over the roots of a polynomial)
  with f − g′ − (log part)′ a polynomial in t (Laurent for exp), or prove ∫f is not elementary.
- *RTB:* reference only (its residue test is for fixed tower shapes).

**1.6 Parametric RDE over K(t), without cancellation (4a–4g, 5a).**
- *Theorem:* weak normalization, the normal and special denominators, the degree bound, SPDE
  and the no-cancellation cases are correct, so the parametric RDE over K(t) reduces to K's
  procedures except in the cancellation cases.
- *RTB:* reference for the bounds (its tower RDEs, `integrateTF`).

**1.7 Structure theorem and log-derivative problem (2a, 5b; D4).**
- *Theorem:* the parametric log-derivative test in K(t) is correct, and so is deciding whether a
  new exp or log is algebraic over the tower (with the rewrite when it is).
- *RTB:* reference only.

**1.8 Cancellation cases and the monomial instance (4h, P1, X1, X2, R).**
- *Theorem A:* if K is a `RischField`, so is K(t) for t = log u or exp u in a reduced tower.
  Corollary: a complete decision, with the antiderivative, for every exp/log tower over C(x).
- *RTB:* none beyond 1.1.

**1.9 Puiseux and integrality layer (A1–A3; D5).**
- *Theorem:* certified Puiseux expansions at the roots of the discriminant and at infinity,
  found by a search proved to terminate, and integrality of W(x, y)/disc read as linear
  conditions on W's coefficients.
- *RTB:* `Curves/` (the ansatz with degree bounds, certified Puiseux branches), adapted behind
  our interface to number-field constants.

**1.10 Integration on a curve over the constants (2c, A4–A6).**
- *Theorem:* algebraic generators over C(x) merge into one (primitive element, geometric
  irreducibility), and for f in C(x, y) the algorithm returns the algebraic part and log part,
  or proves ∫f is not elementary (residues to divisors, torsion by reduction at two primes,
  principality by linear algebra).
- *RTB:* `Curves/` (`decideRF`, `decideLog`), `Torsion/` (`PicFinite`, reduction at primes).

**1.11 The curve as a base field (RDE on a curve over the constants).**
- *Theorem:* C(x, y) is a `RischField`: its parametric RDE and log-derivative test are correct,
  with bounds from the Puiseux expansions (Davenport 1984).
- *RTB:* reference (`elM_decides_any` covers exp/log over a curve over ℚ).

**1.12 Milestone theorem.**
- *Theorem:* for every f in a tower of the milestone's class, `integrate` returns an elementary
  g with g′ = f or a proof that ∫f is not elementary. Follows from Theorem A applied over
  C(x, y). Done-test also includes the DESIGN.md examples: exp(√x)/√x and log(x)·√(x³ + 1)
  inside, √(x + eˣ) rejected by the class check.

## After milestone 1 (rough)

- **Milestone 2, the mixed case (A7):** roots above an exp or log. An integral basis over K[t],
  Hermite reduction by Bronstein's system (S), the RDE on a curve over a transcendental field
  (Bronstein 1990, pp. 161–170), torsion over a function field. 30–80k lines.
- **Milestone 3, one theorem about real functions:** a verified parser, the rewrite of trig into
  exp and log, and a theorem that the typed formula's function realizes the tower (G3).
- **Then the "Once it works" extras** from the coverage chart: real forms, tan and atan,
  special functions, other constants, faster methods.
