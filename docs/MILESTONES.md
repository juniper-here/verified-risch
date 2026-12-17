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
- **RTB:** used only behind our interfaces, as a lake dependency pinned to `133e4b9`, importing the
  modules a step needs. No RTB code is copied into this repository (RTB is Apache-2.0 since its commit `680e258`).
  Each step says what it takes from RTB.

## Dependencies and the two guards

The user's rule (2026-12-14): reuse anything that exists, RTB included, as long as it does not
change our architecture. Dependencies are pinned in `lakefile.toml`:

| library | pinned at | license | what we take |
|---|---|---|---|
| RischTragerBronstein (RTB) | `133e4b9` | Apache-2.0 | the specification, Liouville, computable fields and polynomials, Kronecker factorization, null spaces, curves |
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
   what is proved, so `scripts/dep_scan.py` fails if any file of ours uses them, and
   `scripts/DepCode.lean` fails if anything our declarations use from a dependency, transitively,
   uses them, is `partial`, `unsafe` or `opaque`, or is an axiom.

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
- *Theorem:* division with remainder, gcd with Bézout cofactors and the squarefree part on
  computable polynomials agree with Mathlib's `Polynomial`.
- *Reuse:* this step is already done in the dependencies. Over tower levels (codes that are not
  canonical): RTB's `GPoly`, `GEuclid`, `GEuclidDegree` and `GBezout` (division, gcd, Bézout,
  exact division, all proved against Mathlib for any computable model), and `CFrac` and
  `TowerLevels` (computable models of `K(t)` and of towers of any height). Over the constants:
  CompPoly's `CPolynomial` and RTB's `CPoly`. Yun's factorization is not needed, because RTB's
  Hermite reduction is Mack's linear version, which needs only the squarefree part. Resultants
  are not needed if the log part uses the residue form (1.5).
- *Found 2026-12-14:* earlier notes called RTB's tower-level code "fixed tower shapes". The `G*`
  modules and `TowerLevels` are generic in the computable model, so they apply at every level.

**1.3 Constants: ℚ or a number field, by factoring (D2, decided 2026-12-14).**
- *Theorem:* ℚ[z]/(q), for q certified irreducible, is a computable field with an exact zero test
  and the zero derivation; and Trager's norm method factors a polynomial over it.
- *Reuse:* RTB's `NFC`/`NFK` (number fields as computable fields) and its complete Kronecker
  factorization over ℚ (`Kronecker`, `KronComplete`). New: Trager's norm method.
- *When:* with the residue form (1.5) the exp/log part never adjoins new constants, so only
  number-field arithmetic for constants given in the input is needed before 1.9 (RTB's `NFC`,
  with q's irreducibility certified by Kronecker). Trager's norm method is first needed by the
  curve steps (1.9–1.11). It is built then, or dynamic evaluation instead if the mixed case
  (milestone 2) turns out to need it anyway, so that only one of the two is ever built. The
  constants sit behind their own interface (D2).
- *Dropped:* dynamic evaluation, now a later speed-up (DESIGN D2 says where it would be needed).
- *Integer roots over a number field (D6):* the field interface's `intRoots`. Write a coefficient
  of p in the basis 1, z, …, z^(d−1), so p = Σⱼ pⱼ zʲ with pⱼ ∈ ℚ[X]. For an integer n, p(n) = 0
  exactly when every pⱼ(n) = 0, since the pⱼ(n) are the coordinates of p(n). So take the integer
  roots of one nonzero pⱼ (`ratIntRoots`, already exact over ℚ) and keep those where p(n) = 0.
  Needs only that coordinates in the basis are unique, which RTB's reduced number-field codes
  give. Small (well under 1k lines). Over ℚ it is done (`RatIntRoots.lean`).
- *Rational roots, rational null spaces and the log-derivative test over a number field (D7):*
  `ratRoots` and `ratNull` work coordinate by coordinate in the same way. The log-derivative
  test also needs its residue step generalised: with constants beyond ℚ, a residue can be
  irrational, and "this residue is rational" becomes linear conditions on the coordinates in the
  basis. Moderate; planned with the rest of this step.

**1.4 Linear algebra (5c).**
- *Theorem:* Gaussian elimination returns a basis of the solution space of A·x = b over a
  computable field; and the solutions with rational coordinates, for
  the structure theorem.
- *Reuse:* CompPoly's dense kernel basis (`homogeneousKernelBasis`, sound and complete) and RTB's
  `NullSpace` and `LinSolve` (complete, including "no solution over any extension"). New: glue,
  and rational coordinates over a number field.

**1.5 Monomial extension, rational part and log part (M1–M3).**
- *Theorem:* for K(t) with t a monomial over a `RischField` K, the canonical split, Hermite
  reduction and the residue test return g and a log part with f − g′ − (log part)′ a polynomial
  in t (Laurent for exp), or prove ∫f is not elementary.
- *Proposed method (2026-12-14):* the residue form instead of Rothstein–Trager. After Hermite
  reduction the remaining fraction is b/s with s squarefree and normal. Let r be the residue
  polynomial (r·Ds ≡ b mod s). The log part is Σ_{s(β)=0} r(β)·log(t − β), which is elementary
  exactly when every r(β) is a constant. RTB's resultant-free residue test decides that by one
  division: s ∣ r^κ·∂s − ∂r·s^κ. This needs no resultant, no factorization and no arithmetic
  with algebraic numbers. Its answers are less compact than Rothstein–Trager's (one log per root
  of s, not one per distinct residue); combining them is the Lazard–Rioboo–Trager item under
  "Once it works". For t = exp(η) the derivative of the log part also has a term η′·Σ r(β),
  which is computable from s and r by one division.
- *Specification:* already general enough. A log term is (R, C, S) with value
  Σ_{R(γ)=0} C(γ)·S(γ)′/S(γ), so the residue form is R = s, C = r, S = t − z, and
  Rothstein–Trager is C = z.
- *Reuse:* RTB's `GHermite`, `GHermiteComplete` (Hermite reduction, totally correct where all
  irreducibles are normal), `GSplitX` (splitting off the special prime t for exponentials),
  `GResidueTest` and `Liouville/ResidueTest` (residue polynomial, the test, and its necessity).
  New: that the test's success makes every r(β) a constant (one line of algebra), the identity
  in every splitting extension (partial fractions), and the trace term.

**1.6 Parametric RDE over K(t), without cancellation (4a–4g, 5a).**
- *Theorem:* weak normalization, the normal and special denominators, the degree bound, SPDE
  and the no-cancellation cases are correct, so the parametric RDE over K(t) reduces to K's
  procedures except in the cancellation cases.
- *RTB:* reference for the bounds (its tower RDEs, `integrateTF`).

**1.7 Structure theorem and log-derivative problem (2a, 5b; D4).**
- *Theorem:* the parametric log-derivative test in K(t) is correct, and so is deciding whether a
  new exp or log is algebraic over the tower (with the rewrite when it is).
- *Method (D7):* a recursion on the tower: linear conditions on the cᵢ, residues by a linear
  dependency and rational roots, then K's test on the t⁰ parts. New interface operations
  `ratRoots` and `ratNull`.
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
- *Done (2026-12-15):* `curveLevel` (`VerifiedRisch/CurveLevel.lean`): all eight procedures
  with their specifications, the log-derivative test included (`ldrCurve_spec`, class `IsEC`).
  The parametric Risch equation is solved over `K̄` and descends (`prdeCurve`); the
  log-derivative test integrates, compares rational parts by a rational null space, and finds
  the exponent by a search proved to halt (`ldrP_exists`). Hypothesis: the curve is absolutely
  irreducible (`AbsIrr`); `absIrr_of_eisCheck` proves it by Eisenstein's criterion at a point.

**1.12 Milestone theorem.**
- *Theorem:* for every f in a tower of the milestone's class, `integrate` returns an elementary
  g with g′ = f or a proof that ∫f is not elementary. It halts in finite time on every input
  (Lean's termination check, with `partial` and `unsafe` rejected by CI) and never returns
  "gave up" (proved, step budgets included). Follows from Theorem A applied over
  C(x, y). Done-test also includes the DESIGN.md examples: exp(√x)/√x and log(x)·√(x³ + 1)
  inside, √(x + eˣ) rejected by the class check.
- *Theorem done (2026-12-15):* `milestone` (`VerifiedRisch/Milestone.lean`), for every level of
  `InClass`: `ℚ(x)`, `ℚ(θ)(x)` or an absolutely irreducible curve over `ℚ(θ)(x)` at the bottom,
  then genuine exp and log levels (`Level.ext?`). `Level.curve?` builds a curve level from codes
  (shape check and Eisenstein's criterion). √(x + eˣ) is outside the class (a root above an
  exp), which the front end has to report.
- *Curve examples (2026-12-15):* integration on a curve first checks a certificate built
  directly (`autoCertK`, `VerifiedRisch/CurveAuto.lean`, from RTB's automatic pipeline: Newton
  polygons, integral basis, log and non-torsion witnesses, number fields extended as roots are
  missing). Its construction is not proved; only the proved checker decides, and the exhaustive
  search stays as the fallback that the halting proof uses (`decideFirst`,
  `VerifiedRisch/CurveFirst.lean`). The residue bound in the Risch equation on a curve does the
  same (`autoBrK`, `brBound`). Run on `y² = x` (`VerifiedRisch/Examples/Curve.lean`):
  `∫ exp(√x)/√x` elementary, `∫ exp(√x)/x` and `∫ √x/log x` not elementary, about two minutes
  each for the exp ones. On `y² = x³ + 1` the built certificate answers correctly
  (`∫ 1/√(x³+1)` not elementary, `∫ x²/√(x³+1)` elementary); it took about 7 minutes per curve
  integral, and about 25 seconds for both since the faster root finder (docs/M2_PLAN.md).
  `log(x)·√(x³ + 1)`, which needs several, did not finish in 10 minutes.

## After milestone 1 (rough)

- **Milestone 2, the mixed case (A7):** roots above an exp or log. An integral basis over K[t],
  Hermite reduction by Bronstein's system (S), the RDE on a curve over a transcendental field
  (Bronstein 1990, pp. 161–170), torsion over a function field. 30–80k lines.
- **Milestone 3, one theorem about real functions:** a verified parser, the rewrite of trig into
  exp and log, and a theorem that the typed formula's function realizes the tower (G3).
- **Then the "Once it works" extras** from the coverage chart: real forms, tan and atan,
  special functions, other constants, faster methods.
- **Proved instead of checked (same priority as the speed work, after the main algorithm):**
  replace run-time-checked shortcuts by proved versions, so the code has no fallback branch that
  is never taken, and invariants such as "fractions are in lowest terms, denominator monic" are
  carried in types or lemmas where later bound proofs can use them. Start with the curve
  certificates (prove `autoCertK` and `autoBrK` always succeed, then delete the enumeration and
  the fallback) and any
  remaining "try, else fall back" step. Fraction reduction already qualifies: `normFrac` is
  proved to return lowest terms (`normFrac_spec`), with no run-time check.
- **Much later: a live, animated diagram (after the main code and all main stretch goals, such
  as Raab's method, are done).** Type an integral; an animation shows the algorithm running on
  it: the tower being built, each reduction, the residues, the RDE calls. It would build on the
  coverage chart's nodes. No work on it before then.
- **Long term: Risch over other kinds of fields.** Which field properties the algorithm really
  needs: whether factoring is needed, whether full zero testing is needed, and whether it extends
  to fields such as algebraic periods or exponential periods (with weaker zero testing), dual
  numbers or split-complex numbers. No work on it before the main algorithm is done.
  Running note, one line per step, of the operations on the constants each step uses. These
  are what the final theorem asks of the constant field; we can then go through them one by one
  and see which can be weakened:
  - Step 4 (integral basis normal at infinity, `normBasis`): field arithmetic and zero tests,
    gcds, determinants; no factoring (radicals by gcd).
  - Step 7 over the constants (`prdeAns`): gcds and lcms, exact division, positive rational
    roots of a polynomial over the constants (the residue bounds), and a null space over the
    constants (needs zero testing); no factoring.
- **Before the next speed or profiling pass: a benchmark corpus of hard integrals.** Collect
  integrals people actually ask about: Rubi's test suite, published lists of hard integrals (such
  as the ones that found the FriCAS bug), and top-rated integration questions on MathOverflow and
  Math Stack Exchange. A single integral is a math fact, so we type individual ones in as our
  own test cases with a source credit each. Only whole suite files (such as Rubi's) carry a
  license to respect; a script downloads those at test time instead of copying them into the repo.
  This gives the profiling more coverage and tunes the tool to integrals people care about.
