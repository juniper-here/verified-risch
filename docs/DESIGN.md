# Design: the simplest slow-but-total Risch algorithm

2026-12-14. The user's target: a proof that the Risch algorithm halts and returns a correct answer
on every integrand, with each step done by the simplest correct method, however slow. That
proof is the skeleton; faster methods can be swapped in later, step by step.

Section 1 gives the theorem and the decisions that cut across steps. Section 2 goes step by step
through the coverage chart (docs/coverage). Section 3 sums the missing work. Section 4 lists where
this note corrects the first sketch, and section 5 lists the literature used.

Assumptions:
- RTB (RischTragerBronstein, `abeb546`) eventually gets an Apache-2.0 license, so its code can be
  reused (docs/GAPS.md).
- "Mathlib" means the Mathlib v4.34.0 pinned here, checked by grep, not from memory.
- Sizes are rough guesses in thousands of Lean lines (k), and could be off by a factor of two.
  For scale, RTB is 654k lines, but its general machinery is much smaller: Liouville/ is 5k,
  Curves/ 13k, Torsion/ 38k, Jacobian/ 15k, and Computable/ 109k. Most of RTB is the
  394k-line Mixed/ directory of special cases.

## 1. The theorem, and six decisions that cut across steps

**Theorem.**
- *Input:* a reduced elementary tower T over a constant field C, and an element f of its field.
  C must have computable arithmetic, a zero test, and a way to find the integer roots of a
  polynomial over C (`intRoots`, D6). ℚ and number fields have all three.
  T is built from x, then logs, exponentials and algebraic generators.
- *Output:* `integrate T f` is either an explicit elementary g with g′ = f, or a proof that
  f has no elementary integral.
- *Halting and completeness, both part of the guarantee:*
  - `integrate` halts in finite time on every input. This comes from Lean: every definition must
    pass its termination check, and CI (`check.sh`) rejects `partial` and `unsafe` in our code
    (`scripts/dep_scan.py`) and in every dependency declaration that our code uses, transitively
    (`scripts/DepCode.lean`), the only ways around that check.
  - It never gives up. The steps may return "gave up" when an internal check fails, for example
    when a step budget set from the input's size runs out. The theorem's own content is that this
    branch is unreachable, budgets included, so the answer is always one of the two above.
- *Scope of the result:* this holds in every differential field that realizes T and has no new
  constants, which is RTB's model semantics. Proving that the user's actual function gives such a
  field is a separate layer (G3 in GAPS.md), as is the parser.

**D1. "Halts" is free in Lean. The real content is that the algorithm is computable.**
- Every Lean function terminates, `partial` and `unsafe` aside, which CI rejects.
- A `noncomputable` definition can decide anything by classical logic, for example
  `if HasElementaryIntegral f then … else …`. A theorem about such a function would be true
  and worthless.
- So the algorithm must be a computable function on explicit data (polynomials as lists,
  numbers in ℚ or a number field), with a proof that it agrees with Mathlib's mathematics.
- Mathlib's `Polynomial` is noncomputable, so this data layer plus its correspondence proofs is
  a real cost. RTB's Computable/ directory (109k lines) is that layer for its own types.

**D2. Algebraic constants by factoring (the user's decision, 2026-12-14).**
- Constants are ℚ or a number field ℚ[z]/(q) with q irreducible, so every constant field is a
  genuine field with an exact zero test. RTB factors completely over ℚ (Kronecker, with
  irreducibility certificates); over a number field we add Trager's norm method.
- *Why:* every reused proof (CompPoly, RTB) assumes a genuine field, so it applies unchanged.
  Dynamic evaluation would need versions of all of them that cope with zero divisors, and no
  library has those.
- *Same capability:* for constants that are ℚ or a number field, including the mixed case, both
  give the same decisions and answers. Dynamic evaluation is more general only for constant
  fields that have a zero test but no factoring algorithm, such as the L6 constants (e and π
  together, whose algebraic independence is unproved). That is where it would come back in. It is
  also faster, so it is on the "once it works" list as a speed-up. In the mixed case (milestone
  2) the algebraic numbers are over a function field K, where factoring is much harder than over
  ℚ; that choice is made again there.
- *Where algebraic numbers are needed at all:* with log parts in residue form (1.5 in
  docs/MILESTONES.md), the exp/log part of milestone 1 never adjoins new constants. Factoring is
  needed for the curve steps (residues and divisors over the algebraic closure) and for
  Rothstein–Trager's more compact answers.
- *Own interface:* the algebraic-constants code sits behind its own interface, so that swapping in
  dynamic evaluation later (L6, or the mixed case) changes only that layer.
- *Correction (2026-12-15):* with number-field constants the exp/log part does need roots in
  the constant field. The log-derivative test must find the rational combinations of residues
  that lie in C, as in ℚ(√2)(x)(log x)(x^√2), where a residue is √2. So `nfRoots` (Trager's
  squarefree norm, roots only) comes before both the exp/log part over a number field and the
  curves.
- *Nothing built before it is needed:* factoring over ℚ is already in RTB, and the exp/log part
  of milestone 1 over ℚ needs no algebraic numbers. Trager's norm method (factoring over a number field)
  is first needed by the curve steps; whether to build it, or dynamic evaluation instead, is
  decided there, so neither is built twice.
- *Checked 2026-12-15: a formal sum over the roots does not avoid factoring on curves.* On
  exp/log levels the log part can stay a formal sum over the roots of the residue polynomial,
  because the decision only asks whether every residue is constant. On a curve every residue is
  constant already; the decision asks whether certain divisors are torsion, and those divisors
  come from writing the residues in a ℚ-basis of the space they span (A4). That basis depends
  on how the residue polynomial factors. Example: residues 1, 2, −3 at three places (from
  z² − 3z + 2 and a rational third residue) give one torsion condition, D = P + 2Q − 3O;
  residues (3 ± √5)/2 and −3 (from z² − 3z + 1) give two, P + Q − 2O and P − Q. A formal sum
  cannot tell these apart. So the curve steps need the field the residues generate: factoring
  over ℚ (RTB's Kronecker) and over number fields (Trager's norm method). The answer itself can
  still be written as sums over roots of irreducible factors, so factoring does not force
  radicals into answers.
- *Superseded version:* "dynamic evaluation (D5), not factoring": a constant was z mod p(z), p
  squarefree, split into gcd(a, p) and p / gcd(a, p) when a zero test met a zero divisor.

**D3. One parametric RDE solver for every "find y in K" problem.**
- The parametric RDE asks: find y ∈ K and constants cᵢ with y′ + a·y = Σ cᵢbᵢ (step 5a).
- It covers the plain RDE (one bᵢ), limited integration (a = 0), the polynomial part for
  t = x or log u (P1), the constant term for exp (X2), and the cancellation cases of the RDE.
- Proving one procedure, parametric from the start, replaces proving the RDE, limited
  integration and the parametric RDE separately.
- *Simpler than:* Bronstein's separate chapter 6 (RDE) and chapter 7 (parametric) algorithms,
  which mirror each other.

**D4. One structure-theorem module for tower reduction (2a) and the log-derivative problem (5b).**
- Risch's structure theorem says when a new log or exp is algebraic over the tower.
- For a new exp(u), it is algebraic over K exactly when u = c + Σ rᵢ·(log arguments) + Σ sⱼ·(exp
  arguments) with rᵢ, sⱼ rational and c constant. There is a similar statement for log.
- Deciding this is a finite linear system: clear denominators and compare coefficients to get
  equations over C, then take the solutions with rational coordinates. In a number field, use
  coordinates in a ℚ-basis.
- The same test answers "is n·f = v′/v + Σ cᵢwᵢ" (5b), which the RDE needs in its cancellation
  cases. SymPy's `risch.py` does this the same way (`is_log_deriv_k_t_radical`).
- Mathlib has neither the theorem nor the test.
- RTB checks independence by certificates and normalises some dependent nodes (`normDep_spec`),
  but has no general theorem.

**D5. On curves, no integral basis.**
- Integral functions on F(x, y) = 0 have denominators dividing the discriminant. So they lie in
  the finite-dimensional space W(x, y)/disc with bounded degrees.
- Conditions at the special points become linear conditions on the coefficients of W, read
  from Puiseux expansions there, with infinity treated as one more point.
- The algebraic part of the integral, Riemann–Roch spaces, the principality test and finding h
  with div(h) = n·D are then all linear algebra over C.
- RTB's Curves/ directory already works this way: `Ansatz.lean` (the W/(disc·D) ansatz with
  degree bounds), certified Puiseux branches, `decideRF_spec` and `decideLog_spec`.
- *Equivalent but simpler than:* an integral basis (Trager's discriminant method, or van Hoeij's
  Puiseux method) followed by Trager's algebraic Hermite reduction. Optimise later.
- *Only over the constants.* This works because the unknowns are constants, so g′ is linear in
  them. Over a transcendental field it does not, and the mixed case needs an integral basis
  (A7, "Does the ansatz extend?").

**D6. The field interface finds integer roots (added 2026-12-14).**
- *What:* `RischOps` has one more operation, `intRoots p`, and `RischField` its specification:
  for a nonzero polynomial p whose coefficients are constants, n ∈ `intRoots p` exactly when
  p(n) = 0, for every integer n.
- *Why it is needed:* the parametric RDE over K(t) has to bound the pole order of a solution at
  each factor of the denominator, and its degree. Both bounds are "the largest natural root of a
  polynomial with constant coefficients": the indicial polynomial for poles, and t − κ for the
  special degree at a log level. Arithmetic and a zero test alone cannot find that root in
  general: testing n = 0, 1, 2, … never knows when to stop, and a zero test gives no bound on
  where the roots lie. Bronstein's algorithms ask for the same
  thing. Before D6 the interface had no way to supply it, so the generic K(t) step could not be
  written.
- *What it changes:* only which constant fields the generic code accepts: a field must now also
  supply `intRoots`. It does not change the milestone theorem, which is for ℚ and number fields:
  over ℚ, `ratIntRoots` filters RTB's rational-root candidates and is proved exact
  (`ratIntRoots_spec`); over a number field it is planned in MILESTONES 1.3. Tower levels need no
  new hypothesis: the constants of K(t) are those of K (no new constants), so K(t)'s `intRoots`
  reads each coefficient's value in K and calls K's.
- *In practice:* a field that can supply the other three procedures (integrate, parametric RDE,
  log-derivative test) already has to solve this problem inside them, so no field of interest is
  lost.

**D7. The log-derivative test over K(t) is a recursion, not the structure theorem (added 2026-12-15).**
- *The problem:* given f and w₁ … w_m in K(t), find n ≠ 0, rational cᵢ and v with
  n·f = v′/v + Σ cᵢ wᵢ, or show there are none. Equivalently: is f − Σ cᵢ wᵢ the log-derivative
  of a K(t)-radical for some rational cᵢ? Bronstein (Sect. 7.3) gives only a heuristic and points
  to the structure theorem, which needs f to have an elementary integral. Our callers pass an
  arbitrary f (it comes from the RDE coefficient), so D4's plan for 5b is replaced by this one.
- *The recursion.* Write g = f − Σ cᵢ wᵢ. A log-derivative of a K(t)-radical has (i) only simple
  normal poles, with rational residues, and (ii) no powers of t other than t⁰ in its polynomial
  part (exp: no negative powers either). (i)'s "simple" and (ii) are K-linear conditions on the cᵢ,
  so their rational solutions form an affine space c₀ + Σ sₖ bₖ. For f̃ = f − Σ c₀ᵢ wᵢ and each
  direction Wₖ = Σ bₖᵢ wᵢ: find the residues (a linear dependency among powers of the residue
  polynomial mod the denominator, then its rational roots, then gcds; no factoring and no
  resultants), subtract the matching log-derivative, and check that what is left lies in K. Then
  ask K's test the same question about the t⁰ parts, adding t's own η at an exp level (for t^e in
  v). The answer from K gives n, the cᵢ and v.
- *Precondition on the wᵢ, not on f:* every wᵢ must be of the form g′ + (1/n)·v′/v in K(t).
  Then each wᵢ has rational residues, so with f arbitrary the residue condition does not depend on
  the cᵢ. The callers meet it: the RDE's special degree asks with w = η = u′ (t = exp u), and the
  tower check for a new exp(u) asks with no wᵢ at all. Over ℚ the test needs no precondition.
- *Interface changes:* `RischOps` gets `ratRoots` (all rational roots of a nonzero polynomial over
  K) and `ratNull` (a basis of the rational solutions of a linear system over K). Over ℚ they are
  the rational root theorem (RTB's candidates, filtered) and Gaussian elimination. At a tower
  level they expand each coefficient in powers of t and call K's: a rational number is a root of
  Σ pⱼ tʲ exactly when it is a root of every pⱼ. No new hypothesis. `RischField` gets the class of
  allowed wᵢ (closed under ℚ-combinations, containing every g′ + (1/n)·v′/v), and
  `logDerivRel_spec` assumes the wᵢ are in it.
- *Theorem A's hypotheses:* t's own η must be in K's class (true for log u: η = u′/u; for exp u:
  η = u′; for x over ℚ: no condition), and the constants of K must be rational numbers.
- *Effect on the final theorem:* none over ℚ: towers over ℚ(x) have only rational constants
  (no new constants). Over a number field it moves work, not scope: residues like √2 can appear,
  and the condition "residue rational" becomes a linear condition in a ℚ-basis of the constants.
  That is added to MILESTONES 1.3 (number fields), next to the number-field `intRoots`.

**D8. A new exp or log that is not independent: rewrite the generators (added 2026-12-15).**
- *When:* the tower builder adds exp(u) or log(u) and finds it is not a new monomial. For exp(u)
  this is the log-derivative test: n·u′ = v′/v + Σ cᵢ ηᵢ with the existing exps' ηᵢ = uᵢ′
  (D7, called with the uᵢ′ as wᵢ). Then u = Σ qᵢ uᵢ + (log of a radical) + constant, qᵢ ∈ ℚ.
- *exp:* do not adjoin exp(u) as an algebraic element (a root above an exp is the mixed case,
  milestone 2). Instead change generators: the exponents u₁ … u_k, u span a ℤ-lattice of rank k
  over the old ones' span; take a ℤ-basis b₁ … b_k of it (Hermite normal form over ℤ) and use
  exp(bⱼ) as the new generators. Every old exp(uᵢ) and the new exp(u) is a Laurent monomial in
  them times an element of K (the radical's part and the constant). Example: exp(x), exp(x/2)
  becomes the single generator exp(x/2), with exp(x) = exp(x/2)².
- *log:* log(u) = Σ qᵢ log(uᵢ) + g with g in the field, so log(u) is already in the field and is
  replaced by that expression. No new generator, no lattice step.
- *Cost:* integer linear algebra and a substitution in the integrand. Slower towers are possible
  (generators like exp(x/6)), which is acceptable since speed is not a goal yet.
- *Where it sits (2026-12-15):* turning an expression into a reduced tower is the front end's
  job (0–1). The core theorem is for elements of reduced towers, and `Level.ext?` already decides
  exactly when a new exp or log is a genuine level. Inside the core the rewrite could be stated
  differentially (an element θ of the new tower with θ′ = u′θ, or θ′ = u′/u), but that needs n-th
  roots of elements and substitution t ↦ s^m through every level above, and a radical that is
  not a power of the generators is a root above an exp, which is the mixed case. Also, the
  differential statement cannot see constants: log(2x) and log x satisfy the same equation, and
  telling them apart (log 2) is the link to functions, L6. So D8 is done with the front end,
  after the core.

**The skeleton as two generic constructions.**
- Write the algorithm for a field K given procedures for K's subproblems: integrate in K, the
  parametric RDE in K, the log-derivative test in K, arithmetic with a zero test, and the integer
  roots of a polynomial with constant coefficients (D6).
- Then build these instances:
  - C(x), which is just the monomial x over C, so no separate base case is needed.
  - Monomial extensions: K(t) from K, with t = log u or exp u.
  - Algebraic extensions: K(y) from K.
- The recursion is on the height of the tower. This is the design of Bronstein's book. It keeps
  each step's proof local to one level.

**Rule for shortcuts (added 2026-12-15).** For now, slow but proved beats fast but checked:
speed work waits until slowness blocks development. In the final code a step should be proved
to do what it does, not tried and checked at run time with a fallback, so its invariants are
there for bound proofs. Run-time checks are scaffolding, listed in MILESTONES for replacement.

## 2. Step by step

Each entry gives the method chosen, the faster method it stands in for, what Mathlib and RTB
already have, and what is missing.

**0–1. Input and rewriting** (outside the core theorem; G3)
- *Method:* add one generator per exp, log or root node, then reduce (2a). Rewrite trig as
  exp(i·u) and inverse trig as logs, with i an algebraic constant (D2).
- *Have:* RTB's parser is unverified.
- *Missing:* a verified front end and the link to actual functions, L (10–30k). This is not
  part of the core.

**2. The tower and its arithmetic** (D1)
- *Method:* nested computable types, with rational functions over the level below at each
  level, or polynomials modulo the minimal polynomial for an algebraic level.
- *Have:* RTB has fixed tower shapes (NestTower, MTower, Tower3).
- *Missing:* one generic recursive representation with its correspondence proofs, M (5–15k).

**2a. Is the new exp or log independent?** (D4)
- *Method:* the structure theorem plus a rational linear system.
- *Stands in for:* nothing faster in practice. This is the standard method.
- *Missing:* the theorem and the test, M to L (5–15k), shared with 5b.

**2b. Constants** (D2)
- *Method:* the constant field is ℚ or a number field ℚ[z]/(q), q irreducible; algebraic
  constants by factoring (D2): RTB's Kronecker factorization over ℚ, Trager's norm method over a
  number field.
- *Excluded:* transcendental constants (e, π, log 2) stay out until L6, which needs Schanuel.
- *Have:* Mathlib has number fields but no computable arithmetic. RTB has computable number
  field towers (NFTower) and Kronecker irreducibility.
- *Missing:* Trager's norm method with its proof, M (3–8k).

**2c. Algebraic generators: one generator per level**
- *Method:* adjacent algebraic generators merge into one with a primitive element θ = y₁ + c·y₂.
  - Get its minimal polynomial by a resultant.
  - Try c = 0, 1, 2, … until the result is squarefree; only finitely many c fail.
  - Express y₁ and y₂ as polynomials in θ by linear algebra.
- *Also needed:* the curve's constant field, that is, whether F is irreducible over ℚ̄ and not
  just over ℚ, for example y² = 2x². Dynamic evaluation over the constants handles a split when
  it shows up. RTB has a checked certificate for geometric irreducibility (`geomIrr_of_subsets`),
  but finding the certificate is not proved total there, as far as I can see.
- *Have:* Mathlib has the primitive element theorem (`Field.exists_primitive_element`),
  noncomputably.
- *Missing:* computable merging, M (4–12k).
- *Correction to the first sketch:* merging only works for generators that are next to each
  other in the tower. In √(x + exp(√x)) a transcendental generator sits between the two roots.
  That is the mixed case (A7), and it stays.

**3, M1. Split off the polynomial part and the special part**
- *Method:* division with remainder. For exp, also split off the powers of t.
- *Have:* RTB has this for its tower types. *Missing:* generic version, S (under 2k).

**M2. Hermite reduction over K[t]**
- *Method:* Hermite's original quadratic version, with squarefree factorization (Yun) and the
  extended Euclidean algorithm.
- *Stands in for:* Mack's linear version.
- *Not chosen:* Horowitz–Ostrogradsky (one linear system) is not simpler to prove, because its
  existence proof goes through Hermite anyway.
- *Not chosen:* partial fractions over a splitting field. For t = x it needs a complete
  factorization of the denominator over ℚ̄. For t = log u or exp u it is wrong: splitting over K̄
  adds algebraic functions and leaves the tower. So the answer to the question "plain partial
  fractions instead of Hermite?" is no.
- *Have:* Mathlib has partial fractions (noncomputable) and squarefree theory. RTB has Hermite
  inside its deciders.
- *Missing:* generic version, S to M (2–5k).

**M3. Residues and the log part**
- *Method (proposed 2026-12-14, docs/MILESTONES.md step 1.5):* the residue form. With r the
  residue polynomial (r·D′ ≡ A mod D), the log part is Σ over the roots β of D of
  r(β)·log(t − β). It is elementary exactly when every r(β) is constant, which RTB's
  resultant-free residue test decides by one division. No resultant, no factorization, no
  algebraic numbers; the logs are of algebraic functions t − β, so the answer is valid but less
  compact. Rothstein–Trager below combines the roots with equal residues, and stays as the
  "nicer answers" step.
- *Earlier method:* Rothstein–Trager. Let R(z) = res_t(D, A − z·D′).
  - The decision only needs R's coefficients: the log part exists exactly when R is a constant
    multiple of a polynomial over C. No roots are computed for the yes or no.
  - The log terms are Σ over the roots α of R of α·log gcd(D, A − α·D′), with the gcd computed
    over the factors of R (D2).
- *Stands in for:* Lazard–Rioboo–Trager, which uses subresultants to avoid computing with
  algebraic numbers. That is faster, but its proof needs subresultant theory, which Mathlib
  lacks.
- *Have:* Mathlib has resultants, including the product-of-roots formula
  (`resultant_eq_prod_roots_sub`). RTB has a resultant-free residue test and log parts as sums
  over roots.
- *Missing:* the residue-form identity and constancy proofs, S to M; generic Rothstein–Trager
  with factoring later, M (4–12k).

**P1, X1, X2. Polynomial part, Laurent terms, constant term**
- *Method:* each coefficient becomes a parametric RDE call one level down (D3).
  - P1: a chain of limited integrations, from the top degree down.
  - X1: the RDE y′ + i·u′·y = aᵢ.
  - X2: limited integration of a₀ against u′.
- *Missing:* glue only, S (1–3k), once D3 exists.

**4 and 5a. The parametric RDE** (D3)
- *Method:* Bronstein's pipeline, in its parametric form, since nothing simpler is total:
  weak normalisation, normal and special denominators, degree bounds, SPDE, no-cancellation and
  cancellation. The cancellation cases call 5b and a recursive solve one level down. Cruder bounds
  don't help there, because the bound itself depends on whether a is a log derivative.
- *Have:* RTB has this for exp/log towers over ℚ(x) (`integrateTF`) and over a curve over the
  constants (`elM`).
- *Missing:* one version over any K that has the four subproblem procedures, including K the
  function field C(x, y) of a curve over the constants, which exp or log over a curve needs.
  L (10–25k), depending on how much of RTB's code generalises.
- *Two RDEs on curves, not to be confused:*
  - *Over a curve over the constants:* needed for exp or log over a curve. Here the RDE's base
    field K = C(x, y) has constant coefficients, so the bounds come from Puiseux expansions at
    finitely many points over C. This is covered by Davenport (1984) and Bronstein (1991).
    RTB proves the decision for an arbitrary curve over ℚ with any exp/log tower on top
    (`elM_decides_any`). It is in the first milestone.
    - Davenport works by places and valuations, then Coates's algorithm. That is the D5 route
      (Ann. Inst. Fourier 34, pp. 271–276).
    - Bronstein (1991) gives a second route with no expansions. Write z in any basis of
      C(x, y) over C(x), turn the equation into a system over C(x)[D], uncouple it into
      scalar linear ODEs, then find their rational solutions. It is complete when the
      coefficients are algebraic over C(x) (pp. 241, 245). It needs uncoupling and rational
      solutions of higher-order ODEs, which are not obviously simpler to prove than the
      Puiseux bounds, so D5 stays the choice.
  - *On a curve over a transcendental field:* needed only for the mixed case (A7), where an
    algebraic generator sits above an exp or log. An algorithm with proofs exists (Bronstein
    1990, pp. 161–170). It is the largest part to formalise and has no complete implementation,
    and it is not in the first milestone.

**5b. Parametric log-derivative problem** (D4)
- *Missing:* glue only, S, shared with 2a.

**5c. Linear systems for the constants**
- *Method:* Gaussian elimination over a computable field. It also serves D4, D5 and A4–A6.
- *Have:* Mathlib's matrix rank is noncomputable. RTB has computable linear algebra in places.
- *Missing:* one verified solver, S to M (1–4k).

**R. Recursion**
- *Method:* induction on the height of the tower. *Missing:* S.

**A1–A3. Integral basis, algebraic Hermite, infinity** (D5)
- *Method:* replaced by the ansatz plus Puiseux conditions.
- *Have:* RTB has this for curves over ℚ and fixed constant fields (Curves/).
- *Missing:* number-field constants through factoring, and a proved-total search for
  the Puiseux certificates, M (5–15k), together with A4–A6.

**A4. Residues to divisors**
- *Method:* compute the residues from the Puiseux expansions. Write them in a ℚ-basis to get
  one divisor per basis element (Trager).
- *Have:* RTB has this (`decideLog`, ℚ-coordinates).

**A5. Torsion**
- *Method:* reduce the curve modulo two good primes p ≠ q. The order of the reduced divisor
  modulo each prime is found by testing m = 1, 2, … for principality; this ends because Pic⁰
  over a finite field is finite. Then do one principality test over the number field at the
  product of the two orders.
- *Why two primes:* the easy injectivity statement only covers torsion prime to p.
- *Full Riemann–Roch is not needed:* finiteness of Pic⁰ and the linear-algebra principality
  test are enough.
- *Have:* RTB does exactly this for hyperelliptic curves (`torsionDecide_iff`, `PicFinite`) and
  for general curves over ℚ (`decideTotal_decides`, "decidable in principle, not practical").
- *Missing:* number-field constants, inside the M above.

**A6. Find h with div(h) = n·D**
- *Method:* the same linear algebra as the principality test. *Have:* RTB (`decideLog`).

**A7. Algebraic over a transcendental field: the mixed case**
Page numbers below are the journal's or thesis's printed pages.
- *Method from the literature:* Bronstein (1990), a revised version of his 1987 Berkeley thesis
  (p. 118, footnote). It proves two theorems (p. 120): if integration and the Risch equation are
  solvable on every finite algebraic extension of k, then both are solvable on every finite
  algebraic extension of k(θ), for θ an exp or log over k. Its steps:
  - An integral basis of k(θ, y) over k[θ] that is normal at θ = ∞, from Trager's algorithm,
    which works in characteristic 0 (p. 128).
  - Hermite reduction at normal places (pp. 132–134).
  - Residues and torsion (pp. 135 onward).
  - The Risch equation on the curve over k(θ) (pp. 161–170): denominators from valuations, a
    degree bound from the basis, and Puiseux expansions with coefficients algebraic over k at
    the infinite places. The unknown coefficients are then found by recursion into integration
    and Risch equations over algebraic extensions of k.
  - Lemma 3.8 (p. 163) turns a linear system over k into one over the constants by repeatedly
    differentiating rows. It is short and worth reusing.
- *Torsion over a function field:*
  - Bronstein (pp. 129–130) uses good reduction modulo two primes (Trager 1984, ch. 6). For k
    transcendental over ℚ it points to Davenport's Gauss–Manin method instead (p. 130).
  - My alternative is to specialise k's transcendentals to constants at a place of good
    reduction. In characteristic 0, specialisation is injective on torsion, so the order of the
    specialised divisor is the only candidate, and one principality test over K decides.
  - RTB's `torsion_descendsG` is stated over a Henselian DVR for orders ℓ that are units of the
    DVR. With residue characteristic 0 every order is a unit, so it may already give that
    injectivity, after completing the place of K.
  - I have not checked this route against a source, nor `torsion_descendsG`'s other hypotheses
    (good reduction of an integral basis) in this setting.
- *Have:* RTB has Kummer radicals over one level only.
- *Missing:* XL (30–80k).
- *Does the ansatz (D5) extend to a curve over K(t)?* Here K is the field below, t an exp or
  log over K, and y algebraic over K(t). Half of it does, and half does not.
  - *What carries over:* the integrality test.
    - The denominator bound holds over any principal ideal domain, so over K[t]: integral
      elements lie in (1/disc)·K[t][y].
    - Integrality at a place p of K[t] is a K-linear condition modulo a power of p. It can be
      read from Puiseux expansions in (t − α)^(1/e), with α algebraic over K. Bronstein uses
      exactly such expansions, with coefficients algebraic over k (Lemma 1.7, pp. 122–123).
    - Newton–Puiseux needs only a computable field of characteristic 0 with a zero test, so it
      runs over K with algebraic numbers over K: factoring over the function field K, or dynamic
      evaluation over K, to be decided at milestone 2 (D2).
  - *What does not carry over:* solving for the algebraic part as one linear system.
    - Over the constants, the unknowns in g = Σ aⱼ(x)·yʲ/d are constants, so g′ is linear in
      them and the whole algebraic part is linear algebra over C.
    - Over K(t), the unknowns aⱼ ∈ K[t] have coefficients in K. Then g′ contains their
      derivatives, so the same ansatz gives a system of differential equations over K, not
      linear algebra.
    - Hermite reduction removes those derivatives, but only with free coordinates. Write
      g = Σ Bᵢwᵢ/V^(m−1) in an integral basis w with Bᵢ ∈ K[t], and V normal and squarefree.
      Then U·V^m·g′ ≡ U·Σ Bᵢ·V·wᵢ′ − (m − 1)·U·V′·Σ Bᵢwᵢ (mod V), because the Bᵢ′ terms are
      multiplied by V. So each Hermite step is linear algebra over K[t]/V.
    - This is Bronstein's system (S) (p. 133), with E·wᵢ′ = Σ Mᵢⱼwⱼ and E | UV. He notes that
      it "needed the fact that Bᵢ′ ∈ k[θ]". His Prop. 2.2 (pp. 133–134) proves the system has
      a solution for V normal and denominator exponent at least 2. That is Trager's argument
      (thesis pp. 44–47, over constants) with Lemma 1.7 in place of Trager's Lemma 2.
    - The ansatz does not give free coordinates. Its integral elements satisfy linear
      conditions, and those conditions are not closed under differentiating coefficients.
  - *Example:* K = ℚ(x), t = eˣ, y² = (t + 1)(t − x)², with p = t − x normal. Then
    h = (a₀ + a₁y)/(t − x) is integral at p exactly when a₀ ≡ 0 (mod t − x). Take a₀ = t − x.
    Then a₀′ = t − 1 ≡ x − 1 (mod p), which is not 0. So the derivative of an allowed
    coefficient is not allowed, and the Bᵢ′ terms survive modulo V. (The example is reducible
    by hand, to y = (t − x)·√(t + 1), but the effect is general.)
  - *Consequence:*
    - The mixed case needs a K[t]-basis of the integral elements that is normal at infinity, as
      Bronstein assumes throughout (p. 130).
    - The basis can come from Trager's algorithm, which Bronstein reuses unchanged as a
      "non-differential algebraic sub-algorithm" (p. 171). Or it can come from the ansatz: take
      the solution module of the Puiseux conditions and put it in echelon form over K[t], which
      is van Hoeij's route.
    - A lazy alternative is Hermite reduction with a basis improved only where the system
      fails (arXiv 2102.06538). That paper takes the base field to be a field of constants, so
      it does not settle this case.
    - Blake's mixed-tower preprint (arXiv 2609.13643, §11) reaches the same view: for a general
      algebraic y, "the honest trade is to compute an integral basis once per tower".
  - *Decision:*
    - Keep the direct ansatz in the milestone. It is correct and simplest over the constants,
      and the mixed case adds code beside it rather than replacing it.
    - Write the integrality layer generically from the start: the denominator bound, and
      Newton–Puiseux with dynamic evaluation over any computable field, not only over C. The
      mixed case reuses it to build its basis.
    - Do not use integral bases in the milestone. Over the constants the basis buys nothing,
      and Hermite with a basis is needed only once A7 starts.
  - *Still my own derivation:* the congruence in the form above and the example. Bronstein's
    system (S) and the remark on Bᵢ′ match it.
- *How settled is the mixed-case RDE?* (corrected, 2026-12-14)
  - My earlier note called it the least settled part, "where I'd expect surprises". That
    overstated it.
  - Bronstein (1990) gives a complete algorithm with proofs (Theorem 2, p. 120; pp. 161–170),
    following Risch.
  - What stays open is efficiency. Bronstein (1990, pp. 171–172) lists three obstacles to an
    algorithm using only rational operations, and Bronstein (1991) improves only the
    denominator: in the mixed case it "finds the denominator of any solution" and leaves
    Puiseux expansions around infinity as "the last computational bottleneck" (p. 245).
  - For a slow-but-total design, efficiency doesn't matter. This part is the largest to
    formalise, because of Puiseux expansions over algebraic extensions of a differential field
    and the recursion into those extensions. It is not new mathematics.
  - No complete implementation exists (FriCAS covers part), and no formal proof exists.
  - The preprint's finding that the "classical guess" can miss an elementary integral is about
    something else. That guess is the heuristic of the parallel (Risch–Norman) method (Symbolic
    Integration I, §10.3). Its counterexample, the tower log x, log(x·log x + 1) (Example 8.13
    and §10.18), is purely transcendental. It is no gap in Bronstein's recursive algorithm,
    which this design follows.

**6. Output**
- *Method:* the antiderivative comes from the same run, with log parts as sums over the roots
  of a polynomial. Real forms (L1) come later.
- *Missing:* S.

**Already available and needed throughout**
- Liouville's theorem in the strong form, to prove "not elementary" answers.
- Mathlib proves only the algebraic-extension case (`isLiouville_of_finiteDimensional`).
- RTB has the full statement (`liouville_strong`, Liouville/, 5k lines).

## 3. Total missing size

| part | k lines |
|---|---|
| tower representation, primitive element (2, 2c) | 9–27 |
| structure theorem (2a, 5b) | 5–15 |
| constants by factoring (2b) | 3–8 |
| generic Hermite, Rothstein–Trager, glue (M1–M3, P1, X1, X2, R, 6) | 8–22 |
| generic parametric RDE (4, 5a) | 10–25 |
| linear algebra (5c) | 1–4 |
| curves over number fields (A1–A6) | 5–15 |
| **core without the mixed case** | **about 40–115** |
| mixed case (A7) | 30–80 |
| **whole core** | **about 70–195** |
| front end and link to functions (0–1, G3), not in the core | 10–30 |

These figures assume RTB's general parts are reused: Computable, Liouville, Curves, Torsion,
Jacobian and the tower RDEs. Without RTB, add roughly the size of those directories, about
150–200k, for the parts this design uses.

A sensible first milestone is the core without the mixed case. Its input class, stated
exactly, is every f in a field

    C(x) ⊆ C(x, y) ⊆ C(x, y)(t₁) ⊆ … ⊆ C(x, y)(t₁, …, tₙ)

where:
- C is ℚ or a number field;
- y is optional, and is one algebraic generator over C(x): all roots sit below every tᵢ, so a
  primitive element always merges them into one (1). A curve that splits over the algebraic
  numbers, like y² = 2x², is handled by factoring (2b);
- each tᵢ is a log or an exp of an element of the field below it;
- the tower is reduced (2a), and no algebraic generator lies above any tᵢ.

Examples:
- *Inside:* exp(√x)/√x, log(x)·√(x³ + 1), √(x² + 1)·exp(√(x² + 1)) and √(x + √x) (the two
  roots merge into one generator over C(x)).
- *Outside:* √(x + exp(x)), ∛(log x) and √(x + exp(√x)), because each has a root above an exp
  or a log.

The milestone needs the RDE on the curve over the constants (step 4 above), not the mixed-case
RDE.

## 4. Corrections to the first sketch

1. **Primitive element:** it merges only adjacent algebraic generators, and needs the curve's
   constant field. It removes the "reading" half of gap G1, not the mixed half.
2. **Residues:** Rothstein–Trager is right, but it needs dynamic evaluation (or factoring) for
   the gcd over algebraic constants. Lazard–Rioboo–Trager avoids that, at the cost of
   subresultant theory.
3. **Integral basis:** neither Trager's method nor Puiseux bases are needed. The discriminant
   ansatz with Puiseux conditions is simpler, and RTB already uses it.
4. **Torsion:** right, and RTB implements it. Full Riemann–Roch is not needed, only finiteness
   of Pic⁰ over a finite field and the linear-algebra principality test.
5. **"The transcendental part is fine":** it is fine over ℚ(x). Exp or log over a curve needs the
   RDE on a curve over the constants. That RDE is settled (Davenport 1984, Bronstein 1991),
   and RTB proves it for its own types, but a generic version is still to write. It is a different problem from
   the mixed-case RDE in point 6.
6. **Mixed case:** torsion over a function field reduces to torsion over a number field by
   specialisation (not yet checked against a source; Bronstein uses reduction modulo primes).
   The hardest part is the RDE on a curve over a transcendental field. Bronstein (1990) solves
   it with proofs, but slowly and with no complete implementation. It only arises when a root
   sits above an exp or log, so it is outside the first milestone (section 3).

## 5. Literature

- M. Bronstein, *Symbolic Integration I*, 2nd ed., 2005. The monomial framework, Hermite,
  Rothstein–Trager, Lazard–Rioboo–Trager, the RDE and parametric problems (ch. 5–7), and
  structure theorems (ch. 9).
Read in full or in the cited parts (copies supplied by the user; not in the repo):
- M. Bronstein, "Integration of elementary functions", J. Symbolic Comput. 9 (1990) 117–173. The
  mixed case. A revised version of his 1987 Berkeley thesis (p. 118).
- M. Bronstein, "The Risch differential equation on an algebraic curve", Proc. ISSAC '91, ACM,
  pp. 241–246.
- J. H. Davenport, "Intégration algorithmique des fonctions élémentairement transcendantes sur
  une courbe algébrique", Ann. Inst. Fourier 34(2) (1984), 271–276. The RDE on a curve over
  algebraically closed constants, by places and valuations and Coates's algorithm, with exp/log
  monomials on top: the settled RDE that milestone 1 needs.
- M. Bronstein, "Symbolic integration tutorial", ISSAC 1998. States Trager's Hermite result.
- "Lazy Hermite reduction and creative telescoping for algebraic functions", arXiv 2102.06538
  (2021).
- S. Blake, "Parallel integration over simple radical extensions II: mixed towers", arXiv
  2609.13643v3 (2026), unrefereed. The parallel (Risch–Norman) method, which may answer
  "failed".
- B. M. Trager, "Integration of Algebraic Functions", PhD thesis, MIT, 1984. The algebraic
  case. Hermite reduction for algebraic functions: pp. 43–48.
- J. H. Davenport, *On the Integration of Algebraic Functions*, LNCS 102, 1981. Torsion by
  reduction modulo primes.
- R. Risch, Trans. AMS 139 (1969) and Bull. AMS 76 (1970).
- M. Rosenlicht, "Integration in finite terms", Amer. Math. Monthly 79 (1972), and his structure
  theorems.
- J. Della Dora, C. Dicrescenzo, D. Duval, "About a new method for computing in algebraic number
  fields" (D5), EUROCAL 1985.
- M. van Hoeij, "An algorithm for computing an integral basis in an algebraic function field",
  1994.
- D. Lazard, R. Rioboo, J. Symbolic Comput. 9 (1990).
