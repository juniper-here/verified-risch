# Progress

**Read this first in a new session.** One page: proven, current step, dead ends, next step.

## State (2026-12-13)
- M0: Lean v4.34.0 + Mathlib v4.34.0 (matches RischTragerBronstein). `check.sh` builds, scans for
  sorry/admit, and audits axioms of every theorem (`scripts/PrintAxioms.lean`). CI runs it.
- Prior art: docs/PRIOR_ART.md. RischTragerBronstein (RTB) already claims M1, M2 and much of M3.
  Plan changed to: verify RTB (audit workflow `audit-rtb.yml`), then differential testing, then
  extend RTB (RTB is Apache-2.0 since 680e258).

## Environment notes
- cache.mathlib.org is allowed since 2026-12-13 (`lake exe cache get` works; local check.sh
  passes in ~40 s). release.lean-lang.org and reservoir.lean-lang.org are still blocked from the cloud
  machine. Lean toolchains come from GitHub releases (`elan toolchain link`). Mathlib is a git
  dependency, not a Reservoir one. Full builds run in GitHub Actions.

## Proven
- Milestone 1 step 1.1 (below). The old skeleton theorem was removed.

## Open decisions
- License for RTB: resolved. RTB is Apache-2.0 since its commit 680e258 (pin moved to 133e4b9 on 2026-12-17).

## CI
- `check` workflow: passed on main (M0 gate met, 2026-12-13).
- `audit-rtb` workflow: started 2026-12-13 on RTB abeb546. Results land on the `audit-results`
  branch under results/<rev>/ (00-rev, 01-scan, 02-cache, 03-build, 04-axioms, 05-leanchecker).
  Read them with `git fetch origin audit-results && git show origin/audit-results:results/...`.
  The Actions API (logs, re-runs) is blocked from the cloud machine; push to audit/** to re-run.

## RTB audit (2026-12-14)
- Local rebuild of RTB abeb546: no errors, no sorry; all 27 headline theorems use only the
  three standard axioms. 14 example modules ran out of memory; 10 passed when rebuilt alone, 4 need >15 GB. See docs/RTB_AUDIT.md.

- **The curve as a level, and the milestone theorem (2026-12-15).** `CurveLevel.lean`:
  `curveField`/`curveLevel`, all eight procedures on `ℚ(θ)(x)(y)` with their specifications. The
  log-derivative test (`CurveLdr*.lean`, `ldrCurve_spec`) is sound, complete and halts: a
  relation needs an elementary integral of `f` (else `none`), the rational parts are compared by
  a rational null space (`ldrData`), and the exponent `m` with `(v)′ = m h v` solvable is found
  by `Nat.find`, its existence proved through `K̄` (`ldrP_exists`, `exp_descent`).
  `CurveEis.lean`: Eisenstein's criterion at a point proves absolute irreducibility.
  `Milestone.lean`: `InClass` and `milestone`, the decision on every tower of the class.
- **Fractions in lowest terms (2026-12-15).** `NormMono.lean`: `COps.nmonomial` is RTB's
  fraction model with `add`, `mul` and `deriv` followed by `normFrac` (gcd and monic
  denominator); `CField.nmonomial` has the same semantics, since `normFrac` keeps the value. All
  levels use it; three proofs needed one more unfolding, and every example still passes.
  Since 2026-12-30 common factors are taken out before the products are formed (`mulLow`, `addLow`,
  `derivLow`), and `hermiteS` (`HermiteSmall.lean`) keeps the rational parts of Hermite reduction over
  one denominator: `1/qᵐ` needs `q^(m-1)` there and not `q^(m(m-1)/2)`.
- **Speed on curves.** Integration on a curve enumerates all certificate codes
  (`decideEnumKW`); it is proved to halt, but `∫ 1` on `y² = x` did not finish in 20 minutes.
  The DESIGN examples on curves need a direct certificate construction, checked, with the
  enumeration as fallback.

## Next step
- On hold: the revised plan (2026-12-14) is not yet approved. When approved: spec review of RTB headline statements
  (docs/RTB_SPEC_REVIEW.md), then differential testing of `rtb` vs SymPy/FriCAS on the Rubi suite.

## 2026-12-14
- Revised plan approved: review the 27 RTB headline statements, then compare rtb, SymPy and FriCAS on Rubi's test integrals.
- Coverage tree of the full Risch decision process: `docs/coverage/index.html`. RTB marks for RDE sub-steps are inferred from the decision theorems; to be corrected by the statement review.
- FriCAS 1.3.10 installed locally (apt). rtb executable build running.

### Scope decision (2026-12-14)

The goal is the simplest complete verified Risch algorithm, with no redundant branches.
- **Deferred:** tan/atan and real forms are later extensions.
- **Recorded in:** docs/SCOPE.md.
- **Chart:** the coverage chart was redrawn to show only that core, with the extensions in a separate panel.

### Comparison finished (2026-12-14)
- **Write-up:** docs/COMPARISON.md. Per-item Rubi results are in compare/results/. RTB's own test results are not committed, (RTB is Apache-2.0 since 680e258; the results can be committed if wanted).
- **rtb:** no wrong answers.
- **SymPy:** 12 wrong "non-elementary" claims.
- **FriCAS:** 2 wrong unevaluated integrals, both in the mixed case.
- **Not errors:** 17 branch-reading differences between FriCAS and rtb.
- **Chart:** has a "What the test runs found" panel.

### FriCAS bug traced; node tests in the chart (2026-12-14)
- **FriCAS:** the two wrong unevaluated integrals come from `hdenom` in `oderf.spad` (a denominator bound that ignores the right-hand side). MWE, patch, regression run and reporting notes: docs/FRICAS_DRAFT.md and compare/fricas/. Nothing posted.
- **Chart:** each step lists its hand-picked tests and each tool's result (`docs/coverage/build.py`).

### First verified piece: the antiderivative checker (2026-12-14)
- **Separate from the integrator** (decided 2026-12-14): it is a verifier only, in its own Lean library `AntiderivCheck` (directory `AntiderivCheck/`). The Risch library `VerifiedRisch` does not import it.
- **What it proves:** `AntiderivCheck.hasDerivAt_of_check`: if `check F f = true`, then `F` has derivative `f` at every real `x` where divisors and `log` arguments are nonzero and root arguments positive. Standard axioms only.
- **Syntax:** rational constants, `x`, field operations, natural powers, `π`, `exp`, `log`, roots `u^(1/q)`, and a table of functions with their derivatives (`AntiderivCheck/Special.lean`): trigonometric, hyperbolic and inverse. No implicit algebraic `y` yet.
- **How:** symbolic derivative (`AntiderivCheck/Expr.lean`), a value-preserving `exp`/`log` rewrite (`AntiderivCheck/Rewrite.lean`), `F′ − f` as a quotient of polynomials in the atoms (`AntiderivCheck/RatFn.lean`), root relations `r^q = u` (`AntiderivCheck/Reduce.lean`), cancellation test (`AntiderivCheck/Poly.lean`). `check` runs in the kernel with `decide +kernel`.
- **Sound, not complete:** it answers `false` when the zero needs an identity it does not use, such as an addition theorem for `arctan`, or `exp(log a) = a` when `a` is not known to be positive.
- **Not vacuous (`AntiderivCheck/Witness.lean`, `AntiderivCheck/Interval*.lean`):** `hasDerivAt_near`: if `check F f` and `witness F f x₀` pass, `F′ = f` at every point of a neighbourhood of the rational point `x₀`. The witness test bounds every subterm at `x₀` with verified rational interval arithmetic (Taylor bounds for `exp`, bisection checked by `exp` for `log`, checked bisection for roots). Without it, an empty domain (e.g. `√(−1−x²)` over ℝ) would make the theorem vacuous.
- **Node tests (`compare/lean_check.py`, `compare/results/lean-check.tsv`):** all 90 antiderivatives within the syntax proved on a neighbourhood of x = 2 (88) or x = 5 (2) (`AntiderivCheck/NodeTests.lean`, generated, so over 300 lines), including FriCAS's missed `exp(√x)/√(√x+1)`. 13 outside the syntax (trig, atan, RootSum), 8 on implicit curves.

### Real forms and simplification (2026-12-28)
- **Syntax:** `π`, trigonometric, hyperbolic and inverse functions (`Special.lean`), each with a proved derivative.
- **Zero test:** a proved rewrite (`Rewrite.lean`) with settings proposed by an untrusted planner (`Plan.lean`): common arguments, relations between logs, common indices, nested roots.
- **`RealForm/`:** `realForm f A` turns a complex antiderivative `A` of a real `f` into a real one, accepted only through the check.
- **Order and signs:** printed terms have one fixed order, and arguments of odd functions a positive leading coefficient, so the output does not depend on how the integrand is ordered (`RealForm/Print.lean`).
- **Shortest spelling:** `RealForm/Short.lean` writes each part of an answer in a fixed list of forms (`tan`, `sec`, `sinh`, `tanh` and their relatives, multiple angles, factored powers, one log or arctangent for each coefficient, `artanh` for two opposite logs, one root for a product of roots) and keeps the shortest.
- **Every rewrite is proved** (`Split`, `Value`, `Spell`, `OrderValue`, `Table`, `ShortValue`, `LogValue`, `SumValue`, `StageValue`, `Start`): `RealForm.assemble_spec`, from the real part as a fraction over the table of functions to the printed expression the value stays the same, up to a constant around every point where the assumptions of the run hold (`Need`: entries of the table are defined, denominators are not zero). `Near.hasDerivAt`: so every derivative stays the same. `RealForm.written_spec` and `written_hasDerivAt` say this for the whole run, from the empty table on: every step that writes the real and imaginary part keeps the relations of the table (`keep_ev`), so that the relations hold is proved, not assumed. The derivative check is needed for the real part itself, which has no such theorem.
- **Arguments without poles:** `upright` (`RealForm/Stage.lean`), the last step before the check, writes `artanh (x / a)` for `artanh (a / x)` and `-arctan (1 / u)` for `arctan u` where the denominator has a zero at which the integrand has a value, and the numerator has none. Zeros and values are numerical, and the step has no theorem of its own: the check `F′ = f` comes after it.
- **Principal values:** `AnswerC` (`Principal.lean`, `RealForm/AnswerC.lean`) has the theorem for answers `F` or `i F` with principal complex values at real points (`AnswerC.near`, `holds_of`). It tells `log x` from `log (-x)`, `artanh u` from `artanh (1 / u)`, and covers roots of negative numbers. The proof is two real checks, for the real and the imaginary part.
- **Default printing** takes the shortest form that passes the check and names a choice of roots where the form needs one, or the point `x = p` near which it was checked where that is another choice (of a log). `Conv.exact` prefers forms that need none: the real branch points of integrand and answer cut the line into intervals (`Sides.lean`), and the form has to agree with the integrand on each, by complex floating-point values.
- **Real printing** (`RealForm/Exact.lean`): `Answer.hasDerivAt_of_exact`, `F′ = f` at every real point where `f` is defined (`Good`: denominators not zero, roots of positive numbers only, `log` as `log |·|` and so `artanh u` for every `u ≠ ±1`), with no other condition. `Answer.ofExact` takes the shortest form if this is proved for it, or else the shortest other one with that proof, without a pair of logs if there is one: also `artanh (1 / u)` for `artanh u`, and arctangents without jumps, and `artanh` without conditions, for `tan (x / 2)` (`TanHalf.lean`). Where the argument of an `artanh` still has a pole, or is not proved to be other than `± 1`, one `artanh` of another argument takes its place: with a constant factor in one of the two logs that makes the denominator a number, up to a constant (`is_scaled`), or, where there is none, an argument that is defined and gives the same value wherever the two logs are (`is_oneArtanh`). If no form has the proof, the conditions left are printed.
- **Real and imaginary part:** `Parts` prints an answer as real part + `i` · imaginary part on the interval of a point, and says when one of them is constant.
- **`artanh u`** is `log |(1 + u) / (1 - u)| / 2` for every `u ≠ ±1`.
- **`Simplify/`:** `Answer f` carries the proof of `F′ = f` and a point where it holds; `simplify` takes suggestions of an outside program (FriCAS) only when the check passes, and keeps the default on any failure or time limit; accepted ones print in the order of all other forms. With `exact`, for real printing, a proof for every real point is not given up for a shorter form.

## Next step
- Checker: kept as a separate verifier (2026-12-14). Later: implicit algebraic `y` (curves).
- Risch part (2026-12-14): tentatively assume RTB gets a Mathlib-like license; docs/GAPS.md lists what is then left for a minimal full Risch (G1–G8, also marked on the chart). No integrator code yet.
- Design (2026-12-14): docs/DESIGN.md, a slow-but-total skeleton with the simplest correct method per step (also on the chart). Missing, reusing RTB's general parts: about 40–115k lines for milestone 1 (one algebraic level over C(x), any exp/log tower above it, no root above an exp or log; DESIGN.md section 3), 70–195k with the mixed case.

## Milestone 1 (started 2026-12-14; plan in docs/MILESTONES.md)
- **Dependencies:** RTB (abeb546) and CompPoly (572f997, last commit on Lean/Mathlib v4.34.0),
  both pinned lake dependencies, used behind our interfaces. Rule: reuse anything
  external as long as it does not change our architecture. Guards: version fit checked first;
  `check.sh` audits axioms transitively; `scripts/dep_scan.py` rejects `implemented_by`,
  `extern`, `axiom`, `partial` and `unsafe` in our files, and `scripts/DepCode.lean` rejects them
  (and `opaque`) in every dependency declaration our code uses, transitively. A dependency file
  may contain such code we never use (RTB's `NFRootsZ`, a fast factoring front end, does).
- **Step 1.1 done:** `VerifiedRisch/Spec.lean` states what a field the integrator works over must
  provide (`RischOps` data, `RischField` proofs). `VerifiedRisch/Base.lean` is the instance for
  `ℚ` with the zero derivation; `not_hasElementaryIntegral_of_deriv_eq_zero` uses RTB's
  `liouville_strong`. The procedures run (`#eval ratOps.prde 2 [1, 3]`).
- **Step 1.2:** already covered by RTB's generic `G*` modules and CompPoly; nothing to port.
- **Step 1.3 decided:** constants by factoring (DESIGN D2), behind their own interface.
- **Step 1.5 done** (primitive and exponential levels with no new constants):
  - `VerifiedRisch/LogPart.lean`: the log part in residue form, `Σ_{s(β)=0} r(β) log(t − β)`,
    proved to satisfy the spec with RTB's `rootSum_explicit`. No resultant, no factoring, and
    the roots stay implicit.
  - `VerifiedRisch/NormalPart.lean`: `normalPart` runs Hermite reduction, the residue
    polynomial and the residue test as one computable step; `normalPart_sound` proves that its
    output satisfies the spec (`A/D − q = g′ + log part`).
  - `VerifiedRisch/Examples/NormalPart.lean`: `1/(x² − 2)` and `x³/(x² + 1)` over `ℚ(x)`,
    checked with `native_decide` (labelled in the axiom audit).
  - `VerifiedRisch/ExpPart.lean`: at an exponential level, `expNormalPart` first splits off
    `t ^ k` (RTB's `expSplit`), then runs `normalPart`; `expNormalPart_sound` leaves a Laurent
    polynomial `q + v / t ^ k` for steps 1.6–1.8. Example: `(t + 1)/(t (t − 1))` at `t = eˣ`.
  - `VerifiedRisch/ConstBridge.lean`: a monomial `t` over `K` with no new constants stays
    transcendental over `K(C)` for the constants `C` of any extension (linear disjointness,
    from RTB's `linearIndependent_constants`). `VerifiedRisch/Lift.lean`: so RTB's "lift"
    exists at every such level, which RTB had only for particular towers.
  - `VerifiedRisch/NotElementary.lean`, `VerifiedRisch/StepNonElem.lean`: when the residue
    test fails, the integrand has no elementary integral (primitive and exponential levels,
    via RTB's `residue_of_lift_prim` and `residue_of_lift`). So every answer of the step is
    now proved: `normalPart_sound`/`expNormalPart_sound` and
    `normalPart_nonElem`/`expNormalPart_nonElem`.
  - Examples at `t = log x`: `∫ dx/log x` gives "a residue is not constant",
    `∫ dx/(x log x)` gives a log part.
  - `VerifiedRisch/StepComplete.lean`: the internal checks (Hermite certificate, Bezout,
    `t ∤ s`) always pass, so `normalPart_ne_none` and `expNormalPart_ne_none`: the step never
    gives up. It uses RTB's normality lemmas (`not_dvd_deriv_of_irreducible_primitive`,
    `dvd_X_of_irreducible_special`) and `hermiteCheck_hermite`.
  - Found: RTB's `Mixed/ExpGen` and `Mixed/PrimGen` decide one exponential or primitive over
    any base that has a lift, including the Risch-equation conditions. With `exists_lift`,
    they are the main reuse for steps 1.6–1.8.

- **Steps 1.6–1.8, exponential and logarithmic levels** (in progress):
  - `VerifiedRisch/Descent.lean`: adjoining constants creates no new solutions of a Risch
    equation `y′ + f y = g`; `exists_lift` now also gives this descent, which RTB's `ExpLift`
    needs.
  - `VerifiedRisch/ConstNull.lean`: all constant solutions of linear conditions whose
    coefficients lie in `K`, as constant combinations of constant vectors (`constNull_spec`,
    exact; plain recursion on the number of unknowns, no fuel).
  - `VerifiedRisch/LinSolve.lean`: `linSolve` decides a linear system in constants from
    `constNull`, and never gives up (`linSolve_ne_none`); `rdeSolve` gets the Risch
    equation `y′ + a y = b` in `K` from the field's parametric one.
  - `VerifiedRisch/ExpDecide.lean`: `exp_decides`, one exponential level decided by the
    residue test, Risch equations in `K` and integration in `K` (RTB's `expGen_decides`).
  - `VerifiedRisch/ExpShape.lean`, `ExpIntegrate.lean`, `ExpIntegrateSpec.lean`:
    `expIntegrate` integrates at `t = exp u` over a `RischField` for `K` (step 1.5, the
    Risch equations for the Laurent coefficients, one integral in `K`), and
    `expIntegrate_spec` proves every answer it gives, "not elementary" included. Not proved
    yet: that it never gives up.
  - `VerifiedRisch/LimDescent.lean`: adjoining constants creates no new solutions of a
    limited-integration problem `y′ + f y = g + κ h` (`κ` an unknown constant either);
    `exists_lift` now also gives this descent.
  - `VerifiedRisch/PrimChain.lean`: `primChain` solves the chain `pᵢ′ + (i + 1) η pᵢ₊₁ = Aᵢ`
    from the top down by limited integration in `K`; a returned chain is one, and "no chain"
    holds even over the larger field RTB's `poly_of_lift_prim` works in.
  - `VerifiedRisch/PrimDecide.lean`, `PrimNonElem.lean`: at `t = log u`, after step 1.5 only
    the polynomial part matters, and with a chain it reduces to one integral `A₀ − η p₁` in `K`.
  - `VerifiedRisch/PrimIntegrate.lean`, `PrimIntegrateSpec.lean`: `primIntegrate` integrates at
    `t = log u` over a `RischField` for `K`, and `primIntegrate_spec` proves every answer it
    gives. Only logarithms, not arbitrary primitives (as in Bronstein's elementary Risch). Not
    proved yet: that it never gives up.
  - `VerifiedRisch/PolyForm.lean`, `PolyPrde.lean`, `PolyPrdeSpec.lean`,
    `PolyPrdeComplete.lean`: the polynomial parametric Risch equation `A q′ + B q = Σ cᵢ Gᵢ`
    over `K[t]` (`t′ = w₀ + w₁ t`, so logarithms and exponentials alike) for `deg q ≤ n`,
    solved coefficient by coefficient with `K`'s own parametric solver, the unknowns kept as
    linear forms in constant parameters. Proved sound (`polyPrde_sound`) and complete
    (`polyPrde_complete`) for any given `n`. No fuel: it always returns.
  - `VerifiedRisch/RatIntRoots.lean`: the field interface gains `intRoots`, the integer roots
    of a nonzero polynomial with constant coefficients (needed for the denominator and degree
    bounds). Over `ℚ` it filters RTB's rational-root candidates (`ratIntRoots_spec`, exact).
  - `VerifiedRisch/ConstRoots.lean`: a bound on the natural roots of any nonzero polynomial over
    `K` (`natRootBound_spec`), by reducing it to constant coefficients (monic, then
    coefficient-wise derivative) and calling `intRoots`.
  - `VerifiedRisch/IndNormSem.lean`, `IndNorm.lean`: the indicial norm `det multMat(Q, A − z D Q)`
    computed with RTB's `detF`, proved nonzero when `A` is prime to `Q`, so `indBound` bounds
    the pole orders that can cancel at a simple pole of the coefficient (`le_indBound`), the
    input RTB's generic denominator bound `sys_den_bound` needs.
  - `VerifiedRisch/MonoFacts.lean`, `ExpSpecial.lean`, `DenBound.lean`, `DenSpecial.lean`,
    `ExpRegular.lean`, `ExpSpecBound.lean`, `DenKt.lean`: the denominator of a solution of
    `y′ + (A₀/Q) y = G₀/H` in `K(t)` with no new constants. At a primitive level it divides
    `H Q^B` (`den_prim`); at an exponential level `H Q^B tᴺ` (`den_exp`), where `N` comes from
    the multiplicity of `t` in `H` and, when `t ∤ Q`, from the log-derivative test on the value
    of the coefficient at `t = 0` (`expSpecBound_spec`). Built on RTB's `sys_den_bound` and its
    exponential pole-order lemmas.
  - `VerifiedRisch/DegBound.lean`, `PrimDeg.lean`, `PrimSpecBound.lean`: degree bounds for the
    polynomial equation `A W′ + B W = G`. `deg A < deg B`: from the top coefficient
    (`deg_bound_gt`). Exponential level, `deg B ≤ deg A`: above `deg G − deg A` only a special
    degree, unique and read off the log-derivative test (`deg_bound_hom`,
    `expSpecBound_spec_neg`). Primitive level, `deg B ≤ deg A`: RTB's `sys_deg_primL` for one
    equation (`deg_bound_prim`), the special degree found by `K`'s parametric solver and
    `linSolve` (`primSpecBound_spec`).
  - `VerifiedRisch/NormFrac.lean`, `KtEq.lean`, `KtCode.lean`, `KtDeg.lean`, `KtFacts.lean`,
    `KtDen.lean`, `KtRows.lean`, `KtSpec.lean`: **the parametric Risch equation over `K(t)`**,
    `prdeKt`, proved to meet `PRDESpec` when `K(t)` has no new constants (`prdeKt_spec`).
    The code: `a` in lowest terms, a common denominator `H` of the `bᵢ`, the denominator
    `E = H Q^B (tᴺ)` of every solution, the polynomial equation for `W = E y` with its degree
    bound, then `polyPrde`; the answer's parameters are `polyPrde`'s, and its conditions are
    `cᵢ = dᵢ` plus `polyPrde`'s.
  - `VerifiedRisch/Spec.lean`, `Base.lean`: the field interface gains rational roots of a
    polynomial (`ratRoots`), rational null spaces of a matrix (`ratNull`), and the class
    `ldrOk` of elements on which the log-derivative test is asked to work (closed under sums,
    constant multiples, derivatives and log-derivatives), and the constant roots of a polynomial
    with constant coefficients (`cRoots`). Proved for `ℚ`.
  - `VerifiedRisch/KtRat.lean`: rational roots and rational null spaces over `K(t)`, reduced to
    `K`'s by expanding coefficients in powers of `t` (`ktRatRoots_spec`, `ktRatNull_spec`).
  - `VerifiedRisch/LdrBasic.lean`, `LdrLift.lean`, `LdrRes.lean`, `LdrInK.lean`: the math
    behind the log-derivative test over `K(t)`. The class `IsEC` of elements `G′ + Σ cⱼ·vⱼ′/vⱼ`
    (`cⱼ` constant) and its closures; Liouville's theorem brought down to `K` for both kinds of
    monomial (`ekc_prim`, `ekc_exp`, `lk_prim`, `lk_exp`, via RTB); residues at a monic
    irreducible `p` (`Res`), constant for `IsEC` elements (`res_isEC`) and read off from the
    residue polynomial (`res_dvd_sub`); the simple-pole condition (`dvd_of_simple`); the
    polynomial-part conditions (`c2_prim`, `c2_exp`); and the step showing the corrected
    element lies in `K` (`eq_const_of_regular`, `res_zprodPhi`).
  - `VerifiedRisch/LdrKrylov.lean`, `LdrStep.lean`, `LdrDecomp.lean`: a rational polynomial of
    degree at most `deg R` annihilates the residue polynomial modulo `R` and every residue is a
    root of any such annihilator (`exists_ratAnnihilator`, `eval_eq_zero_of_dvd_comp`); after
    the log part built from the rational residues is removed, the element lies in `K`
    (`res_step_const`); the inputs split as `xᵢ = Bᵢ / D + Lᵢ / t^K` (`ldrDecomp_spec`).
  - `VerifiedRisch/LdrRows.lean`, `LdrResCode.lean`, `LdrResComplete.lean`: the conditions
    "only simple poles" and "no polynomial part" as linear rows (`ldrRows_iff`); the residue
    step's code (`ldrResStep`: residue polynomial, Krylov system, rational roots, the log part
    `V`), sound (`ldrResStep_sound`) and never failing on an element of the allowed form
    (`ldrResStep_complete`).
  - `LdrKtCode`, `LdrKtAssemble`, `LdrKtSound`: the whole log-derivative test over K(t) (`ldrKt`):
    split the inputs, solve the linear conditions, run the residue step on one particular solution
    and on each direction, ask K's test, assemble the answer. Proved sound (`ldrKt_sound`): every
    answer is a relation, assuming the wᵢ are of the form G′ + Σ cⱼ·vⱼ′/vⱼ with constant cⱼ, t's
    own η is in K's class, and no new constants. Completeness is in the next bullet.
  - `LdrKtStar`, `LdrKtExists`, `LdrKtStepOk`, `LdrKtComplete1`, `LdrKtComplete`: the log-
    derivative test over K(t) never fails when an answer exists (`ldrKt_complete`), so it meets
    the interface's specification (`ldrKt_spec`), under the same assumptions. Pieces: a relation's
    coefficients solve the linear conditions; the residue step answers on every solution; the
    residue parts give a relation over K, which K's own test finds.
  - `LdrPreCode`, `LdrPreKrylov`, `LdrPrePieces`, `LdrPreSpec`, `LdrPreSpan`, `LdrRatRes`,
    `LdrKtPre`, `KtCRoots` (2026-12-15): **residues in the constants.** The residues may now be
    any constants of K, not only rational numbers, so the old assumption that K's constants are
    rational is gone from Theorem A and from towers. Before the residue step, a pre-step
    (`ldrPre`) keeps exactly the solutions of the linear conditions whose residues are rational:
    for each basis vector it takes the residue polynomial, a constant-coefficient polynomial that
    the residues are roots of (Krylov), its constant roots (`cRoots`), splits R by gcds into
    pieces with known residues, and solves the rational conditions that make every residue
    rational. Proved: its output solves the conditions with rational residues (`ldrPre_ratRes`)
    and spans every such solution (`ldrPre_span`). Constant roots over K(t) come from K's
    (`ktCRoots_spec`). No factoring is used: K's `cRoots` is the only root finder, and over ℚ it
    is RTB's rational roots.

  - `IntTotal`, `KtIntRoots`, `TheoremA`: integration over K(t) never gives up, at either level
    (`primIntegrate_ne_none`, `expIntegrate_ne_none`); integer roots over K(t) (`ktIntRoots_spec`);
    **Theorem A** (`ktField`): if K meets the interface, so does K(t) for t = log u or t = exp u,
    assuming no new constants, t's own η in K's class, and (log level) u ≠ 0.

  - `XIntegrate`, `XField`: the base level K(x), x′ = 1, over a field of constants: integration
    (normal part, then the term-wise antiderivative of the polynomial part), proved correct and
    never giving up; the instance `xField`. `ktField` does not cover this level: x is not the
    logarithm of anything in K.
  - `HoldsElem`: an `elem` answer is an elementary integral (`hasElementaryIntegral_of_holds`):
    the log part is a Liouville form in the splitting field of its polynomials.
  - `Tower`: **step 1.8's corollary.** Levels built from ℚ(x) by adjoining log u (u ≠ 0) or
    exp u, each adding no new constants (`Level.base`, `Level.ext`); on every level `integrate`
    decides elementary integrability (`Level.decide`, `Level.decide_iff`). It is a total
    function, so it halts on every input, and it never gives up. DESIGN D7's condition on t's own
    η holds automatically (`ktEta_ok`).
    Examples: `VerifiedRisch/Examples/Tower.lean`.

  - `NewConst`, `TowerCheck`: **step 1.7's second half**, is a new exp or log a genuine level?
    K(log u) adds no new constants iff u′/u is not a derivative in K (`noNewConst_prim_iff`);
    K(exp u) iff no n·u′ (n ≠ 0) is a logarithmic derivative in K (`noNewConst_exp_iff`). The
    check `newLevelOk` asks K's own Risch-equation solver or log-derivative test, and is exact
    (`newLevelOk_iff`). `Level.ext?` builds a level from codes alone when the check passes;
    `Level.ext?_eq_none_log` / `_exp` say exactly when it refuses. Not done: rewriting a
    refused exp or log (a power of exp u that is an element times a constant gives a radical;
    log u = element + constant). Speed: a new log over ℚ(x)(log x) ran over 9 minutes while
    coefficients were never reduced; with fractions in lowest terms (`NormMono`, below) it takes
    under a second (`new_log_x_add_one`, `new_log_log` in `Examples/Tower.lean`).

  - `NfEmb`, `NfNorm`, `NfShift`, `NfGcd`, `NfRootsCode`, `NfRoots`: **roots in a number
    field** (2026-12-15). `Nf.nfRoots f P` lists the roots in `NF f = ℚ[y]/(f)` (RTB's computable
    number field) of a polynomial over it, by Trager's method: squarefree part, the first shift
    `s ≤ (deg f · deg P)²` whose norm `N_s = Norm(P(z − sθ))` (interpolated from norms of values,
    `normPoly_map`) is squarefree (`exists_good_shift` proves one exists), RTB's factoring over ℚ,
    and a gcd with each factor (linear at a root: `gcd_linear`). `nfRoots_spec`: for `P ≠ 0`,
    `c ∈ nfRoots f P ↔ P(c) = 0`. Examples (`Examples/NfRoots.lean`) in ℚ(√2) and ℚ(∛2) run in
    seconds.

  - `ConstField`, `NfCoord`, `NfRat`, `NfField`: **the base field ℚ(θ)** (step 1.3, 2026-12-15).
    `constRischField`: any field whose derivation is zero is a `RischField`, given rational null
    spaces, rational roots and roots in the field; integration, the parametric Risch equation,
    the log-derivative test and integer roots follow. For `NF f = ℚ[y]/(f)`: rational
    combinations vanish exactly when every rational coordinate does (`ratLin_eq_zero_iff`), which
    gives rational null spaces (`nfRatNull_spec`) and rational roots (`nfRatRoots_spec`) from
    ℚ's; roots in `NF f` are `nfRoots`. `Level.baseNf f` is ℚ(θ)(x), and `Level.ext` builds
    exp/log towers over it with the same complete decision. Examples
    (`Examples/NfTower.lean`, seconds): over ℚ(√2)(x)(log x), `x^√2 = exp(√2 log x)` is a new
    level and `x² = exp(2 log x)` is not. Integrating over ℚ(√2)(x)(log x)(x^√2) is decided but
    did not finish in 5 minutes (the speed problem noted under `TowerCheck`).
- **Curves over ℚ(θ): the decision, proved (2026-12-15).** For a curve problem `P0` over
  `K = ℚ[θ]/(f)` with valid shape, the curve `F(x, y) = 0` given over algebraically closed
  constants `Kc` and **any** embedding `ιc : K → Kc`, the search `decideEnumK` answers for every
  large bound, and its answer says whether `A(x, y)/D(x)` has an elementary antiderivative
  (`CurveNF.decideEnumK_decides`, `VerifiedRisch/CurveDecide.lean`). It runs RTB's generic
  certificate checker after `θ ↦ r` for a root `r` of `f` in a number field (`embC`,
  `CertK.run`). Halting comes from our own proof that certificates exist
  (`certExistsK_of_curve`, files `CurveValid` to `CurveMob`), written on RTB's generic lemmas
  where RTB only proves this for curves over ℚ: valid branch data in a number field containing
  `ι θ`, the torsion case, the non-torsion case, and the Möbius step that removes residues above
  infinity. Every embedding of `K` is `θ ↦ z` then `ℚ̄ → Kc` (`exists_root_comp`).
- **Curves over ℚ(θ): the antiderivative, proved (2026-12-15).** `decideEnumKW` is the same
  search returning RTB's witness and the root `r` (`CurveWK`). `decideEnumKW_decides`: for every
  large bound it answers, returns a witness exactly when the integrand has an elementary
  antiderivative, and every witness gives `f = v′ + ∑ⱼ cⱼ uⱼ′/uⱼ` explicitly for every embedding
  of `K` (`CurveWK.valid`, `VerifiedRisch/CurveWitK.lean`); for a Möbius witness on the
  transformed curve (`mobW_valid`, our own proof on RTB's `mob_curve`). Still to do: curves as a
  level of the tower (1.11).
- `scripts/DepCode.lean` (new, in `check.sh`): RTB's fast factoring front end `NFRootsZ` has
  `partial` definitions, and the curve files' imports reach that file, though nothing of ours
  uses it. The dependency check is now per declaration: everything our declarations use from
  RTB or CompPoly, transitively, must not be `partial`, `unsafe`, `opaque`, an axiom, or replaced
  by `implemented_by`/`extern`. Tested: with `NFRootsZ` added as a root it fails on its
  `partial` functions.

## Next step
- Checked 2026-12-15 (DESIGN D2, D8): the curve steps need factoring over ℚ and over number
  fields (Trager's norm method); a formal sum over roots does not avoid it. Rewriting refused
  levels (D8) belongs to the front end, after the core.
- Number-field constants (1.3): the base field ℚ[z]/(q) needs no factoring (integer and
  rational roots and rational null spaces by ℚ-coordinates), but the log-derivative test's class
  `IsE` and its residue step assume rational residues, which fails for towers like
  K(x)(log x)(x^√2). That part needs residues in the constants and a ℚ-coordinate condition in
  the residue step, and that condition needs the roots in the constant field of a polynomial
  over it, which over a number field is Trager's squarefree-norm method (on RTB's factoring
  over ℚ, `factorQ_spec`, and resultants, `resC_eq`). So factoring over a number field is first
  needed here, not only on curves. `nfRoots`, the log-derivative test with residues in the
  constants, ℚ(θ) and towers over ℚ(θ)(x) are done (above).
- Curve steps (1.9–1.11), plan in docs/CURVES_PLAN.md: the decision over ℚ(θ) is proved
  with the antiderivative (above); curves as a level of the tower and the milestone theorem are done (above).
- **Curve certificates built directly (2026-12-15).** `autoCertK` and `autoBrK`
  (`VerifiedRisch/CurveAuto.lean`) call RTB's automatic pipeline (with the complete root finder
  `rfNF`; the fast one uses `partial` functions) over number fields containing a root of `f`, and
  carry that root into each larger field (`carry`). Not proved to succeed: integration on curves
  and the residue bound check them first and fall back to the exhaustive search
  (`VerifiedRisch/CurveFirst.lean`), so the theorems are unchanged. Examples on `y² = x` run
  (`VerifiedRisch/Examples/Curve.lean`, about 5 minutes to build); on `y² = x³ + 1` one curve
  integral takes about 7 minutes, not yet profiled.
- Next: the front end waits; milestone 2 is next, starting with a
  proof that the built certificates always succeed so the enumeration can be deleted.

## Open questions from round 3 (2026-12-17)
- N5 (`extLoopN_halts`): the fixed bound `nLcm pts ∣ lcm(1..n)` does not follow from the search
  as written. `certAt` takes the least `k` in the order of `Nat.unpair`, not the least
  ramification `N`, and `certCheck` accepts every multiple of the true index; a multiple `N'`
  can pass at a smaller `k` than the true `N` (smaller `j`, since the `j` that suffices is only
  an upper bound). Fix, if wanted: make the search try only `N ∣ lcm(1..n)` (changes `pAt`,
  `stopAt_unif` and the lemmas above them), or prove that the least passing `k` has `N` equal
  to the true index.
- N6: RTB's `principal_iff_test` is stated through `DivGE` (`PrincipalG`): orders of `γ` along
  the branches, in `LaurentSeries K`, through `embG`, `infSub` and `branchSub`. Our `OrdIs`
  works with `Br`. The bridge needs the identification of the two kinds of branch data; it is
  not started.
- N7 depends on N6; N8 is not started (needs invariance of `irrAt`, `detCheck`, `nsCheck`
  under reordering the roots of a fibre).

## Round 4 (2026-12-17): Abhyankar part A (lemmas 1–4), N5 search change, N6 forward bridge
- Abhyankar part A, lemmas 1–4 (`LcmUpTo`, `R2AbhLcm`, `R2AbhRot`, `R2AbhOrbit`, `R2AbhExpand`):
  `lcmUpTo`, the rotation `rot`, the orbit lemma `root_support_dvd` (roots of a monic polynomial over
  `K'((T))` whose coefficients are supported on multiples of `N · lcm(1..n)` are supported on
  multiples of `N`) and its corollary `spread_root_dvd`, and `expandL` (`T ↦ T^N`). The hypothesis
  `0 < natDegree` of the handoff is not needed and was dropped. Lemmas 5–7 are not started.
- N5: the branch search tries only `N = gcd(i + 1, lcm(1..n))` (`pAt n pmin k`). `exists_roots_lcm`
  (`PuiseuxLcm`): for a monic `G` of degree `n` over `K[x][Y]`, `G(a + T^{lcm(1..n)}, Y)` splits
  over `K⟦T⟧`; it is RTB's `exists_roots` plus the orbit lemma. `stopAt_unif` uses it.
  `certAt_ok` now also says `N ∣ lcm(1..n)`; `certsOf_N_dvd`; `extLoopN_nLcm_dvd`:
  `nLcm pts ∣ lcmUpTo P0.n`. **`extLoopN_halts` itself is not proved.**
- N6, forward direction: `R2DivGE` — `Br.ofSystem` (RTB's branch systems are our `Br`), `divGE_iff_br`
  (`DivGE` is the three clauses on `Br.ord`/`IBr.emb`, by `Iff.rfl`), `Setup.divGE_of_mem_ideal`
  and `Setup.princTest_of_gen` (a nonzero `u` in an ideal with the right orders makes RTB's
  `princTest` hold).

### Open questions from round 4
- **N5, halting.** What remains of `extLoopN_halts`: the roots of every reported polynomial lie in
  one finite set (the `ExtBound` argument, which now has the new `pAt`) and the primitive
  `nLcm pts`-th root of unity: `nLcm pts ∣ L := lcm(1..n)` for every field, so a primitive `L`-th
  root of unity is enough. Not started.
- **N6, converse.** `DivGE γ` gives `γ ∈ I` for an ideal `I` known through its orders along *all*
  finite branches only after (a) reparametrisation of `OrdIs` (`β' = (a, N m, r(T^m))` has
  `OrdIs β' I (m c)` when `β` has `c`), (b) every `Br` is the reparametrisation of a branch of a
  split system (RTB's `hasBranches`), (c) RTB's `divGE_exact` for the exact divisor, and (d) the
  normalisation at infinity: `princGen_complete` wants `u` of order `0` at every branch above
  infinity, while `DivGE` gives order `≥ −N c`; how the residue divisor `Γ − cΓ ∞ₓ` relates to the
  ideal code (a factor `x^c`? the finite part of the divisor of `u`?) is not pinned down in the
  repo, and `IsPrincOver` is not yet a definition. None of this is proved.
- **N7** (`torsOrd`, `torsOrd_spec`): not started. The `none` direction needs the N6 converse
  and `extLoopN_halts` (so that `none` does not come from running out of fuel).
- **N8**: the check was done, nothing else. Invariance holds in the needed sense, with one
  caveat. In `primeCheck` the conjuncts that read `P.ys` are: length, `Nodup` and the per-root
  tests (invariant under any permutation of a fibre); `detCheck` (`detMat i k j`: a permutation of
  the roots permutes the rows, so the determinant changes sign; the witness `Ls` must be
  permuted, and `lsOf` is complete); `nsCheck` (**not** invariant under a permutation that moves
  the root `k = 0`: `nsRow … i0 0 …` is the distinguished one; invariant under permutations of
  `k ≥ 1` in each fibre when the witness `lam`, indexed by `i * n + k`, is permuted too, and
  `lamOf` is complete); `irrAt` (reads the whole first fibre, through all subsets `L` with
  `2 |L| ≤ n`; invariant under every permutation, but the proof needs a spec lemma for
  `prodSubB` and the enumeration `subsetsL`). So fixing the first root of each fibre is sound; the
  proof of completeness for the new candidate list was not started.

## Round 5 (2026-12-23): N5 halting, N6 converse (branch `n5-n6`)
- **N5 done** (`ExtHaltN`): `extLoopN_isSome`, **`extLoopN_halts`** (from any field containing a
  root of `f`), `extRunN`, `extRunN_halts`, `extRunN_valid`. The argument of `ExtHalt` with the
  finite set `Ω ∪ {z | z^L = 1}`, `L = lcm(1..n)`: a round either adjoins a root of a polynomial
  `certsOf` reported (in `Ω`, `err_bound_bc`) or a primitive `nLcm pts`-th root of unity, which is
  an `L`-th root of unity since `nLcm pts ∣ L` (`certsOf_N_dvd`); either way the image of the
  field in `ℚ̄` gains a new element of the finite set.
- **N6 converse done** (`R2DivGEConv`): **`princGen_of_divGE`**. If RTB's `DivGE` has a witness
  `γ ≠ 0` for `(Γ, c)` with `deg Γ = c n`, then `princGen` returns a generator of the ideal code `I`
  of the matching finite divisor; `princGen_of_princTest` is the same starting from RTB's
  linear-algebra test (`principal_iff_test`), the form N7 will use. No degree-0 argument of our own is needed: RTB's `divGE_exact`
  gives the exact orders of `γ`. Helpers: `CurveData.transfer_root_fin`/`_inf` (a branch given by
  one root, our `Br`/`IBr`, has orders proportional to a branch of any split system above the same
  point: RTB's `order_transfer` after lifting the system to `N₀ N'`), `ordIs_transfer`.
- **Design decision: the normalization at infinity** (the open point (d) of round 4). RTB's
  divisors are `Γ − c ∞ₓ` with `Γ ≥ 0` finite; our ideal codes describe a finite divisor `n` and
  `princGen` looks for a generator of order `0` above infinity. They are matched by a polynomial
  `q ∈ K[x]` with `deg q = c` and roots among the system's abscissas `a j`:
  `n β = Γ β − N_β · mult_{β.a}(q)` on the system branches, `n β = 0` away from the `a j`. Then
  `u = γ / q` has divisor exactly `n` and order `0` above infinity, so `I = u Ō`. RTB's place
  certificates (`T3Pl*`, multiplicities `s ρ_π + eL e_π`) are the case `q = ∏ⱼ (x − a j)^{eL}`.
  Equivalently `IsPrincOver` (round 4's missing definition) is "the code's orders are `Γ − div₀ q`".
- **What the converse still takes as hypotheses** (to be supplied where N7 calls it): `I` is cut
  out by its orders (`hn`; `mem_idInv_iff` gives this for `(Ō : J)`), and `OrdIs` holds along every
  finite branch (`hf`; for `(Ō : J)` this is M2_PLAN 6e T2 (d), `ord_β (Ō : J) = −ord_β J`, still
  open), plus `Ob` = functions without finite pole (`hreg`, from `isIntegral_iff_regAll`).
- `princGen_of_divGE` takes the consistency of the orders `n` under reparametrisation (`hcons`)
  instead of `OrdIs` of `I` itself: for `I = (Ō : Z)` it follows from the orders of `Z`
  (`cons_of_ordIs`), so the inverse ideal needs no exact-order witness.
- **N7, the decision core** (`R2TorsOrd`): `torsOrd Z mm` tests `(Ō : Zᵐ)` with `princGen` for the
  divisors `m` of a multiplier `mm`, smallest first (it replaces `firstPrinc`'s bound `B`).
  `torsOrd_spec` (any property `P` of the multiples that `princGen` detects, closed under `gcd`, and
  decided at `mm`) and **`torsOrd_spec_divGE`** (`P m` = RTB's principality of `m (Γ − c ∞ₓ)`, `gcd`
  from RTB's `principal_gcd`): `some m` ⇒ `m ∣ mm`, `princGen` finds a generator of `(Ō : Zᵐ)`, and
  `m ≤ m'` for every positive principal multiple `m'`; `none` ⇒ no positive multiple is principal.
  The bridge `princGen_pow_of_divGE` (RTB principality at `m` ⇒ `princGen` succeeds on `(Ō : Zᵐ)`)
  uses `codeOK_idPow`, `codeOK_idInv` (the code facts of the tested ideals, from `Z ⊇ d Ō`),
  `ordIs_idPow`; `ordIs_idZPow`, `ordIs_idProdZ` give the orders of `logPart`'s `Z = Πᵢ J_{rᵢ}^{mᵢ}`
  from those of the residue ideals and their inverses (`ordIs_resIdeal`, `ordIs_idInv_resIdeal`:
  step (d) of the T2 plan, `ord_β (Ō : J_r) = −ord_β J_r`, was already on `main`). The divisor is
  packaged as `DivData` (branch systems, `Γ`, `q`, and `Z`'s orders `div₀(q) − Γ`).
- What the spec does not say: that `some m` makes `m (Γ − c ∞ₓ)` principal in RTB's sense (that
  needs `princGen`'s soundness, not proved; `logPart`'s answers are checked by differentiation).
- **Open item: `princGen`'s soundness.** `princGen` returns `wᵢ` when its exponent `eᵢ = 0`; that
  `wᵢ` generates the ideal (for a divisor of degree `0`) is stated in `R2Princ`'s docstring but not
  proved. Without it, `torsOrd`'s `some m` is not proved to make `m (Γ − c ∞ₓ)` principal (the
  answers are checked by differentiation instead). Proof idea: `wᵢ` lies in `L(D)`, `deg D = 0`, so
  `div wᵢ − D ≥ 0` has degree `0` and is `0` (RTB's `divGE_exact` with `princGen_of_divGE`'s
  normalization, read backwards).
- N7b part 1 done (`T3TorsDivGE`): **`torsion_dich_divGE`**, `torsion_iff_places_map` in the `DivGE`
  form (through `principal_iff_test`, both ways), i.e. `torsOrd_spec_divGE`'s `hdich` for the place
  certificate's divisor with `mm = m_p m_q`; `isIntBasis_of_cert`.
- **N7b part 2: design questions found before coding (2026-12-23).** Matching `logPart`'s `Z` with
  the place certificate's divisor needs three choices that the plan does not make:
  1. *Constant field.* The place certificate and the dichotomy live over the field `F'` of the
     field loop (`extLoopN`), which contains the special points and the roots of unity; RTB's
     `torsion_iff_places_map` needs the curve over a field `C ⊇ F'`, and `DivGE`'s points `a j`
     are in `C`. Our `princGen` runs over the setup's `K`, which does not contain them. Options:
     (a) run `torsOrd` over `F'`: rebuild the Round 2 setup over `F'` (the code is generic in the
     `CField`; this is 6e T2 (f), "run the same code with constants in `K̄`"); log terms then have
     constants in `F'`, which the decision allows (elementary over `K̄`). (b) keep `princGen` over
     `K` and prove Galois descent (a `Gal`-invariant divisor principal over `K̄` is principal over
     `K`: Hilbert 90 on the cocycle `σ(u)/u`). Recommended: (a), no new mathematics.
  2. *Which divisor.* `PlCert.cert P ζf j₀` takes the `j₀`-th ℚ-coordinate of the residues in a
     fixed ℚ-basis of the field (`QCoords`), while `logPart` uses a ℚ-basis chosen among the
     residues (`qBasis`, `qCoords`). Both decide elementarity (all coordinate divisors torsion iff
     all basis-component divisors are), but they are different divisors, so they cannot be matched
     one to one. Recommended: the new `logPart` entry point (part 4) uses the field coordinates,
     `Z_{j₀} = Πᵢ J_{rᵢ}^{−s coord_{j₀}(rᵢ)}` with `s` the certificate's common denominator, and
     log coefficients `bvec j₀ / (s k)`, as RTB does.
  3. *Branches and residues.* With 1 and 2 fixed, what remains is a lemma: along a branch `β` above
     a simple root of `D`, the residue of `(G/D) dx` (what the certificate computes, `resFin_eq`)
     is `ord_β D · (G/D′)(β)`, so the orders of `Z_{j₀}` (`ordIs_idProdZ`, `ordIs_resIdeal`) are
     `−s coord_{j₀}(res_β)`, which is `div₀(q) − Γ` by `Fits.locR_eq` with `q = ∏ⱼ (x − a j)^{eL}`;
     plus building the `CurveProb` (`A/D = G/D`) from the setup over `F'`.
  **Decided (2026-12-23): (a) and field coordinates.** (a) needs no rebuild of
  the setup: the same codes with the semantics `ι ∘ M.sem` in an algebraically closed `K'`
  (`CField.mapEmb`, `Setup.mapEmb`, decision D1 of T2f; the curve stays irreducible over `K'(t)`,
  `R2AbsIrrK`) make every generic theorem (Round 2's maximality, `princGen_complete`, the orders
  above) a theorem over `K'`, where the special points and the roots of unity live. So `torsOrd`
  still runs on `K`-codes. (b), Galois descent to `K`, stays a possible later refinement (it would
  give log terms with constants in `K` when they exist), not a gap.
  Revised size for part 2 with (a): 1,000–2,500 lines (the base change of the setup is most of
  the uncertainty). Part 3 then runs over the same `F'`.
- **N7b part 2, first pieces** (branch `n7b`): `R2ResAlong`: the residue of `(G/D) dx` at a
  simple root `a` of `D` along `x = a + Tᴺ` is `N G(β) / D′(a)` (`res_div_simple`,
  `CurveData.resAlong_div_simple`, the residue RTB's place certificates compute), `0` where
  `D(a) ≠ 0` (`res_div_regular`); `ord_resIdeal_val`: the order `ordIs_resIdeal` gives to `J_r` at a
  branch above a simple root is `N` if `G(β) = r D′(a)` and `0` otherwise. `R2DivDataRes`:
  `divDataOfProd`, the `DivData` of `Z = Πᵢ Iᵢ^{mᵢ}` from the orders of the `Iᵢ` and their inverses,
  given that `Σᵢ mᵢ cᵢ = div₀(q) − Γ` on the system branches (`hsys`) and `0` elsewhere (`hoff`).
  **Left of part 2:** proving `hsys` and `hoff` for the place certificate of a concrete `CurveProb`
  `P` (from `Fits.locR_eq`, `Fits.resFin_eq`, the two lemmas above and `lmap` from the certificate's
  field to `K'`), which needs `P` itself: its curve and integrand must be the setup's `fs` and `G/D`
  read in the certificate's field. `P` is built in part 3 (with the field loop and the
  certificates), so this last step goes with part 3.
- **N7b, left** (the assembly of W12; sizes are guesses):
  1. `hdich` from the certificates: `torsion_iff_places_map` (`T3Tors`, stated with `princTest`)
     in `DivGE` form through `principal_iff_test`, with `DivData` read off the place certificate
     `Pc` (`a = fα`, `N = fN`, systems `lmap (rCC …)`, `Γ = rs · Γp`, `q = ∏ⱼ (x − fα j)^{eL}`,
     `c = cΓ`), and `mm = Qp.mp · Qq.mp`: 200–400 lines.
  2. `DivData` for `logPart`'s `Z`: show that `ordIs_idProdZ`'s orders are `div₀(q) − Γ` for the
     place certificate's divisor, i.e. match T3b's multiplicities `s ρ_π + eL e_π` with the orders
     of the residue ideals (`ord_β D` where `G/D′ = r`); plus `Z ⊇ d Ō` for the code. The hardest
     match: 500–1,500 lines.
  3. Computing `mm`: the field loop with roots of unity (N5), `T` (T3a), `Pc` (T3b), the base
     search at two primes (T3c, `baseSearch_halts_gt`), `autoPlaceData`; halting from those
     theorems: 500–1,500 lines.
  4. A `logPart` entry point using `torsOrd` (keep the old one): 100–200 lines.
  All of this is for constants a number field; curves over exp/log levels need T4.

- **N7b part 3, the multiplier search** (2026-12-23, branch `n7b`). `T3MmSearch`: over any number
  field `ℚ[θ]/(M)` (`M` need not be integral: `nfFns_valid'` gives the reduction `θ ↦ s` at a
  simple root `s` of `intCoeffs M` modulo `p`), `mmAt` searches with one size `B`: primes `p < B`,
  simple roots, the base search's candidates (`candidates`), and RTB's `autoPlaceData` up to `B`;
  it returns `m_p m_q` for the first two primes where all checks pass. **`mmAt_dich`**: the
  answer is a multiplier for which the two-prime dichotomy holds (`torsion_dich_divGE`), so it can
  be `torsOrd`'s `mm`. `T3MmHalts`: `mmLift` runs `mmAt` on the lifted place certificate
  `cert (liftP P (tOf B))`, whose precision `tOf B` dominates `B s Γ_π + N_j μ_j`.
  **`mmLift_halts`**: some size succeeds, for positive genus and an integral defining polynomial.
  Pieces: `prime_side_auto` (`prime_side_lift'` with the search `autoPlaceData` in place of an
  existence statement, from RTB's `exists_placeWit_ext`: one `m_p` for all precisions),
  `exists_mem_candidates`, and `exists_char0Base_ext` now chooses its integer base abscissas
  away from a given finite set (the special points), which `Char0Pl` needs.
  **Design notes.** (i) The search tries every candidate prime certificate at `p`, not only the
  first (`baseSearch` returns the first, whose abscissas may hit a special point modulo `p`).
  (ii) Halting needs `0 < baseGenus T` (no base points in genus `0`); genus `0` needs its own
  argument (every degree-`0` divisor principal, e.g. `mm = 1`), not done. (iii) Halting is proved
  for an integral defining polynomial (as `baseSearch_halts`); the field loop's polynomial need
  not be integral, so either the lemmas behind `ev_transport` get the `intCoeffs` form or the
  field is rescaled once after the loop. (iv) Left of N7b: building `CurveProb` from R2's curve
  data (`R2` codes over `NFK.NF f`, certificates over `NFC.NF`: a conversion like
  `CurveProbOf.nfConv`), the field loop's output as `P`, `hsys`/`hoff` for `divDataOfProd`, and
  the `logPart` entry point.
- **N7b step 1 and the core of step 4** (2026-12-23). `R2CurveProb`: `probR2 cv n kd fs e`, R2's
  curve `fs` and integrand `e = (h, c)` as an RTB `CurveProb` over the certificate field, through a
  code map `cv` (for number fields `nfkToNfc`) with `ψ ∘ cv = ι ∘ M.sem`; **`Setup.curve_F_probR2`**
  (R2's curve over `K'`, `CField.mapEmb`, is the problem's curve read through `ψ`, the `hSF` of the
  certificate theorems) and **`Setup.fE_probR2`** (the problem's integrand is `esem e`). Not yet:
  `shapeOK` of `probR2` (choose `kd` from `moebM` and the degrees of `fs`). `R2DivDataRes`:
  `prodOrd_single`, the orders of `Πᵢ J_{rᵢ}^{mᵢ}` at a branch that meets one residue `g`
  (`m_g N`, or `0`), the arithmetic half of `hsys`; with `ord_resIdeal_val`, `res_div_simple`,
  `Fits.resFin_eq` and `Fits.locR_eq` it gives `hsys` once the certificate's roots `rCC` are matched
  with the setup's branch systems (`Br.ofSystem`). Handoff: `handoff/n7b_rest_brief_2026-12-23.md`
  (project files).
- **N7b steps 4 and 5: soundness of the log part with the torsion order** (2026-12-23, branch
  `n7b`, about 1,460 lines). New entry point **`logPartT`** (`R2LogPartT`); `logPart` itself and its
  public interface are unchanged, so 8(a) can keep calling it. `logPartT` runs the field loop
  (`extRunN`) on `probR2`, builds an RTB global certificate from R2's normal basis (`globalOfR2`),
  then for each coordinate searches the multiplier (`mmLift` up to `Bmax`), lifts the place
  certificate, and accepts only when run-time checks pass (`certOK`: `P.valid`, `Pc.check`,
  RTB's residue check `torsResCheckP`, `Σ eL = cΓ`, every certificate residue is `0` or one of the
  computed residues, and `coverCheck`). **`logPartT_spec`** (`R2LogPartTSpec`): every answer's ideal
  `Z` has a `DivData`, the returned order is `torsOrd`, and a returned generator is `princGen` of the
  least principal multiple (`none`: no multiple is principal). Pieces: `T3CertRes` (residues along
  the certificate's own roots `rCC`, from `resFin_sem`, so the roots never have to be matched with
  the setup's branches), `R2CertDiv` (**`exists_certDivData`**: the `DivData` of `Πⱼ J_rⱼ^mⱼ`,
  with `Princ m ↔ CertPrinc (m·λ)`), `coordT_spec`.
  Design choices R should know: (i) soundness comes from run-time checks, halting is separate;
  (ii) the exponents are scaled by `λ = denL(s·coord(rⱼ))`, because with ramification `s·coord`
  need not be an integer, so `mⱼ = −λ·s·coord(rⱼ)` and the divisor is `λ` times the certificate's;
  (iii) residues stay `K`-codes, so the check fails when `resPoly` does not split over `K`; the
  halting theorem will need the hypothesis that `cr` finds every root of `resPoly` in `K`.
  **Still open in N7b** (not started): halting of `logPartT` (`shapeOK` of `probR2`, the margin for
  `PtsOK` (probably a code change that lifts the loop's points once), that each `certOK` part and
  `globalOfR2`'s `globalCheck` pass, `mmLift_halts`, which needs an integral field polynomial and
  `0 < baseGenus`), the genus-0 branch (`mm = 1` when `Σ δ + 1 = n`, soundness from
  `riemann_places_g0`), and non-integer field polynomials (rescale the field after the loop, or
  `intCoeffs` versions of `ev_transport`/`ev_agree`/`exists_char0Base_ext`).

- **N7b halting, steps 1–3** (2026-12-23, branch `n7b`). `R2LogHaltShape`: **`shapeOK_probR2`**
  and `discRC_ne_zero_of_curve` (the discriminant is nonzero for any curve read by a `CurveData` in
  characteristic `0`); `probR2` now trims the integrand's rows (RTB's shape check compares lengths
  with trimmed degrees). The field loop then halts by `extRunN_halts`. Non-integer field
  polynomials: the transport lemmas take an integer multiple `fZ = d · f` (`ev_transport'`,
  `ev_agree'`, `redL_embC'`, `simple_root_red'`, `embedZ'`; old names are wrappers), and
  **`mmLift_halts'`** needs no integral field polynomial (it uses `intCoeffs`). Found: `PtsOK`'s
  `inf0` needs the integrand to have no pole above infinity (8(a)'s Möbius shift gives it,
  `resInf_mob_eq_zero`), so it is a hypothesis of the halting theorem; `nd` needs a `Nodup` lemma
  for the loop's points. Handoff: `handoff/n7b_halting_brief_2026-12-23b.md` (project files).

- **N7b halting, step 4: `PtsOK` of the loop's points** (2026-12-23, branch `n7b`). `T3LiftMargin`:
  `liftMargin P = liftP P (marginT P)`, `marginT` the largest `2 dmax + 3 + mufFin` over the points;
  **`liftMargin_margin`**: for valid `P` the lifted problem has `MarginOK` at every point (`dmax`
  is unchanged by lifting, `dmax_lift`). **Code change:** `logPartT` now takes
  `P := liftMargin (P0.baseChange φ P0.k pts inf)` (one lift of the loop's points); `logPart` is
  untouched, and `logPartT_spec` is re-proved with `hSF`/`hfE` stated for the lifted problem
  (`liftMargin_Fc`, `fE_liftMargin` are `rfl`). `R2LogHaltPts`: `certsOf_nodup`, `extLoopN_nodup`
  (the points are distinct, from `RMSpec`'s `Nodup`); **`ptsOK_run`**: for the answer of `extRunN`,
  `PtsOK (liftMargin (P0.baseChange …)) (fun ac ↦ ζ ^ (nLcm pts / ac.2.N))` (`ζ` field:
  `IsPrimitiveRoot.pow_of_dvd`, `dvd_nLcm`; `M`: `liftMargin_margin`). **The infinity hypothesis**
  is `NoResInf f P0`: for every field `ℚ[θ]/(M)` of the loop and every valid choice of branch data,
  `∀ wt ∈ inf.ys, (P0.baseChange (embC f M hr) P0.k pts inf).resInf wt = 0`; this is exactly the
  `hinf0` that `CurveMob.certExistsK_of_curve` proves for the Möbius-shifted problem from
  `resInf_mob_eq_zero`, so 8(a) can discharge it the same way. `ZetaOK` for this `ζf` holds
  trivially (it depends on `N` only); `PtsOK` for the lifted problem needs `P.valid`, which
  `extRunN_valid` gives. Next (step 5): each `certOK` part, `globalOfR2`'s `globalCheck`, and
  `mmLift_halts'`.

- **N7b halting, step 5: blocker found before coding** (2026-12-23, branch `n7b`). `globalOfR2`'s
  `globalCheck` needs `ibCheck`, which needs `coverCheck G (pts.map fst)` for RTB's cover polynomial
  `G = disc · Dc · det[Bⱼ,ᵢ]` (`GlobalCert.G`). The loop's points (`certsOf`) only cover the roots of
  `D · disc` (`ValidFacts.cover`). `Setup.ibCert_check` (T3IBR2) takes `hcov` as a hypothesis and
  nothing in the repo proves it. It is a missing theorem: **the roots of `det` of the normalized
  basis' coefficient matrix lie among the roots of `disc · D`.** Routes: (a) `det² ∣ disc · D^{2n}`
  in `K[t]` (trace-form discriminants: `disc F = det(M/D)² · discr(w)` with `discr(w) ∈ K[t]`,
  Mathlib's `Algebra.discr_of_matrix_vecMul`); (b) from `IndepAt` at an unramified point `z`
  (`D(z) disc(z) ≠ 0`, `N = 1`): the matrix `(Bⱼ(z, yₖ))` is `coeffMat(z) · Vandermonde(y)`, and
  `IndepAt` makes it nonsingular, so `det coeffMat(z) ≠ 0`; this needs a branch system at every
  such `z` over `K̄`. Estimated 200–300 lines on top of the rest of step 5. The rest of step 5 is
  as in the handoff: `ibCertOf_check` over `F'` needs `RegAt/IndepAt/PoleBd/IndepInf` for the
  `F'`-curve, i.e. a transport of `normB_conds` along `ψ : F' → K̄` (the checks themselves do not
  descend: `T3GlobalMap` has only the forward direction `ibCheck_mapR`), plus the normalization
  codes `normBc/normDc/normδL` against `normB/normD/normδ`, and `hprec`/`hprecI` for the lifted
  certificates. Total now estimated 700-1,000 lines. Stopped for a decision (R: this is a big
  missing theorem, not a new hypothesis).

- **N7b step 5, refined analysis of the cover** (2026-12-23). The cover polynomial is
  `G = disc · Dc · det A` (`A = coeffMat B`). (i) roots of `det A` ⊂ roots of `Dc`: from `y^i ∈ span w`
  (`hO`), `Dc · I = m · A`, so `det m · det A = Dc^n` (no branches needed). (ii) roots of `Dc` ⊂ roots of
  `disc` needs the fractions `B_j/Dc` **reduced**, i.e. `gcd(Dc, all entries of A) = 1`: with
  Mathlib's `Algebra.discr_mul_isIntegral_mem_adjoin` (`disc · O ⊆ K[t][y]`) one gets
  `Dc ∣ disc · A_ji` for all `j, i`, and a prime `p ∣ Dc` that misses some entry divides `disc`.
  Without reducedness it is **false**: `(x−z)·B_j / (x−z)·Dc` is the same integral basis, in normal
  shape, with the same `RegAt/IndepAt`, but `z` is a root of `Dc` that need not be a point. Round 2's
  `Good` order does not say `d` is minimal. So step 5 needs a **code change**: `globalOfR2` divides
  `Dc` and every `Bc` entry by `g = gcd(Dc, all entries)` (monic), with `fnWQ (B/g) (D/g) = fnWQ B D`
  on the `K` side. Then (i) and (ii) give `roots G ⊆ roots(disc)` ∪ ... ⊆ the points, via
  `coverCheck_complete` along `ψ : F' → K̄`. Estimate for all of step 5 now 1,000–1,500 lines
  (gcd reduction and its semantics, the discriminant lemma over `K[t]`, transport of
  `RegAt/IndepAt` along `ψ`, normalization codes, lifted precisions).

- **N7b halting, step 5 done** (2026-12-24, branch `n7b`). **`globalOfR2_check`** (`R2LogHaltGlobal`):
  in the setting of `logPartT_spec` (`S : Setup`, `ψ : F' → K`, `hemb`, valid `P` read through `ψ`),
  `(globalOfR2 emb o es P).globalCheck = true`. Code change as chosen ("strip the factor"):
  `globalOfR2` divides `Dc` and all rows by `gcd(D, rows ≠ i₀)` (`T3GcdRed`, `redG/redD/redBs`), the
  lists are canonical (`T3Canon`), the points and infinity certificates are lifted to RTB's
  precisions (`ptsR2`, `infR2`). Proof: K-side data `(Dk, Bk)` from the code lists
  (`R2LogHaltBasis/Rows/Lists`), `exists_row_ne` (coprimality of the reduced rows), roots of the cover
  polynomial `disc·Dc·det` inside the points (`R2LogHaltDisc/Cover`: `cover_red`),
  `Setup.ibCert_check_red` (`T3NormRed`) over `K`, then descent of the basis checks to `F'`
  (`T3Reflect`, `ibCheck_ibCertOf_reflect`). No new hypothesis. Left: steps 6-9 (genus, `certOK`,
  genus-0 branch, assembly).

- **N7b halting, steps 6-9 done: `logPartT_halts`** (2026-12-24, branch `n7b`).
  **`logPartT_halts`** (`R2LogHalts`): in the setting of `logPartT_spec` (a Round 2 setup over
  algebraically closed `K`, codes read through `ψ'`, `hsp`, `hreg`), if `D` is trimmed and coprime to
  `D′`, `cr` finds every root in `K` of `resPoly` (`hcr`), `kd` bounds the code lengths of the curve
  (`hkd`, the `shapeOK` bound) and `NoResInf f (probR2 …)`, then there are `fuel`, `Bmax` and an
  answer with `logPartT … = some ans`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
  Pieces: `R2LogHaltRes` (**`hres_of_roots`**: every computed residue of the certificate is `0` or
  `emb r` for a found root, from `coeff_rCC`/`resFin_eq_zero`, `resPoly_root` and `hcr`;
  `dedupO_complete`), `R2LogHaltCert` (`liftP_valid_bool`, **`certOK_true`**: all of `certOK` for the
  lifted certificate at any lift `t`, from `cert_check`, `cert_torsRes`, the cover and the residues),
  `R2LogHaltCoord` (`coordT_isSome`, `pos_baseGenus`: `Σ δ + 1 ≥ n` from `normCheck`, so genus `0`
  versus `0 < baseGenus` is a case split), `R2LogHalts` (the assembly: `normBasis_spec`,
  `shapeOK_probR2`, `extRunN_halts`/`extRunN_valid`, `ptsOK_run`, `globalOfR2_check`, `certOK_true`;
  `Bmax = 1 + max_j B_j`, with `B_j = 0` in genus `0` and `mmLift_halts'` otherwise, where `ψ` is
  written as `liftK ∘ rho` by `exists_root_comp`). Genus `0` is also in the code: `genusZero`, `mmSearch`
  (`mm = 1`), soundness `certPrinc_g0` (`R2LogHaltG0`, from `riemann_places_g0`), `coordT_spec`
  re-proved. Hypotheses of the halting theorem beyond `logPartT_spec`'s: `hcr`, `NoResInf` (both
  agreed), and the input conditions the code's guard tests: `D` trimmed (`hlen`) and `kd ≥` the code
  lengths of the curve (`hkd`). `hD` follows from `hc`, `resPoly ≠ 0` from `resPoly_ne_zero`.

## 2026-12-23: Abhyankar closed (A3–A6 and B1–B3)
- A3–A6 (`R2AbhCurve`, `R2AbhOfRoot`, `R2AbhUnram`, `R2AbhRbar`, from branch
  `claude/brave-goodall-menr97`), rebased onto the hcurve/scurve merge; two lines adapted to
  `zMap_X` now giving `Ring.inverse`.
- B1, B2 (`R2AbhFac`): every factor field of the `s`-curve ring has a reduced `R̄`
  (`SB.fac_rbar_isReduced`, from `abhyankar_field`); `R̄` of a reduced Artinian algebra is reduced
  when every factor's is (`rbar_isReduced_of_factors`); together `SB.rbar_isReduced`.
- B3 (`R2AbhPlug`): `abhyankar` proves `AbhyankarProp` with `E = lcm(1, …, n)` for every curve
  with a `Setup`. `xOracle_spec_s` no longer takes `hab`; `scripts/open_gaps.txt` lists no gap.

## Hermite completeness (2026-12-23, branch `hermite-complete`)
- **M2_PLAN step 5 proved**: **`hermite_spec`** (`R2HermSpec`). For `f = Σ Aⱼ wⱼ / D` with `w` a
  basis of the integral closure of `K[t]` and every irreducible factor of `D` normal, `hermite`'s
  output satisfies `f = Σᵢ (Σ Bᵢⱼ wⱼ / Vᵢ^mᵢ)′ + Σ A′ⱼ wⱼ / D′` exactly, with `D′ ≠ 0` squarefree and
  normal. `hermite_spec_const`: the curve case (`t′ = 1`, constant coefficients) needs no hypothesis.
- Files: `R2HermChain` (gcd chain; `pᵏ ∣ gcd(f, f′) ⇔ pᵏ⁺¹ ∣ f` in char. 0), `R2HermInv`
  (**`hermMat_det_coprime`**, Bronstein's Prop. 2.2, through `normal_logDeriv` at the places of the
  integral closure), `R2HermDen` (**`derivMat_den_good`**: `E` squarefree with normal factors,
  from `place_twist`/`place_special` and reduced `toW` denominators), `R2HermStep`
  (`hermStep_some`, `hermStep_none`, `adj_solve`), `R2HermSpec` (the loop: each step lowers the
  highest multiplicity, so the fuel `deg D + 1` suffices).
- Code change in `R2HermCode`: Yun's `sqfList` replaced by `gcdChain` (and `monicC`); the three
  examples in `Examples/CurveHermite` give the same outputs.
- For 8(a): split special factors (`p ∣ p′`) off `D` before `hermite`; `derivMat_den_good` may also
  serve the log part (the derivation's poles at normal places are simple).

## Step 8(a), first part (2026-12-23, branch `integrate-8a`)
- **`integrateL`** (`R2IntL`): the integrator on `L = K(t)(θ)`, `t′ = η` or `η t` over a level
  `K`. `f` in the basis of `normBasis` (`toW`); `hermiteL` (`R2HermL`); the remainder `h + s`
  (normal part and special part); then `derivSolve` on `(h + s, −v₁, …, −v_r)`; the answer is the
  rational part plus `Z`, and the `cᵢ`. **Hook**: `vs`, the log derivatives the log part is to
  propose (residues of `h`, of `s` at `t = 0` and above infinity, torsion over a tower level), is
  an argument; `[]` until the log part on `L` exists.
- Proved, no hypothesis beyond the curve's setup (`Setup`, `θ`'s powers spanning `L` over `F`,
  `L/F` separable, `t′`, no new constants):
  - `rdeT_sound` (`R2RdeTSound`): constant parameters meeting `rdeT`'s conditions give a solution
    `Z = (Σ yᵢ wᵢ)/Q`, for any bounds and oracle (`infPrde_sound` and `QZ_eq` read backwards).
  - `derivSolve_sound`, `derivSolve_complete` (`R2DerivSolve`): `Z′ = Σ cₘ gₘ` with `c₀ = 1`,
    from `rdeAuto` with `f = 0`, its conditions solved by `linSolve`; complete over an `XLevel`
    (from `XLevel.rde_complete` and `linSolve_sound_none`).
  - `hermiteL_spec` (`R2HermL`): `f = Σ gᵢ′ + h + s` exactly, `h`'s denominator squarefree with
    normal factors and prime to `t` at an exponential level, `s` over `tˢ` (`0` at a primitive
    level). No hypothesis on `D`: the special irreducibles are split off (`normal_of_not_X`, from
    `exp_special_X` and `prim_not_special`).
  - `invOk_of_sep` (`R2InvOkSep`): the minimal polynomial of `θ` over `F` is the curve's
    polynomial, separable, so `F_Y(θ) ≠ 0` and the inverse check passes; the completeness
    theorems take no `hinv`.
  - `integrateL_sound` (`f = G′ + Σ cᵢ vᵢ`, constant `cᵢ`, any oracle) and
    `integrateL_complete` (with the level's oracle: if `f = Z′ + Σ cᵢ vᵢ` for some `Z ∈ L` and
    constants, it answers).
- `Examples/CurveIntL`: on `θ² = t² + 1`, `∫ 3t²θ = (1 + t²)θ` and `∫ −θ/(t³ + t) = θ/t`
  (`t = eˣ`), `∫ tθ/(x(t² + 1)) = θ` (`t = log x`), and `∫ θ` not in `L`.
- Left for 8(a): the log part on `L` and its contract (Liouville on `L`: if `f` is elementary then
  `f = Z′ + Σ cᵢ vᵢ` for the proposed `vᵢ`), which gives `nonElem` and `IntSpec` on `L`; then the
  milestone theorem's class with algebraic tops. Residues outside `K` make the `cᵢ` algebraic, so
  `derivSolve` will then run over a base change `K(c̄)` of the tower.


## Parametric elementary integration (2026-12-28, branch `param-elem`)
- **`ParLevel`** (`ParLevel`): a tower `Level` with `pe`, a basis of all constants `c` for which
  `Σ cⱼ fⱼ` has an elementary integral (`pe_spec`). Base `C(x)` for any constant field `C` with a
  `RischField` (`ParLevel.ofConst`; `base`, `baseNf`), steps `ext` and `ext?` as for `Level`.
- **`ParLevel.elemMod f ωs`**: constants `d` and an antiderivative of `f − Σ dⱼ ωⱼ`
  (`elemMod_some`), or `none`, exactly when no constants of the field work (`elemMod_eq_none`).
- Method. Everything step 1.5 produces is linear in the integrand once the denominator is common:
  - `ParSpan`: spanning lists for conditions on constants; conditions are added one at a time.
  - `ParHermite`: Hermite reduction leaves one squarefree `s` for all `fⱼ`, and the residue test of
    `Σ cⱼ fⱼ` is a linear system in `c` (`par_shape`, `resRows_iff`).
  - `ParExp`, `ParPrim`: the coefficients of the polynomial part give one parametric Risch equation
    each. What is left lies in `K`: `expProj_spec`, `primProj_spec` are the one-step projections
    from `K(t)` to `K`. The primitive one holds for every primitive `t` without new constants.
  - `ParProj`: a projection and the answer over `K` give the answer over `K(t)`.
- Two lemmas are now shared with the integrator: `prim_logPart_elem` (`PrimDecide`) and
  `expSplit_sem` (`ExpShape`).
- `Examples/ParElem`: `∫ (eˣ/x² − d eˣ/x)` gives `d = 1`; `∫ (eˣ/x − d eˣ/(x + 1))` is not elementary
  for any `d`; over `ℚ(√2)`, with `t = e^(√2 x)`, `∫ (t/x² − d t/x)` gives `d = √2`.
- Limit: no curve at the bottom of the tower.

## Parameters as constants (2026-12-28, branch `param-const`)
- **`paramField`** (`ParamField`): `C(a)`, `a′ = 0`, is a field of constants with procedures when
  `C` is one. Repeating it gives `ℚ(a, b)`, …; `ParLevel.ofConst` then gives the base `ℚ(a)(x)`.
- **`ktRoots`** (`KtRoots`): the roots in `K(t)` of a polynomial over `K(t)`, from the roots in `K`
  of polynomials over `K`; exact (`ktRoots_spec`). Method: `l y` (`l` the leading coefficient) is a
  root in `K[t]` of a monic polynomial, and roots in `K[t]` are found one coefficient at a time
  (`exists_mem_polyRoots`). No factorization, no derivation.
- `ConstField` now treats a field of constants on codes (`constOpsOf`, `constRischFieldOf`);
  `constOps` and `constRischField` are the case where an element is its own code.
- `Examples/Params`: roots in `ℚ(a)`; with `t = e^(a x)`, `∫ (t/x² − d t/x)` gives `d = a`.
- An answer is about the indeterminate `a`. Particular values of `a` can behave differently.

## A parametric "no" survives new constants (2026-12-28, branch `param-const`)
- **`descends_of_constGen`** (`ParDescent`): `E ⊇ F` generated by constants, `fᵢ ∈ F`. If constants
  `cᵢ` of `E` with `c_{i₀} = 1` make `Σ cᵢ fᵢ` elementary over `E`, then constants of `F` with the
  same normalization do so over `F`. For one integrand this is RTB's `ConstDescent`.
- Method, one constant at a time. Algebraic: add up the conjugates, the coefficients become traces.
  Transcendental: clear denominators, so that the combination is `Σₖ tᵏ gₖ` with `gₖ ∈ F`;
  `t ↦ 2t` preserves elementary integrals, and comparing separates the `gₖ`.
- **`ParLevel.elemMod_eq_none_iff_ext`**: so `elemMod` answers `none` exactly when no constants of
  any such `E` work.

## Few parameters in the parametric Risch equation (2026-12-28, branch `prde-tidy`)
- `polyPrde` got from the level below one new parameter for every solution `hⱼ`, although the
  conditions determine almost all of them. The number of parameters roughly doubled with every
  coefficient, and again with every level.
- **`prdeTidy`** (`PrdeTidy`) solves the conditions first (`constNullIdx`: `constNull` with the free
  unknown of each basis vector). A coefficient of the solution is now a form in the old parameters
  and at most one new one. `prdeTidy_complete`: no solution is lost. Soundness is unchanged, since
  `polyPrde` checks the whole equation at the end.
- Measured (interpreter), `y′ = c₁ η + c₂/x` over `ℚ(x)(log x)`: 94 parameters and 465 conditions
  before, 6 and 22 now. Integrals over `ℚ(x)(log x)(log log x)` that did not finish in 110 s take
  about 2 s (`Examples/ParElem`, `loglog`).

## Realizations and the generator of `y′ + a y = 0` (2026-12-28, branch `prde-tidy`)
- **`Realization L E`** (`Realize`): the field `K` of a level embeds in a differential field `E` as
  soon as `E` has elements that satisfy the tower's equations (`Realization.ofConst`,
  `Realization.ext`). Evaluation at the new element is injective, since the level adds no new
  constants (`eval_injective`, from `normal_prim` and `normal_exp`).
- If `E` is generated by the tower and constants, the answers hold in `E`:
  `Realization.integrate_spec` for the integrator, `Realization.elemMod_eq_none_iff` for `elemMod`.
- **`kerGen`** (`KerGen`): a nonzero solution of `y′ + a y = 0`, of which all others are constant
  multiples, or `none` when `0` is the only one (`kerGen_spec`).
- **`relBasis`** (`RelBasis`): all rational vectors `r` for which `Σ rⱼ zⱼ` is a logarithmic
  derivative up to an integer factor, from `logDerivRel` (`relBasis_spec`). For `zⱼ = uⱼ′` these are
  the `r` for which `exp (Σ rⱼ uⱼ)` is algebraic over the field.
- **`logIn`, `expIn`** (`Dependent`): when `newLevelOk` refuses `log u`, an element `y` of the field
  with `log u = y + c`; when it refuses `exp u`, `(exp u)ⁿ = c v` with `v` in the field, and `n = 1`
  whenever that is possible. `Realization.log_cases` and `Realization.exp_cases` state this for the
  actual logarithm or exponential in any realization.
- **`Tower.root`** (`TowerMap`): replaces `exp u` anywhere in a tower by `exp (u/n)`, which `n ≠ 1`
  asks for (`exp x`, then `exp (x/2)`), and carries the levels above along. They stay new, since a
  derivative or a multiple of a logarithmic derivative over an algebraic extension already is one
  below (`NewAlg`, by trace and norm). The map from the old tower to the new one computes on codes
  (`LevelMap`), and every realization of the old tower with an `n`-th root of `exp u` realizes the
  new one with the same values (`Tower.root_realization`).
  Not done: a front end that builds the tower from an expression, and the proof that a root that
  is left after this step is a true algebraic one (`exp (log x/2)`).

## Roots above exp/log levels, given the logarithms (2026-12-28, branch `roots`)
- **`decideL us f`** (`R2Decide`): the integrator on `L = K(t)(θ)`, `K` a level, `t` a log or an exp.
  **`decideL_spec`**: `IntSpec` on `L`, so an antiderivative or a proof that there is none, whenever
  the elements `us` cover the units away from the poles of `f` (`Covers`, `LogCover`).
- Method. Subtract the normalized trace: `f − Tr(f)/n` is integrated on `L` by `integrateL`, and what
  is left lies in `K(t)` and goes to the integrator of that level. After the subtraction nothing from
  `K` or `K(t)` is left on `L`, so the only question is which logarithms to try:
  - `exists_liouville_algConst` (`R2AlgConst`): an elementary integral is a Liouville form over
    algebraic constants, with all its elements in the field they generate.
  - `awayUnit_of_liouville` (`R2Away`): if the coefficients are independent over `ℤ`, the arguments
    of the logarithms are units away from the poles of `f` (and from `t` at an exponential level).
    From `normal_logDeriv` and `place_twist`; no residue is computed.
  - `exists_primitive_of_trace_zero` (`R2Cover`): with covering `us` and trace zero,
    `f = Z′ + Σ cₖ (uₖ′/uₖ − Tr(uₖ′/uₖ)/n)` with `Z ∈ L` and constants `cₖ ∈ K`.
  - `elTr_spec` (`R2ElTr`): the normalized trace, computed.
- `LogCover e us`: over every finite extension of `L` by constants, a power of a unit away from `e` is
  a product of integer powers of the `us` times an element algebraic over `K`. Such `us` exist in `L` only
  when the constants contain those of the residue fields over `e` and infinity (up to powers), so `decideL_spec`
  asks for them for the one denominator of `f`, over constants that the caller chooses.
- **Larger constants** (`R2ConstExt`, `R2CurveField`): `decideCurve_constExt` runs `decideL` over a
  tower `T₁` with more constants and answers for the integrand over the small tower: an
  antiderivative in the larger field, or no elementary integral at all. `Tower.toX` gives the
  oracles at infinity of the tower that `Tower.map` builds, `CurveField` is the curve as a field
  (`K(t)[Y]/(F)`, with its derivation), `curveMap` the small curve in the large one.
- **The larger tower** (`BaseMap`): `AlgMap.ofConst` is `C(x) → C'(x)` on codes for an algebraic
  extension of the constants, `nfCode` the case `ℚ(α) → ℚ(β)`, `paramCode` the case `C(a) → C'(a)`.
  `Tower.map_constGen`: the tower built over it is generated by the small one and constants, as
  `decideCurve_constExt` asks. `constClosed_map` (`R2ConstClosed`): if `K` is algebraically closed in
  the small curve, the larger constants are in the large one.
- **Unknown constants** (`R2DerivSpan`, `R2CurvePe`): `curvePe us gs` is a basis of the constants `x`
  for which `Σ xⱼ gⱼ` has an elementary integral on `L` (`curvePe_spec`), given covering `us` and the
  same procedure for `K(t)`.
- **Covering from `L` alone** (`R2CoverUnits`): `logCover_of_units` needs the units of `L` only, if
  conjugate units differ by constants. `logCover_ratFunc_X`: on the line, `t` covers.
- **Relations → covering logarithms** (`R2CoverRel`, `R2CoverPlaces`). Places as orders
  (`PlaceOrds`: additive, and a unit away from `e` with orders `≥ 0` at the places over `e` and
  infinity is algebraic over `K`). `logCover_of_rel`/`covers_of_rel` (any genus): certified
  relations (units with the given order vectors) that span the relations modulo torsion (`RelSpan`)
  cover. `placeOrds_plc`, `plcOrd_const`, `finite_plc`: the height-one primes over `e` and over
  `z = 1/t` satisfy `PlaceOrds` for a Round 2 setup; `covers_of_rel_plc` is the statement with these
  places. Constant extensions enter only through `ExtSplit` (a conjugate of a unit differs from it by
  a constant): it holds when every place over `e` and infinity has residue field `K`, or residue
  fields that add no constants; otherwise `LogCover` has no solution in `L` and the constants must be
  extended first (`decideCurve_constExt`).
- **Relation functions** (`R2CoverExt`, `R2CoverRelFun`). `extSplit_plc`: constant extensions
  split when every place over `e` and infinity has residue field `K` (`PlcResK`). `princGen_of`:
  the principality test with any lattice at infinity (`rrLat_spec_of`) finds `c u` for `I = u Ō`.
  `relFun_spec`: from an ideal code of the finite part of a relation and a lattice code of its part
  at infinity (`InfBound`), `relFun` has exactly the relation's orders. `covers_relUs` (any genus,
  relations that span, `PlcResK` and the codes).
- **Divisor codes from prime codes** (`R2CoverDiv`). `exists_val_eq`: approximation with an
  exact valuation at one place (Chinese remainder theorem). `divCode_idInv`: `(Ō : J)` by
  valuations. `relCode_spec`: `(Ō : (Ō : I) I₀)` codes `r − r₀` (`DivCode`) with the code facts.
- **Pieces of Riemann's inequality** (`R2CoverCount`, `R2CoverRiemann`, `R2CoverDeg`, `R2CoverG0`).
  `ResK`: valuations with residue field `K`. The orders of `e`, `z`, `t` at the places;
  `finrank_polyComb`: the `Σ pᵢ wᵢ` with `deg pᵢ < rᵢ` have dimension `Σ rᵢ`; elements of exact order
  at one place over `e` or infinity (`exists_fin_val`, `exists_inf_val`); `isRel_of_ge_pair`: orders
  `≥ D` and `≥ −D` give a relation (no product formula: `x x'` is a constant). `rrLat_basis`: the
  basis of `Ō` normal at infinity that `rrLat` computes. The count itself is weighted by the degrees
  of the places (below).
- **The lattice at infinity of a divisor** (`R2CoverInfLat`). `jInf r`: the fractional ideal of the
  integral closure of `K[1/t]` of `r` at the places over infinity; `infBound_iff_jInf`: `InfBound r x`
  iff some `s(z)`, `s(0) ≠ 0`, puts `x` into `jInf r`.
- **Codes at the places** (`R2CoverQuot`, `R2CoverQuotP`, `R2CoverPrime`, `R2CoverEnum`, `R2CoverInfCode`,
  `R2CoverG0C`). `qxBasis`: `B / (t − a) B` has the basis `w̄` over `K`; `primesP_of_resFields`: over any
  irreducible `p`, the residue fields of `B / p B` (`resFields`) give the maximal ideals over `p`, of any
  degree. `rootsOf`: the roots of `e` from its linear factors. At infinity the same codes over the integral
  closure of `K[1/t]` (`intBasisT` of the curve at infinity, over `z = 0`) code the places at infinity;
  `infBound_coord_iff`: a free basis of `jInf r` is a lattice code at infinity.
- `R2CoverG0Ext`: the Dedekind instances on `K(t)[Z]/(F)` (`AL M₁ Fc`, `algTheta`, as `extInt_spec` uses it) and
  the genus-`0` check `G0Check` on the computed exponents.
- `PlcResK` is not reached by extending constants in general: over `K = ℚ(x)`, `t = log x`, the place over `t² − x` has
  residue field `K(√x)`, which no constant extension makes equal to the constants. What holds instead: when the residue fields
  add no algebraic constants, constant extensions split (`ExtSplit`) and, in genus `0`, the functions with divisor
  `deg(P₀) P − deg(P) P₀` cover. Over smaller constants (`t² − 2` over `ℚ(x)`), `Covers` fails for every list in `L`, so the
  constants have to be extended first (`decideCurve_constExt`); `CovOk` has no such step.
- **Residue fields that add no constants** (`R2CoverExtCl`): `ResCl ν`: every monic irreducible polynomial over `K` with
  constant coefficients stays irreducible over the residue field of `ν`. `extSplit_of_resCl`: `ExtSplit` from `ResCl` at the
  places (constant primitive element `exists_const_primitive_top`; inverses modulo the maximal ideal in its powers, `exists_inv_mod`,
  `cint_inv_pb`). `PlcResCl` at the places.
- **Places of any degree** (`R2CoverCountD`, `R2CoverDegD`, `R2CoverG0D`, `R2CoverW`): `ResD`/`PlcResD` (residue bases),
  `exists_val_le_d`, `sum_le_of_span_d`, `sum_plcN_fin_le_d`, `sum_plcN_inf_le_d`, `isRel_of_rrLat_d` (genus `0`: every vector
  of weighted degree `0` is a relation), `relSpan_of_wHyperplane`, `wHyperplane_of_base`, `covers_g0_weighted` (relations
  `deg(P₀) P − deg(P) P₀`, `PlcResCl` and `PlcResD` in place of `PlcResK`, relation codes `Js` assumed). `R2CoverResB`: residue
  bases of `Ō / P` are residue bases of the valuation.
- **Places of degree `> 1`, computed** (`R2CoverQuotP`, `R2CoverPrimeP`, `R2CoverEnumP`, `R2CoverWDiv`). `Ō / p Ō` for a monic `p`
  of degree `δ` has the basis `tˢ w̄ᵢ` over `K` (`qpBasis`) and the table `tabP`; `primesP_of_resFields`: its residue fields (`resFields`)
  give the maximal ideals over `p`, as kernels of `φⱼ : Ō → K[Y]/(mⱼ)`; `mem_ker_iff_span`: the kernel is spanned over `K[t]` by the
  `p wᵢ` and the lifts of `linNull` of "`Σ v_N z_N ≡ 0` mod `mⱼ`". `placeCodesP_spec`: prime codes, degrees `deg mⱼ` and residue bases;
  `codesOverP_spec`: over the distinct factors of `e` (or `z` at infinity) every place once. `wJs`, `wUs`: codes of
  `deg(P₀) P − deg(P) P₀` by iterating `relCode` (`addCode`, `subCode`, `divCode_iter`).

## Covering logarithms over `K(γ)` (2026-12-29, branch `covers`)
- **`L(γ)` as a curve over `K' = K(γ)`** (`R2ConstBase`). `H` monic irreducible over `K` with constant coefficients stays
  irreducible over `L` when `K` is algebraically closed in `L` (`irreducible_map_of_intClosed`). `LG = L[y]/(H)`: `K'[t] → LG` is
  injective (`polyMap_injective`, by `p = Σ ρˡ pₗ`), `LG` is finite over `K'(t)` with the same generator `θ` and equation
  (`setup_lg`, `span_lg`), `K'` is algebraically closed in `LG` (`cl_lg`, by a primitive element of `K(x, γ)`), the constants of `LG`
  lie in `K'` (`const_lg`), and logarithms that cover over `K'[t]` cover over `K[t]` (`logCover_lg`).
- **The bridge** `constCovers_of_lg`: from `Covers (algM M H) θ k (liftK e) us` on `LG`, `ConstCovers M θ k e H (us.map splitEl)`
  on `L`; `splitEl` writes an element coded over `K'` as `Σ γˡ Sₗ`, `Sₗ ∈ L` (`splitEl_spec`, by inverting the denominator in
  `K(t)[y]/(H)`). **`constCovers_g0`**: the same from the genus-`0` hypotheses over `K'` (`covers_g0_relUs_w` on `LG`); what is left
  to deliver is the codes over `K'` (`oW`, `hR`, `hres`, `Js`).
- The cover files take a `CodeField` (a model `M` and its operations) in place of a `Level`, because `K(γ)` has new constants
  and no `RischField`.

## Exp and log above roots, given the logarithms (2026-12-29, branch `above-roots`)
- **`RootLevel`** (`ExtTower`): a level of a tower that carries procedures for all finite extensions `K[y]/(F)` of its field
  (`ExtOps`, specification `ExtSpec`): factoring, the parametric Risch equation, integration, the logarithmic derivative test.
  The base is a field of constants (`ExtSpec.const`). The steps are a root (`ExtSpec.alg`), `x` over constants (`ExtSpec.x`),
  and an exp or a log (`ExtSpec.kt`), so after `x`, roots, exps and logs can alternate in any order. No step may add a constant.
- **Bases** (`ConstBase`): `ConstLevel` is a field of constants with a zero test, rational null spaces, rational roots and factoring in one
  variable; roots in the field follow from the factors (`linRoots`). `ℚ`, a root of an irreducible polynomial and a parameter are instances, so
  `ℚ(√2)`, `ℚ(a)` and `ℚ(√2)(a)` are bases (`Examples/ConstTower`).
- Why all finite extensions: over `K(t)`, a curve needs the Risch equation of `K` over the residue fields at the points above
  special places, which are finite extensions of `K`.
- **A root over a level:** an extension of an extension is an extension, by a primitive element (`tower_iso`); factoring over
  `K[y]/(F)` is Trager's norm method (`FactorAlg`).
- **An exp or a log over a level** (`ExtStep`), for an extension `L` of `K(t)`:
  - `closK` (`CurveClosure`): the algebraic closure `K₂` of `K` in `L`; `upPoly` (`ExtBase`): `L` as an extension of `K₂(t)`.
  - `extSol` (`CurveSol`): the Risch equation on `L`. Finite places bound the denominator (`R2DenL`), the places at infinity,
    and at `t = 0` for an exp, bound the rest (`PlaceInf…`). At one place the coefficients are found one after the other over
    the residue field (`resFields`, `ResFields`). What is left is linear algebra over the constants.
  - `extInt` (`ExtInt`): `decideL`'s method with `extSol` in place of the oracles at infinity.
  - `extLdr` (`ExtLdr`, `AlgLdr`): an element whose logarithmic derivative is allowed is, up to powers, a product of units of `L`
    away from the poles and an element of `K₂(t)`, so the test on `L` becomes the one on `K₂(t)`.
  - `facKt` (`FactorKt`): factoring over `K(t)`: the factors at one point `a`, lifted as power series in `t − a` (`FactorLift`). The divisors at `a`
    are still tried one by one, so many factors at `a` that belong together are slow.
- **The logarithms and their constants** (`R2ConstCover`): elements of `L` that cover the units away from `e` (`Covers`) need not exist,
  because a point over `e` or infinity can have a residue field with new constants (`e = x² − 2` over `ℚ`). So the list is a monic
  irreducible polynomial `H` over the constants with polynomials `S` over `L`: the `S(γ)`, `H(γ) = 0`, cover the units of `L(γ)` (`ConstCovers`).
  - The integrator stays on `L`: the traces of `γʲ S(γ)′/S(γ)` are the derivatives it has to try (`exists_primitive_trace`), and
    the trace of `γʲ log S(γ)` is a log term over the roots of `H` (`HoldsTrace`, `conjItems`).
  - The logarithmic derivative test uses the norms of the `S(γ)` (`conjUnits`).
- **Such lists always exist** (`exists_constCover`, `exists_covOk`): over all algebraic constants, a unit away from `e` is determined, up to a
  constant, by its valuations at the finitely many places over `e` and infinity (`exists_unit_gens`), so the units have finitely many generators, and these
  need finitely many constants. `RootLevel.adjoinX` and `RootLevel.adjoinExt` are the steps without a hypothesis on the logarithms.
  They pick the lists by choice, so `RootLevel.decide_iff` on them says that the hypothesis can be met, not that a program decides.
- **What the hypothesis covers:** a level has the set `Covered` of the extensions on which its lists cover (`CovOk`: one curve, every denominator).
  `RootLevel.alg` asks that the root's extension is in it. "Not elementary" rests on the lists of this level and of every level below, for the curves
  in use.
- **What needs no complete list:** an answer "elementary" is right when the lists are only usable, that is their entries are what they claim
  (`UsableAt`, `step_int_sound`). Proved for one exp, log or `x` step over a level that is right.
- **A list that is proved to cover** (`OddCurve`): on `y² = f` with `f` squarefree of odd degree, the only units without finite poles are constants
  (`const_of_unit_odd`), so the empty list covers there. `Examples/OddRoot`: `√(x³ + 1)` has no elementary integral.
- **Is a root new?** (`RootKind`): `rootKind` says for an irreducible factor of the polynomial whether the root is in the field, is new, or brings a
  constant, which it returns with its minimal polynomial. For `yⁿ = a` this is a question over the field below (`radConst`).
- **Every elementary function lies in a tower** (`ElemTower`): `exists_tower`, by values in a differential field (`Realization`). A logarithm that is
  not new is an element plus a constant, a power of an exponential that is not new is an element times a constant, and a root is an element or needs a
  constant (`rootStep`). A missing constant is added at the base, as a root or a parameter (`exists_addConst`), and the tower is built again. This stops
  because the constants lie in one finitely generated field (`FgSubfield`: an intermediate field of a finitely generated extension is finitely generated).
- **A program that builds the tower** (`TowerCode`, `TowerBuild`, `ConstTowerLevel`, `TowerSupply`): `buildTower` takes a list of steps (`TStep`: a logarithm,
  an exponential or a root over expressions in `x`, constants and earlier steps) and returns the procedures of a tower with a code for every step.
  - A step that is not new is rewritten (`logIn`, `expIn`, `rootKind`). A missing constant is named by an expression in `x` and the steps, and the tower is
    started again over a field that has it. All constants are coded again then, so no map between fields of constants is needed.
  - `buildTower_ok`: the codes have the values of the steps in any differential field where the steps satisfy their equations. `buildTower_decide`: the
    integrator is exact there. Both take a supply of constants (`ConstSupply`, `SupplyOk`).
  - It stops without a limit on the number of starts (`buildFrom`, `Restarts`): a missing constant has a rank (steps left, exponent, degree of the root), and
    the program goes on only when the rank goes down. When it does not, the constant lies in the field of constants already (`need_again`), so the supply had
    a constant without a code for it. `StopSpec`, `towerAt_stop`: a constant ends the run only when the tower of the constants has no code for it.
    The other reasons to stop (`Stop`): a root whose curve has genus 1 or more, no proof of which factor belongs to a root, `log 0`, or a wrong reference.
  - `supply`: fields of constants from the constant tower (`towerR`), each with factoring (`Tower.level`) and an expression for every code (`Tower.ex`). A constant
    germ at `x₀` is its value there, so a missing constant is found by evaluating its expression at `x₀`; the factor that belongs to a root is the one whose
    values at `x₀` leave no other choice.
  - `towerAt_decide`: germs at `x₀` that solve the equations of the steps, with principal values, exist (`exists_germs`), and the integrator of the tower is
    exact for them. Schanuel's conjecture is a hypothesis, for the constants only.
  - The logarithms on the curves are those of genus 0 (`covFunG0`); `TCode.chk` tests the genus, and a root whose curve has genus 1 or more is refused.
  - Runs (`Examples/TowerAt`, `scripts/bench/TowerAt.lean`, interpreted, not theorems): `√x √(−x)` finds `i` (17 s), `√x √(2x)` finds `√2` (16 s), `log(2x)` after
    `log x` finds `log 2` (0.4 s), `x^√2` (0.9 s), `1/(x √(log x))` elementary and `√(log x)` not (3 to 4 s), `exp(√x)` elementary and `exp(√x)/x` not (1 to 2 s).
  - A constant is one fraction of two sparse polynomials with rational coefficients, in all roots and parameters of the field of constants at once (`FlatPoly`, `FlatRed`,
    `FlatCode`, `FlatStep`, `FlatRoots`, `FlatTower`), and not a fraction of fractions, one per level. The roots have relations (`Rels`), and powers above their degrees are
    reduced. `Tower.flat` carries the proved operations of the tower over to these codes (`Recode`), and `codeAt` reads the field operations of a constant into them.
    The gcd that keeps the fractions small (`PP.gcd`) is a hint, checked by exact division: it takes out monomials, drops powers that the others determine
    (`PP.shape`, for homogeneous polynomials), and reads the gcd off one integer value (`PP.gcdValue`).
    The tower works with `Lz` codes (`FlatLazy`): a fraction that is worked out only when it is needed, with its value at one integer point. A value other
    than `0` shows that the fraction is not `0`, so Euclid's algorithm for two polynomials without a common factor (`gcdM`) works out no fraction.
  - Not yet: roots that are not radicals (their value at the point has no name), constants that are roots of irrational constants outside the field (`√(1 + √2)`),
    parameters, and curves of genus 1 or more.
- **From a formula to a printed answer** (`Formula`, `FormulaText`, `FormulaChange`, `FormulaSound`, `ElemGerm`): `Formula.run` takes a formula of `AntiderivCheck`.
  - `read` lists its steps, `towerAt` builds the tower at one of twelve points, the integrator decides, `Back.answer` writes the antiderivative, and
    `AnswerC` prints it. Each stage gives a result or its reason (`Verdict`).
  - `changes` removes levels first: `exp (q log a)` becomes a power of a root, several roots become one if their products are powers of one root, a root whose curve has a parametrisation is replaced by
    the variable of it (conics with the square root of the first coefficient), and `u = xᵍ`, `u = exp`, `u = log x` where the integrand is a function of `u` times `u′`. The answer
    is written back in `x` and the root, `Σ cᵢ(x) yⁱ` plus logarithms.
  - Proved: `IsGerm` gives a formula its germ at a point, with principal values there; `read` keeps it (`read_ok`); so "not elementary" means that no germ
    of an elementary function (`ElemGerm`: field operations, exponentials, logarithms, algebraic functions) has the integrand as its derivative
    (`NotElemAt`, `decide_notElem`), given Schanuel's conjecture for the constants. The integrand has a value at the point: at a pole with a residue no
    meromorphic function at all has it as its derivative, and the statement would be empty. The verdict names the point, since a formula can be elementary
    on one side of a branch point only (`exp(x²)(1 + √(x²)/x)`). `complexify` keeps the value of the input at real points (`FormulaInput`).
    A printed answer has the proof about its derivative, and names the points around which it is proved if that is not everywhere its numbers agree.
  - On a curve of genus 1 or more (`genusPos`, Riemann–Hurwitz) `search` integrates with the logarithms that the genus-0 program finds there. The list may miss
    some, so only an answer whose derivative is checked counts; else the integral is refused.
  - A change of the variable is proved for the result, not for the search (`ChangeSound`): for any formula `v`, if `f(v) v′` has no elementary antiderivative
    near `p`, then `f` has none near `v(p)` (`not_elem_of_pull`). So `decide` runs the tower once more on `pulled f = f(v) v′`, with its own roots, and
    only that run counts. If it finds another branch than the changed integrand, there is no verdict. Refusals prove nothing.
    `scripts/bench/Formula.lean change` compares each changed integrand with the integrand at three complex points, numerically.
  - Trigonometric integrands run with `u = exp (i z)`. If that leaves a curve of genus 1 or more, or several roots, `sin z`, `cos z` and `tan (z/2)` are tried as the variable, and
    `sinh`, `cosh` and `tanh (z/2)` for a real exponent (`trigChange`): `cos³/(a + b sin²)^(3/2)` is a function of `sin` times its derivative.
  - Parameters (`Fn.par i`) are symbols in the formula. A run takes logarithms of primes, or powers of them where a root of the parameter is needed (`parConst`, `withParams`),
    which are independent given Schanuel's conjecture. A printed answer has its derivative proved for all values of the parameters near those numbers (`ParVal`). Where a choice
    of a branch depends on them, as in `√((a + bx²)²) = a + bx²`, the answer is tried with other values of both signs, and the choices that fail there are printed (`AnswerC.print`),
    and so are the factors of its denominators that depend on parameters only (`parDenoms`).
  - "Not elementary" with parameters (`Param*.lean`): let the parameters be functions `ν i ∈ ℂ⟦X⟧` of a new constant symbol, with the sample numbers as their values at
    `X = 0`. The formula is then a series `F` over the field `E` of elementary germs at the point (`IsSer`, `exists_ser`). If `F` has an elementary integral over any
    extension of `E((X))`, its constant coefficient has a Liouville form over `E` (`Ser.liouvilleForm_coeff`): the constants of the integral become series in
    `X^(1/N)` (Puiseux, from RTB), and each `c u′/u` has the coefficient `c₀ u₀′/u₀ + w′`. The verdict for the numbers excludes that. So the towers and
    their constants need no parameters in their proofs. `NotElemAt` says a little more for this: also no antiderivative with a log that is singular at the point.
  - Constants in an answer are written in lowest terms as sums of products of roots (`Back.Rads`), and logarithms of constants are left out.
  - `facRatZ` (certified modular factors) replaces Kronecker's search in the constants too: `1/√(2 − x²)` ran out of memory before.
  - A radicand may also be a sum of constants with one root of its own, like `√(b² − 4ac)` or `√(1 + √2)` (`TowerRootSupply`, `supplyR`).
  - The logarithms of a term are collected by their coefficients if the roots of the residue polynomial have no short formula: `Σ c log N(c)` over the roots of
    the minimal polynomial of the coefficient, `N(c)` by a resultant (`Back.collect`). The derivative of the printed answer is checked as before.
  - Special functions are not part of the program: a formula with an unknown function is refused.
- **Speed** (2026-12-31, compiled):
  - Factoring over `ℚ` (`FactorScale`, `FactorZLift`): the variable is scaled to small coefficients, the factors modulo a small prime are lifted to a power
    of it that is above twice Mignotte's bound (`liftAll`), and products of them are tried (`findDiv`). The lifting is a search. The result is checked: the factors multiply to the
    polynomial, and `irrL_sound` proves each of them irreducible from its factors modulo the power and the bound. The former search stays as a fallback.
  - Kernels modulo a polynomial are worked out with every entry reduced (`KtEchMod`, `echMod`), determinants over `K[t]` by fraction-free elimination
    (`detB`, `R2Det`), and the adjugate of a lattice once per lattice.
  - The integral basis is computed for `θ / h`, where `h` collects the high powers in the coefficients of the curve (`rootContent`, `widen`,
    `intBasisT_spec`); the curve at infinity is taken at its smallest size (`mC`).
- **Speed** (2026-12-29, interpreted): the solver over constants had one unknown too many, so its lists filled with zero solutions (the equation at
  infinity for `∫ √2 x √(x + √2)`: 50 s, now 8 s); the logarithmic derivative test cleared exponents with the product of their denominators instead of
  the least common multiple (powers of 1944 instead of 3 on `y² = x³ + 1`: over 10 minutes, now 0.1 s); factoring over `K(t)` tried all combinations of
  divisors at many points (`y² = 1/x` over `ℚ(x, √x)`: not done after 200 s, now a few seconds).
- **Examples** (`Examples/RootTower`), with every hypothesis proved: `ℚ(x, √(x + 1))`, where `1/((x² − 2)√(x + 1))` has irrational poles, and
  `ℚ(x, √x, exp x, √(exp x + 1))`. With the logarithms `log(√(x + 1) − γ)`, `γ⁴ − 2γ² − 1 = 0`, given by hand, the program integrates
  `1/((x² − 2)√(x + 1))`.
- Left: computing the lists, from the integer relations between the points over a denominator and infinity.

## A zero test for constants built with exp and log (2026-12-28)
- `CExpr.isZero_iff` (`ConstExpr`): for an expression in Gaussian rationals, field operations, `exp` and the principal `log`, the
  program `CExpr.isZero` returns `true` exactly when the value is `0`. It takes a proof of Schanuel's conjecture (`RTB.Schanuel.Statement`) as an
  argument, because a Lean function has to be total; the conjecture is used only to show that the search stops.
- Method. The field of constants grows by one number `x` at a time (`CLevel`, `Rel.level`); whether `x` is transcendental is not asked.
  For `c(x) = 0` the precision goes up until `c(x)` is visibly nonzero or an integer relation between the exponents gives a
  squarefree `P` with root `x`. Then exactly one of `c(x)` and `(P / gcd(P, c))(x)` is `0` (`IsRel.cofactor_iff`), and the numerics shows which.
- `exists_relation` (`ExpRelation`): under Schanuel, if `z` and `exp z` are both algebraic over the tower, then `n z = Σ mⱼ zⱼ` over
  the earlier exponents. This is why no factoring, no triangular sets and no degree bounds are needed.
- `RelationGuess`: suggestions by LLL. Nothing is proved about them; every suggestion is tested exactly.
- Roots without a search: `exp (log a · q)` with rational `q` is adjoined as a root of `Xⁿ = aᵖ` (`adjoinRoot`, `Rel.adjoinAlg`, `Out.rpow`),
  with no new generator and no search; a positive real root is its own conjugate, and a root that occurs twice is adjoined once
  (`RootEntry`). For expressions of roots alone (`RootsOnly`, decidable), `isZeroRoots` needs no conjecture (`isZeroRoots_iff`).
  With the conjecture available, only a first square root goes this way (and is used again when it recurs). The others still go through their logarithm, since the search
  then finds relations between roots such as `∛20 = ∛4 · ∛5`, which root levels don't, and that was faster on the test cases.
- The first 24 steps of each search are kept once computed (`Rel.tab`, `memoTab`), the suggestions are tried before the window of
  candidates, and the step limit of LLL grows with the precision.
- `ConstFunctions`: `π`, powers, roots, the trigonometric and hyperbolic functions and `arctan`, `arsinh`, `arcsin` at constants, with their values
  (`val_pi`, `val_nthRoot`, `val_arcsin`, …). `arsinh` and `arcsin` are for real arguments, `arcsin` for `|r| < 1`.
- `ConstOfExpr`: `CExpr.ofExpr` translates every expression of `AntiderivCheck` without the variable, and `isZero_ofExpr` decides whether its value
  is `0` wherever the rules of the checker apply (`Good`). The checker does not call it yet.
- `scripts/ConstZeroTests.lean` runs 27 identities and near misses. It passes RTB's axiom as the argument; the library never does.
- Two things that made it a hundred times faster: balls at the usual precisions are kept in a field of `CNum` (a table bound by `let` in
  front of a function is computed again at each call), and elements without a denominator skip the reduction of fractions.
- Rounding: each step of the series for `exp` and `log` is rounded to a little more than the precision asked for (`expT_round`, `logH_round`), so
  a value at precision `k` has about `k` bits instead of `k²`. `log(2^1000 · 3^700 · 5^300) = 1000 log 2 + 700 log 3 + 300 log 5` takes about 20 s;
  before it did not finish.
- Fallback: step `i` of the search tries every relation with number below `4^i` (`window`, `exists_window`), not only the `i`-th one. With almost all
  suggestions switched off, `log 4 = 2 log 2`, `log 8 = 3 log 2` and `log 6 = log 2 + log 3` are found in at most a second, but `√2 · √3 = √6` is
  not found in 40 s. So for relations between several numbers, or with large coefficients, a zero is still reached in practice only through a suggestion.
- Left: a version with a step limit that needs no conjecture; algebraic numbers given by a polynomial and an approximate value; the
  operations that `constRischFieldOf` asks for (rational null spaces, roots), so that such constants can be used in integrands.

## A tower of constants with independent generators (2026-12-29, local branch `const-tower`)
- `ConstTower`: constants made of rationals, field operations, roots `exp (log a · q)`, logarithms of positive rationals and
  exponentials of elements of the base are written in `C(a₁, …, a_r)`, VR's parameter field, with `C = ℚ` or `ℚ(θ)`, `θ = exp (log a / n)`.
  The parameters are `log bⱼ` over a coprime base found by gcds (no factoring) and `exp βₖ` over a lattice basis of the exponents.
  `log 2 + log 3 − log 6` becomes `0`, and `e^(1/2)` after `e` makes `e^(1/2)` the parameter. The integrator runs over this field as over any
  field of parameters: `∫ log(6) x`, `∫ e^(log(6) x)`, `∫ x^√2`, `∫ (log 2 + log 3 − log 6)/log x` (elementary, constant `0`), `∫ 1/(x² − log 6)`
  (`Examples/ConstTowerEx`).
- `ConstTowerSem`, assuming Schanuel's conjecture as a hypothesis: the parameters are algebraically independent over the algebraic
  numbers (`algebraicIndependent_of_logs`), so the field embeds into `ℂ` with each parameter sent to its value (`towerModel`), and the
  code of an expression is sent to its value (`Tower.code_val`). The hypotheses hold over `ℚ` and `ℚ(θ)` once the computed checks pass
  (`soundQ`, `soundNf`). Unproved code (factor refinement, elimination, lattice basis) is checked where it is used.
- `πi` is a parameter when a negative rational has a logarithm, `log(−q) = log q + πi`; with `C = ℚ(i)`, `π = −i · πi` (`∫ π x`,
  `∫ 1/(x² + π)`). Its independence from the other parameters is in `algebraicIndependent_of_logs` (`logsPi_hA`, `logsPi_hB`).
- Exponentials of elements of the field of the other parameters, such as `e^π` or `e^(log 2 · log 3)`, are parameters `exp uᵢ` above
  them (`upB`), on a lattice basis of the exponents modulo the others; an exponential whose exponent is an integer combination of all the
  exponents is a product of powers (`codeUp`, `relZ` with the rational null space). Independence of all the parameters given Schanuel:
  `algebraicIndependent_of_logs` with the upper block, the check `upOk`, and `Tower.Sound.trans`. `e^π − (e^(π/2))²` and `e^(πi) + 1` are `0`.
- Logarithms of elements of the field of the other parameters, such as `log(e² − 1)`, are parameters `log wₖ` above them (`logW`), kept
  when no product of integer powers of the `wₖ` is a monomial in the exponential parameters over `C`. The check `logsOk` computes, for
  each Euler derivation `D = aᵢ ∂/∂aᵢ` (`dW`), `D(Dwₖ/wₖ)`, or `Dwₖ/wₖ` itself when `aᵢ` is a logarithm (`logRow`), and asks the rational
  null space for a relation. So `log(log 2)` and `log π` are new. Given Schanuel, a
  rational relation of the `log wₖ` with the other exponents gives, after `exp`, such a monomial in the field (the embedding is injective),
  whose logarithmic derivatives give a rational relation among the `logRow`s (`EulerData.rel`, over the derivations of the tower built
  with RTB's `CField.monomial`, `eulerTower`), so the check rules it out (`Sound.hrelL`); `algebraicIndependent_append` then gives the
  independence of all the parameters (`Tower.Sound.trans`). `∫ log(e² − 1) x` is elementary; `log(e² − 1)` and `log(e² + 1)` are two
  parameters; next to them `log((e² − 1)²)` is not new: it is `2 log(e² − 1)` (below).
- Logarithms of monomials `c = q θᵏ ∏ (exp βⱼ)^nⱼ` over `C` (`logMono`): `log c = log|q| + (k/n) log|a| + Σ nⱼ βⱼ + σ πi`, the
  exponents `nⱼ` read off the code (`monoExps`) and checked (`c ∏ (exp βⱼ)^(−nⱼ)` lies in `C` and is `q θᵏ` there), the imaginary parts
  of the `βⱼ` read in `C` (`imPart`), and the branch `σ` fixed by `3.141592 < π < 3.141593` (`branchM`); the base and `πi` grow to hold
  `|q|`, `|a|` and `σ πi` (`mkExtra`). Proved, given Schanuel as for the rest: the code has the logarithm's value, its branch included
  (`logMono_val`). `log(e²) = 2`, `log(−e) = 1 + πi`, over `ℚ(i)` `log i = πi/2` and `log(e^(4i)) = 4i − 2πi`.
- Logarithms that depend on the upper ones (`logDep`): for `b` with a rational relation `row(b) = Σ Gₖ row(wₖ)` among the `logRow`s
  (`depRel`, found by the rational null space and not proved), `d` the common denominator of the `Gₖ` and `nₖ = d Gₖ`, the code
  `q = b^d ∏ wₖ^(−nₖ)` must be a monomial (`logMonoData`, checked as for `logMono`), and then `d log b = Σ nₖ log wₖ + log q + 2πi j`.
  The integer `j` is the one with `2πj` in the interval from balls for `Im log b` and the `Im log wₖ` (`logImCode`, exact for real codes;
  `partsIm`; `intIn`). Proved, given Schanuel: `logDep_val`, from `exp(d log b) = b^d = q ∏ wₖ^(nₖ)` and the bounds. `log(e + 1)` next to
  `log(e² − 1)` and `log(e − 1)`, `log(1 − e)`, `log((e − 1)²)/2` and, over `ℚ(i)`, `log(i(e + 1))` (`Examples/ConstTowerEx`, `z5` to `z9`).
- `ConstTowerZero`: the zero test on the tower (`zeroQ`, `zeroI`, `zeroNf`): the code of the constant tested for `0` in the field,
  `none` where there is no code. Given Schanuel, an explicit hypothesis of every verdict theorem, the verdict is right both ways
  (`zeroQ_spec`, `zeroI_spec`, `zeroNf_spec`): the embedding is injective, so `≠ 0` needs no digits. `log 2 · log 3 ≠ 1` and
  `π ≠ 355/113` (`Examples/ConstTowerEx`). `scripts/ConstZeroTests.lean` shows its verdict next to `CExpr.isZero`'s; on the 29 tests it
  answers 14, all right, and has no code for the rest (`arctan`, `cos`, nested roots, `√2` over `ℚ`).
- `zeroAuto`: the zero test with `C = ℚ(a^(1/n))` read off the expression (`rootFor`: one integral `a`, `n` the least common
  denominator of its exponents), after Kronecker's test that `Xⁿ − a` is irreducible (`Kron.irredQ`, RTB), and over `ℚ`, or else
  `ℚ(i)`, when there is no root. Right both ways given Schanuel (`zeroAuto_spec`, from `zeroNf_spec` with `θ = exp(log a / n)`).
  `√2 · √2 = 2`, `√2 ≠ 1.414`, `log √2 = log 2 / 2`, `e^√2 · e^√2 = e^(2√2)`, `√−3 · √−3 = −3`, `(2^(1/3))³ = 2`
  (`Examples/ConstTowerEx`, `z10` to `z15`); on the script it adds `√2 + 10⁻⁴⁰ ≠ √2`, so 15 of 29.
- Several roots (`ConstRootChain`, on top of the merged `above-roots` branch): `C = ℚ(θ₁, …, θ_k)` built one root at a time as
  `K[y]/(yⁿ − b)` over the field before it, with the operations and field of `ConstLevel.root` (now `rootOps`, `rootField`, shared), each
  `yⁿ − b` checked to be one of that field's irreducible factors (`rcOk`; the factors are proved complete, `FacCl`), each `θⱼ` sent to
  `exp(log bⱼ / nⱼ)` (`rcModel`). Proved: the values are algebraic, real when every `bⱼ > 0`, and the basis `∏ θⱼ^iⱼ` is linearly
  independent over `ℚ` (`rcω_indep`), so the tower over it is sound (`soundR`). The tower now takes a list of roots (monomials
  `q ∏ θⱼ^kⱼ`, their logarithms and branch); for `a > 0`, `exp(q log a)` is a product of powers of the roots of a coprime base of the
  positive radicands (`rootProd`, `rootsFor`), perfect powers reduced first (`primRoot`). `zeroRoots` (`zeroAuto` when its check
  fails), right both ways given Schanuel (`zeroRoots_spec`): `√2 · √3 = √6`, `(√2 + √3)² = 5 + 2√6`, `√2 + √3 ≠ 3.146`, `(12^(1/4))⁴ = 12`,
  `√2 · 2^(1/3) = 32^(1/6)`, `√4 = 2`, `√8 = 2√2` (`z16` to `z22`).
- Nested roots (`nestedRoot`): `exp(q log b)` for an element `b ≠ 0` of `C` is looked for in `C`, as `uᵖ` for a root `u` of `yⁿ − b` there
  (`cRoots`, unproved; `uⁿ = b` checked) with `n log u = log b`, shown by balls for the imaginary parts (`intIn` finds `0`); only while
  `n` times the degree of `C` is at most 16, since the factoring costs much beyond. Proved: `nestedRoot_val`. `√(5 + 2√6) = √2 + √3`,
  `√(3 + 2√2) = 1 + √2`, `√(3 + 2√2) ≠ 1 + √3` (`z26` to `z28`); on the script `zeroRoots` answers 19 of 29, all right. Not yet: a nested
  root outside `C` (it would be one more root of the chain), Ramanujan's `(2^(1/3) − 1)^(1/3)` (degree 27).
- Codes of a parity (`parCode`): real or purely imaginary, given the parities of the parameters (`πi` imaginary), by Horner: so
  `π − 1` is seen to be real and `log(1 − π) = log(π − 1) + πi`, `log(−π) = log π + πi` get their branch (`z23` to `z25`).
- Roots of `−1` and other negative rationals, cos, sin and tan of rational multiples of `π`: `exp (c log (−1))` with `c` rational is
  written as the root `exp (log (−1) · c)` (`piNorm`, proved to keep the value), `i` is a power of a root of `−1` (`rcImag`), and each
  root `exp (log a / n)` of `C` is adjoined by the factor of `yⁿ − a` over the field before that its principal value is a root of: the
  one factor at which balls show all the others not `0` (`rcPick`; proved with the minimal polynomial and the completeness of the
  factors, `eval₂_rcF`). So `C` has degree the product of the factors' degrees. Examples: `cos(π/5) = (1 + √5)/4`, `cos(π/4) = √2/2`
  (`√2` has degree 1 over `ℚ(exp(πi/4))`), `sin(π/6) = 1/2`, `(−4)^(1/4) = 1 + i`, `cos(π/5) ≠ (√5 − 1)/4` (`z29` to `z33`), and the
  17-gon sum `Σ cos(2kπ/17) = −1/2` on the script. Over `ℚ` the roots' factors come from `facRatZ` (`FactorRatFast`, certified
  modular factors), which factors `y²² + 1` to `y³⁰ + 1` at once (`facRat` ran out of memory at `y²² + 1`), and `facAlg` makes the
  squarefree part monic before the norm. Kept to `n ≤ 30` over `ℚ` and to `n` times the degree of the field before at most 12 over a
  larger field, where factoring the norm is the cost (degree 16 takes minutes); so `tan(3π/11) + 4 sin(2π/11) = √11` (degree 40)
  gets no answer, nor `sin(π/12) = (√6 − √2)/4` (`√6` is a product of roots, and `rootProd` needs every root positive). On the
  script `zeroRoots` answers 22 of 29, all right.
- Roots of elements of `C` as levels (`RStep`): each root `exp (log b / n)` of the chain has its radicand written in the roots
  before it (`rad`, `Σ q ∏ θⱼ^kⱼ`; code `radC`, value `radV`, balls `radB`), its principal value from a certified logarithm of the
  radicand's balls (`logQ`, `rootB`; a radicand that is not rational needs a positive real part, shown by balls), and the
  roots' codes are proved to have the roots' values (`RCModel.GensOk`). `rootsFor` adds a level for each `exp (q log w)` with
  `w` written in the rational roots (`radOf`). The tower takes such roots as extra generators for coordinates (`Tower.xg`, with
  balls; `Sound.xg`). Examples: `√(1 + √2)² = 1 + √2`, `√(2 + √2) √(2 − √2) = √2`, `√(1 + √2) ≠ 14/9` (`z34` to `z36`).
  Not yet: a radicand written in roots that are not rational (one level of nesting), a radicand with a product of roots of
  different rationals (`√6` beside `√2`, `√3`, as for `rootProd`).
- Robustness of the constants with roots (`ConstRootChain`, `ConstTower`): exponentials of `r + Σ c log a` (Gaussian
  rationals `r`, `c`, rationals `a`; so `c πi` too) are written as `e^r ∏ a^c`, roots of rationals (`logLin`, `rootProd`,
  in `piNorm`; `e^(x + ½ log 2) = √2 eˣ` in the builder). The logarithm search of a radicand that is not rational runs
  only on numbers that balls show to have a real part in `(2⁻²⁰, 2²⁰)` (`logSafe`): negative and tiny radicands are
  refused at once. Speed: the tower's coordinates read the roots' factors from a table made once (`rcDs`, proved equal),
  a root of a rational is coded without looking for the logarithm of its exponent, and `nestedRoot` tries the field's
  own generators first. On a list of 99 constants (roots of negative rationals, trigonometric values, nested roots,
  mixed with e and π, each also shifted by 10⁻⁶): 61 decided, all right, 39 no answer, none past 150 s or 6 GB.
- Symbolic parameters (`ConstParams`): constants with named parameters `aᵢ` that enter by field operations (`PExpr`), the field
  `C(a₀, …, a_{m−1})` as `m` more parameter levels above the tower of the constants (`pfOps`, `pfCode`), and its embedding
  `aᵢ ↦ νᵢ` (`pfModel`) under Schanuel's conjecture and `ParamsFree`: each `νᵢ` transcendental over the field of the constants and
  all the other parameters, so the order does not matter; the model needs only the sequential form (`ParamsFree.seq`). Proved:
  `pfCode_val`, `pfIsZero_iff`, `PRat.integrate_spec`. Examples: `∫ a x² dx = a x³/3`, `∫ dx/(x² + a)`, `∫ dx/(x − a)`,
  `∫ (a + b x) dx = a x + b x²/2`, `∫ √2 a x dx`. Free values exist (`ParamsFree.exists`). Not yet: the converse (the sequential form implies
  `ParamsFree`; both are algebraic independence), and `e^a`, `log a`, `√a` with `a` symbolic (levels above a second variable).
- The field of constants for the integrator (`ConstTowerField`): `cfOps es` built from the constants themselves, `cfCode es e`
  (`none` when `e` can't be placed), `cfModel hS h` with `cfCode_val`, `cfIsZero_iff` under Schanuel as a hypothesis, and
  `XRat.integrate` with `XRat.integrate_spec` for rational functions of `x` whose constants are expressions. Examples:
  `∫ log(6) x dx = log(6) x²/2` and `∫ √2 x dx = √2 x²/2` with the fields `ℚ(log 6)` and `ℚ(√2)` read off the integrand.
- Not yet: logarithms of Gaussian rationals that are not monomials (`log(−1 − i)`), exponentials of exponentials and of upper
  logarithms (one upper level each); exponents that are combinations of the others with fractions, such as `e^(π + 1/2)` next to
  `e` and `e^π`, and `e^(πi/3)`.
- Speed: `normFrac` (lowest terms, used by every parameter field) skips the gcd when the denominator is a constant, and only scales.
  Before, each addition ran a gcd at every level, so one addition of two parameters took 2 ms with 2 parameters and 6.5 s with 5
  (interpreted); now 9 ms with 5. It also skips the gcd when the numerator is constant in the top parameter (it only makes the
  denominator monic) and when the denominator is a monomial `c xᵏ` (it takes out the common power of `x`), and otherwise runs Euclid
  without the cofactors, checked to divide both (`gcdAux`, `byGcd`; `normFrac_spec` unchanged). Monomials have their exponents read off
  the code (`monoExps`, checked by `monoData` as before), monomial log arguments are not tested as new logarithms, and powers of a
  parameter are written as monomials (`genPow`). The review's pair `log((5/6) e^(5/2 − 7i/2))`, `log(2 e^(−2 + 2i))` over `ℚ(i)`, six
  parameters, went from more than 55 s to about 16 s interpreted. A denominator that is not a monomial, such as `e − 1`, still costs a
  gcd at each level: about 4 to 5 times more per parameter.
