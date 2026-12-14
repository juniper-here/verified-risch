# Draft notes: FriCAS returns elementary integrals unevaluated

Basic notes for a possible report, for the user to write up. **Nothing has been posted or sent anywhere.**

## Summary
- FriCAS returns an unevaluated `integral(...)` for some elementary integrals, the derivatives of exp(√x)/√(√x + c) and of exp(√x)/√(x + √x).
- The FriCAS wiki page "RischImplementationStatus" says an unevaluated integral means FriCAS claims the integral is nonelementary, and that an unimplemented path signals an error instead.
- So these look like wrong "nonelementary" answers, not the known "implementation incomplete" gaps.

## Versions
- FriCAS 1.4.0: the official amd64 binary from SourceForge, built with SBCL 1.4.16, banner timestamp 15 Oct 2026. This is the latest release.
- FriCAS 1.3.10: the Ubuntu package, on GCL 2.6.14.
- FriCAS master at b39cb7f (8 Dec 2026, "Better simplify roots"), built from source with SBCL 2.2.9. Its banner reads "FriCAS 2025.12.23git". Master gives the same unevaluated results as 1.4.0 for integrals 1 and 2, for the derivative test and for the smallest case.
- Each input was run in a fresh `fricas -nosman` session as `unparse(integrate(..., x)::InputForm)`.

## Inputs and outputs (identical in 1.3.10, 1.4.0 and master)
- **Integral 1:** `integrate((2*x-1)*exp(sqrt(x))/(4*sqrt(x)*sqrt(x+sqrt(x))^3), x)`
  - returns `integral(((2*x+(-1))*exp(x^(1/2)))/((4*x*x^(1/2)+4*x)*(x^(1/2)+x)^(1/2)),x::Symbol)`
  - The same happens with `(x+sqrt(x))^(3/2)` or `x^(1/2)` in place of `sqrt`.
- **Integral 2:** `integrate((x-sqrt(x)-1)*exp(sqrt(x)/2)/(4*sqrt(x)*sqrt(x+sqrt(x))^3), x)`
  - returns `integral((((-1)*x^(1/2)+(x+(-1)))*exp((x^(1/2))/2))/((4*x*x^(1/2)+4*x)*(x^(1/2)+x)^(1/2)),x::Symbol)`
- **Integrating FriCAS's own derivative:** `integrate(D(exp(sqrt(x))/sqrt(x+sqrt(x)), x), x)` returns the same unevaluated integral as integral 1. FriCAS fails to integrate a derivative it computed itself.

## Antiderivatives and how they were checked
- **Integral 1:** exp(√x)/√(x + √x).
- **Integral 2:** exp(√x/2)/√(x + √x).
- **Checks:**
  - SymPy 1.14 with x positive: `simplify(diff(F, x) - f)` gives 0 for both.
  - mpmath at 50 digits: |F′ − f| < 2·10⁻⁴⁹ at x = 0.01, 0.5, 2, 7 and 31.
  - mpmath at 50 digits: the numerical integral from 0.5 to 10 equals F(10) − F(0.5) to 30 digits (4.6657483230745617880506947986 and 0.0435166864458036200228909953829).
- The identity F′ = f holds for any consistent choice of the square roots, so this is not a branch issue.
- RischTragerBronstein's `rtb` tool also returns these antiderivatives, labelled as certified by its Lean theorem `Lev.spec`.

## Smallest failing case found
- `integrate(D(exp(sqrt(x))/sqrt(sqrt(x)+1), x), x)` returns unevaluated: `integral(((2*x^(1/2)+1)*exp(x^(1/2)))/((4*x^(1/2)+4*x)*(x^(1/2)+1)^(1/2)),x::Symbol)`.
  - The integrand is (2√x + 1)·exp(√x)/(4√x·(√x + 1)^{3/2}), and the antiderivative is exp(√x)/√(√x + 1). It is checked the same way as above.
- Also unevaluated (wrongly):
  - the derivatives of exp(√x)/√(√x + 2)
  - exp(2√x)/√(√x + 1)
  - √x·exp(√x)/√(√x + 1)
  - exp(x^{1/4})/√(x^{1/4} + 1)
  - exp(√x)/√(x + 2√x)
- Correctly integrated (answer returned), for the derivatives of:
  - exp(√x)·√(√x + 1)
  - exp(√x)·√(x + √x)
  - exp(√x)/(√x + 1)
  - exp(√x)/√(x + 1)
  - exp(√x)/x^{1/4}
  - 1/√(x + √x)
  - exp(x)/√(x + 1)
  - exp(x)/√(x² + x)
- Error "implementation incomplete (has polynomial part)", which is the documented, honest behaviour, for the derivatives of:
  - exp(x)/√(x + √x)
  - log(x)/√(x + √x)
- **Pattern:** the wrong answer needs all three of an exponential of a radical (exp(√x)), a second square root over that radical (√(√x + c)), and that square root in the denominator. With x = u² the same shape in u, exp(u)/√(u + 1), is integrated correctly.

## Failure point (FriCAS master b39cb7f)
- **Where it goes wrong:** `hdenom` in `src/algebra/oderf.spad`, lines 211–213 (package `PrimitiveRatDE`). It bounds the denominator of a rational solution of a linear ODE L(y) = g.
  - It factors the leading coefficient d with `balancedFactorisation(d, coefficients l)`, which looks at the operator's coefficients only and ignores the denominator e of the right-hand side g.
  - When g has a pole at one root of a balanced factor of d (here at x = 1, a root of x² − 1), `NPbound` computes `order(e, x² − 1) = 0`, and the pole is lost. `denomLODE` returns 1 where it should return x − 1, so the candidate solution space is too small and `ratDsolve` answers "failed".
  - This code is unchanged since the 2007 import from Axiom (Bronstein's code).
- **How the integral reaches it:**
  - `integrate` → `expint` (`intef.spad:263`), with exp(√x) as the top kernel → `risch_de_ext` (`rdeefx.spad:427`) → the parametric Risch DE in `intpar.spad`.
  - `do_alg_rde0` (`intpar.spad:1323`) splits along √(√x + 1); `param_rde2` (`intpar.spad:1215`) → `do_alg_rde` for √x → `param_RDE` of `PureAlgebraicIntegration` (`intaf.spad:638`).
  - Then `algDsolve` (`odeef.spad`) reduces the equation over Q(x)[√x] to a 2×2 system, triangulates it into one second-order ODE over Q(x), and calls `ratDsolve` (`oderf.spad`), which fails as above.
  - The Risch DE that fails has the solution z = 1/(√x + 1), checked directly. FriCAS takes "no solution" as proof that the integral is not elementary, so it returns `integral(...)` instead of an error.
- **Smallest case, no integration involved:** with op = D + 1/(x² − 1), `ratDsolve(op, op(1/(x − 1)))` returns "failed" in 1.3.10, 1.4.0 and master. 1/(x − 1) is a solution. `op(1/(x² − 1))` works, and so does D + 1/(x(x − 1)) with 1/(x − 1), where each pole is its own factor.

## Proposed fix
- Pass e to the balanced factorisation as well (`compare/fricas/hdenom.patch`, three lines):
  `lc := (zero? e => coefficients l; cons(e, coefficients l))`, then `balancedFactorisation(d, lc)`.
- With it, the integral returns ((√x − 1)·e^√x·√(√x + 1))/(x − 1), which equals exp(√x)/√(√x + 1); `D(G) − D(F)` normalizes to 0. Integral 1 above is fixed too.
- **Regression check (master, base vs patched):** `integ.input` 0 of 1300 failed in both; `lode.input` 0 of 13 failed in both; `lodesys.input` and `ode.input` outputs identical after removing timings.
- **Separate, not fixed by the patch:** `ratDsolve0` (`oderf.spad:394–400`). When the operator has no y term, it integrates only the particular solution of the reduced equation and does not try particular + Σcᵢ·basis. Example: `ratDsolve(D² + 1/(x − 1)·D, 1/(x − 1)³)` fails, though 1/(x − 1) solves it. I have not seen this one break an integral; mention it as a side note at most.

## Files for checking by hand (`compare/fricas/`)
- `mwe.input`: the integral, four near cases that work, the `ratDsolve` case and two `ratDsolve` near cases, each with its expected output in a comment. Run `fricas -nosman < mwe.input`. Checked on 1.3.10, 1.4.0 and master: same failures, near cases pass.
- `patched.input` with `odeprim-patched.spad`: loads the patched package with `)compile` (no rebuild needed) and reruns the failing cases. Checked on master.
- `hdenom.patch`: the change as a diff against master; `git apply --check` passes.

## Search for earlier reports (14 Dec 2026)
- **FriCAS GitHub issues**, through GitHub's search API (titles and bodies): nothing for ratDsolve, denomLODE, the Risch DE, or exp with nested square roots. Nearest: #249 (exponentials differing by a constant over Q(i)); its example already works on master, so it is a different problem. Also #19, #128, #133, #210, all about other gaps.
- **FriCAS git history:** `oderf.spad` has had only cleanups since 2007; no commit touches this logic.
- fricas-devel (Google Groups), searched by web search: no report of these integrands or of this pattern was found.
  - Nearby threads: "integrate(acos(x^2), x) returns incorrect antiderivative (1.3.12)", "transcendental integration regression", and "another paper mentions FriCAS: Exhaustive Symbolic Integration" (which discusses the paper, not these integrals).
- FriCAS wiki "RischImplementationStatus": it lists gaps in the mixed case, which are reported by errors, and does not mention wrong unevaluated results.
- 12000.org independent CAS integration tests: these use Rubi's test suites. Rubi's suites have no integrand with exp(√x) and a nested square root (checked locally in MathematicaSyntaxTestSuite), so these cases are probably not in those reports.
- Desmond, "Exhaustive Symbolic Integration" (arXiv 2605.04978): no mention of these integrands.
  - Its Table 3 has a related family that resists all six engines, e.g. (2x + 1)·eˣ/(2√(x + e⁻ˣ)).
  - FriCAS 1.4.0 gives "implementation incomplete" on that one, not an unevaluated integral, so it is a different, honest failure.
- Where the two integrals came from: RischTragerBronstein's `tests/integrals.txt`, in a section built by differentiating supplied antiderivatives. That file does not say FriCAS fails them.
- **sci.math.symbolic:** nearest thread is Blake/Hebisch 2022 on nested radicals in FriCAS output (a presentation issue, not this).
- **Blake, "Parallel Integration over Simple Radical Extensions in Mixed Towers"** (arXiv 2609.25616): tests FriCAS on Charlwood's integrals; no nested-radical-over-exp case and no failure of this kind.
- **Conclusion:** not reported as far as I can find. That is a search result, not proof.

## How to report (nothing has been posted)
Two places; either is fine, both is normal.
1. **GitHub issue at github.com/fricas/fricas/issues** (active; recent integration issues there are plain bug reports).
   - Title, e.g.: "integrate returns elementary integral unevaluated: ratDsolve denominator bound ignores RHS poles (hdenom)".
   - Body, in this order: versions (1.3.10, 1.4.0, master b39cb7f); the integral input and the unevaluated output; the expected antiderivative and that D of it gives the integrand back; the `ratDsolve` case from section 3 of `mwe.input`; the failure point (hdenom, `oderf.spad:211`, one paragraph); the patch as a diff; the regression results. Paste code in fenced blocks rather than attaching files.
   - Attach nothing else; leave out the coverage work and rtb unless asked.
2. **fricas-devel mailing list** (Google Group fricas-devel; posting needs a Google account that has joined, or email to fricas-devel@googlegroups.com after joining). Waldek Hebisch, the main maintainer, answers there; recent bug reports used subjects like "bug report: integrate(...) returns ... (FriCAS 1.3.12)".
   - Same content, shorter; patches are usually pasted inline as a diff. If you open the GitHub issue first, link it.
- Separate the second `ratDsolve0` issue into its own short note or leave it out; mixing them makes the first harder to accept.
- Before posting, check by hand: run `mwe.input` yourself, try a few integrals of your own of the same shape, and search the GitHub issues once more in the web interface.
