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

## Search for earlier reports (14 Dec 2026)
- fricas-devel (Google Groups), searched by web search: no report of these integrands or of this pattern was found.
  - Nearby threads: "integrate(acos(x^2), x) returns incorrect antiderivative (1.3.12)", "transcendental integration regression", and "another paper mentions FriCAS: Exhaustive Symbolic Integration" (which discusses the paper, not these integrals).
- FriCAS wiki "RischImplementationStatus": it lists gaps in the mixed case, which are reported by errors, and does not mention wrong unevaluated results.
- FriCAS GitHub issues could not be searched from here; the GitHub issue search page refused automated access. This is worth checking by hand.
- 12000.org independent CAS integration tests: these use Rubi's test suites. Rubi's suites have no integrand with exp(√x) and a nested square root (checked locally in MathematicaSyntaxTestSuite), so these cases are probably not in those reports.
- Desmond, "Exhaustive Symbolic Integration" (arXiv 2605.04978): no mention of these integrands.
  - Its Table 3 has a related family that resists all six engines, e.g. (2x + 1)·eˣ/(2√(x + e⁻ˣ)).
  - FriCAS 1.4.0 gives "implementation incomplete" on that one, not an unevaluated integral, so it is a different, honest failure.
- Where the two integrals came from: RischTragerBronstein's `tests/integrals.txt`, in a section built by differentiating supplied antiderivatives. That file does not say FriCAS fails them.

## Still to do before sending
- Search FriCAS's GitHub issues by hand.
- Optionally, trace which internal routine returns the unevaluated result (e.g. `)set mess bot on` or tracing `INTPAF`/`INTEF`).
