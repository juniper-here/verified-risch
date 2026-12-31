# rtb, FriCAS and SymPy on two test sets (14 December 2026)

Tools compared:

- **rtb:** RischTragerBronstein's command-line tool at abeb546.
- **FriCAS 1.3.10:** `integrate`.
- **SymPy 1.14:** `risch_integrate`.

Scripts are in `compare/`. Each integrand was given a 30 s limit (rtb applies its own 16 s limit inside that), and FriCAS and SymPy ran with a 2 GB memory cap.

How the answers were read:

- **E:** an antiderivative.
- **N:** a claim that none exists.
  - For rtb this is a certified proof.
  - For FriCAS it is an unevaluated `integral(...)`, or an answer in special functions.
  - For SymPy it is `NonElementaryIntegral`.
- **No decision:** an error, "not implemented", or rtb's "no answer".

## Test sets

1. **RTB's own `tests/integrals.txt`:** 3,432 integrands, labelled by RTB (1,438 elementary). These come from RTB's repository, which has no license yet, so the integrands and per-item results are not committed here.
2. **Rubi's "0 Independent test suites":** from RuleBasedIntegration/MathematicaSyntaxTestSuite at 32b79ce, MIT licensed (`compare/results/RUBI-TESTS-LICENSE`).
   - We kept the 1,719 of 1,872 problems built from exp, log, trig and powers only. Symbolic parameters were replaced by small primes.
   - Labels come from whether Rubi's optimal answer is elementary. That is not a proof: 18 "N" labels are elementary after the parameter substitution (see below).
   - Files: `compare/results/rubi-indep*`.

## Counts

RTB's tests (3,432):

| tool | E | N | no decision | timeout | input not read | agrees with label | disagrees |
|---|---|---|---|---|---|---|---|
| rtb | 1436 | 1985 | 3 | 8 | 0 | 3421 | 0 |
| FriCAS | 1185 | 1153 | 698 | 338 | 58 | 2317 | 21 |
| SymPy | 229 | 166 | 2979 | 1 | 57 | 381 | 14 |

Rubi independent suites (1,719):

| tool | E | N | no decision | timeout | input not read | agrees with label | disagrees |
|---|---|---|---|---|---|---|---|
| rtb | 1572 | 86 | 27 | 34 | 0 | 1640 | 18 |
| FriCAS | 1570 | 85 | 39 | 21 | 4 | 1637 | 18 |
| SymPy | 548 | 40 | 1127 | 4 | 0 | 573 | 15 |

The two test sets reward different things. RTB's set leans heavily on non-elementary integrands and on its own classes. Rubi's set is mostly textbook integrals that are elementary.

## Wrong answers found

Each entry below was checked: the antiderivative from another tool was differentiated back to the integrand (SymPy `simplify(diff(F) - f) == 0`), or rtb printed a certified antiderivative.

**rtb:** none. Every integrand where rtb gave a definite answer matches the label or another tool's verified answer. The 18 Rubi disagreements are label errors (next section).

**SymPy `risch_integrate` wrongly claims non-elementary, 12 integrands:**

| integrand | elementary antiderivative |
|---|---|
| exp(x + exp(x)) | exp(exp(x)) |
| exp(x)·exp(x + exp(x)) | (exp(x) − 1)·exp(exp(x)) |
| exp(x)·exp(x + exp(2x)) | exp(exp(2x))/2 |
| (x + 1)·exp(x·exp(x) + x) | exp(x·exp(x)) |
| exp(exp(1)·exp(x) + x) | exp(exp(1)·exp(x))/exp(1) |
| exp(1)·exp(exp(x) + x) | exp(1)·exp(exp(x)) |
| 3·exp(1/2)·exp(exp(1/2)·exp(x) + x) | 3·exp(exp(1/2)·exp(x)) |
| exp(−1/2)·exp(x)·exp(exp(−1)·exp(x)) | exp(1/2)·exp(exp(−1)·exp(x)) |
| exp(exp(x))·exp(x)·log(exp(exp(x)) + 1) | (exp(exp(x)) + 1)·log(exp(exp(x)) + 1) − exp(exp(x)) |
| (exp(x) − exp(−x))·log(exp(2x) + 1) | ((exp(2x) + 1)·log(exp(2x) + 1) − 2 exp(2x))/exp(x) |
| exp(x·log 4 − 2x·log 2)/x | log x (the integrand is 1/x: a missed zero test on constants) |
| 1/(exp(√3·x) + 1) | x − log(exp(√3·x) + 1)/√3 (SymPy marks the term ∫1 dx as non-elementary) |

Most share one pattern: an exponential whose argument contains another exponential, plus an extra x. SymPy appears to build a tower in which exp(x + exp(x)) is not rewritten as exp(x)·exp(exp(x)). That is the structure-theorem step (2a in the chart), but this is inferred from the outputs, not traced in the code.

**FriCAS wrongly returns an unevaluated integral, 2 integrands:**

| integrand | elementary antiderivative (rtb, certified by `Lev.spec`) |
|---|---|
| (2x − 1)·exp(√x)/(4√x·(x + √x)^{3/2}) | exp(√x)/√(x + √x) |
| (x − √x − 1)·exp(√x/2)/(4√x·(x + √x)^{3/2}) | exp(√x/2)/√(x + √x) |

Both are radicals over an exponential over a radical, the mixed case (A7 in the chart).

## Disagreements that are not errors

- **Branch of a square root (17 integrands, all from RTB's set):** for example √((x − 5)²(1 − x³)) ± (x − 5)√(1 − x³).
  - FriCAS rewrites the root as (x − 5)√(1 − x³). The "+" form then becomes 2(x − 5)√(1 − x³), which is not elementary, and the "−" form becomes 0.
  - rtb reads it as |x − 5|·√(1 − x³), the real principal value where the integrand is real (x < 1), which reverses the two answers.
  - Both readings are consistent; they integrate different functions.
- **Input FriCAS and SymPy could not read:** RTB's set includes informal lines such as `sin x cos x`, `e^x/x dx`, `1/log10(x)` and `√x e^x`. Our harness passed these to FriCAS and SymPy as written, so their "answers" on them do not count. There are 4 such conflicts.
- **Rubi labels (18):** Rubi's optimal answer is given for symbolic parameters and uses Hypergeometric2F1 or a version switch. With the parameters replaced by numbers the integrand is elementary, for example 1/(3x⁴ + 7), sin(x)², log(log x)²/x and (2^{3x} + 1)⁵. rtb and FriCAS both return antiderivatives.

## Where rtb gave no answer (Rubi set, 61)

- **34 hit the 16 s limit:** mostly cube and fourth roots of polynomials, and trig with radicals. FriCAS answered 19 of them.
- **27 got rtb's "no answer"**, with these reasons:
  - several different radicals
  - a radical inside exp or log
  - trig functions of non-linear arguments
  - inverse trig with a non-conic radical
  - "no answer at this bound"

These match the 'No decider' rows of RTB's README.

## Roots that depend on each other (29 December 2026)

√x and √(−x) are independent as symbols but not as functions: √(−x) is i√x for x > 0 and −i√x for x < 0. An integrator that writes one through the other drops a side.
`compare/branch_tests.tsv` has ten such integrands, each with one antiderivative that is right on every side of the branch points.

**Scoring** (`compare/run_branch_tests.py`): the answer F is read with principal roots and logs, and F′ = f is checked with 40 digits at three points of every side.
An answer with no condition attached claims every side. Results are in `compare/results/branch-tests.jsonl`.

| integrand | FriCAS 1.3.10 | SymPy 1.14 `integrate` | Maxima 5.46 |
|---|---|---|---|
| √x·√(−x) | x > 0 only | x > 0 only | right |
| (√(−x) − i√x)/x | x > 0 only | right | right |
| √(x²) | x > 0 only | right | right |
| √x·√(1/x) | x > 0 only | right | x > 0 only |
| √(2x) − √2·√x | right | right | right |
| √(−2x) − i√2·√x | x > 0 only | right | right |
| 1/(√x·√(−x)) | x > 0 only | x > 0 only | right |
| 1/(√x + √(−x)) | right | unevaluated | x > 0 only |
| √(x²−1) − √(x−1)·√(x+1) | timeout | right | unevaluated |
| 1/(√(−2−3x)·√(2+3x)) | x > −2/3 only | x > −2/3 only | x < −2/3 only |

"x > 0 only" means the answer is wrong for x < 0 and does not say so.

- **FriCAS** writes one root through the other where they are related, for example √x·√(−x) as x·√(−1). As algebraic functions that is right for some choice of the roots, but the answer does not say which.
- **SymPy**'s three failures are `Piecewise` answers with conditions on |x| only.
- **rtb** and Rubi were not run on this set. verified-risch has no step from a formula to a tower with roots yet, so it is not listed either.
