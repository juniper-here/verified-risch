# verified-risch

Machine-checked symbolic integration in Lean 4 + Mathlib.

## What it is meant to prove

The goal of milestone 1: for every integrand in a tower of exponentials and logarithms over x,
or over an algebraic curve, with constants in ℚ or a number field, the integrator halts in finite
time and returns one of two things:

- an elementary antiderivative, proved correct, or
- a proof that the integrand has no elementary antiderivative.

It never gives up. Halting comes from Lean, which accepts a function only if it terminates (CI
rejects `partial` and `unsafe`, the only ways around that check). Never giving up is part of
what has to be proved.

What is proved so far, with constants in ℚ: for every tower of exponentials and logarithms over
ℚ(x) in which each new level adds no new constants, the integrator halts in finite time, never
gives up, and either returns an antiderivative or proves there is none
(`VerifiedRisch/Tower.lean`, `Level.decide_iff`). Whether a new exp or log is a genuine new level
is decided too (`newLevelOk_iff`, `Level.ext?`). Not done yet: rewriting an exp or log that is not
a new level (like log(2x) next to log x, or exp(log(x)/2) = √x), algebraic functions (roots),
number-field constants, and speed. Details: [PROGRESS.md](PROGRESS.md).

Coverage chart (the steps of the algorithm, what is proved here and in RTB, and how other tools
compare):
<https://juniper-here.github.io/verified-risch/>, rebuilt from `docs/coverage` on every push.

Status and plan: [PROGRESS.md](PROGRESS.md). Prior work and why the plan builds on
RischTragerBronstein: [docs/PRIOR_ART.md](docs/PRIOR_ART.md).
Scope (minimal core first, extensions later): [docs/SCOPE.md](docs/SCOPE.md).

- `./check.sh` builds the library, fails on `sorry`/`admit`, and prints the axioms of every
  theorem. It also lists every theorem or definition that still assumes an open gap (a
  hypothesis tagged `OpenGap`, still to be proved), and fails if a gap is not recorded in
  `scripts/open_gaps.txt`. It needs the Mathlib cache (`lake exe cache get`).
- `.github/workflows/audit-rtb.yml` rebuilds RischTragerBronstein at a pinned commit and audits
  its headline theorems (manual trigger).

## License

Apache License 2.0, the same license as Mathlib (see `LICENSE`).
