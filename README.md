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

## Milestone 2: what is left

Milestone 2 is an algebraic curve over an exp or log level
(plan: [docs/M2_PLAN.md](docs/M2_PLAN.md)). Four pieces remain. Two are being worked on,
one is planned next, and one is open for anyone to take.

- **In progress: the certificate builder (N5–N8).** Halting of the extension loop with the
  branch search limited to ramification indices dividing `lcm(1, …, n)` (N5), the bridge between
  RTB's principality test and the ideal code here (N6), the torsion order and its
  specification (N7), and an optional speed-up of the base search (N8). Done: N5 (the
  restricted search, the bound `nLcm pts ∣ lcm(1, …, n)` and the halting theorem
  `extLoopN_halts`), and N6 in both directions (an ideal generator makes RTB's `princTest` hold;
  conversely `princGen_of_divGE`: a witness of RTB's principality makes `princGen` find a
  generator, for an ideal given by its orders along every finite branch, with the divisor at
  infinity normalized by a polynomial `q` of degree `c`, see `PROGRESS.md`). N7's decision core
  is done (`torsOrd`, `torsOrd_spec_divGE`, given a multiplier for which RTB's two-prime dichotomy
  holds); computing that multiplier from the certificates and matching the divisors is left
  (N7b in `PROGRESS.md`). N8 is not built. Details: [docs/sonnet_round4_report.md](docs/sonnet_round4_report.md) and
  `PROGRESS.md` (round 5).
- **In progress: reducible inner curves (`hcurve`).** `xOracle_spec` assumes that `curvePrde`
  is complete on the residue algebra at infinity. That algebra is reduced but often a product of
  fields, while the completeness proofs assume a field. Being generalized on a separate branch,
  not on `main` yet.
- **Planned next, after `hcurve`: the semantics of the `s`-curve (`hSsem`).** `xOracle_spec`
  also assumes the semantics of the `s`-curve of a ramified `E` (`t = s^E`): its residue algebra
  with the derivation, and how the residue algebra of the `t`-curve sits inside it. That curve is
  often reducible, so this builds on the reduced-algebra work above: first a model of the
  `s`-curve as a reduced algebra (also the first step of Abhyankar's part B), then the proof of
  `hSsem`.
- **Open, and welcome to take: Abhyankar.** The one recorded open gap
  (`scripts/open_gaps.txt`): for a curve of degree `n ≥ 2`, some `t = s^E` with `E` dividing
  `lcm(1, …, n)` makes the residue algebra at infinity reduced, so the oracle at infinity finds
  its `E`. The case `n = 1` is now proved directly, and the field-only lemmas A0–A2 of part A
  (`lcmUpTo`, the rotation `rot`, the orbit lemma, `expandL`) are on `main`. Nobody here is
  working on the rest. If you take it, we will integrate it with the rest, build the bridge to RTB's definitions,
  and propose the result to RTB, adding curves over a transcendental level (exp or log) there.
  Exact Lean statement (`R2InfXSpec.AbhyankarProp`), proof route, sizes and draft statements:
  [docs/ABHYANKAR_PLAN.md](docs/ABHYANKAR_PLAN.md).

## License

Apache License 2.0, the same license as Mathlib (see `LICENSE`).
