# Prior art (checked 2026-12-13)

Short survey done before writing any code, as the handoff asks. The one finding that matters
outweighs the rest: **a large Lean 4 / Mathlib formalization that already claims most of this
project's M1–M3 exists, and it was last updated three days ago.**

## 1. RischTragerBronstein (RTB): the main find

- **Where:** <https://github.com/murbard/RischTragerBronstein>, commit `abeb546` (2026-12-10).
  215 commits since the first one on 2026-11-20.
- **Size:** 2,408 Lean files, about 656,000 lines. Lean `v4.34.0`, Mathlib `v4.34.0`.
- **License:** none in the repository (no LICENSE file, nothing in README or lakefile). Without a
  license, copying its code into this Apache-2.0 repo is not permitted. Using it as an unmodified
  external dependency, and auditing it, does not copy it. A license was requested on 2026-12-13 in
  [issue #1](https://github.com/murbard/RischTragerBronstein/issues/1); no answer yet.
- **What it claims** (README status table, about 40 rows), with "no `sorry`, no extra axioms, no
  `native_decide`; kernel computations use `decide +kernel`":
  - `HasElementaryIntegral` defined faithfully to Bronstein Def. 5.1.1–5.1.3 (constants may grow,
    algebraic, log and exp adjunctions; `Elementary/Defs.lean`). I read it; it looks right.
  - Rational functions: computable `CPoly.integrateRational` with `integrateRational_correct` and
    `ratFunc_hasElementaryIntegral` (every rational function has an elementary integral). This is
    this project's M1.
  - Transcendental: one primitive, one exponential, hyperexponentials with arbitrary `η ∈ R(x)`,
    two-level towers of every kind, and **towers of any height** of logs, exps, and mixed
    log/exp with nested arguments (`nestX_decides`, with the parametric Risch DE). These are
    "iff" decision theorems, so negative answers (`∫ exp(x²)`, `∫ 1/log x`, `∫ xˣ`) are theorems.
    This covers this project's M2 and goes past it.
  - Algebraic: hyperelliptic `y² = q(x)` of any genus (torsion by reduction at two primes),
    superelliptic `yⁿ = p(x)`, and arbitrary curves `F(x,y) = 0` over ℚ (`decideTotal_decides`,
    noted as "a proof of decidability, not a practical search").
  - Mixed: exp/log towers of any height over an arbitrary curve (`elM_decides_any`), plus a
    front end from expression syntax (`front_decided`).
  - A CLI `rtb` (compiled Lean) and a test list of 3,786 integrals; their own survey of 1,446
    fresh integrands (`notes/survey120.md`) reports 0 wrong answers and lists what it cannot
    yet decide.
- **How to read these claims:** the project is three weeks old and very large, almost certainly
  machine-written. I have not built it yet. A source scan found no `sorry`, `axiom`, or
  `native_decide`, and the definitions I read are sensible. Until someone rebuilds it and
  audits the headline statements, treat it as **claimed, not verified**. Its compiled `rtb`
  answers also trust the Lean compiler, the same trust level as `native_decide`.

## 2. Other formal work

- **Mathlib** has Liouville's theorem (`Mathlib.FieldTheory.Differential.Liouville`, Rosenlicht
  form), `Differential`, `logDeriv`. No integration algorithms.
- **No other** formalization of Hermite reduction, Rothstein–Trager, or Risch turned up in Lean,
  Isabelle/AFP, Coq/Rocq, or HOL Light. The Lean Zulip thread on antiderivatives (2021–22) says
  nobody was working on it then.
- **CompPoly** (Verified-zkEVM, Lean v4.36.0): computable univariate/multivariate polynomials
  with a ring equivalence to Mathlib's `Polynomial`. No division, gcd, or derivative listed.
  RTB has its own `CPoly` with `toPoly`, so CompPoly is not needed.
- **icon2lean** (arXiv:2606.15520): Lean 4 port of 1986 Euclidean-domain algorithms; its
  computable gcd is not proved equal to Mathlib's. Not useful here.

## 3. Untrusted producers and benchmarks

- **FriCAS:** complete for purely transcendental integrands since 2014; gaps in algebraic/mixed
  cases. It prints answers, not certificates, so it fits only as a positive-answer producer
  (differentiate and check) or a cross-check.
- **SymPy:** `ratint` (Lazard–Rioboo–Trager) and `risch_integrate` (part of the exp/log case,
  no algebraic case). Easy to drive from Python.
- **alkahest-cas** (Rust crate): heuristic plus partial Risch with "sound NonElementary
  certificates" that are runtime checks, not proof objects.
- **Rubi test suite** (MIT, by Albert Rich): about 70,000 integrals with reference answers; the
  natural outside benchmark.
- **ScrapeVantageAI Reddit claims** (pasted by the user): Python, numeric judge, code not
  public. Not verifiable; useful only as an architecture reference.

## 4. What this changes in the plan

Rebuilding rational integration and the transcendental core from scratch would duplicate RTB,
which already claims all of M1 and M2 and much of what the handoff called out of reach. The
most progress per credit now comes from building on it:

1. **Verify RTB independently (new M1).** Rebuild it from source in CI, audit the axioms of its
   headline theorems, replay it through `leanchecker`, and review the headline statements for
   vacuity (hypotheses that can never hold, a spec that says less than it seems). A positive
   audit is itself a result: the first independently checked Risch–Trager formalization.
2. **Differential testing (new M2).** Run `rtb`, SymPy and FriCAS over the Rubi suite and RTB's
   own tests. Every disagreement is a bug in one of them, and RTB's theorems say which. This is
   the handoff's "untrusted producers" idea, with RTB as the trusted side.
3. **Extend RTB's coverage (M3).** Its survey lists what it cannot decide yet (radical-heavy
   integrands, some trig products, time-outs). This needs a license from RTB's author.

The M0 skeleton in this repo is kept: it pins Mathlib `v4.34.0` to match RTB, and CI builds it.

## 5. Environment limits found while setting up

This cloud machine cannot reach `cache.mathlib.org`, `release.lean-lang.org` or
`reservoir.lean-lang.org`. Lean was installed from GitHub releases. Without the Mathlib cache,
local builds would compile Mathlib from source, so builds run in GitHub Actions instead
(`.github/workflows/`). Allowing `cache.mathlib.org` for this environment would make local
iteration practical again.
