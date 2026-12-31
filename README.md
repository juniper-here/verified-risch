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

What is proved so far: milestone 1 (`VerifiedRisch/Milestone.lean`, `milestone`). For every tower
in its class (constants ℚ or a number field, at most one absolutely irreducible curve over the constants, then
exp and log levels that each add no new constants), the integrator halts, never gives up, and
either returns an antiderivative or proves there is none. Whether a new exp or log is a genuine
new level is decided too (`newLevelOk_iff`, `Level.ext?`). Not done yet: rewriting an exp or log
that is not a new level (like log(2x) next to log x, or exp(log(x)/2) = √x), roots above an exp
or log level (milestone 2), and speed (on curves, "no antiderivative" answers still enumerate
certificates). Details: [PROGRESS.md](PROGRESS.md).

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

## Try it

After `lake build VerifiedRisch.Formula` and `scripts/native.py` (which compiles the program; without it the answers come from Lean's interpreter, more slowly):

    scripts/integrate.py 'x*atan(x)' 'exp(x)/x' '1/(x^2 + a)'

The answer is an antiderivative whose derivative is proved to be the integrand, "not elementary" with the point at which that is proved (given Schanuel's
conjecture for the constants), or a refusal with its reason, for example a curve of genus 1 or more.

## Parametric elementary integration

For a tower of exponentials and logarithms over `C(x)`, `C` being ℚ or a number field, and
elements `f₀, …, f_{m-1}` of its top field, `ParLevel.pe` returns a basis of all constants `c`
for which `∫ Σ cⱼ fⱼ` is elementary (`ParLevel.pe_spec`). From it, `ParLevel.elemMod` finds
constants `d` that make `f − Σ dⱼ ωⱼ` elementary for given `ωⱼ`, with an antiderivative, or shows
that there are none (`ParLevel.elemMod_some`, `ParLevel.elemMod_eq_none`). It is total, and "none"
stays true in every differential field that adds only constants
(`ParLevel.elemMod_eq_none_iff_ext`). A tower's field embeds in every differential field with
elements that satisfy the tower's equations, and the answers hold there (`Realization`). Every other
field of constants with a `RischField` instance works too (`ParLevel.ofConst`), for example `ℚ(a)`
with a parameter `a` (`paramField`, repeated for more parameters). Not covered: towers over an algebraic curve.

A logarithm or exponential that is not new is expressed by the level below (`logIn`, `expIn`), and
an exponential of the tower can be replaced by a root of it, with the levels above carried along
(`Tower.root`).

## Milestone 2: where it stands

Milestone 2 is an algebraic curve over an exp or log level, like `√(eˣ + 1)` or
`log x · √(x + log x)` (plan: [docs/M2_PLAN.md](docs/M2_PLAN.md)). `scripts/open_gaps.txt` lists no
open gap. State on `main`, 2026-12-23:

- **Done: Hermite reduction on the curve** (step 5, `R2HermSpec.hermite_spec`). Bronstein's
  system (S) is invertible modulo `V` (Prop. 2.2), so `hermite` removes the multiple poles, for a
  denominator whose factors are normal; special factors (`p ∣ p′`) have to be split off first.
- **Done: the Risch equation on the curve, at every level of a tower.** The bounds and
  `rdeAuto`'s completeness were proved given the oracle at infinity (`xOracle`); now the oracle is
  proved too, with no hypothesis left:
  - reducible inner curves (`hcurve`): `curvePrde_spec`, the oracle on a residue algebra that is a
    product of fields;
  - the `s`-curve of a ramified `E`, `t = s^E` (`scurve`): `ramSem_spec`, `xOracle_spec_s`;
  - Abhyankar: `E = lcm(1, …, n)` makes the residue algebra at infinity reduced
    (`R2AbhPlug.abhyankar`; route in [docs/ABHYANKAR_PLAN.md](docs/ABHYANKAR_PLAN.md));
  - the wiring into the tower (`R2XTower`): `XLevel` is a `Level` with its oracle, the oracle of
    `K(t)` being `xOracle` with the oracle of the level below as `mkR` (`orcSpec_step`, by
    induction on the tower). `XLevel.curveRde` is the Risch equation on a curve over a level and
    `XLevel.rde_complete` its completeness. The recursion meets reducible curves, so these
    results are stated for reduced algebras (`xOracle_spec_red`).
- **In progress: the log part's certificate builder (N5–N8).** Done: N5 (the branch search
  limited to ramification indices dividing `lcm(1, …, n)`, and the halting theorem
  `extLoopN_halts`), N6 in both directions (an ideal generator makes RTB's `princTest` hold, and
  conversely `princGen_of_divGE`), and N7's decision core (`torsOrd`, `torsOrd_spec_divGE`, given
  a multiplier for which RTB's two-prime dichotomy holds). Left: N7b, computing that multiplier
  from the certificates and matching the divisors (design questions in `PROGRESS.md`). N8, an
  optional speed-up of the base search, is not built.
- **Step 8(a), first part (branch `integrate-8a`): `integrateL` on `L = K(t)(θ)`**, with the log
  part as a hook. It splits off the special part `t` at exponential levels, runs Hermite
  reduction, then solves `Z′ = (remainder) − Σ cᵢ vᵢ` with `XLevel.curveRde`'s equation, `vᵢ` the
  log derivatives the log part proposes. Proved sound (`integrateL_sound`) and complete
  (`integrateL_complete`: it answers whenever `f = Z′ + Σ cᵢ vᵢ` has a solution), with no
  hypothesis left; with no `vᵢ` it decides whether `∫ f ∈ L`.
- **Done: the decision, given the logarithms** (`decideL_spec`). If the elements `us` generate, up to
  powers and constants, the units away from the poles, `decideL` returns an antiderivative or a proof
  that there is none. The logarithms may use larger algebraic constants (`decideCurve_constExt`).
- **Done, given the logarithms: towers with roots at any level** (`RootLevel`). A tower is built from a field of
  constants by adjoining `x`, then logarithms, exponentials and roots in any order, as long as no step adds a constant.
  The Risch equation, integration and the logarithmic derivative test work on every such level (`ExtSpec.alg`,
  `ExtSpec.step`). The logarithms that may occur are an argument at each step. A list has to cover the units of the curve
  of each root that is adjoined above it (`CovOk`, `RootLevel.Covered`), and it may use constants that the tower does not
  contain. Such lists always exist (`exists_covOk`), but that proof does not compute them. An answer "elementary" is right
  without a complete list (`step_int_sound`, for one step over a level that is right); only "not elementary" needs one.
  For `y² = x³ + 1`, and curves like it with one place at infinity and no poles, the list is proved, so the run shows that
  `√(x³ + 1)` has no elementary integral with no hypothesis left (`Examples/OddRoot.lean`).
- **Done: every elementary function lies in such a tower** (`exists_tower`): for functions built from `x` and constants by
  logarithms, exponentials and algebraic equations, with any relations between them, some tower has the field they
  generate as its values, after some constants are added. This is an existence proof, not a program.
- **Done: a program that builds the tower** (`towerAt`, `towerAt_decide`): the input is a list of logarithms, exponentials
  and radicals over `x`, constants and earlier steps, and a point. It drops steps that are not new, finds the constants
  that are missing (`log 2` for `log(2x)` after `log x`, `i` for `√(−x)` after `√x`) and starts again with them. It is
  proved that this ends, and that a constant is given up only when the constant tower has no code for it (`towerAt_stop`). The
  integrator's answer on the result is proved exact for functions near the point with principal values there, given
  Schanuel's conjecture for the constants. Roots need a curve of genus 0; others are refused.
- **Done: from a formula to a printed answer** (`Formula.run`): it reads the steps off the formula, builds the tower, integrates and prints. A printed
  answer comes with the proof that its derivative is the integrand. "Not elementary" is proved for the formula itself, near a point
  that the verdict names, where the formula has a value, and with principal values there (`decide_notElem`), also when the program changed the variable
  first. Where that is not proved, the verdict says "one step unproved". Formulas can have parameters, as in `1/√(a + bx + cx²)`,
  and they are read as symbols. The derivative of a printed answer is proved for all values of the parameters near fixed sample numbers, so the answer is right in the
  differential field with these symbols; roots and logs have the branches that they have near these numbers, and the choices that this makes are printed.
  "Not elementary" is proved for the symbols, also with constants that depend on them (`withParams_notElem`). Special values can differ:
  `∫ eˣ (1/x − a/x²)` is elementary for `a = 1`, and `∫ 1/(1 + xᵃ)` for each rational `a`. For a printed answer, the values where a denominator in it is `0`
  are named, as `a ≠ −1` for `x^(a + 1)/(a + 1)`.
- **Constants** (`ConstLevel`): any field of constants with a zero test, rational null spaces, rational roots and
  factoring can be the base. `ℚ`, roots over such a field and parameters are done, so `ℚ(√2)(a)` is a base.
- **Is a root new?** `rootKind` decides whether a root is in the field already, is new, or needs a constant first
  (`rootKind_spec`): `√(−x)` is `±i √x` over `ℚ(i)(x, √x)`, and needs a root of `Z² + 1` over `ℚ(x, √x)`.
- **Not started:** finding these logarithms on a curve over a tower level: the integer relations
  between the points over the poles and over infinity (the torsion test, T4, is the case of one
  relation). Then the milestone theorem extends.

## License

Apache License 2.0, the same license as Mathlib (see `LICENSE`).
