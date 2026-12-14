# What RTB lacks for a minimal full Risch algorithm

2026-12-14, RischTragerBronstein (RTB) at `abeb546`. Written on the user's assumption that RTB
will get a Mathlib-like license, so that we can build on its code.

**Goal** (docs/SCOPE.md): one verified procedure that, for every integrand built from x, rational
constants, field operations, roots, exp, log, and trig and inverse trig rewritten into those over ℂ,
decides whether an elementary antiderivative exists and, if it does, returns one. Deferred
layers L1–L6 are not part of the goal.

**Sources:** RTB's README ("Where completeness stands", "Not done"), the Lean statements of its
top-level theorems (read for this note: `Mixed/Complete.lean`, `Complete0.lean`,
`CompleteDep.lean`), our earlier statement review (docs/RTB_SPEC_REVIEW.md), our test runs
(docs/COMPARISON.md and the node tests in compare/), and our build audit (docs/RTB_AUDIT.md).
Where a point comes from RTB's README and was not re-checked in its Lean source, it says so.

## 1. What RTB's top-level theorems state

- **A total decision on a checked class, not on all inputs.** `Problem.decideClass_spec`: for an
  input `p` with `p.cls = true` (a Boolean check on the input), `decideClass p : Bool` is `true`
  exactly when the integrand has an elementary integral. There is no bound, no `Option` and no
  certificate search. Outside the class, RTB has partial deciders: every answer is right, but
  there is no theorem that they answer. Read in the Lean source.
- **Several versions on overlapping classes, not one theorem.** The variants are
  `decideClassR`, `RP`, `RG` and `D` (roots over a tower, dependent nodes), `Problem0.decideClass`
  (algebraic constants, sines and cosines) and `decideClassK`. RTB's README reports their coverage
  of its own test vectors as 351, 357, 390 and 498 of about 620. No single statement combines them.
- **The answer is a Bool.** No top-level theorem returns an antiderivative. Verified
  antiderivatives come from separate routes: `integrateTF_some` for exp/log towers over ℚ(x),
  `integrateKum_some` for one radical with a tower, `kvDecideCW_valid`, `decideLog_spec` and
  `antiCheck_spec`.
- **"In every model", which can be empty.** The statements say: in every differential field that
  realizes the input's nodes and has no new constants, the answer holds. RTB proves that such a
  field exists only for some towers (`MTower.exists_line`). Nothing proves that the field of
  actual functions built from the formula is such a model. The parser and the rewriting front end
  are unverified code. So "not elementary" is proved about abstract models, not about the function
  the user typed.

## 2. Gaps, ranked by how much they block the goal

Sizes are rough guesses at the work for us, assuming RTB's code can be reused:
S is days, M is weeks, L is one to three months, XL is longer or needs new mathematics.

| rank | gap | chart nodes | size |
|---|---|---|---|
| G1 | Algebraic functions in general | 2c, A1, A7 | XL |
| G2 | The Mordell–Weil case over an exponential | A5, A7 | L to XL |
| G3 | Link to the actual function, and the front end | 0, 1, 6 | L |
| G4 | Constants: several algebraic constants at once | 2b, 1 | M |
| G5 | Tower reduction for every input | 2a | M |
| G6 | One top-level theorem that also returns the antiderivative | 6 | M |
| G7 | Speed: inputs that time out | A1, A5 | M to L |
| G8 | Building on RTB in practice | none (engineering) | S to M |

G3 and G7 are not needed for the core theorem in docs/DESIGN.md, which starts from a tower and
ignores speed. The coverage chart lists them under "Once it works".

**G1. Algebraic functions in general** (nodes 2c, A1, A7; XL). RTB's README calls this its
largest remaining item. Two parts:
- *Reading the input as one curve.* An integrand with several algebraic nodes has to become a
  single curve F(x, y) = 0 plus a rational function of x and y (primitive element, minimal
  polynomial by elimination, checked). Then RTB's general-curve decider (`algDecide_spec`,
  total on certified irreducible curves) applies. Without this there is no decider for nested
  radicals (√(x + √(x² + 1))), several radicals with different radicands (√(x³ + 1)·∛(x² + 1)) or
  radicands with mixed multiplicities and no rational branch point (∛(x²(x² + 1))).
- *The mixed case beyond Kummer radicals.* Over a transcendental level RTB handles radicals
  B(t)·a(t)^(j/n) with several pole types (the kr, kx, ky, kv, kz and kqm deciders). Not handled:
  a curve given by its equation over an exp or log level, like y³ + y = x·log x (our tests T11,
  T58 and T59; `algTotal` accepts no exp/log nodes), and pole factors whose roots are
  algebraic over a transcendental level but not over ℚ(x), such as t₁² − x − t₀. These need the general integral basis, Hermite reduction and
  RDE on a curve over a transcendental field (Bronstein, J. Symbolic Comput. 9 (1990), pp. 128–134
  and 161–170).

**G2. The Mordell–Weil case** (nodes A5, A7; L to XL). Over an exponential level, RTB's
radical deciders answer `none` when a residue class and the point P₊ − ∞ are both non-torsion.
Deciding then needs whether a linear relation holds between points on a Jacobian. RTB settles it
for cube roots of a quadratic (`kyIndep3`, by Néron–Tate heights). In general this is
research-level, though there are known approaches.

**G3. Link to the actual function, and the front end** (nodes 0, 1, 6; L). Two parts:
- *A model exists and is the right one.* We need a theorem that the formula's function, on a
  domain where it is defined, generates a differential field that satisfies RTB's model
  hypotheses. Mathlib has analytic functions but, as far as we know, no differential field of
  meromorphic germs to put them in.
- *Verified reading.* The parser and the rewrites trig → exp(i·u) and inverse trig → log need to
  be verified or checked.

Without G3, "elementary" answers can still be confirmed on real functions by our F′ = f verifier
(AntiderivCheck) when they lie in its syntax. "Not elementary" answers stay statements about
models.

**G4. Constants** (nodes 2b, 1; M). Only one algebraic constant at a time: 2ˣ·sin x needs
ℚ(λ, i). kⁿ − c reducible is excluded. New constants from logs or exps are handled only to
height 3. Sines and cosines need i, so this also limits the trig rewrite. Transcendental
constants such as cˣ (Hermite–Lindemann, Gelfond–Schneider) are not in the goal: SCOPE assumes a
decidable constant field, and L6 is the later fix.

**G5. Tower reduction** (node 2a; M). RTB's tower deciders assume the nodes are independent,
which is checked by certificates. Dependent nodes are normalised under function semantics for
exp(k·b) and for roots of one radicand (`normDep_spec`). We have not checked whether every
dependent exp/log input is reduced. A verified structure-theorem step that always produces a
reduced tower is needed. The size is unsure until that check is done.

**G6. One top-level theorem with the antiderivative** (node 6; M once G1 to G5 are done). This
is mostly assembly: merge the class variants into one total function, and return the
antiderivative from the routes that already compute it (`integrateTF_some`, `integrateKum_some`,
`kvDecideCW`, `decideLog`). The curve cases that only decide would need an output route.

**G7. Speed** (nodes A1, A5; M to L). Correct but too slow: 8 timeouts on RTB's tests and 34 on
the Rubi set, mostly cube and fourth roots (⁸√(x⁸ + 1)), and trig with radicals. RTB says
`integrateKum` is slow without a certificate, and that the torsion test on general curves
(`decideTotal`) is "decidable in principle, not practical". This does not block the theorem,
but it does block using it.

**G8. Building on RTB in practice** (engineering; S to M).
- The library has 654k lines in 2,406 files, and `.lake` takes 17 GB.
- A full build took 2 h 55 min on 4 cores with 15 GB, and 4 example modules need more memory
  than that.
- The modules behind the five top-level theorems import 1,343 modules, 333k lines, about half of
  the library.
- There is no published build cache, so every CI run would rebuild that half.
- Fix: publish a cache of RTB's compiled files, or vendor the needed slice. RTB pins
  Lean v4.34.0 and Mathlib v4.34.0, the same as this repository.

## 3. Where RTB gave no answer, by node

| inputs | example | node | gap |
|---|---|---|---|
| several different radicals | √(x³+1)·∛(x²+1) | 2c | G1 |
| nested radicals | √(x + √(x²+1)), log(x)·√(x + √x) | 2c | G1 |
| radical inside exp or log | (Rubi set, rtb's reason) | 2c, A7 | G1 |
| implicit curve over an exp or log level | T11, T58, T59 | A7 | G1 |
| inverse trig with a non-conic radical | (Rubi set, rtb's reason) | 1, 2c | G1 |
| atan of a non-rational argument | atan(eˣ) | 1, 2b | G4 (core reads it as a log with i) |
| trig of non-linear arguments, under radicals | x·√(1 + sin(x²)) | 1, 2b | G4, G7 |
| Mordell–Weil exception | radicals over eˣ with non-torsion classes | A5, A7 | G2 |
| cube and fourth roots that time out | ⁸√(x⁸+1), ∛((x²+1)/(x−1)) | A1, A5 | G7 |
| "no answer at this bound" | various | 6 | G6, G7 |

## 4. What is not a gap for the goal

- **Already verified in RTB:** M1–M3, P1, X1, X2, the RDE (4a–4h), the parametric problems
  (5a–5c), and A1–A6 over ℚ(x). These are inside its total classes, though some are conditional
  on the certificate check of G5.
- **Deferred layers:** cˣ and other transcendental constants (L6), tan and atan as generators
  (L2), real forms (L1), special-function answers (L3), definite integrals (L4), and symbolic
  parameters (L5).
- **Not RTB errors:** the 18 Rubi disagreements, which are label errors after substituting
  parameters.

## 5. Order of work, if RTB is licensed

1. G8: make RTB a usable dependency.
2. G6 on the existing classes: one function and one theorem, with the antiderivative where
   RTB has it. This gives a usable verified integrator early.
3. G4 and G5: the moderate gaps.
4. G1, starting with the reading of several radicals as one curve, which removes most of
   the no-answer rows above.
5. G3 alongside G1–G5.
6. G2 and G7 last, since they are the least certain.
