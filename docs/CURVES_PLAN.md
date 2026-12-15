# Curve steps 1.9–1.11: what RTB already gives, and what is missing

Written 2026-12-15, after the exp/log part over ℚ and over number fields ℚ(θ) was finished
(PROGRESS.md). Milestone 1 still needs one algebraic level over C(x), with C = ℚ or a number
field, and exp/log towers above it.

## What RTB proves today

| RTB result | What it says | Limits |
| --- | --- | --- |
| `Curves.decideLog_spec`, `decideAuto_spec` | On a curve `F(x, y) = 0` over constants `F`, an answer `some b` decides whether `∫ A(x, y)/D(x)` is elementary. | It may answer `none`: when Puiseux certificates are missing or invalid, and when some residue is nonzero and the witness search (bounds `B`, `Ew`) finds no witness. It never proves "not elementary" for a non-torsion residue divisor. |
| `Torsion.decideTotal_decides` | Over ℚ: there is an `N₀` such that for every `N ≥ N₀`, `decideTotal Fc A D N = some b` and `b` decides elementarity. | Curve and integrand over ℚ only. `N₀` is only shown to exist. Needs `shapeOK`: `F` monic in `y`, with degree conditions in a weight `k`. (Correction: the antiderivative is there too, through `decideTotalW` and `CurveWQ.valid`.) |
| `Mixed.elM_decides_any` | Over ℚ: the same `∃ N₀` statement for any exp/log tower above one curve. | As above, and it uses RTB's own tower type (`MTower`), not our `RischField`/`Level`. |

So RTB already has a decision procedure for curves over ℚ, with or without towers on top. It is
proved to halt, because the `N₀` exists, but no bound on `N₀` is computed. It returns the
antiderivative (`decideTotalW`).

## Two ways to finish 1.9–1.11

**A. Wrap RTB (small, ℚ only).** Run `decideTotal` / `elM` at `N = 0, 1, 2, …` and stop at the
first `some b` (a `Nat.find` on RTB's `∃ N₀`, so it provably halts). Glue to our `Level`: a few
thousand lines. The final theorem would then be narrower than milestone 1 in three ways:

- **Constants:** ℚ only on curves.
- **Answer:** yes/no on curves, with no antiderivative.
- **Halting:** proved to halt, but with no explicit bound.

**B. Build C(x, y) as a `RischField` (the DESIGN D5 route, milestone 1 as written).** Reuse RTB's
certified Puiseux branches, ansatz and torsion test, generalised to number-field constants, and
return the antiderivative:

- integration on the curve (1.10): algebraic part by the ansatz, log part from residues written
  in a ℚ-basis (now possible with `nfRoots`), torsion by reduction at two primes;
- the parametric Risch equation and the log-derivative test on the curve (1.11), with bounds from
  the Puiseux expansions;
- totality: a Puiseux search proved to terminate, and the witness/torsion search bounded.

DESIGN §3 estimates 5–15k lines for this part, plus 10–25k for 1.11.

## Recommendation

B is milestone 1 as written. A is not a step toward B, because its glue targets RTB's tower type
and would be thrown away. So I'd go straight to B. The first piece is 1.10's integration on a curve
over ℚ(θ), reusing RTB's `CurveProb` machinery with `F = NF f`. RTB's `decideLog` is already
generic over a field `F` with `QCoords F`.

RTB also has `QCoords` instances for its own number fields (`Algebraic/NumField.lean`,
`nfCoords`), which may be a second number-field type beside `NFK.NF`; which one to use is
checked first.

## Findings from reading RTB's curve pipeline (2026-12-15, later)

- **The checker is generic, the existence proof is not.** For one certificate (a number field
  `ℚ[γ]/(M)`, branch data `pts`/`inf`, log and torsion witnesses) the decider
  `decideLogTP (redAtM M) P ws [] twps` runs on any problem `P : CurveProb (NFC.NF M)`, and
  `decideLogTP_spec` proves it sound for every embedding into the constants. What is ℚ-only is
  the proof that certificates exist (`CertExists P0` for `P0 : CurveProb ℚ`). That proof is about
  2.6k lines of glue (`ValidExist`, `ValidExt`, `CertExists`, `CertExistsTors`, `NonTorsFinal`,
  `MobExist2`, `CertExistsFinal`, `DecideEnum`, …). The glue uses ℚ only through
  `algebraMap ℚ (NF M)` and the uniqueness of maps out of ℚ. The lemmas it calls
  (`exists_branchCert0`, `shapeOK_baseChange`, `mu_baseChange`, `valid_of_shapeOK`,
  `exists_nf`, …) take any base-change map `φ`.
- **RTB has nothing complete for general curves over a number field.** Its README lists curves
  with irrational coefficients as open; only `y² = f(x)` over `NF M` is done (`hypDecideNFC`).
  Curves whose coefficients involve θ (`y² = x³ + √2`) cannot be moved to ℚ: a curve over ℚ(θ)
  seen over ℚ is not geometrically irreducible, and RTB's `CurveData` needs that.
- **RTB's number fields are `NFC.NF M`** (`Algebraic/NumField.lean`). They have the same
  definition as `NFK.NF` over ℚ, plus a root finder `NFC.rfNF` and reductions `redAtM`.

## Plan for 1.10, revised

Write our own existence proof for inputs over `K = NFC.NF f`, on RTB's generic lemmas:

1. A certificate over `K` also names a root `r` of `f` in `NF M`, so that `θ ↦ r` gives
   `φ : K →+* NF M`. The decider runs `decideLogTP` on `P0.baseChange φ`.
2. Existence: fix `ι : K →+* ℚ̄`, add `ι θ` to RTB's finite set of algebraic numbers, take `M`
   from `exists_nf`, and get `φ` with `ψ ∘ φ = ι` from the root `pre (ι θ)`. The rest of RTB's
   argument goes through with `φ` in place of `algebraMap ℚ`.
3. The total decider enumerates certificates (as RTB's `decideEnum`), so it halts by the
   existence proof. The antiderivative comes from RTB's witness mirror (`decideLogTPW`).

Status (2026-12-15): steps 1–3 are done for the decision (`CurveNF.decideEnumK_decides`,
`VerifiedRisch/CurveDecide.lean`), with no narrowing: the theorem holds for every embedding of
`K` into the constants. The antiderivative (step 3's last sentence) is done too
(`CurveNF.decideEnumKW_decides`, `VerifiedRisch/CurveWitK.lean`). Next: curves as a level of the
tower (1.11).

This is written fresh (RTB has no license, so nothing is copied). It is far smaller than
building curve integration ourselves, and it keeps number-field constants on curves.

## Plan for 1.11: the curve as a level of the tower (2026-12-15)

What a `RischField` on a curve `C(x, y)` needs, and the route for each part. Nothing here narrows
the final theorem.

- **The field.** `L = AdjoinRoot F` over `K(x)`, `K = ℚ(θ)`, with `F` monic in `y` and
  irreducible over `K(x)`. Mathlib already gives `AdjoinRoot` of an irreducible monic polynomial
  the unique derivation extending `K(x)`'s (`FieldTheory/Differential/Basic`). "No new constants"
  (`F` absolutely irreducible) is a hypothesis of the level, as `hconst` is for `ktField`. Inputs
  that are not absolutely irreducible are the front end's job (1.10's theorem: the constants
  grow).
- **Arithmetic.** RTB's generic `CField.algVia` (codes: polynomials in `y` over our `K(x)` codes,
  products reduced mod `F`, inverses by extended Euclid), with `φ = AdjoinRoot.mk F`.
- **Constant procedures** (`ratNull`, `ratRoots`, `intRoots`, `cRoots`). Expand in the basis
  `1, y, …, yⁿ⁻¹` over `K(x)` and call `K(x)`'s procedures, as `ktRatNull` does with powers of
  `t`. Constants of `L` are `K`, so `intRoots` and `cRoots` are `K`'s.
- **Integration.** `Nat.find` over `decideEnumKW`: the search halts because
  `decideEnumKW_decides` applied to `L` itself proves a bound exists (no fuel, no `partial`). The
  witness lives over a number field `NF M ⊇ K` (`θ ↦ r(γ)`); it becomes the interface's form with
  `R = gcd_K(M(z), r(z) − θ)` (the minimal polynomial of `γ` over `K`), `C`, `S` the witness's
  log coefficients and arguments read as polynomials in `z`, and the exact part `Tr(v)/deg R`
  (the trace from the power sums of `R`'s roots). Summing the witness identity over the roots of
  `R` gives the specification.
- **Parametric Risch equation** `y′ + a y = Σ cᵢ bᵢ`, `a` arbitrary. An ansatz with a
  denominator and degree bound, solved by linear algebra over `K`, as RTB's `curveRde` (which
  handles `a = h′` over ℚ). The bounds come from each place: at a branch, a solution's pole order
  is at most `max(0, −ord b − 1, ord a − …)`, plus `m` where the residue of `a dx` is a positive
  integer `m`. RTB's branch lemmas (`rde_branch`, `rde_poleBoundFin`, `rde_poleBoundInf`) are
  generic in the constants and cover `a = h′`; the general local lemma is ours. Places come from
  certified Puiseux branches at the poles of `a`, `bᵢ` and the discriminant (RTB's branch
  certificates, found by a search proved to terminate, as in 1.10).
- **Log-derivative test** `n f = v′/v + Σ cᵢ wᵢ`, `wᵢ` in the class `IsEC`. If a relation
  exists, `f` has an elementary integral, so first integrate `f`; if it has none, answer `none`. The
  integral splits `f` into an exact part `E(f)′` (unique up to a constant, by the structure
  theorem on the curve) and a log part. A relation exists for `(n, c)` exactly when
  (i) `n E(f)′ − Σ cᵢ E(wᵢ)′ = 0`, linear over `K`, and (ii) every residue of
  `n f − Σ cᵢ wᵢ` is rational, linear in a ℚ-basis of the residue field. (ii) is enough because
  a rational residue divisor that is a constant combination of principal divisors is torsion,
  and a log part with no residues is zero. The rational solutions come from `ratNull`. To prove
  along the way: Hilbert 90 for the `K`-rationality of `v` (Mathlib has it for finite Galois
  extensions).

### Progress notes (2026-12-15, night)

- **Absolute irreducibility is a hypothesis of the curve level** (`CurveBar.AbsIrr`: `F`
  irreducible over `K̄[x]`). It implies irreducibility over `K(x)` (proved). For an irreducible
  curve it is equivalent to "no new constants", so it does not narrow the final theorem; the front
  end will establish it (or extend the constants) as planned above.
- **Halting and "no integral"** are proved by realizing the curve over `K̄ = AlgebraicClosure K`
  (`CurveBar.Ebar`) and applying `decideEnumKW_decides` there; an integral over `L` gives one over
  `K̄(x, y)` (`HasElementaryIntegral.over_ext`), so the search finds a witness (`decide_bar`).
- **Sum over the roots without a trace.** For any monic `R` that splits as `∏ (z − γᵢ)` and any
  polynomial `h`, `Σᵢ h(γᵢ)` is the coefficient of `z^(d−1)` in `h·R′ mod R` (each
  `h(z)∏_{j≠i}(z − γⱼ) ≡ h(γᵢ)∏_{j≠i}(z − γⱼ)` mod `R`). This replaces power sums.

Order of work: the field and arithmetic, the constant procedures, integration, then the Risch
equation and the log-derivative test (which share the residue machinery).

### The Risch equation on the curve, any coefficient (plan, 2026-12-15 morning)

Integration and the constant procedures are done (`curveIntegrate_spec`, `curve_hconst`,
`AdjoinSpecs`). The parametric RDE `z′ + a z = Σ cⱼ wⱼ` must hold for every `a`, because the
monomial levels above call it with coefficients built from their own inputs. RTB's `curveRde`
covers `a = h′` only; the difference is one term in the pole bound.

- **Local bound (done, `rde_local_gen`).** Along a branch with parameter `T`, if `Z′ + A Z = G`
  and `G` has no term below `Tᵇ`, then `Z` has none below `T^{min(0, b+1, −m)}` whenever the
  residue of `A` is not a natural number above `m`. (A positive integer residue `k` is the only
  way a pole of order `k` can cancel.)
- **Residues of `a dx` along every branch.** Take the integration problem of `a` itself
  (`probOf f C0 a`); valid branch data exist after a base change to some number field
  (`exists_valid_nf`), found by a search like the integration's. RTB's `resFin_sem`/`resInf_sem`
  give the residue along each certified branch (`allRes`); coverage and RTB's `transfer_res` carry
  it to every branch, scaled by the ramification (`N₀ · res = N · r`). So a positive integer
  residue `k` along a branch with parameter `N` is `N · q / N₀` for a positive rational `q` in
  `allRes`, and `k ≤ N · m` with `m` the largest such `⌈q⌉`.
- **Pole bounds and the ansatz.** With that `m`, every solution has pole order at most
  `N · mult_c(Q · (D·disc)^m)` above finite `c` and `N · (D_W + 1 − deg Q + m)` above infinity;
  RTB's `ansatz` turns this into the explicit space `W(x, y)/(disc · Q · (D·disc)^m)` with bounded
  `x`-degrees.
- **Output in the interface's form.** `hs` = the ansatz basis, `rows` = the coordinates over `K`
  of `Σ dᵢ (βᵢ′ + a βᵢ) − Σ cⱼ wⱼ` (common denominator, reduced mod `F`). No null space is
  needed: the rows hold exactly when the equation does, because coordinates are unique.

### The log-derivative test on the curve (plan, 2026-12-15 afternoon)

No residues are computed and no torsion test is needed. Write `π : K̄ → ℚ` for the normalized
trace `π(a) = Tr_{ℚ(a)/ℚ}(a)/[ℚ(a):ℚ]`; it is `ℚ`-linear and fixes `ℚ`.

- **The rational part of a log part.** Integrate each of `f, w₁, …, wₖ` on the curve (the witness
  search). A witness gives `g = v′ + Σⱼ cⱼ uⱼ′/uⱼ` in `L[z]/(R)`, `cⱼ ∈ ℚ(γ)`. Put
  `P(g) = Σⱼ π(cⱼ) · mean_R(uⱼ′/uⱼ) ∈ L` (the mean over the roots of `R`, as for the exact part;
  `π(cⱼ)` is a trace over `ℚ`, computed as a sum over the roots of `γ`'s minimal polynomial).
  Over `K̄`, `g = G′ + Σ eₖ Uₖ′/Uₖ` and `P(g) = Σ π(eₖ) Uₖ′/Uₖ` for the same `eₖ, Uₖ`.
- **Key lemma** (RTB's residues along branches: `res_liouvilleG`, `curve_second_kind`): if
  `h = G′ + Σ eₖ Uₖ′/Uₖ` over `K̄` and `m h = V′/V`, then `h = Σ π(eₖ) Uₖ′/Uₖ`. (The difference
  `h − Σ π(eₖ)Uₖ′/Uₖ` is a Liouville form two ways; its residues are rational and killed by `π`,
  so they vanish, and a rational combination of log derivatives with no residues is `0`.)
- **The test.** A relation `n f = v′/v + Σ cᵢ wᵢ` exists exactly when the rational null space of
  `n (f − P(f)) − Σ cᵢ (wᵢ − P(wᵢ)) = 0` (`ratNull`, one row) has a vector with `n ≠ 0`. Given
  one, `h = f − Σ (cᵢ/n) wᵢ` is a rational combination of log derivatives over `K̄`; `v` is found
  by searching `m = 1, 2, …` for a non-zero solution of `y′ = m h y` (`prdeCurve` with no right
  side, constants found by `ratNull` on the rows expanded in the basis `1, θ, …` of `K`). The
  search halts: with `W = Π Uₖ^{D π(eₖ)}`, the constant coefficient `y` of `W`'s minimal
  polynomial over `L` (degree `d`) satisfies `y′/y = d D h`.
- `ldrOk` on the curve is `IsEC`, as on the other levels: an `IsEC` input has an elementary
  integral, so its witness exists.
