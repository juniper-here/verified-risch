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
