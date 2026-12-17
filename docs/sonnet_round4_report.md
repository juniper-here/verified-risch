# Round 4 report (2026-12-17), branch `claude/quirky-johnson-1qpk24`

Every commit below passed `./check.sh` (`== OK`, open gaps still `[Abhyankar]`, "1 declarations
assume open gaps" as before, no new axioms). Not pushed to `main`.

| Item | Commit | State |
|---|---|---|
| Abhyankar part A, lemmas 1–4 | 72aeb79 | done |
| N5: search restricted to `N ∣ lcm(1..n)`, fixed bound `nLcm pts ∣ lcm(1..n)` | 0dbcdaa | done for the search change and the bound; `extLoopN_halts` NOT proved |
| N6: bridge to `principal_iff_test` (`DivGE` form) | 0643c98 | forward direction only; converse open |
| N7 `torsOrd`, `torsOrd_spec` | none | not started (blocked, see below) |
| N8 first root fixed | none | invariance checked, nothing built |

## Part A (72aeb79)
Files: `LcmUpTo` (moved out later, see N5), `R2AbhLcm`, `R2AbhRot`, `R2AbhOrbit`, `R2AbhExpand`
(22–146 lines each). `lcmUpTo` and its lemmas, `rot`, `rot_rot`, `rot_infSub`, `root_support_dvd`,
`spread_root_dvd`, `expandL` with `expandL_coeff_mul`, `order_expandL`, `exists_expandL_of_dvd`,
`dvd_order_of_mem_range`. Changes from the handoff statements:
- `root_support_dvd` and `spread_root_dvd` do not take `0 < natDegree` (unused; the statements are
  stronger). `hP : P.Monic` is kept.
- `lcmUpTo` and its lemmas live in `VerifiedRisch/LcmUpTo.lean` (imports only Mathlib), because
  `PuiseuxAt` needs it and `R2AbhLcm` imports `R2InfRam`. `R2AbhLcm` keeps `eCands_eq` and
  `lcmUpTo_mem_eCands`.
- Extra lemmas: `rot_eq_of_dvd`, `rot_congr`, `support_dvd_of_rot_fixed`, `infSub_support_dvd`.

## N5 (0dbcdaa)
- `pAt n pmin k` tries `N = gcd (i + 1, lcm(1..n))`, `i = (unpair k).1`; so `N ∣ lcm(1..n)`,
  `N > 0` (`pAt_dvd`, `pAt_pos`). `stopAt`, `certAt` read `n` through it.
- `PuiseuxLcm.exists_roots_lcm`: `G(a + T^{lcm(1..n)}, Y)` splits over `K⟦T⟧` for monic `G` of
  degree `n` (RTB's `exists_roots` for some `N`, then `root_support_dvd` for the roots at
  `T^{N·E}`; no multiplication-of-`N` assumption needed). `stopAt_unif` uses it with `k = pair (E-1) B0`.
- `certAt_ok` gives `c.N ∣ lcm(1..n)`; `PuiseuxBuild.certsOf_N_dvd`; `ExtLoopN.nLcm_dvd`,
  `extLoopN_nLcm_dvd : extLoopN … = some a → nLcm a.2.2.2.1 ∣ lcmUpTo P0.n`.
- Edited statements (allowed this round): `pAt`, `pAt_congr`, `certAt_ok`, `certAt_err` (the `pAt` in its
  conclusion), `stopAt_unif` (proof only), `ExtBound`'s use of `pAt`.
- Open: `extLoopN_halts` (the halting theorem) is not proved. What is left: the roots of every
  reported polynomial lie in one finite set (`ExtBound`'s argument, compiles with the new `pAt`) and
  a primitive `lcm(1..n)`-th root of unity covers every `nLcm pts`.

## N6 (0643c98)
`R2DivGE.lean` (120 lines). `Br.ofSystem`: a system `lf j` of roots at `α j` is a family of our `Br`,
no reparametrisation (`Br.emb` is RTB's `embG (branchSub N a)`). `divGE_iff_br`: `DivGE` ↔ the three
clauses on `Br.ord` and `IBr.emb`, by `Iff.rfl`. `Setup.divGE_of_mem_ideal`: an element of an ideal
with `OrdIs` `Γ` along the system branches, `OrdIs 0` along the other finite branches and order
`≥ −N c` at infinity satisfies `DivGE`. `Setup.princTest_of_gen`: so RTB's `princTest` holds
(`principal_iff_test`, the `→` direction). No axiom.
Open hypotheses (not proved; written in `PROGRESS.md`, "Open questions from round 4"):
the converse (`DivGE γ` ⇒ `γ ∈ I`) needs (a) reparametrisation of `OrdIs` along `β ↦ (a, N m, r(T^m))`,
(b) every `Br` comes from a split system (RTB `hasBranches`), (c) `divGE_exact`, (d) the
normalisation at infinity (`u` of order `0` against `DivGE`'s `≥ −N c`), and a definition of
`IsPrincOver` that fixes how the residue divisor `Γ − cΓ ∞ₓ` becomes the ideal code. I did not find
(d) pinned down in the repo, so I stopped rather than guess it.

## N7
Not started. `torsOrd_spec`'s `none` direction needs the N6 converse and `extLoopN_halts` (otherwise
`none` can mean "fuel ran out"). Neither is proved.

## N8
Invariance check done, no code. Findings (details in `PROGRESS.md`):
- length / `Nodup` / per-root conjuncts of `primeCheck`: invariant under any reordering of a fibre.
- `detCheck`: reordering permutes the rows of `detMat`; invariant up to the witness `Ls`
  (`lsOf` is complete).
- `nsCheck`: **not** invariant under a reordering that moves the root `k = 0` (it is the
  distinguished root in `nsRow … i0 0 …`); invariant under reordering of `k ≥ 1` in each fibre when
  the witness `lam` (indexed `i * n + k`) is reindexed (`lamOf` is complete).
- `irrAt` (only used when `P.aI = none`): reads the whole first fibre through all subsets with
  `2|L| ≤ n`; invariant under every reordering, but a proof needs a spec lemma for `prodSubB` and
  `subsetsL`.
So fixing the first root of each fibre is sound; the completeness proof for the new candidate list
(300–800 lines) was not started.

## B4 (added at the end of the round)
`xOracle_spec` (`R2InfXSpec`): `hab` is now `OpenGap "Abhyankar" (1 ≤ k → AbhyankarProp …)`. For
`k = 0` the `none` branch is closed directly: `isReduced_of_basis_one` (a `K`-algebra with a
one-element basis is reduced, 25 lines) and `primEltC_isSome` on the `t`-curve's own table
(`hR.table`). The gap is still `Abhyankar`, still one declaration assuming it; about 40 lines
changed, no design choice. The gap's meaning in `scripts/open_gaps.txt` was not edited.

## Environment notes
- `env_setup.sh` as given does not build `verified-risch` (it `cd`s to `/opt/lean-dl` first, so
  `[ -d verified-risch ]` is false). I ran the last two commands by hand. Also `lake build
  RischTragerBronstein CompPoly` builds RTB's whole library, which is slow, runs out of memory in
  one file (`Mixed/EllCertExample`), and fails in an unrelated one (`Computable/HexpHexpComplete`);
  `lake build VerifiedRisch` builds only what we import. The default environment's network blocks
  `cache.mathlib.org`; I switched the session to the saved `verified-risch` environment, which allows it.
- The five handoff files were pasted by the other session; I did not save copies under
  `/tmp/scr/handoff/` except `env_setup.sh` (the other four are in this conversation only).
- `/mnt/project-files/handoff/` does not exist here, so this report is in `docs/` only.
