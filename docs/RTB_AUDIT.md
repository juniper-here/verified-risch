# Audit of RischTragerBronstein (RTB) at commit abeb546

Run 2026-12-13/14 on this project's cloud machine (4 cores, 15 GB RAM, no swap), Lean v4.34.0,
Mathlib v4.34.0 from the official cache. Raw outputs: `audit/results/abeb546/`.

## Result

- **Build:** `lake build RischTragerBronstein` took 2 h 55 min. No proof errors and no
  `declaration uses 'sorry'` warnings. 14 modules could not be checked: Lean was killed for
  lack of memory (exit 137). All 14 are example files (names end in `Example`, `ExRes`,
  `ExChk1`, plus `Mixed.NKBCMR`); no headline theorem depends on them. Rebuilt one at a time
  afterwards (`oom-retry.txt`): 10 passed with no errors and no sorry. 4 still ran out of
  memory alone (exit 137), so they need a machine with more than 15 GB:
  `Torsion.EllElemExample`, `Mixed.NKInf2NExRes`, `Mixed.NKInfRVExpExRes`,
  `Mixed.NKInf2KExpExRes`.
- **Axioms:** all 27 headline theorems from RTB's README status table, plus
  `erf_not_elementary`, depend only on `propext`, `Classical.choice`, `Quot.sound`
  (`audit/RtbAxiomsTargeted.lean`, output in `axioms.txt`). None was missing.
- **Source scan:** no `axiom`, `opaque`, `@[extern]`, `@[implemented_by]`, `native_decide`
  or `sorry` token in the library source.
- **Spec:** `HasElementaryIntegral` matches Bronstein Def. 5.1.1–5.1.3 (read by hand).
  Statements of `integrateRational_correct`, `integrateExp_decides`, `erf_not_elementary`
  and `nestX_decides` read sensibly: the exp/log cases model `exp a` as an abstract monomial
  `t′ = a′ t` over `ℚ(x)`, the standard Risch setting.

## Not done yet

- Kernel replay with `leanchecker` (independent of the elaborator).
- A full statement review of every headline theorem for vacuous hypotheses.
- The 4 example modules that need more than 15 GB of memory.
- The GitHub Actions audit (16 GB runner) was killed after 75 min, most likely by the same
  memory limit.

## What the result means

The headline theorems are proved, in Lean's kernel, from the standard axioms only, so the
claims in RTB's README hold at the level of "these Lean statements are theorems". Whether each
statement says what its README row says is the remaining question (spec review).
