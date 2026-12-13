# Progress

**Read this first in a new session.** One page: proven, current step, dead ends, next step.

## State (2026-12-13)
- M0: Lean v4.34.0 + Mathlib v4.34.0 (matches RischTragerBronstein). `check.sh` builds, scans for
  sorry/admit, and audits axioms of every theorem (`scripts/PrintAxioms.lean`). CI runs it.
- Prior art: docs/PRIOR_ART.md. RischTragerBronstein (RTB) already claims M1, M2 and much of M3.
  Plan changed to: verify RTB (audit workflow `audit-rtb.yml`), then differential testing, then
  extend RTB (needs a license from its author).

## Environment notes
- cache.mathlib.org, release.lean-lang.org, reservoir.lean-lang.org are blocked from the cloud
  machine. Lean toolchains come from GitHub releases (`elan toolchain link`). Mathlib is a git
  dependency, not a Reservoir one. Full builds run in GitHub Actions.

## Proven
- `VerifiedRisch.derivative_X_sq` (skeleton only).

## Open decisions for the user
- License for RTB (ask its author) before copying or modifying its code.
- Allow cache.mathlib.org in the environment to make local builds practical.

## Next step
- Run `audit-rtb` (manual workflow) and record the result here.
