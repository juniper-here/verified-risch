# verified-risch

Machine-checked symbolic integration in Lean 4 + Mathlib.

Status and plan: [PROGRESS.md](PROGRESS.md). Prior work and why the plan builds on
RischTragerBronstein: [docs/PRIOR_ART.md](docs/PRIOR_ART.md).
Scope (minimal core first, extensions later): [docs/SCOPE.md](docs/SCOPE.md).

- `./check.sh` builds the library, fails on `sorry`/`admit`, and prints the axioms of every
  theorem. It needs the Mathlib cache (`lake exe cache get`).
- `.github/workflows/audit-rtb.yml` rebuilds RischTragerBronstein at a pinned commit and audits
  its headline theorems (manual trigger).

## License

Apache License 2.0, the same license as Mathlib (see `LICENSE`).
