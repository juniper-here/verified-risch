# Prebuilt dependency cache for cloud sessions

Building RischTragerBronstein (RTB) and CompPoly from source takes about 25 minutes. Cloud
sessions skip that by unpacking a prebuilt copy of their `.lake` directories, published as an
asset of the `deps-cache` release of this repository. Mathlib itself still comes from
`lake exe cache get`.

## Pieces
- `scripts/cloud_setup.sh`: the environment setup script (paste it into the cloud environment's
  Setup script box). It installs Lean from `lean-toolchain`, clones `main` into
  `/opt/vr-warm/verified-risch`, runs `lake exe cache get` there, unpacks the matching asset, and
  installs `vr-warm`, which links the warm `.lake/packages` into the session's own clone.
  It finishes in about two minutes, so the environment snapshot is cached.
- `scripts/deps_cache.sh`: prints the asset name, packs a new asset, and publishes it.
- `.github/workflows/deps-cache.yml`: runs `deps_cache.sh pack` and `publish` on GitHub (manual trigger).
- Asset name: `vr-deps_lean-<lean>_mathlib-<7>_rtb-<7>_comppoly-<7>.tar.gz`, taken from
  `lean-toolchain` and `lake-manifest.json`. A tarball also holds `VR_DEPS_MANIFEST` with the
  full revisions, which the setup script checks.

## When Lean, Mathlib, RTB or CompPoly changes
Any change to `lean-toolchain` or to the mathlib, RischTragerBronstein or CompPoly revisions in
`lake-manifest.json` needs a new asset. Until one is published, sessions still work: `vr-warm`
says nothing is prebuilt, and `vr-warm --build` (or the first `lake build`) builds RTB and
CompPoly from source.

1. Push the new pins to `main`, then run the `deps-cache` workflow (Actions tab, "Run workflow",
   or `gh api -X POST repos/juniper-here/verified-risch/actions/workflows/deps-cache.yml/dispatches
   -f ref=main`). It builds the modules we import (about 30 minutes on GitHub's runner) and
   publishes the asset; it does nothing if the asset for these pins already exists.
   By hand instead: `scripts/deps_cache.sh pack` then `scripts/deps_cache.sh publish`
   (needs `gh` with write access; Claude Code cloud sessions may not create releases).
2. If a pin was bumped and new imports were added at the same time, nothing else is needed:
   the asset is built from the imports on `main`.
3. Start a new cloud session: the setup script reruns when the environment's script or hosts
   change or after about two days; to force it, edit the environment (for example add a comment
   line to the setup script). Check `/var/log/vr-setup.log` says "pins match the cache".

Old assets can stay; each name is tied to one set of pins.
