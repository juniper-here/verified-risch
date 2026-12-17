#!/usr/bin/env bash
# Build, pack and publish the prebuilt RischTragerBronstein/CompPoly cache (see docs/DEPS_CACHE.md).
# Usage, from the repo root:
#   scripts/deps_cache.sh name      print the asset name for the current lean-toolchain + manifest
#   scripts/deps_cache.sh pack      build what we import from RTB/CompPoly, write /tmp/vr-deps/<name>
#   scripts/deps_cache.sh publish   upload /tmp/vr-deps/<name> to the `deps-cache` release
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
REPO=${VR_GH_REPO:-juniper-here/verified-risch}
TAG=${VR_RELEASE_TAG:-deps-cache}
lver=$(sed 's/.*://' lean-toolchain)
revs() { python3 -I -c '
import json
m = {p["name"]: p["rev"] for p in json.load(open("lake-manifest.json"))["packages"]}
print(m["mathlib"], m["RischTragerBronstein"], m["CompPoly"])'; }
read -r MATHLIB RTB CP < <(revs)
NAME="vr-deps_lean-${lver}_mathlib-${MATHLIB:0:7}_rtb-${RTB:0:7}_comppoly-${CP:0:7}.tar.gz"
OUT=/tmp/vr-deps/$NAME
dep_mods() {  # RTB/CompPoly modules that our sources import (lake checks their own imports)
  grep -rhoE '^import (RischTragerBronstein|CompPoly)[A-Za-z0-9_.]*' --include='*.lean' \
    VerifiedRisch AntiderivCheck VerifiedRisch.lean AntiderivCheck.lean scripts 2>/dev/null \
    | sed 's/^import //' | sort -u
}

case ${1:-} in
name) echo "$NAME" ;;
pack)
  lake exe cache get
  # The RTB/CompPoly modules we import (about 25 minutes from scratch). With FULL=1, first the
  # whole libraries too (several hours; RTB's Computable/HexpHexpComplete fails at 133e4b9 and
  # two example modules need more than 15 GB with 4 workers), so new imports are prebuilt as well.
  [ "${FULL:-0}" = 1 ] && { lake build RischTragerBronstein CompPoly || echo "some modules failed"; }
  lake build $(dep_mods)
  lake build --no-build $(dep_mods)
  for p in RischTragerBronstein CompPoly; do
    [ "$(git -C .lake/packages/$p rev-parse HEAD)" = "$(python3 -I -c "
import json; print({p['name']: p['rev'] for p in json.load(open('lake-manifest.json'))['packages']}['$p'])")" ] \
      || { echo "$p is not at its pinned revision"; exit 1; }
  done
  printf 'lean=%s\nmathlib=%s\nRischTragerBronstein=%s\nCompPoly=%s\nbuilt=%s\n' \
    "$lver" "$MATHLIB" "$RTB" "$CP" "$(date -u +%FT%TZ)" > .lake/packages/VR_DEPS_MANIFEST
  mkdir -p /tmp/vr-deps
  tar -C .lake/packages -czf "$OUT" VR_DEPS_MANIFEST RischTragerBronstein/.lake CompPoly/.lake
  ls -la "$OUT"; sha256sum "$OUT" ;;
publish)
  [ -s "$OUT" ] || { echo "no $OUT; run pack first"; exit 1; }
  id=$(gh api "repos/$REPO/releases/tags/$TAG" --jq .id 2>/dev/null) || id=
  if [ -z "$id" ]; then
    id=$(gh api -X POST "repos/$REPO/releases" -f tag_name="$TAG" -f target_commitish=main \
      -f name="Prebuilt dependency cache" -F prerelease=true -f make_latest=false \
      -f body="Prebuilt RischTragerBronstein and CompPoly build outputs for cloud sessions. See docs/DEPS_CACHE.md." \
      --jq .id)
  fi
  old=$(gh api "repos/$REPO/releases/$id/assets" --jq ".[] | select(.name==\"$NAME\") | .id")
  [ -z "$old" ] || { echo "asset $NAME already exists (id $old); nothing to do"; exit 0; }
  gh api -X POST -H "Content-Type: application/gzip" \
    "https://uploads.github.com/repos/$REPO/releases/$id/assets?name=$NAME" --input "$OUT" \
    --jq '.browser_download_url' ;;
*) sed -n 2,6p "$0"; exit 1 ;;
esac
