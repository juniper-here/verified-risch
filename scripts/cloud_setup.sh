#!/bin/bash
# verified-risch: environment setup script for Claude Code cloud sessions (runs as root).
#
# Gives a new session Lean (from lean-toolchain), Mathlib's build cache, and prebuilt
# RischTragerBronstein (RTB) and CompPoly, so `lake build` only has our own files left to build.
# The prebuilt RTB/CompPoly build comes from the `deps-cache` release on juniper-here/verified-risch;
# docs/DEPS_CACHE.md in the repo says how to rebuild and republish it.
#
# Everything is prepared in a warm tree at $VR_WARM (default /opt/vr-warm/verified-risch, a clone
# of main). The session's own clone gets it through `vr-warm` (installed by this script), which
# links the warm .lake/packages into the clone. A SessionStart hook and ~/.claude/CLAUDE.md
# (both written below) run / mention `vr-warm`.
#
# Must finish within about five minutes so that the environment snapshot is cached; it does
# not build RTB itself. If no prebuilt cache matches the pinned revisions, `vr-warm` says so and
# `vr-warm --build` (or the first `lake build`) builds RTB and CompPoly (about 25 minutes).
# Always exits 0, so a failed step never blocks a session; the log is /var/log/vr-setup.log.

export HOME=${HOME:-/root}
VR_BASE=${VR_BASE:-/opt/vr-warm}      # warm tree, cache tarball and STATUS live here
VR_WARM=$VR_BASE/verified-risch
VR_BIN=${VR_BIN:-/usr/local/bin}
VR_REPO=${VR_REPO:-https://github.com/juniper-here/verified-risch}
VR_BRANCH=${VR_BRANCH:-main}
VR_RELEASE_TAG=${VR_RELEASE_TAG:-deps-cache}
LOG=${VR_LOG:-/var/log/vr-setup.log}
mkdir -p "$(dirname "$LOG")"
exec > >(tee -a "$LOG") 2>&1
T0=$(date +%s)
say() { echo "[vr-setup +$(( $(date +%s) - T0 ))s] $*"; }
export PATH=$HOME/.elan/bin:$PATH
dep_mods() {  # RTB/CompPoly modules that our sources import (lake checks their own imports)
  grep -rhoE '^import (RischTragerBronstein|CompPoly)[A-Za-z0-9_.]*' --include='*.lean' \
    VerifiedRisch AntiderivCheck VerifiedRisch.lean AntiderivCheck.lean scripts 2>/dev/null \
    | sed 's/^import //' | sort -u
}

main() {
  say "start"
  # 1. Warm clone of the repository (public; gives the pinned toolchain and manifest).
  if [ ! -d "$VR_WARM/.git" ]; then
    mkdir -p "$(dirname "$VR_WARM")"
    git clone -q --depth 1 -b "$VR_BRANCH" "$VR_REPO" "$VR_WARM" || { say "clone failed"; return; }
  fi
  cd "$VR_WARM" || return
  local tc lver
  tc=$(cat lean-toolchain)               # e.g. leanprover/lean4:v4.34.0
  lver=${tc##*:}                         # v4.34.0
  say "toolchain $tc"

  # 2. elan + Lean (from GitHub releases; release.lean-lang.org is not needed), in the background.
  (
    if ! command -v elan >/dev/null; then
      curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh \
        && sh /tmp/elan-init.sh -y --default-toolchain none >/dev/null
    fi
    if ! elan toolchain list 2>/dev/null | grep -q "$lver"; then
      local d=/opt/lean-$lver
      mkdir -p "$d" && cd "$d" || exit 1
      curl -sSfL -o lean.tar.zst \
        "https://github.com/leanprover/lean4/releases/download/$lver/lean-${lver#v}-linux.tar.zst" || exit 1
      python3 -c 'import zstandard' 2>/dev/null || pip install -q zstandard 2>/dev/null \
        || pip install -q --break-system-packages zstandard
      python3 -I -c "import zstandard,tarfile; f=open('lean.tar.zst','rb'); \
tarfile.open(fileobj=zstandard.ZstdDecompressor().stream_reader(f),mode='r|').extractall('x')" || exit 1
      rm -f lean.tar.zst
      elan toolchain link "$tc" "$d/x/lean-${lver#v}-linux"
    fi
    elan default "$tc" >/dev/null 2>&1
  ) & local lean_pid=$!

  # 3. The prebuilt RTB/CompPoly cache for exactly these pins, in the background.
  local name
  name=$(python3 -I - "$lver" <<'EOF'
import json, sys
m = {p["name"]: p["rev"] for p in json.load(open("lake-manifest.json"))["packages"]}
print(f"vr-deps_lean-{sys.argv[1]}_mathlib-{m['mathlib'][:7]}"
      f"_rtb-{m['RischTragerBronstein'][:7]}_comppoly-{m['CompPoly'][:7]}.tar.gz")
EOF
)
  say "cache asset $name"
  local tgz=$VR_BASE/$name
  ( if [ ! -s "$tgz" ]; then
      curl -sSfL -o "$tgz.part" "$VR_REPO/releases/download/$VR_RELEASE_TAG/$name" \
        && mv "$tgz.part" "$tgz"
    fi ) &
  local dl_pid=$!

  # 3b. Shallow clones of the pinned dependencies, in parallel (lake would clone full histories).
  python3 -I -c '
import json
for p in json.load(open("lake-manifest.json"))["packages"]:
    print(p["name"], p["url"], p["rev"])' | { while read -r n u r; do
    d=.lake/packages/$n
    [ "$(git -C "$d" rev-parse HEAD 2>/dev/null)" = "$r" ] && continue
    ( rm -rf "$d" && mkdir -p "$d" && cd "$d" && git init -q && git remote add origin "$u" \
        && git fetch -q --depth 1 origin "$r" && git checkout -q --detach FETCH_HEAD \
        || { cd / && rm -rf "${VR_WARM:?}/$d"; } ) &
  done; wait; }
  say "dependency clones done"

  wait $lean_pid || say "Lean install failed"
  say "Lean: $(lean --version 2>&1 | head -1)"

  # 4. Clone the dependencies at the pinned revisions and fetch Mathlib's cache.
  lake exe cache get > /tmp/vr-cache-get.log 2>&1 || say "cache get failed (see /tmp/vr-cache-get.log)"
  tail -1 /tmp/vr-cache-get.log | tr '\r' '\n' | tail -1
  say "Mathlib cache done"

  # 5. Unpack the RTB/CompPoly build, after checking the pinned revisions.
  if wait $dl_pid && [ -s "$tgz" ]; then
    tar -xzf "$tgz" -C .lake/packages && say "unpacked $name"
    if python3 -I - <<'EOF'
import json, subprocess, sys
m = {p["name"]: p["rev"] for p in json.load(open("lake-manifest.json"))["packages"]}
want = {l.split("=")[0]: l.split("=")[1] for l in
        open(".lake/packages/VR_DEPS_MANIFEST").read().split() if "=" in l}
ok = all(want.get(k) == m[k] for k in ("mathlib", "RischTragerBronstein", "CompPoly"))
for k in ("RischTragerBronstein", "CompPoly"):
    head = subprocess.run(["git", "-C", f".lake/packages/{k}", "rev-parse", "HEAD"],
                          capture_output=True, text=True).stdout.strip()
    ok = ok and head == m[k]
sys.exit(0 if ok else 1)
EOF
    then say "pins match the cache"
    else say "pins do NOT match the cache; RTB/CompPoly will be rebuilt"; fi
  else
    say "no prebuilt cache for these pins; run 'vr-warm --build' (about 25 min)"
  fi
  # Cheap check (no building): is anything we import from RTB/CompPoly left to build?
  if lake build --no-build $(dep_mods) >/tmp/vr-nobuild.log 2>&1; then
    say "the RTB and CompPoly modules we import are built"; echo ready > "$VR_BASE/STATUS"
  else
    say "RTB/CompPoly still need building"; echo needs-build > "$VR_BASE/STATUS"
  fi
}

install_helpers() {
  # vr-warm: link the warm packages into the session's clone (instant), optionally build.
  cat > "$VR_BIN/vr-warm" <<'EOS'
#!/bin/bash
# Usage: vr-warm [--build] [--quiet] [repo-dir]
# Links /opt/vr-warm/verified-risch/.lake/packages into the clone (default: $CLAUDE_PROJECT_DIR,
# the git top level of the current directory, or /home/user/verified-risch). Safe to run again.
export PATH=$HOME/.elan/bin:$PATH
build=0; quiet=0; dir=
dep_mods() {  # RTB/CompPoly modules that our sources import (lake checks their own imports)
  grep -rhoE '^import (RischTragerBronstein|CompPoly)[A-Za-z0-9_.]*' --include='*.lean' \
    VerifiedRisch AntiderivCheck VerifiedRisch.lean AntiderivCheck.lean scripts 2>/dev/null \
    | sed 's/^import //' | sort -u
}
for a in "$@"; do case $a in --build) build=1;; --quiet) quiet=1;; *) dir=$a;; esac; done
B=@VR_BASE@
W=$B/verified-risch
if [ -z "$dir" ]; then
  for c in "$CLAUDE_PROJECT_DIR" "$(git rev-parse --show-toplevel 2>/dev/null)" \
           /home/user/verified-risch /home/claude/verified-risch; do
    [ -n "$c" ] && [ -f "$c/lakefile.toml" ] && grep -q VerifiedRisch "$c/lakefile.toml" && { dir=$c; break; }
  done
fi
[ -n "$dir" ] || { echo "vr-warm: no verified-risch clone found; pass its path"; exit 0; }
cd "$dir" || exit 0
if [ "$(realpath "$dir")" != "$(realpath "$W")" ] && [ -d "$W/.lake/packages" ]; then
  mkdir -p .lake
  if [ ! -e .lake/packages ]; then
    ln -s "$W/.lake/packages" .lake/packages
  fi
fi
st=$(cat "$B/STATUS" 2>/dev/null)
if lake build --no-build $(dep_mods) >/dev/null 2>&1; then
  [ $quiet = 1 ] || echo "vr-warm: $dir is ready (Lean, Mathlib cache, RTB and CompPoly built)"
elif [ $build = 1 ]; then
  echo "vr-warm: building the RTB and CompPoly modules we import (about 25 minutes)"
  lake build $(dep_mods) 2>&1 | grep -E 'error|Build completed' | tail -5
else
  echo "vr-warm: RTB/CompPoly not prebuilt for these pins (setup said: ${st:-unknown})."
  echo "vr-warm: run 'vr-warm --build' or just 'lake build' (about 25 minutes)."
fi
exit 0
EOS
  sed -i "s|@VR_BASE@|$VR_BASE|" "$VR_BIN/vr-warm"
  chmod +x "$VR_BIN/vr-warm"

  # Tell new sessions about it, and link automatically at session start.
  mkdir -p "$HOME/.claude"
  cat > "$HOME/.claude/CLAUDE.md" <<'EOS'
# verified-risch environment
- Lean, Mathlib's build cache and prebuilt RischTragerBronstein/CompPoly are installed by the
  environment's setup script (log: /var/log/vr-setup.log). Run `vr-warm` once in the repo before
  building: it links the prebuilt dependencies into the clone and says whether anything is left
  to build. Then `export PATH=$HOME/.elan/bin:$PATH` and build as usual.
EOS
  python3 -I - "$HOME/.claude/settings.json" "$VR_BIN/vr-warm" <<'EOF'
import json, os, sys
p = sys.argv[1]
s = json.load(open(p)) if os.path.exists(p) else {}
hook = {"type": "command", "command": sys.argv[2] + " --quiet || true", "timeout": 60}
ss = s.setdefault("hooks", {}).setdefault("SessionStart", [])
if not any(h.get("command", "").startswith(sys.argv[2])
           for e in ss for h in e.get("hooks", [])):
    ss.append({"matcher": "startup|resume", "hooks": [hook]})
json.dump(s, open(p, "w"), indent=2)
EOF
  grep -q '.elan/bin' "$HOME/.bashrc" 2>/dev/null || echo 'export PATH=$HOME/.elan/bin:$PATH' >> "$HOME/.bashrc"
}

main
cd /
install_helpers
# Link into the session's clone now too, if it is already there.
"$VR_BIN/vr-warm" --quiet
say "done"
exit 0
