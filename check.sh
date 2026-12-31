#!/usr/bin/env bash
# Build the library, refuse `sorry`/`admit`, and audit the axioms of every theorem.
# Usage: ./check.sh            (whole library)
set -uo pipefail
cd "$(dirname "$0")"
fail() { echo "FAIL: $*"; exit 1; }

echo "== sorry/admit scan"
if grep -rnwE 'sorry|admit' --include='*.lean' VerifiedRisch VerifiedRisch.lean AntiderivCheck AntiderivCheck.lean \
     | grep -vE ':[0-9]+:\s*(--|/-|\*)'; then
  fail "sorry or admit in source"
fi

echo "== build (errors and sorry warnings only)"
log=$(mktemp)
lake build > "$log" 2>&1; status=$?
grep -E "error|declaration uses 'sorry'" "$log" | head -60
[ "$status" = 0 ] || fail "lake build exited with $status"
grep -q "declaration uses 'sorry'" "$log" && fail "build reports sorry"

echo "== simplification with wrong, failing and hanging suggesters"
lake build AntiderivCheck.Simplify.Tests AntiderivCheck.RealForm.Bench > "$log" 2>&1 || { tail -n 40 "$log"; fail "tests do not build"; }
lake env lean --run AntiderivCheck/Simplify/Tests.lean || fail "simplification tests"

echo "== how scripts/integrate.py reads formulas"
python3 scripts/test_integrate.py || fail "reading of formulas"

echo "== code scan of our files (every file imported; implemented_by, extern, axiom, partial, unsafe)"
python3 scripts/dep_scan.py || fail "code scan"
echo "== dependency code used (partial, unsafe, opaque, implemented_by, extern, axiom)"
lake env lean scripts/DepCode.lean || fail "dependency code check"

echo "== axioms"
lake env lean scripts/PrintAxioms.lean > "$log" 2>&1; status=$?
sed -E 's/^[^ ]*:[0-9]+:[0-9]+: (info: )?//' "$log" | tail -n 400
[ "$status" = 0 ] || fail "disallowed axioms (or audit script error)"
echo "== open gaps (hypotheses still to prove; see scripts/open_gaps.txt)"
lake env lean scripts/OpenGaps.lean > "$log" 2>&1; status=$?
sed -E 's/^[^ ]*:[0-9]+:[0-9]+: (info: )?//' "$log" | tail -n 100
[ "$status" = 0 ] || fail "an open gap is not listed in scripts/open_gaps.txt (or script error)"
echo "== OK"
