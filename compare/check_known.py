#!/usr/bin/env python3
"""Check every known antiderivative in node_tests.tsv by differentiation."""
import sys
from node_common import read_tests, P, check

bad = 0
for t in read_tests(sys.argv[1] if len(sys.argv) > 1 else "node_tests.tsv"):
    if not t["known"]:
        continue
    C = P(t["curve"]) if t["curve"] else None
    r, how = check(P(t["known"]), P(t["f"]), C)
    print(t["id"], t["node"], r, how)
    bad += r != "ok"
sys.exit(1 if bad else 0)
