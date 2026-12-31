#!/usr/bin/env python3
"""Run FriCAS, SymPy and Maxima on branch_tests.tsv and score every answer side by side.

Usage: run_branch_tests.py --check
       run_branch_tests.py OUT.jsonl [--timeout S] [--jobs J]

The branch points cut the real line into sides. An answer F is read with principal roots and
logs, and is right on a side if F' = f at three points of that side (40 digits). An answer that names no
condition claims every side. A Piecewise answer is scored as it stands.

Verdicts: E antiderivative, N left unevaluated, U error or question, T timeout. For E:
  score "all"  right on every side
        "some" right on some sides, wrong on others, without saying so
        "none" right on no side
"""
import argparse, json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
import mpmath
from sympy import lambdify, Rational, diff
from node_common import P, x
from run_node_tests import run_fricas, fricas_to_sympy
from run_cas import _limit_mem

HERE = os.path.dirname(os.path.abspath(__file__))

SYMPY = r'''
import sys
sys.path.insert(0, sys.argv[1])
from node_common import P, x
from sympy import integrate, Integral
r = integrate(P(sys.stdin.read()), x)
print("integral" if r.has(Integral) else r)
'''

def read(path):
    out = []
    for line in open(path, encoding="utf-8"):
        if line.strip() and not line.startswith("#"):
            tid, f, known, cuts, note = line.rstrip("\n").split("\t")
            out.append(dict(id=tid, f=f, known=known, curve=None, note=note,
                            cuts=[Rational(c) for c in cuts.split(",")]))
    return out

def sides(cuts):
    """Name and three sample points for each side."""
    k = [Rational(3, 11), Rational(8, 7), Rational(37, 13)]
    out = [("x < %s" % cuts[0], [cuts[0] - t for t in k])]
    out += [("%s < x < %s" % (a, b), [a + (b - a) * t for t in (Rational(2, 11), Rational(3, 7), Rational(9, 13))])
            for a, b in zip(cuts, cuts[1:])]
    return out + [("x > %s" % cuts[-1], [cuts[-1] + t for t in k])]

def score(F, t):
    """{side: is F' = f there}, F and f read with principal roots."""
    mpmath.mp.dps = 40
    Fl, fl = (lambdify(x, e, "mpmath") for e in (F, P(t["f"])))
    def right(p):
        p = mpmath.mpf(p.p) / p.q
        return abs(mpmath.diff(Fl, p) - fl(p)) < 1e-15
    return {name: all(right(p) for p in pts) for name, pts in sides(t["cuts"])}

def judge(r, t, to_sympy):
    if r["verdict"] != "E":
        return r
    try:
        r["sides"] = score(P(to_sympy(r["detail"])), t)
        good = sum(r["sides"].values())
        r["score"] = "all" if good == len(r["sides"]) else "some" if good else "none"
    except Exception as e:
        r["score"], r["how"] = "unchecked", repr(e)[:80]
    r.pop("check", None); r.pop("how", None) if r["score"] != "unchecked" else None
    return r

def call(cmd, inp, timeout, **kw):
    try:
        return subprocess.run(cmd, input=inp, capture_output=True, text=True, timeout=timeout, **kw)
    except subprocess.TimeoutExpired:
        return None

def fricas(t, timeout):
    r = run_fricas("fricas", dict(t, f=re.sub(r"\bI\b", "%i", t["f"])), timeout)
    return judge(r, t, fricas_to_sympy)

def sympy(t, timeout):
    p = call([sys.executable, "-I", "-c", SYMPY, HERE], t["f"], timeout, preexec_fn=_limit_mem)
    if p is None:
        return {"verdict": "T"}
    s = p.stdout.strip()
    if not s:
        return {"verdict": "U", "detail": p.stderr[-200:]}
    return {"verdict": "N"} if s == "integral" else judge({"verdict": "E", "detail": s}, t, str)

def maxima(t, timeout):
    f = re.sub(r"\bI\b", "%i", t["f"])
    p = call(["maxima", "--very-quiet"], "display2d:false$ linel:10000$ string(integrate(%s,x));\n" % f, timeout)
    if p is None:
        return {"verdict": "T"}
    s = p.stdout.strip()
    if "?" in s or not s or "rror" in s:
        return {"verdict": "U", "detail": s[:200]}
    s = s.splitlines()[-1].strip().strip('"')
    if "integrate" in s:
        return {"verdict": "N", "detail": s}
    return judge({"verdict": "E", "detail": s}, t,
                 lambda s: re.sub(r"%(\w+)", lambda m: {"i": "I", "e": "E"}.get(m[1], m[1]), s))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out", nargs="?"); ap.add_argument("--check", action="store_true")
    ap.add_argument("--timeout", type=float, default=120); ap.add_argument("--jobs", type=int, default=3)
    a = ap.parse_args()
    tests = read(os.path.join(HERE, "branch_tests.tsv"))
    if a.check:
        for t in tests:
            print(t["id"], score(P(t["known"]), t))
        return
    def one(t):
        return dict(id=t["id"], integrand=t["f"], **{n: g(t, a.timeout) for n, g in
                    (("fricas", fricas), ("sympy", sympy), ("maxima", maxima))})
    with open(a.out, "w") as fh, ThreadPoolExecutor(a.jobs) as ex:
        for r in ex.map(one, tests):
            fh.write(json.dumps(r) + "\n"); fh.flush()
            print(r["id"], r["integrand"], *("%s:%s/%s" % (k, r[k]["verdict"], r[k].get("score", "")) for k in ("fricas", "sympy", "maxima")), flush=True)

if __name__ == "__main__":
    main()
