#!/usr/bin/env python3
"""Check antiderivatives from the node tests with the Lean checker (VerifiedRisch.Check).

For every explicit test (no curve) with a known antiderivative and/or a FriCAS or SymPy answer,
translate F and f into `Expr` and write `check F f = true := by decide +kernel` into a Lean
file. Lean then reports which pairs the kernel accepted.

Usage: python3 compare/lean_check.py OUT.lean RESULTS.tsv
Then:  lake env lean OUT.lean   (this script runs it and writes the table)
"""
import json, os, re, subprocess, sys
from sympy import Add, Mul, Pow, Integer, Rational, Symbol, exp, log, E, sympify
from node_common import read_tests, P, x
from run_node_tests import fricas_to_sympy

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


class Unsupported(Exception):
    pass


def lean(e):
    """SymPy expression -> Lean `Expr` term (raises Unsupported outside the syntax)."""
    if e == x:
        return "var"
    if e is E:
        return "(exp (const 1))"
    if e.is_Rational:
        q = Rational(e)
        return "(const (%d/%d))" % (q.p, q.q) if q.q != 1 else "(const (%d))" % q.p
    if isinstance(e, Add):
        a = [lean(t) for t in e.args]
        out = a[0]
        for t in a[1:]:
            out = "(add %s %s)" % (out, t)
        return out
    if isinstance(e, Mul):
        num, den = [], []
        for t in e.args:
            b, ex = t.as_base_exp()
            if ex.is_Rational and ex < 0:
                den.append(b ** (-ex))
            else:
                num.append(t)
        n = [lean(t) for t in num] or ["(const (1))"]
        out = n[0]
        for t in n[1:]:
            out = "(mul %s %s)" % (out, t)
        if den:
            d = [lean(t) for t in den]
            dd = d[0]
            for t in d[1:]:
                dd = "(mul %s %s)" % (dd, t)
            out = "(div %s %s)" % (out, dd)
        return out
    if isinstance(e, Pow):
        b, ex = e.args
        if b is E:
            return "(exp %s)" % lean(ex)
        if not ex.is_Rational:
            raise Unsupported("power %s" % ex)
        q = Rational(ex)
        base = lean(b)
        if q < 0:
            return "(div (const (1)) %s)" % lean(b ** (-q))
        if q.q != 1:
            base = "(root %s %d)" % (base, q.q)
        return base if q.p == 1 else "(pow %s %d)" % (base, q.p)
    if isinstance(e, exp):
        return "(exp %s)" % lean(e.args[0])
    if isinstance(e, log):
        return "(log %s)" % lean(e.args[0])
    raise Unsupported(type(e).__name__)


def main(out_lean, out_tsv):
    out_lean = os.path.abspath(out_lean)
    tests = read_tests(os.path.join(HERE, "node_tests.tsv"))
    res = {json.loads(l)["id"]: json.loads(l)
           for l in open(os.path.join(HERE, "results", "node-tests.jsonl"))}
    rows, pairs = [], {}
    for t in tests:
        if t["curve"]:
            rows.append([t["id"], "-", "curve (implicit y): outside the syntax"])
            continue
        cands = []
        if t["known"]:
            cands.append(("known", t["known"]))
        r = res.get(t["id"], {})
        if r.get("fricas", {}).get("verdict") == "E":
            cands.append(("fricas", fricas_to_sympy(r["fricas"]["detail"])))
        if r.get("sympy", {}).get("verdict") == "E":
            cands.append(("sympy", r["sympy"]["detail"]))
        if not cands:
            rows.append([t["id"], "-", "no antiderivative to check"])
        for src, Fs in cands:
            try:
                f, F = lean(P(t["f"])), lean(P(Fs))
            except Unsupported as ex:
                rows.append([t["id"], src, "outside the syntax (%s)" % ex])
                continue
            except Exception as ex:
                rows.append([t["id"], src, "parse error"])
                continue
            name = "%s_%s" % (t["id"], src)
            pairs[name] = (Fs, F, f)
            rows.append([t["id"], src, name])
    # Pass 1 (interpreted, untrusted): does the check pass, and which point is a witness?
    cands = "[(2 : ℚ), 3/2, 3, 1/2, 5, 1/3, 7, 11/10]"
    ev = ["#eval IO.println (\"R %s \" ++ toString (check %s %s 12) ++ \" \" ++ "
          "toString ((%s.find? (witness %s %s)).map toString))" % (n, F, f, cands, F, f)
          for n, (_, F, f) in pairs.items()]
    out = run_lean(out_lean, "import VerifiedRisch.Check.Witness\nopen VerifiedRisch.Check Expr\nset_option maxRecDepth 100000\n\n"
                   + "\n".join(ev) + "\n")
    pre = {}
    for m in re.finditer(r"^R (\S+) (true|false) (none|\(some (\S+)\))$", out, re.M):
        pre[m.group(1)] = (m.group(2) == "true", m.group(4))
    # Pass 2 (kernel): the theorems.
    body = []
    for n, (Fs, F, f) in pairs.items():
        ok, x0 = pre.get(n, (False, None))
        if not ok:
            continue
        if x0:
            body.append("-- %s: F = %s\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 2000000 in\ntheorem %s :\n"
                        "    ∀ᶠ y in 𝓝 (((%s : ℚ)) : ℝ), HasDerivAt (fun z => eval %s z) (eval %s y) y :=\n"
                        "  hasDerivAt_near (fuel := 12) (by decide +kernel) (by decide +kernel)\n"
                        % (n, Fs, n, x0, F, f))
        else:
            body.append("-- %s: F = %s (no witness point found)\nset_option maxRecDepth 100000 in\n"
                        "theorem %s : check %s %s 12 = true := by decide +kernel\n" % (n, Fs, n, F, f))
    head = ("import VerifiedRisch.Check.Witness\n\n/-!\n# Node-test antiderivatives checked by the kernel\n\n"
            "Generated by `compare/lean_check.py`. Each `F` comes from the test list, FriCAS or SymPy,\n"
            "and `f` is the test integrand. Each theorem says `F′ = f` on a neighbourhood of the\n"
            "witness point (and, through `hasDerivAt_of_check`, wherever `F` and `f` are good).\n-/\n\n"
            "namespace VerifiedRisch.Check.NodeTests\nopen Expr Filter Topology\n\n")
    text = head + "".join(body) + "\nend VerifiedRisch.Check.NodeTests\n"
    out = run_lean(out_lean, text)
    lines = text.split("\n")
    failed = set()
    for m in re.finditer(r":(\d+):\d+: error", out):
        for k in range(int(m.group(1)) - 1, -1, -1):
            mm = re.match(r"theorem (\S+) :", lines[k])
            if mm:
                failed.add(mm.group(1)); break
    if failed:
        body = [b for b in body if re.search(r"theorem (\S+) :", b).group(1) not in failed]
        text = head + "".join(body) + "\nend VerifiedRisch.Check.NodeTests\n"
    open(out_lean, "w").write(text)
    with open(out_tsv, "w") as fh:
        fh.write("id\tsource\tresult\n")
        for tid, src, what in rows:
            if what in pairs:
                ok, x0 = pre.get(what, (False, None))
                if not ok or what in failed:
                    what = "not confirmed"
                elif x0:
                    what = "proved near x = %s" % x0
                else:
                    what = "proved, no witness point found"
            fh.write("%s\t%s\t%s\n" % (tid, src, what))
    print(open(out_tsv).read())


def run_lean(path, text):
    open(path, "w").write(text)
    p = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True, text=True)
    out = p.stdout + p.stderr
    if p.returncode != 0 and not re.search(r":\d+:\d+: error", out):
        sys.exit("lean failed: " + out[-2000:])
    return out


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
