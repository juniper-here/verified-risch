#!/usr/bin/env python3
"""Run SymPy's Risch path and FriCAS on a list of `E | formula` / `N | formula` lines.

Usage: run_cas.py INPUT OUTPUT.jsonl [--only sympy|fricas] [--timeout S] [--jobs J]

Each result line: {"i", "expect", "formula", "sympy": {...}, "fricas": {...}}
with "verdict" in E (antiderivative found), N (claimed not elementary),
U (unsupported / error), T (timeout), P (parse failure).
The verdicts are claims of the CAS, not proofs.
"""
import json, re, subprocess, sys, argparse, resource, os
from concurrent.futures import ProcessPoolExecutor

SYMPY_WORKER = r'''
import sys, json
from sympy import Symbol, sqrt, exp, log, sin, cos, tan, asin, acos, atan, sinh, cosh, tanh, asinh, acosh, atanh, Rational, root as sroot
from sympy.parsing.sympy_parser import parse_expr, standard_transformations, implicit_multiplication_application, convert_xor
from sympy.integrals.risch import risch_integrate, NonElementaryIntegral
x = Symbol("x")
def cbrt(a): return a**Rational(1, 3)
def root(a, n): return a**(Rational(1, 1)/n)
ns = dict(x=x, sqrt=sqrt, exp=exp, log=log, sin=sin, cos=cos, tan=tan, asin=asin, acos=acos,
          atan=atan, sinh=sinh, cosh=cosh, tanh=tanh, asinh=asinh, acosh=acosh, atanh=atanh,
          cbrt=cbrt, root=root, Rational=Rational)
tr = standard_transformations + (implicit_multiplication_application, convert_xor)
src = sys.stdin.read()
try:
    f = parse_expr(src, local_dict=ns, transformations=tr)
except Exception as e:
    print(json.dumps({"verdict": "P", "detail": repr(e)[:200]})); sys.exit()
out = {"parsed": str(f)}
try:
    r = risch_integrate(f, x)
    if isinstance(r, NonElementaryIntegral) or r.has(NonElementaryIntegral):
        out.update(verdict="N", detail=str(r)[:300])
    else:
        out.update(verdict="E", detail=str(r)[:300])
except NotImplementedError as e:
    out.update(verdict="U", detail=("NotImplementedError: " + str(e))[:200])
except Exception as e:
    out.update(verdict="U", detail=repr(e)[:200])
print(json.dumps(out))
'''

def _limit_mem():
    resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))

def run_sympy(formula, timeout):
    try:
        p = subprocess.run([sys.executable, "-I", "-c", SYMPY_WORKER], input=formula,
                           capture_output=True, text=True, timeout=timeout,
                           preexec_fn=_limit_mem)
        line = p.stdout.strip().splitlines()
        return json.loads(line[-1]) if line else {"verdict": "U", "detail": p.stderr[-200:]}
    except subprocess.TimeoutExpired:
        return {"verdict": "T"}

def to_fricas(parsed):
    # parsed is SymPy's str(); FriCAS uses ^ and the same function names
    s = parsed.replace("**", "^")
    s = re.sub(r"\bI\b", "%i", s)
    s = re.sub(r"\bE\b", "%e", s)
    s = re.sub(r"\bpi\b", "%pi", s)
    return s

def run_fricas(parsed, timeout):
    if parsed is None:
        return {"verdict": "P"}
    cmd = "unparse(integrate(%s, x)::InputForm)\n)quit\n" % to_fricas(parsed)
    p = subprocess.Popen(["fricas", "-nosman"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, start_new_session=True)
    try:
        out, _ = p.communicate(cmd, timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, 9)
        p.communicate()
        return {"verdict": "T"}
    finally:
        try:
            os.killpg(p.pid, 9)
        except ProcessLookupError:
            pass
    SPECIAL = ("erf", "erfi", "Ei(", "Si(", "Ci(", "Shi(", "Chi(", "li(", "fresnel", "dilog",
               "polylog", "Gamma", "elliptic", "lambertW", "besselJ", "airy", "weierstrass",
               "meijerG", "hypergeometric", "Gamma(", "digamma")
    if "Error" in out:
        err = out[out.index("Error"):]
        return {"verdict": "U", "detail": " ".join(err.split())[:200]}
    m = re.search(r"\(1\)\s*\"(.*?)\"\s*Type:", out, re.S)
    if not m:
        return {"verdict": "U", "detail": " ".join(out.split())[-200:]}
    body = "".join(m.group(1).split())
    if "integral" in body:
        return {"verdict": "N", "detail": body[:300]}
    if any(k in body for k in SPECIAL):
        return {"verdict": "N", "special": True, "detail": body[:300]}
    return {"verdict": "E", "detail": body[:300]}

def work(args):
    i, expect, formula, only, timeout = args
    rec = {"i": i, "expect": expect, "formula": formula}
    if only in (None, "sympy", "fricas"):
        sp = run_sympy(formula, timeout)
        if only != "fricas":
            rec["sympy"] = sp
        if only != "sympy":
            rec["fricas"] = run_fricas(sp.get("parsed"), timeout)
    return rec

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("input"); ap.add_argument("output")
    ap.add_argument("--only"); ap.add_argument("--timeout", type=float, default=30)
    ap.add_argument("--jobs", type=int, default=2)
    a = ap.parse_args()
    items = []
    for line in open(a.input, encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#") or "|" not in line:
            continue
        expect, formula = [s.strip() for s in line.split("|", 1)]
        items.append((len(items), expect, formula, a.only, a.timeout))
    done = set()
    if os.path.exists(a.output):
        for line in open(a.output):
            try:
                done.add(json.loads(line)["i"])
            except Exception:
                pass
    items = [it for it in items if it[0] not in done]
    with open(a.output, "a") as out, ProcessPoolExecutor(a.jobs) as ex:
        for rec in ex.map(work, items):
            out.write(json.dumps(rec) + "\n"); out.flush()

if __name__ == "__main__":
    main()
