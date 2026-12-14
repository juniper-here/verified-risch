#!/usr/bin/env python3
"""Run rtb, FriCAS and SymPy on node_tests.tsv and check every antiderivative returned.

Usage: run_node_tests.py RTB_BINARY FRICAS_BINARY OUT.jsonl [--timeout S] [--jobs J]

Verdicts: E antiderivative, N claimed not elementary (rtb: certified proof; FriCAS:
unevaluated integral or special functions; SymPy: NonElementaryIntegral), U no decision or
error, T timeout, X the tool cannot express the input (e.g. a curve that is not a radical,
for SymPy; a curve over a log or exp, for rtb's command line). For E answers from FriCAS and
SymPy, "check" is the result of differentiating the answer (node_common.check). rtb's
answers are certified by its theorems and are not re-checked here.
"""
import argparse, json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from node_common import read_tests, P, check
from run_rtb import parse_blocks, classify as rtb_classify
from run_cas import SYMPY_WORKER, _limit_mem

SPECIAL = ("erf", "Ei(", "Si(", "Ci(", "li(", "fresnel", "dilog", "polylog", "Gamma",
           "elliptic", "weierstrass", "besselJ", "lambertW", "meijerG", "hyper")

def rtb_input(t):
    if t["curve"] is None:
        return t["f"]
    if re.search(r"exp|log|sqrt|sin|cos", t["curve"] + t["f"]):
        return None
    return "%s where %s = 0" % (t["f"], t["curve"])

def run_rtb(binary, t, timeout):
    s = rtb_input(t)
    if s is None:
        return {"verdict": "X", "detail": "curve or integrand outside the 'where' syntax"}
    try:
        p = subprocess.run([binary, s], capture_output=True, text=True, timeout=timeout)
        b = parse_blocks(p.stdout)
        return rtb_classify(b[0]) if b else {"verdict": "U", "detail": (p.stdout + p.stderr)[-200:]}
    except subprocess.TimeoutExpired:
        return {"verdict": "T"}

def fricas_to_sympy(s):
    s = re.sub(r"rootOf\((?:[^()]|\([^()]*\))*\)", "y", s)
    s = re.sub(r"::AlgebraicNumber(\(\))?", "", s)
    s = s.replace("%e", "E").replace("%i", "I").replace("%pi", "pi")
    return s

def run_fricas(binary, t, timeout):
    pre = "y := rootOf(%s, y)\n" % t["curve"] if t["curve"] else ""
    cmd = pre + "unparse(integrate(%s, x)::InputForm)\n)quit\n" % t["f"]
    p = subprocess.Popen([binary, "-nosman"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, start_new_session=True)
    try:
        out, _ = p.communicate(cmd, timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, 9); p.communicate()
        return {"verdict": "T"}
    finally:
        try: os.killpg(p.pid, 9)
        except ProcessLookupError: pass
    if "Error" in out:
        return {"verdict": "U", "detail": " ".join(out[out.index("Error"):].split())[:200]}
    m = re.findall(r"\(\d+\)\s+\"([^\"]*)\"\s*Type: String", out, re.S)
    if not m:
        return {"verdict": "U", "detail": " ".join(out.split())[-200:]}
    body = "".join(m[-1].split())
    if "integral" in body:
        return {"verdict": "N", "detail": body[:300]}
    if any(k in body for k in SPECIAL):
        return {"verdict": "N", "special": True, "detail": body[:300]}
    r = {"verdict": "E", "detail": body[:300]}
    try:
        r["check"], r["how"] = check(P(fricas_to_sympy(body)), P(t["f"]), P(t["curve"]) if t["curve"] else None)
    except Exception as e:
        r["check"], r["how"] = "unchecked", repr(e)[:80]
    return r

def run_sympy(t, timeout):
    if t["curve"]:
        return {"verdict": "X", "detail": "SymPy has no algebraic functions given by a polynomial"}
    try:
        p = subprocess.run([sys.executable, "-I", "-c", SYMPY_WORKER], input=t["f"],
                           capture_output=True, text=True, timeout=timeout, preexec_fn=_limit_mem)
        lines = p.stdout.strip().splitlines()
        r = json.loads(lines[-1]) if lines else {"verdict": "U", "detail": p.stderr[-200:]}
    except subprocess.TimeoutExpired:
        return {"verdict": "T"}
    if r.get("verdict") == "E":
        try:
            r["check"], r["how"] = check(P(r["detail"]), P(t["f"]), None)
        except Exception as e:
            r["check"], r["how"] = "unchecked", repr(e)[:80]
    return r

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("rtb"); ap.add_argument("fricas"); ap.add_argument("out")
    ap.add_argument("--tests", default=os.path.join(os.path.dirname(__file__), "node_tests.tsv"))
    ap.add_argument("--timeout", type=float, default=300); ap.add_argument("--jobs", type=int, default=3)
    a = ap.parse_args()
    tests = read_tests(a.tests)
    def one(t):
        return {"id": t["id"], "node": t["node"], "expect": t["expect"],
                "rtb": run_rtb(a.rtb, t, a.timeout), "fricas": run_fricas(a.fricas, t, a.timeout),
                "sympy": run_sympy(t, a.timeout)}
    with open(a.out, "w") as fh, ThreadPoolExecutor(a.jobs) as ex:
        for r in ex.map(one, tests):
            fh.write(json.dumps(r, ensure_ascii=False) + "\n"); fh.flush()
            print(r["id"], r["node"], r["expect"], *(r[k]["verdict"] + ("/" + r[k].get("check", "") if r[k].get("check") else "") for k in ("rtb", "fricas", "sympy")), flush=True)

if __name__ == "__main__":
    main()
