#!/usr/bin/env python3
"""Turn Rubi's Mathematica-syntax test files into `E | formula` lines for rtb, SymPy and FriCAS.

Usage: rubi_extract.py OUT.txt OUT.meta.jsonl FILE.m [FILE.m ...]

Each Rubi problem is {integrand, var, steps, optimal antiderivative, ...}.
- The integration variable is renamed to x; every other symbol is replaced by a small
  integer (2, 3, 5, 7, 11, ... by sorted name), so the integrand is a concrete function of x.
- Problems whose integrand uses anything outside x, rationals, + - * /, powers, exp, log,
  sqrt, trig, inverse trig and hyperbolic functions are skipped (pi, E, I, Abs, special
  functions, ...), since rtb's input language is limited to these.
- Label: E if Rubi's optimal antiderivative (after the same substitution) is elementary,
  N if it uses special functions or is left unintegrated. N is only Rubi's form of the answer,
  not a proof of non-elementarity.
"""
import json, sys, signal
from sympy import Symbol, Integer, Function, Integral, Pow, Rational
from sympy.parsing.mathematica import parse_mathematica
import sympy

ELEM = {sympy.exp, sympy.log, sympy.sin, sympy.cos, sympy.tan, sympy.cot, sympy.sec, sympy.csc,
        sympy.asin, sympy.acos, sympy.atan, sympy.acot, sympy.sinh, sympy.cosh, sympy.tanh,
        sympy.coth, sympy.asinh, sympy.acosh, sympy.atanh, sympy.acot, sympy.asec, sympy.acsc}
INPUT_OK = {sympy.exp, sympy.log, sympy.sin, sympy.cos, sympy.tan, sympy.asin, sympy.acos,
            sympy.atan, sympy.sinh, sympy.cosh, sympy.tanh, sympy.asinh, sympy.acosh, sympy.atanh}
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

def split_top(s):
    out, depth, cur = [], 0, []
    for ch in s:
        if ch in "[({":
            depth += 1
        elif ch in "])}":
            depth -= 1
        if ch == "," and depth == 0:
            out.append("".join(cur)); cur = []
        else:
            cur.append(ch)
    out.append("".join(cur))
    return [p.strip() for p in out]

def funcs(e):
    return {a.func for a in e.atoms(Function)} | ({Integral} if e.has(Integral) else set())

def ok_input(e):
    if e.has(sympy.pi, sympy.E, sympy.I, sympy.zoo, sympy.nan, sympy.oo):
        return False
    return all(f in INPUT_OK for f in funcs(e))

def to_rtb(e):
    return str(e).replace("**", "^")

class TO(Exception):
    pass

def handler(*_):
    raise TO()

def main():
    out_txt, out_meta, files = sys.argv[1], sys.argv[2], sys.argv[3:]
    x = Symbol("x")
    n_all = n_kept = 0
    signal.signal(signal.SIGALRM, handler)
    with open(out_txt, "w") as ft, open(out_meta, "w") as fm:
        for path in files:
            for ln, line in enumerate(open(path, encoding="utf-8"), 1):
                line = line.strip()
                if not (line.startswith("{") and line.endswith("}")):
                    continue
                n_all += 1
                parts = split_top(line[1:-1])
                if len(parts) < 4:
                    continue
                signal.alarm(5)
                try:
                    f = parse_mathematica(parts[0])
                    v = parse_mathematica(parts[1])
                    res = parse_mathematica(parts[3])
                    if not isinstance(v, Symbol):
                        continue
                    syms = sorted((f.free_symbols | res.free_symbols) - {v}, key=str)
                    sub = {v: x}
                    sub.update({s: Integer(PRIMES[k % len(PRIMES)]) for k, s in enumerate(syms)})
                    f2 = f.subs(sub)
                    res2 = res.subs(sub)
                    if not f2.has(x) or not ok_input(f2):
                        continue
                    special = not all(g in ELEM for g in funcs(res2)) or res2.has(sympy.pi, sympy.I) and False
                    label = "N" if special else "E"
                    s = to_rtb(f2)
                except (TO, Exception):
                    continue
                finally:
                    signal.alarm(0)
                n_kept += 1
                ft.write("%s | %s\n" % (label, s))
                fm.write(json.dumps({"file": path.split("/")[-1], "line": ln, "label": label,
                                     "params": {str(k): int(val) for k, val in sub.items() if k != v},
                                     "rubi_integrand": parts[0][:300], "rubi_result": parts[3][:300]}) + "\n")
    print("problems %d, kept %d" % (n_all, n_kept), file=sys.stderr)

if __name__ == "__main__":
    main()
