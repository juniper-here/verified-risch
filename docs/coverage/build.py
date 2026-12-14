#!/usr/bin/env python3
"""Build index.html from template.html, tree-data.js and the node test results.

Usage: python3 docs/coverage/build.py   (from the repository root)
"""
import json, os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
TSV = os.path.join(ROOT, "compare", "node_tests.tsv")
RES = os.path.join(ROOT, "compare", "results", "node-tests.jsonl")


def read_tests():
    out = []
    for line in open(TSV, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        f = line.rstrip("\n").split("\t") + [""] * 7
        out.append(dict(id=f[0], node=f[1], expect=f[2], f=f[3], curve=f[4], note=f[6]))
    return out


def cell(tool, r, expect):
    """Return [tone, text, hover] for one tool's answer."""
    v = r["verdict"]
    if tool == "rtb":
        if v in "EN" and r.get("cert"):
            text, hover = v + ", certified", " ".join(r["cert"])
        elif v == "X":
            text, hover = "no input", "rtb's command line cannot take this integrand"
        else:
            text, hover = v, r.get("detail", "")
    else:
        if v == "E":
            ok = r.get("check") == "ok"
            text = "E, checked" if ok else "E, " + str(r.get("check"))
            hover = r.get("detail", "")
            if not ok:
                return ["bad", text, hover]
        elif v == "N":
            text, hover = "N", "claims not elementary (no certificate): " + r.get("detail", "")
        elif v == "U":
            text, hover = "gave up", r.get("detail", "")
        elif v == "X":
            text, hover = "can't state", "SymPy cannot express an implicit algebraic function"
        else:
            text, hover = v, r.get("detail", "")
    if v in "EN":
        tone = "good" if expect in ("?", v) else "bad"
    else:
        tone = "none"
    return [tone, text, hover[:400]]


def main():
    tests = read_tests()
    res = {}
    for line in open(RES, encoding="utf-8"):
        r = json.loads(line)
        res[r["id"]] = r
    by = {}
    for t in tests:
        r = res.get(t["id"])
        if not r:
            continue
        row = {k: t[k] for k in ("id", "expect", "f", "curve", "note")}
        for tool in ("rtb", "fricas", "sympy"):
            row[tool] = cell(tool, r[tool], t["expect"])
        by.setdefault(t["node"], []).append(row)
    tpl = open(os.path.join(HERE, "template.html"), encoding="utf-8").read()
    tree = open(os.path.join(HERE, "tree-data.js"), encoding="utf-8").read()
    js = "const TESTS = " + json.dumps(by, ensure_ascii=False) + ";"
    html = tpl.replace("/*TREE*/", tree).replace("/*TESTS*/", js)
    open(os.path.join(HERE, "index.html"), "w", encoding="utf-8").write(html)
    print(len(tests), "tests on", len(by), "nodes")


if __name__ == "__main__":
    main()
