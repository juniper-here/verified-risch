#!/usr/bin/env python3
"""Scan the dependency modules our library imports for code that the axiom audit cannot see.

`#print axioms` (scripts/PrintAxioms.lean) catches `sorry`, `native_decide` and extra axioms in
everything our theorems use, transitively. It cannot see `@[implemented_by]` or `@[extern]`, which
replace a definition's compiled code without changing what is proved, so `#eval` could disagree
with the theorems. This script follows the imports of VerifiedRisch/ and AntiderivCheck/ into the
pinned dependencies other than Mathlib and Batteries (RischTragerBronstein, CompPoly) and fails if
any imported file uses either attribute, or declares an axiom, outside comments.

It also fails on `partial` and `unsafe` definitions, in our own files as well as the imported
ones. Every other definition must pass Lean's termination check (structural or well-founded
recursion), so with these excluded every function halts on every input.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKGS = {"RischTragerBronstein": ".lake/packages/RischTragerBronstein",
        "CompPoly": ".lake/packages/CompPoly"}
BAD = re.compile(r"@\[\s*(implemented_by|extern)\b|^\s*(private\s+|protected\s+)?axiom\s"
                 r"|\bpartial\s+(def|instance|abbrev)\b|\bunsafe\s+(def|instance|abbrev)\b"
                 r"|^\s*(@\[[^\]]*\]\s*)?(private\s+|protected\s+|noncomputable\s+)*(partial|unsafe)\s")
IMPORT = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+(?:all\s+)?(\S+)")


def path_of(mod):
    top = mod.split(".")[0]
    if top in PKGS:
        return os.path.join(ROOT, PKGS[top], *mod.split(".")) + ".lean"
    if top in ("VerifiedRisch", "AntiderivCheck"):
        return os.path.join(ROOT, *mod.split(".")) + ".lean"
    return None  # Lean core, Batteries, Mathlib and their own dependencies


def strip_comments(src):
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return "\n".join(l.split("--")[0] for l in src.split("\n"))


def main():
    todo = ["VerifiedRisch", "AntiderivCheck"]
    for d in ("VerifiedRisch", "AntiderivCheck"):
        for dp, _, fs in os.walk(os.path.join(ROOT, d)):
            for f in fs:
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(dp, f), ROOT)[:-5]
                    todo.append(rel.replace(os.sep, "."))
    seen, deps, bad = set(), 0, []
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        p = path_of(mod)
        if not p or not os.path.exists(p):
            continue
        src = open(p, encoding="utf-8").read()
        for line in src.split("\n"):
            m = IMPORT.match(line)
            if m:
                todo.append(m.group(1))
        if mod.split(".")[0] in PKGS:
            deps += 1
        if mod.split(".")[0] in PKGS or mod.split(".")[0] in ("VerifiedRisch", "AntiderivCheck"):
            for i, line in enumerate(strip_comments(src).split("\n"), 1):
                if BAD.search(line):
                    bad.append(f"{os.path.relpath(p, ROOT)}:{i}: {line.strip()}")
    print(f"scanned {deps} imported dependency files")
    if bad:
        print("FAIL: implemented_by, extern, axiom, partial or unsafe in our code or a dependency:")
        print("\n".join(bad))
        sys.exit(1)


if __name__ == "__main__":
    main()
