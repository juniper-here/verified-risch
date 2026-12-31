#!/usr/bin/env python3
"""Scan our own source files for code that the axiom audit cannot see.

`#print axioms` (scripts/PrintAxioms.lean) catches `sorry`, `native_decide` and extra axioms in
everything our theorems use, transitively. It cannot see `@[implemented_by]` or `@[extern]`, which
replace a definition's compiled code without changing what is proved, so `#eval` could disagree
with the theorems. This script fails if any file under VerifiedRisch/ or AntiderivCheck/ uses either
attribute, declares an axiom, or declares a `partial` or `unsafe` definition, outside comments.
Every other definition must pass Lean's termination check (structural or well-founded recursion),
so with these excluded every function halts on every input.

The pinned dependencies (RischTragerBronstein, CompPoly) are checked declaration by declaration
by scripts/DepCode.lean: everything our declarations use from them, transitively, must be free of
the same things. A dependency file may contain such code as long as we never use it; this script
only counts the dependency files that our imports reach.

It also fails if a file under VerifiedRisch/ or AntiderivCheck/ is not reached from the modules that
the audits import (CHECKED below) or from a test program that check.sh builds (PROGRAMS), since
nothing would then check it.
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


CHECKED = ["VerifiedRisch", "VerifiedRisch.Examples", "AntiderivCheck"]  # as in PrintAxioms.lean, OpenGaps.lean
# Test programs without theorems; check.sh builds them.
PROGRAMS = ["AntiderivCheck.Simplify.Tests", "AntiderivCheck.RealForm.Bench"]


def imports(src):
    return [m.group(1) for m in map(IMPORT.match, src.split("\n")) if m]


def reached(roots):
    """Our modules imported from the roots, directly or not."""
    todo, seen = list(roots), set()
    while todo:
        mod = todo.pop()
        if mod in seen or mod.split(".")[0] in PKGS:
            continue
        p = path_of(mod)
        if p and os.path.exists(p):
            seen.add(mod)
            todo += imports(open(p, encoding="utf-8").read())
    return seen


def main():
    todo = ["VerifiedRisch", "AntiderivCheck"]
    for d in ("VerifiedRisch", "AntiderivCheck"):
        for dp, _, fs in os.walk(os.path.join(ROOT, d)):
            for f in fs:
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(dp, f), ROOT)[:-5]
                    todo.append(rel.replace(os.sep, "."))
    unseen = sorted(set(todo) - reached(CHECKED + PROGRAMS))
    if unseen:
        print("FAIL: not imported, so not checked (import them in VerifiedRisch/Examples.lean or VerifiedRisch.lean):")
        print("\n".join(unseen))
        sys.exit(1)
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
        todo += imports(src)
        if mod.split(".")[0] in PKGS:
            deps += 1
        if mod.split(".")[0] in ("VerifiedRisch", "AntiderivCheck"):
            for i, line in enumerate(strip_comments(src).split("\n"), 1):
                if BAD.search(line):
                    bad.append(f"{os.path.relpath(p, ROOT)}:{i}: {line.strip()}")
    print(f"scanned {deps} imported dependency files")
    if bad:
        print("FAIL: implemented_by, extern, axiom, partial or unsafe in our code:")
        print("\n".join(bad))
        sys.exit(1)


if __name__ == "__main__":
    main()
