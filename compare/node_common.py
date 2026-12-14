"""Shared helpers for node_tests.tsv: reading the tests and checking antiderivatives."""
import mpmath
from sympy import Symbol, diff, together, fraction, rem, Poly, lambdify, simplify, sympify, sqrt
from sympy.parsing.sympy_parser import parse_expr, standard_transformations, convert_xor

x, y = Symbol("x"), Symbol("y")
TR = standard_transformations + (convert_xor,)
NS = {"x": x, "y": y}

def read_tests(path):
    out = []
    for line in open(path, encoding="utf-8"):
        if not line.strip() or line.startswith("#"):
            continue
        tid, node, expect, f, curve, known, note = line.rstrip("\n").split("\t")
        out.append(dict(id=tid, node=node, expect=expect, f=f, curve=curve or None,
                        known=known or None, note=note))
    return out

def P(s):
    return parse_expr(s, local_dict=dict(NS), transformations=TR)

def total_diff(F, C):
    """d/dx of F(x, y) with y defined by C(x, y) = 0."""
    if C is None:
        return diff(F, x)
    return diff(F, x) - diff(F, y) * diff(C, x) / diff(C, y)

def check_symbolic(F, f, C):
    e = together(total_diff(F, C) - f)
    if C is None:
        return simplify(e) == 0
    num, _ = fraction(e)
    try:
        return rem(Poly(num, y), Poly(C, y)).is_zero
    except Exception:
        return None

def ys_at(C, x0):
    """The real roots y of C(x0, y) = 0."""
    p = Poly(C.subs(x, x0), y)
    return [r.real for r in mpmath.polyroots([mpmath.mpf(str(c.evalf(40))) for c in p.all_coeffs()],
                                              maxsteps=200, extraprec=200) if abs(r.imag) < 1e-25]

def check_numeric(F, f, C, pts=("1.3", "1.7", "2.6")):
    """|F'(x) - f(x)| small at a few points, on one real branch of the curve."""
    mpmath.mp.dps = 40
    Fl = lambdify((x, y), F, "mpmath"); fl = lambdify((x, y), f, "mpmath")
    worst = 0
    for s in pts:
        x0 = mpmath.mpf(s)
        if C is None:
            d = mpmath.diff(lambda t: Fl(t, 0), x0) - fl(x0, 0)
        else:
            Cl = lambdify((x, y), C, "mpmath")
            roots = ys_at(C, x0)
            if not roots:
                return None
            y0 = roots[0]
            yf = lambda t: mpmath.findroot(lambda u: Cl(t, u), y0)
            d = mpmath.diff(lambda t: Fl(t, yf(t)), x0) - fl(x0, y0)
        worst = max(worst, abs(complex(d)))
    return worst

def check(F, f, C):
    """'ok', 'wrong' or 'unchecked' (with a short reason)."""
    try:
        s = check_symbolic(F, f, C)
    except Exception:
        s = None
    if s:
        return "ok", "symbolic"
    try:
        w = check_numeric(F, f, C)
    except Exception as e:
        return "unchecked", repr(e)[:80]
    if w is None:
        return "unchecked", "no real point"
    return ("ok" if w < 1e-20 else "wrong"), "numeric, max error %.1e" % w
