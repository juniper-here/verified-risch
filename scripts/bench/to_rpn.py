"""Integrands in Mathematica's syntax as input for Formula.lean.

Each line on stdin is `id | integrand | variable`; each line of the output is `id | reverse Polish notation | a=0 b=2 …`, where `par i` stands for the
parameter with the number `i`, or `id | bad: reason`. With `plain` (`scripts/integrate.py`), functions are written as in `sqrt(1 + x^2)*asin(x)`, and `e`
and `pi` are the constants.

A parameter runs as the number log p (i % 6 = 0) or log (log p) (i % 6 = 1), with the prime p = PRIMES[i] (AntiderivCheck.parPrime). The primes are chosen so
that none divides a number in the integrand. log (log p) is for parameters `a` whose exponential `e^a` may be needed as a constant: those in a summand without the
variable of an exponent. Where a root of a parameter is needed, the program takes a power of log p for it instead.
"""
import re, sys
from fractions import Fraction

PRIMES = [23, 29, 19, 17, 13, 11, 47, 53, 43, 41, 37, 31, 73, 79, 71, 67, 61, 59, 103, 107, 101, 97, 89, 83, 137, 139, 131, 127, 113, 109, 167, 173,
          163, 157, 151, 149, 197, 199, 193, 191, 181, 179, 233, 239, 229, 227, 223, 211, 269, 271, 263, 257, 251, 241, 307, 311, 293, 283, 281, 277]
TOKEN = re.compile(r'\s*(?:(\d+)|([A-Za-z][A-Za-z0-9]*)|(.))')
HYP = ('Exp', 'Sinh', 'Cosh', 'Tanh', 'Coth', 'Sech', 'Csch')


class Bad(Exception):
    pass


# plain names, as in `sqrt(1 + x^2) * asin(x)`
PLAIN = {f.lower(): f for f in ('Exp', 'Log', 'Sqrt', 'Sin', 'Cos', 'Tan', 'Cot', 'Sec', 'Csc', 'Sinh', 'Cosh', 'Tanh', 'Coth', 'Sech', 'Csch')} | {'ln': 'Log'} | {
    p + f.lower() + h: 'Arc' + f + h for f in ('Sin', 'Cos', 'Tan', 'Cot', 'Sec', 'Csc') for h in ('', 'h') for p in ('a', 'arc')}

NAMES = {f: p for p, f in reversed(PLAIN.items())}


class Parser:
    def __init__(s, text, var, plain=False):
        s.plain = plain
        s.t = [('n', int(m[1])) if m[1] else ('i', m[2]) if m[2] else ('o', m[3]) for m in TOKEN.finditer(text) if m[1] or m[2] or m[3].strip()]
        s.t.append(('e', ''))
        s.p, s.var = 0, var

    def peek(s): return s.t[s.p]

    def next(s):
        s.p += 1
        return s.t[s.p - 1]

    def expect(s, o):
        if s.next() != ('o', o): raise Bad('syntax ' + o)

    def sum(s):
        a = s.prod()
        while s.peek() in (('o', '+'), ('o', '-')):
            o, b = s.next()[1], s.prod()
            a = ('add', a, b if o == '+' else ('neg', b))
        return a

    def prod(s):
        if s.peek() == ('o', '-'):
            s.next()
            return ('neg', s.prod())
        a = s.unary()
        while True:
            k = s.peek()
            if k in (('o', '*'), ('o', '/')):
                s.next()
                a = ('mul' if k[1] == '*' else 'div', a, s.unary())
            elif k[0] in 'ni' or k == ('o', '('): a = ('mul', a, s.unary())
            else: return a

    def unary(s):
        if s.peek() == ('o', '-'):
            s.next()
            return ('neg', s.unary())
        a = s.atom()
        if s.peek() == ('o', '^'):
            s.next()
            return ('pow', a, s.unary())
        return a

    def atom(s):
        k, x = s.next()
        if k == 'n': return ('n', Fraction(x))
        if (k, x) == ('o', '('):
            a = s.sum()
            s.expect(')')
            return a
        if k != 'i': raise Bad(f'token {x}')
        if s.peek() == ('o', '['):
            s.next()
            args = [s.sum()]
            while s.peek() == ('o', ','):
                s.next()
                args.append(s.sum())
            s.expect(']')
            return ('f', x, *args)
        if s.plain and x != s.var:
            if x in ('e', 'pi'): return ({'e': 'E', 'pi': 'Pi'}[x],)
            if s.peek() == ('o', '(') and x in PLAIN:
                s.next()
                a = s.sum()
                s.expect(')')
                return ('f', PLAIN[x], a)
            if x in PLAIN: raise Bad(f'{x} without its argument in parentheses: write {x}(x), and {x}(x)^2 for its square')
            if x in ('E', 'Pi', 'I', 'i'): raise Bad(f'{x}: the constants are e and pi, and there is no imaginary unit')
            if not re.fullmatch(r'[A-Za-z]\d*', x): raise Bad(f'unknown function {x}' if s.peek() == ('o', '(') else
                                                            f'unknown name {x}: names have one letter, and a product needs * or a space')
            if x[1:] and x[0] in (s.var, 'e'): raise Bad(f'unknown name {x}: write {x[0]}^{x[1:]} for a power, {x[0]}*{x[1:]} for a product')
        return ('x',) if x == s.var else (x,) if x in ('E', 'Pi', 'I') else ('p', x)


def subs(a): return [b for b in a[1:] if isinstance(b, tuple)]
def has_x(a): return a[0] == 'x' or any(map(has_x, subs(a)))
def pars(a): return {a[1]} if a[0] == 'p' else set().union(*map(pars, subs(a)))


def summands(a):
    if a[0] == 'add': return summands(a[1]) + summands(a[2])
    if a[0] == 'neg': return summands(a[1])
    if a[0] == 'mul': return [('mul', u, v) for u in summands(a[1]) for v in summands(a[2])]
    if a[0] == 'div': return [('div', u, a[2]) for u in summands(a[1])]
    return [a]


def deep(a):
    """The parameters in a summand without the variable of an exponent."""
    arg = a[2] if a[0] == 'pow' and rat(a[2]) is None and not has_x(a[1]) or a[0] == 'f' and a[1] in HYP else None
    r = set() if arg is None else set().union(*(pars(t) for t in summands(arg) if not has_x(t)))
    return r.union(*map(deep, subs(a)))


def rat(a):
    if a[0] == 'n': return a[1]
    if a[0] == 'neg':
        r = rat(a[1])
        return None if r is None else -r
    if a[0] in ('add', 'mul', 'div', 'pow'):
        p, q = rat(a[1]), rat(a[2])
        if p is None or q is None: return None
        if a[0] == 'add': return p + q
        if a[0] == 'mul': return p * q
        if a[0] == 'div': return p / q if q else None
        return None if q.denominator != 1 or abs(q) > 50 or p == 0 and q < 0 else p ** int(q)
    return None


# functions as reverse Polish notation in the argument `u`
SIMPLE = {'Exp': 'exp', 'Log': 'log', 'Sin': 'sin', 'Cos': 'cos', 'Sinh': 'sinh', 'Cosh': 'cosh', 'ArcTan': 'arctan', 'ArcSin': 'arcsin', 'ArcSinh': 'arsinh',
          'Sqrt': 'root 2'}
FNS = {f: 'u ' + g for f, g in SIMPLE.items()} | {
    'Tan': 'u sin u cos div', 'Cot': 'u cos u sin div', 'Sec': '1 u cos div', 'Csc': '1 u sin div',
    'Tanh': 'u sinh u cosh div', 'Coth': 'u cosh u sinh div', 'Sech': '1 u cosh div', 'Csch': '1 u sinh div',
    'ArcCot': '1/2 pi mul u arctan neg add', 'ArcCos': '1/2 pi mul u arcsin neg add', 'ArcCsc': '1 u div arcsin',
    'ArcSec': '1/2 pi mul 1 u div arcsin neg add', 'ArcCsch': '1 u div arsinh', 'ArcCosh': 'u u -1 add root 2 u 1 add root 2 mul add log',
    'ArcSech': '1 u div 1 u div -1 add root 2 1 u div 1 add root 2 mul add log',
    'ArcTanh': '1/2 1 u add log 1 u neg add log neg add mul', 'ArcCoth': '1/2 1 1 u div add log 1 1 u div neg add log neg add mul'}


def out(a, num):
    r = rat(a)
    if r is not None: return [str(r)]
    k = a[0]
    if k == 'p': return ['par', str(num[a[1]])]
    if k in ('x', 'Pi', 'E'): return {'x': ['x'], 'Pi': ['pi'], 'E': ['1', 'exp']}[k]
    if k == 'neg': return out(a[1], num) + ['neg']
    if k in ('add', 'mul', 'div'): return out(a[1], num) + out(a[2], num) + [k]
    if k == 'pow':
        r = rat(a[2])
        if a[1][0] == 'E': return out(a[2], num) + ['exp']
        if r is None: return out(a[2], num) + out(a[1], num) + ['log', 'mul', 'exp']
        n, d = abs(r.numerator), r.denominator
        if n > 200 or d > 60: raise Bad('a big exponent')
        o = out(a[1], num) + (['root', str(d)] if d != 1 else []) + (['pow', str(n)] if n != 1 else [])
        return ['1'] + o + ['div'] if r < 0 else o
    if k == 'f' and len(a) == 3 and a[1] in FNS:
        u = out(a[2], num)
        return [t for s in FNS[a[1]].split() for t in (u if s == 'u' else [s])]
    if k == 'f' and len(a) == 4 and a[1] == 'Log': return out(a[3], num) + ['log'] + out(a[2], num) + ['log', 'div']
    if k == 'f' and len(a) == 4 and a[1] == 'ArcTan': return out(a[3], num) + out(a[2], num) + ['div', 'arctan']
    raise Bad(f'unknown function {a[1]}' if k == 'f' else k)


def shown(a, var, p=0):
    """The formula that was read, with every product written out; `p` is the precedence: 0 sum, 1 product, 2 power, 3 base of a power."""
    k = a[0]
    if k == 'n': return str(a[1])
    if k == 'x': return var
    if k == 'p': return a[1]
    if k in ('E', 'Pi'): return {'E': 'e', 'Pi': 'pi'}[k]
    if k == 'f': return f'{NAMES[a[1]]}({shown(a[2], var)})'
    if k == 'add': q, t = 0, shown(a[1], var) + (' - ' + shown(a[2][1], var, 1) if a[2][0] == 'neg' else ' + ' + shown(a[2], var, 1))
    elif k == 'neg': q, t = 0, '-' + shown(a[1], var, 1)
    elif k == 'pow': q, t = 2, shown(a[1], var, 3) + '^' + shown(a[2], var, 3)
    else: q, t = 1, shown(a[1], var, 1) + ('*' if k == 'mul' else '/') + shown(a[2], var, 2)
    return f'({t})' if q < p else t


def convert(text, var='x', plain=False):
    p = Parser(text, var, plain)
    a = p.sum()
    if p.peek()[0] != 'e': raise Bad('trailing')
    nums = {int(n) for n in re.findall(r'\d+', text)}
    free = [i for i, q in enumerate(PRIMES) if all(n == 0 or n % q for n in nums)]
    d, num = deep(a), {}
    for q in sorted(pars(a)):
        i = next((i for i in free if i % 6 == (q in d) and i not in num.values()), None)
        if i is None: raise Bad('too many parameters')
        num[q] = i
    return ' '.join(out(a, num)), num, a


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        i, text, *var = [s.strip() for s in line.rstrip('\n').split('|')]
        try:
            r, num, _ = convert(text, var[0] if var else 'x')
            print(f"{i} | {r} | {' '.join(f'{q}={j}' for q, j in num.items())}")
        except (Bad, RecursionError) as e: print(f'{i} | bad: {e or "nesting"}')
