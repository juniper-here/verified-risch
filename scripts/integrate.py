#!/usr/bin/env python3
"""The antiderivative of a formula: scripts/integrate.py [-t SECONDS] [-v VARIABLE] FORMULA...

Formulas are written as in `sqrt(1 + x^2)*asin(x)/x`, with + - * / ^, the constants `pi` and `e`, the functions exp, log, sqrt, sin, cos, tan, cot, sec, csc,
sinh, cosh, tanh, coth, sech, csch and their inverses (`asin` or `arcsin`), with the argument in parentheses. Other single letters are parameters, also with a
number, as `a2`. The formula is printed as it was read, with its variable and its parameters: look there first. The program is `scripts/bench/Formula.lean`, compiled
if `scripts/native.py` has been run, else in Lean's interpreter, which is slower.
"""
import argparse, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'scripts', 'bench'))
from to_rpn import Bad, PLAIN, convert, shown

NATIVE = os.path.join(ROOT, '.lake', 'build', 'bin', 'formula')


def read(text, var='x'):
    """The formula for the program, the numbers of the parameters, and the formula as it was read. Raises `Bad`."""
    if not re.fullmatch('[A-Za-z][A-Za-z0-9]*', var) or var in PLAIN or var in ('e', 'pi'): raise Bad(f'{var} is no name for a variable')
    try: rpn, num, tree = convert(text.replace('**', '^'), var, plain=True)
    except RecursionError: raise Bad('too much nesting')
    return rpn, num, f'{shown(tree, var)}, variable {var}' + (f', parameter{"s" * (len(num) > 1)} {", ".join(num)}' if num else '')


def integrate(rpn, num, var='x', limit=None):
    """The verdict and its details, as two strings."""
    cmd = [NATIVE] if os.path.exists(NATIVE) else ['lake', 'env', 'lean', '--run', 'scripts/bench/Formula.lean']
    try: r = subprocess.run(cmd, input=f'1 | {rpn} |\n', cwd=ROOT, capture_output=True, text=True, timeout=limit)
    except FileNotFoundError: return 'no answer', f'{cmd[0]} not found: Lean is needed, or the program compiled by scripts/native.py'
    except subprocess.TimeoutExpired: return 'no answer', f'stopped after {limit:g} s'
    if ' | ' not in r.stdout: return 'no answer', r.stderr.strip()[-500:] or f'exit code {r.returncode}'
    _, verdict, rest = r.stdout.strip().split(' | ', 2)
    names = {'x': var} | {f'a{j}': q for q, j in num.items()}  # the program writes `x` for the variable and `a3` for the parameter with the number 3
    return verdict, re.sub(r'\b(x|a\d+)\b', lambda m: names.get(m[1], m[1]), rest.rsplit(' | ', 1)[0].strip())


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('-t', type=float, metavar='SECONDS', help='time limit for each formula')
    p.add_argument('-v', default='x', metavar='VARIABLE', help='the variable, x if not given')
    p.add_argument('formula', nargs=argparse.REMAINDER, help='write -- before a first formula that starts with a minus sign')
    a = p.parse_args()
    if not a.formula: p.error('no formula')
    for f in a.formula[a.formula[0] == '--':]:
        print(f)
        try: rpn, num, seen = read(f, a.v)
        except Bad as e:
            print(f'  refused: {e}')
            continue
        print(f'  read as: {seen}', flush=True)
        verdict, rest = integrate(rpn, num, a.v, a.t)
        print(f'  {verdict}' + (f': {rest}' if rest else ''))
