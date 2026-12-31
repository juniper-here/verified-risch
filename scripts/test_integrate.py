#!/usr/bin/env python3
"""How `scripts/integrate.py` reads formulas: what it reads, and what it refuses because it could be meant in another way. It does not run the program."""
import sys
from integrate import Bad, read

READ = [
    ('x*atan(x)', 'x', 'x*atan(x), variable x'),
    ('2x', 'x', '2*x, variable x'),
    ('1/2x', 'x', '1/2*x, variable x'),
    ('1/(2x)', 'x', '1/(2*x), variable x'),
    ('x^-2', 'x', 'x^(-2), variable x'),
    ('-x^2', 'x', '-x^2, variable x'),
    ('(-x)^2', 'x', '(-x)^2, variable x'),
    ('2^x^2', 'x', '2^(x^2), variable x'),
    ('(2^x)^2', 'x', '(2^x)^2, variable x'),
    ('a - (b - x)', 'x', 'a - (b - x), variable x, parameters a, b'),
    ('a/(b/x)', 'x', 'a/(b/x), variable x, parameters a, b'),
    ('sin(x)^2 cos(x)', 'x', 'sin(x)^2*cos(x), variable x'),
    ('x e^x', 'x', 'x*e^x, variable x'),
    ('f(x)', 'x', 'f*x, variable x, parameter f'),
    ('t*x', 't', 't*x, variable t, parameter x'),
    ('ln(theta)', 'theta', 'log(theta), variable theta'),
    ('a2 x**2', 'x', 'a2*x^2, variable x, parameter a2'),
]
REFUSED = ['sin x', 'exp x', 'sqrt x', 'sin^2(x)', 'sinx', 'xe^x', 'xy', 'x2', 'e2', 'E^x', 'Pi*x', 'I*x', 'i*x', 'erf(x)', 'foo(x)', '1.5x', 'x +', '(x', 'x)', '', '|x|', 'sin()']


def main():
    bad = 0
    for text, var, want in READ:
        try: got = read(text, var)[2]
        except Bad as e: got = f'refused: {e}'
        if got != want: bad += 1; print(f'{text}: {got}, not {want}')
    for text in REFUSED:
        try: print(f'{text}: read as {read(text)[2]}, not refused'); bad += 1
        except Bad: pass
    for var in ('e', 'sin', '2'):
        try: read('x', var); print(f'variable {var}: not refused'); bad += 1
        except Bad: pass
    print(f'{len(READ) + len(REFUSED) + 3} readings, {bad} wrong')
    return bad > 0


if __name__ == '__main__': sys.exit(main())
