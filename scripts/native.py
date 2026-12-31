#!/usr/bin/env python3
"""Compiles `scripts/bench/Formula.lean` to a native program, `.lake/build/bin/formula`, after `lake build VerifiedRisch.Formula`.

A `lean_exe` would compile every module of Mathlib that is imported. Only a few hundred of them have code that runs here: this script starts with the main
program and compiles the C files of the modules whose functions are called. The other modules get an empty initializer.
"""
import concurrent.futures as cf, glob, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, '.lake', 'build', 'native')
BIN = os.path.join(ROOT, '.lake', 'build', 'bin')
MAIN = 'scripts/bench/Formula.lean'
INIT = ('initialize_', 'runtime_initialize_', 'meta_initialize_')


def sh(*a):
    p = subprocess.run(a, capture_output=True, text=True, cwd=ROOT)
    if p.returncode: sys.exit(f'{" ".join(a)[:300]}\n{p.stdout[-2000:]}{p.stderr[-2000:]}')
    return p.stdout


def compiled(name, src):
    o = os.path.join(OUT, name.replace('/', '.') + '.o')
    if not os.path.exists(o) or os.path.getmtime(o) < os.path.getmtime(src): sh('lake', 'env', 'leanc', '-c', '-O2', '-o', o, src)
    return o


def symbols(o):
    """The symbols that an object file defines, and those that it needs."""
    have, need = set(), set()
    for l in sh('nm', o).splitlines():
        a = l.split()
        if a[-2] == 'U': need.add(a[-1])
        elif a[-2] in 'TDBRV': have.add(a[-1])
    return have, need


def main():
    os.makedirs(OUT, exist_ok=True)
    os.makedirs(BIN, exist_ok=True)
    prefix = sh('lake', 'env', 'lean', '--print-prefix').strip()
    # the C file of each module, the module of each function, and the initializers in the order of the imports
    source, home, init = {}, {}, {}
    for r in [ROOT + '/.lake/build/ir'] + glob.glob(ROOT + '/.lake/packages/*/.lake/build/ir'):
        for d, _, fs in os.walk(r, followlinks=True):
            for f in fs:
                if not f.endswith('.c'): continue
                p = os.path.join(d, f)
                m = os.path.relpath(p, r)[:-2]
                b = open(p, encoding='utf-8').read()
                source[m] = p
                for x in re.findall(r'^LEAN_EXPORT [^;(=\n]*?\b(lp?_[A-Za-z0-9_]+)\s*(?:\(|;|=)', b, re.M): home.setdefault(x, m)
                i = re.search(r'^LEAN_EXPORT lean_object\* (initialize_[A-Za-z0-9_]+)\(uint8_t builtin\) \{', b, re.M)
                if i: init[i[1]] = (m, re.findall(r'^res = (initialize_[A-Za-z0-9_]+)\(builtin\);', b, re.M))
    main_c = os.path.join(OUT, 'Formula.c')
    sh('lake', 'env', 'lean', MAIN, '-c', main_c)
    text = open(main_c).read()
    have, need = symbols(compiled('Formula', main_c))
    used, new = {}, need
    while True:
        ms = sorted({home[x] for x in new if x in home and x not in have} - set(used))
        if not ms: break
        with cf.ThreadPoolExecutor(os.cpu_count()) as ex: os_ = list(ex.map(lambda m: compiled(m, source[m]), ms))
        new = set()
        for m, o in zip(ms, os_):
            used[m] = o
            h, n = symbols(o)
            have |= h
            new |= n
        need |= new
    lib = set()
    for a in glob.glob(prefix + '/lib/lean/*.a') + glob.glob(prefix + '/lib/lean/*.so'):
        p = subprocess.run(['nm', '-g'] + (['-D'] if a.endswith('.so') else []) + [a], capture_output=True, text=True).stdout
        lib |= {l.split()[-1] for l in p.splitlines() if len(l.split()) > 1 and l.split()[-2] in 'TDBRV'}
    miss = sorted(x for x in need - have - lib if x.startswith(INIT) or x.startswith(('lp_', 'l_')))
    bad = [x for x in miss if not x.startswith(INIT)]
    if bad: sys.exit(f'undefined: {bad[:10]}')
    # the initializers of the modules used, each after those of its imports
    order, seen = [], set()

    def visit(i):
        if i in seen or i not in init: return
        seen.add(i)
        for j in init[i][1]: visit(j)
        if init[i][0] in used: order.append(i)
    sys.setrecursionlimit(100000)
    for i in re.findall(r'^res = (initialize_[A-Za-z0-9_]+)\(builtin\);', text, re.M): visit(i)
    start = os.path.join(OUT, 'start.c')
    with open(start, 'w') as f:
        f.write('#include <lean/lean.h>\n' + ''.join(f'lean_object* {i}(uint8_t b);\n' for i in order))
        f.write(''.join(f'lean_object* {x}(uint8_t b) {{ return lean_io_result_mk_ok(lean_box(0)); }}\n' for x in miss))
        f.write('void start_modules(void) { lean_object* r;\n' + ''.join(
            f'r = {i}(1); if (!lean_io_result_is_ok(r)) lean_io_result_show_error(r); lean_dec_ref(r);\n' for i in order) + '}\n')
    main2 = os.path.join(OUT, 'main.c')
    with open(main2, 'w') as f:
        f.write(re.sub(r'(_G_initialized = true;\n)', r'\1start_modules();\n', text, count=1).replace(
            '#include <lean/lean.h>', '#include <lean/lean.h>\nvoid start_modules(void);', 1))
    out = os.path.join(BIN, 'formula')
    sh('lake', 'env', 'leanc', '-O2', '-o', out, compiled('start', start), compiled('main', main2), *used.values(), '-lm')
    print(f'{out}: {len(used)} modules')


if __name__ == '__main__': main()
