"""harness.py: assemble snippets, run them on a machine, compare the outcome with the spec text."""
import random, re, struct, subprocess, sys
from collections import Counter
from pathlib import Path
from vspec import *

HERE = Path(__file__).resolve().parent
OSTD = Path.home() / 'routes/asterinas/ostd/src/arch'
WORK = Path.home() / 'routes/night/asm2/F/work'

def sh(*a, **k): return subprocess.run(a, check=True, capture_output=True, **k).stdout

# 64-bit values that hit boundaries more often than uniform ones do
EDGE = [0, 1, 2, 0x7f, 0x80, 0xff, 0x100, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
        0x7fffffffffffffff, 0x8000000000000000, 0xffffffff80000000, 0xffffffffffffffff, 0xfffffffffffffffe]
def rnd(r):
    k = r.random()
    if k < .3: return r.choice(EDGE)
    if k < .4: return r.choice(EDGE) ^ (1 << r.randrange(64))
    if k < .5: return r.getrandbits(32)
    return r.getrandbits(64)

class Case:
    """`code` runs from the state `init` builds; then `expr`, spec text over s, s2 and `env`, must hold.
    helpers: spec functions the case is about. diff: the expected difference, if the case documents one."""
    def __init__(c, name, code, expr, init=lambda r: {}, env=lambda p, q: {}, n=40, diff=None, end=None, mod=0, raw=None):
        c.name, c.code, c.expr, c.init, c.env, c.n, c.diff, c.end, c.mod, c.raw = name, code, expr, init, env, n, diff, end, mod, raw

def report(arch, cases, results, mods):
    """results: {case name: [(s, s2, extra env, trap note)]}. Prints one line per case; returns rows."""
    rows = []
    for c in cases:
        ok = clip = 0; bad = []
        M = mods[c.mod]; M.used = set()
        for s, s2, stop in results[c.name]:
            M.post = s2
            if stop != 'end': bad.append((stop, s, s2)); continue
            try:
                r = M.run(c.expr, {'s': s, 's2': s2, **c.env(s, s2)})
                if r: ok += 1; clip += bool(M.clipped)
                else: bad.append(([d for d in M.diff if d[0]][:4], s, s2))
            except Undefined as e: bad.append((f'undefined: {e}', s, s2))
        n = len(results[c.name])
        st = ('same' if not bad else 'DIFF') if not c.diff else ('known' if bad else 'NO-DIFF')
        rows.append(dict(arch=arch, case=c.name, helpers=sorted(M.used), expr=c.expr, code=c.code, runs=n, ok=ok, clipped=clip, status=st,
                         diff=c.diff, sample=[str(b[0])[:300] for b in bad[:2]]))
        print(f'{st:8}{ok:4}/{n:<4}{c.name:48}' + (f' unspecified cast in {clip}' if clip else '') + (f'  {bad[0][0]}' if bad and '-v' in sys.argv or st in ('DIFF',) else ''), flush=True)
        if st == 'DIFF' and '-vv' in sys.argv: print(bad[0])
    return rows
