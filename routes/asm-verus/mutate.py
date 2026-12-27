"""mutate.py <module> [max]: mutate each *_asm transcription; Verus must reject the mutant.
Survivors are printed for a human to judge (equivalent, or a contract too weak)."""
import os, random, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
here = Path(__file__).parent.resolve(); mod = sys.argv[1]; cap = int(sys.argv[2]) if len(sys.argv) > 2 else 60
src = (here / f'{mod}.rs').read_text(encoding='utf8')
RULES = [(r'\bcsrs\(', 'csrc('), (r'\bcsrc\(', 'csrs('), (r'\bA0\b', 'A1'), (r'\bA1\b', 'A0'), (r'\bT0\b', 'T1'), (r'\bSUM\b', 'FS'),
         (r' \+ 1\)', ' + 2)'), (r' - 1\)', ')'), (r'\b8\b', '16'), (r'\b16\b', '24'), (r'\b0\b', '1'), (r'\b1\b', '2'), (r' \| ', ' & '), (r' & ', ' | '),
         (r'\brd64\(', 'id64('), (r'(?<=\.insert\()(\w+)', r'\1 + 1'), (r' as int \+ ', ' as int - '), (r'u64::MAX', '0u64')]
extra = '\npub open spec fn id64(m: Mem, a: int) -> u64 { 7 }\n'
ms = []
for f in re.finditer(r'(?m)^pub open spec fn (\w*(?:_asm|_iter|_return|_save|_tables|_saved|_i))\(.*?\n}\n', src, re.S):
    b0 = f[0].index('{') + f.start()
    for pat, rep in RULES:
        for m in re.finditer(pat, src[b0:f.end()]):
            i = b0 + m.start(); ls = src.rfind('\n', 0, i) + 1
            if '//' in src[ls:i]: continue
            ms.append((f[1], i, b0 + m.end(), m.expand(rep), src[ls:src.index('\n', i)].strip()))
random.seed(1); random.shuffle(ms); ms = ms[:cap]
def run(m):
    d = Path(tempfile.mkdtemp())
    need, todo = [], [mod]          # only the modules this one uses
    while todo:
        q = todo.pop()
        if q in need: continue
        need.append(q); shutil.copy(here / f'{q}.rs', d)
        todo += re.findall(r'(?m)^use crate::(\w+)', (here / f'{q}.rs').read_text(encoding='utf8'))
    (d / 'lib.rs').write_text('#![allow(unused, non_snake_case)]\n' + ''.join(f'pub mod {q};\n' for q in need))
    t = src[:m[1]] + m[3] + src[m[2]:]
    (d / f'{mod}.rs').write_text(t.rstrip()[:-len('} // verus!')] + extra + '} // verus!\n', encoding='utf8')
    r = subprocess.run([os.path.expanduser('~/routes/verus-7c69201/verus-x86-linux/verus'), '--crate-type=lib', 'lib.rs', '--num-threads', '1',
                        '--verify-only-module', mod], cwd=d, capture_output=True, text=True)
    shutil.rmtree(d)
    o = r.stdout + r.stderr; v = re.search(r'(\d+) verified, (\d+) errors', o)
    return m, 'invalid' if not v else 'killed' if int(v[2]) else 'SURVIVED'
with ThreadPoolExecutor(int(os.environ.get('W', 20))) as ex: rs = list(ex.map(run, ms))
n = {k: sum(r == k for _, r in rs) for k in ('killed', 'SURVIVED', 'invalid')}
print(mod, n)
for m, r in rs:
    if r == 'SURVIVED': print('  survived', m[0], '->', m[3], '|', m[4])
