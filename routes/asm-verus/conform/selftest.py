"""selftest.py: is the evaluator right, and would the test notice a wrong spec?
1. vspec.py against Verus: random scalar calls of the spec functions, decided by Verus' own interpreter.
2. Mutants: change one place in the spec text; at least one case must stop agreeing with the machine."""
import contextlib, io, os, shutil, tempfile
from harness import *

VERUS = Path.home() / 'routes/verus-7c69201/verus-x86-linux/verus'
SC = {'u64', 'u32', 'u16', 'u8', 'int', 'nat', 'bool'}
def verus():
    r = random.Random(7); out = []; mods = {'x86': [], 'x86_sys': [], 'riscv': [], 'arm': [], 'arm_sys': [], 'loongarch': []}
    use = {'x86': ['x86_state'], 'x86_sys': ['x86_state', 'x86'], 'arm': ['arm_state'], 'arm_sys': ['arm_state']}
    n = skipped = 0
    for m in mods:
        M = Module(m, 'common'); body = []
        opaque = set(re.findall(r'#\[verifier::opaque\]\s*pub open spec fn (\w+)', (HERE.parent / f'{m}.rs').read_text(encoding='utf8')))   # `by (compute)` cannot unfold these
        for f, (k, t) in M.src.items():
            h = re.match(r'pub open spec fn (\w+)\(([^)]*)\) -> (\w+)\s*(decreases[^{]*)?\{', t)
            if k != 'fn' or not h or not h[2] or f in opaque: continue
            if any(':' not in p for p in h[2].rstrip(', \n').split(',')): continue
            ps = [p.split(':')[1].strip() for p in h[2].rstrip(', \n').split(',')]
            if h[3] not in SC or any(p not in SC for p in ps) or h[4]: continue
            if re.search(r'\b(forall|exists|uninterp)\b|\bas i\d', t): continue        # sampled only, or a signed cast (below)
            for _ in range(4):
                a = [(r.random() < .5) if p == 'bool' else V(rnd(r) & (1 << BITS[p][0]) - 1, p) if p in BITS else V(r.randrange(0, 40) if r.random() < .5 else rnd(r) >> 1, p) for p in ps]
                try: M.clipped = []; v = M.call(f, a)
                except (Undefined, Unsupported): skipped += 1; continue
                if M.clipped: skipped += 1; continue         # the value is unspecified in Verus
                lit = lambda x, p: str(x).lower() if p == 'bool' else f'{x.n}{p}' if x.n >= 0 else f'({x.n}{p})'
                body.append(f'    assert({f}({", ".join(lit(x, p) for x, p in zip(a, ps))}) == {lit(v, h[3])}) by (compute);'); n += 1
        for a_, b_, c_, d_ in [('u8', 'i8', 'i64', 'u64'), ('u32', 'i32', 'i64', 'u64')]:     # only bit_vector mode knows what a signed cast gives
            for _ in range(3):
                x = V(rnd(r) & (1 << BITS[a_][0]) - 1, a_); y = M.cast(x, b_); w = M.cast(M.cast(y, c_), d_)
                body.append(f'    assert({x.n}{a_} as {b_} as {c_} as {d_} == {w.n}{d_}) by (bit_vector);'); n += 1
        d = Path(tempfile.mkdtemp())
        try:
            src = {m, 'common', *use.get(m, [])}
            for x in src: shutil.copy(HERE.parent / f'{x}.rs', d)
            (d / 'zz.rs').write_text('use vstd::prelude::*;\nuse crate::common::*;\nuse crate::%s::*;\nverus! {\nproof fn t() {\n%s\n}\n}\n' % (m, '\n'.join(body)))
            (d / 'lib.rs').write_text('#![allow(unused, non_snake_case)]\n' + ''.join(f'pub mod {x};\n' for x in sorted(src)) + 'mod zz;\n')
            p = subprocess.run([str(VERUS), '--crate-type=lib', 'lib.rs', '--num-threads', '4', '--verify-only-module', 'zz'], cwd=d, capture_output=True, text=True, timeout=100, env={**os.environ, 'PATH': f'{Path.home()}/.cargo/bin:' + os.environ['PATH']})
            ok = p.returncode == 0 and re.search(r'[1-9]\d* verified, 0 errors', p.stdout) is not None; print(f'{"same" if ok else "DIFF":8}{len(body):5} calls  {m}', '' if ok else (p.stdout + p.stderr)[-1500:], flush=True)
            out.append(dict(kind='verus', module=m, calls=len(body), status='same' if ok else 'DIFF'))
        finally: shutil.rmtree(d)
    print(f'{n} calls, {skipped} samples left out (unspecified or outside the evaluator)')
    return out

MUT = [
    ('x64', 'x86', '(old & !0xffff) | (v & 0xffff)\n    } else if w == 4 {\n        v & 0xffff_ffff\n', '(old & !0xffff) | (v & 0xffff)\n    } else if w == 4 {\n        (old & !0xffff_ffffu64) | (v & 0xffff_ffff)\n'), ('x64', 'x86', '(old & !0xff) | (v & 0xff)', 'v & 0xff'),
    ('x64', 'x86', 'if v.c.rflags & CF_ZF == 0 { 0 } else { 1 }', 'if v.c.rflags & CF_ZF == CF_ZF { 1 } else { 0 }'), ('x64', 'x86', 'if rflags & DF == 0 { 1 } else { -1 }', '1'),
    ('x64', 'x86_sys', '(v & 0x3D_7FD5) | 2', '(v & 0x3D_FFFF) | 2'), ('x64', 'x86_sys', '(sel + 16) as u64 | 3', '(sel + 8) as u64 | 3'),
    ('x64', 'x86_sys', 'c.rflags & !0x3_4300u64', 'c.rflags & !0x3_4100u64'), ('x64', 'x86_sys', 'let c = push(c, c.r[R11]);  // push r11', 'let c = push(c, c.r[RCX]);  // push r11'),
    ('rv64', 'riscv', 's.csr[c] & !m', 's.csr[c] ^ m'), ('rv64', 'riscv', 'v as i32 as i64 as u64', 'v as u64'),
    ('a64', 'arm', 's.sys[DAIF] | (imm << 6)', 'imm << 6'), ('a64', 'arm', 's.sys[DAIF] & !(imm << 6)', 's.sys[DAIF] & (imm << 6)'),
    ('a64', 'arm_sys', '(if a >= b { 0x2000_0000int }', '(if a > b { 0x2000_0000int }'), ('a64', 'arm_sys', 'if r == 0 { 248 } else if r == 30 { 240 }', 'if r == 0 { 240 } else if r == 30 { 248 }'),
    ('a64', 'arm_sys', 'p & SPSR_DAIF).insert(PAN', 's.sys[DAIF]).insert(PAN'),
    ('la64', 'loongarch', '(s.csr[CRMD] & !7u64) | (s.csr[PRMD] & 7)', '(s.csr[CRMD] & !7u64) | (s.csr[PRMD] & 3)'), ('la64', 'loongarch', 'setx(csrw(s, c, gx(s, rd)), rd, s.csr[c])', 'csrw(s, c, gx(s, rd))'),
    ('la64', 'loongarch', 'v as i32 as i64 as u64', 'v as u64'), ('la64', 'loongarch', 'let sp = s.x[SP] - KSAVE;', 'let sp = s.x[SP] - KSAVE - 8;'),
]
def mutants():
    out = []
    for arch in ('x64', 'rv64', 'a64', 'la64'):
        A = __import__(arch); A.modules(); C = A.cases(); res = A.run(C)[0]
        for _, mod, a, b in [m for m in MUT if m[0] == arch]:
            t = (HERE.parent / f'{mod}.rs').read_text(encoding='utf8')
            if t.count(a) < 1: print(f'GONE    {arch} {mod}: {a!r} is no longer in the spec'); out.append(dict(kind='mutant', module=mod, old=a, new=b, status='gone')); continue
            M = A.modules(text={mod: t.replace(a, b, 1)})
            with contextlib.redirect_stdout(io.StringIO()): rows = report(arch, C, res, M)
            hit = [x['case'] for x in rows if x['status'] == 'DIFF']
            print(f'{"caught" if hit else "MISSED":8}{arch} {mod}: {a.strip()!r} -> {b.strip()!r}: {len(hit)} cases, e.g. {hit[:2]}', flush=True)
            out.append(dict(kind='mutant', module=mod, old=a, new=b, status='caught' if hit else 'missed', cases=hit))
    return out

def main(): return verus() + mutants()

if __name__ == '__main__':
    if 'mutants' not in sys.argv: verus()
    if 'verus' not in sys.argv: mutants()
