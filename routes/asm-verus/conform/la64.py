"""la64.py: the helpers of loongarch.rs against qemu-system-loongarch64."""
from harness import *

MEMW, SCR = 160, 0x600000
CSRS = [0x0, 0x1, 0x2, 0x4, 0x6, 0xc, 0x18, 0x19, 0x1a, 0x1c, 0x1d, 0x1e, 0x30, 0x37, 0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x180, 0x181, 0x182, 0x183]
NC = len(CSRS)
IN_W, OUT_W = 128 + 32 + NC + 1 + 8 + (4 - (32 + NC + 9) % 4) % 4 + MEMW, 128 + 32 + 2 + 8 + 2 * NC + (4 - (42 + 2 * NC) % 4) % 4 + MEMW
OUT_CSR = 128 + 42
PADC = OUT_W - MEMW - OUT_CSR - 2 * NC
END = 'csrwr $r12, 0x35\npcaddi $r12, 0\nb cap\n'
ENTER = 'csrrd $r31, 0x35\nld.d $r31, $r31, 248\n'

def src(p):
    t = re.sub(r'/\*.*?\*/', '', (OSTD / 'loongarch' / p).read_text(), flags=re.S)
    for k, v in dict(LOONGARCH_CSR_EUEN=2, EUEN_SXE=2, EUEN_ASXE=4, REGISTER_STRIDE=32, FCC_OFFSET=1024, FCSR_OFFSET=1032).items(): t = t.replace('{%s}' % k, str(v))
    return t
def files():
    out = [(f'ostd{i}.S', src(p)) for i, p in enumerate(['cpu/fpu.S', 'task/switch.S', 'trap/trap.S'])]
    out[2] = (out[2][0], out[2][1] + '\n.globl _trap_return\n')
    out.append(('stub.S', '.text\n.globl trap_handler, kernel_task_entry, pad, upad\n' + ''.join(f'{n}:\n{END}' for n in ('trap_handler', 'kernel_task_entry', 'pad')) + 'upad: break 0\n'))
    return out

def build(cases, recs=b''):
    d = WORK / 'la64'; d.mkdir(parents=True, exist_ok=True)
    mac = ''.join(f'.equ {k}, {v}\n' for k, v in dict(SCR=SCR, MEMW=MEMW, NCSR=NC, IN_MEM=8 * (IN_W - MEMW), IN_SIZE=8 * IN_W, OUT_CSR=8 * OUT_CSR, EUEN_AT=CSRS.index(2)).items())
    mac += '.macro LOADF\n' + ''.join(f'xvld $xr{i}, $s0, {32 * i}\n' for i in range(32)) + '.endm\n.macro SAVEF\n' + ''.join(f'xvst $xr{i}, $s1, {32 * i}\n' for i in range(32)) + '.endm\n'
    mac += '.macro WRCSR\n' + ''.join(f'ld.d $t0, $s3, {8 * i}\n' + (f'csrwr $t0, {c}\n' if c != 2 else '') for i, c in enumerate(CSRS)) + f'addi.d $s3, $s3, {8 * NC}\n.endm\n'
    pad = OUT_W - MEMW - OUT_CSR - 2 * NC
    mac += '.macro RDCSR\n' + ''.join(f'csrrd $t0, {c}\nst.d $t0, $s3, {8 * i}\n' for i, c in enumerate(CSRS)) + f'addi.d $s3, $s3, {8 * (NC + pad)}\n.endm\n'
    sn = '.text\n' + ''.join(f'.balign 4\n.globl case{i}, start{i}\nstart{i}:\n{ENTER}case{i}:\n{c.code}\n.globl end{i}\nend{i}:\n{END}' for i, c in enumerate(cases))
    fs = [('run.S', mac + (HERE / 'la64.S').read_text()), ('snip.S', sn)] + files()
    (d / 'vec.bin').write_bytes(recs)
    fs.append(('vec.S', '.section .zvec, "aw"\n.balign 32\n.globl vec, out\nvec: .incbin "vec.bin"\n.section .zout, "aw", @nobits\n.balign 32\nout:\n'))
    for n, t in fs:
        (d / n).write_text(t); p = subprocess.run(['loongarch64-linux-gnu-as', '-mno-relax', '-o', n + '.o', n], cwd=d, capture_output=True, text=True)
        if p.returncode: raise SystemExit(n + p.stderr[:3000])
    p = subprocess.run(['loongarch64-linux-gnu-ld', '--no-relax', '-z', 'noexecstack', '-Ttext=0x300000', '--section-start=.zvec=0x1000000', '--section-start=.zout=0x4000000', '-e', '_start', '-o', 'k.elf', *[n + '.o' for n, _ in fs]], cwd=d, capture_output=True, text=True)
    if p.returncode: raise SystemExit(p.stderr[:3000])
    sym = {}
    for l in sh('loongarch64-linux-gnu-nm', 'k.elf', cwd=d).decode().split('\n'):
        w = l.split()
        if len(w) == 3: sym[w[2]] = int(w[0], 16)
    return d, sym

BASE, SYM = {}, {}
def state(x, csr, fcsr, fcc, f, mem):
    return Struct('Cpu', BASE | dict(x=Map({i: u64(v) for i, v in enumerate(x) if i}), csr=Map({c: u64(v) for c, v in zip(CSRS, csr)}), fcsr=u64(fcsr), fcc=Map({i: V(v, 'nat') for i, v in enumerate(fcc)}),
                                     f=Map({i: V(v, 'nat') for i, v in enumerate(f)}), mem=Map({SCR + i: U8[b] for i, b in enumerate(mem)})))
FCSR = 0x1f1f031f
def quiet(v): return v & ~((v & 0x1f) << 24)           # an enabled cause bit would raise an exception
def run(cases, seed=1):
    r = random.Random(seed); d, sym = build(cases); SYM.update(sym); recs, meta = [], []
    for i, c in enumerate(cases):
        for k in range(c.n):
            x = [rnd(r) for _ in range(32)]; val = c.init(r); y = lambda b: sym[b] if isinstance(b, str) else b & (1 << 64) - 1
            for a, b in val.get('x', {}).items(): x[a] = y(b)
            x[0] = sym[f'start{i}']
            cs = {0: 8, 1: r.getrandbits(4), 2: r.getrandbits(4), 6: rnd(r) & ~3, 0xc: sym['exc'], 0x18: 0, 0x19: 0, 0x1a: 0, 0x1c: 0x13e4d52c, 0x1d: 0x267, 0x1e: 12, 0x30: rnd(r), 0x37: rnd(r), 0x88: sym['exc'], 0x8e: 12}
            cs |= {a: y(b) for a, b in val.get('csr', {}).items()}
            f = [r.getrandbits(256) for _ in range(32)]; fs = quiet(r.getrandbits(32) & FCSR); fc = [r.getrandbits(1) for _ in range(8)]
            mem = bytearray(r.randbytes(MEMW * 8))
            for off, b in val.get('mem', {}).items():
                b = b if isinstance(b, bytes) else y(b).to_bytes(8, 'little')
                if off < 0 or off + len(b) > len(mem): raise SystemExit(f'{c.name}: mem offset {off}')
                mem[off:off + len(b)] = b
            h = b''.join(v.to_bytes(32, 'little') for v in f) + struct.pack(f'<{32 + NC + 9}Q', *x, *[cs.get(q, 0) for q in CSRS], fs, *fc)
            recs.append(h.ljust((IN_W - MEMW) * 8, b'\0') + mem); meta.append((i, x, fs, fc, f, bytes(mem)))
    d, _ = build(cases, struct.pack('<4Q', len(recs), 0, 0, 0) + b''.join(recs))
    out = d / 'out.bin'; out.unlink(missing_ok=True)
    try: subprocess.run(['qemu-system-loongarch64', '-M', 'virt', '-cpu', 'la464', '-m', '512M', '-kernel', 'k.elf', '-display', 'none', '-monitor', 'none', '-serial', f'file:{out}'], cwd=d, timeout=60, check=True, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired: raise SystemExit(f'la64: qemu timed out, {out.stat().st_size} bytes of output')
    b = out.read_bytes()
    if len(b) != len(recs) * OUT_W * 8: raise SystemExit(f'la64: {len(b)} bytes of output, expected {len(recs) * OUT_W * 8}')
    res = {c.name: [] for c in cases}
    for k, (i, x, fs, fc, f, mem) in enumerate(meta):
        o = b[k * OUT_W * 8:(k + 1) * OUT_W * 8]; f2 = [int.from_bytes(o[32 * j:32 * j + 32], 'little') for j in range(32)]
        w = struct.unpack_from(f'<{OUT_W - 128 - MEMW}Q', o, 1024); c1, c2 = w[42:42 + NC], w[42 + NC + PADC:42 + PADC + 2 * NC]
        s = state(x, c1, fs, fc, f, mem); s2 = state(w[:32], c2, w[33] & 0xffffffff, w[34:42], f2, o[-MEMW * 8:])
        pc = w[0] - 4 if w[0] else 0; ec = w[32] >> 16 & 0x3f; era = c2[CSRS.index(6)]
        s2.pc, s2.ecode = pc or era, ec
        end = cases[i].end or f'end{i}'; want = [sym[e] for e in ([end] if isinstance(end, str) else end) if e != '*exc']
        ok = pc in want if pc else (ec == 0xc and era in want or end == '*exc')
        res[cases[i].name].append((s, s2, 'end' if ok else f'stopped at {pc:#x}, ecode {ec:#x}, era {era:#x}'))
    return res, sym

# ---------------------------------------------------------------- cases
def mix(*ds):
    out = {}
    for d in ds:
        for k, v in d.items(): out[k] = {**out.get(k, {}), **v} if isinstance(v, dict) else v
    return out
RA, SP, A0, A1, T0, T1 = 1, 3, 4, 5, 12, 13
def cases():
    C = []
    E = lambda p, q: dict(n=Struct('Refills', dict(tlb=q.f['tlb'], csr=q.f['csr'])))
    def a(name, code, expr, init=lambda r: {}, env=lambda p, q: {}, **k): C.append(Case(name, code, expr, init, lambda p, q: {**E(p, q), **env(p, q)}, **k))
    ptr = lambda g, al=8, hi=1200: lambda r: {'x': {g: SCR + r.randrange(0, hi) // al * al}}
    a('move rd, $r21', 'move $r14, $r21', 'get_base_asm(s, 14, s2)'); a('move to $zero', 'move $zero, $r21', 's2 == setx(s, 0, gx(s, 21))')
    for c in (0x30, 0x37, 0x8b): a(f'csrwr $t0, {c:#x}', f'csrwr $t0, {c}', f's2 == csrwr(s, T0, {c})')
    a('csrwr $zero, 0x37', 'csrwr $zero, 0x37', 's2 == csrwr(s, 0, 0x37)'); a('csrwr $sp, 0x37', 'csrwr $sp, 0x37', 's2 == csrwr(s, SP, 0x37)')
    a('csrrd $t0, 0x37', 'csrrd $t0, 0x37', 's2 == csrrd(s, T0, 0x37)')
    a('csrxchg', 'csrxchg $t0, $t1, 0x37', 's2 == setx(csrw(s, 0x37, (s.csr[0x37] & !s.x[T1]) | (s.x[T0] & s.x[T1])), T0, s.csr[0x37])', lambda r: {'x': {T1: rnd(r) | 2}})
    # what each csr keeps of an arbitrary value
    WM = {0x1: ('PRMD', 0xf), 0x2: ('EUEN', 0xf), 0x6: ('ERA', None), 0xc: ('EENTRY', None), 0x19: ('PGDL', None), 0x1a: ('PGDH', None), 0x1c: ('PWCL', None), 0x1d: ('PWCH', None),
          0x1e: ('STLBPS', None), 0x88: ('TLBRENTRY', None), 0x8e: ('TLBREHI', None), 0x180: ('DMW0', None), 0x181: ('DMW1', None), 0x182: ('DMW2', None)}
    good = {0x1: lambda r: r.getrandbits(3), 0x2: lambda r: r.getrandbits(3), 0x6: lambda r: rnd(r) & ~3, 0xc: lambda r: rnd(r) & ~0xfff, 0x19: lambda r: r.getrandbits(47) & ~0xfff, 0x1a: lambda r: r.getrandbits(47) & ~0xfff,
            0x1c: lambda r: 0x13e4d52c, 0x1d: lambda r: 0x267, 0x1e: lambda r: 12, 0x88: lambda r: r.getrandbits(47) & ~0xfff, 0x8e: lambda r: 12,
            0x180: lambda r: 0x9000000000000011, 0x181: lambda r: r.choice([0, 0x11]), 0x182: lambda r: 0x8000000000000001}
    txt = {0x1c: 'QEMU 清掉第 31 位附近不支持的宽度编码; 内核只写固定值', 0x1d: 'QEMU 清掉保留位; 内核只写固定值', 0x1e: 'QEMU 不接受不支持的页大小, 保持原值; 内核只写 12'}
    for c, (n, _) in WM.items():
        a(f'csrwr {n}, values the kernel writes', f'csrwr $t0, {c}', f's2 == csrwr(s, T0, {c})', lambda r, c=c: {'x': {T0: good[c](r)}})
        if c in txt: a(f'csrwr {n}, any value', f'csrwr $t0, {c}', f's2 == csrwr(s, T0, {c})', diff=txt[c])
        else: a(f'csrwr {n}, any value (QEMU keeps reserved bits)', f'csrwr $t0, {c}', f's2 == csrwr(s, T0, {c})')
    a('csrwr CRMD, bits 0..9', 'csrwr $t0, 0x0', 's2 == csrwr(s, T0, 0x0)', lambda r: {'x': {T0: r.getrandbits(10) & 0x3e4 | 8}})
    a('csrwr CRMD, any high bits (QEMU keeps reserved bits)', 'csrwr $t0, 0x0', 's2 == csrwr(s, T0, 0x0)', lambda r: {'x': {T0: rnd(r) & ~0x3ff | 8}})
    # floating point control
    fe = {'csr': {2: 7}}
    a('movfcsr2gr', 'movfcsr2gr $t2, $fcsr0', 'read_fcsr_asm(s, 14, s2)', lambda r: fe)
    a('movgr2fcsr, defined bits', 'movgr2fcsr $fcsr0, $t2', 'write_fcsr_asm(s, 14, s2)', lambda r: mix(fe, {'x': {14: quiet(rnd(r)) & ~(0xffffffff & ~FCSR)}}))
    a('movgr2fcsr, any value', 'movgr2fcsr $fcsr0, $t2', 'write_fcsr_asm(s, 14, s2)', lambda r: mix(fe, {'x': {14: quiet(rnd(r))}}), diff='QEMU 保存保留位, 规约按手册丢掉它们')
    a('movgr2fcsr, an enabled cause (QEMU does not trap)', 'movgr2fcsr $fcsr0, $t2', 'write_fcsr_asm(s, 14, s2)', lambda r: mix(fe, {'x': {14: 0x01000001 << r.randrange(5)}}))
    # memory
    a('ld.d', 'ld.d $t0, $a0, 0', 's2 == setx(s, T0, rd64(s.mem, s.x[A0] as int))', ptr(A0)); a('st.d', 'st.d $t0, $a0, 0', 's2 == Cpu { mem: wr64(s.mem, s.x[A0] as int, s.x[T0]), ..s }', ptr(A0))
    a('ld.wu', 'ld.wu $t1, $a0, 0', 's2 == setx(s, T1, rd(s.mem, s.x[A0] as int, 4) as u64)', ptr(A0)); a('st.w', 'st.w $t1, $a0, 0', 's2 == Cpu { mem: wr(s.mem, s.x[A0] as int, 4, (s.x[T1] as u32) as nat), ..s }', ptr(A0))
    a('ld.w sign extension', 'ld.w $t1, $a0, 0', 's2 == setx(s, T1, sext32(rd(s.mem, s.x[A0] as int, 4) as u32))', ptr(A0))
    a('addi.d $sp, -35 * 8', 'addi.d $sp, $sp, -280', 's2 == setx(s, SP, (s.x[SP] - 35 * 8) as u64)'); a('andi 3', 'andi $t1, $t1, 0x3', 's2 == setx(s, T1, s.x[T1] & 0x3)')
    # whole functions
    padr = {'x': {RA: 'pad'}}
    for w, fl in ((8, 0), (16, 2), (32, 4), (32, 6)):
        units = lambda r, fl=fl: mix(padr, {'x': {A0: SCR + 32 * r.randrange(0, 7), A1: 1 | fl}, 'csr': {2: r.getrandbits(3)}})
        a(f'save_fpu_context, {w} bytes, flags {fl | 1}', 'b save_fpu_context', 'fpu_save_asm(s, n, s2)', units, end='pad', n=20)
        def lu(r, u=units): v = u(r); o = v['x'][A0] - SCR; return mix(v, {'mem': {o + 1032: quiet(r.getrandbits(32) & FCSR), **{o + 1024: bytes(r.getrandbits(1) for _ in range(8))}}})
        a(f'load_fpu_context, {w} bytes, flags {fl | 1}', 'b load_fpu_context', 'fpu_load_asm(s, hi, n, s2)', lu, lambda p, q, w=w: dict(hi=Map({i: V(q.f['f'].get(i).n >> 8 * w, 'nat') for i in range(32)})), end='pad', n=20)
    def sw(r):
        cur, nxt = 8 * r.randrange(0, 40), 8 * r.randrange(60, 130); return {'x': {A1: SCR + cur, A0: SCR + nxt}, 'mem': {nxt + 0x58: 'pad'}}
    a('context_switch', 'b context_switch', 'context_switch_asm(s, n, s2)', sw, end='pad'); a('first_context_switch', 'b first_context_switch', 'first_context_switch_asm(s, n, s2)', sw, end='pad')
    # traps
    def tk(r): return {'x': {SP: SCR + 8 * r.randrange(40, 140)}, 'csr': {0x37: 0, 1: r.getrandbits(1) << 2}}
    a('trap_entry from kernel', 'b trap_entry', 'trap_entry_asm(s, ret, hd, n, s2)', tk, lambda p, q: dict(ret=u64(SYM['_trap_return']), hd=u64(SYM['trap_handler'])), end='trap_handler')
    def tu(r):
        f, ks = 8 * r.randrange(0, 20), 8 * r.randrange(70, 140); return {'csr': {0x37: SCR + f, 1: 3 | r.getrandbits(1) << 2}, 'mem': {f: SCR + ks, ks + 80: 'pad'}}
    a('trap_entry from user', 'b trap_entry', 'trap_entry_asm(s, 0, 0, n, s2)', tu, end='pad')
    # ertn: to PLV0 and to PLV3
    a('ertn to PLV0', 'ertn', 's2 == ertn(s)', lambda r: {'csr': {6: 'pad', 1: r.getrandbits(1) << 2, 0: 8 | r.getrandbits(1) << 2}}, end='pad')
    # break in PLV3 replaces PRMD, ERA and CRMD.PLV, IE by what they were in user mode: hw_trap says how
    a('ertn to PLV3, then break', 'ertn', 'hw_trap(ertn(s), Cpu { csr: s2.csr, ..ertn(s) }) && s2 == Cpu { csr: s2.csr, ..s } && s2.csr[ERA] == s.csr[ERA] && s2.csr[PRMD] & 3 == 3', lambda r: {'csr': {6: 'upad', 1: 3 | r.getrandbits(1) << 2}}, end='upad')
    a('syscall in PLV0 (hw_trap)', 'syscall 0', 'hw_trap(s, Cpu { csr: s2.csr, ..s }) && s2 == Cpu { csr: s2.csr, ..s } && s2.csr[ERA] == here', lambda r: {'csr': {0: 8 | r.getrandbits(1) << 2}}, lambda p, q: dict(here=u64(q.pc)), end='*exc')
    def ru(r):
        c, k = 8 * r.randrange(0, 20), 8 * r.randrange(80, 150); return {'x': {A0: SCR + c, SP: SCR + k}, 'mem': {c + 256: 3 | r.getrandbits(1) << 2, c + 264: 'upad', c + 272: r.getrandbits(3)}}
    a('run_user, then break', 'b run_user', 'run_user_asm(s, n, Cpu { csr: s2.csr.insert(PRMD, prmd).insert(CRMD, (s2.csr[CRMD] & !7u64) | (prmd & 7)), ..s2 }) && s2.csr[PRMD] & 7 == prmd & 7', ru,
      lambda p, q: dict(prmd=u64(int.from_bytes(bytes(p.f['mem'].get(p.f['x'].get(A0).n + 256 + i).n for i in range(8)), 'little'))), end='upad')
    return C

def main():
    mods = modules(); C = cases(); res, _ = run(C); return report('la64', C, res, mods)

def modules(text=None):
    ov = {}
    M = Module('loongarch', 'common', override=ov, text=text, universe=sorted(set(range(-1, 40)) | set(CSRS)))
    M.ghost = {'k'}
    BASE.update(M.run('cpu0()', {}).f)
    return [M]

if __name__ == '__main__': main()
