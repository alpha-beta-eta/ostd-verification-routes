"""a64.py: the helpers of arm.rs and arm_sys.rs against qemu-system-aarch64."""
from harness import *

MEMW = 160
SCR = 0x80000000 - 8 * MEMW                  # the page after SCR is not mapped
HOLE, ALIAS = 0x80000000, 0xC0000000         # address + ALIAS: the same RAM, for EL0
# number in the spec, name for the assembler, writable by the runner
SYS = [(101, 'esr_el1', 1), (102, 'far_el1', 1), (103, 'vbar_el1', 1), (104, 'tpidr_el1', 1), (105, 'ttbr0_el1', 1), (106, 'ttbr1_el1', 1), (107, 'tcr_el1', 1),
       (108, 'mair_el1', 1), (109, 'sctlr_el1', 1), (110, 'cpacr_el1', 1), (114, 'elr_el1', 1), (115, 'spsr_el1', 1), (116, 'sp_el0', 1), (117, 'tpidr_el0', 1),
       (208, 'cntkctl_el1', 1), (210, 'cntv_cval_el0', 1), (209, 'cntv_ctl_el0', 1), (111, 'cntfrq_el0', 0), (113, 'ctr_el0', 0), (207, 'vmpidr_el2', 0),
       (200, 'S3_0_C12_C12_5', 1), (201, 'S3_0_C4_C6_0', 1), (202, 'S3_0_C12_C12_3', 1), (203, 'S3_0_C12_C12_4', 1), (204, 'S3_0_C12_C12_7', 1), (112, 'cntvct_el0', 0)]
NSYS = len(SYS)
IN_SYS, OUT_SYS = 64 + 36, 64 + 38
IN_FIX = IN_SYS + NSYS
IN_W, OUT_W = IN_FIX + 2 + MEMW, OUT_SYS + 2 * NSYS + MEMW
BRK = 0x3c

def src(p): return re.sub(r'\.pushsection.*?\.popsection', '', (OSTD / 'arm' / p).read_text(), flags=re.S)
def files():
    out = [(f'ostd{i}.S', src(p)) for i, p in enumerate(['mm/memcpy_fallible.S', 'mm/memset_fallible.S', 'mm/atomic_load_fallible.S', 'mm/atomic_cmpxchg_fallible.S',
                                                        'cpu/fpu.S', 'task/switch.S', 'trap/trap.S'])]
    for i, l in enumerate(['memcpy_exit', 'memset_exit', 'load_fault', 'cmpxchg_fault']): out[i] = (out[i][0], out[i][1] + f'\n.globl {l}\n')
    t = src('trap/trap.S')
    out[6] = (out[6][0], t + '\n.globl ktr\n.set ktr, after_handler\n')
    if t.count('bl      trap_handler\n') != 1 or t.count('eret') != 1: raise SystemExit('trap.S changed')
    out[6] = (out[6][0], out[6][1].replace('bl      trap_handler\n', 'bl      trap_handler\nafter_handler:\n'))
    out.append(('pre.S', out[6][1].replace('ktr', 'ktr_p').replace('run_user', 'run_user_p').replace('__vectors', '__vectors_p').replace('eret', '.globl eretpc\neretpc: brk #1')))
    out.append(('stub.S', '.text\n.globl trap_handler, kernel_task_entry, pad\ntrap_handler: brk #1\nkernel_task_entry: brk #1\npad: brk #1\n'))
    return out

def build(cases, recs=b''):
    d = WORK / 'a64'; d.mkdir(parents=True, exist_ok=True)
    mac = ''.join(f'.equ {k}, {v}\n' for k, v in dict(SCR=SCR, MEMW=MEMW, NSYS=NSYS, IN_SYS=8 * IN_SYS, OUT_SYS=8 * OUT_SYS, IN_FIX=8 * IN_FIX, IN_MEM=8 * (IN_W - MEMW), IN_SIZE=8 * IN_W).items())
    mac += '.macro WRSYS\n' + ''.join(f'ldr x0, [x22, #{8 * i}]\nmsr {n}, x0\n' + ('isb\n' if c == 200 else '') if w else '' for i, (c, n, w) in enumerate(SYS)) + '.endm\n'
    mac += '.macro RDSYS\n' + ''.join(f'mrs x0, {n}\nstr x0, [x22], #8\n' for _, n, _ in SYS) + '.endm\n'
    mac += ('.altmacro\n.macro P2 op, p, r, s, b, o\n\\op \\p\\r, \\p\\s, [\\b, #\\o]\n.endm\n.macro LQ r, b\nP2 ldp, q, \\r, %(\\r+1), \\b, %(\\r*16)\n.endm\n.macro SQ r, b\nP2 stp, q, \\r, %(\\r+1), \\b, %(\\r*16)\n.endm\n'
            '.macro LX r\nP2 ldp, x, \\r, %(\\r+1), x30, %(\\r*8)\n.endm\n.macro SX r\nP2 stp, x, \\r, %(\\r+1), x0, %(\\r*8)\n.endm\n')
    sn = '.arch armv8.5-a\n.text\n' + ''.join(f'.balign 4\n.globl case{i}\ncase{i}:\n{c.code}\n.globl end{i}\nend{i}: brk #1\n' for i, c in enumerate(cases))
    fs = [('run.S', mac + (HERE / 'a64.S').read_text()), ('snip.S', sn)] + files()
    (d / 'vec.bin').write_bytes(recs)
    fs.append(('vec.S', '.section .zvec, "aw"\n.balign 16\n.globl vec, out\nvec: .incbin "vec.bin"\n.section .zout, "aw", @nobits\n.balign 16\nout:\n'))
    for n, t in fs:
        (d / n).write_text(t); p = subprocess.run(['aarch64-linux-gnu-as', '-o', n + '.o', n], cwd=d, capture_output=True, text=True)
        if p.returncode: raise SystemExit(p.stderr[:3000])
    p = subprocess.run(['aarch64-linux-gnu-ld', '-z', 'noexecstack', '-Ttext=0x40200000', '--section-start=.zvec=0x41000000', '--section-start=.zout=0x50000000', '-e', '_start', '-o', 'k.elf', *[n + '.o' for n, _ in fs]], cwd=d, capture_output=True, text=True)
    if p.returncode: raise SystemExit(p.stderr[:3000])
    sym = {}
    for l in sh('aarch64-linux-gnu-nm', 'k.elf', cwd=d).decode().split('\n'):
        w = l.split()
        if len(w) == 3: sym[w[2]] = int(w[0], 16)
    return d, sym

BASE = {}
def state(x, sp, ps, fpcr, fpsr, v, sysr, mem):
    sy = {c: u64(w) for (c, _, _), w in zip(SYS, sysr)} | {100: u64(ps & 0x3c0), 300: u64(ps & 1 << 22), 301: u64(ps & 0xc), 302: u64(ps & 1), 118: u64(fpcr), 119: u64(fpsr)}
    sy |= {c: u64(0) for c in (205, 206, 211, 212, 213, 214, 215)}      # present, not captured
    return Struct('Pe', BASE | dict(x=Map({**{i: u64(w) for i, w in enumerate(x)}, 31: u64(sp)}), nzcv=u64(ps & 0xf0000000), sys=Map(sy),
                                    v=Map({i: V(w, 'nat') for i, w in enumerate(v)}), mem=Map({SCR + i: U8[b] for i, b in enumerate(mem)})))

FPCR_OK = 0x07c80000    # the bits QEMU's max CPU keeps; the spec leaves the others to fpsys()
def run(cases, seed=1):
    r = random.Random(seed); d, sym = build(cases); recs, meta = [], []
    for i, c in enumerate(cases):
        for k in range(c.n):
            x = [rnd(r) for _ in range(31)]; val = c.init(r)
            def y(b):
                if isinstance(b, str): return sym[b[1:]] + ALIAS if b[0] == '@' else sym[b]    # '@name': the address EL0 uses
                return b & (1 << 64) - 1
            for a, b in val.get('x', {}).items():
                if a != 31: x[a] = y(b)
            sp = y(val.get('x', {}).get(31, 'ustack'))
            el0 = val.get('el0', False)
            ps = r.getrandbits(4) << 28 | (0 if el0 else 0x3c5); ps = val.get('ps', ps)
            sy = {101: r.getrandbits(32), 102: rnd(r), 103: sym['vt'], 104: rnd(r), 105: sym['l1'], 106: sym['l1'], 107: 0x2B5193519,
                  108: 0xff, 109: 0x30d00800 | 0x100d, 110: 3 << 20, 114: rnd(r), 115: r.getrandbits(32), 116: rnd(r), 117: rnd(r), 208: 3, 210: 1 << 62, 209: 0,
                  200: 7, 201: 0xf0, 202: 0, 203: 0, 204: 0} | {a: y(b) for a, b in val.get('sys', {}).items()}
            v = [r.getrandbits(128) for _ in range(32)]; fc, fs = r.getrandbits(32) & FPCR_OK, r.getrandbits(32) & 0x0800009f
            mem = bytearray(r.randbytes(MEMW * 8))
            for off, b in val.get('mem', {}).items():
                b = b if isinstance(b, bytes) else y(b).to_bytes(8, 'little')
                if off < 0 or off + len(b) > len(mem): raise SystemExit(f'{c.name}: mem offset {off}')
                mem[off:off + len(b)] = b
            pc = y(val.get('pc', f'case{i}')) if not el0 else y('@' + val.get('pc', f'case{i}'))
            recs.append(b''.join(w.to_bytes(16, 'little') for w in v) + struct.pack(f'<{36 + NSYS + 2}Q', *x, sp, pc, ps, fc, fs, *[sy.get(c_, 0) for c_, _, _ in SYS], y(val.get('fix', 0)), 0) + mem)
            meta.append((i, x, sp, ps, fc, fs, v, bytes(mem), pc))
    d, _ = build(cases, struct.pack('<QQ', len(recs), 0) + b''.join(recs))
    out = d / 'out.bin'; out.unlink(missing_ok=True)
    try: subprocess.run(['qemu-system-aarch64', '-M', 'virt,virtualization=on,gic-version=3', '-cpu', 'max', '-m', '1G', '-kernel', 'k.elf', '-display', 'none', '-monitor', 'none', '-serial', f'file:{out}'],
                        cwd=d, timeout=60, check=True, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired: raise SystemExit(f'a64: qemu timed out, {out.stat().st_size} bytes of output')
    b = out.read_bytes()
    if len(b) != len(recs) * OUT_W * 8: raise SystemExit(f'a64: {len(b)} bytes of output, expected {len(recs) * OUT_W * 8}')
    res = {c.name: [] for c in cases}
    for k, (i, x, sp, ps, fc, fs, v, mem, pc) in enumerate(meta):
        o = b[k * OUT_W * 8:(k + 1) * OUT_W * 8]
        v2 = [int.from_bytes(o[16 * j:16 * j + 16], 'little') for j in range(32)]
        w = struct.unpack_from(f'<{OUT_W - 64 - MEMW}Q', o, 512)
        s1 = w[38:38 + NSYS]; s2r = w[38 + NSYS:38 + 2 * NSYS]
        s = state(x, sp, ps, fc, fs, v, s1, mem); s2 = state(w[:31], w[31], w[33], w[36], w[37], v2, s2r, o[-MEMW * 8:])
        if 'cntvct' not in cases[i].name: s2.f['sys'].base[112] = s.f['sys'].base[112]    # time passes
        s.pc, s2.pc, s2.ps = pc, w[32], w[33]
        end = cases[i].end or f'end{i}'; want = [y(e) for e in ([end] if isinstance(end, str) else end)]
        res[cases[i].name].append((s, s2, 'end' if w[34] >> 26 == BRK and w[32] in want else f'stopped by esr {w[34]:#x} at {w[32]:#x}; esr_el1 {s2r[0]:#x} elr_el1 {s2r[10]:#x}'))
    return res, sym

# ---------------------------------------------------------------- cases
def mix(*ds):
    out = {}
    for d in ds:
        for k, v in d.items(): out[k] = {**out.get(k, {}), **v} if isinstance(v, dict) else v
    return out
def ld(st, a, n=8): return int.from_bytes(bytes(st.f['mem'].get(a + i).n for i in range(n)), 'little')
def reg(st, n): return st.f['x'].get(n).n
SV = {n: c for c, n, _ in SYS}

def cases():
    C = []
    E = lambda p, q: dict(obs=lambda j: p.f['mem'].get(reg(p, 1) + j.n), pc=u64(p.pc), pc2=u64(q.pc), el0=(q.ps & 0xf) == 0)
    def a(name, code, expr, init=lambda r: {}, env=lambda p, q: {}, **k): C.append(Case(name, code, expr, init, lambda p, q: {**E(p, q), **env(p, q)}, **k))
    ptr = lambda g, al=1, lo=0, hi=1200: lambda r: {'x': {g: SCR + r.randrange(lo, hi) // al * al}}
    ev = lambda *e: 'Pe { ev: seq![%s], ..s2 }' % ', '.join('Ev::' + x for x in e)
    # system registers
    for n, f in (('tpidr_el1', 'get_base'), ('ttbr0_el1', 'read_ttbr'), ('cntfrq_el0', 'read_cntfrq'), ('ctr_el0', 'read_ctr'), ('mpidr_el1', 'read_affinity')):
        a(f'mrs x7, {n}', f'mrs x7, {n}', f'{f}_asm(s, 7, s2)', n=20)
    a('mrs x7, daif', 'mrs x7, daif', 'read_daif_asm(s, 7, s2)', lambda r: {'ps': 5 | r.getrandbits(4) << 6 | r.getrandbits(4) << 28})
    a('mrs x7, esr_el1', 'mrs x7, esr_el1', 'read_esr_asm(s, 7, s.sys[ESR_EL1], s2)'); a('mrs x7, far_el1', 'mrs x7, far_el1', 'read_far_asm(s, 7, s.sys[FAR_EL1], s2)')
    for n, num in (('tpidr_el1', 104), ('tpidr_el0', 117), ('sp_el0', 116), ('elr_el1', 114), ('far_el1', 102)):
        a(f'msr {n}, x7', f'msr {n}, x7', f's2 == msr(s, {num}, 7)')
    a('msr spsr_el1, x7', 'msr spsr_el1, x7', 's2 == msr(s, SPSR_EL1, 7)', lambda r: {'x': {7: r.getrandbits(32)}})
    a('msr vbar_el1, aligned', 'msr vbar_el1, x7', 'set_vbar_asm(s, 7, Pe { sw: Sw { vec: true, ..s2.sw }, ..s2 })', lambda r: {'x': {7: rnd(r) & ~0x7ff}})
    a('msr vbar_el1, any value', 'msr vbar_el1, x7', 'set_vbar_asm(s, 7, Pe { sw: Sw { vec: true, ..s2.sw }, ..s2 })', diff='VBAR_EL1 的低 11 位是 RES0, 读回来是 0; 前提要求按 2048 字节对齐')
    for op, f in (('daifset', 'daifset'), ('daifclr', 'daifclr')):
        for im in (2, 15, 5): a(f'msr {op}, #{im}', f'msr {op}, #{im}', f's2 == {f}(s, {im})', lambda r: {'ps': 5 | r.getrandbits(4) << 6})
    a('enable_local', 'msr daifclr, #2', 'enable_local_asm(s, s2)'); a('disable_local', 'msr daifset, #2', 'disable_local_asm(s, s2)', lambda r: {'ps': 5 | r.getrandbits(4) << 6})
    a('enable_fpu', 'mov x7, #(3 << 20)\nmsr cpacr_el1, x7\nisb', f'enable_fpu_asm(s, 7, {ev("Isb")})', lambda r: {'sys': {110: 0}})
    a('enable_el0_counter', 'mov x7, #(1 << 1)\nmsr cntkctl_el1, x7\nisb', f'enable_el0_counter_asm(s, 7, {ev("Isb")})')
    a('enable_timer', 'mov x7, #1\nmsr cntv_ctl_el0, x7', 'enable_timer_asm(s, 7, s2)'); a('set_timer_cval', 'msr cntv_cval_el0, x7', 'set_timer_cval_asm(s, 7, s2)')
    a('read_cntvct', 'mrs x7, cntvct_el0', 'read_cntvct_asm(s, 7, s2.x[7], s2)')
    a('timer condition (ISTATUS)', 'mov x7, #1\nmsr cntv_ctl_el0, x7\nisb\nmrs x8, cntvct_el0\nmrs x9, cntv_ctl_el0', '(s2.x[9] & 4 != 0) == (s2.x[8] >= s2.sys[CNTV_CVAL_EL0])', lambda r: {'sys': {210: r.choice([0, 1, 1 << 62, 1 << 40])}})
    a('set_ttbr', 'msr ttbr0_el1, x7\nmsr ttbr1_el1, x7\nisb', f'set_ttbr_asm(s, 7, {ev("Isb")})', lambda r: {'x': {7: 'l1'}}, n=5)
    a('init_cpu_interfaces', 'mrs x7, S3_0_C12_C12_5\norr x7, x7, #1\nmsr S3_0_C12_C12_5, x7\nisb\nmov x7, #0xff\nmsr S3_0_C4_C6_0, x7\nmov x7, #7\nmsr S3_0_C12_C12_3, x7\nisb\n'
      'mrs x7, S3_0_C12_C12_4\nand x7, x7, #~2\nmsr S3_0_C12_C12_4, x7\nisb\nmov x7, #1\nmsr S3_0_C12_C12_7, x7\nisb', f'init_cpu_interfaces_asm(s, keep, 7, s.sys[ICC_CTLR_EL1], {ev("Isb", "Isb", "Isb", "Isb")}) && gic_ready(s2) && s2.sys[ICC_IGRPEN1_EL1] & 1 == 1 && s2.sys[ICC_PMR_EL1] > 0x80',
      env=lambda p, q: dict(keep=lambda c, v: q.f['sys'].get(c.n)), n=10)
    a('read_iar, nothing pending', 'mrs x7, S3_0_C12_C12_0', 'read_iar_asm(s, g, 7, s2.x[7], s2, g) && intid_special(s2.x[7])', env=lambda p, q: dict(g=Struct('GicCpu', dict(active=()))), n=5)
    # integer and memory instructions
    def cmpv(r): v = rnd(r); return {'x': {1: v, 4: r.choice([v, v ^ 1 << 40, rnd(r), v ^ 1 << 31])}}
    a('cmp w1, w4', 'cmp w1, w4', 's2 == Pe { nzcv: cmp32(s.x[1] as u32, s.x[4] as u32), ..s }', cmpv, n=300)
    a('cmp x1, #2 (small)', 'cmp x1, #2', 's2 == Pe { nzcv: cmp32(s.x[1] as u32, 2), ..s }', lambda r: {'x': {1: r.randrange(4)}})
    a('mov x4, #-1; movk', 'mov x0, #3\nmovk x0, #2, lsl #16', 's2 == setx(s, 0, trap_num(3, 2))')
    a('ldrb w3, [x1], #1', 'ldrb w3, [x1], #1', 's2 == setx(setx(s, 3, s.mem[s.x[1] as int] as u64), 1, (s.x[1] + 1) as u64)', ptr(1))
    a('strb w3, [x0], #1', 'strb w3, [x0], #1', 's2 == setx(Pe { mem: store_byte(s.mem, s.x[0] as int, s.x[3] as u8), ..s }, 0, (s.x[0] + 1) as u64)', ptr(0))
    a('ldxr w4, [x0]', 'ldxr w4, [x0]', 's2 == setx(s, 4, rd(s.mem, s.x[0] as int, 4) as u64)', ptr(0, 4))
    a('ldxr; stxr succeeds', 'ldxr w4, [x0]\nstxr w5, w2, [x0]', 's2 == setx(setx(Pe { mem: wr(s.mem, s.x[0] as int, 4, s.x[2] as u32 as nat), ..s }, 4, rd(s.mem, s.x[0] as int, 4) as u64), 5, 0)', ptr(0, 4))
    a('stxr without reservation', 'clrex\nstxr w5, w2, [x0]', 's2 == setx(s, 5, 1)', ptr(0, 4))
    a('ldr w0, [x0]', 'ldr w0, [x0]', 's2 == setx(s, 0, rd(s.mem, s.x[0] as int, 4) as u64)', ptr(0))
    for op in ('ivac', 'cvac'): a(f'dc {op}: registers', f'dc {op}, x7\ndsb sy', 's2 == s', ptr(7), n=10)
    # whole functions
    def cp(r):
        n = r.choice([0, 1, 2, 7, 33, 100]); return {'x': {0: SCR + r.randrange(0, 400), 1: SCR + r.randrange(520, 1100), 2: n, 30: 'pad'}}
    k = lambda p, q: dict(k=V(reg(p, 2) - reg(q, 0), 'nat'))
    a('__memcpy_fallible', 'b __memcpy_fallible', 'memcpy_fallible_asm(s, k, obs, false, s2)', cp, k, end='pad')
    a('__memset_fallible', 'b __memset_fallible', 'memset_fallible_asm(s, k, s2)', cp, k, end='pad')
    def cpf(which, fix):
        def go(r):
            o = r.randrange(1, 60); v = cp(r); v['x'] |= {2: o + r.randrange(1, 60), which: HOLE - o}
            if which == 0: v['x'][1] = SCR + r.randrange(0, 900)
            return mix(v, {'sys': {103: 'vfix'}, 'fix': fix})
        return go
    a('__memcpy_fallible, fault in src', 'b __memcpy_fallible', 'memcpy_fallible_asm(s, k, obs, false, s2) && k < s.x[2]', cpf(1, 'memcpy_exit'), k, end='pad')
    a('__memcpy_fallible, fault in dst', 'b __memcpy_fallible', 'memcpy_fallible_asm(s, k, obs, true, s2) && k < s.x[2]', cpf(0, 'memcpy_exit'), k, end='pad')
    a('__memset_fallible, fault', 'b __memset_fallible', 'memset_fallible_asm(s, k, s2) && k < s.x[2]', cpf(0, 'memset_exit'), k, end='pad')
    v32 = lambda p, q: dict(v=V(ld(p, reg(p, 0), 4), 'u32'))
    lr = {'x': {30: 'pad'}}
    flt = lambda fix: lambda r: {'x': {0: HOLE + r.randrange(0, 1 << 20) * 4, 30: 'pad'}, 'sys': {103: 'vfix'}, 'fix': fix}
    a('__atomic_load_fallible', 'b __atomic_load_fallible', 'atomic_load_fallible_asm(s, Some(v), s2)', lambda r: mix(ptr(0, 4)(r), lr), v32, end='pad')
    a('__atomic_load_fallible, fault', 'b __atomic_load_fallible', 'atomic_load_fallible_asm(s, None, s2)', flt('load_fault'), end='pad')
    def cas(r):
        v, o = rnd(r) & 0xffffffff, r.randrange(0, 300) * 4
        return mix(lr, {'x': {0: SCR + o, 1: r.choice([v, v | rnd(r) << 32, rnd(r)])}, 'mem': {o: v.to_bytes(4, 'little')}})
    a('__atomic_cmpxchg_fallible', 'b __atomic_cmpxchg_fallible', 'atomic_cmpxchg_fallible_asm(s, 0, CasEnd::Done(v), s2)', cas, v32, end='pad', n=100)
    a('__atomic_cmpxchg_fallible, fault', 'b __atomic_cmpxchg_fallible', 'atomic_cmpxchg_fallible_asm(s, 0, CasEnd::LoadFault, s2)', flt('cmpxchg_fault'), end='pad')
    fctx = lambda r: mix(lr, {'x': {0: SCR + 16 * r.randrange(0, 40)}})
    a('save_fpsimd_context', 'b save_fpsimd_context', 'fpu_save_asm(s, s2)', fctx, end='pad')
    a('load_fpsimd_context', 'b load_fpsimd_context', 'fpu_load_asm(s, s2)', fctx, end='pad')
    a('fpsys is idempotent and 32-bit', 'msr fpsr, x1\nmsr fpcr, x2\nmrs x3, fpsr\nmrs x4, fpcr\nmsr fpsr, x3\nmsr fpcr, x4\nmrs x5, fpsr\nmrs x6, fpcr', 's2.x[3] == s2.x[5] && s2.x[4] == s2.x[6] && s2.x[3] <= u32::MAX && s2.x[4] <= u32::MAX', n=100)
    def sw(r):
        cur, nxt, sp1 = 8 * r.randrange(0, 20), 8 * r.randrange(40, 60), 16 * r.randrange(0, 70)
        return {'x': {1: SCR + cur, 0: SCR + nxt, 31: SCR + 16 * r.randrange(0, 70)}, 'mem': {nxt + 88: SCR + sp1, nxt + 96: 'pad'}}
    a('context_switch', 'b context_switch', 'context_switch_asm(s, s2)', sw, end='pad'); a('first_context_switch', 'b first_context_switch', 'first_context_switch_asm(s, s2)', sw, end='pad')
    a('kernel_task_entry_wrapper', 'b kernel_task_entry_wrapper', 's2 == setx(s, LR, s2.x[LR])', end='kernel_task_entry')
    # exceptions
    spsr = lambda r, el0: r.getrandbits(4) << 28 | r.getrandbits(4) << 6 | r.getrandbits(1) << 22 | (0 if el0 else 5)
    a('eret to EL1', 'eret', 's2 == eret(s).0 && pc2 == eret(s).1', lambda r: {'sys': {114: 'pad', 115: spsr(r, 0)}}, end='pad', n=80)
    a('eret to EL0', 'eret', 's2 == Pe { sys: s2.sys, ..eret(s).0 } && el0 && pc2 == eret(s).1 && s2.sys[DAIF] == eret(s).0.sys[DAIF] && s2.sys[PAN] == eret(s).0.sys[PAN] && s2.sys == eret(s).0.sys.insert(CURRENTEL, 0).insert(SPSEL, 0)',
      lambda r: {'sys': {114: '@pad', 115: spsr(r, 1)}}, end='@pad', n=80)
    tk = 'takes_trap(s, (pc + 4) as u64, s2) && s2.sys[DAIF] == SPSR_DAIF && s2.sys[TPIDR_EL0] == s.sys[TPIDR_EL0] && s2.sys[SP_EL0] == s.sys[SP_EL0]'
    a('svc in EL1', 'svc #0', tk + ' && s2.sys[PAN] == pan_at_entry(s.sys[SCTLR_EL1], s2.sys[SPSR_EL1])', lambda r: {'ps': spsr(r, 0), 'sys': {109: 0x30500800 | 0x100d | r.getrandbits(1) << 23}}, end='vt_10', n=80)
    a('svc in EL0', 'svc #0', tk + ' && s2.sys[PAN] == pan_at_entry(s.sys[SCTLR_EL1], s2.sys[SPSR_EL1]) && s2.sys[SPSR_EL1] & 0x1f == 0', lambda r: {'el0': True, 'ps': spsr(r, 1), 'sys': {109: 0x30500800 | 0x100d | r.getrandbits(1) << 23}}, end='vt_20', n=80)
    ksp = lambda r: {31: SCR + 16 * r.randrange(20, 80)}
    a('trap from EL1, up to trap_handler', 'b __vectors + 0x200', 'trap_from_kernel_asm(s, 1, 0, s2.x[LR], s2)', lambda r: {'x': ksp(r)}, end='trap_handler')
    a('irq vector from EL1', 'b __vectors + 0x280', 'trap_from_kernel_asm(s, 1, 1, s2.x[LR], s2)', lambda r: {'x': ksp(r)}, end='trap_handler')
    def fu(r): f, ks = 16 * r.randrange(20, 30), 16 * r.randrange(50, 70); return {'x': {31: SCR + f}, 'mem': {f - 304 + 8: SCR + ks, ks + 88: 'pad'}}
    a('trap from EL0', 'b __vectors + 0x400', 'trap_from_user_asm(s, 2, 0, s2)', fu, end='pad'); a('irq vector from EL0', 'b __vectors + 0x480', 'trap_from_user_asm(s, 2, 1, s2)', fu, end='pad')
    a('return to EL1, up to eret', 'b ktr_p', 's2 == kernel_trap_return(s)', lambda r: {'x': {31: SCR + 16 * r.randrange(0, 60)}}, end='eretpc')
    ru = lambda r: {'x': {0: SCR + 16 * r.randrange(0, 20), 31: SCR + 16 * r.randrange(50, 80)}}
    a('run_user, up to eret', 'b run_user_p', 'run_user_asm(s, s2)', ru, end='eretpc')
    def ru2(r): v = ru(r); o = v['x'][0] - SCR; v['mem'] = {o + 16: '@pad', o + 24: spsr(r, 1)}; return v
    a('run_user with eret', 'b run_user', 'user_entered(Pe { mem: s2.mem, ..s }, s.x[0] as int, s2) && el0 && pc2 == s2.sys[ELR_EL1] && s2.nzcv == s2.sys[SPSR_EL1] & SPSR_NZCV', ru2, end='@pad')
    return [c for c in C if c]

def main():
    mods = modules(); C = cases(); res, _ = run(C); return report('a64', C, res, mods)

def modules(text=None):
    ov = {'cache_wf': lambda s: True, 'max_user': lambda: Int(1 << 47), 'feat_pan': lambda: True, 'fpsys': lambda c, v: M.post.f['sys'].get(c.n), 'vectors_addr': lambda: M.post.f['sys'].get(103),
          'kernel_kept': lambda s, a, b: True, 'normal_wb': lambda a, n: True}
    U = sorted(set(range(-1, 40)) | {c for c, _, _ in SYS} | {100, 118, 119, 300, 301, 302, 205, 206, 211, 212, 213, 214, 215})
    M = Module('arm', 'arm_sys', 'arm_state', 'common', override=ov, text=text, universe=U); M.witness = {'e': lambda env: env['s2']}
    M.ghost = {'sw'}
    BASE.update(M.run('pe0()', {}).f)
    return [M]

if __name__ == '__main__': main()
