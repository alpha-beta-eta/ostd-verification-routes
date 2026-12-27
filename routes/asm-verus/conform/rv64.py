"""rv64.py: the helpers of riscv.rs against qemu-system-riscv64."""
from harness import *

SCR, PT, MEMW = 0x87000000, 0x87010000, 80
SC = dict(SSTATUS=0x100, STVEC=0x105, SSCRATCH=0x140, SEPC=0x141, SIP=0x144, SATP=0x180, STIMECMP=0x14D, SIE_=0x104, SCAUSE=0x142, STVAL=0x143)
HC = [0x200, 0x204, 0x205, 0x240, 0x241, 0x242, 0x243, 0x244, 0x280, 0x24D, 0x600, 0x602, 0x603, 0x604, 0x605, 0x606, 0x607, 0x60a,
      0x643, 0x644, 0x645, 0x64a, 0x680, 0xe12]
CSRS = [0x14D, 0x100, 0x105, 0x140, 0x141, 0x144, 0x180, 0x104, 0x142, 0x143] + HC
IN_W, OUT_W = 32 + len(CSRS) + 33 + MEMW, 2 * len(CSRS) + 32 + 33 + 3 + MEMW

def src(p, **consts):
    t = (OSTD / 'riscv' / p).read_text()
    for k, v in consts.items(): t = t.replace('{%s}' % k, str(v))
    return re.sub(r'\.pushsection.*?\.popsection', '', t, flags=re.S)
def files():
    c = dict(SSTATUS_SUM=1 << 18, SSTATUS_FS_MASK=3 << 13)
    out = []
    for i, p in enumerate(['mm/memcpy_fallible.S', 'mm/memset_fallible.S', 'mm/atomic_load_fallible.S', 'mm/atomic_cmpxchg_fallible.S',
                           'cpu/fpu.S', 'task/switch.S', 'trap/trap.S']):
        out.append((f'ostd{i}.S', src(p, **c)))
    t = src('trap/trap.S', **c).replace('run_user', 'run_user_').replace('trap_entry', 'trap_entry_').replace('.extern trap_handler', '')
    out.append(('presret.S', re.sub(r'\bsret\b', '.globl sretpc\nsretpc: ebreak', t)))
    out.append(('stub.S', '.text\n.globl trap_handler, kernel_task_entry\ntrap_handler: ebreak\nkernel_task_entry: ebreak\n'))
    return out

def build(cases, recs=None):
    WORK.mkdir(parents=True, exist_ok=True); d = WORK / 'rv64'; d.mkdir(exist_ok=True)
    mac = f'.equ SCR, {SCR}\n.equ PT, {PT}\n.equ MEMW, {MEMW}\n.equ IN_FCSR, {256 + 8 * len(CSRS)}\n.equ IN_MEM, {(IN_W - MEMW) * 8}\n.equ IN_SIZE, {IN_W * 8}\n'
    mac += '.macro WRCSR\n' + ''.join(f'ld t0, {8 * i}(s3)\n' + (f'csrw {c}, t0\n' if c != 0xe12 else '') for i, c in enumerate(CSRS)) + '.endm\n'
    mac += '.macro RDCSR\n' + ''.join(f'csrr t0, {c}\nsd t0, {8 * i}(s3)\n' for i, c in enumerate(CSRS)) + f'addi s3, s3, {8 * len(CSRS)}\n.endm\n'
    mac += '.macro LOADF\n' + ''.join(f'fld f{i}, {8 * i}(s3)\n' for i in range(32)) + '.endm\n'
    mac += '.macro SAVEF\n' + ''.join(f'fsd f{i}, {8 * i}(s3)\n' for i in range(32)) + 'addi s3, s3, 256\n.endm\n'
    sn = '.option norelax\n.option arch, +d, +zicsr, +h, +sstc, +zicbom, +zkr\n.text\n' + ''.join(
        f'.balign 4\n.globl case{i}\ncase{i}:\n{c.code}\n.globl end{i}\nend{i}: ebreak\n' for i, c in enumerate(cases))
    fs = [('run.S', mac + (HERE / 'rv64.S').read_text()), ('snip.S', sn)] + files()
    (d / 'vec.bin').write_bytes(recs or b'')
    fs.append(('vec.S', '.section .zvec, "aw"\n.balign 8\n.globl vec, out\nvec: .incbin "vec.bin"\n.balign 8\n.section .zout, "aw", @nobits\n.balign 8\nout:\n'))
    for n, t in fs:
        (d / n).write_text(t)
        sh('riscv64-linux-gnu-as', '-march=rv64gc', '-o', n + '.o', n, cwd=d)
    sh('riscv64-linux-gnu-ld', '--no-relax', '-Ttext=0x80000000', '--section-start=.zvec=0x80100000', '--section-start=.zout=0x81000000', '-e', '_start', '-o', 'k.elf',
       *[n + '.o' for n, _ in fs], cwd=d)
    sym = {}
    for l in sh('riscv64-linux-gnu-nm', 'k.elf', cwd=d).decode().split('\n'):
        w = l.split()
        if len(w) == 3: sym[w[2]] = int(w[0], 16)
    return d, sym

BASE = {}   # hart0(), so that ghost fields the machine does not have are carried along unchanged
def state(x, csr, fcsr, f, mem):
    return Struct('Hart', BASE | dict(x=Map({i: u64(v) for i, v in enumerate(x) if i}), f=Map({i: V(v, 'nat') for i, v in enumerate(f)}), fcsr=u64(fcsr),
                               csr=Map({c: u64(v) for c, v in zip(CSRS, csr)}), mem=Map({SCR + i: U8[b] for i, b in enumerate(mem)}),
                               cache=Map({}), dirty=Set.of(()), dram=Map({})))

def run(cases, seed=1, cpu='rv64,h=true,sstc=true,zicbom=true,zkr=true,d=true,sv57=false'):
    r = random.Random(seed); d, sym = build(cases)
    recs, meta = [], []
    for i, c in enumerate(cases):
        for k in range(c.n):
            x = [rnd(r) for _ in range(32)]; x[0] = sym[f'case{i}']
            v = dict(c.init(r))
            for a, b in v.get('x', {}).items(): x[a] = (sym[b] if isinstance(b, str) else b) & (1 << 64) - 1
            cs = {0x100: r.getrandbits(64), 0x140: rnd(r), 0x141: rnd(r), 0x142: r.getrandbits(4), 0x143: rnd(r), 0x105: rnd(r) & ~3, 0x14D: (1 << 64) - 1}
            cs |= v.get('csr', {}); csr = [cs.get(q, 0) & (1 << 64) - 1 for q in CSRS]
            f = [r.getrandbits(64) for _ in range(32)]; fc = r.getrandbits(8) & 0x9f
            mem = bytearray(r.randbytes(MEMW * 8))
            for off, b in v.get('mem', {}).items():
                if isinstance(b, str): b = sym[b]
                if isinstance(b, int): b = (b & (1 << 64) - 1).to_bytes(8, 'little')
                mem[off:off + len(b)] = b
            recs.append(struct.pack(f'<{IN_W - MEMW}Q', *x, *csr, fc, *f) + mem); meta.append((i, x, fc, f, bytes(mem)))
    d, _ = build(cases, struct.pack('<Q', len(recs)) + b''.join(recs))
    out = d / 'out.bin'; out.unlink(missing_ok=True)
    subprocess.run(['qemu-system-riscv64', '-M', 'virt', '-cpu', cpu, '-m', '128M', '-bios', 'none', '-kernel', 'k.elf', '-display', 'none',
                    '-monitor', 'none', '-serial', f'file:{out}'], cwd=d, timeout=100, check=True, stdin=subprocess.DEVNULL)
    b = out.read_bytes()
    if len(b) != len(recs) * OUT_W * 8: raise SystemExit(f'rv64: {len(b)} bytes of output, expected {len(recs) * OUT_W * 8}')
    res = {c.name: [] for c in cases}; nc = len(CSRS)
    for k, (i, x, fc, f, mem) in enumerate(meta):
        w = struct.unpack_from(f'<{OUT_W - MEMW}Q', b, k * OUT_W * 8); m2 = b[(k * OUT_W + OUT_W - MEMW) * 8:(k + 1) * OUT_W * 8]
        s = state(x, w[:nc], fc, f, mem); q = w[nc + 32 + nc:]
        s2 = state(w[nc:nc + 32], w[nc + 32:nc + 32 + nc], q[0], q[1:33], m2)
        cause, epc, mst = q[33], q[34], q[35]; end = cases[i].end or f'end{i}'
        s2.mpp = mst >> 11 & 3; s2.pc = epc
        want = [sym[e] for e in ([end] if isinstance(end, str) else end)]
        res[cases[i].name].append((s, s2, 'end' if cause == 3 and epc in want else f'stopped by cause {cause:#x} at {epc:#x}'))
    return res, sym

# ---------------------------------------------------------------- cases
A0, A1, A2, T0, T1, T2, SP, RA = 10, 11, 12, 5, 6, 7, 2, 1
def mix(*ds):
    out = {}
    for d in ds:
        for k, v in d.items(): out[k] = {**out.get(k, {}), **v}
    return out
def ptr(r, reg, lo=0, hi=600, al=1): return {'x': {reg: SCR + r.randrange(lo, hi) // al * al}}

def cases():
    C = []
    a = lambda *p, **k: C.append(Case(*p, **k))
    a('mv', 'mv x6, gp', 's2 == setx(s, 6, gx(s, GP))')
    a('mv from x0', 'mv x6, x0', 's2 == setx(s, 6, gx(s, 0))')
    a('write to x0', 'mv x0, x6', 's2 == setx(s, 0, gx(s, 6))')
    a('get_base', 'mv x7, gp', 'get_base_asm(s, 7, s2)')
    a('csrrw sscratch', 'csrrw x6, sscratch, x7', 's2 == csrrw(s, 6, SSCRATCH, gx(s, 7))')
    a('csrrw rd = rs', 'csrrw sp, sscratch, sp', 's2 == csrrw(s, SP, SSCRATCH, gx(s, SP))')
    a('csrrw rs = x0', 'csrrw x5, sscratch, x0', 's2 == csrrw(s, 5, SSCRATCH, gx(s, 0))')
    a('csrw sscratch', 'csrw sscratch, x7', 's2 == csrw(s, SSCRATCH, gx(s, 7))')
    a('csrs sscratch', 'csrs sscratch, x7', 's2 == csrs(s, SSCRATCH, gx(s, 7))')
    a('csrc sscratch', 'csrc sscratch, x7', 's2 == csrc(s, SSCRATCH, gx(s, 7))')
    a('csrrc sscratch', 'csrrc x6, sscratch, x7', 's2 == setx(csrc(s, SSCRATCH, gx(s, 7)), 6, s.csr[SSCRATCH])')
    a('csrr sepc', 'csrr x7, sepc', 's2 == setx(s, 7, s.csr[SEPC])')
    a('csrs/csrc sstatus.SUM', 'li t1, 1 << 18\ncsrs sstatus, t1', 's2 == csrs(setx(s, T1, SUM), SSTATUS, SUM)')
    a('csrc sstatus.SUM', 'li t1, 1 << 18\ncsrc sstatus, t1', 's2 == csrc(setx(s, T1, SUM), SSTATUS, SUM)')
    a('csrc sstatus.FS|SUM', 'li t3, (3 << 13) | (1 << 18)\ncsrrc t1, sstatus, t3',
      's2 == setx(csrc(setx(s, 28, FS | SUM), SSTATUS, FS | SUM), T1, s.csr[SSTATUS])', diff='清 FS 时硬件同时清只读位 SD, csrc 不清')
    a('  same, SD masked', 'li t3, (3 << 13) | (1 << 18)\ncsrrc t1, sstatus, t3',
      's2.csr[SSTATUS] & !SD == csrc(s, SSTATUS, FS | SUM).csr[SSTATUS] & !SD && s2.x[T1] == s.csr[SSTATUS]')
    a('csrs sstatus.FS', 'li t1, 3 << 13\ncsrs sstatus, t1', 's2 == csrs(setx(s, T1, FS), SSTATUS, FS)', diff='置 FS 为 Dirty 时硬件同时置 SD, csrs 不置')
    a('csrs FS, csrc FS', 'li t1, 3 << 13\ncsrs sstatus, t1\ncsrc sstatus, t1', 'fs_off(s.csr[SSTATUS], s2.csr[SSTATUS])')
    a('csrw sstatus, any value', 'csrw sstatus, x7', 's2 == csrw(s, SSTATUS, sstatus_wr(s.csr[SSTATUS], gx(s, 7)))')
    a('  writable bits', 'csrw sstatus, x7', f's2.csr[SSTATUS] & 0xc6122u64 == gx(s, 7) & 0xc6122u64')
    a('csrw sepc, any value', 'csrw sepc, x7', 's2 == csrw(s, SEPC, gx(s, 7))', diff='sepc 的第 0 位恒为 0; run_user 和 trap_return 里已写 & !1')
    a('csrw sepc & !1', 'csrw sepc, x7', 's2 == csrw(s, SEPC, gx(s, 7) & !1)')
    a('csrw stvec, aligned', 'csrw stvec, x7', 'set_stvec_asm(s, 7, s2)', lambda r: {'x': {7: rnd(r) & ~3}})
    a('csrw stvec, any value', 'csrw stvec, x7', 'set_stvec_asm(s, 7, s2)', diff='模式位 2, 3 是保留值, 硬件不接受; 前提 entry % 4 == 0 排除了这种情况')
    a('clear_sscratch', 'csrw sscratch, zero', 'clear_sscratch_asm(s, s2)')
    a('set_stimecmp', 'csrrw x5, stimecmp, x7', 'set_stimecmp_asm(s, 5, 7, Hart { csr: s2.csr.insert(0x645, s.csr[0x645]), ..s2 })')  # QEMU shows STIP in hvip too
    a('stimecmp and sip.STIP', 'csrrw x5, stimecmp, x7\ncsrr x6, sip', '(s2.x[6] & 0x20 != 0) == stip(s2, now)', lambda r: {'x': {7: r.choice([0, 1, 2**64 - 1, 1 << 62])}}, env=lambda p, q: dict(now=u64(1 << 40)))
    a('read_seed', 'csrrw x5, seed, zero', 'read_seed_asm(s, 5, s2.x[5], s2)', diff='QEMU 10.2.1 读出的高 32 位全为 1, 即把 32 位值做了符号扩展; Sail 是零扩展, 规约 seed_value 与 Sail 一致')
    a('  low 32 bits, upper half is a sign copy', 'csrrw x5, seed, zero', 's2.x[5] == sext32(s2.x[5] as u32) && read_seed_asm(s, 5, s2.x[5] & 0xffff_ffff, setx(s2, 5, s2.x[5] & 0xffff_ffff))')
    a('csrw satp, Sv39', 'csrw satp, x7', 's2 == csrw(s, SATP, satp_of(root, 8))', lambda r: {'x': {7: 8 << 60 | PT >> 12}}, env=lambda p, q: dict(root=u64(PT)), n=4)
    a('csrw satp, Sv48', 'csrw satp, x7', 's2 == csrw(s, SATP, satp_of(root, 9))', lambda r: {'x': {7: 9 << 60 | PT + 4096 >> 12}}, env=lambda p, q: dict(root=u64(PT + 4096)), n=4)
    a('csrw satp, unsupported mode', 'csrw satp, x7', 's2 == csrw(s, SATP, gx(s, 7))', lambda r: {'x': {7: r.choice([1, 2, 7, 10, 11, 15]) << 60 | PT >> 12}},
      diff='不支持的模式使整次写入无效; 启动代码正是靠读回来判断, 转写用参数 mode 表示结果')
    # integer and memory instructions
    a('lb', 'lb t0, (a1)', 's2 == setx(s, T0, sext8(s.mem[s.x[A1] as int]))', lambda r: ptr(r, A1))
    a('lbu-free sb', 'sb a1, (a0)', 's2 == Hart { mem: store_byte(s.mem, s.x[A0] as int, s.x[A1] as u8), ..s }', lambda r: ptr(r, A0))
    a('addi 1', 'addi a0, a0, 1', 's2 == setx(s, A0, (s.x[A0] + 1) as u64)')
    a('addi -1', 'addi a2, a2, -1', 's2 == setx(s, A2, (s.x[A2] - 1) as u64)')
    a('lwu', 'lwu a0, (a0)', 's2 == setx(s, A0, rd(s.mem, s.x[A0] as int, 4) as u64)', lambda r: ptr(r, A0, al=4))
    a('lw', 'lw t0, (a0)', 's2 == setx(s, T0, sext32(rd(s.mem, s.x[A0] as int, 4) as u32))', lambda r: ptr(r, A0, al=4))
    a('ld', 'ld t0, (a0)', 's2 == setx(s, T0, rd64(s.mem, s.x[A0] as int))', lambda r: ptr(r, A0, al=8))
    a('sd', 'sd t0, (a0)', 's2 == Hart { mem: wr64(s.mem, s.x[A0] as int, s.x[T0]), ..s }', lambda r: ptr(r, A0, al=8))
    a('sw', 'sw t0, (a0)', 's2 == Hart { mem: wr(s.mem, s.x[A0] as int, 4, s.x[T0] as u32 as nat), ..s }', lambda r: ptr(r, A0, al=4))
    a('lr.w', 'lr.w t0, (a0)', 's2 == setx(s, T0, sext32(rd(s.mem, s.x[A0] as int, 4) as u32))', lambda r: ptr(r, A0, al=4))
    a('lr.w + sc.w succeeds', 'lr.w t0, (a0)\nsc.w t1, a2, (a0)',
      's2 == setx(setx(Hart { mem: wr(s.mem, s.x[A0] as int, 4, s.x[A2] as u32 as nat), ..s }, T0, sext32(rd(s.mem, s.x[A0] as int, 4) as u32)), T1, 0)', lambda r: ptr(r, A0, al=4))
    a('sc.w without reservation', 'sc.w t1, a2, (a0)\nsc.w t1, a2, (a0)', 's2 == setx(s, T1, s2.x[T1]) && s2.x[T1] != 0', lambda r: ptr(r, A0, al=4))
    a('pte, srli and ori', 'srli t1, t0, 2\nori t1, t1, 0xcf', 's2 == setx(s, T1, pte(s.x[T0], PTE_VRWXAD))')
    a('frcsr', 'li t1, 3 << 13\ncsrs sstatus, t1\nfrcsr t0', 's2.x[T0] == s.fcsr')
    a('fscsr', 'li t1, 3 << 13\ncsrs sstatus, t1\nfscsr t0', 's2.fcsr == s.x[T0] & 0xff')
    for w, sfx in ((4, 'w'), (8, 'd')):
        a(f'fs{sfx}', f'li t1, 3 << 13\ncsrs sstatus, t1\nfs{sfx} f9, (a0)', f's2.mem == wr(s.mem, s.x[A0] as int, {w}, s.f[9] % pow256({w}))', lambda r: ptr(r, A0, al=8),
          env=lambda p, q: {})
    # whole functions of the source, entered at their label
    R = lambda r: {'x': {RA: 'pad'}}
    a('pad', 'nop\n.globl pad\npad:', 's2 == s', n=1)
    def cp(r):
        n = r.choice([0, 1, 2, 7, 8, 33]); return mix(R(r), {'x': {A0: SCR + r.randrange(0, 200), A1: SCR + r.randrange(300, 500), A2: n}})
    obs = lambda p, q: dict(n=V(p.f['x'].get(A2).n, 'nat'), obs=lambda j: p.f['mem'].get(p.f['x'].get(A1).n + j.n), junk=u64(0))
    a('__memcpy_fallible', 'j __memcpy_fallible', 'memcpy_fallible_asm(s, n, obs, junk, s2)', cp, env=obs, end='pad')
    a('__memset_fallible', 'j __memset_fallible', 'memset_fallible_asm(s, s.x[A2] as nat, s2)', cp, end='pad')
    a('__atomic_load_fallible', 'j __atomic_load_fallible', 'atomic_load_fallible_asm(s, Some(rd(s.mem, s.x[A0] as int, 4) as u32), s2)', lambda r: mix(R(r), ptr(r, A0, al=4)), end='pad')
    def cas(r):
        v = rnd(r) & 0xffffffff; sx = v | (0xffffffff00000000 if v >> 31 else 0); o = r.randrange(0, 150) * 4
        return mix(R(r), {'x': {A0: SCR + o, A1: r.choice([sx, sx, v, rnd(r)]), A2: rnd(r)}, 'mem': {o: v.to_bytes(4, 'little')}})
    a('__atomic_cmpxchg_fallible', 'j __atomic_cmpxchg_fallible', 'atomic_cmpxchg_fallible_asm(s, Some(rd(s.mem, s.x[A0] as int, 4) as u32), 0u64, s2.x[T1], s2)', cas, end='pad')
    def sw(r): return mix(R(r), {'x': {A0: SCR + 8 * r.randrange(0, 20), A1: SCR + 8 * r.randrange(36, 60)}, 'mem': {}})
    def swm(r):
        v = sw(r); v['mem'] = {v['x'][A0] - SCR + 0x68: 'pad'}; return v
    a('context_switch', 'j context_switch', 'context_switch_asm(s, s2)', swm, end='pad')
    a('context_switch, nxt = cur', 'j context_switch', 'context_switch_asm(s, s2)', lambda r: (lambda o: mix(R(r), {'x': {A0: SCR + o, A1: SCR + o}}))(8 * r.randrange(0, 60)), end='pad')
    a('first_context_switch', 'j first_context_switch', 'first_context_switch_asm(s, s2)', swm, end='pad')
    for w, k in ((8, 'd'),):
        a(f'save_fpu_context_{k}', f'j save_fpu_context_{k}', f'fpu_save_asm(s, {w}, s2)', lambda r: mix(R(r), ptr(r, A0, 0, 300, 8)), end='pad')
        a(f'load_fpu_context_{k}', f'j load_fpu_context_{k}', f'fpu_load_asm(s, {w}, s2)', lambda r: mix(R(r), ptr(r, A0, 0, 300, 8)), end='pad')
    a('save_fpu_context_f', 'j save_fpu_context_f', 'fpu_save_asm(Hart { f: IMap::total(|i: int| s.f[i] % pow256(4)), ..s }, 4, Hart { f: IMap::total(|i: int| s.f[i] % pow256(4)), ..s2 })', lambda r: mix(R(r), ptr(r, A0, 0, 300, 8)), end='pad')
    # run_user: context at SCR, kernel stack at the end; the user program is the ebreak at `pad`
    def ru(r, st=None):
        st = (r.getrandbits(64) & 0xc6020 if st is None else st) | 2 << 32   # UXL = 64; QEMU lets it be changed
        return mix({'x': {SP: SCR + 640 - 8 * r.randrange(0, 20), A0: SCR}, 'mem': {256: st, 264: 'pad'}})
    a('run_user, up to sret', 'j run_user_', 'run_user_asm(s, s2)', ru, end='sretpc')
    a('  sstatus writable bits only', 'j run_user_', 'run_user_asm(s, s2) && s2.csr[SSTATUS] & 0xc6122 == want & 0xc6122', ru, end='sretpc',
      env=lambda p, q: dict(want=u64(int.from_bytes(bytes(p.f['mem'].get(SCR + 256 + i).n for i in range(8)), 'little'))))
    a('run_user with sret', 'j run_user', 'run_user_asm(s, Hart { csr: s2.csr.insert(SSTATUS, sstatus_wr(s.csr[SSTATUS], want)), ..s2 }) && mpp == 0 && s2.csr[SSTATUS] & 0x122 == 0x20 | ((want >> 5) & 1) << 1', ru, end='pad',
      env=lambda p, q: dict(want=u64(int.from_bytes(bytes(p.f['mem'].get(SCR + 256 + i).n for i in range(8)), 'little')), mpp=V(q.mpp)))
    a('sret: SPP = 1 stays in S-mode', 'j run_user', 'mpp == 1 && s2.csr[SSTATUS] & 0x122 == 0x20 | ((want >> 5) & 1) << 1', lambda r: ru(r, r.getrandbits(64) & 0xc6022 | 0x100), end='pad',
      env=lambda p, q: dict(want=u64(int.from_bytes(bytes(p.f['mem'].get(SCR + 256 + i).n for i in range(8)), 'little')), mpp=V(q.mpp)))
    # trap_entry entered as the hardware would
    def tk(r): return {'x': {SP: SCR + 400 + 8 * r.randrange(0, 20)}, 'csr': {0x140: 0, 0x100: r.getrandbits(64) | 0x100}}
    masksd = 'Hart { csr: s2.csr.insert(SSTATUS, s2.csr[SSTATUS] | (s.csr[SSTATUS] & SD)), ..s2 }'
    a('trap_entry from kernel', 'j trap_entry', f'trap_from_kernel_asm(s, s2.x[RA], {masksd})', tk, end='trap_handler')
    def tu(r):
        ks = SCR + 400 + 8 * r.randrange(0, 15)
        return {'csr': {0x140: SCR, 0x100: r.getrandbits(64) & ~0x100}, 'mem': {0: ks, ks - SCR + 96: 'pad'}}
    a('trap_entry from user', 'j trap_entry', f'trap_from_user_asm(s, {masksd})', tu, end='pad')
    # hypervisor CSRs: warl() is uninterpreted, so take what the machine gives and test the frame
    hy = lambda r: {'csr': {0x100: r.getrandbits(64) & ~2, **{c: rnd(r) for c in HC if c not in (0x204, 0x604, 0x24D, 0x607)}}}   # SIE = 0: a pending interrupt is not taken
    for c in HC:
        a(f'hcsr_write {c:#x}', f'csrw {c}, x7' if c != 0xe12 else 'nop', f'hcsr_write_asm(s, {c}, 7, s2)', hy, n=10) if c != 0xe12 else None
        a(f'hcsr_swap {c:#x}', f'csrrw x5, {c}, x7', f'hcsr_swap_asm(s, {c}, 5, 7, s2.x[5], s2)', hy, n=6) if c != 0xe12 else None
        a(f'hcsr_read {c:#x}', f'csrr x5, {c}', f'hcsr_read_asm(s, {c}, 5, s2.x[5], s2)', hy, n=3)
    a('cbo.clean', 'cbo.clean (a0)', 's2 == s', lambda r: ptr(r, A0), n=10)
    a('cbo.inval', 'cbo.inval (a0)', 's2 == s', lambda r: ptr(r, A0), n=10)
    return C

def main():
    mods = modules(); C = cases(); res, _ = run(C); return report('rv64', C, res, mods)

def modules(text=None):
    U = sorted(set(range(-1, 40)) | set(CSRS))
    ov = {'cache_wf': lambda s: True, 'may_fault': lambda a: False, 'max_user': lambda: Int(1 << 30), 'trap_entry_addr': lambda: u64(0), 'fpu_bytes': lambda: V(8, 'nat')}
    M = Module('riscv', 'common', override=ov, text=text, universe=U)
    ov['uxl_legal'] = lambda u: u.n != 0   # QEMU keeps the old UXL only for 0; it also takes the reserved 3 (see README)
    ov['warl'] = lambda *a: M.post.f['csr'].get(next(v.n for v in a if isinstance(v, V)))   # uninterpreted in the spec: take what the machine gave
    M.ghost = {'k'}
    BASE.update(M.run('hart0()', {}).f)
    return [M]

if __name__ == '__main__': main()
