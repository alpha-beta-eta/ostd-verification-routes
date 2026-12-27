"""x64.py: the helpers of x86.rs and x86_sys.rs against a real CPU (KVM) or QEMU's own x86-64 (tcg)."""
from harness import *

MEMW = 100
SCR = 0x800000 - 8 * MEMW                    # the page after SCR is not mapped
HOLE = 0x800000
IN_W, OUT_W = 29 + MEMW, 5 + 16 + 7 + 5 + 6 + MEMW
R = {n: i for i, n in enumerate('rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15'.split())}
CR0, CR2, CR3, CR4 = 0x10000, 0x10002, 0x10003, 0x10004
MSR = [0xC0000101, 0xC0000102, 0xC0000100, 0xC0000081, 0xC0000082, 0xC0000084]
STAR, FMASK = 0x23_0008 << 32, 0x25_7FD5
KCS, UCS, USS = 8, 0x33, 0x2b

VREGS = {n: 8 * i for i, n in enumerate('rax rbx rcx rdx rsi rdi rbp rsp r8 r9 r10 r11 r12 r13 r14 r15'.split())}
SUB = dict(USER_CS=UCS, USER_SS=USS, SYSCALL_TRAP_NUM=0x100, RFLAGS_RF_TF=0x10100, TRAP_FRAME_SIZE=176, TSS_SP0=4, TSS_SP1=12, TSS_SP2=20,
           TRAP_NUM_TO_RIP=16, TRAP_NUM_TO_RFLAGS=32, TRAP_NUM_TO_RSP=40, host_rsp=0x6c14)
def src(p, root=OSTD / 'x86', keep=False):
    t = re.sub(r'/\*.*?\*/', '', (root / p).read_text(), flags=re.S)
    t = re.sub(r'//.*', '', t)
    t = re.sub(r'\.pushsection.*?\.popsection', '', t, flags=re.S)
    for k, v in {**VREGS, **SUB}.items(): t = t.replace('{%s}' % k, str(v))
    t = re.sub(r'^\.rodata$', '.section .rodata', t, flags=re.M)
    if re.search(r'\{\w+\}', t): raise SystemExit(f'{p}: operand without a value')
    return '.intel_syntax noprefix\n' + t
def ren(t, *names):
    for n in names: t = re.sub(rf'\b{n}\b', n + '_p', t)
    return t
def once(t, a, b):
    if t.count(a) != 1: raise SystemExit(f'{a!r} occurs {t.count(a)} times')
    return t.replace(a, b)

def files():
    out = [(f'ostd{i}.S', src(p)) for i, p in enumerate(['mm/memcpy_fallible.S', 'mm/memset_fallible.S', 'mm/atomic_load_fallible.S',
                                                        'mm/atomic_cmpxchg_fallible.S', 'task/switch.S', 'trap/syscall.S'])]
    for p, l in (('0', '.memcpy_exit'), ('1', '.memset_exit'), ('2', '.load_fault'), ('3', '.cmpxchg_fault')):   # labels made visible
        i = int(p); n, t = out[i]; out[i] = (n, once(t, l + ':', f'{l}:\n.globl fix{p}\nfix{p}:\n'))
    trap = src('trap/trap.S')
    out.append(('trap.S', once(trap, 'call trap_handler\n', 'call trap_handler\n.globl trap_ret\ntrap_ret:\n')))
    # copies that stop at user_trap_entry, so that the state there can be seen
    out.append(('ptrap.S', ren(trap, 'user_trap_entry', 'trap_handler_table')))
    out.append(('psys.S', once(ren(src('trap/syscall.S'), 'enter_user_mode', 'syscall_entry', 'user_trap_entry'), 'user_trap_entry_p:', 'user_trap_entry_p: int3\n')))
    # no VMX here: vmwrite becomes a store the harness reads back, vmlaunch and vmresume stop, or fall through as on VMfailValid
    vm = src('vm/vmx/context_switch.S'); vm = once(vm, 'vmwrite rdx, rsp', f'mov [{SCR + 104}], rsp')
    out.append(('vm.S', once(once(vm, 'vmlaunch', 'nop'), 'vmresume', 'nop')))
    vm = ren(vm, '__vcpu_run', '__vm_exit_handler')
    out.append(('pvm.S', once(once(vm, 'vmlaunch', '.globl at_launch\nat_launch: int3'), 'vmresume', '.globl at_resume\nat_resume: int3')))
    efi = src('x86/amd64_efi/setup.S', Path.home() / 'routes/asterinas/ostd/libs/linux-bzimage/setup/src').replace('"ax", @progbits', '"awx", @progbits')
    out.append(('efi.S', re.sub(r'\bhalt\b', 'efi_halt', efi).replace('entry_efi_handover64:', '.globl entry_efi_handover64\nentry_efi_handover64:')))
    out.append(('stub.S', '.intel_syntax noprefix\n.text\n.globl trap_handler, kernel_task_entry, main_efi_common64, pad\ntrap_handler: int3\nkernel_task_entry: int3\nmain_efi_common64: int3\npad: int3\n'
                f'.globl __rela_start, __rela_end\n.equ __rela_start, {SCR + 104}\n.equ __rela_end, {SCR + 104 + 72}\n'))
    return out

def build(cases, recs=b''):
    d = WORK / 'x64'; d.mkdir(parents=True, exist_ok=True)
    mac = f'.equ SCR, {SCR}\n.equ SCR_LO, {SCR & 0xffff}\n.equ SCR_MID, {SCR >> 16 & 255}\n.equ SCR_HI, {SCR >> 24}\n.equ HOLE, {HOLE}\n.equ MEMW, {MEMW}\n'
    sn = '.intel_syntax noprefix\n.text\n' + ''.join(f'.globl case{i}\ncase{i}:\n{c.code}\n.globl end{i}\nend{i}: int3\n' for i, c in enumerate(cases))
    fs = [('run.S', mac + (HERE / 'x64.S').read_text()), ('snip.S', sn)] + files()
    (d / 'vec.bin').write_bytes(recs)
    fs.append(('vec.S', '.section .zvec, "aw"\n.balign 8\n.globl vec, out\nvec: .incbin "vec.bin"\n.section .zout, "aw", @nobits\n.balign 8\nout:\n'))
    for n, t in fs:
        (d / n).write_text(t); p = subprocess.run(['as', '--64', '-o', n + '.o', n], cwd=d, capture_output=True, text=True)
        if p.returncode: raise SystemExit(p.stderr[:3000])
    p = subprocess.run(['ld', '-z', 'noexecstack', '-Ttext=0x100000', '--section-start=.setup=0xA00000', '--section-start=.zvec=0x1000000', '--section-start=.zout=0x4000000',
                        '-e', '_start', '-o', 'k.elf', *[n + '.o' for n, _ in fs]], cwd=d, capture_output=True, text=True)
    if p.returncode: raise SystemExit(p.stderr[:3000])
    sym = {}
    for l in sh('nm', 'k.elf', cwd=d).decode().split('\n'):
        w = l.split()
        if len(w) == 3: sym[w[2]] = int(w[0], 16)
    return d, sym

BASE, CBASE, SYM = {}, {}, {}
def mach(r, fl, sysr, mem, rip, cs, ss):
    base = CBASE['sys']
    c = Struct('Cpu', CBASE | dict(r=Map({i: u64(v) for i, v in enumerate(r)}), rflags=u64(fl), sys=Map({**sysr, -1: u64(0), -2: u64(0)}),
                                  mem=Map({SCR + i: U8[b] for i, b in enumerate(mem)})))
    return Struct('Mach', BASE | dict(c=c, rip=u64(rip), cs=u64(cs), ss=u64(ss), tss=u64(SCR), idt=u64(SYM['idt']), gdt=u64(SYM['gdt'])))

def canon(v): return v & (1 << 47) - 1 | (0xffff800000000000 if v >> 47 & 1 else 0)
def run(cases, accel='kvm', seed=1):
    r = random.Random(seed); d, sym = build(cases); SYM.update(sym)
    recs, meta = [], []
    for i, c in enumerate(cases):
        for k in range(c.n):
            x = [rnd(r) for _ in range(16)]; x[4] = sym['ustack']
            v = c.init(r); y = lambda b: sym[b] if isinstance(b, str) else b & (1 << 64) - 1
            for a, b in v.get('r', {}).items(): x[R[a]] = y(b)
            user = v.get('user', False)
            fl = v.get('fl', r.getrandbits(12) & 0x8d5 | 2)
            sysin = [SCR, canon(rnd(r)), canon(rnd(r)), STAR, sym['syscall_entry'], FMASK, rnd(r)]
            for a, b in v.get('sys', {}).items(): sysin[a] = y(b)
            mem = bytearray(r.randbytes(MEMW * 8))
            mem[36:44] = sym['istack'].to_bytes(8, 'little'); mem[102:104] = (104).to_bytes(2, 'little')
            for off, b in v.get('mem', {}).items():
                b = b if isinstance(b, bytes) else y(b).to_bytes(8, 'little')
                if off < 0 or off + len(b) > len(mem): raise SystemExit(f'{c.name}: mem offset {off}')
                mem[off:off + len(b)] = b
            rip = sym[f'case{i}'] if 'rip' not in v else y(v['rip'])
            cs, ss = (UCS, USS) if user else (KCS, 0)
            recs.append(struct.pack('<29Q', rip, *x, fl, cs, ss, *sysin, v.get('idt', 0), y(v.get('fix', 0))) + mem)
            meta.append((i, x, fl, cs, ss, sysin, bytes(mem), rip))
    build(cases, struct.pack('<Q', len(recs)) + b''.join(recs))
    out = d / 'out.bin'; out.unlink(missing_ok=True)
    acc = ['-accel', 'kvm', '-cpu', 'host'] if accel == 'kvm' else ['-accel', 'tcg', '-cpu', 'max']
    p = subprocess.run(['qemu-system-x86_64', *acc, '-m', '256M', '-kernel', 'k.elf', '-display', 'none', '-monitor', 'none', '-serial', 'none', '-no-reboot',
                        '-debugcon', f'file:{out}', '-device', 'isa-debug-exit,iobase=0xf4,iosize=4'], cwd=d, timeout=100, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    b = out.read_bytes() if out.exists() else b''
    if len(b) != len(recs) * OUT_W * 8: raise SystemExit(f'x64 {accel}: {len(b)} bytes of output, expected {len(recs) * OUT_W * 8}; qemu {p.returncode} {p.stderr[-500:]}')
    res = {c.name: [] for c in cases}
    for k, (i, x, fl, cs, ss, sysin, mem, rip) in enumerate(meta):
        w = struct.unpack_from(f'<{OUT_W - MEMW}Q', b, k * OUT_W * 8); m2 = b[(k * OUT_W + OUT_W - MEMW) * 8:(k + 1) * OUT_W * 8]
        ctl = [CR0, CR3, CR4, 0xC0000080, CR2]
        s1 = {**{c: u64(v) for c, v in zip(ctl, w)}, **{m: u64(v) for m, v in zip(MSR, sysin)}}
        s = mach(x, fl, s1, mem, rip, cs, ss)
        q = w[5:]; vec_, err, ip, cs2, fl2, sp2, ss2 = q[16:23]
        s2r = {**{c: u64(v) for c, v in zip(ctl, q[23:28])}, **{m: u64(v) for m, v in zip(MSR, q[28:34])}}
        s2 = mach(q[:16], fl2, s2r, m2, ip - 1, cs2, ss2)
        end = cases[i].end or f'end{i}'; want = [sym[e] for e in ([end] if isinstance(end, str) else end)]
        res[cases[i].name].append((s, s2, 'end' if vec_ == 3 and ip - 1 in want else f'stopped by vector {vec_} at {ip:#x}, error {err:#x}'))
    return res, sym

# ---------------------------------------------------------------- cases
def mix(*ds):
    out = {}
    for d in ds:
        for k, v in d.items(): out[k] = {**out.get(k, {}), **v} if isinstance(v, dict) else v
    return out
W = {1: 'dil sil al'.split(), 2: 'di si ax'.split(), 4: 'edi esi eax'.split(), 8: 'rdi rsi rax'.split()}
E = lambda p, q: dict(c=p.f['c'], c2=q.f['c'], f=q.f['c'].f['rflags'], win=Set.of(()), ext=(), obs=lambda j: p.f['c'].f['mem'].get(p.f['c'].f['r'].get(R['rsi']).n + j.n))
def rd8(st, a): return int.from_bytes(bytes(st.f['c'].f['mem'].get(a + i).n for i in range(8)), 'little')
def reg(st, n): return st.f['c'].f['r'].get(R[n]).n

TCG = 'QEMU 自己的模拟不写入 VIF 和 VIP (第 19, 20 位); 真实 CPU 上相同'
def main(accel):
    mods = modules(); C = cases(); res, _ = run(C, accel)
    if accel == 'tcg':
        for c in C:
            if 'iretq to' in c.name or c.name in ('sysretq', 'trap_kernel_return'): c.diff = TCG
    return report('x64-' + accel, C, res, mods)

def cases():
    C = []
    def a(name, code, expr, init=lambda r: {}, env=lambda p, q: {}, **k):
        C.append(Case(name, code, expr, init, lambda p, q: {**E(p, q), **env(p, q)}, **k))
    ptr = lambda reg_, lo=104, hi=780: lambda r: {'r': {reg_: SCR + r.randrange(lo, hi)}}
    gsoff = lambda r: {'r': {'rdi': r.randrange(104, 780)}, 'sys': {}}
    same = '&& s2 == Mach { c: s2.c, rip: s2.rip, ..s }'
    for w, (_, b, d) in W.items():
        for op, n in (('add', 'add_assign'), ('sub', 'sub_assign'), ('and', 'bitand_assign'), ('or', 'bitor_assign'), ('xor', 'bitxor_assign')):
            a(f'{op} gs:[rdi], {b}', f'{op} gs:[rdi], {b}', f'{n}_asm(c, RDI, RSI, {w}, f, c2) {same}', gsoff)
        a(f'mov {d}, gs:[rdi]', f'mov {d}, gs:[rdi]', f'local_load_asm(c, RDI, RAX, {w}, c2) {same}', gsoff)
        a(f'mov gs:[rdi], {b}', f'mov gs:[rdi], {b}', f'local_store_asm(c, RDI, RSI, {w}, c2)', gsoff)
        a(f'mov {d}, [rdi]', f'mov {d}, [rdi]', f'read_once_{w}_asm(c, win, RAX, RDI, rd(c.mem, c.r[RDI] as int, {w}), c2)', ptr('rdi'))
        a(f'mov [rdi], {b}', f'mov [rdi], {b}', f'write_once_{w}_asm(c, win, RDI, RSI, c2)', ptr('rdi'))
        a(f'mov {d}, {b}', f'mov {d}, {b}', f'c2 == setr(c, RAX, part(c.r[RAX], {w}, c.r[RSI]))')
    a('mov, 64-bit forms of the sites', 'mov rax, gs:[rdi]\nmov gs:[rdi], rsi', 'local_load_ptr_asm(c, RDI, RAX, Cpu { mem: c.mem, ..c2 }) && local_store_ptr_asm(Cpu { r: c2.r, ..c }, RDI, RSI, c2)', gsoff)
    a('mov, 8-bit forms of the sites', 'mov al, gs:[rdi]\nmov gs:[rdi], sil', 'local_load_bool_asm(c, RDI, RAX, Cpu { mem: c.mem, ..c2 }) && local_store_bool_asm(Cpu { r: c2.r, ..c }, RDI, RSI, c2)', gsoff)
    a('setna', 'setna al', 'setna_i(Vmx { c: c }, RAX).c == c2', n=80)
    def rng(r, dirn=0):
        n = r.choice([0, 1, 2, 7, 8, 9, 64, 100]); lo = 99 if dirn else 0
        return {'r': {'rdi': SCR + 104 + lo + r.randrange(0, 200), 'rsi': SCR + 450 + lo + r.randrange(0, 200), 'rcx': n, 'rdx': n}, 'fl': 2 | (0x400 if dirn else 0) | r.getrandbits(12) & 0x8d5}
    a('rep movsb', 'rep movsb', 'copy_mmio_asm(c, win, obs, ext, c2)', rng)
    a('rep stosb', 'rep stosb', 'memset_mmio_asm(c, win, ext, c2)', rng)
    dn = lambda p, q: dict(obs=lambda j: p.f['c'].f['mem'].get(p.f['c'].f['r'].get(R['rsi']).n - j.n))
    a('rep movsb, DF = 1', 'rep movsb', 'c2 == movsb_iter(c, c.r[RCX] as nat, obs)', lambda r: rng(r, 1), dn)
    a('rep stosb, DF = 1', 'rep stosb', 'c2 == stosb_iter(c, c.r[RCX] as nat)', lambda r: rng(r, 1))
    def ov(r): o = 104 + r.randrange(0, 300); return {'r': {'rsi': SCR + o, 'rdi': SCR + o + r.randrange(1, 9), 'rcx': r.randrange(0, 60)}}
    a('rep movsb, overlap (outside the precondition)', 'rep movsb', 'copy_mmio_asm(c, win, obs, ext, c2)', ov, diff='源和目的重叠时逐字节向前复制, 读到的是刚写入的值; 前提排除了重叠')
    K = lambda p, q: dict(k=V(reg(p, 'rdx') - reg(q, 'rcx'), 'nat'), t=p.f['c'])
    a('__memcpy_fallible', 'call __memcpy_fallible', 'memcpy_fallible_asm(c, win, memcpy_ex(), k, obs, ext, t, c2)', rng, K)
    a('__memset_fallible', 'call __memset_fallible', 'memset_fallible_asm(c, memset_ex(), k, t, c2)', rng, K)
    # the copy runs off the mapped page: #PF, and the handler continues at the fixup address
    def rng2(which):
        def go(r):
            o = r.randrange(1, 80); v = rng(r); v['r'].update({'rdx': o + r.randrange(1, 90), which: HOLE - o}); return mix(v, {'idt': 3, 'fix': 'fix0'})
        return go
    pf = '&& k < c.r[RDX]'
    fx = lambda c: '{ let c = c; ' + c + ' }'
    a('__memcpy_fallible, fault in dst', 'call __memcpy_fallible', f'memcpy_fallible_asm(c, win, memcpy_ex(), k, obs, ext, Cpu {{ sys: c2.sys, ..t }}, c2) {pf}', rng2('rdi'), K)
    a('__memcpy_fallible, fault in src', 'call __memcpy_fallible', f'memcpy_fallible_asm(c, win, memcpy_ex(), k, obs, ext, Cpu {{ sys: c2.sys, ..t }}, c2) {pf}', rng2('rsi'), K)
    a('__memset_fallible, fault', 'call __memset_fallible', f'memset_fallible_asm(c, memset_ex(), k, Cpu {{ sys: c2.sys, ..t }}, c2) {pf}', lambda r: mix(rng2('rdi')(r), {'fix': 'fix1'}), K)
    v32 = lambda p, q: dict(t=p.f['c'], r=Some(V(rd8(p, reg(p, 'rdi')) & 0xffffffff, 'u32')))
    a('__atomic_load_fallible', 'call __atomic_load_fallible', 'atomic_load_fallible_asm(c, load_ex(), r, t, c2)', ptr('rdi'), v32)
    flt = lambda fix, lo=0, hi=1 << 22: lambda r: {'r': {'rdi': HOLE + r.randrange(0, 1 << 20)}, 'idt': 3, 'fix': fix}
    t2 = lambda p, q: dict(r=NONE)
    a('__atomic_load_fallible, fault', 'call __atomic_load_fallible', 'atomic_load_fallible_asm(c, load_ex(), r, Cpu { sys: c2.sys, ..c }, c2)', flt('fix2'), t2)
    def cas(r):
        v, o = rnd(r) & 0xffffffff, r.randrange(104, 780)
        return {'r': {'rdi': SCR + o, 'rsi': r.choice([v, v | rnd(r) << 32, rnd(r)])}, 'mem': {o: v.to_bytes(4, 'little')}}
    a('__atomic_cmpxchg_fallible', 'call __atomic_cmpxchg_fallible', 'atomic_cmpxchg_fallible_asm(c, cmpxchg_ex(), r, f, t, c2)', cas, v32, n=80)
    a('__atomic_cmpxchg_fallible, fault', 'call __atomic_cmpxchg_fallible', 'atomic_cmpxchg_fallible_asm(c, cmpxchg_ex(), r, f, Cpu { sys: c2.sys, ..c }, c2)', flt('fix3'), t2)
    # control registers and the FPU
    a('mov cr2, rsi', 'mov cr2, rsi', 'write_cr2_raw_asm(c, RSI, f, c2)')
    a('mov rax, cr3', 'mov rax, cr3', 'read_cr3_raw_asm(c, RAX, f, c2)')
    a('fninit', 'movdqu xmm3, [rsi]\nldmxcsr [rsp]\nfld1\nfldz\nfdivp\nfld1\nfninit\nfnsave [rdi]\nmovdqu [rsi], xmm3', 'fninit_asm(c, 1int, Cpu { fpu: 1int, ..c }) && c2 == Cpu { mem: c2.mem, ..c }',
      lambda r: {'r': {'rdi': SCR + 200, 'rsi': SCR + 400, 'rsp': SCR + 500}, 'mem': {500: (0x1f80).to_bytes(4, 'little')}})
    # stack instructions and task switch
    sp = lambda r: {'r': {'rsp': SCR + 8 * r.randrange(30, 90)}}
    for g in ('rax', 'r15', 'rbp'):
        a(f'push {g}', f'push {g}', f'c2 == push(c, c.r[{R[g]}])', sp); a(f'pop {g}', f'pop {g}', f'c2 == pop(c, {R[g]})', sp)
    a('push imm, sign-extended', 'push 0x2b\npush 0x100', 'c2 == push(push(c, 0x2b), 0x100)', sp)
    a('ret', 'ret', 's2 == near_ret(s)', lambda r: mix(sp(r), {'mem': {}}) if False else (lambda o: {'r': {'rsp': SCR + o}, 'mem': {o: 'pad'}})(8 * r.randrange(30, 90)), end='pad')
    a('xchg rdi, [rsp]', 'xchg rdi, [rsp]', 'c2 == setr(store(c, c.r[RSP] as int, c.r[RDI]), RDI, rd64(c.mem, c.r[RSP] as int))', sp)
    def sw(r):
        cur, nxt, sp1 = 104 + 8 * r.randrange(0, 10), 104 + 8 * r.randrange(20, 30), 104 + 8 * r.randrange(45, 80)
        return {'r': {'rsi': SCR + cur, 'rdi': SCR + nxt, 'rsp': SCR + 104 + 8 * r.randrange(45, 80)}, 'mem': {nxt: SCR + sp1, nxt + 56: 'pad'}}
    a('context_switch', 'jmp context_switch', 'context_switch_asm(s, s2)', sw, end='pad')
    a('first_context_switch', 'jmp first_context_switch', 'first_context_switch_asm(s, s2)', sw, end='pad')
    a('kernel_task_entry_wrapper', 'jmp kernel_task_entry_wrapper', 'task_entry_wrapper_asm(s, s2.rip, rd64(s2.c.mem, s2.c.r[RSP] as int), f, s2)', sp, end='kernel_task_entry')
    a('enter_kernel64', 'mov rsi, rcx\nmov rax, rdx\njmp rax', 'enter_kernel64_asm(s, RDX, RCX, s2)', lambda r: {'r': {'rdx': 'pad'}}, end='pad')
    # ring transitions
    a('swapgs', 'swapgs', 'c2 == swapgs(c)', lambda r: {'sys': {0: canon(rnd(r))}})
    def ir(user, bits=0x3d7ed5):
        def go(r):
            o = 8 * r.randrange(30, 80); f = r.getrandbits(64) & bits | r.getrandbits(64) & ~0x3f7fff
            return {'r': {'rsp': SCR + o}, 'mem': {o: 'pad', o + 8: (UCS if user else KCS) | r.getrandbits(48) << 16, o + 16: f, o + 24: rnd(r), o + 32: (USS if user else 0) | r.getrandbits(48) << 16}}
        return go
    # RF is gone once int3 itself has run, so it cannot be observed after iretq; every other bit is compared
    rf = lambda e: 'Mach { c: Cpu { rflags: s2.c.rflags | (%s & RF), ..s2.c }, ..s2 }' % e
    a('iretq to user (RF not observed)', 'iretq', rf('iretq(s).c.rflags') + ' == iretq(s)', ir(True), end='pad', n=100)
    a('iretq to kernel (RF not observed)', 'iretq', rf('iretq(s).c.rflags') + ' == iretq(s)', ir(False), end='pad', n=100)
    def sr(r): return {'r': {'rcx': 'pad', 'r11': r.getrandbits(64) & ~0x100}}
    a('sysretq', 'sysretq', 's2 == sysretq(s)', sr, end='pad', n=100)
    usr = lambda r: {'user': True, 'sys': {0: canon(rnd(r)), 1: SCR}, 'mem': {4: SCR + 8 * r.randrange(50, 98) // 16 * 16}, 'fl': r.getrandbits(22) & 0x240ed5 | 2}
    a('syscall', 'syscall', 's2 == syscall_insn(t)', lambda r: mix(usr(r), {'sys': {4: 'pad'}}), env=lambda p, q: dict(t=Struct('Mach', {**p.f, 'rip': q.f['c'].f['r'].get(1)})), end='pad', n=80)
    a('syscall_entry, up to user_trap_entry', 'syscall', 's2.rip == s2.rip && syscall_entry_asm(syscall_insn(t), s2)', lambda r: mix(usr(r), {'sys': {4: 'syscall_entry_p'}}),
      env=lambda p, q: dict(t=Struct('Mach', {**p.f, 'rip': q.f['c'].f['r'].get(1)})), end='user_trap_entry_p', n=80)
    def ute(r):
        o = 8 * r.randrange(35, 90); t = 104 + 8 * r.randrange(0, 5); return {'r': {'rsp': SCR + o}, 'mem': {20: SCR + t, t: 'pad'}}
    a('user_trap_entry', 'jmp user_trap_entry', 'user_trap_entry_asm(s, s2)', ute, end='pad')
    def eum(kind):
        def go(r):
            f = 104 + 8 * r.randrange(0, 10); fl = r.getrandbits(22) & 0x240ed5 | 0x202; rip = 'pad'
            m = {f + 136: rip, f + 144: UCS, f + 152: fl, f + 168: USS}
            if kind == 'sysret': m |= {f + 16: rip, f + 80: fl}
            if kind == 'rf': fl |= 0x10000; m |= {f + 16: rip, f + 80: fl, f + 152: fl}
            return {'r': {'rdi': SCR + f, 'rsp': SCR + 8 * r.randrange(60, 98)}, 'sys': {1: canon(rnd(r))}, 'mem': m}
        return go
    a('enter_user_mode by sysretq', 'jmp enter_user_mode', 'enter_user_mode_asm(s, s2)', eum('sysret'), end='pad', n=80)
    a('enter_user_mode by iretq', 'jmp enter_user_mode', 'enter_user_mode_asm(s, s2)', eum('iret'), end='pad', n=80)
    a('enter_user_mode, RF set (not observed)', 'jmp enter_user_mode', f'enter_user_mode_asm(s, {rf("0x1_0000")})', eum('rf'), end='pad', n=80)
    # interrupts delivered by the CPU through OSTD's own stubs
    after = lambda n: lambda p, q: dict(t=Struct('Mach', {**p.f, 'rip': u64(p.f['rip'].n + n)}), h=u64(0), sp0=Int(rd8(p, SCR + 4)))
    ksp = lambda r: {'r': {'rsp': SCR + 104 + 8 * 30 + r.randrange(0, 300)}, 'fl': r.getrandbits(22) & 0x240ed5 | 2}
    a('int 0x41 in ring 0, up to trap_handler', 'int 0x41', 'trap_kernel_asm(at_common(t, t.c.r[RSP] as int, 0x41, 0, 0, t.ss, 0), f, s2.c.mem_ret, s2.rip, s2)'.replace('s2.c.mem_ret', 'rd64(s2.c.mem, s2.c.r[RSP] as int)'), ksp, env=after(2), end='trap_handler', n=80)
    a('int 0x81 in ring 3, up to user_trap_entry', 'int 0x81', 'trap_user_asm(at_common(t, sp0, 0x81, 0, 0, 0, 0), f, s2.rip, s2)', usr, env=after(2), end='user_trap_entry_p', n=80)
    exc = lambda i, n=0: lambda p, q: {**after(n)(p, q), 'ec': u64({14: {'ld': 4, 'st': 6}.get('ld'), 13: 0, 6: 0}[i]), 'c2v': q.f['c'].f['sys'].get(CR2)}
    a('#PF in ring 3 (error code)', 'mov rax, [rdx]', 'trap_user_asm(at_common(t, sp0, 14, 4, t.c.r[RDX], 0, 0), f, s2.rip, s2)', lambda r: mix(usr(r), {'idt': 2, 'r': {'rdx': HOLE + r.randrange(0, 1 << 20)}}), env=after(0), end='user_trap_entry_p',
      diff='对故障, 硬件压入的 rflags 里 RF = 1; deliver 的注释说 t 是 CPU 保存的副本, 所以 t.rflags 要含 RF')
    masked = 'Mach { c: Cpu { mem: wr64(s2.c.mem, sp0 / 16 * 16 - 24, rd64(s2.c.mem, sp0 / 16 * 16 - 24) & !0x1_0000), ..s2.c }, ..s2 }'
    norf = lambda r: (lambda v: {**v, 'fl': v['fl'] & ~0x10000})(usr(r))
    a('  same, pushed RF ignored', 'mov rax, [rdx]', f'trap_user_asm(at_common(t, sp0, 14, 4, t.c.r[RDX], 0, 0), f, s2.rip, {masked})', lambda r: mix(norf(r), {'idt': 2, 'r': {'rdx': HOLE + r.randrange(0, 1 << 20)}}), env=after(0), end='user_trap_entry_p')
    a('  #GP in ring 3, pushed RF ignored', 'hlt', f'trap_user_asm(at_common(t, sp0, 13, 0, 0, 0, 0), f, s2.rip, {masked})', lambda r: mix(norf(r), {'idt': 2}), env=after(0), end='user_trap_entry_p')
    a('  #UD in ring 3, pushed RF ignored', 'ud2', f'trap_user_asm(at_common(t, sp0, 6, 0, 0, 0, 0), f, s2.rip, {masked})', lambda r: mix(norf(r), {'idt': 2}), env=after(0), end='user_trap_entry_p')
    def tr(r):
        v = ir(False)(r); o = 8 * r.randrange(14, 70); m = {o + 136 + i * 8: v['mem'][k] for i, k in enumerate(sorted(v['mem']))}
        return {'r': {'rsp': SCR + o}, 'mem': m}
    a('trap_kernel_return', 'jmp trap_ret', rf('trap_kernel_return(s, 0).c.rflags') + ' == trap_kernel_return(s, f)', tr, end='pad', n=80)
    # __vcpu_run with vmwrite, vmlaunch and vmresume replaced
    vr = lambda r: {'r': {'rdi': SCR + 112, 'rsi': r.choice([0, 1, rnd(r)]), 'rsp': SCR + 8 * r.randrange(55, 98)}}
    vv = lambda p, q: dict(vm=lambda: 0, ret=u64(rd8(q, reg(p, 'rsp') - 8)), hr=u64(rd8(q, SCR + 104)), old=u64(rd8(p, SCR + 104)))
    fixm = 'Mach { c: Cpu { mem: wr64(s2.c.mem, 0x%x, old), vmcs: s2.c.vmcs.insert(0x6C14, hr), ..s2.c }, ..s2 }' % (SCR + 104)
    a('__vcpu_run, VMfailValid', 'call __vcpu_run', f'vcpu_run_asm(Mach {{ launched: c.r[RSI] == 0, ..s }}, ret, None, f, Mach {{ launched: c.r[RSI] == 0, rip: ret, ..{fixm} }}) && s2.rip == ret', vr, vv)
    a('__vm_exit_handler', 'jmp __vm_exit_handler', 'vm_exit_asm(s, f, s2)',
      lambda r: (lambda o: {'r': {'rsp': SCR + o}, 'mem': {o: SCR + 112, o + 56: 'pad'}})(8 * r.randrange(45, 90)), end='pad')
    # the EFI entry with three relocation entries
    def efi(r):
        ts = r.sample(range(24, 90), 3); m = {}
        for i, t in enumerate(ts): m |= {104 + 24 * i: 0x100000 + SCR + 8 * t - 0xA00000, 112 + 24 * i: 8 | r.getrandbits(32) << 32}
        return {'r': {'rsp': SCR + 8 * 95}, 'mem': m}
    ey = lambda p, q: dict(y=Struct('EfiSyms', dict(base=u64(0xA00000), rela_start=u64(SCR + 104), rela_end=u64(SCR + 176), main=u64(SYM['main_efi_common64']))))
    a('EFI PE entry', 'jmp entry_efi_pe64', 'efi_setup_asm(s, y, true, rd64(s2.c.mem, s2.c.r[RSP] as int), s2)', efi, ey, end='main_efi_common64')
    a('EFI handover entry', 'jmp entry_efi_handover64', 'efi_setup_asm(s, y, false, rd64(s2.c.mem, s2.c.r[RSP] as int), s2)', efi, ey, end='main_efi_common64')
    return C

def modules(text=None):
    ov = {'in_win': lambda w, a, n: all(w.has(a.n + i) for i in range(n.n)), 'max_user': lambda: Int(1 << 47), 'sym': lambda l: Int({'Move': 1, 'MemcpyExit': 2, 'Set': 3, 'MemsetExit': 4, 'Load': 5, 'LoadFault': 6, 'Cmpxchg': 7, 'CmpxchgFault': 8}[l.name])}
    m = lambda o, k: int.from_bytes(bytes(M.post.f['c'].f['mem'].get(SCR + 200 + o + i).n for i in range(k)), 'little')
    # the parts of the FPU state, read from the fnsave image
    ov |= {'x87_cw': lambda f: V(m(0, 2), 'u16'), 'x87_sw': lambda f: V(m(4, 2), 'u16'), 'x87_tw': lambda f: V(m(8, 2), 'u16'), 'x87_fip': lambda f: u64(m(12, 4)),
           'x87_fdp': lambda f: u64(m(20, 4)), 'x87_fop': lambda f: V(m(18, 2) & 0x7ff, 'u16'), 'sse_part': lambda f: Int(0)}
    M = Module('x86_sys', 'x86', 'x86_state', 'common', override=ov, text=text, universe=sorted(set(range(-2, 40)) | set(MSR) | {CR0, CR2, CR3, CR4, 0xC0000080}))
    # `exists|c: Cpu|` in trap_*_asm: the state after trap_common, which the final state determines
    def witness(env):
        s, fl = env['s'], env['fl']
        return M.run('{ let p = push(Cpu { rflags: s.c.rflags & !DF, ..s.c }, s.c.r[RAX]); let cs = rd(p.mem, p.r[RSP] + 32, 2) as u64 & 3;'
                     ' Cpu { rflags: fl, ..setr(p, RAX, (p.r[RAX] & !0xFFFFu64) | cs) } }', {'s': s, 'fl': fl})
    M.witness = {'c': witness}
    BASE.update(M.run('mach0()', {}).f); CBASE.update(BASE['c'].f)
    return [M]

if __name__ == '__main__':
    for acc in [a for a in sys.argv[1:] if a[0] != '-'] or ['kvm', 'tcg']:
        main(acc)
