"""transcribe.py: do the comments in each `_asm` list the instructions of the site, in order?

Both sides become lists of instructions. Source: the strings of the asm! block or the included .S file, without
labels and directives. Spec: the `//` comments of the `_asm` function, with the comments of the helpers it calls
put at the place of the call. An operand of asm! ({..}) matches any register or name in the comment. `a ... b`
in a comment stands for every instruction between a and b.
What is reported is judged by hand in JUDGED; anything not judged makes the program fail.
This compares comments with the source. Whether the Verus expression next to a comment means that instruction is
not checked here; the machine tests (rv64.py, a64.py, la64.py, x64.py) check that for most of them."""
import json, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPEC, ROOT = HERE.parent, Path.home() / 'routes/asterinas/ostd'
MODS = ['x86', 'x86_sys', 'riscv', 'arm', 'arm_sys', 'loongarch']

# ---------------------------------------------------------------- source side
def strings(t):
    """The string literals of an asm! block, joined; a literal that is an operand's value is not code."""
    t = re.sub(r'concat!\(([^()]*(?:\([^()]*\)[^()]*)*)\)', lambda m: '"' + ''.join('{c}' if p.strip().startswith('stringify') else p.strip()[1:-1] for p in re.findall(r'"[^"]*"|stringify!\([^)]*\)', m[1])) + '"', t)
    i, out = t.index('!') + 1, []
    for m in re.finditer(r'//[^\n]*|"((?:[^"\\]|\\.)*)"', t[i:]):
        if m[1] is None: continue
        before = t[i:i + m.start()].rstrip()
        if before.endswith('(') and not re.search(r'(asm!|concat!)\s*\($', t[:i + m.start()].rstrip()) and not before == '(': continue      # in("w0"), clobber_abi("C")
        out.append(m[1].replace('\\n', '\n'))
    return '\n'.join(out)
def clean(t, arch):
    t = re.sub(r'/\*.*?\*/', lambda m: '\n' * m[0].count('\n'), t, flags=re.S)
    out = []
    for l in t.split('\n'):
        l = re.sub(r'//.*', '', l)
        l = re.sub(r'(^|\s)#(?!\d|-|\\|\(|~|\{).*', '', l) if arch == 'arm' else re.sub(r'#.*', '', l)
        out.append(l)
    return out
DATA = ('.long', '.short', '.byte', '.quad', '.ascii', '.asciz', '.word', '.incbin')
def instrs(t, arch, data=False):
    """[(line, label, text)] of the instructions, macros in the form they are written."""
    out, lab, mac = [], '', 0
    for n, l in enumerate(clean(t, arch), 1):
        for p in l.split(';'):
            p = p.strip()
            while m := re.match(r'([\w.$]+):\s*', p): lab = m[1]; p = p[m.end():]
            if not p: continue
            w = p.split()[0]
            if w in ('.macro', '.rept', '.irp'): mac += w == '.macro'; 
            if w == '.endm': mac -= 1; continue
            if w[0] == '.' and not (data and w in DATA) or re.match(r'\w+\s*=', p): continue
            if out and out[-1][2] == 'lock' and out[-1][0] == n: out.pop(); p = 'lock ' + p
            out.append((n, lab + (' (macro)' if mac else ''), ' '.join(p.split())))
    return out

# ---------------------------------------------------------------- spec side
def load():
    F, sites = {}, []
    for m in MODS + ['common']:
        L = (SPEC / f'{m}.rs').read_text(encoding='utf8').split('\n')
        for i, l in enumerate(L):
            if g := re.match(r'// @site (\S+):(\d+) .*?name=(\w+)', l): sites.append((m, g[1], int(g[2]), g[3]))
            if g := re.match(r'(?:pub )?(?:open )?spec fn (\w+)', l):
                j = i
                while not L[j].startswith('}'): j += 1
                F[m, g[1]] = (i + 1, L[i:j + 1])
    return F, sites
def comments(F, m, f, seen=()):
    """[(spec line, text)] with the comments of called helpers spliced in."""
    n, L = F[m, f]; out = []
    k = next(i for i, l in enumerate(L) if '{' in l)
    for i, l in enumerate(L):
        code, _, com = l.partition('//')
        for g in re.finditer(r'\b(\w+)\(', code if i >= k else ''):
            h = g[1]
            if h != f and h not in seen and (m, h) in F and h != 'percpu' and not h.endswith('_asm'): out += comments(F, m, h, seen + (f,))
        if com: out.append((f'{m}.rs:{n + i}', com.strip()))
    return out

def norm(t):
    """Spaces, case and the sigils that the comments leave out."""
    t = t.lower().replace('$', '').replace('\\', '').replace('loongarch_csr_', '').replace('"', '').replace('`', '')
    t = re.sub(r'\bqword ptr\b|\bdword ptr\b|\boffset\b', lambda m: m[0], t)
    t = re.sub(r'\s*([,\[\]+\-*()|])\s*', r'\1', t)
    return re.sub(r'\s+', ' ', t).strip(' .:')
HEAD = re.compile(r'[a-z][\w.]*$')
def match(src, com):
    """An operand of asm! or a constant named in {..} may be written as anything without a comma."""
    def one(x):
        if x[:1] != '{': return re.escape(x)
        w = re.search(r':(\w)\}', x)                # {0:l}: if the comment gives a width, it is this one
        return r'(?:\{[^}]*:%s\}|[^,\[\]{}]+)' % w[1] if w else r'(?:\{\w*\}|[^,\[\]{}]+)'
    p = ''.join(map(one, re.split(r'(\{[^}]*\})', norm(src))))
    c = norm(com)
    if re.fullmatch(r'j\w+|b\w*|call', c) and c == norm(src).split()[0]: return True      # a branch without its target
    return re.fullmatch(p, c) is not None

def fragments(cs, heads):
    """Comments cut into instruction texts, '...' marks, and words."""
    out = []
    for at, c in cs:
        c = re.sub(r'\.\.\.+', ' ... ', c)
        for p in re.split(r';|(\.\.\.)', c):
            if p is None or not p.strip(): continue
            p = p.strip()
            if p == '...': out.append((at, 'dots', p)); continue
            # an instruction starts with a mnemonic the source file uses; what follows a sentence end is a remark
            q = re.sub(r'\.\s+(?=[A-Z`]).*$|\.$', '', p)
            parts = re.split(r'(?<=[\w\])]):\s(?=[a-z])', q)
            q = next((x for x in parts if x.split()[0].lower() in heads), q); q = re.sub(r'\s+\((?=[a-z ]*[a-z]{3,} )[^)]*\)$', '', q)
            q = re.sub(r'^else\s+', '', q)
            w = q.split()[0].lower() if q.split() else ''
            out.append((at, 'ins' if w in heads else 'words', q if w in heads else p))
    return out

def align_set(src, frs):
    """For a summary: which instructions are named at all. The order is judged by reading."""
    used, out = {}, []
    for at, k, t in frs:
        if k != 'ins': continue
        hit = [x for x in range(len(src)) if match(src[x][2], t)]
        if not hit: out.append(('extra', None, (at, t)))
        for x in hit: used.setdefault(x, (at, t))
    return out + [('same' if x in used else 'missing', s, used.get(x)) for x, s in enumerate(src)]

def align(src, frs):
    """Walk both lists. Returns [(kind, source instruction or None, comment or None)]."""
    ins = [f for f in frs if f[1] != 'words']; S = [s[2] for s in src]; out = []; i = 0; used = set(); dots = None
    for at, k, t in ins:
        if k == 'dots': dots = (at, i); continue
        j = next((x for x in range(i, len(S)) if match(S[x], t)), None)
        if j is None:
            back = next((x for x in range(0, i) if x not in used and match(S[x], t)), None)
            if back is not None: used.add(back); out.append(('reordered', src[back], (at, t)))
            else: out.append(('extra', None, (at, t)))
            continue
        for x in range(i, j): out.append(('elided' if dots else 'missing', src[x], (dots[0], '...') if dots else None))
        used |= {j} | (set(range(i, j)) if dots else set()); out.append(('same', src[j], (at, t))); i = j + 1; dots = None
    for x in range(i, len(S)): out.append(('missing', src[x], None))
    return [o for o in out if not (o[0] == 'missing' and o[1] in [src[u] for u in used])]

# Which spec functions describe which labels of a .S file. A site that is not here is <name>_asm against the whole file.
# 'set': the spec is a summary, its comments are grouped by effect, not in the order of the code.
PLAN = {
    ('x86_sys', 'context_switch'): [('context_switch_asm', 'context_switch'), ('first_context_switch_asm', 'first_context_switch'), ('task_entry_wrapper_asm', 'kernel_task_entry_wrapper')],
    ('x86_sys', 'trap'): [('trap_stub', '|_trap_handlers|trap_handler_table'), ('trap_common_asm', 'trap_common'), ('trap_user_asm', '_trap_from_user'), ('trap_kernel_asm trap_kernel_return', '_trap_from_kernel')],
    ('x86_sys', 'syscall'): [('enter_user_mode_asm', 'enter_user_mode|enter_user_mode_via_iret'), ('syscall_entry_asm', 'syscall_entry'), ('user_trap_entry_asm', 'user_trap_entry|leave_user_mode')],
    ('x86_sys', 'vcpu_run'): [('vcpu_run_asm', '__vcpu_run|__vcpu_run_launch|__vcpu_run_resume|__vcpu_run_fail'), ('vm_exit_asm', '__vm_exit_handler')],
    ('x86_sys', 'efi_setup'): [('efi_setup_asm reloc_iter', None, 'set')],
    ('x86_sys', 'bsp_boot'): [('bsp_boot_asm bsp_setup_tables boot_info_save boot_page_tables bsp_mode_asm magic_ok', None, 'set')],
    ('x86_sys', 'ap_boot'): [('ap_boot_asm ap_mode_asm', None, 'set')],
    ('riscv', 'fpu'): [('fpu_save_asm', None, 'set'), ('fpu_load_asm', None, 'set')],
    ('riscv', 'context_switch'): [('context_switch_asm', 'context_switch|first_context_switch'), ('first_context_switch_asm', 'first_context_switch'), ('', 'kernel_task_entry_wrapper')],
    ('riscv', 'trap'): [('trap_from_user_asm trap_from_kernel_asm trap_save', '|trap_entry|_trap_from_kernel|_trap_from_user|_end_trap_from_kernel|_end_trap_from_user', 'set'), ('run_user_asm', 'run_user|_trap_return')],
    ('riscv', 'bsp_boot'): [('bsp_boot_asm bsp_tables', None, 'set')],
    ('riscv', 'ap_boot'): [('ap_boot_asm', None, 'set')],
    ('arm_sys', 'fpu'): [('fpu_save_asm', '|save_fpsimd_context', 'set'), ('fpu_load_asm', '|load_fpsimd_context', 'set')],
    ('arm_sys', 'context_switch'): [('context_switch_asm', 'context_switch'), ('first_context_switch_asm', 'first_context_switch'), ('', 'kernel_task_entry_wrapper')],
    ('arm_sys', 'trap'): [('trap_from_user_asm trap_from_kernel_asm kernel_trap_return', '|trap_common|_trap_from_kernel|_trap_from_user|__vectors', 'set'), ('run_user_asm', 'run_user|_trap_return')],
    ('arm_sys', 'bsp_boot'): [('bsp_boot_asm boot_tables', None, 'set')],
    ('loongarch', 'fpu'): [('fpu_save_asm', 'save_fpu_context|_fpu_save_lsx|_fpu_save_lasx|_fpu_save_control', 'set'), ('fpu_load_asm', 'load_fpu_context|_fpu_load_lsx|_fpu_load_lasx|_fpu_load_control', 'set')],
    ('loongarch', 'context_switch'): [('context_switch_asm', 'context_switch|first_context_switch'), ('first_context_switch_asm', 'first_context_switch'), ('', 'kernel_task_entry_wrapper')],
    ('loongarch', 'trap'): [('trap_entry_asm', '|trap_entry|_trap_from_kernel|_trap_from_user|_end_trap_from_kernel|_end_trap_from_user', 'set'), ('run_user_asm', 'run_user|_trap_return')],
    ('loongarch', 'bsp_boot'): [('bsp_boot_asm', '_start|_start_virt', 'set'), ('bsp_boot_refill_asm', '_handle_tlb_refill|_invalid_pte|_fill_tlb', 'set')],
}
HEADERS = ('multiboot_header', 'multiboot2_header', 'pvh_note', 'linux_header')      # data only: headers.py

def compare(F, site, rec):
    """Rows (function, kind, source, comment) of one site."""
    m, f, n, name = site
    if rec['include']: t = (ROOT / f).parent.joinpath(rec['include'][0]).read_text(); full = instrs(t, rec['arch'])
    else: full = instrs(strings(rec['text']), rec['arch'], True)
    heads = {x[2].split()[0].lower() for x in full} | {'lock'}; rows = []; words = []
    for fns, labels, *mode in PLAN.get((m, name), [(name + '_asm', None)]):
        labs = None if labels is None else set(labels.split('|'))
        src = [x for x in full if labs is None or x[1].replace(' (macro)', '') in labs]
        cs, seen = [], ()
        for g in fns.split():
            cs += comments(F, m, g)
        fr = fragments(cs, heads); words += [(a, t) for a, k, t in fr if k == 'words']
        rows += [(fns.split()[0] if fns else '', *r) for r in (align_set if mode else align)(src, fr)]
    return rows, words

# Judged by reading, one entry per run of source lines or per comment text. Kinds:
#   control  a branch, jump or label; the spec has an if, a recursion or a conjunct in its place
#   merged   the effect is in the expression, together with others; no comment names the instruction
#   scratch  only computes a value for a later instruction; the register ends in a set the spec leaves open
#   short    the comment names the instruction in another form (range, macro, no operands, a remark after it)
#   after    outside the spec function: the instruction after its end, or reached only if the callee returns or in a dead loop
#   silent   the effect is nowhere in the spec function
C, M, T, S_, A, X = 'control', 'merged', 'scratch', 'short', 'after', 'silent'
JUDGED = {
    ('x86', 'enable_local_and_halt'): [('2-2', S_, 'hlt, handler, iretq stands on the line of resumed(..)'), ('hlt raises', S_, 'a remark, not an instruction')],
    ('x86_sys', 'context_switch'): [('13-18', S_, 'a range whose end is written without its mnemonic')],
    ('x86_sys', 'trap'): [('29-58', C, 'the 256 stubs: push i in trap_stub, the jump and the table are the choice of i')],
    ('x86_sys', 'vcpu_run'): [('54-59', S_, 'one comment for both instructions; success is the Some(x) branch'), ('vmlaunch / vmresume', S_, 'the same')],
    ('x86_sys', 'payload'): [('1-9', S_, 'the file name comes from env!; payload_items holds its bytes'), ('.incbin', S_, 'the same')],
    ('x86_sys', 'efi_setup'): [
        ('15-26', A, 'legacy entry points: a halt loop'), ('45-45', A, 'reached only if the callee returns'), ('59-72', C, 'pe chooses the entry'),
        ('82-83', M, 'rcx is load_offset(y)'), ('86-89', M, 'n_rela(y), y.rela_start; n == 0 is the jae'), ('93-93', M, 'reloc_types_ok reads the type'),
        ('102-104', C, 'the recursion on n'), ('112-116', A, 'a halt loop')],
    ('x86_sys', 'legacy32_setup'): [('46-53', A, 'reached only if main returns'), ('cmp eax', S_, 'the check stands in the conjuncts below'), ('jne halt', S_, 'the same')],
    ('x86_sys', 'bsp_boot'): [
        ('44-44', M, 'y.stack_top'), ('51-51', C, ''), ('63-74', M, 'y.stack_top, y.pt, y.long_mode_low'), ('91-108', M, 'y.stack_top; the jump is the match on k'), ('115-118', M, 'magic_ok'),
        ('123-127', M, 'BootKind::Multiboot2 pushes 2'), ('132-132', M, 'y.protected_mode'), ('140-145', T, 'ds, es, fs, gs selectors are not modelled (stated in the notes); the bases are free'),
        ('151-175', M, 'bsp_mode_asm: old CR4, EFER, CR0 with bits set'), ('179-265', M, 'boot_page_tables: fill, ten put, 2048 L2 entries'), ('268-269', C, 'macro expansion'),
        ('317-322', M, 'ss: 0; the other selectors are not modelled'), ('325-328', M, 'KERNEL_VMA in rsp; the jump'), ('343-346', M, 'fill(y.bss, y.bss_len)'),
        ('354-357', M, 'edx_eax(y.cpu_local_va)'), ('362-373', C, 'the if on t'), ('383-385', C, 'the target is in the if on t'), ('391-393', C, ''), ('399-401', C, ''), ('406-413', C, ''),
        ('loop', S_, ''), ('lea edx, .', S_, 'the address is elided'), ('or rsp, KERNEL_VMA', S_, 'the constant goes through rbx'), ('mov cr3', S_, ''), ('retf', S_, ''), ('call rax', S_, '')],
    ('x86_sys', 'ap_boot'): [
        ('25-40', M, 'ap_mode_asm; root'), ('49-49', C, ''), ('57-63', M, 'the macro; cs: 8, rip'), ('72-81', M, 'CR0 | 1; ap_gdtr is replaced before the end'), ('101-118', M, 'EFER | LME_LMA, CR0 | PG; cs'),
        ('130-138', M, 'ss: 0; the other selectors are not modelled'), ('168-170', M, 'edx_eax(gs)'), ('181-181', A, 'reached only if the callee returns'), ('retf / ljmp', S_, ''), ('mov cr3', S_, '')],
    ('riscv', 'memcpy_fallible'): [('17-25', C, 'the recursion of memcpy_iter and k <= n')],
    ('riscv', 'memset_fallible'): [('15-20', C, 'the recursion of memset_iter and k <= n')],
    ('riscv', 'atomic_cmpxchg_fallible'): [('22-28', S_, 'one comment line for the whole loop'), ('bne t0', S_, ''), ('sc.w t1', S_, 'the failing sc.w is junk in t1'), ('csrc', S_, '')],
    ('riscv', 'fpu'): [('5-225', M, 'macros for three widths and both directions: fpu_saved and load_arr over 32 registers'), ('lw t0', S_, 'w for reg_size')],
    ('riscv', 'context_switch'): [('29-44', M, 'load_regs over ctx_slots, the same as in context_switch_asm'), ('53-53', A, 'the body of the new task, not of the switch')],
    ('riscv', 'trap'): [
        ('22-25', C, 'macro bodies'), ('37-37', S_, ''), ('40-41', M, 'f = sp - FRAME_SIZE in trap_from_kernel_asm'), ('47-76', S_, 'a range in one comment'), ('84-86', M, 'the three wr64 of trap_save'),
        ('100-114', M, 'load_regs over kstack_slots'), ('123-137', M, 'save_regs over kstack_slots'), ('185-185', A, 'the spec stops before sret; the note says so'),
        ('bnez sp', S_, ''), ('store_sp x1', S_, 'a range'), ('load_sp x1', S_, 'a range'), ('sret follows', S_, ''), ('csrw sscratch', S_, 'the source is the pseudo-instruction csrw of the same register')],
    ('riscv', 'bsp_boot'): [
        ('45-52', M, 'y.start % 2 MiB == 0, y.end <= 128 GiB'), ('55-59', M, 'wr64(y.offset_cell, start_va - start)'), ('65-74', M, 'save_arr over kernel_ptes, n_huge entries'),
        ('79-98', M, 'the three wr64 of the upper levels'), ('101-101', X, 'sfence.vma: no TLB in the effect'), ('105-126', M, 'satp_of(root, mode); mode is what the read-back finds'), ('130-130', A, 'a dead loop, excluded by the conjuncts'),
        ('133-133', X, 'sfence.vma: no TLB in the effect'), ('136-140', M, 'y.stack_top_va; the jump'), ('194-203', M, 'fill(y.bss, y.bss_len)'), ('208-214', M, 'y.cpu_local_va; the jump to Rust'), ('217-217', A, 'a dead loop'),
        ('srli', S_, 'in pte()'), ('ori flags', S_, 'in pte()'), ('beq t0', S_, '')],
    ('riscv', 'ap_boot'): [
        ('31-31', M, 'A1 = s.x[A0]'), ('34-55', M, 'root; satp_of(root, mode)'), ('59-59', A, 'a dead loop'), ('62-62', X, 'sfence.vma: no TLB in the effect'), ('65-67', M, 'the jump to the high address'),
        ('92-97', M, 'the lr.d/sc.d loop as one atomic add; the note says so'), ('100-101', M, 'arr'), ('110-124', M, 'SP, GP, fp = 0, A0 = id; the jump'), ('127-127', A, 'a dead loop'), ('beq t3', S_, ''), ('sc.d', S_, '')],
    ('arm_sys', 'memcpy_fallible'): [('15-15', C, 'the recursion and k <= n')],
    ('arm_sys', 'memset_fallible'): [('13-13', C, 'the recursion and k <= n')],
    ('arm_sys', 'atomic_cmpxchg_fallible'): [('b.ne', S_, 'two comments for one instruction: failed rounds in cmpxchg_iter, the last in _asm'), ('stxr', S_, 'the same'), ('ldxr', S_, 'the same'), ('cmp', S_, 'the same'), ('cbnz', S_, 'the same')],
    ('arm_sys', 'fpu'): [('6-27', M, 'the macro: fpu_saved, load_arr over 32 registers'), ('29-31', M, 'fpu_saved; x1, x2 are set in s1'), ('43-43', M, 'the macro'), ('ldp q0', S_, 'a range')],
    ('arm_sys', 'context_switch'): [('9-12', S_, 'a range'), ('39-39', A, 'the body of the new task'), ('stp x19', S_, 'listed after the mov of sp; they touch different registers'), ('mov sp', S_, 'the same')],
    ('arm_sys', 'trap'): [
        ('26-38', S_, 'a range'), ('53-53', S_, 'written #3'), ('62-62', M, 'sp_tpidr_saved'), ('78-78', M, 'sp_tpidr_saved'), ('86-89', S_, 'a range'), ('97-121', C, 'the 16 vectors choose source and kind'),
        ('147-147', S_, ''), ('175-175', A, 'eret is after the function'), ('mov x1', S_, 'written #0x3'), ('beq', S_, ''), ('add sp', S_, ''), ('ldp x1', S_, 'of _trap_return'), ('msr', S_, 'of _trap_return, or listed after the second register; the order of the two msr does not matter'), ('ldr x29', S_, 'of _trap_return'), ('ldp lr', S_, 'of _trap_return')],
    ('arm_sys', 'bsp_boot'): [('76-86', M, 'y.header4_run == y.header4; CURRENTEL == 4'), ('89-93', S_, 'the constant is elided: TCR_BOOT, MAIR_BOOT'), ('109-109', S_, 'SCTLR_BOOT'), ('116-117', S_, ''), ('ldr x4', S_, ''), ('mov x4', S_, ''), ('br to', S_, '')],
    ('loongarch', 'fpu'): [('16-281', M, 'three widths: vec_save, vec_load_i, save_arr over 32 registers and 8 flags; the unit bits in fpu_on_i'), ('movcf2gr', S_, 'a range'), ('st.b', S_, 'a range'), ('ld.bu', S_, 'a range'), ('movgr2cf', S_, 'a range'), ('csrwr', S_, '')],
    ('loongarch', 'context_switch'): [('27-40', M, 'load_regs over ctx_slots, the same as in context_switch_asm'), ('49-49', A, 'the body of the new task')],
    ('loongarch', 'trap'): [
        ('5-8', C, 'macro bodies'), ('33-61', S_, 'a range'), ('64-68', M, 'csrrd(..) without a comment'), ('89-101', S_, 'a range'), ('137-139', M, 'csrwr(..) without a comment'), ('csrwr $t0', S_, 'the comment stands on the last line; it is evaluated first')],
    ('loongarch', 'bsp_boot'): [
        ('41-77', M, 'li and csrwr in one csrwr(setx(..))'), ('83-96', M, 'the same'), ('116-116', S_, 'spelled DMW1'), ('129-133', M, 'csrwr(..), pgd(t)'), ('136-148', S_, 'lddir with level = 3, 2, 1'), ('157-157', C, ''),
        ('161-170', M, 'csrwr(..), csrrd(..)'), ('172-172', A, 'the spec stops before ertn; the note says so'), ('csrwr', S_, ''), ('csrrd', S_, ''), ('lddir', S_, ''), ('ertn follows', S_, '')],
}

def judge(site, kind, s, c):
    for key, what, why in JUDGED.get((site[0], site[3]), []):
        if g := re.fullmatch(r'(\d+)-(\d+)', key):
            if kind == 'missing' and int(g[1]) <= s[0] <= int(g[2]): return what, why
        elif c and kind != 'missing' and norm(c[1]).startswith(norm(key)): return what, why
    return None

def main():
    recs = {(r['file'], r['line']): r for r in map(json.loads, open(SPEC.parent.parent / 'results/asm-sites.jsonl', encoding='utf8'))}
    F, sites = load(); out = []
    lost = set(recs) - {(s[1], s[2]) for s in sites}
    for site in sites:
        if site[3] in HEADERS: continue
        rows, words = compare(F, site, recs[site[1], site[2]])
        n = {}; todo = []; judged = {}
        for fn, kind, s, c in rows:
            n[kind] = n.get(kind, 0) + 1
            if kind in ('same', 'elided'): continue
            j = judge(site, kind, s, c); d = {'fn': fn, 'kind': kind, 'source': s and f'{s[0]}: {s[2]}', 'comment': c and list(c)}
            if j is None: todo.append(d)
            else: judged.setdefault(j, []).append(d)
        out.append({'site': site[3], 'module': site[0], 'file': site[1], 'line': site[2], 'count': n, 'remarks': len(words), 'unjudged': todo,
                    'judged': [{'verdict': k[0], 'why': k[1], 'items': v} for k, v in judged.items()]})
    return out, sorted(lost)

if __name__ == '__main__':
    out, lost = main(); clean_ = 0
    for r in out:
        if set(r['count']) <= {'same'}: clean_ += 1; continue
        k = {}
        for j in r['judged']: k[j['verdict']] = k.get(j['verdict'], 0) + len(j['items'])
        print(f"{r['module'] + ' ' + r['site']:40s} {r['count']}  judged {k}")
        for d in r['unjudged']: print('    NOT JUDGED', d)
        if '-v' in sys.argv:
            for j in r['judged']:
                for d in j['items']: print('   ', j['verdict'], d['kind'], d['source'] or d['comment'], '|', j['why'])
    bad = sum(len(r['unjudged']) for r in out)
    print(f"{len(out)} sites ({clean_} with every instruction named, in order); not judged: {bad}; sites without a spec: {lost}")
    sys.exit(bool(bad or lost))
