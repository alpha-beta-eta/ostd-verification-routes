// SPDX-License-Identifier: MPL-2.0
//! x86-64: boot, traps, user/guest entry, task switch. 17 sites.
use vstd::prelude::*;

use crate::common::*;
use crate::x86_state::*;

verus! {

// ============================================================ machine
/// A CPU together with the state that only control transfers touch.
pub ghost struct Mach {
    pub c: Cpu,
    pub rip: u64,
    /// Selectors, zero-extended.
    pub cs: u64,
    pub ss: u64,
    /// Base of the task state segment loaded in TR.
    pub tss: u64,
    /// Base of the interrupt descriptor table loaded in IDTR.
    pub idt: u64,
    /// Base of the global descriptor table loaded in GDTR.
    pub gdt: u64,
    /// Launch state of the current VMCS; meaningful only if `c.vmcs_ptr` is Some.
    pub launched: bool,
    /// Outside 64-bit mode: the cached descriptors of CS, DS, ES and SS have
    /// base 0 and limit 4 GiB, so an offset is a linear address, and CS is a
    /// 32-bit segment. Not used in 64-bit mode.
    pub flat: bool,
    /// Linear addresses that the active translation maps to themselves,
    /// readable, writable and executable. All of them while paging is off.
    /// Only the boot code uses this field.
    pub id: ISet<int>,
    /// Host virtual addresses (as in `c.mem`) whose memory the guest can change
    /// under the EPT and the controls of the current VMCS.
    pub guest_mem: ISet<int>,
    /// What the page tables at each physical root map, writable: virtual to
    /// physical. NX is not modelled; the boot tables leave it clear where code
    /// runs. Only the AP boot code uses this field.
    pub tables: IMap<int, IMap<int, int>>,
}

pub type MachTok = Token<Mach>;

pub spec const R11: int = 11;

pub spec const STAR: int = 0xC000_0081;
pub spec const LSTAR: int = 0xC000_0082;
pub spec const FMASK: int = 0xC000_0084;

pub spec const TF: u64 = 0x100;
pub spec const IOPL: u64 = 0x3000;
pub spec const NT: u64 = 0x4000;
pub spec const RF: u64 = 0x1_0000;

pub spec const KERNEL_CS: u64 = 0x08;
pub spec const USER_SS: u64 = 0x2B;  // index 5, RPL 3
pub spec const USER_CS: u64 = 0x33;  // index 6, RPL 3

pub open spec fn mach0() -> Mach {
    Mach {
        c: cpu0(),
        rip: 0,
        cs: KERNEL_CS,
        ss: 0,
        tss: 0,
        idt: 0,
        gdt: 0,
        launched: false,
        flat: true,
        id: ISet::new(|a: int| true),
        guest_mem: ISet::new(|a: int| false),
        tables: IMap::total(|root: int| IMap::empty()),
    }
}

pub open spec fn store(s: Cpu, a: int, v: u64) -> Cpu {
    Cpu { mem: wr64(s.mem, a, v), ..s }
}

pub open spec fn push(s: Cpu, v: u64) -> Cpu {
    let sp = (s.r[RSP] - 8) as u64;
    setr(store(s, sp as int, v), RSP, sp)
}

/// `pop r` for `r` other than rsp.
pub open spec fn pop(s: Cpu, r: int) -> Cpu {
    setr(setr(s, RSP, (s.r[RSP] + 8) as u64), r, rd64(s.mem, s.r[RSP] as int))
}

/// One push per value, in order.
pub open spec fn push_vals(s: Cpu, vs: Seq<u64>) -> Cpu
    decreases vs.len(),
{
    if vs.len() == 0 { s } else { push(push_vals(s, vs.drop_last()), vs.last()) }
}

/// One `push r` per register, in order; none of them is rsp.
pub open spec fn push_regs(s: Cpu, l: Seq<int>) -> Cpu {
    push_vals(s, l.map_values(|r: int| s.r[r]))
}

/// One `pop r` per register, in order; none of them is rsp.
pub open spec fn pop_regs(s: Cpu, l: Seq<int>) -> Cpu
    decreases l.len(),
{
    if l.len() == 0 { s } else { pop(pop_regs(s, l.drop_last()), l.last()) }
}

pub open spec fn regs_ok(l: Seq<int>) -> bool {
    &&& forall|i: int| 0 <= i < l.len() ==> #[trigger] l[i] != RSP
    &&& forall|i: int, j: int| 0 <= i < j < l.len() ==> #[trigger] l[i] != #[trigger] l[j]
}

pub proof fn push_vals_ok(s: Cpu, vs: Seq<u64>)
    requires
        s.r[RSP] >= 8 * vs.len(),
    ensures
        ({
            let s2 = push_vals(s, vs);
            let lo = s.r[RSP] - 8 * vs.len();
            &&& s2 == (Cpu { r: s2.r, mem: s2.mem, ..s })
            &&& s2.r[RSP] == lo
            &&& forall|r: int| r != RSP ==> #[trigger] s2.r[r] == s.r[r]
            &&& forall|i: int| !(lo <= i < s.r[RSP]) ==> #[trigger] s2.mem[i] == s.mem[i]
            &&& owns(s.mem, lo, 8 * vs.len() as int) ==> s2.mem.dom() =~= s.mem.dom()
            &&& forall|i: int|
                0 <= i < vs.len() ==> rd64(s2.mem, s.r[RSP] - 8 * (i + 1)) == #[trigger] vs[i]
        }),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let p = vs.drop_last();
        push_vals_ok(s, p);
        let s1 = push_vals(s, p);
        let s2 = push_vals(s, vs);
        let a = s1.r[RSP] - 8;
        let v = vs.last();
        wr_at(s1.mem, a, 8, v as nat);
        assert forall|i: int| !(a <= i < s.r[RSP]) implies #[trigger] s2.mem[i] == s.mem[i] by {
            assert(s1.mem[i] == s.mem[i]);
        }
        assert forall|i: int| 0 <= i < vs.len() implies rd64(s2.mem, s.r[RSP] - 8 * (i + 1))
            == #[trigger] vs[i] by {
            rd64_wr64(s1.mem, a, v, s.r[RSP] - 8 * (i + 1));
            if i < p.len() {
                assert(p[i] == vs[i]);
            }
        }
        if owns(s.mem, a, 8 * vs.len() as int) {
            owns_sub(s.mem, s.mem, a, 8 * vs.len() as int, a + 8, 8 * p.len() as int);
            owns_sub(s.mem, s1.mem, a, 8 * vs.len() as int, a, 8);
        }
    }
}

pub proof fn push_regs_ok(s: Cpu, l: Seq<int>)
    requires
        s.r[RSP] >= 8 * l.len(),
    ensures
        ({
            let s2 = push_regs(s, l);
            let lo = s.r[RSP] - 8 * l.len();
            &&& s2 == (Cpu { r: s2.r, mem: s2.mem, ..s })
            &&& s2.r[RSP] == lo
            &&& forall|r: int| r != RSP ==> #[trigger] s2.r[r] == s.r[r]
            &&& forall|i: int| !(lo <= i < s.r[RSP]) ==> #[trigger] s2.mem[i] == s.mem[i]
            &&& owns(s.mem, lo, 8 * l.len() as int) ==> s2.mem.dom() =~= s.mem.dom()
            &&& forall|i: int|
                0 <= i < l.len() ==> rd64(s2.mem, s.r[RSP] - 8 * (i + 1)) == s.r[#[trigger] l[i]]
        }),
{
    let vs = l.map_values(|r: int| s.r[r]);
    push_vals_ok(s, vs);
    assert forall|i: int| 0 <= i < l.len() implies rd64(
        push_regs(s, l).mem,
        s.r[RSP] - 8 * (i + 1),
    ) == s.r[#[trigger] l[i]] by {
        assert(vs[i] == s.r[l[i]]);
    }
}

pub proof fn pop_regs_ok(s: Cpu, l: Seq<int>)
    requires
        regs_ok(l),
        s.r[RSP] + 8 * l.len() <= u64::MAX,
    ensures
        ({
            let s2 = pop_regs(s, l);
            &&& same_but_r(s, s2)
            &&& s2.r[RSP] == s.r[RSP] + 8 * l.len()
            &&& forall|i: int|
                0 <= i < l.len() ==> s2.r[#[trigger] l[i]] == rd64(s.mem, s.r[RSP] + 8 * i)
            &&& forall|r: int| r != RSP && !l.contains(r) ==> #[trigger] s2.r[r] == s.r[r]
        }),
    decreases l.len(),
{
    if l.len() > 0 {
        let p = l.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] != RSP by {
            assert(p[i] == l[i]);
        }
        assert forall|i: int, j: int| 0 <= i < j < p.len() implies #[trigger] p[i]
            != #[trigger] p[j] by {
            assert(p[i] == l[i] && p[j] == l[j]);
        }
        pop_regs_ok(s, p);
        let s2 = pop_regs(s, l);
        let k = l[l.len() - 1];
        assert forall|i: int| 0 <= i < l.len() implies s2.r[#[trigger] l[i]] == rd64(
            s.mem,
            s.r[RSP] + 8 * i,
        ) by {
            if i < p.len() {
                assert(p[i] == l[i]);
                assert(l[i] != k);
            }
        }
        assert forall|r: int| r != RSP && !l.contains(r) implies #[trigger] s2.r[r] == s.r[r] by {
            assert(l.contains(k));
            if p.contains(r) {
                let i = choose|i: int| 0 <= i < p.len() && p[i] == r;
                assert(l[i] == r);
            }
        }
    }
}

/// Every address of `[a, a + n)` is in `s`.
pub open spec fn covers(s: ISet<int>, a: int, n: int) -> bool {
    forall|x: int| a <= x < a + n ==> #[trigger] s.contains(x)
}

/// None of `[a, a + n)` is ours: something else, such as the CPU, may write it.
pub open spec fn not_owned(m: Mem, a: int, n: int) -> bool {
    forall|i: int| a <= i < a + n ==> !#[trigger] m.dom().contains(i)
}

/// `m2` differs from `m` only inside the two ranges.
pub open spec fn mem_frame2(m: Mem, m2: Mem, a: int, n: int, b: int, k: int) -> bool {
    &&& m2.dom() == m.dom()
    &&& forall|i: int|
        !(a <= i < a + n) && !(b <= i < b + k) ==> #[trigger] m2[i] == m[i]
}

// ============================================================ task switch
/// `TaskContext`: rsp, rbx, rbp, r12..r15; the return address is at 56.
pub open spec fn ctx_slots() -> Slots {
    seq![(RSP, 0int), (RBX, 8), (RBP, 16), (12int, 24), (13, 32), (14, 40), (15, 48)]
}

pub spec const CTX_RIP: int = 56;

pub spec const CTX_SIZE: int = 64;

// @site src/arch/x86/task/mod.rs:7 level=derived name=context_switch
// 作用: 把当前任务的返回地址, rsp, rbx, rbp, r12..r15 存进 cur, 再从 nxt 装入这些寄存器, 把 nxt 的返回地址写到新栈顶, ret 过去. first_context_switch 只做后一半. kernel_task_entry_wrapper 把 rsp 加 8 后调用 kernel_task_entry.
// 前提: cur 和 nxt 两块 64 字节的上下文都归调用者, 互不重叠; 当前栈顶有返回地址; nxt 保存的栈顶 8 字节可写, 且不在这两块上下文里; 中断已关; nxt 里保存的是一个可以恢复的任务.
// 保证: cur 里是切换前的寄存器和返回地址; 切换后的 rbx, rbp, r12..r15 和 rip 来自 nxt, rsp 等于 nxt 里保存的 rsp 加 8; 其他内存, 控制寄存器, MSR 都不变.
// 保证: 任务被切走后, 只要上下文没有被改, 再切回来时 rip 等于当时的返回地址, rsp 等于当时的 rsp 加 8, 其余六个寄存器相同, 与普通函数返回的效果一样 (switch_roundtrip).
// 注意: "nxt 可以恢复" 是高阶的: rip 指向的代码从那个栈继续执行必须安全. 这里的规约只管寄存器和内存. Rust 一侧怎样用线性令牌表达这一点, 见 routes/switch-spec/switch.rs.
// 注意: 函数在另一个任务的栈上返回, 所以没有为它写可执行的桩. rflags, MXCSR, x87 控制字, FS 和 GS 基址都不切换.
// 注意: 返回地址是写到 [rsp] 再 ret, 与 CET 影子栈不兼容. OSTD 目前没有打开 CET.
// 注意: kernel_task_entry_wrapper 的 call 之后没有指令, 依赖 kernel_task_entry 不返回.
pub open spec fn context_switch_asm(s: Mach, s2: Mach) -> bool {
    let cur = s.c.r[RSI] as int;
    let c = setr(s.c, RAX, rd64(s.c.mem, s.c.r[RSP] as int));  // mov rax, [rsp]
    let c = store(c, cur + CTX_RIP, c.r[RAX]);  // mov [rsi + 56], rax
    let c = Cpu { mem: save_regs(c.mem, cur, c.r, ctx_slots()), ..c };  // mov [rsi + 0], rsp ... [rsi + 48], r15
    first_context_switch_asm(Mach { c, ..s }, s2)  // fallthrough
}

pub open spec fn first_context_switch_asm(s: Mach, s2: Mach) -> bool {
    let nxt = s.c.r[RDI] as int;
    let c = Cpu { r: load_regs(s.c.r, s.c.mem, nxt, ctx_slots()), ..s.c };  // mov rsp, [rdi + 0] ... r15, [rdi + 48]
    let c = setr(c, RAX, rd64(c.mem, nxt + CTX_RIP));  // mov rax, [rdi + 56]
    let c = store(c, c.r[RSP] as int, c.r[RAX]);  // mov [rsp], rax
    let sp = c.r[RSP];
    s2 == (Mach { c: setr(c, RSP, (sp + 8) as u64), rip: rd64(c.mem, sp as int), ..s })  // ret
}

/// `nxt` holds a context whose stack can take the return address.
pub open spec fn next_ok(m: Mem, nxt: int) -> bool {
    let sp = rd64(m, nxt) as int;
    &&& owns(m, nxt, CTX_SIZE)
    &&& owns(m, sp, 8)
    &&& sp + 8 <= u64::MAX
    &&& apart(sp, 8, nxt, CTX_SIZE)
}

pub open spec fn context_switch_req(s: Mach, nxt: u64, cur: u64) -> bool {
    let m = s.c.mem;
    &&& owns(m, cur as int, CTX_SIZE)
    &&& owns(m, s.c.r[RSP] as int, 8)
    &&& next_ok(m, nxt as int)
    &&& apart(nxt as int, CTX_SIZE, cur as int, CTX_SIZE)
    &&& apart(rd64(m, nxt as int) as int, 8, cur as int, CTX_SIZE)
    &&& s.c.rflags & IF == 0
}

/// `cur` holds what a plain return from the call at `s` would need.
pub open spec fn saved_ctx(m: Mem, cur: int, s: Mach) -> bool {
    &&& holds_regs(m, cur, s.c.r, ctx_slots())
    &&& rd64(m, cur + CTX_RIP) == rd64(s.c.mem, s.c.r[RSP] as int)
}

/// Running from the context stored at `nxt` in `m`.
pub open spec fn resumed(m: Mem, nxt: int, s2: Mach) -> bool {
    &&& s2.rip == rd64(m, nxt + CTX_RIP)
    &&& s2.c.r[RSP] == rd64(m, nxt) + 8
    &&& forall|i: int|
        1 <= i < 7 ==> s2.c.r[(#[trigger] ctx_slots()[i]).0] == rd64(m, nxt + ctx_slots()[i].1)
}

pub open spec fn context_switch_ens(s: Mach, nxt: u64, cur: u64, s2: Mach) -> bool {
    let sp2 = rd64(s.c.mem, nxt as int) as int;
    &&& s2 == (Mach { c: Cpu { r: s2.c.r, mem: s2.c.mem, ..s.c }, rip: s2.rip, ..s })
    &&& mem_frame2(s.c.mem, s2.c.mem, cur as int, CTX_SIZE, sp2, 8)
    &&& saved_ctx(s2.c.mem, cur as int, s)
    &&& resumed(s.c.mem, nxt as int, s2)
    &&& only_regs(s.c.r, s2.c.r, iset![RAX, RBX, RSP, RBP, 12int, 13, 14, 15])
}

pub proof fn ctx_slots_ok()
    ensures
        slots_ok(ctx_slots(), CTX_RIP),
        forall|r: int|
            #[trigger] in_slots(ctx_slots(), r) ==> r == RSP || r == RBX || r == RBP || 12 <= r <= 15,
{
}

pub proof fn first_context_switch_ok(s: Mach, s2: Mach)
    requires
        next_ok(s.c.mem, s.c.r[RDI] as int),
        first_context_switch_asm(s, s2),
    ensures
        s2 == (Mach { c: Cpu { r: s2.c.r, mem: s2.c.mem, ..s.c }, rip: s2.rip, ..s }),
        mem_frame(s.c.mem, s2.c.mem, rd64(s.c.mem, s.c.r[RDI] as int) as int, 8),
        resumed(s.c.mem, s.c.r[RDI] as int, s2),
        only_regs(s.c.r, s2.c.r, iset![RAX, RBX, RSP, RBP, 12int, 13, 14, 15]),
{
    let l = ctx_slots();
    let nxt = s.c.r[RDI] as int;
    ctx_slots_ok();
    load_ok(s.c.r, s.c.mem, nxt, l, CTX_RIP);
    assert(l[0].0 == RSP && l[0].1 == 0);
    let sp = rd64(s.c.mem, nxt);
    wr64_ok(s.c.mem, sp as int, rd64(s.c.mem, nxt + CTX_RIP));
    assert forall|i: int| 1 <= i < 7 implies s2.c.r[(#[trigger] l[i]).0] == rd64(
        s.c.mem,
        nxt + l[i].1,
    ) by {
        assert(l[i].0 != RAX && l[i].0 != RSP);
    }
    assert forall|r: int|
        !iset![RAX, RBX, RSP, RBP, 12int, 13, 14, 15].contains(r) implies #[trigger] s2.c.r[r]
        == s.c.r[r] by {
        assert(!in_slots(l, r));
    }
}

pub proof fn context_switch_ok(s: Mach, s2: Mach)
    requires
        context_switch_req(s, s.c.r[RDI], s.c.r[RSI]),
        context_switch_asm(s, s2),
    ensures
        context_switch_ens(s, s.c.r[RDI], s.c.r[RSI], s2),
{
    let l = ctx_slots();
    let (nxt, cur) = (s.c.r[RDI] as int, s.c.r[RSI] as int);
    let ret = rd64(s.c.mem, s.c.r[RSP] as int);
    ctx_slots_ok();
    let r1 = s.c.r.insert(RAX, ret);
    let m0 = s.c.mem;
    let m1 = wr64(m0, cur + CTX_RIP, ret);
    owns_sub(m0, m0, cur, CTX_SIZE, cur + CTX_RIP, 8);
    wr64_ok(m0, cur + CTX_RIP, ret);
    let m2 = save_regs(m1, cur, r1, l);
    owns_sub(m0, m1, cur, CTX_SIZE, cur, CTX_RIP);
    save_ok(m1, cur, r1, l, CTX_RIP);
    let mid = Mach { c: Cpu { r: r1, mem: m2, ..s.c }, ..s };
    assert forall|i: int| !(cur <= i < cur + CTX_SIZE) implies #[trigger] m2[i] == m0[i] by {
        assert(m1[i] == m0[i]);
    }
    assert forall|k: int| 0 <= k <= CTX_RIP implies #[trigger] rd64(m2, nxt + k) == rd64(
        m0,
        nxt + k,
    ) by {
        rd64_frame(m0, m2, cur, CTX_SIZE, nxt + k);
    }
    assert(rd64(m2, nxt + 0) == rd64(m0, nxt + 0));
    let sp2 = rd64(m0, nxt) as int;
    owns_sub(m0, m2, nxt, CTX_SIZE, nxt, CTX_SIZE);
    owns_sub(m0, m2, sp2, 8, sp2, 8);
    first_context_switch_ok(mid, s2);
    assert forall|i: int| 0 <= i < l.len() implies rd64(s2.c.mem, cur + (#[trigger] l[i]).1)
        == s.c.r[l[i].0] by {
        rd64_frame(m2, s2.c.mem, sp2, 8, cur + l[i].1);
        assert(l[i].0 != RAX);
    }
    rd64_frame(m1, m2, cur, CTX_RIP, cur + CTX_RIP);
    rd64_frame(m2, s2.c.mem, sp2, 8, cur + CTX_RIP);
    assert forall|i: int| !(cur <= i < cur + CTX_SIZE) && !(sp2 <= i < sp2 + 8) implies
        #[trigger] s2.c.mem[i] == m0[i] by {
        assert(m2[i] == m0[i]);
    }
    assert forall|i: int| 1 <= i < 7 implies s2.c.r[(#[trigger] l[i]).0] == rd64(
        m0,
        nxt + l[i].1,
    ) by {
        assert(rd64(m2, nxt + l[i].1) == rd64(m0, nxt + l[i].1));
    }
    assert(rd64(m2, nxt + CTX_RIP) == rd64(m0, nxt + CTX_RIP));
}

/// Task A calls context_switch (`a` to `a2`); later somebody switches back to
/// it (`b` to `b2`) with A's saved context intact. A sees a plain return.
pub proof fn switch_roundtrip(a: Mach, a2: Mach, b: Mach, b2: Mach)
    requires
        context_switch_req(a, a.c.r[RDI], a.c.r[RSI]),
        context_switch_asm(a, a2),
        context_switch_req(b, b.c.r[RDI], b.c.r[RSI]),
        context_switch_asm(b, b2),
        b.c.r[RDI] == a.c.r[RSI],
        forall|i: int|
            a.c.r[RSI] <= i < a.c.r[RSI] + CTX_SIZE ==> #[trigger] b.c.mem[i] == a2.c.mem[i],
    ensures
        b2.rip == rd64(a.c.mem, a.c.r[RSP] as int),
        b2.c.r[RSP] == a.c.r[RSP] + 8,
        b2.c.r[RBX] == a.c.r[RBX] && b2.c.r[RBP] == a.c.r[RBP],
        forall|i: int| 12 <= i <= 15 ==> #[trigger] b2.c.r[i] == a.c.r[i],
{
    let l = ctx_slots();
    let cur = a.c.r[RSI] as int;
    context_switch_ok(a, a2);
    context_switch_ok(b, b2);
    assert forall|k: int| 0 <= k <= CTX_RIP implies #[trigger] rd64(b.c.mem, cur + k) == rd64(
        a2.c.mem,
        cur + k,
    ) by {
        rd_eq(a2.c.mem, b.c.mem, cur + k, 8);
    }
    assert forall|i: int| 0 <= i < 7 implies rd64(b.c.mem, cur + (#[trigger] l[i]).1)
        == a.c.r[l[i].0] by {
        assert(rd64(b.c.mem, cur + l[i].1) == rd64(a2.c.mem, cur + l[i].1));
    }
    assert(rd64(b.c.mem, cur + CTX_RIP) == rd64(a2.c.mem, cur + CTX_RIP));
    assert(l[0] == (RSP, 0int) && l[1] == (RBX, 8int) && l[2] == (RBP, 16int));
    assert(l[3] == (12int, 24int) && l[4] == (13int, 32int) && l[5] == (14int, 40int) && l[6] == (
        15int,
        48int,
    ));
}

/// kernel_task_entry_wrapper: `ret` is the address after the call.
pub open spec fn task_entry_wrapper_asm(s: Mach, entry: u64, ret: u64, flags: u64, s2: Mach) -> bool {
    let c = Cpu { rflags: flags, ..setr(s.c, RSP, (s.c.r[RSP] + 8) as u64) };  // add rsp, 8
    &&& flags_ok(flags, s.c.rflags)
    &&& s2 == (Mach { c: push(c, ret), rip: entry, ..s })  // call kernel_task_entry
}

/// A new task (`Task::build` sets rsp to the stack end minus 16) reaches
/// kernel_task_entry with the stack aligned as the ABI requires and without
/// having touched anything outside the last 16 bytes of its stack.
pub proof fn task_entry_ok(s: Mach, s1: Mach, end: u64, entry: u64, ret: u64, flags: u64, s2: Mach)
    requires
        next_ok(s.c.mem, s.c.r[RDI] as int),
        end % 16 == 0 && end >= 16,
        rd64(s.c.mem, s.c.r[RDI] as int) == end - 16,
        first_context_switch_asm(s, s1),
        task_entry_wrapper_asm(s1, entry, ret, flags, s2),
    ensures
        s2.rip == entry,
        s2.c.r[RSP] == end - 8,
        (s2.c.r[RSP] + 8) % 16 == 0,
        rd64(s2.c.mem, end - 8) == ret,
        forall|i: int| !(end - 16 <= i < end) ==> #[trigger] s2.c.mem[i] == s.c.mem[i],
{
    first_context_switch_ok(s, s1);
    rd64_wr64(s1.c.mem, end - 8, ret, end - 8);
    wr_at(s1.c.mem, end - 8, 8, ret as nat);
    assert forall|i: int| !(end - 16 <= i < end) implies #[trigger] s2.c.mem[i] == s.c.mem[i] by {
        assert(s1.c.mem[i] == s.c.mem[i]);
    }
}

pub proof fn context_switch_sat() -> (s: Mach)
    ensures
        context_switch_req(s, 0x1000, 0x2000),
{
    let s = Mach { c: setr(cpu0(), RSP, 0x9000), ..mach0() };
    let m = wr64(cpu0().mem, 0x1000, 0x8000);
    wr64_ok(cpu0().mem, 0x1000, 0x8000);
    assert(2u64 & 0x200 == 0) by (bit_vector);
    Mach { c: Cpu { mem: m, ..s.c }, ..s }
}

// ============================================================ traps and user mode
/// `GeneralRegs`, in field order.
pub open spec fn gregs() -> Seq<int> {
    seq![RAX, RBX, RCX, RDX, RSI, RDI, RBP, 8, 9, 10, 11, 12, 13, 14, 15]
}

/// The order in which `trap.S` and `syscall.S` push them.
pub open spec fn gregs_rev() -> Seq<int> {
    seq![15, 14, 13, 12, 11, 10, 9, 8, RBP, RDI, RSI, RDX, RCX, RBX, RAX]
}

pub spec const FRAME_SIZE: int = 176;  // size_of::<TrapFrame>(): 15 + 7 words

/// The `TrapFrame` at `f` holds the interrupted state `t`.
pub open spec fn holds_frame(m: Mem, f: int, t: Mach, num: u64, err: u64) -> bool {
    &&& forall|i: int| 0 <= i < 15 ==> rd64(m, f + 8 * i) == t.c.r[#[trigger] gregs()[i]]
    &&& holds_tail(m, f, t, num, err)
}

/// The fields above the general registers.
pub open spec fn holds_tail(m: Mem, f: int, t: Mach, num: u64, err: u64) -> bool {
    &&& rd64(m, f + 120) == num
    &&& rd64(m, f + 128) == err
    &&& rd64(m, f + 136) == t.rip
    &&& rd64(m, f + 144) == t.cs
    &&& rd64(m, f + 152) == t.c.rflags
    &&& rd64(m, f + 160) == t.c.r[RSP]
    &&& rd64(m, f + 168) == t.ss
}

/// RFLAGS after `iretq` in ring 0 loads `v`: reserved bits are fixed, VM is 0.
pub open spec fn iret_flags(v: u64) -> u64 {
    (v & 0x3D_7FD5) | 2
}

/// `iretq` with a frame that causes no fault.
pub open spec fn iretq(s: Mach) -> Mach {
    let (m, sp) = (s.c.mem, s.c.r[RSP] as int);
    Mach {
        c: Cpu { rflags: iret_flags(rd64(m, sp + 16)), ..setr(s.c, RSP, rd64(m, sp + 24)) },
        rip: rd64(m, sp),
        cs: rd64(m, sp + 8) & 0xFFFF,
        ss: rd64(m, sp + 32) & 0xFFFF,
        ..s
    }
}

pub open spec fn swapgs(s: Cpu) -> Cpu {
    setsys(setsys(s, GS_BASE, s.sys[KERNEL_GS_BASE]), KERNEL_GS_BASE, s.sys[GS_BASE])
}

/// Vectors for which the CPU pushes an error code (SDM; 29 and 30 are AMD's
/// #VC and #SX, 21 is #CP).
pub open spec fn cpu_pushes_error(i: int) -> bool {
    i == 8 || 10 <= i <= 14 || i == 17 || i == 21 || i == 29 || i == 30
}

/// `.if` in DEF_HANDLER.
pub open spec fn stub_expects_error(i: int) -> bool {
    i == 8 || 10 <= i <= 14 || i == 17
}

/// What the CPU does to deliver vector `i` through an interrupt gate without
/// IST. `t` is the interrupted state as the CPU saves it (rip already points
/// to where execution resumes, RF as in the saved copy). `base` is the stack
/// pointer it starts from, `handler` the address in the IDT entry.
pub open spec fn deliver(t: Mach, base: int, i: int, err: u64, cr2: u64, ss: u64, handler: u64) -> Mach {
    let c = setr(t.c, RSP, (base / 16 * 16) as u64);
    let c = push_vals(c, seq![t.ss, t.c.r[RSP], t.c.rflags, t.cs, t.rip]);
    let c = if cpu_pushes_error(i) { push(c, err) } else { c };
    Mach {
        c: Cpu {
            rflags: c.rflags & !0x3_4300u64,  // IF, TF, NT, RF, VM
            sys: if i == 14 { c.sys.insert(CR2, cr2) } else { c.sys },
            ..c
        },
        rip: handler,
        cs: KERNEL_CS,
        ss,
        ..t
    }
}

/// The address in gate `i` of the IDT at `idt`.
pub uninterp spec fn gate_target(idt: u64, i: int) -> u64;

/// `trap_handler_table[i]`, the address of `_trap_handler_i`.
pub uninterp spec fn trap_stub_addr(i: int) -> u64;

/// `idt::init_on_cpu` has run: gate `i` leads to `_trap_handler_i`.
pub open spec fn idt_installed(idt: u64) -> bool {
    forall|i: int| 0 <= i < 256 ==> #[trigger] gate_target(idt, i) == trap_stub_addr(i)
}

/// `gdt::init_on_cpu` has loaded this GDT: selectors 0x08, 0x10, 0x2B and 0x33
/// name the kernel code, kernel data, user data and user code descriptors, so
/// loading them in `iretq` and in trap delivery does not fault.
pub uninterp spec fn gdt_installed(gdt: u64) -> bool;

/// `_trap_handler_i`, up to `jmp trap_common`.
pub open spec fn trap_stub(s: Cpu, i: int) -> Cpu {
    let s = if stub_expects_error(i) { s } else { push(s, 0) };  // push 0
    push(s, i as u64)  // push i
}

/// The error code field the handler sees.
pub open spec fn err_field(i: int, err: u64) -> u64 {
    if stub_expects_error(i) { err } else { 0 }
}

/// trap_common up to the branch. `fl` is RFLAGS after the `and`.
pub open spec fn trap_common_asm(s: Cpu, fl: u64, s2: Cpu, from_kernel: bool) -> bool {
    let c = Cpu { rflags: s.rflags & !DF, ..s };  // cld
    let c = push(c, c.r[RAX]);  // push rax
    let cs = rd(c.mem, c.r[RSP] + 4 * 8, 2) as u64;  // mov ax, [rsp + 4*8]
    let ax = cs & 3;  // and ax, 0x3
    &&& flags_ok(fl, c.rflags)
    &&& s2 == (Cpu { rflags: fl, ..setr(c, RAX, (c.r[RAX] & !0xFFFFu64) | ax) })
    &&& from_kernel == (ax == 0)  // jz _trap_from_kernel
}

// @site src/arch/x86/trap/idt.rs:16 level=derived name=trap
// 作用: trap.S 是 256 个中断和异常向量的入口. 每个入口补齐错误码, 压入向量号, 再按被打断代码的 CS 分两路. 来自用户态时换回内核 GS, 跳到 syscall.S 的 user_trap_entry. 来自内核态时在当前栈上存一个 TrapFrame, 调用 trap_handler, 再原样恢复并 iretq.
// 前提 (内核态): IDT 已装入, 第 i 项指向 _trap_handler_i; GDT 是 gdt::init_on_cpu 装入的那一份; 被打断处的 CS 是内核代码段, GS 是内核基址, 也就是 TSS 的地址; 被打断的 rsp 向下按 16 对齐后, 下方 184 字节可写. 若 CPU 为这个向量压入错误码, trap.S 也必须按有错误码处理.
// 前提 (用户态): TSS.sp0 指向一个 16 字节对齐的 TrapFrame 的末尾; KERNEL_GS_BASE 存着内核的 GS 基址; IDT 和 GDT 已装入.
// 保证 (内核态): 进入 trap_handler 时 rdi 指向完整的 TrapFrame, DF, IF 和 NT 为 0, 栈按 ABI 对齐, GS 不变.
// 保证 (内核态往返): 设被打断处的 SS 是 0 或 0x10. 只要 trap_handler 返回时 rsp 复原, IF = 0, NT = 0, GS 是当前 CPU 的内核基址, GDT 已装入, 且没有改 TrapFrame (handler_returned), iretq 之后 rip, cs, ss, rsp 和 15 个通用寄存器与被打断时相同, rflags 等于 CPU 保存的值. 若 trap_handler 改了 TrapFrame 里的 rip, 就从新的 rip 继续. 若处理程序返回时 IDT 仍已装入, 也没有拿走这段代码的内存, 下一次陷入的前提再次成立 (kernel_trap_again).
// 保证 (用户态): 到达 user_trap_entry 时 rsp 指向 TrapFrame 的 trap_num, 上面各字段已填好, 通用寄存器仍是用户的值, GS 已换回内核基址.
// 注意: 没有为 NMI, #MC, #DF 配置 IST. NMI 或 #MC 若在内核态到达而 GS 还是用户的, 保存的 CS 是内核段, 不会执行 swapgs, trap_handler 就带着用户的 GS 基址运行 (trap_nmi_window). 这样的窗口有三段: syscall_entry 的 swapgs 之前; enter_user_mode 的 swapgs 之后; 从用户态陷入时, 从 CPU 转到入口, 到 _trap_from_user 的 swapgs 为止.
// 注意: 从用户态陷入时, 栈从 TrapFrame 的末尾向下长, 直到 user_trap_entry 换回内核栈. 这期间到达的 NMI 或 #MC 会把自己的帧和 trap_handler 的栈放在 TrapFrame 里和它的下方, 覆盖 UserContext 附近的内核数据. syscall.S 里还有同样的窗口, 见 syscall.
// 注意: trap_handler 对内核态的 NMI 和 #MC 一律 panic, 所以系统本来就不会从中恢复. 上面这些窗口的后果是 panic 之前用错 GS 或写坏内存, 不能说成别的情况下 NMI 可以正常处理.
// 注意: CPU 为 21 (#CP), 29 (#VC), 30 (#SX) 也压错误码, trap.S 却再补一个 0, 帧会错位 (trap_cp_misaligned). OSTD 没有打开 CET, 也不支持 SEV-ES, 所以目前不会出现.
// 注意: 用户不能用 int n 伪造带错误码的向量, 这依赖 IDT 中除 3 和 4 以外的门 DPL 都是 0. 门的 DPL 没有建模.
// 注意: GDT 的内容没有建模, gdt_installed 是没有解释的谓词, 表示 0x08, 0x10, 0x2B, 0x33 四个选择子对应正确的描述符. 依据是 gdt::init_on_cpu 的代码, 这四项是编译期常量.
// 注意: IDT 的内存布局没有建模, "第 i 项指向 _trap_handler_i"只是 idt_installed 里的假设. _sat 引理以存在满足 idt_installed 和 gdt_installed 的值为前提. 以 IDT 为例, 因为门的内容 (gate_target) 和入口地址 (trap_stub_addr) 是没有解释的函数, 证不出这样的 IDT 存在. 它的依据是 idt::init_on_cpu 的代码.
// 注意: 返回路径不恢复 GS, FPU 和控制寄存器, 它们是 trap_handler 返回时的值. 处理程序睡眠后任务可能换了 CPU, 这时 GS 应是新 CPU 的基址.
// 注意: 内核态陷入会覆盖 rsp 下方的内存, 内核必须不使用红区. trap_handler 自己用的栈不在这 184 字节之内.
// 注意: trap_handler_table 前没有对齐指令, Rust 一侧却把它当作 [usize; 256] 取引用. 若链接后地址不是 8 的倍数, 按 Rust 的规则是未定义行为, x86 上读取本身不会出错.
/// From the jump to trap_common to the first instruction of trap_handler.
/// `ret` is the address after the call.
pub open spec fn trap_kernel_asm(s: Mach, fl: u64, ret: u64, handler: u64, h: Mach) -> bool {
    exists|c: Cpu| #[trigger] trap_common_asm(s.c, fl, c, true) && {
        let c = pop(c, RAX);  // pop rax
        let c = push_regs(c, gregs_rev());  // push r15 ... push rax
        let c = setr(c, RDI, c.r[RSP]);  // mov rdi, rsp
        h == (Mach { c: push(c, ret), rip: handler, ..s })  // call trap_handler
    }
}

/// After trap_handler returned, up to and including the iretq. `fl` is
/// RFLAGS after the `add`.
pub open spec fn trap_kernel_return(r: Mach, fl: u64) -> Mach {
    let c = pop_regs(r.c, gregs());  // pop rax ... pop r15
    let c = Cpu { rflags: fl, ..setr(c, RSP, (c.r[RSP] + 16) as u64) };  // add rsp, 16
    iretq(Mach { c, ..r })  // iretq
}

/// `_trap_from_user`: from the jump to trap_common to user_trap_entry.
pub open spec fn trap_user_asm(s: Mach, fl: u64, entry: u64, h: Mach) -> bool {
    exists|c: Cpu| #[trigger] trap_common_asm(s.c, fl, c, false) && {
        let c = swapgs(c);  // swapgs
        h == (Mach { c: pop(c, RAX), rip: entry, ..s })  // pop rax; jmp user_trap_entry
    }
}

/// Bottom of the TrapFrame for a trap whose stack starts at `base`.
pub open spec fn frame_at(base: int) -> int {
    base / 16 * 16 - FRAME_SIZE
}

pub open spec fn trap_kernel_req(t: Mach, i: int) -> bool {
    &&& trap_frame_req(t, i)
    &&& t.c.sys[GS_BASE] == t.tss
    &&& idt_installed(t.idt)
    &&& gdt_installed(t.gdt)
}

/// What building the frame needs, whatever GS is.
pub open spec fn trap_frame_req(t: Mach, i: int) -> bool {
    let sp = t.c.r[RSP] as int;
    &&& 0 <= i < 256
    &&& cpu_pushes_error(i) ==> stub_expects_error(i)
    &&& t.cs == KERNEL_CS
    &&& sp >= FRAME_SIZE + 24
    &&& owns(t.c.mem, frame_at(sp) - 8, FRAME_SIZE + 8)
}

/// At the first instruction of trap_handler.
pub open spec fn trap_kernel_ens(t: Mach, i: int, err: u64, cr2: u64, ret: u64, h: Mach) -> bool {
    let f = frame_at(t.c.r[RSP] as int);
    &&& h.c.r[RDI] == f && f % 16 == 0
    &&& forall|r: int| r != RSP && r != RDI ==> #[trigger] h.c.r[r] == t.c.r[r]
    &&& h.c.r[RSP] == f - 8 && rd64(h.c.mem, f - 8) == ret
    &&& holds_frame(h.c.mem, f, t, i as u64, err_field(i, err))
    &&& h.c.rflags & DF == 0 && h.c.rflags & IF == 0 && h.c.rflags & NT == 0
    &&& mem_frame(t.c.mem, h.c.mem, f - 8, t.c.r[RSP] - (f - 8))
    &&& h.c.sys == if i == 14 { t.c.sys.insert(CR2, cr2) } else { t.c.sys }
    &&& h.c == (Cpu { r: h.c.r, mem: h.c.mem, rflags: h.c.rflags, sys: h.c.sys, ..t.c })
    &&& h.tss == t.tss && h.idt == t.idt && h.gdt == t.gdt && h.cs == KERNEL_CS && h.ss == t.ss
    &&& h.launched == t.launched
}

/// The state at `jmp trap_common`.
pub open spec fn at_common(t: Mach, base: int, i: int, err: u64, cr2: u64, ss: u64, handler: u64) -> Mach {
    let d = deliver(t, base, i, err, cr2, ss, handler);
    Mach { c: trap_stub(d.c, i), ..d }
}

pub proof fn gregs_ok()
    ensures
        regs_ok(gregs()),
        gregs().len() == 15 && gregs_rev().len() == 15,
        forall|i: int| 0 <= i < 15 ==> #[trigger] gregs_rev()[14 - i] == gregs()[i],
        forall|i: int| 0 <= i < 15 ==> gregs_rev()[14 - i] == #[trigger] gregs()[i],
        forall|r: int| is_reg(r) ==> #[trigger] gregs().contains(r),
{
    let l = gregs();
    assert(l[0] == RAX && l[1] == RBX && l[2] == RCX && l[3] == RDX && l[4] == RSI && l[5] == RDI
        && l[6] == RBP);
    assert forall|r: int| is_reg(r) implies #[trigger] l.contains(r) by {
        if r >= 8 {
            assert(l[r - 1] == r);
        }
    }
}

pub proof fn rd2_of_rd8(m: Mem, a: int)
    ensures
        rd(m, a, 2) == rd64(m, a) as nat % 0x1_0000,
{
    pow256_values();
    rd_bound(m, a, 8);
    rd_bound(m, a + 2, 6);
    assert(rd(m, a, 8) == rd(m, a, 2) + 0x1_0000 * rd(m, a + 2, 6)) by {
        reveal_with_fuel(rd, 4);
    }
    rd_bound(m, a, 2);
}

/// Delivery plus the stub: seven words below the aligned `base`.
pub proof fn at_common_ok(t: Mach, base: int, i: int, err: u64, cr2: u64, ss: u64, handler: u64)
    requires
        0 <= i < 256,
        cpu_pushes_error(i) ==> stub_expects_error(i),
        FRAME_SIZE <= base <= u64::MAX,
        owns(t.c.mem, frame_at(base) + 120, 56),
    ensures
        ({
            let s = at_common(t, base, i, err, cr2, ss, handler);
            let f = frame_at(base);
            &&& s.c.r[RSP] == f + 120
            &&& forall|r: int| r != RSP ==> #[trigger] s.c.r[r] == t.c.r[r]
            &&& holds_tail(s.c.mem, f, t, i as u64, err_field(i, err))
            &&& mem_frame(t.c.mem, s.c.mem, f + 120, 56)
            &&& s.c.rflags == t.c.rflags & !0x3_4300u64
            &&& s.c.sys == if i == 14 { t.c.sys.insert(CR2, cr2) } else { t.c.sys }
            &&& s.c == (Cpu { r: s.c.r, mem: s.c.mem, rflags: s.c.rflags, sys: s.c.sys, ..t.c })
            &&& s.tss == t.tss && s.idt == t.idt && s.gdt == t.gdt && s.cs == KERNEL_CS && s.ss == ss
            &&& s.launched == t.launched
        }),
{
    let a = base / 16 * 16;
    let c = setr(t.c, RSP, a as u64);
    let v5 = seq![t.ss, t.c.r[RSP], t.c.rflags, t.cs, t.rip];
    let e = err_field(i, err);
    let v7 = v5.push(e).push(i as u64);
    assert(v7.drop_last() =~= v5.push(e));
    assert(v5.push(e).drop_last() =~= v5);
    push_vals_ok(c, v5);
    push_vals_ok(c, v7);
    let q = push_vals(c, v7);
    let s = at_common(t, base, i, err, cr2, ss, handler);
    assert(push_vals(c, v5.push(e)) == push(push_vals(c, v5), e));
    assert(q == push(push(push_vals(c, v5), e), i as u64));
    assert(s.c.r == q.r && s.c.mem == q.mem);
    assert(v7[0] == t.ss && v7[1] == t.c.r[RSP] && v7[2] == t.c.rflags && v7[3] == t.cs && v7[4]
        == t.rip && v7[5] == e && v7[6] == i as u64);
}

/// trap_common decides by the saved CS and, after `pop rax`, has changed
/// only the word below rsp and RFLAGS.
pub proof fn trap_common_ok(s: Cpu, fl: u64, c: Cpu, k: bool, cs: u64)
    requires
        s.r[RSP] >= 8,
        s.r[RSP] + 32 <= u64::MAX,
        owns(s.mem, s.r[RSP] - 8, 8),
        rd64(s.mem, s.r[RSP] + 24) == cs,
        cs <= 0xFFFF,
        trap_common_asm(s, fl, c, k),
    ensures
        k == (cs & 3 == 0),
        pop(c, RAX) == (Cpu { r: pop(c, RAX).r, mem: c.mem, rflags: fl, ..s }),
        forall|r: int| #[trigger] pop(c, RAX).r[r] == s.r[r],
        mem_frame(s.mem, c.mem, s.r[RSP] - 8, 8),
        s.rflags & 0x200 == 0 ==> fl & IF == 0,
        s.rflags & 0x4000 == 0 ==> fl & NT == 0,
        fl & DF == 0,
{
    let sp = s.r[RSP] - 8;
    wr64_ok(s.mem, sp, s.r[RAX]);
    rd64_frame(s.mem, c.mem, sp, 8, sp + 32);
    rd2_of_rd8(c.mem, sp + 32);
    let g = s.rflags;
    assert(fl & !0x8D5u64 == (g & !0x400u64) & !0x8D5u64 ==> fl & 0x400 == 0) by (bit_vector);
    assert(fl & !0x8D5u64 == (g & !0x400u64) & !0x8D5u64 && g & 0x200 == 0 ==> fl & 0x200 == 0)
        by (bit_vector);
    assert(fl & !0x8D5u64 == (g & !0x400u64) & !0x8D5u64 && g & 0x4000 == 0 ==> fl & 0x4000 == 0)
        by (bit_vector);
}

/// The fifteen pushes complete the frame.
pub proof fn frame_filled(c: Cpu, f: int, t: Mach, num: u64, err: u64)
    requires
        0 <= f,
        c.r[RSP] == f + 120,
        owns(c.mem, f, FRAME_SIZE),
        forall|r: int| r != RSP ==> #[trigger] c.r[r] == t.c.r[r],
        holds_tail(c.mem, f, t, num, err),
    ensures
        ({
            let c2 = push_regs(c, gregs_rev());
            &&& holds_frame(c2.mem, f, t, num, err)
            &&& c2.r[RSP] == f
            &&& forall|r: int| r != RSP ==> #[trigger] c2.r[r] == c.r[r]
            &&& c2 == (Cpu { r: c2.r, mem: c2.mem, ..c })
            &&& mem_frame(c.mem, c2.mem, f, 120)
        }),
{
    gregs_ok();
    push_regs_ok(c, gregs_rev());
    owns_sub(c.mem, c.mem, f, FRAME_SIZE, f, 120);
    let c2 = push_regs(c, gregs_rev());
    assert forall|i: int| 0 <= i < 15 implies rd64(c2.mem, f + 8 * i) == t.c.r[#[trigger] gregs()[i]] by {
        let j = 14 - i;
        assert(gregs_rev()[j] == gregs()[i]);
        assert(c.r[RSP] - 8 * (j + 1) == f + 8 * i);
        assert(gregs()[i] != RSP);
    }
    tail_frame(c.mem, c2.mem, f, t, num, err);
}

pub proof fn tail_frame(m: Mem, m2: Mem, f: int, t: Mach, num: u64, err: u64)
    requires
        holds_tail(m, f, t, num, err),
        forall|i: int| f + 120 <= i < f + FRAME_SIZE ==> #[trigger] m2[i] == m[i],
    ensures
        holds_tail(m2, f, t, num, err),
{
    rd_eq(m, m2, f + 120, 8);
    rd_eq(m, m2, f + 128, 8);
    rd_eq(m, m2, f + 136, 8);
    rd_eq(m, m2, f + 144, 8);
    rd_eq(m, m2, f + 152, 8);
    rd_eq(m, m2, f + 160, 8);
    rd_eq(m, m2, f + 168, 8);
}

pub proof fn trap_ok(t: Mach, i: int, err: u64, cr2: u64, fl: u64, ret: u64, handler: u64, h: Mach)
    requires
        trap_kernel_req(t, i),
        gate_target(t.idt, i) == trap_stub_addr(i) ==> trap_kernel_asm(
            at_common(t, t.c.r[RSP] as int, i, err, cr2, t.ss, gate_target(t.idt, i)),
            fl,
            ret,
            handler,
            h,
        ),
    ensures
        trap_kernel_ens(t, i, err, cr2, ret, h),
        h.rip == handler,
        h.c.sys[GS_BASE] == h.tss,
{
    trap_frame_ok(t, i, err, cr2, gate_target(t.idt, i), fl, ret, handler, h);
}

pub proof fn trap_frame_ok(t: Mach, i: int, err: u64, cr2: u64, stub: u64, fl: u64, ret: u64, handler: u64, h: Mach)
    requires
        trap_frame_req(t, i),
        trap_kernel_asm(at_common(t, t.c.r[RSP] as int, i, err, cr2, t.ss, stub), fl, ret, handler, h),
    ensures
        trap_kernel_ens(t, i, err, cr2, ret, h),
        h.rip == handler,
{
    let base = t.c.r[RSP] as int;
    let f = frame_at(base);
    let s = at_common(t, base, i, err, cr2, t.ss, stub);
    owns_sub(t.c.mem, t.c.mem, f - 8, FRAME_SIZE + 8, f + 120, 56);
    at_common_ok(t, base, i, err, cr2, t.ss, stub);
    let c = choose|c: Cpu| #[trigger] trap_common_asm(s.c, fl, c, true) && {
        let c = pop(c, RAX);
        let c = push_regs(c, gregs_rev());
        let c = setr(c, RDI, c.r[RSP]);
        h == (Mach { c: push(c, ret), rip: handler, ..s })
    };
    owns_sub(t.c.mem, s.c.mem, f - 8, FRAME_SIZE + 8, f + 112, 8);
    trap_common_ok(s.c, fl, c, true, t.cs);
    let c1 = pop(c, RAX);
    tail_frame(s.c.mem, c1.mem, f, t, i as u64, err_field(i, err));
    owns_sub(t.c.mem, c1.mem, f - 8, FRAME_SIZE + 8, f, FRAME_SIZE);
    assert forall|r: int| r != RSP implies #[trigger] c1.r[r] == t.c.r[r] by {
        assert(s.c.r[r] == t.c.r[r]);
    }
    frame_filled(c1, f, t, i as u64, err_field(i, err));
    let c2 = push_regs(c1, gregs_rev());
    owns_sub(t.c.mem, c2.mem, f - 8, FRAME_SIZE + 8, f - 8, 8);
    wr64_ok(c2.mem, f - 8, ret);
    tail_frame(c2.mem, h.c.mem, f, t, i as u64, err_field(i, err));
    assert forall|k: int| 0 <= k < 15 implies rd64(h.c.mem, f + 8 * k) == t.c.r[#[trigger] gregs()[k]] by {
        rd64_frame(c2.mem, h.c.mem, f - 8, 8, f + 8 * k);
    }
    assert forall|j: int| !(f - 8 <= j < t.c.r[RSP]) implies #[trigger] h.c.mem[j] == t.c.mem[j] by {
        assert(c2.mem[j] == c1.mem[j]);
        assert(c1.mem[j] == s.c.mem[j]);
        assert(s.c.mem[j] == t.c.mem[j]);
    }
    let g = t.c.rflags;
    assert((g & !0x3_4300u64) & 0x200 == 0 && (g & !0x3_4300u64) & 0x4000 == 0) by (bit_vector);
}

/// Popping a frame and `iretq` puts back exactly what the frame holds.
pub proof fn frame_restored(r: Mach, fl: u64, f: int, t: Mach, num: u64, err: u64)
    requires
        r.c.r[RSP] == f,
        f + FRAME_SIZE <= u64::MAX,
        holds_frame(r.c.mem, f, t, num, err),
        t.cs <= 0xFFFF && t.ss <= 0xFFFF,
    ensures
        ({
            let s2 = trap_kernel_return(r, fl);
            &&& forall|k: int| 0 <= k < 16 ==> #[trigger] s2.c.r[k] == t.c.r[k]
            &&& s2.rip == t.rip && s2.cs == t.cs && s2.ss == t.ss
            &&& s2.c.rflags == iret_flags(t.c.rflags)
            &&& s2 == (Mach {
                c: Cpu { r: s2.c.r, rflags: s2.c.rflags, ..r.c },
                rip: s2.rip,
                cs: s2.cs,
                ss: s2.ss,
                ..r
            })
        }),
{
    gregs_ok();
    pop_regs_ok(r.c, gregs());
    let s2 = trap_kernel_return(r, fl);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] s2.c.r[k] == t.c.r[k] by {
        if k != RSP {
            assert(is_reg(k));
            assert(gregs().contains(k));
            let j = choose|j: int| 0 <= j < 15 && gregs()[j] == k;
            assert(rd64(r.c.mem, f + 8 * j) == t.c.r[gregs()[j]]);
        }
    }
    let (a, b) = (t.cs, t.ss);
    assert(a <= 0xFFFF ==> a & 0xFFFF == a) by (bit_vector);
    assert(b <= 0xFFFF ==> b & 0xFFFF == b) by (bit_vector);
}

/// What trap_handler (`h` is its entry, `r` the state it returns with) owes
/// the return path: rsp back at the frame, interrupts off, NT clear (iretq
/// would fault), GS the kernel base of the CPU it returns on, and that CPU's
/// GDT in place.
pub open spec fn handler_returned(h: Mach, r: Mach) -> bool {
    &&& r.c.r[RSP] == h.c.r[RSP] + 8
    &&& r.c.rflags & IF == 0 && r.c.rflags & NT == 0
    &&& r.cs == KERNEL_CS
    &&& r.c.sys[GS_BASE] == r.tss
    &&& gdt_installed(r.gdt)
}

/// A kernel trap is invisible to the interrupted code. `t` is the state the
/// CPU saved, `h` the entry of trap_handler, `r` its return (rsp back at the
/// frame, frame unchanged), and `trap_kernel_return(r)` the state after iretq.
pub proof fn kernel_trap_roundtrip(
    t: Mach,
    i: int,
    err: u64,
    cr2: u64,
    ret: u64,
    h: Mach,
    r: Mach,
    fl: u64,
)
    requires
        trap_kernel_req(t, i),
        trap_kernel_ens(t, i, err, cr2, ret, h),
        t.ss == 0 || t.ss == 0x10,  // what kernel code runs with; iretq reloads it
        handler_returned(h, r),
        forall|j: int|
            h.c.r[RDI] <= j < h.c.r[RDI] + FRAME_SIZE ==> #[trigger] r.c.mem[j] == h.c.mem[j],
    ensures
        ({
            let s2 = trap_kernel_return(r, fl);
            &&& forall|k: int| 0 <= k < 16 ==> #[trigger] s2.c.r[k] == t.c.r[k]
            &&& s2.rip == t.rip && s2.cs == t.cs && s2.ss == t.ss
            &&& s2.c.rflags == iret_flags(t.c.rflags)
            &&& s2.c.mem == r.c.mem && s2.c.sys == r.c.sys && s2.c.fpu == r.c.fpu
            &&& s2.c.sys[GS_BASE] == s2.tss
        }),
{
    let f = frame_at(t.c.r[RSP] as int);
    let e = err_field(i, err);
    tail_frame(h.c.mem, r.c.mem, f, t, i as u64, e);
    assert forall|k: int| 0 <= k < 15 implies rd64(r.c.mem, f + 8 * k) == t.c.r[#[trigger] gregs()[k]] by {
        rd_eq(h.c.mem, r.c.mem, f + 8 * k, 8);
    }
    frame_restored(r, fl, f, t, i as u64, e);
}

/// After the iretq the next trap in the same code finds its premise again, if
/// the handler kept an IDT in place and took no memory away.
pub proof fn kernel_trap_again(t: Mach, i: int, err: u64, cr2: u64, ret: u64, h: Mach, r: Mach, fl: u64, j: int)
    requires
        trap_kernel_req(t, i),
        trap_kernel_ens(t, i, err, cr2, ret, h),
        t.ss == 0 || t.ss == 0x10,
        handler_returned(h, r),
        forall|a: int| h.c.r[RDI] <= a < h.c.r[RDI] + FRAME_SIZE ==> #[trigger] r.c.mem[a] == h.c.mem[a],
        idt_installed(r.idt),
        r.c.mem.dom() == h.c.mem.dom(),
        0 <= j < 256,
        cpu_pushes_error(j) ==> stub_expects_error(j),
    ensures
        trap_kernel_req(trap_kernel_return(r, fl), j),
{
    kernel_trap_roundtrip(t, i, err, cr2, ret, h, r, fl);
    let f = frame_at(t.c.r[RSP] as int);
    let s2 = trap_kernel_return(r, fl);
    assert(s2.c.r[RSP] == t.c.r[RSP]);
    owns_sub(t.c.mem, s2.c.mem, f - 8, FRAME_SIZE + 8, f - 8, FRAME_SIZE + 8);
}

/// The flags the CPU saves are a fixed point of `iretq`, so the round trip
/// restores them exactly.
pub proof fn iret_flags_id(v: u64)
    requires
        v & !0x3D_7FD5u64 == 2,  // reserved bits as the CPU keeps them, VM = 0
    ensures
        iret_flags(v) == v,
{
    assert(v & !0x3D_7FD5u64 == 2 ==> (v & 0x3D_7FD5) | 2 == v) by (bit_vector);
}

/// Reaching trap_common with a kernel CS in the frame never executes swapgs.
/// If an NMI hits while GS still holds the user's base, the handler runs with it.
pub proof fn trap_nmi_window(t: Mach, err: u64, cr2: u64, stub: u64, fl: u64, ret: u64, handler: u64, h: Mach)
    requires
        trap_frame_req(t, 2),
        trap_kernel_asm(at_common(t, t.c.r[RSP] as int, 2, err, cr2, t.ss, stub), fl, ret, handler, h),
    ensures
        h.c.sys[GS_BASE] == t.c.sys[GS_BASE],
{
    trap_frame_ok(t, 2, err, cr2, stub, fl, ret, handler, h);
}

/// #CP (21): the CPU pushes an error code and the stub pushes a 0 on top. The
/// word trap_common takes for CS is then the saved rip.
pub proof fn trap_cp_misaligned(t: Mach, base: int, err: u64, cr2: u64, ss: u64, stub: u64)
    requires
        FRAME_SIZE + 16 <= base <= u64::MAX,
    ensures
        ({
            let s = at_common(t, base, 21, err, cr2, ss, stub);
            rd64(s.c.mem, s.c.r[RSP] + 24) == t.rip
        }),
{
    let c = setr(t.c, RSP, (base / 16 * 16) as u64);
    let v5 = seq![t.ss, t.c.r[RSP], t.c.rflags, t.cs, t.rip];
    let v8 = v5.push(err).push(0).push(21);
    assert(v8.drop_last() =~= v5.push(err).push(0));
    assert(v5.push(err).push(0).drop_last() =~= v5.push(err));
    assert(v5.push(err).drop_last() =~= v5);
    push_vals_ok(c, v8);
    assert(v8[4] == t.rip);
    let q5 = push_vals(c, v5);
    assert(push_vals(c, v5.push(err)) == push(q5, err));
    assert(push_vals(c, v5.push(err).push(0)) == push(push(q5, err), 0));
    assert(push_vals(c, v8) == push(push(push(q5, err), 0), 21));
    assert(at_common(t, base, 21, err, cr2, ss, stub).c.mem == push_vals(c, v8).mem);
}

pub proof fn trap_sat() -> (t: Mach)
    requires
        exists|idt: u64| idt_installed(idt),  // idt::init_on_cpu builds one
        exists|gdt: u64| gdt_installed(gdt),  // gdt::init_on_cpu builds one
    ensures
        trap_kernel_req(t, 14),
{
    let idt = choose|idt: u64| idt_installed(idt);
    let gdt = choose|gdt: u64| gdt_installed(gdt);
    Mach { c: setr(cpu0(), RSP, 0x9008), idt, gdt, ..mach0() }
}

/// At user_trap_entry, after a trap from user state `t` with TrapFrame `f`:
/// the frame is filled down to trap_num, everything else still belongs to the
/// user except GS, which is the kernel's again.
pub open spec fn at_user_entry(t: Mach, f: int, num: u64, err: u64, h: Mach) -> bool {
    &&& h.c.r[RSP] == f + 120
    &&& forall|r: int| r != RSP ==> #[trigger] h.c.r[r] == t.c.r[r]
    &&& holds_tail(h.c.mem, f, t, num, err)
    &&& mem_frame2(t.c.mem, h.c.mem, f, FRAME_SIZE, t.tss + TSS_SP1, 8)
    &&& h.c.rflags & DF == 0 && h.c.rflags & IF == 0 && h.c.rflags & NT == 0
    &&& h.c.sys[GS_BASE] == t.c.sys[KERNEL_GS_BASE]
    &&& h.c.sys[KERNEL_GS_BASE] == t.c.sys[GS_BASE]
    &&& h.c.sys.dom() == t.c.sys.dom()
    &&& forall|c: int|
        c != GS_BASE && c != KERNEL_GS_BASE && c != CR2 ==> #[trigger] h.c.sys[c] == t.c.sys[c]
    &&& h.c == (Cpu { r: h.c.r, mem: h.c.mem, rflags: h.c.rflags, sys: h.c.sys, ..t.c })
    &&& h.cs == KERNEL_CS && h.tss == t.tss && h.idt == t.idt && h.gdt == t.gdt
    &&& h.launched == t.launched
}

pub open spec fn trap_user_req(t: Mach, f: int, i: int) -> bool {
    &&& 0 <= i < 256
    &&& cpu_pushes_error(i) ==> stub_expects_error(i)
    &&& t.cs == USER_CS
    &&& f % 16 == 0 && 0 <= f && f + FRAME_SIZE <= u64::MAX
    &&& owns(t.c.mem, f, FRAME_SIZE)
    &&& legal(t.c, GS_BASE) && legal(t.c, KERNEL_GS_BASE) && legal(t.c, CR2)
    &&& t.c.sys[KERNEL_GS_BASE] == t.tss
    &&& rd64(t.c.mem, t.tss + TSS_SP0) == f + FRAME_SIZE
    &&& idt_installed(t.idt)
    &&& gdt_installed(t.gdt)
}

/// On a privilege change the stack starts at `TSS.sp0` and SS becomes 0.
pub proof fn trap_user_ok(t: Mach, f: int, i: int, err: u64, cr2: u64, stub: u64, fl: u64, entry: u64, h: Mach)
    requires
        trap_user_req(t, f, i),
        trap_user_asm(at_common(t, f + FRAME_SIZE, i, err, cr2, 0, stub), fl, entry, h),
    ensures
        at_user_entry(t, f, i as u64, err_field(i, err), h),
        h.rip == entry,
        h.ss == 0,
        h.c.sys[CR2] == if i == 14 { cr2 } else { t.c.sys[CR2] },
{
    let base = f + FRAME_SIZE;
    let s = at_common(t, base, i, err, cr2, 0, stub);
    owns_sub(t.c.mem, t.c.mem, f, FRAME_SIZE, f + 120, 56);
    at_common_ok(t, base, i, err, cr2, 0, stub);
    let c = choose|c: Cpu| #[trigger] trap_common_asm(s.c, fl, c, false) && {
        let c = swapgs(c);
        h == (Mach { c: pop(c, RAX), rip: entry, ..s })
    };
    owns_sub(t.c.mem, s.c.mem, f, FRAME_SIZE, f + 112, 8);
    trap_common_ok(s.c, fl, c, false, t.cs);
    assert(h.c.mem == c.mem && h.c.r == pop(c, RAX).r);
    tail_frame(s.c.mem, h.c.mem, f, t, i as u64, err_field(i, err));
    assert forall|r: int| r != RSP implies #[trigger] h.c.r[r] == t.c.r[r] by {
        assert(pop(c, RAX).r[r] == s.c.r[r]);
    }
    assert(h.c.r[RSP] == pop(c, RAX).r[RSP]);
    assert forall|j: int| !(f <= j < f + FRAME_SIZE) implies #[trigger] h.c.mem[j] == t.c.mem[j] by {
        assert(s.c.mem[j] == t.c.mem[j]);
    }
    assert(h.c.sys.dom() =~= t.c.sys.dom());
    let g = t.c.rflags;
    assert((g & !0x3_4300u64) & 0x200 == 0 && (g & !0x3_4300u64) & 0x4000 == 0) by (bit_vector);
}

// ---- syscall.S ----
/// Offsets of the ring 0..2 stack pointers in the TSS, i.e. from the kernel GS base.
pub spec const TSS_SP0: int = 4;

pub spec const TSS_SP1: int = 12;

pub spec const TSS_SP2: int = 20;

pub spec const TSS_SIZE: int = 104;

pub spec const SYSCALL_TRAP_NUM: u64 = 0x100;

/// Bytes `enter_user_mode` pushes: rbp, rbx, the resume address.
pub spec const KSAVE: int = 24;

/// Link-time address of syscall_entry.
pub uninterp spec fn syscall_entry_addr() -> u64;

/// Kernel state every entry from user mode relies on.
pub open spec fn entry_msrs_ok(s: Cpu) -> bool {
    &&& s.sys[STAR] >> 32 == 0x23_0008  // SYSRET_SEL = 0x23, SYSCALL_SEL = 0x08
    &&& s.sys[LSTAR] == syscall_entry_addr()
    &&& s.sys[FMASK] == 0x25_7FD5  // RFLAGS_MASK in configure_msrs_racy
    &&& s.sys[EFER] & 1 == 1  // SCE: syscall and sysretq are enabled
}

pub open spec fn canonical(a: u64) -> bool {
    a < 0x8000_0000_0000 || a >= 0xFFFF_8000_0000_0000
}

/// `sysretq` in ring 0 with a canonical rcx.
pub open spec fn sysretq(s: Mach) -> Mach {
    let sel = (s.c.sys[STAR] >> 48) & 0xFFFF;
    Mach {
        c: Cpu { rflags: (s.c.r[R11] & 0x3C_7FD7) | 2, ..s.c },
        rip: s.c.r[RCX],
        cs: (sel + 16) as u64 | 3,
        ss: (sel + 8) as u64 | 3,
        ..s
    }
}

/// `syscall` from user mode; `t.rip` is the address of the next instruction.
pub open spec fn syscall_insn(t: Mach) -> Mach {
    let sel = (t.c.sys[STAR] >> 32) & 0xFFFF;
    let c = setr(setr(t.c, RCX, t.rip), R11, t.c.rflags);
    Mach {
        c: Cpu { rflags: t.c.rflags & !t.c.sys[FMASK], ..c },
        rip: t.c.sys[LSTAR],
        cs: sel & 0xFFFC,
        ss: (sel + 8) as u64,
        ..t
    }
}

// @site src/arch/x86/trap/syscall.rs:276 level=derived name=syscall
// 作用: syscall.S 分四段. enter_user_mode 把 rbp, rbx 和恢复地址压到内核栈, 记下 rsp, 让 TSS.sp0 指向 TrapFrame 末尾, 装入用户寄存器, 用 sysretq 或 iretq 进入用户态. syscall_entry 处理 syscall 指令, 换栈并补齐 TrapFrame 上半部分. user_trap_entry 压入 15 个通用寄存器. leave_user_mode 恢复内核的 rsp, rbx, rbp, 跳到恢复地址.
// 前提 (进入): GS 是内核基址, 并且就是 TSS 的地址; IF = 0, NT = 0; rdi 指向 16 字节对齐的 TrapFrame, 其中 cs, ss 是用户段, rflags 的 IF 为 1, IOPL 为 0, rip 是规范地址; 栈顶下方 24 字节可写; TrapFrame, 这 24 字节和 TSS 互不重叠.
// 前提 (进入和返回): 陷入入口已装好: STAR, LSTAR, FMASK 是 configure_msrs 写入的值, EFER.SCE = 1, IDT 第 i 项指向 _trap_handler_i, GDT 已装入, TR 指向本 CPU 的 TSS.
// 保证 (进入): 用户态的 15 个通用寄存器, rsp, rip, cs, ss 等于 TrapFrame 里的值, rflags 等于其中的值去掉保留位; 走 sysretq 还是 iretq 结果相同. GS 换成用户基址, FPU 不变.
// 保证 (返回): TrapFrame 里是陷入时的全部用户寄存器; rsp, rbx, rbp 恢复, rip 是恢复地址; GS 换回内核基址.
// 注意: 没有 IST, NMI 或 #MC 在内核态到达时用当前的 rsp 压栈. 下面两种窗口里 rsp 不是内核栈. 第一种: syscall_entry 装入 TSS.sp0 之前, 以及 enter_user_mode 装入用户 rsp 之后, rsp 是用户的值, CPU 会以 ring 0 的权限往用户指定的地址写.
// 注意: 第二种: enter_user_mode 执行 mov rsp, rdi 之后, syscall_entry 执行 mov rsp, gs:[SP0] 之后, 以及 user_trap_entry 直到 mov rsp, gs:[SP2] 为止, rsp 指向 TrapFrame, 压栈会覆盖 TrapFrame 和它下方的内核数据.
// 注意: 内核态的 NMI 和 #MC 本来就以 panic 结束, 后果的说法见 trap. swapgs 前后的窗口也见 trap.
// 注意: TSS.sp1 和 TSS.sp2 被当作每 CPU 的暂存槽, 依赖没有 ring 1 和 ring 2 的代码. TSS 位于 CPU-local 区域开头, 由 x86_64.ld.template 保证.
// 注意: 汇编不碰 FPU, 不依赖 CR0.TS, CR0.EM, CR4.OSFXSR 等位. 用户能否使用浮点和 wrgsbase 由 enable_cpu_features 设置的 CR4 决定.
// 注意: IDT 和 GDT 用 idt_installed 和 gdt_installed 描述, 说明见 trap. syscall_sat 同样以存在这样的 IDT 和 GDT 为前提.
// 注意: VMX 运行期间 STAR, LSTAR, FMASK 换成客户机的值. 恢复之前不能进入用户态.
// 注意: 用户的 GS 基址留在 KERNEL_GS_BASE 里, 用户可以用 wrgsbase 改它.
pub open spec fn enter_user_mode_asm(s: Mach, s2: Mach) -> bool {
    let gs = s.c.sys[GS_BASE] as int;
    let c = push_regs(s.c, seq![RBP, RBX, RAX]);  // push rbp; push rbx; push rax
    let c = store(c, gs + TSS_SP2, c.r[RSP]);  // mov gs:[TSS_SP2], rsp
    let c = setr(c, RAX, (c.r[RDI] + FRAME_SIZE) as u64);  // lea rax, [rdi + TRAP_FRAME_SIZE]
    let c = store(c, gs + TSS_SP0, c.r[RAX]);  // mov gs:[TSS_SP0], rax
    let c = swapgs(c);  // swapgs
    let c = setr(c, RSP, c.r[RDI]);  // mov rsp, rdi
    let c = pop_regs(c, gregs());  // pop rax ... pop r15
    let sp = c.r[RSP] as int;
    if c.r[RCX] == rd64(c.mem, sp + 16)  // cmp rcx, [rsp + TRAP_NUM_TO_RIP]; jne
         && c.r[R11] == rd64(c.mem, sp + 32)  // cmp r11, [rsp + TRAP_NUM_TO_RFLAGS]; jne
         && c.r[R11] & 0x1_0100 == 0  // test r11, RFLAGS_RF_TF; jnz
        {
        s2 == sysretq(Mach { c: setr(c, RSP, rd64(c.mem, sp + 40)), ..s })  // mov rsp, [rsp + TRAP_NUM_TO_RSP]; sysretq
    } else {
        s2 == iretq(Mach { c: setr(c, RSP, (sp + 16) as u64), ..s })  // add rsp, TRAP_NUM_TO_RIP; iretq
    }
}

/// syscall_entry, falling through to user_trap_entry.
pub open spec fn syscall_entry_asm(s: Mach, h: Mach) -> bool {
    let c = swapgs(s.c);  // swapgs
    let gs = c.sys[GS_BASE] as int;
    let c = store(c, gs + TSS_SP1, c.r[RSP]);  // mov gs:[TSS_SP1], rsp
    let c = setr(c, RSP, rd64(c.mem, gs + TSS_SP0));  // mov rsp, gs:[TSS_SP0]
    let c = push(c, USER_SS);  // push USER_SS
    let c = push(c, rd64(c.mem, gs + TSS_SP1));  // push gs:[TSS_SP1]
    let c = push(c, c.r[R11]);  // push r11
    let c = push(c, USER_CS);  // push USER_CS
    let c = push(c, c.r[RCX]);  // push rcx
    let c = push(c, 0);  // push 0
    let c = push(c, SYSCALL_TRAP_NUM);  // push SYSCALL_TRAP_NUM
    h == (Mach { c, rip: h.rip, ..s })
}

/// user_trap_entry and leave_user_mode.
pub open spec fn user_trap_entry_asm(h: Mach, s2: Mach) -> bool {
    let c = push_regs(h.c, gregs_rev());  // push r15 ... push rax
    let c = setr(c, RSP, rd64(c.mem, c.sys[GS_BASE] + TSS_SP2));  // mov rsp, gs:[TSS_SP2]
    let c = pop_regs(c, seq![RAX, RBX, RBP]);  // pop rax; pop rbx; pop rbp
    s2 == (Mach { c, rip: c.r[RAX], ..h })  // jmp rax
}

/// The fields the caller of run_user_mode must have set up, apart from rip.
pub open spec fn user_frame_ok(m: Mem, f: int) -> bool {
    &&& rd64(m, f + 144) == USER_CS
    &&& rd64(m, f + 168) == USER_SS
    &&& rd64(m, f + 152) & IF != 0
    &&& rd64(m, f + 152) & IOPL == 0
}

pub open spec fn syscall_req(s: Mach, f: int) -> bool {
    let (gs, sp) = (s.c.sys[GS_BASE] as int, s.c.r[RSP] as int);
    &&& legal(s.c, GS_BASE) && legal(s.c, KERNEL_GS_BASE) && legal(s.c, CR2)
    &&& s.cs == KERNEL_CS
    &&& s.tss == gs && gs + TSS_SIZE <= u64::MAX
    &&& entry_msrs_ok(s.c)
    &&& idt_installed(s.idt)
    &&& gdt_installed(s.gdt)
    &&& s.c.rflags & IF == 0 && s.c.rflags & NT == 0
    &&& sp >= KSAVE
    &&& f % 16 == 0 && 0 <= f && f + FRAME_SIZE <= u64::MAX
    &&& owns(s.c.mem, sp - KSAVE, KSAVE)
    &&& owns(s.c.mem, gs, TSS_SIZE)
    &&& owns(s.c.mem, f, FRAME_SIZE)
    &&& apart(sp - KSAVE, KSAVE, gs, TSS_SIZE)
    &&& apart(sp - KSAVE, KSAVE, f, FRAME_SIZE)
    &&& apart(gs, TSS_SIZE, f, FRAME_SIZE)
    &&& user_frame_ok(s.c.mem, f)
    &&& canonical(rd64(s.c.mem, f + 136))
}

/// Entering user mode: `u` is the first user state.
pub open spec fn syscall_ens(s: Mach, f: int, u: Mach) -> bool {
    let (gs, sp) = (s.c.sys[GS_BASE] as int, s.c.r[RSP] as int);
    &&& forall|i: int| 0 <= i < 15 ==> u.c.r[#[trigger] gregs()[i]] == rd64(s.c.mem, f + 8 * i)
    &&& u.rip == rd64(s.c.mem, f + 136) && u.c.r[RSP] == rd64(s.c.mem, f + 160)
    &&& u.cs == USER_CS && u.ss == USER_SS
    &&& u.c.rflags == iret_flags(rd64(s.c.mem, f + 152))
    &&& u.c.rflags & IF != 0 && u.c.rflags & IOPL == 0
    &&& u.c.sys == swapgs(s.c).sys
    &&& u.c == (Cpu { r: u.c.r, mem: u.c.mem, rflags: u.c.rflags, sys: u.c.sys, ..s.c })
    &&& u.tss == s.tss && u.idt == s.idt && u.gdt == s.gdt && u.launched == s.launched
    // where the next trap finds its way back
    &&& rd64(u.c.mem, gs + TSS_SP0) == f + FRAME_SIZE
    &&& rd64(u.c.mem, gs + TSS_SP2) == sp - KSAVE
    &&& rd64(u.c.mem, sp - 24) == s.c.r[RAX]
    &&& rd64(u.c.mem, sp - 16) == s.c.r[RBX]
    &&& rd64(u.c.mem, sp - 8) == s.c.r[RBP]
    &&& mem_frame2(s.c.mem, u.c.mem, sp - KSAVE, KSAVE, gs + TSS_SP0, 24)
}

/// `sysretq` and `iretq` agree when the fast path is taken.
pub proof fn sysret_eq_iret(v: u64, star: u64)
    requires
        v & 0x1_0100 == 0,
        star >> 32 == 0x23_0008,
    ensures
        (v & 0x3C_7FD7) | 2 == iret_flags(v),
        (star >> 48) & 0xFFFF == 0x23,
        (star >> 32) & 0xFFFF == 8,
        (0x33u64 | 3) == USER_CS && (0x2Bu64 | 3) == USER_SS,
        8u64 & 0xFFFC == KERNEL_CS,
{
    assert(v & 0x1_0100 == 0 ==> (v & 0x3C_7FD7) | 2 == (v & 0x3D_7FD5) | 2) by (bit_vector);
    assert(star >> 32 == 0x23_0008 ==> (star >> 48) & 0xFFFF == 0x23 && (star >> 32) & 0xFFFF == 8) by (bit_vector);
    assert((0x33u64 | 3) == 0x33 && (0x2Bu64 | 3) == 0x2B && 8u64 & 0xFFFC == 8) by (bit_vector);
}

pub proof fn syscall_ok(s: Mach, u: Mach)
    requires
        syscall_req(s, s.c.r[RDI] as int),
        enter_user_mode_asm(s, u),
    ensures
        syscall_ens(s, s.c.r[RDI] as int, u),
{
    let f = s.c.r[RDI] as int;
    let (gs, sp) = (s.c.sys[GS_BASE] as int, s.c.r[RSP] as int);
    let l = seq![RBP, RBX, RAX];
    let c1 = push_regs(s.c, l);
    push_regs_ok(s.c, l);
    assert(l[0] == RBP && l[1] == RBX && l[2] == RAX);
    let m1 = c1.mem;
    let m2 = wr64(m1, gs + TSS_SP2, (sp - 24) as u64);
    owns_sub(s.c.mem, m1, gs, TSS_SIZE, gs + TSS_SP2, 8);
    wr64_ok(m1, gs + TSS_SP2, (sp - 24) as u64);
    let m3 = wr64(m2, gs + TSS_SP0, (f + FRAME_SIZE) as u64);
    owns_sub(s.c.mem, m2, gs, TSS_SIZE, gs + TSS_SP0, 8);
    wr64_ok(m2, gs + TSS_SP0, (f + FRAME_SIZE) as u64);
    rd64_frame(m2, m3, gs + TSS_SP0, 8, gs + TSS_SP2);
    assert forall|k: int| 1 <= k <= 3 implies #[trigger] rd64(m3, sp - 8 * k) == rd64(m1, sp - 8 * k) by {
        rd64_frame(m1, m2, gs + TSS_SP2, 8, sp - 8 * k);
        rd64_frame(m2, m3, gs + TSS_SP0, 8, sp - 8 * k);
    }
    assert(rd64(m3, sp - 8 * 1) == s.c.r[RBP]);
    assert(rd64(m3, sp - 8 * 2) == s.c.r[RBX]);
    assert(rd64(m3, sp - 8 * 3) == s.c.r[RAX]);
    assert forall|j: int| !(sp - KSAVE <= j < sp) && !(gs + TSS_SP0 <= j < gs + TSS_SP0 + 24) implies
        #[trigger] m3[j] == s.c.mem[j] by {
        assert(m2[j] == m1[j]);
        assert(m1[j] == s.c.mem[j]);
    }
    assert forall|w: int| 0 <= w < 22 implies #[trigger] rd64(m3, f + 8 * w) == rd64(s.c.mem, f + 8 * w) by {
        rd_eq(s.c.mem, m3, f + 8 * w, 8);
    }
    assert(rd64(m3, f + 8 * 17) == rd64(s.c.mem, f + 8 * 17));
    assert(rd64(m3, f + 8 * 18) == rd64(s.c.mem, f + 8 * 18));
    assert(rd64(m3, f + 8 * 19) == rd64(s.c.mem, f + 8 * 19));
    assert(rd64(m3, f + 8 * 20) == rd64(s.c.mem, f + 8 * 20));
    assert(rd64(m3, f + 8 * 21) == rd64(s.c.mem, f + 8 * 21));
    let c4 = Cpu { mem: m3, r: c1.r.insert(RAX, (f + FRAME_SIZE) as u64), ..c1 };
    let c5 = setr(swapgs(c4), RSP, f as u64);
    gregs_ok();
    pop_regs_ok(c5, gregs());
    let c6 = pop_regs(c5, gregs());
    assert forall|i: int| 0 <= i < 15 implies c6.r[#[trigger] gregs()[i]] == rd64(s.c.mem, f + 8 * i) by {
        assert(rd64(m3, f + 8 * i) == rd64(s.c.mem, f + 8 * i));
    }
    let v = rd64(s.c.mem, f + 152);
    if v & 0x1_0100 == 0 {
        sysret_eq_iret(v, s.c.sys[STAR]);
    }
    assert(0x33u64 & 0xFFFF == 0x33 && 0x2Bu64 & 0xFFFF == 0x2B) by (bit_vector);
    assert(v & 0x200 != 0 ==> ((v & 0x3D_7FD5) | 2) & 0x200 != 0) by (bit_vector);
    assert(v & 0x3000 == 0 ==> ((v & 0x3D_7FD5) | 2) & 0x3000 == 0) by (bit_vector);
    assert forall|i: int| 0 <= i < 15 implies u.c.r[#[trigger] gregs()[i]] == rd64(s.c.mem, f + 8 * i) by {
        assert(gregs()[i] != RSP);
    }
}

/// The user registers a `syscall` leaves behind: rcx and r11 are overwritten.
pub open spec fn after_syscall(t: Mach) -> Mach {
    Mach { c: setr(setr(t.c, RCX, t.rip), R11, t.c.rflags), ..t }
}

pub proof fn syscall_entry_ok(t: Mach, f: int, h: Mach)
    requires
        t.cs == USER_CS && t.ss == USER_SS,
        entry_msrs_ok(t.c),
        t.c.sys[KERNEL_GS_BASE] == t.tss,
        rd64(t.c.mem, t.tss + TSS_SP0) == f + FRAME_SIZE,
        0 <= f && f + FRAME_SIZE <= u64::MAX,
        owns(t.c.mem, f, FRAME_SIZE),
        owns(t.c.mem, t.tss as int, TSS_SIZE),
        apart(t.tss as int, TSS_SIZE, f, FRAME_SIZE),
        legal(t.c, GS_BASE) && legal(t.c, KERNEL_GS_BASE),
        syscall_entry_asm(syscall_insn(t), h),
    ensures
        at_user_entry(after_syscall(t), f, SYSCALL_TRAP_NUM, 0, h),
        h.ss == 0x10,
        h.c.sys[CR2] == t.c.sys[CR2],
{
    let s = syscall_insn(t);
    let gs = t.tss as int;
    let c0 = swapgs(s.c);
    let usp = t.c.r[RSP];
    let m1 = wr64(t.c.mem, gs + TSS_SP1, usp);
    owns_sub(t.c.mem, t.c.mem, gs, TSS_SIZE, gs + TSS_SP1, 8);
    wr64_ok(t.c.mem, gs + TSS_SP1, usp);
    rd64_frame(t.c.mem, m1, gs + TSS_SP1, 8, gs + TSS_SP0);
    let top = (f + FRAME_SIZE) as u64;
    let c1 = setr(Cpu { mem: m1, ..c0 }, RSP, top);
    let c2 = push(c1, USER_SS);
    owns_sub(t.c.mem, m1, f, FRAME_SIZE, f, FRAME_SIZE);
    owns_sub(m1, m1, f, FRAME_SIZE, f + 168, 8);
    wr64_ok(m1, f + 168, USER_SS);
    rd64_frame(m1, c2.mem, f + 168, 8, gs + TSS_SP1);
    let v1 = seq![USER_SS];
    let v2 = v1.push(usp);
    let v3 = v2.push(t.c.rflags);
    let v4 = v3.push(USER_CS);
    let v5 = v4.push(t.rip);
    let v6 = v5.push(0);
    let v7 = v6.push(SYSCALL_TRAP_NUM);
    assert(v1.drop_last() =~= Seq::<u64>::empty());
    assert(v2.drop_last() =~= v1);
    assert(v3.drop_last() =~= v2);
    assert(v4.drop_last() =~= v3);
    assert(v5.drop_last() =~= v4);
    assert(v6.drop_last() =~= v5);
    assert(v7.drop_last() =~= v6);
    assert(push_vals(c1, v1.drop_last()) == c1);
    assert(push_vals(c1, v1) == c2);
    push_vals_ok(c1, v1);
    push_vals_ok(c1, v2);
    push_vals_ok(c1, v3);
    push_vals_ok(c1, v4);
    push_vals_ok(c1, v5);
    push_vals_ok(c1, v6);
    push_vals_ok(c1, v7);
    assert(c1.r[R11] == t.c.rflags && c1.r[RCX] == t.rip);
    assert(push_vals(c1, v2) == push(c2, usp));
    assert(push_vals(c1, v3) == push(push_vals(c1, v2), t.c.rflags));
    assert(push_vals(c1, v4) == push(push_vals(c1, v3), USER_CS));
    assert(push_vals(c1, v5) == push(push_vals(c1, v4), t.rip));
    assert(push_vals(c1, v6) == push(push_vals(c1, v5), 0));
    assert(push_vals(c1, v7) == push(push_vals(c1, v6), SYSCALL_TRAP_NUM));
    assert(h.c == push_vals(c1, v7));
    assert(v7[0] == USER_SS && v7[1] == usp && v7[2] == t.c.rflags && v7[3] == USER_CS && v7[4]
        == t.rip && v7[5] == 0 && v7[6] == SYSCALL_TRAP_NUM);
    owns_sub(m1, m1, f, FRAME_SIZE, f + 120, 56);
    assert forall|j: int| !(f <= j < f + FRAME_SIZE) && !(gs + TSS_SP1 <= j < gs + TSS_SP1 + 8) implies
        #[trigger] h.c.mem[j] == t.c.mem[j] by {
        assert(m1[j] == t.c.mem[j]);
    }
    assert(h.c.sys.dom() =~= t.c.sys.dom());
    assert(0u64 & 0x1_0100 == 0) by (bit_vector);
    sysret_eq_iret(0, t.c.sys[STAR]);
    let g = t.c.rflags;
    assert((g & !0x25_7FD5u64) & 0x200 == 0 && (g & !0x25_7FD5u64) & 0x400 == 0 && (g
        & !0x25_7FD5u64) & 0x4000 == 0) by (bit_vector);
}

/// Resuming the kernel: the frame is complete and rsp, rbx, rbp are back.
pub proof fn user_trap_entry_ok(t: Mach, f: int, num: u64, err: u64, h: Mach, sp: int, s2: Mach)
    requires
        at_user_entry(t, f, num, err, h),
        user_trap_entry_asm(h, s2),
        t.c.sys[KERNEL_GS_BASE] == t.tss,
        0 <= f && KSAVE <= sp <= u64::MAX,
        owns(t.c.mem, f, FRAME_SIZE),
        rd64(t.c.mem, t.tss + TSS_SP2) == sp - KSAVE,
        apart(sp - KSAVE, KSAVE, t.tss as int, TSS_SIZE),
        apart(sp - KSAVE, KSAVE, f, FRAME_SIZE),
        apart(t.tss as int, TSS_SIZE, f, FRAME_SIZE),
    ensures
        holds_frame(s2.c.mem, f, t, num, err),
        s2.c.r[RSP] == sp,
        s2.rip == rd64(t.c.mem, sp - 24),
        s2.c.r[RBX] == rd64(t.c.mem, sp - 16),
        s2.c.r[RBP] == rd64(t.c.mem, sp - 8),
        mem_frame2(t.c.mem, s2.c.mem, f, FRAME_SIZE, t.tss + TSS_SP1, 8),
        s2 == (Mach { c: Cpu { r: s2.c.r, mem: s2.c.mem, ..h.c }, rip: s2.rip, ..h }),
{
    owns_sub(t.c.mem, h.c.mem, f, FRAME_SIZE, f, FRAME_SIZE);
    frame_filled(h.c, f, t, num, err);
    let c1 = push_regs(h.c, gregs_rev());
    let m = c1.mem;
    assert forall|j: int| !(f <= j < f + FRAME_SIZE) && !(t.tss + TSS_SP1 <= j < t.tss + TSS_SP1 + 8) implies
        #[trigger] m[j] == t.c.mem[j] by {
        assert(h.c.mem[j] == t.c.mem[j]);
    }
    rd_eq(t.c.mem, m, t.tss + TSS_SP2, 8);
    rd_eq(t.c.mem, m, sp - 24, 8);
    rd_eq(t.c.mem, m, sp - 16, 8);
    rd_eq(t.c.mem, m, sp - 8, 8);
    let l = seq![RAX, RBX, RBP];
    let c2 = setr(c1, RSP, (sp - KSAVE) as u64);
    assert(l[0] == RAX && l[1] == RBX && l[2] == RBP);
    pop_regs_ok(c2, l);
}

pub proof fn syscall_sat() -> (s: Mach)
    requires
        exists|idt: u64| idt_installed(idt),
        exists|gdt: u64| gdt_installed(gdt),
    ensures
        syscall_req(s, 0x2000),
{
    let sys = cpu0().sys.insert(GS_BASE, 0x1000).insert(STAR, 0x23_0008_0000_0000).insert(
        LSTAR,
        syscall_entry_addr(),
    ).insert(FMASK, 0x25_7FD5).insert(EFER, 1);
    let m0 = cpu0().mem;
    let m1 = wr64(m0, 0x2000int + 144, USER_CS);
    let m2 = wr64(m1, 0x2000int + 168, USER_SS);
    let m3 = wr64(m2, 0x2000int + 152, 0x202);
    wr64_ok(m0, 0x2000int + 144, USER_CS);
    wr64_ok(m1, 0x2000int + 168, USER_SS);
    wr64_ok(m2, 0x2000int + 152, 0x202);
    rd64_frame(m1, m2, 0x2000int + 168, 8, 0x2000int + 144);
    rd64_frame(m2, m3, 0x2000int + 152, 8, 0x2000int + 144);
    rd64_frame(m2, m3, 0x2000int + 152, 8, 0x2000int + 168);
    rd64_frame(m0, m1, 0x2000int + 144, 8, 0x2000int + 136);
    rd64_frame(m1, m2, 0x2000int + 168, 8, 0x2000int + 136);
    rd64_frame(m2, m3, 0x2000int + 152, 8, 0x2000int + 136);
    reveal_with_fuel(rd, 9);
    assert(rd64(m0, 0x2000int + 136) == 0);
    assert(1u64 & 1 == 1) by (bit_vector);
    let idt = choose|idt: u64| idt_installed(idt);
    let gdt = choose|gdt: u64| gdt_installed(gdt);
    assert(0x23_0008_0000_0000u64 >> 32 == 0x23_0008) by (bit_vector);
    assert(2u64 & 0x200 == 0 && 2u64 & 0x4000 == 0 && 0x202u64 & 0x200 != 0 && 0x202u64 & 0x3000 == 0) by (bit_vector);
    Mach { c: Cpu { sys, mem: m3, ..setr(cpu0(), RSP, 0x9000) }, tss: 0x1000, idt, gdt, ..mach0() }
}

/// How the user leaves user mode.
pub ghost enum Trap {
    Syscall,
    /// Vector, CPU error code, CR2 if it is a page fault, RFLAGS after the
    /// `and` in trap_common.
    Intr { i: int, err: u64, cr2: u64, fl: u64 },
}

/// The user registers as they were when the trap occurred.
pub open spec fn trapped(t: Mach, ev: Trap) -> Mach {
    match ev {
        Trap::Syscall => after_syscall(t),
        Trap::Intr { .. } => t,
    }
}

pub open spec fn trap_num(ev: Trap) -> u64 {
    match ev {
        Trap::Syscall => SYSCALL_TRAP_NUM,
        Trap::Intr { i, .. } => i as u64,
    }
}

pub open spec fn trap_err(ev: Trap) -> u64 {
    match ev {
        Trap::Syscall => 0,
        Trap::Intr { i, err, .. } => err_field(i, err),
    }
}

/// Control registers and MSRs that user mode cannot change.
pub open spec fn fixed_in_user(c: int) -> bool {
    c == CR0 || c == CR3 || c == CR4 || c == EFER || c == STAR || c == LSTAR || c == FMASK || c
        == KERNEL_GS_BASE
}

/// What user mode may do before it traps. `t` is the state the CPU saves:
/// rip where to resume, rflags as saved. Registers, FPU, FS and GS bases and
/// every system register not listed are arbitrary; memory the kernel owns
/// (which excludes live page tables, where the CPU sets Accessed and Dirty),
/// the listed registers, TR, IDTR, GDTR and the VMX state are untouched. This is a
/// statement about the ISA and the page tables, not something proved here.
pub open spec fn user_ran(u: Mach, t: Mach) -> bool {
    &&& t.c.mem == u.c.mem
    &&& t.c.sys.dom() == u.c.sys.dom()
    &&& forall|c: int| fixed_in_user(c) ==> #[trigger] t.c.sys[c] == u.c.sys[c]
    &&& t.cs == USER_CS && t.ss == USER_SS
    &&& t.c.rflags & IF != 0 && t.c.rflags & IOPL == 0
    &&& t.tss == u.tss && t.idt == u.idt && t.gdt == u.gdt && t.launched == u.launched
    &&& t.c.vmcs == u.c.vmcs && t.c.vmcs_ptr == u.c.vmcs_ptr && t.c.vmx_on == u.c.vmx_on
}

/// From the trap to user_trap_entry. Our code runs only if the CPU finds it:
/// LSTAR and the IDT must still lead to it.
pub open spec fn trap_taken(t: Mach, f: int, ev: Trap, h: Mach) -> bool {
    match ev {
        Trap::Syscall => t.c.sys[LSTAR] == syscall_entry_addr() ==> syscall_entry_asm(
            syscall_insn(t),
            h,
        ),
        Trap::Intr { i, err, cr2, fl } => {
            let stub = gate_target(t.idt, i);
            &&& 0 <= i < 256
            &&& cpu_pushes_error(i) ==> stub_expects_error(i)
            &&& stub == trap_stub_addr(i) ==> exists|entry: u64| #[trigger]
                trap_user_asm(
                    at_common(t, rd64(t.c.mem, t.tss + TSS_SP0) as int, i, err, cr2, 0, stub),
                    fl,
                    entry,
                    h,
                )
        },
    }
}

// @site src/arch/x86/trap/syscall.rs:220 level=derived name=run_user_mode
// 作用: 把恢复地址放进 rax, 跳到 enter_user_mode. 用户态运行到下一次陷入后, leave_user_mode 跳回本块末尾的标号 2.
// 前提: 与 enter_user_mode 相同, 其中 rdi 指向 frame. 规范地址由 run_user_mode 在进入 asm! 之前检查, 其余由 UserContext 的私有字段保证.
// 保证: 回到标号 2 时 rsp, rbx, rbp 与进入时相同; frame 里是陷入时的全部用户寄存器, trap_num 和 error_code 说明陷入原因; frame 的 cs, ss, IF, IOPL 仍满足下次进入的前提.
// 保证: GS 换回内核基址, KERNEL_GS_BASE 是用户的 GS 基址; CR0, CR3, CR4, EFER, STAR, LSTAR, FMASK, TR, IDTR, GDTR 不变; IF, DF, NT 为 0; FPU 是用户陷入时的状态.
// 保证: 若是中断或异常, 向量号小于 256; 缺页 (14) 时 CR2 是出错地址, 其他情形 CR2 是用户陷入时的值. 除 GS 基址, KERNEL_GS_BASE 和 CR2 外, 每个系统寄存器都是用户陷入时的值, 所以这时可以保存用户的 FS 基址.
// 保证: 除 frame, 栈顶下方 24 字节和 TSS 的 sp0..sp2 以外, 内核内存不变.
// 注意: 其余通用寄存器和算术标志可能改变, 都已在 asm! 里声明. rbx 和 rbp 不能声明, 所以由汇编保存.
// 注意: 用户态期间的假设写在 user_ran 里, 没有证明. 内存不包括正在使用的页表, CPU 会改其中的访问位和脏位. CR2, FS 基址, 调试寄存器等没有列出的系统寄存器可能改变. SS 返回时是 0 或 0x10, 与进入时不一定相同, 64 位内核态不依赖它.
// 保证: 返回后可以再次调用. 只要内核不改 frame, rsp 和上面列出的系统寄存器, IF 和 NT 仍为 0, 且陷入时的 rip 是规范地址, 前提就再次成立 (run_user_mode_again). 用户看到的通用寄存器与陷入时相同; FPU, FS 基址, GS 基址只要各自恢复成陷入时的值, 用户看到的也相同 (user_roundtrip).
// 注意: 保存和恢复 FPU 用的是编译器内建函数 (_xsave64, _xrstor64 等), 不是 asm!, 所以没有它们的规约. user_roundtrip 只把"FPU 已恢复"当作条件.
// 注意: IDT 和 GDT 用 idt_installed 和 gdt_installed 描述, 说明见 trap. run_user_mode_sat 同样以存在这样的 IDT 和 GDT 为前提.
// 注意: 不保证返回后 frame.rip 是规范地址: 用户可以在低半区最后两字节执行 syscall. 所以每次进入前都要检查.
// 注意: 用户可以改变 MXCSR 和 x87 控制字. 参考手册的 preserves_flags 一节, 在 x86 的浮点部分只列出 MXCSR 的异常标志和 x87 状态字, 没有提到控制位. 所以 asm! 是否必须保持控制位, 不能从那里得出结论.
// 注意: 这里的 Token<Mach> 与 x86.rs 各处用的 Token<Cpu> 没有联系. 那边得到的结论不能直接用来满足这里的前提, 要靠人工对应.
/// `resume` is the address of label 2; `u` the first user state, `t` the last,
/// `h` the state at user_trap_entry.
pub open spec fn run_user_mode_asm(s: Mach, resume: u64, u: Mach, t: Mach, ev: Trap, h: Mach, s2: Mach) -> bool {
    &&& enter_user_mode_asm(Mach { c: setr(s.c, RAX, resume), ..s }, u)  // lea rax, [rip + 2f]; jmp enter_user_mode
    &&& user_ran(u, t)
    &&& trap_taken(t, s.c.r[RDI] as int, ev, h)
    &&& user_trap_entry_asm(h, s2)
}

pub open spec fn run_user_mode_req(s: Mach, frame: u64) -> bool {
    syscall_req(s, frame as int)
}

pub open spec fn run_user_mode_ens(s: Mach, frame: u64, t: Mach, ev: Trap, s2: Mach) -> bool {
    let (gs, sp) = (s.c.sys[GS_BASE] as int, s.c.r[RSP] as int);
    &&& s2.c.r[RSP] == s.c.r[RSP] && s2.c.r[RBX] == s.c.r[RBX] && s2.c.r[RBP] == s.c.r[RBP]
    &&& holds_frame(s2.c.mem, frame as int, trapped(t, ev), trap_num(ev), trap_err(ev))
    &&& user_frame_ok(s2.c.mem, frame as int)
    &&& s2.c.sys.dom() == s.c.sys.dom()
    &&& s2.c.sys[GS_BASE] == s.c.sys[GS_BASE]
    &&& s2.c.sys[KERNEL_GS_BASE] == t.c.sys[GS_BASE]
    &&& forall|c: int| fixed_in_user(c) && c != KERNEL_GS_BASE ==> #[trigger] s2.c.sys[c] == s.c.sys[c]
    // what the user left: FS base and the rest can be read, and saved, now
    &&& forall|c: int|
        c != GS_BASE && c != KERNEL_GS_BASE && c != CR2 ==> #[trigger] s2.c.sys[c] == t.c.sys[c]
    &&& match ev {
        Trap::Syscall => s2.c.sys[CR2] == t.c.sys[CR2],
        Trap::Intr { i, cr2, .. } => {
            &&& 0 <= i < 256
            &&& s2.c.sys[CR2] == if i == 14 { cr2 } else { t.c.sys[CR2] }
        },
    }
    &&& s2.cs == KERNEL_CS && s2.tss == s.tss && s2.idt == s.idt && s2.gdt == s.gdt
    &&& s2.launched == s.launched
    &&& s2.ss == 0 || s2.ss == 0x10
    &&& s2.c.rflags & IF == 0 && s2.c.rflags & DF == 0 && s2.c.rflags & NT == 0
    &&& s2.c.fpu == t.c.fpu
    &&& s2.c.vmcs == s.c.vmcs && s2.c.vmcs_ptr == s.c.vmcs_ptr && s2.c.vmx_on == s.c.vmx_on
    &&& s2.c.mem.dom() == s.c.mem.dom()
    &&& forall|j: int|
        !(frame <= j < frame + FRAME_SIZE) && !(sp - KSAVE <= j < sp) && !(gs + TSS_SP0 <= j < gs
            + TSS_SP0 + 24) ==> #[trigger] s2.c.mem[j] == s.c.mem[j]
}

pub proof fn run_user_mode_ok(s: Mach, resume: u64, u: Mach, t: Mach, ev: Trap, h: Mach, s2: Mach)
    requires
        run_user_mode_req(s, s.c.r[RDI]),
        run_user_mode_asm(s, resume, u, t, ev, h, s2),
    ensures
        run_user_mode_ens(s, s.c.r[RDI], t, ev, s2),
        s2.rip == resume,
{
    let f = s.c.r[RDI] as int;
    let (gs, sp) = (s.c.sys[GS_BASE] as int, s.c.r[RSP] as int);
    let s1 = Mach { c: setr(s.c, RAX, resume), ..s };
    syscall_ok(s1, u);
    assert(fixed_in_user(STAR) && fixed_in_user(LSTAR) && fixed_in_user(FMASK) && fixed_in_user(KERNEL_GS_BASE));
    assert(t.c.sys[STAR] == s.c.sys[STAR] && t.c.sys[LSTAR] == s.c.sys[LSTAR] && t.c.sys[FMASK]
        == s.c.sys[FMASK] && t.c.sys[KERNEL_GS_BASE] == gs);
    assert(u.c.sys.dom() =~= s.c.sys.dom());
    owns_sub(s.c.mem, t.c.mem, f, FRAME_SIZE, f, FRAME_SIZE);
    owns_sub(s.c.mem, t.c.mem, gs, TSS_SIZE, gs, TSS_SIZE);
    let t2 = trapped(t, ev);
    match ev {
        Trap::Syscall => {
            syscall_entry_ok(t, f, h);
        },
        Trap::Intr { i, err, cr2, fl } => {
            let stub = gate_target(t.idt, i);
            assert(stub == trap_stub_addr(i));
            let entry = choose|entry: u64| #[trigger]
                trap_user_asm(at_common(t, f + FRAME_SIZE, i, err, cr2, 0, stub), fl, entry, h);
            trap_user_ok(t, f, i, err, cr2, stub, fl, entry, h);
        },
    }
    user_trap_entry_ok(t2, f, trap_num(ev), trap_err(ev), h, sp, s2);
    assert forall|c: int| fixed_in_user(c) && c != KERNEL_GS_BASE implies #[trigger] s2.c.sys[c]
        == s.c.sys[c] by {
        assert(h.c.sys[c] == t2.c.sys[c]);
        assert(t.c.sys[c] == u.c.sys[c]);
    }
    assert forall|j: int|
        !(f <= j < f + FRAME_SIZE) && !(sp - KSAVE <= j < sp) && !(gs + TSS_SP0 <= j < gs + TSS_SP0
            + 24) implies #[trigger] s2.c.mem[j] == s.c.mem[j] by {
        assert(s2.c.mem[j] == t2.c.mem[j]);
        assert(u.c.mem[j] == s.c.mem[j]);
    }
}

/// What the kernel may do between two entries (`s2` to `b`) so that the second
/// one is allowed: anything to general registers other than rsp, to the FPU,
/// to the user's FS and GS bases and CR2, and to memory other than the frame.
pub open spec fn kernel_ran(s2: Mach, b: Mach, frame: u64) -> bool {
    &&& b.c.r[RSP] == s2.c.r[RSP]
    &&& b.c.rflags & IF == 0 && b.c.rflags & NT == 0
    &&& b.c.sys.dom() == s2.c.sys.dom()
    &&& forall|c: int|
        c != FS_BASE && c != KERNEL_GS_BASE && c != CR2 ==> #[trigger] b.c.sys[c] == s2.c.sys[c]
    &&& b.cs == s2.cs && b.tss == s2.tss && b.idt == s2.idt && b.gdt == s2.gdt
    &&& b.c.mem.dom() == s2.c.mem.dom()
    &&& forall|j: int| frame <= j < frame + FRAME_SIZE ==> #[trigger] b.c.mem[j] == s2.c.mem[j]
}

/// run_user_mode can be called again, from its contract alone. `t.rip` has to
/// be checked, as `UserContext` does before each entry.
pub proof fn run_user_mode_again(s: Mach, frame: u64, t: Mach, ev: Trap, s2: Mach, b: Mach)
    requires
        run_user_mode_req(s, frame),
        run_user_mode_ens(s, frame, t, ev, s2),
        kernel_ran(s2, b, frame),
        canonical(t.rip),
    ensures
        run_user_mode_req(b, frame),
{
    let f = frame as int;
    let (gs, sp) = (s.c.sys[GS_BASE] as int, s.c.r[RSP] as int);
    owns_sub(s.c.mem, b.c.mem, f, FRAME_SIZE, f, FRAME_SIZE);
    owns_sub(s.c.mem, b.c.mem, gs, TSS_SIZE, gs, TSS_SIZE);
    owns_sub(s.c.mem, b.c.mem, sp - KSAVE, KSAVE, sp - KSAVE, KSAVE);
    rd_eq(s2.c.mem, b.c.mem, f + 136, 8);
    rd_eq(s2.c.mem, b.c.mem, f + 144, 8);
    rd_eq(s2.c.mem, b.c.mem, f + 152, 8);
    rd_eq(s2.c.mem, b.c.mem, f + 168, 8);
    assert(fixed_in_user(STAR) && fixed_in_user(LSTAR) && fixed_in_user(FMASK) && fixed_in_user(EFER));
    assert(b.c.sys[STAR] == s.c.sys[STAR] && b.c.sys[LSTAR] == s.c.sys[LSTAR] && b.c.sys[FMASK]
        == s.c.sys[FMASK] && b.c.sys[EFER] == s.c.sys[EFER]);
    assert(b.c.sys[GS_BASE] == s2.c.sys[GS_BASE]);
}

/// Run the user until it traps (`t`), save, let the kernel run (`s2` to `b`),
/// load, enter again (`u2`), from the contracts alone. User mode starts with
/// the registers it trapped with. Right after the trap the FPU and the FS and
/// GS bases are still `t`'s (the latter in KERNEL_GS_BASE), so they can be
/// saved; each of them that is back in place before the second entry is
/// unchanged for the user.
pub proof fn user_roundtrip(s: Mach, frame: u64, t: Mach, ev: Trap, s2: Mach, b: Mach, u2: Mach)
    requires
        run_user_mode_req(s, frame),
        run_user_mode_ens(s, frame, t, ev, s2),
        kernel_ran(s2, b, frame),
        syscall_ens(b, frame as int, u2),
    ensures
        forall|k: int| 0 <= k < 16 ==> #[trigger] u2.c.r[k] == trapped(t, ev).c.r[k],
        u2.rip == t.rip && u2.c.rflags == iret_flags(t.c.rflags),
        s2.c.fpu == t.c.fpu && s2.c.sys[FS_BASE] == t.c.sys[FS_BASE] && s2.c.sys[KERNEL_GS_BASE]
            == t.c.sys[GS_BASE],
        b.c.fpu == t.c.fpu ==> u2.c.fpu == t.c.fpu,
        b.c.sys[FS_BASE] == t.c.sys[FS_BASE] ==> u2.c.sys[FS_BASE] == t.c.sys[FS_BASE],
        b.c.sys[KERNEL_GS_BASE] == t.c.sys[GS_BASE] ==> u2.c.sys[GS_BASE] == t.c.sys[GS_BASE],
{
    let f = frame as int;
    gregs_ok();
    let t2 = trapped(t, ev);
    tail_frame(s2.c.mem, b.c.mem, f, t2, trap_num(ev), trap_err(ev));
    assert forall|k: int| 0 <= k < 16 implies #[trigger] u2.c.r[k] == t2.c.r[k] by {
        if k != RSP {
            assert(is_reg(k));
            assert(gregs().contains(k));
            let j = choose|j: int| 0 <= j < 15 && gregs()[j] == k;
            rd_eq(s2.c.mem, b.c.mem, f + 8 * j, 8);
            assert(rd64(b.c.mem, f + 8 * j) == t2.c.r[gregs()[j]]);
        }
    }
}

pub proof fn run_user_mode_sat() -> (s: Mach)
    requires
        exists|idt: u64| idt_installed(idt),
        exists|gdt: u64| gdt_installed(gdt),
    ensures
        run_user_mode_req(s, 0x2000),
{
    syscall_sat()
}

/// Runs the user task until it traps. The user's behaviour is the ghost result.
#[verifier::external_body]
pub unsafe fn run_user_mode(frame: *mut u8, Tracked(h): Tracked<&mut MachTok>) -> (r: Ghost<(Mach, Trap)>)
    requires
        run_user_mode_req(old(h)@, frame as usize as u64),
    ensures
        run_user_mode_ens(old(h)@, frame as usize as u64, r@.0, r@.1, final(h)@),
{
    unimplemented!()
}

// ============================================================ VMX
// VMCS host-state fields (x86::vmx::vmcs::host)
pub spec const HOST_EFER: int = 0x2C02;

pub spec const HOST_CS_SELECTOR: int = 0x0C02;

pub spec const HOST_SS_SELECTOR: int = 0x0C04;

// Read-only fields the CPU writes
pub spec const VM_INSTRUCTION_ERROR: int = 0x4400;

pub spec const EXIT_REASON: int = 0x4402;

/// VM-exit controls, and "load IA32_EFER" in them.
pub spec const EXIT_CONTROLS: int = 0x400C;

pub spec const LOAD_EFER: u64 = 0x20_0000;

/// Link-time address of __vm_exit_handler.
pub uninterp spec fn vm_exit_handler_addr() -> u64;

pub spec const HOST_CR0: int = 0x6C00;

pub spec const HOST_CR3: int = 0x6C02;

pub spec const HOST_CR4: int = 0x6C04;

pub spec const HOST_FS_BASE: int = 0x6C06;

pub spec const HOST_GS_BASE: int = 0x6C08;

pub spec const HOST_TR_BASE: int = 0x6C0A;

pub spec const HOST_GDTR_BASE: int = 0x6C0C;

pub spec const HOST_IDTR_BASE: int = 0x6C0E;

pub spec const HOST_RSP: int = 0x6C14;

pub spec const HOST_RIP: int = 0x6C16;

/// ET, NW, CD: a VM exit does not load these bits of CR0.
pub spec const CR0_KEPT: u64 = 0x6000_0010;

pub spec const VREGS_SIZE: int = 128;  // rax .. r15 of VcpuRegs; rip and rflags are not accessed

/// Stores at the VM exit, in order. rdi (40) is stored last, rsp (56) never.
pub open spec fn guest_slots() -> Slots {
    seq![
        (RAX, 0int), (RBX, 8), (RCX, 16), (RDX, 24), (RSI, 32), (RBP, 48), (8int, 64), (9, 72),
        (10, 80), (11, 88), (12, 96), (13, 104), (14, 112), (15, 120),
    ]
}

/// Loads before the VM entry: the same, then rdi.
pub open spec fn guest_load_slots() -> Slots {
    guest_slots().push((RDI, 40int))
}

/// `VcpuRegs` at `p` holds all guest registers except rsp.
pub open spec fn holds_guest(m: Mem, p: int, x: IMap<int, u64>) -> bool {
    holds_regs(m, p, x, guest_load_slots())
}

/// Callee-saved registers, in push order.
pub open spec fn host_regs() -> Seq<int> {
    seq![RBP, RBX, 12, 13, 14, 15]
}

pub open spec fn host_regs_rev() -> Seq<int> {
    seq![15, 14, 13, 12, RBX, RBP]
}

/// The VMCS restores the current host state on a VM exit, up to the bits of
/// CR0 that a VM exit leaves alone.
pub open spec fn host_state_ok(s: Mach) -> bool {
    let (v, c) = (s.c.vmcs, s.c.sys);
    &&& v[HOST_CR0] & !CR0_KEPT == c[CR0] & !CR0_KEPT
    &&& v[HOST_CR3] == c[CR3] && v[HOST_CR4] == c[CR4]
    &&& v[HOST_FS_BASE] == c[FS_BASE] && v[HOST_GS_BASE] == c[GS_BASE] && v[HOST_EFER] == c[EFER]
    &&& v[HOST_RIP] == vm_exit_handler_addr() && v[HOST_CS_SELECTOR] == KERNEL_CS && v[HOST_SS_SELECTOR]
        == s.ss
    &&& v[HOST_TR_BASE] == s.tss && v[HOST_IDTR_BASE] == s.idt && v[HOST_GDTR_BASE] == s.gdt
}

/// From a successful VMLAUNCH/VMRESUME at `e` to the first host instruction
/// after the VM exit. General registers, FPU and unlisted system registers are
/// whatever the guest left; the listed host state is loaded from the VMCS. A
/// VM entry that fails on guest state ends here too, with bit 31 of the exit
/// reason set and the launch state as before. `reach` is the host memory the
/// guest can change; it stays the same because the guest has no VMFUNC and
/// the EPT itself is not in it.
pub open spec fn guest_ran(e: Cpu, launched: bool, reach: ISet<int>, x: Mach) -> bool {
    &&& x.rip == e.vmcs[HOST_RIP]
    &&& x.c.r[RSP] == e.vmcs[HOST_RSP]
    &&& x.c.mem.dom() == e.mem.dom()
    &&& forall|a: int| e.mem.dom().contains(a) && !reach.contains(a) ==> #[trigger] x.c.mem[a] == e.mem[a]
    &&& x.guest_mem == reach
    &&& x.c.rflags == 2
    &&& x.cs == e.vmcs[HOST_CS_SELECTOR] && x.ss == e.vmcs[HOST_SS_SELECTOR]
    &&& x.tss == e.vmcs[HOST_TR_BASE] && x.idt == e.vmcs[HOST_IDTR_BASE] && x.gdt
        == e.vmcs[HOST_GDTR_BASE]
    &&& x.c.sys.dom() == e.sys.dom()
    &&& x.c.sys[CR0] & !CR0_KEPT == e.vmcs[HOST_CR0] & !CR0_KEPT
    &&& x.c.sys[CR3] == e.vmcs[HOST_CR3] && x.c.sys[CR4] == e.vmcs[HOST_CR4]
    &&& x.c.sys[FS_BASE] == e.vmcs[HOST_FS_BASE] && x.c.sys[GS_BASE] == e.vmcs[HOST_GS_BASE]
    &&& e.vmcs[EXIT_CONTROLS] & LOAD_EFER != 0 ==> x.c.sys[EFER] == e.vmcs[HOST_EFER]
    &&& forall|f: int| kept_field(f) ==> #[trigger] x.c.vmcs[f] == e.vmcs[f]
    &&& x.c.vmcs_ptr == e.vmcs_ptr && x.c.vmx_on == e.vmx_on
    &&& if x.c.vmcs[EXIT_REASON] & 0x8000_0000 == 0 { x.launched } else { x.launched == launched }
}

pub open spec fn is_host_field(f: int) -> bool {
    f == HOST_EFER || f == HOST_CS_SELECTOR || f == HOST_SS_SELECTOR || HOST_CR0 <= f <= HOST_RIP
}

/// Fields that running the guest does not change.
pub open spec fn kept_field(f: int) -> bool {
    is_host_field(f) || f == EXIT_CONTROLS
}

// @site src/arch/x86/vm/vmx/context_switch.rs:34 level=derived name=vcpu_run
// 作用: __vcpu_run 保存宿主的 rbp, rbx, r12..r15, 把当前 rsp 写进 VMCS 的 HOST_RSP, 装入客户机寄存器, 用 vmlaunch 或 vmresume 进入客户机. VM exit 后 CPU 跳到 __vm_exit_handler, 把客户机寄存器存回 VcpuRegs, 恢复宿主寄存器, 返回 0. 进入失败时返回 1.
// 前提: VMX 已打开, 当前 VMCS 归调用者独占, 中断已关; VMCS 的宿主状态区等于当前宿主状态 (CR0 只比较 ET, NW, CD 以外的位), HOST_RIP 是 __vm_exit_handler; 退出控制的第 21 位为 1 (装入 EFER); regs 指向的 128 字节和栈顶下方 72 字节可写, 互不重叠.
// 前提: VMCS 的控制位和 EPT 使客户机碰不到调用者拥有的内存. 客户机能改到的宿主地址记在 Mach.guest_mem 里, _req 要求它与调用者的内存不相交.
// 保证 (成功, 返回 0): regs 里是 VM exit 时客户机的 15 个通用寄存器, rsp 一项不动 (它在 VMCS 里); 宿主的 rsp, rbx, rbp, r12..r15 不变; CR3, CR4, EFER, FS 和 GS 基址, TR, IDTR, GDTR 的基址不变, CR0 除 ET, NW, CD 外不变; CS 和 SS 不变; 中断仍关, DF 和 NT 为 0.
// 保证 (失败, 返回 1): regs, 控制寄存器, MSR, FPU 和 launch 状态都不变, 宿主寄存器同样恢复. VMCS 只有 HOST_RSP 和 VM-instruction error 两个字段可能改变.
// 保证: launched 与 VMCS 的 launch 状态 (Mach.launched) 不符时一定返回 1. 返回 0 且 EXIT_REASON 的第 31 位为 0 时, launch 状态变为已启动, 否则不变.
// 保证: 返回后宿主状态区仍与宿主状态相符, 前提再次成立, 可以接着再次调用 (vcpu_run_again). 客户机恢复运行时的通用寄存器与退出时相同 (guest_roundtrip).
// 注意: guest_mem 是幽灵状态, 没有从 EPT 的内容和控制位算出来. 它与真实情况相符, 要靠 GuestPhysMemSpace 和 vmcs.rs 设置控制位的代码. guest_ran 假定运行客户机不会改变它 (没有打开 VMFUNC, 客户机也改不到 EPT).
// 注意: 退出控制的第 9 位 (回到 64 位模式) 不必列为前提. 它为 0 时 VM entry 的检查不通过, 从失败路径返回 1.
// 注意: 成功返回后 FPU 是客户机留下的状态, 汇编不保存. 保存和恢复由 GuestModeHooks 负责, vcpu_run 的 Safety 注释没有提到.
// 注意: KERNEL_GS_BASE, STAR, LSTAR, FMASK 等没有列出的 MSR 可能是客户机的值, 由 Rust 一侧恢复. VM exit 还把 GDTR 和 IDTR 的界限设为 0xFFFF, 规约只描述基址.
// 注意: 返回 0 只说明发生了 VM exit. 客户机状态检查失败也从这里返回, 要看 EXIT_REASON 的第 31 位.
// 注意: vmwrite 的结果没有检查. 没有当前 VMCS 时它会失败, 所以"当前 VMCS 有效"是前提. HOST_RSP 在返回后指向已经失效的栈, 下次进入前会重写.
// 注意: VMfailValid 会写 VM-instruction error 字段, 规约把它当作任意值. 没有当前 VMCS 时是 VMfailInvalid, 不写.
// 注意: 这里的 Token<Mach> 与 x86.rs 的 Token<Cpu> 和 Vmx 令牌没有联系. 那边得到的 launch 状态和当前 VMCS 不能直接用来满足这里的前提, 要靠人工对应.
// 注意: 客户机运行时到达的宿主 NMI 变成 VM exit, OSTD 不重新投递.
/// From the call to the return. `ret` is the return address, `x` the state after the VM exit (None if the
/// VM entry failed), `fl` the final RFLAGS.
pub open spec fn vcpu_run_asm(
    s: Mach,
    ret: u64,
    x: Option<Mach>,
    fl: u64,
    s2: Mach,
) -> bool {
    let c = push(s.c, ret);  // call __vcpu_run
    let c = push_regs(c, host_regs());  // push rbp; push rbx; push r12 ... push r15
    let c = push(c, c.r[RDI]);  // push rdi
    let c = setr(c, RDX, HOST_RSP as u64);  // mov rdx, HOST_RSP
    let c = Cpu { vmcs: c.vmcs.insert(c.r[RDX] as int, c.r[RSP]), ..c };  // vmwrite rdx, rsp
    let c = push(c, c.r[RSI]);  // push rsi
    let c = Cpu { r: load_regs(c.r, c.mem, c.r[RDI] as int, guest_load_slots()), ..c };  // mov rax, [rdi + 0] ... mov rdi, [rdi + 40]
    let resume = rd64(c.mem, c.r[RSP] as int) != 0;  // cmp qword ptr [rsp], 0; jne
    &&& resume != s.launched ==> x is None  // vmlaunch / vmresume: VMfailValid
    &&& match x {
        None => {
            let c = pop(pop(c, RAX), RAX);  // pop rax; pop rax
            let c = pop_regs(c, host_regs_rev());  // pop r15 ... pop rbp
            let c = Cpu { rflags: fl, ..setr(c, RAX, 1) };  // mov rax, 1
            let e = s2.c.vmcs[VM_INSTRUCTION_ERROR];  // written by VMfailValid
            let c = Cpu { vmcs: c.vmcs.insert(VM_INSTRUCTION_ERROR, e), ..c };
            &&& flags_ok(fl, s.c.rflags)
            &&& s2 == near_ret(Mach { c, ..s })  // ret
        },
        Some(x) => {
            &&& guest_ran(c, s.launched, s.guest_mem, x)
            &&& x.rip == vm_exit_handler_addr() ==> vm_exit_asm(x, fl, s2)
        },
    }
}

/// `__vm_exit_handler`.
pub open spec fn vm_exit_asm(x: Mach, fl: u64, s2: Mach) -> bool {
    let c = x.c;
    let p = rd64(c.mem, c.r[RSP] as int);
    let c = setr(store(c, c.r[RSP] as int, c.r[RDI]), RDI, p);  // xchg rdi, [rsp]
    let c = Cpu { mem: save_regs(c.mem, p as int, c.r, guest_slots()), ..c };  // mov [rdi + 0], rax ... [rdi + 120], r15
    let c = pop(c, RAX);  // pop rax
    let c = store(c, c.r[RDI] + 40, c.r[RAX]);  // mov [rdi + 40], rax
    let c = pop_regs(c, host_regs_rev());  // pop r15 ... pop rbp
    let c = Cpu { rflags: fl, ..setr(c, RAX, 0) };  // xor rax, rax
    &&& flags_ok(fl, x.c.rflags)
    &&& s2 == near_ret(Mach { c, ..x })  // ret
}

pub open spec fn near_ret(s: Mach) -> Mach {
    let sp = s.c.r[RSP];
    Mach { c: setr(s.c, RSP, (sp + 8) as u64), rip: rd64(s.c.mem, sp as int), ..s }
}

/// Bytes used below the caller's rsp.
pub spec const VSTACK: int = 72;

pub open spec fn vcpu_run_req(s: Mach, regs: u64) -> bool {
    let sp = s.c.r[RSP] as int;
    &&& s.c.vmx_on && s.c.vmcs_ptr is Some
    &&& host_state_ok(s)
    &&& s.c.vmcs[EXIT_CONTROLS] & LOAD_EFER != 0
    &&& forall|a: int| #[trigger] s.c.mem.dom().contains(a) ==> !s.guest_mem.contains(a)
    &&& s.cs == KERNEL_CS
    &&& s.c.rflags & IF == 0 && s.c.rflags & DF == 0
    &&& sp >= VSTACK
    &&& regs + VREGS_SIZE <= u64::MAX
    &&& owns(s.c.mem, sp - VSTACK, VSTACK)
    &&& owns(s.c.mem, regs as int, VREGS_SIZE)
    &&& apart(sp - VSTACK, VSTACK, regs as int, VREGS_SIZE)
}

pub open spec fn vcpu_run_ens(s: Mach, regs: u64, launched: u64, x: Option<Mach>, ret: u64, s2: Mach) -> bool {
    let sp = s.c.r[RSP] as int;
    &&& s2.c.r[RSP] == s.c.r[RSP]
    &&& forall|i: int| 0 <= i < 6 ==> s2.c.r[#[trigger] host_regs()[i]] == s.c.r[host_regs()[i]]
    &&& s2.c.rflags & IF == 0 && s2.c.rflags & DF == 0
    &&& s.c.rflags & NT == 0 ==> s2.c.rflags & NT == 0
    &&& (launched != 0) != s.launched ==> ret == 1
    &&& s2.cs == s.cs && s2.ss == s.ss && s2.tss == s.tss && s2.idt == s.idt && s2.gdt == s.gdt
    &&& s2.c.vmcs_ptr == s.c.vmcs_ptr && s2.c.vmx_on == s.c.vmx_on
    &&& forall|f: int|
        kept_field(f) && f != HOST_RSP ==> #[trigger] s2.c.vmcs[f] == s.c.vmcs[f]
    &&& s2.guest_mem == s.guest_mem
    &&& s2.c.sys.dom() == s.c.sys.dom()
    &&& mem_frame2(s.c.mem, s2.c.mem, sp - VSTACK, VSTACK, regs as int, VREGS_SIZE)
    &&& rd64(s2.c.mem, regs + 56) == rd64(s.c.mem, regs + 56)
    &&& match x {
        None => {
            &&& ret == 1
            &&& mem_frame(s.c.mem, s2.c.mem, sp - VSTACK, VSTACK)
            &&& s2.c.sys == s.c.sys && s2.c.fpu == s.c.fpu && s2.c.io == s.c.io
            &&& s2.launched == s.launched
            &&& forall|f: int|
                f != HOST_RSP && f != VM_INSTRUCTION_ERROR ==> #[trigger] s2.c.vmcs[f] == s.c.vmcs[f]
        },
        Some(x) => {
            &&& ret == 0
            &&& holds_guest(s2.c.mem, regs as int, x.c.r)
            &&& s2.c.fpu == x.c.fpu
            &&& s2.c.sys == x.c.sys
            &&& s2.c.vmcs == x.c.vmcs
            &&& if s2.c.vmcs[EXIT_REASON] & 0x8000_0000 == 0 {
                s2.launched
            } else {
                s2.launched == s.launched
            }
            &&& s2.c.sys[CR0] & !CR0_KEPT == s.c.sys[CR0] & !CR0_KEPT
            &&& s2.c.sys[CR3] == s.c.sys[CR3] && s2.c.sys[CR4] == s.c.sys[CR4]
            &&& s2.c.sys[EFER] == s.c.sys[EFER]
            &&& s2.c.sys[FS_BASE] == s.c.sys[FS_BASE] && s2.c.sys[GS_BASE] == s.c.sys[GS_BASE]
        },
    }
}

/// A word that no slot overlaps is not changed by the saves.
pub proof fn save_gap(m: Mem, base: int, x: IMap<int, u64>, l: Slots, a: int)
    requires
        forall|i: int| 0 <= i < l.len() ==> apart((#[trigger] l[i]).1, 8, a, 8),
    ensures
        rd64(save_regs(m, base, x, l), base + a) == rd64(m, base + a),
    decreases l.len(),
{
    if l.len() > 0 {
        let p = l.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies apart((#[trigger] p[i]).1, 8, a, 8) by {
            assert(p[i] == l[i]);
        }
        save_gap(m, base, x, p, a);
        let last = l[l.len() - 1];
        rd64_wr64(save_regs(m, base, x, p), base + last.1, x[last.0], base + a);
    }
}

pub proof fn guest_slots_ok()
    ensures
        slots_ok(guest_slots(), VREGS_SIZE),
        slots_ok(guest_load_slots(), VREGS_SIZE),
        guest_slots().len() == 14 && guest_load_slots().len() == 15,
        forall|i: int| 0 <= i < 14 ==> #[trigger] guest_load_slots()[i] == guest_slots()[i],
        guest_load_slots()[14] == (RDI, 40int),
        forall|i: int|
            0 <= i < 14 ==> apart((#[trigger] guest_slots()[i]).1, 8, 40, 8) && apart(
                guest_slots()[i].1,
                8,
                56,
                8,
            ) && guest_slots()[i].0 != RDI,
        !in_slots(guest_load_slots(), RSP),
        forall|r: int| is_reg(r) ==> #[trigger] in_slots(guest_load_slots(), r),
{
    let l = guest_load_slots();
    assert(l[0].0 == RAX && l[1].0 == RBX && l[2].0 == RCX && l[3].0 == RDX && l[4].0 == RSI
        && l[5].0 == RBP && l[14].0 == RDI);
    assert forall|r: int| is_reg(r) implies #[trigger] in_slots(l, r) by {
        if r >= 8 {
            assert(l[r - 2].0 == r);
        }
    }
}

/// The state just before VMLAUNCH/VMRESUME, seen from the caller's state.
pub proof fn vcpu_enter_ok(s: Mach, ret: u64) -> (c: Cpu)
    requires
        vcpu_run_req(s, s.c.r[RDI]),
    ensures
        ({
            let c1 = push_regs(push(s.c, ret), host_regs());
            let c2 = setr(push(c1, c1.r[RDI]), RDX, HOST_RSP as u64);
            let c3 = Cpu { vmcs: c2.vmcs.insert(c2.r[RDX] as int, c2.r[RSP]), ..c2 };
            let c4 = push(c3, c3.r[RSI]);
            c == (Cpu { r: load_regs(c4.r, c4.mem, c4.r[RDI] as int, guest_load_slots()), ..c4 })
        }),
        c == (Cpu { r: c.r, mem: c.mem, vmcs: s.c.vmcs.insert(HOST_RSP, (s.c.r[RSP] - 64) as u64), ..s.c }),
        c.r[RSP] == s.c.r[RSP] - VSTACK,
        rd64(c.mem, s.c.r[RSP] - 72) == s.c.r[RSI],
        rd64(c.mem, s.c.r[RSP] - 64) == s.c.r[RDI],
        rd64(c.mem, s.c.r[RSP] - 8) == ret,
        forall|i: int|
            0 <= i < 6 ==> rd64(c.mem, s.c.r[RSP] - 16 - 8 * i) == s.c.r[#[trigger] host_regs()[i]],
        holds_guest(s.c.mem, s.c.r[RDI] as int, c.r),
        mem_frame(s.c.mem, c.mem, s.c.r[RSP] - VSTACK, VSTACK),
{
    let sp = s.c.r[RSP] as int;
    let regs = s.c.r[RDI] as int;
    let c0 = push(s.c, ret);
    owns_sub(s.c.mem, s.c.mem, sp - VSTACK, VSTACK, sp - 8, 8);
    wr64_ok(s.c.mem, sp - 8, ret);
    let c1 = push_regs(c0, host_regs());
    push_regs_ok(c0, host_regs());
    owns_sub(s.c.mem, c0.mem, sp - VSTACK, VSTACK, sp - 56, 48);
    rd64_frame(c0.mem, c1.mem, sp - 56, 48, sp - 8);
    let c2 = setr(push(c1, c1.r[RDI]), RDX, HOST_RSP as u64);
    owns_sub(s.c.mem, c1.mem, sp - VSTACK, VSTACK, sp - 64, 8);
    wr64_ok(c1.mem, sp - 64, regs as u64);
    let c3 = Cpu { vmcs: c2.vmcs.insert(c2.r[RDX] as int, c2.r[RSP]), ..c2 };
    let c4 = push(c3, c3.r[RSI]);
    owns_sub(s.c.mem, c2.mem, sp - VSTACK, VSTACK, sp - 72, 8);
    wr64_ok(c2.mem, sp - 72, s.c.r[RSI]);
    rd64_frame(c1.mem, c2.mem, sp - 64, 8, sp - 8);
    rd64_frame(c2.mem, c4.mem, sp - 72, 8, sp - 8);
    rd64_frame(c2.mem, c4.mem, sp - 72, 8, sp - 64);
    assert forall|i: int| 0 <= i < 6 implies rd64(c4.mem, sp - 16 - 8 * i) == s.c.r[#[trigger] host_regs()[i]] by {
        let a = sp - 16 - 8 * i;
        assert(a == c0.r[RSP] - 8 * (i + 1));
        assert(host_regs()[i] != RSP);
        rd64_frame(c1.mem, c2.mem, sp - 64, 8, a);
        rd64_frame(c2.mem, c4.mem, sp - 72, 8, a);
    }
    assert forall|j: int| !(sp - VSTACK <= j < sp) implies #[trigger] c4.mem[j] == s.c.mem[j] by {
        assert(c2.mem[j] == c1.mem[j]);
        assert(c1.mem[j] == c0.mem[j]);
        assert(c0.mem[j] == s.c.mem[j]);
    }
    guest_slots_ok();
    let l = guest_load_slots();
    load_ok(c4.r, c4.mem, regs, l, VREGS_SIZE);
    let c = Cpu { r: load_regs(c4.r, c4.mem, regs, l), ..c4 };
    assert forall|i: int| 0 <= i < l.len() implies rd64(s.c.mem, regs + (#[trigger] l[i]).1) == c.r[l[i].0] by {
        rd_eq(s.c.mem, c4.mem, regs + l[i].1, 8);
    }
    c
}

/// Popping the host registers with rsp at `sp - 56`, then `ret`.
pub proof fn host_restored(c: Cpu, s: Mach, ret: u64)
    requires
        s.c.r[RSP] >= VSTACK,
        c.r[RSP] == s.c.r[RSP] - 56,
        rd64(c.mem, s.c.r[RSP] - 8) == ret,
        forall|i: int|
            0 <= i < 6 ==> rd64(c.mem, s.c.r[RSP] - 16 - 8 * i) == s.c.r[#[trigger] host_regs()[i]],
    ensures
        ({
            let d = pop_regs(c, host_regs_rev());
            &&& same_but_r(c, d)
            &&& d.r[RSP] == s.c.r[RSP] - 8
            &&& forall|i: int| 0 <= i < 6 ==> d.r[#[trigger] host_regs()[i]] == s.c.r[host_regs()[i]]
        }),
{
    let l = host_regs_rev();
    assert(regs_ok(l));
    pop_regs_ok(c, l);
    let d = pop_regs(c, l);
    assert forall|i: int| 0 <= i < 6 implies d.r[#[trigger] host_regs()[i]] == s.c.r[host_regs()[i]] by {
        let j = 5 - i;
        assert(l[j] == host_regs()[i]);
        assert(c.r[RSP] + 8 * j == s.c.r[RSP] - 16 - 8 * i);
    }
}

pub proof fn vcpu_run_ok(s: Mach, ret: u64, x: Option<Mach>, fl: u64, s2: Mach)
    requires
        vcpu_run_req(s, s.c.r[RDI]),
        vcpu_run_asm(s, ret, x, fl, s2),
    ensures
        vcpu_run_ens(s, s.c.r[RDI], s.c.r[RSI], x, s2.c.r[RAX], s2),
        s2.rip == ret,
{
    let sp = s.c.r[RSP] as int;
    let regs = s.c.r[RDI] as int;
    let c = vcpu_enter_ok(s, ret);
    let g = s.c.rflags;
    match x {
        None => {
            let c1 = pop(pop(c, RAX), RAX);
            host_restored(c1, s, ret);
            rd_eq(s.c.mem, s2.c.mem, regs + 56, 8);
            assert(fl & !0x8D5u64 == g & !0x8D5u64 && g & 0x200 == 0 && g & 0x400 == 0 ==> fl & 0x200 == 0 && fl & 0x400 == 0) by (bit_vector);
            assert(fl & !0x8D5u64 == g & !0x8D5u64 && g & 0x4000 == 0 ==> fl & 0x4000 == 0) by (bit_vector);
        },
        Some(e) => {
            assert(is_host_field(HOST_CR0) && is_host_field(HOST_RSP));
            vm_exit_ok(s, ret, c, e, fl, s2);
        },
    }
}

/// The exit handler, given what the entry path left on the stack.
pub proof fn vm_exit_ok(s: Mach, ret: u64, c: Cpu, x: Mach, fl: u64, s2: Mach)
    requires
        vcpu_run_req(s, s.c.r[RDI]),
        c == (Cpu { r: c.r, mem: c.mem, vmcs: s.c.vmcs.insert(HOST_RSP, (s.c.r[RSP] - 64) as u64), ..s.c }),
        rd64(c.mem, s.c.r[RSP] - 64) == s.c.r[RDI],
        rd64(c.mem, s.c.r[RSP] - 8) == ret,
        forall|i: int|
            0 <= i < 6 ==> rd64(c.mem, s.c.r[RSP] - 16 - 8 * i) == s.c.r[#[trigger] host_regs()[i]],
        mem_frame(s.c.mem, c.mem, s.c.r[RSP] - VSTACK, VSTACK),
        s.c.vmcs[EXIT_CONTROLS] & LOAD_EFER != 0,
        guest_ran(c, s.launched, s.guest_mem, x),
        (s.c.r[RSI] != 0) == s.launched,
        vm_exit_asm(x, fl, s2),
    ensures
        vcpu_run_ens(s, s.c.r[RDI], s.c.r[RSI], Some(x), s2.c.r[RAX], s2),
        s2.rip == ret,
{
    let sp = s.c.r[RSP] as int;
    let regs = s.c.r[RDI] as int;
    let l = guest_slots();
    guest_slots_ok();
    let m0 = c.mem;
    assert(x.c.mem =~= m0) by {
        assert forall|a: int| m0.dom().contains(a) implies #[trigger] x.c.mem[a] == m0[a] by {
            assert(s.c.mem.dom().contains(a));
        }
    }
    let m1 = wr64(m0, sp - 64, x.c.r[RDI]);
    owns_sub(s.c.mem, m0, sp - VSTACK, VSTACK, sp - 64, 8);
    wr64_ok(m0, sp - 64, x.c.r[RDI]);
    let r1 = x.c.r.insert(RDI, regs as u64);
    let m2 = save_regs(m1, regs, r1, l);
    owns_sub(s.c.mem, m1, regs, VREGS_SIZE, regs, VREGS_SIZE);
    save_ok(m1, regs, r1, l, VREGS_SIZE);
    save_gap(m1, regs, r1, l, 56);
    rd64_frame(m1, m2, regs, VREGS_SIZE, sp - 64);
    let m3 = wr64(m2, regs + 40, x.c.r[RDI]);
    owns_sub(s.c.mem, m2, regs, VREGS_SIZE, regs + 40, 8);
    wr64_ok(m2, regs + 40, x.c.r[RDI]);
    let c1 = Cpu { r: r1, mem: m2, ..x.c };
    let c2 = pop(c1, RAX);
    let c3 = store(c2, c2.r[RDI] + 40, c2.r[RAX]);
    assert(c3.mem == m3);
    assert forall|k: int| 1 <= k <= 7 implies #[trigger] rd64(m3, sp - 8 * k) == rd64(m0, sp - 8 * k) by {
        rd64_frame(m0, m1, sp - 64, 8, sp - 8 * k);
        rd64_frame(m1, m2, regs, VREGS_SIZE, sp - 8 * k);
        rd64_frame(m2, m3, regs + 40, 8, sp - 8 * k);
    }
    assert(rd64(m3, sp - 8 * 1) == ret);
    assert forall|i: int| 0 <= i < 6 implies rd64(m3, sp - 16 - 8 * i) == s.c.r[#[trigger] host_regs()[i]] by {
        assert(sp - 16 - 8 * i == sp - 8 * (i + 2));
        assert(rd64(m3, sp - 8 * (i + 2)) == rd64(m0, sp - 8 * (i + 2)));
    }
    host_restored(c3, s, ret);
    assert(s2.c.mem == m3);
    let ll = guest_load_slots();
    assert forall|i: int| 0 <= i < ll.len() implies rd64(m3, regs + (#[trigger] ll[i]).1) == x.c.r[ll[i].0] by {
        if i < 14 {
            assert(ll[i] == l[i]);
            assert(rd64(m2, regs + l[i].1) == r1[l[i].0]);
            rd64_frame(m2, m3, regs + 40, 8, regs + l[i].1);
        }
    }
    rd64_frame(m2, m3, regs + 40, 8, regs + 56);
    rd64_frame(m0, m1, sp - 64, 8, regs + 56);
    rd_eq(s.c.mem, m0, regs + 56, 8);
    assert forall|j: int| !(sp - VSTACK <= j < sp) && !(regs <= j < regs + VREGS_SIZE) implies
        #[trigger] m3[j] == s.c.mem[j] by {
        assert(m2[j] == m1[j]);
        assert(m1[j] == m0[j]);
        assert(m0[j] == s.c.mem[j]);
    }
    assert(is_host_field(HOST_CR0) && is_host_field(HOST_CS_SELECTOR) && is_host_field(HOST_SS_SELECTOR));
    assert forall|f: int| kept_field(f) && f != HOST_RSP implies #[trigger] s2.c.vmcs[f] == s.c.vmcs[f] by {
        assert(x.c.vmcs[f] == c.vmcs[f]);
    }
    assert(fl & !0x8D5u64 == 2u64 & !0x8D5u64 ==> fl & 0x200 == 0 && fl & 0x400 == 0 && fl & 0x4000 == 0) by (bit_vector);
}

/// vcpu_run can be called again, from its contract alone: what the VMCS says
/// about the host is still right.
pub proof fn vcpu_run_again(s: Mach, regs: u64, launched: u64, x: Option<Mach>, ret: u64, s2: Mach)
    requires
        vcpu_run_req(s, regs),
        vcpu_run_ens(s, regs, launched, x, ret, s2),
    ensures
        vcpu_run_req(s2, regs),
{
    let sp = s.c.r[RSP] as int;
    owns_sub(s.c.mem, s2.c.mem, sp - VSTACK, VSTACK, sp - VSTACK, VSTACK);
    owns_sub(s.c.mem, s2.c.mem, regs as int, VREGS_SIZE, regs as int, VREGS_SIZE);
    assert(kept_field(HOST_CR0) && kept_field(EXIT_CONTROLS));
    assert forall|f: int| kept_field(f) && f != HOST_RSP implies #[trigger] s2.c.vmcs[f] == s.c.vmcs[f] by {}
    assert(is_host_field(HOST_EFER) && is_host_field(HOST_CS_SELECTOR) && is_host_field(HOST_SS_SELECTOR));
}

/// The guest resumes with the registers it exited with, unless the host
/// changed them in between.
pub proof fn guest_roundtrip(s: Mach, x: Mach, s2: Mach, b: Mach, ret: u64) -> (c: Cpu)
    requires
        vcpu_run_ens(s, s.c.r[RDI], s.c.r[RSI], Some(x), 0, s2),
        b.c.r[RDI] == s.c.r[RDI],
        b.c.mem == s2.c.mem,
        vcpu_run_req(b, b.c.r[RDI]),
    ensures
        forall|r: int| is_reg(r) ==> #[trigger] c.r[r] == x.c.r[r],
{
    let c = vcpu_enter_ok(b, ret);  // the state at VMRESUME
    guest_slots_ok();
    let l = guest_load_slots();
    assert forall|r: int| is_reg(r) implies #[trigger] c.r[r] == x.c.r[r] by {
        assert(in_slots(l, r));
        let i = choose|i: int| 0 <= i < l.len() && (#[trigger] l[i]).0 == r;
        assert(rd64(b.c.mem, b.c.r[RDI] as int + l[i].1) == c.r[l[i].0]);
    }
    c
}

pub proof fn vcpu_run_sat() -> (s: Mach)
    ensures
        vcpu_run_req(s, 0x2000),
{
    assert(2u64 & 0x200 == 0 && 2u64 & 0x400 == 0) by (bit_vector);
    assert(0x20_0000u64 & 0x20_0000 != 0) by (bit_vector);
    let vmcs = cpu0().vmcs.insert(HOST_RIP, vm_exit_handler_addr()).insert(HOST_CS_SELECTOR, KERNEL_CS).insert(
        EXIT_CONTROLS,
        LOAD_EFER,
    );
    let mem: Mem = IMap::new(|a: int| 0 <= a < 0x1_0000, |a: int| 0u8);
    Mach {
        c: Cpu { mem, vmx_on: true, vmcs_ptr: Some(0x5000), vmcs, ..setr(cpu0(), RSP, 0x9000) },
        guest_mem: ISet::new(|a: int| 0x10_0000 <= a < 0x20_0000),
        ..mach0()
    }
}

/// The guest's behaviour is the ghost result: None if the VM entry failed.
#[verifier::external_body]
pub unsafe fn vcpu_run(regs: *mut u8, launched: u64, Tracked(h): Tracked<&mut MachTok>) -> (r: (
    u64,
    Ghost<Option<Mach>>,
))
    requires
        vcpu_run_req(old(h)@, regs as usize as u64),
    ensures
        vcpu_run_ens(old(h)@, regs as usize as u64, launched, r.1@, r.0, final(h)@),
{
    unimplemented!()
}

// ============================================================ headers read by boot loaders
/// One `(size, value)` per data directive, in order.
pub type Items = Seq<(nat, nat)>;

/// Offset of item `i`.
pub open spec fn off(l: Items, i: nat) -> nat
    decreases i,
{
    if i == 0 { 0 } else { off(l, (i - 1) as nat) + l[i - 1].0 }
}

/// Memory at `a` holds the items.
pub open spec fn holds_items(m: Mem, a: int, l: Items) -> bool {
    forall|i: int| 0 <= i < l.len() ==> rd(m, a + off(l, i as nat), (#[trigger] l[i]).0) == l[i].1
}

/// A 32-bit entry point: the value the linker gave its symbol, and the
/// physical address its code is loaded at.
pub ghost struct EntrySym {
    pub linked: u64,
    pub phys: u64,
}

/// The symbol is linked at its physical address, which fits in 4 bytes.
pub open spec fn linked_at_phys(e: EntrySym) -> bool {
    e.linked == e.phys && e.phys <= u32::MAX
}

// @site src/arch/x86/boot/multiboot/mod.rs:17 level=derived name=multiboot_header
// 作用: 在 .multiboot_header 段放 12 字节的 Multiboot 1 头, 让 GRUB 和 QEMU 认出内核.
// 前提: 链接脚本把这个段放在镜像最前面, 装载器只在前 8192 字节里找, 并要求 4 字节对齐. x86_64.ld.template 满足.
// 保证: 三个字依次是魔数 0x1BADB002, flags, 校验和, 三者相加模 2^32 为 0; flags 为 0, 没有要求任何信息.
// 注意: 只有没打开 pvh_boot 特性时才编译.
// 注意: flags 为 0, 而 Rust 一侧读取内存表, 命令行, 模块等字段时不检查信息结构的 flags. 按规范, 对应位没有置位时这些字段没有定义. 已通读 multiboot/mod.rs: 它只检查 mods_count, framebuffer 地址和字符串地址是否为 0, 从不读 flags.
pub open spec fn multiboot_items() -> Items {
    seq![(4nat, 0x1BAD_B002nat), (4, 0), (4, 0xE452_4FFE)]  // .long MB_MAGIC, MB_FLAGS, MB_CHECKSUM
}

pub open spec fn multiboot_header_asm(m: Mem, a: int) -> bool {
    holds_items(m, a, multiboot_items())
}

/// `image` is where the file image starts.
pub open spec fn multiboot_header_req(image: int, a: int) -> bool {
    &&& a % 8 == 0  // .align 8
    &&& image <= a && a + 12 <= image + 8192
}

pub open spec fn multiboot_header_ens(m: Mem, image: int, a: int) -> bool {
    &&& a % 4 == 0 && image <= a && a + 12 <= image + 8192
    &&& rd(m, a, 4) == 0x1BAD_B002
    &&& rd(m, a + 4, 4) == 0
    &&& (rd(m, a, 4) + rd(m, a + 4, 4) + rd(m, a + 8, 4)) % 0x1_0000_0000 == 0
}

pub proof fn multiboot_header_ok(m: Mem, image: int, a: int)
    requires
        multiboot_header_req(image, a),
        multiboot_header_asm(m, a),
    ensures
        multiboot_header_ens(m, image, a),
{
    let l = multiboot_items();
    assert(off(multiboot_items(), 0) == 0 && off(multiboot_items(), 1) == 4 && off(
        multiboot_items(),
        2,
    ) == 8) by (compute);
    assert(l[0] == (4nat, 0x1BAD_B002nat) && l[1] == (4nat, 0nat) && l[2] == (4nat, 0xE452_4FFEnat));
}

pub proof fn multiboot_header_sat() -> (r: (int, int))
    ensures
        multiboot_header_req(r.0, r.1),
{
    (0x800_0000, 0x800_0000)
}

// @site src/arch/x86/boot/multiboot2/mod.rs:16 level=derived name=multiboot2_header
// 作用: 在 .multiboot2_header 段放 56 字节的 Multiboot 2 头, 带三个标签: 入口地址, 信息请求, 结束.
// 前提: 链接脚本把它放在镜像前部, 装载器只在前 32768 字节里找, 并要求 8 字节对齐; __multiboot_boot 链接在物理地址上, 且低于 4 GiB. x86_64.ld.template 满足.
// 保证: 魔数, 架构 (i386), 长度, 校验和四个字相加模 2^32 为 0; 长度等于整个头的大小; 每个标签从 8 的倍数处开始, 大小与内容一致; 入口地址是 __multiboot_boot 的物理地址.
// 注意: 信息请求标签是必需的, 要求内存表 (6) 和新版 ACPI RSDP (15). 按规范, 不能满足时装载器应拒绝启动, 只有 ACPI 1.0 的机器可能受影响. GRUB 的实际做法没有核对.
// 注意: 标签之间的填充字节用 pad 表示, 值不作保证.
pub open spec fn multiboot2_items(entry: u32, pad: u32) -> Items {
    seq![
        (4nat, 0xE852_50D6nat),  // .long MB2_MAGIC
        (4, 0),  // .long MB2_ARCHITECTURE
        (4, 56),  // .long MB2_HEADERLEN
        (4, 0x17AD_AEF2),  // .long MB2_CHECKSUM
        (2, 3),  // .short 3
        (2, 1),  // .short 1
        (4, 12),  // .long entry_address_tag_end - entry_address_tag_start
        (4, entry as nat),  // .long __multiboot_boot
        (4, pad as nat),  // .align 8
        (2, 1),  // .short 1
        (2, 0),  // .short 0
        (4, 16),  // .long info_request_end - info_request
        (4, 6),  // .long 6
        (4, 15),  // .long 15
        (2, 0),  // .short 0
        (2, 0),  // .short 0
        (4, 8),  // .long 8
    ]
}

pub open spec fn multiboot2_header_asm(m: Mem, a: int, e: EntrySym, pad: u32) -> bool {
    holds_items(m, a, multiboot2_items(e.linked as u32, pad))
}

pub open spec fn multiboot2_header_req(image: int, a: int, e: EntrySym) -> bool {
    &&& linked_at_phys(e)
    &&& a % 8 == 0  // .align 8
    &&& image <= a && a + 56 <= image + 32768
}

/// A tag at `a`: type, flags, size.
pub open spec fn mb2_tag(m: Mem, a: int, ty: nat, flags: nat, size: nat) -> bool {
    a % 8 == 0 && rd(m, a, 2) == ty && rd(m, a + 2, 2) == flags && rd(m, a + 4, 4) == size
}

pub open spec fn multiboot2_header_ens(m: Mem, image: int, a: int, e: EntrySym) -> bool {
    &&& a % 8 == 0 && image <= a && a + 56 <= image + 32768
    &&& rd(m, a, 4) == 0xE852_50D6 && rd(m, a + 4, 4) == 0 && rd(m, a + 8, 4) == 56
    &&& (rd(m, a, 4) + rd(m, a + 4, 4) + rd(m, a + 8, 4) + rd(m, a + 12, 4)) % 0x1_0000_0000 == 0
    &&& mb2_tag(m, a + 16, 3, 1, 12) && rd(m, a + 24, 4) == e.phys  // optional
    &&& mb2_tag(m, a + 32, 1, 0, 16) && rd(m, a + 40, 4) == 6 && rd(m, a + 44, 4) == 15  // required
    &&& mb2_tag(m, a + 48, 0, 0, 8)
}

pub proof fn multiboot2_header_ok(m: Mem, image: int, a: int, e: EntrySym, pad: u32)
    requires
        multiboot2_header_req(image, a, e),
        multiboot2_header_asm(m, a, e, pad),
    ensures
        multiboot2_header_ens(m, image, a, e),
        off(multiboot2_items(e.linked as u32, pad), 17) == 56,  // the length field is right
{
    let l = multiboot2_items(e.linked as u32, pad);
    reveal_with_fuel(off, 18);
    assert(l.len() == 17);
    assert(l[0].0 == 4 && l[1].0 == 4 && l[2].0 == 4 && l[3].0 == 4 && l[4].0 == 2 && l[5].0 == 2
        && l[6].0 == 4 && l[7].0 == 4 && l[8].0 == 4 && l[9].0 == 2 && l[10].0 == 2 && l[11].0 == 4
        && l[12].0 == 4 && l[13].0 == 4 && l[14].0 == 2 && l[15].0 == 2 && l[16].0 == 4);
}

pub proof fn multiboot2_header_sat() -> (r: (int, int, EntrySym))
    ensures
        multiboot2_header_req(r.0, r.1, r.2),
{
    (0x800_0000, 0x800_0010, EntrySym { linked: 0x800_1248, phys: 0x800_1248 })
}

// @site src/arch/x86/boot/pvh/mod.rs:30 level=derived name=pvh_note
// 作用: 在 .note.Xen 段放一条 ELF note, 告诉 QEMU, Cloud Hypervisor, Firecracker 内核的 32 位 PVH 入口在哪里.
// 前提: 这个段是 PT_NOTE 段的开头, 20 字节都在段内; __pvh_boot 链接在物理地址上, 且低于 4 GiB. x86_64.ld.template 满足.
// 保证: 从 PT_NOTE 段的起点就能读到这条 note. note 的名字是 "Xen", 名字和描述各 4 字节, 类型是 18 (XEN_ELFNOTE_PHYS32_ENTRY), 描述是 __pvh_boot 的物理地址.
// 注意: 两条前提都由链接脚本决定, 是读脚本核对的. 手边已构建的内核没有打开 pvh_boot, 它的 PT_NOTE 段是空的, 所以没有用成品核对.
// 注意: 只有打开 pvh_boot 特性时才编译. 描述只写 4 字节, 装载器须按 descsz 读取. 有的装载器固定读 8 字节, 这时后面 4 字节应为 0, 代码没有写出它们, 规约也不保证.
pub open spec fn pvh_items(entry: u32) -> Items {
    seq![
        (4nat, 4nat),  // .long pvh_note_name_end - pvh_note_name_start
        (4, 4),  // .long pvh_note_desc_end - pvh_note_desc_start
        (4, 18),  // .long XEN_ELFNOTE_PHYS32_ENTRY
        (1, 0x58),  // .asciz "Xen"
        (1, 0x65),
        (1, 0x6E),
        (1, 0),
        (4, entry as nat),  // .long __pvh_boot
    ]
}

pub open spec fn pvh_note_asm(m: Mem, a: int, e: EntrySym) -> bool {
    holds_items(m, a, pvh_items(e.linked as u32))
}

/// `seg` is the PT_NOTE segment: address and size.
pub open spec fn pvh_note_req(a: int, seg: (int, int), e: EntrySym) -> bool {
    &&& a % 4 == 0  // .align 4
    &&& seg.0 == a && seg.1 >= 20
    &&& linked_at_phys(e)
}

pub open spec fn pvh_note_ens(m: Mem, seg: (int, int), e: EntrySym) -> bool {
    let a = seg.0;
    let (namesz, descsz) = (rd(m, a, 4), rd(m, a + 4, 4));
    &&& rd(m, a + 8, 4) == 18
    &&& namesz == 4 && descsz == 4
    &&& rd(m, a + 12, 1) == 0x58 && rd(m, a + 13, 1) == 0x65 && rd(m, a + 14, 1) == 0x6E && rd(m, a + 15, 1) == 0
    // the descriptor follows the name, padded to 4 bytes
    &&& rd(m, a + 12 + (namesz + 3) / 4 * 4, descsz) == e.phys
    &&& 12 + (namesz + 3) / 4 * 4 + descsz <= seg.1
}

pub proof fn pvh_note_ok(m: Mem, a: int, seg: (int, int), e: EntrySym)
    requires
        pvh_note_req(a, seg, e),
        pvh_note_asm(m, a, e),
    ensures
        pvh_note_ens(m, seg, e),
{
    let entry = e.linked as u32;
    let l = pvh_items(entry);
    reveal_with_fuel(off, 9);
    assert(l.len() == 8);
    assert(l[0] == (4nat, 4nat) && l[1] == (4nat, 4nat) && l[2] == (4nat, 18nat) && l[3] == (1nat, 0x58nat)
        && l[4] == (1nat, 0x65nat) && l[5] == (1nat, 0x6Enat) && l[6] == (1nat, 0nat) && l[7] == (4nat, entry as nat));
}

pub proof fn pvh_note_sat() -> (r: (int, (int, int), EntrySym))
    ensures
        pvh_note_req(r.0, r.1, r.2),
{
    (0x800_0048, (0x800_0048, 20), EntrySym { linked: 0x800_1238, phys: 0x800_1238 })
}

// ============================================================ bzImage setup
pub spec const CODE32_START: nat = 0x10_0000;

pub spec const HDR_START: int = 0x1F1;

/// Values the linker supplies: __executable_size and entry_efi_handover_offset32.
pub ghost struct HdrSyms {
    pub init_size: u32,
    pub handover: u32,
}

// @site libs/linux-bzimage/setup/src/x86/mod.rs:25 level=derived name=linux_header
// 作用: 在镜像偏移 0x1F1 处放 Linux x86 启动协议 2.15 的 setup header, 供 GRUB, QEMU 和 EFI 装载器读取.
// 前提: 镜像文件从 .header 段的起点开始 (linker.ld 和 builder 保证), 所以段内偏移就是文件偏移.
// 保证: 各字段落在协议规定的偏移上: boot_flag 0xAA55 在 0x1FE, "HdrS" 在 0x202, 版本 0x20F 在 0x206, loadflags 为 LOADED_HIGH, code32_start 和 pref_address 是 0x100000, relocatable_kernel 为 0; 64 位目标的 xloadflags 是 0xB, 并给出 handover 偏移; 32 位目标这两项是 0.
// 注意: 上面的前提写成 file == sec, 即文件起点等于 .header 段的起点. 依据是读 linker.ld (.header 是第一个 PT_LOAD 段, 在 0xFF000) 和 builder 的 to_flat_binary (文件偏移 = 地址 - 0xFF000).
// 注意: 0x201 处的跳转偏移比协议规定的多 1. 协议把头的末尾定为 0x202 加这个字节, 代码写的是 hdr_end - jump_addr, 从 0x201 算起, 所以装载器算出的末尾是 0x26D, 实际是 0x26C (linux_header_jump_off_by_one). 后果是多读 1 字节.
// 注意: xloadflags 声明支持 64 位入口 (位 0), 但 entry_legacy64 只会停机. 位 1 声明可以装到 4 GiB 以上, 而内核入口只恒等映射低 4 GiB.
// 注意: syssize 为 0, builder 也不回填. 装载器须按文件大小计算保护模式代码的长度.
pub open spec fn linux_items(x64: bool, y: HdrSyms) -> Items {
    seq![
        (1nat, 7nat),  // 0x1f1 setup_sects
        (2, 1),  // 0x1f2 root_flags
        (4, 0),  // 0x1f4 syssize
        (2, 0),  // 0x1f8 ram_size
        (2, 0xFFFD),  // 0x1fa vid_mode
        (2, 0),  // 0x1fc root_dev
        (2, 0xAA55),  // 0x1fe boot_flag
        (1, 0xEB),  // 0x200 jump
        (1, 0x6B),  // 0x201 jump_addr: hdr_end - jump_addr
        (4, 0x5372_6448),  // 0x202 "HdrS"
        (2, 0x020F),  // 0x206 version
        (2, 0),  // 0x208 realmode_swtch
        (2, 0),
        (2, 0),  // 0x20c start_sys_seg
        (2, 0),
        (1, 0),  // 0x210 type_of_loader
        (1, 1),  // 0x211 loadflags
        (2, 0),  // 0x212 setup_move_size
        (4, CODE32_START),  // 0x214 code32_start
        (4, 0),  // 0x218 ramdisk_image
        (4, 0),  // 0x21c ramdisk_size
        (4, 0),  // 0x220 bootsect_kludge
        (2, 65535),  // 0x224 heap_end_ptr
        (1, 0),  // 0x226 ext_loader_ver
        (1, 0),  // 0x227 ext_loader_type
        (4, 0),  // 0x228 cmd_line_ptr
        (4, 0x7FFF_FFFF),  // 0x22c initrd_addr_max
        (4, 0x100_0000),  // 0x230 kernel_alignment
        (1, 0),  // 0x234 relocatable_kernel
        (1, 0x10),  // 0x235 min_alignment
        (2, if x64 { 0b01011 } else { 0 }),  // 0x236 xloadflags
        (4, 4095),  // 0x238 cmdline_size
        (4, 0),  // 0x23c hardware_subarch
        (8, 0),  // 0x240 hardware_subarch_data
        (4, 0),  // 0x248 payload_offset
        (4, 0),  // 0x24c payload_length
        (8, 0),  // 0x250 setup_data
        (8, CODE32_START),  // 0x258 pref_address
        (4, y.init_size as nat),  // 0x260 init_size
        (4, if x64 { y.handover as nat } else { 0 }),  // 0x264 handover_offset
        (4, 0),  // 0x268 kernel_info_offset
    ]
}

/// `sec` is the start of the .header section; `.org 0x01f1`.
pub open spec fn linux_header_asm(m: Mem, sec: int, x64: bool, y: HdrSyms) -> bool {
    holds_items(m, sec + HDR_START, linux_items(x64, y))
}

/// `file` is where the image file starts; loaders count from there.
pub open spec fn linux_header_req(file: int, sec: int) -> bool {
    file == sec
}

/// `img` is the start of the image file.
pub open spec fn linux_header_ens(m: Mem, img: int, x64: bool, y: HdrSyms) -> bool {
    &&& rd(m, img + 0x1F1, 1) == 7
    &&& rd(m, img + 0x1F4, 4) == 0
    &&& rd(m, img + 0x1FE, 2) == 0xAA55
    &&& rd(m, img + 0x200, 1) == 0xEB && rd(m, img + 0x201, 1) == 0x6B
    &&& rd(m, img + 0x202, 4) == 0x5372_6448
    &&& rd(m, img + 0x206, 2) == 0x020F
    &&& rd(m, img + 0x211, 1) == 1
    &&& rd(m, img + 0x214, 4) == CODE32_START
    &&& rd(m, img + 0x22C, 4) == 0x7FFF_FFFF
    &&& rd(m, img + 0x230, 4) == 0x100_0000
    &&& rd(m, img + 0x234, 1) == 0
    &&& rd(m, img + 0x236, 2) == if x64 { 0xBnat } else { 0 }
    &&& rd(m, img + 0x238, 4) == 4095
    &&& rd(m, img + 0x258, 8) == CODE32_START
    &&& rd(m, img + 0x260, 4) == y.init_size
    &&& rd(m, img + 0x264, 4) == if x64 { y.handover as nat } else { 0 }
    &&& rd(m, img + 0x268, 4) == 0
}

/// Item `i` sits at `o`.
pub proof fn item_at(m: Mem, a: int, l: Items, i: int, o: nat, it: (nat, nat))
    requires
        holds_items(m, a, l),
        0 <= i < l.len(),
        off(l, i as nat) == o,
        l[i] == it,
    ensures
        rd(m, a + o, it.0) == it.1,
{
}

pub proof fn linux_offsets(x64: bool, y: HdrSyms)
    ensures
        ({
            let l = linux_items(x64, y);
            &&& l.len() == 41
            &&& off(l, 0) == 0 && off(l, 2) == 3 && off(l, 6) == 13 && off(l, 7) == 15 && off(l, 8) == 16
            &&& off(l, 9) == 17 && off(l, 10) == 21 && off(l, 16) == 32 && off(l, 18) == 35
            &&& off(l, 26) == 59 && off(l, 27) == 63 && off(l, 28) == 67 && off(l, 30) == 69
            &&& off(l, 31) == 71 && off(l, 37) == 103 && off(l, 38) == 111 && off(l, 39) == 115
            &&& off(l, 40) == 119 && off(l, 41) == 123
        }),
{
    let l = linux_items(x64, y);
    reveal_with_fuel(off, 11);
    assert(l[0].0 == 1 && l[1].0 == 2 && l[2].0 == 4 && l[3].0 == 2 && l[4].0 == 2 && l[5].0 == 2
        && l[6].0 == 2 && l[7].0 == 1 && l[8].0 == 1 && l[9].0 == 4);
    assert(off(l, 10) == 21);
    assert(l[10].0 == 2 && l[11].0 == 2 && l[12].0 == 2 && l[13].0 == 2 && l[14].0 == 2 && l[15].0 == 1
        && l[16].0 == 1 && l[17].0 == 2);
    assert(off(l, 18) == 35);
    assert(l[18].0 == 4 && l[19].0 == 4 && l[20].0 == 4 && l[21].0 == 4 && l[22].0 == 2 && l[23].0 == 1
        && l[24].0 == 1 && l[25].0 == 4);
    assert(off(l, 26) == 59);
    assert(l[26].0 == 4 && l[27].0 == 4 && l[28].0 == 1 && l[29].0 == 1 && l[30].0 == 2 && l[31].0 == 4
        && l[32].0 == 4 && l[33].0 == 8);
    assert(off(l, 34) == 87);
    assert(l[34].0 == 4 && l[35].0 == 4 && l[36].0 == 8 && l[37].0 == 8 && l[38].0 == 4 && l[39].0 == 4
        && l[40].0 == 4);
}

pub proof fn linux_header_ok(m: Mem, file: int, sec: int, x64: bool, y: HdrSyms)
    requires
        linux_header_req(file, sec),
        linux_header_asm(m, sec, x64, y),
    ensures
        linux_header_ens(m, file, x64, y),
{
    let l = linux_items(x64, y);
    let a = sec + HDR_START;
    linux_offsets(x64, y);
    item_at(m, a, l, 0, 0, (1, 7));
    item_at(m, a, l, 2, 3, (4, 0));
    item_at(m, a, l, 6, 13, (2, 0xAA55));
    item_at(m, a, l, 7, 15, (1, 0xEB));
    item_at(m, a, l, 8, 16, (1, 0x6B));
    item_at(m, a, l, 9, 17, (4, 0x5372_6448));
    item_at(m, a, l, 10, 21, (2, 0x020F));
    item_at(m, a, l, 16, 32, (1, 1));
    item_at(m, a, l, 18, 35, (4, CODE32_START));
    item_at(m, a, l, 26, 59, (4, 0x7FFF_FFFF));
    item_at(m, a, l, 27, 63, (4, 0x100_0000));
    item_at(m, a, l, 28, 67, (1, 0));
    item_at(m, a, l, 30, 69, (2, if x64 { 0b01011 } else { 0 }));
    item_at(m, a, l, 31, 71, (4, 4095));
    item_at(m, a, l, 37, 103, (8, CODE32_START));
    item_at(m, a, l, 38, 111, (4, y.init_size as nat));
    item_at(m, a, l, 39, 115, (4, if x64 { y.handover as nat } else { 0 }));
    item_at(m, a, l, 40, 119, (4, 0));
}

/// `hdr_end - jump_addr` is what the directive computes, but the protocol
/// counts from 0x202, so it announces an end one byte past the real one.
pub proof fn linux_header_jump_off_by_one(m: Mem, img: int, x64: bool, y: HdrSyms)
    requires
        linux_header_asm(m, img, x64, y),
    ensures
        ({
            let hdr_end = HDR_START + off(linux_items(x64, y), 41);
            &&& hdr_end == 0x26C
            &&& rd(m, img + 0x201, 1) == hdr_end - 0x201
            &&& 0x202 + rd(m, img + 0x201, 1) == hdr_end + 1
        }),
{
    linux_offsets(x64, y);
    linux_header_ok(m, img, img, x64, y);
}

pub proof fn linux_header_sat() -> (r: (int, int))
    ensures
        linux_header_req(r.0, r.1),
{
    (0xF_F000, 0xF_F000)
}

// @site libs/linux-bzimage/setup/src/x86/mod.rs:42 level=derived name=payload
// 作用: 用 .incbin 把编码后的内核镜像原样放进 .payload 段.
// 前提: 链接脚本在这个段的两端定义 __payload_start 和 __payload_end, 段里没有别的内容.
// 保证: 从 __payload_start 到 __payload_end 的字节就是 PAYLOAD_FILE 的内容, 长度相同. payload() 返回的切片因此等于该文件.
// 注意: 文件内容由构建过程决定, 规约不涉及. 单独编译 setup 时 PAYLOAD_FILE 默认是 /dev/null, 长度为 0, 这样的镜像启动后会在 load_elf 里 panic.
// 注意: legacy32 路径不解码, 直接把它当作 ELF. osdk 允许为 legacy 启动选择 gzip 或 zlib 编码, 选了就会 panic.
pub open spec fn payload_asm(m: Mem, start: int, file: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < file.len() ==> #[trigger] m[start + i] == file[i]  // .incbin PAYLOAD_FILE
}

pub open spec fn payload_req(start: int, end: int, file: Seq<u8>) -> bool {
    end == start + file.len()
}

/// The slice that `payload()` builds from the two symbols.
pub open spec fn payload_ens(m: Mem, start: int, end: int, file: Seq<u8>) -> bool {
    Seq::new((end - start) as nat, |i: int| m[start + i]) == file
}

pub proof fn payload_ok(m: Mem, start: int, end: int, file: Seq<u8>)
    requires
        payload_req(start, end, file),
        payload_asm(m, start, file),
    ensures
        payload_ens(m, start, end, file),
{
    assert(Seq::new((end - start) as nat, |i: int| m[start + i]) =~= file);
}

pub proof fn payload_sat() -> (r: (int, int, Seq<u8>))
    ensures
        payload_req(r.0, r.1, r.2),
{
    (0x10_5000, 0x10_5004, seq![0x7Fu8, 0x45, 0x4C, 0x46])
}

/// 64-bit wrapping addition.
pub open spec fn wadd(a: u64, b: u64) -> u64 {
    ((a + b) % 0x1_0000_0000_0000_0000) as u64
}

pub spec const RELA_SIZE: int = 24;  // sizeof(Elf64_Rela): r_offset, r_info, r_addend

/// Where relocation `i` of the table at `start` writes.
pub open spec fn rela_target(m: Mem, start: int, load: u64, i: int) -> int {
    wadd(rd64(m, start + RELA_SIZE * i), load) as int
}

pub open spec fn rela_type(m: Mem, start: int, i: int) -> nat {
    rd(m, start + RELA_SIZE * i + 8, 4)
}

/// Memory after the first `n` rounds of reloc_iter.
pub open spec fn reloc_iter(m: Mem, start: int, load: u64, n: nat) -> Mem
    decreases n,
{
    if n == 0 {
        m
    } else {
        let m1 = reloc_iter(m, start, load, (n - 1) as nat);
        let a = start + RELA_SIZE * (n - 1);
        let v = wadd(rd64(m1, a + 16), load);  // mov r9, [rax + 16]; add r9, rcx
        wr64(m1, wadd(rd64(m1, a), load) as int, v)  // mov r8, [rax]; mov [r8 + rcx], r9
    }
}

/// Every round before the `n`-th saw R_X86_64_RELATIVE.
pub open spec fn reloc_types_ok(m: Mem, start: int, load: u64, n: nat) -> bool {
    forall|i: int|
        0 <= i < n ==> #[trigger] rela_type(reloc_iter(m, start, load, i as nat), start, i) == 8
}

/// Link-time and load-time addresses used by setup.S.
pub ghost struct EfiSyms {
    pub base: u64,  // entry_legacy32 as loaded
    pub rela_start: u64,
    pub rela_end: u64,
    pub main: u64,  // main_efi_common64
}

/// `lea rcx, [rip + entry_legacy32]; sub rcx, CODE32_START`, wrapping.
pub open spec fn load_offset(y: EfiSyms) -> u64 {
    wadd(y.base, 0xFFFF_FFFF_FFF0_0000)
}

/// Rounds of the loop: none if `rax >= rbx` at first, else until it is.
pub open spec fn n_rela(y: EfiSyms) -> nat {
    if y.rela_start >= y.rela_end {
        0
    } else {
        ((y.rela_end - y.rela_start + RELA_SIZE - 1) / RELA_SIZE) as nat
    }
}

// @site libs/linux-bzimage/setup/src/x86/amd64_efi/mod.rs:13 level=derived name=efi_setup
// 作用: 64 位 EFI 启动的入口. PE 入口把 Microsoft 约定的参数 (rcx, rdx) 换成 SysV 约定 (rdi, rsi, rdx = 0), handover 入口直接使用已有的参数. 然后按装载偏移重定位自己, 调用 main_efi_common64.
// 前提: 固件用 call 进入, 所以 rsp + 8 是 16 的倍数; 栈顶 8 字节可写. .rela 段从 __rela_start 到 __rela_end, 长度是 24 的倍数; 每项写入的 8 字节在镜像内, 互不重叠, 也不与 .rela 段和栈顶重叠.
// 保证: 到达 main_efi_common64 时 rdi, rsi, rdx 是三个参数, 栈按 ABI 对齐, 栈顶是返回地址; 每一项重定位的目标都等于 addend 加装载偏移; 其他内存不变.
// 注意: 类型不是 R_X86_64_RELATIVE (8) 时停机, 规约只描述到达的情形. builder 在构建时已检查类型.
// 注意: 返回地址覆盖了固件压入的返回地址, 所以这个入口不能返回. 两个旧入口 entry_legacy32 和 entry_legacy64 只会停机.
// 注意: handover 入口假定装载器按 SysV 约定传参. 内核的启动协议文档只给出函数签名, 没有说明调用约定. DF = 0 由固件的调用约定保证, 代码没有 cld.
/// `pe` selects the entry point, `ret` is the return address of the call.
pub open spec fn efi_setup_asm(s: Mach, y: EfiSyms, pe: bool, ret: u64, s2: Mach) -> bool {
    let n = n_rela(y);
    let start = y.rela_start as int;
    let load = load_offset(y);
    let m = reloc_iter(s.c.mem, start, load, n);
    let sp = (s.c.r[RSP] + 8) as u64;  // add rsp, 8
    let c = push(setr(Cpu { mem: m, ..s.c }, RSP, sp), ret);  // call main_efi_common64
    &&& reloc_types_ok(s.c.mem, start, load, n)  // cmp r8d, 8; jne halt
    &&& s2.c.r[RDI] == if pe { s.c.r[RCX] } else { s.c.r[RDI] }  // mov rdi, rcx
    &&& s2.c.r[RSI] == if pe { s.c.r[RDX] } else { s.c.r[RSI] }  // mov rsi, rdx
    &&& s2.c.r[RDX] == if pe { 0 } else { s.c.r[RDX] }  // xor rdx, rdx
    &&& s2.c.r[RSP] == c.r[RSP]
    &&& only_regs(s.c.r, s2.c.r, iset![RDI, RSI, RDX, RSP, RAX, RBX, RCX, 8int, 9])
    &&& flags_ok(s2.c.rflags, s.c.rflags)
    &&& s2 == (Mach {
        c: Cpu { r: s2.c.r, rflags: s2.c.rflags, mem: c.mem, ..s.c },
        rip: y.main,
        ..s
    })
}

pub open spec fn relocs_ok(m: Mem, start: int, load: u64, n: nat) -> bool {
    &&& forall|i: int|
        0 <= i < n ==> {
            let t = #[trigger] rela_target(m, start, load, i);
            &&& owns(m, t, 8)
            &&& apart(t, 8, start, RELA_SIZE * n)
        }
    &&& forall|i: int, j: int|
        0 <= i < j < n ==> apart(
            #[trigger] rela_target(m, start, load, i),
            8,
            #[trigger] rela_target(m, start, load, j),
            8,
        )
}

pub open spec fn efi_setup_req(s: Mach, y: EfiSyms) -> bool {
    let (m, sp) = (s.c.mem, s.c.r[RSP] as int);
    &&& (sp + 8) % 16 == 0
    &&& sp + 8 <= u64::MAX
    &&& owns(m, sp, 8)
    &&& y.rela_start <= y.rela_end && (y.rela_end - y.rela_start) % RELA_SIZE == 0
    &&& relocs_ok(m, y.rela_start as int, load_offset(y), n_rela(y))
    &&& forall|i: int|
        0 <= i < n_rela(y) ==> apart(
            #[trigger] rela_target(m, y.rela_start as int, load_offset(y), i),
            8,
            sp,
            8,
        )
}

pub open spec fn efi_setup_ens(s: Mach, y: EfiSyms, args: (u64, u64, u64), ret: u64, s2: Mach) -> bool {
    let (m, start, load, sp) = (s.c.mem, y.rela_start as int, load_offset(y), s.c.r[RSP] as int);
    &&& s2.rip == y.main
    &&& (s2.c.r[RDI], s2.c.r[RSI], s2.c.r[RDX]) == args
    &&& s2.c.r[RSP] == sp && rd64(s2.c.mem, sp) == ret
    &&& forall|i: int|
        0 <= i < n_rela(y) ==> rd64(s2.c.mem, #[trigger] rela_target(m, start, load, i)) == wadd(
            rd64(m, start + RELA_SIZE * i + 16),
            load,
        )
    &&& s2.c.mem.dom() == m.dom()
    &&& forall|b: int|
        !(sp <= b < sp + 8) && !in_reloc(m, start, load, n_rela(y), b) ==> #[trigger] s2.c.mem[b] == m[b]
    &&& s2 == (Mach { c: Cpu { r: s2.c.r, mem: s2.c.mem, rflags: s2.c.rflags, ..s.c }, rip: s2.rip, ..s })
    &&& flags_ok(s2.c.rflags, s.c.rflags)
    &&& only_regs(s.c.r, s2.c.r, iset![RDI, RSI, RDX, RAX, RBX, RCX, 8int, 9])
}

/// Byte `b` belongs to one of the first `n` relocation targets.
pub open spec fn in_reloc(m: Mem, start: int, load: u64, n: nat, b: int) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] rela_target(m, start, load, i) <= b < rela_target(m, start, load, i) + 8
}

pub proof fn reloc_ok(m: Mem, start: int, load: u64, n: nat, k: nat)
    requires
        relocs_ok(m, start, load, n),
        k <= n,
    ensures
        ({
            let m2 = reloc_iter(m, start, load, k);
            &&& m2.dom() =~= m.dom()
            &&& forall|b: int| !in_reloc(m, start, load, k, b) ==> #[trigger] m2[b] == m[b]
            &&& forall|i: int|
                0 <= i < k ==> rd64(m2, #[trigger] rela_target(m, start, load, i)) == wadd(
                    rd64(m, start + RELA_SIZE * i + 16),
                    load,
                )
        }),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        reloc_ok(m, start, load, n, j);
        let m1 = reloc_iter(m, start, load, j);
        let m2 = reloc_iter(m, start, load, k);
        let a = start + RELA_SIZE * j;
        assert forall|b: int| start <= b < start + RELA_SIZE * n implies #[trigger] m1[b] == m[b] by {
            assert(!in_reloc(m, start, load, j, b));
        }
        rd_eq(m, m1, a, 8);
        rd_eq(m, m1, a + 16, 8);
        let t = rela_target(m, start, load, j as int);
        let v = wadd(rd64(m, a + 16), load);
        assert(m2 == wr64(m1, t, v));
        owns_sub(m, m1, t, 8, t, 8);
        wr64_ok(m1, t, v);
        assert forall|b: int| !in_reloc(m, start, load, k, b) implies #[trigger] m2[b] == m[b] by {
            assert(!(t <= b < t + 8));
            if in_reloc(m, start, load, j, b) {
                let i = choose|i: int| 0 <= i < j && #[trigger] rela_target(m, start, load, i) <= b
                    < rela_target(m, start, load, i) + 8;
                assert(in_reloc(m, start, load, k, b));
            }
            assert(m1[b] == m[b]);
        }
        assert forall|i: int| 0 <= i < k implies rd64(m2, #[trigger] rela_target(m, start, load, i))
            == wadd(rd64(m, start + RELA_SIZE * i + 16), load) by {
            if i < j {
                rd64_frame(m1, m2, t, 8, rela_target(m, start, load, i));
            }
        }
    }
}

pub proof fn efi_setup_ok(s: Mach, y: EfiSyms, pe: bool, ret: u64, s2: Mach)
    requires
        efi_setup_req(s, y),
        efi_setup_asm(s, y, pe, ret, s2),
    ensures
        efi_setup_ens(
            s,
            y,
            if pe { (s.c.r[RCX], s.c.r[RDX], 0) } else { (s.c.r[RDI], s.c.r[RSI], s.c.r[RDX]) },
            ret,
            s2,
        ),
{
    let (m, start, load, n, sp) = (
        s.c.mem,
        y.rela_start as int,
        load_offset(y),
        n_rela(y),
        s.c.r[RSP] as int,
    );
    reloc_ok(m, start, load, n, n);
    let m1 = reloc_iter(m, start, load, n);
    owns_sub(m, m1, sp, 8, sp, 8);
    wr64_ok(m1, sp, ret);
    assert(s2.c.mem == wr64(m1, sp, ret));
    assert forall|i: int| 0 <= i < n implies rd64(s2.c.mem, #[trigger] rela_target(m, start, load, i))
        == wadd(rd64(m, start + RELA_SIZE * i + 16), load) by {
        rd64_frame(m1, s2.c.mem, sp, 8, rela_target(m, start, load, i));
    }
    assert forall|b: int| !(sp <= b < sp + 8) && !in_reloc(m, start, load, n, b) implies
        #[trigger] s2.c.mem[b] == m[b] by {
        assert(m1[b] == m[b]);
    }
}

pub proof fn efi_setup_sat() -> (r: (Mach, EfiSyms))
    ensures
        efi_setup_req(r.0, r.1),
        n_rela(r.1) == 1,
{
    let y = EfiSyms { base: 0x20_0000, rela_start: 0x30_0000, rela_end: 0x30_0018, main: 0x20_1000 };
    let s = Mach { c: setr(cpu0(), RSP, 0x9008), ..mach0() };
    reveal_with_fuel(rd, 9);
    assert(rd64(s.c.mem, 0x30_0000int) == 0);
    assert(rela_target(s.c.mem, 0x30_0000, load_offset(y), 0) == 0x10_0000);
    (s, y)
}

// ---- the kernel image, as the setup code or another loader leaves it ----

/// PT_LOAD segments: physical address, and the bytes there after loading.
pub type Segs = Seq<(int, Seq<u8>)>;

pub open spec fn image_loaded(m: Mem, l: Segs) -> bool {
    forall|i: int, j: int|
        0 <= i < l.len() && 0 <= j < l[i].1.len() ==> m.dom().contains(l[i].0 + j) && m[l[i].0 + j]
            == #[trigger] l[i].1[j]
}

/// One segment holds all of `[a, a + n)`.
pub open spec fn segs_cover(l: Segs, a: int, n: int) -> bool {
    exists|i: int| 0 <= i < l.len() && (#[trigger] l[i]).0 <= a && a + n <= l[i].0 + l[i].1.len()
}

/// So a loaded image gives the boot code its memory.
pub proof fn image_owns(m: Mem, l: Segs, a: int, n: int, b: int, k: int)
    requires
        image_loaded(m, l),
        segs_cover(l, a, n),
        a <= b && b + k <= a + n,
    ensures
        owns(m, b, k),
{
    let i = choose|i: int| 0 <= i < l.len() && (#[trigger] l[i]).0 <= a && a + n <= l[i].0 + l[i].1.len();
    assert forall|x: int| b <= x < b + k implies #[trigger] m.dom().contains(x) by {
        let j = x - l[i].0;
        assert(m[l[i].0 + j] == l[i].1[j]);
        assert(l[i].0 + j == x);
    }
}

/// The kernel ELF file, with the physical addresses of its entry points.
pub ghost struct KImage {
    pub segs: Segs,
    pub boot: int,  // start of .bsp_boot
    pub boot_end: int,  // end of .bsp_boot.stack, boot_stack_top
    pub linux32: u64,  // __linux32_boot
    pub linux64: u64,  // __linux64_boot
    pub pvh: u64,  // __pvh_boot
    pub multiboot: u64,  // __multiboot_boot
}

/// What x86_64.ld.template and the `.org` directives fix.
pub open spec fn kimage_ok(k: KImage) -> bool {
    &&& k.linux32 == 0x800_1000 && k.linux64 == 0x800_1200
    &&& 0 <= k.boot <= k.linux32 && k.linux64 < k.boot_end <= 0x8000_0000
    &&& k.boot <= k.pvh < k.boot_end && k.boot <= k.multiboot < k.boot_end
    // .bsp_boot and .bsp_boot.stack are one PT_LOAD segment
    &&& segs_cover(k.segs, k.boot, k.boot_end - k.boot)
}

/// An instance for the `_sat` lemmas: the boot segment as it is in `m`, at
/// the addresses of a real build.
pub open spec fn kimage0(m: Mem) -> KImage {
    KImage {
        segs: seq![(0x800_1000int, Seq::new(0x4_9000, |j: int| m[0x800_1000 + j]))],
        boot: 0x800_1000,
        boot_end: 0x804_A000,
        linux32: 0x800_1000,
        linux64: 0x800_1200,
        pvh: 0x800_1238,
        multiboot: 0x800_1248,
    }
}

pub proof fn kimage0_loaded(m: Mem)
    requires
        owns(m, 0x800_1000, 0x4_9000),
    ensures
        image_loaded(m, kimage0(m).segs),
        kimage_ok(kimage0(m)),
{
    let l = kimage0(m).segs;
    assert(l[0].0 == 0x800_1000 && l[0].1.len() == 0x4_9000);
    assert(segs_cover(l, 0x800_1000, 0x4_9000));
}

// @site libs/linux-bzimage/setup/src/x86/amd64_efi/mod.rs:19 level=derived name=enter_kernel64
// 作用: 把 boot_params 的地址放进 rsi, 跳到内核的 Linux 64 位入口 (0x8001200).
// 前提: 编译器分给 entrypoint 的寄存器不是 rsi. 这个前提调用者控制不了, 见注意.
// 前提: 内核镜像的各个段已装到规定的物理地址 (image_loaded); 当前页表恒等映射启动段和启动栈, 可读可写可执行; boot_params 在低 4 GiB 内 (内核入口只恒等映射这一段).
// 前提: 已在 64 位模式, CR4.LA57 = 0. 内核入口需要这两条, 自己不检查.
// 保证: 到达入口时 rsi = boot_params, rax = 入口地址, 其他寄存器, rflags 和内存不变, 镜像仍在原处. 内核入口的前提随之成立 (setup_to_bsp), boot_params 就是 __linux_boot 的参数 (linux_params_arrive).
// 注意: 代码没有关中断, 不保证到达入口时 IF = 0. 内核的 64 位入口开头就是 cli 和 cld, 所以不依赖它. 若这期间来了中断, 固件的处理程序会改写 rsp 下方的内存, "内存不变"不包括这种情形.
// 注意: setup 也不检查 LA57. 固件若以 5 级分页启动, 这条前提不成立. 这是读代码得出的.
// 注意: 缺陷. 代码先写 rsi 再读 {0}, 却没有声明 rsi 被改写. 编译器把 entrypoint 分到 rsi 时, 会跳到 boot_params 的地址去执行 (enter_kernel64_bad).
// 注意: 镜像的内容是参数 (KImage), 不是从 ELF 文件算出来的. 装入由 loader.rs 的 load_elf 完成, 它没有规约.
// 注意: "可执行"没有保证. 内核装在 LOADER_DATA 类型的内存里, 而 builder 生成的 PE 头声明了 NX_COMPAT (pe_header.rs 的 dll_flags = 0x100). 按这个声明, 固件可以把这类内存设为不可执行, 这时跳转会缺页. setup 没有改内存属性. 这是读代码得出的, 没有在这样的固件上试过.
// 注意: PE 入口用 AnyPages 分配 boot_params, 没有限制在 4 GiB 以下. 前提中的这一条目前没有保证.
/// `e` and `b` are the registers the compiler picked for {0} and {1}.
pub open spec fn enter_kernel64_asm(s: Mach, e: int, b: int, s2: Mach) -> bool {
    let c = setr(s.c, RSI, s.c.r[b]);  // mov rsi, {1}
    let c = setr(c, RAX, c.r[e]);  // mov rax, {0}
    s2 == (Mach { c, rip: c.r[RAX], ..s })  // jmp rax
}

pub open spec fn enter_kernel64_req(s: Mach, e: int, b: int, k: KImage) -> bool {
    &&& is_reg(e) && is_reg(b) && e != b
    &&& e != RSI  // not enforced by the asm! operands
    &&& s.c.r[b] < 0x1_0000_0000
    &&& s.c.r[e] == k.linux64
    &&& kimage_ok(k) && image_loaded(s.c.mem, k.segs)
    &&& covers(s.id, k.boot, k.boot_end - k.boot)
    // what the 64-bit entry needs and does not check
    &&& s.c.sys[CR0] & 1 == 1 && s.c.sys[CR0] & 0x8000_0000 != 0 && s.c.sys[CR4] & 0x20 != 0
    &&& s.c.sys[EFER] & 0x500 == 0x500 && s.c.sys[CR4] & 0x1000 == 0  // LA57
}

pub open spec fn enter_kernel64_ens(s: Mach, entry: u64, params: u64, k: KImage, s2: Mach) -> bool {
    &&& s2.rip == entry && entry == k.linux64
    &&& image_loaded(s2.c.mem, k.segs)
    &&& covers(s2.id, k.boot, k.boot_end - k.boot)
    &&& s2.c.r[RSI] == params && params < 0x1_0000_0000
    &&& s2 == (Mach { c: Cpu { r: s2.c.r, ..s.c }, rip: s2.rip, ..s })
    &&& only_regs(s.c.r, s2.c.r, iset![RSI, RAX])
}

pub proof fn enter_kernel64_ok(s: Mach, e: int, b: int, k: KImage, s2: Mach)
    requires
        enter_kernel64_req(s, e, b, k),
        enter_kernel64_asm(s, e, b, s2),
    ensures
        enter_kernel64_ens(s, s.c.r[e], s.c.r[b], k, s2),
{
}

/// With `entrypoint` in rsi the jump goes to the boot parameters.
pub proof fn enter_kernel64_bad(s: Mach, b: int, s2: Mach)
    requires
        is_reg(b),
        enter_kernel64_asm(s, RSI, b, s2),
    ensures
        s2.rip == s.c.r[b],
{
}

pub proof fn enter_kernel64_sat() -> (s: Mach)
    ensures
        enter_kernel64_req(s, RCX, RDX, kimage0(s.c.mem)),
{
    kimage0_loaded(cpu0().mem);
    assert(0x8000_0001u64 & 1 == 1 && 0x8000_0001u64 & 0x8000_0000 != 0 && 0x20u64 & 0x20 != 0 && 0x20u64 & 0x1000 == 0
        && 0x500u64 & 0x500 == 0x500) by (bit_vector);
    let sys = cpu0().sys.insert(CR0, 0x8000_0001).insert(CR4, 0x20).insert(EFER, 0x500);
    Mach { c: Cpu { sys, ..setr(setr(cpu0(), RCX, 0x800_1200), RDX, 0x9_0000) }, ..mach0() }
}

// @site libs/linux-bzimage/setup/src/x86/legacy_i386/mod.rs:10 level=derived name=legacy32_setup
// 作用: 32 位 Linux 启动协议的入口. 借用 boot_params 里的 4 字节当栈, 取得自己的运行地址, 与链接地址不符就停机. 然后换成自己的栈和 GDT, 以 cdecl 约定调用 main_legacy32(boot_params).
// 前提: 32 位保护模式, 分页关闭, 段是平坦的, 中断已关, DF = 0; esi 是 boot_params 的地址, 其中偏移 0x1E4 处的 scratch 字段可写; 镜像内的启动栈可写.
// 保证: 到达 main_legacy32 时镜像就在链接地址上; esp 是栈顶减 8, [esp] 是返回地址, [esp + 4] 是 boot_params; GDTR 指向自己的 GDT, CS = 8, 段仍是平坦的, 装入 ds, es, fs, gs 的选择子 (ax) 是 16.
// 保证: 除 scratch 字段和启动栈最上面 8 字节外, 内存不变.
// 注意: 装载地址不对时停机, 规约只描述到达的情形.
// 注意: "段是平坦的"用幽灵状态 Mach.flat 表示. 转写只在 flat 为真时才描述内存访问, 因为偏移这时才等于线性地址. 新 GDT 的三个描述符作为参数 gdt_words 给出, 前提要求它们就是 setup.S 里的常量.
// 注意: SS 没有重新装入, 仍是装载器的选择子, 靠段描述符缓存工作. 新 GDT 只有 3 项, 之后任何重新装入 SS 的操作都会出错. ds, es, fs, gs 本身没有建模, 规约只说装入时 ax 的值.
// 注意: CPU 装入段寄存器时会把 GDT 中描述符的访问位置 1, 所以 GDT 的 24 字节不算在调用者的内存里.
// 注意: 没有 cld, 也没有 cli. IF = 0 是 32 位启动协议规定的. DF = 0 不在协议里, 是这里额外的假设, 而 main_legacy32 的调用约定需要它.
// 注意: main_legacy32 入口处栈只保证 8 字节对齐, i386 的目标只假定 4 字节.
pub ghost struct Legacy32Syms {
    pub load_address: u32,  // as linked
    pub gdt_loaded: u32,
    pub gdtr: u32,
    pub gdt: u32,
    pub gdt_words: Seq<u64>,  // the descriptors there, before the CPU sets Accessed
    pub stack_top: u32,
    pub main: u32,
}

/// A present 32-bit code or data descriptor with base 0 and limit 4 GiB.
pub open spec fn flat_desc(d: u64) -> bool {
    d & 0xFFEF_90FF_FFFF_FFFF == 0x00CF_9000_0000_FFFF
}

/// Registers hold zero-extended 32-bit values. `at` is where load_address
/// really is, `ret` the address after the last call, `fl` the final EFLAGS.
pub open spec fn legacy32_setup_asm(s: Mach, y: Legacy32Syms, at: u32, ret: u32, fl: u64, s2: Mach) -> bool {
    let esi = s.c.r[RSI];
    let m = wr(s.c.mem, esi + 0x1E8 - 4, 4, at as nat);  // lea esp, [esi + 0x1e8]; call load_address
    let eax = rd(m, esi + 0x1E8 - 4, 4);  // pop eax
    let top = y.stack_top as int;  // mov esp, offset __stack_top
    let m = wr(m, top - 4, 4, 8);  // push 8
    let m = wr(m, top - 8, 4, y.gdt_loaded as nat);  // mov eax, offset gdt_loaded; push eax
    let gdt = rd(m, y.gdtr + 2, 4);  // lgdt [gdtr]
    let (eip, cs) = (rd(m, top - 8, 4), rd(m, top - 4, 4));  // retf
    let ax = (y.gdt_loaded as u64 & !0xFFFFu64) | 16;  // mov ax, 16; mov ds, ax ...
    let m = wr(m, top - 4, 4, esi as nat);  // push esi
    let m = wr(m, top - 8, 4, ret as nat);  // call main_legacy32
    s.flat ==> {
    &&& eax == y.load_address  // cmp eax, offset load_address; jne halt
    &&& eip == y.gdt_loaded
    &&& flags_ok(fl, s.c.rflags)
    &&& s2 == (Mach {
        c: Cpu {
            mem: m,
            rflags: fl,
            r: s.c.r.insert(RAX, ax).insert(RSP, (top - 8) as u64),
            ..s.c
        },
        rip: y.main as u64,
        cs: cs as u64,
        gdt: gdt as u64,
        flat: flat_desc(y.gdt_words[1]) && flat_desc(y.gdt_words[2]),  // cs, then ds and es; ss is kept
        ..s
    })
    }
}

pub open spec fn legacy32_setup_req(s: Mach, y: Legacy32Syms) -> bool {
    let (scratch, top) = (s.c.r[RSI] + 0x1E4, y.stack_top as int);
    &&& s.flat
    &&& scratch + 4 <= 0x1_0000_0000
    &&& s.c.sys[CR0] & 1 == 1 && s.c.sys[CR0] & 0x8000_0000 == 0  // PE, not PG
    &&& s.c.rflags & IF == 0  // boot protocol
    &&& s.c.rflags & DF == 0  // extra: the protocol does not say so
    &&& top >= 8 && top % 8 == 0
    &&& owns(s.c.mem, scratch, 4) && owns(s.c.mem, top - 8, 8)
    &&& apart(scratch, 4, top - 8, 8)
    &&& not_owned(s.c.mem, y.gdt as int, 24)  // the CPU sets Accessed bits there
    // gdtr and gdt in setup.S
    &&& owns(s.c.mem, y.gdtr as int, 6)
    &&& rd(s.c.mem, y.gdtr as int, 2) == 23 && rd(s.c.mem, y.gdtr + 2, 4) == y.gdt
    &&& apart(y.gdtr as int, 6, scratch, 4) && apart(y.gdtr as int, 6, top - 8, 8)
    &&& y.gdt_words == seq![0u64, 0x00CF_9A00_0000_FFFF, 0x00CF_9200_0000_FFFF]
}

pub open spec fn legacy32_setup_ens(s: Mach, y: Legacy32Syms, at: u32, ret: u32, s2: Mach) -> bool {
    let (scratch, top) = (s.c.r[RSI] + 0x1E4, y.stack_top as int);
    &&& at == y.load_address
    &&& s2.rip == y.main && s2.cs == 8 && s2.gdt == y.gdt && s2.flat
    &&& s2.c.r[RSP] == top - 8
    &&& rd(s2.c.mem, top - 8, 4) == ret
    &&& rd(s2.c.mem, top - 4, 4) == s.c.r[RSI]
    &&& s2.c.rflags & IF == 0 && s2.c.rflags & DF == 0
    &&& mem_frame2(s.c.mem, s2.c.mem, scratch, 4, top - 8, 8)
    &&& s2 == (Mach {
        c: Cpu { r: s2.c.r, mem: s2.c.mem, rflags: s2.c.rflags, ..s.c },
        rip: s2.rip,
        cs: s2.cs,
        gdt: s2.gdt,
        ..s
    })
    &&& s2.c.r[RAX] & 0xFFFF == 16  // the selector loaded into ds, es, fs, gs: entry 2 of the GDT
    &&& only_regs(s.c.r, s2.c.r, iset![RAX, RSP])
}

pub proof fn legacy32_setup_ok(s: Mach, y: Legacy32Syms, at: u32, ret: u32, fl: u64, s2: Mach)
    requires
        legacy32_setup_req(s, y),
        legacy32_setup_asm(s, y, at, ret, fl, s2),
    ensures
        legacy32_setup_ens(s, y, at, ret, s2),
{
    let (scratch, top, esi) = (s.c.r[RSI] + 0x1E4, y.stack_top as int, s.c.r[RSI]);
    let m0 = s.c.mem;
    pow256_values();
    let m1 = wr(m0, scratch, 4, at as nat);
    wr_at(m0, scratch, 4, at as nat);
    rd_wr_same(m0, scratch, 4, at as nat);
    owns_sub(m0, m1, top - 8, 8, top - 4, 4);
    let m2 = wr(m1, top - 4, 4, 8);
    wr_at(m1, top - 4, 4, 8);
    rd_wr_same(m1, top - 4, 4, 8);
    owns_sub(m0, m2, top - 8, 8, top - 8, 4);
    let m3 = wr(m2, top - 8, 4, y.gdt_loaded as nat);
    wr_at(m2, top - 8, 4, y.gdt_loaded as nat);
    rd_wr_other(m2, top - 8, 4, y.gdt_loaded as nat, top - 4, 4);
    assert forall|b: int| y.gdtr <= b < y.gdtr + 6 implies #[trigger] m3[b] == m0[b] by {
        assert(m3[b] == m2[b] && m2[b] == m1[b] && m1[b] == m0[b]);
    }
    rd_eq(m0, m3, y.gdtr + 2, 4);
    assert(0x00CF_9A00_0000_FFFFu64 & 0xFFEF_90FF_FFFF_FFFF == 0x00CF_9000_0000_FFFF
        && 0x00CF_9200_0000_FFFFu64 & 0xFFEF_90FF_FFFF_FFFF == 0x00CF_9000_0000_FFFF) by (bit_vector);
    owns_sub(m0, m3, top - 8, 8, top - 4, 4);
    let m4 = wr(m3, top - 4, 4, esi as nat);
    wr_at(m3, top - 4, 4, esi as nat);
    rd_wr_same(m3, top - 4, 4, esi as nat);
    owns_sub(m0, m4, top - 8, 8, top - 8, 4);
    let m5 = wr(m4, top - 8, 4, ret as nat);
    wr_at(m4, top - 8, 4, ret as nat);
    rd_wr_same(m4, top - 8, 4, ret as nat);
    rd_wr_other(m4, top - 8, 4, ret as nat, top - 4, 4);
    assert(s2.c.mem == m5);
    assert forall|b: int| !(scratch <= b < scratch + 4) && !(top - 8 <= b < top) implies
        #[trigger] m5[b] == m0[b] by {
        assert(m4[b] == m3[b] && m3[b] == m2[b] && m2[b] == m1[b] && m1[b] == m0[b]);
    }
    let l = y.gdt_loaded as u64;
    assert(((l & !0xFFFFu64) | 16) & 0xFFFF == 16) by (bit_vector);
    let g = s.c.rflags;
    assert(fl & !0x8D5u64 == g & !0x8D5u64 && g & 0x200 == 0 && g & 0x400 == 0 ==> fl & 0x200 == 0
        && fl & 0x400 == 0) by (bit_vector);
}

/// The transcription is not contradictory: loaded at the linked address, the
/// far return does find gdt_loaded and main_legacy32 is reached.
pub proof fn legacy32_setup_runs(s: Mach, y: Legacy32Syms, ret: u32) -> (s2: Mach)
    requires
        legacy32_setup_req(s, y),
    ensures
        legacy32_setup_asm(s, y, y.load_address, ret, s.c.rflags, s2),
{
    let (scratch, top, esi) = (s.c.r[RSI] + 0x1E4, y.stack_top as int, s.c.r[RSI]);
    let m0 = s.c.mem;
    let at = y.load_address;
    pow256_values();
    let m1 = wr(m0, scratch, 4, at as nat);
    wr_at(m0, scratch, 4, at as nat);
    rd_wr_same(m0, scratch, 4, at as nat);
    owns_sub(m0, m1, top - 8, 8, top - 4, 4);
    let m2 = wr(m1, top - 4, 4, 8);
    wr_at(m1, top - 4, 4, 8);
    owns_sub(m0, m2, top - 8, 8, top - 8, 4);
    let m3 = wr(m2, top - 8, 4, y.gdt_loaded as nat);
    rd_wr_same(m2, top - 8, 4, y.gdt_loaded as nat);
    let m5 = wr(wr(m3, top - 4, 4, esi as nat), top - 8, 4, ret as nat);
    Mach {
        c: Cpu {
            mem: m5,
            r: s.c.r.insert(RAX, (y.gdt_loaded as u64 & !0xFFFFu64) | 16).insert(RSP, (top - 8) as u64),
            ..s.c
        },
        rip: y.main as u64,
        cs: rd(m3, top - 4, 4) as u64,
        gdt: rd(m3, y.gdtr + 2, 4) as u64,
        flat: flat_desc(y.gdt_words[1]) && flat_desc(y.gdt_words[2]),
        ..s
    }
}

pub proof fn legacy32_setup_sat() -> (r: (Mach, Legacy32Syms))
    ensures
        legacy32_setup_req(r.0, r.1),
{
    let y = Legacy32Syms {
        load_address: 0x10_000B,
        gdt_loaded: 0x10_0030,
        gdtr: 0x20_0000,
        gdt: 0x20_0010,
        gdt_words: seq![0u64, 0x00CF_9A00_0000_FFFF, 0x00CF_9200_0000_FFFF],
        stack_top: 0x30_1000,
        main: 0x10_1000,
    };
    assert(1u64 & 1 == 1 && 1u64 & 0x8000_0000 == 0 && 2u64 & 0x200 == 0 && 2u64 & 0x400 == 0) by (bit_vector);
    let m0: Mem = IMap::new(|a: int| !(0x20_0010 <= a < 0x20_0028), |a: int| 0u8);
    pow256_values();
    let m1 = wr(m0, 0x20_0000, 2, 23);
    wr_at(m0, 0x20_0000, 2, 23);
    rd_wr_same(m0, 0x20_0000, 2, 23);
    let mem = wr(m1, 0x20_0002, 4, 0x20_0010);
    wr_at(m1, 0x20_0002, 4, 0x20_0010);
    rd_wr_same(m1, 0x20_0002, 4, 0x20_0010);
    rd_wr_other(m1, 0x20_0002, 4, 0x20_0010, 0x20_0000, 2);
    (Mach { c: Cpu { mem, ..setsys(setr(cpu0(), RSI, 0x9_0000), CR0, 1) }, ..mach0() }, y)
}

// @site libs/linux-bzimage/setup/src/x86/legacy_i386/mod.rs:48 level=derived name=enter_kernel32
// 作用: 把 boot_params 的地址放进 esi, 跳到内核的 Linux 32 位入口 (0x8001000).
// 前提: 编译器分给 entrypoint 的寄存器不是 esi. 这个前提调用者控制不了, 见注意.
// 前提: 内核镜像的各个段已装到规定的物理地址 (image_loaded); 32 位保护模式, 段是平坦的, 分页关闭, CR4.LA57 = 0, 中断已关.
// 保证: 到达入口时 esi = boot_params, eax = 入口地址, 其他寄存器和内存不变, 镜像仍在原处. 内核入口的前提随之成立 (setup_to_bsp), boot_params 就是 __linux_boot 的参数 (linux_params_arrive).
// 注意: 镜像的内容是参数 (KImage), 不是从 ELF 文件算出来的. 装入由 loader.rs 的 load_elf 完成, 它没有规约.
// 注意: 缺陷. 与 amd64 的那一处相同: 先写 esi 再读 {0}, 没有声明 esi 被改写. 编译器把 entrypoint 分到 esi 时会跳错 (enter_kernel32_bad).
/// Registers hold zero-extended 32-bit values.
pub open spec fn enter_kernel32_asm(s: Mach, e: int, b: int, s2: Mach) -> bool {
    let c = setr(s.c, RSI, s.c.r[b]);  // mov esi, {1}
    let c = setr(c, RAX, c.r[e]);  // mov eax, {0}
    s2 == (Mach { c, rip: c.r[RAX], ..s })  // jmp eax
}

pub open spec fn is_reg32(i: int) -> bool {
    0 <= i < 8 && i != RSP
}

pub open spec fn enter_kernel32_req(s: Mach, e: int, b: int, k: KImage) -> bool {
    &&& is_reg32(e) && is_reg32(b) && e != b
    &&& e != RSI  // not enforced by the asm! operands
    &&& s.c.r[e] == k.linux32 && s.c.r[b] < 0x1_0000_0000
    &&& kimage_ok(k) && image_loaded(s.c.mem, k.segs)
    &&& s.flat
    &&& s.c.sys[CR0] & 1 == 1 && s.c.sys[CR0] & 0x8000_0000 == 0  // PE, not PG
    &&& s.c.sys[CR4] & 0x1000 == 0  // LA57, which the kernel entry does not check
    &&& s.c.rflags & IF == 0
}

pub open spec fn enter_kernel32_ens(s: Mach, entry: u32, params: u32, k: KImage, s2: Mach) -> bool {
    &&& s2.rip == entry && entry == k.linux32
    &&& image_loaded(s2.c.mem, k.segs) && s2.flat
    &&& s2.c.r[RSI] == params
    &&& s2.c.rflags & IF == 0
    &&& s2 == (Mach { c: Cpu { r: s2.c.r, ..s.c }, rip: s2.rip, ..s })
    &&& only_regs(s.c.r, s2.c.r, iset![RSI, RAX])
}

pub proof fn enter_kernel32_ok(s: Mach, e: int, b: int, k: KImage, s2: Mach)
    requires
        enter_kernel32_req(s, e, b, k),
        enter_kernel32_asm(s, e, b, s2),
    ensures
        enter_kernel32_ens(s, s.c.r[e] as u32, s.c.r[b] as u32, k, s2),
{
}

pub proof fn enter_kernel32_bad(s: Mach, b: int, s2: Mach)
    requires
        is_reg32(b),
        enter_kernel32_asm(s, RSI, b, s2),
    ensures
        s2.rip == s.c.r[b],
{
}

pub proof fn enter_kernel32_sat() -> (s: Mach)
    ensures
        enter_kernel32_req(s, RCX, RDX, kimage0(s.c.mem)),
{
    kimage0_loaded(cpu0().mem);
    assert(0u64 & 0x1000 == 0 && 2u64 & 0x200 == 0 && 1u64 & 1 == 1 && 1u64 & 0x8000_0000 == 0) by (bit_vector);
    Mach { c: setsys(setr(setr(cpu0(), RCX, 0x800_1000), RDX, 0x9_0000), CR0, 1), ..mach0() }
}

// @site libs/linux-bzimage/setup/src/x86/legacy_i386/mod.rs:65 level=derived name=setup_hlt
// 作用: panic 处理函数在循环里执行 hlt, 让 CPU 停住.
// 前提: 中断已关 (启动协议规定的入口状态). setup 没有装入 IDT.
// 保证: 若 hlt 返回, 寄存器, 标志和内存都不变. 外层循环使函数不会返回.
// 注意: IF = 0 时, hlt 只会被 NMI, SMI, INIT 等唤醒. NMI 要经过装载器留下的 IDT, 若它无效, 机器会复位.
pub open spec fn setup_hlt_asm(s: Mach, s2: Mach) -> bool {
    s2 == s  // hlt
}

pub open spec fn setup_hlt_req(s: Mach) -> bool {
    s.cs & 3 == 0 && s.c.rflags & IF == 0
}

pub open spec fn setup_hlt_ens(s: Mach, s2: Mach) -> bool {
    s2 == s
}

pub proof fn setup_hlt_ok(s: Mach, s2: Mach)
    requires
        setup_hlt_req(s),
        setup_hlt_asm(s, s2),
    ensures
        setup_hlt_ens(s, s2),
        only_regs(s.c.r, s2.c.r, iset![]),
{
}

pub proof fn setup_hlt_sat() -> (s: Mach)
    ensures
        setup_hlt_req(s),
{
    assert(2u64 & 0x200 == 0 && 8u64 & 3 == 0) by (bit_vector);
    mach0()
}

#[verifier::external_body]
pub fn setup_hlt(Tracked(h): Tracked<&mut MachTok>)
    requires
        setup_hlt_req(old(h)@),
    ensures
        setup_hlt_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// ============================================================ boot
pub spec const KERNEL_VMA: u64 = 0xFFFF_FFFF_8000_0000;

pub spec const PG: u64 = 0x8000_0000;

pub spec const LA57: u64 = 0x1000;

pub spec const PAE_PGE: u64 = 0xA0;

pub spec const NXE: u64 = 0x800;

/// EFER.LME, and LMA which the CPU sets when paging is turned on.
pub spec const LME_LMA: u64 = 0x500;

// ---- 4-level page walk ----

pub open spec fn table_of(e: u64) -> int {
    (e & 0x000F_FFFF_FFFF_F000) as int
}

/// The physical address `va` maps to under the 4-level table at `root`.
/// `m` is physical memory.
pub open spec fn walk(m: Mem, root: int, va: int) -> Option<int> {
    let e4 = rd64(m, root + 8 * (va / 0x80_0000_0000 % 512));
    let e3 = rd64(m, table_of(e4) + 8 * (va / 0x4000_0000 % 512));
    let e2 = rd64(m, table_of(e3) + 8 * (va / 0x20_0000 % 512));
    let e1 = rd64(m, table_of(e2) + 8 * (va / 0x1000 % 512));
    if e4 & 1 == 0 || e3 & 1 == 0 {
        None
    } else if e3 & 0x80 != 0 {
        Some((e3 & 0x000F_FFFF_C000_0000) + va % 0x4000_0000)
    } else if e2 & 1 == 0 {
        None
    } else if e2 & 0x80 != 0 {
        Some((e2 & 0x000F_FFFF_FFE0_0000) + va % 0x20_0000)
    } else if e1 & 1 == 0 {
        None
    } else {
        Some(table_of(e1) + va % 0x1000)
    }
}

/// `mov dword ptr [a], v; mov dword ptr [a + 4], 0`
pub open spec fn put(m: Mem, a: int, v: int) -> Mem {
    wr(wr(m, a, 4, v as nat), a + 4, 4, 0)
}

pub spec const PT_SIZE: int = 0x7000;  // boot_page_table_end - boot_page_table_start

/// The i-th entry of the four L2 tables: PRESENT | WRITE | GLOBAL | HUGE.
pub open spec fn l2_entries() -> IMap<int, nat> {
    IMap::total(|i: int| (0x183 + i * 0x20_0000) as nat)
}

/// page_table_setup_32 and page_table_setup_64. `pt` is boot_l4pt; then come
/// boot_l3pt_linear_id, boot_l3pt_kernel and four L2 tables, 4096 bytes each.
pub open spec fn boot_page_tables(m: Mem, pt: int) -> Mem {
    let m = fill(m, pt, PT_SIZE as nat, 0);  // rep stosb
    let m = put(m, pt, pt + 0x1000 + 3);  // boot_l4pt[0] = boot_l3pt_linear_id | P | W
    let m = put(m, pt + 0x100 * 8, pt + 0x1000 + 3);  // boot_l4pt[0x100]
    let m = put(m, pt + 0x1FF * 8, pt + 0x2000 + 3);  // boot_l4pt[0x1ff] = boot_l3pt_kernel | P | W
    let m = put(m, pt + 0x1000, pt + 0x3000 + 0x103);  // boot_l3pt_linear_id[0] = boot_l2pt_0g_1g | P | W | G
    let m = put(m, pt + 0x1000 + 1 * 8, pt + 0x4000 + 0x103);  // [1] = boot_l2pt_1g_2g
    let m = put(m, pt + 0x1000 + 2 * 8, pt + 0x5000 + 0x103);  // [2] = boot_l2pt_2g_3g
    let m = put(m, pt + 0x1000 + 3 * 8, pt + 0x6000 + 0x103);  // [3] = boot_l2pt_3g_4g
    let m = put(m, pt + 0x2000 + 0x1FE * 8, pt + 0x3000 + 0x103);  // boot_l3pt_kernel[0x1fe]
    let m = put(m, pt + 0x2000 + 0x1FF * 8, pt + 0x4000 + 0x103);  // boot_l3pt_kernel[0x1ff]
    save_arr(m, pt + 0x3000, 8, l2_entries(), 2048)  // write_l2pt_entry: add eax, 0x200000; add edi, 8; loop
}

/// The nonzero words of the L4 and L3 tables, by word index.
pub open spec fn upper_words(pt: int) -> IMap<int, u64> {
    IMap::total(|k: int| 0u64)
        .insert(0, (pt + 0x1003) as u64)
        .insert(0x100, (pt + 0x1003) as u64)
        .insert(0x1FF, (pt + 0x2003) as u64)
        .insert(0x200, (pt + 0x3103) as u64)
        .insert(0x201, (pt + 0x4103) as u64)
        .insert(0x202, (pt + 0x5103) as u64)
        .insert(0x203, (pt + 0x6103) as u64)
        .insert(0x5FE, (pt + 0x3103) as u64)
        .insert(0x5FF, (pt + 0x4103) as u64)
}

pub open spec fn holds_words(m: Mem, pt: int, n: int, g: IMap<int, u64>) -> bool {
    forall|k: int| 0 <= k < n ==> #[trigger] rd64(m, pt + 8 * k) == g[k]
}

/// Every entry of the boot page tables, including the empty ones.
pub open spec fn boot_tables_exact(m: Mem, pt: int) -> bool {
    &&& holds_words(m, pt, 0x600, upper_words(pt))
    &&& forall|i: int| 0 <= i < 2048 ==> rd64(m, pt + 0x3000 + 8 * i) == #[trigger] l2_entries()[i]
}

/// Accessed and Dirty, which the CPU sets while it uses the tables.
pub spec const PTE_AD: u64 = 0x60;

/// The same up to Accessed and Dirty.
pub open spec fn boot_tables_ok(m: Mem, pt: int) -> bool {
    &&& forall|k: int| 0 <= k < 0x600 ==> #[trigger] rd64(m, pt + 8 * k) & !PTE_AD == upper_words(pt)[k]
    &&& forall|i: int|
        0 <= i < 2048 ==> rd64(m, pt + 0x3000 + 8 * i) & !PTE_AD == #[trigger] l2_entries()[i]
}

/// `m2` is `m` after the CPU has walked the tables any number of times.
pub open spec fn ad_updated(m: Mem, m2: Mem, pt: int) -> bool {
    &&& mem_frame(m, m2, pt, PT_SIZE)
    &&& forall|k: int|
        0 <= k < 0xE00 ==> #[trigger] rd64(m2, pt + 8 * k) & !PTE_AD == rd64(m, pt + 8 * k) & !PTE_AD
}

pub proof fn ad_ok(m: Mem, m2: Mem, pt: int)
    requires
        boot_tables_ok(m, pt),
        ad_updated(m, m2, pt),
    ensures
        boot_tables_ok(m2, pt),
{
    assert forall|k: int| 0 <= k < 0x600 implies #[trigger] rd64(m2, pt + 8 * k) & !PTE_AD
        == upper_words(pt)[k] by {
        assert(rd64(m, pt + 8 * k) & !PTE_AD == upper_words(pt)[k]);
    }
    assert forall|i: int| 0 <= i < 2048 implies rd64(m2, pt + 0x3000 + 8 * i) & !PTE_AD
        == #[trigger] l2_entries()[i] by {
        assert(pt + 0x3000 + 8 * i == pt + 8 * (0x600 + i));
        assert(rd64(m2, pt + 8 * (0x600 + i)) & !PTE_AD == rd64(m, pt + 8 * (0x600 + i)) & !PTE_AD);
    }
}

pub proof fn exact_is_ok(m: Mem, pt: int)
    requires
        boot_tables_exact(m, pt),
        pt % 4096 == 0 && 0 <= pt && pt + PT_SIZE <= 0x1_0000_0000,
    ensures
        boot_tables_ok(m, pt),
{
    assert forall|k: int| 0 <= k < 0x600 implies #[trigger] rd64(m, pt + 8 * k) & !PTE_AD
        == upper_words(pt)[k] by {
        let v = rd64(m, pt + 8 * k);
        assert(v == 0 || v % 4096 == 3 || v % 4096 == 0x103);
        assert(v == 0 || v % 4096 == 3 || v % 4096 == 0x103 ==> v & !0x60u64 == v) by (bit_vector);
    }
    assert forall|i: int| 0 <= i < 2048 implies rd64(m, pt + 0x3000 + 8 * i) & !PTE_AD
        == #[trigger] l2_entries()[i] by {
        let v = rd64(m, pt + 0x3000 + 8 * i);
        assert(v == l2_entries()[i]);
        assert(v % 4096 == 0x183);
        assert(v % 4096 == 0x183 ==> v & !0x60u64 == v) by (bit_vector);
    }
}

/// A walk does not look at Accessed and Dirty.
pub proof fn ad_bits(e: u64)
    ensures
        table_of(e) == table_of(e & !PTE_AD),
        e & 1 == (e & !PTE_AD) & 1 && e & 0x80 == (e & !PTE_AD) & 0x80,
        e & 0x000F_FFFF_FFE0_0000 == (e & !PTE_AD) & 0x000F_FFFF_FFE0_0000,
{
    assert(e & 0x000F_FFFF_FFFF_F000 == (e & !0x60u64) & 0x000F_FFFF_FFFF_F000
        && e & 1 == (e & !0x60u64) & 1 && e & 0x80 == (e & !0x60u64) & 0x80
        && e & 0x000F_FFFF_FFE0_0000 == (e & !0x60u64) & 0x000F_FFFF_FFE0_0000) by (bit_vector);
}

pub proof fn rd_zero(m: Mem, a: int, n: nat)
    requires
        forall|i: int| a <= i < a + n ==> #[trigger] m[i] == 0,
    ensures
        rd(m, a, n) == 0,
    decreases n,
{
    if n > 0 {
        assert(m[a] == 0);
        rd_zero(m, a + 1, (n - 1) as nat);
    }
}

/// Two 4-byte reads make an 8-byte one.
pub proof fn rd_split(m: Mem, a: int)
    ensures
        rd(m, a, 8) == rd(m, a, 4) + 0x1_0000_0000 * rd(m, a + 4, 4),
        rd64(m, a) == rd(m, a, 8),
{
    reveal_with_fuel(rd, 9);
    pow256_values();
    rd_bound(m, a, 8);
}

pub proof fn put_ok(m: Mem, a: int, v: int)
    requires
        0 <= v < 0x1_0000_0000,
        owns(m, a, 8),
    ensures
        rd64(put(m, a, v), a) == v,
        mem_frame(m, put(m, a, v), a, 8),
{
    pow256_values();
    let m1 = wr(m, a, 4, v as nat);
    let m2 = put(m, a, v);
    owns_sub(m, m, a, 8, a, 4);
    wr_at(m, a, 4, v as nat);
    rd_wr_same(m, a, 4, v as nat);
    owns_sub(m, m1, a, 8, a + 4, 4);
    wr_at(m1, a + 4, 4, 0);
    rd_wr_same(m1, a + 4, 4, 0);
    rd_wr_other(m1, a + 4, 4, 0, a, 4);
    rd_split(m2, a);
    assert forall|i: int| !(a <= i < a + 8) implies #[trigger] m2[i] == m[i] by {
        assert(m1[i] == m[i]);
    }
}

pub proof fn put_word(m: Mem, pt: int, g: IMap<int, u64>, j: int, v: int)
    requires
        holds_words(m, pt, 0x600, g),
        owns(m, pt, PT_SIZE),
        0 <= j < 0x600,
        0 <= v < 0x1_0000_0000,
    ensures
        holds_words(put(m, pt + 8 * j, v), pt, 0x600, g.insert(j, v as u64)),
        mem_frame(m, put(m, pt + 8 * j, v), pt, PT_SIZE),
        owns(put(m, pt + 8 * j, v), pt, PT_SIZE),
{
    let a = pt + 8 * j;
    let m2 = put(m, a, v);
    owns_sub(m, m, pt, PT_SIZE, a, 8);
    put_ok(m, a, v);
    assert forall|k: int| 0 <= k < 0x600 implies #[trigger] rd64(m2, pt + 8 * k) == g.insert(
        j,
        v as u64,
    )[k] by {
        if k != j {
            rd64_frame(m, m2, a, 8, pt + 8 * k);
        }
    }
    owns_sub(m, m2, pt, PT_SIZE, pt, PT_SIZE);
}

pub proof fn mem_frame_trans(a: Mem, b: Mem, c: Mem, x: int, n: int)
    requires
        mem_frame(a, b, x, n),
        mem_frame(b, c, x, n),
    ensures
        mem_frame(a, c, x, n),
{
    assert forall|i: int| !(x <= i < x + n) implies #[trigger] c[i] == a[i] by {
        assert(b[i] == a[i]);
    }
}

pub proof fn boot_page_tables_ok(m: Mem, pt: int)
    requires
        owns(m, pt, PT_SIZE),
        pt % 4096 == 0 && 0 <= pt && pt + PT_SIZE <= 0x1_0000_0000,
    ensures
        boot_tables_exact(boot_page_tables(m, pt), pt),
        boot_tables_ok(boot_page_tables(m, pt), pt),
        mem_frame(m, boot_page_tables(m, pt), pt, PT_SIZE),
{
    let m0 = fill(m, pt, PT_SIZE as nat, 0);
    fill_ok(m, pt, PT_SIZE as nat, 0);
    owns_sub(m, m0, pt, PT_SIZE, pt, PT_SIZE);
    let g0 = IMap::total(|k: int| 0u64);
    assert forall|k: int| 0 <= k < 0x600 implies #[trigger] rd64(m0, pt + 8 * k) == g0[k] by {
        rd_zero(m0, pt + 8 * k, 8);
    }
    put_word(m0, pt, g0, 0, pt + 0x1003);
    let (m1, g1) = (put(m0, pt + 8 * 0, pt + 0x1003), g0.insert(0, (pt + 0x1003) as u64));
    put_word(m1, pt, g1, 0x100, pt + 0x1003);
    let (m2, g2) = (put(m1, pt + 8 * 0x100, pt + 0x1003), g1.insert(0x100, (pt + 0x1003) as u64));
    put_word(m2, pt, g2, 0x1FF, pt + 0x2003);
    let (m3, g3) = (put(m2, pt + 8 * 0x1FF, pt + 0x2003), g2.insert(0x1FF, (pt + 0x2003) as u64));
    put_word(m3, pt, g3, 0x200, pt + 0x3103);
    let (m4, g4) = (put(m3, pt + 8 * 0x200, pt + 0x3103), g3.insert(0x200, (pt + 0x3103) as u64));
    put_word(m4, pt, g4, 0x201, pt + 0x4103);
    let (m5, g5) = (put(m4, pt + 8 * 0x201, pt + 0x4103), g4.insert(0x201, (pt + 0x4103) as u64));
    put_word(m5, pt, g5, 0x202, pt + 0x5103);
    let (m6, g6) = (put(m5, pt + 8 * 0x202, pt + 0x5103), g5.insert(0x202, (pt + 0x5103) as u64));
    put_word(m6, pt, g6, 0x203, pt + 0x6103);
    let (m7, g7) = (put(m6, pt + 8 * 0x203, pt + 0x6103), g6.insert(0x203, (pt + 0x6103) as u64));
    put_word(m7, pt, g7, 0x5FE, pt + 0x3103);
    let (m8, g8) = (put(m7, pt + 8 * 0x5FE, pt + 0x3103), g7.insert(0x5FE, (pt + 0x3103) as u64));
    put_word(m8, pt, g8, 0x5FF, pt + 0x4103);
    let (m9, g9) = (put(m8, pt + 8 * 0x5FF, pt + 0x4103), g8.insert(0x5FF, (pt + 0x4103) as u64));
    assert(g9 == upper_words(pt));
    mem_frame_trans(m, m0, m1, pt, PT_SIZE);
    mem_frame_trans(m, m1, m2, pt, PT_SIZE);
    mem_frame_trans(m, m2, m3, pt, PT_SIZE);
    mem_frame_trans(m, m3, m4, pt, PT_SIZE);
    mem_frame_trans(m, m4, m5, pt, PT_SIZE);
    mem_frame_trans(m, m5, m6, pt, PT_SIZE);
    mem_frame_trans(m, m6, m7, pt, PT_SIZE);
    mem_frame_trans(m, m7, m8, pt, PT_SIZE);
    mem_frame_trans(m, m8, m9, pt, PT_SIZE);
    let f = l2_entries();
    pow256_values();
    assert(cells_fit(8, f, 2048));
    save_arr_ok(m9, pt + 0x3000, 8, f, 2048);
    owns_sub(m9, m9, pt, PT_SIZE, pt + 0x3000, 0x4000);
    let r = save_arr(m9, pt + 0x3000, 8, f, 2048);
    assert(r == boot_page_tables(m, pt));
    assert forall|k: int| 0 <= k < 0x600 implies #[trigger] rd64(r, pt + 8 * k) == upper_words(pt)[k] by {
        rd64_frame(m9, r, pt + 0x3000, 0x4000, pt + 8 * k);
    }
    assert forall|i: int| 0 <= i < 2048 implies rd64(r, pt + 0x3000 + 8 * i) == #[trigger] f[i] by {
        assert(rd(r, pt + 0x3000 + i * 8, 8) == f[i]);
    }
    exact_is_ok(r, pt);
    assert(mem_frame(m9, r, pt, PT_SIZE));
    mem_frame_trans(m, m9, r, pt, PT_SIZE);
}

/// What the boot page tables map: 0.. and 0xffff8000_00000000.. to the low
/// 4 GiB, 0xffffffff_80000000.. to the low 2 GiB.
pub open spec fn boot_maps(m: Mem, pt: int) -> bool {
    &&& forall|x: int| 0 <= x < 0x1_0000_0000 ==> #[trigger] walk(m, pt, x) == Some(x)
    &&& forall|x: int|
        0 <= x < 0x1_0000_0000 ==> #[trigger] walk(m, pt, 0xFFFF_8000_0000_0000 + x) == Some(x)
    &&& forall|x: int| 0 <= x < 0x8000_0000 ==> #[trigger] walk(m, pt, KERNEL_VMA + x) == Some(x)
}

pub proof fn entry_bits(t: u64)
    requires
        t % 4096 == 0,
        t < 0x1_0000_0000,
    ensures
        table_of((t + 3) as u64) == t && (t + 3) as u64 & 1 == 1,
        table_of((t + 0x103) as u64) == t && (t + 0x103) as u64 & 1 == 1 && (t + 0x103) as u64 & 0x80 == 0,
{
    assert(t % 4096 == 0 && t < 0x1_0000_0000 ==> (add(t, 3) & 0x000F_FFFF_FFFF_F000) == t && add(t, 3) & 1 == 1) by (bit_vector);
    assert(t % 4096 == 0 && t < 0x1_0000_0000 ==> (add(t, 0x103) & 0x000F_FFFF_FFFF_F000) == t && add(t, 0x103) & 1 == 1 && add(t, 0x103) & 0x80 == 0) by (bit_vector);
}

/// One walk, given which L4 and L3 entries it uses.
pub proof fn walk_huge(m: Mem, pt: int, va: int, x: int, i4: int, l3: int, i3: int, g: int)
    requires
        boot_tables_ok(m, pt),
        pt % 4096 == 0 && 0 <= pt && pt + PT_SIZE <= 0x1_0000_0000,
        0 <= x < 0x1_0000_0000,
        va / 0x80_0000_0000 % 512 == i4,
        va / 0x4000_0000 % 512 == i3,
        va / 0x20_0000 % 512 == x / 0x20_0000 % 512,
        va % 0x20_0000 == x % 0x20_0000,
        g == x / 0x4000_0000,
        l3 == 1 || l3 == 2,
        upper_words(pt)[i4] == pt + 0x1000 * l3 + 3,
        upper_words(pt)[0x200 * l3 + i3] == pt + 0x3000 + 0x1000 * g + 0x103,
    ensures
        walk(m, pt, va) == Some(x),
{
    let e4 = rd64(m, pt + 8 * i4);
    assert(e4 & !PTE_AD == upper_words(pt)[i4]);
    ad_bits(e4);
    let t3 = (pt + 0x1000 * l3) as u64;
    entry_bits(t3);
    let e3 = rd64(m, t3 + 8 * i3);
    assert(t3 + 8 * i3 == pt + 8 * (0x200 * l3 + i3));
    assert(e3 & !PTE_AD == upper_words(pt)[0x200 * l3 + i3]);
    ad_bits(e3);
    let t2 = (pt + 0x3000 + 0x1000 * g) as u64;
    entry_bits(t2);
    let i = x / 0x20_0000;
    assert(i == 512 * g + i % 512);
    let e2 = rd64(m, t2 + 8 * (i % 512));
    assert(t2 + 8 * (i % 512) == pt + 0x3000 + 8 * i);
    assert(e2 & !PTE_AD == l2_entries()[i]);
    ad_bits(e2);
    let j = i as u64;
    assert(e2 & !PTE_AD == 0x183 + j * 0x20_0000);
    assert(j < 2048 ==> (add(0x183, mul(j, 0x20_0000)) & 0x000F_FFFF_FFE0_0000) == mul(j, 0x20_0000)
        && add(0x183, mul(j, 0x20_0000)) & 1 == 1 && add(0x183, mul(j, 0x20_0000)) & 0x80 != 0) by (bit_vector);
}

/// Table indices of `base + x` for the three bases.
pub proof fn va_index(base: int, i4: int, i3: int, x: int)
    requires
        0 <= x < 0x1_0000_0000,
        (base == 0 && i4 == 0 && i3 == 0) || (base == 0xFFFF_8000_0000_0000 && i4 == 0x100 && i3 == 0)
            || (base == 0xFFFF_FFFF_8000_0000 && i4 == 0x1FF && i3 == 0x1FE && x < 0x8000_0000),
    ensures
        (base + x) / 0x80_0000_0000 % 512 == i4,
        (base + x) / 0x4000_0000 % 512 == i3 + x / 0x4000_0000,
        (base + x) / 0x20_0000 % 512 == x / 0x20_0000 % 512,
        (base + x) % 0x20_0000 == x % 0x20_0000,
        0 <= x / 0x4000_0000 < 4,
{
    let (b, y) = (base as u64, x as u64);
    let v = (base + x) as u64;
    assert(v == add(b, y));
    assert(y < 0x1_0000_0000 && (b == 0 || b == 0xFFFF_8000_0000_0000 || (b == 0xFFFF_FFFF_8000_0000 && y
        < 0x8000_0000)) && v == add(b, y) ==> {
        &&& v / 0x80_0000_0000 % 512 == b / 0x80_0000_0000 % 512
        &&& v / 0x4000_0000 % 512 == add(b / 0x4000_0000 % 512, y / 0x4000_0000)
        &&& v / 0x20_0000 % 512 == y / 0x20_0000 % 512
        &&& v % 0x20_0000 == y % 0x20_0000
        &&& y / 0x4000_0000 < 4
    }) by (bit_vector);
}

pub proof fn upper_words_at(pt: int, g: int)
    requires
        0 <= g < 4,
        0 <= pt && pt + PT_SIZE <= 0x1_0000_0000,
    ensures
        upper_words(pt)[0] == pt + 0x1003 && upper_words(pt)[0x100] == pt + 0x1003,
        upper_words(pt)[0x1FF] == pt + 0x2003,
        upper_words(pt)[0x200 + g] == pt + 0x3000 + 0x1000 * g + 0x103,
        g < 2 ==> upper_words(pt)[0x5FE + g] == pt + 0x3000 + 0x1000 * g + 0x103,
{
}

pub proof fn boot_maps_ok(m: Mem, pt: int)
    requires
        boot_tables_ok(m, pt),
        pt % 4096 == 0 && 0 <= pt && pt + PT_SIZE <= 0x1_0000_0000,
    ensures
        boot_maps(m, pt),
{
    hide(walk);
    hide(boot_tables_ok);
    hide(upper_words);
    assert forall|x: int| 0 <= x < 0x1_0000_0000 implies #[trigger] walk(m, pt, x) == Some(x) by {
        let g = x / 0x4000_0000;
        va_index(0, 0, 0, x);
        upper_words_at(pt, g);
        walk_huge(m, pt, x, x, 0, 1, 0 + g, g);
    }
    assert forall|x: int| 0 <= x < 0x1_0000_0000 implies #[trigger] walk(m, pt, 0xFFFF_8000_0000_0000 + x) == Some(x) by {
        let g = x / 0x4000_0000;
        va_index(0xFFFF_8000_0000_0000, 0x100, 0, x);
        upper_words_at(pt, g);
        walk_huge(m, pt, 0xFFFF_8000_0000_0000 + x, x, 0x100, 1, 0 + g, g);
    }
    assert forall|x: int| 0 <= x < 0x8000_0000 implies #[trigger] walk(m, pt, KERNEL_VMA + x) == Some(x) by {
        let g = x / 0x4000_0000;
        va_index(KERNEL_VMA as int, 0x1FF, 0x1FE, x);
        upper_words_at(pt, g);
        walk_huge(m, pt, KERNEL_VMA + x, x, 0x1FF, 2, 0x1FE + g, g);
    }
}

// ---- bsp_boot.S ----

pub ghost enum BootKind {
    Linux32,
    Linux64,
    Pvh,
    Multiboot,
    Multiboot2,
}

/// ENTRYTYPE_*
pub open spec fn entry_type(k: BootKind) -> u64 {
    match k {
        BootKind::Multiboot => 1,
        BootKind::Multiboot2 => 2,
        BootKind::Linux32 => 3,
        BootKind::Linux64 => 4,
        BootKind::Pvh => 5,
    }
}

/// The entry point of each protocol. Both Multiboot versions share one.
pub open spec fn entry_of(i: KImage, k: BootKind) -> u64 {
    match k {
        BootKind::Linux32 => i.linux32,
        BootKind::Linux64 => i.linux64,
        BootKind::Pvh => i.pvh,
        _ => i.multiboot,
    }
}

// The descriptors in bsp_boot.S; Accessed is set in all of them, so the CPU
// does not write there.
pub spec const KCODE64: u64 = 0x00AF_9B00_0000_FFFF;

pub spec const KDATA: u64 = 0x00CF_9300_0000_FFFF;

pub spec const KCODE32: u64 = 0x00CF_9B00_0000_FFFF;

/// boot_gdtr is at `a`, gdt right after it at `a + 16`.
pub spec const GDT_AREA: int = 48;

pub open spec fn boot_gdt_ok(m: Mem, a: int) -> bool {
    &&& owns(m, a, GDT_AREA)
    &&& rd(m, a, 2) == 31 && rd64(m, a + 2) == a + 16
    &&& rd64(m, a + 16) == 0 && rd64(m, a + 24) == KCODE64
    &&& rd64(m, a + 32) == KDATA && rd64(m, a + 40) == KCODE32
}

pub proof fn boot_gdt_frame(m: Mem, m2: Mem, a: int)
    requires
        boot_gdt_ok(m, a),
        m2.dom() == m.dom(),
        forall|b: int| a <= b < a + GDT_AREA ==> #[trigger] m2[b] == m[b],
    ensures
        boot_gdt_ok(m2, a),
{
    owns_sub(m, m2, a, GDT_AREA, a, GDT_AREA);
    rd_eq(m, m2, a, 2);
    rd_eq(m, m2, a + 2, 8);
    rd_eq(m, m2, a + 16, 8);
    rd_eq(m, m2, a + 24, 8);
    rd_eq(m, m2, a + 32, 8);
    rd_eq(m, m2, a + 40, 8);
}

/// Some memory that holds the table, for the `_sat` lemmas.
pub proof fn boot_gdt_make(m: Mem, a: int) -> (m2: Mem)
    requires
        owns(m, a, GDT_AREA),
        0 <= a < 0x1_0000_0000,
    ensures
        boot_gdt_ok(m2, a),
        mem_frame(m, m2, a, GDT_AREA),
{
    pow256_values();
    let m1 = wr(m, a, 2, 31);
    owns_sub(m, m, a, GDT_AREA, a, 2);
    wr_at(m, a, 2, 31);
    rd_wr_same(m, a, 2, 31);
    let m2 = wr64(m1, a + 2, (a + 16) as u64);
    owns_sub(m, m1, a, GDT_AREA, a + 2, 8);
    wr64_ok(m1, a + 2, (a + 16) as u64);
    rd_eq(m1, m2, a, 2);
    let m3 = wr64(m2, a + 16, 0);
    owns_sub(m, m2, a, GDT_AREA, a + 16, 8);
    wr64_ok(m2, a + 16, 0);
    let m4 = wr64(m3, a + 24, KCODE64);
    owns_sub(m, m3, a, GDT_AREA, a + 24, 8);
    wr64_ok(m3, a + 24, KCODE64);
    let m5 = wr64(m4, a + 32, KDATA);
    owns_sub(m, m4, a, GDT_AREA, a + 32, 8);
    wr64_ok(m4, a + 32, KDATA);
    let m6 = wr64(m5, a + 40, KCODE32);
    owns_sub(m, m5, a, GDT_AREA, a + 40, 8);
    wr64_ok(m5, a + 40, KCODE32);
    assert forall|b: int| a <= b < a + 10 implies #[trigger] m6[b] == m2[b] by {
        assert(m6[b] == m5[b] && m5[b] == m4[b] && m4[b] == m3[b] && m3[b] == m2[b]);
    }
    rd_eq(m2, m6, a, 2);
    rd_eq(m2, m6, a + 2, 8);
    rd64_frame(m3, m4, a + 24, 8, a + 16);
    rd64_frame(m4, m5, a + 32, 8, a + 16);
    rd64_frame(m5, m6, a + 40, 8, a + 16);
    rd64_frame(m4, m5, a + 32, 8, a + 24);
    rd64_frame(m5, m6, a + 40, 8, a + 24);
    rd64_frame(m5, m6, a + 40, 8, a + 32);
    owns_sub(m, m6, a, GDT_AREA, a, GDT_AREA);
    assert forall|b: int| !(a <= b < a + GDT_AREA) implies #[trigger] m6[b] == m[b] by {
        assert(m6[b] == m5[b] && m5[b] == m4[b] && m4[b] == m3[b] && m3[b] == m2[b] && m2[b] == m1[b]);
    }
    m6
}

/// Linear addresses the tables at `root` map to themselves. `walk` looks at
/// PRESENT only; the boot tables set WRITE and leave NX clear everywhere.
pub open spec fn ident(m: Mem, root: int) -> ISet<int> {
    ISet::new(|x: int| 0 <= x < 0x8000_0000_0000 && walk(m, root, x) == Some(x))
}

/// Physical addresses, except the `_va` ones.
pub ghost struct BspSyms {
    pub img: KImage,
    pub gdtr: u64,  // boot_gdtr
    pub pt: u64,  // boot_page_table_start
    pub stack_top: u64,  // boot_stack_top
    pub gdt: u64,
    pub protected_mode: u32,
    pub long_mode_low: u32,  // long_mode_in_low_address
    pub bss: u64,
    pub bss_len: nat,
    pub cpu_local_va: u64,
    pub linux_va: u64,  // __linux_boot
    pub multiboot_va: u64,
    pub multiboot2_va: u64,
    pub pvh_va: u64,
}

/// `push 0; push v` in 32-bit code: one 8-byte slot ending at `sp`.
pub open spec fn push_pair(m: Mem, sp: int, v: u32) -> Mem {
    wr(wr(m, sp - 4, 4, 0), sp - 8, 4, v as nat)
}

/// Bytes of boot information each entry point leaves on the stack.
pub open spec fn info_size(k: BootKind) -> int {
    if k is Multiboot || k is Multiboot2 { 24 } else { 16 }
}

/// The entry points, up to initial_boot_setup (or `call page_table_setup_64`).
pub open spec fn boot_info_save(m: Mem, top: int, k: BootKind, r: IMap<int, u64>) -> Mem {
    match k {
        // push 0; push esi; push 0; push ENTRYTYPE_LINUX_32
        BootKind::Linux32 => push_pair(push_pair(m, top, r[RSI] as u32), top - 8, 3),
        // push rsi; push ENTRYTYPE_LINUX_64
        BootKind::Linux64 => wr64(wr64(m, top - 8, r[RSI]), top - 16, 4),
        // push 0; push ebx; push 0; push ENTRYTYPE_PVH
        BootKind::Pvh => push_pair(push_pair(m, top, r[RBX] as u32), top - 8, 5),
        // push 0; push eax; push 0; push ebx; push 0; push ENTRYTYPE_MULTIBOOT
        BootKind::Multiboot => push_pair(
            push_pair(push_pair(m, top, r[RAX] as u32), top - 8, r[RBX] as u32),
            top - 16,
            1,
        ),
        BootKind::Multiboot2 => push_pair(
            push_pair(push_pair(m, top, r[RAX] as u32), top - 8, r[RBX] as u32),
            top - 16,
            2,
        ),
    }
}

/// `cmp eax, MULTIBOOT_ENTRY_MAGIC` and its sibling; otherwise halt.
pub open spec fn magic_ok(k: BootKind, r: IMap<int, u64>) -> bool {
    &&& k is Multiboot ==> r[RAX] as u32 == 0x2BAD_B002
    &&& k is Multiboot2 ==> r[RAX] as u32 == 0x36D7_6289
}

/// `wrmsr` with EDX:EAX taken from `v` and `v >> 32`.
pub open spec fn edx_eax(v: u64) -> u64 {
    (((v >> 32) & 0xFFFF_FFFF) << 32) | (v & 0xFFFF_FFFF)
}

// @site src/arch/x86/boot/mod.rs:41 level=derived name=bsp_boot
// 作用: 启动 CPU 的五个入口 (Linux 32 位和 64 位, PVH, Multiboot 1 和 2). 每个入口把启动信息和协议编号压到启动栈, 建立启动页表, 进入 64 位模式并换到高地址, 清零 .bss, 设 GS 基址, 按编号弹出参数, 调用对应的 Rust 入口.
// 前提: 执行从所选协议的入口开始, 镜像的各个段已装到规定的物理地址 (boot_entry_ok); boot_gdtr 指向的 GDT 是 bsp_boot.S 里的四个描述符, 不与页表, 启动栈, .bss 重叠.
// 前提 (32 位入口): 保护模式, 段是平坦的 (Mach.flat), 分页关闭, CR4.LA57 = 0. 参数在 esi (Linux), ebx (PVH) 或 eax 和 ebx (Multiboot).
// 前提 (64 位入口): 已在 64 位模式, CR4.LA57 = 0, rsi 是 boot_params; 当前页表恒等映射启动段和启动栈, 并且可写可执行 (Mach.id).
// 前提: 启动页表, 启动栈, .bss 都在低 2 GiB 内; 启动页表按 4096 对齐; 页表, 启动栈, .bss 归它独占, 互不重叠.
// 保证: 到达 Rust 入口时参数正确: Linux 和 PVH 是 rdi, Multiboot 是 rdi = 魔数, rsi = 信息地址; rsp 是启动栈顶的高地址减 8, 对应的物理地址处是返回地址, 栈按 ABI 对齐; rbp = 0; GS 基址是 __cpu_local_start; IF = 0, DF = 0.
// 保证: CR3 指向启动页表, 它的 3584 项除访问位和脏位外全部确定 (boot_tables_ok), 恒等映射和线性映射各覆盖低 4 GiB, 内核映射覆盖低 2 GiB (boot_maps), GDT 不变; .bss 全为 0.
// 保证: 除页表, .bss 和启动栈最上面 32 字节外, 内存不变; 除 CR0, CR3, CR4, EFER, FS 和 GS 基址外, 系统寄存器不变.
// 注意: 这里的内存按物理地址编号. 换到高地址以后的访问按 boot_maps 换算成物理地址.
// 注意: Multiboot 魔数不对时执行 jmp halt. 这条 32 位跳转的目标 halt 链接在高地址, 回绕后落到物理地址 0x80000000 加 halt 的装载地址, 不是 halt (bsp_halt_wraps). 只影响这条出错路径.
// 注意: 32 位模式切到 64 位模式后, 转写假定 rsp 的高 32 位为 0, 代码没有清除它. 这是 CPU 的行为, 手册不保证, 调用者也无法建立, 所以不是前提, 没有写进 _req. r8..r15 的值不作保证.
// 注意: Mach.flat 和 Mach.id 是幽灵状态, 没有从段描述符缓存和固件页表算出来. 转写只在 boot_entry_ok 和 boot_gdt_ok 成立时才描述效果, 否则执行的不是这段代码.
// 注意: 规约只说页表的内容, 不说 TLB. 64 位入口写 CR3 时, 固件页表的全局项可能还留在 TLB 里.
// 注意: 从换 GDT 到 Rust 装好 IDT 之间没有可用的 IDT. 这段时间来 NMI 或 #MC, 机器多半会三重故障 (推断, 没有试过). 规约只描述没有 NMI 的情形.
// 注意: LA57 没有检查. 64 位入口若在 5 级分页下进入, 启动页表会被错误解释.
// 注意: 64 位入口不设置 CR4.PGE. ds, es, fs, gs 的选择子没有建模. 三次 call 和 retf 之间的栈内容只写出最后留下的部分.
/// Execution starts at the entry point of `k`, the image is in place, and
/// addresses mean what the code expects.
pub open spec fn boot_entry_ok(s: Mach, y: BspSyms, k: BootKind) -> bool {
    &&& s.rip == entry_of(y.img, k)
    &&& image_loaded(s.c.mem, y.img.segs)
    &&& if k is Linux64 { covers(s.id, y.img.boot, y.img.boot_end - y.img.boot) } else { s.flat }
}

/// Everything up to the far return into long_mode_in_low_address. `ret_pt`
/// is the return address of `call page_table_setup`.
pub open spec fn bsp_setup_tables(m: Mem, y: BspSyms, k: BootKind, r: IMap<int, u64>, ret_pt: u64) -> Mem {
    let sp = y.stack_top - info_size(k);
    let m = boot_info_save(m, y.stack_top as int, k, r);
    if k is Linux64 {
        let m = wr64(m, sp - 8, ret_pt);  // call page_table_setup_64
        let m = boot_page_tables(m, y.pt as int);
        wr64(m, sp - 8, y.long_mode_low as u64 | (8u64 << 32))  // lea edx, ..; mov rax, (8 << 32); or rdx, rax; push rdx
    } else {
        let m = wr(wr(m, sp - 4, 4, 24), sp - 8, 4, y.protected_mode as nat);  // push 24; push edx; retf
        let m = wr(m, sp - 4, 4, ret_pt as u32 as nat);  // call page_table_setup_32
        let m = boot_page_tables(m, y.pt as int);
        wr(wr(m, sp - 4, 4, 8), sp - 8, 4, y.long_mode_low as nat)  // push 8; push edx
    }
}

/// CR0, CR3, CR4 and EFER after the mode switch.
pub open spec fn bsp_mode_asm(c: IMap<int, u64>, pt: u64, k: BootKind) -> IMap<int, u64> {
    if k is Linux64 {
        c.insert(CR3, pt)  // mov cr3, rdx
    } else {
        c.insert(CR4, c[CR4] | PAE_PGE)  // or eax, CR4_BIT_PAE | CR4_BIT_PGE; mov cr4, eax
            .insert(CR3, pt)  // mov cr3, eax
            .insert(EFER, c[EFER] | LME_LMA)  // or eax, IA32_EFER_BIT_LME; wrmsr
            .insert(CR0, c[CR0] | PG)  // or eax, CR0_BIT_PG; mov cr0, eax
    }
}

/// `ret` is the return address of the call into Rust, `fsb` whatever
/// `mov fs, ax` leaves in the FS base, `fl` the final RFLAGS, `hw` the final
/// memory with the Accessed and Dirty bits the CPU has set in the tables.
pub open spec fn bsp_boot_asm(
    s: Mach,
    y: BspSyms,
    k: BootKind,
    ret_pt: u64,
    ret: u64,
    fsb: u64,
    fl: u64,
    hw: Mem,
    s2: Mach,
) -> bool {
    let sp = y.stack_top - info_size(k);
    let gdt = if k is Linux64 {
        rd64(bsp_setup_tables(s.c.mem, y, k, s.c.r, ret_pt), y.gdtr + 2)  // push rdx; lgdt [boot_gdtr]
    } else {
        rd(boot_info_save(s.c.mem, y.stack_top as int, k, s.c.r), y.gdtr + 2, 4) as u64  // lgdt [boot_gdtr]
    };
    let m0 = bsp_setup_tables(s.c.mem, y, k, s.c.r, ret_pt);
    let m = fill(m0, y.bss as int, y.bss_len, 0);  // long_mode: rep stosb
    let t = rd64(m, sp);  // pop rax
    let (tgt, rdi, rsi, n) = if t == 1 {
        (y.multiboot_va, rd64(m, sp + 16), rd64(m, sp + 8), 24int)  // pop rsi; pop rdi; __multiboot_entry
    } else if t == 2 {
        (y.multiboot2_va, rd64(m, sp + 16), rd64(m, sp + 8), 24int)  // pop rsi; pop rdi; __multiboot2_entry
    } else if t == 3 || t == 4 {
        (y.linux_va, rd64(m, sp + 8), s2.c.r[RSI], 16int)  // pop rdi; __linux_boot
    } else {
        (y.pvh_va, rd64(m, sp + 8), s2.c.r[RSI], 16int)  // pop rdi; __pvh_entry
    };
    boot_entry_ok(s, y, k) && boot_gdt_ok(s.c.mem, y.gdtr as int) ==> {
    &&& ad_updated(wr64(m, sp + n - 8, ret), hw, y.pt as int)
    &&& magic_ok(k, s.c.r)
    &&& 1 <= t <= 5  // else jmp halt
    &&& s2.c.r[RDI] == rdi && s2.c.r[RSI] == rsi
    &&& s2.c.r[RBP] == 0  // xor rbp, rbp
    &&& s2.c.r[RSP] == ((sp as u64 | KERNEL_VMA) + n - 8) as u64  // or rsp, KERNEL_VMA; ...; call rax
    &&& k is Linux64 ==> only_regs(s.c.r, s2.c.r, iset![RAX, RBX, RCX, RDX, RSP, RBP, RSI, RDI])
    &&& flags_ok(fl, s.c.rflags & !IF & !DF)  // cli; cld
    &&& s2 == (Mach {
        c: Cpu {
            r: s2.c.r,
            mem: hw,
            rflags: fl,
            sys: bsp_mode_asm(s.c.sys, y.pt, k).insert(FS_BASE, fsb).insert(
                GS_BASE,
                edx_eax(y.cpu_local_va),
            ),  // mov ecx, IA32_GS_BASE_MSR; wrmsr
            ..s.c
        },
        rip: tgt,
        cs: rd(m0, sp - 4, 4) as u64,  // retf
        ss: 0,  // mov ax, 0; mov ss, ax
        gdt,
        flat: s2.flat,
        id: ident(hw, y.pt as int),  // mov cr3
        ..s
    })
    }
}

pub open spec fn bsp_syms_ok(y: BspSyms) -> bool {
    let (pt, top, bss, n) = (y.pt as int, y.stack_top as int, y.bss as int, y.bss_len as int);
    &&& pt % 4096 == 0 && top % 4096 == 0 && top >= 4096
    &&& pt + PT_SIZE <= 0x8000_0000 && top <= 0x8000_0000 && bss + n <= 0x8000_0000
    &&& apart(pt, PT_SIZE, top - 4096, 4096)
    &&& apart(pt, PT_SIZE, bss, n)
    &&& apart(top - 4096, 4096, bss, n)
    &&& y.gdt == y.gdtr + 16 && y.gdtr + GDT_AREA <= 0x8000_0000
    &&& apart(y.gdtr as int, GDT_AREA, pt, PT_SIZE)
    &&& apart(y.gdtr as int, GDT_AREA, top - 4096, 4096)
    &&& apart(y.gdtr as int, GDT_AREA, bss, n)
    &&& kimage_ok(y.img)
    &&& y.img.boot <= y.gdtr && y.img.boot <= pt && pt + PT_SIZE <= top && y.gdtr < top
    &&& y.img.boot_end == top
}

pub open spec fn bsp_boot_req(s: Mach, y: BspSyms, k: BootKind) -> bool {
    let c = s.c.sys;
    &&& legal(s.c, CR0) && legal(s.c, CR3) && legal(s.c, CR4) && legal(s.c, EFER)
    &&& legal(s.c, FS_BASE) && legal(s.c, GS_BASE)
    &&& c[CR4] & LA57 == 0
    &&& c[CR0] & 1 == 1
    &&& if k is Linux64 {
        c[CR0] & PG != 0 && c[CR4] & 0x20 != 0 && c[EFER] & 0x500 == 0x500
    } else {
        c[CR0] & PG == 0
    }
    &&& boot_entry_ok(s, y, k)
    &&& boot_gdt_ok(s.c.mem, y.gdtr as int)
    &&& bsp_syms_ok(y)
    &&& owns(s.c.mem, y.pt as int, PT_SIZE)
    &&& owns(s.c.mem, y.stack_top - 4096, 4096)
    &&& owns(s.c.mem, y.bss as int, y.bss_len as int)
}

/// The Rust entry point and its arguments. The second is unused by Linux and PVH.
pub open spec fn boot_args(k: BootKind, y: BspSyms, r: IMap<int, u64>) -> (u64, u64, Option<u64>) {
    match k {
        BootKind::Linux32 => (y.linux_va, r[RSI] as u32 as u64, None),
        BootKind::Linux64 => (y.linux_va, r[RSI], None),
        BootKind::Pvh => (y.pvh_va, r[RBX] as u32 as u64, None),
        BootKind::Multiboot => (y.multiboot_va, 0x2BAD_B002, Some(r[RBX] as u32 as u64)),
        BootKind::Multiboot2 => (y.multiboot2_va, 0x36D7_6289, Some(r[RBX] as u32 as u64)),
    }
}

pub open spec fn bsp_boot_ens(s: Mach, y: BspSyms, k: BootKind, ret: u64, s2: Mach) -> bool {
    let (m, c, c2, top) = (s2.c.mem, s.c.sys, s2.c.sys, y.stack_top as int);
    let (tgt, a0, a1) = boot_args(k, y, s.c.r);
    &&& s2.rip == tgt && s2.c.r[RDI] == a0 && (a1 matches Some(v) ==> s2.c.r[RSI] == v)
    &&& s2.cs == KERNEL_CS && s2.gdt == y.gdt && s2.ss == 0
    &&& s2.c.r[RBP] == 0
    &&& s2.c.r[RSP] == KERNEL_VMA + top - 8 && (s2.c.r[RSP] + 8) % 16 == 0
    &&& walk(m, y.pt as int, s2.c.r[RSP] as int) == Some(top - 8) && rd64(m, top - 8) == ret
    &&& s2.c.rflags & IF == 0 && s2.c.rflags & DF == 0
    &&& k is Linux64 ==> only_regs(s.c.r, s2.c.r, iset![RAX, RBX, RCX, RDX, RSP, RBP, RSI, RDI])
    &&& s2 == (Mach {
        c: Cpu { r: s2.c.r, mem: s2.c.mem, rflags: s2.c.rflags, sys: s2.c.sys, ..s.c },
        rip: s2.rip,
        cs: s2.cs,
        ss: s2.ss,
        gdt: s2.gdt,
        flat: s2.flat,
        id: s2.id,
        ..s
    })
    // paging
    &&& c2[CR3] == y.pt
    &&& c2[CR0] & PG != 0 && c2[CR4] & 0x20 != 0 && c2[EFER] & 0x500 == 0x500
    &&& boot_tables_ok(m, y.pt as int)
    &&& boot_maps(m, y.pt as int)
    &&& covers(s2.id, 0, 0x1_0000_0000)
    &&& boot_gdt_ok(m, y.gdtr as int)
    &&& c2[GS_BASE] == y.cpu_local_va
    // .bss
    &&& forall|b: int| y.bss <= b < y.bss + y.bss_len ==> #[trigger] m[b] == 0
    // frame
    &&& m.dom() == s.c.mem.dom()
    &&& forall|b: int|
        !(y.pt <= b < y.pt + PT_SIZE) && !(top - 32 <= b < top) && !(y.bss <= b < y.bss + y.bss_len)
            ==> #[trigger] m[b] == s.c.mem[b]
    &&& c2.dom() == c.dom()
    &&& forall|i: int|
        i != CR0 && i != CR3 && i != CR4 && i != EFER && i != FS_BASE && i != GS_BASE
            ==> #[trigger] c2[i] == c[i]
    &&& c2[CR0] == c[CR0] | PG && c2[EFER] == c[EFER] | LME_LMA
    &&& c2[CR4] == if k is Linux64 { c[CR4] } else { c[CR4] | PAE_PGE }
}

pub proof fn push_pair_ok(m: Mem, sp: int, v: u32)
    requires
        owns(m, sp - 8, 8),
    ensures
        rd64(push_pair(m, sp, v), sp - 8) == v,
        mem_frame(m, push_pair(m, sp, v), sp - 8, 8),
{
    pow256_values();
    let m1 = wr(m, sp - 4, 4, 0);
    let m2 = push_pair(m, sp, v);
    owns_sub(m, m, sp - 8, 8, sp - 4, 4);
    wr_at(m, sp - 4, 4, 0);
    rd_wr_same(m, sp - 4, 4, 0);
    owns_sub(m, m1, sp - 8, 8, sp - 8, 4);
    wr_at(m1, sp - 8, 4, v as nat);
    rd_wr_same(m1, sp - 8, 4, v as nat);
    rd_wr_other(m1, sp - 8, 4, v as nat, sp - 4, 4);
    rd_split(m2, sp - 8);
    assert forall|i: int| !(sp - 8 <= i < sp) implies #[trigger] m2[i] == m[i] by {
        assert(m1[i] == m[i]);
    }
}

/// The boot information as 8-byte slots: entry type, then the arguments.
pub proof fn boot_info_ok(m: Mem, top: int, k: BootKind, r: IMap<int, u64>)
    requires
        owns(m, top - 32, 32),
    ensures
        ({
            let m2 = boot_info_save(m, top, k, r);
            let sp = top - info_size(k);
            &&& rd64(m2, sp) == entry_type(k)
            &&& match k {
                BootKind::Linux32 => rd64(m2, sp + 8) == r[RSI] as u32,
                BootKind::Linux64 => rd64(m2, sp + 8) == r[RSI],
                BootKind::Pvh => rd64(m2, sp + 8) == r[RBX] as u32,
                _ => rd64(m2, sp + 8) == r[RBX] as u32 && rd64(m2, sp + 16) == r[RAX] as u32,
            }
            &&& mem_frame(m, m2, top - 32, 32)
        }),
{
    owns_sub(m, m, top - 32, 32, top - 8, 8);
    match k {
        BootKind::Linux64 => {
            let m1 = wr64(m, top - 8, r[RSI]);
            wr64_ok(m, top - 8, r[RSI]);
            owns_sub(m, m1, top - 32, 32, top - 16, 8);
            wr64_ok(m1, top - 16, 4);
            rd64_frame(m1, wr64(m1, top - 16, 4), top - 16, 8, top - 8);
            assert(mem_frame(m, m1, top - 32, 32));
            assert(mem_frame(m1, wr64(m1, top - 16, 4), top - 32, 32));
            mem_frame_trans(m, m1, wr64(m1, top - 16, 4), top - 32, 32);
        },
        BootKind::Linux32 => { two_pairs(m, top, r[RSI] as u32, 3); },
        BootKind::Pvh => { two_pairs(m, top, r[RBX] as u32, 5); },
        BootKind::Multiboot => { three_pairs(m, top, r[RAX] as u32, r[RBX] as u32, 1); },
        BootKind::Multiboot2 => { three_pairs(m, top, r[RAX] as u32, r[RBX] as u32, 2); },
    }
}

pub proof fn two_pairs(m: Mem, top: int, a: u32, t: u32)
    requires
        owns(m, top - 32, 32),
    ensures
        ({
            let m2 = push_pair(push_pair(m, top, a), top - 8, t);
            rd64(m2, top - 8) == a && rd64(m2, top - 16) == t && mem_frame(m, m2, top - 32, 32)
        }),
{
    let m1 = push_pair(m, top, a);
    owns_sub(m, m, top - 32, 32, top - 8, 8);
    push_pair_ok(m, top, a);
    owns_sub(m, m1, top - 32, 32, top - 16, 8);
    push_pair_ok(m1, top - 8, t);
    let m2 = push_pair(m1, top - 8, t);
    rd64_frame(m1, m2, top - 16, 8, top - 8);
    assert(mem_frame(m, m1, top - 32, 32));
    assert(mem_frame(m1, m2, top - 32, 32));
    mem_frame_trans(m, m1, m2, top - 32, 32);
}

pub proof fn three_pairs(m: Mem, top: int, a: u32, b: u32, t: u32)
    requires
        owns(m, top - 32, 32),
    ensures
        ({
            let m3 = push_pair(push_pair(push_pair(m, top, a), top - 8, b), top - 16, t);
            &&& rd64(m3, top - 8) == a && rd64(m3, top - 16) == b && rd64(m3, top - 24) == t
            &&& mem_frame(m, m3, top - 32, 32)
        }),
{
    two_pairs(m, top, a, b);
    let m2 = push_pair(push_pair(m, top, a), top - 8, b);
    let m3 = push_pair(m2, top - 16, t);
    owns_sub(m, m2, top - 32, 32, top - 24, 8);
    push_pair_ok(m2, top - 16, t);
    rd64_frame(m2, m3, top - 24, 8, top - 8);
    rd64_frame(m2, m3, top - 24, 8, top - 16);
    assert(mem_frame(m2, m3, top - 32, 32));
    mem_frame_trans(m, m2, m3, top - 32, 32);
}

/// Setup leaves the boot information above `sp`, builds the tables, and the
/// far return finds cs = 8.
pub proof fn bsp_setup_ok(m: Mem, y: BspSyms, k: BootKind, r: IMap<int, u64>, ret_pt: u64)
    requires
        bsp_syms_ok(y),
        owns(m, y.pt as int, PT_SIZE),
        owns(m, y.stack_top - 4096, 4096),
    ensures
        ({
            let m2 = bsp_setup_tables(m, y, k, r, ret_pt);
            let mi = boot_info_save(m, y.stack_top as int, k, r);
            let sp = y.stack_top - info_size(k);
            &&& boot_tables_ok(m2, y.pt as int)
            &&& rd(m2, sp - 4, 4) == 8
            &&& rd(m2, sp - 8, 4) == y.long_mode_low
            &&& mem_frame2(mi, m2, y.pt as int, PT_SIZE, sp - 8, 8)
        }),
{
    let (pt, top) = (y.pt as int, y.stack_top as int);
    let sp = top - info_size(k);
    let mi = boot_info_save(m, top, k, r);
    owns_sub(m, m, top - 4096, 4096, top - 32, 32);
    boot_info_ok(m, top, k, r);
    owns_sub(m, mi, top - 4096, 4096, sp - 8, 8);
    owns_sub(m, mi, pt, PT_SIZE, pt, PT_SIZE);
    pow256_values();
    let m2 = bsp_setup_tables(m, y, k, r, ret_pt);
    if k is Linux64 {
        let m1 = wr64(mi, sp - 8, ret_pt);
        wr64_ok(mi, sp - 8, ret_pt);
        owns_sub(mi, m1, pt, PT_SIZE, pt, PT_SIZE);
        boot_page_tables_ok(m1, pt);
        let mt = boot_page_tables(m1, pt);
        owns_sub(mi, mt, sp - 8, 8, sp - 8, 8);
        let v = y.long_mode_low as u64 | (8u64 << 32);
        wr64_ok(mt, sp - 8, v);
        let l = y.long_mode_low;
        assert((l as u64 | (8u64 << 32)) == add(0x8_0000_0000, l as u64)) by (bit_vector);
        rd_split(m2, sp - 8);
        rd_bound(m2, sp - 8, 4);
        rd_bound(m2, sp - 4, 4);
        tables_frame(mt, m2, pt, sp - 8, 8);
        assert forall|b: int| !(pt <= b < pt + PT_SIZE) && !(sp - 8 <= b < sp) implies #[trigger] m2[b]
            == mi[b] by {
            assert(mt[b] == m1[b] && m1[b] == mi[b]);
        }
    } else {
        let a = sp - 8;
        let m1 = wr(mi, sp - 4, 4, 24);
        wr_at(mi, sp - 4, 4, 24);
        owns_sub(mi, mi, a, 8, sp - 4, 4);
        let m1b = wr(m1, a, 4, y.protected_mode as nat);
        owns_sub(mi, m1, a, 8, a, 4);
        wr_at(m1, a, 4, y.protected_mode as nat);
        let m1c = wr(m1b, sp - 4, 4, ret_pt as u32 as nat);
        owns_sub(mi, m1b, a, 8, sp - 4, 4);
        wr_at(m1b, sp - 4, 4, ret_pt as u32 as nat);
        owns_sub(mi, m1c, pt, PT_SIZE, pt, PT_SIZE);
        boot_page_tables_ok(m1c, pt);
        let mt = boot_page_tables(m1c, pt);
        let mu = wr(mt, sp - 4, 4, 8);
        owns_sub(mi, mt, a, 8, sp - 4, 4);
        wr_at(mt, sp - 4, 4, 8);
        rd_wr_same(mt, sp - 4, 4, 8);
        owns_sub(mi, mu, a, 8, a, 4);
        wr_at(mu, a, 4, y.long_mode_low as nat);
        rd_wr_same(mu, a, 4, y.long_mode_low as nat);
        rd_wr_other(mu, a, 4, y.long_mode_low as nat, sp - 4, 4);
        assert(m2 == wr(mu, a, 4, y.long_mode_low as nat));
        assert forall|b: int| !(a <= b < a + 8) implies #[trigger] m2[b] == mt[b] by {
            assert(mu[b] == mt[b]);
        }
        tables_frame(mt, m2, pt, a, 8);
        assert forall|b: int| !(pt <= b < pt + PT_SIZE) && !(sp - 8 <= b < sp) implies #[trigger] m2[b]
            == mi[b] by {
            assert(mt[b] == m1c[b] && m1c[b] == m1b[b] && m1b[b] == m1[b] && m1[b] == mi[b]);
        }
    }
}

/// Writes elsewhere leave the page tables alone.
pub proof fn tables_frame(m: Mem, m2: Mem, pt: int, a: int, n: int)
    requires
        boot_tables_ok(m, pt),
        forall|b: int| !(a <= b < a + n) ==> #[trigger] m2[b] == m[b],
        apart(pt, PT_SIZE, a, n),
    ensures
        boot_tables_ok(m2, pt),
{
    assert forall|k: int| 0 <= k < 0x600 implies #[trigger] rd64(m2, pt + 8 * k) & !PTE_AD
        == upper_words(pt)[k] by {
        rd_eq(m, m2, pt + 8 * k, 8);
        assert(rd64(m, pt + 8 * k) & !PTE_AD == upper_words(pt)[k]);
    }
    assert forall|i: int| 0 <= i < 2048 implies rd64(m2, pt + 0x3000 + 8 * i) & !PTE_AD
        == #[trigger] l2_entries()[i] by {
        rd_eq(m, m2, pt + 0x3000 + 8 * i, 8);
    }
}

pub proof fn bsp_bits(sp: u64, v: u64, f: u64, fl: u64, c0: u64, c4: u64, e: u64)
    ensures
        sp < 0x8000_0000 ==> sp | KERNEL_VMA == KERNEL_VMA + sp,
        edx_eax(v) == v,
        flags_ok(fl, f & !IF & !DF) ==> fl & IF == 0 && fl & DF == 0,
        (c0 | PG) & PG != 0 && (c4 | PAE_PGE) & 0x20 != 0 && (e | LME_LMA) & 0x500 == 0x500,
        c0 & PG != 0 ==> c0 | PG == c0,
        e & 0x500 == 0x500 ==> e | LME_LMA == e,
{
    assert(sp < 0x8000_0000 ==> sp | 0xFFFF_FFFF_8000_0000 == add(0xFFFF_FFFF_8000_0000, sp)) by (bit_vector);
    assert((((v >> 32) & 0xFFFF_FFFF) << 32) | (v & 0xFFFF_FFFF) == v) by (bit_vector);
    assert(fl & !0x8D5u64 == (f & !0x200u64 & !0x400u64) & !0x8D5u64 ==> fl & 0x200 == 0 && fl & 0x400 == 0) by (bit_vector);
    assert((c0 | 0x8000_0000) & 0x8000_0000 != 0 && (c4 | 0xA0) & 0x20 != 0 && (e | 0x500) & 0x500 == 0x500) by (bit_vector);
    assert(c0 & 0x8000_0000 != 0 ==> c0 | 0x8000_0000 == c0) by (bit_vector);
    assert(e & 0x500 == 0x500 ==> e | 0x500 == e) by (bit_vector);
}

/// Memory at the call into Rust, for `mb` = after .bss was cleared.
pub proof fn bsp_mem_ok(m: Mem, y: BspSyms, k: BootKind, r: IMap<int, u64>, ret_pt: u64, ret: u64)
    requires
        bsp_syms_ok(y),
        owns(m, y.pt as int, PT_SIZE),
        owns(m, y.stack_top - 4096, 4096),
        owns(m, y.bss as int, y.bss_len as int),
    ensures
        ({
            let (pt, top, bss, n) = (y.pt as int, y.stack_top as int, y.bss as int, y.bss_len as int);
            let sp = top - info_size(k);
            let mi = boot_info_save(m, top, k, r);
            let m0 = bsp_setup_tables(m, y, k, r, ret_pt);
            let mb = fill(m0, bss, y.bss_len, 0);
            let m2 = wr64(mb, top - 8, ret);
            &&& rd(m0, sp - 4, 4) == 8
            &&& rd64(mb, sp) == rd64(mi, sp) && rd64(mb, sp + 8) == rd64(mi, sp + 8)
            &&& info_size(k) == 24 ==> rd64(mb, sp + 16) == rd64(mi, sp + 16)
            &&& boot_tables_ok(m2, pt)
            &&& rd64(m2, top - 8) == ret
            &&& forall|b: int| bss <= b < bss + n ==> #[trigger] m2[b] == 0
            &&& m2.dom() == m.dom()
            &&& forall|b: int|
                !(pt <= b < pt + PT_SIZE) && !(top - 32 <= b < top) && !(bss <= b < bss + n)
                    ==> #[trigger] m2[b] == m[b]
        }),
{
    hide(boot_info_save);
    hide(bsp_setup_tables);
    hide(boot_tables_ok);
    let (pt, top, bss, n) = (y.pt as int, y.stack_top as int, y.bss as int, y.bss_len as int);
    let sp = top - info_size(k);
    let mi = boot_info_save(m, top, k, r);
    owns_sub(m, m, top - 4096, 4096, top - 32, 32);
    boot_info_ok(m, top, k, r);
    bsp_setup_ok(m, y, k, r, ret_pt);
    let m0 = bsp_setup_tables(m, y, k, r, ret_pt);
    let mb = fill(m0, bss, y.bss_len, 0);
    owns_sub(m, m0, bss, n, bss, n);
    fill_ok(m0, bss, y.bss_len, 0);
    tables_frame(m0, mb, pt, bss, n);
    assert forall|b: int| sp <= b < top implies #[trigger] mb[b] == mi[b] by {
        assert(m0[b] == mi[b]);
    }
    rd_eq(mi, mb, sp, 8);
    rd_eq(mi, mb, sp + 8, 8);
    if info_size(k) == 24 {
        rd_eq(mi, mb, sp + 16, 8);
    }
    let m2 = wr64(mb, top - 8, ret);
    owns_sub(m, mb, top - 4096, 4096, top - 8, 8);
    wr64_ok(mb, top - 8, ret);
    tables_frame(mb, m2, pt, top - 8, 8);
    assert forall|b: int| bss <= b < bss + n implies #[trigger] m2[b] == 0 by {
        assert(mb[b] == 0);
    }
    assert forall|b: int|
        !(pt <= b < pt + PT_SIZE) && !(top - 32 <= b < top) && !(bss <= b < bss + n) implies
        #[trigger] m2[b] == m[b] by {
        assert(mb[b] == m0[b] && m0[b] == mi[b] && mi[b] == m[b]);
    }
}

/// boot_gdtr read during setup, and the table at the end.
pub proof fn bsp_gdt_ok(m: Mem, y: BspSyms, k: BootKind, r: IMap<int, u64>, ret_pt: u64)
    requires
        bsp_syms_ok(y),
        boot_gdt_ok(m, y.gdtr as int),
        owns(m, y.pt as int, PT_SIZE),
        owns(m, y.stack_top - 4096, 4096),
    ensures
        rd(boot_info_save(m, y.stack_top as int, k, r), y.gdtr + 2, 4) == y.gdt,
        rd64(bsp_setup_tables(m, y, k, r, ret_pt), y.gdtr + 2) == y.gdt,
{
    hide(boot_info_save);
    hide(bsp_setup_tables);
    hide(boot_tables_ok);
    let (a, top) = (y.gdtr as int, y.stack_top as int);
    let mi = boot_info_save(m, top, k, r);
    let m0 = bsp_setup_tables(m, y, k, r, ret_pt);
    owns_sub(m, m, top - 4096, 4096, top - 32, 32);
    boot_info_ok(m, top, k, r);
    bsp_setup_ok(m, y, k, r, ret_pt);
    assert forall|b: int| a <= b < a + GDT_AREA implies #[trigger] m0[b] == m[b] && mi[b] == m[b] by {
        assert(mi[b] == m[b]);
    }
    assert forall|b: int| a <= b < a + GDT_AREA implies #[trigger] mi[b] == m[b] by {
        assert(m0[b] == m[b]);
    }
    rd_eq(m, m0, a + 2, 8);
    rd_eq(m, mi, a + 2, 8);
    rd_split(mi, a + 2);
    rd_bound(mi, a + 2, 4);
}

pub proof fn bsp_boot_ok(s: Mach, y: BspSyms, k: BootKind, ret_pt: u64, ret: u64, fsb: u64, fl: u64, hw: Mem, s2: Mach)
    requires
        bsp_boot_req(s, y, k),
        bsp_boot_asm(s, y, k, ret_pt, ret, fsb, fl, hw, s2),
    ensures
        bsp_boot_ens(s, y, k, ret, s2),
{
    hide(boot_info_save);
    hide(bsp_setup_tables);
    hide(boot_tables_ok);
    hide(boot_maps);
    hide(walk);
    hide(edx_eax);
    let (pt, top) = (y.pt as int, y.stack_top as int);
    let sp = top - info_size(k);
    let m = s.c.mem;
    owns_sub(m, m, top - 4096, 4096, top - 32, 32);
    boot_info_ok(m, top, k, s.c.r);
    bsp_mem_ok(m, y, k, s.c.r, ret_pt, ret);
    let m1 = wr64(
        fill(bsp_setup_tables(m, y, k, s.c.r, ret_pt), y.bss as int, y.bss_len, 0),
        top - 8,
        ret,
    );
    let m2 = s2.c.mem;
    ad_ok(m1, m2, pt);
    rd_eq(m1, m2, top - 8, 8);
    assert forall|b: int| y.bss <= b < y.bss + y.bss_len implies #[trigger] m2[b] == 0 by {
        assert(m1[b] == 0);
    }
    assert forall|b: int|
        !(pt <= b < pt + PT_SIZE) && !(top - 32 <= b < top) && !(y.bss <= b < y.bss + y.bss_len)
            implies #[trigger] m2[b] == m[b] by {
        assert(m1[b] == m[b]);
    }
    let c = s.c.sys;
    bsp_bits(sp as u64, y.cpu_local_va, s.c.rflags, fl, c[CR0], c[CR4], c[EFER]);
    boot_maps_ok(m2, pt);
    assert(covers(s2.id, 0, 0x1_0000_0000)) by {
        reveal(boot_maps);
        assert forall|x: int| 0 <= x < 0 + 0x1_0000_0000 implies #[trigger] s2.id.contains(x) by {
            assert(walk(m2, pt, x) == Some(x));
        }
    }
    bsp_gdt_ok(m, y, k, s.c.r, ret_pt);
    boot_gdt_frame(m, m2, y.gdtr as int);
    assert(walk(m2, pt, KERNEL_VMA + (top - 8)) == Some(top - 8)) by {
        reveal(boot_maps);
    }
    assert(s2.c.sys.dom() =~= c.dom());
}

/// The transcription is not contradictory: from every state that meets the
/// premise, with a right magic number, some run reaches Rust.
pub proof fn bsp_boot_runs(s: Mach, y: BspSyms, k: BootKind, ret_pt: u64, ret: u64) -> (r: (u64, Mem, Mach))
    requires
        bsp_boot_req(s, y, k),
        magic_ok(k, s.c.r),
    ensures
        bsp_boot_asm(s, y, k, ret_pt, ret, 0, r.0, r.1, r.2),
{
    hide(boot_info_save);
    hide(bsp_setup_tables);
    hide(boot_tables_ok);
    hide(edx_eax);
    let top = y.stack_top as int;
    let sp = top - info_size(k);
    let m = s.c.mem;
    owns_sub(m, m, top - 4096, 4096, top - 32, 32);
    boot_info_ok(m, top, k, s.c.r);
    bsp_mem_ok(m, y, k, s.c.r, ret_pt, ret);
    bsp_gdt_ok(m, y, k, s.c.r, ret_pt);
    let mb = fill(bsp_setup_tables(m, y, k, s.c.r, ret_pt), y.bss as int, y.bss_len, 0);
    let hw = wr64(mb, top - 8, ret);
    let fl = s.c.rflags & !IF & !DF;
    let (tgt, a0, a1) = boot_args(k, y, s.c.r);
    let r = s.c.r.insert(RBP, 0).insert(RSP, ((sp as u64 | KERNEL_VMA) + info_size(k) - 8) as u64).insert(
        RDI,
        a0,
    ).insert(RSI, if a1 is Some { a1->0 } else { s.c.r[RSI] });
    let s2 = Mach {
        c: Cpu {
            r,
            mem: hw,
            rflags: fl,
            sys: bsp_mode_asm(s.c.sys, y.pt, k).insert(FS_BASE, 0).insert(GS_BASE, edx_eax(y.cpu_local_va)),
            ..s.c
        },
        rip: tgt,
        cs: 8,
        ss: 0,
        gdt: y.gdt,
        id: ident(hw, y.pt as int),
        ..s
    };
    assert(ad_updated(hw, hw, y.pt as int));
    (fl, hw, s2)
}

/// From the setup code's jump to Rust: the entry premise of bsp_boot holds
/// at the target, and __linux_boot gets the boot_params the setup code had.
pub proof fn linux_params_arrive(a: Mach, params: u64, y: BspSyms, x64: bool, b: Mach, ret: u64, c: Mach)
    requires
        x64 ==> enter_kernel64_ens(a, y.img.linux64, params, y.img, b),
        !x64 ==> params <= u32::MAX && enter_kernel32_ens(a, y.img.linux32 as u32, params as u32, y.img, b),
        bsp_boot_ens(b, y, if x64 { BootKind::Linux64 } else { BootKind::Linux32 }, ret, c),
    ensures
        boot_entry_ok(b, y, if x64 { BootKind::Linux64 } else { BootKind::Linux32 }),
        c.rip == y.linux_va && c.c.r[RDI] == params,
        params < 0x1_0000_0000 ==> walk(c.c.mem, y.pt as int, params as int) == Some(params as int),
{
    hide(walk);
    hide(boot_tables_ok);
}

/// The bytes of the file at boot_gdtr are the table.
pub open spec fn gdt_in_image(l: Segs, gdtr: int) -> bool {
    forall|m: Mem| #[trigger] image_loaded(m, l) ==> boot_gdt_ok(m, gdtr)
}

/// `kimage0` of such a memory is an image with the table in it.
pub proof fn gdt_in_image0(m: Mem)
    requires
        boot_gdt_ok(m, 0x800_14F0),
    ensures
        gdt_in_image(kimage0(m).segs, 0x800_14F0),
{
    let (l, g) = (kimage0(m).segs, 0x800_14F0int);
    assert forall|m2: Mem| #[trigger] image_loaded(m2, l) implies boot_gdt_ok(m2, g) by {
        assert(l[0].0 == 0x800_1000 && l[0].1.len() == 0x4_9000);
        assert(segs_cover(l, 0x800_1000, 0x4_9000));
        image_owns(m2, l, 0x800_1000, 0x4_9000, g, GDT_AREA);
        assert forall|b: int| g <= b < g + GDT_AREA implies #[trigger] m2[b] == m[b] by {
            assert(m2[l[0].0 + (b - 0x800_1000)] == l[0].1[b - 0x800_1000]);
        }
        rd_eq(m, m2, g, 2);
        rd_eq(m, m2, g + 2, 8);
        rd_eq(m, m2, g + 16, 8);
        rd_eq(m, m2, g + 24, 8);
        rd_eq(m, m2, g + 32, 8);
        rd_eq(m, m2, g + 40, 8);
    }
}

/// The setup code's jump gives bsp_boot its whole premise. What is left to
/// the loader is the layout (`bsp_syms_ok`), the table in the file, and .bss.
pub proof fn setup_to_bsp(a: Mach, e: int, p: int, y: BspSyms, x64: bool, b: Mach)
    requires
        x64 ==> enter_kernel64_req(a, e, p, y.img) && enter_kernel64_ens(a, a.c.r[e], a.c.r[p], y.img, b),
        !x64 ==> enter_kernel32_req(a, e, p, y.img) && enter_kernel32_ens(a, a.c.r[e] as u32, a.c.r[p] as u32, y.img, b),
        legal(a.c, CR0) && legal(a.c, CR3) && legal(a.c, CR4) && legal(a.c, EFER) && legal(a.c, FS_BASE) && legal(a.c, GS_BASE),
        bsp_syms_ok(y),
        gdt_in_image(y.img.segs, y.gdtr as int),
        owns(a.c.mem, y.bss as int, y.bss_len as int),
        y.img.boot <= y.stack_top - 4096,
    ensures
        bsp_boot_req(b, y, if x64 { BootKind::Linux64 } else { BootKind::Linux32 }),
{
    let (k, n) = (y.img, y.img.boot_end - y.img.boot);
    image_owns(b.c.mem, k.segs, k.boot, n, y.pt as int, PT_SIZE);
    image_owns(b.c.mem, k.segs, k.boot, n, y.stack_top - 4096, 4096);
}

/// `jmp halt` in 32-bit code: `halt` is linked at KERNEL_VMA + lma, and the
/// 32-bit eip wraps to a different physical address.
pub proof fn bsp_halt_wraps(lma: int)
    requires
        0 <= lma < 0x8000_0000,
    ensures
        (KERNEL_VMA + lma) % 0x1_0000_0000 == 0x8000_0000 + lma,
        (KERNEL_VMA + lma) % 0x1_0000_0000 != lma,
{
}

pub proof fn bsp_boot_sat() -> (r: (Mach, BspSyms))
    ensures
        bsp_boot_req(r.0, r.1, BootKind::Multiboot2),
{
    let m = boot_gdt_make(cpu0().mem, 0x800_14F0);
    kimage0_loaded(m);
    let y = BspSyms {
        img: kimage0(m),
        gdtr: 0x800_14F0,
        pt: 0x800_2000,
        stack_top: 0x804_A000,
        gdt: 0x800_1500,
        protected_mode: 0x800_1280,
        long_mode_low: 0x800_9000,
        bss: 0x900_0000,
        bss_len: 0x1000,
        cpu_local_va: 0xFFFF_FFFF_88F0_0000,
        linux_va: 0xFFFF_FFFF_8810_0000,
        multiboot_va: 0xFFFF_FFFF_8810_1000,
        multiboot2_va: 0xFFFF_FFFF_8810_2000,
        pvh_va: 0xFFFF_FFFF_8810_3000,
    };
    assert(1u64 & 1 == 1 && 1u64 & 0x8000_0000 == 0 && 0u64 & 0x1000 == 0) by (bit_vector);
    (Mach { c: Cpu { mem: m, ..setsys(cpu0(), CR0, 1) }, rip: 0x800_1248, ..mach0() }, y)
}

// ---- ap_boot.S ----

/// AP_BOOT_START_PA, also the SIPI vector 8.
pub spec const AP_CODE: int = 0x8000;

/// Start of the linear mapping of physical memory.
pub spec const LINEAR: int = 0xFFFF_8000_0000_0000;

pub ghost struct ApSyms {
    pub code: Seq<u8>,  // the .ap_boot section as linked
    pub long_entry: u64,  // ap_boot_from_long_mode
    pub ap_gdtr: u64,
    pub tmp_words: Seq<u64>,  // the descriptors in ap_gdt, before the CPU sets Accessed
    pub kern: (int, int),  // physical range of .text, .data and .bss
    pub gdtr: u64,  // boot_gdtr
    pub gdt: u64,  // gdt in bsp_boot.S
    pub root_cell: u64,  // __boot_page_table_pointer, 4 bytes, at its low copy
    pub arr_cell: u64,  // __ap_boot_info_array_pointer
    pub tail_cell: u64,  // __ap_boot_cpu_id_tail
    pub entry: u64,  // ap_early_entry
    pub tmp_gdt: u64,  // ap_gdt, 24 bytes, used from real mode
}

/// The i-th `PerApRawInfo`: stack top and CPU-local base.
pub open spec fn ap_slot(m: Mem, arr: int, i: int) -> (u64, u64) {
    (rd64(m, arr + i * 16), rd64(m, arr + i * 16 + 8))
}

/// The copy of .ap_boot at 0x8000, except the root cell, which the BSP fills
/// in afterwards, and ap_gdt, where the CPU sets Accessed bits.
pub open spec fn ap_code_at(m: Mem, y: ApSyms) -> bool {
    forall|b: int|
        AP_CODE <= b < AP_CODE + y.code.len() && !(y.root_cell <= b < y.root_cell + 4) && !(y.tmp_gdt <= b
            < y.tmp_gdt + 24) ==> #[trigger] m.dom().contains(b) && m[b] == y.code[b - AP_CODE]
}

/// `map` sends `[va, va + n)` to `[pa, pa + n)`.
pub open spec fn maps_to(map: IMap<int, int>, va: int, n: int, pa: int) -> bool {
    forall|x: int| va <= x < va + n ==> #[trigger] map.dom().contains(x) && map[x] == pa + (x - va)
}

/// What the AP needs from the tables at the new root: the code at 0x8000 and
/// the GDT at the same addresses, and the kernel at KERNEL_VMA.
pub open spec fn ap_map_ok(map: IMap<int, int>, y: ApSyms) -> bool {
    &&& maps_to(map, AP_CODE, y.code.len() as int, AP_CODE)
    &&& maps_to(map, y.gdt as int, 32, y.gdt as int)
    &&& maps_to(map, KERNEL_VMA + y.kern.0, y.kern.1 - y.kern.0, y.kern.0)
}

/// The tables whose root the BSP stored in the root cell.
pub open spec fn new_root(m: Mem, y: ApSyms) -> int {
    rd(m, y.root_cell as int, 4) as int
}

/// Execution starts at the entry point, and the addresses it uses before the
/// new tables are loaded mean what the code expects.
pub open spec fn ap_entry_ok(s: Mach, y: ApSyms, from_real: bool) -> bool {
    if from_real {
        s.cs == 0x800 && s.rip == 0  // SIPI vector 8
    } else {
        &&& s.rip == y.long_entry
        &&& covers(s.id, AP_CODE, y.code.len() as int)
        &&& covers(s.id, y.gdtr as int, GDT_AREA)
    }
}

/// The table used between real mode and 64-bit mode.
pub open spec fn ap_tmp_gdt_ok(m: Mem, y: ApSyms) -> bool {
    &&& owns(m, y.ap_gdtr as int, 10)
    &&& rd(m, y.ap_gdtr as int, 2) == 23 && rd64(m, y.ap_gdtr + 2) == y.tmp_gdt
    &&& y.tmp_words.len() == 3 && flat_desc(y.tmp_words[1]) && flat_desc(y.tmp_words[2])
}

pub open spec fn ap_premise(s: Mach, y: ApSyms, from_real: bool) -> bool {
    &&& ap_entry_ok(s, y, from_real)
    &&& ap_code_at(s.c.mem, y)
    &&& from_real ==> ap_tmp_gdt_ok(s.c.mem, y)
    &&& boot_gdt_ok(s.c.mem, y.gdtr as int)
    &&& s.tables.dom().contains(new_root(s.c.mem, y))
    &&& ap_map_ok(s.tables[new_root(s.c.mem, y)], y)
}

// @site src/arch/x86/boot/mod.rs:47 level=derived name=ap_boot
// 作用: 其他 CPU 的入口, 分实模式 (SIPI) 和 64 位模式 (ACPI 唤醒邮箱) 两个. 装入启动 CPU 准备的 GDT 和页表, 进入 64 位模式, 用 lock xadd 领取一个 CPU 编号, 按编号取自己的栈和 CPU-local 基址, 调用 ap_early_entry(编号).
// 前提: 启动 CPU 已把这段代码复制到物理地址 0x8000 (ap_code_at), 写好页表根, 信息数组的地址和内容. boot_gdtr 指向的 GDT 和 bsp_boot 留下的一样. 领到的编号 id 满足 1 <= id < num_cpus. 该项的栈顶按 16 对齐. CR4.LA57 = 0.
// 前提: 新页表恒等映射 0x8000 处的代码和 GDT, 在 KERNEL_VMA 处映射内核镜像 (ap_map_ok), 在线性映射区映射信息数组和本 CPU 的栈.
// 前提 (实模式入口): 从 CS:IP = 0x800:0 开始 (SIPI 向量 8), CR0 的 PE 和 PG 都为 0; ap_gdtr 指向 ap_gdt, 其中两个描述符是平坦的.
// 前提 (64 位入口): 已在 64 位模式, 从 ap_boot_from_long_mode 开始, 当前页表恒等映射 0x8000 处的代码, boot_gdtr 和 GDT.
// 保证: 到达入口时 rdi = id; rsp 是数组第 id-1 项的栈顶减 8, 栈顶下方是返回地址, 栈按 ABI 对齐; GS 基址是该项的 CPU-local 地址; rbp = 0; CR3 是启动 CPU 给出的页表根; NXE, PAE, PGE, 分页都已打开; IF = 0, DF = 0.
// 保证: 计数器加 1, 所以每个 CPU 领到的编号都不同 (ap_ids_distinct). 除计数器和自己栈顶的 8 字节外内存不变, 所以下一个 AP 需要的代码和 GDT 仍在. CR0 只多了 PE 和 PG.
// 保证: 接在 bsp_boot 后面, 只要启动 CPU 把自己的 CR3 写进页表根, 不改 GDT, 对页表只增不减, GDT 和 ap_map_ok 两条前提就成立, 低 4 GiB 内的数组和栈也已映射 (bsp_to_ap). 一个 AP 启动后, 只要共用的内存没有别的改动, 下一个编号不越界且它的栈合格, 前提再次成立 (ap_boot_next).
// 注意: 新页表的映射取自幽灵状态 Mach.tables 中页表根对应的一项, 没有从 CR3 指向的内存走表算出来. 启动 CPU 后来在 mm/frame/meta.rs 里加的线性映射没有规约.
// 注意: "写入对本 CPU 可见"没有单独的前提, 因为模型里没有写缓冲. s.c.mem 就是本 CPU 读到的内存, 对它内容的各条前提已经包含可见性. TLB 的内容不作保证.
// 注意: 64 位入口在换页表之前就读镜像里的 boot_gdtr (在 0x8001000 之后). ACPI 规范只承诺恒等映射唤醒向量所在的一页, 没有承诺这个地址, 所以这条前提靠固件的实际做法. 规范原文没有取到, 依据是搜索摘要.
// 注意: 从换 GDT 到 Rust 装好 IDT 之间没有可用的 IDT. 这段时间来 NMI 或 #MC, 机器多半会三重故障 (推断, 没有试过). 规约只描述没有 NMI 的情形.
// 注意: 计数器被多个 CPU 同时修改, 这里把 lock xadd 当作一次原子操作. 其他单元在启动期间只读.
// 注意: id < num_cpus 没有检查. INIT 和 SIPI 广播给所有 CPU, num_cpus 却来自 MADT 中可用的项. 若有 CPU 没被计入, 它会读到数组之外.
// 注意: 页表根只读 4 字节, 启动 CPU 写入时已检查它在 4 GiB 以下.
// 注意: CR0 的 CD 和 NW 没有清除, 保持入口时的值, AP 是否打开缓存取决于固件. x2APIC 模式下发 SIPI 之前没有内存屏障, 数据可见实际上靠长时间的忙等.
// 注意: CPU 装入段寄存器时会把 ap_gdt 中描述符的访问位置 1, 使用页表时会置访问位和脏位. 这些字节不算在调用者的内存里.
// 注意: 内存按虚拟地址编号, 低端的单元用恒等映射访问. 实模式和保护模式之间的跳转, 段选择子, 临时 GDT 没有逐条列出.
/// Control registers after the mode switch. `from_real` selects the entry point.
pub open spec fn ap_mode_asm(c: IMap<int, u64>, root: u64, from_real: bool) -> IMap<int, u64> {
    let e = c[EFER] | NXE;  // or eax, IA32_EFER_BIT_NXE; wrmsr
    let c1 = c.insert(CR4, c[CR4] | PAE_PGE).insert(CR3, root);  // mov cr4, eax; mov cr3, eax
    if from_real {
        c1.insert(EFER, e | LME_LMA)  // or eax, IA32_EFER_BIT_LME; wrmsr
            .insert(CR0, c[CR0] | 1 | PG)  // or eax, CR0_BIT_PE; or eax, CR0_BIT_PG
    } else {
        c1.insert(EFER, e)
    }
}

/// `id` is what the xadd read, `ret` the return address of the call, `fsb`
/// the FS base left by `mov fs, ax`, `fl` the final RFLAGS.
pub open spec fn ap_boot_asm(s: Mach, y: ApSyms, from_real: bool, id: u64, ret: u64, fsb: u64, fl: u64, s2: Mach) -> bool {
    let root = rd(s.c.mem, y.root_cell as int, 4) as u64;  // mov eax, __boot_page_table_pointer
    let m = wr64(s.c.mem, y.tail_cell as int, (id + 1) as u64);  // mov rdi, 1; lock xadd [__ap_boot_cpu_id_tail], rdi
    let rbx = rd64(m, y.arr_cell as int);  // mov rbx, [rip + __ap_boot_info_array_pointer]
    let rax = id * 16;  // mov rax, rdi; shl rax, 4
    let top = rd64(m, rbx + rax - 16);  // mov rsp, [rbx + rax - 16]
    let gs = rd64(m, rbx + rax - 8);  // mov rax, [rbx + rax - 8]; wrmsr
    let gdt = if from_real { rd(s.c.mem, y.gdtr + 2, 4) as u64 } else { rd64(s.c.mem, y.gdtr + 2) };  // lgdt [boot_gdtr]
    ap_premise(s, y, from_real) ==> {
    &&& id == rd64(s.c.mem, y.tail_cell as int)
    &&& s2.c.r[RDI] == id
    &&& s2.c.r[RBP] == 0  // xor rbp, rbp
    &&& s2.c.r[RSP] == (top - 8) as u64
    &&& !from_real ==> only_regs(s.c.r, s2.c.r, iset![RAX, RBX, RCX, RDX, RSP, RBP, RDI])
    &&& flags_ok(fl, s.c.rflags & !IF & !DF)  // cli; cld
    &&& s2 == (Mach {
        c: Cpu {
            r: s2.c.r,
            mem: wr64(m, top - 8, ret),  // mov rax, offset ap_early_entry; call rax
            rflags: fl,
            sys: ap_mode_asm(s.c.sys, root, from_real).insert(FS_BASE, fsb).insert(GS_BASE, edx_eax(gs)),
            ..s.c
        },
        rip: y.entry,
        cs: 8,  // retf / ljmp 0x8
        ss: 0,  // mov ax, 0; mov ss, ax
        gdt,
        flat: s2.flat,
        id: ISet::new(|x: int| s.tables[root as int].dom().contains(x) && s.tables[root as int][x] == x),  // mov cr3
        ..s
    })
    }
}

/// What one AP brings with it: its mode and where it starts.
pub open spec fn ap_cpu_ok(s: Mach, y: ApSyms, from_real: bool) -> bool {
    let c = s.c.sys;
    &&& legal(s.c, CR0) && legal(s.c, CR3) && legal(s.c, CR4) && legal(s.c, EFER)
    &&& legal(s.c, FS_BASE) && legal(s.c, GS_BASE)
    &&& c[CR4] & LA57 == 0
    &&& from_real ==> c[CR0] & 1 == 0 && c[CR0] & PG == 0
    &&& !from_real ==> c[CR0] & 1 == 1 && c[CR0] & PG != 0 && c[EFER] & 0x500 == 0x500
    &&& ap_entry_ok(s, y, from_real)
}

/// The boot stack in the slot of number `id`: ours, in the linear mapping,
/// and away from the array.
pub open spec fn ap_stack_ok(m: Mem, map: IMap<int, int>, arr: int, num_cpus: u64, id: int) -> bool {
    let top = ap_slot(m, arr, id - 1).0;
    &&& top % 16 == 0 && owns(m, top - 8, 8)
    &&& LINEAR <= top - 8 && top <= KERNEL_VMA
    &&& maps_to(map, top - 8, 8, top - 8 - LINEAR)
    &&& apart(top - 8, 8, arr, (num_cpus - 1) * 16)
}

pub open spec fn ap_boot_req(s: Mach, y: ApSyms, from_real: bool, num_cpus: u64) -> bool {
    let m = s.c.mem;
    let (arr, tail) = (rd64(m, y.arr_cell as int) as int, y.tail_cell as int);
    let id = rd64(m, tail);
    let map = s.tables[new_root(m, y)];
    &&& ap_cpu_ok(s, y, from_real)
    &&& owns(m, y.root_cell as int, 4) && owns(m, y.arr_cell as int, 8) && owns(m, tail, 8)
    &&& 1 <= id < num_cpus  // not checked by the code
    &&& num_cpus <= 0x1_0000_0000
    &&& owns(m, arr, (num_cpus - 1) * 16)
    &&& apart(tail, 8, y.arr_cell as int, 8)
    &&& ap_stack_ok(m, map, arr, num_cpus, id as int)
    &&& not_owned(m, y.tmp_gdt as int, 24)  // the CPU sets Accessed bits there
    &&& ap_premise(s, y, from_real)
    // the copy holds the root cell, ap_gdtr and ap_gdt, and stays below the linear mapping
    &&& y.code.len() <= 0x1000
    &&& AP_CODE <= y.root_cell && y.root_cell + 4 <= AP_CODE + y.code.len()
    &&& AP_CODE <= y.ap_gdtr && y.ap_gdtr + 10 <= AP_CODE + y.code.len()
    &&& AP_CODE <= y.tmp_gdt && y.tmp_gdt + 24 <= AP_CODE + y.code.len()
    &&& AP_CODE < y.long_entry < AP_CODE + y.code.len()
    &&& y.tmp_words == seq![0u64, 0x00CF_9A00_0000_FFFF, 0x00CF_9200_0000_FFFF]
    &&& y.gdt == y.gdtr + 16 && y.gdtr + GDT_AREA <= 0x8000_0000
    // the counter, the array pointer and ap_early_entry are in the kernel image
    &&& 0 <= y.kern.0 && y.kern.1 <= 0x8000_0000
    &&& KERNEL_VMA + y.kern.0 <= tail && tail + 8 <= KERNEL_VMA + y.kern.1
    &&& KERNEL_VMA + y.kern.0 <= y.arr_cell && y.arr_cell + 8 <= KERNEL_VMA + y.kern.1
    &&& KERNEL_VMA + y.kern.0 <= y.entry < KERNEL_VMA + y.kern.1
    // the array is in the linear mapping
    &&& arr >= LINEAR && arr + (num_cpus - 1) * 16 <= KERNEL_VMA
    &&& maps_to(map, arr, (num_cpus - 1) * 16, arr - LINEAR)
}

pub open spec fn ap_boot_ens(s: Mach, y: ApSyms, num_cpus: u64, ret: u64, s2: Mach) -> bool {
    let (m, m2, c, c2) = (s.c.mem, s2.c.mem, s.c.sys, s2.c.sys);
    let id = s2.c.r[RDI];
    let (top, base) = ap_slot(m, rd64(m, y.arr_cell as int) as int, id - 1);
    &&& id == rd64(m, y.tail_cell as int) && 1 <= id < num_cpus
    &&& rd64(m2, y.tail_cell as int) == id + 1
    &&& s2.rip == y.entry && s2.cs == KERNEL_CS && s2.ss == 0 && s2.gdt == y.gdt
    &&& s2.c.r[RSP] == top - 8 && (s2.c.r[RSP] + 8) % 16 == 0 && rd64(m2, top - 8) == ret
    &&& s2.c.r[RBP] == 0
    &&& s2 == (Mach {
        c: Cpu { r: s2.c.r, mem: s2.c.mem, rflags: s2.c.rflags, sys: s2.c.sys, ..s.c },
        rip: s2.rip,
        cs: s2.cs,
        ss: s2.ss,
        gdt: s2.gdt,
        flat: s2.flat,
        id: s2.id,
        ..s
    })
    &&& c2[GS_BASE] == base
    &&& c2[CR3] == rd(m, y.root_cell as int, 4)
    &&& c2[CR0] & PG != 0 && c2[CR0] & 1 == 1
    &&& c2[CR0] == c[CR0] | 1 | PG
    &&& covers(s2.id, AP_CODE, y.code.len() as int)
    &&& c2[CR4] == c[CR4] | PAE_PGE
    &&& c2[EFER] == c[EFER] | NXE | LME_LMA
    &&& s2.c.rflags & IF == 0 && s2.c.rflags & DF == 0
    &&& mem_frame2(m, m2, y.tail_cell as int, 8, top - 8, 8)
    &&& ap_code_at(m2, y) && boot_gdt_ok(m2, y.gdtr as int)
    &&& ap_tmp_gdt_ok(m, y) ==> ap_tmp_gdt_ok(m2, y)
    &&& c2.dom() == c.dom()
    &&& forall|i: int|
        i != CR0 && i != CR3 && i != CR4 && i != EFER && i != FS_BASE && i != GS_BASE
            ==> #[trigger] c2[i] == c[i]
}

/// Changes outside the low copy leave it alone.
pub proof fn ap_code_frame(m: Mem, m2: Mem, y: ApSyms)
    requires
        ap_code_at(m, y),
        m2.dom() == m.dom(),
        forall|b: int| AP_CODE <= b < AP_CODE + y.code.len() ==> #[trigger] m2[b] == m[b],
    ensures
        ap_code_at(m2, y),
{
}

pub proof fn ap_tmp_gdt_frame(m: Mem, m2: Mem, y: ApSyms)
    requires
        ap_tmp_gdt_ok(m, y),
        m2.dom() == m.dom(),
        forall|b: int| y.ap_gdtr <= b < y.ap_gdtr + 10 ==> #[trigger] m2[b] == m[b],
    ensures
        ap_tmp_gdt_ok(m2, y),
{
    owns_sub(m, m2, y.ap_gdtr as int, 10, y.ap_gdtr as int, 10);
    rd_eq(m, m2, y.ap_gdtr as int, 2);
    rd_eq(m, m2, y.ap_gdtr + 2, 8);
}

pub proof fn ap_boot_ok(s: Mach, y: ApSyms, from_real: bool, num_cpus: u64, id: u64, ret: u64, fsb: u64, fl: u64, s2: Mach)
    requires
        ap_boot_req(s, y, from_real, num_cpus),
        ap_boot_asm(s, y, from_real, id, ret, fsb, fl, s2),
    ensures
        ap_boot_ens(s, y, num_cpus, ret, s2),
{
    let (m, c) = (s.c.mem, s.c.sys);
    let tail = y.tail_cell as int;
    let arr = rd64(m, y.arr_cell as int) as int;
    let m1 = wr64(m, tail, (id + 1) as u64);
    wr64_ok(m, tail, (id + 1) as u64);
    rd64_frame(m, m1, tail, 8, y.arr_cell as int);
    let e = arr + (id - 1) * 16;
    assert(arr + id * 16 - 16 == e && arr + id * 16 - 8 == e + 8);
    assert((id - 1) * 16 + 16 <= (num_cpus - 1) * 16);
    rd64_frame(m, m1, tail, 8, e);
    rd64_frame(m, m1, tail, 8, e + 8);
    let (top, base) = ap_slot(m, arr, id - 1);
    owns_sub(m, m1, top - 8, 8, top - 8, 8);
    wr64_ok(m1, top - 8, ret);
    rd64_frame(m1, s2.c.mem, top - 8, 8, tail);
    assert forall|b: int| !(tail <= b < tail + 8) && !(top - 8 <= b < top) implies #[trigger] s2.c.mem[b]
        == m[b] by {
        assert(m1[b] == m[b]);
    }
    pow256_values();
    rd_bound(m, y.root_cell as int, 4);
    assert(covers(s2.id, AP_CODE, y.code.len() as int)) by {
        assert forall|x: int| AP_CODE <= x < AP_CODE + y.code.len() implies #[trigger] s2.id.contains(x) by {
            assert(s.tables[new_root(m, y)].dom().contains(x));
        }
    }
    boot_gdt_frame(m, s2.c.mem, y.gdtr as int);
    rd_split(m, y.gdtr + 2);
    rd_bound(m, y.gdtr + 2, 4);
    ap_code_frame(m, s2.c.mem, y);
    if ap_tmp_gdt_ok(m, y) {
        ap_tmp_gdt_frame(m, s2.c.mem, y);
    }
    bsp_bits(0, base, s.c.rflags, fl, c[CR0] | 1, c[CR4], c[EFER] | NXE);
    let (c0, ef) = (c[CR0], c[EFER]);
    assert((c0 | 1 | 0x8000_0000) & 1 == 1) by (bit_vector);
    assert(c0 & 1 == 1 && c0 & 0x8000_0000 != 0 ==> c0 | 1 | 0x8000_0000 == c0) by (bit_vector);
    assert(ef & 0x500 == 0x500 ==> (ef | 0x800) | 0x500 == ef | 0x800) by (bit_vector);
    assert(s2.c.sys.dom() =~= c.dom());
}

/// Two CPUs that take their number one after the other get different ones.
pub proof fn ap_ids_distinct(a: Mach, a2: Mach, ra: u64, b: Mach, b2: Mach, rb: u64, y: ApSyms, n: u64)
    requires
        ap_boot_ens(a, y, n, ra, a2),
        ap_boot_ens(b, y, n, rb, b2),
        rd64(b.c.mem, y.tail_cell as int) >= rd64(a2.c.mem, y.tail_cell as int),
    ensures
        a2.c.r[RDI] != b2.c.r[RDI],
{
}

pub proof fn maps_to_sub(map: IMap<int, int>, va: int, n: int, pa: int, b: int, k: int)
    requires
        maps_to(map, va, n, pa),
        va <= b && b + k <= va + n,
    ensures
        maps_to(map, b, k, pa + (b - va)),
{
}

/// What bsp_boot leaves is what the APs need. `c` is the state at the Rust
/// entry, `x` an AP later. The BSP must have stored its own CR3 in the root
/// cell, kept the GDT, and only added mappings to the tables.
pub proof fn bsp_to_ap(s: Mach, y: BspSyms, k: BootKind, ret: u64, c: Mach, x: Mach, a: ApSyms)
    requires
        bsp_syms_ok(y),
        bsp_boot_ens(s, y, k, ret, c),
        new_root(x.c.mem, a) == c.c.sys[CR3],
        x.tables.dom().contains(y.pt as int),
        forall|v: int| 0 <= v <= u64::MAX && (#[trigger] walk(c.c.mem, y.pt as int, v)) is Some ==> x.tables[y.pt as int].dom().contains(v)
            && x.tables[y.pt as int][v] == walk(c.c.mem, y.pt as int, v)->0,
        owns(x.c.mem, y.gdtr as int, GDT_AREA),
        forall|b: int| y.gdtr <= b < y.gdtr + GDT_AREA ==> #[trigger] x.c.mem[b] == c.c.mem[b],
        a.gdtr == y.gdtr && a.gdt == y.gdt,
        a.code.len() <= 0x1000,
        0 <= a.kern.0 && a.kern.1 <= 0x8000_0000,
    ensures
        boot_gdt_ok(x.c.mem, a.gdtr as int),
        ap_map_ok(x.tables[new_root(x.c.mem, a)], a),
        // an array or a stack below 4 GiB
        forall|p: int, n: int| 0 <= p && p + n <= 0x1_0000_0000 ==> #[trigger] maps_to(x.tables[y.pt as int], LINEAR + p, n, p),
{
    hide(walk);
    hide(boot_tables_ok);
    let (m, pt, map) = (c.c.mem, y.pt as int, x.tables[y.pt as int]);
    let g = y.gdtr as int;
    rd_eq(m, x.c.mem, g, 2);
    rd_eq(m, x.c.mem, g + 2, 8);
    rd_eq(m, x.c.mem, g + 16, 8);
    rd_eq(m, x.c.mem, g + 24, 8);
    rd_eq(m, x.c.mem, g + 32, 8);
    rd_eq(m, x.c.mem, g + 40, 8);
    assert(maps_to(map, 0, 0x1_0000_0000, 0)) by {
        assert forall|v: int| 0 <= v < 0 + 0x1_0000_0000 implies #[trigger] map.dom().contains(v) && map[v] == 0 + (v - 0) by {
            assert(walk(m, pt, v) == Some(v));
        }
    }
    let kv = KERNEL_VMA as int;
    assert(maps_to(map, kv, 0x8000_0000, 0)) by {
        assert forall|v: int| kv <= v < kv + 0x8000_0000 implies #[trigger] map.dom().contains(v) && map[v] == 0 + (v - kv) by {
            let q = v - kv;
            assert(walk(m, pt, KERNEL_VMA + q) == Some(q));
        }
    }
    assert(maps_to(map, LINEAR, 0x1_0000_0000, 0)) by {
        assert forall|v: int| LINEAR <= v < LINEAR + 0x1_0000_0000 implies #[trigger] map.dom().contains(v) && map[v] == 0 + (v - LINEAR) by {
            let q = v - LINEAR;
            assert(walk(m, pt, 0xFFFF_8000_0000_0000 + q) == Some(q));
        }
    }
    maps_to_sub(map, 0, 0x1_0000_0000, 0, AP_CODE, a.code.len() as int);
    maps_to_sub(map, 0, 0x1_0000_0000, 0, a.gdt as int, 32);
    if a.kern.0 <= a.kern.1 {
        maps_to_sub(map, kv, 0x8000_0000, 0, kv + a.kern.0, a.kern.1 - a.kern.0);
    }
    assert forall|p: int, n: int| 0 <= p && p + n <= 0x1_0000_0000 implies #[trigger] maps_to(map, LINEAR + p, n, p) by {
        if n > 0 {
            maps_to_sub(map, LINEAR, 0x1_0000_0000, 0, LINEAR + p, n);
        }
    }
}

/// The parts of memory the APs share are the same in `m` and `m2`.
pub open spec fn ap_shared_kept(m: Mem, m2: Mem, y: ApSyms, num_cpus: u64) -> bool {
    let arr = rd64(m, y.arr_cell as int) as int;
    &&& m2.dom() == m.dom()
    &&& forall|b: int|
        AP_CODE <= b < AP_CODE + y.code.len() || y.gdtr <= b < y.gdtr + GDT_AREA || y.tail_cell <= b < y.tail_cell + 8
            || y.arr_cell <= b < y.arr_cell + 8 || arr <= b < arr + (num_cpus - 1) * 16 ==> #[trigger] m2[b] == m[b]
}

/// After one AP the next one (`b`) has its premise, if its number is still in
/// range, its slot is good, and nobody touched what the APs share.
pub proof fn ap_boot_next(s: Mach, y: ApSyms, r0: bool, n: u64, ret: u64, s2: Mach, b: Mach, r1: bool)
    requires
        ap_boot_req(s, y, r0, n),
        ap_boot_ens(s, y, n, ret, s2),
        ap_shared_kept(s2.c.mem, b.c.mem, y, n),
        s2.c.r[RDI] + 1 < n,
        ap_stack_ok(s.c.mem, s.tables[new_root(s.c.mem, y)], rd64(s.c.mem, y.arr_cell as int) as int, n, s2.c.r[RDI] + 1),
        ap_cpu_ok(b, y, r1),
        b.tables == s.tables,
        r1 ==> ap_tmp_gdt_ok(s.c.mem, y),
    ensures
        ap_boot_req(b, y, r1, n),
{
    let (m, m2, mb) = (s.c.mem, s2.c.mem, b.c.mem);
    let (arr, tail, cell) = (rd64(m, y.arr_cell as int) as int, y.tail_cell as int, y.arr_cell as int);
    let id = s2.c.r[RDI];
    rd_eq(m, m2, cell, 8);
    rd_eq(m2, mb, cell, 8);
    rd_eq(m2, mb, tail, 8);
    rd_eq(m, m2, y.root_cell as int, 4);
    rd_eq(m2, mb, y.root_cell as int, 4);
    let e = arr + id * 16;
    assert(id * 16 + 16 <= (n - 1) * 16);
    assert((id + 1 - 1) * 16 == id * 16);
    rd_eq(m, m2, e, 8);
    rd_eq(m2, mb, e, 8);
    let top = ap_slot(m, arr, id as int).0;
    assert(ap_slot(mb, arr, id as int).0 == top);
    owns_sub(m, mb, top - 8, 8, top - 8, 8);
    owns_sub(m, mb, y.root_cell as int, 4, y.root_cell as int, 4);
    owns_sub(m, mb, cell, 8, cell, 8);
    owns_sub(m, mb, tail, 8, tail, 8);
    owns_sub(m, mb, arr, (n - 1) * 16, arr, (n - 1) * 16);
    ap_code_frame(m2, mb, y);
    boot_gdt_frame(m2, mb, y.gdtr as int);
    if r1 {
        ap_tmp_gdt_frame(m2, mb, y);
    }
}

pub proof fn ap_boot_sat() -> (r: (Mach, ApSyms))
    ensures
        ap_boot_req(r.0, r.1, true, 4),
{
    let (tail, cell, arr) = (0xFFFF_FFFF_8860_6B18int, 0xFFFF_FFFF_8860_6B10int, 0xFFFF_8000_0010_0000int);
    let top = 0xFFFF_8000_0020_0000u64;
    let g = 0x800_14F0int;
    pow256_values();
    let m0 = IMap::new(|a: int| !(0x8060 <= a < 0x8078), |a: int| 0u8);
    let m1 = wr64(m0, tail, 1);
    wr64_ok(m0, tail, 1);
    let m2 = wr64(m1, cell, arr as u64);
    wr64_ok(m1, cell, arr as u64);
    let m3 = wr64(m2, arr, top);
    wr64_ok(m2, arr, top);
    let m4 = boot_gdt_make(m3, g);
    let m5 = wr(m4, 0x8080, 2, 23);
    wr_at(m4, 0x8080, 2, 23);
    rd_wr_same(m4, 0x8080, 2, 23);
    let m6 = wr64(m5, 0x8082, 0x8060);
    wr64_ok(m5, 0x8082, 0x8060);
    rd_wr_other(m5, 0x8082, 8, 0x8060, 0x8080, 2);
    assert forall|b: int| g <= b < g + GDT_AREA implies #[trigger] m6[b] == m4[b] by {
        assert(m5[b] == m4[b]);
    }
    boot_gdt_frame(m4, m6, g);
    assert forall|b: int| b >= 0x1_0000_0000 implies #[trigger] m6[b] == m3[b] by {
        assert(m6[b] == m5[b] && m5[b] == m4[b]);
    }
    rd64_frame(m1, m2, cell, 8, tail);
    rd64_frame(m2, m3, arr, 8, tail);
    rd64_frame(m2, m3, arr, 8, cell);
    rd_eq(m3, m6, tail, 8);
    rd_eq(m3, m6, cell, 8);
    rd_eq(m3, m6, arr, 8);
    let y = ApSyms {
        code: Seq::new(0x100, |i: int| m6[AP_CODE + i]),
        long_entry: 0x8004,
        ap_gdtr: 0x8080,
        tmp_words: seq![0u64, 0x00CF_9A00_0000_FFFF, 0x00CF_9200_0000_FFFF],
        kern: (0x804_A000, 0x890_0000),
        gdtr: 0x800_14F0,
        gdt: 0x800_1500,
        root_cell: 0x80E0,
        arr_cell: cell as u64,
        tail_cell: tail as u64,
        entry: 0xFFFF_FFFF_884A_08D0,
        tmp_gdt: 0x8060,
    };
    assert(0u64 & 0x1000 == 0 && 0u64 & 1 == 0 && 0u64 & 0x8000_0000 == 0) by (bit_vector);
    assert(0x00CF_9A00_0000_FFFFu64 & 0xFFEF_90FF_FFFF_FFFF == 0x00CF_9000_0000_FFFF
        && 0x00CF_9200_0000_FFFFu64 & 0xFFEF_90FF_FFFF_FFFF == 0x00CF_9000_0000_FFFF) by (bit_vector);
    let map: IMap<int, int> = IMap::new(
        |x: int| 0 <= x < 0x1_0000_0000 || LINEAR <= x < LINEAR + 0x1_0000_0000 || KERNEL_VMA <= x < KERNEL_VMA + 0x8000_0000,
        |x: int| if x >= KERNEL_VMA { x - KERNEL_VMA } else if x >= LINEAR { x - LINEAR } else { x },
    );
    let tables = IMap::<int, IMap<int, int>>::empty().insert(new_root(m6, y), map);
    let s = Mach { c: Cpu { mem: m6, ..cpu0() }, cs: 0x800, tables, ..mach0() };
    assert(arr + (1 - 1) * 16 == arr);
    assert(ap_slot(m6, arr, 0).0 == top);
    (s, y)
}

} // verus!
