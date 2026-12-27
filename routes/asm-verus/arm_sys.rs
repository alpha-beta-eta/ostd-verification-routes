// SPDX-License-Identifier: MPL-2.0
//! AArch64: .S files.
use vstd::prelude::*;

use crate::common::*;
use crate::arm_state::*;

verus! {

/// PSTATE.PAN, bit 22 as in the PAN register. Always 0 without FEAT_PAN.
pub spec const PAN: int = 300;
pub spec const CURRENTEL: int = 301;
/// PSTATE.SP: 1 means EL1h, sp is SP_EL1.
pub spec const SPSEL: int = 302;

pub spec const PAN_BIT: u64 = 0x40_0000;  // 1 << 22
pub spec const SCTLR_SPAN: u64 = 0x80_0000;  // 1 << 23
pub spec const SCTLR_M: u64 = 0x1;  // 1 << 0, MMU on
pub spec const SCTLR_SA: u64 = 0x8;  // 1 << 3, sp alignment check at EL1
pub spec const SCTLR_UMA: u64 = 0x200;  // 1 << 9, EL0 may access DAIF
pub spec const FPEN: u64 = 0x30_0000;  // 0b11 << 20
pub spec const SPSR_NZCV: u64 = 0xf000_0000;
pub spec const SPSR_DAIF: u64 = 0x3c0;

/// System registers that nothing in this file changes behind the caller's
/// back: not user code, not the trap hardware, not a fault that is resolved.
pub open spec fn kept_sys(c: int) -> bool {
    ||| c == VBAR_EL1 || c == TPIDR_EL1 || c == TTBR0_EL1 || c == TTBR1_EL1
    ||| c == TCR_EL1 || c == MAIR_EL1 || c == SCTLR_EL1 || c == CPACR_EL1
    ||| c == CURRENTEL || c == SPSEL
}

/// Whether the PE implements FEAT_PAN (ARMv8.1 and later).
pub uninterp spec fn feat_pan() -> bool;

/// NZCV after `cmp w_a, w_b`.
pub open spec fn cmp32(a: u32, b: u32) -> u64 {
    let d = a as i32 - b as i32;
    ((if ((a - b) as u32) >= 0x8000_0000 { 0x8000_0000int } else { 0 })  // N
     + (if a == b { 0x4000_0000int } else { 0 })  // Z
     + (if a >= b { 0x2000_0000int } else { 0 })  // C
     + (if d < i32::MIN || d > i32::MAX { 0x1000_0000int } else { 0 })) as u64  // V
}

/// What the CPU reads is the cached copy if there is one, else main memory.
pub open spec fn cache_wf(s: Pe) -> bool {
    &&& s.dirty.subset_of(s.cache.dom())
    &&& s.cache.dom().subset_of(s.mem.dom())
    &&& s.dram.dom() == s.mem.dom()
    &&& forall|i: int| #[trigger]
        s.mem.dom().contains(i) ==> s.mem[i] == (if s.cache.dom().contains(i) {
            s.cache[i]
        } else {
            s.dram[i]
        })
}

/// `s2` is `e` except that lines may have been filled or evicted meanwhile:
/// after any store nothing is known about the cache beyond its consistency.
pub open spec fn settled(s: Pe, e: Pe, s2: Pe) -> bool {
    &&& s2 == (Pe { cache: s2.cache, dirty: s2.dirty, dram: s2.dram, ..e })
    &&& cache_wf(s) ==> cache_wf(s2)
}

/// One way for the cache to settle: everything written back.
pub proof fn settle(s: Pe, e: Pe) -> (s2: Pe)
    ensures
        settled(s, e, s2),
{
    Pe { cache: IMap::empty(), dirty: ISet::empty(), dram: e.mem, ..e }
}

// ============================================================ fallible user access
/// An ordinary load or store at `a` can succeed: a kernel address always can,
/// a user page only while PSTATE.PAN is clear.
pub open spec fn can(s: Pe, a: int) -> bool {
    !may_fault(a) || s.sys[PAN] == 0
}

/// `s2` is `e` after code that may have faulted on user memory. Even a fault
/// that was resolved goes through the trap entry, which sets ESR, FAR, ELR and
/// SPSR, and through a handler that may sleep, so FP registers, the TLB and
/// `ev` may differ too. General registers and flags are restored on return.
/// A task that slept may wake up on another CPU. The trap return then restores
/// TPIDR_EL1 of the old one, so `get_base_req` is lost.
pub open spec fn after_fault(s: Pe, e: Pe, s2: Pe) -> bool {
    &&& s2 == (Pe {
        cpu: s2.cpu,
        sw: Sw { pt: s2.sw.pt, ..s.sw },  // the fault may have mapped a page
        sys: s2.sys,
        v: s2.v,
        tlb: s2.tlb,
        ev: s2.ev,
        cache: s2.cache,
        dirty: s2.dirty,
        dram: s2.dram,
        ..e
    })
    &&& pinned(s) || s.sw.alone ==> s2.cpu == s.cpu
    &&& s2.sys.dom() == s.sys.dom()
    &&& s2.sys[DAIF] == s.sys[DAIF] && s2.sys[PAN] == s.sys[PAN]
    &&& forall|c: int| kept_sys(c) ==> #[trigger] s2.sys[c] == s.sys[c]
    &&& fpu_wf(s) ==> fpu_wf(s2)
    &&& cache_wf(s) ==> cache_wf(s2)
}

/// A fault on user memory is either resolved or sent to the fixup, not a panic.
pub open spec fn can_recover(s: Pe) -> bool {
    s.sys[VBAR_EL1] == vectors_addr() && s.sw.faults
}

/// How a `*_fallible` function ends, `user` telling whether it touched user
/// addresses and so may have faulted.
pub open spec fn landed(s: Pe, user: bool, e: Pe, s2: Pe) -> bool {
    if user { after_fault(s, e, s2) } else { settled(s, e, s2) }
}

/// Only registers and memory differ, and the cache stays consistent.
pub open spec fn same_but_x_mem(s: Pe, s2: Pe) -> bool {
    settled(s, Pe { x: s2.x, mem: s2.mem, ..s }, s2)
}

// @site src/arch/arm/mm/util.rs:3 level=derived name=memcpy_fallible
// 作用: 逐字节复制 size 字节. 源或目的可以是用户内存. 遇到处理不了的缺页就停下, 返回还没有复制的字节数.
// 前提: 源和目的各自是下面三种之一: 调用者拥有的内核内存; 映射好的共享内核内存 (如 MMIO, 与用户或设备共用的页); 整个在用户空间. 若有用户地址, 陷入向量已设好, 缺页处理程序已注册 (sw.faults), 这样陷入处理程序才会查异常表.
// 保证: 返回值 r <= size, 恰好前 size - r 个字节被复制, 其余内存不变. 目的的第 j 个字节是第 j 次循环读到的值. 两边都是内核地址时 r = 0. 都归调用者且不重叠时, 目的内容等于源原来的内容. 只改动 x0 到 x3.
// 保证: 两边都是内核地址时, 系统寄存器, 浮点寄存器和 TLB 不变. 有一边在用户空间时可能缺页, 这时只保证 DAIF, PAN, VBAR, 页表根, TPIDR_EL1 等不变; ESR, FAR, ELR, SPSR, 浮点寄存器, TLB, sw.pt 可能改变. 只有一个 CPU (sw.alone), 或 IRQ 已屏蔽, 或禁止了抢占时, 还保证没有换 CPU.
// 保证: 若 PSTATE.PAN = 1 且有一边在用户空间, 则一个字节也复制不了, r = size.
// 注意: 汇编文件开头要求源和目的的虚拟地址不重叠, 但 mm/io 的文档允许重叠 (只说结果没有保证), 而且安全接口 VmSpace::reader_writer 加 read_fallible 就能以 dst = src 调到这里. 所以前提里不要求不重叠. 重叠时按从低到高逐字节复制, 后面读到的可能是前面写入的值.
// 注意: 缺页处理返回后页表根不变, 靠内核在任务切换后重新激活同一个 VmSpace. 与缺页无关的中断没有建模.
// 注意: 代码没有清除 PAN, 也没有用 ldtr/sttr. 启动代码把 SCTLR_EL1.SPAN 设为 0, 所以在实现了 FEAT_PAN 的 CPU 上, 从用户态陷入后 PAN = 1, 访问用户内存总是失败 (或反复缺页, 不返回). 见 pan_breaks_user_access.
// 注意: 用户内存随时可能被别的线程改写, 所以从用户读到的内容只知道是"某个时刻的值", 写到用户的内容不作保证.
// 注意: 缺页处理成功后重试同一条指令, 对规约没有影响. 后变址只在访问成功时更新基址. 处理程序可能睡眠, 那是陷入入口规约的事.
/// State at the head of the loop after `k` iterations.
pub open spec fn memcpy_iter(s: Pe, k: nat, obs: spec_fn(int) -> u8) -> Pe
    decreases k,
{
    if k == 0 {
        s
    } else {
        let t = memcpy_iter(s, (k - 1) as nat, obs);
        let v = obs(k - 1);
        let t = setx(setx(t, 3, v as u64), 1, (t.x[1] + 1) as u64);  // ldrb w3, [x1], #1
        let m = store_byte(t.mem, t.x[0] as int, t.x[3] as u8);
        let t = setx(Pe { mem: m, ..t }, 0, (t.x[0] + 1) as u64);  // strb w3, [x0], #1
        setx(t, 2, (t.x[2] - 1) as u64)  // add x2, x2, #-1; b memcpy_loop
    }
}

/// Byte `j` can be loaded and stored.
pub open spec fn can_copy(s: Pe, dst: int, src: int, j: int) -> bool {
    can(s, src + j) && can(s, dst + j)
}

/// `k` iterations complete, then either x2 == 0 or an access of byte `k`
/// faults: the load, or (`at_store`) the store after the load succeeded.
pub open spec fn memcpy_fallible_asm(
    s: Pe,
    k: nat,
    obs: spec_fn(int) -> u8,
    at_store: bool,
    s2: Pe,
) -> bool {
    let (dst, src, n) = (s.x[0] as int, s.x[1] as int, s.x[2] as nat);
    let e = memcpy_iter(s, k, obs);
    let e = if k < n && at_store {
        setx(setx(e, 3, obs(k as int) as u64), 1, (e.x[1] + 1) as u64)
    } else {
        e
    };
    &&& k <= n
    &&& obs_ok(s.mem, dst, src, k, obs)
    &&& forall|j: int| 0 <= j < k ==> #[trigger] can_copy(s, dst, src, j)
    &&& k < n ==> may_fault(if at_store { dst + k } else { src + k })  // only user memory faults
    &&& landed(s, dst < max_user() || src < max_user(), setx(e, 0, e.x[2]), s2)  // memcpy_exit: mov x0, x2; ret
}

pub open spec fn memcpy_fallible_req(s: Pe, dst: u64, src: u64, n: u64) -> bool {
    &&& no_user_owned(s.mem)
    &&& dst + n <= u64::MAX && src + n <= u64::MAX
    &&& accessible(s.mem, dst as int, n as int)
    &&& accessible(s.mem, src as int, n as int)
    &&& dst < max_user() || src < max_user() ==> can_recover(s)
}

pub open spec fn memcpy_fallible_ens(s: Pe, dst: u64, src: u64, n: u64, ret: u64, s2: Pe) -> bool {
    let user = dst < max_user() || src < max_user();
    &&& ret <= n
    &&& landed(s, user, Pe { x: s2.x, mem: s2.mem, ..s }, s2)
    &&& only_regs(s.x, s2.x, iset![0int, 1, 2, 3])
    &&& mem_frame(s.mem, s2.mem, dst as int, n - ret)
    // byte j of the destination is what iteration j loaded
    &&& exists|obs: spec_fn(int) -> u8| #[trigger]
        obs_ok(s.mem, dst as int, src as int, (n - ret) as nat, obs) && s2.mem == copied(
            s.mem,
            dst as int,
            (n - ret) as nat,
            obs,
        )
    &&& !user ==> ret == 0
    &&& owns(s.mem, dst as int, n as int) && owns(s.mem, src as int, n as int) && disjoint(
        dst as int,
        src as int,
        n as int,
    ) ==> ret == 0 && forall|j: int| 0 <= j < n ==> #[trigger] s2.mem[dst + j] == s.mem[src + j]
    &&& (dst < max_user() || src < max_user()) && s.sys[PAN] != 0 ==> ret == n
}

pub proof fn memcpy_iter_ok(s: Pe, k: nat, obs: spec_fn(int) -> u8)
    requires
        k <= s.x[2],
        s.x[0] + s.x[2] <= u64::MAX,
        s.x[1] + s.x[2] <= u64::MAX,
    ensures
        ({
            let t = memcpy_iter(s, k, obs);
            &&& t == (Pe { x: t.x, mem: t.mem, ..s })
            &&& t.mem == copied(s.mem, s.x[0] as int, k, obs)
            &&& t.x[0] == s.x[0] + k
            &&& t.x[1] == s.x[1] + k
            &&& t.x[2] == s.x[2] - k
            &&& only_regs(s.x, t.x, iset![0int, 1, 2, 3])
        }),
    decreases k,
{
    if k > 0 {
        memcpy_iter_ok(s, (k - 1) as nat, obs);
        let v = obs(k - 1);
        assert((v as u64) as u8 == v) by (bit_vector);
    }
}

pub proof fn memcpy_fallible_ok(s: Pe, k: nat, obs: spec_fn(int) -> u8, at_store: bool, s2: Pe)
    requires
        memcpy_fallible_req(s, s.x[0], s.x[1], s.x[2]),
        memcpy_fallible_asm(s, k, obs, at_store, s2),
    ensures
        memcpy_fallible_ens(s, s.x[0], s.x[1], s.x[2], s2.x[0], s2),
{
    let (dst, src, n) = (s.x[0] as int, s.x[1] as int, s.x[2] as int);
    memcpy_iter_ok(s, k, obs);
    copied_ok(s.mem, dst, k, obs);
    assert(n - s2.x[0] == k);
    assert(obs_ok(s.mem, dst, src, (n - s2.x[0]) as nat, obs));
    if owns(s.mem, dst, n) && owns(s.mem, src, n) && disjoint(dst, src, n) {
        if k < n {
            assert(s.mem.dom().contains(dst + k) && s.mem.dom().contains(src + k));
        }
        assert forall|j: int| 0 <= j < n implies #[trigger] s2.mem[dst + j] == s.mem[src + j] by {
            assert(s.mem.dom().contains(dst + j) && s.mem.dom().contains(src + j));
            copied_ok(s.mem, dst, j as nat, obs);
        }
    }
    if k > 0 {
        assert(can_copy(s, dst, src, 0));
    }
}

pub proof fn memcpy_fallible_sat() -> (r: (Pe, Pe))
    ensures
        memcpy_fallible_req(r.0, 0, 0, 0),
        memcpy_fallible_asm(r.0, 0, |i: int| 0u8, false, r.1),
{
    let s = Pe { mem: IMap::empty(), ..setsys(pe0(), VBAR_EL1, vectors_addr()) };
    axiom_max_user();
    (s, settle(s, setx(s, 0, s.x[2])))
}

#[verifier::external_body]
pub unsafe fn memcpy_fallible(
    dst: *mut u8,
    src: *const u8,
    size: usize,
    Tracked(h): Tracked<&mut PeTok>,
) -> (ret: usize)
    requires
        memcpy_fallible_req(old(h)@, dst as usize as u64, src as usize as u64, size as u64),
    ensures
        memcpy_fallible_ens(
            old(h)@,
            dst as usize as u64,
            src as usize as u64,
            size as u64,
            ret as u64,
            final(h)@,
        ),
{
    unimplemented!()
}

// @site src/arch/arm/mm/util.rs:4 level=derived name=memset_fallible
// 作用: 把 size 个字节逐个设为 value. 目的可以是用户内存. 遇到处理不了的缺页就停下, 返回还没有写的字节数.
// 前提: 目的是调用者拥有的内核内存, 映射好的共享内核内存, 或整个在用户空间. 若有用户地址, 陷入向量已设好, 缺页处理程序已注册 (sw.faults), 这样陷入处理程序才会查异常表.
// 保证: 返回值 r <= size, 恰好前 size - r 个字节被写成 value, 其余内存不变. 目的是内核地址时 r = 0. 只改动 x0 和 x2.
// 保证: 目的是内核地址时其他状态不变; 在用户空间时可能缺页, 系统寄存器和浮点寄存器只有与 memcpy_fallible 相同的保证.
// 保证: 若 PSTATE.PAN = 1 且目的在用户空间, 则 r = size.
// 注意: 代码没有处理 PAN, 后果与 memcpy_fallible 相同.
pub open spec fn memset_iter(s: Pe, k: nat) -> Pe
    decreases k,
{
    if k == 0 {
        s
    } else {
        let t = memset_iter(s, (k - 1) as nat);
        let m = store_byte(t.mem, t.x[0] as int, t.x[1] as u8);
        let t = setx(Pe { mem: m, ..t }, 0, (t.x[0] + 1) as u64);  // strb w1, [x0], #1
        setx(t, 2, (t.x[2] - 1) as u64)  // add x2, x2, #-1; b memset_loop
    }
}

pub open spec fn memset_fallible_asm(s: Pe, k: nat, s2: Pe) -> bool {
    let e = memset_iter(s, k);
    &&& k <= s.x[2]
    &&& forall|j: int| 0 <= j < k ==> #[trigger] can(s, s.x[0] + j)
    &&& k < s.x[2] ==> may_fault(s.x[0] + k)
    &&& landed(s, s.x[0] < max_user(), setx(e, 0, e.x[2]), s2)  // memset_exit: mov x0, x2; ret
}

pub open spec fn memset_fallible_req(s: Pe, dst: u64, n: u64) -> bool {
    &&& no_user_owned(s.mem)
    &&& dst + n <= u64::MAX
    &&& accessible(s.mem, dst as int, n as int)
    &&& dst < max_user() ==> can_recover(s)
}

pub open spec fn memset_fallible_ens(s: Pe, dst: u64, v: u8, n: u64, ret: u64, s2: Pe) -> bool {
    &&& ret <= n
    &&& landed(s, dst < max_user(), Pe { x: s2.x, mem: s2.mem, ..s }, s2)
    &&& only_regs(s.x, s2.x, iset![0int, 2])
    &&& mem_frame(s.mem, s2.mem, dst as int, n - ret)
    &&& dst >= max_user() ==> ret == 0
    &&& owns(s.mem, dst as int, n as int) ==> ret == 0 && forall|i: int|
        dst <= i < dst + n ==> #[trigger] s2.mem[i] == v
    &&& dst < max_user() && s.sys[PAN] != 0 ==> ret == n
}

pub proof fn memset_iter_ok(s: Pe, k: nat)
    requires
        k <= s.x[2],
        s.x[0] + s.x[2] <= u64::MAX,
    ensures
        ({
            let t = memset_iter(s, k);
            &&& t == (Pe { x: t.x, mem: t.mem, ..s })
            &&& t.mem == copied(s.mem, s.x[0] as int, k, |i: int| s.x[1] as u8)
            &&& t.x[0] == s.x[0] + k
            &&& t.x[2] == s.x[2] - k
            &&& only_regs(s.x, t.x, iset![0int, 2])
        }),
    decreases k,
{
    if k > 0 {
        memset_iter_ok(s, (k - 1) as nat);
        assert(memset_iter(s, (k - 1) as nat).x[1] == s.x[1]);
    }
}

pub proof fn memset_fallible_ok(s: Pe, k: nat, s2: Pe)
    requires
        memset_fallible_req(s, s.x[0], s.x[2]),
        memset_fallible_asm(s, k, s2),
    ensures
        memset_fallible_ens(s, s.x[0], s.x[1] as u8, s.x[2], s2.x[0], s2),
{
    let (dst, n) = (s.x[0] as int, s.x[2] as int);
    memset_iter_ok(s, k);
    copied_ok(s.mem, dst, k, |i: int| s.x[1] as u8);
    if owns(s.mem, dst, n) {
        if k < n {
            assert(s.mem.dom().contains(dst + k));
        }
        assert forall|i: int| dst <= i < dst + n implies #[trigger] s2.mem[i] == s.x[1] as u8 by {
            assert(s.mem.dom().contains(i));
        }
    }
    if k > 0 {
        assert(can(s, dst + 0));
    }
}

pub proof fn memset_fallible_sat() -> (r: (Pe, Pe))
    ensures
        memset_fallible_req(r.0, 0, 0),
        memset_fallible_asm(r.0, 0, r.1),
{
    let s = Pe { mem: IMap::empty(), ..setsys(pe0(), VBAR_EL1, vectors_addr()) };
    axiom_max_user();
    (s, settle(s, setx(s, 0, s.x[2])))
}

#[verifier::external_body]
pub unsafe fn memset_fallible(
    dst: *mut u8,
    value: u8,
    size: usize,
    Tracked(h): Tracked<&mut PeTok>,
) -> (ret: usize)
    requires
        memset_fallible_req(old(h)@, dst as usize as u64, size as u64),
    ensures
        memset_fallible_ens(
            old(h)@,
            dst as usize as u64,
            value,
            size as u64,
            ret as u64,
            final(h)@,
        ),
{
    unimplemented!()
}

/// An aligned 4-byte cell the atomic functions may touch.
pub open spec fn atomic_req(s: Pe, p: u64) -> bool {
    &&& no_user_owned(s.mem)
    &&& p % 4 == 0
    &&& accessible(s.mem, p as int, 4)
    &&& p < max_user() ==> can_recover(s)
}

/// The value seen by an atomic access: exact if we own the cell.
pub open spec fn sees(s: Pe, p: u64, v: u32) -> bool {
    owns(s.mem, p as int, 4) ==> v == rd(s.mem, p as int, 4)
}

// @site src/arch/arm/mm/util.rs:6 level=derived name=atomic_load_fallible
// 作用: 原子地读一个 32 位值, 零扩展后返回. 缺页且处理不了时返回全 1 (u64::MAX).
// 前提: 地址按 4 字节对齐; 是调用者拥有的内核内存, 映射好的共享内核内存, 或在用户空间. 若有用户地址, 陷入向量已设好, 缺页处理程序已注册 (sw.faults), 这样陷入处理程序才会查异常表.
// 保证: 返回 u64::MAX 表示缺页失败, 否则返回值小于 2^32, 是该地址某个时刻的值. 两种情况不会混淆. 内存不变, 只改动 x0. 是内核地址时一定成功, 其他状态也不变; 在用户空间时系统寄存器和浮点寄存器只有与 memcpy_fallible 相同的保证.
// 保证: 若 PSTATE.PAN = 1 且地址在用户空间, 则返回 u64::MAX.
// 注意: 内存序是 Relaxed, 不与其他访问建立先后关系. 代码没有处理 PAN, 后果与 memcpy_fallible 相同.
pub open spec fn atomic_load_fallible_asm(s: Pe, r: Option<u32>, s2: Pe) -> bool {
    let p = s.x[0];
    let user = p < max_user();
    match r {
        // load: ldr w0, [x0]; ret
        Some(v) => can(s, p as int) && sees(s, p, v) && landed(s, user, setx(s, 0, v as u64), s2),
        // load_fault: mov x0, #-1; ret
        None => may_fault(p as int) && landed(s, user, setx(s, 0, u64::MAX), s2),
    }
}

pub open spec fn atomic_load_fallible_req(s: Pe, p: u64) -> bool {
    atomic_req(s, p)
}

pub open spec fn atomic_load_fallible_ens(s: Pe, p: u64, ret: u64, s2: Pe) -> bool {
    &&& ret == u64::MAX || (ret <= u32::MAX && sees(s, p, ret as u32))
    &&& p >= max_user() ==> ret != u64::MAX
    &&& p < max_user() && s.sys[PAN] != 0 ==> ret == u64::MAX
    &&& landed(s, p < max_user(), Pe { x: s2.x, ..s }, s2)
    &&& only_regs(s.x, s2.x, iset![0int])
}

pub proof fn atomic_load_fallible_ok(s: Pe, r: Option<u32>, s2: Pe)
    requires
        atomic_load_fallible_req(s, s.x[0]),
        atomic_load_fallible_asm(s, r, s2),
    ensures
        atomic_load_fallible_ens(s, s.x[0], s2.x[0], s2),
        r is None <==> s2.x[0] == u64::MAX,
{
}

/// A PE that owns one zeroed cell just above user space.
pub proof fn atomic_witness() -> (s: Pe)
    ensures
        atomic_req(s, s.x[0]),
        owns(s.mem, s.x[0] as int, 4),
        s.x[0] >= max_user(),
        rd(s.mem, s.x[0] as int, 4) == 0,
        s.x[1] == 0 && s.x[2] == 0,
{
    axiom_max_user();
    let p = 0xffff_ffff_8000_0000u64;
    let s = Pe {
        x: pe0().x.insert(0, p),
        mem: IMap::new(|i: int| p <= i < p + 4, |i: int| 0u8),
        ..pe0()
    };
    reveal_with_fuel(rd, 5);
    s
}

pub proof fn atomic_load_fallible_sat() -> (r: (Pe, Pe))
    ensures
        atomic_load_fallible_req(r.0, r.0.x[0]),
        atomic_load_fallible_asm(r.0, Some(0u32), r.1),
{
    let s = atomic_witness();
    (s, settle(s, setx(s, 0, 0)))
}

#[verifier::external_body]
pub unsafe fn atomic_load_fallible(p: *const u32, Tracked(h): Tracked<&mut PeTok>) -> (ret: u64)
    requires
        atomic_load_fallible_req(old(h)@, p as usize as u64),
    ensures
        atomic_load_fallible_ens(old(h)@, p as usize as u64, ret, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/mm/util.rs:7 level=derived name=atomic_cmpxchg_fallible
// 作用: 用 ldxr/stxr 循环实现 32 位比较并交换. 返回交换前的值 (零扩展), 缺页且处理不了时返回全 1.
// 前提: 地址按 4 字节对齐; 是调用者拥有的内核内存, 映射好的共享内核内存, 或在用户空间; 映射成普通回写内存, 不是设备内存. 若有用户地址, 陷入向量已设好, 缺页处理程序已注册 (sw.faults), 这样陷入处理程序才会查异常表.
// 保证: 返回 u64::MAX 表示缺页失败, 此时内存没有被本函数改动. 否则返回值小于 2^32, 是旧值; 旧值等于 old_val 时内存变为 new_val, 否则不变. 两种情况不会混淆. 只改动 x0, x4, x5 和条件标志. 系统寄存器和浮点寄存器的保证与 atomic_load_fallible 相同.
// 保证: 若 PSTATE.PAN = 1 且地址在用户空间, 则返回 u64::MAX.
// 注意: 对设备内存执行 ldxr/stxr 是否可用由实现决定, 可能直接报错. OSTD 可以把设备内存映射进用户空间 (map_iomem), atomic_compare_exchange 没有检查这一点.
// 注意: RISC-V 版本返回符号扩展的值, 会与失败混淆. 这里 mov w0, w4 会清除高 32 位, 没有这个问题.
// 注意: 内存序是 Relaxed. stxr 失败时重试, 因此不会因为伪失败而返回. 循环是否终止取决于硬件, 规约只描述返回的情形.
// 注意: stxr 缺页后重试时, 架构规定异常返回会清除本地独占监视器 (ClearExclusiveLocal), 于是 stxr 失败并从 ldxr 重来. 独占监视器没有建模. PAN 的后果与 memcpy_fallible 相同.
/// `[a, a + n)` is mapped as Normal write-back memory, on which exclusives
/// work. Memory we own always is; elsewhere the caller has to know.
pub uninterp spec fn normal_wb(a: int, n: int) -> bool;

/// State at `cmpxchg_load` after `k` rounds in which the values matched but
/// `stxr` reported failure.
pub open spec fn cmpxchg_iter(s: Pe, k: nat) -> Pe
    decreases k,
{
    if k == 0 {
        s
    } else {
        let t = cmpxchg_iter(s, (k - 1) as nat);
        let v = t.x[1] as u32;
        let t = setx(t, 4, v as u64);  // ldxr w4, [x0]
        let t = Pe { nzcv: cmp32(t.x[1] as u32, v), ..t };  // cmp w1, w4; b.ne not taken
        setx(t, 5, 1)  // stxr w5, w2, [x0] fails; cbnz w5, cmpxchg_load
    }
}

/// How the last round ends.
pub ghost enum CasEnd {
    /// `ldxr` saw this value, and `stxr` succeeded if it was executed.
    Done(u32),
    /// `ldxr` faulted.
    LoadFault,
    /// `ldxr` saw `old_val`, then `stxr` faulted.
    StoreFault,
}

pub open spec fn atomic_cmpxchg_fallible_asm(s: Pe, k: nat, e: CasEnd, s2: Pe) -> bool {
    let p = s.x[0];
    let old_val = s.x[1] as u32;
    let user = p < max_user();
    let t = cmpxchg_iter(s, k);
    &&& k > 0 ==> can(s, p as int) && sees(s, p, old_val)
    &&& match e {
        CasEnd::Done(v) => {
            let t = setx(t, 4, v as u64);  // ldxr w4, [x0]
            let t = Pe { nzcv: cmp32(old_val, v), ..t };  // cmp w1, w4; b.ne cmpxchg_done
            let t = if v == old_val {
                // stxr w5, w2, [x0]; cbnz w5 not taken
                let m = if owns(s.mem, p as int, 4) {
                    wr(t.mem, p as int, 4, (t.x[2] as u32) as nat)
                } else {
                    t.mem
                };
                setx(Pe { mem: m, ..t }, 5, 0)
            } else {
                t
            };
            // mov w0, w4; ret
            can(s, p as int) && sees(s, p, v) && landed(
                s,
                user,
                setx(t, 0, (t.x[4] as u32) as u64),
                s2,
            )
        },
        // cmpxchg_fault: mov x0, #-1; ret
        CasEnd::LoadFault => may_fault(p as int) && landed(s, user, setx(t, 0, u64::MAX), s2),
        CasEnd::StoreFault => {
            let t = Pe { nzcv: cmp32(old_val, old_val), ..setx(t, 4, old_val as u64) };
            may_fault(p as int) && can(s, p as int) && landed(s, user, setx(t, 0, u64::MAX), s2)
        },
    }
}

pub open spec fn atomic_cmpxchg_fallible_req(s: Pe, p: u64) -> bool {
    &&& atomic_req(s, p)
    &&& owns(s.mem, p as int, 4) || normal_wb(p as int, 4)
}

pub open spec fn atomic_cmpxchg_fallible_ens(
    s: Pe,
    p: u64,
    old_val: u32,
    new_val: u32,
    ret: u64,
    s2: Pe,
) -> bool {
    &&& landed(s, p < max_user(), Pe { x: s2.x, mem: s2.mem, nzcv: s2.nzcv, ..s }, s2)
    &&& only_regs(s.x, s2.x, iset![0int, 4, 5])
    &&& mem_frame(s.mem, s2.mem, p as int, 4)
    &&& ret == u64::MAX || ret <= u32::MAX
    &&& ret == u64::MAX ==> s2.mem == s.mem
    &&& p >= max_user() ==> ret != u64::MAX
    &&& p < max_user() && s.sys[PAN] != 0 ==> ret == u64::MAX
    &&& owns(s.mem, p as int, 4) ==> {
        let v = rd(s.mem, p as int, 4);
        &&& ret == v
        &&& rd(s2.mem, p as int, 4) == (if v == old_val { new_val as nat } else { v })
    }
}

pub proof fn cmpxchg_iter_ok(s: Pe, k: nat)
    ensures
        ({
            let t = cmpxchg_iter(s, k);
            &&& t == (Pe { x: t.x, nzcv: t.nzcv, ..s })
            &&& only_regs(s.x, t.x, iset![4int, 5])
        }),
    decreases k,
{
    if k > 0 {
        cmpxchg_iter_ok(s, (k - 1) as nat);
    }
}

/// AAPCS64 leaves the upper halves of x1 and x2 unspecified, so only their
/// low halves are related to the arguments.
pub proof fn atomic_cmpxchg_fallible_ok(s: Pe, k: nat, e: CasEnd, s2: Pe)
    requires
        atomic_cmpxchg_fallible_req(s, s.x[0]),
        atomic_cmpxchg_fallible_asm(s, k, e, s2),
    ensures
        atomic_cmpxchg_fallible_ens(s, s.x[0], s.x[1] as u32, s.x[2] as u32, s2.x[0], s2),
        e is Done <==> s2.x[0] != u64::MAX,
{
    let p = s.x[0] as int;
    let new_val = s.x[2] as u32;
    cmpxchg_iter_ok(s, k);
    pow256_values();
    wr_at(s.mem, p, 4, new_val as nat);
    rd_wr_same(s.mem, p, 4, new_val as nat);
    if owns(s.mem, p, 4) {
        assert(s.mem.dom().contains(p));
    }
    if let CasEnd::Done(v) = e {
        assert((v as u64) as u32 == v) by (bit_vector);
    }
}

pub proof fn atomic_cmpxchg_fallible_sat() -> (r: (Pe, Pe))
    ensures
        atomic_cmpxchg_fallible_req(r.0, r.0.x[0]),
        atomic_cmpxchg_fallible_asm(r.0, 0, CasEnd::Done(0), r.1),
{
    let s = atomic_witness();
    let t = Pe { nzcv: cmp32(0, 0), ..setx(s, 4, 0) };
    let t = setx(Pe { mem: wr(s.mem, s.x[0] as int, 4, 0), ..t }, 5, 0);
    (s, settle(s, setx(t, 0, 0)))
}

#[verifier::external_body]
pub unsafe fn atomic_cmpxchg_fallible(
    p: *mut u32,
    old_val: u32,
    new_val: u32,
    Tracked(h): Tracked<&mut PeTok>,
) -> (ret: u64)
    requires
        atomic_cmpxchg_fallible_req(old(h)@, p as usize as u64),
    ensures
        atomic_cmpxchg_fallible_ens(old(h)@, p as usize as u64, old_val, new_val, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ FPU
// @site src/arch/arm/cpu/context.rs:431 level=derived name=fpu
// 作用: 保存或恢复 q0 到 q31, FPSR 和 FPCR.
// 前提: CPACR_EL1.FPEN = 0b11 (浮点指令不陷入); 上下文内存 (528 字节) 归调用者; 执行期间不切换任务: IRQ 已屏蔽, 或禁止了抢占 (pinned), 否则浮点寄存器可能换成别的任务的.
// 保证: 保存后偏移 8 处是 FPSR, 12 处是 FPCR, 16 处起依次是 q0 到 q31; 开头的 magic 和 size 不变, 浮点状态不变. 恢复后浮点寄存器等于内存中的值. 两者只改动 x1, x2.
// 保证: 先保存再恢复, 浮点状态与原来相同 (fpu_roundtrip).
// 注意: 代码不改 CPACR_EL1, 浮点一直是打开的. FPEN 由 enable_cpu_features 在启动时设置, 函数声明为 safe, 源码注释里写明了依赖这一点.
// 注意: 代码不关中断, 中途若切换任务, 存下的浮点状态可能混有别的任务的值, 转写对这种情况不说结果. 目前的调用者 (内核的 CpuSync) 靠内核态不可抢占来满足这个前提: CpuSync::get 既不关中断, 也不持有 DisabledPreemptGuard, 但中间不调用会切换任务的函数, sw.no_preempt 包括这种情况. 函数声明为 safe, 没有写出它.
// 注意: 恢复时 FPSR 和 FPCR 的值可能是用户给的 (rt_sigreturn 从用户栈读入整个上下文), 其中的保留位写入后读回什么由硬件决定, 用 fpsys 表示.
// 注意: 恢复会改写 v8 到 v15, 按 AAPCS64 它们的低 64 位应由被调用者保存. 内核用 softfloat 目标编译, 不用这些寄存器, 所以没有影响.
pub spec const FPU_SIZE: int = 528;  // magic, size, fpsr, fpcr: u32; vregs: [u128; 32]

/// What FPSR or FPCR reads back after `v` is written to it.
pub uninterp spec fn fpsys(c: int, v: u64) -> u64;

/// Zero sets no field and no reserved bit of FPSR and FPCR; bits 63:32 of both
/// are RES0; and a value read back can be written again without change
/// (Arm ARM, field descriptions of the two registers).
#[verifier::external_body]
pub proof fn axiom_fpsys()
    ensures
        fpsys(FPSR, 0) == 0,
        fpsys(FPCR, 0) == 0,
        forall|c: int, v: u64|
            (c == FPSR || c == FPCR) && v <= u32::MAX ==> (#[trigger] fpsys(c, v)) <= u32::MAX
                && fpsys(c, fpsys(c, v)) == fpsys(c, v),
{
}

/// stp q0, q1, [x0, #16] ... stp q30, q31, [x0, #16 * 31]; mrs x1, fpsr;
/// mrs x2, fpcr; stp w1, w2, [x0, #8]
pub open spec fn fpu_saved(s: Pe, base: int) -> Mem {
    let m = save_arr(s.mem, base + 16, 16, s.v, 32);
    let m = wr(m, base + 8, 4, (s.sys[FPSR] as u32) as nat);
    wr(m, base + 12, 4, (s.sys[FPCR] as u32) as nat)
}

pub open spec fn fpu_save_asm(s: Pe, s2: Pe) -> bool {
    let s1 = setx(setx(s, 1, s.sys[FPSR]), 2, s.sys[FPCR]);
    pinned(s) ==> settled(s, Pe { mem: fpu_saved(s, s.x[0] as int), ..s1 }, s2)  // ret
}

pub open spec fn fpu_load_asm(s: Pe, s2: Pe) -> bool {
    let base = s.x[0] as int;
    let s1 = setx(setx(s, 1, rd(s.mem, base + 8, 4) as u64), 2, rd(s.mem, base + 12, 4) as u64);  // ldp w1, w2, [x0, #8]
    let s1 = setsys(s1, FPSR, fpsys(FPSR, s1.x[1]));  // msr fpsr, x1
    let s1 = setsys(s1, FPCR, fpsys(FPCR, s1.x[2]));  // msr fpcr, x2
    pinned(s) ==> settled(s, Pe { v: load_arr(s.v, s.mem, base + 16, 16, 32), ..s1 }, s2)  // ldp q0, q1, [x0, #16] ...; ret
}

pub open spec fn v_dom() -> ISet<int> {
    IMap::<int, nat>::new(|i: int| 0 <= i < 32, |i: int| 0).dom()
}

/// The registers hold values the hardware can hold: 128-bit vectors, and
/// status words that fit 32 bits and survive being written back.
pub open spec fn fpu_wf(s: Pe) -> bool {
    &&& s.v.dom() == v_dom()
    &&& cells_fit(16, s.v, 32)
    &&& s.sys[FPSR] <= u32::MAX && fpsys(FPSR, s.sys[FPSR]) == s.sys[FPSR]
    &&& s.sys[FPCR] <= u32::MAX && fpsys(FPCR, s.sys[FPCR]) == s.sys[FPCR]
}

pub open spec fn fpu_req(s: Pe, ctx: u64) -> bool {
    &&& pinned(s)
    &&& s.sys[CPACR_EL1] & FPEN == FPEN
    &&& legal(s, FPSR) && legal(s, FPCR)
    &&& fpu_wf(s)
    &&& owns(s.mem, ctx as int, FPU_SIZE)
    &&& ctx + FPU_SIZE <= u64::MAX
}

/// `ctx` holds this floating-point state.
pub open spec fn holds_fpu(m: Mem, ctx: int, v: IMap<int, nat>, fpsr: u64, fpcr: u64) -> bool {
    &&& holds_arr(m, ctx + 16, 16, v, 32)
    &&& rd(m, ctx + 8, 4) == fpsr as nat
    &&& rd(m, ctx + 12, 4) == fpcr as nat
}

pub open spec fn fpu_save_ens(s: Pe, ctx: u64, s2: Pe) -> bool {
    &&& same_but_x_mem(s, s2)
    &&& only_regs(s.x, s2.x, iset![1int, 2])
    &&& mem_frame(s.mem, s2.mem, ctx + 8, FPU_SIZE - 8)  // magic and size are kept
    &&& holds_fpu(s2.mem, ctx as int, s.v, s.sys[FPSR], s.sys[FPCR])
}

pub open spec fn fpu_load_ens(s: Pe, ctx: u64, s2: Pe) -> bool {
    &&& settled(s, Pe { x: s2.x, v: s2.v, sys: s2.sys, ..s }, s2)
    &&& only_regs(s.x, s2.x, iset![1int, 2])
    &&& s2.sys.dom() == s.sys.dom()
    &&& forall|c: int| c != FPSR && c != FPCR ==> #[trigger] s2.sys[c] == s.sys[c]
    &&& fpu_wf(s2)
    &&& holds_arr(s.mem, ctx + 16, 16, s2.v, 32)
    &&& s2.sys[FPSR] == fpsys(FPSR, rd(s.mem, ctx + 8, 4) as u64)
    &&& s2.sys[FPCR] == fpsys(FPCR, rd(s.mem, ctx + 12, 4) as u64)
}

pub proof fn fpu_save_ok(s: Pe, s2: Pe)
    requires
        fpu_req(s, s.x[0]),
        fpu_save_asm(s, s2),
    ensures
        fpu_save_ens(s, s.x[0], s2),
{
    let base = s.x[0] as int;
    let (a, b) = ((s.sys[FPSR] as u32) as nat, (s.sys[FPCR] as u32) as nat);
    let m1 = save_arr(s.mem, base + 16, 16, s.v, 32);
    let m2 = wr(m1, base + 8, 4, a);
    let m3 = wr(m2, base + 12, 4, b);
    owns_sub(s.mem, s.mem, base, FPU_SIZE, base + 16, 512);
    save_arr_ok(s.mem, base + 16, 16, s.v, 32);
    owns_sub(s.mem, m1, base, FPU_SIZE, base + 8, 4);
    pow256_values();
    wr_at(m1, base + 8, 4, a);
    owns_sub(s.mem, m2, base, FPU_SIZE, base + 12, 4);
    wr_at(m2, base + 12, 4, b);
    rd_wr_same(m1, base + 8, 4, a);
    rd_wr_other(m2, base + 12, 4, b, base + 8, 4);
    rd_wr_same(m2, base + 12, 4, b);
    assert forall|i: int| #![trigger s.v[i]] 0 <= i < 32 implies rd(m3, base + 16 + i * 16, 16)
        == s.v[i] by {
        rd_wr_other(m1, base + 8, 4, a, base + 16 + i * 16, 16);
        rd_wr_other(m2, base + 12, 4, b, base + 16 + i * 16, 16);
    }
    assert forall|i: int| !(base + 8 <= i < base + FPU_SIZE) implies #[trigger] m3[i]
        == s.mem[i] by {
        assert(m2[i] == m1[i]);
    }
}

pub proof fn fpu_load_ok(s: Pe, s2: Pe)
    requires
        fpu_req(s, s.x[0]),
        fpu_load_asm(s, s2),
    ensures
        fpu_load_ens(s, s.x[0], s2),
{
    let base = s.x[0] as int;
    assert(s2.sys.dom() =~= s.sys.dom());
    assert(s2.v.dom() =~= s.v.dom());
    axiom_fpsys();
    pow256_values();
    rd_bound(s.mem, base + 8, 4);
    rd_bound(s.mem, base + 12, 4);
    assert forall|i: int| 0 <= i < 32 implies #[trigger] s2.v[i] < pow256(16) by {
        rd_bound(s.mem, base + 16 + i * 16, 16);
    }
}

/// Save on one PE, restore (possibly elsewhere) from the unchanged context.
pub proof fn fpu_roundtrip(a: Pe, a2: Pe, b: Pe, b2: Pe)
    requires
        fpu_req(a, a.x[0]),
        fpu_save_asm(a, a2),
        fpu_req(b, b.x[0]),
        b.x[0] == a.x[0],
        b.mem == a2.mem,
        fpu_load_asm(b, b2),
    ensures
        b2.v == a.v,
        b2.sys[FPSR] == a.sys[FPSR],
        b2.sys[FPCR] == a.sys[FPCR],
{
    fpu_save_ok(a, a2);
    fpu_load_ok(b, b2);
    let base = a.x[0] as int;
    assert forall|i: int| b2.v.dom().contains(i) implies b2.v[i] == a.v[i] by {
        assert(0 <= i < 32);
        assert(rd(a2.mem, base + 16 + i * 16, 16) == a.v[i]);
    }
    assert(b2.v =~= a.v);
}

pub proof fn fpu_sat() -> (s: Pe)
    ensures
        fpu_req(s, 0),
{
    axiom_fpsys();
    reveal_with_fuel(pow256, 17);
    assert(0x30_0000u64 & 0x30_0000 == 0x30_0000) by (bit_vector);
    Pe {
        v: IMap::new(|i: int| 0 <= i < 32, |i: int| 0nat),
        sys: pe0().sys.insert(CPACR_EL1, FPEN),
        ..pe0()
    }
}

#[verifier::external_body]
pub unsafe fn save_fpsimd_context(ctx: *mut u8, Tracked(h): Tracked<&mut PeTok>)
    requires
        fpu_req(old(h)@, ctx as usize as u64),
    ensures
        fpu_save_ens(old(h)@, ctx as usize as u64, final(h)@),
{
    unimplemented!()
}

#[verifier::external_body]
pub unsafe fn load_fpsimd_context(ctx: *const u8, Tracked(h): Tracked<&mut PeTok>)
    requires
        fpu_req(old(h)@, ctx as usize as u64),
    ensures
        fpu_load_ens(old(h)@, ctx as usize as u64, final(h)@),
{
    unimplemented!()
}

// ============================================================ task switch
// @site src/arch/arm/task/mod.rs:7 level=derived name=context_switch
// 作用: 把当前任务的 x19 到 x29, sp, x30 存进 cur, 再从 nxt 装入这些寄存器并跳到其中的 x30. first_context_switch 只做后一半. kernel_task_entry_wrapper 只是用 bl 调用 kernel_task_entry 的栈底.
// 前提: cur 和 nxt 两块 104 字节的上下文都归调用者, 互不重叠; 中断已关; nxt 里保存的是一个可以恢复的任务.
// 保证: cur 里是切换前的寄存器; 切换后的寄存器来自 nxt; 其他内存和系统寄存器 (包括 TPIDR_EL1) 都不变.
// 保证: 任务被切走后, 只要上下文没有被改, 再切回来时 x19 到 x30 和 sp 与切走前完全相同 (switch_roundtrip).
// 注意: "nxt 可以恢复" 是高阶的: x30 指向的代码从那个栈继续执行必须安全. 这里的规约只管寄存器和内存. Rust 一侧怎样用线性令牌表达这一点, 见 routes/switch-spec/switch.rs.
// 注意: 函数在另一个任务的栈上返回, 所以没有为它写可执行的桩, 以免被误当作普通函数调用.
// 注意: x0, x1, x2 也被改动, 它们是调用者保存的. AAPCS64 要求保存的 v8 到 v15 低 64 位没有保存, 依赖内核用 softfloat 目标编译. x18 也不保存.
/// `spreg` is the register that carries sp: x2 in the instructions, sp itself
/// in the contract.
pub open spec fn ctx_slots(spreg: int) -> Slots {
    Seq::new(
        13,
        |i: int| if i < 11 { (19 + i, i * 8) } else if i == 11 { (spreg, 88int) } else { (LR, 96int) },
    )
}

pub spec const CTX_SIZE: int = 104;

/// `first_context_switch`: the restoring half.
pub open spec fn first_context_switch_asm(s: Pe, s2: Pe) -> bool {
    let nxt = s.x[0];
    let x = load_regs(s.x, s.mem, nxt as int, ctx_slots(2));  // ldp x19, x20, [x0], #16 ... ldp x29, x2, [x0], #16; ldr x30, [x0]
    settled(s, Pe { x: x.insert(0, (nxt + 96) as u64).insert(SP, x[2]), ..s }, s2)  // mov sp, x2; ret
}

pub open spec fn context_switch_asm(s: Pe, s2: Pe) -> bool {
    let cur = s.x[1];
    let x = s.x.insert(2, s.x[SP]);  // mov x2, sp
    let m = save_regs(s.mem, cur as int, x, ctx_slots(2));  // stp x19, x20, [x1], #16 ... stp x29, x2, [x1], #16; str x30, [x1]
    let s1 = Pe { mem: m, x: x.insert(1, (cur + 96) as u64), ..s };
    exists|e: Pe| #[trigger] first_context_switch_asm(s1, e) && settled(s, e, s2)  // fallthrough
}

pub open spec fn context_switch_req(s: Pe, nxt: u64, cur: u64) -> bool {
    &&& s.sys[DAIF] & DAIF_I != 0
    &&& owns(s.mem, cur as int, CTX_SIZE)
    &&& owns(s.mem, nxt as int, CTX_SIZE)
    &&& cur + CTX_SIZE <= u64::MAX && nxt + CTX_SIZE <= u64::MAX
    &&& apart(nxt as int, CTX_SIZE, cur as int, CTX_SIZE)
}

pub open spec fn context_switch_ens(s: Pe, nxt: u64, cur: u64, s2: Pe) -> bool {
    &&& same_but_x_mem(s, s2)
    &&& only_regs(s.x, s2.x, switch_regs())
    &&& mem_frame(s.mem, s2.mem, cur as int, CTX_SIZE)
    &&& holds_regs(s2.mem, cur as int, s.x, ctx_slots(SP))
    &&& holds_regs(s.mem, nxt as int, s2.x, ctx_slots(SP))  // includes the new x30, i.e. the next pc
}

/// x0..x2 and the saved registers.
pub open spec fn switch_regs() -> ISet<int> {
    ISet::new(|r: int| 0 <= r <= 2 || 19 <= r <= 31)
}

pub proof fn ctx_slots_ok(spreg: int)
    requires
        spreg == 2 || spreg == SP,
    ensures
        slots_ok(ctx_slots(spreg), CTX_SIZE),
        forall|r: int|
            #[trigger] in_slots(ctx_slots(spreg), r) ==> 19 <= r <= 30 || r == spreg,
{
}

pub proof fn first_context_switch_ok(s: Pe, s2: Pe)
    requires
        owns(s.mem, s.x[0] as int, CTX_SIZE),
        first_context_switch_asm(s, s2),
    ensures
        settled(s, Pe { x: s2.x, ..s }, s2),
        holds_regs(s.mem, s.x[0] as int, s2.x, ctx_slots(SP)),
        only_regs(s.x, s2.x, switch_regs()),
{
    let (l, c) = (ctx_slots(2), ctx_slots(SP));
    let nxt = s.x[0] as int;
    ctx_slots_ok(2);
    load_ok(s.x, s.mem, nxt, l, CTX_SIZE);
    let x = load_regs(s.x, s.mem, nxt, l);
    assert forall|i: int| 0 <= i < c.len() implies rd64(s.mem, nxt + (#[trigger] c[i]).1)
        == s2.x[c[i].0] by {
        assert(x[l[i].0] == rd64(s.mem, nxt + l[i].1));
    }
    assert forall|r: int| !switch_regs().contains(r) implies #[trigger] s2.x[r] == s.x[r] by {
        assert(!in_slots(l, r));
    }
}

pub proof fn context_switch_ok(s: Pe, s2: Pe)
    requires
        context_switch_req(s, s.x[0], s.x[1]),
        context_switch_asm(s, s2),
    ensures
        context_switch_ens(s, s.x[0], s.x[1], s2),
{
    let (l, c) = (ctx_slots(2), ctx_slots(SP));
    let (nxt, cur) = (s.x[0] as int, s.x[1] as int);
    let x = s.x.insert(2, s.x[SP]);
    let m = save_regs(s.mem, cur, x, l);
    let s1 = Pe { mem: m, x: x.insert(1, (cur + 96) as u64), ..s };
    let e = choose|e: Pe| #[trigger] first_context_switch_asm(s1, e) && settled(s, e, s2);
    ctx_slots_ok(2);
    save_ok(s.mem, cur, x, l, CTX_SIZE);
    owns_sub(s.mem, m, nxt, CTX_SIZE, nxt, CTX_SIZE);
    first_context_switch_ok(s1, e);
    assert forall|i: int| 0 <= i < c.len() implies rd64(m, cur + (#[trigger] c[i]).1)
        == s.x[c[i].0] by {
        assert(rd64(m, cur + l[i].1) == x[l[i].0]);
    }
    assert forall|i: int| 0 <= i < c.len() implies rd64(s.mem, nxt + (#[trigger] c[i]).1)
        == s2.x[c[i].0] by {
        rd_eq(s.mem, m, nxt + c[i].1, 8);
    }
    assert forall|r: int| !switch_regs().contains(r) implies #[trigger] s2.x[r] == s.x[r] by {
        assert(s1.x[r] == s.x[r]);
        assert(e.x[r] == s1.x[r]);
    }
}

/// Task A switches away (`a` to `a2`); later somebody switches back to it
/// (`b` to `b2`) with A's saved context intact.
pub proof fn switch_roundtrip(a: Pe, a2: Pe, b: Pe, b2: Pe)
    requires
        context_switch_req(a, a.x[0], a.x[1]),
        context_switch_asm(a, a2),
        context_switch_req(b, b.x[0], b.x[1]),
        context_switch_asm(b, b2),
        b.x[0] == a.x[1],
        forall|i: int| a.x[1] <= i < a.x[1] + CTX_SIZE ==> #[trigger] b.mem[i] == a2.mem[i],
    ensures
        forall|r: int| 19 <= r <= 31 ==> #[trigger] b2.x[r] == a.x[r],
        b2.sys == b.sys,
{
    let c = ctx_slots(SP);
    context_switch_ok(a, a2);
    context_switch_ok(b, b2);
    assert forall|r: int| 19 <= r <= 31 implies #[trigger] b2.x[r] == a.x[r] by {
        let i = if r <= 29 { r - 19 } else if r == SP { 11 } else { 12 };
        assert(c[i].0 == r);
        rd_eq(a2.mem, b.mem, a.x[1] as int + c[i].1, 8);
    }
}

pub proof fn context_switch_sat() -> (r: (Pe, Pe))
    ensures
        context_switch_req(r.0, r.0.x[0], r.0.x[1]),
        context_switch_asm(r.0, r.1),
{
    let s = Pe {
        x: pe0().x.insert(0, 0x1000).insert(1, 0x2000),
        sys: pe0().sys.insert(DAIF, DAIF_I),
        ..pe0()
    };
    assert(0x80u64 & 0x80 != 0) by (bit_vector);
    let x = s.x.insert(2, s.x[SP]);
    let m = save_regs(s.mem, 0x2000, x, ctx_slots(2));
    let s1 = Pe { mem: m, x: x.insert(1, (0x2000 + 96) as u64), ..s };
    let x = load_regs(s1.x, m, 0x1000, ctx_slots(2));
    let e = settle(s1, Pe { x: x.insert(0, (0x1000 + 96) as u64).insert(SP, x[2]), ..s1 });
    assert(first_context_switch_asm(s1, e));
    (s, settle(s, e))
}

// ============================================================ traps and user mode
// @site src/arch/arm/trap/trap.rs:42 level=derived name=trap
// 作用: trap.S 是所有陷入的入口, 也包含进入用户态的 run_user. run_user 保存内核寄存器, 装入用户寄存器, eret 进入用户态, 并让 SP_EL1 停在上下文的末尾. 用户态发生陷入时, 入口从那里往下压栈, 正好把用户寄存器存回上下文, 然后恢复内核寄存器, 从 run_user 返回. 内核态发生陷入时, 入口在当前栈上存一个 TrapFrame, 调用 trap_handler, 再恢复.
// 前提 (run_user): 上下文 (38 个字) 和栈顶下方 96 字节归调用者, 互不重叠; 用户上下文的 spsr 满足 M[4:0] = 0 (AArch64 EL0), I = 0; 中断已关; 当前是 EL1h.
// 前提 (内核态陷入): 从 EL1h 陷入, 栈下方至少有 304 字节可写; 陷入时硬件已屏蔽全部中断.
// 前提 (两者): VBAR_EL1 指向 __vectors; SCTLR_EL1.SA = 0, 或者 sp 和上下文都按 16 字节对齐. run_user 还要求分页已打开 (SCTLR_EL1.M = 1), 否则用户态能访问全部物理内存; 并要求 SCTLR_EL1.UMA = 0, 否则用户态能自己屏蔽中断.
// 保证 (用户态往返): run_user 返回时 sp, x19 到 x30, TPIDR_EL1, VBAR_EL1 和页表根与调用前相同; 上下文里是陷入时的全部用户寄存器, SP_EL0, TPIDR_EL0, elr, spsr 和陷入编号; 浮点寄存器仍是用户的; DAIF 全部屏蔽; PAN 的值由 SPAN 决定 (pan_at_entry); 上下文和 96 字节栈空间以外的内存不变.
// 保证 (用户态往返): 进入用户态时的通用寄存器, sp, TPIDR_EL0, elr, spsr 就是上下文里的值, 浮点寄存器是调用 run_user 时的值 (user_entered).
// 保证 (用户态往返): 前提在返回后仍然成立, 所以可以反复调用, 中间也可以保存和恢复浮点状态 (user_loop_composes).
// 保证 (内核态往返): 只要 trap_handler 不改 TrapFrame, 并且返回时中断是关的, 执行 eret 之前 x0 到 x30, sp, elr, spsr, TPIDR_EL1 与刚陷入时相同. eret 之后 pc, 条件标志, 中断屏蔽位和 PAN 与被打断时相同 (kernel_trap_transparent). 处理程序若改了 TrapFrame 的 elr, 就从新地址继续, 异常表靠这一点工作.
// 注意: 用户态期间的假设写在 user_ran 里: 用户代码不能改动内核内存, SP_EL1 和特权寄存器, 只能经陷入离开. 它是关于硬件隔离和页表的公理, 没有证明.
// 注意: M = 0, I = 0 这个前提在调用 run_user 处没有写成 Safety 注释. 目前靠 spsr 初值为 0 且 set_process_state 只放行 NZCV, SS, IL 来保证. M 若指定 EL1, eret 会以内核权限跳到用户给的地址; 若指定 AArch32, 下次陷入的来源是 3, 会走内核分支.
// 注意: 内核态陷入返回时, TPIDR_EL1 恢复为陷入前的值. 处理程序睡眠后若迁移到别的 CPU, 它就指向错误的 CPU (已知缺陷, 目前 ARM 只支持单核, 不会触发). 见 kernel_trap_stale_tpidr.
// 注意: 改动 TrapFrame 的 sp 字段不起作用, 返回时 sp 总是帧地址加 304. __reserved 字段没有写入, Rust 读到的是栈上的旧值.
// 注意: 陷入时硬件是否设置 PAN 取决于 SCTLR_EL1.SPAN, 入口代码不清除它. 见 pan_breaks_user_access.
// 注意: RawUserContext 只有 8 字节对齐, run_user 却把 sp 指向它, 所以依赖启动代码写的 SA = 0. 打开 SA 后要给它加上 16 字节对齐.
// 注意: 启动代码把 SCTLR_EL1 的 EIS 和 EOS 也写成 0. 在实现了 FEAT_ExS 的 CPU 上, 陷入和 eret 因此不再同步上下文, 而代码在 msr 之后没有 isb. 规约没有考虑这种情况.
// 注意: run_user 返回后 x18 是用户的值, 没有恢复. 内核的 softfloat 目标把它当作普通的调用者保存寄存器.
// 注意: 来源为 0 (EL1t) 的陷入也走内核分支, 但那时存下的 sp 不是被打断的 sp. run_user 切换 sp 之后若发生 SError 或 FIQ, 状态会被破坏, 这里没有建模.
/// Offset of x0..x30 in `GeneralRegs`: x1..x29, a hole, x30, x0.
pub open spec fn general_off(r: int) -> int {
    if r == 0 { 248 } else if r == 30 { 240 } else { (r - 1) * 8 }
}

/// x0..x30 in `GeneralRegs`, indexed by register number.
pub open spec fn general_slots() -> Slots {
    Seq::new(31, |r: int| (r, general_off(r)))
}

pub spec const GENERAL_SIZE: int = 256;
pub spec const FRAME_SIZE: int = 304;  // trap_num, reserved, elr, spsr, sp, tpidr; GeneralRegs at 48

/// x19..x30 on the kernel stack.
pub open spec fn kstack_slots() -> Slots {
    Seq::new(12, |i: int| (19 + i, i * 8))
}

pub spec const KSAVE: int = 96;

/// SPSR.M[4:0] (0 is AArch64 EL0t) and SPSR.I.
pub spec const SPSR_USER_ZERO: u64 = 0x9f;

/// `_trap_return` up to and excluding the eret: sp points at a frame.
pub open spec fn trap_return(s: Pe) -> Pe {
    let f = s.x[SP] as int;  // add sp, sp, #16 skips trap_num
    let (elr, spsr) = (rd64(s.mem, f + 16), rd64(s.mem, f + 24));  // ldp x1, x2, [sp], #16
    let s1 = setsys(setsys(s, ELR_EL1, elr), SPSR_EL1, spsr);  // msr elr_el1, x1; msr spsr_el1, x2
    let x = s.x.insert(1, elr).insert(2, spsr);
    // add sp, sp, #16; ldp x1, x2, [sp], #16 ... ldr x29, [sp], #16; ldp lr, x0, [sp], #16
    let x = load_regs(x, s.mem, f + 48, general_slots());
    Pe { x: x.insert(SP, (f + 304) as u64), ..s1 }
}

/// run_user up to and excluding the eret. From here on x[SP] is SP_EL1.
pub open spec fn run_user_asm(s: Pe, s2: Pe) -> bool {
    let k = s.x[SP] - KSAVE;  // stp x29, x30, [sp, #-16]! ... stp x19, x20, [sp, #-16]!
    let m = save_regs(s.mem, k, s.x, kstack_slots());
    let ctx = s.x[0];
    let m = wr64(m, ctx + 8, k as u64);  // mov x1, sp; mov sp, x0; str x1, [sp, #8]
    let (sp0, tp0) = (rd64(m, ctx + 32), rd64(m, ctx + 40));  // ldp x1, x2, [sp, #32]
    let x = s.x.insert(1, sp0).insert(2, tp0).insert(SP, ctx);
    let s1 = Pe { mem: m, x: x, ..s };
    settled(s, trap_return(setsys(setsys(s1, SP_EL0, sp0), TPIDR_EL0, tp0)), s2)  // msr sp_el0, x1; msr tpidr_el0, x2
}

pub open spec fn user_ctx_ok(m: Mem, ctx: int) -> bool {
    rd64(m, ctx + 24) & SPSR_USER_ZERO == 0
}

pub open spec fn trap_legal(s: Pe) -> bool {
    &&& legal(s, ELR_EL1) && legal(s, SPSR_EL1) && legal(s, SP_EL0)
    &&& legal(s, TPIDR_EL0) && legal(s, TPIDR_EL1)
}

/// Using `sp` as a base does not raise an alignment fault.
pub open spec fn sp_ok(s: Pe, sp: u64) -> bool {
    s.sys[SCTLR_EL1] & SCTLR_SA == 0 || sp % 16 == 0
}

pub open spec fn run_user_req(s: Pe, ctx: u64) -> bool {
    let sp = s.x[SP];
    &&& trap_legal(s)
    &&& s.sys[VBAR_EL1] == vectors_addr()
    &&& s.sys[SPSEL] == 1  // EL1h, so that x[SP] is SP_EL1
    &&& s.sys[SCTLR_EL1] & SCTLR_M != 0  // else user code reaches all of physical memory
    &&& s.sys[SCTLR_EL1] & SCTLR_UMA == 0
    &&& sp_ok(s, sp) && sp_ok(s, ctx)
    &&& s.sys[DAIF] & DAIF_I != 0
    &&& sp >= KSAVE
    &&& owns(s.mem, sp - KSAVE, KSAVE)
    &&& owns(s.mem, ctx as int, FRAME_SIZE)
    &&& ctx + FRAME_SIZE <= u64::MAX
    &&& apart(sp - KSAVE, KSAVE, ctx as int, FRAME_SIZE)
    &&& user_ctx_ok(s.mem, ctx as int)
}

/// PSTATE.PAN after an exception to EL1 from code that was entered with
/// `spsr`: set if SPAN is 0, otherwise unchanged. EL0 cannot access it.
pub open spec fn pan_at_entry(sctlr: u64, spsr: u64) -> u64 {
    if !feat_pan() {
        0
    } else if sctlr & SCTLR_SPAN == 0 {
        PAN_BIT
    } else {
        spsr & PAN_BIT
    }
}

/// `u`, the state at the eret of `run_user`, enters user mode with exactly
/// what the context holds, and with the FP state run_user was called with.
pub open spec fn user_entered(s: Pe, ctx: int, u: Pe) -> bool {
    &&& holds_general(s.mem, ctx, u.x)
    &&& u.sys[ELR_EL1] == rd64(s.mem, ctx + 16)
    &&& u.sys[SPSR_EL1] == rd64(s.mem, ctx + 24)
    &&& u.sys[SP_EL0] == rd64(s.mem, ctx + 32)
    &&& u.sys[TPIDR_EL0] == rd64(s.mem, ctx + 40)
    &&& u.v == s.v && u.sys[FPSR] == s.sys[FPSR] && u.sys[FPCR] == s.sys[FPCR]
}

/// What user mode may do between the eret in state `s` and the vector entry
/// in state `t`: registers, FP state and most system registers (ELR, SPSR,
/// ESR, FAR, SP_EL0, ...) are arbitrary afterwards, but kernel memory, SP_EL1
/// and `kept_sys` are untouched. The hardware masks interrupts and records the
/// interrupted PSTATE (EL0t, I still clear) in SPSR_EL1. If SCTLR_EL1.SPAN is
/// 0 it also sets PSTATE.PAN. An axiom about the ISA and the page tables.
/// EL0 can change DAIF only if SCTLR_EL1.UMA is 1.
pub open spec fn user_ran(s: Pe, t: Pe) -> bool {
    &&& t.mem == s.mem
    &&& t.cpu == s.cpu && t.sw == s.sw
    &&& cache_wf(s) ==> cache_wf(t)
    &&& fpu_wf(s) ==> fpu_wf(t)
    &&& t.x[SP] == s.x[SP]
    &&& t.sys.dom() == s.sys.dom()
    &&& t.sys[SPSR_EL1] & 0x1f == 0  // EL0t
    &&& s.sys[SCTLR_EL1] & SCTLR_UMA == 0 ==> t.sys[SPSR_EL1] & DAIF_I == 0
    &&& t.sys[DAIF] == SPSR_DAIF
    &&& t.sys[PAN] == pan_at_entry(s.sys[SCTLR_EL1], s.sys[SPSR_EL1])
    &&& forall|c: int| kept_sys(c) ==> #[trigger] t.sys[c] == s.sys[c]
}

/// x0 as set by HANDLER.
pub open spec fn trap_num(source: u64, kind: u64) -> u64 {
    source | (kind << 16)  // mov x0, #source; movk x0, #kind, lsl #16
}

/// The vector entry and `trap_common`, up to the branch.
pub open spec fn trap_save(s: Pe, source: u64, kind: u64) -> Pe {
    let f = s.x[SP] - FRAME_SIZE;
    // stp lr, x0, [sp, #-16]! (before x0 changes); str x29, [sp, #-16]! ... stp x1, x2, [sp, #-16]!
    let m = save_regs(s.mem, f + 48, s.x, general_slots());
    let num = trap_num(source, kind);
    let (elr, spsr) = (s.sys[ELR_EL1], s.sys[SPSR_EL1]);  // add sp, sp, #-16; mrs x2, spsr_el1; mrs x1, elr_el1
    let m = wr64(wr64(m, f + 16, elr), f + 24, spsr);  // stp x1, x2, [sp, #-16]!
    let m = wr64(m, f, num);  // str x0, [sp, #-16]!
    Pe {
        mem: m,
        x: s.x.insert(0, num).insert(2, spsr).insert(1, num & 3).insert(SP, f as u64),  // mov x1, #3; and x1, x1, x0
        nzcv: cmp32((num & 3) as u32, 2),  // cmp x1, #2 (both small, so the 32-bit flags agree)
        ..s
    }
}

/// stp x1, x2, [sp, #32]
pub open spec fn sp_tpidr_saved(m: Mem, f: int, sp: u64, tpidr: u64) -> Mem {
    wr64(wr64(m, f + 32, sp), f + 40, tpidr)
}

/// A trap from user mode, from the vector to the `ret` to run_user's caller.
pub open spec fn trap_from_user_asm(t: Pe, source: u64, kind: u64, s2: Pe) -> bool {
    let s1 = trap_save(t, source, kind);
    let f = s1.x[SP] as int;
    let (sp0, tp0) = (t.sys[SP_EL0], t.sys[TPIDR_EL0]);  // mrs x2, tpidr_el0; mrs x1, sp_el0
    let m = sp_tpidr_saved(s1.mem, f, sp0, tp0);
    let k = rd64(m, f + 8);  // ldr x2, [sp, #8]; mov sp, x2
    let x = s1.x.insert(1, sp0).insert(2, k);
    let x = load_regs(x, m, k as int, kstack_slots());  // ldp x19, x20, [sp], #16 ... ldp x29, x30, [sp], #16
    &&& s1.x[1] == 2  // beq _trap_from_user
    &&& settled(t, Pe { mem: m, x: x.insert(SP, (k + KSAVE) as u64), ..s1 }, s2)  // ret
}

pub proof fn general_slots_ok()
    ensures
        slots_ok(general_slots(), GENERAL_SIZE),
        forall|r: int| 0 <= r <= 30 ==> #[trigger] general_slots()[r] == (r, general_off(r)),
        !in_slots(general_slots(), SP),
{
}

pub proof fn kstack_slots_ok()
    ensures
        slots_ok(kstack_slots(), KSAVE),
        forall|r: int| #[trigger] in_slots(kstack_slots(), r) ==> 19 <= r <= 30,
{
}

/// `f` holds registers x0..x30 in its `GeneralRegs`.
pub open spec fn holds_general(m: Mem, f: int, x: IMap<int, u64>) -> bool {
    forall|r: int| 0 <= r <= 30 ==> rd64(m, f + 48 + general_off(r)) == #[trigger] x[r]
}

/// The frame describes the interrupted state.
pub open spec fn holds_frame(
    m: Mem,
    f: int,
    x: IMap<int, u64>,
    num: u64,
    elr: u64,
    spsr: u64,
    sp: u64,
    tpidr: u64,
) -> bool {
    &&& rd64(m, f) == num
    &&& rd64(m, f + 16) == elr
    &&& rd64(m, f + 24) == spsr
    &&& rd64(m, f + 32) == sp
    &&& rd64(m, f + 40) == tpidr
    &&& holds_general(m, f, x)
}

pub proof fn trap_return_ok(s: Pe)
    requires
        s.x[SP] + FRAME_SIZE <= u64::MAX,
    ensures
        ({
            let (f, t) = (s.x[SP] as int, trap_return(s));
            &&& holds_general(s.mem, f, t.x)
            &&& t.x[SP] == f + FRAME_SIZE
            &&& t.sys == s.sys.insert(ELR_EL1, rd64(s.mem, f + 16)).insert(
                SPSR_EL1,
                rd64(s.mem, f + 24),
            )
            &&& t == (Pe { x: t.x, sys: t.sys, ..s })
        }),
{
    let f = s.x[SP] as int;
    let l = general_slots();
    let x = s.x.insert(1, rd64(s.mem, f + 16)).insert(2, rd64(s.mem, f + 24));
    general_slots_ok();
    load_ok(x, s.mem, f + 48, l, GENERAL_SIZE);
    let t = trap_return(s);
    assert forall|r: int| 0 <= r <= 30 implies rd64(s.mem, f + 48 + general_off(r))
        == #[trigger] t.x[r] by {
        assert(l[r].0 == r);
    }
}

pub proof fn run_user_ok(s: Pe, s2: Pe)
    requires
        run_user_req(s, s.x[0]),
        run_user_asm(s, s2),
    ensures
        ({
            let (ctx, k) = (s.x[0] as int, s.x[SP] - KSAVE);
            // eret will enter EL0 at the saved elr with interrupts enabled there
            &&& s2.sys[SPSR_EL1] & SPSR_USER_ZERO == 0
            &&& s2.sys[SPSR_EL1] == rd64(s.mem, ctx + 24)
            &&& s2.sys[ELR_EL1] == rd64(s.mem, ctx + 16)
            &&& s2.sys[SP_EL0] == rd64(s.mem, ctx + 32)
            &&& s2.sys[TPIDR_EL0] == rd64(s.mem, ctx + 40)
            &&& holds_general(s.mem, ctx, s2.x)
            &&& s2.x[SP] == ctx + FRAME_SIZE  // the next trap pushes into the context
            &&& forall|c: int|
                c != SPSR_EL1 && c != ELR_EL1 && c != SP_EL0 && c != TPIDR_EL0
                    ==> #[trigger] s2.sys[c] == s.sys[c]
            &&& s2.sys.dom() == s.sys.dom()
            &&& s2.v == s.v && s2.cpu == s.cpu && s2.sw == s.sw
            &&& cache_wf(s) ==> cache_wf(s2)
            &&& holds_regs(s2.mem, k, s.x, kstack_slots())
            &&& rd64(s2.mem, ctx + 8) == k
            &&& s2.mem.dom() == s.mem.dom()
            &&& forall|i: int|
                !(k <= i < k + KSAVE) && !(ctx + 8 <= i < ctx + 16) ==> #[trigger] s2.mem[i]
                    == s.mem[i]
        }),
{
    let (ctx, k) = (s.x[0] as int, s.x[SP] - KSAVE);
    let l = kstack_slots();
    let m1 = save_regs(s.mem, k, s.x, l);
    let m = wr64(m1, ctx + 8, k as u64);
    kstack_slots_ok();
    save_ok(s.mem, k, s.x, l, KSAVE);
    owns_sub(s.mem, m1, ctx, FRAME_SIZE, ctx + 8, 8);
    wr64_ok(m1, ctx + 8, k as u64);
    assert forall|i: int| 0 <= i < l.len() implies rd64(m, k + (#[trigger] l[i]).1)
        == s.x[l[i].0] by {
        rd64_wr64(m1, ctx + 8, k as u64, k + l[i].1);
    }
    // everything in the context except word 1 is as the caller left it
    assert forall|a: int| ctx + 16 <= a && a + 8 <= ctx + FRAME_SIZE implies #[trigger] rd64(m, a)
        == rd64(s.mem, a) by {
        rd_eq(s.mem, m, a, 8);
    }
    let (sp0, tp0) = (rd64(m, ctx + 32), rd64(m, ctx + 40));
    let s1 = Pe { mem: m, x: s.x.insert(1, sp0).insert(2, tp0).insert(SP, ctx as u64), ..s };
    let s1 = setsys(setsys(s1, SP_EL0, sp0), TPIDR_EL0, tp0);
    trap_return_ok(s1);
    let e = trap_return(s1);
    assert(settled(s, e, s2));
    assert(s2.sys.dom() =~= s.sys.dom());
    assert forall|r: int| 0 <= r <= 30 implies rd64(s.mem, ctx + 48 + general_off(r))
        == #[trigger] s2.x[r] by {
        assert(rd64(m, ctx + 48 + general_off(r)) == e.x[r]);
    }
}

/// The whole frame after `trap_common` and the store of sp and tpidr.
pub proof fn trap_save_ok(s: Pe, source: u64, kind: u64, sp: u64, tpidr: u64)
    requires
        s.x[SP] >= FRAME_SIZE,
        owns(s.mem, s.x[SP] - FRAME_SIZE, FRAME_SIZE),
    ensures
        ({
            let f = s.x[SP] - FRAME_SIZE;
            let m = sp_tpidr_saved(trap_save(s, source, kind).mem, f, sp, tpidr);
            &&& holds_frame(
                m,
                f,
                s.x,
                trap_num(source, kind),
                s.sys[ELR_EL1],
                s.sys[SPSR_EL1],
                sp,
                tpidr,
            )
            &&& mem_frame(s.mem, m, f, FRAME_SIZE)
            &&& rd64(m, f + 8) == rd64(s.mem, f + 8)  // __reserved is not written
        }),
{
    let f = s.x[SP] - FRAME_SIZE;
    let l = general_slots();
    let num = trap_num(source, kind);
    let (elr, spsr) = (s.sys[ELR_EL1], s.sys[SPSR_EL1]);
    general_slots_ok();
    owns_sub(s.mem, s.mem, f, FRAME_SIZE, f + 48, GENERAL_SIZE);
    let m0 = save_regs(s.mem, f + 48, s.x, l);
    save_ok(s.mem, f + 48, s.x, l, GENERAL_SIZE);
    let m1 = wr64(m0, f + 16, elr);
    owns_sub(s.mem, m0, f, FRAME_SIZE, f + 16, 8);
    wr64_ok(m0, f + 16, elr);
    let m2 = wr64(m1, f + 24, spsr);
    owns_sub(s.mem, m1, f, FRAME_SIZE, f + 24, 8);
    wr64_ok(m1, f + 24, spsr);
    let m3 = wr64(m2, f, num);
    owns_sub(s.mem, m2, f, FRAME_SIZE, f, 8);
    wr64_ok(m2, f, num);
    let m4 = wr64(m3, f + 32, sp);
    owns_sub(s.mem, m3, f, FRAME_SIZE, f + 32, 8);
    wr64_ok(m3, f + 32, sp);
    let m5 = wr64(m4, f + 40, tpidr);
    owns_sub(s.mem, m4, f, FRAME_SIZE, f + 40, 8);
    wr64_ok(m4, f + 40, tpidr);
    rd64_wr64(m1, f + 24, spsr, f + 16);
    rd64_wr64(m2, f, num, f + 16);
    rd64_wr64(m2, f, num, f + 24);
    rd64_wr64(m3, f + 32, sp, f);
    rd64_wr64(m3, f + 32, sp, f + 16);
    rd64_wr64(m3, f + 32, sp, f + 24);
    rd64_wr64(m4, f + 40, tpidr, f);
    rd64_wr64(m4, f + 40, tpidr, f + 16);
    rd64_wr64(m4, f + 40, tpidr, f + 24);
    rd64_wr64(m4, f + 40, tpidr, f + 32);
    assert forall|i: int| !(f <= i < f + 8) && !(f + 16 <= i < f + FRAME_SIZE) implies
        #[trigger] m5[i] == s.mem[i] by {
        assert(m4[i] == m3[i] && m3[i] == m2[i] && m2[i] == m1[i] && m1[i] == m0[i]);
    }
    rd_eq(s.mem, m5, f + 8, 8);
    assert forall|r: int| 0 <= r <= 30 implies rd64(m5, f + 48 + general_off(r))
        == #[trigger] s.x[r] by {
        assert(l[r] == (r, general_off(r)));
        assert(rd64(m0, f + 48 + l[r].1) == s.x[l[r].0]);
        assert forall|i: int| f + 48 <= i implies #[trigger] m5[i] == m0[i] by {
            assert(m4[i] == m3[i] && m3[i] == m2[i] && m2[i] == m1[i]);
        }
        rd_eq(m0, m5, f + 48 + general_off(r), 8);
    }
}

/// run_user as its Rust caller sees it: enter user mode, run anything there,
/// trap back. `u` is the state at the eret, `t` the state at the vector,
/// `kind` the kind of exception.
pub open spec fn run_user_ens(s: Pe, ctx: u64, u: Pe, t: Pe, kind: u64, s2: Pe) -> bool {
    let k = s.x[SP] - KSAVE;
    &&& user_entered(s, ctx as int, u) && user_ran(u, t)
    &&& s2.x[SP] == s.x[SP]
    &&& forall|r: int| 19 <= r <= 30 ==> #[trigger] s2.x[r] == s.x[r]
    &&& s2.cpu == s.cpu && s2.sw == s.sw
    &&& s2.sys == t.sys
    &&& s2.sys.dom() == s.sys.dom()
    &&& forall|c: int| kept_sys(c) ==> #[trigger] s2.sys[c] == s.sys[c]
    &&& s2.sys[DAIF] == SPSR_DAIF
    &&& s2.sys[PAN] == pan_at_entry(s.sys[SCTLR_EL1], rd64(s.mem, ctx + 24))
    &&& s2.v == t.v  // still the user's, for FpuContext::save; FPSR and FPCR are in sys
    &&& fpu_wf(s) ==> fpu_wf(s2)
    &&& cache_wf(s) ==> cache_wf(s2)
    &&& holds_frame(
        s2.mem,
        ctx as int,
        t.x,
        trap_num(2, kind),
        t.sys[ELR_EL1],
        t.sys[SPSR_EL1],
        t.sys[SP_EL0],
        t.sys[TPIDR_EL0],
    )
    &&& user_ctx_ok(s2.mem, ctx as int)
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|i: int|
        !(k <= i < k + KSAVE) && !(ctx <= i < ctx + FRAME_SIZE) ==> #[trigger] s2.mem[i]
            == s.mem[i]
}

pub proof fn trap_num_source(source: u64, kind: u64)
    requires
        source < 4,
    ensures
        trap_num(source, kind) & 3 == source,
{
    assert(source < 4 ==> (source | (kind << 16)) & 3 == source) by (bit_vector);
}

pub proof fn trap_ok(s: Pe, u: Pe, t: Pe, kind: u64, s2: Pe)
    requires
        run_user_req(s, s.x[0]),
        run_user_asm(s, u),
        user_ran(u, t),
        trap_from_user_asm(t, 2, kind, s2),  // the vector for AArch64 EL0
    ensures
        run_user_ens(s, s.x[0], u, t, kind, s2),
{
    let (ctx, k) = (s.x[0] as int, s.x[SP] - KSAVE);
    let l = kstack_slots();
    run_user_ok(s, u);
    kstack_slots_ok();
    owns_sub(s.mem, t.mem, ctx, FRAME_SIZE, ctx, FRAME_SIZE);
    trap_save_ok(t, 2, kind, t.sys[SP_EL0], t.sys[TPIDR_EL0]);
    let s1 = trap_save(t, 2, kind);
    let m = sp_tpidr_saved(s1.mem, ctx, t.sys[SP_EL0], t.sys[TPIDR_EL0]);
    assert(s2.mem == m);
    assert(rd64(m, ctx + 8) == k);
    load_ok(s1.x.insert(1, t.sys[SP_EL0]).insert(2, k as u64), m, k, l, KSAVE);
    assert(kept_sys(SCTLR_EL1));
    let p = t.sys[SPSR_EL1];
    assert(p & 0x1f == 0 && p & 0x80 == 0 ==> p & 0x9f == 0) by (bit_vector);
    assert forall|r: int| 19 <= r <= 30 implies #[trigger] s2.x[r] == s.x[r] by {
        assert(l[r - 19] == (r, (r - 19) * 8));
        rd_eq(u.mem, m, k + (r - 19) * 8, 8);
    }
}

/// The hypotheses of `trap_ok` can be met: every run_user can come back.
pub proof fn user_trap_exists(s: Pe, u: Pe, kind: u64) -> (r: (Pe, Pe))
    requires
        run_user_req(s, s.x[0]),
        run_user_asm(s, u),
        legal(s, DAIF),
        if feat_pan() { legal(s, PAN) } else { s.sys[PAN] == 0 },
    ensures
        user_ran(u, r.0),
        trap_from_user_asm(r.0, 2, kind, r.1),
{
    run_user_ok(s, u);
    let p = u.sys[SPSR_EL1];
    assert(p & 0x9f == 0 ==> p & 0x1f == 0 && p & 0x80 == 0) by (bit_vector);
    let t = setsys(u, DAIF, SPSR_DAIF);
    let t = if feat_pan() { setsys(t, PAN, pan_at_entry(u.sys[SCTLR_EL1], p)) } else { t };
    assert(t.sys.dom() =~= u.sys.dom());
    trap_num_source(2, kind);
    let s1 = trap_save(t, 2, kind);
    let f = s1.x[SP] as int;
    let m = sp_tpidr_saved(s1.mem, f, t.sys[SP_EL0], t.sys[TPIDR_EL0]);
    let k = rd64(m, f + 8);
    let x = load_regs(s1.x.insert(1, t.sys[SP_EL0]).insert(2, k), m, k as int, kstack_slots());
    (t, settle(t, Pe { mem: m, x: x.insert(SP, (k + KSAVE) as u64), ..s1 }))
}

/// A user trap always takes the branch back to run_user's caller.
pub proof fn user_trap_branch(t: Pe, kind: u64)
    ensures
        trap_save(t, 2, kind).x[1] == 2,
{
    trap_num_source(2, kind);
}

/// A trap from the kernel, from the vector to the first instruction of
/// trap_handler. `ra` is the address after the `bl`.
pub open spec fn trap_from_kernel_asm(t: Pe, source: u64, kind: u64, ra: u64, h: Pe) -> bool {
    let s1 = trap_save(t, source, kind);
    let f = s1.x[SP];
    let (sp, tp) = ((f + 38 * 8) as u64, t.sys[TPIDR_EL1]);  // mrs x2, tpidr_el1; add x1, sp, #38*8
    let m = sp_tpidr_saved(s1.mem, f as int, sp, tp);
    let x = s1.x.insert(2, tp).insert(1, sp).insert(0, f).insert(LR, ra);  // mov x0, sp; bl trap_handler
    &&& s1.x[1] != 2  // beq not taken
    &&& settled(t, Pe { mem: m, x: x, ..s1 }, h)
}

/// A trap from EL1h always takes the kernel branch.
pub proof fn kernel_trap_exists(t: Pe, kind: u64, ra: u64) -> (h: Pe)
    ensures
        trap_from_kernel_asm(t, 1, kind, ra, h),
{
    trap_num_source(1, kind);
    let s1 = trap_save(t, 1, kind);
    let f = s1.x[SP];
    let (sp, tp) = ((f + 38 * 8) as u64, t.sys[TPIDR_EL1]);
    let m = sp_tpidr_saved(s1.mem, f as int, sp, tp);
    settle(t, Pe { mem: m, x: s1.x.insert(2, tp).insert(1, sp).insert(0, f).insert(LR, ra), ..s1 })
}

/// After trap_handler returns, up to and excluding the eret. The loads may
/// also move cache lines, which the result does not show.
pub open spec fn kernel_trap_return(r: Pe) -> Pe {
    let tp = rd64(r.mem, r.x[SP] + 40);  // ldr x1, [sp, #40]
    trap_return(setsys(setx(r, 1, tp), TPIDR_EL1, tp))  // msr tpidr_el1, x1; b _trap_return
}

/// `t` is a state at the vector, so the hardware has just masked DAIF.
pub open spec fn kernel_trap_req(t: Pe) -> bool {
    &&& trap_legal(t)
    &&& t.sys[VBAR_EL1] == vectors_addr()
    &&& t.sys[DAIF] == SPSR_DAIF
    &&& sp_ok(t, t.x[SP])
    &&& t.x[SP] >= FRAME_SIZE
    &&& owns(t.mem, t.x[SP] - FRAME_SIZE, FRAME_SIZE)
}

/// What trap_handler is given.
pub open spec fn kernel_trap_ens(t: Pe, source: u64, kind: u64, ra: u64, h: Pe) -> bool {
    let f = t.x[SP] - FRAME_SIZE;
    &&& h.x[0] == f && h.x[SP] == f && h.x[LR] == ra
    &&& h.sys == t.sys && h.v == t.v
    &&& only_regs(t.x, h.x, iset![0int, 1, 2, LR, SP])
    &&& cache_wf(t) ==> cache_wf(h)
    &&& mem_frame(t.mem, h.mem, f, FRAME_SIZE)
    &&& holds_frame(
        h.mem,
        f,
        t.x,
        trap_num(source, kind),
        t.sys[ELR_EL1],
        t.sys[SPSR_EL1],
        t.x[SP],
        t.sys[TPIDR_EL1],
    )
}

pub proof fn kernel_trap_ok(t: Pe, source: u64, kind: u64, ra: u64, h: Pe)
    requires
        kernel_trap_req(t),
        trap_from_kernel_asm(t, source, kind, ra, h),
    ensures
        kernel_trap_ens(t, source, kind, ra, h),
{
    trap_save_ok(t, source, kind, t.x[SP], t.sys[TPIDR_EL1]);
}

/// The handler returned with sp and the frame as it found them, except
/// possibly `elr`, which handle_user_page_fault redirects. IRQs are masked
/// again, so nothing can overwrite ELR and SPSR before the eret.
pub open spec fn handler_kept(h: Pe, r: Pe) -> bool {
    let f = h.x[SP];
    &&& r.x[SP] == f
    &&& r.sys[DAIF] & DAIF_I != 0
    &&& forall|i: int|
        f <= i < f + FRAME_SIZE && !(f + 16 <= i < f + 24) ==> #[trigger] r.mem[i] == h.mem[i]
}

/// Just before the eret everything but elr is as it was at the vector.
pub proof fn kernel_trap_roundtrip(t: Pe, kind: u64, ra: u64, h: Pe, r: Pe)
    requires
        kernel_trap_req(t),
        trap_from_kernel_asm(t, 1, kind, ra, h),  // the vector for EL1h
        handler_kept(h, r),
    ensures
        ({
            let b = kernel_trap_return(r);
            &&& forall|i: int| 0 <= i <= 31 ==> #[trigger] b.x[i] == t.x[i]
            &&& b.sys[ELR_EL1] == rd64(r.mem, h.x[SP] + 16)
            &&& b.sys[SPSR_EL1] == t.sys[SPSR_EL1]
            &&& b.sys[TPIDR_EL1] == t.sys[TPIDR_EL1]
            &&& b.mem == r.mem
        }),
{
    let f = t.x[SP] - FRAME_SIZE;
    kernel_trap_ok(t, 1, kind, ra, h);
    let r1 = setsys(setx(r, 1, rd64(r.mem, f + 40)), TPIDR_EL1, rd64(r.mem, f + 40));
    trap_return_ok(r1);
    assert forall|a: int| f + 24 <= a && a + 8 <= f + FRAME_SIZE implies #[trigger] rd64(r.mem, a)
        == rd64(h.mem, a) by {
        rd_eq(h.mem, r.mem, a, 8);
    }
    let b = kernel_trap_return(r);
    assert(b == trap_return(r1));
    assert forall|i: int| 0 <= i <= 31 implies #[trigger] b.x[i] == t.x[i] by {
        if i <= 30 {
            assert(rd64(r.mem, f + 48 + general_off(i)) == b.x[i]);
            assert(rd64(h.mem, f + 48 + general_off(i)) == t.x[i]);
        }
    }
}

/// `eret`: the state and pc after it. SPSR.M (the target EL) is not modelled.
pub open spec fn eret(s: Pe) -> (Pe, u64) {
    let p = s.sys[SPSR_EL1];
    let sys = s.sys.insert(DAIF, p & SPSR_DAIF).insert(PAN, p & PAN_BIT);
    (Pe { nzcv: p & SPSR_NZCV, sys: sys, ..s }, s.sys[ELR_EL1])
}

/// Hardware exception entry from EL1h: kernel code in state `i`, about to
/// execute `pc`, is interrupted; `t` is the state at the vector.
pub open spec fn takes_trap(i: Pe, pc: u64, t: Pe) -> bool {
    let p = t.sys[SPSR_EL1];
    &&& t.x == i.x && t.mem == i.mem && t.sys[TPIDR_EL1] == i.sys[TPIDR_EL1]
    &&& t.sys[ELR_EL1] == pc
    &&& p & SPSR_NZCV == i.nzcv && p & SPSR_DAIF == i.sys[DAIF] && p & PAN_BIT == i.sys[PAN]
}

/// After the eret x0..x30, sp, pc, NZCV, DAIF, PAN and TPIDR_EL1 are what they
/// were when the kernel code was interrupted, if the handler kept the frame
/// (elr included). FP registers, FPSR, FPCR, SP_EL0, TPIDR_EL0 and memory
/// outside the frame are whatever the handler left.
pub proof fn kernel_trap_transparent(i: Pe, pc: u64, t: Pe, kind: u64, ra: u64, h: Pe, r: Pe)
    requires
        takes_trap(i, pc, t),
        kernel_trap_req(t),
        trap_from_kernel_asm(t, 1, kind, ra, h),
        handler_kept(h, r),
        rd64(r.mem, h.x[SP] + 16) == rd64(h.mem, h.x[SP] + 16),
    ensures
        ({
            let (e, pc2) = eret(kernel_trap_return(r));
            &&& pc2 == pc
            &&& forall|n: int| 0 <= n <= 31 ==> #[trigger] e.x[n] == i.x[n]
            &&& e.nzcv == i.nzcv
            &&& e.sys[DAIF] == i.sys[DAIF] && e.sys[PAN] == i.sys[PAN]
            &&& e.sys[TPIDR_EL1] == i.sys[TPIDR_EL1]
        }),
{
    kernel_trap_ok(t, 1, kind, ra, h);
    kernel_trap_roundtrip(t, kind, ra, h, r);
    let b = kernel_trap_return(r);
    assert forall|n: int| 0 <= n <= 31 implies #[trigger] eret(b).0.x[n] == i.x[n] by {
        assert(b.x[n] == t.x[n]);
    }
}

/// Known defect: if the handler slept and came back on a CPU whose base
/// differs, the return path overwrites that base with the stale one.
pub proof fn kernel_trap_stale_tpidr(t: Pe, kind: u64, ra: u64, h: Pe, r: Pe)
    requires
        kernel_trap_req(t),
        trap_from_kernel_asm(t, 1, kind, ra, h),
        handler_kept(h, r),
        r.sys[TPIDR_EL1] != t.sys[TPIDR_EL1],
    ensures
        kernel_trap_return(r).sys[TPIDR_EL1] != r.sys[TPIDR_EL1],
{
    kernel_trap_roundtrip(t, kind, ra, h, r);
}

/// On a CPU with FEAT_PAN, SCTLR_EL1.SPAN = 0 (as set by bsp_boot.S) makes
/// every access to user memory fail once run_user has returned.
pub proof fn pan_breaks_user_access(
    s: Pe,
    u: Pe,
    t: Pe,
    kind: u64,
    s2: Pe,
    c: Pe,
    k: nat,
    obs: spec_fn(int) -> u8,
    at_store: bool,
    c2: Pe,
)
    requires
        feat_pan(),
        s.sys[SCTLR_EL1] == SCTLR_BOOT,
        run_user_req(s, s.x[0]),
        run_user_asm(s, u),
        user_ran(u, t),
        trap_from_user_asm(t, 2, kind, s2),
        // the kernel then copies from user space, with PAN as run_user left it
        c.sys == s2.sys,
        memcpy_fallible_req(c, c.x[0], c.x[1], c.x[2]),
        c.x[1] < max_user(),
        memcpy_fallible_asm(c, k, obs, at_store, c2),
    ensures
        c2.x[0] == c.x[2],  // nothing was copied
{
    trap_ok(s, u, t, kind, s2);
    assert(kept_sys(SCTLR_EL1));
    assert(s2.sys[SCTLR_EL1] == s.sys[SCTLR_EL1]);
    assert(0x1005u64 & 0x80_0000 == 0) by (bit_vector);
    memcpy_fallible_ok(c, k, obs, at_store, c2);
}

pub proof fn trap_sat() -> (r: (Pe, Pe))
    ensures
        run_user_req(r.0, r.0.x[0]),
        run_user_asm(r.0, r.1),
        kernel_trap_req(r.0),
{
    let s = Pe {
        x: pe0().x.insert(SP, 0x9000).insert(0, 0x1000),
        sys: pe0().sys.insert(DAIF, SPSR_DAIF).insert(VBAR_EL1, vectors_addr()).insert(SPSEL, 1).insert(
            SCTLR_EL1,
            1,
        ),
        ..pe0()
    };
    reveal_with_fuel(rd, 9);
    assert(1u64 & 1 != 0 && 1u64 & 0x200 == 0 && 1u64 & 8 == 0) by (bit_vector);
    assert(rd64(s.mem, 0x1018int) == 0);
    assert(0u64 & 0x9f == 0 && 0u64 & 0x200 == 0 && 0u64 & 8 == 0 && 0x3c0u64 & 0x80 != 0)
        by (bit_vector);
    let k = 0x9000 - KSAVE;
    let m = wr64(save_regs(s.mem, k, s.x, kstack_slots()), 0x1008, k as u64);
    let (sp0, tp0) = (rd64(m, 0x1020), rd64(m, 0x1028));
    let s1 = Pe { mem: m, x: s.x.insert(1, sp0).insert(2, tp0).insert(SP, 0x1000), ..s };
    (s, settle(s, trap_return(setsys(setsys(s1, SP_EL0, sp0), TPIDR_EL0, tp0))))
}

/// Runs the user task until it traps. The ghosts are the state at the eret,
/// the state at the vector, and the kind of exception.
#[verifier::external_body]
pub unsafe fn run_user(ctx: *mut u8, Tracked(h): Tracked<&mut PeTok>) -> (r: Ghost<(Pe, Pe, u64)>)
    requires
        run_user_req(old(h)@, ctx as usize as u64),
    ensures
        r@.2 < 4,
        run_user_ens(old(h)@, ctx as usize as u64, r@.0, r@.1, r@.2, final(h)@),
{
    unimplemented!()
}

/// The contract of run_user gives back its own precondition, and FP state in a
/// separate buffer can be saved and restored in between. `s`, `s1`, `s2`, `s3`
/// are the states before run_user, after it, after the save, after the load.
pub proof fn user_loop_step(s: Pe, ctx: u64, fp: u64, u: Pe, t: Pe, kind: u64, s1: Pe, s2: Pe, s3: Pe)
    requires
        run_user_req(s, ctx),
        fpu_req(s, fp),
        apart(ctx as int, FRAME_SIZE, fp as int, FPU_SIZE),
        apart(s.x[SP] - KSAVE, KSAVE, fp as int, FPU_SIZE),
        run_user_ens(s, ctx, u, t, kind, s1),
        fpu_req(s1, fp) ==> fpu_save_ens(s1, fp, s2),
        fpu_req(s2, fp) ==> fpu_load_ens(s2, fp, s3),
    ensures
        fpu_req(s1, fp) && fpu_req(s2, fp) && fpu_req(s3, fp),
        run_user_req(s1, ctx) && run_user_req(s2, ctx) && run_user_req(s3, ctx),
        s3.x[SP] == s.x[SP],
        s3.v == t.v,  // the user's FP registers survive the round trip
{
    let (k, c, f) = (s.x[SP] - KSAVE, ctx as int, fp as int);
    assert(0x3c0u64 & 0x80 != 0) by (bit_vector);
    assert(kept_sys(CPACR_EL1) && kept_sys(VBAR_EL1) && kept_sys(SPSEL) && kept_sys(SCTLR_EL1));
    owns_sub(s.mem, s1.mem, k, KSAVE, k, KSAVE);
    owns_sub(s.mem, s1.mem, c, FRAME_SIZE, c, FRAME_SIZE);
    owns_sub(s.mem, s1.mem, f, FPU_SIZE, f, FPU_SIZE);
    assert(fpu_req(s1, fp));
    owns_sub(s1.mem, s2.mem, k, KSAVE, k, KSAVE);
    owns_sub(s1.mem, s2.mem, c, FRAME_SIZE, c, FRAME_SIZE);
    owns_sub(s1.mem, s2.mem, f, FPU_SIZE, f, FPU_SIZE);
    rd64_frame(s1.mem, s2.mem, f + 8, FPU_SIZE - 8, c + 24);
    assert(fpu_wf(s2));
    assert(fpu_req(s2, fp));
    assert forall|i: int| s3.v.dom().contains(i) implies s3.v[i] == s1.v[i] by {
        assert(0 <= i < 32);
        assert(rd(s2.mem, fp + 16 + i * 16, 16) == s1.v[i]);
        assert(rd(s2.mem, fp + 16 + i * 16, 16) == s3.v[i]);
    }
    assert(s3.v =~= s1.v);
}

/// The same sequence as a caller writes it, checked against the stubs.
pub unsafe fn user_loop_composes(ctx: *mut u8, fp: *mut u8, Tracked(h): Tracked<&mut PeTok>)
    requires
        run_user_req(old(h)@, ctx as usize as u64),
        fpu_req(old(h)@, fp as usize as u64),
        apart(ctx as usize as int, FRAME_SIZE, fp as usize as int, FPU_SIZE),
        apart(old(h)@.x[SP] - KSAVE, KSAVE, fp as usize as int, FPU_SIZE),
    ensures
        final(h)@.x[SP] == old(h)@.x[SP],
{
    let ghost s = h@;
    let r = run_user(ctx, Tracked(h));
    let ghost s1 = h@;
    proof {
        // fpu_req(s1) from the contract of run_user
        assert(0x3c0u64 & 0x80 != 0) by (bit_vector);
        assert(kept_sys(CPACR_EL1));
        owns_sub(s.mem, s1.mem, fp as usize as int, FPU_SIZE, fp as usize as int, FPU_SIZE);
    }
    save_fpsimd_context(fp, Tracked(h));
    let ghost s2 = h@;
    proof {
        owns_sub(s1.mem, s2.mem, fp as usize as int, FPU_SIZE, fp as usize as int, FPU_SIZE);
    }
    load_fpsimd_context(fp, Tracked(h));
    proof {
        user_loop_step(s, ctx as usize as u64, fp as usize as u64, r@.0, r@.1, r@.2, s1, s2, h@);
    }
    let r2 = run_user(ctx, Tracked(h));
}

// ============================================================ boot
pub spec const TCR_BOOT: u64 = 0x5_b510_3510;
pub spec const MAIR_BOOT: u64 = 0xff;  // attribute 0: normal write-back; 1: device
pub spec const SCTLR_BOOT: u64 = 0x1005;  // I | C | M
pub spec const PTE_TABLE: u64 = 0x3;  // PTE_VALID | PTE_NON_HUGE
pub spec const PTE_BLOCK: u64 = 0x701;  // PTE_VALID | PTE_SH_INNER | PTE_ACCESS
pub spec const GB: u64 = 0x4000_0000;
pub spec const LINEAR_BASE: u64 = 0xffff_8000_0000_0000;
pub spec const KERNEL_VMA: u64 = 0xffff_ffff_0000_0000;

/// Link-time and load-time addresses used by bsp_boot.S. Physical, except the
/// `_va` ones.
pub ghost struct BootSyms {
    pub img: u64,  // _header as loaded
    pub img_len: nat,  // __kernel_size
    pub header4: u64,  // _header_4 as linked
    pub header4_run: u64,  // _header_4 as loaded
    pub l4: u64,  // boot_l4pt
    pub l3_id: u64,  // boot_l3pt_linear_id
    pub l3_k: u64,  // boot_l3pt_kernel
    pub stack_top_va: u64,  // boot_stack_top + KERNEL_VMA
    pub cpu_local_va: u64,  // __cpu_local_start
    pub dtb: u64,  // the device tree
}

/// The page tables the assembler put into the image.
pub open spec fn boot_tables(m: Mem, y: BootSyms) -> bool {
    // .quad boot_l3pt_linear_id + 3; .zero 255 * 8; .quad the same; .zero 254 * 8; .quad boot_l3pt_kernel + 3
    &&& forall|i: u64| i < 512 ==> #[trigger] rd64(m, y.l4 + i * 8) == (if i == 0 || i == 256 {
        (y.l3_id + PTE_TABLE) as u64
    } else if i == 511 {
        (y.l3_k + PTE_TABLE) as u64
    } else {
        0
    })
    // .rept 512: .quad (i << 30) | PTE_BLOCK
    &&& forall|i: u64| i < 512 ==> #[trigger] rd64(m, y.l3_id + i * 8) == (i << 30) | PTE_BLOCK
    // .zero 508 * 8; .quad (0 << 30) | PTE_BLOCK; ... (2 << 30) | PTE_BLOCK; .quad 0
    &&& forall|i: u64| i < 512 ==> #[trigger] rd64(m, y.l3_k + i * 8) == (if 508 <= i < 511 {
        (((i - 508) as u64) << 30) | PTE_BLOCK
    } else {
        0
    })
}

/// The table walk for 4 KiB granules and 48-bit addresses, as far as these
/// tables need it: one table level, then a 1 GiB block. Both TTBRs hold `root`.
pub open spec fn walk(m: Mem, root: u64, va: u64) -> Option<u64> {
    let e4 = rd64(m, root + ((va >> 39) & 0x1ff) * 8);
    let t = e4 & 0xffff_ffff_f000;
    let e3 = rd64(m, t + ((va >> 30) & 0x1ff) * 8);
    if (va >> 48 != 0 && va >> 48 != 0xffff) || e4 & 3 != 3 || e3 & 3 != 1 {
        None
    } else {
        Some((e3 & 0xffff_c000_0000) | (va & 0x3fff_ffff))
    }
}

// @site src/arch/arm/boot/mod.rs:20 level=derived name=bsp_boot
// 作用: 启动 CPU 的入口. 检查装载地址和异常级, 设置 TCR, MAIR 和两个 TTBR (指向同一张静态页表), 刷 TLB, 打开 MMU 和缓存, 切到高地址的栈, 设置 TPIDR_EL1, 跳到 arm_boot.
// 前提: arm64 Linux 启动协议: x0 = 设备树物理地址 (dtb), MMU 关, DAIF 全部屏蔽, 镜像已清理到内存 (缓存里没有镜像的脏数据). 当前用 SP_EL1 (PSTATE.SP = 1, 即 EL1h). 只有一个 CPU 进入, 没有别的 CPU 在运行内核 (sw.alone). 陷入向量还没有设过 (sw.vec 为假), 没有代码登记依赖关中断 (sw.irq_off = 0). __cpu_local_start 是这个 CPU 的基址 cpu_base. 静态页表与汇编中的数据一致, 三张表都按 4 KiB 对齐, 物理地址小于 2^48.
// 保证: 到达 arm_boot 时 x0 仍是设备树地址, x1 到 x3 不变; TTBR0 和 TTBR1 都指向 boot_l4pt; sp 是启动栈顶, TPIDR_EL1 是启动 CPU 的 CPU-local 基址, 所以 get_base 的前提成立. sw 不变, DAIF 不变, 所以 set_vbar 的前提也成立. 内存没有改动, 除 x4, x30, sp 和上面六个系统寄存器外, 其他寄存器都不变. tlbi 之前的地址翻译一条不留, 此后 TLB 里只会有新页表的翻译.
// 保证: 页表把 [0, 512 GiB) 恒等映射, 把 0xffff800000000000 起的 512 GiB 线性映射, 把 0xffffffff00000000 起的 3 GiB 映射到物理地址 0 起. 链接脚本断言内核不超出这 3 GiB.
// 注意: 装载地址不等于链接地址, 或当前不是 EL1 时, 代码停在死循环, 不会到达 arm_boot. 以 EL2 启动时也会停住. 代码只检查异常级, 不检查 PSTATE.SP; 若以 EL1t 进入, mov sp 写的是 SP_EL0, 以后的陷入也会走错入口. 这里的规约只描述到达的情形.
// 注意: SCTLR_EL1 整个写成 I | C | M, 所以 SPAN = 0. 在实现了 FEAT_PAN 的 CPU 上, 每次陷入 EL1 都会置 PSTATE.PAN, 内核随后访问用户内存会失败 (boot_span_clear, pan_breaks_user_access). 其他在旧版架构中应为 1 的保留位也被写成 0, 其中 EIS 和 EOS 为 0 时, 在实现了 FEAT_ExS 的 CPU 上陷入和 eret 不再同步上下文.
// 注意: ARM 的汇编和 OSTD 的启动代码都没有清零 .bss, 依赖装载器. 启动页表把设备地址也映射成可缓存的普通内存.
// 注意: 屏障只记下顺序, 作用没有建模. 开 MMU 前后取指连续依赖恒等映射. VBAR_EL1 还没有设置, 此时发生异常后果未定义. x29 和 x30 没有清零.
/// The canonical address of page `p`, a number VA[55:12] as in `Pe::tlb`.
/// Bits 63:56 are copies of bit 55.
pub open spec fn page_va(p: int) -> u64 {
    (if p < 0x800_0000_0000 { p * 4096 } else { p * 4096 + 0xff00_0000_0000_0000 }) as u64
}

/// Every cached translation is one the tables at `root` give.
pub open spec fn tlb_from(tlb: ISet<int>, m: Mem, root: u64) -> bool {
    forall|p: int| #[trigger]
        tlb.contains(p) ==> 0 <= p < 0x1000_0000_0000 && walk(m, root, page_va(p)) is Some
}

/// `page_va` inverts `vaddr_to_vpn` of arm.rs on canonical addresses.
pub proof fn page_va_ok(va: u64)
    requires
        va >> 47 == 0 || va >> 47 == 0x1_ffff,
    ensures
        page_va(((va >> 12) & 0xfff_ffff_ffff) as int) == va - va % 4096,
{
    let p = (va >> 12) & 0xfff_ffff_ffff;
    assert(p <= 0xfff_ffff_ffff && (p < 0x800_0000_0000 <==> va >> 47 == 0) && (va >> 47 == 0 ==> mul(
        p,
        4096,
    ) == sub(va, va % 4096)) && (va >> 47 != 0 ==> add(mul(p, 4096), 0xff00_0000_0000_0000) == sub(
        va,
        va % 4096,
    ))) by (bit_vector)
        requires
            va >> 47 == 0 || va >> 47 == 0x1_ffff,
            p == (va >> 12) & 0xfff_ffff_ffff,
    ;
}

/// The boot protocol's "cleaned to the PoC": memory itself holds the image.
pub open spec fn image_clean(s: Pe, y: BootSyms) -> bool {
    forall|i: int| y.img <= i < y.img + y.img_len ==> s.dram[i] == #[trigger] s.mem[i]
        && !s.dirty.contains(i)
}

pub open spec fn in_image(y: BootSyms, t: u64) -> bool {
    y.img <= t && t + 4096 <= y.img + y.img_len
}

/// From `_header` to the jump to arm_boot. The tlbi leaves nothing behind;
/// once the MMU is on, the walker fills the TLB from the new tables.
pub open spec fn bsp_boot_asm(s: Pe, y: BootSyms, s2: Pe) -> bool {
    let s1 = setx(s, LR, y.header4_run);  // bl _start
    let s1 = setsys(s1, TCR_EL1, TCR_BOOT);  // ldr x4, =(...); msr tcr_el1, x4
    let s1 = setsys(s1, MAIR_EL1, MAIR_BOOT);  // mov x4, #...; msr mair_el1, x4
    let s1 = setsys(setsys(s1, TTBR0_EL1, y.l4), TTBR1_EL1, y.l4);  // ldr x4, =boot_l4pt; msr ttbr0_el1, x4; msr ttbr1_el1, x4
    let s1 = emit(s1, Ev::Isb);  // isb
    let s1 = emit(emit(Pe { tlb: ISet::empty(), ..s1 }, Ev::TlbiAll), Ev::Dsb("nsh"@));  // tlbi vmalle1; dsb nsh
    let s1 = emit(setsys(s1, SCTLR_EL1, SCTLR_BOOT), Ev::Isb);  // mov x4, #...; msr sctlr_el1, x4; isb
    let s1 = setx(s1, SP, y.stack_top_va);  // ldr x4, =(boot_stack_top + KERNEL_VMA); mov sp, x4; br to _start_virt
    let s1 = setsys(setx(s1, 4, y.cpu_local_va), TPIDR_EL1, y.cpu_local_va);  // ldr x4, =__cpu_local_start; msr tpidr_el1, x4
    &&& y.header4_run == y.header4  // cmp x4, x30; else die_load_address
    &&& s.sys[CURRENTEL] == 4  // cmp x4, #(0b01 << 2); else die_exception_level
    &&& tlb_from(s2.tlb, s.mem, y.l4)
    &&& settled(s, Pe { nzcv: cmp32(4, 4), tlb: s2.tlb, ..s1 }, s2)  // caches are on now; b arm_boot
}

pub open spec fn bsp_boot_req(s: Pe, y: BootSyms) -> bool {
    &&& legal(s, TCR_EL1) && legal(s, MAIR_EL1) && legal(s, TTBR0_EL1) && legal(s, TTBR1_EL1)
    &&& legal(s, SCTLR_EL1) && legal(s, TPIDR_EL1) && legal(s, CURRENTEL)
    &&& s.sys[SCTLR_EL1] & 1 == 0  // MMU off
    &&& s.sys[DAIF] == SPSR_DAIF
    &&& s.sys[SPSEL] == 1
    &&& s.x[0] == y.dtb
    &&& s.sw.alone && !s.sw.vec && s.sw.irq_off == 0
    &&& y.cpu_local_va == cpu_base(s.cpu)
    &&& image_clean(s, y) && in_image(y, y.l4) && in_image(y, y.l3_id) && in_image(y, y.l3_k)
    &&& y.l4 % 4096 == 0 && y.l3_id % 4096 == 0 && y.l3_k % 4096 == 0
    &&& y.l4 < 0x1_0000_0000_0000 && y.l3_id < 0x1_0000_0000_0000 && y.l3_k < 0x1_0000_0000_0000
    &&& boot_tables(s.mem, y)
}

pub open spec fn boot_maps(m: Mem, root: u64) -> bool {
    &&& forall|pa: u64| pa < 0x80_0000_0000 ==> #[trigger] walk(m, root, pa) == Some(pa)
    &&& forall|pa: u64|
        pa < 0x80_0000_0000 ==> #[trigger] walk(m, root, (LINEAR_BASE + pa) as u64) == Some(pa)
    &&& forall|pa: u64|
        pa < 3 * GB ==> #[trigger] walk(m, root, (KERNEL_VMA + pa) as u64) == Some(pa)
}

pub open spec fn bsp_boot_ens(s: Pe, y: BootSyms, s2: Pe) -> bool {
    &&& only_regs(s.x, s2.x, iset![4int, LR, SP])
    &&& s2.x[0] == y.dtb
    &&& s2.cpu == s.cpu && s2.sw == s.sw
    &&& s2.sw.alone && !s2.sw.vec && s2.sw.irq_off == 0
    &&& s2.sys[TPIDR_EL1] == cpu_base(s2.cpu)
    &&& s2.x[SP] == y.stack_top_va
    &&& s2.sys == s.sys.insert(TCR_EL1, TCR_BOOT).insert(MAIR_EL1, MAIR_BOOT).insert(
        TTBR0_EL1,
        y.l4,
    ).insert(TTBR1_EL1, y.l4).insert(SCTLR_EL1, SCTLR_BOOT).insert(TPIDR_EL1, y.cpu_local_va)
    &&& s2.sys[CURRENTEL] == 4
    &&& tlb_from(s2.tlb, s2.mem, y.l4)  // none from before the tlbi remains
    &&& s2.ev == s.ev + seq![Ev::Isb, Ev::TlbiAll, Ev::Dsb("nsh"@), Ev::Isb]
    &&& s2.mem == s.mem && s2.v == s.v
    &&& cache_wf(s) ==> cache_wf(s2)
    &&& boot_maps(s2.mem, y.l4)
}

/// One walk through a table entry `t | 3` and a block entry `(b << 30) | 0x701`.
pub proof fn walk_block(m: Mem, y: BootSyms, va: u64, i4: u64, t: u64, i3: u64, b: u64)
    requires
        va >> 48 == 0 || va >> 48 == 0xffff,
        i4 == (va >> 39) & 0x1ff,
        i3 == (va >> 30) & 0x1ff,
        t % 4096 == 0 && t < 0x1_0000_0000_0000,
        rd64(m, y.l4 + i4 * 8) == t + 3,
        rd64(m, t + i3 * 8) == (b << 30) | PTE_BLOCK,
        b < 512,
    ensures
        walk(m, y.l4, va) == Some(((b << 30) | (va & 0x3fff_ffff)) as u64),
{
    let e = (t + 3) as u64;
    assert(t % 4096 == 0 && t < 0x1_0000_0000_0000 && e == add(t, 3) ==> e & 0xffff_ffff_f000 == t
        && e & 3 == 3) by (bit_vector);
    assert(b < 512 ==> ((b << 30) | 0x701) & 3 == 1 && ((b << 30) | 0x701) & 0xffff_c000_0000
        == b << 30) by (bit_vector);
}

pub proof fn boot_maps_ok(m: Mem, y: BootSyms)
    requires
        boot_tables(m, y),
        y.l3_id % 4096 == 0 && y.l3_k % 4096 == 0,
        y.l3_id < 0x1_0000_0000_0000 && y.l3_k < 0x1_0000_0000_0000,
    ensures
        boot_maps(m, y.l4),
{
    assert forall|pa: u64| pa < 0x80_0000_0000 implies #[trigger] walk(m, y.l4, pa) == Some(
        pa,
    ) by {
        let b = (pa >> 30) & 0x1ff;
        assert(pa < 0x80_0000_0000 ==> pa >> 48 == 0 && (pa >> 39) & 0x1ff == 0 && (pa >> 30)
            & 0x1ff < 512 && (((pa >> 30) & 0x1ff) << 30) | (pa & 0x3fff_ffff) == pa)
            by (bit_vector);
        assert(rd64(m, y.l4 + 0u64 * 8) == y.l3_id + 3);
        assert(rd64(m, y.l3_id + b * 8) == (b << 30) | PTE_BLOCK);
        walk_block(m, y, pa, 0, y.l3_id, b, b);
    }
    assert forall|pa: u64| pa < 0x80_0000_0000 implies #[trigger] walk(
        m,
        y.l4,
        (LINEAR_BASE + pa) as u64,
    ) == Some(pa) by {
        let va = (LINEAR_BASE + pa) as u64;
        let b = (va >> 30) & 0x1ff;
        assert(pa < 0x80_0000_0000 && va == add(0xffff_8000_0000_0000, pa) ==> va >> 48 == 0xffff
            && (va >> 39) & 0x1ff == 256 && (va >> 30) & 0x1ff < 512 && (((va >> 30) & 0x1ff)
            << 30) | (va & 0x3fff_ffff) == pa) by (bit_vector);
        assert(rd64(m, y.l4 + 256u64 * 8) == y.l3_id + 3);
        assert(rd64(m, y.l3_id + b * 8) == (b << 30) | PTE_BLOCK);
        walk_block(m, y, va, 256, y.l3_id, b, b);
    }
    assert forall|pa: u64| pa < 3 * GB implies #[trigger] walk(m, y.l4, (KERNEL_VMA + pa) as u64)
        == Some(pa) by {
        let va = (KERNEL_VMA + pa) as u64;
        let i = (va >> 30) & 0x1ff;
        let b = (i - 508) as u64;
        assert(pa < 0xc000_0000 && va == add(0xffff_ffff_0000_0000, pa) ==> va >> 48 == 0xffff && (
        va >> 39) & 0x1ff == 511 && 508 <= (va >> 30) & 0x1ff && (va >> 30) & 0x1ff < 511 && (sub(
            (va >> 30) & 0x1ff,
            508,
        ) << 30) | (va & 0x3fff_ffff) == pa) by (bit_vector);
        assert(rd64(m, y.l4 + 511u64 * 8) == y.l3_k + 3);
        assert(rd64(m, y.l3_k + i * 8) == (b << 30) | PTE_BLOCK);
        walk_block(m, y, va, 511, y.l3_k, i, b);
    }
}

/// The constants are the ones the source spells out field by field.
pub proof fn boot_consts()
    ensures
        TCR_BOOT == (2u64 << 30) | (3u64 << 28) | (3u64 << 12) | (1u64 << 26) | (1u64 << 10) | (1u64
            << 24) | (1u64 << 8) | (16u64 << 16) | 16u64 | (5u64 << 32),
        SCTLR_BOOT == (1u64 << 12) | (1u64 << 2) | 1u64,
        PTE_BLOCK == 1u64 | (3u64 << 8) | (1u64 << 10),
{
    assert(0x5_b510_3510u64 == (2u64 << 30) | (3u64 << 28) | (3u64 << 12) | (1u64 << 26) | (1u64
        << 10) | (1u64 << 24) | (1u64 << 8) | (16u64 << 16) | 16u64 | (5u64 << 32))
        by (bit_vector);
    assert(0x1005u64 == (1u64 << 12) | (1u64 << 2) | 1u64) by (bit_vector);
    assert(0x701u64 == 1u64 | (3u64 << 8) | (1u64 << 10)) by (bit_vector);
}

pub proof fn bsp_boot_ok(s: Pe, y: BootSyms, s2: Pe)
    requires
        bsp_boot_req(s, y),
        bsp_boot_asm(s, y, s2),
    ensures
        bsp_boot_ens(s, y, s2),
{
    boot_maps_ok(s.mem, y);
    assert(s2.ev =~= s.ev + seq![Ev::Isb, Ev::TlbiAll, Ev::Dsb("nsh"@), Ev::Isb]);
}

/// Known defect: SPAN is 0, so with FEAT_PAN every exception to EL1 sets PAN.
/// SA and UMA are 0 as well, which run_user relies on.
pub proof fn boot_span_clear(s: Pe, y: BootSyms, s2: Pe)
    requires
        bsp_boot_req(s, y),
        bsp_boot_asm(s, y, s2),
    ensures
        s2.sys[SCTLR_EL1] & SCTLR_SPAN == 0,
        s2.sys[SCTLR_EL1] & SCTLR_SA == 0,
        s2.sys[SCTLR_EL1] & SCTLR_UMA == 0,
        s2.sys[SCTLR_EL1] & SCTLR_M != 0,
{
    assert(0x1005u64 & 1 != 0) by (bit_vector);
    assert(0x1005u64 & 0x80_0000 == 0 && 0x1005u64 & 8 == 0 && 0x1005u64 & 0x200 == 0)
        by (bit_vector);
}

/// Memory whose 64-bit words are `w(0), w(1), ...` from address 0.
pub open spec fn words(w: spec_fn(int) -> u64) -> Mem {
    IMap::total(|a: int| byte_of(w(a / 8) as nat, (a % 8) as nat))
}

pub open spec fn byte_of(v: nat, i: nat) -> u8
    decreases i,
{
    if i == 0 { (v % 256) as u8 } else { byte_of(v / 256, (i - 1) as nat) }
}

pub proof fn rd_bytes(m: Mem, a: int, n: nat, v: nat)
    requires
        v < pow256(n),
        forall|i: int| 0 <= i < n ==> #[trigger] m[a + i] == byte_of(v, i as nat),
    ensures
        rd(m, a, n) == v,
    decreases n,
{
    if n > 0 {
        let p = (n - 1) as nat;
        assert(m[a + 0] == byte_of(v, 0));
        assert forall|i: int| 0 <= i < p implies #[trigger] m[(a + 1) + i] == byte_of(
            v / 256,
            i as nat,
        ) by {
            assert(m[a + (i + 1)] == byte_of(v, (i + 1) as nat));
        }
        assert(v / 256 < pow256(p)) by (nonlinear_arith)
            requires v < 256 * pow256(p);
        rd_bytes(m, a + 1, p, v / 256);
    }
}

pub proof fn words_ok(w: spec_fn(int) -> u64, i: int)
    ensures
        rd64(words(w), i * 8) == w(i),
{
    let a = i * 8;
    assert forall|j: int| 0 <= j < 8 implies #[trigger] words(w)[a + j] == byte_of(
        w(i) as nat,
        j as nat,
    ) by {
        assert((a + j) / 8 == i && (a + j) % 8 == j);
    }
    pow256_values();
    rd_bytes(words(w), a, 8, w(i) as nat);
}

pub proof fn bsp_boot_sat() -> (r: (Pe, BootSyms, Pe))
    ensures
        bsp_boot_req(r.0, r.1),
        bsp_boot_asm(r.0, r.1, r.2),
{
    let y = BootSyms {
        img: 0,
        img_len: 0x10000,
        header4: 0x4020_0004,
        header4_run: 0x4020_0004,
        l4: 0x1000,
        l3_id: 0x2000,
        l3_k: 0x3000,
        stack_top_va: 0xffff_ffff_4030_0000,
        cpu_local_va: cpu_base(0),
        dtb: 0,
    };
    let w = |i: int|
        if i == 512 || i == 768 {
            0x2003u64
        } else if i == 1023 {
            0x3003
        } else if 1024 <= i < 1536 {
            (((i - 1024) as u64) << 30) | PTE_BLOCK
        } else if 2044 <= i < 2047 {
            (((i - 2044) as u64) << 30) | PTE_BLOCK
        } else {
            0
        };
    let s = Pe {
        mem: words(w),
        dram: words(w),
        sys: pe0().sys.insert(CURRENTEL, 4).insert(DAIF, SPSR_DAIF).insert(SPSEL, 1),
        ..pe0()
    };
    assert(0u64 & 1 == 0) by (bit_vector);
    assert forall|i: u64| i < 512 implies #[trigger] rd64(s.mem, y.l4 + i * 8) == w(512 + i) by {
        words_ok(w, 512 + i);
    }
    assert forall|i: u64| i < 512 implies #[trigger] rd64(s.mem, y.l3_id + i * 8) == w(
        1024 + i,
    ) by {
        words_ok(w, 1024 + i);
    }
    assert forall|i: u64| i < 512 implies #[trigger] rd64(s.mem, y.l3_k + i * 8) == w(1536 + i) by {
        words_ok(w, 1536 + i);
    }
    let s1 = setsys(setx(s, LR, y.header4_run), TCR_EL1, TCR_BOOT);
    let s1 = setsys(setsys(setsys(s1, MAIR_EL1, MAIR_BOOT), TTBR0_EL1, y.l4), TTBR1_EL1, y.l4);
    let s1 = Pe { tlb: ISet::empty(), ..emit(s1, Ev::Isb) };
    let s1 = setsys(emit(emit(s1, Ev::TlbiAll), Ev::Dsb("nsh"@)), SCTLR_EL1, SCTLR_BOOT);
    let s1 = setx(setx(emit(s1, Ev::Isb), SP, y.stack_top_va), 4, y.cpu_local_va);
    let e = Pe { nzcv: cmp32(4, 4), ..setsys(s1, TPIDR_EL1, y.cpu_local_va) };
    (s, y, settle(s, e))
}

} // verus!
