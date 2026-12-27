// SPDX-License-Identifier: MPL-2.0
//! x86-64: the operations OSTD takes from `x86_64` 0.15.5, `x86` 0.52.0,
//! `tdx-guest` 0.5.0, `uart_16550` 0.10.0 and `core::arch::x86_64`
//! (nightly-2026-11-16). The format is that of README.md with `@ext <path>` instead of
//! `@site <file:line>`; `ext_check.py` enforces it. `usize`, `VirtAddr`, `PhysAddr`
//! and flag types are written `u64`.
//!
//! No `asm!` of the `x86` crate has options, so the compiler assumes that it changes
//! the arithmetic flags and memory. The transcriptions say what really happens: neither.
use vstd::prelude::*;

use crate::common::*;
use crate::x86_state::*;

verus! {

// More entries of `sys`. The numbers are free: no MSR has them.
pub spec const XCR0: int = 0x1_0100;
pub spec const SEL_ES: int = 0x1_0110;
pub spec const SEL_CS: int = 0x1_0111;
pub spec const SEL_SS: int = 0x1_0112;
pub spec const SEL_DS: int = 0x1_0113;
pub spec const SEL_FS: int = 0x1_0114;
pub spec const SEL_GS: int = 0x1_0115;
pub spec const TR: int = 0x1_0120;
pub spec const GDTR_BASE: int = 0x1_0121;
pub spec const GDTR_LIMIT: int = 0x1_0122;
pub spec const IDTR_BASE: int = 0x1_0123;
pub spec const IDTR_LIMIT: int = 0x1_0124;

// Facts about the CPU model, as further ghost entries of `sys`. No instruction
// writes them. A value outside them raises #GP when written.
/// Bits a physical address may have (MAXPHYADDR), as a mask.
pub spec const PA_MASK: int = -10;
pub spec const XCR0_SUPPORTED: int = -11;
pub spec const CR4_SUPPORTED: int = -12;
pub spec const EFER_SUPPORTED: int = -13;
/// Size of the standard-format XSAVE area for the components now in XCR0 (CPUID leaf
/// 0xD, subleaf 0, ebx). A write to XCR0 changes it.
pub spec const XSAVE_LEN: int = -14;

pub spec const STAR: int = 0xC000_0081;
pub spec const LSTAR: int = 0xC000_0082;
pub spec const CSTAR: int = 0xC000_0083;
pub spec const FMASK: int = 0xC000_0084;
pub spec const IA32_PAT: int = 0x277;

// The bits the crate's flag types name; `read` drops the others, `write` keeps them.
pub spec const CR0_FLAGS: u64 = 0xE005_003F;
pub spec const CR4_FLAGS: u64 = 0x1FF_7FFF;
pub spec const XCR0_FLAGS: u64 = 0x4000_0000_0000_02FF;
pub spec const EFER_FLAGS: u64 = 0xFD01;

pub spec const CR4_PGE: u64 = 0x80;
pub spec const CR4_VMXE: u64 = 0x2000;
pub spec const CR4_FSGSBASE: u64 = 0x1_0000;
pub spec const CR4_PCIDE: u64 = 0x2_0000;
pub spec const CR4_OSXSAVE: u64 = 0x4_0000;
pub spec const ADDR: u64 = 0xF_FFFF_FFFF_F000;

/// Four-level paging, which is all OSTD uses: bits 63..47 are equal.
pub open spec fn canonical(a: u64) -> bool {
    a < 0x8000_0000_0000 || a >= 0xFFFF_8000_0000_0000
}

/// `mov cr0, v` does not raise #GP, and paging stays on.
pub open spec fn cr0_ok(v: u64) -> bool {
    &&& v <= 0xFFFF_FFFF
    &&& v & 0x8000_0001 == 0x8000_0001  // PG, PE
    &&& v & 0x2000_0000 != 0 ==> v & 0x4000_0000 != 0  // NW needs CD
}

/// `mov cr4, v` does not raise #GP. PAE and LA57 cannot change in long mode, PCIDE can
/// be set only while CR3 names PCID 0, and VMXE stays on in VMX operation.
pub open spec fn cr4_ok(s: Cpu, v: u64) -> bool {
    &&& v & !s.sys[CR4_SUPPORTED] == 0
    &&& v & 0x1020 == s.sys[CR4] & 0x1020
    &&& v & CR4_PCIDE != 0 && s.sys[CR4] & CR4_PCIDE == 0 ==> s.sys[CR3] & 0xfff == 0
    &&& s.vmx_on ==> v & CR4_VMXE != 0
}

/// The checks `XCr0::write` makes; `xsetbv` makes the same ones.
pub open spec fn xcr0_ok(v: u64) -> bool {
    &&& v & 1 != 0
    &&& v & 4 != 0 ==> v & 2 != 0
    &&& v & 0x18 != 0 ==> v & 0x18 == 0x18
    &&& v & 0xe0 != 0 ==> v & 0xe0 == 0xe0 && v & 4 != 0
}

// ============================================================ interrupts and halting
// @ext x86_64::instructions::interrupts::enable level=derived name=interrupts_enable
// 使用: src/arch/x86/irq/ops.rs:10
// 作用: 打开本 CPU 的可屏蔽中断, 即把 RFLAGS.IF 置 1. 后面跟一条 nop.
// 前提: 在 ring 0 执行; 本 CPU 上没有代码依赖中断关闭; IDT 和处理程序已经装好.
// 保证: IF 为 1; 其他状态不变.
// 注意: sti 之后的一条指令执行完才会响应中断, 这里就是那条 nop. 所以函数返回之前挂起的中断就可能进来, 处理程序对内存的改动不在规约里.
// 注意: "IDT 已经装好" 没有写进形式前提.
// 注意: asm! 没有写 nomem, 编译器不会把内存访问移过它.
// 注意: asm! 写了 preserves_flags. 这个选项只管算术标志, 改 IF 不违反它.
pub open spec fn interrupts_enable_asm(s: Cpu, s2: Cpu) -> bool {
    let t = Cpu { rflags: s.rflags | IF, ..s };  // sti
    s2 == t  // nop
}

pub open spec fn interrupts_enable_req(s: Cpu) -> bool {
    s.sys[IRQ_OFF_USERS] == 0
}

pub open spec fn interrupts_enable_ens(s: Cpu, s2: Cpu) -> bool {
    &&& s2 == (Cpu { rflags: s2.rflags, ..s })
    &&& s2.rflags & IF != 0
    &&& s2.rflags & !IF == s.rflags & !IF
}

pub proof fn interrupts_enable_ok(s: Cpu, s2: Cpu)
    requires
        interrupts_enable_req(s),
        interrupts_enable_asm(s, s2),
    ensures
        interrupts_enable_ens(s, s2),
        only_regs(s.r, s2.r, iset![]),
{
    let f = s.rflags;
    assert((f | 0x200) & 0x200 != 0 && (f | 0x200) & !0x200u64 == f & !0x200u64) by (bit_vector);
}

pub proof fn interrupts_enable_sat() -> (s: Cpu)
    ensures
        interrupts_enable_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub unsafe fn interrupts_enable(Tracked(h): Tracked<&mut CpuTok>)
    requires
        interrupts_enable_req(old(h)@),
    ensures
        interrupts_enable_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::instructions::interrupts::disable level=derived name=interrupts_disable
// 使用: src/arch/x86/irq/ops.rs:41, src/arch/x86/irq/ops.rs:46
// 作用: 关闭本 CPU 的可屏蔽中断, 即把 RFLAGS.IF 清 0.
// 前提: 在 ring 0 执行.
// 保证: IF 为 0; 其他状态不变.
// 注意: 不影响 NMI, 机器检查和异常.
// 注意: asm! 没有写 nomem, 编译器不会把内存访问移过它, 所以可以用来围住临界区.
pub open spec fn interrupts_disable_asm(s: Cpu, s2: Cpu) -> bool {
    s2 == (Cpu { rflags: s.rflags & !IF, ..s })  // cli
}

pub open spec fn interrupts_disable_req(s: Cpu) -> bool {
    true
}

pub open spec fn interrupts_disable_ens(s: Cpu, s2: Cpu) -> bool {
    &&& s2 == (Cpu { rflags: s2.rflags, ..s })
    &&& s2.rflags & IF == 0
    &&& s2.rflags & !IF == s.rflags & !IF
}

pub proof fn interrupts_disable_ok(s: Cpu, s2: Cpu)
    requires
        interrupts_disable_req(s),
        interrupts_disable_asm(s, s2),
    ensures
        interrupts_disable_ens(s, s2),
        only_regs(s.r, s2.r, iset![]),
{
    let f = s.rflags;
    assert((f & !0x200u64) & 0x200 == 0 && (f & !0x200u64) & !0x200u64 == f & !0x200u64) by (bit_vector);
}

pub proof fn interrupts_disable_sat() -> (s: Cpu)
    ensures
        interrupts_disable_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn interrupts_disable(Tracked(h): Tracked<&mut CpuTok>)
    requires
        interrupts_disable_req(old(h)@),
    ensures
        interrupts_disable_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::instructions::nop level=derived name=nop
// 使用: src/arch/x86/irq/ops.rs:14
// 作用: 什么都不做. OSTD 用它绕开 QEMU 的一个缺陷: sti 后面紧跟 ret 时可能收不到中断.
// 前提: 没有.
// 保证: 所有状态不变.
pub open spec fn nop_asm(s: Cpu, s2: Cpu) -> bool {
    s2 == s  // nop
}

pub open spec fn nop_req(s: Cpu) -> bool {
    true
}

pub open spec fn nop_ens(s: Cpu, s2: Cpu) -> bool {
    s2 == s
}

pub proof fn nop_ok(s: Cpu, s2: Cpu)
    requires
        nop_req(s),
        nop_asm(s, s2),
    ensures
        nop_ens(s, s2),
        only_regs(s.r, s2.r, iset![]),
{
}

pub proof fn nop_sat() -> (s: Cpu)
    ensures
        nop_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn nop(Tracked(h): Tracked<&mut CpuTok>)
    requires
        nop_req(old(h)@),
    ensures
        nop_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::instructions::hlt level=derived name=hlt
// 使用: src/arch/x86/irq/ops.rs:48
// 作用: 停住 CPU, 直到有中断唤醒它.
// 前提: 在 ring 0 执行.
// 保证: 返回时寄存器, 控制寄存器和内存都和之前一样.
// 注意: OSTD 在关中断之后循环调用它, 用来永久停机. IF 为 0 时只有 NMI, SMI, INIT 等能唤醒, 醒来后会再停.
// 注意: IF 为 1 时, 处理程序对内存的改动不在规约里. OSTD 没有这样用它.
// 注意: 在 TDX 客户机中 hlt 可能引起 #VE, 由 #VE 处理程序代为执行.
pub open spec fn hlt_asm(s: Cpu, s2: Cpu) -> bool {
    s2 == s  // hlt
}

pub open spec fn hlt_req(s: Cpu) -> bool {
    true
}

pub open spec fn hlt_ens(s: Cpu, s2: Cpu) -> bool {
    s2 == s
}

pub proof fn hlt_ok(s: Cpu, s2: Cpu)
    requires
        hlt_req(s),
        hlt_asm(s, s2),
    ensures
        hlt_ens(s, s2),
        only_regs(s.r, s2.r, iset![]),
{
}

pub proof fn hlt_sat() -> (s: Cpu)
    ensures
        hlt_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn hlt(Tracked(h): Tracked<&mut CpuTok>)
    requires
        hlt_req(old(h)@),
    ensures
        hlt_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::rflags::read_raw level=derived name=rflags_read_raw
// 使用: src/arch/x86/irq/ops.rs:53
// 作用: 读 RFLAGS. OSTD 只看其中的 IF, 判断中断是否打开.
// 前提: 栈指针下方有 8 字节可用.
// 保证: 返回 RFLAGS (pushfq 会把其中的 RF 和 VM 清 0). 栈指针下方的 8 字节被覆盖; 其他内存和标志不变.
// 注意: asm! 没有写 nostack, 所以编译器不会在那 8 字节里放东西 (红区).
// 注意: asm! 写了 nomem, 却写了栈. 这 8 字节在栈指针之外, 编译器没有放数据, 所以没有影响.
pub open spec fn rflags_read_raw_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    let sp = s.r[RSP] - 8;
    let t = Cpu { mem: wr64(s.mem, sp, s.rflags & !0x3_0000u64), ..s };  // pushfq
    s2 == setr(t, rd, rd64(t.mem, sp))  // pop rd
}

pub open spec fn rflags_read_raw_req(s: Cpu) -> bool {
    owns(s.mem, s.r[RSP] - 8, 8)
}

pub open spec fn rflags_read_raw_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.rflags & !0x3_0000u64
    &&& ret & IF == s.rflags & IF
    &&& s2 == (Cpu { r: s2.r, mem: s2.mem, ..s })
    &&& mem_frame(s.mem, s2.mem, s.r[RSP] - 8, 8)
}

pub proof fn rflags_read_raw_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        rflags_read_raw_req(s),
        is_reg(rd),
        rflags_read_raw_asm(s, rd, s2),
    ensures
        rflags_read_raw_ens(s, s2.r[rd], s2),
        only_regs(s.r, s2.r, iset![rd]),
{
    let f = s.rflags;
    wr64_ok(s.mem, s.r[RSP] - 8, f & !0x3_0000u64);
    assert((f & !0x3_0000u64) & 0x200 == f & 0x200) by (bit_vector);
}

pub proof fn rflags_read_raw_sat() -> (s: Cpu)
    ensures
        rflags_read_raw_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn rflags_read_raw(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        rflags_read_raw_req(old(h)@),
    ensures
        rflags_read_raw_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ address translation
/// One cached translation or, if not `leaf`, one cached pointer to a lower table.
/// It covers `[va, va + size)`.
pub ghost struct TlbEnt {
    pub g: bool,
    pub pcid: u64,
    pub va: int,
    pub size: int,
    pub leaf: bool,
    pub pte: u64,
}

pub ghost struct MmuCpu {
    pub c: Cpu,
    pub tlb: ISet<TlbEnt>,
}

/// The entries the page tables below this CR3 give. The caller has to relate it to
/// its page tables; nothing is assumed about it here.
pub uninterp spec fn walkable(cr3: u64, mem: Mem) -> ISet<TlbEnt>;

pub open spec fn cur_pcid(c: Cpu) -> u64 {
    if c.sys[CR4] & CR4_PCIDE != 0 { c.sys[CR3] & 0xfff } else { 0 }
}

/// `t.c` is the CPU after the instruction. The entries in `hit` are gone; what is
/// cached later comes from the tables CR3 now names.
pub open spec fn flushed(s: MmuCpu, hit: spec_fn(TlbEnt) -> bool, s2: MmuCpu) -> bool {
    forall|e: TlbEnt| #[trigger]
        s2.tlb.contains(e) ==> (s.tlb.contains(e) && !hit(e)) || walkable(s2.c.sys[CR3], s2.c.mem).contains(e)
}

/// `mov cr3, v` with bit 63 of `v` clear.
pub open spec fn mov_cr3(s: MmuCpu, v: u64, s2: MmuCpu) -> bool {
    &&& s2.c == setsys(s.c, CR3, v)
    &&& flushed(s, |e: TlbEnt| !e.g && e.pcid == cur_pcid(s2.c), s2)
}

/// `mov cr4, v`. A change of PGE empties the TLB. Changes of other bits may do so
/// too; that is not modelled.
pub open spec fn mov_cr4(s: MmuCpu, v: u64, s2: MmuCpu) -> bool {
    &&& s2.c == setsys(s.c, CR4, v)
    &&& flushed(s, |e: TlbEnt| (s.c.sys[CR4] ^ v) & CR4_PGE != 0, s2)
}

pub open spec fn invlpg_hit(c: Cpu, a: u64) -> spec_fn(TlbEnt) -> bool {
    |e: TlbEnt|
        if e.leaf { e.va <= a < e.va + e.size && (e.g || e.pcid == cur_pcid(c)) } else { e.pcid == cur_pcid(c) }
}

pub open spec fn mmu0() -> MmuCpu {
    MmuCpu { c: cpu0(), tlb: ISet::empty() }
}

// @ext x86_64::instructions::tlb::flush level=derived name=tlb_flush
// 使用: src/arch/x86/mm/mod.rs:84
// 作用: 使包含 addr 的那一页的翻译失效, 包括全局的. 当前 PCID 的中间各级页表缓存也全部失效.
// 前提: 在 ring 0 执行; addr 是规范地址, 否则 VirtAddr::new 会 panic.
// 保证: 返回后, TLB 中包含 addr 的叶子翻译 (全局的或当前 PCID 的), 以及当前 PCID 的所有中间项, 都是当前页表给出的. 寄存器和内存不变.
// 注意: 只作用于本 CPU. 其他 CPU 要由 IPI 通知.
// 注意: 大页只要刷其中一个地址就够了.
// 注意: 与 RISC-V 不同, 中间各级的缓存也会失效, 所以释放页表页之后可以用它.
pub open spec fn tlb_flush_asm(s: MmuCpu, rs: int, s2: MmuCpu) -> bool {
    &&& s2.c == s.c
    &&& flushed(s, invlpg_hit(s.c, s.c.r[rs]), s2)  // invlpg [rs]
}

pub open spec fn tlb_flush_req(s: MmuCpu, addr: u64) -> bool {
    canonical(addr)
}

pub open spec fn tlb_flush_ens(s: MmuCpu, addr: u64, s2: MmuCpu) -> bool {
    &&& s2.c == s.c
    &&& forall|e: TlbEnt| #[trigger]
            s2.tlb.contains(e) ==> s.tlb.contains(e) || walkable(s2.c.sys[CR3], s2.c.mem).contains(e)
    &&& forall|e: TlbEnt| #[trigger]
            s2.tlb.contains(e) && e.leaf && e.va <= addr < e.va + e.size && (e.g || e.pcid == cur_pcid(s.c)) ==> walkable(
                s.c.sys[CR3],
                s.c.mem,
            ).contains(e)
    &&& forall|e: TlbEnt| #[trigger]
            s2.tlb.contains(e) && !e.leaf && e.pcid == cur_pcid(s.c) ==> walkable(s.c.sys[CR3], s.c.mem).contains(e)
}

pub proof fn tlb_flush_ok(s: MmuCpu, rs: int, s2: MmuCpu)
    requires
        tlb_flush_req(s, s.c.r[rs]),
        is_reg(rs),
        tlb_flush_asm(s, rs, s2),
    ensures
        tlb_flush_ens(s, s.c.r[rs], s2),
        only_regs(s.c.r, s2.c.r, iset![]),
{
}

pub proof fn tlb_flush_sat() -> (w: (MmuCpu, u64))
    ensures
        tlb_flush_req(w.0, w.1),
{
    (mmu0(), 0x1000)
}

#[verifier::external_body]
pub fn tlb_flush(addr: u64, Tracked(h): Tracked<&mut Token<MmuCpu>>)
    requires
        tlb_flush_req(old(h)@, addr),
    ensures
        tlb_flush_ens(old(h)@, addr, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::instructions::tlb::flush_all level=derived name=tlb_flush_all
// 使用: src/arch/x86/mm/mod.rs:96
// 作用: 把 CR3 读出来再写回去, 使所有非全局的翻译失效.
// 前提: 在 ring 0 执行; CR4.PCIDE 为 0; CR3 中只有地址位和 PWT, PCD 两位.
// 保证: 返回后, TLB 中的非全局项都是当前页表给出的. CR3 的值不变; 除两个操作数寄存器外, 其他状态不变.
// 注意: 只作用于本 CPU. 其他 CPU 要由 IPI 通知.
// 注意: 全局项没有保证.
// 注意: Cr3::read 用 from_bits_truncate 只保留 PWT 和 PCD. 若打开了 PCIDE, 低 12 位是 PCID, 写回的值会丢掉它的大部分位, 等于换了地址空间. OSTD 没有打开 PCIDE.
pub open spec fn tlb_flush_all_asm(s: MmuCpu, rd: int, rs: int, s2: MmuCpu) -> bool {
    let t = setr(s.c, rd, s.c.sys[CR3]);  // mov rd, cr3
    let t = setr(t, rs, (t.r[rd] & ADDR) | ((t.r[rd] & 0xfff) & 0x18));  // Cr3::read, then addr | flags
    mov_cr3(MmuCpu { c: t, ..s }, t.r[rs], s2)  // mov cr3, rs
}

pub open spec fn tlb_flush_all_req(s: MmuCpu) -> bool {
    &&& legal(s.c, CR3)
    &&& s.c.sys[CR4] & CR4_PCIDE == 0
    &&& s.c.sys[CR3] & !(ADDR | 0x18) == 0
}

pub open spec fn tlb_flush_all_ens(s: MmuCpu, s2: MmuCpu) -> bool {
    &&& same_but_r(s.c, s2.c)
    &&& forall|e: TlbEnt| #[trigger]
            s2.tlb.contains(e) ==> s.tlb.contains(e) || walkable(s2.c.sys[CR3], s2.c.mem).contains(e)
    &&& forall|e: TlbEnt| #[trigger]
            s2.tlb.contains(e) && !e.g && e.pcid == 0 ==> walkable(s2.c.sys[CR3], s2.c.mem).contains(e)
}

pub proof fn tlb_flush_all_ok(s: MmuCpu, rd: int, rs: int, s2: MmuCpu)
    requires
        tlb_flush_all_req(s),
        is_reg(rd),
        is_reg(rs),
        tlb_flush_all_asm(s, rd, rs, s2),
    ensures
        tlb_flush_all_ens(s, s2),
        only_regs(s.c.r, s2.c.r, iset![rd, rs]),
{
    let c = s.c.sys[CR3];
    assert((c & 0xF_FFFF_FFFF_F000) | ((c & 0xfff) & 0x18) == c) by (bit_vector)
        requires
            c & !(0xF_FFFF_FFFF_F000u64 | 0x18) == 0,
    ;
    assert(s2.c.sys =~= s.c.sys);
}

pub proof fn tlb_flush_all_sat() -> (s: MmuCpu)
    ensures
        tlb_flush_all_req(s),
{
    assert(0u64 & 0x2_0000 == 0) by (bit_vector);
    assert(0u64 & !(0xF_FFFF_FFFF_F000u64 | 0x18) == 0) by (bit_vector);
    mmu0()
}

#[verifier::external_body]
pub fn tlb_flush_all(Tracked(h): Tracked<&mut Token<MmuCpu>>)
    requires
        tlb_flush_all_req(old(h)@),
    ensures
        tlb_flush_all_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::control::Cr3::write level=derived name=cr3_write
// 使用: src/arch/x86/mm/mod.rs:142
// 作用: 切换页表: 把根页表的物理地址和标志写入 CR3, 并使所有非全局的翻译失效.
// 前提: frame 按 4 KiB 对齐 (PhysFrame 的类型保证), 不超过 CPU 支持的物理地址位数, 否则 #GP; CR4.PCIDE 为 0. frame 处要有一张有效的根页表, 它对内核代码, 栈和数据的映射与旧表相同.
// 保证: CR3 等于 frame 加标志; 返回后, TLB 中的非全局项都是新页表给出的. 其他控制寄存器和内存不变.
// 注意: 根页表有效是高阶条件, 没有写进形式前提.
// 注意: 全局项不会刷新. 内核部分用全局页, 所以各个页表的内核部分必须相同.
// 注意: OSTD 传的标志为空.
// 注意: 只作用于本 CPU. 其他 CPU 要由 IPI 通知.
pub open spec fn cr3_write_asm(s: MmuCpu, rs: int, frame: u64, flags: u64, s2: MmuCpu) -> bool {
    let t = setr(s.c, rs, (0u64 << 63) | frame | flags);  // Rust: top_bit << 63 | addr | val
    mov_cr3(MmuCpu { c: t, ..s }, t.r[rs], s2)  // mov cr3, rs
}

pub open spec fn cr3_write_req(s: MmuCpu, frame: u64, flags: u64) -> bool {
    &&& legal(s.c, CR3)
    &&& s.c.sys[CR4] & CR4_PCIDE == 0
    &&& frame & 0xfff == 0 && frame & !s.c.sys[PA_MASK] == 0
    &&& flags & !0x18 == 0
}

pub open spec fn cr3_write_ens(s: MmuCpu, frame: u64, flags: u64, s2: MmuCpu) -> bool {
    &&& s2.c == (Cpu { r: s2.c.r, sys: s.c.sys.insert(CR3, frame | flags), ..s.c })
    &&& forall|e: TlbEnt| #[trigger]
            s2.tlb.contains(e) ==> s.tlb.contains(e) || walkable(s2.c.sys[CR3], s2.c.mem).contains(e)
    &&& forall|e: TlbEnt| #[trigger]
            s2.tlb.contains(e) && !e.g && e.pcid == 0 ==> walkable(s2.c.sys[CR3], s2.c.mem).contains(e)
}

pub proof fn cr3_write_ok(s: MmuCpu, rs: int, frame: u64, flags: u64, s2: MmuCpu)
    requires
        cr3_write_req(s, frame, flags),
        is_reg(rs),
        cr3_write_asm(s, rs, frame, flags, s2),
    ensures
        cr3_write_ens(s, frame, flags, s2),
        only_regs(s.c.r, s2.c.r, iset![rs]),
{
    assert((0u64 << 63) | frame | flags == frame | flags) by (bit_vector);
}

pub proof fn cr3_write_sat() -> (w: (MmuCpu, u64, u64))
    ensures
        cr3_write_req(w.0, w.1, w.2),
{
    assert(0u64 & 0x2_0000 == 0 && 0u64 & 0xfff == 0 && 0u64 & !0x18 == 0) by (bit_vector);
    assert(0u64 & !0u64 == 0) by (bit_vector);
    (mmu0(), 0, 0)
}

#[verifier::external_body]
pub unsafe fn cr3_write(frame: u64, flags: u64, Tracked(h): Tracked<&mut Token<MmuCpu>>)
    requires
        cr3_write_req(old(h)@, frame, flags),
    ensures
        cr3_write_ens(old(h)@, frame, flags, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::control::Cr3::read_raw level=derived name=cr3_read_raw
// 使用: src/arch/x86/mm/mod.rs:146
// 作用: 读 CR3, 分成根页表的物理地址和低 12 位.
// 前提: 在 ring 0 执行.
// 保证: 返回地址和低 12 位; 除输出寄存器外什么都不变.
// 注意: OSTD 只用地址.
// 注意: PhysAddr::new 要求地址小于 2^52, 掩码已经保证了, 不会 panic.
pub open spec fn cr3_read_raw_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setr(s, rd, s.sys[CR3])  // mov rd, cr3
}

pub open spec fn cr3_read_raw_req(s: Cpu) -> bool {
    legal(s, CR3)
}

pub open spec fn cr3_read_raw_ens(s: Cpu, ret: (u64, u16), s2: Cpu) -> bool {
    &&& ret.0 == s.sys[CR3] & ADDR
    &&& ret.1 == s.sys[CR3] & 0xfff
    &&& same_but_r(s, s2)
}

pub proof fn cr3_read_raw_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        cr3_read_raw_req(s),
        is_reg(rd),
        cr3_read_raw_asm(s, rd, s2),
    ensures
        cr3_read_raw_ens(s, (s2.r[rd] & ADDR, (s2.r[rd] & 0xfff) as u16), s2),
        only_regs(s.r, s2.r, iset![rd]),
{
    let v = s.sys[CR3];
    assert(v & 0xfff <= 0xfff) by (bit_vector);
}

pub proof fn cr3_read_raw_sat() -> (s: Cpu)
    ensures
        cr3_read_raw_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn cr3_read_raw(Tracked(h): Tracked<&mut CpuTok>) -> (ret: (u64, u16))
    requires
        cr3_read_raw_req(old(h)@),
    ensures
        cr3_read_raw_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::control::Cr2::read_raw level=derived name=cr2_read_raw
// 使用: src/arch/x86/cpu/context/mod.rs:282, src/arch/x86/vm/context.rs:145
// 作用: 读 CR2. 缺页时它是出错的地址.
// 前提: 在 ring 0 执行.
// 保证: 返回 CR2; 除输出寄存器外什么都不变.
// 注意: 处理途中若再次缺页, CR2 会被覆盖. cpu/context/mod.rs:282 在开中断之前读; vm/context.rs:145 读到的是客户机的 CR2, 要在退出后马上读.
pub open spec fn cr2_read_raw_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setr(s, rd, s.sys[CR2])  // mov rd, cr2
}

pub open spec fn cr2_read_raw_req(s: Cpu) -> bool {
    legal(s, CR2)
}

pub open spec fn cr2_read_raw_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.sys[CR2]
    &&& same_but_r(s, s2)
}

pub proof fn cr2_read_raw_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        cr2_read_raw_req(s),
        is_reg(rd),
        cr2_read_raw_asm(s, rd, s2),
    ensures
        cr2_read_raw_ens(s, s2.r[rd], s2),
        only_regs(s.r, s2.r, iset![rd]),
{
}

pub proof fn cr2_read_raw_sat() -> (s: Cpu)
    ensures
        cr2_read_raw_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn cr2_read_raw(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        cr2_read_raw_req(old(h)@),
    ensures
        cr2_read_raw_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::control::Cr0::read level=derived name=cr0_read
// 使用: src/arch/x86/mod.rs:191, src/arch/x86/cpu/context/mod.rs:814
// 作用: 读 CR0, 只保留 crate 认识的位.
// 前提: 在 ring 0 执行.
// 保证: 返回 CR0 中有名字的位; 除输出寄存器外什么都不变.
// 注意: 没有名字的位会丢掉. Cr0::write 会把它们从硬件上读回来保留, 所以先读再写不会改动它们.
pub open spec fn cr0_read_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setr(s, rd, s.sys[CR0])  // mov rd, cr0
}

pub open spec fn cr0_read_req(s: Cpu) -> bool {
    legal(s, CR0)
}

pub open spec fn cr0_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.sys[CR0] & CR0_FLAGS
    &&& same_but_r(s, s2)
}

pub proof fn cr0_read_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        cr0_read_req(s),
        is_reg(rd),
        cr0_read_asm(s, rd, s2),
    ensures
        cr0_read_ens(s, s2.r[rd] & CR0_FLAGS, s2),
        only_regs(s.r, s2.r, iset![rd]),
{
}

pub proof fn cr0_read_sat() -> (s: Cpu)
    ensures
        cr0_read_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn cr0_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        cr0_read_req(old(h)@),
    ensures
        cr0_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::control::Cr0::read_raw level=derived name=cr0_read_raw
// 使用: src/arch/x86/vm/vmcs.rs:215, src/arch/x86/vm/vmx/mod.rs:345
// 作用: 读 CR0 的全部位.
// 前提: 在 ring 0 执行.
// 保证: 返回 CR0; 除输出寄存器外什么都不变.
pub open spec fn cr0_read_raw_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setr(s, rd, s.sys[CR0])  // mov rd, cr0
}

pub open spec fn cr0_read_raw_req(s: Cpu) -> bool {
    legal(s, CR0)
}

pub open spec fn cr0_read_raw_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.sys[CR0]
    &&& same_but_r(s, s2)
}

pub proof fn cr0_read_raw_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        cr0_read_raw_req(s),
        is_reg(rd),
        cr0_read_raw_asm(s, rd, s2),
    ensures
        cr0_read_raw_ens(s, s2.r[rd], s2),
        only_regs(s.r, s2.r, iset![rd]),
{
}

pub proof fn cr0_read_raw_sat() -> (s: Cpu)
    ensures
        cr0_read_raw_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn cr0_read_raw(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        cr0_read_raw_req(old(h)@),
    ensures
        cr0_read_raw_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::control::Cr4::read level=derived name=cr4_read
// 使用: src/arch/x86/mod.rs:199
// 作用: 读 CR4, 只保留 crate 认识的位.
// 前提: 在 ring 0 执行.
// 保证: 返回 CR4 中有名字的位; 除输出寄存器外什么都不变.
// 注意: 没有名字的位会丢掉. Cr4::write 会把它们从硬件上读回来保留, 所以先读再写不会改动它们.
pub open spec fn cr4_read_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setr(s, rd, s.sys[CR4])  // mov rd, cr4
}

pub open spec fn cr4_read_req(s: Cpu) -> bool {
    legal(s, CR4)
}

pub open spec fn cr4_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.sys[CR4] & CR4_FLAGS
    &&& same_but_r(s, s2)
}

pub proof fn cr4_read_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        cr4_read_req(s),
        is_reg(rd),
        cr4_read_asm(s, rd, s2),
    ensures
        cr4_read_ens(s, s2.r[rd] & CR4_FLAGS, s2),
        only_regs(s.r, s2.r, iset![rd]),
{
}

pub proof fn cr4_read_sat() -> (s: Cpu)
    ensures
        cr4_read_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn cr4_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        cr4_read_req(old(h)@),
    ensures
        cr4_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::control::Cr4::read_raw level=derived name=cr4_read_raw
// 使用: src/arch/x86/vm/vmcs.rs:217, src/arch/x86/vm/vmx/mod.rs:192, src/arch/x86/vm/vmx/mod.rs:397, src/arch/x86/vm/vmx/mod.rs:440
// 作用: 读 CR4 的全部位.
// 前提: 在 ring 0 执行.
// 保证: 返回 CR4; 除输出寄存器外什么都不变.
pub open spec fn cr4_read_raw_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setr(s, rd, s.sys[CR4])  // mov rd, cr4
}

pub open spec fn cr4_read_raw_req(s: Cpu) -> bool {
    legal(s, CR4)
}

pub open spec fn cr4_read_raw_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.sys[CR4]
    &&& same_but_r(s, s2)
}

pub proof fn cr4_read_raw_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        cr4_read_raw_req(s),
        is_reg(rd),
        cr4_read_raw_asm(s, rd, s2),
    ensures
        cr4_read_raw_ens(s, s2.r[rd], s2),
        only_regs(s.r, s2.r, iset![rd]),
{
}

pub proof fn cr4_read_raw_sat() -> (s: Cpu)
    ensures
        cr4_read_raw_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn cr4_read_raw(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        cr4_read_raw_req(old(h)@),
    ensures
        cr4_read_raw_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::control::Cr0::write level=derived name=cr0_write
// 使用: src/arch/x86/mod.rs:197, src/arch/x86/cpu/context/mod.rs:818
// 作用: 改写 CR0 中有名字的位, 其余位保留.
// 前提: flags 只含有名字的位; 写入的值不会引起 #GP, 并且分页和保护模式仍然打开.
// 保证: CR0 中有名字的位等于 flags, 其余位不变; 其他状态不变.
// 注意: OSTD 先读, 再加上 WP, NE, MP, 或者清掉 TS, EM. 这些都不影响分页.
// 注意: CR4.CET 为 1 时不能清 WP, 形式前提没有写这一条. OSTD 只会置 WP.
pub open spec fn cr0_write_asm(s: Cpu, rd: int, rs: int, flags: u64, s2: Cpu) -> bool {
    let t = setr(s, rd, s.sys[CR0]);  // mov rd, cr0
    let t = setr(t, rs, (t.r[rd] & !CR0_FLAGS) | flags);  // reserved | flags.bits()
    s2 == setsys(t, CR0, t.r[rs])  // mov cr0, rs
}

pub open spec fn cr0_write_req(s: Cpu, flags: u64) -> bool {
    &&& legal(s, CR0)
    &&& flags & !CR0_FLAGS == 0
    &&& cr0_ok((s.sys[CR0] & !CR0_FLAGS) | flags)
}

pub open spec fn cr0_write_ens(s: Cpu, flags: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { r: s2.r, sys: s.sys.insert(CR0, (s.sys[CR0] & !CR0_FLAGS) | flags), ..s })
    &&& s2.sys[CR0] & CR0_FLAGS == flags
    &&& s2.sys[CR0] & !CR0_FLAGS == s.sys[CR0] & !CR0_FLAGS
}

pub proof fn cr0_write_ok(s: Cpu, rd: int, rs: int, flags: u64, s2: Cpu)
    requires
        cr0_write_req(s, flags),
        is_reg(rd),
        is_reg(rs),
        cr0_write_asm(s, rd, rs, flags, s2),
    ensures
        cr0_write_ens(s, flags, s2),
        only_regs(s.r, s2.r, iset![rd, rs]),
{
    let c = s.sys[CR0];
    let v = (c & !0xE005_003Fu64) | flags;
    assert(v & 0xE005_003Fu64 == flags && v & !0xE005_003Fu64 == c & !0xE005_003Fu64) by (bit_vector)
        requires
            v == (c & !0xE005_003Fu64) | flags,
            flags & !0xE005_003Fu64 == 0,
    ;
}

pub proof fn cr0_write_sat() -> (w: (Cpu, u64))
    ensures
        cr0_write_req(w.0, w.1),
{
    assert(0x8001_0023u64 & !0xE005_003Fu64 == 0) by (bit_vector);
    assert((0x8000_0001u64 & !0xE005_003Fu64) | 0x8001_0023 == 0x8001_0023) by (bit_vector);
    assert(0x8001_0023u64 & 0x8000_0001 == 0x8000_0001 && 0x8001_0023u64 & 0x2000_0000 == 0) by (bit_vector);
    (setsys(cpu0(), CR0, 0x8000_0001), 0x8001_0023)
}

#[verifier::external_body]
pub unsafe fn cr0_write(flags: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        cr0_write_req(old(h)@, flags),
    ensures
        cr0_write_ens(old(h)@, flags, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::control::Cr4::write level=derived name=cr4_write
// 使用: src/arch/x86/mod.rs:215
// 作用: 改写 CR4 中有名字的位, 其余位保留. OSTD 在启动时用它打开 OSFXSR, PGE, OSXSAVE, FSGSBASE 等.
// 前提: flags 只含有名字的位; CPU 支持这些位; PAE 和 LA57 不变; 其余条件见 cr4_ok.
// 保证: CR4 中有名字的位等于 flags, 其余位不变; 其他状态不变.
// 注意: CPU 不支持的位会引起 #GP. OSTD 先用 CPUID 检查 XSAVE 和 FSGSBASE, 对 OSFXSR, OSXMMEXCPT 和 PGE 没有检查 (x86-64 CPU 都有).
// 注意: 改动 CR4.PGE 会清空整个 TLB, 见 cr4_update. 这里的状态不含 TLB, 所以没有写. 
pub open spec fn cr4_write_asm(s: Cpu, rd: int, rs: int, flags: u64, s2: Cpu) -> bool {
    let t = setr(s, rd, s.sys[CR4]);  // mov rd, cr4
    let t = setr(t, rs, (t.r[rd] & !CR4_FLAGS) | flags);  // reserved | flags.bits()
    s2 == setsys(t, CR4, t.r[rs])  // mov cr4, rs
}

pub open spec fn cr4_write_req(s: Cpu, flags: u64) -> bool {
    &&& legal(s, CR4)
    &&& flags & !CR4_FLAGS == 0
    &&& cr4_ok(s, (s.sys[CR4] & !CR4_FLAGS) | flags)
}

pub open spec fn cr4_write_ens(s: Cpu, flags: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { r: s2.r, sys: s.sys.insert(CR4, (s.sys[CR4] & !CR4_FLAGS) | flags), ..s })
    &&& s2.sys[CR4] & CR4_FLAGS == flags
    &&& s2.sys[CR4] & !CR4_FLAGS == s.sys[CR4] & !CR4_FLAGS
}

pub proof fn cr4_write_ok(s: Cpu, rd: int, rs: int, flags: u64, s2: Cpu)
    requires
        cr4_write_req(s, flags),
        is_reg(rd),
        is_reg(rs),
        cr4_write_asm(s, rd, rs, flags, s2),
    ensures
        cr4_write_ens(s, flags, s2),
        only_regs(s.r, s2.r, iset![rd, rs]),
{
    let c = s.sys[CR4];
    let v = (c & !0x1FF_7FFFu64) | flags;
    assert(v & 0x1FF_7FFFu64 == flags && v & !0x1FF_7FFFu64 == c & !0x1FF_7FFFu64) by (bit_vector)
        requires
            v == (c & !0x1FF_7FFFu64) | flags,
            flags & !0x1FF_7FFFu64 == 0,
    ;
}

pub proof fn cr4_write_sat() -> (w: (Cpu, u64))
    ensures
        cr4_write_req(w.0, w.1),
{
    assert(0x6a0u64 & !0x1FF_7FFFu64 == 0 && (0x20u64 & !0x1FF_7FFFu64) | 0x6a0 == 0x6a0) by (bit_vector);
    assert(0x6a0u64 & 0x1020 == 0x20u64 & 0x1020 && 0x6a0u64 & 0x2_0000 == 0) by (bit_vector);
    (setsys(setsys(cpu0(), CR4_SUPPORTED, 0x1FF_7FFF), CR4, 0x20), 0x6a0)
}

#[verifier::external_body]
pub unsafe fn cr4_write(flags: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        cr4_write_req(old(h)@, flags),
    ensures
        cr4_write_ens(old(h)@, flags, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::control::Cr4::write_raw level=derived name=cr4_write_raw
// 使用: src/arch/x86/vm/vmx/mod.rs:210, src/arch/x86/vm/vmx/mod.rs:399
// 作用: 把 CR4 整个换成 value. OSTD 用它打开和关闭 VMXE.
// 前提: CPU 支持这些位; 其余条件见 cr4_ok. 特别是 vmxoff 之前不能清 VMXE.
// 保证: CR4 等于 value; 其他状态不变.
// 注意: 改动 CR4.PGE 会清空整个 TLB, 见 cr4_update. 这里的状态不含 TLB, 所以没有写. 
pub open spec fn cr4_write_raw_asm(s: Cpu, rs: int, s2: Cpu) -> bool {
    s2 == setsys(s, CR4, s.r[rs])  // mov cr4, rs
}

pub open spec fn cr4_write_raw_req(s: Cpu, value: u64) -> bool {
    &&& legal(s, CR4)
    &&& cr4_ok(s, value)
}

pub open spec fn cr4_write_raw_ens(s: Cpu, value: u64, s2: Cpu) -> bool {
    s2 == setsys(s, CR4, value)
}

pub proof fn cr4_write_raw_ok(s: Cpu, rs: int, s2: Cpu)
    requires
        cr4_write_raw_req(s, s.r[rs]),
        is_reg(rs),
        cr4_write_raw_asm(s, rs, s2),
    ensures
        cr4_write_raw_ens(s, s.r[rs], s2),
        only_regs(s.r, s2.r, iset![]),
{
}

pub proof fn cr4_write_raw_sat() -> (w: (Cpu, u64))
    ensures
        cr4_write_raw_req(w.0, w.1),
{
    assert(0x2020u64 & !0x1FF_7FFFu64 == 0) by (bit_vector);
    assert(0x2020u64 & 0x1020 == 0x20u64 & 0x1020 && 0x2020u64 & 0x2_0000 == 0) by (bit_vector);
    (setsys(setsys(cpu0(), CR4_SUPPORTED, 0x1FF_7FFF), CR4, 0x20), 0x2020)
}

#[verifier::external_body]
pub unsafe fn cr4_write_raw(value: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        cr4_write_raw_req(old(h)@, value),
    ensures
        cr4_write_raw_ens(old(h)@, value, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::control::Cr4::update level=derived name=cr4_update
// 使用: src/arch/x86/mm/mod.rs:106, src/arch/x86/mm/mod.rs:109
// 作用: 读 CR4, 清掉一些位, 置上一些位, 再写回. OSTD 先清 PGE 再置 PGE, 用来清空包括全局项在内的整个 TLB.
// 前提: 写入的值满足 cr4_ok; 要改的位都有名字.
// 保证: 指定的位已清掉或置上, 其余位不变. 若 PGE 改变了, 返回后 TLB 中的每一项都是当前页表给出的.
// 注意: 参数在 Rust 中是一个闭包, 这里写成 "清掉 clear, 置上 set".
// 注意: 只作用于本 CPU. 其他 CPU 要由 IPI 通知.
// 注意: 两次调用之间若来中断, 处理程序在 PGE 为 0 的状态下运行. 这不影响正确性.
// 注意: 两次调用合起来的效果见引理 flush_including_global.
pub open spec fn cr4_update_asm(s: MmuCpu, rd: int, rs: int, clear: u64, set: u64, s2: MmuCpu) -> bool {
    let t = setr(s.c, rd, s.c.sys[CR4]);  // Cr4::read: mov rd, cr4
    let flags = ((t.r[rd] & CR4_FLAGS) & !clear) | set;  // f(&mut flags)
    let t = setr(t, rd, s.c.sys[CR4]);  // Cr4::write: mov rd, cr4
    let t = setr(t, rs, (t.r[rd] & !CR4_FLAGS) | flags);
    mov_cr4(MmuCpu { c: t, ..s }, t.r[rs], s2)  // mov cr4, rs
}

pub open spec fn cr4_update_req(s: MmuCpu, clear: u64, set: u64) -> bool {
    &&& legal(s.c, CR4)
    &&& (clear | set) & !CR4_FLAGS == 0
    &&& cr4_ok(s.c, (s.c.sys[CR4] & !clear) | set)
}

pub open spec fn cr4_update_ens(s: MmuCpu, clear: u64, set: u64, s2: MmuCpu) -> bool {
    &&& s2.c == (Cpu { r: s2.c.r, sys: s.c.sys.insert(CR4, (s.c.sys[CR4] & !clear) | set), ..s.c })
    &&& forall|e: TlbEnt| #[trigger]
            s2.tlb.contains(e) ==> s.tlb.contains(e) || walkable(s2.c.sys[CR3], s2.c.mem).contains(e)
    &&& (s.c.sys[CR4] ^ s2.c.sys[CR4]) & CR4_PGE != 0 ==> forall|e: TlbEnt| #[trigger]
            s2.tlb.contains(e) ==> walkable(s2.c.sys[CR3], s2.c.mem).contains(e)
}

pub proof fn cr4_update_ok(s: MmuCpu, rd: int, rs: int, clear: u64, set: u64, s2: MmuCpu)
    requires
        cr4_update_req(s, clear, set),
        is_reg(rd),
        is_reg(rs),
        cr4_update_asm(s, rd, rs, clear, set, s2),
    ensures
        cr4_update_ens(s, clear, set, s2),
        only_regs(s.c.r, s2.c.r, iset![rd, rs]),
{
    let c = s.c.sys[CR4];
    assert((c & !0x1FF_7FFFu64) | (((c & 0x1FF_7FFF) & !clear) | set) == (c & !clear) | set) by (bit_vector)
        requires
            (clear | set) & !0x1FF_7FFFu64 == 0,
    ;
}

pub proof fn cr4_update_sat() -> (w: (MmuCpu, u64, u64))
    ensures
        cr4_update_req(w.0, w.1, w.2),
{
    assert((0x80u64 | 0) & !0x1FF_7FFFu64 == 0 && (0xa0u64 & !0x80u64) | 0 == 0x20) by (bit_vector);
    assert(0x20u64 & !0x1FF_7FFFu64 == 0 && 0x20u64 & 0x1020 == 0xa0u64 & 0x1020 && 0x20u64 & 0x2_0000 == 0) by (bit_vector);
    (MmuCpu { c: setsys(setsys(cpu0(), CR4_SUPPORTED, 0x1FF_7FFF), CR4, 0xa0), tlb: ISet::empty() }, 0x80, 0)
}

#[verifier::external_body]
pub unsafe fn cr4_update(clear: u64, set: u64, Tracked(h): Tracked<&mut Token<MmuCpu>>)
    requires
        cr4_update_req(old(h)@, clear, set),
    ensures
        cr4_update_ens(old(h)@, clear, set, final(h)@),
{
    unimplemented!()
}

/// `tlb_flush_all_including_global`: PGE off, then on. CR4 is back and every cached
/// entry, global or not, comes from the current tables.
pub proof fn flush_including_global(s: MmuCpu, t: MmuCpu, s2: MmuCpu)
    requires
        s.c.sys[CR4] & CR4_PGE != 0,
        legal(s.c, CR4),
        cr4_update_ens(s, CR4_PGE, 0, t),
        cr4_update_ens(t, 0, CR4_PGE, s2),
    ensures
        same_but_r(s.c, s2.c),
        forall|e: TlbEnt| #[trigger] s2.tlb.contains(e) ==> walkable(s2.c.sys[CR3], s2.c.mem).contains(e),
{
    let c = s.c.sys[CR4];
    let d = (c & !0x80u64) | 0;
    let f = (d & !0u64) | 0x80;
    assert(f == c && (d ^ f) & 0x80 != 0) by (bit_vector)
        requires
            c & 0x80 != 0,
            d == (c & !0x80u64) | 0,
            f == (d & !0u64) | 0x80,
    ;
    assert(s2.c.sys =~= s.c.sys);
}

// ============================================================ extended state control
// @ext x86_64::registers::xcontrol::XCr0::read level=derived name=xcr0_read
// 使用: src/arch/x86/mod.rs:218, src/arch/x86/cpu/context/mod.rs:717
// 作用: 读 XCR0, 即 XSAVE 管理哪些状态. 只保留 crate 认识的位.
// 前提: CR4.OSXSAVE 为 1, 否则 #UD.
// 保证: 返回 XCR0 中有名字的位; 只有 rax, rcx, rdx 改变.
// 注意: cpu/context/mod.rs:717 在启动之后读, 当时 OSXSAVE 已经打开.
pub open spec fn xcr0_read_asm(s: Cpu, s2: Cpu) -> bool {
    let t = setr(s, RCX, 0);  // in("ecx") 0
    let v = s.sys[XCR0 + t.r[RCX]];
    s2 == setr(setr(t, RAX, v & 0xffff_ffff), RDX, v >> 32)  // xgetbv
}

pub open spec fn xcr0_read_req(s: Cpu) -> bool {
    &&& legal(s, XCR0)
    &&& s.sys[CR4] & CR4_OSXSAVE != 0
}

pub open spec fn xcr0_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.sys[XCR0] & XCR0_FLAGS
    &&& same_but_r(s, s2)
}

pub proof fn xcr0_read_ok(s: Cpu, s2: Cpu)
    requires
        xcr0_read_req(s),
        xcr0_read_asm(s, s2),
    ensures
        xcr0_read_ens(s, ((s2.r[RDX] << 32) | (s2.r[RAX] & 0xffff_ffff)) & XCR0_FLAGS, s2),
        only_regs(s.r, s2.r, iset![RAX, RCX, RDX]),
{
    let v = s.sys[XCR0];
    assert(((v >> 32) << 32) | ((v & 0xffff_ffff) & 0xffff_ffff) == v) by (bit_vector);
}

pub proof fn xcr0_read_sat() -> (s: Cpu)
    ensures
        xcr0_read_req(s),
{
    assert(0x4_0000u64 & 0x4_0000 != 0) by (bit_vector);
    setsys(cpu0(), CR4, 0x4_0000)
}

#[verifier::external_body]
pub fn xcr0_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        xcr0_read_req(old(h)@),
    ensures
        xcr0_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::xcontrol::XCr0::write level=derived name=xcr0_write
// 使用: src/arch/x86/mod.rs:226
// 作用: 改写 XCR0 中有名字的位, 决定 XSAVE 管理哪些状态, 也决定能否使用 AVX 等指令.
// 前提: CR4.OSXSAVE 为 1; flags 满足 xcr0_ok, 否则 crate 会 panic; CPU 支持这些位, 否则 #GP.
// 保证: XCR0 中有名字的位等于 flags, 其余位不变; 除 rax, rcx, rdx 外其他状态不变.
// 注意: CPU 是否支持由调用者检查. OSTD 用 CPUID 检查了 AVX 和 AVX512F.
// 注意: asm! 写了 nomem. 它改变之后浮点指令的行为, 但不访问内存.
pub open spec fn xcr0_write_asm(s: Cpu, flags: u64, len: u64, s2: Cpu) -> bool {
    let t = setr(s, RCX, 0);  // read_raw: in("ecx") 0
    let x = s.sys[XCR0 + t.r[RCX]];
    let t = setr(setr(t, RAX, x & 0xffff_ffff), RDX, x >> 32);  // xgetbv
    let v = (((t.r[RDX] << 32) | (t.r[RAX] & 0xffff_ffff)) & !XCR0_FLAGS) | flags;  // reserved | flags.bits()
    let t = setr(setr(setr(t, RCX, 0), RAX, v & 0xffff_ffff), RDX, v >> 32);  // write_raw: in ecx, rax, rdx
    s2 == setsys(setsys(t, XCR0 + t.r[RCX], (t.r[RDX] << 32) | (t.r[RAX] & 0xffff_ffff)), XSAVE_LEN, len)  // xsetbv
}

pub open spec fn xcr0_write_req(s: Cpu, flags: u64) -> bool {
    &&& legal(s, XCR0)
    &&& s.sys[CR4] & CR4_OSXSAVE != 0
    &&& flags & !XCR0_FLAGS == 0 && xcr0_ok(flags)
    &&& ((s.sys[XCR0] & !XCR0_FLAGS) | flags) & !s.sys[XCR0_SUPPORTED] == 0
}

pub open spec fn xcr0_write_ens(s: Cpu, flags: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu {
            r: s2.r,
            sys: s.sys.insert(XCR0, (s.sys[XCR0] & !XCR0_FLAGS) | flags).insert(XSAVE_LEN, s2.sys[XSAVE_LEN]),
            ..s
        })
    &&& s2.sys[XCR0] & XCR0_FLAGS == flags
}

pub proof fn xcr0_write_ok(s: Cpu, flags: u64, len: u64, s2: Cpu)
    requires
        xcr0_write_req(s, flags),
        xcr0_write_asm(s, flags, len, s2),
    ensures
        xcr0_write_ens(s, flags, s2),
        only_regs(s.r, s2.r, iset![RAX, RCX, RDX]),
{
    let c = s.sys[XCR0];
    assert(((c >> 32) << 32) | ((c & 0xffff_ffff) & 0xffff_ffff) == c) by (bit_vector);
    let v = (c & !0x4000_0000_0000_02FFu64) | flags;
    assert(((v >> 32) << 32) | ((v & 0xffff_ffff) & 0xffff_ffff) == v) by (bit_vector);
    assert(v & 0x4000_0000_0000_02FF == flags) by (bit_vector)
        requires
            v == (c & !0x4000_0000_0000_02FFu64) | flags,
            flags & !0x4000_0000_0000_02FFu64 == 0,
    ;
}

pub proof fn xcr0_write_sat() -> (w: (Cpu, u64))
    ensures
        xcr0_write_req(w.0, w.1),
{
    assert(0x4_0000u64 & 0x4_0000 != 0) by (bit_vector);
    assert(7u64 & !0x4000_0000_0000_02FFu64 == 0 && ((0u64 & !0x4000_0000_0000_02FFu64) | 7) & !7u64 == 0) by (bit_vector);
    assert(7u64 & 1 != 0 && 7u64 & 2 != 0 && 7u64 & 0x18 == 0 && 7u64 & 0xe0 == 0) by (bit_vector);
    (setsys(setsys(cpu0(), CR4, 0x4_0000), XCR0_SUPPORTED, 7), 7)
}

#[verifier::external_body]
pub unsafe fn xcr0_write(flags: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        xcr0_write_req(old(h)@, flags),
    ensures
        xcr0_write_ens(old(h)@, flags, final(h)@),
{
    unimplemented!()
}

// ============================================================ model-specific registers
/// MSRs that hardware changes by itself, or that do not read back what was written:
/// the TSC, the TSC deadline and the x2APIC registers.
pub open spec fn volatile_msr(m: int) -> bool {
    m == 0x10 || m == 0x6E0 || 0x800 <= m <= 0x8ff
}

/// Writing `v` does not raise #GP because of its value. Only the MSRs OSTD writes and
/// that check their value are listed; the APIC, VMX and KVM clock ones are not.
pub open spec fn msr_value_ok(s: Cpu, m: int, v: u64) -> bool {
    &&& m == FS_BASE || m == GS_BASE || m == KERNEL_GS_BASE || m == LSTAR || m == CSTAR ==> canonical(v)
    &&& m == FMASK ==> v <= 0xffff_ffff
    &&& m == EFER ==> v & !s.sys[EFER_SUPPORTED] == 0 && v & 0x500 == s.sys[EFER] & 0x500
    &&& m == IA32_PAT ==> forall|i: u64| #![trigger v >> (8 * i)]
        i < 8 ==> {
            let b = (v >> (8 * i)) & 0xff;
            b <= 7 && b != 2 && b != 3
        }
}

// @ext x86::msr::rdmsr level=derived name=rdmsr
// 使用: src/arch/x86/kernel/apic/x2apic.rs:50, src/arch/x86/kernel/apic/x2apic.rs:65, src/arch/x86/kernel/apic/x2apic.rs:69, src/arch/x86/kernel/apic/x2apic.rs:85, src/arch/x86/kernel/apic/x2apic.rs:89, src/arch/x86/kernel/apic/x2apic.rs:103, src/arch/x86/kernel/apic/xapic.rs:146, src/arch/x86/vm/guest_mode.rs:112, src/arch/x86/vm/vmcs.rs:126, src/arch/x86/vm/vmcs.rs:131, src/arch/x86/vm/vmcs.rs:192, src/arch/x86/vm/vmcs.rs:193, src/arch/x86/vm/vmcs.rs:385, src/arch/x86/vm/vmcs.rs:386, src/arch/x86/vm/vmcs.rs:399, src/arch/x86/vm/vmcs.rs:400, src/arch/x86/vm/vmx/invept.rs:44, src/arch/x86/vm/vmx/invept.rs:49, src/arch/x86/vm/vmx/invept.rs:55, src/arch/x86/vm/vmx/mod.rs:36, src/arch/x86/vm/vmx/mod.rs:332, src/arch/x86/vm/vmx/mod.rs:333, src/arch/x86/vm/vmx/mod.rs:334, src/arch/x86/vm/vmx/mod.rs:335, src/arch/x86/vm/vmx/mod.rs:336, src/arch/x86/vm/vmx/mod.rs:337, src/arch/x86/vm/vmx/mod.rs:362, src/arch/x86/vm/vmx/vmcs.rs:44
// 作用: 读一个 MSR. OSTD 用它读 APIC, VMX 能力, PAT 和 EFER.
// 前提: 在 ring 0 执行; CPU 有这个 MSR, 否则 #GP.
// 保证: 返回 MSR 的值. 随时在变的 MSR (TSC, x2APIC 等) 没有保证. 只有 rax, rcx, rdx 改变.
// 注意: APIC_BASE 在换模式前后可以访问的 x2APIC 寄存器不同: 只有打开 x2APIC 之后, 0x800 到 0x8ff 才可访问.
// 注意: 在 TDX 客户机中, 有些 MSR 会引起 #VE.
pub open spec fn rdmsr_asm(s: Cpu, msr: u32, v: u64, s2: Cpu) -> bool {
    &&& volatile_msr(msr as int) || v == s.sys[msr as int]
    &&& s2 == setr(setr(setr(s, RCX, msr as u64), RAX, v & 0xffff_ffff), RDX, v >> 32)  // rdmsr
}

pub open spec fn rdmsr_req(s: Cpu, msr: u32) -> bool {
    legal(s, msr as int)
}

pub open spec fn rdmsr_ens(s: Cpu, msr: u32, ret: u64, s2: Cpu) -> bool {
    &&& !volatile_msr(msr as int) ==> ret == s.sys[msr as int]
    &&& same_but_r(s, s2)
}

pub proof fn rdmsr_ok(s: Cpu, msr: u32, v: u64, s2: Cpu)
    requires
        rdmsr_req(s, msr),
        rdmsr_asm(s, msr, v, s2),
    ensures
        rdmsr_ens(s, msr, ((s2.r[RDX] & 0xffff_ffff) << 32) | (s2.r[RAX] & 0xffff_ffff), s2),
        only_regs(s.r, s2.r, iset![RAX, RCX, RDX]),
{
    assert((((v >> 32) & 0xffff_ffff) << 32) | ((v & 0xffff_ffff) & 0xffff_ffff) == v) by (bit_vector);
}

pub proof fn rdmsr_sat() -> (w: (Cpu, u32))
    ensures
        rdmsr_req(w.0, w.1),
{
    (cpu0(), 0xC000_0080)
}

#[verifier::external_body]
pub unsafe fn rdmsr(msr: u32, Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        rdmsr_req(old(h)@, msr),
    ensures
        rdmsr_ens(old(h)@, msr, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86::msr::wrmsr level=derived name=wrmsr
// 使用: src/arch/x86/kernel/apic/x2apic.rs:53, src/arch/x86/kernel/apic/x2apic.rs:58, src/arch/x86/kernel/apic/x2apic.rs:73, src/arch/x86/kernel/apic/x2apic.rs:82, src/arch/x86/kernel/apic/x2apic.rs:83, src/arch/x86/kernel/apic/x2apic.rs:99, src/arch/x86/kernel/apic/x2apic.rs:107, src/arch/x86/kernel/apic/x2apic.rs:111, src/arch/x86/kernel/apic/xapic.rs:56, src/arch/x86/kernel/kvm_clock.rs:115, src/arch/x86/kernel/kvm_clock.rs:239, src/arch/x86/mm/pat.rs:91, src/arch/x86/timer/apic.rs:48, src/arch/x86/vm/context.rs:133, src/arch/x86/vm/context.rs:134, src/arch/x86/vm/context.rs:135, src/arch/x86/vm/vmx/mod.rs:39
// 作用: 写一个 MSR. OSTD 用它操作 APIC, 设置 PAT, KVM 时钟, TSC 截止时间, 以及客户机的 STAR, LSTAR, FMASK.
// 前提: 在 ring 0 执行; CPU 有这个 MSR, 并且值合法 (msr_value_ok), 否则 #GP.
// 保证: MSR 等于 value (硬件自己会变的 MSR 除外); 只有 rax, rcx, rdx 改变, 内存不变.
// 注意: 每个 MSR 的作用不同, 这里只写了值. 例如写 ICR 会给别的 CPU 发中断, 写 KVM 时钟会让宿主机往给定的物理地址写数据, 那段内存必须专门留给它.
// 注意: 写 TSC_DEADLINE 和 x2APIC 寄存器不是串行化的 (SDM 卷 3, 11.12.3): 之前的写内存可能还没有对别的 CPU 可见. x2apic.rs:83 发 IPI 之前没有 mfence; 对方读到的数据若有锁或原子操作保护, 就没有问题. 没有逐个调用者核对.
// 注意: vm/context.rs:134 写客户机的 LSTAR. 值若不规范会在宿主机中 #GP, 要由写入 msrs.lstar 的代码保证.
// 注意: asm! 没有写任何选项, 编译器不会把内存访问移过它.
pub open spec fn wrmsr_asm(s: Cpu, msr: u32, value: u64, w: u64, s2: Cpu) -> bool {
    let t = setr(setr(setr(s, RCX, msr as u64), RAX, value & 0xffff_ffff), RDX, value >> 32);
    let v = ((t.r[RDX] & 0xffff_ffff) << 32) | (t.r[RAX] & 0xffff_ffff);
    s2 == setsys(t, t.r[RCX] as int, if volatile_msr(msr as int) { w } else { v })  // wrmsr
}

pub open spec fn wrmsr_req(s: Cpu, msr: u32, value: u64) -> bool {
    &&& legal(s, msr as int)
    &&& msr_value_ok(s, msr as int, value)
}

pub open spec fn wrmsr_ens(s: Cpu, msr: u32, value: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { r: s2.r, sys: s.sys.insert(msr as int, s2.sys[msr as int]), ..s })
    &&& !volatile_msr(msr as int) ==> s2.sys[msr as int] == value
}

pub proof fn wrmsr_ok(s: Cpu, msr: u32, value: u64, w: u64, s2: Cpu)
    requires
        wrmsr_req(s, msr, value),
        wrmsr_asm(s, msr, value, w, s2),
    ensures
        wrmsr_ens(s, msr, value, s2),
        only_regs(s.r, s2.r, iset![RAX, RCX, RDX]),
{
    assert((((value >> 32) & 0xffff_ffff) << 32) | ((value & 0xffff_ffff) & 0xffff_ffff) == value) by (bit_vector);
}

pub proof fn wrmsr_sat() -> (w: (Cpu, u32, u64))
    ensures
        wrmsr_req(w.0, w.1, w.2),
{
    (cpu0(), 0xC000_0084, 0x700)
}

#[verifier::external_body]
pub unsafe fn wrmsr(msr: u32, value: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        wrmsr_req(old(h)@, msr, value),
    ensures
        wrmsr_ens(old(h)@, msr, value, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::model_specific::Efer::update level=derived name=efer_update
// 使用: src/arch/x86/mm/mod.rs:318, src/arch/x86/trap/syscall.rs:121
// 作用: 读 EFER, 清掉一些位, 置上一些位, 再写回. OSTD 用它打开 NXE 和 SCE.
// 前提: CPU 支持写入的位; 不改动 LME 和 LMA.
// 保证: 指定的位已清掉或置上, 其余位不变; 只有 rax, rcx, rdx 改变.
// 注意: 参数在 Rust 中是一个闭包, 这里写成 "清掉 clear, 置上 set".
// 注意: 打开 SCE 之前, STAR, LSTAR, SFMASK 要先设好. trap/syscall.rs 是这样做的.
// 注意: 页表项用到 NX 位之前要先打开 NXE, 否则那一位是保留位, 会引起缺页异常.
pub open spec fn efer_update_asm(s: Cpu, clear: u64, set: u64, s2: Cpu) -> bool {
    let t = setr(setr(setr(s, RCX, 0xC000_0080), RAX, s.sys[EFER] & 0xffff_ffff), RDX, s.sys[EFER] >> 32);  // Efer::read: rdmsr
    let flags = ((((t.r[RDX] << 32) | t.r[RAX]) & EFER_FLAGS) & !clear) | set;  // f(&mut flags)
    let t = setr(setr(setr(t, RCX, 0xC000_0080), RAX, s.sys[EFER] & 0xffff_ffff), RDX, s.sys[EFER] >> 32);  // Efer::write: rdmsr
    let v = (((t.r[RDX] << 32) | t.r[RAX]) & !EFER_FLAGS) | flags;  // reserved | flags.bits()
    let t = setr(setr(setr(t, RCX, 0xC000_0080), RAX, v & 0xffff_ffff), RDX, v >> 32);
    s2 == setsys(t, t.r[RCX] as int, (t.r[RDX] << 32) | t.r[RAX])  // wrmsr
}

pub open spec fn efer_update_req(s: Cpu, clear: u64, set: u64) -> bool {
    &&& legal(s, EFER)
    &&& (clear | set) & !EFER_FLAGS == 0
    &&& msr_value_ok(s, EFER, (s.sys[EFER] & !clear) | set)
}

pub open spec fn efer_update_ens(s: Cpu, clear: u64, set: u64, s2: Cpu) -> bool {
    s2 == (Cpu { r: s2.r, sys: s.sys.insert(EFER, (s.sys[EFER] & !clear) | set), ..s })
}

pub proof fn efer_update_ok(s: Cpu, clear: u64, set: u64, s2: Cpu)
    requires
        efer_update_req(s, clear, set),
        efer_update_asm(s, clear, set, s2),
    ensures
        efer_update_ens(s, clear, set, s2),
        only_regs(s.r, s2.r, iset![RAX, RCX, RDX]),
{
    let c = s.sys[EFER];
    assert(((c >> 32) << 32) | (c & 0xffff_ffff) == c) by (bit_vector);
    let v = (c & !0xFD01u64) | (((c & 0xFD01) & !clear) | set);
    assert(((v >> 32) << 32) | (v & 0xffff_ffff) == v) by (bit_vector);
    assert(v == (c & !clear) | set) by (bit_vector)
        requires
            v == (c & !0xFD01u64) | (((c & 0xFD01) & !clear) | set),
            (clear | set) & !0xFD01u64 == 0,
    ;
}

pub proof fn efer_update_sat() -> (w: (Cpu, u64, u64))
    ensures
        efer_update_req(w.0, w.1, w.2),
{
    assert((0u64 | 0x800) & !0xFD01u64 == 0 && (0x500u64 & !0u64) | 0x800 == 0xD00) by (bit_vector);
    assert(0xD00u64 & !0xD01u64 == 0 && 0xD00u64 & 0x500 == 0x500u64 & 0x500) by (bit_vector);
    (setsys(setsys(cpu0(), EFER_SUPPORTED, 0xD01), EFER, 0x500), 0, 0x800)
}

#[verifier::external_body]
pub unsafe fn efer_update(clear: u64, set: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        efer_update_req(old(h)@, clear, set),
    ensures
        efer_update_ens(old(h)@, clear, set, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::model_specific::LStar::write level=derived name=lstar_write
// 使用: src/arch/x86/trap/syscall.rs:157
// 作用: 设置 syscall 指令的入口地址.
// 前提: address 是规范地址 (VirtAddr 的类型保证). 那里要有正确的入口代码.
// 保证: LSTAR 等于给定的值; 只有 rax, rcx, rdx 改变.
// 注意: 入口处有正确的代码是高阶条件, 没有写进形式前提. 函数在 crate 里是安全的.
pub open spec fn lstar_write_asm(s: Cpu, address: u64, s2: Cpu) -> bool {
    let v = address;
    let t = setr(setr(setr(s, RCX, 0xC000_0082), RAX, v & 0xffff_ffff), RDX, v >> 32);
    s2 == setsys(t, t.r[RCX] as int, (t.r[RDX] << 32) | t.r[RAX])  // wrmsr
}

pub open spec fn lstar_write_req(s: Cpu, address: u64) -> bool {
    &&& legal(s, LSTAR)
    &&& canonical(address)
}

pub open spec fn lstar_write_ens(s: Cpu, address: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { r: s2.r, sys: s.sys.insert(LSTAR, s2.sys[LSTAR]), ..s })
    &&& s2.sys[LSTAR] == address
}

pub proof fn lstar_write_ok(s: Cpu, address: u64, s2: Cpu)
    requires
        lstar_write_req(s, address),
        lstar_write_asm(s, address, s2),
    ensures
        lstar_write_ens(s, address, s2),
        only_regs(s.r, s2.r, iset![RAX, RCX, RDX]),
{
    let v = address;
    assert(((v >> 32) << 32) | (v & 0xffff_ffff) == v) by (bit_vector);
}

pub proof fn lstar_write_sat() -> (w: (Cpu, u64))
    ensures
        lstar_write_req(w.0, w.1),
{
    (cpu0(), 0x1000)
}

#[verifier::external_body]
pub fn lstar_write(address: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        lstar_write_req(old(h)@, address),
    ensures
        lstar_write_ens(old(h)@, address, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::model_specific::SFMask::write level=derived name=sfmask_write
// 使用: src/arch/x86/trap/syscall.rs:158
// 作用: 设置执行 syscall 时要清掉的 RFLAGS 位.
// 前提: value 只有低 32 位 (RFlags 的类型保证).
// 保证: FMASK 等于给定的值; 只有 rax, rcx, rdx 改变.
// 注意: OSTD 的掩码要包含 IF, 因为 syscall 进来时还没有换栈和 GS. 这由调用者保证, 规约不涉及.
// 注意: 函数在 crate 里是安全的.
pub open spec fn sfmask_write_asm(s: Cpu, value: u64, s2: Cpu) -> bool {
    let v = value;
    let t = setr(setr(setr(s, RCX, 0xC000_0084), RAX, v & 0xffff_ffff), RDX, v >> 32);
    s2 == setsys(t, t.r[RCX] as int, (t.r[RDX] << 32) | t.r[RAX])  // wrmsr
}

pub open spec fn sfmask_write_req(s: Cpu, value: u64) -> bool {
    &&& legal(s, FMASK)
    &&& value <= 0xffff_ffff
}

pub open spec fn sfmask_write_ens(s: Cpu, value: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { r: s2.r, sys: s.sys.insert(FMASK, s2.sys[FMASK]), ..s })
    &&& s2.sys[FMASK] == value
}

pub proof fn sfmask_write_ok(s: Cpu, value: u64, s2: Cpu)
    requires
        sfmask_write_req(s, value),
        sfmask_write_asm(s, value, s2),
    ensures
        sfmask_write_ens(s, value, s2),
        only_regs(s.r, s2.r, iset![RAX, RCX, RDX]),
{
    let v = value;
    assert(((v >> 32) << 32) | (v & 0xffff_ffff) == v) by (bit_vector);
}

pub proof fn sfmask_write_sat() -> (w: (Cpu, u64))
    ensures
        sfmask_write_req(w.0, w.1),
{
    (cpu0(), 0x700)
}

#[verifier::external_body]
pub fn sfmask_write(value: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        sfmask_write_req(old(h)@, value),
    ensures
        sfmask_write_ens(old(h)@, value, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::model_specific::Star::write_raw level=derived name=star_write_raw
// 使用: src/arch/x86/trap/syscall.rs:156
// 作用: 设置 syscall 和 sysret 用的段选择子.
// 前提: sysret + 8, sysret + 16, syscall, syscall + 8 在 GDT 中是相应的段.
// 保证: STAR 等于给定的值; 只有 rax, rcx, rdx 改变.
// 注意: "GDT 中是相应的段" 没有写进形式前提. 选错段时, sysret 仍会装入固定的描述符, 但之后 iret 或段寄存器重装会用到 GDT.
pub open spec fn star_write_raw_asm(s: Cpu, sysret: u16, syscall: u16, s2: Cpu) -> bool {
    let v = ((sysret as u64) << 48) | ((syscall as u64) << 32);
    let t = setr(setr(setr(s, RCX, 0xC000_0081), RAX, v & 0xffff_ffff), RDX, v >> 32);
    s2 == setsys(t, t.r[RCX] as int, (t.r[RDX] << 32) | t.r[RAX])  // wrmsr
}

pub open spec fn star_write_raw_req(s: Cpu, sysret: u16, syscall: u16) -> bool {
    legal(s, STAR)
}

pub open spec fn star_write_raw_ens(s: Cpu, sysret: u16, syscall: u16, s2: Cpu) -> bool {
    &&& s2 == (Cpu { r: s2.r, sys: s.sys.insert(STAR, s2.sys[STAR]), ..s })
    &&& s2.sys[STAR] >> 48 == sysret
    &&& (s2.sys[STAR] >> 32) & 0xffff == syscall
    &&& s2.sys[STAR] & 0xffff_ffff == 0
}

pub proof fn star_write_raw_ok(s: Cpu, sysret: u16, syscall: u16, s2: Cpu)
    requires
        star_write_raw_req(s, sysret, syscall),
        star_write_raw_asm(s, sysret, syscall, s2),
    ensures
        star_write_raw_ens(s, sysret, syscall, s2),
        only_regs(s.r, s2.r, iset![RAX, RCX, RDX]),
{
    let v = ((sysret as u64) << 48) | ((syscall as u64) << 32);
    assert(((v >> 32) << 32) | (v & 0xffff_ffff) == v) by (bit_vector);
    let (a, b) = (sysret as u64, syscall as u64);
    assert(v >> 48 == a && (v >> 32) & 0xffff == b && v & 0xffff_ffff == 0) by (bit_vector)
        requires
            v == (a << 48) | (b << 32),
            a <= 0xffff && b <= 0xffff,
    ;
}

pub proof fn star_write_raw_sat() -> (w: (Cpu, u16, u16))
    ensures
        star_write_raw_req(w.0, w.1, w.2),
{
    (cpu0(), 0x1b, 0x08)
}

#[verifier::external_body]
pub unsafe fn star_write_raw(sysret: u16, syscall: u16, Tracked(h): Tracked<&mut CpuTok>)
    requires
        star_write_raw_req(old(h)@, sysret, syscall),
    ensures
        star_write_raw_ens(old(h)@, sysret, syscall, final(h)@),
{
    unimplemented!()
}

// ============================================================ segments and descriptor tables
// @ext x86_64::registers::segmentation::CS::get_reg level=derived name=cs_get_reg
// 使用: src/arch/x86/trap/gdt.rs:63
// 作用: 读当前代码段的选择子. OSTD 用它断言启动代码设置的 CS 与 KERNEL_CS 相同.
// 前提: 没有.
// 保证: 返回 cs 的选择子; 除输出寄存器外什么都不变.
pub open spec fn cs_get_reg_asm(s: Cpu, rd: int, v: u64, s2: Cpu) -> bool {
    &&& v & 0xffff == s.sys[SEL_CS]  // only the low 16 bits are defined
    &&& s2 == setr(s, rd, v)  // mov rd16, cs
}

pub open spec fn cs_get_reg_req(s: Cpu) -> bool {
    true
}

pub open spec fn cs_get_reg_ens(s: Cpu, ret: u16, s2: Cpu) -> bool {
    &&& ret == s.sys[SEL_CS]
    &&& same_but_r(s, s2)
}

pub proof fn cs_get_reg_ok(s: Cpu, rd: int, v: u64, s2: Cpu)
    requires
        cs_get_reg_req(s),
        is_reg(rd),
        cs_get_reg_asm(s, rd, v, s2),
    ensures
        cs_get_reg_ens(s, s2.r[rd] as u16, s2),
        only_regs(s.r, s2.r, iset![rd]),
{
    assert(v as u16 == v & 0xffff) by (bit_vector);
}

pub proof fn cs_get_reg_sat() -> (s: Cpu)
    ensures
        cs_get_reg_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn cs_get_reg(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u16)
    requires
        cs_get_reg_req(old(h)@),
    ensures
        cs_get_reg_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86::segmentation::es level=derived name=sel_es
// 使用: src/arch/x86/vm/vmcs.rs:219
// 作用: 读 es 的选择子, 存入 VMCS, 供 VM 退出时恢复.
// 前提: 没有.
// 保证: 返回 es 的选择子; 除输出寄存器外什么都不变.
// 注意: VMCS 要求宿主机选择子的 RPL 和 TI 都为 0, 否则 VM 进入失败. 规约不涉及.
pub open spec fn sel_es_asm(s: Cpu, rd: int, v: u64, s2: Cpu) -> bool {
    &&& v & 0xffff == s.sys[SEL_ES]  // only the low 16 bits are defined
    &&& s2 == setr(s, rd, v)  // mov rd16, es
}

pub open spec fn sel_es_req(s: Cpu) -> bool {
    true
}

pub open spec fn sel_es_ens(s: Cpu, ret: u16, s2: Cpu) -> bool {
    &&& ret == s.sys[SEL_ES]
    &&& same_but_r(s, s2)
}

pub proof fn sel_es_ok(s: Cpu, rd: int, v: u64, s2: Cpu)
    requires
        sel_es_req(s),
        is_reg(rd),
        sel_es_asm(s, rd, v, s2),
    ensures
        sel_es_ens(s, s2.r[rd] as u16, s2),
        only_regs(s.r, s2.r, iset![rd]),
{
    assert(v as u16 == v & 0xffff) by (bit_vector);
}

pub proof fn sel_es_sat() -> (s: Cpu)
    ensures
        sel_es_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn sel_es(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u16)
    requires
        sel_es_req(old(h)@),
    ensures
        sel_es_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86::segmentation::ss level=derived name=sel_ss
// 使用: src/arch/x86/vm/vmcs.rs:220
// 作用: 读 ss 的选择子, 存入 VMCS, 供 VM 退出时恢复.
// 前提: 没有.
// 保证: 返回 ss 的选择子; 除输出寄存器外什么都不变.
pub open spec fn sel_ss_asm(s: Cpu, rd: int, v: u64, s2: Cpu) -> bool {
    &&& v & 0xffff == s.sys[SEL_SS]  // only the low 16 bits are defined
    &&& s2 == setr(s, rd, v)  // mov rd16, ss
}

pub open spec fn sel_ss_req(s: Cpu) -> bool {
    true
}

pub open spec fn sel_ss_ens(s: Cpu, ret: u16, s2: Cpu) -> bool {
    &&& ret == s.sys[SEL_SS]
    &&& same_but_r(s, s2)
}

pub proof fn sel_ss_ok(s: Cpu, rd: int, v: u64, s2: Cpu)
    requires
        sel_ss_req(s),
        is_reg(rd),
        sel_ss_asm(s, rd, v, s2),
    ensures
        sel_ss_ens(s, s2.r[rd] as u16, s2),
        only_regs(s.r, s2.r, iset![rd]),
{
    assert(v as u16 == v & 0xffff) by (bit_vector);
}

pub proof fn sel_ss_sat() -> (s: Cpu)
    ensures
        sel_ss_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn sel_ss(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u16)
    requires
        sel_ss_req(old(h)@),
    ensures
        sel_ss_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86::segmentation::ds level=derived name=sel_ds
// 使用: src/arch/x86/vm/vmcs.rs:221
// 作用: 读 ds 的选择子, 存入 VMCS, 供 VM 退出时恢复.
// 前提: 没有.
// 保证: 返回 ds 的选择子; 除输出寄存器外什么都不变.
pub open spec fn sel_ds_asm(s: Cpu, rd: int, v: u64, s2: Cpu) -> bool {
    &&& v & 0xffff == s.sys[SEL_DS]  // only the low 16 bits are defined
    &&& s2 == setr(s, rd, v)  // mov rd16, ds
}

pub open spec fn sel_ds_req(s: Cpu) -> bool {
    true
}

pub open spec fn sel_ds_ens(s: Cpu, ret: u16, s2: Cpu) -> bool {
    &&& ret == s.sys[SEL_DS]
    &&& same_but_r(s, s2)
}

pub proof fn sel_ds_ok(s: Cpu, rd: int, v: u64, s2: Cpu)
    requires
        sel_ds_req(s),
        is_reg(rd),
        sel_ds_asm(s, rd, v, s2),
    ensures
        sel_ds_ens(s, s2.r[rd] as u16, s2),
        only_regs(s.r, s2.r, iset![rd]),
{
    assert(v as u16 == v & 0xffff) by (bit_vector);
}

pub proof fn sel_ds_sat() -> (s: Cpu)
    ensures
        sel_ds_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn sel_ds(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u16)
    requires
        sel_ds_req(old(h)@),
    ensures
        sel_ds_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86::segmentation::fs level=derived name=sel_fs
// 使用: src/arch/x86/vm/vmcs.rs:222
// 作用: 读 fs 的选择子, 存入 VMCS, 供 VM 退出时恢复.
// 前提: 没有.
// 保证: 返回 fs 的选择子; 除输出寄存器外什么都不变.
pub open spec fn sel_fs_asm(s: Cpu, rd: int, v: u64, s2: Cpu) -> bool {
    &&& v & 0xffff == s.sys[SEL_FS]  // only the low 16 bits are defined
    &&& s2 == setr(s, rd, v)  // mov rd16, fs
}

pub open spec fn sel_fs_req(s: Cpu) -> bool {
    true
}

pub open spec fn sel_fs_ens(s: Cpu, ret: u16, s2: Cpu) -> bool {
    &&& ret == s.sys[SEL_FS]
    &&& same_but_r(s, s2)
}

pub proof fn sel_fs_ok(s: Cpu, rd: int, v: u64, s2: Cpu)
    requires
        sel_fs_req(s),
        is_reg(rd),
        sel_fs_asm(s, rd, v, s2),
    ensures
        sel_fs_ens(s, s2.r[rd] as u16, s2),
        only_regs(s.r, s2.r, iset![rd]),
{
    assert(v as u16 == v & 0xffff) by (bit_vector);
}

pub proof fn sel_fs_sat() -> (s: Cpu)
    ensures
        sel_fs_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn sel_fs(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u16)
    requires
        sel_fs_req(old(h)@),
    ensures
        sel_fs_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86::segmentation::gs level=derived name=sel_gs
// 使用: src/arch/x86/vm/vmcs.rs:223
// 作用: 读 gs 的选择子, 存入 VMCS, 供 VM 退出时恢复.
// 前提: 没有.
// 保证: 返回 gs 的选择子; 除输出寄存器外什么都不变.
pub open spec fn sel_gs_asm(s: Cpu, rd: int, v: u64, s2: Cpu) -> bool {
    &&& v & 0xffff == s.sys[SEL_GS]  // only the low 16 bits are defined
    &&& s2 == setr(s, rd, v)  // mov rd16, gs
}

pub open spec fn sel_gs_req(s: Cpu) -> bool {
    true
}

pub open spec fn sel_gs_ens(s: Cpu, ret: u16, s2: Cpu) -> bool {
    &&& ret == s.sys[SEL_GS]
    &&& same_but_r(s, s2)
}

pub proof fn sel_gs_ok(s: Cpu, rd: int, v: u64, s2: Cpu)
    requires
        sel_gs_req(s),
        is_reg(rd),
        sel_gs_asm(s, rd, v, s2),
    ensures
        sel_gs_ens(s, s2.r[rd] as u16, s2),
        only_regs(s.r, s2.r, iset![rd]),
{
    assert(v as u16 == v & 0xffff) by (bit_vector);
}

pub proof fn sel_gs_sat() -> (s: Cpu)
    ensures
        sel_gs_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn sel_gs(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u16)
    requires
        sel_gs_req(old(h)@),
    ensures
        sel_gs_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

/// Memory of the witness states reads as zero.
pub proof fn rd_zero(a: int, n: nat)
    ensures
        rd(cpu0().mem, a, n) == 0,
    decreases n,
{
    if n > 0 {
        rd_zero(a + 1, (n - 1) as nat);
    }
}

// @ext x86_64::instructions::tables::lgdt level=derived name=lgdt
// 使用: src/arch/x86/trap/gdt.rs:75, src/arch/x86/vm/guest_mode.rs:193
// 作用: 装入 GDT 的界限和基址.
// 前提: gdt 指向 10 字节的描述符: 2 字节界限, 8 字节基址, 基址规范. GDT 本身要一直有效, 并且各个段描述符正确.
// 保证: GDTR 的界限和基址等于内存中的 10 个字节; 其他状态不变.
// 注意: GDT 一直有效且内容正确是高阶条件, 没有写进形式前提. OSTD 的 GDT 是 CPU 局部变量, 生命周期是 static.
// 注意: 段寄存器中已有的描述符不变, 下次装入选择子时才用新表.
// 注意: VM 退出会把 GDTR 的界限设成 0xffff, 所以 vm/guest_mode.rs:193 重新装入.
pub open spec fn lgdt_asm(s: Cpu, rs: int, s2: Cpu) -> bool {
    let a = s.r[rs] as int;
    s2 == setsys(setsys(s, GDTR_LIMIT, rd(s.mem, a, 2) as u64), GDTR_BASE, rd64(s.mem, a + 2))  // lgdt [rs]
}

pub open spec fn lgdt_req(s: Cpu, gdt: u64) -> bool {
    &&& owns(s.mem, gdt as int, 10)
    &&& canonical(rd64(s.mem, gdt + 2))
}

pub open spec fn lgdt_ens(s: Cpu, gdt: u64, s2: Cpu) -> bool {
    s2 == setsys(setsys(s, GDTR_LIMIT, rd(s.mem, gdt as int, 2) as u64), GDTR_BASE, rd64(s.mem, gdt + 2))
}

pub proof fn lgdt_ok(s: Cpu, rs: int, s2: Cpu)
    requires
        lgdt_req(s, s.r[rs]),
        is_reg(rs),
        lgdt_asm(s, rs, s2),
    ensures
        lgdt_ens(s, s.r[rs], s2),
        only_regs(s.r, s2.r, iset![]),
{
}

pub proof fn lgdt_sat() -> (w: (Cpu, u64))
    ensures
        lgdt_req(w.0, w.1),
{
    rd_zero(0x1002, 8);
    (cpu0(), 0x1000)
}

#[verifier::external_body]
pub unsafe fn lgdt(gdt: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        lgdt_req(old(h)@, gdt),
    ensures
        lgdt_ens(old(h)@, gdt, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::instructions::tables::lidt level=derived name=lidt
// 使用: src/arch/x86/trap/idt.rs:71
// 作用: 装入 IDT 的界限和基址, 决定中断和异常的入口.
// 前提: idt 指向 10 字节的描述符: 2 字节界限, 8 字节基址, 基址规范. IDT 本身要一直有效, 每个用到的项都指向正确的处理代码.
// 保证: IDTR 的界限和基址等于内存中的 10 个字节; 其他状态不变.
// 注意: IDT 一直有效且各项正确是高阶条件, 没有写进形式前提.
pub open spec fn lidt_asm(s: Cpu, rs: int, s2: Cpu) -> bool {
    let a = s.r[rs] as int;
    s2 == setsys(setsys(s, IDTR_LIMIT, rd(s.mem, a, 2) as u64), IDTR_BASE, rd64(s.mem, a + 2))  // lidt [rs]
}

pub open spec fn lidt_req(s: Cpu, idt: u64) -> bool {
    &&& owns(s.mem, idt as int, 10)
    &&& canonical(rd64(s.mem, idt + 2))
}

pub open spec fn lidt_ens(s: Cpu, idt: u64, s2: Cpu) -> bool {
    s2 == setsys(setsys(s, IDTR_LIMIT, rd(s.mem, idt as int, 2) as u64), IDTR_BASE, rd64(s.mem, idt + 2))
}

pub proof fn lidt_ok(s: Cpu, rs: int, s2: Cpu)
    requires
        lidt_req(s, s.r[rs]),
        is_reg(rs),
        lidt_asm(s, rs, s2),
    ensures
        lidt_ens(s, s.r[rs], s2),
        only_regs(s.r, s2.r, iset![]),
{
}

pub proof fn lidt_sat() -> (w: (Cpu, u64))
    ensures
        lidt_req(w.0, w.1),
{
    rd_zero(0x1002, 8);
    (cpu0(), 0x1000)
}

#[verifier::external_body]
pub unsafe fn lidt(idt: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        lidt_req(old(h)@, idt),
    ensures
        lidt_ens(old(h)@, idt, final(h)@),
{
    unimplemented!()
}

pub open spec fn tss_desc(s: Cpu, sel: u16) -> int {
    s.sys[GDTR_BASE] + (sel & 0xfff8)
}

// @ext x86_64::instructions::tables::load_tss level=derived name=load_tss
// 使用: src/arch/x86/trap/gdt.rs:80
// 作用: 装入任务寄存器 TR, 使 CPU 从 TSS 中取特权级切换用的栈.
// 前提: sel 指向 GDT 中的一项 (TI 为 0, 不是空选择子), 在界限之内; 那里是一个空闲的 (类型 9), 存在的 64 位 TSS 描述符; GDT 可写.
// 保证: TR 等于 sel; 描述符的类型变成 "忙" (第 5 字节的第 1 位置 1); 其他内存和寄存器不变.
// 注意: 对同一个描述符再执行一次会 #GP, 因为它已经是 "忙". gdt.rs 的文档说重复调用只是装入相同的内容; 每次调用之前都重写了描述符, 所以成立.
// 注意: TSS 要一直有效, 里面的栈指针要正确. 这是高阶条件, 没有写进形式前提.
// 注意: 描述符高 8 字节中的保留位也必须为 0, TSS 基址要规范, 形式前提没有写.
pub open spec fn load_tss_asm(s: Cpu, rs: int, s2: Cpu) -> bool {
    let sel = s.r[rs] as u16;
    let d = tss_desc(s, sel);
    s2 == setsys(Cpu { mem: s.mem.insert(d + 5, s.mem[d + 5] | 2), ..s }, TR, sel as u64)  // ltr rs16
}

pub open spec fn load_tss_req(s: Cpu, sel: u16) -> bool {
    &&& sel & 7 == 0 && sel != 0
    &&& sel + 15 <= s.sys[GDTR_LIMIT]
    &&& owns(s.mem, tss_desc(s, sel), 16)
    &&& s.mem[tss_desc(s, sel) + 5] & 0x9f == 0x89
}

pub open spec fn load_tss_ens(s: Cpu, sel: u16, s2: Cpu) -> bool {
    &&& s2 == (Cpu { sys: s.sys.insert(TR, sel as u64), mem: s2.mem, ..s })
    &&& mem_frame(s.mem, s2.mem, tss_desc(s, sel) + 5, 1)
    &&& s2.mem[tss_desc(s, sel) + 5] & 0x9f == 0x8b
}

pub proof fn load_tss_ok(s: Cpu, rs: int, s2: Cpu)
    requires
        load_tss_req(s, s.r[rs] as u16),
        is_reg(rs),
        load_tss_asm(s, rs, s2),
    ensures
        load_tss_ens(s, s.r[rs] as u16, s2),
        only_regs(s.r, s2.r, iset![]),
{
    let d = tss_desc(s, s.r[rs] as u16);
    let b = s.mem[d + 5];
    assert((b | 2) & 0x9f == 0x8b) by (bit_vector)
        requires
            b & 0x9f == 0x89,
    ;
    assert(s.mem.dom().contains(d + 5));
    assert(s2.mem.dom() =~= s.mem.dom());
}

pub proof fn load_tss_sat() -> (w: (Cpu, u16))
    ensures
        load_tss_req(w.0, w.1),
{
    assert(0x30u16 & 7 == 0 && 0x30u16 & 0xfff8 == 0x30) by (bit_vector);
    assert(0x89u8 & 0x9f == 0x89) by (bit_vector);
    ({
        let s = setsys(cpu0(), GDTR_LIMIT, 0x3f);
        Cpu { mem: s.mem.insert(0x35, 0x89), ..s }
    }, 0x30)
}

#[verifier::external_body]
pub unsafe fn load_tss(sel: u16, Tracked(h): Tracked<&mut CpuTok>)
    requires
        load_tss_req(old(h)@, sel),
    ensures
        load_tss_ens(old(h)@, sel, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::segmentation::GS::read_base level=derived name=gs_read_base
// 使用: src/arch/x86/cpu/local.rs:9, src/arch/x86/vm/vmcs.rs:190
// 作用: 读 GS 基址. 在内核中它是本 CPU 的 CPU 局部存储的地址.
// 前提: CR4.FSGSBASE 为 1, 否则 #UD.
// 保证: 返回 GS_BASE 的值; 除输出寄存器外什么都不变.
// 注意: 任务若可能换 CPU, 返回的地址马上就会过时. 调用者要关抢占或关中断.
// 注意: 启动早期在打开 FSGSBASE 之前不能调用.
pub open spec fn gs_read_base_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setr(s, rd, s.sys[GS_BASE])  // rdgsbase rd
}

pub open spec fn gs_read_base_req(s: Cpu) -> bool {
    &&& legal(s, GS_BASE)
    &&& s.sys[CR4] & CR4_FSGSBASE != 0
}

pub open spec fn gs_read_base_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.sys[GS_BASE]
    &&& same_but_r(s, s2)
}

pub proof fn gs_read_base_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        gs_read_base_req(s),
        is_reg(rd),
        gs_read_base_asm(s, rd, s2),
    ensures
        gs_read_base_ens(s, s2.r[rd], s2),
        only_regs(s.r, s2.r, iset![rd]),
{
}

pub proof fn gs_read_base_sat() -> (s: Cpu)
    ensures
        gs_read_base_req(s),
{
    assert(0x1_0000u64 & 0x1_0000 != 0) by (bit_vector);
    setsys(cpu0(), CR4, 0x1_0000)
}

#[verifier::external_body]
pub fn gs_read_base(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        gs_read_base_req(old(h)@),
    ensures
        gs_read_base_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::registers::segmentation::FS::read_base level=derived name=fs_read_base
// 使用: src/arch/x86/vm/vmcs.rs:224
// 作用: 读 FS 基址, 存入 VMCS, 供 VM 退出时恢复.
// 前提: CR4.FSGSBASE 为 1, 否则 #UD.
// 保证: 返回 FS_BASE 的值; 除输出寄存器外什么都不变.
pub open spec fn fs_read_base_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setr(s, rd, s.sys[FS_BASE])  // rdfsbase rd
}

pub open spec fn fs_read_base_req(s: Cpu) -> bool {
    &&& legal(s, FS_BASE)
    &&& s.sys[CR4] & CR4_FSGSBASE != 0
}

pub open spec fn fs_read_base_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.sys[FS_BASE]
    &&& same_but_r(s, s2)
}

pub proof fn fs_read_base_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        fs_read_base_req(s),
        is_reg(rd),
        fs_read_base_asm(s, rd, s2),
    ensures
        fs_read_base_ens(s, s2.r[rd], s2),
        only_regs(s.r, s2.r, iset![rd]),
{
}

pub proof fn fs_read_base_sat() -> (s: Cpu)
    ensures
        fs_read_base_req(s),
{
    assert(0x1_0000u64 & 0x1_0000 != 0) by (bit_vector);
    setsys(cpu0(), CR4, 0x1_0000)
}

#[verifier::external_body]
pub fn fs_read_base(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        fs_read_base_req(old(h)@),
    ensures
        fs_read_base_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86::bits64::segmentation::rdfsbase level=derived name=rdfsbase
// 使用: src/arch/x86/cpu/context/mod.rs:130
// 作用: 读 FS 基址, 即用户态的 TLS 地址.
// 前提: CR4.FSGSBASE 为 1, 否则 #UD.
// 保证: 返回 FS_BASE 的值; 除输出寄存器外什么都不变.
pub open spec fn rdfsbase_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setr(s, rd, s.sys[FS_BASE])  // rdfsbase rd
}

pub open spec fn rdfsbase_req(s: Cpu) -> bool {
    &&& legal(s, FS_BASE)
    &&& s.sys[CR4] & CR4_FSGSBASE != 0
}

pub open spec fn rdfsbase_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.sys[FS_BASE]
    &&& same_but_r(s, s2)
}

pub proof fn rdfsbase_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        rdfsbase_req(s),
        is_reg(rd),
        rdfsbase_asm(s, rd, s2),
    ensures
        rdfsbase_ens(s, s2.r[rd], s2),
        only_regs(s.r, s2.r, iset![rd]),
{
}

pub proof fn rdfsbase_sat() -> (s: Cpu)
    ensures
        rdfsbase_req(s),
{
    assert(0x1_0000u64 & 0x1_0000 != 0) by (bit_vector);
    setsys(cpu0(), CR4, 0x1_0000)
}

#[verifier::external_body]
pub unsafe fn rdfsbase(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        rdfsbase_req(old(h)@),
    ensures
        rdfsbase_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86::bits64::segmentation::rdgsbase level=derived name=rdgsbase
// 使用: src/arch/x86/cpu/context/mod.rs:162
// 作用: 读 GS 基址. OSTD 在两次 swapgs 之间用它, 读到的是用户态的 GS 基址.
// 前提: CR4.FSGSBASE 为 1, 否则 #UD.
// 保证: 返回 GS_BASE 的值; 除输出寄存器外什么都不变.
// 注意: 见引理 gs_base_save_ok.
pub open spec fn rdgsbase_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setr(s, rd, s.sys[GS_BASE])  // rdgsbase rd
}

pub open spec fn rdgsbase_req(s: Cpu) -> bool {
    &&& legal(s, GS_BASE)
    &&& s.sys[CR4] & CR4_FSGSBASE != 0
}

pub open spec fn rdgsbase_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.sys[GS_BASE]
    &&& same_but_r(s, s2)
}

pub proof fn rdgsbase_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        rdgsbase_req(s),
        is_reg(rd),
        rdgsbase_asm(s, rd, s2),
    ensures
        rdgsbase_ens(s, s2.r[rd], s2),
        only_regs(s.r, s2.r, iset![rd]),
{
}

pub proof fn rdgsbase_sat() -> (s: Cpu)
    ensures
        rdgsbase_req(s),
{
    assert(0x1_0000u64 & 0x1_0000 != 0) by (bit_vector);
    setsys(cpu0(), CR4, 0x1_0000)
}

#[verifier::external_body]
pub unsafe fn rdgsbase(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        rdgsbase_req(old(h)@),
    ensures
        rdgsbase_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86::bits64::segmentation::wrfsbase level=derived name=wrfsbase
// 使用: src/arch/x86/cpu/context/mod.rs:136
// 作用: 写 FS 基址, 即用户态的 TLS 地址.
// 前提: CR4.FSGSBASE 为 1, 否则 #UD; base 是规范地址, 否则 #GP.
// 保证: FS_BASE 等于 base; 其他状态不变.
// 注意: FsBase::load 是安全函数, 没有检查地址是否规范, 也没有写明这个前提. 内核的 clone_tls_regs (kernel/core/src/process/clone.rs:709) 把用户给的 tls 直接传给 FsBase::new, 也没有检查, 而 arch_prctl 和 ptrace 都检查了. 所以用户程序用 CLONE_SETTLS 传一个不规范的地址, 能让内核 #GP 而 panic. 已在 QEMU 中用未修改的发布版内核和 uid 1000 的程序复现.
pub open spec fn wrfsbase_asm(s: Cpu, rs: int, s2: Cpu) -> bool {
    s2 == setsys(s, FS_BASE, s.r[rs])  // wrfsbase rs
}

pub open spec fn wrfsbase_req(s: Cpu, base: u64) -> bool {
    &&& legal(s, FS_BASE)
    &&& s.sys[CR4] & CR4_FSGSBASE != 0
    &&& canonical(base)
}

pub open spec fn wrfsbase_ens(s: Cpu, base: u64, s2: Cpu) -> bool {
    s2 == setsys(s, FS_BASE, base)
}

pub proof fn wrfsbase_ok(s: Cpu, rs: int, s2: Cpu)
    requires
        wrfsbase_req(s, s.r[rs]),
        is_reg(rs),
        wrfsbase_asm(s, rs, s2),
    ensures
        wrfsbase_ens(s, s.r[rs], s2),
        only_regs(s.r, s2.r, iset![]),
{
}

pub proof fn wrfsbase_sat() -> (w: (Cpu, u64))
    ensures
        wrfsbase_req(w.0, w.1),
{
    assert(0x1_0000u64 & 0x1_0000 != 0) by (bit_vector);
    (setsys(cpu0(), CR4, 0x1_0000), 0x1000)
}

#[verifier::external_body]
pub unsafe fn wrfsbase(base: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        wrfsbase_req(old(h)@, base),
    ensures
        wrfsbase_ens(old(h)@, base, final(h)@),
{
    unimplemented!()
}

// @ext x86::bits64::segmentation::wrgsbase level=derived name=wrgsbase
// 使用: src/arch/x86/cpu/context/mod.rs:174
// 作用: 写 GS 基址. OSTD 在两次 swapgs 之间用它, 改的是用户态的 GS 基址.
// 前提: CR4.FSGSBASE 为 1, 否则 #UD; base 是规范地址, 否则 #GP.
// 保证: GS_BASE 等于 base; 其他状态不变.
// 注意: GsBase::load 是安全函数, 没有检查地址是否规范, 也没有写明这个前提. 若在这里 #GP, GS 还是用户态的, 而异常入口按 CS 判断来自内核, 不会 swapgs, 后果更严重. 内核中 arch_prctl 和 ptrace 都先检查了.
// 注意: 见引理 gs_base_load_ok.
pub open spec fn wrgsbase_asm(s: Cpu, rs: int, s2: Cpu) -> bool {
    s2 == setsys(s, GS_BASE, s.r[rs])  // wrgsbase rs
}

pub open spec fn wrgsbase_req(s: Cpu, base: u64) -> bool {
    &&& legal(s, GS_BASE)
    &&& s.sys[CR4] & CR4_FSGSBASE != 0
    &&& canonical(base)
}

pub open spec fn wrgsbase_ens(s: Cpu, base: u64, s2: Cpu) -> bool {
    s2 == setsys(s, GS_BASE, base)
}

pub proof fn wrgsbase_ok(s: Cpu, rs: int, s2: Cpu)
    requires
        wrgsbase_req(s, s.r[rs]),
        is_reg(rs),
        wrgsbase_asm(s, rs, s2),
    ensures
        wrgsbase_ens(s, s.r[rs], s2),
        only_regs(s.r, s2.r, iset![]),
{
}

pub proof fn wrgsbase_sat() -> (w: (Cpu, u64))
    ensures
        wrgsbase_req(w.0, w.1),
{
    assert(0x1_0000u64 & 0x1_0000 != 0) by (bit_vector);
    (setsys(cpu0(), CR4, 0x1_0000), 0x1000)
}

#[verifier::external_body]
pub unsafe fn wrgsbase(base: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        wrgsbase_req(old(h)@, base),
    ensures
        wrgsbase_ens(old(h)@, base, final(h)@),
{
    unimplemented!()
}

// @ext x86::bits64::segmentation::swapgs level=derived name=swapgs
// 使用: src/arch/x86/cpu/context/mod.rs:161, src/arch/x86/cpu/context/mod.rs:163, src/arch/x86/cpu/context/mod.rs:173, src/arch/x86/cpu/context/mod.rs:175
// 作用: 交换 GS 基址和 KERNEL_GS_BASE.
// 前提: 在 ring 0 执行.
// 保证: 两个值交换; 其他状态不变.
// 注意: 第一次 swapgs 之后, 内核的 CPU 局部变量不能访问, 所以到第二次 swapgs 之前必须关中断. OSTD 用 DisabledLocalIrqGuard 保证. NMI 和机器检查挡不住.
// 注意: 两次 swapgs 合起来的效果见下面两个引理.
pub open spec fn swapgs_asm(s: Cpu, s2: Cpu) -> bool {
    s2 == setsys(setsys(s, GS_BASE, s.sys[KERNEL_GS_BASE]), KERNEL_GS_BASE, s.sys[GS_BASE])  // swapgs
}

pub open spec fn swapgs_req(s: Cpu) -> bool {
    legal(s, GS_BASE) && legal(s, KERNEL_GS_BASE)
}

pub open spec fn swapgs_ens(s: Cpu, s2: Cpu) -> bool {
    s2 == setsys(setsys(s, GS_BASE, s.sys[KERNEL_GS_BASE]), KERNEL_GS_BASE, s.sys[GS_BASE])
}

pub proof fn swapgs_ok(s: Cpu, s2: Cpu)
    requires
        swapgs_req(s),
        swapgs_asm(s, s2),
    ensures
        swapgs_ens(s, s2),
        only_regs(s.r, s2.r, iset![]),
{
}

pub proof fn swapgs_sat() -> (s: Cpu)
    ensures
        swapgs_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub unsafe fn swapgs(Tracked(h): Tracked<&mut CpuTok>)
    requires
        swapgs_req(old(h)@),
    ensures
        swapgs_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

/// `GsBase::save`: swapgs, rdgsbase, swapgs. It returns the user base and the kernel
/// still sees its CPU-local storage.
pub proof fn gs_base_save_ok(s: Cpu, a: Cpu, ret: u64, b: Cpu, s2: Cpu)
    requires
        swapgs_req(s),
        swapgs_ens(s, a),
        rdgsbase_ens(a, ret, b),
        swapgs_ens(b, s2),
    ensures
        ret == s.sys[KERNEL_GS_BASE],
        same_but_r(s, s2),
        gs_is_cpu_local_base(s) ==> gs_is_cpu_local_base(s2),
{
    assert(s2.sys =~= s.sys);
}

/// `GsBase::load`: swapgs, wrgsbase, swapgs.
pub proof fn gs_base_load_ok(s: Cpu, base: u64, a: Cpu, b: Cpu, s2: Cpu)
    requires
        swapgs_req(s),
        swapgs_ens(s, a),
        wrgsbase_ens(a, base, b),
        swapgs_ens(b, s2),
    ensures
        s2 == setsys(s, KERNEL_GS_BASE, base),
        gs_is_cpu_local_base(s) ==> gs_is_cpu_local_base(s2),
{
    assert(s2.sys =~= s.sys.insert(KERNEL_GS_BASE, base));
}

// ============================================================ port I/O
/// One port access, in program order.
pub ghost struct PortIo {
    pub write: bool,
    pub port: u16,
    pub size: nat,
    pub val: u64,
}

pub ghost struct PortCpu {
    pub c: Cpu,
    pub ports: Seq<PortIo>,
}

// @ext x86_64::structures::port::PortRead<u8>::read_from_port level=derived name=port_read_u8
// 使用: src/io/io_port/mod.rs:99, src/arch/x86/serial.rs:42, src/arch/x86/irq/chip/pic.rs:35
// 作用: 从端口读 8 位.
// 前提: port 是可以访问的端口, 并且访问它的副作用对内核是安全的.
// 保证: 返回设备给出的值; 记下一次端口读; 只有 rax 和 rdx 改变.
// 注意: "副作用安全" 是高阶条件, 没有写进形式前提. OSTD 用 IoPort 的分配器和 sensitive_io_port 宏保证敏感端口不会给出去.
// 注意: asm! 写了 nomem, 所以编译器可以把普通内存访问移过它. 设备若会 DMA, 调用者要另加屏障.
pub open spec fn port_read_u8_asm(s: PortCpu, port: u16, v: u8, s2: PortCpu) -> bool {
    let t = setr(s.c, RDX, port as u64);  // in("dx")
    let t = setr(t, RAX, (s.c.r[RAX] & !0xffu64) | v as u64);
    s2 == (PortCpu { c: t, ports: s.ports.push(PortIo { write: false, port: t.r[RDX] as u16, size: 1, val: v as u64 }) })  // in al, dx
}

pub open spec fn port_read_u8_req(s: PortCpu, port: u16) -> bool {
    true
}

pub open spec fn port_read_u8_ens(s: PortCpu, port: u16, ret: u8, s2: PortCpu) -> bool {
    &&& same_but_r(s.c, s2.c)
    &&& s2.ports == s.ports.push(PortIo { write: false, port: port, size: 1, val: ret as u64 })
}

pub proof fn port_read_u8_ok(s: PortCpu, port: u16, v: u8, s2: PortCpu)
    requires
        port_read_u8_req(s, port),
        port_read_u8_asm(s, port, v, s2),
    ensures
        port_read_u8_ens(s, port, s2.c.r[RAX] as u8, s2),
        only_regs(s.c.r, s2.c.r, iset![RAX, RDX]),
{
    let o = s.c.r[RAX];
    assert(((o & !0xffu64) | v as u64) as u8 == v) by (bit_vector);
}

pub proof fn port_read_u8_sat() -> (w: (PortCpu, u16))
    ensures
        port_read_u8_req(w.0, w.1),
{
    (PortCpu { c: cpu0(), ports: Seq::empty() }, 0x3f8)
}

#[verifier::external_body]
pub unsafe fn port_read_u8(port: u16, Tracked(h): Tracked<&mut Token<PortCpu>>) -> (ret: u8)
    requires
        port_read_u8_req(old(h)@, port),
    ensures
        port_read_u8_ens(old(h)@, port, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::structures::port::PortRead<u16>::read_from_port level=derived name=port_read_u16
// 使用: src/io/io_port/mod.rs:99
// 作用: 从端口读 16 位.
// 前提: port 是可以访问的端口, 并且访问它的副作用对内核是安全的.
// 保证: 返回设备给出的值; 记下一次端口读; 只有 rax 和 rdx 改变.
// 注意: "副作用安全" 是高阶条件, 没有写进形式前提. OSTD 用 IoPort 的分配器和 sensitive_io_port 宏保证敏感端口不会给出去.
// 注意: asm! 写了 nomem, 所以编译器可以把普通内存访问移过它. 设备若会 DMA, 调用者要另加屏障.
// 注意: OSTD 自己没有用这个宽度, 但 IoPort 是公开的泛型, 内核可以用.
pub open spec fn port_read_u16_asm(s: PortCpu, port: u16, v: u16, s2: PortCpu) -> bool {
    let t = setr(s.c, RDX, port as u64);  // in("dx")
    let t = setr(t, RAX, (s.c.r[RAX] & !0xffffu64) | v as u64);
    s2 == (PortCpu { c: t, ports: s.ports.push(PortIo { write: false, port: t.r[RDX] as u16, size: 2, val: v as u64 }) })  // in ax, dx
}

pub open spec fn port_read_u16_req(s: PortCpu, port: u16) -> bool {
    true
}

pub open spec fn port_read_u16_ens(s: PortCpu, port: u16, ret: u16, s2: PortCpu) -> bool {
    &&& same_but_r(s.c, s2.c)
    &&& s2.ports == s.ports.push(PortIo { write: false, port: port, size: 2, val: ret as u64 })
}

pub proof fn port_read_u16_ok(s: PortCpu, port: u16, v: u16, s2: PortCpu)
    requires
        port_read_u16_req(s, port),
        port_read_u16_asm(s, port, v, s2),
    ensures
        port_read_u16_ens(s, port, s2.c.r[RAX] as u16, s2),
        only_regs(s.c.r, s2.c.r, iset![RAX, RDX]),
{
    let o = s.c.r[RAX];
    assert(((o & !0xffffu64) | v as u64) as u16 == v) by (bit_vector);
}

pub proof fn port_read_u16_sat() -> (w: (PortCpu, u16))
    ensures
        port_read_u16_req(w.0, w.1),
{
    (PortCpu { c: cpu0(), ports: Seq::empty() }, 0x3f8)
}

#[verifier::external_body]
pub unsafe fn port_read_u16(port: u16, Tracked(h): Tracked<&mut Token<PortCpu>>) -> (ret: u16)
    requires
        port_read_u16_req(old(h)@, port),
    ensures
        port_read_u16_ens(old(h)@, port, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::structures::port::PortRead<u32>::read_from_port level=derived name=port_read_u32
// 使用: src/io/io_port/mod.rs:99
// 作用: 从端口读 32 位.
// 前提: port 是可以访问的端口, 并且访问它的副作用对内核是安全的.
// 保证: 返回设备给出的值; 记下一次端口读; 只有 rax 和 rdx 改变.
// 注意: "副作用安全" 是高阶条件, 没有写进形式前提. OSTD 用 IoPort 的分配器和 sensitive_io_port 宏保证敏感端口不会给出去.
// 注意: asm! 写了 nomem, 所以编译器可以把普通内存访问移过它. 设备若会 DMA, 调用者要另加屏障.
// 注意: OSTD 自己没有用这个宽度, 但 IoPort 是公开的泛型, 内核可以用.
pub open spec fn port_read_u32_asm(s: PortCpu, port: u16, v: u32, s2: PortCpu) -> bool {
    let t = setr(s.c, RDX, port as u64);  // in("dx")
    let t = setr(t, RAX, v as u64);
    s2 == (PortCpu { c: t, ports: s.ports.push(PortIo { write: false, port: t.r[RDX] as u16, size: 4, val: v as u64 }) })  // in eax, dx
}

pub open spec fn port_read_u32_req(s: PortCpu, port: u16) -> bool {
    true
}

pub open spec fn port_read_u32_ens(s: PortCpu, port: u16, ret: u32, s2: PortCpu) -> bool {
    &&& same_but_r(s.c, s2.c)
    &&& s2.ports == s.ports.push(PortIo { write: false, port: port, size: 4, val: ret as u64 })
}

pub proof fn port_read_u32_ok(s: PortCpu, port: u16, v: u32, s2: PortCpu)
    requires
        port_read_u32_req(s, port),
        port_read_u32_asm(s, port, v, s2),
    ensures
        port_read_u32_ens(s, port, s2.c.r[RAX] as u32, s2),
        only_regs(s.c.r, s2.c.r, iset![RAX, RDX]),
{
}

pub proof fn port_read_u32_sat() -> (w: (PortCpu, u16))
    ensures
        port_read_u32_req(w.0, w.1),
{
    (PortCpu { c: cpu0(), ports: Seq::empty() }, 0x3f8)
}

#[verifier::external_body]
pub unsafe fn port_read_u32(port: u16, Tracked(h): Tracked<&mut Token<PortCpu>>) -> (ret: u32)
    requires
        port_read_u32_req(old(h)@, port),
    ensures
        port_read_u32_ens(old(h)@, port, ret, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::structures::port::PortWrite<u8>::write_to_port level=derived name=port_write_u8
// 使用: src/io/io_port/mod.rs:106, src/arch/x86/serial.rs:46, src/arch/x86/irq/chip/pic.rs:28, src/arch/x86/irq/chip/pic.rs:31, src/arch/x86/irq/chip/pic.rs:47, src/arch/x86/irq/chip/pic.rs:48, src/arch/x86/irq/chip/pic.rs:52, src/arch/x86/irq/chip/pic.rs:54, src/arch/x86/irq/chip/pic.rs:57, src/arch/x86/irq/chip/pic.rs:58, src/arch/x86/irq/chip/pic.rs:61, src/arch/x86/irq/chip/pic.rs:62, src/arch/x86/irq/chip/pic.rs:65, src/arch/x86/irq/chip/pic.rs:66, src/arch/x86/timer/pit.rs:174, src/arch/x86/timer/pit.rs:182, src/arch/x86/timer/pit.rs:183
// 作用: 向端口写 8 位.
// 前提: port 是可以访问的端口, 并且访问它的副作用对内核是安全的.
// 保证: 记下一次端口写; 只有 rax 和 rdx 改变, 内存不变.
// 注意: "副作用安全" 是高阶条件, 没有写进形式前提. OSTD 用 IoPort 的分配器和 sensitive_io_port 宏保证敏感端口不会给出去.
// 注意: asm! 写了 nomem, 所以编译器可以把普通内存访问移过它. 设备若会 DMA, 调用者要另加屏障.
pub open spec fn port_write_u8_asm(s: PortCpu, port: u16, value: u8, hi: u64, s2: PortCpu) -> bool {
    let t = setr(s.c, RDX, port as u64);  // in("dx")
    let t = setr(t, RAX, (hi & !0xffu64) | value as u64);  // in("al")
    s2 == (PortCpu {
        c: t,
        ports: s.ports.push(PortIo { write: true, port: t.r[RDX] as u16, size: 1, val: t.r[RAX] & 0xff }),
    })  // out dx, al
}

pub open spec fn port_write_u8_req(s: PortCpu, port: u16, value: u8) -> bool {
    true
}

pub open spec fn port_write_u8_ens(s: PortCpu, port: u16, value: u8, s2: PortCpu) -> bool {
    &&& same_but_r(s.c, s2.c)
    &&& s2.ports == s.ports.push(PortIo { write: true, port: port, size: 1, val: value as u64 })
}

pub proof fn port_write_u8_ok(s: PortCpu, port: u16, value: u8, hi: u64, s2: PortCpu)
    requires
        port_write_u8_req(s, port, value),
        port_write_u8_asm(s, port, value, hi, s2),
    ensures
        port_write_u8_ens(s, port, value, s2),
        only_regs(s.c.r, s2.c.r, iset![RAX, RDX]),
{
    let w = value as u64;
    assert(((hi & !0xffu64) | w) & 0xff == w) by (bit_vector)
        requires
            w <= 0xff,
    ;
}

pub proof fn port_write_u8_sat() -> (w: (PortCpu, u16, u8))
    ensures
        port_write_u8_req(w.0, w.1, w.2),
{
    (PortCpu { c: cpu0(), ports: Seq::empty() }, 0x3f8, 65)
}

#[verifier::external_body]
pub unsafe fn port_write_u8(port: u16, value: u8, Tracked(h): Tracked<&mut Token<PortCpu>>)
    requires
        port_write_u8_req(old(h)@, port, value),
    ensures
        port_write_u8_ens(old(h)@, port, value, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::structures::port::PortWrite<u16>::write_to_port level=derived name=port_write_u16
// 使用: src/io/io_port/mod.rs:106
// 作用: 向端口写 16 位.
// 前提: port 是可以访问的端口, 并且访问它的副作用对内核是安全的.
// 保证: 记下一次端口写; 只有 rax 和 rdx 改变, 内存不变.
// 注意: "副作用安全" 是高阶条件, 没有写进形式前提. OSTD 用 IoPort 的分配器和 sensitive_io_port 宏保证敏感端口不会给出去.
// 注意: asm! 写了 nomem, 所以编译器可以把普通内存访问移过它. 设备若会 DMA, 调用者要另加屏障.
// 注意: OSTD 自己没有用这个宽度, 但 IoPort 是公开的泛型, 内核可以用.
pub open spec fn port_write_u16_asm(s: PortCpu, port: u16, value: u16, hi: u64, s2: PortCpu) -> bool {
    let t = setr(s.c, RDX, port as u64);  // in("dx")
    let t = setr(t, RAX, (hi & !0xffffu64) | value as u64);  // in("ax")
    s2 == (PortCpu {
        c: t,
        ports: s.ports.push(PortIo { write: true, port: t.r[RDX] as u16, size: 2, val: t.r[RAX] & 0xffff }),
    })  // out dx, ax
}

pub open spec fn port_write_u16_req(s: PortCpu, port: u16, value: u16) -> bool {
    true
}

pub open spec fn port_write_u16_ens(s: PortCpu, port: u16, value: u16, s2: PortCpu) -> bool {
    &&& same_but_r(s.c, s2.c)
    &&& s2.ports == s.ports.push(PortIo { write: true, port: port, size: 2, val: value as u64 })
}

pub proof fn port_write_u16_ok(s: PortCpu, port: u16, value: u16, hi: u64, s2: PortCpu)
    requires
        port_write_u16_req(s, port, value),
        port_write_u16_asm(s, port, value, hi, s2),
    ensures
        port_write_u16_ens(s, port, value, s2),
        only_regs(s.c.r, s2.c.r, iset![RAX, RDX]),
{
    let w = value as u64;
    assert(((hi & !0xffffu64) | w) & 0xffff == w) by (bit_vector)
        requires
            w <= 0xffff,
    ;
}

pub proof fn port_write_u16_sat() -> (w: (PortCpu, u16, u16))
    ensures
        port_write_u16_req(w.0, w.1, w.2),
{
    (PortCpu { c: cpu0(), ports: Seq::empty() }, 0x3f8, 65)
}

#[verifier::external_body]
pub unsafe fn port_write_u16(port: u16, value: u16, Tracked(h): Tracked<&mut Token<PortCpu>>)
    requires
        port_write_u16_req(old(h)@, port, value),
    ensures
        port_write_u16_ens(old(h)@, port, value, final(h)@),
{
    unimplemented!()
}

// @ext x86_64::structures::port::PortWrite<u32>::write_to_port level=derived name=port_write_u32
// 使用: src/io/io_port/mod.rs:106, src/arch/x86/power.rs:31
// 作用: 向端口写 32 位.
// 前提: port 是可以访问的端口, 并且访问它的副作用对内核是安全的.
// 保证: 记下一次端口写; 只有 rax 和 rdx 改变, 内存不变.
// 注意: "副作用安全" 是高阶条件, 没有写进形式前提. OSTD 用 IoPort 的分配器和 sensitive_io_port 宏保证敏感端口不会给出去.
// 注意: asm! 写了 nomem, 所以编译器可以把普通内存访问移过它. 设备若会 DMA, 调用者要另加屏障.
pub open spec fn port_write_u32_asm(s: PortCpu, port: u16, value: u32, s2: PortCpu) -> bool {
    let t = setr(s.c, RDX, port as u64);  // in("dx")
    let t = setr(t, RAX, value as u64);  // in("eax")
    s2 == (PortCpu {
        c: t,
        ports: s.ports.push(PortIo { write: true, port: t.r[RDX] as u16, size: 4, val: t.r[RAX] & 0xffff_ffff }),
    })  // out dx, eax
}

pub open spec fn port_write_u32_req(s: PortCpu, port: u16, value: u32) -> bool {
    true
}

pub open spec fn port_write_u32_ens(s: PortCpu, port: u16, value: u32, s2: PortCpu) -> bool {
    &&& same_but_r(s.c, s2.c)
    &&& s2.ports == s.ports.push(PortIo { write: true, port: port, size: 4, val: value as u64 })
}

pub proof fn port_write_u32_ok(s: PortCpu, port: u16, value: u32, s2: PortCpu)
    requires
        port_write_u32_req(s, port, value),
        port_write_u32_asm(s, port, value, s2),
    ensures
        port_write_u32_ens(s, port, value, s2),
        only_regs(s.c.r, s2.c.r, iset![RAX, RDX]),
{
    let w = value as u64;
    assert(w & 0xffff_ffff == w) by (bit_vector)
        requires
            w <= 0xffff_ffff,
    ;
}

pub proof fn port_write_u32_sat() -> (w: (PortCpu, u16, u32))
    ensures
        port_write_u32_req(w.0, w.1, w.2),
{
    (PortCpu { c: cpu0(), ports: Seq::empty() }, 0x3f8, 65)
}

#[verifier::external_body]
pub unsafe fn port_write_u32(port: u16, value: u32, Tracked(h): Tracked<&mut Token<PortCpu>>)
    requires
        port_write_u32_req(old(h)@, port, value),
    ensures
        port_write_u32_ens(old(h)@, port, value, final(h)@),
{
    unimplemented!()
}

// @ext uart_16550::backend::PioBackend::read level=derived name=pio_read
// 使用: libs/linux-bzimage/setup/src/console.rs:7
// 作用: 从端口读 8 位.
// 前提: offset 小于 8, 端口号不溢出 (否则 panic); port 是可以访问的端口, 并且访问它的副作用对内核是安全的.
// 保证: 返回设备给出的值; 记下一次端口读; 只有 rax 和 rdx 改变.
// 注意: 端口由 PioBackend 的构造函数的调用者保证.
// 注意: 只在 bzImage 的启动程序中用, 通过 Uart16550Tty 间接调用.
pub open spec fn pio_read_asm(s: PortCpu, base: u16, offset: u8, v: u8, s2: PortCpu) -> bool {
    let t = setr(s.c, RDX, (base + offset) as u16 as u64);  // in("dx")
    let t = setr(t, RAX, (s.c.r[RAX] & !0xffu64) | v as u64);
    s2 == (PortCpu { c: t, ports: s.ports.push(PortIo { write: false, port: t.r[RDX] as u16, size: 1, val: v as u64 }) })  // in al, dx
}

pub open spec fn pio_read_req(s: PortCpu, base: u16, offset: u8) -> bool {
    offset < 8 && base + offset <= 0xffff
}

pub open spec fn pio_read_ens(s: PortCpu, base: u16, offset: u8, ret: u8, s2: PortCpu) -> bool {
    &&& same_but_r(s.c, s2.c)
    &&& s2.ports == s.ports.push(PortIo { write: false, port: (base + offset) as u16, size: 1, val: ret as u64 })
}

pub proof fn pio_read_ok(s: PortCpu, base: u16, offset: u8, v: u8, s2: PortCpu)
    requires
        pio_read_req(s, base, offset),
        pio_read_asm(s, base, offset, v, s2),
    ensures
        pio_read_ens(s, base, offset, s2.c.r[RAX] as u8, s2),
        only_regs(s.c.r, s2.c.r, iset![RAX, RDX]),
{
    let o = s.c.r[RAX];
    assert(((o & !0xffu64) | v as u64) as u8 == v) by (bit_vector);
}

pub proof fn pio_read_sat() -> (w: (PortCpu, u16, u8))
    ensures
        pio_read_req(w.0, w.1, w.2),
{
    (PortCpu { c: cpu0(), ports: Seq::empty() }, 0x3f8, 5)
}

#[verifier::external_body]
pub unsafe fn pio_read(base: u16, offset: u8, Tracked(h): Tracked<&mut Token<PortCpu>>) -> (ret: u8)
    requires
        pio_read_req(old(h)@, base, offset),
    ensures
        pio_read_ens(old(h)@, base, offset, ret, final(h)@),
{
    unimplemented!()
}

// @ext uart_16550::backend::PioBackend::write level=derived name=pio_write
// 使用: libs/linux-bzimage/setup/src/console.rs:7
// 作用: 向端口写 8 位.
// 前提: offset 小于 8, 端口号不溢出 (否则 panic); port 是可以访问的端口, 并且访问它的副作用对内核是安全的.
// 保证: 记下一次端口写; 只有 rax 和 rdx 改变, 内存不变.
// 注意: 端口由 PioBackend 的构造函数的调用者保证.
// 注意: 只在 bzImage 的启动程序中用, 通过 Uart16550Tty 间接调用.
pub open spec fn pio_write_asm(s: PortCpu, base: u16, offset: u8, value: u8, hi: u64, s2: PortCpu) -> bool {
    let t = setr(s.c, RDX, (base + offset) as u16 as u64);  // in("dx")
    let t = setr(t, RAX, (hi & !0xffu64) | value as u64);  // in("al")
    s2 == (PortCpu {
        c: t,
        ports: s.ports.push(PortIo { write: true, port: t.r[RDX] as u16, size: 1, val: t.r[RAX] & 0xff }),
    })  // out dx, al
}

pub open spec fn pio_write_req(s: PortCpu, base: u16, offset: u8, value: u8) -> bool {
    offset < 8 && base + offset <= 0xffff
}

pub open spec fn pio_write_ens(s: PortCpu, base: u16, offset: u8, value: u8, s2: PortCpu) -> bool {
    &&& same_but_r(s.c, s2.c)
    &&& s2.ports == s.ports.push(PortIo { write: true, port: (base + offset) as u16, size: 1, val: value as u64 })
}

pub proof fn pio_write_ok(s: PortCpu, base: u16, offset: u8, value: u8, hi: u64, s2: PortCpu)
    requires
        pio_write_req(s, base, offset, value),
        pio_write_asm(s, base, offset, value, hi, s2),
    ensures
        pio_write_ens(s, base, offset, value, s2),
        only_regs(s.c.r, s2.c.r, iset![RAX, RDX]),
{
    let w = value as u64;
    assert(((hi & !0xffu64) | w) & 0xff == w) by (bit_vector)
        requires
            w <= 0xff,
    ;
}

pub proof fn pio_write_sat() -> (w: (PortCpu, u16, u8, u8))
    ensures
        pio_write_req(w.0, w.1, w.2, w.3),
{
    (PortCpu { c: cpu0(), ports: Seq::empty() }, 0x3f8, 0, 65)
}

#[verifier::external_body]
pub unsafe fn pio_write(base: u16, offset: u8, value: u8, Tracked(h): Tracked<&mut Token<PortCpu>>)
    requires
        pio_write_req(old(h)@, base, offset, value),
    ensures
        pio_write_ens(old(h)@, base, offset, value, final(h)@),
{
    unimplemented!()
}

// ============================================================ CPU identification, time and random numbers
// @ext core::arch::x86_64::__cpuid_count level=derived name=cpuid_count
// 使用: src/arch/x86/cpu/cpuid.rs:29
// 作用: 执行 cpuid, 查询 CPU 的功能.
// 前提: 没有. 所有 x86-64 CPU 都有 cpuid.
// 保证: 返回四个 32 位值; rbx 恢复原值, 只有 rax, rcx, rdx 和一个临时寄存器改变.
// 注意: 返回值完全由硬件或虚拟机监视器决定, 规约对它没有保证. OSTD 先查最大叶子号再查具体叶子.
// 注意: LLVM 自己可能要用 rbx, 所以代码先把它存到临时寄存器, 再换回来.
// 注意: 有些叶子的结果随 CPU 和 XCR0 变化 (例如 APIC 号, XSAVE 区域大小), 不能到处缓存.
// 注意: cpuid 在 TDX 客户机中可能引起 #VE.
pub open spec fn cpuid_count_asm(s: Cpu, rd: int, leaf: u32, sub: u32, v: (u32, u32, u32, u32), s2: Cpu) -> bool {
    let t = setr(setr(s, RAX, leaf as u64), RCX, sub as u64);  // inout("eax"), inout("ecx")
    let t = setr(t, rd, t.r[RBX]);  // mov rd, rbx
    let t = setr(setr(setr(setr(t, RAX, v.0 as u64), RBX, v.1 as u64), RCX, v.2 as u64), RDX, v.3 as u64);  // cpuid
    s2 == setr(setr(t, rd, t.r[RBX]), RBX, t.r[rd])  // xchg rd, rbx
}

pub open spec fn cpuid_count_req(s: Cpu, leaf: u32, sub: u32) -> bool {
    true
}

pub open spec fn cpuid_count_ens(s: Cpu, leaf: u32, sub: u32, ret: (u32, u32, u32, u32), s2: Cpu) -> bool {
    &&& same_but_r(s, s2)
    &&& s2.r[RBX] == s.r[RBX]
}

pub proof fn cpuid_count_ok(s: Cpu, rd: int, leaf: u32, sub: u32, v: (u32, u32, u32, u32), s2: Cpu)
    requires
        cpuid_count_req(s, leaf, sub),
        is_reg(rd),
        rd != RAX && rd != RBX && rd != RCX && rd != RDX,
        cpuid_count_asm(s, rd, leaf, sub, v, s2),
    ensures
        cpuid_count_ens(s, leaf, sub, v, s2),
        only_regs(s.r, s2.r, iset![RAX, RCX, RDX, rd]),
        s2.r[RAX] as u32 == v.0 && s2.r[rd] as u32 == v.1 && s2.r[RCX] as u32 == v.2 && s2.r[RDX] as u32 == v.3,
{
}

pub proof fn cpuid_count_sat() -> (w: (Cpu, u32, u32))
    ensures
        cpuid_count_req(w.0, w.1, w.2),
{
    (cpu0(), 0, 0)
}

#[verifier::external_body]
pub fn cpuid_count(leaf: u32, sub: u32, Tracked(h): Tracked<&mut CpuTok>) -> (ret: (u32, u32, u32, u32))
    requires
        cpuid_count_req(old(h)@, leaf, sub),
    ensures
        cpuid_count_ens(old(h)@, leaf, sub, ret, final(h)@),
{
    unimplemented!()
}

/// A call of a Rust function: general registers and flags are the compiler's business.
pub open spec fn regs_only(s: Cpu, s2: Cpu) -> bool {
    s2 == (Cpu { r: s2.r, rflags: s2.rflags, ..s })
}

// @ext core::arch::x86_64::_rdtsc level=contract name=rdtsc
// 使用: src/arch/x86/mod.rs:151
// 作用: 读时间戳计数器.
// 前提: 没有. CR4.TSD 只限制用户态.
// 保证: 返回某个 64 位值; 控制寄存器和内存不变.
// 注意: 只有契约: 这是编译器内部函数, 由 LLVM 直接生成指令, 源码里没有可以转写的汇编. 生成的是 rdtsc.
// 注意: rdtsc 不等前面的指令完成, 所以读到的时刻不精确. 单调性和各 CPU 之间是否同步没有写进规约.
pub open spec fn rdtsc_req(s: Cpu) -> bool {
    true
}

pub open spec fn rdtsc_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    regs_only(s, s2)
}

pub proof fn rdtsc_sat() -> (s: Cpu)
    ensures
        rdtsc_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn rdtsc(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        rdtsc_req(old(h)@),
    ensures
        rdtsc_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext core::arch::x86_64::_rdrand64_step level=contract name=rdrand64_step
// 使用: src/arch/x86/mod.rs:173
// 作用: 取一个硬件随机数.
// 前提: CPU 有 RDRAND, 否则 #UD.
// 保证: 返回 0 或 1. 返回 1 时第二个值是随机数; 返回 0 时没有取到, 第二个值是 0. 控制寄存器和内存不变.
// 注意: 只有契约: 这是编译器内部函数, 由 LLVM 直接生成指令, 源码里没有可以转写的汇编. 生成的是 rdrand 和 setc 之类的指令.
// 注意: Rust 中随机数写到参数指向的变量, 这里写成第二个返回值.
// 注意: "CPU 有 RDRAND" 没有写进形式前提. 随机性由硬件保证, 规约不能表达.
pub open spec fn rdrand64_step_req(s: Cpu) -> bool {
    true
}

pub open spec fn rdrand64_step_ens(s: Cpu, ret: (i32, u64), s2: Cpu) -> bool {
    &&& ret.0 == 0 || ret.0 == 1
    &&& ret.0 == 0 ==> ret.1 == 0
    &&& regs_only(s, s2)
}

pub proof fn rdrand64_step_sat() -> (s: Cpu)
    ensures
        rdrand64_step_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub unsafe fn rdrand64_step(Tracked(h): Tracked<&mut CpuTok>) -> (ret: (i32, u64))
    requires
        rdrand64_step_req(old(h)@),
    ensures
        rdrand64_step_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ FPU state
/// Bytes `[p, p + n)`.
pub open spec fn bytes(m: Mem, p: int, n: int) -> Seq<u8> {
    Seq::new(n as nat, |i: int| m[p + i])
}

/// The FPU state after restoring the components `mask` from an area over `old`.
pub uninterp spec fn xrstor_of(area: Seq<u8>, mask: u64, old: int) -> int;

/// `old` with the components `mask` replaced by those of `new`.
pub uninterp spec fn fpu_merge(mask: u64, new: int, old: int) -> int;

pub uninterp spec fn fxrstor_of(area: Seq<u8>, old: int) -> int;

pub uninterp spec fn mxcsr_mask() -> u32;

/// XRSTOR in standard form accepts this header: XSTATE_BV within XCR0, and XCOMP_BV and
/// the reserved 16 bytes after it zero.
pub open spec fn xhdr_ok(m: Mem, p: int, xcr0: u64) -> bool {
    &&& rd64(m, p + 512) & !xcr0 == 0
    &&& xhdr_rest_ok(m, p)
}

pub open spec fn xhdr_rest_ok(m: Mem, p: int) -> bool {
    rd64(m, p + 520) == 0 && rd64(m, p + 528) == 0
}

pub open spec fn mxcsr_ok(m: Mem, p: int) -> bool {
    rd(m, p + 24, 4) as u32 & !mxcsr_mask() == 0
}

/// What the area is for: restoring it puts the saved components back.
pub open spec fn xsaved(area: Seq<u8>, mask: u64, fpu: int) -> bool {
    forall|old: int| #[trigger] xrstor_of(area, mask, old) == fpu_merge(mask, fpu, old)
}

// @ext core::arch::x86_64::_xsave64 level=contract name=xsave64
// 使用: src/arch/x86/cpu/context/mod.rs:613
// 作用: 把 mask 选中的浮点和向量状态存到 p.
// 前提: p 按 64 字节对齐, 指向足够大的内存; CR4.OSXSAVE 为 1, CR0.TS 为 0.
// 保证: 区域中存了选中的状态, 恢复它就能取回. 头部的 XSTATE_BV 不超出 XCR0. 区域之外的内存和其他寄存器不变.
// 注意: 只有契约: 这是编译器内部函数, 由 LLVM 直接生成指令, 源码里没有可以转写的汇编. 生成的是 xsave64.
// 注意: XSAVE 不写头部的 XCOMP_BV 和保留字节, 所以它们必须原来就是 0, 恢复才不会 #GP. OSTD 的区域在创建时清 0.
// 注意: 区域大小由 CPUID 的 0xD 号叶子 0 号子叶的 ebx 给出. OSTD 取的却是 1 号子叶的 ebx (cpu/cpuid.rs:102), 那是压缩格式的大小, 可能比这里写入的标准格式小. 区域实际有 4096 字节, 所以不会写出界; 但 as_bytes 按较小的长度截断, 信号帧和 clone 会漏掉末尾的状态. 只在各组件之间有空隙的 CPU 上才有差别.
// 注意: 向量寄存器的宽度和初值优化等细节都含在 xrstor_of 中, 没有展开.
pub open spec fn xsave64_req(s: Cpu, p: u64, mask: u64) -> bool {
    &&& p % 64 == 0 && p + s.sys[XSAVE_LEN] <= u64::MAX
    &&& s.sys[XSAVE_LEN] >= 576
    &&& owns(s.mem, p as int, s.sys[XSAVE_LEN] as int)
    &&& s.sys[CR4] & CR4_OSXSAVE != 0 && s.sys[CR0] & 8 == 0
}

pub open spec fn xsave64_ens(s: Cpu, p: u64, mask: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { r: s2.r, rflags: s2.rflags, mem: s2.mem, ..s })
    &&& mem_frame(s.mem, s2.mem, p as int, s.sys[XSAVE_LEN] as int)
    &&& xsaved(bytes(s2.mem, p as int, s.sys[XSAVE_LEN] as int), mask & s.sys[XCR0], s.fpu)
    &&& xhdr_rest_ok(s.mem, p as int) && rd64(s.mem, p + 512) & !s.sys[XCR0] == 0 ==> xhdr_ok(s2.mem, p as int, s.sys[XCR0])
    &&& mask & 6 != 0 ==> mxcsr_ok(s2.mem, p as int)
}

pub proof fn xsave64_sat() -> (w: (Cpu, u64, u64))
    ensures
        xsave64_req(w.0, w.1, w.2),
{
    assert(0x4_0000u64 & 0x4_0000 != 0 && 0u64 & 8 == 0) by (bit_vector);
    (setsys(setsys(cpu0(), CR4, 0x4_0000), XSAVE_LEN, 576), 0x1000, 7)
}

#[verifier::external_body]
pub unsafe fn xsave64(p: u64, mask: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        xsave64_req(old(h)@, p, mask),
    ensures
        xsave64_ens(old(h)@, p, mask, final(h)@),
{
    unimplemented!()
}

// @ext core::arch::x86_64::_xrstor64 level=contract name=xrstor64
// 使用: src/arch/x86/cpu/context/mod.rs:628
// 作用: 从 p 恢复 mask 选中的浮点和向量状态.
// 前提: p 按 64 字节对齐, 指向足够大的内存; CR4.OSXSAVE 为 1, CR0.TS 为 0; 头部合法, MXCSR 没有保留位, 否则 #GP.
// 保证: 选中的状态等于区域中的内容, 其余的不变. 内存和控制寄存器不变.
// 注意: 只有契约: 这是编译器内部函数, 由 LLVM 直接生成指令, 源码里没有可以转写的汇编. 生成的是 xrstor64.
// 注意: FpuContext::load 是安全函数, 而 as_bytes_mut, fxsave_area_mut 和 features_mut 是公开的, 可以写入不合法的 XSTATE_BV 或 MXCSR. 从用户态复制浮点状态的代码必须先检查, 否则内核 #GP. ptrace 检查了 MXCSR. rt_sigreturn (kernel/core/src/syscall/rt_sigreturn.rs:49) 把用户栈上的内容直接读进来, 没有检查, 所以用户程序改坏信号帧中的 MXCSR 或 XSTATE_BV 就能让内核 #GP 而 panic. 已在 QEMU 中用未修改的发布版内核和 uid 1000 的程序复现.
pub open spec fn xrstor64_req(s: Cpu, p: u64, mask: u64) -> bool {
    &&& p % 64 == 0 && p + s.sys[XSAVE_LEN] <= u64::MAX
    &&& s.sys[XSAVE_LEN] >= 576
    &&& owns(s.mem, p as int, s.sys[XSAVE_LEN] as int)
    &&& s.sys[CR4] & CR4_OSXSAVE != 0 && s.sys[CR0] & 8 == 0
    &&& xhdr_ok(s.mem, p as int, s.sys[XCR0])
    &&& mxcsr_ok(s.mem, p as int)
}

pub open spec fn xrstor64_ens(s: Cpu, p: u64, mask: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { r: s2.r, rflags: s2.rflags, fpu: s2.fpu, ..s })
    &&& s2.fpu == xrstor_of(bytes(s.mem, p as int, s.sys[XSAVE_LEN] as int), mask & s.sys[XCR0], s.fpu)
}

pub proof fn xrstor64_sat() -> (w: (Cpu, u64, u64))
    ensures
        xrstor64_req(w.0, w.1, w.2),
{
    assert(0x4_0000u64 & 0x4_0000 != 0 && 0u64 & 8 == 0) by (bit_vector);
    rd_zero(0x1018, 4);
    rd_zero(0x1200, 8);
    rd_zero(0x1208, 8);
    rd_zero(0x1210, 8);
    let m = mxcsr_mask();
    assert(0u32 & !m == 0 && 0u64 & !0u64 == 0) by (bit_vector);
    (setsys(setsys(cpu0(), CR4, 0x4_0000), XSAVE_LEN, 576), 0x1000, 7)
}

#[verifier::external_body]
pub unsafe fn xrstor64(p: u64, mask: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        xrstor64_req(old(h)@, p, mask),
    ensures
        xrstor64_ens(old(h)@, p, mask, final(h)@),
{
    unimplemented!()
}

/// Save, change the FPU, restore: the saved components are back, provided nobody wrote
/// to the area in between.
pub proof fn xsave_xrstor(s: Cpu, p: u64, mask: u64, a: Cpu, b: Cpu, s2: Cpu)
    requires
        xsave64_ens(s, p, mask, a),
        b.sys == s.sys,
        forall|i: int| p <= i < p + s.sys[XSAVE_LEN] ==> #[trigger] b.mem[i] == a.mem[i],
        xrstor64_ens(b, p, mask, s2),
    ensures
        s2.fpu == fpu_merge(mask & s.sys[XCR0], s.fpu, b.fpu),
{
    let n = s.sys[XSAVE_LEN] as int;
    assert(bytes(b.mem, p as int, n) =~= bytes(a.mem, p as int, n));
}

// @ext core::arch::x86_64::_fxsave64 level=contract name=fxsave64
// 使用: src/arch/x86/cpu/context/mod.rs:615
// 作用: 把 x87 和 SSE 状态存到 p. 只在 CPU 没有 XSAVE 时使用.
// 前提: p 按 16 字节对齐, 指向 512 字节; CR0.TS 和 CR0.EM 为 0.
// 保证: 区域中存了 x87 和 SSE 状态, 恢复它就能取回. 区域之外的内存和其他寄存器不变.
// 注意: 只有契约: 这是编译器内部函数, 由 LLVM 直接生成指令, 源码里没有可以转写的汇编. 生成的是 fxsave64.
// 注意: CR4.OSFXSR 为 0 时可能不存 XMM 寄存器. OSTD 启动时已打开.
pub open spec fn fxsave64_req(s: Cpu, p: u64) -> bool {
    &&& p % 16 == 0 && p + 512 <= u64::MAX
    &&& owns(s.mem, p as int, 512)
    &&& s.sys[CR0] & 0xc == 0
}

pub open spec fn fxsave64_ens(s: Cpu, p: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { r: s2.r, rflags: s2.rflags, mem: s2.mem, ..s })
    &&& mem_frame(s.mem, s2.mem, p as int, 512)
    &&& forall|old: int| #[trigger] fxrstor_of(bytes(s2.mem, p as int, 512), old) == s.fpu
    &&& mxcsr_ok(s2.mem, p as int)
}

pub proof fn fxsave64_sat() -> (w: (Cpu, u64))
    ensures
        fxsave64_req(w.0, w.1),
{
    assert(0u64 & 0xc == 0) by (bit_vector);
    (cpu0(), 0x1000)
}

#[verifier::external_body]
pub unsafe fn fxsave64(p: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        fxsave64_req(old(h)@, p),
    ensures
        fxsave64_ens(old(h)@, p, final(h)@),
{
    unimplemented!()
}

// @ext core::arch::x86_64::_fxrstor64 level=contract name=fxrstor64
// 使用: src/arch/x86/cpu/context/mod.rs:630
// 作用: 从 p 恢复 x87 和 SSE 状态. 只在 CPU 没有 XSAVE 时使用.
// 前提: p 按 16 字节对齐, 指向 512 字节; CR0.TS 和 CR0.EM 为 0; MXCSR 没有保留位, 否则 #GP.
// 保证: x87 和 SSE 状态等于区域中的内容. 内存和控制寄存器不变.
// 注意: 只有契约: 这是编译器内部函数, 由 LLVM 直接生成指令, 源码里没有可以转写的汇编. 生成的是 fxrstor64.
// 注意: MXCSR 的前提与 _xrstor64 相同, 也要由写入区域的代码保证.
pub open spec fn fxrstor64_req(s: Cpu, p: u64) -> bool {
    &&& p % 16 == 0 && p + 512 <= u64::MAX
    &&& owns(s.mem, p as int, 512)
    &&& s.sys[CR0] & 0xc == 0
    &&& mxcsr_ok(s.mem, p as int)
}

pub open spec fn fxrstor64_ens(s: Cpu, p: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { r: s2.r, rflags: s2.rflags, fpu: s2.fpu, ..s })
    &&& s2.fpu == fxrstor_of(bytes(s.mem, p as int, 512), s.fpu)
}

pub proof fn fxrstor64_sat() -> (w: (Cpu, u64))
    ensures
        fxrstor64_req(w.0, w.1),
{
    rd_zero(0x1018, 4);
    let m = mxcsr_mask();
    assert(0u64 & 0xc == 0 && 0u32 & !m == 0) by (bit_vector);
    (cpu0(), 0x1000)
}

#[verifier::external_body]
pub unsafe fn fxrstor64(p: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        fxrstor64_req(old(h)@, p),
    ensures
        fxrstor64_ens(old(h)@, p, final(h)@),
{
    unimplemented!()
}

// ============================================================ TDX guest
/// What a guest-physical 4 KiB page is to the TDX module.
pub ghost enum GpaState {
    Shared,
    /// Private, but the guest has not accepted it: an access raises #VE or kills the TD.
    Pending,
    Accepted,
}

/// What `TDG.VP.VEINFO.GET` returns.
pub struct VeInfo {
    pub exit_reason: u32,
    pub exit_qualification: u64,
    pub gla: u64,
    pub gpa: u64,
    pub instr_len: u32,
    pub instr_info: u32,
}

/// A CPU of a TD guest, with what the TDX module and the host keep for it.
pub ghost struct Td {
    pub c: Cpu,
    /// CPUID leaf 0x21 says "IntelTDX". Without it `tdcall` raises #UD.
    pub present: bool,
    pub attributes: u64,
    /// The crate's `TDX_ENABLED` and `SHARED_MASK`.
    pub enabled: bool,
    pub shared_mask: u64,
    /// By 4 KiB page number, without the shared bit.
    pub pages: IMap<int, GpaState>,
    /// Memory by guest-physical address.
    pub pmem: IMap<int, u8>,
    /// TD-scope metadata fields.
    pub meta: IMap<u64, u64>,
    /// The pending #VE information.
    pub ve: Option<VeInfo>,
    /// Bytes sent to the serial port.
    pub out: Seq<u8>,
    /// The unaccepted-memory bitmap, as the set of its marked units.
    pub bitmap: ISet<int>,
}

pub open spec fn td0() -> Td {
    Td {
        c: cpu0(),
        present: true,
        attributes: 0x1000_0000,
        enabled: true,
        shared_mask: 0x8000_0000_0000,
        pages: IMap::total(|p: int| GpaState::Pending),
        pmem: IMap::total(|a: int| 0u8),
        meta: IMap::total(|f: u64| 0u64),
        ve: None,
        out: Seq::empty(),
        bitmap: ISet::empty(),
    }
}

pub spec const TD_CTLS: u64 = 0x1110000300000017;

/// Page numbers of `[a, b)`.
pub open spec fn pages_of(a: int, b: int) -> ISet<int> {
    ISet::new(|p: int| a <= p * 4096 < b)
}

pub open spec fn others_kept(s: Td, s2: Td, set: ISet<int>) -> bool {
    &&& forall|p: int| !set.contains(p) ==> #[trigger] s2.pages[p] == s.pages[p]
    &&& forall|a: int| !set.contains(a / 4096) ==> #[trigger] s2.pmem[a] == s.pmem[a]
}

pub open spec fn accepted_zeroed(s2: Td, set: ISet<int>) -> bool {
    &&& forall|p: int| set.contains(p) ==> #[trigger] s2.pages[p] == GpaState::Accepted
    &&& forall|a: int| set.contains(a / 4096) ==> #[trigger] s2.pmem[a] == 0
}

// @ext tdx_guest::is_tdx_guest_early level=contract name=is_tdx_guest_early
// 使用: libs/linux-bzimage/setup/src/x86/amd64_efi/efi.rs:419, libs/linux-bzimage/setup/src/x86/amd64_efi/unaccepted_memory.rs:33
// 作用: 判断是否在 TDX 客户机中: 看 cpuid 0x21 号叶子的签名.
// 前提: 没有.
// 保证: 返回值等于 "是 TDX 客户机"; 其他状态不变.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 这个函数其实不用 tdcall, 只用 cpuid 和一个原子变量作缓存. cpuid 由 raw_cpuid 包装, 见 cpuid_count.
// 注意: 签名由虚拟机监视器给出, 不可信的宿主机可以在普通虚拟机中伪造它.
// 注意: 没有先查最大叶子号. 旧 CPU 上 0x21 超出范围时, Intel CPU 返回最大基本叶子的数据, 不会等于签名.
pub open spec fn is_tdx_guest_early_req(s: Td) -> bool {
    true
}

pub open spec fn is_tdx_guest_early_ens(s: Td, ret: bool, s2: Td) -> bool {
    &&& ret == s.present
    &&& s2 == (Td { c: s2.c, ..s })
    &&& regs_only(s.c, s2.c)
}

pub proof fn is_tdx_guest_early_sat() -> (s: Td)
    ensures
        is_tdx_guest_early_req(s),
{
    td0()
}

#[verifier::external_body]
pub fn is_tdx_guest_early(Tracked(h): Tracked<&mut Token<Td>>) -> (ret: bool)
    requires
        is_tdx_guest_early_req(old(h)@),
    ensures
        is_tdx_guest_early_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext tdx_guest::init_tdx level=contract name=init_tdx
// 使用: src/arch/x86/mod.rs:34
// 作用: 检查是否在 TDX 客户机中, 取得地址宽度和属性, 记下共享位的位置.
// 前提: 没有.
// 保证: 成功时返回 (gpaw, attributes), 共享位是第 gpaw - 1 位, 并标记 TDX 已启用. 失败时其他状态不变.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 不在 TDX 客户机中时一定返回错误, 不会执行 tdcall.
// 注意: gpaw 不是 48 或 52 时会 panic.
// 注意: 出错的种类在这里写成一个数.
pub open spec fn init_tdx_req(s: Td) -> bool {
    true
}

pub open spec fn init_tdx_ens(s: Td, ret: Result<(u64, u64), u64>, s2: Td) -> bool {
    &&& s2 == (Td { c: s2.c, enabled: s2.enabled, shared_mask: s2.shared_mask, ..s })
    &&& regs_only(s.c, s2.c)
    &&& !s.present ==> ret is Err
    &&& match ret {
            Ok((gpaw, attr)) => {
                &&& gpaw == 48 || gpaw == 52
                &&& attr == s.attributes
                &&& s2.enabled
                &&& !s.enabled ==> s2.shared_mask == 1u64 << ((gpaw - 1) as u64)
                &&& s.enabled ==> s2.shared_mask == s.shared_mask
            },
            Err(_) => s2.enabled == s.enabled && s2.shared_mask == s.shared_mask,
        }
}

pub proof fn init_tdx_sat() -> (s: Td)
    ensures
        init_tdx_req(s),
{
    td0()
}

#[verifier::external_body]
pub fn init_tdx(Tracked(h): Tracked<&mut Token<Td>>) -> (ret: Result<(u64, u64), u64>)
    requires
        init_tdx_req(old(h)@),
    ensures
        init_tdx_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext tdx_guest::reduce_unnecessary_ve level=contract name=reduce_unnecessary_ve
// 使用: src/arch/x86/mod.rs:36
// 作用: 请 TDX 模块少产生 #VE. 不支持时退一步, 只打开拓扑枚举.
// 前提: 在 TDX 客户机中, 否则 tdcall 会 #UD.
// 保证: 成功时, TD_CTLS 的 REDUCE_VE 或 ENUM_TOPOLOGY 为 1. 只可能改 TD_CTLS.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 元数据是整个 TD 共有的, 别的 VCPU 也能看到.
// 注意: OSTD 对结果 unwrap. TDX 模块两样都不支持时, 内核会 panic.
pub open spec fn reduce_unnecessary_ve_req(s: Td) -> bool {
    s.present
}

pub open spec fn reduce_unnecessary_ve_ens(s: Td, ret: Result<(), u64>, s2: Td) -> bool {
    &&& s2 == (Td { c: s2.c, meta: s2.meta, ..s })
    &&& regs_only(s.c, s2.c)
    &&& forall|f: u64| f != TD_CTLS ==> #[trigger] s2.meta[f] == s.meta[f]
    &&& ret is Ok ==> s2.meta[TD_CTLS] & 0xa != 0
    &&& ret is Err ==> s2.meta == s.meta
}

pub proof fn reduce_unnecessary_ve_sat() -> (s: Td)
    ensures
        reduce_unnecessary_ve_req(s),
{
    td0()
}

#[verifier::external_body]
pub fn reduce_unnecessary_ve(Tracked(h): Tracked<&mut Token<Td>>) -> (ret: Result<(), u64>)
    requires
        reduce_unnecessary_ve_req(old(h)@),
    ensures
        reduce_unnecessary_ve_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext tdx_guest::disable_sept_ve level=contract name=disable_sept_ve
// 使用: src/arch/x86/mod.rs:37
// 作用: 保证访问未接受的私有页时不会产生 #VE, 免得宿主机借此在任意位置插入异常.
// 前提: 在 TDX 客户机中; attr 是 init_tdx 返回的属性.
// 保证: 成功时, 或者属性中已经禁止, 或者 TD_CTLS 的 PENDING_VE_DISABLE 为 1, 或者是调试 TD. 只可能改 TD_CTLS.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 元数据是整个 TD 共有的, 别的 VCPU 也能看到.
// 注意: 调试 TD 中函数返回成功, 但 #VE 并没有禁止. 调试 TD 本来就没有机密性.
pub open spec fn disable_sept_ve_req(s: Td, attr: u64) -> bool {
    s.present && attr == s.attributes
}

pub open spec fn disable_sept_ve_ens(s: Td, attr: u64, ret: Result<(), u64>, s2: Td) -> bool {
    &&& s2 == (Td { c: s2.c, meta: s2.meta, ..s })
    &&& regs_only(s.c, s2.c)
    &&& forall|f: u64| f != TD_CTLS ==> #[trigger] s2.meta[f] == s.meta[f]
    &&& ret is Ok ==> attr & 0x1000_0001 != 0 || s2.meta[TD_CTLS] & 1 != 0
    &&& ret is Err ==> s2.meta == s.meta
}

pub proof fn disable_sept_ve_sat() -> (w: (Td, u64))
    ensures
        disable_sept_ve_req(w.0, w.1),
{
    (td0(), 0x1000_0000)
}

#[verifier::external_body]
pub fn disable_sept_ve(attr: u64, Tracked(h): Tracked<&mut Token<Td>>) -> (ret: Result<(), u64>)
    requires
        disable_sept_ve_req(old(h)@, attr),
    ensures
        disable_sept_ve_ens(old(h)@, attr, ret, final(h)@),
{
    unimplemented!()
}

// @ext tdx_guest::tdcall::write_td_metadata level=contract name=write_td_metadata
// 使用: src/arch/x86/mod.rs:55
// 作用: 写 TD 的一个元数据字段, 只改 mask 选中的位.
// 前提: 在 TDX 客户机中.
// 保证: 成功时返回旧值, 字段中选中的位等于 data. 失败时什么都不变.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 元数据是整个 TD 共有的, 别的 VCPU 也能看到.
// 注意: OSTD 用它打开零步攻击的通知 (NOTIFY_ENABLES 的第 0 位), 并对结果 unwrap.
pub open spec fn write_td_metadata_req(s: Td, field: u64, data: u64, mask: u64) -> bool {
    s.present
}

pub open spec fn write_td_metadata_ens(s: Td, field: u64, data: u64, mask: u64, ret: Result<u64, u64>, s2: Td) -> bool {
    &&& s2 == (Td { c: s2.c, meta: s2.meta, ..s })
    &&& regs_only(s.c, s2.c)
    &&& match ret {
            Ok(old) => old == s.meta[field] && s2.meta == s.meta.insert(field, (old & !mask) | (data & mask)),
            Err(_) => s2.meta == s.meta,
        }
}

pub proof fn write_td_metadata_sat() -> (w: (Td, u64, u64, u64))
    ensures
        write_td_metadata_req(w.0, w.1, w.2, w.3),
{
    (td0(), 0x9100_0000_0000_0010, 1, 1)
}

#[verifier::external_body]
pub fn write_td_metadata(field: u64, data: u64, mask: u64, Tracked(h): Tracked<&mut Token<Td>>) -> (ret: Result<u64, u64>)
    requires
        write_td_metadata_req(old(h)@, field, data, mask),
    ensures
        write_td_metadata_ens(old(h)@, field, data, mask, ret, final(h)@),
{
    unimplemented!()
}

// @ext tdx_guest::tdvmcall::report_fatal_error_simple level=contract name=report_fatal_error
// 使用: src/arch/x86/mod.rs:45, src/arch/x86/mod.rs:49, src/arch/x86/mod.rs:69
// 作用: 向宿主机报告致命错误, 附上一段文字, 然后不再返回.
// 前提: 在 TDX 客户机中.
// 保证: 不返回.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 请求之后循环执行 pause 并重复请求, 所以宿主机不理会时也不会返回.
// 注意: 文字不在规约里. 只会发送前 63 字节, 而且宿主机能看到.
// 注意: mod.rs:69 在取不到 TD 信息时调用, 当时已确认在 TDX 客户机中.
pub open spec fn report_fatal_error_req(s: Td) -> bool {
    s.present
}

pub open spec fn report_fatal_error_ens(s: Td, s2: Td) -> bool {
    false
}

pub proof fn report_fatal_error_sat() -> (s: Td)
    ensures
        report_fatal_error_req(s),
{
    td0()
}

#[verifier::external_body]
pub fn report_fatal_error(Tracked(h): Tracked<&mut Token<Td>>) -> !
    requires
        report_fatal_error_req(old(h)@),
    ensures
        false,
{
    unimplemented!()
}

pub open spec fn level_size(level: u64) -> int {
    if level == 0 { 0x1000 } else if level == 1 { 0x20_0000 } else { 0x4000_0000 }
}

// @ext tdx_guest::tdcall::accept_page level=contract name=accept_page
// 使用: src/arch/x86/tdx_guest.rs:62
// 作用: 接受一个待定的私有页, 内容清 0.
// 前提: 在 TDX 客户机中; level 是 0 (4 KiB), 1 (2 MiB) 或 2 (1 GiB); gpa 按该大小对齐, 不含共享位. 页上没有要保留的数据.
// 保证: 成功时, 这些页变成已接受, 内容全为 0; 其他页不变. 失败时, 范围之内没有保证.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: gpa 没有对齐时, level 会混进地址或反过来. crate 没有检查.
// 注意: "没有要保留的数据" 指 Rust 的对象和引用, 没有写进形式前提.
// 注意: 对已接受的页调用会返回错误, 内容不会清 0.
pub open spec fn accept_page_req(s: Td, level: u64, gpa: u64) -> bool {
    &&& s.present && level <= 2
    &&& gpa as int % level_size(level) == 0
    &&& gpa + level_size(level) <= s.shared_mask
}

pub open spec fn accept_page_ens(s: Td, level: u64, gpa: u64, ret: Result<(), u64>, s2: Td) -> bool {
    &&& s2 == (Td { c: s2.c, pages: s2.pages, pmem: s2.pmem, ..s })
    &&& regs_only(s.c, s2.c)
    &&& others_kept(s, s2, pages_of(gpa as int, gpa + level_size(level)))
    &&& ret is Ok ==> accepted_zeroed(s2, pages_of(gpa as int, gpa + level_size(level)))
}

pub proof fn accept_page_sat() -> (w: (Td, u64, u64))
    ensures
        accept_page_req(w.0, w.1, w.2),
{
    (td0(), 0, 0x1000)
}

#[verifier::external_body]
pub unsafe fn accept_page(level: u64, gpa: u64, Tracked(h): Tracked<&mut Token<Td>>) -> (ret: Result<(), u64>)
    requires
        accept_page_req(old(h)@, level, gpa),
    ensures
        accept_page_ens(old(h)@, level, gpa, ret, final(h)@),
{
    unimplemented!()
}

/// The address without the shared bit.
pub open spec fn plain(s: Td, gpa: u64) -> u64 {
    gpa & !s.shared_mask
}

// @ext tdx_guest::tdvmcall::map_gpa level=contract name=map_gpa
// 使用: src/arch/x86/tdx_guest.rs:116
// 作用: 请宿主机把一段物理内存变成共享的或私有的, 由 gpa 中的共享位决定.
// 前提: 在 TDX 客户机中; gpa 和 size 按 4 KiB 对齐. 这段内存没有要保留的数据, 也没有别的 CPU 在用.
// 保证: 成功时, 整段都变成共享的 (地址带共享位) 或待接受的. 失败时返回 (重试地址, 错误), 范围之内没有保证. 范围之外的页不变.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 错误是 "重试" 时, 重试地址之前的部分已经转换. 地址由宿主机给出, OSTD 检查了它在范围之内并且对齐, 重试次数有上限.
// 注意: 宿主机不可信, 可能返回成功却没有做. 之后接受页时才会发现.
// 注意: 函数在 crate 里是安全的, 但会丢掉这段内存的内容.
// 注意: 内容改变后也没有刷 TLB; TDX 模块负责.
pub open spec fn map_gpa_req(s: Td, gpa: u64, size: u64) -> bool {
    &&& s.present && s.enabled
    &&& gpa % 4096 == 0 && size % 4096 == 0
    &&& plain(s, gpa) + size <= s.shared_mask
}

pub open spec fn map_gpa_ens(s: Td, gpa: u64, size: u64, ret: Result<(), (u64, u64)>, s2: Td) -> bool {
    &&& s2 == (Td { c: s2.c, pages: s2.pages, pmem: s2.pmem, ..s })
    &&& regs_only(s.c, s2.c)
    &&& others_kept(s, s2, pages_of(plain(s, gpa) as int, plain(s, gpa) + size))
    &&& ret is Ok ==> forall|p: int| pages_of(plain(s, gpa) as int, plain(s, gpa) + size).contains(p) ==> #[trigger]
            s2.pages[p] == if gpa & s.shared_mask != 0 { GpaState::Shared } else { GpaState::Pending }
}

pub proof fn map_gpa_sat() -> (w: (Td, u64, u64))
    ensures
        map_gpa_req(w.0, w.1, w.2),
{
    assert(0x1000u64 & !0x8000_0000_0000u64 == 0x1000) by (bit_vector);
    (td0(), 0x1000, 0x1000)
}

#[verifier::external_body]
pub fn map_gpa(gpa: u64, size: u64, Tracked(h): Tracked<&mut Token<Td>>) -> (ret: Result<(), (u64, u64)>)
    requires
        map_gpa_req(old(h)@, gpa, size),
    ensures
        map_gpa_ens(old(h)@, gpa, size, ret, final(h)@),
{
    unimplemented!()
}

// @ext tdx_guest::tdcall::get_veinfo level=contract name=get_veinfo
// 使用: src/arch/x86/trap/mod.rs:166, src/arch/x86/cpu/context/tdx.rs:26
// 作用: 取出引起这次 #VE 的信息.
// 前提: 在 TDX 客户机的 #VE 处理程序中, 之前没有再发生 #VE.
// 保证: 有未取的信息时返回它, 并清掉, 之后才可以再产生 #VE. 没有时返回错误.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 取出之前若再发生会引起 #VE 的事件, TDX 模块改为注入双重故障. 所以要先取信息, 再开中断, OSTD 是这样做的.
pub open spec fn get_veinfo_req(s: Td) -> bool {
    s.present
}

pub open spec fn get_veinfo_ens(s: Td, ret: Result<VeInfo, u64>, s2: Td) -> bool {
    &&& s2 == (Td { c: s2.c, ve: s2.ve, ..s })
    &&& regs_only(s.c, s2.c)
    &&& s.ve matches Some(v) ==> ret == Ok::<VeInfo, u64>(v) && s2.ve is None
    &&& s.ve is None ==> ret is Err && s2.ve is None
}

pub proof fn get_veinfo_sat() -> (s: Td)
    ensures
        get_veinfo_req(s),
{
    td0()
}

#[verifier::external_body]
pub fn get_veinfo(Tracked(h): Tracked<&mut Token<Td>>) -> (ret: Result<VeInfo, u64>)
    requires
        get_veinfo_req(old(h)@),
    ensures
        get_veinfo_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

/// The saved registers of a trap, indexed as in x86_state.rs.
pub struct VeFrame {
    pub r: [u64; 16],
    pub rip: u64,
}

pub open spec fn ve_one_reg(f: VeFrame, f2: VeFrame, i: int) -> bool {
    ve_regs_kept(f, f2, iset![i])
}

pub open spec fn ve_regs_kept(f: VeFrame, f2: VeFrame, but: ISet<int>) -> bool {
    forall|i: int| 0 <= i < 16 && !but.contains(i) ==> #[trigger] f2.r[i] == f.r[i]
}

// @ext tdx_guest::handle_virtual_exception level=contract name=handle_ve
// 使用: src/arch/x86/trap/mod.rs:171, src/arch/x86/cpu/context/tdx.rs:32
// 作用: 代替出错的指令做它该做的事 (停机, 端口, MSR, cpuid, MMIO), 把结果写进陷入帧, 再把 rip 移到下一条指令.
// 前提: 在 TDX 客户机中; info 是 get_veinfo 刚取出的, frame 是同一次 #VE 的陷入帧. 指令访问 MMIO 时, rip 处的代码可读.
// 保证: 停机, 写 MSR 和端口输出只改 rip.
// 保证: cpuid 改 rax, rbx, rcx, rdx; 读 MSR 改 rax, rdx; 端口输入只改 rax; MMIO 最多改一个通用寄存器.
// 保证: 其他原因 (VMCALL, MWAIT, MONITOR, WBINVD, RDPMC) 陷入帧完全不变.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码是 Rust 代码加上若干次 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 最后一类原因返回时 rip 没有前进, 所以返回后会再执行同一条指令, 再次 #VE, 一直循环. 用户态能否触发, 没有核对.
// 注意: 遇到不认识的原因, 或者私有页的 EPT 违例, 函数停机, 不返回.
// 注意: MSR 读写失败时会 panic. 端口和 MMIO 的数据来自不可信的宿主机.
// 注意: 陷入帧在 Rust 中是 trait 对象, 这里写成 16 个寄存器加 rip, 顺序同 x86_state.rs.
pub open spec fn handle_ve_req(s: Td, info: VeInfo, frame: VeFrame) -> bool {
    s.present && s.enabled
}

pub open spec fn handle_ve_ens(s: Td, info: VeInfo, frame: VeFrame, ret: VeFrame, s2: Td) -> bool {
    &&& s2 == (Td { c: s2.c, out: s2.out, ..s })
    &&& regs_only(s.c, s2.c)
    &&& match info.exit_reason {
            12 | 32 => ret.r == frame.r,
            31 => ve_regs_kept(frame, ret, iset![RAX, RDX]),
            10 => ve_regs_kept(frame, ret, iset![RAX, RBX, RCX, RDX]),
            30 => ve_regs_kept(frame, ret, iset![RAX]),
            48 => exists|i: int| 0 <= i < 16 && #[trigger] ve_one_reg(frame, ret, i),
            18 | 36 | 39 | 54 | 15 => ret == frame,
            _ => false,
        }
    &&& info.exit_reason == 12 || info.exit_reason == 32 || info.exit_reason == 31 || info.exit_reason == 10 || info.exit_reason == 30 ==> ret.rip == (frame.rip + info.instr_len) as u64
}

pub proof fn handle_ve_sat() -> (w: (Td, VeInfo, VeFrame))
    ensures
        handle_ve_req(w.0, w.1, w.2),
{
    (td0(), VeInfo { exit_reason: 12, exit_qualification: 0, gla: 0, gpa: 0, instr_len: 1, instr_info: 0 }, arbitrary())
}

#[verifier::external_body]
pub fn handle_ve(info: VeInfo, frame: VeFrame, Tracked(h): Tracked<&mut Token<Td>>) -> (ret: VeFrame)
    requires
        handle_ve_req(old(h)@, info, frame),
    ensures
        handle_ve_ens(old(h)@, info, frame, ret, final(h)@),
{
    unimplemented!()
}

// @ext tdx_guest::tdvmcall::print level=contract name=tdx_print
// 使用: src/console/mod.rs:21
// 作用: 用 tdvmcall 把文字逐字节写到串口 0x3f8.
// 前提: 在 TDX 客户机中.
// 保证: 全部字节按顺序送出; 其他状态不变.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 参数在 Rust 中是格式化参数, 这里写成要输出的字节.
// 注意: 宿主机能看到输出, 不能打印机密. 某个字节失败时会 panic.
// 注意: OSTD 拿着串口的锁调用, 避免交错.
pub open spec fn tdx_print_req(s: Td, text: Seq<u8>) -> bool {
    s.present
}

pub open spec fn tdx_print_ens(s: Td, text: Seq<u8>, s2: Td) -> bool {
    &&& s2 == (Td { c: s2.c, out: s2.out, ..s })
    &&& regs_only(s.c, s2.c)
    &&& s2.out == s.out + text
}

pub proof fn tdx_print_sat() -> (w: (Td, Seq<u8>))
    ensures
        tdx_print_req(w.0, w.1),
{
    (td0(), Seq::empty())
}

#[verifier::external_body]
pub fn tdx_print(Ghost(text): Ghost<Seq<u8>>, Tracked(h): Tracked<&mut Token<Td>>)
    requires
        tdx_print_req(old(h)@, text),
    ensures
        tdx_print_ens(old(h)@, text, final(h)@),
{
    unimplemented!()
}

/// Pages of the 2 MiB units of the bitmap that overlap `[a, b)` and are marked.
pub open spec fn marked_pages(s: Td, a: int, b: int) -> ISet<int> {
    ISet::new(|p: int| s.bitmap.contains(p / 512) && (p / 512) * 0x20_0000 < b && a < (p / 512 + 1) * 0x20_0000)
}

// @ext tdx_guest::unaccepted_memory::EfiUnacceptedMemory::accept_range level=contract name=accept_range
// 使用: src/mm/frame/unaccepted.rs:78, src/mm/frame/unaccepted.rs:104, src/mm/frame/unaccepted.rs:138
// 作用: 接受与 [start, end) 重叠的, 位图中标记为未接受的单元, 然后清掉标记.
// 前提: 在 TDX 客户机中; 位图中标记的单元都是待接受的私有内存, 没有人在用; 没有别的 CPU 同时处理相同的单元.
// 保证: 成功时, 这些单元的页都已接受, 标记已清掉; 其他页和标记不变.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 单元按位图的大小 (OSTD 用 2 MiB) 取整, 所以会接受 [start, end) 之外的一部分内存.
// 注意: 这里把页号写成从 0 开始, 相当于位图的 phys_base 按单元对齐并且已经换算.
// 注意: 已被接受的页会当作成功, 内容不会清 0, 所以规约没有说内容为 0.
// 注意: 接受失败时可能已经接受了一部分, 位图没有相应地清掉. OSTD 遇到错误就 panic.
pub open spec fn accept_range_req(s: Td, start: u64, end: u64) -> bool {
    &&& s.present
    &&& forall|p: int| marked_pages(s, start as int, end as int).contains(p) ==> #[trigger] s.pages[p] == GpaState::Pending
}

pub open spec fn accept_range_ens(s: Td, start: u64, end: u64, ret: Result<(), u64>, s2: Td) -> bool {
    &&& s2 == (Td { c: s2.c, pages: s2.pages, pmem: s2.pmem, bitmap: s2.bitmap, ..s })
    &&& regs_only(s.c, s2.c)
    &&& others_kept(s, s2, marked_pages(s, start as int, end as int))
    &&& ret is Ok ==> {
            &&& forall|p: int| marked_pages(s, start as int, end as int).contains(p) ==> #[trigger] s2.pages[p] == GpaState::Accepted
            &&& forall|u: int| #[trigger]
                s2.bitmap.contains(u) <==> s.bitmap.contains(u) && !(u * 0x20_0000 < end && start < (u + 1) * 0x20_0000)
        }
}

pub proof fn accept_range_sat() -> (w: (Td, u64, u64))
    ensures
        accept_range_req(w.0, w.1, w.2),
{
    (td0(), 0, 0x20_0000)
}

#[verifier::external_body]
pub unsafe fn accept_range(start: u64, end: u64, Tracked(h): Tracked<&mut Token<Td>>) -> (ret: Result<(), u64>)
    requires
        accept_range_req(old(h)@, start, end),
    ensures
        accept_range_ens(old(h)@, start, end, ret, final(h)@),
{
    unimplemented!()
}

// @ext tdx_guest::unaccepted_memory::EfiUnacceptedMemoryBuilder::register_range level=contract name=register_range
// 使用: libs/linux-bzimage/setup/src/x86/amd64_efi/unaccepted_memory.rs:93
// 作用: 登记一段未接受的内存: 完整的单元在位图中标记, 留到以后接受; 两端不完整的部分马上接受.
// 前提: 在 TDX 客户机中; [start, end) 是待接受的私有内存, 按 4 KiB 对齐, 没有人在用.
// 保证: 成功时, 段中的每一页或者已接受, 或者所在的单元已标记. 段之外的页不变, 原有的标记保留.
// 注意: 只有契约: 作用由 TDX 模块和宿主机决定, 源码里只有装入寄存器和一条 tdcall. 没有转写装入部分. 契约按 TDX 模块规范写.
// 注意: 不到两个单元长的段会整段马上接受.
// 注意: 超出位图范围的部分也马上接受.
// 注意: 接受失败时可能已经接受了一部分, 位图没有相应地清掉. OSTD 遇到错误就 panic.
pub open spec fn register_range_req(s: Td, start: u64, end: u64) -> bool {
    &&& s.present && start % 4096 == 0 && end % 4096 == 0
    &&& forall|p: int| pages_of(start as int, end as int).contains(p) ==> #[trigger] s.pages[p] == GpaState::Pending
}

pub open spec fn register_range_ens(s: Td, start: u64, end: u64, ret: Result<(), u64>, s2: Td) -> bool {
    &&& s2 == (Td { c: s2.c, pages: s2.pages, pmem: s2.pmem, bitmap: s2.bitmap, ..s })
    &&& regs_only(s.c, s2.c)
    &&& others_kept(s, s2, pages_of(start as int, end as int))
    &&& forall|u: int| #[trigger] s.bitmap.contains(u) ==> s2.bitmap.contains(u)
    &&& ret is Ok ==> forall|p: int| pages_of(start as int, end as int).contains(p) ==> #[trigger] s2.pages[p]
            == GpaState::Accepted || s2.bitmap.contains(p / 512)
}

pub proof fn register_range_sat() -> (w: (Td, u64, u64))
    ensures
        register_range_req(w.0, w.1, w.2),
{
    (td0(), 0x1000, 0x3000)
}

#[verifier::external_body]
pub unsafe fn register_range(start: u64, end: u64, Tracked(h): Tracked<&mut Token<Td>>) -> (ret: Result<(), u64>)
    requires
        register_range_req(old(h)@, start, end),
    ensures
        register_range_ens(old(h)@, start, end, ret, final(h)@),
{
    unimplemented!()
}

} // verus!
