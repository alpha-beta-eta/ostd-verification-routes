// SPDX-License-Identifier: MPL-2.0
//! RISC-V: the operations OSTD takes from `riscv` 0.15.0, `sbi-rt` 0.0.3 and
//! `core::arch::riscv64` (nightly-2026-11-16). The format is that of README.md with
//! `@ext <path>` instead of `@site <file:line>`; `ext_check.py` enforces it.
//! `usize` is written `u64`.
use vstd::prelude::*;

use crate::common::*;
use crate::riscv::*;

verus! {

pub spec const SIE_REG: int = 0x104;  // `SIE` is the bit of sstatus
pub spec const SCAUSE: int = 0x142;
pub spec const STVAL: int = 0x143;
pub spec const TIME: int = 0xC01;

// ============================================================ interrupts
// @ext riscv::interrupt::enable level=derived name=interrupt_enable
// 使用: src/arch/riscv/irq/ops.rs:9, src/arch/riscv/irq/ops.rs:29
// 作用: 打开本 hart 的全局中断: 用 csrrs 把 sstatus.SIE 置 1.
// 前提: 在 S 态执行; 陷入入口已经装好, 并且 sscratch 为 0, 否则来了中断会当作从用户态陷入.
// 保证: sstatus.SIE 为 1, 其余位不变; 其他状态不变.
// 注意: 打开之后挂起的中断立刻可能进来, 处理程序对内存的改动不在规约里.
// 注意: crate 的 riscv::interrupt 由 s-mode 特性选到 supervisor 版本, 所以改的是 sstatus 而不是 mstatus.
// 注意: asm! 没有写 nomem, 编译器不会把内存访问移过它.
pub open spec fn interrupt_enable_asm(s: Hart, rs: int, s2: Hart) -> bool {
    let t = setx(s, rs, SIE);  // li rs, 1 << 1
    s2 == csrs(t, SSTATUS, gx(t, rs))  // csrrs x0, 0x100, rs
}

pub open spec fn interrupt_enable_req(s: Hart) -> bool {
    &&& legal(s, SSTATUS)
    &&& traps_ready(s)
}

pub open spec fn interrupt_enable_ens(s: Hart, s2: Hart) -> bool {
    &&& s2 == (Hart { x: s2.x, csr: s.csr.insert(SSTATUS, s.csr[SSTATUS] | SIE), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& keeps_sp(s, s2)
}

pub proof fn interrupt_enable_ok(s: Hart, rs: int, s2: Hart)
    requires
        interrupt_enable_req(s),
        is_reg(rs),
        interrupt_enable_asm(s, rs, s2),
    ensures
        interrupt_enable_ens(s, s2),
        only_regs(s.x, s2.x, iset![rs]),
{
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn interrupt_enable_sat() -> (s: Hart)
    ensures
        interrupt_enable_req(s),
{
    hart0()
}

#[verifier::external_body]
pub unsafe fn interrupt_enable(Tracked(h): Tracked<&mut HartTok>)
    requires
        interrupt_enable_req(old(h)@),
    ensures
        interrupt_enable_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @ext riscv::interrupt::disable level=derived name=interrupt_disable
// 使用: src/arch/riscv/irq/ops.rs:33, src/arch/riscv/irq/ops.rs:38
// 作用: 关闭本 hart 的全局中断: 用 csrrc 把 sstatus.SIE 清 0.
// 前提: 在 S 态执行.
// 保证: sstatus.SIE 为 0, 其余位不变; 其他状态不变. 一条指令完成读改写, 中间不会有中断.
// 注意: asm! 没有写 nomem, 编译器不会把内存访问移过它, 所以可以用来围住临界区.
pub open spec fn interrupt_disable_asm(s: Hart, rs: int, s2: Hart) -> bool {
    let t = setx(s, rs, SIE);  // li rs, 1 << 1
    s2 == csrc(t, SSTATUS, gx(t, rs))  // csrrc x0, 0x100, rs
}

pub open spec fn interrupt_disable_req(s: Hart) -> bool {
    legal(s, SSTATUS)
}

pub open spec fn interrupt_disable_ens(s: Hart, s2: Hart) -> bool {
    &&& s2 == (Hart { x: s2.x, csr: s.csr.insert(SSTATUS, s.csr[SSTATUS] & !SIE), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& keeps_sp(s, s2)
}

pub proof fn interrupt_disable_ok(s: Hart, rs: int, s2: Hart)
    requires
        interrupt_disable_req(s),
        is_reg(rs),
        interrupt_disable_asm(s, rs, s2),
    ensures
        interrupt_disable_ens(s, s2),
        only_regs(s.x, s2.x, iset![rs]),
{
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn interrupt_disable_sat() -> (s: Hart)
    ensures
        interrupt_disable_req(s),
{
    hart0()
}

#[verifier::external_body]
pub fn interrupt_disable(Tracked(h): Tracked<&mut HartTok>)
    requires
        interrupt_disable_req(old(h)@),
    ensures
        interrupt_disable_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

/// What the two calls do to the bit itself.
pub proof fn sie_bit(c: u64)
    ensures
        (c | SIE) & SIE != 0 && (c | SIE) & !SIE == c & !SIE,
        (c & !SIE) & SIE == 0,
{
    assert((c | 2) & 2 != 0 && (c | 2) & !2u64 == c & !2u64 && (c & !2u64) & 2 == 0) by (bit_vector);
}

// @ext riscv::register::sstatus::read level=derived name=sstatus_read
// 使用: src/arch/riscv/irq/ops.rs:45
// 作用: 读 sstatus. OSTD 只用它的 sie(), 判断中断是否打开.
// 前提: 在 S 态执行 (SSTATUS 可访问).
// 保证: 返回 SSTATUS 的值; 除输出寄存器外什么都不变.
// 注意: `.sie()` 是纯 Rust, 取第 1 位.
pub open spec fn sstatus_read_asm(s: Hart, rd: int, s2: Hart) -> bool {
    s2 == setx(s, rd, s.csr[SSTATUS])  // csrrs rd, 0x100, x0
}

pub open spec fn sstatus_read_req(s: Hart) -> bool {
    legal(s, SSTATUS)
}

pub open spec fn sstatus_read_ens(s: Hart, ret: u64, s2: Hart) -> bool {
    &&& ret == s.csr[SSTATUS]
    &&& same_but_x(s, s2)
}

pub proof fn sstatus_read_ok(s: Hart, rd: int, s2: Hart)
    requires
        sstatus_read_req(s),
        is_reg(rd),
        sstatus_read_asm(s, rd, s2),
    ensures
        sstatus_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn sstatus_read_sat() -> (s: Hart)
    ensures
        sstatus_read_req(s),
{
    hart0()
}

#[verifier::external_body]
pub fn sstatus_read(Tracked(h): Tracked<&mut HartTok>) -> (ret: u64)
    requires
        sstatus_read_req(old(h)@),
    ensures
        sstatus_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext riscv::asm::wfi level=derived name=wfi
// 使用: src/arch/riscv/irq/ops.rs:27, src/arch/riscv/irq/ops.rs:40
// 作用: 停住 hart, 直到有中断挂起.
// 前提: 在 S 态执行. mstatus.TW 为 1 时会变成非法指令, 这由 M 态固件决定.
// 保证: 返回时寄存器, CSR, 内存都和之前一样.
// 注意: 规范允许 wfi 直接返回, 所以不能依赖它真的等到了中断.
// 注意: 关中断时挂起的中断也能唤醒它, enable_local_and_halt 依赖这一点: 先 wfi 再开中断, 不会错过唤醒.
// 注意: TW 的条件没有写进形式前提.
pub open spec fn wfi_asm(s: Hart, s2: Hart) -> bool {
    s2 == s  // wfi
}

pub open spec fn wfi_req(s: Hart) -> bool {
    true
}

pub open spec fn wfi_ens(s: Hart, s2: Hart) -> bool {
    s2 == s
}

pub proof fn wfi_ok(s: Hart, s2: Hart)
    requires
        wfi_req(s),
        wfi_asm(s, s2),
    ensures
        wfi_ens(s, s2),
        only_regs(s.x, s2.x, iset![]),
{
}

pub proof fn wfi_sat() -> (s: Hart)
    ensures
        wfi_req(s),
{
    hart0()
}

#[verifier::external_body]
pub fn wfi(Tracked(h): Tracked<&mut HartTok>)
    requires
        wfi_req(old(h)@),
    ensures
        wfi_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @ext riscv::register::sie::set_ssoft level=derived name=sie_set_ssoft
// 使用: src/arch/riscv/irq/ipi.rs:37, src/arch/riscv/irq/ipi.rs:49
// 作用: 打开本 hart 的软件中断 (IPI): 把 sie 的第 1 位置 1.
// 前提: 在 S 态执行; 对应的处理程序已经登记.
// 保证: sie 的第 1 位为 1, 其余位不变; 其他状态不变.
// 注意: 只有 sstatus.SIE 也为 1 时才会真的进中断.
// 注意: "处理程序已经登记" 没有写进形式前提.
pub open spec fn sie_set_ssoft_asm(s: Hart, rs: int, s2: Hart) -> bool {
    let t = setx(s, rs, 2);  // li rs, 1 << 1
    s2 == csrs(t, SIE_REG, gx(t, rs))  // csrrs x0, 0x104, rs
}

pub open spec fn sie_set_ssoft_req(s: Hart) -> bool {
    legal(s, SIE_REG)
}

pub open spec fn sie_set_ssoft_ens(s: Hart, s2: Hart) -> bool {
    &&& s2 == (Hart { x: s2.x, csr: s.csr.insert(SIE_REG, s.csr[SIE_REG] | 2), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& keeps_sp(s, s2)
}

pub proof fn sie_set_ssoft_ok(s: Hart, rs: int, s2: Hart)
    requires
        sie_set_ssoft_req(s),
        is_reg(rs),
        sie_set_ssoft_asm(s, rs, s2),
    ensures
        sie_set_ssoft_ens(s, s2),
        only_regs(s.x, s2.x, iset![rs]),
{
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn sie_set_ssoft_sat() -> (s: Hart)
    ensures
        sie_set_ssoft_req(s),
{
    hart0()
}

#[verifier::external_body]
pub unsafe fn sie_set_ssoft(Tracked(h): Tracked<&mut HartTok>)
    requires
        sie_set_ssoft_req(old(h)@),
    ensures
        sie_set_ssoft_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @ext riscv::register::sie::set_stimer level=derived name=sie_set_stimer
// 使用: src/arch/riscv/timer/mod.rs:90
// 作用: 打开本 hart 的时钟中断: 把 sie 的第 5 位置 1.
// 前提: 在 S 态执行; 对应的处理程序已经登记.
// 保证: sie 的第 5 位为 1, 其余位不变; 其他状态不变.
// 注意: 只有 sstatus.SIE 也为 1 时才会真的进中断.
// 注意: "处理程序已经登记" 没有写进形式前提.
pub open spec fn sie_set_stimer_asm(s: Hart, rs: int, s2: Hart) -> bool {
    let t = setx(s, rs, 0x20);  // li rs, 1 << 5
    s2 == csrs(t, SIE_REG, gx(t, rs))  // csrrs x0, 0x104, rs
}

pub open spec fn sie_set_stimer_req(s: Hart) -> bool {
    legal(s, SIE_REG)
}

pub open spec fn sie_set_stimer_ens(s: Hart, s2: Hart) -> bool {
    &&& s2 == (Hart { x: s2.x, csr: s.csr.insert(SIE_REG, s.csr[SIE_REG] | 0x20), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& keeps_sp(s, s2)
}

pub proof fn sie_set_stimer_ok(s: Hart, rs: int, s2: Hart)
    requires
        sie_set_stimer_req(s),
        is_reg(rs),
        sie_set_stimer_asm(s, rs, s2),
    ensures
        sie_set_stimer_ens(s, s2),
        only_regs(s.x, s2.x, iset![rs]),
{
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn sie_set_stimer_sat() -> (s: Hart)
    ensures
        sie_set_stimer_req(s),
{
    hart0()
}

#[verifier::external_body]
pub unsafe fn sie_set_stimer(Tracked(h): Tracked<&mut HartTok>)
    requires
        sie_set_stimer_req(old(h)@),
    ensures
        sie_set_stimer_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @ext riscv::register::sie::set_sext level=derived name=sie_set_sext
// 使用: src/arch/riscv/irq/chip/mod.rs:48, src/arch/riscv/irq/chip/mod.rs:62
// 作用: 打开本 hart 的外部中断: 把 sie 的第 9 位置 1.
// 前提: 在 S 态执行; 对应的处理程序已经登记.
// 保证: sie 的第 9 位为 1, 其余位不变; 其他状态不变.
// 注意: 只有 sstatus.SIE 也为 1 时才会真的进中断.
// 注意: "处理程序已经登记" 没有写进形式前提.
pub open spec fn sie_set_sext_asm(s: Hart, rs: int, s2: Hart) -> bool {
    let t = setx(s, rs, 0x200);  // li rs, 1 << 9
    s2 == csrs(t, SIE_REG, gx(t, rs))  // csrrs x0, 0x104, rs
}

pub open spec fn sie_set_sext_req(s: Hart) -> bool {
    legal(s, SIE_REG)
}

pub open spec fn sie_set_sext_ens(s: Hart, s2: Hart) -> bool {
    &&& s2 == (Hart { x: s2.x, csr: s.csr.insert(SIE_REG, s.csr[SIE_REG] | 0x200), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& keeps_sp(s, s2)
}

pub proof fn sie_set_sext_ok(s: Hart, rs: int, s2: Hart)
    requires
        sie_set_sext_req(s),
        is_reg(rs),
        sie_set_sext_asm(s, rs, s2),
    ensures
        sie_set_sext_ens(s, s2),
        only_regs(s.x, s2.x, iset![rs]),
{
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn sie_set_sext_sat() -> (s: Hart)
    ensures
        sie_set_sext_req(s),
{
    hart0()
}

#[verifier::external_body]
pub unsafe fn sie_set_sext(Tracked(h): Tracked<&mut HartTok>)
    requires
        sie_set_sext_req(old(h)@),
    ensures
        sie_set_sext_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @ext riscv::register::sip::clear_ssoft level=derived name=sip_clear_ssoft
// 使用: src/arch/riscv/irq/mod.rs:63
// 作用: 清除本 hart 挂起的软件中断: 把 sip 的第 1 位清 0.
// 前提: 在 S 态执行.
// 保证: 指令执行后 sip 的第 1 位为 0; 除 sip 外其他状态不变.
// 注意: sip 的其他位由硬件随时改变, 规约不作保证.
// 注意: 别的 hart 可能紧接着又发来 IPI, 返回时这一位可能又是 1. 模型没有写这种情况.
// 注意: OSTD 在处理程序开始前还是之后清除, 决定会不会丢 IPI, 由调用者保证. 规约不涉及.
pub open spec fn sip_clear_ssoft_asm(s: Hart, rs: int, v: u64, s2: Hart) -> bool {
    let t = setx(s, rs, 2);  // li rs, 1 << 1
    s2 == csrw(t, SIP, v & !gx(t, rs))  // csrrc x0, 0x144, rs; sip is volatile, it held `v`
}

pub open spec fn sip_clear_ssoft_req(s: Hart) -> bool {
    legal(s, SIP)
}

pub open spec fn sip_clear_ssoft_ens(s: Hart, s2: Hart) -> bool {
    &&& s2 == (Hart { x: s2.x, csr: s.csr.insert(SIP, s2.csr[SIP]), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& keeps_sp(s, s2)
    &&& s2.csr[SIP] & 2 == 0
}

pub proof fn sip_clear_ssoft_ok(s: Hart, rs: int, v: u64, s2: Hart)
    requires
        sip_clear_ssoft_req(s),
        is_reg(rs),
        sip_clear_ssoft_asm(s, rs, v, s2),
    ensures
        sip_clear_ssoft_ens(s, s2),
        only_regs(s.x, s2.x, iset![rs]),
{
    assert((v & !2u64) & 2 == 0) by (bit_vector);
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn sip_clear_ssoft_sat() -> (s: Hart)
    ensures
        sip_clear_ssoft_req(s),
{
    hart0()
}

#[verifier::external_body]
pub unsafe fn sip_clear_ssoft(Tracked(h): Tracked<&mut HartTok>)
    requires
        sip_clear_ssoft_req(old(h)@),
    ensures
        sip_clear_ssoft_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// ============================================================ trap information and time
// @ext riscv::register::scause::read level=derived name=scause_read
// 使用: src/arch/riscv/cpu/context.rs:190, src/arch/riscv/trap/mod.rs:55, src/arch/riscv/vm/exit.rs:21
// 作用: 读 scause, 即陷入原因.
// 前提: 在 S 态执行 (SCAUSE 可访问).
// 保证: 返回 SCAUSE 的值; 除输出寄存器外什么都不变.
// 注意: 只在陷入刚发生时有意义. 处理途中若再次陷入 (包括缺页), 值会被覆盖.
// 注意: 解码 (`cause()`, `try_from`) 是纯 Rust.
pub open spec fn scause_read_asm(s: Hart, rd: int, s2: Hart) -> bool {
    s2 == setx(s, rd, s.csr[SCAUSE])  // csrrs rd, 0x142, x0
}

pub open spec fn scause_read_req(s: Hart) -> bool {
    legal(s, SCAUSE)
}

pub open spec fn scause_read_ens(s: Hart, ret: u64, s2: Hart) -> bool {
    &&& ret == s.csr[SCAUSE]
    &&& same_but_x(s, s2)
}

pub proof fn scause_read_ok(s: Hart, rd: int, s2: Hart)
    requires
        scause_read_req(s),
        is_reg(rd),
        scause_read_asm(s, rd, s2),
    ensures
        scause_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn scause_read_sat() -> (s: Hart)
    ensures
        scause_read_req(s),
{
    hart0()
}

#[verifier::external_body]
pub fn scause_read(Tracked(h): Tracked<&mut HartTok>) -> (ret: u64)
    requires
        scause_read_req(old(h)@),
    ensures
        scause_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext riscv::register::stval::read level=derived name=stval_read
// 使用: src/arch/riscv/cpu/context.rs:218, src/arch/riscv/trap/mod.rs:69, src/arch/riscv/vm/exit.rs:22
// 作用: 读 stval, 缺页时是出错的地址.
// 前提: 在 S 态执行 (STVAL 可访问).
// 保证: 返回 STVAL 的值; 除输出寄存器外什么都不变.
// 注意: 只在陷入刚发生时有意义. 处理途中若再次陷入 (包括缺页), 值会被覆盖.
// 注意: 规范允许硬件在某些例外中把它写成 0.
pub open spec fn stval_read_asm(s: Hart, rd: int, s2: Hart) -> bool {
    s2 == setx(s, rd, s.csr[STVAL])  // csrrs rd, 0x143, x0
}

pub open spec fn stval_read_req(s: Hart) -> bool {
    legal(s, STVAL)
}

pub open spec fn stval_read_ens(s: Hart, ret: u64, s2: Hart) -> bool {
    &&& ret == s.csr[STVAL]
    &&& same_but_x(s, s2)
}

pub proof fn stval_read_ok(s: Hart, rd: int, s2: Hart)
    requires
        stval_read_req(s),
        is_reg(rd),
        stval_read_asm(s, rd, s2),
    ensures
        stval_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn stval_read_sat() -> (s: Hart)
    ensures
        stval_read_req(s),
{
    hart0()
}

#[verifier::external_body]
pub fn stval_read(Tracked(h): Tracked<&mut HartTok>) -> (ret: u64)
    requires
        stval_read_req(old(h)@),
    ensures
        stval_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext riscv::register::time::read64 level=derived name=time_read64
// 使用: src/arch/riscv/mod.rs:99, src/arch/riscv/timer/mod.rs:130
// 作用: 读 64 位实时计数器 time.
// 前提: time 可访问. 这要求 M 态固件设了 mcounteren.TM.
// 保证: 返回某个 64 位值; 除输出寄存器外什么都不变.
// 注意: 值由硬件决定, 单调性没有写进规约.
// 注意: get_next_when 把它与间隔相加, 没有检查溢出.
pub open spec fn time_read64_asm(s: Hart, rd: int, v: u64, s2: Hart) -> bool {
    s2 == setx(s, rd, v)  // csrrs rd, 0xC01, x0; volatile
}

pub open spec fn time_read64_req(s: Hart) -> bool {
    legal(s, TIME)
}

pub open spec fn time_read64_ens(s: Hart, ret: u64, s2: Hart) -> bool {
    same_but_x(s, s2)
}

pub proof fn time_read64_ok(s: Hart, rd: int, v: u64, s2: Hart)
    requires
        time_read64_req(s),
        is_reg(rd),
        time_read64_asm(s, rd, v, s2),
    ensures
        time_read64_ens(s, v, s2),
        only_regs(s.x, s2.x, iset![rd]),
        s2.x[rd] == v,
{
}

pub proof fn time_read64_sat() -> (s: Hart)
    ensures
        time_read64_req(s),
{
    hart0()
}

#[verifier::external_body]
pub fn time_read64(Tracked(h): Tracked<&mut HartTok>) -> (ret: u64)
    requires
        time_read64_req(old(h)@),
    ensures
        time_read64_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ address space
/// One cached translation or, if not `leaf`, one cached pointer to a lower table.
/// It covers `[va, va + size)`.
pub ghost struct RvEnt {
    pub g: bool,
    pub asid: u64,
    pub va: int,
    pub size: int,
    pub leaf: bool,
    pub pte: u64,
}

pub ghost struct MmuHart {
    pub h: Hart,
    pub tlb: ISet<RvEnt>,
    pub hw: SatpHw,
}

pub open spec fn mmu0() -> MmuHart {
    MmuHart {
        h: hart0(),
        tlb: ISet::empty(),
        hw: SatpHw { modes: iset![0u64, 8, 9], asid_mask: 0xffff, ppn_mask: 0xfff_ffff_ffff },
    }
}

/// The entries the page tables behind this satp give. The caller has to relate
/// it to its page tables; nothing is assumed about it here.
pub uninterp spec fn walkable(satp: u64, mem: Mem) -> ISet<RvEnt>;

/// What `sfence.vma rs1, rs2` orders. It is the register *number* 0 that
/// means "all", not the value 0.
pub open spec fn sfence_hit(h: Hart, rs1: int, rs2: int, e: RvEnt) -> bool {
    &&& rs1 == 0 || (e.leaf && e.va <= gx(h, rs1) < e.va + e.size)
    &&& rs2 == 0 || (!e.g && e.asid == gx(h, rs2) & 0xffff)
}

/// `sfence.vma rs1, rs2`, after which the hart may have evicted entries and
/// cached others that the current page tables give.
pub open spec fn fenced(s: MmuHart, rs1: int, rs2: int, s2: MmuHart) -> bool {
    &&& s2.h == s.h && s2.hw == s.hw
    &&& forall|e: RvEnt| #[trigger]
        s2.tlb.contains(e) ==> (s.tlb.contains(e) && !sfence_hit(s.h, rs1, rs2, e)) || walkable(
            s.h.csr[SATP],
            s.h.mem,
        ).contains(e)
}

/// What a hart implements of satp: the supported modes, and which bits of the
/// ASID and PPN fields exist.
pub ghost struct SatpHw {
    pub modes: ISet<u64>,
    pub asid_mask: u64,
    pub ppn_mask: u64,
}

pub open spec fn satp_mode(v: u64) -> u64 {
    v >> 60
}

pub open spec fn satp_asid(v: u64) -> u64 {
    (v >> 44) & 0xffff
}

pub open spec fn satp_ppn(v: u64) -> u64 {
    v & 0xfff_ffff_ffff
}

/// satp after writing `v` over `old`. With an unsupported mode the write has no
/// effect at all; otherwise the unimplemented bits read back as zero.
pub open spec fn satp_warl(hw: SatpHw, old: u64, v: u64) -> u64 {
    if hw.modes.contains(satp_mode(v)) {
        (satp_mode(v) << 60) | ((satp_asid(v) & hw.asid_mask) << 44) | (satp_ppn(v) & hw.ppn_mask)
    } else {
        old
    }
}

pub proof fn satp_fields(hw: SatpHw, old: u64, mode: u64, asid: u64, ppn: u64)
    requires
        mode < 16 && asid <= 0xffff && ppn <= 0xfff_ffff_ffff,
        hw.modes.contains(mode),
        asid & !hw.asid_mask == 0 && ppn & !hw.ppn_mask == 0,
    ensures
        ({
            let v = satp_warl(hw, old, (mode << 60) | (asid << 44) | ppn);
            satp_mode(v) == mode && satp_asid(v) == asid && satp_ppn(v) == ppn
        }),
{
    let v = (mode << 60) | (asid << 44) | ppn;
    assert(v >> 60 == mode && (v >> 44) & 0xffff == asid && v & 0xfff_ffff_ffff == ppn) by (bit_vector)
        requires
            v == (mode << 60) | (asid << 44) | ppn,
            mode < 16 && asid <= 0xffff && ppn <= 0xfff_ffff_ffff,
    ;
    let (am, pm) = (hw.asid_mask, hw.ppn_mask);
    assert(asid & am == asid) by (bit_vector)
        requires
            asid & !am == 0,
    ;
    assert(ppn & pm == ppn) by (bit_vector)
        requires
            ppn & !pm == 0,
    ;
}

// @ext riscv::register::satp::set level=derived name=satp_set
// 使用: src/arch/riscv/mm/mod.rs:176
// 作用: 切换页表: 把模式, ASID 和根页表的页号拼成一个值, 写入 satp.
// 前提: 在 S 态执行, mstatus.TVM 为 0; asid 和 ppn 不超过字段宽度, 否则 unwrap 会 panic; 硬件支持这种模式, 并实现了 asid 和 ppn 用到的位. ppn 处要有一张有效的根页表, 它对内核代码, 栈和数据的映射与旧表相同.
// 保证: satp 的三个字段等于三个参数; 其他 CSR 和内存不变. TLB 中可能还有旧表的翻译.
// 注意: 硬件不支持这种模式时, 整个写入没有效果, 也不会报错 (规范中 satp 的规定). crate 和 OSTD 写完都没有读回检查. 引理 satp_mode_ignored 说明这时仍在用旧页表.
// 注意: TLB 没有刷新. activate_page_table 在后面执行 sfence_vma_asid, 见 activate_ok.
// 注意: 根页表有效是高阶条件, 没有写进形式前提.
pub open spec fn satp_set_asm(s: MmuHart, rs: int, mode: u64, asid: u64, ppn: u64, s2: MmuHart) -> bool {
    let t = setx(s.h, rs, (mode << 60) | (asid << 44) | ppn);  // slli, slli, or, or
    let h2 = csrw(t, SATP, satp_warl(s.hw, s.h.csr[SATP], gx(t, rs)));  // csrrw x0, 0x180, rs
    &&& s2.h == h2 && s2.hw == s.hw
    &&& forall|e: RvEnt| #[trigger]
        s2.tlb.contains(e) ==> s.tlb.contains(e) || walkable(h2.csr[SATP], h2.mem).contains(e)
}

pub open spec fn satp_set_req(s: MmuHart, mode: u64, asid: u64, ppn: u64) -> bool {
    &&& legal(s.h, SATP)
    &&& mode < 16 && asid <= 0xffff && ppn <= 0xfff_ffff_ffff
    &&& s.hw.modes.contains(mode)
    &&& asid & !s.hw.asid_mask == 0 && ppn & !s.hw.ppn_mask == 0
}

pub open spec fn satp_set_ens(s: MmuHart, mode: u64, asid: u64, ppn: u64, s2: MmuHart) -> bool {
    &&& s2.h == (Hart { x: s2.h.x, csr: s.h.csr.insert(SATP, s2.h.csr[SATP]), ..s.h })
    &&& s2.h.csr.dom() == s.h.csr.dom()
    &&& keeps_sp(s.h, s2.h)
    &&& s2.hw == s.hw
    &&& satp_mode(s2.h.csr[SATP]) == mode
    &&& satp_asid(s2.h.csr[SATP]) == asid
    &&& satp_ppn(s2.h.csr[SATP]) == ppn
    &&& forall|e: RvEnt| #[trigger]
            s2.tlb.contains(e) ==> s.tlb.contains(e) || walkable(s2.h.csr[SATP], s2.h.mem).contains(e)
}

pub proof fn satp_set_ok(s: MmuHart, rs: int, mode: u64, asid: u64, ppn: u64, s2: MmuHart)
    requires
        satp_set_req(s, mode, asid, ppn),
        is_reg(rs),
        satp_set_asm(s, rs, mode, asid, ppn, s2),
    ensures
        satp_set_ens(s, mode, asid, ppn, s2),
        only_regs(s.h.x, s2.h.x, iset![rs]),
{
    satp_fields(s.hw, s.h.csr[SATP], mode, asid, ppn);
    assert(s2.h.csr.dom() =~= s.h.csr.dom());
}

pub proof fn satp_set_sat() -> (w: (MmuHart, u64, u64, u64))
    ensures
        satp_set_req(w.0, w.1, w.2, w.3),
{
    assert(0u64 & !0xffffu64 == 0 && 0x80000u64 & !0xfff_ffff_ffffu64 == 0) by (bit_vector);
    (mmu0(), 9, 0, 0x80000)
}

#[verifier::external_body]
pub unsafe fn satp_set(mode: u64, asid: u64, ppn: u64, Tracked(h): Tracked<&mut Token<MmuHart>>)
    requires
        satp_set_req(old(h)@, mode, asid, ppn),
    ensures
        satp_set_ens(old(h)@, mode, asid, ppn, final(h)@),
{
    unimplemented!()
}

/// An unsupported mode: satp keeps the old root, and nothing reports it.
pub proof fn satp_mode_ignored(s: MmuHart, rs: int, mode: u64, asid: u64, ppn: u64, s2: MmuHart)
    requires
        is_reg(rs),
        mode < 16 && asid <= 0xffff && ppn <= 0xfff_ffff_ffff,
        !s.hw.modes.contains(mode),
        satp_set_asm(s, rs, mode, asid, ppn, s2),
    ensures
        s2.h.csr[SATP] == s.h.csr[SATP],
{
    assert(((mode << 60) | (asid << 44) | ppn) >> 60 == mode) by (bit_vector)
        requires
            mode < 16 && asid <= 0xffff && ppn <= 0xfff_ffff_ffff,
    ;
}

// @ext riscv::register::satp::read level=derived name=satp_read
// 使用: src/arch/riscv/mm/mod.rs:185
// 作用: 读 satp. OSTD 用它的 ppn() 算出当前根页表的地址.
// 前提: 在 S 态执行 (SATP 可访问).
// 保证: 返回 SATP 的值; 除输出寄存器外什么都不变.
// 注意: `.ppn()` 是纯 Rust, 取低 44 位. OSTD 再左移 12 位, 不会溢出.
pub open spec fn satp_read_asm(s: Hart, rd: int, s2: Hart) -> bool {
    s2 == setx(s, rd, s.csr[SATP])  // csrrs rd, 0x180, x0
}

pub open spec fn satp_read_req(s: Hart) -> bool {
    legal(s, SATP)
}

pub open spec fn satp_read_ens(s: Hart, ret: u64, s2: Hart) -> bool {
    &&& ret == s.csr[SATP]
    &&& same_but_x(s, s2)
}

pub proof fn satp_read_ok(s: Hart, rd: int, s2: Hart)
    requires
        satp_read_req(s),
        is_reg(rd),
        satp_read_asm(s, rd, s2),
    ensures
        satp_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn satp_read_sat() -> (s: Hart)
    ensures
        satp_read_req(s),
{
    hart0()
}

#[verifier::external_body]
pub fn satp_read(Tracked(h): Tracked<&mut HartTok>) -> (ret: u64)
    requires
        satp_read_req(old(h)@),
    ensures
        satp_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext core::arch::riscv64::sfence_vma_vaddr level=derived name=sfence_vma_vaddr
// 使用: src/arch/riscv/mm/mod.rs:91
// 作用: 使包含 vaddr 的叶子翻译失效, 不论属于哪个 ASID, 也包括全局的.
// 前提: 在 S 态执行, mstatus.TVM 为 0.
// 保证: 返回后, TLB 中包含 vaddr 的叶子翻译都是当前页表给出的. 寄存器, CSR 和内存不变.
// 注意: rs1 不是 x0 时, 规范只保证叶子页表项, 中间各级页表的缓存可以留下 (引理 nonleaf_survives). 所以释放页表页之后不能只用它. OSTD 摘下整张页表时至少覆盖 2 MiB, 超过 32 页的阈值, 会改用 sfence_vma_asid, 所以没有问题 (mm/tlb.rs:223).
// 注意: rs2 固定为 x0, 所以不看 ASID. 注释里也说明了这样做是为了全局页.
// 注意: vaddr 不是合法虚拟地址时, 指令没有效果. 这种地址不会有翻译.
// 注意: 只作用于本 hart. 其他 hart 要由 IPI 通知.
// 注意: sfence.vma 还使之前对页表的写入先于之后的翻译生效. 模型是顺序的, 没有体现这一点.
pub open spec fn sfence_vma_vaddr_asm(s: MmuHart, rs1: int, s2: MmuHart) -> bool {
    fenced(s, rs1, 0, s2)  // sfence.vma rs1, x0
}

pub open spec fn sfence_vma_vaddr_req(s: MmuHart, vaddr: u64) -> bool {
    legal(s.h, SATP)
}

pub open spec fn sfence_vma_vaddr_ens(s: MmuHart, vaddr: u64, s2: MmuHart) -> bool {
    &&& s2.h == s.h && s2.hw == s.hw
    &&& forall|e: RvEnt| #[trigger] s2.tlb.contains(e) ==> s.tlb.contains(e) || walkable(s.h.csr[SATP], s.h.mem).contains(e)
    &&& forall|e: RvEnt|
            e.leaf && e.va <= vaddr < e.va + e.size && #[trigger] s2.tlb.contains(e) ==> walkable(s.h.csr[SATP], s.h.mem).contains(e)
}

pub proof fn sfence_vma_vaddr_ok(s: MmuHart, rs1: int, s2: MmuHart)
    requires
        sfence_vma_vaddr_req(s, gx(s.h, rs1)),
        is_reg(rs1),
        sfence_vma_vaddr_asm(s, rs1, s2),
    ensures
        sfence_vma_vaddr_ens(s, gx(s.h, rs1), s2),
        only_regs(s.h.x, s2.h.x, iset![]),
{
}

pub proof fn sfence_vma_vaddr_sat() -> (w: (MmuHart, u64))
    ensures
        sfence_vma_vaddr_req(w.0, w.1),
{
    (mmu0(), 0x1000)
}

#[verifier::external_body]
pub unsafe fn sfence_vma_vaddr(vaddr: u64, Tracked(h): Tracked<&mut Token<MmuHart>>)
    requires
        sfence_vma_vaddr_req(old(h)@, vaddr),
    ensures
        sfence_vma_vaddr_ens(old(h)@, vaddr, final(h)@),
{
    unimplemented!()
}

/// A cached pointer to a page-table page may survive a flush by address.
pub proof fn nonleaf_survives(s: MmuHart, rs1: int, e: RvEnt)
    requires
        is_reg(rs1),
        s.tlb.contains(e),
        !e.leaf,
    ensures
        sfence_vma_vaddr_asm(s, rs1, MmuHart { tlb: iset![e], ..s }),
{
}

// @ext core::arch::riscv64::sfence_vma_asid level=derived name=sfence_vma_asid
// 使用: src/arch/riscv/mm/mod.rs:104
// 作用: 使某个 ASID 的所有非全局翻译失效, 包括中间各级.
// 前提: 在 S 态执行, mstatus.TVM 为 0; asid 不超过 16 位.
// 保证: 返回后, TLB 中属于这个 ASID 的非全局项都是当前页表给出的. 全局项没有保证. 寄存器, CSR 和内存不变.
// 注意: OSTD 传 0. in(reg) 不会选 x0, 所以指令中的 rs2 是一个值为 0 的寄存器, 意思是 "只刷 ASID 0", 不是 "刷全部". 若换成 x0 会多刷全局项, 不影响正确性.
// 注意: 只作用于本 hart. 其他 hart 要由 IPI 通知.
// 注意: sfence.vma 还使之前对页表的写入先于之后的翻译生效. 模型是顺序的, 没有体现这一点.
pub open spec fn sfence_vma_asid_asm(s: MmuHart, rs2: int, s2: MmuHart) -> bool {
    fenced(s, 0, rs2, s2)  // sfence.vma x0, rs2
}

pub open spec fn sfence_vma_asid_req(s: MmuHart, asid: u64) -> bool {
    legal(s.h, SATP) && asid <= 0xffff
}

pub open spec fn sfence_vma_asid_ens(s: MmuHart, asid: u64, s2: MmuHart) -> bool {
    &&& s2.h == s.h && s2.hw == s.hw
    &&& forall|e: RvEnt| #[trigger] s2.tlb.contains(e) ==> s.tlb.contains(e) || walkable(s.h.csr[SATP], s.h.mem).contains(e)
    &&& forall|e: RvEnt| !e.g && e.asid == asid && #[trigger] s2.tlb.contains(e) ==> walkable(s.h.csr[SATP], s.h.mem).contains(e)
}

pub proof fn sfence_vma_asid_ok(s: MmuHart, rs2: int, s2: MmuHart)
    requires
        sfence_vma_asid_req(s, gx(s.h, rs2)),
        is_reg(rs2),
        sfence_vma_asid_asm(s, rs2, s2),
    ensures
        sfence_vma_asid_ens(s, gx(s.h, rs2), s2),
        only_regs(s.h.x, s2.h.x, iset![]),
{
    let a = gx(s.h, rs2);
    assert(a & 0xffff == a) by (bit_vector)
        requires
            a <= 0xffff,
    ;
}

pub proof fn sfence_vma_asid_sat() -> (w: (MmuHart, u64))
    ensures
        sfence_vma_asid_req(w.0, w.1),
{
    (mmu0(), 0)
}

#[verifier::external_body]
pub unsafe fn sfence_vma_asid(asid: u64, Tracked(h): Tracked<&mut Token<MmuHart>>)
    requires
        sfence_vma_asid_req(old(h)@, asid),
    ensures
        sfence_vma_asid_ens(old(h)@, asid, final(h)@),
{
    unimplemented!()
}

/// `activate_page_table`: `satp::set` and then `sfence_vma_asid(0)`. Afterwards every
/// non-global entry of ASID 0 comes from the new table.
pub proof fn activate_ok(s: MmuHart, ppn: u64, t: MmuHart, s2: MmuHart)
    requires
        satp_set_req(s, 9, 0, ppn),
        satp_set_ens(s, 9, 0, ppn, t),
        sfence_vma_asid_req(t, 0),
        sfence_vma_asid_ens(t, 0, s2),
    ensures
        satp_ppn(s2.h.csr[SATP]) == ppn,
        s2.h.mem == s.h.mem,
        forall|e: RvEnt|
            !e.g && e.asid == 0 && #[trigger] s2.tlb.contains(e) ==> walkable(s2.h.csr[SATP], s.h.mem).contains(e),
{
}

// @ext core::arch::riscv64::sfence_vma_all level=derived name=sfence_vma_all
// 使用: src/arch/riscv/mm/mod.rs:109
// 作用: 使本 hart 的全部翻译失效, 包括全局项和中间各级.
// 前提: 在 S 态执行, mstatus.TVM 为 0.
// 保证: 返回后, TLB 中的每一项都是当前页表给出的. 寄存器, CSR 和内存不变.
// 注意: 只作用于本 hart. 其他 hart 要由 IPI 通知.
// 注意: sfence.vma 还使之前对页表的写入先于之后的翻译生效. 模型是顺序的, 没有体现这一点.
pub open spec fn sfence_vma_all_asm(s: MmuHart, s2: MmuHart) -> bool {
    fenced(s, 0, 0, s2)  // sfence.vma x0, x0
}

pub open spec fn sfence_vma_all_req(s: MmuHart) -> bool {
    legal(s.h, SATP)
}

pub open spec fn sfence_vma_all_ens(s: MmuHart, s2: MmuHart) -> bool {
    &&& s2.h == s.h && s2.hw == s.hw
    &&& forall|e: RvEnt| #[trigger] s2.tlb.contains(e) ==> s.tlb.contains(e) || walkable(s.h.csr[SATP], s.h.mem).contains(e)
    &&& forall|e: RvEnt| #[trigger] s2.tlb.contains(e) ==> walkable(s.h.csr[SATP], s.h.mem).contains(e)
}

pub proof fn sfence_vma_all_ok(s: MmuHart, s2: MmuHart)
    requires
        sfence_vma_all_req(s),
        sfence_vma_all_asm(s, s2),
    ensures
        sfence_vma_all_ens(s, s2),
        only_regs(s.h.x, s2.h.x, iset![]),
{
}

pub proof fn sfence_vma_all_sat() -> (s: MmuHart)
    ensures
        sfence_vma_all_req(s),
{
    mmu0()
}

#[verifier::external_body]
pub unsafe fn sfence_vma_all(Tracked(h): Tracked<&mut Token<MmuHart>>)
    requires
        sfence_vma_all_req(old(h)@),
    ensures
        sfence_vma_all_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// ============================================================ SBI calls
/// `SbiRet`: an error code, 0 for success, and a value.
pub struct SbiRet {
    pub error: u64,
    pub value: u64,
}

/// A hart and what it has asked the firmware for.
pub ghost struct SbiHart {
    pub h: Hart,
    pub timer: Option<u64>,
    /// `(mask, base)` of every IPI sent.
    pub ipis: Seq<(u64, u64)>,
    /// `(hart, address, opaque)` of every hart started.
    pub started: Seq<(u64, u64, u64)>,
    pub console: Seq<u8>,
}

pub open spec fn sbi0() -> SbiHart {
    SbiHart { h: hart0(), timer: None, ipis: Seq::empty(), started: Seq::empty(), console: Seq::empty() }
}

/// What an SBI call keeps: all registers but the arguments a6, a7 loaded for it
/// and the results a0, a1; all CSRs but sip; memory and the FPU. a2 is an
/// argument of the longest call used here.
pub open spec fn sbi_kept(h: Hart, h2: Hart) -> bool {
    &&& h2 == (Hart { x: h2.x, csr: h.csr.insert(SIP, h2.csr[SIP]), ..h })
    &&& only_regs(h.x, h2.x, iset![A0, A1, A2, 16int, 17int])
}

// @ext sbi_rt::set_timer level=contract name=sbi_set_timer
// 使用: src/arch/riscv/timer/mod.rs:112
// 作用: 请固件在 time 到达给定时刻时触发时钟中断. a7 = 0x54494D45 (TIME), a6 = 0.
// 前提: 没有.
// 保证: error 为 0 时, 下一次时钟中断的时刻等于参数, 旧的时刻作废. 除 sip 外 CSR 不变, 内存不变.
// 注意: 只有契约: 指令只有一条 ecall (a7 是扩展号, a6 是功能号), 作用由 M 态固件决定, 没有源码可以转写. 契约按 SBI 规范写: 除 a0 和 a1 外, 固件保持所有寄存器.
// 注意: OSTD 不看返回值. 固件若不支持 TIME 扩展, 时钟中断永远不来, 也没有任何提示.
// 注意: 写入未来的时刻会清除已挂起的时钟中断, sip 的变化没有细写.
pub open spec fn sbi_set_timer_req(s: SbiHart, stime: u64) -> bool {
    true
}

pub open spec fn sbi_set_timer_ens(s: SbiHart, stime: u64, ret: SbiRet, s2: SbiHart) -> bool {
    &&& sbi_kept(s.h, s2.h)
    &&& s2 == (SbiHart { h: s2.h, timer: s2.timer, ..s })
    &&& ret.error == 0 ==> s2.timer == Some(stime)
    &&& ret.error != 0 ==> s2.timer == s.timer
}

pub proof fn sbi_set_timer_sat() -> (w: (SbiHart, u64))
    ensures
        sbi_set_timer_req(w.0, w.1),
{
    (sbi0(), 1)
}

#[verifier::external_body]
pub fn sbi_set_timer(stime: u64, Tracked(h): Tracked<&mut Token<SbiHart>>) -> (ret: SbiRet)
    requires
        sbi_set_timer_req(old(h)@, stime),
    ensures
        sbi_set_timer_ens(old(h)@, stime, ret, final(h)@),
{
    unimplemented!()
}

// @ext sbi_rt::send_ipi level=contract name=sbi_send_ipi
// 使用: src/arch/riscv/irq/ipi.rs:61
// 作用: 请固件给一组 hart 发软件中断. a7 = 0x735049 (sPI), a6 = 0.
// 前提: base 不是全 1 (那表示所有 hart). OSTD 传的 base 是 64 的倍数.
// 保证: error 为 0 时, base + i 号 hart (i 是 mask 中的 1) 的 sip.SSIP 会被置 1. 本 hart 的内存不变.
// 注意: 只有契约: 指令只有一条 ecall (a7 是扩展号, a6 是功能号), 作用由 M 态固件决定, 没有源码可以转写. 契约按 SBI 规范写: 除 a0 和 a1 外, 固件保持所有寄存器.
// 注意: 返回时对方不一定已经收到. OSTD 检查返回值, 出错时报告失败.
// 注意: 发送之前对内存的写入要先于对方看到中断. asm! 没有 nomem, 编译器不重排; 硬件上的次序由固件写 CLINT 之前的 fence 保证, 没有核对.
pub open spec fn sbi_send_ipi_req(s: SbiHart, mask: u64, base: u64) -> bool {
    base != u64::MAX
}

pub open spec fn sbi_send_ipi_ens(s: SbiHart, mask: u64, base: u64, ret: SbiRet, s2: SbiHart) -> bool {
    &&& sbi_kept(s.h, s2.h)
    &&& s2 == (SbiHart { h: s2.h, ipis: s2.ipis, ..s })
    &&& ret.error == 0 ==> s2.ipis == s.ipis.push((mask, base))
    &&& ret.error != 0 ==> s2.ipis == s.ipis
}

pub proof fn sbi_send_ipi_sat() -> (w: (SbiHart, u64, u64))
    ensures
        sbi_send_ipi_req(w.0, w.1, w.2),
{
    (sbi0(), 1, 0)
}

#[verifier::external_body]
pub fn sbi_send_ipi(mask: u64, base: u64, Tracked(h): Tracked<&mut Token<SbiHart>>) -> (ret: SbiRet)
    requires
        sbi_send_ipi_req(old(h)@, mask, base),
    ensures
        sbi_send_ipi_ens(old(h)@, mask, base, ret, final(h)@),
{
    unimplemented!()
}

// @ext sbi_rt::hart_start level=contract name=sbi_hart_start
// 使用: src/arch/riscv/boot/smp.rs:120
// 作用: 请固件启动另一个 hart, 从给定的物理地址开始, 在 S 态执行. a7 = 0x48534D (HSM), a6 = 0.
// 前提: 地址按 2 字节对齐, 那里是启动代码的物理地址; 目标 hart 处于停止状态; 它要用的栈和页表已经写好.
// 保证: error 为 0 时, 目标 hart 会从 start 开始执行, 当时 satp 为 0, sstatus.SIE 为 0, a0 是 hart 号, a1 是 opaque.
// 注意: 只有契约: 指令只有一条 ecall (a7 是扩展号, a6 是功能号), 作用由 M 态固件决定, 没有源码可以转写. 契约按 SBI 规范写: 除 a0 和 a1 外, 固件保持所有寄存器.
// 注意: 这是跨 hart 的控制转移, "那里的代码可以安全执行" 是高阶条件, 没有写进形式前提. 被启动一侧的规约见 riscv.rs 的 ap_boot.
// 注意: 返回时目标 hart 不一定已经开始执行.
// 注意: OSTD 出错时只打印日志, 然后继续等待这个 hart 上线.
pub open spec fn sbi_hart_start_req(s: SbiHart, hart: u64, start: u64, opaque: u64) -> bool {
    start % 2 == 0
}

pub open spec fn sbi_hart_start_ens(s: SbiHart, hart: u64, start: u64, opaque: u64, ret: SbiRet, s2: SbiHart) -> bool {
    &&& sbi_kept(s.h, s2.h)
    &&& s2 == (SbiHart { h: s2.h, started: s2.started, ..s })
    &&& ret.error == 0 ==> s2.started == s.started.push((hart, start, opaque))
    &&& ret.error != 0 ==> s2.started == s.started
}

pub proof fn sbi_hart_start_sat() -> (w: (SbiHart, u64, u64, u64))
    ensures
        sbi_hart_start_req(w.0, w.1, w.2, w.3),
{
    (sbi0(), 1, 0x8020_0000, 0)
}

#[verifier::external_body]
pub unsafe fn sbi_hart_start(hart: u64, start: u64, opaque: u64, Tracked(h): Tracked<&mut Token<SbiHart>>) -> (ret: SbiRet)
    requires
        sbi_hart_start_req(old(h)@, hart, start, opaque),
    ensures
        sbi_hart_start_ens(old(h)@, hart, start, opaque, ret, final(h)@),
{
    unimplemented!()
}

// @ext sbi_rt::system_reset level=contract name=sbi_system_reset
// 使用: src/arch/riscv/power.rs:13, src/arch/riscv/power.rs:14, src/arch/riscv/power.rs:24, src/arch/riscv/power.rs:25
// 作用: 请固件关机或重启. a7 = 0x53525354 (SRST), a6 = 0.
// 前提: 没有.
// 保证: 只有失败时才返回, 所以返回时 error 不为 0, 其他状态不变.
// 注意: 只有契约: 指令只有一条 ecall (a7 是扩展号, a6 是功能号), 作用由 M 态固件决定, 没有源码可以转写. 契约按 SBI 规范写: 除 a0 和 a1 外, 固件保持所有寄存器.
// 注意: OSTD 用到的取值: 关机 0, 冷重启 1; 原因 0 (无), 1 (系统故障). 泛型参数在这里写成数.
// 注意: 函数在 crate 里是安全的.
pub open spec fn sbi_system_reset_req(s: SbiHart, kind: u32, reason: u32) -> bool {
    true
}

pub open spec fn sbi_system_reset_ens(s: SbiHart, kind: u32, reason: u32, ret: SbiRet, s2: SbiHart) -> bool {
    &&& sbi_kept(s.h, s2.h)
    &&& s2 == (SbiHart { h: s2.h, ..s })
    &&& ret.error != 0
}

pub proof fn sbi_system_reset_sat() -> (w: (SbiHart, u32, u32))
    ensures
        sbi_system_reset_req(w.0, w.1, w.2),
{
    (sbi0(), 0, 0)
}

#[verifier::external_body]
pub fn sbi_system_reset(kind: u32, reason: u32, Tracked(h): Tracked<&mut Token<SbiHart>>) -> (ret: SbiRet)
    requires
        sbi_system_reset_req(old(h)@, kind, reason),
    ensures
        sbi_system_reset_ens(old(h)@, kind, reason, ret, final(h)@),
{
    unimplemented!()
}

// @ext sbi_rt::console_write_byte level=contract name=sbi_console_write_byte
// 使用: src/arch/riscv/serial.rs:32
// 作用: 请固件向调试控制台输出一个字节. a7 = 0x4442434E (DBCN), a6 = 2.
// 前提: 没有.
// 保证: error 为 0 时输出了这个字节, 否则什么都没有输出.
// 注意: 只有契约: 指令只有一条 ecall (a7 是扩展号, a6 是功能号), 作用由 M 态固件决定, 没有源码可以转写. 契约按 SBI 规范写: 除 a0 和 a1 外, 固件保持所有寄存器.
// 注意: OSTD 不看返回值. 固件若不支持 DBCN 扩展 (SBI 2.0 之前没有), 早期日志会全部丢失.
pub open spec fn sbi_console_write_byte_req(s: SbiHart, byte: u8) -> bool {
    true
}

pub open spec fn sbi_console_write_byte_ens(s: SbiHart, byte: u8, ret: SbiRet, s2: SbiHart) -> bool {
    &&& sbi_kept(s.h, s2.h)
    &&& s2 == (SbiHart { h: s2.h, console: s2.console, ..s })
    &&& ret.error == 0 ==> s2.console == s.console.push(byte)
    &&& ret.error != 0 ==> s2.console == s.console
}

pub proof fn sbi_console_write_byte_sat() -> (w: (SbiHart, u8))
    ensures
        sbi_console_write_byte_req(w.0, w.1),
{
    (sbi0(), 65)
}

#[verifier::external_body]
pub fn sbi_console_write_byte(byte: u8, Tracked(h): Tracked<&mut Token<SbiHart>>) -> (ret: SbiRet)
    requires
        sbi_console_write_byte_req(old(h)@, byte),
    ensures
        sbi_console_write_byte_ens(old(h)@, byte, ret, final(h)@),
{
    unimplemented!()
}

} // verus!
