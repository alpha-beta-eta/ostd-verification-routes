// SPDX-License-Identifier: MPL-2.0
//! LoongArch64: the operations OSTD takes from `loongArch64` 0.2.6. The format is that of
//! README.md with `@ext <path>` instead of `@site <file:line>`; `ext_check.py` enforces it.
//! `usize` is written `u64`.
use vstd::prelude::*;

use crate::common::*;
use crate::loongarch::*;

verus! {

pub spec const ESTAT: int = 0x5;
pub spec const BADV: int = 0x7;
pub spec const BADI: int = 0x8;
pub spec const TCFG: int = 0x41;
pub spec const TICLR: int = 0x44;
pub spec const MERRCTL: int = 0x90;

pub spec const IE: u64 = 0x4;  // CRMD bit 2

/// What `cpucfg` returns for configuration word `i`: constant on one CPU, so a
/// function of `i`. Nothing is assumed about the values.
pub uninterp spec fn cpucfg(i: u64) -> u64;

// ============================================================ interrupts
// @ext loongArch64::register::crmd::set_ie level=derived name=crmd_set_ie
// 使用: src/arch/loongarch/irq/ops.rs:8, src/arch/loongarch/irq/ops.rs:20, src/arch/loongarch/irq/ops.rs:28, src/arch/loongarch/irq/ops.rs:33
// 作用: 打开或关闭本 CPU 的全局中断 (CRMD.IE). 先读 CRMD, 改第 2 位, 再写回.
// 前提: 在 PLV0 执行 (CRMD 可访问). 打开时陷入入口 (EENTRY, ECFG.VS) 要已经装好.
// 保证: CRMD.IE 等于参数; CRMD 的其他位, 其他 CSR, 内存和 TLB 都不变.
// 注意: "陷入入口已经装好" 没有写进形式前提. 打开之后挂起的中断立刻可能进来, 处理程序对内存的改动不在规约里.
// 注意: 读和写是两条指令, 中间可能来中断. 处理程序返回时用 ertn 恢复 CRMD, 所以写回的值仍然正确.
// 注意: asm! 没有写 nomem, 编译器不会把内存访问移过它, 所以可以用来围住临界区.
// 注意: csrwr 会把 CSR 的旧值换到操作数寄存器里, crate 却把它声明成只读的 in(reg). 规约按实际行为写: 这个寄存器会被改动. 后果见 pgdh_set_base.
pub open spec fn crmd_set_ie_asm(s: Cpu, rd: int, enable: bool, s2: Cpu) -> bool {
    let t = csrrd(s, rd, CRMD);  // csrrd rd, 0x0
    let t = setx(t, rd, if enable { t.x[rd] | IE } else { t.x[rd] & !IE });  // tmp.set_bit(2, enable)
    s2 == csrwr(t, rd, CRMD)  // csrwr rd, 0x0
}

pub open spec fn crmd_set_ie_req(s: Cpu, enable: bool) -> bool {
    legal(s, CRMD)
}

pub open spec fn crmd_set_ie_ens(s: Cpu, enable: bool, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, csr: s.csr.insert(CRMD, s2.csr[CRMD]), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& (s2.csr[CRMD] & IE != 0) == enable
    &&& s2.csr[CRMD] & !IE == s.csr[CRMD] & !IE
}

pub proof fn crmd_set_ie_ok(s: Cpu, rd: int, enable: bool, s2: Cpu)
    requires
        crmd_set_ie_req(s, enable),
        reg_class().contains(rd),
        crmd_set_ie_asm(s, rd, enable, s2),
    ensures
        crmd_set_ie_ens(s, enable, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    let c = s.csr[CRMD];
    assert((c | 4) & 4 != 0 && (c & !4u64) & 4 == 0) by (bit_vector);
    assert((c | 4) & !4u64 == c & !4u64 && (c & !4u64) & !4u64 == c & !4u64) by (bit_vector);
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn crmd_set_ie_sat() -> (w: (Cpu, bool))
    ensures
        crmd_set_ie_req(w.0, w.1),
{
    (cpu0(), true)
}

#[verifier::external_body]
pub fn crmd_set_ie(enable: bool, Tracked(h): Tracked<&mut CpuTok>)
    requires
        crmd_set_ie_req(old(h)@, enable),
    ensures
        crmd_set_ie_ens(old(h)@, enable, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::register::crmd::read level=derived name=crmd_read
// 使用: src/arch/loongarch/irq/ops.rs:40
// 作用: 读 CRMD. OSTD 只用它的 ie(), 判断中断是否打开.
// 前提: 在 PLV0 执行 (CRMD 可访问).
// 保证: 返回 CRMD 的值; 除输出寄存器外什么都不变.
// 注意: `.ie()` 是纯 Rust, 取第 2 位.
pub open spec fn crmd_read_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == csrrd(s, rd, CRMD)  // csrrd rd, 0x0
}

pub open spec fn crmd_read_req(s: Cpu) -> bool {
    legal(s, CRMD)
}

pub open spec fn crmd_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.csr[CRMD]
    &&& same_but_x(s, s2)
}

pub proof fn crmd_read_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        crmd_read_req(s),
        reg_class().contains(rd),
        crmd_read_asm(s, rd, s2),
    ensures
        crmd_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn crmd_read_sat() -> (s: Cpu)
    ensures
        crmd_read_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn crmd_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        crmd_read_req(old(h)@),
    ensures
        crmd_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::register::ecfg::set_lie level=derived name=ecfg_set_lie
// 使用: src/arch/loongarch/irq/chip/mod.rs:16, src/arch/loongarch/timer/mod.rs:56
// 作用: 设置 ECFG.LIE, 即 13 条中断线各自的使能位.
// 前提: 在 PLV0 执行; lie 只有低 13 位 (由 LineBasedInterrupt 的类型保证).
// 保证: ECFG 的低 13 位等于 lie, 其余位 (包括 VS) 不变; 其他状态不变.
// 注意: 这是整体覆盖, 不是追加. irq/chip/mod.rs:16 只写 HWI0..7, 会关掉以前打开的其他线. 现在它在时钟初始化之前执行, 时钟那边又先读再合并, 所以没有问题.
// 注意: csrwr 会把 CSR 的旧值换到操作数寄存器里, crate 却把它声明成只读的 in(reg). 规约按实际行为写: 这个寄存器会被改动. 后果见 pgdh_set_base.
pub open spec fn ecfg_set_lie_asm(s: Cpu, rd: int, lie: u64, s2: Cpu) -> bool {
    let t = csrrd(s, rd, ECFG);  // csrrd rd, 0x4
    let t = setx(t, rd, (t.x[rd] & !0x1fffu64) | lie);  // tmp.set_bits(0..13, lie.bits())
    s2 == csrwr(t, rd, ECFG)  // csrwr rd, 0x4
}

pub open spec fn ecfg_set_lie_req(s: Cpu, lie: u64) -> bool {
    &&& legal(s, ECFG)
    &&& lie <= 0x1fff
}

pub open spec fn ecfg_set_lie_ens(s: Cpu, lie: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, csr: s.csr.insert(ECFG, s2.csr[ECFG]), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& s2.csr[ECFG] & 0x1fff == lie
    &&& s2.csr[ECFG] & !0x1fffu64 == s.csr[ECFG] & !0x1fffu64
}

pub proof fn ecfg_set_lie_ok(s: Cpu, rd: int, lie: u64, s2: Cpu)
    requires
        ecfg_set_lie_req(s, lie),
        reg_class().contains(rd),
        ecfg_set_lie_asm(s, rd, lie, s2),
    ensures
        ecfg_set_lie_ens(s, lie, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    let c = s.csr[ECFG];
    assert(((c & !0x1fffu64) | lie) & 0x1fff == lie && ((c & !0x1fffu64) | lie) & !0x1fffu64 == c & !0x1fffu64) by (bit_vector)
        requires lie <= 0x1fff;
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn ecfg_set_lie_sat() -> (w: (Cpu, u64))
    ensures
        ecfg_set_lie_req(w.0, w.1),
{
    (cpu0(), 0x3fc)
}

#[verifier::external_body]
pub fn ecfg_set_lie(lie: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        ecfg_set_lie_req(old(h)@, lie),
    ensures
        ecfg_set_lie_ens(old(h)@, lie, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::register::ecfg::read level=derived name=ecfg_read
// 使用: src/arch/loongarch/timer/mod.rs:56
// 作用: 读 ECFG. OSTD 用它的 lie() 取出已打开的中断线.
// 前提: 在 PLV0 执行 (ECFG 可访问).
// 保证: 返回 ECFG 的值; 除输出寄存器外什么都不变.
// 注意: `.lie()` 是纯 Rust, 取低 13 位, 编译器不认识的位会丢掉. 13 位都有名字, 所以不会丢.
pub open spec fn ecfg_read_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == csrrd(s, rd, ECFG)  // csrrd rd, 0x4
}

pub open spec fn ecfg_read_req(s: Cpu) -> bool {
    legal(s, ECFG)
}

pub open spec fn ecfg_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.csr[ECFG]
    &&& same_but_x(s, s2)
}

pub proof fn ecfg_read_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        ecfg_read_req(s),
        reg_class().contains(rd),
        ecfg_read_asm(s, rd, s2),
    ensures
        ecfg_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn ecfg_read_sat() -> (s: Cpu)
    ensures
        ecfg_read_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn ecfg_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        ecfg_read_req(old(h)@),
    ensures
        ecfg_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::register::ecfg::set_vs level=derived name=ecfg_set_vs
// 使用: src/arch/loongarch/trap/trap.rs:18
// 作用: 设置 ECFG.VS (第 16 到 18 位), 即各个陷入入口的间距. OSTD 写 0, 表示所有陷入共用一个入口.
// 前提: 在 PLV0 执行; vs < 8, 否则 bit_field 的断言会 panic.
// 保证: ECFG.VS 等于 vs, 其余位不变; 其他状态不变.
// 注意: Estat::cause 只在 VS 为 0 时才识别中断, 所以 VS 必须为 0.
// 注意: csrwr 会把 CSR 的旧值换到操作数寄存器里, crate 却把它声明成只读的 in(reg). 规约按实际行为写: 这个寄存器会被改动. 后果见 pgdh_set_base.
pub open spec fn ecfg_set_vs_asm(s: Cpu, rd: int, vs: u64, s2: Cpu) -> bool {
    let t = csrrd(s, rd, ECFG);  // csrrd rd, 0x4
    let t = setx(t, rd, (t.x[rd] & !0x7_0000u64) | (vs << 16));  // tmp.set_bits(16..19, vs)
    s2 == csrwr(t, rd, ECFG)  // csrwr rd, 0x4
}

pub open spec fn ecfg_set_vs_req(s: Cpu, vs: u64) -> bool {
    &&& legal(s, ECFG)
    &&& vs < 8
}

pub open spec fn ecfg_set_vs_ens(s: Cpu, vs: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, csr: s.csr.insert(ECFG, s2.csr[ECFG]), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& (s2.csr[ECFG] >> 16) & 7 == vs
    &&& s2.csr[ECFG] & !0x7_0000u64 == s.csr[ECFG] & !0x7_0000u64
}

pub proof fn ecfg_set_vs_ok(s: Cpu, rd: int, vs: u64, s2: Cpu)
    requires
        ecfg_set_vs_req(s, vs),
        reg_class().contains(rd),
        ecfg_set_vs_asm(s, rd, vs, s2),
    ensures
        ecfg_set_vs_ens(s, vs, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    let c = s.csr[ECFG];
    assert((((c & !0x7_0000u64) | (vs << 16)) >> 16) & 7 == vs) by (bit_vector)
        requires vs < 8;
    assert(((c & !0x7_0000u64) | (vs << 16)) & !0x7_0000u64 == c & !0x7_0000u64) by (bit_vector)
        requires vs < 8;
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn ecfg_set_vs_sat() -> (w: (Cpu, u64))
    ensures
        ecfg_set_vs_req(w.0, w.1),
{
    (cpu0(), 0)
}

#[verifier::external_body]
pub fn ecfg_set_vs(vs: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        ecfg_set_vs_req(old(h)@, vs),
    ensures
        ecfg_set_vs_ens(old(h)@, vs, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::register::eentry::set_eentry level=derived name=set_eentry
// 使用: src/arch/loongarch/trap/trap.rs:20
// 作用: 设置普通陷入的入口地址 EENTRY.
// 前提: 在 PLV0 执行; 地址按 4 KiB 对齐. 地址上要有陷入处理代码, 并且任何时候都映射着.
// 保证: EENTRY 等于给定的地址; 其他状态不变.
// 注意: 对齐在发布版中没有检查: crate 用的是 debug_assert, 不对齐时硬件丢掉低 12 位, 陷入会跳到别处. trap_entry 在 trap.S 中按 4 KiB 对齐.
// 注意: 入口处有正确的代码是高阶条件, 没有写进形式前提.
// 注意: 编译器可以直接用装着参数的寄存器作 csrwr 的操作数, 这里把它单列为 rv. csrwr 会把 CSR 的旧值换到操作数寄存器里, crate 却把它声明成只读的 in(reg). 规约按实际行为写: 这个寄存器会被改动. 后果见 pgdh_set_base.
pub open spec fn set_eentry_asm(s: Cpu, rd: int, rv: int, s2: Cpu) -> bool {
    let t = csrrd(s, rd, EENTRY);  // csrrd rd, 0xc
    s2 == csrwr(t, rv, EENTRY)  // tmp.set_bits(0.., eentry); csrwr rv, 0xc
}

pub open spec fn set_eentry_req(s: Cpu, eentry: u64) -> bool {
    &&& legal(s, EENTRY)
    &&& eentry & 0xfff == 0
}

pub open spec fn set_eentry_ens(s: Cpu, eentry: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, csr: s.csr.insert(EENTRY, eentry), ..s })
    &&& s2.csr.dom() == s.csr.dom()
}

pub proof fn set_eentry_ok(s: Cpu, rd: int, rv: int, s2: Cpu)
    requires
        set_eentry_req(s, s.x[rv]),
        reg_class().contains(rd),
        reg_class().contains(rv),
        rd != rv,
        set_eentry_asm(s, rd, rv, s2),
    ensures
        set_eentry_ens(s, s.x[rv], s2),
        only_regs(s.x, s2.x, iset![rd, rv]),
{
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn set_eentry_sat() -> (w: (Cpu, u64))
    ensures
        set_eentry_req(w.0, w.1),
{
    assert(0x1000u64 & 0xfff == 0) by (bit_vector);
    (cpu0(), 0x1000)
}

#[verifier::external_body]
pub fn set_eentry(eentry: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        set_eentry_req(old(h)@, eentry),
    ensures
        set_eentry_ens(old(h)@, eentry, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::asm::idle level=derived name=idle
// 使用: src/arch/loongarch/irq/ops.rs:35
// 作用: 停住 CPU, 直到有中断唤醒它.
// 前提: 在 PLV0 执行. OSTD 在关中断之后循环调用它, 用来永久停机.
// 保证: 返回时寄存器, CSR, 内存都和之前一样.
// 注意: 醒来的条件, 以及 IE 为 0 时能否被中断唤醒, 没有建模. 调用者在循环里, 醒来也会再停.
// 注意: enable_local_and_halt (irq/ops.rs:19) 没有调用 idle, 只打开中断就返回, 所以 LoongArch 的空闲循环是忙等. 这不影响安全.
pub open spec fn idle_asm(s: Cpu, s2: Cpu) -> bool {
    s2 == s  // idle 1
}

pub open spec fn idle_req(s: Cpu) -> bool {
    plv0(s)
}

pub open spec fn idle_ens(s: Cpu, s2: Cpu) -> bool {
    s2 == s
}

pub proof fn idle_ok(s: Cpu, s2: Cpu)
    requires
        idle_req(s),
        idle_asm(s, s2),
    ensures
        idle_ens(s, s2),
        only_regs(s.x, s2.x, iset![]),
{
}

pub proof fn idle_sat() -> (s: Cpu)
    ensures
        idle_req(s),
{
    assert(0u64 & 3 == 0) by (bit_vector);
    cpu0()
}

#[verifier::external_body]
pub unsafe fn idle(Tracked(h): Tracked<&mut CpuTok>)
    requires
        idle_req(old(h)@),
    ensures
        idle_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

/// A CPU and whether its timer interrupt is pending (ESTAT.IS[11]).
pub ghost struct Timer {
    pub c: Cpu,
    pub pending: bool,
}

// @ext loongArch64::register::ticlr::clear_timer_interrupt level=derived name=clear_timer_interrupt
// 使用: src/arch/loongarch/irq/mod.rs:46, src/arch/loongarch/timer/mod.rs:51
// 作用: 向 TICLR 第 0 位写 1, 清除挂起的时钟中断.
// 前提: 在 PLV0 执行.
// 保证: 时钟中断不再挂起; CSR 和内存不变 (TICLR 不保存写入的值).
// 注意: 周期模式下, 下一次到期会再次挂起. 若到期恰好发生在这条指令之后, 返回时中断可能又挂起了, 模型没有写这种情况.
// 注意: TICLR 第 0 位读出总是 0, 代码仍先读再写. 读出的值在模型中是任意的.
// 注意: csrwr 会把 CSR 的旧值换到操作数寄存器里, crate 却把它声明成只读的 in(reg). 规约按实际行为写: 这个寄存器会被改动. 后果见 pgdh_set_base.
pub open spec fn clear_timer_interrupt_asm(s: Timer, rd: int, v: u64, s2: Timer) -> bool {
    let c = setx(s.c, rd, v);  // csrrd rd, 0x44
    let c = setx(c, rd, c.x[rd] | 1);  // tmp.set_bit(0, true)
    let pending = if c.x[rd] & 1 == 1 { false } else { s.pending };
    s2 == Timer { c: setx(c, rd, v), pending }  // csrwr rd, 0x44
}

pub open spec fn clear_timer_interrupt_req(s: Timer) -> bool {
    legal(s.c, TICLR)
}

pub open spec fn clear_timer_interrupt_ens(s: Timer, s2: Timer) -> bool {
    &&& !s2.pending
    &&& same_but_x(s.c, s2.c)
}

pub proof fn clear_timer_interrupt_ok(s: Timer, rd: int, v: u64, s2: Timer)
    requires
        clear_timer_interrupt_req(s),
        reg_class().contains(rd),
        clear_timer_interrupt_asm(s, rd, v, s2),
    ensures
        clear_timer_interrupt_ens(s, s2),
        only_regs(s.c.x, s2.c.x, iset![rd]),
{
    assert((v | 1) & 1 == 1) by (bit_vector);
}

pub proof fn clear_timer_interrupt_sat() -> (s: Timer)
    ensures
        clear_timer_interrupt_req(s),
{
    Timer { c: cpu0(), pending: true }
}

#[verifier::external_body]
pub fn clear_timer_interrupt(Tracked(h): Tracked<&mut Token<Timer>>)
    requires
        clear_timer_interrupt_req(old(h)@),
    ensures
        clear_timer_interrupt_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// ============================================================ timer configuration
// @ext loongArch64::register::tcfg::set_en level=derived name=tcfg_set_en
// 使用: src/arch/loongarch/timer/mod.rs:50, src/arch/loongarch/timer/mod.rs:54
// 作用: 启动或停止定时器 (TCFG.En).
// 前提: 在 PLV0 执行.
// 保证: TCFG 第 0 位等于参数, 其余位不变; 其他状态不变.
// 注意: 每次写 TCFG 且 En 为 1 时, 计数器从初值重新开始. 当前计数 TVAL 是自己变化的寄存器, 没有建模.
// 注意: 同一个 crate 的读取函数 Tcfg::en() 返回的是第 0 位取反, 与名字相反 (tcfg.rs). OSTD 没有调用它.
// 注意: csrwr 会把 CSR 的旧值换到操作数寄存器里, crate 却把它声明成只读的 in(reg). 规约按实际行为写: 这个寄存器会被改动. 后果见 pgdh_set_base.
pub open spec fn tcfg_set_en_asm(s: Cpu, rd: int, enable: bool, s2: Cpu) -> bool {
    let t = csrrd(s, rd, TCFG);  // csrrd rd, 0x41
    let t = setx(t, rd, if enable { t.x[rd] | 1 } else { t.x[rd] & !1u64 });  // tmp.set_bit(0, enable)
    s2 == csrwr(t, rd, TCFG)  // csrwr rd, 0x41
}

pub open spec fn tcfg_set_en_req(s: Cpu, enable: bool) -> bool {
    legal(s, TCFG)
}

pub open spec fn tcfg_set_en_ens(s: Cpu, enable: bool, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, csr: s.csr.insert(TCFG, s2.csr[TCFG]), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& (s2.csr[TCFG] & 1 != 0) == enable
    &&& s2.csr[TCFG] & !1u64 == s.csr[TCFG] & !1u64
}

pub proof fn tcfg_set_en_ok(s: Cpu, rd: int, enable: bool, s2: Cpu)
    requires
        tcfg_set_en_req(s, enable),
        reg_class().contains(rd),
        tcfg_set_en_asm(s, rd, enable, s2),
    ensures
        tcfg_set_en_ens(s, enable, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    let c = s.csr[TCFG];
    assert((c | 1) & 1 != 0 && (c & !1u64) & 1 == 0) by (bit_vector);
    assert((c | 1) & !1u64 == c & !1u64 && (c & !1u64) & !1u64 == c & !1u64) by (bit_vector);
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn tcfg_set_en_sat() -> (w: (Cpu, bool))
    ensures
        tcfg_set_en_req(w.0, w.1),
{
    (cpu0(), true)
}

#[verifier::external_body]
pub fn tcfg_set_en(enable: bool, Tracked(h): Tracked<&mut CpuTok>)
    requires
        tcfg_set_en_req(old(h)@, enable),
    ensures
        tcfg_set_en_ens(old(h)@, enable, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::register::tcfg::set_periodic level=derived name=tcfg_set_periodic
// 使用: src/arch/loongarch/timer/mod.rs:53
// 作用: 设置定时器是否循环 (TCFG.Periodic).
// 前提: 在 PLV0 执行.
// 保证: TCFG 第 1 位等于参数, 其余位不变; 其他状态不变.
// 注意: csrwr 会把 CSR 的旧值换到操作数寄存器里, crate 却把它声明成只读的 in(reg). 规约按实际行为写: 这个寄存器会被改动. 后果见 pgdh_set_base.
pub open spec fn tcfg_set_periodic_asm(s: Cpu, rd: int, enable: bool, s2: Cpu) -> bool {
    let t = csrrd(s, rd, TCFG);  // csrrd rd, 0x41
    let t = setx(t, rd, if enable { t.x[rd] | 2 } else { t.x[rd] & !2u64 });  // tmp.set_bit(1, enable)
    s2 == csrwr(t, rd, TCFG)  // csrwr rd, 0x41
}

pub open spec fn tcfg_set_periodic_req(s: Cpu, enable: bool) -> bool {
    legal(s, TCFG)
}

pub open spec fn tcfg_set_periodic_ens(s: Cpu, enable: bool, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, csr: s.csr.insert(TCFG, s2.csr[TCFG]), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& (s2.csr[TCFG] & 2 != 0) == enable
    &&& s2.csr[TCFG] & !2u64 == s.csr[TCFG] & !2u64
}

pub proof fn tcfg_set_periodic_ok(s: Cpu, rd: int, enable: bool, s2: Cpu)
    requires
        tcfg_set_periodic_req(s, enable),
        reg_class().contains(rd),
        tcfg_set_periodic_asm(s, rd, enable, s2),
    ensures
        tcfg_set_periodic_ens(s, enable, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    let c = s.csr[TCFG];
    assert((c | 2) & 2 != 0 && (c & !2u64) & 2 == 0) by (bit_vector);
    assert((c | 2) & !2u64 == c & !2u64 && (c & !2u64) & !2u64 == c & !2u64) by (bit_vector);
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn tcfg_set_periodic_sat() -> (w: (Cpu, bool))
    ensures
        tcfg_set_periodic_req(w.0, w.1),
{
    (cpu0(), true)
}

#[verifier::external_body]
pub fn tcfg_set_periodic(enable: bool, Tracked(h): Tracked<&mut CpuTok>)
    requires
        tcfg_set_periodic_req(old(h)@, enable),
    ensures
        tcfg_set_periodic_ens(old(h)@, enable, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::register::tcfg::set_init_val level=derived name=tcfg_set_init_val
// 使用: src/arch/loongarch/timer/mod.rs:52
// 作用: 设置定时器的初值 (TCFG 第 2 位以上).
// 前提: 在 PLV0 执行. val 是 4 的倍数, 并且不超过硬件实现的位数.
// 保证: TCFG 第 2 位以上等于 val 的对应位, En 和 Periodic 不变; 其他状态不变. val 是 4 的倍数, 所以初值恰好等于 val.
// 注意: 定时器的位数由 CPUCFG 给出, crate 和 OSTD 都没有检查. 超出时硬件丢掉高位, 周期变短. 这一条没有写进形式前提.
// 注意: csrwr 会把 CSR 的旧值换到操作数寄存器里, crate 却把它声明成只读的 in(reg). 规约按实际行为写: 这个寄存器会被改动. 后果见 pgdh_set_base.
pub open spec fn tcfg_set_init_val_asm(s: Cpu, rd: int, val: u64, s2: Cpu) -> bool {
    let t = csrrd(s, rd, TCFG);  // csrrd rd, 0x41
    let t = setx(t, rd, (t.x[rd] & 3) | ((val >> 2) << 2));  // tmp.set_bits(2.., val >> 2)
    s2 == csrwr(t, rd, TCFG)  // csrwr rd, 0x41
}

pub open spec fn tcfg_set_init_val_req(s: Cpu, val: u64) -> bool {
    &&& legal(s, TCFG)
    &&& val & 3 == 0
}

pub open spec fn tcfg_set_init_val_ens(s: Cpu, val: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, csr: s.csr.insert(TCFG, s2.csr[TCFG]), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    &&& s2.csr[TCFG] & !3u64 == val
    &&& s2.csr[TCFG] & 3 == s.csr[TCFG] & 3
}

pub proof fn tcfg_set_init_val_ok(s: Cpu, rd: int, val: u64, s2: Cpu)
    requires
        tcfg_set_init_val_req(s, val),
        reg_class().contains(rd),
        tcfg_set_init_val_asm(s, rd, val, s2),
    ensures
        tcfg_set_init_val_ens(s, val, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    let c = s.csr[TCFG];
    assert(((c & 3) | ((val >> 2) << 2)) & !3u64 == val && ((c & 3) | ((val >> 2) << 2)) & 3 == c & 3) by (bit_vector)
        requires val & 3 == 0;
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn tcfg_set_init_val_sat() -> (w: (Cpu, u64))
    ensures
        tcfg_set_init_val_req(w.0, w.1),
{
    assert(0x1000u64 & 3 == 0) by (bit_vector);
    (cpu0(), 0x1000)
}

#[verifier::external_body]
pub fn tcfg_set_init_val(val: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        tcfg_set_init_val_req(old(h)@, val),
    ensures
        tcfg_set_init_val_ens(old(h)@, val, final(h)@),
{
    unimplemented!()
}

// ============================================================ page table roots
// @ext loongArch64::register::pgdl::set_base level=derived name=pgdl_set_base
// 使用: src/arch/loongarch/mm/mod.rs:142
// 作用: 把低半地址空间的根页表物理地址写入 PGDL.
// 前提: 在 PLV0 执行; 地址按 4 KiB 对齐, 否则断言会 panic. 那里要有一张有效的根页表, 它对内核代码, 栈和数据的映射与旧表相同.
// 保证: PGDL 等于给定的地址; 其他 CSR, 内存和 TLB 都不变.
// 注意: TLB 没有刷新, 旧的翻译还在. activate_page_table 在写完两个寄存器后执行 invtlb 3.
// 注意: 根页表有效是高阶条件, 没有写进形式前提.
// 注意: csrwr 之后, 操作数寄存器里是 PGDL 的旧值. crate 没有告诉编译器, 后果见 pgdh_set_base.
pub open spec fn pgdl_set_base_asm(s: Cpu, rd: int, rv: int, s2: Cpu) -> bool {
    let t = csrrd(s, rd, PGDL);  // csrrd rd, 0x19
    s2 == csrwr(t, rv, PGDL)  // tmp.set_bits(0.., val); csrwr rv, 0x19
}

pub open spec fn pgdl_set_base_req(s: Cpu, val: u64) -> bool {
    &&& legal(s, PGDL)
    &&& val & 0xfff == 0
}

pub open spec fn pgdl_set_base_ens(s: Cpu, val: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, csr: s.csr.insert(PGDL, val), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    // Only scratch registers change; sp, r21 (CPU-local base) and the other
    // non-allocatable registers are kept, so a caller's base survives.
    &&& only_regs(s.x, s2.x, reg_class())
}

pub proof fn pgdl_set_base_ok(s: Cpu, rd: int, rv: int, s2: Cpu)
    requires
        pgdl_set_base_req(s, s.x[rv]),
        reg_class().contains(rd),
        reg_class().contains(rv),
        rd != rv,
        pgdl_set_base_asm(s, rd, rv, s2),
    ensures
        pgdl_set_base_ens(s, s.x[rv], s2),
        only_regs(s.x, s2.x, iset![rd, rv]),
        s2.x[rv] == s.csr[PGDL],
{
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn pgdl_set_base_sat() -> (w: (Cpu, u64))
    ensures
        pgdl_set_base_req(w.0, w.1),
{
    assert(0x9000_1000u64 & 0xfff == 0) by (bit_vector);
    (cpu0(), 0x9000_1000)
}

#[verifier::external_body]
pub fn pgdl_set_base(val: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        pgdl_set_base_req(old(h)@, val),
    ensures
        pgdl_set_base_ens(old(h)@, val, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::register::pgdh::set_base level=derived name=pgdh_set_base
// 使用: src/arch/loongarch/mm/mod.rs:143
// 作用: 把高半地址空间的根页表物理地址写入 PGDH.
// 前提: 在 PLV0 执行; 地址按 4 KiB 对齐, 否则断言会 panic. 那里要有一张有效的根页表, 它对内核代码, 栈和数据的映射与旧表相同.
// 保证: PGDH 等于给定的地址; 其他 CSR, 内存和 TLB 都不变.
// 注意: TLB 没有刷新, 旧的翻译还在. activate_page_table 在写完两个寄存器后执行 invtlb 3.
// 注意: 根页表有效是高阶条件, 没有写进形式前提.
// 注意: 已知缺陷 (编译实验): csrwr 会改动操作数寄存器, crate 却声明成 in(reg). activate_page_table 连续写 PGDL 和 PGDH, 用的是同一个值. 若两个 set_base 都被内联, 编译器会认为寄存器没有变, 第二次写入的就是 PGDL 的旧值.
// 注意: 用 nightly-2026-11-16 编译一个只含这两次调用的小程序: 不做跨 crate 优化时没有内联, 结果正确; 打开 thin LTO 后 (asterinas 的 release 配置就是 thin) 得到的正是 csrwr $a0, 25 和 csrwr $a0, 26. 没有编译完整的内核来确认. 引理 pgd_shared_register 证明这段代码把 PGDL 的旧值写进了 PGDH.
pub open spec fn pgdh_set_base_asm(s: Cpu, rd: int, rv: int, s2: Cpu) -> bool {
    let t = csrrd(s, rd, PGDH);  // csrrd rd, 0x1a
    s2 == csrwr(t, rv, PGDH)  // tmp.set_bits(0.., val); csrwr rv, 0x1a
}

pub open spec fn pgdh_set_base_req(s: Cpu, val: u64) -> bool {
    &&& legal(s, PGDH)
    &&& val & 0xfff == 0
}

pub open spec fn pgdh_set_base_ens(s: Cpu, val: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, csr: s.csr.insert(PGDH, val), ..s })
    &&& s2.csr.dom() == s.csr.dom()
    // As in `pgdl_set_base_ens`: sp and r21 are kept.
    &&& only_regs(s.x, s2.x, reg_class())
}

pub proof fn pgdh_set_base_ok(s: Cpu, rd: int, rv: int, s2: Cpu)
    requires
        pgdh_set_base_req(s, s.x[rv]),
        reg_class().contains(rd),
        reg_class().contains(rv),
        rd != rv,
        pgdh_set_base_asm(s, rd, rv, s2),
    ensures
        pgdh_set_base_ens(s, s.x[rv], s2),
        only_regs(s.x, s2.x, iset![rd, rv]),
        s2.x[rv] == s.csr[PGDH],
{
    assert(s2.csr.dom() =~= s.csr.dom());
}

pub proof fn pgdh_set_base_sat() -> (w: (Cpu, u64))
    ensures
        pgdh_set_base_req(w.0, w.1),
{
    assert(0x9000_1000u64 & 0xfff == 0) by (bit_vector);
    (cpu0(), 0x9000_1000)
}

#[verifier::external_body]
pub fn pgdh_set_base(val: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        pgdh_set_base_req(old(h)@, val),
    ensures
        pgdh_set_base_ens(old(h)@, val, final(h)@),
{
    unimplemented!()
}

/// `activate_page_table` when both calls are inlined and the compiler keeps the
/// address in one register `rv`, as rustc does with thin LTO: PGDH gets the
/// *old* PGDL, not the new root.
pub proof fn pgd_shared_register(s: Cpu, rd: int, rv: int, s1: Cpu, s2: Cpu)
    requires
        rd != rv,
        rd != 0,
        rv != 0,
        pgdl_set_base_asm(s, rd, rv, s1),
        pgdh_set_base_asm(s1, rd, rv, s2),
    ensures
        s2.csr[PGDL] == s.x[rv],
        s2.csr[PGDH] == s.csr[PGDL],
{
}

/// The same with the address loaded again before the second write: both roots are new.
pub proof fn pgd_reloaded(s: Cpu, rd: int, rv: int, s1: Cpu, s2: Cpu)
    requires
        rd != rv,
        rd != 0,
        rv != 0,
        pgdl_set_base_asm(s, rd, rv, s1),
        pgdh_set_base_asm(setx(s1, rv, s.x[rv]), rd, rv, s2),
    ensures
        s2.csr[PGDL] == s.x[rv],
        s2.csr[PGDH] == s.x[rv],
{
}

// @ext loongArch64::register::pgdl::read level=derived name=pgdl_read
// 使用: src/arch/loongarch/mm/mod.rs:150
// 作用: 读低半地址空间的根页表地址.
// 前提: 在 PLV0 执行 (PGDL 可访问).
// 保证: 返回 PGDL 的值; 除输出寄存器外什么都不变.
// 注意: raw() 返回整个寄存器. PGDL 的低 12 位总是 0, 所以就是物理地址.
pub open spec fn pgdl_read_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == csrrd(s, rd, PGDL)  // csrrd rd, 0x19
}

pub open spec fn pgdl_read_req(s: Cpu) -> bool {
    legal(s, PGDL)
}

pub open spec fn pgdl_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.csr[PGDL]
    &&& same_but_x(s, s2)
}

pub proof fn pgdl_read_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        pgdl_read_req(s),
        reg_class().contains(rd),
        pgdl_read_asm(s, rd, s2),
    ensures
        pgdl_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn pgdl_read_sat() -> (s: Cpu)
    ensures
        pgdl_read_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn pgdl_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        pgdl_read_req(old(h)@),
    ensures
        pgdl_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::register::pgdh::read level=derived name=pgdh_read
// 使用: src/arch/loongarch/mm/mod.rs:151
// 作用: 读高半地址空间的根页表地址.
// 前提: 在 PLV0 执行 (PGDH 可访问).
// 保证: 返回 PGDH 的值; 除输出寄存器外什么都不变.
// 注意: current_page_table_paddr 断言它与 PGDL 相等. pgdh_set_base 中的缺陷若出现, 这个断言会失败.
pub open spec fn pgdh_read_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == csrrd(s, rd, PGDH)  // csrrd rd, 0x1a
}

pub open spec fn pgdh_read_req(s: Cpu) -> bool {
    legal(s, PGDH)
}

pub open spec fn pgdh_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.csr[PGDH]
    &&& same_but_x(s, s2)
}

pub proof fn pgdh_read_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        pgdh_read_req(s),
        reg_class().contains(rd),
        pgdh_read_asm(s, rd, s2),
    ensures
        pgdh_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn pgdh_read_sat() -> (s: Cpu)
    ensures
        pgdh_read_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn pgdh_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        pgdh_read_req(old(h)@),
    ensures
        pgdh_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ trap information
// @ext loongArch64::register::era::read level=derived name=era_read
// 使用: src/arch/loongarch/cpu/context.rs:201, src/arch/loongarch/trap/mod.rs:63
// 作用: 读 ERA, 即陷入时的 PC.
// 前提: 在 PLV0 执行 (ERA 可访问).
// 保证: 返回 ERA 的值; 除输出寄存器外什么都不变.
// 注意: 只在陷入刚发生时有意义. 处理途中若再次陷入 (包括缺页), 值会被覆盖. TLB 重填不影响它.
pub open spec fn era_read_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == csrrd(s, rd, ERA)  // csrrd rd, 0x6
}

pub open spec fn era_read_req(s: Cpu) -> bool {
    legal(s, ERA)
}

pub open spec fn era_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.csr[ERA]
    &&& same_but_x(s, s2)
}

pub proof fn era_read_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        era_read_req(s),
        reg_class().contains(rd),
        era_read_asm(s, rd, s2),
    ensures
        era_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn era_read_sat() -> (s: Cpu)
    ensures
        era_read_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn era_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        era_read_req(old(h)@),
    ensures
        era_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::register::badv::read level=derived name=badv_read
// 使用: src/arch/loongarch/cpu/context.rs:199, src/arch/loongarch/trap/mod.rs:62
// 作用: 读 BADV, 即出错的虚拟地址.
// 前提: 在 PLV0 执行 (BADV 可访问).
// 保证: 返回 BADV 的值; 除输出寄存器外什么都不变.
// 注意: 只在陷入刚发生时有意义. 处理途中若再次陷入 (包括缺页), 值会被覆盖. TLB 重填不影响它.
// 注意: OSTD 对每种陷入都读它. 不是地址类的例外时, 值是以前留下的.
pub open spec fn badv_read_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == csrrd(s, rd, BADV)  // csrrd rd, 0x7
}

pub open spec fn badv_read_req(s: Cpu) -> bool {
    legal(s, BADV)
}

pub open spec fn badv_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.csr[BADV]
    &&& same_but_x(s, s2)
}

pub proof fn badv_read_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        badv_read_req(s),
        reg_class().contains(rd),
        badv_read_asm(s, rd, s2),
    ensures
        badv_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn badv_read_sat() -> (s: Cpu)
    ensures
        badv_read_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn badv_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        badv_read_req(old(h)@),
    ensures
        badv_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::register::badi::read level=derived name=badi_read
// 使用: src/arch/loongarch/cpu/context.rs:200, src/arch/loongarch/trap/mod.rs:61
// 作用: 读 BADI, 即出错的指令码.
// 前提: 在 PLV0 执行 (BADI 可访问).
// 保证: 返回 BADI 的值; 除输出寄存器外什么都不变.
// 注意: 只在陷入刚发生时有意义. 处理途中若再次陷入 (包括缺页), 值会被覆盖. TLB 重填不影响它.
// 注意: 只用来打印日志.
pub open spec fn badi_read_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == csrrd(s, rd, BADI)  // csrrd rd, 0x8
}

pub open spec fn badi_read_req(s: Cpu) -> bool {
    legal(s, BADI)
}

pub open spec fn badi_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.csr[BADI]
    &&& same_but_x(s, s2)
}

pub proof fn badi_read_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        badi_read_req(s),
        reg_class().contains(rd),
        badi_read_asm(s, rd, s2),
    ensures
        badi_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn badi_read_sat() -> (s: Cpu)
    ensures
        badi_read_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn badi_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        badi_read_req(old(h)@),
    ensures
        badi_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

/// A value ESTAT may show: only the exception code is determined by the state.
pub open spec fn estat_value(s: Cpu, v: u64) -> bool {
    (v >> 16) & 0x7fff == s.ecode
}

// @ext loongArch64::register::estat::read level=derived name=estat_read
// 使用: src/arch/loongarch/cpu/context.rs:198, src/arch/loongarch/trap/mod.rs:60
// 作用: 读 ESTAT, 里面有例外编码和各条中断线的挂起位.
// 前提: 在 PLV0 执行.
// 保证: 返回值的例外编码 (第 16 到 30 位) 是最近一次陷入的原因; 其他状态不变.
// 注意: 中断挂起位随时变化, 规约不对它作保证, 所以 ESTAT 不在 csr 的定义域里.
// 注意: 只在陷入刚发生时有意义. 处理途中若再次陷入 (包括缺页), 值会被覆盖. TLB 重填不影响它.
pub open spec fn estat_read_asm(s: Cpu, rd: int, v: u64, s2: Cpu) -> bool {
    // csrrd rd, 0x5. The interrupt bits are volatile: the value read is `v`.
    estat_value(s, v) && s2 == setx(s, rd, v)
}

pub open spec fn estat_read_req(s: Cpu) -> bool {
    plv0(s)
}

pub open spec fn estat_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& estat_value(s, ret)
    &&& same_but_x(s, s2)
}

pub proof fn estat_read_ok(s: Cpu, rd: int, v: u64, s2: Cpu)
    requires
        estat_read_req(s),
        reg_class().contains(rd),
        estat_read_asm(s, rd, v, s2),
    ensures
        estat_read_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn estat_read_sat() -> (s: Cpu)
    ensures
        estat_read_req(s),
{
    assert(0u64 & 3 == 0) by (bit_vector);
    cpu0()
}

#[verifier::external_body]
pub fn estat_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        estat_read_req(old(h)@),
    ensures
        estat_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

pub enum Cause {
    TlbRefill,
    MachineError,
    Interrupt(u64),
    /// The exception numbered `ecode`; for ADE, `esub` tells fetch from access.
    Exception { ecode: u64, esub: u64 },
    Unknown,
}

pub open spec fn irq_bit(estat: u64, i: int) -> bool {
    (estat >> (i as u64)) & 1 == 1
}

/// `for index in (0..n).rev()`: the highest pending line below `n`.
pub open spec fn top_irq(estat: u64, n: nat) -> Cause
    decreases n,
{
    if n == 0 {
        Cause::Unknown
    } else if irq_bit(estat, n - 1) {
        Cause::Interrupt((n - 1) as u64)
    } else {
        top_irq(estat, (n - 1) as nat)
    }
}

pub proof fn top_irq_ok(estat: u64, n: nat)
    requires
        n <= 13,
    ensures
        match top_irq(estat, n) {
            Cause::Interrupt(i) => i < n && irq_bit(estat, i as int) && forall|j: int|
                i < j < n ==> !#[trigger] irq_bit(estat, j),
            Cause::Unknown => forall|j: int| 0 <= j < n ==> !#[trigger] irq_bit(estat, j),
            _ => false,
        },
    decreases n,
{
    if n > 0 {
        top_irq_ok(estat, (n - 1) as nat);
    }
}

/// The `match ecode` of `Estat::cause`.
pub open spec fn exc_cause(ecode: u64, esub: u64) -> Cause {
    if ecode == 8 {
        if esub <= 1 { Cause::Exception { ecode, esub } } else { Cause::Unknown }
    } else if 1 <= ecode <= 0xf {
        Cause::Exception { ecode, esub: 0 }
    } else {
        Cause::Unknown
    }
}

// @ext loongArch64::register::estat::Estat::cause level=derived name=estat_cause
// 使用: src/arch/loongarch/cpu/context.rs:203, src/arch/loongarch/trap/mod.rs:60
// 作用: 把 ESTAT 的值解码成陷入原因. 它不是纯函数: 还要读 TLBRERA, MERRCTL 和 ECFG.
// 前提: 在 PLV0 执行; estat 是这次陷入后读到的 ESTAT.
// 保证: TLBRERA.IsTLBR 为 1 时返回 TLB 重填; 否则 MERRCTL.IsMERR 为 1 时返回机器错误.
// 保证: 否则例外编码为 0 且 ECFG.VS 为 0 时返回编号最大的挂起中断, 没有挂起的中断时返回 Unknown; 编码非 0 时返回对应的例外. 除临时寄存器外什么都不变.
// 注意: 它看的是挂起位, 不看 ECFG.LIE 是否打开了这条线. 没有打开的线挂起时, 也可能被当作这次中断的原因. 例如 IPI (12) 的编号比时钟 (11) 大, 若它挂起, trap_handler 会走到 todo!() 而 panic. OSTD 现在不使用 IPI, 所以没有遇到.
// 注意: 例外编码 0x10 以上 (LSX/LASX 不可用, 浮点例外等) 都返回 Unknown.
// 注意: 三条 csrrd 用同一个临时寄存器 rd 表示, 编译器可以用不同的. 前面已经返回时, 后面的 csrrd 不执行.
pub open spec fn estat_cause_asm(s: Cpu, rd: int, estat: u64, ret: Cause, s2: Cpu) -> bool {
    let s1 = csrrd(s, rd, TLBRERA);  // csrrd rd, 0x8a
    let s3 = csrrd(s1, rd, MERRCTL);  // csrrd rd, 0x90
    let s4 = csrrd(s3, rd, ECFG);  // csrrd rd, 0x4
    if s1.x[rd] & 1 == 1 {
        ret == Cause::TlbRefill && s2 == s1
    } else if s3.x[rd] & 1 == 1 {
        ret == Cause::MachineError && s2 == s3
    } else if (estat >> 16) & 0x3f == 0 {
        &&& s2 == s4
        &&& ret == if (s4.x[rd] >> 16) & 7 == 0 { top_irq(estat, 13) } else { Cause::Unknown }
    } else {
        ret == exc_cause((estat >> 16) & 0x3f, (estat >> 22) & 0x1ff) && s2 == s3
    }
}

pub open spec fn estat_cause_req(s: Cpu, estat: u64) -> bool {
    &&& legal(s, TLBRERA)
    &&& legal(s, MERRCTL)
    &&& legal(s, ECFG)
}

pub open spec fn estat_cause_ens(s: Cpu, estat: u64, ret: Cause, s2: Cpu) -> bool {
    &&& same_but_x(s, s2)
    &&& ret == Cause::TlbRefill <==> s.csr[TLBRERA] & 1 == 1
    &&& s.csr[TLBRERA] & 1 != 1 ==> (ret == Cause::MachineError <==> s.csr[MERRCTL] & 1 == 1)
    &&& ret matches Cause::Interrupt(i) ==> {
            &&& (estat >> 16) & 0x3f == 0
            &&& (s.csr[ECFG] >> 16) & 7 == 0
            &&& i < 13 && irq_bit(estat, i as int)
            &&& forall|j: int| i < j < 13 ==> !#[trigger] irq_bit(estat, j)
        }
    &&& s.csr[TLBRERA] & 1 != 1 && s.csr[MERRCTL] & 1 != 1 && (estat >> 16) & 0x3f != 0
            ==> ret == exc_cause((estat >> 16) & 0x3f, (estat >> 22) & 0x1ff)
    &&& s.csr[TLBRERA] & 1 != 1 && s.csr[MERRCTL] & 1 != 1 && (estat >> 16) & 0x3f == 0 && (s.csr[ECFG] >> 16) & 7 == 0
            && ret == Cause::Unknown ==> forall|j: int| 0 <= j < 13 ==> !#[trigger] irq_bit(estat, j)
}

pub proof fn estat_cause_ok(s: Cpu, rd: int, estat: u64, ret: Cause, s2: Cpu)
    requires
        estat_cause_req(s, estat),
        reg_class().contains(rd),
        estat_cause_asm(s, rd, estat, ret, s2),
    ensures
        estat_cause_ens(s, estat, ret, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    top_irq_ok(estat, 13);
}

pub proof fn estat_cause_sat() -> (w: (Cpu, u64))
    ensures
        estat_cause_req(w.0, w.1),
{
    (cpu0(), 0)
}

#[verifier::external_body]
pub fn estat_cause(estat: u64, Tracked(h): Tracked<&mut CpuTok>) -> (ret: Cause)
    requires
        estat_cause_req(old(h)@, estat),
    ensures
        estat_cause_ens(old(h)@, estat, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ CPU configuration and time
// @ext loongArch64::cpu::CPUCFG::read level=derived name=cpucfg_read
// 使用: src/arch/loongarch/cpu/context.rs:406
// 作用: 读第 index 号配置字. OSTD 用第 2 号判断有没有浮点和向量单元.
// 前提: 没有.
// 保证: 返回配置字; 除输出寄存器外什么都不变.
// 注意: cpucfg 不是特权指令. 不存在的编号读出 0.
// 注意: 编号和取值的含义由手册规定, 规约没有解释.
pub open spec fn cpucfg_read_asm(s: Cpu, rd: int, rj: int, s2: Cpu) -> bool {
    s2 == setx(s, rd, cpucfg(gx(s, rj)))  // cpucfg rd, rj
}

pub open spec fn cpucfg_read_req(s: Cpu, index: u64) -> bool {
    true
}

pub open spec fn cpucfg_read_ens(s: Cpu, index: u64, ret: u64, s2: Cpu) -> bool {
    &&& ret == cpucfg(index)
    &&& same_but_x(s, s2)
}

pub proof fn cpucfg_read_ok(s: Cpu, rd: int, rj: int, s2: Cpu)
    requires
        cpucfg_read_req(s, gx(s, rj)),
        reg_class().contains(rd),
        cpucfg_read_asm(s, rd, rj, s2),
    ensures
        cpucfg_read_ens(s, gx(s, rj), s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn cpucfg_read_sat() -> (w: (Cpu, u64))
    ensures
        cpucfg_read_req(w.0, w.1),
{
    (cpu0(), 2)
}

#[verifier::external_body]
pub fn cpucfg_read(index: u64, Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        cpucfg_read_req(old(h)@, index),
    ensures
        cpucfg_read_ens(old(h)@, index, ret, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::cpu::get_palen level=derived name=get_palen
// 使用: src/arch/loongarch/boot/mod.rs:131
// 作用: 读 CPU 支持的物理地址位数.
// 前提: 没有.
// 保证: 返回值是第 1 号配置字的对应字段 加 1; 除临时寄存器外什么都不变.
// 注意: OSTD 启动时断言它等于 48.
pub open spec fn get_palen_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    let t = setx(s, rd, 1);  // li rd, 1
    let t = setx(t, rd, cpucfg(t.x[rd]));  // cpucfg rd, rd
    s2 == setx(t, rd, (((t.x[rd] >> 4) & 0xff) + 1) as u64)  // cfg.get_bits(4, 11) + 1
}

pub open spec fn get_palen_req(s: Cpu) -> bool {
    true
}

pub open spec fn get_palen_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == ((cpucfg(1) >> 4) & 0xff) + 1
    &&& same_but_x(s, s2)
}

pub proof fn get_palen_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        get_palen_req(s),
        reg_class().contains(rd),
        get_palen_asm(s, rd, s2),
    ensures
        get_palen_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    let c = cpucfg(1);
    assert((c >> 4) & 0xff <= 0xff) by (bit_vector);
}

pub proof fn get_palen_sat() -> (s: Cpu)
    ensures
        get_palen_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn get_palen(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        get_palen_req(old(h)@),
    ensures
        get_palen_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::cpu::get_valen level=derived name=get_valen
// 使用: src/arch/loongarch/boot/mod.rs:132
// 作用: 读 CPU 支持的虚拟地址位数.
// 前提: 没有.
// 保证: 返回值是第 1 号配置字的对应字段 加 1; 除临时寄存器外什么都不变.
// 注意: OSTD 启动时断言它等于 48.
pub open spec fn get_valen_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    let t = setx(s, rd, 1);  // li rd, 1
    let t = setx(t, rd, cpucfg(t.x[rd]));  // cpucfg rd, rd
    s2 == setx(t, rd, (((t.x[rd] >> 12) & 0xff) + 1) as u64)  // cfg.get_bits(12, 19) + 1
}

pub open spec fn get_valen_req(s: Cpu) -> bool {
    true
}

pub open spec fn get_valen_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == ((cpucfg(1) >> 12) & 0xff) + 1
    &&& same_but_x(s, s2)
}

pub proof fn get_valen_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        get_valen_req(s),
        reg_class().contains(rd),
        get_valen_asm(s, rd, s2),
    ensures
        get_valen_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    let c = cpucfg(1);
    assert((c >> 12) & 0xff <= 0xff) by (bit_vector);
}

pub proof fn get_valen_sat() -> (s: Cpu)
    ensures
        get_valen_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn get_valen(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        get_valen_req(old(h)@),
    ensures
        get_valen_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::cpu::get_support_iocsr level=derived name=get_support_iocsr
// 使用: src/arch/loongarch/boot/mod.rs:133
// 作用: 判断 CPU 是否支持 IOCSR 指令.
// 前提: 没有.
// 保证: 返回值是第 1 号配置字的对应字段; 除临时寄存器外什么都不变.
// 注意: OSTD 启动时断言它为真. 这正是下面 iocsr 各项的前提.
pub open spec fn get_support_iocsr_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    let t = setx(s, rd, 1);  // li rd, 1
    let t = setx(t, rd, cpucfg(t.x[rd]));  // cpucfg rd, rd
    s2 == setx(t, rd, (t.x[rd] >> 3) & 1)  // cfg.get_bit(3)
}

pub open spec fn get_support_iocsr_req(s: Cpu) -> bool {
    true
}

pub open spec fn get_support_iocsr_ens(s: Cpu, ret: bool, s2: Cpu) -> bool {
    &&& ret == ((cpucfg(1) >> 3) & 1 != 0)
    &&& same_but_x(s, s2)
}

pub proof fn get_support_iocsr_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        get_support_iocsr_req(s),
        reg_class().contains(rd),
        get_support_iocsr_asm(s, rd, s2),
    ensures
        get_support_iocsr_ens(s, s2.x[rd] != 0, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn get_support_iocsr_sat() -> (s: Cpu)
    ensures
        get_support_iocsr_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn get_support_iocsr(Tracked(h): Tracked<&mut CpuTok>) -> (ret: bool)
    requires
        get_support_iocsr_req(old(h)@),
    ensures
        get_support_iocsr_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

pub open spec fn freq_base() -> u64 {
    cpucfg(4) & 0xffff_ffff
}

pub open spec fn freq_mul() -> u64 {
    cpucfg(5) & 0xffff
}

pub open spec fn freq_div() -> u64 {
    (cpucfg(5) >> 16) & 0xffff
}

// @ext loongArch64::time::get_timer_freq level=derived name=get_timer_freq
// 使用: src/arch/loongarch/mod.rs:74
// 作用: 由配置字 4 和 5 算出恒定频率计时器的频率, 单位 Hz.
// 前提: 第 5 号配置字的除数 (高 16 位) 不为 0, 否则除法会 panic.
// 保证: 返回 晶振频率 * 倍频 / 分频, 中间的乘法不溢出; 除临时寄存器外什么都不变.
// 注意: 除数不为 0 由手册保证, crate 没有检查.
// 注意: 结果为 0 时, OSTD 的定时器初始化有断言拦住.
pub open spec fn get_timer_freq_asm(s: Cpu, r1: int, r2: int, r3: int, s2: Cpu) -> bool {
    let t = setx(s, r1, cpucfg(4) & 0xffff_ffff);  // cpucfg r1, 4; get_bits(0, 31)
    let t = setx(t, r2, cpucfg(5) & 0xffff);  // cpucfg r2, 5; get_bits(0, 15)
    let t = setx(t, r3, (cpucfg(5) >> 16) & 0xffff);  // cpucfg r3, 5; get_bits(16, 31)
    let t = setx(t, r1, (t.x[r1] * t.x[r2]) as u64);  // mul.d r1, r1, r2
    s2 == setx(t, r1, t.x[r1] / t.x[r3])  // div.du r1, r1, r3
}

pub open spec fn get_timer_freq_req(s: Cpu) -> bool {
    freq_div() != 0
}

pub open spec fn get_timer_freq_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret as int == freq_base() * freq_mul() / (freq_div() as int)
    &&& same_but_x(s, s2)
}

pub proof fn get_timer_freq_ok(s: Cpu, r1: int, r2: int, r3: int, s2: Cpu)
    requires
        get_timer_freq_req(s),
        reg_class().contains(r1),
        reg_class().contains(r2),
        reg_class().contains(r3),
        r1 != r2 && r1 != r3 && r2 != r3,
        get_timer_freq_asm(s, r1, r2, r3, s2),
    ensures
        get_timer_freq_ens(s, s2.x[r1], s2),
        only_regs(s.x, s2.x, iset![r1, r2, r3]),
{
    let (a, b) = (cpucfg(4), cpucfg(5));
    assert(a & 0xffff_ffff <= 0xffff_ffff && b & 0xffff <= 0xffff) by (bit_vector);
    assert((a & 0xffff_ffff) * (b & 0xffff) <= 0xffff_ffff * 0xffff) by (nonlinear_arith)
        requires
            a & 0xffff_ffff <= 0xffff_ffff,
            b & 0xffff <= 0xffff,
    ;
}

/// The precondition is about the CPU, not about the state, so it is assumed here:
/// what is shown is that it holds in any state once the divisor is not zero.
pub proof fn get_timer_freq_sat() -> (s: Cpu)
    requires
        freq_div() == 1,
    ensures
        get_timer_freq_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn get_timer_freq(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        get_timer_freq_req(old(h)@),
    ensures
        get_timer_freq_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::time::Time::read level=derived name=time_read
// 使用: src/arch/loongarch/mod.rs:79
// 作用: 读 64 位恒定频率计时器.
// 前提: 没有.
// 保证: 返回某个 64 位值; 除两个输出寄存器外什么都不变.
// 注意: 值由硬件决定. 单调和各 CPU 之间同步没有写进规约.
// 注意: 第二个输出是计时器编号, 代码丢掉它.
pub open spec fn time_read_asm(s: Cpu, rd: int, rj: int, v: u64, id: u64, s2: Cpu) -> bool {
    s2 == setx(setx(s, rj, id), rd, v)  // rdtime.d rd, rj
}

pub open spec fn time_read_req(s: Cpu) -> bool {
    true
}

pub open spec fn time_read_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    same_but_x(s, s2)
}

pub proof fn time_read_ok(s: Cpu, rd: int, rj: int, v: u64, id: u64, s2: Cpu)
    requires
        time_read_req(s),
        reg_class().contains(rd),
        reg_class().contains(rj),
        rd != rj,
        time_read_asm(s, rd, rj, v, id, s2),
    ensures
        time_read_ens(s, v, s2),
        only_regs(s.x, s2.x, iset![rd, rj]),
        s2.x[rd] == v,
{
}

pub proof fn time_read_sat() -> (s: Cpu)
    ensures
        time_read_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn time_read(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        time_read_req(old(h)@),
    ensures
        time_read_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ IOCSR
/// One access to the IOCSR space, in program order. `n` is its size in bytes.
pub ghost enum Iocsr {
    Read { reg: u64, n: int, val: u64 },
    Write { reg: u64, n: int, val: u64 },
}

/// A CPU and the IOCSR accesses it has made. The registers behind them belong
/// to the interrupt controller, which is not modelled.
pub ghost struct IoCpu {
    pub c: Cpu,
    pub log: Seq<Iocsr>,
    /// CPUCFG word 1 bit 3: the instructions exist.
    pub iocsr: bool,
}

pub open spec fn iocpu0() -> IoCpu {
    IoCpu { c: cpu0(), log: Seq::empty(), iocsr: true }
}

pub open spec fn io_ready(s: IoCpu) -> bool {
    plv0(s.c) && s.iocsr
}

// @ext loongArch64::iocsr::iocsr_read_d level=derived name=iocsr_read_d
// 使用: src/arch/loongarch/irq/chip/eiointc.rs:68, src/arch/loongarch/irq/chip/eiointc.rs:73, src/arch/loongarch/irq/chip/eiointc.rs:105, src/arch/loongarch/irq/chip/eiointc.rs:110, src/arch/loongarch/irq/chip/eiointc.rs:121, src/arch/loongarch/irq/chip/eiointc.rs:126, src/arch/loongarch/irq/chip/eiointc.rs:138
// 作用: 读一个 8 字节的 IOCSR 寄存器.
// 前提: 在 PLV0 执行, CPU 支持 IOCSR, reg 按 8 字节对齐.
// 保证: 返回设备给出的某个值, 并记下这次访问; 除输出寄存器外 CPU 状态不变.
// 注意: 寄存器地址是否存在, 以及读写对中断控制器的作用, 没有建模. 访问顺序由 log 记录.
// 注意: 函数在 crate 里是安全的, 但它要求特权级, 而且读有些寄存器会有副作用.
pub open spec fn iocsr_read_d_asm(s: IoCpu, rd: int, rj: int, v: u64, s2: IoCpu) -> bool {
    // iocsrrd.d rd, rj
    s2 == IoCpu { c: setx(s.c, rd, v), log: s.log.push(Iocsr::Read { reg: gx(s.c, rj), n: 8, val: v }), ..s }
}

pub open spec fn iocsr_read_d_req(s: IoCpu, reg: u64) -> bool {
    &&& io_ready(s)
    &&& reg % 8 == 0
}

pub open spec fn iocsr_read_d_ens(s: IoCpu, reg: u64, ret: u64, s2: IoCpu) -> bool {
    &&& same_but_x(s.c, s2.c)
    &&& s2 == (IoCpu { c: s2.c, log: s.log.push(Iocsr::Read { reg, n: 8, val: ret }), ..s })
}

pub proof fn iocsr_read_d_ok(s: IoCpu, rd: int, rj: int, v: u64, s2: IoCpu)
    requires
        iocsr_read_d_req(s, gx(s.c, rj)),
        reg_class().contains(rd),
        iocsr_read_d_asm(s, rd, rj, v, s2),
    ensures
        iocsr_read_d_ens(s, gx(s.c, rj), s2.c.x[rd], s2),
        only_regs(s.c.x, s2.c.x, iset![rd]),
{
}

pub proof fn iocsr_read_d_sat() -> (w: (IoCpu, u64))
    ensures
        iocsr_read_d_req(w.0, w.1),
{
    assert(0u64 & 3 == 0) by (bit_vector);
    (iocpu0(), 0x420)
}

#[verifier::external_body]
pub fn iocsr_read_d(reg: u64, Tracked(h): Tracked<&mut Token<IoCpu>>) -> (ret: u64)
    requires
        iocsr_read_d_req(old(h)@, reg),
    ensures
        iocsr_read_d_ens(old(h)@, reg, ret, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::iocsr::iocsr_write_b level=derived name=iocsr_write_b
// 使用: src/arch/loongarch/irq/chip/eiointc.rs:87, src/arch/loongarch/irq/chip/eiointc.rs:92
// 作用: 写一个字节的 IOCSR 寄存器.
// 前提: 在 PLV0 执行, CPU 支持 IOCSR.
// 保证: 记下写入的 1 个字节; CPU 状态不变.
// 注意: 寄存器地址是否存在, 以及读写对中断控制器的作用, 没有建模. 访问顺序由 log 记录.
// 注意: 函数在 crate 里是安全的, 但它能改中断路由.
pub open spec fn iocsr_write_b_asm(s: IoCpu, rv: int, rj: int, s2: IoCpu) -> bool {
    // iocsrwr.b rv, rj
    s2 == IoCpu {
        log: s.log.push(Iocsr::Write { reg: gx(s.c, rj), n: 1, val: gx(s.c, rv) as u8 as u64 }),
        ..s
    }
}

pub open spec fn iocsr_write_b_req(s: IoCpu, reg: u64, value: u8) -> bool {
    io_ready(s)
}

pub open spec fn iocsr_write_b_ens(s: IoCpu, reg: u64, value: u8, s2: IoCpu) -> bool {
    s2 == (IoCpu { log: s.log.push(Iocsr::Write { reg, n: 1, val: value as u64 }), ..s })
}

pub proof fn iocsr_write_b_ok(s: IoCpu, rv: int, rj: int, s2: IoCpu)
    requires
        iocsr_write_b_req(s, gx(s.c, rj), gx(s.c, rv) as u8),
        iocsr_write_b_asm(s, rv, rj, s2),
    ensures
        iocsr_write_b_ens(s, gx(s.c, rj), gx(s.c, rv) as u8, s2),
        only_regs(s.c.x, s2.c.x, iset![]),
{
}

pub proof fn iocsr_write_b_sat() -> (w: (IoCpu, u64, u8))
    ensures
        iocsr_write_b_req(w.0, w.1, w.2),
{
    assert(0u64 & 3 == 0) by (bit_vector);
    (iocpu0(), 0x14c0, 1)
}

#[verifier::external_body]
pub fn iocsr_write_b(reg: u64, value: u8, Tracked(h): Tracked<&mut Token<IoCpu>>)
    requires
        iocsr_write_b_req(old(h)@, reg, value),
    ensures
        iocsr_write_b_ens(old(h)@, reg, value, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::iocsr::iocsr_write_h level=derived name=iocsr_write_h
// 使用: src/arch/loongarch/irq/chip/eiointc.rs:96
// 作用: 写一个 2 字节的 IOCSR 寄存器.
// 前提: 在 PLV0 执行, CPU 支持 IOCSR, reg 按 2 字节对齐.
// 保证: 记下写入的 2 个字节; CPU 状态不变.
// 注意: 寄存器地址是否存在, 以及读写对中断控制器的作用, 没有建模. 访问顺序由 log 记录.
// 注意: 函数在 crate 里是安全的, 但它能改中断路由.
pub open spec fn iocsr_write_h_asm(s: IoCpu, rv: int, rj: int, s2: IoCpu) -> bool {
    // iocsrwr.h rv, rj
    s2 == IoCpu {
        log: s.log.push(Iocsr::Write { reg: gx(s.c, rj), n: 2, val: gx(s.c, rv) as u16 as u64 }),
        ..s
    }
}

pub open spec fn iocsr_write_h_req(s: IoCpu, reg: u64, value: u16) -> bool {
    &&& io_ready(s)
    &&& reg % 2 == 0
}

pub open spec fn iocsr_write_h_ens(s: IoCpu, reg: u64, value: u16, s2: IoCpu) -> bool {
    s2 == (IoCpu { log: s.log.push(Iocsr::Write { reg, n: 2, val: value as u64 }), ..s })
}

pub proof fn iocsr_write_h_ok(s: IoCpu, rv: int, rj: int, s2: IoCpu)
    requires
        iocsr_write_h_req(s, gx(s.c, rj), gx(s.c, rv) as u16),
        iocsr_write_h_asm(s, rv, rj, s2),
    ensures
        iocsr_write_h_ens(s, gx(s.c, rj), gx(s.c, rv) as u16, s2),
        only_regs(s.c.x, s2.c.x, iset![]),
{
}

pub proof fn iocsr_write_h_sat() -> (w: (IoCpu, u64, u16))
    ensures
        iocsr_write_h_req(w.0, w.1, w.2),
{
    assert(0u64 & 3 == 0) by (bit_vector);
    (iocpu0(), 0x14a0, 1)
}

#[verifier::external_body]
pub fn iocsr_write_h(reg: u64, value: u16, Tracked(h): Tracked<&mut Token<IoCpu>>)
    requires
        iocsr_write_h_req(old(h)@, reg, value),
    ensures
        iocsr_write_h_ens(old(h)@, reg, value, final(h)@),
{
    unimplemented!()
}

// @ext loongArch64::iocsr::iocsr_write_d level=derived name=iocsr_write_d
// 使用: src/arch/loongarch/irq/chip/eiointc.rs:70, src/arch/loongarch/irq/chip/eiointc.rs:75, src/arch/loongarch/irq/chip/eiointc.rs:107, src/arch/loongarch/irq/chip/eiointc.rs:112, src/arch/loongarch/irq/chip/eiointc.rs:123, src/arch/loongarch/irq/chip/eiointc.rs:128, src/arch/loongarch/irq/chip/eiointc.rs:155
// 作用: 写一个 8 字节的 IOCSR 寄存器.
// 前提: 在 PLV0 执行, CPU 支持 IOCSR, reg 按 8 字节对齐.
// 保证: 记下写入的 8 个字节; CPU 状态不变.
// 注意: 寄存器地址是否存在, 以及读写对中断控制器的作用, 没有建模. 访问顺序由 log 记录.
// 注意: 函数在 crate 里是安全的, 但它能改中断路由.
pub open spec fn iocsr_write_d_asm(s: IoCpu, rv: int, rj: int, s2: IoCpu) -> bool {
    // iocsrwr.d rv, rj
    s2 == IoCpu {
        log: s.log.push(Iocsr::Write { reg: gx(s.c, rj), n: 8, val: gx(s.c, rv) }),
        ..s
    }
}

pub open spec fn iocsr_write_d_req(s: IoCpu, reg: u64, value: u64) -> bool {
    &&& io_ready(s)
    &&& reg % 8 == 0
}

pub open spec fn iocsr_write_d_ens(s: IoCpu, reg: u64, value: u64, s2: IoCpu) -> bool {
    s2 == (IoCpu { log: s.log.push(Iocsr::Write { reg, n: 8, val: value }), ..s })
}

pub proof fn iocsr_write_d_ok(s: IoCpu, rv: int, rj: int, s2: IoCpu)
    requires
        iocsr_write_d_req(s, gx(s.c, rj), gx(s.c, rv)),
        iocsr_write_d_asm(s, rv, rj, s2),
    ensures
        iocsr_write_d_ens(s, gx(s.c, rj), gx(s.c, rv), s2),
        only_regs(s.c.x, s2.c.x, iset![]),
{
}

pub proof fn iocsr_write_d_sat() -> (w: (IoCpu, u64, u64))
    ensures
        iocsr_write_d_req(w.0, w.1, w.2),
{
    assert(0u64 & 3 == 0) by (bit_vector);
    (iocpu0(), 0x420, 1)
}

#[verifier::external_body]
pub fn iocsr_write_d(reg: u64, value: u64, Tracked(h): Tracked<&mut Token<IoCpu>>)
    requires
        iocsr_write_d_req(old(h)@, reg, value),
    ensures
        iocsr_write_d_ens(old(h)@, reg, value, final(h)@),
{
    unimplemented!()
}

} // verus!
