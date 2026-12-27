// SPDX-License-Identifier: MPL-2.0
//! x86-64: single-instruction asm! sites, the `*_fallible` functions, and VMX: 37 sites.
//!
//! Interrupts taken between two instructions of a site, or between two iterations
//! of a `rep`, are not modelled, except where a site waits for one. `io` records only accesses made by the site itself.
use vstd::prelude::*;

use crate::common::*;
use crate::x86_state::*;

verus! {

// ============================================================ operand widths
pub open spec fn width_ok(w: nat) -> bool {
    w == 1 || w == 2 || w == 4 || w == 8
}

/// The low `w` bytes of a register.
pub open spec fn low(v: u64, w: nat) -> u64 {
    if w == 1 {
        v & 0xff
    } else if w == 2 {
        v & 0xffff
    } else if w == 4 {
        v & 0xffff_ffff
    } else {
        v
    }
}

/// A register after a `w`-byte write: 8- and 16-bit writes keep the upper
/// bits, a 32-bit write clears them.
pub open spec fn part(old: u64, w: nat, v: u64) -> u64 {
    if w == 1 {
        (old & !0xff) | (v & 0xff)
    } else if w == 2 {
        (old & !0xffff) | (v & 0xffff)
    } else if w == 4 {
        v & 0xffff_ffff
    } else {
        v
    }
}

pub proof fn width_facts(old: u64, v: u64, w: nat)
    requires
        width_ok(w),
    ensures
        0 < pow256(w) <= 0x1_0000_0000_0000_0000,
        low(v, w) < pow256(w),
        low(v, w) as nat == v as nat % pow256(w),
        low(part(old, w, v), w) == low(v, w),
        v < pow256(w) ==> low(v, w) == v,
{
    pow256_values();
    assert(v as int % 0x1_0000_0000_0000_0000 == v);
    assert(v & 0xff == v % 256) by (bit_vector);
    assert(v & 0xffff == v % 0x1_0000) by (bit_vector);
    assert(v & 0xffff_ffff == v % 0x1_0000_0000) by (bit_vector);
    assert(((old & !0xff) | (v & 0xff)) & 0xff == v & 0xff) by (bit_vector);
    assert(((old & !0xffff) | (v & 0xffff)) & 0xffff == v & 0xffff) by (bit_vector);
    assert((v & 0xffff_ffff) & 0xffff_ffff == v & 0xffff_ffff) by (bit_vector);
}

pub proof fn bitop_bound(a: u64, b: u64, w: nat)
    requires
        width_ok(w),
        a < pow256(w),
        b < pow256(w),
    ensures
        a & b < pow256(w),
        a | b < pow256(w),
        a ^ b < pow256(w),
{
    pow256_values();
    assert(a < 0x100 && b < 0x100 ==> a & b < 0x100 && a | b < 0x100 && a ^ b < 0x100)
        by (bit_vector);
    assert(a < 0x1_0000 && b < 0x1_0000 ==> a & b < 0x1_0000 && a | b < 0x1_0000 && a ^ b
        < 0x1_0000) by (bit_vector);
    assert(a < 0x1_0000_0000 && b < 0x1_0000_0000 ==> a & b < 0x1_0000_0000 && a | b
        < 0x1_0000_0000 && a ^ b < 0x1_0000_0000) by (bit_vector);
}

/// `setcc r8` and other byte writes.
pub open spec fn setr8(s: Cpu, i: int, v: u64) -> Cpu {
    setr(s, i, part(s.r[i], 1, v))
}

// ============================================================ FPU
/// The x87 control, status and tag words inside the opaque FPU state, and
/// everything that `fninit` does not touch (SSE/AVX registers and MXCSR).
pub uninterp spec fn x87_cw(fpu: int) -> u16;

pub uninterp spec fn x87_sw(fpu: int) -> u16;

pub uninterp spec fn x87_tw(fpu: int) -> u16;

/// Last instruction pointer, data pointer and opcode.
pub uninterp spec fn x87_fip(fpu: int) -> u64;

pub uninterp spec fn x87_fdp(fpu: int) -> u64;

pub uninterp spec fn x87_fop(fpu: int) -> u16;

pub uninterp spec fn sse_part(fpu: int) -> int;

pub spec const CR0_EM_TS: u64 = 0xC;  // EM is bit 2, TS is bit 3

// @site src/arch/x86/cpu/context/mod.rs:820 level=derived name=fninit
// 作用: 把 x87 浮点单元设为初始状态, 不检查有没有未处理的浮点异常.
// 前提: CR0.EM = 0 且 CR0.TS = 0, 否则触发 #NM. 紧挨着的前一句 Cr0::write 保证了这一点.
// 保证: 控制字变为 0x037f, 状态字变为 0, 标记字变为 0xffff (八个寄存器都标为空), 上一条指令的地址, 数据地址和操作码 (FIP, FDP, FOP) 变为 0. SSE/AVX 寄存器和 MXCSR 不变, 通用寄存器, 内存, 标志位, 系统寄存器不变.
// 注意: asm! 没有把 st(0) 到 st(7) 声明为 clobber, 而这条指令清空了 x87 寄存器栈, Rust 参考要求没有声明时寄存器栈保持不变, 所以只有进入时栈不空才违反. 编译目标是 x86_64-unknown-none, 按软浮点生成代码, 不用 x87, 目前没有实际影响. 把八个寄存器都声明为 clobber 就能消除这个问题, 代价很小.
// 注意: 这条指令会丢掉原来的 x87 内容, 所以只能在还没有要保留的浮点状态时执行.
pub open spec fn fninit_asm(s: Cpu, f: int, s2: Cpu) -> bool {
    // fninit. `f` is the new opaque state; only the parts below are known.
    &&& x87_cw(f) == 0x037f
    &&& x87_sw(f) == 0
    &&& x87_tw(f) == 0xffff
    &&& x87_fip(f) == 0 && x87_fdp(f) == 0 && x87_fop(f) == 0
    &&& sse_part(f) == sse_part(s.fpu)
    &&& s2 == (Cpu { fpu: f, ..s })
}

pub open spec fn fninit_req(s: Cpu) -> bool {
    s.sys[CR0] & CR0_EM_TS == 0
}

pub open spec fn fninit_ens(s: Cpu, s2: Cpu) -> bool {
    &&& s2 == (Cpu { fpu: s2.fpu, ..s })
    &&& x87_cw(s2.fpu) == 0x037f && x87_sw(s2.fpu) == 0 && x87_tw(s2.fpu) == 0xffff
    &&& x87_fip(s2.fpu) == 0 && x87_fdp(s2.fpu) == 0 && x87_fop(s2.fpu) == 0
    &&& sse_part(s2.fpu) == sse_part(s.fpu)
}

pub proof fn fninit_ok(s: Cpu, f: int, s2: Cpu)
    requires
        fninit_req(s),
        fninit_asm(s, f, s2),
    ensures
        fninit_ens(s, s2),
        only_regs(s.r, s2.r, iset![]),
{
}

pub proof fn fninit_sat() -> (s: Cpu)
    ensures
        fninit_req(s),
{
    assert(0u64 & 0xC == 0) by (bit_vector);
    cpu0()
}

#[verifier::external_body]
pub unsafe fn fninit(Tracked(h): Tracked<&mut CpuTok>)
    requires
        fninit_req(old(h)@),
    ensures
        fninit_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// ============================================================ CPU-local
/// The address of `gs:[off]`.
pub open spec fn gsa(s: Cpu, off: u64) -> int {
    s.sys[GS_BASE] + off
}

/// The address of the CPU-local variable at offset `off` of this CPU. The
/// contracts speak of this one; it is `gsa` only if the GS base is right.
pub open spec fn var_at(s: Cpu, off: u64) -> int {
    s.sys[CPU_LOCAL_BASE] + off
}

/// The current value of that variable.
pub open spec fn var(s: Cpu, off: u64, w: nat) -> nat {
    rd(s.mem, var_at(s, off), w)
}

/// `off` names a `w`-byte CPU-local cell of this CPU that we own.
pub open spec fn local_req(s: Cpu, off: u64, w: nat) -> bool {
    &&& width_ok(w)
    &&& gs_is_cpu_local_base(s)
    &&& var_at(s, off) + w <= 0x1_0000_0000_0000_0000
    &&& owns(s.mem, var_at(s, off), w as int)
}

/// The value at `gs:[off]`, which is what the instructions see.
pub open spec fn cell(s: Cpu, off: u64, w: nat) -> nat {
    rd(s.mem, gsa(s, off), w)
}

/// `op gs:[off], reg`: writes `new` and leaves arbitrary arithmetic flags.
pub open spec fn rmw_i(s: Cpu, off: u64, w: nat, new: nat, f: u64) -> Cpu {
    Cpu { mem: wr(s.mem, gsa(s, off), w, new), rflags: f, ..s }
}

/// Only the cell and the arithmetic flags change.
pub open spec fn rmw_frame(s: Cpu, off: u64, w: nat, s2: Cpu) -> bool {
    &&& s2 == (Cpu { mem: s2.mem, rflags: s2.rflags, ..s })
    &&& flags_ok(s.rflags, s2.rflags)
    &&& mem_frame(s.mem, s2.mem, var_at(s, off), w as int)
}

pub proof fn rmw_ok(s: Cpu, off: u64, w: nat, new: nat, f: u64)
    requires
        local_req(s, off, w),
        new < pow256(w),
        flags_ok(s.rflags, f),
    ensures
        rmw_frame(s, off, w, rmw_i(s, off, w, new, f)),
        var(rmw_i(s, off, w, new, f), off, w) == new,
        cell(s, off, w) == var(s, off, w),
{
    wr_at(s.mem, gsa(s, off), w, new);
    rd_wr_same(s.mem, gsa(s, off), w, new);
}

/// The cell read as a register-sized number loses nothing.
pub proof fn cell_bound(s: Cpu, off: u64, w: nat)
    requires
        width_ok(w),
    ensures
        cell(s, off, w) < pow256(w) <= 0x1_0000_0000_0000_0000,
{
    rd_bound(s.mem, gsa(s, off), w);
    pow256_values();
}

pub proof fn local_witness(w: nat) -> (s: Cpu)
    requires
        width_ok(w),
    ensures
        local_req(s, 0x10, w),
        var(s, 0x10, w) == 0,
{
    let base = 0xffff_ffff_8000_0000;
    let s = setsys(setsys(cpu0(), GS_BASE, base), CPU_LOCAL_BASE, base);
    reveal_with_fuel(rd, 9);
    s
}

// @site src/arch/x86/cpu/local.rs:32 level=derived name=add_assign
// 作用: 用一条 add 指令给 CPU-local 变量加上一个值. 宏为 1, 2, 4, 8 字节的整数各生成一份, w 是字节数.
// 前提: offset 是本 CPU 上某个 w 字节 CPU-local 变量的偏移, 这个变量归调用者; GS 基址等于本 CPU 的 CPU-local 基址.
// 保证: 变量变为旧值加 val, 溢出时按 2^(8w) 回绕. 有符号数用补码, 结论相同. 只用寄存器的低 w 字节. 其他内存, 所有寄存器和系统寄存器不变, 标志位只改算术标志.
// 注意: 读, 算, 写在一条指令里完成, 不会被本 CPU 的中断拆开, 任务也不会在中间迁移. 没有 lock 前缀, 对别的 CPU 不是原子的.
// 注意: GS 基址正确是全局不变量, 由启动和陷入入口的代码保持. 形式前提用 gs_is_cpu_local_base 要求它, 正确的基址是模型中的幽灵量 CPU_LOCAL_BASE. 保证说的是按正确基址算出的那个变量, 所以证明要用到这条前提.
// 注意: 指令会改算术标志. asm! 没有声明 preserves_flags, 这是对的.
pub open spec fn add_assign_asm(s: Cpu, ro: int, rv: int, w: nat, f: u64, s2: Cpu) -> bool {
    let (old, v) = (cell(s, s.r[ro], w), low(s.r[rv], w));
    // add gs:[ro], rv. `f`: whatever flags the result gives.
    flags_ok(s.rflags, f) && s2 == rmw_i(s, s.r[ro], w, ((old + v) % (pow256(w) as int)) as nat, f)
}

pub open spec fn add_assign_req(s: Cpu, off: u64, w: nat) -> bool {
    local_req(s, off, w)
}

pub open spec fn add_assign_ens(s: Cpu, off: u64, w: nat, val: u64, s2: Cpu) -> bool {
    &&& rmw_frame(s, off, w, s2)
    &&& var(s2, off, w) == (var(s, off, w) + low(val, w)) % (pow256(w) as int)
}

pub proof fn add_assign_ok(s: Cpu, ro: int, rv: int, w: nat, f: u64, s2: Cpu)
    requires
        add_assign_req(s, s.r[ro], w),
        add_assign_asm(s, ro, rv, w, f, s2),
    ensures
        add_assign_ens(s, s.r[ro], w, s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    let (old, v) = (cell(s, s.r[ro], w), low(s.r[rv], w));
    width_facts(0, s.r[rv], w);
    cell_bound(s, s.r[ro], w);
    rmw_ok(s, s.r[ro], w, ((old + v) % (pow256(w) as int)) as nat, f);
}

pub proof fn add_assign_sat() -> (s: Cpu)
    ensures
        add_assign_req(s, 0x10, 4),
{
    local_witness(4)
}

#[verifier::external_body]
pub unsafe fn add_assign(offset: usize, val: u64, w: Ghost<nat>, Tracked(h): Tracked<&mut CpuTok>)
    requires
        add_assign_req(old(h)@, offset as u64, w@),
    ensures
        add_assign_ens(old(h)@, offset as u64, w@, val, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/cpu/local.rs:46 level=derived name=sub_assign
// 作用: 用一条 sub 指令给 CPU-local 变量减去一个值. 宏为 1, 2, 4, 8 字节的整数各生成一份, w 是字节数.
// 前提: offset 是本 CPU 上某个 w 字节 CPU-local 变量的偏移, 这个变量归调用者; GS 基址等于本 CPU 的 CPU-local 基址.
// 保证: 变量变为旧值减 val, 不够减时按 2^(8w) 回绕. 有符号数用补码, 结论相同. 只用寄存器的低 w 字节. 其他内存, 所有寄存器和系统寄存器不变, 标志位只改算术标志.
// 注意: 读, 算, 写在一条指令里完成, 不会被本 CPU 的中断拆开, 任务也不会在中间迁移. 没有 lock 前缀, 对别的 CPU 不是原子的.
// 注意: GS 基址正确是全局不变量, 由启动和陷入入口的代码保持. 形式前提用 gs_is_cpu_local_base 要求它, 正确的基址是模型中的幽灵量 CPU_LOCAL_BASE. 保证说的是按正确基址算出的那个变量, 所以证明要用到这条前提.
// 注意: 指令会改算术标志. asm! 没有声明 preserves_flags, 这是对的.
pub open spec fn sub_assign_asm(s: Cpu, ro: int, rv: int, w: nat, f: u64, s2: Cpu) -> bool {
    let (old, v) = (cell(s, s.r[ro], w), low(s.r[rv], w));
    // sub gs:[ro], rv. `f`: whatever flags the result gives.
    flags_ok(s.rflags, f) && s2 == rmw_i(s, s.r[ro], w, ((old - v) % (pow256(w) as int)) as nat, f)
}

pub open spec fn sub_assign_req(s: Cpu, off: u64, w: nat) -> bool {
    local_req(s, off, w)
}

pub open spec fn sub_assign_ens(s: Cpu, off: u64, w: nat, val: u64, s2: Cpu) -> bool {
    &&& rmw_frame(s, off, w, s2)
    &&& var(s2, off, w) == (var(s, off, w) - low(val, w)) % (pow256(w) as int)
}

pub proof fn sub_assign_ok(s: Cpu, ro: int, rv: int, w: nat, f: u64, s2: Cpu)
    requires
        sub_assign_req(s, s.r[ro], w),
        sub_assign_asm(s, ro, rv, w, f, s2),
    ensures
        sub_assign_ens(s, s.r[ro], w, s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    let (old, v) = (cell(s, s.r[ro], w), low(s.r[rv], w));
    width_facts(0, s.r[rv], w);
    cell_bound(s, s.r[ro], w);
    rmw_ok(s, s.r[ro], w, ((old - v) % (pow256(w) as int)) as nat, f);
}

pub proof fn sub_assign_sat() -> (s: Cpu)
    ensures
        sub_assign_req(s, 0x10, 4),
{
    local_witness(4)
}

#[verifier::external_body]
pub unsafe fn sub_assign(offset: usize, val: u64, w: Ghost<nat>, Tracked(h): Tracked<&mut CpuTok>)
    requires
        sub_assign_req(old(h)@, offset as u64, w@),
    ensures
        sub_assign_ens(old(h)@, offset as u64, w@, val, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/cpu/local.rs:60 level=derived name=bitand_assign
// 作用: 用一条 and 指令把 CPU-local 变量与一个值按位与, 结果写回变量. 宏为 1, 2, 4, 8 字节的整数各生成一份, w 是字节数.
// 前提: offset 是本 CPU 上某个 w 字节 CPU-local 变量的偏移, 这个变量归调用者; GS 基址等于本 CPU 的 CPU-local 基址.
// 保证: 变量变为旧值与 val 按位与的结果. 只用寄存器的低 w 字节. 其他内存, 所有寄存器和系统寄存器不变, 标志位只改算术标志.
// 注意: 读, 算, 写在一条指令里完成, 不会被本 CPU 的中断拆开, 任务也不会在中间迁移. 没有 lock 前缀, 对别的 CPU 不是原子的.
// 注意: GS 基址正确是全局不变量, 由启动和陷入入口的代码保持. 形式前提用 gs_is_cpu_local_base 要求它, 正确的基址是模型中的幽灵量 CPU_LOCAL_BASE. 保证说的是按正确基址算出的那个变量, 所以证明要用到这条前提.
// 注意: 指令会改算术标志. asm! 没有声明 preserves_flags, 这是对的.
pub open spec fn bitand_assign_asm(s: Cpu, ro: int, rv: int, w: nat, f: u64, s2: Cpu) -> bool {
    let (old, v) = (cell(s, s.r[ro], w), low(s.r[rv], w));
    // and gs:[ro], rv. `f`: whatever flags the result gives.
    flags_ok(s.rflags, f) && s2 == rmw_i(s, s.r[ro], w, ((old as u64) & v) as nat, f)
}

pub open spec fn bitand_assign_req(s: Cpu, off: u64, w: nat) -> bool {
    local_req(s, off, w)
}

pub open spec fn bitand_assign_ens(s: Cpu, off: u64, w: nat, val: u64, s2: Cpu) -> bool {
    &&& rmw_frame(s, off, w, s2)
    &&& var(s2, off, w) == (var(s, off, w) as u64) & low(val, w)
}

pub proof fn bitand_assign_ok(s: Cpu, ro: int, rv: int, w: nat, f: u64, s2: Cpu)
    requires
        bitand_assign_req(s, s.r[ro], w),
        bitand_assign_asm(s, ro, rv, w, f, s2),
    ensures
        bitand_assign_ens(s, s.r[ro], w, s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    let (old, v) = (cell(s, s.r[ro], w), low(s.r[rv], w));
    width_facts(0, s.r[rv], w);
    cell_bound(s, s.r[ro], w);
    bitop_bound(old as u64, v, w);
    rmw_ok(s, s.r[ro], w, ((old as u64) & v) as nat, f);
}

pub proof fn bitand_assign_sat() -> (s: Cpu)
    ensures
        bitand_assign_req(s, 0x10, 4),
{
    local_witness(4)
}

#[verifier::external_body]
pub unsafe fn bitand_assign(offset: usize, val: u64, w: Ghost<nat>, Tracked(h): Tracked<&mut CpuTok>)
    requires
        bitand_assign_req(old(h)@, offset as u64, w@),
    ensures
        bitand_assign_ens(old(h)@, offset as u64, w@, val, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/cpu/local.rs:74 level=derived name=bitor_assign
// 作用: 用一条 or 指令把 CPU-local 变量与一个值按位或, 结果写回变量. 宏为 1, 2, 4, 8 字节的整数各生成一份, w 是字节数.
// 前提: offset 是本 CPU 上某个 w 字节 CPU-local 变量的偏移, 这个变量归调用者; GS 基址等于本 CPU 的 CPU-local 基址.
// 保证: 变量变为旧值与 val 按位或的结果. 只用寄存器的低 w 字节. 其他内存, 所有寄存器和系统寄存器不变, 标志位只改算术标志.
// 注意: 读, 算, 写在一条指令里完成, 不会被本 CPU 的中断拆开, 任务也不会在中间迁移. 没有 lock 前缀, 对别的 CPU 不是原子的.
// 注意: GS 基址正确是全局不变量, 由启动和陷入入口的代码保持. 形式前提用 gs_is_cpu_local_base 要求它, 正确的基址是模型中的幽灵量 CPU_LOCAL_BASE. 保证说的是按正确基址算出的那个变量, 所以证明要用到这条前提.
// 注意: 指令会改算术标志. asm! 没有声明 preserves_flags, 这是对的.
pub open spec fn bitor_assign_asm(s: Cpu, ro: int, rv: int, w: nat, f: u64, s2: Cpu) -> bool {
    let (old, v) = (cell(s, s.r[ro], w), low(s.r[rv], w));
    // or gs:[ro], rv. `f`: whatever flags the result gives.
    flags_ok(s.rflags, f) && s2 == rmw_i(s, s.r[ro], w, ((old as u64) | v) as nat, f)
}

pub open spec fn bitor_assign_req(s: Cpu, off: u64, w: nat) -> bool {
    local_req(s, off, w)
}

pub open spec fn bitor_assign_ens(s: Cpu, off: u64, w: nat, val: u64, s2: Cpu) -> bool {
    &&& rmw_frame(s, off, w, s2)
    &&& var(s2, off, w) == (var(s, off, w) as u64) | low(val, w)
}

pub proof fn bitor_assign_ok(s: Cpu, ro: int, rv: int, w: nat, f: u64, s2: Cpu)
    requires
        bitor_assign_req(s, s.r[ro], w),
        bitor_assign_asm(s, ro, rv, w, f, s2),
    ensures
        bitor_assign_ens(s, s.r[ro], w, s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    let (old, v) = (cell(s, s.r[ro], w), low(s.r[rv], w));
    width_facts(0, s.r[rv], w);
    cell_bound(s, s.r[ro], w);
    bitop_bound(old as u64, v, w);
    rmw_ok(s, s.r[ro], w, ((old as u64) | v) as nat, f);
}

pub proof fn bitor_assign_sat() -> (s: Cpu)
    ensures
        bitor_assign_req(s, 0x10, 4),
{
    local_witness(4)
}

#[verifier::external_body]
pub unsafe fn bitor_assign(offset: usize, val: u64, w: Ghost<nat>, Tracked(h): Tracked<&mut CpuTok>)
    requires
        bitor_assign_req(old(h)@, offset as u64, w@),
    ensures
        bitor_assign_ens(old(h)@, offset as u64, w@, val, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/cpu/local.rs:88 level=derived name=bitxor_assign
// 作用: 用一条 xor 指令把 CPU-local 变量与一个值按位异或, 结果写回变量. 宏为 1, 2, 4, 8 字节的整数各生成一份, w 是字节数.
// 前提: offset 是本 CPU 上某个 w 字节 CPU-local 变量的偏移, 这个变量归调用者; GS 基址等于本 CPU 的 CPU-local 基址.
// 保证: 变量变为旧值与 val 按位异或的结果. 只用寄存器的低 w 字节. 其他内存, 所有寄存器和系统寄存器不变, 标志位只改算术标志.
// 注意: 读, 算, 写在一条指令里完成, 不会被本 CPU 的中断拆开, 任务也不会在中间迁移. 没有 lock 前缀, 对别的 CPU 不是原子的.
// 注意: GS 基址正确是全局不变量, 由启动和陷入入口的代码保持. 形式前提用 gs_is_cpu_local_base 要求它, 正确的基址是模型中的幽灵量 CPU_LOCAL_BASE. 保证说的是按正确基址算出的那个变量, 所以证明要用到这条前提.
// 注意: 指令会改算术标志. asm! 没有声明 preserves_flags, 这是对的.
pub open spec fn bitxor_assign_asm(s: Cpu, ro: int, rv: int, w: nat, f: u64, s2: Cpu) -> bool {
    let (old, v) = (cell(s, s.r[ro], w), low(s.r[rv], w));
    // xor gs:[ro], rv. `f`: whatever flags the result gives.
    flags_ok(s.rflags, f) && s2 == rmw_i(s, s.r[ro], w, ((old as u64) ^ v) as nat, f)
}

pub open spec fn bitxor_assign_req(s: Cpu, off: u64, w: nat) -> bool {
    local_req(s, off, w)
}

pub open spec fn bitxor_assign_ens(s: Cpu, off: u64, w: nat, val: u64, s2: Cpu) -> bool {
    &&& rmw_frame(s, off, w, s2)
    &&& var(s2, off, w) == (var(s, off, w) as u64) ^ low(val, w)
}

pub proof fn bitxor_assign_ok(s: Cpu, ro: int, rv: int, w: nat, f: u64, s2: Cpu)
    requires
        bitxor_assign_req(s, s.r[ro], w),
        bitxor_assign_asm(s, ro, rv, w, f, s2),
    ensures
        bitxor_assign_ens(s, s.r[ro], w, s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    let (old, v) = (cell(s, s.r[ro], w), low(s.r[rv], w));
    width_facts(0, s.r[rv], w);
    cell_bound(s, s.r[ro], w);
    bitop_bound(old as u64, v, w);
    rmw_ok(s, s.r[ro], w, ((old as u64) ^ v) as nat, f);
}

pub proof fn bitxor_assign_sat() -> (s: Cpu)
    ensures
        bitxor_assign_req(s, 0x10, 4),
{
    local_witness(4)
}

#[verifier::external_body]
pub unsafe fn bitxor_assign(offset: usize, val: u64, w: Ghost<nat>, Tracked(h): Tracked<&mut CpuTok>)
    requires
        bitxor_assign_req(old(h)@, offset as u64, w@),
    ensures
        bitxor_assign_ens(old(h)@, offset as u64, w@, val, final(h)@),
{
    unimplemented!()
}

/// `mov reg, gs:[off]` with a `w`-byte register.
pub open spec fn gs_load_i(s: Cpu, ro: int, d: int, w: nat) -> Cpu {
    setr(s, d, part(s.r[d], w, cell(s, s.r[ro], w) as u64))
}

/// `mov gs:[off], reg` with a `w`-byte register.
pub open spec fn gs_store_i(s: Cpu, ro: int, rv: int, w: nat) -> Cpu {
    Cpu { mem: wr(s.mem, gsa(s, s.r[ro]), w, low(s.r[rv], w) as nat), ..s }
}

pub open spec fn gs_store_ens(s: Cpu, off: u64, w: nat, val: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { mem: s2.mem, ..s })
    &&& mem_frame(s.mem, s2.mem, var_at(s, off), w as int)
    &&& var(s2, off, w) == low(val, w)
}

pub proof fn gs_load_ok(s: Cpu, ro: int, d: int, w: nat)
    requires
        local_req(s, s.r[ro], w),
    ensures
        low(gs_load_i(s, ro, d, w).r[d], w) == var(s, s.r[ro], w),
{
    cell_bound(s, s.r[ro], w);
    width_facts(s.r[d], cell(s, s.r[ro], w) as u64, w);
}

pub proof fn gs_store_ok(s: Cpu, ro: int, rv: int, w: nat)
    requires
        local_req(s, s.r[ro], w),
    ensures
        gs_store_ens(s, s.r[ro], w, s.r[rv], gs_store_i(s, ro, rv, w)),
{
    width_facts(0, s.r[rv], w);
    rmw_ok(s, s.r[ro], w, low(s.r[rv], w) as nat, s.rflags);
}

// @site src/arch/x86/cpu/local.rs:103 level=derived name=local_load
// 作用: 用一条 mov 指令读 CPU-local 变量. 宏为 1, 2, 4, 8 字节的整数各生成一份, w 是字节数.
// 前提: offset 是本 CPU 上某个 w 字节 CPU-local 变量的偏移, 这个变量归调用者; GS 基址等于本 CPU 的 CPU-local 基址.
// 保证: 输出寄存器的低 w 字节等于变量的值. 内存, 标志位, 系统寄存器和其他寄存器不变, 所以 readonly 成立.
// 注意: 1, 2 字节的 mov 保留输出寄存器原来的高位, 所以规约只说低 w 字节. Rust 按类型只取低位, 没有问题.
// 注意: 返回后中断或迁移都可能让这个值过期. 读这一步本身不会被中断拆开.
// 注意: GS 基址正确是全局不变量, 由启动和陷入入口的代码保持. 形式前提用 gs_is_cpu_local_base 要求它, 正确的基址是模型中的幽灵量 CPU_LOCAL_BASE. 保证说的是按正确基址算出的那个变量, 所以证明要用到这条前提.
pub open spec fn local_load_asm(s: Cpu, ro: int, d: int, w: nat, s2: Cpu) -> bool {
    s2 == gs_load_i(s, ro, d, w)  // mov d, gs:[ro]
}

pub open spec fn local_load_req(s: Cpu, off: u64, w: nat) -> bool {
    local_req(s, off, w)
}

pub open spec fn local_load_ens(s: Cpu, off: u64, w: nat, ret: u64, s2: Cpu) -> bool {
    low(ret, w) == var(s, off, w) && same_but_r(s, s2) && s2.r[RSP] == s.r[RSP]
}

pub proof fn local_load_ok(s: Cpu, ro: int, d: int, w: nat, s2: Cpu)
    requires
        local_load_req(s, s.r[ro], w),
        is_reg(d),
        local_load_asm(s, ro, d, w, s2),
    ensures
        local_load_ens(s, s.r[ro], w, s2.r[d], s2),
        only_regs(s.r, s2.r, iset![d]),
{
    gs_load_ok(s, ro, d, w);
}

pub proof fn local_load_sat() -> (s: Cpu)
    ensures
        local_load_req(s, 0x10, 4),
{
    local_witness(4)
}

#[verifier::external_body]
pub unsafe fn local_load(offset: usize, w: Ghost<nat>, Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        local_load_req(old(h)@, offset as u64, w@),
    ensures
        local_load_ens(old(h)@, offset as u64, w@, ret, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/cpu/local.rs:118 level=derived name=local_store
// 作用: 用一条 mov 指令写 CPU-local 变量. 宏为 1, 2, 4, 8 字节的整数各生成一份, w 是字节数.
// 前提: offset 是本 CPU 上某个 w 字节 CPU-local 变量的偏移, 这个变量归调用者; GS 基址等于本 CPU 的 CPU-local 基址.
// 保证: 变量变为 val 的低 w 字节. 其他内存, 寄存器, 系统寄存器和标志位不变.
// 注意: 写这一步不会被本 CPU 的中断拆开. 如果写入的值是先读出再算出来的, 整个过程仍可能被中断打断.
// 注意: GS 基址正确是全局不变量, 由启动和陷入入口的代码保持. 形式前提用 gs_is_cpu_local_base 要求它, 正确的基址是模型中的幽灵量 CPU_LOCAL_BASE. 保证说的是按正确基址算出的那个变量, 所以证明要用到这条前提.
pub open spec fn local_store_asm(s: Cpu, ro: int, rv: int, w: nat, s2: Cpu) -> bool {
    s2 == gs_store_i(s, ro, rv, w)  // mov gs:[ro], rv
}

pub open spec fn local_store_req(s: Cpu, off: u64, w: nat) -> bool {
    local_req(s, off, w)
}

pub open spec fn local_store_ens(s: Cpu, off: u64, w: nat, val: u64, s2: Cpu) -> bool {
    gs_store_ens(s, off, w, val, s2)
}

pub proof fn local_store_ok(s: Cpu, ro: int, rv: int, w: nat, s2: Cpu)
    requires
        local_store_req(s, s.r[ro], w),
        local_store_asm(s, ro, rv, w, s2),
    ensures
        local_store_ens(s, s.r[ro], w, s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    gs_store_ok(s, ro, rv, w);
}

pub proof fn local_store_sat() -> (s: Cpu)
    ensures
        local_store_req(s, 0x10, 4),
{
    local_witness(4)
}

#[verifier::external_body]
pub unsafe fn local_store(offset: usize, val: u64, w: Ghost<nat>, Tracked(h): Tracked<&mut CpuTok>)
    requires
        local_store_req(old(h)@, offset as u64, w@),
    ensures
        local_store_ens(old(h)@, offset as u64, w@, val, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/cpu/local.rs:152 level=derived name=local_load_ptr
// 作用: 用一条 mov 指令读指针类型的 CPU-local 变量 (*const T, *mut T, fn(T) -> R).
// 前提: offset 是本 CPU 上某个 8 字节 CPU-local 变量的偏移, 这个变量归调用者; GS 基址等于本 CPU 的 CPU-local 基址.
// 保证: 返回变量的 8 个字节. 内存, 标志位, 系统寄存器和其他寄存器不变, 所以 readonly 成立.
// 注意: 模板没有写宽度, 用的是 64 位寄存器. 宏里的 T 默认是 Sized, 所以指针都是 8 字节, 宽度相符.
// 注意: 规约只说位模式. 返回的指针能不能解引用, 函数指针是否非空, 取决于当初写入的值.
// 注意: GS 基址正确是全局不变量, 由启动和陷入入口的代码保持. 形式前提用 gs_is_cpu_local_base 要求它, 正确的基址是模型中的幽灵量 CPU_LOCAL_BASE. 保证说的是按正确基址算出的那个变量, 所以证明要用到这条前提.
pub open spec fn local_load_ptr_asm(s: Cpu, ro: int, d: int, s2: Cpu) -> bool {
    s2 == gs_load_i(s, ro, d, 8)  // mov d, gs:[ro]
}

pub open spec fn local_load_ptr_req(s: Cpu, off: u64) -> bool {
    local_req(s, off, 8)
}

pub open spec fn local_load_ptr_ens(s: Cpu, off: u64, ret: u64, s2: Cpu) -> bool {
    ret == var(s, off, 8) && same_but_r(s, s2) && s2.r[RSP] == s.r[RSP]
}

pub proof fn local_load_ptr_ok(s: Cpu, ro: int, d: int, s2: Cpu)
    requires
        local_load_ptr_req(s, s.r[ro]),
        is_reg(d),
        local_load_ptr_asm(s, ro, d, s2),
    ensures
        local_load_ptr_ens(s, s.r[ro], s2.r[d], s2),
        only_regs(s.r, s2.r, iset![d]),
{
    gs_load_ok(s, ro, d, 8);
}

pub proof fn local_load_ptr_sat() -> (s: Cpu)
    ensures
        local_load_ptr_req(s, 0x10),
{
    local_witness(8)
}

#[verifier::external_body]
pub unsafe fn local_load_ptr(offset: usize, Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        local_load_ptr_req(old(h)@, offset as u64),
    ensures
        local_load_ptr_ens(old(h)@, offset as u64, ret, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/cpu/local.rs:167 level=derived name=local_store_ptr
// 作用: 用一条 mov 指令写指针类型的 CPU-local 变量 (*const T, *mut T, fn(T) -> R).
// 前提: offset 是本 CPU 上某个 8 字节 CPU-local 变量的偏移, 这个变量归调用者; GS 基址等于本 CPU 的 CPU-local 基址.
// 保证: 变量的 8 个字节变为 val. 其他内存, 寄存器, 系统寄存器和标志位不变.
// 注意: 把指针存进 CPU-local 变量不会延长它指向的对象的寿命, 这由调用者负责.
// 注意: GS 基址正确是全局不变量, 由启动和陷入入口的代码保持. 形式前提用 gs_is_cpu_local_base 要求它, 正确的基址是模型中的幽灵量 CPU_LOCAL_BASE. 保证说的是按正确基址算出的那个变量, 所以证明要用到这条前提.
pub open spec fn local_store_ptr_asm(s: Cpu, ro: int, rv: int, s2: Cpu) -> bool {
    s2 == gs_store_i(s, ro, rv, 8)  // mov gs:[ro], rv
}

pub open spec fn local_store_ptr_req(s: Cpu, off: u64) -> bool {
    local_req(s, off, 8)
}

pub open spec fn local_store_ptr_ens(s: Cpu, off: u64, val: u64, s2: Cpu) -> bool {
    gs_store_ens(s, off, 8, val, s2)
}

pub proof fn local_store_ptr_ok(s: Cpu, ro: int, rv: int, s2: Cpu)
    requires
        local_store_ptr_req(s, s.r[ro]),
        local_store_ptr_asm(s, ro, rv, s2),
    ensures
        local_store_ptr_ens(s, s.r[ro], s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    gs_store_ok(s, ro, rv, 8);
}

pub proof fn local_store_ptr_sat() -> (s: Cpu)
    ensures
        local_store_ptr_req(s, 0x10),
{
    local_witness(8)
}

#[verifier::external_body]
pub unsafe fn local_store_ptr(offset: usize, val: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        local_store_ptr_req(old(h)@, offset as u64),
    ensures
        local_store_ptr_ens(old(h)@, offset as u64, val, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/cpu/local.rs:194 level=derived name=local_load_bool
// 作用: 用一条 mov 指令读 bool 类型的 CPU-local 变量, 先读成 u8.
// 前提: offset 是本 CPU 上某个 1 字节 CPU-local 变量的偏移, 这个变量归调用者; GS 基址等于本 CPU 的 CPU-local 基址. 变量的字节是 0 或 1.
// 保证: 输出的低 8 位等于变量的字节, 是 0 或 1. 内存, 标志位, 系统寄存器和其他寄存器不变, 所以 readonly 成立.
// 注意: 字节是 0 或 1 只由 debug_assert 检查. 正式版中若是别的值, 后面的 val == 1 会得到 false, 不会产生非法的 bool.
// 注意: GS 基址正确是全局不变量, 由启动和陷入入口的代码保持. 形式前提用 gs_is_cpu_local_base 要求它, 正确的基址是模型中的幽灵量 CPU_LOCAL_BASE. 保证说的是按正确基址算出的那个变量, 所以证明要用到这条前提.
pub open spec fn local_load_bool_asm(s: Cpu, ro: int, d: int, s2: Cpu) -> bool {
    s2 == gs_load_i(s, ro, d, 1)  // mov d, gs:[ro]
}

pub open spec fn local_load_bool_req(s: Cpu, off: u64) -> bool {
    local_req(s, off, 1) && var(s, off, 1) <= 1
}

pub open spec fn local_load_bool_ens(s: Cpu, off: u64, ret: u64, s2: Cpu) -> bool {
    low(ret, 1) == var(s, off, 1) && low(ret, 1) <= 1 && same_but_r(s, s2) && s2.r[RSP] == s.r[RSP]
}

pub proof fn local_load_bool_ok(s: Cpu, ro: int, d: int, s2: Cpu)
    requires
        local_load_bool_req(s, s.r[ro]),
        is_reg(d),
        local_load_bool_asm(s, ro, d, s2),
    ensures
        local_load_bool_ens(s, s.r[ro], s2.r[d], s2),
        only_regs(s.r, s2.r, iset![d]),
{
    gs_load_ok(s, ro, d, 1);
}

pub proof fn local_load_bool_sat() -> (s: Cpu)
    ensures
        local_load_bool_req(s, 0x10),
{
    local_witness(1)
}

#[verifier::external_body]
pub unsafe fn local_load_bool(offset: usize, Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        local_load_bool_req(old(h)@, offset as u64),
    ensures
        local_load_bool_ens(old(h)@, offset as u64, ret, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/cpu/local.rs:211 level=derived name=local_store_bool
// 作用: 用一条 mov 指令写 bool 类型的 CPU-local 变量, 写入的是 0 或 1.
// 前提: offset 是本 CPU 上某个 1 字节 CPU-local 变量的偏移, 这个变量归调用者; GS 基址等于本 CPU 的 CPU-local 基址. val 的低 8 位是 0 或 1, 前一句 Rust 代码保证了这一点.
// 保证: 变量的字节变为 val 的低 8 位, 仍是 0 或 1, 所以之后的 local_load_bool 满足前提. 其他内存, 寄存器, 系统寄存器和标志位不变.
// 注意: GS 基址正确是全局不变量, 由启动和陷入入口的代码保持. 形式前提用 gs_is_cpu_local_base 要求它, 正确的基址是模型中的幽灵量 CPU_LOCAL_BASE. 保证说的是按正确基址算出的那个变量, 所以证明要用到这条前提.
pub open spec fn local_store_bool_asm(s: Cpu, ro: int, rv: int, s2: Cpu) -> bool {
    s2 == gs_store_i(s, ro, rv, 1)  // mov gs:[ro], rv
}

pub open spec fn local_store_bool_req(s: Cpu, off: u64, val: u64) -> bool {
    local_req(s, off, 1) && low(val, 1) <= 1
}

pub open spec fn local_store_bool_ens(s: Cpu, off: u64, val: u64, s2: Cpu) -> bool {
    gs_store_ens(s, off, 1, val, s2) && var(s2, off, 1) <= 1
}

pub proof fn local_store_bool_ok(s: Cpu, ro: int, rv: int, s2: Cpu)
    requires
        local_store_bool_req(s, s.r[ro], s.r[rv]),
        local_store_bool_asm(s, ro, rv, s2),
    ensures
        local_store_bool_ens(s, s.r[ro], s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    gs_store_ok(s, ro, rv, 1);
}

pub proof fn local_store_bool_sat() -> (s: Cpu)
    ensures
        local_store_bool_req(s, 0x10, 1),
{
    assert(1u64 & 0xff == 1) by (bit_vector);
    local_witness(1)
}

#[verifier::external_body]
pub unsafe fn local_store_bool(offset: usize, val: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        local_store_bool_req(old(h)@, offset as u64, val),
    ensures
        local_store_bool_ens(old(h)@, offset as u64, val, final(h)@),
{
    unimplemented!()
}

// ============================================================ MMIO
/// Live MMIO windows, by virtual address. Holding the token shows that these
/// bytes are mapped to a device and may be accessed.
pub type WinTok = Token<ISet<int>>;

pub open spec fn in_win(win: ISet<int>, a: int, n: int) -> bool {
    forall|i: int| a <= i < a + n ==> #[trigger] win.contains(i)
}

/// Device memory is never ordinary memory that we own.
pub open spec fn win_ok(win: ISet<int>, m: Mem) -> bool {
    forall|i: int| #[trigger] win.contains(i) ==> !m.dom().contains(i)
}

pub open spec fn once_req(s: Cpu, win: ISet<int>, p: u64, w: nat) -> bool {
    &&& width_ok(w)
    &&& win_ok(win, s.mem)
    &&& p as int % w as int == 0
    &&& p + w <= 0x1_0000_0000_0000_0000
    &&& owns(s.mem, p as int, w as int) || in_win(win, p as int, w as int)
}

/// `mov d, [rp]`. A device returns any `v`; ordinary memory returns its content.
pub open spec fn read_i(s: Cpu, win: ISet<int>, w: nat, d: int, rp: int, v: nat, s2: Cpu) -> bool {
    let a = s.r[rp] as int;
    let t = setr(s, d, part(s.r[d], w, v as u64));
    &&& v < pow256(w)
    &&& if in_win(win, a, w as int) {
        s2 == (Cpu { io: s.io.push(Io::Load { addr: a, size: w, val: v }), ..t })
    } else {
        v == rd(s.mem, a, w) && s2 == t
    }
}

pub open spec fn read_ens(s: Cpu, win: ISet<int>, p: u64, w: nat, ret: u64, s2: Cpu) -> bool {
    let v = low(ret, w) as nat;
    &&& s2 == (Cpu { r: s2.r, io: s2.io, ..s })
    &&& s2.r[RSP] == s.r[RSP]
    &&& owns(s.mem, p as int, w as int) ==> v == rd(s.mem, p as int, w) && s2.io == s.io
    &&& in_win(win, p as int, w as int) ==> s2.io == s.io.push(
        Io::Load { addr: p as int, size: w, val: v },
    )
}

pub proof fn read_ok(s: Cpu, win: ISet<int>, w: nat, d: int, rp: int, v: nat, s2: Cpu)
    requires
        once_req(s, win, s.r[rp], w),
        is_reg(d),
        read_i(s, win, w, d, rp, v, s2),
    ensures
        read_ens(s, win, s.r[rp], w, s2.r[d], s2),
        only_regs(s.r, s2.r, iset![d]),
{
    let a = s.r[rp] as int;
    pow256_values();
    width_facts(s.r[d], v as u64, w);
    if owns(s.mem, a, w as int) && in_win(win, a, w as int) {
        assert(s.mem.dom().contains(a) && win.contains(a));
    }
}

/// `mov [rp], rv`.
pub open spec fn write_i(s: Cpu, win: ISet<int>, w: nat, rp: int, rv: int) -> Cpu {
    let (a, v) = (s.r[rp] as int, low(s.r[rv], w) as nat);
    if in_win(win, a, w as int) {
        Cpu { io: s.io.push(Io::Store { addr: a, size: w, val: v }), ..s }
    } else {
        Cpu { mem: wr(s.mem, a, w, v), ..s }
    }
}

pub open spec fn write_ens(s: Cpu, win: ISet<int>, p: u64, w: nat, val: u64, s2: Cpu) -> bool {
    let v = low(val, w) as nat;
    &&& s2 == (Cpu { mem: s2.mem, io: s2.io, ..s })
    &&& owns(s.mem, p as int, w as int) ==> s2.io == s.io && rd(s2.mem, p as int, w) == v
        && mem_frame(s.mem, s2.mem, p as int, w as int)
    &&& in_win(win, p as int, w as int) ==> s2.mem == s.mem && s2.io == s.io.push(
        Io::Store { addr: p as int, size: w, val: v },
    )
}

pub proof fn write_ok(s: Cpu, win: ISet<int>, w: nat, rp: int, rv: int)
    requires
        once_req(s, win, s.r[rp], w),
    ensures
        write_ens(s, win, s.r[rp], w, s.r[rv], write_i(s, win, w, rp, rv)),
{
    let a = s.r[rp] as int;
    let v = low(s.r[rv], w) as nat;
    width_facts(0, s.r[rv], w);
    wr_at(s.mem, a, w, v);
    rd_wr_same(s.mem, a, w, v);
    if owns(s.mem, a, w as int) && in_win(win, a, w as int) {
        assert(s.mem.dom().contains(a) && win.contains(a));
    }
}

/// A CPU that owns nothing and a window of 64 device bytes at 0x1000.
pub proof fn win_witness(w: nat) -> (r: (Cpu, ISet<int>))
    requires
        width_ok(w),
    ensures
        once_req(r.0, r.1, 0x1000, w),
        in_win(r.1, 0x1000, w as int),
{
    let s = Cpu { mem: IMap::empty(), ..cpu0() };
    let win = ISet::new(|i: int| 0x1000 <= i < 0x1040);
    assert(0x1000int % 1 == 0 && 0x1000int % 2 == 0 && 0x1000int % 4 == 0 && 0x1000int % 8 == 0);
    (s, win)
}

// @site src/arch/x86/io/io_mem.rs:44 level=derived name=read_once_1
// 作用: 用一条 mov 指令读 1 个字节, 用于 1 字节的类型.
// 前提: 这 1 个字节要么在有效的 MMIO 窗口内, 要么是调用者拥有的普通内存.
// 保证: 是 MMIO 时, 恰好产生一次 1 字节的设备读, 返回设备给出的值. 是普通内存时返回内存的值. 内存, 标志位, 系统寄存器和其他寄存器不变, readonly 和 preserves_flags 成立.
// 注意: 设备给出的值是任意的. 读设备可能改变设备状态, 规约只记录这次访问. 与虚拟机监视器共享的内存 (kvm_clock) 随时会变, 也应当看成窗口.
// 注意: 输出寄存器的高 56 位保留原值, 是不确定的. 后面的代码只从 val 里取低 1 字节, 所以没有问题.
// 注意: 模板里的 :l 表示寄存器低 8 位的名字 (如 al), 宽度相符.
// 注意: 类型大小不是 1, 2, 4, 8 时 (包括 0), 外层 match 会走到 unreachable_unchecked. IoMem 的安全方法 read_once 和 write_once 只检查范围和对齐, PodOnce 又是安全 trait, 所以安全代码可以触发未定义行为. 大小超过 8 时, write_once 在 match 之前就把 T 写进 8 字节的 tmp, 栈上越界.
// 注意: 这条安全路径已用独立的小程序确认. 小程序照抄这两个函数和 IoMem 的检查, 用 nightly-2026-11-16 编译, 试了读 3 字节和写 16 字节的类型: 调试版在 unreachable_unchecked 处中止, 发布版返回错误的结果. 源码树中没有找到会触发它的类型, 所以这是接口的可靠性漏洞, 不是现有的错误.
// 注意: PodOnce 的文档说这种情况会在编译时报错. VmReader 和 VmWriter 有这个检查 (const 断言 is_non_tearing), 建议在 IoMem 的这两个方法里也加上.
// 注意: readonly 只说这段汇编不写内存. 它允许编译器认为普通内存在前后没有变化, 所以不能靠这次读来等设备的 DMA 写完成.
// 注意: 在 TDX 中这条指令可能触发 #VE, 由处理程序解码后模拟, 所以只用一条简单的 mov. nostack 与压入的异常帧不冲突, 因为 OSDK 用 no-redzone 编译内核.
pub open spec fn read_once_1_asm(s: Cpu, win: ISet<int>, d: int, rp: int, v: nat, s2: Cpu) -> bool {
    read_i(s, win, 1, d, rp, v, s2)  // mov {d:l}, [rp]
}

pub open spec fn read_once_1_req(s: Cpu, win: ISet<int>, p: u64) -> bool {
    once_req(s, win, p, 1)
}

pub open spec fn read_once_1_ens(s: Cpu, win: ISet<int>, p: u64, ret: u64, s2: Cpu) -> bool {
    read_ens(s, win, p, 1, ret, s2)
}

pub proof fn read_once_1_ok(s: Cpu, win: ISet<int>, d: int, rp: int, v: nat, s2: Cpu)
    requires
        read_once_1_req(s, win, s.r[rp]),
        is_reg(d),
        read_once_1_asm(s, win, d, rp, v, s2),
    ensures
        read_once_1_ens(s, win, s.r[rp], s2.r[d], s2),
        only_regs(s.r, s2.r, iset![d]),
{
    read_ok(s, win, 1, d, rp, v, s2);
}

pub proof fn read_once_1_sat() -> (r: (Cpu, ISet<int>))
    ensures
        read_once_1_req(r.0, r.1, 0x1000),
        in_win(r.1, 0x1000, 1),
{
    win_witness(1)
}

#[verifier::external_body]
pub unsafe fn read_once_1(
    ptr: *const u8,
    Tracked(win): Tracked<&WinTok>,
    Tracked(h): Tracked<&mut CpuTok>,
) -> (val: u64)
    requires
        read_once_1_req(old(h)@, win@, ptr as usize as u64),
    ensures
        read_once_1_ens(old(h)@, win@, ptr as usize as u64, val, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/io/io_mem.rs:47 level=derived name=read_once_2
// 作用: 用一条 mov 指令读 2 个字节, 用于 2 字节的类型.
// 前提: 地址按 2 字节对齐 (这个函数里只有 debug_assert, IoMem 的安全方法会先检查). 这 2 个字节要么在有效的 MMIO 窗口内, 要么是调用者拥有的普通内存.
// 保证: 是 MMIO 时, 恰好产生一次 2 字节的设备读, 返回设备给出的值. 是普通内存时返回内存的值. 内存, 标志位, 系统寄存器和其他寄存器不变, readonly 和 preserves_flags 成立.
// 注意: 设备给出的值是任意的. 读设备可能改变设备状态, 规约只记录这次访问. 与虚拟机监视器共享的内存 (kvm_clock) 随时会变, 也应当看成窗口.
// 注意: 输出寄存器的高 48 位保留原值, 是不确定的. 后面的代码只从 val 里取低 2 字节, 所以没有问题.
// 注意: readonly 只说这段汇编不写内存. 它允许编译器认为普通内存在前后没有变化, 所以不能靠这次读来等设备的 DMA 写完成.
// 注意: 在 TDX 中这条指令可能触发 #VE, 由处理程序解码后模拟, 所以只用一条简单的 mov. nostack 与压入的异常帧不冲突, 因为 OSDK 用 no-redzone 编译内核.
pub open spec fn read_once_2_asm(s: Cpu, win: ISet<int>, d: int, rp: int, v: nat, s2: Cpu) -> bool {
    read_i(s, win, 2, d, rp, v, s2)  // mov {d:x}, [rp]
}

pub open spec fn read_once_2_req(s: Cpu, win: ISet<int>, p: u64) -> bool {
    once_req(s, win, p, 2)
}

pub open spec fn read_once_2_ens(s: Cpu, win: ISet<int>, p: u64, ret: u64, s2: Cpu) -> bool {
    read_ens(s, win, p, 2, ret, s2)
}

pub proof fn read_once_2_ok(s: Cpu, win: ISet<int>, d: int, rp: int, v: nat, s2: Cpu)
    requires
        read_once_2_req(s, win, s.r[rp]),
        is_reg(d),
        read_once_2_asm(s, win, d, rp, v, s2),
    ensures
        read_once_2_ens(s, win, s.r[rp], s2.r[d], s2),
        only_regs(s.r, s2.r, iset![d]),
{
    read_ok(s, win, 2, d, rp, v, s2);
}

pub proof fn read_once_2_sat() -> (r: (Cpu, ISet<int>))
    ensures
        read_once_2_req(r.0, r.1, 0x1000),
        in_win(r.1, 0x1000, 2),
{
    win_witness(2)
}

#[verifier::external_body]
pub unsafe fn read_once_2(
    ptr: *const u16,
    Tracked(win): Tracked<&WinTok>,
    Tracked(h): Tracked<&mut CpuTok>,
) -> (val: u64)
    requires
        read_once_2_req(old(h)@, win@, ptr as usize as u64),
    ensures
        read_once_2_ens(old(h)@, win@, ptr as usize as u64, val, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/io/io_mem.rs:50 level=derived name=read_once_4
// 作用: 用一条 mov 指令读 4 个字节, 用于 4 字节的类型.
// 前提: 地址按 4 字节对齐 (这个函数里只有 debug_assert, IoMem 的安全方法会先检查). 这 4 个字节要么在有效的 MMIO 窗口内, 要么是调用者拥有的普通内存.
// 保证: 是 MMIO 时, 恰好产生一次 4 字节的设备读, 返回设备给出的值. 是普通内存时返回内存的值. 内存, 标志位, 系统寄存器和其他寄存器不变, readonly 和 preserves_flags 成立.
// 注意: 设备给出的值是任意的. 读设备可能改变设备状态, 规约只记录这次访问. 与虚拟机监视器共享的内存 (kvm_clock) 随时会变, 也应当看成窗口.
// 注意: 32 位的 mov 会把高 32 位清零, 规约没有用到这一点. 后面的代码只从 val 里取低 4 字节, 所以没有问题.
// 注意: readonly 只说这段汇编不写内存. 它允许编译器认为普通内存在前后没有变化, 所以不能靠这次读来等设备的 DMA 写完成.
// 注意: 在 TDX 中这条指令可能触发 #VE, 由处理程序解码后模拟, 所以只用一条简单的 mov. nostack 与压入的异常帧不冲突, 因为 OSDK 用 no-redzone 编译内核.
pub open spec fn read_once_4_asm(s: Cpu, win: ISet<int>, d: int, rp: int, v: nat, s2: Cpu) -> bool {
    read_i(s, win, 4, d, rp, v, s2)  // mov {d:e}, [rp]
}

pub open spec fn read_once_4_req(s: Cpu, win: ISet<int>, p: u64) -> bool {
    once_req(s, win, p, 4)
}

pub open spec fn read_once_4_ens(s: Cpu, win: ISet<int>, p: u64, ret: u64, s2: Cpu) -> bool {
    read_ens(s, win, p, 4, ret, s2)
}

pub proof fn read_once_4_ok(s: Cpu, win: ISet<int>, d: int, rp: int, v: nat, s2: Cpu)
    requires
        read_once_4_req(s, win, s.r[rp]),
        is_reg(d),
        read_once_4_asm(s, win, d, rp, v, s2),
    ensures
        read_once_4_ens(s, win, s.r[rp], s2.r[d], s2),
        only_regs(s.r, s2.r, iset![d]),
{
    read_ok(s, win, 4, d, rp, v, s2);
}

pub proof fn read_once_4_sat() -> (r: (Cpu, ISet<int>))
    ensures
        read_once_4_req(r.0, r.1, 0x1000),
        in_win(r.1, 0x1000, 4),
{
    win_witness(4)
}

#[verifier::external_body]
pub unsafe fn read_once_4(
    ptr: *const u32,
    Tracked(win): Tracked<&WinTok>,
    Tracked(h): Tracked<&mut CpuTok>,
) -> (val: u64)
    requires
        read_once_4_req(old(h)@, win@, ptr as usize as u64),
    ensures
        read_once_4_ens(old(h)@, win@, ptr as usize as u64, val, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/io/io_mem.rs:53 level=derived name=read_once_8
// 作用: 用一条 mov 指令读 8 个字节, 用于 8 字节的类型.
// 前提: 地址按 8 字节对齐 (这个函数里只有 debug_assert, IoMem 的安全方法会先检查). 这 8 个字节要么在有效的 MMIO 窗口内, 要么是调用者拥有的普通内存.
// 保证: 是 MMIO 时, 恰好产生一次 8 字节的设备读, 返回设备给出的值. 是普通内存时返回内存的值. 内存, 标志位, 系统寄存器和其他寄存器不变, readonly 和 preserves_flags 成立.
// 注意: 设备给出的值是任意的. 读设备可能改变设备状态, 规约只记录这次访问. 与虚拟机监视器共享的内存 (kvm_clock) 随时会变, 也应当看成窗口.
// 注意: readonly 只说这段汇编不写内存. 它允许编译器认为普通内存在前后没有变化, 所以不能靠这次读来等设备的 DMA 写完成.
// 注意: 在 TDX 中这条指令可能触发 #VE, 由处理程序解码后模拟, 所以只用一条简单的 mov. nostack 与压入的异常帧不冲突, 因为 OSDK 用 no-redzone 编译内核.
pub open spec fn read_once_8_asm(s: Cpu, win: ISet<int>, d: int, rp: int, v: nat, s2: Cpu) -> bool {
    read_i(s, win, 8, d, rp, v, s2)  // mov {d}, [rp]
}

pub open spec fn read_once_8_req(s: Cpu, win: ISet<int>, p: u64) -> bool {
    once_req(s, win, p, 8)
}

pub open spec fn read_once_8_ens(s: Cpu, win: ISet<int>, p: u64, ret: u64, s2: Cpu) -> bool {
    read_ens(s, win, p, 8, ret, s2)
}

pub proof fn read_once_8_ok(s: Cpu, win: ISet<int>, d: int, rp: int, v: nat, s2: Cpu)
    requires
        read_once_8_req(s, win, s.r[rp]),
        is_reg(d),
        read_once_8_asm(s, win, d, rp, v, s2),
    ensures
        read_once_8_ens(s, win, s.r[rp], s2.r[d], s2),
        only_regs(s.r, s2.r, iset![d]),
{
    read_ok(s, win, 8, d, rp, v, s2);
}

pub proof fn read_once_8_sat() -> (r: (Cpu, ISet<int>))
    ensures
        read_once_8_req(r.0, r.1, 0x1000),
        in_win(r.1, 0x1000, 8),
{
    win_witness(8)
}

#[verifier::external_body]
pub unsafe fn read_once_8(
    ptr: *const u64,
    Tracked(win): Tracked<&WinTok>,
    Tracked(h): Tracked<&mut CpuTok>,
) -> (val: u64)
    requires
        read_once_8_req(old(h)@, win@, ptr as usize as u64),
    ensures
        read_once_8_ens(old(h)@, win@, ptr as usize as u64, val, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/io/io_mem.rs:92 level=derived name=write_once_1
// 作用: 用一条 mov 指令写 1 个字节, 用于 1 字节的类型.
// 前提: 这 1 个字节要么在有效的 MMIO 窗口内, 要么是调用者拥有的普通内存.
// 保证: 只写 tmp 的低 1 字节. 是 MMIO 时, 恰好产生一次 1 字节的设备写, 普通内存不变. 是普通内存时这 1 个字节变为写入值, 其他内存不变. 寄存器, 系统寄存器和标志位不变, preserves_flags 成立.
// 注意: 写入的值会让设备做什么不在规约之内. 例如让设备向内核内存做 DMA, 这要由调用者排除.
// 注意: 返回时写操作可能还没有到达设备. 与其他访问的先后取决于窗口的内存类型.
// 注意: 模板里的 :l 表示寄存器低 8 位的名字 (如 al), 宽度相符.
// 注意: 类型大小不是 1, 2, 4, 8 时 (包括 0), 外层 match 会走到 unreachable_unchecked. IoMem 的安全方法 read_once 和 write_once 只检查范围和对齐, PodOnce 又是安全 trait, 所以安全代码可以触发未定义行为. 大小超过 8 时, write_once 在 match 之前就把 T 写进 8 字节的 tmp, 栈上越界.
// 注意: 这条安全路径已用独立的小程序确认. 小程序照抄这两个函数和 IoMem 的检查, 用 nightly-2026-11-16 编译, 试了读 3 字节和写 16 字节的类型: 调试版在 unreachable_unchecked 处中止, 发布版返回错误的结果. 源码树中没有找到会触发它的类型, 所以这是接口的可靠性漏洞, 不是现有的错误.
// 注意: PodOnce 的文档说这种情况会在编译时报错. VmReader 和 VmWriter 有这个检查 (const 断言 is_non_tearing), 建议在 IoMem 的这两个方法里也加上.
// 注意: 在 TDX 中这条指令可能触发 #VE, 由处理程序解码后模拟. nostack 与压入的异常帧不冲突, 因为 OSDK 用 no-redzone 编译内核.
pub open spec fn write_once_1_asm(s: Cpu, win: ISet<int>, rp: int, rv: int, s2: Cpu) -> bool {
    s2 == write_i(s, win, 1, rp, rv)  // mov [rp], {rv:l}
}

pub open spec fn write_once_1_req(s: Cpu, win: ISet<int>, p: u64) -> bool {
    once_req(s, win, p, 1)
}

pub open spec fn write_once_1_ens(s: Cpu, win: ISet<int>, p: u64, val: u64, s2: Cpu) -> bool {
    write_ens(s, win, p, 1, val, s2)
}

pub proof fn write_once_1_ok(s: Cpu, win: ISet<int>, rp: int, rv: int, s2: Cpu)
    requires
        write_once_1_req(s, win, s.r[rp]),
        write_once_1_asm(s, win, rp, rv, s2),
    ensures
        write_once_1_ens(s, win, s.r[rp], s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    write_ok(s, win, 1, rp, rv);
}

pub proof fn write_once_1_sat() -> (r: (Cpu, ISet<int>))
    ensures
        write_once_1_req(r.0, r.1, 0x1000),
        in_win(r.1, 0x1000, 1),
{
    win_witness(1)
}

#[verifier::external_body]
pub unsafe fn write_once_1(
    ptr: *mut u8,
    tmp: u64,
    Tracked(win): Tracked<&WinTok>,
    Tracked(h): Tracked<&mut CpuTok>,
)
    requires
        write_once_1_req(old(h)@, win@, ptr as usize as u64),
    ensures
        write_once_1_ens(old(h)@, win@, ptr as usize as u64, tmp, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/io/io_mem.rs:95 level=derived name=write_once_2
// 作用: 用一条 mov 指令写 2 个字节, 用于 2 字节的类型.
// 前提: 地址按 2 字节对齐 (这个函数里只有 debug_assert, IoMem 的安全方法会先检查). 这 2 个字节要么在有效的 MMIO 窗口内, 要么是调用者拥有的普通内存.
// 保证: 只写 tmp 的低 2 字节. 是 MMIO 时, 恰好产生一次 2 字节的设备写, 普通内存不变. 是普通内存时这 2 个字节变为写入值, 其他内存不变. 寄存器, 系统寄存器和标志位不变, preserves_flags 成立.
// 注意: 写入的值会让设备做什么不在规约之内. 例如让设备向内核内存做 DMA, 这要由调用者排除.
// 注意: 返回时写操作可能还没有到达设备. 与其他访问的先后取决于窗口的内存类型.
// 注意: 在 TDX 中这条指令可能触发 #VE, 由处理程序解码后模拟. nostack 与压入的异常帧不冲突, 因为 OSDK 用 no-redzone 编译内核.
pub open spec fn write_once_2_asm(s: Cpu, win: ISet<int>, rp: int, rv: int, s2: Cpu) -> bool {
    s2 == write_i(s, win, 2, rp, rv)  // mov [rp], {rv:x}
}

pub open spec fn write_once_2_req(s: Cpu, win: ISet<int>, p: u64) -> bool {
    once_req(s, win, p, 2)
}

pub open spec fn write_once_2_ens(s: Cpu, win: ISet<int>, p: u64, val: u64, s2: Cpu) -> bool {
    write_ens(s, win, p, 2, val, s2)
}

pub proof fn write_once_2_ok(s: Cpu, win: ISet<int>, rp: int, rv: int, s2: Cpu)
    requires
        write_once_2_req(s, win, s.r[rp]),
        write_once_2_asm(s, win, rp, rv, s2),
    ensures
        write_once_2_ens(s, win, s.r[rp], s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    write_ok(s, win, 2, rp, rv);
}

pub proof fn write_once_2_sat() -> (r: (Cpu, ISet<int>))
    ensures
        write_once_2_req(r.0, r.1, 0x1000),
        in_win(r.1, 0x1000, 2),
{
    win_witness(2)
}

#[verifier::external_body]
pub unsafe fn write_once_2(
    ptr: *mut u16,
    tmp: u64,
    Tracked(win): Tracked<&WinTok>,
    Tracked(h): Tracked<&mut CpuTok>,
)
    requires
        write_once_2_req(old(h)@, win@, ptr as usize as u64),
    ensures
        write_once_2_ens(old(h)@, win@, ptr as usize as u64, tmp, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/io/io_mem.rs:98 level=derived name=write_once_4
// 作用: 用一条 mov 指令写 4 个字节, 用于 4 字节的类型.
// 前提: 地址按 4 字节对齐 (这个函数里只有 debug_assert, IoMem 的安全方法会先检查). 这 4 个字节要么在有效的 MMIO 窗口内, 要么是调用者拥有的普通内存.
// 保证: 只写 tmp 的低 4 字节. 是 MMIO 时, 恰好产生一次 4 字节的设备写, 普通内存不变. 是普通内存时这 4 个字节变为写入值, 其他内存不变. 寄存器, 系统寄存器和标志位不变, preserves_flags 成立.
// 注意: 写入的值会让设备做什么不在规约之内. 例如让设备向内核内存做 DMA, 这要由调用者排除.
// 注意: 返回时写操作可能还没有到达设备. 与其他访问的先后取决于窗口的内存类型.
// 注意: 在 TDX 中这条指令可能触发 #VE, 由处理程序解码后模拟. nostack 与压入的异常帧不冲突, 因为 OSDK 用 no-redzone 编译内核.
pub open spec fn write_once_4_asm(s: Cpu, win: ISet<int>, rp: int, rv: int, s2: Cpu) -> bool {
    s2 == write_i(s, win, 4, rp, rv)  // mov [rp], {rv:e}
}

pub open spec fn write_once_4_req(s: Cpu, win: ISet<int>, p: u64) -> bool {
    once_req(s, win, p, 4)
}

pub open spec fn write_once_4_ens(s: Cpu, win: ISet<int>, p: u64, val: u64, s2: Cpu) -> bool {
    write_ens(s, win, p, 4, val, s2)
}

pub proof fn write_once_4_ok(s: Cpu, win: ISet<int>, rp: int, rv: int, s2: Cpu)
    requires
        write_once_4_req(s, win, s.r[rp]),
        write_once_4_asm(s, win, rp, rv, s2),
    ensures
        write_once_4_ens(s, win, s.r[rp], s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    write_ok(s, win, 4, rp, rv);
}

pub proof fn write_once_4_sat() -> (r: (Cpu, ISet<int>))
    ensures
        write_once_4_req(r.0, r.1, 0x1000),
        in_win(r.1, 0x1000, 4),
{
    win_witness(4)
}

#[verifier::external_body]
pub unsafe fn write_once_4(
    ptr: *mut u32,
    tmp: u64,
    Tracked(win): Tracked<&WinTok>,
    Tracked(h): Tracked<&mut CpuTok>,
)
    requires
        write_once_4_req(old(h)@, win@, ptr as usize as u64),
    ensures
        write_once_4_ens(old(h)@, win@, ptr as usize as u64, tmp, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/io/io_mem.rs:101 level=derived name=write_once_8
// 作用: 用一条 mov 指令写 8 个字节, 用于 8 字节的类型.
// 前提: 地址按 8 字节对齐 (这个函数里只有 debug_assert, IoMem 的安全方法会先检查). 这 8 个字节要么在有效的 MMIO 窗口内, 要么是调用者拥有的普通内存.
// 保证: 是 MMIO 时, 恰好产生一次 8 字节的设备写, 普通内存不变. 是普通内存时这 8 个字节变为写入值, 其他内存不变. 寄存器, 系统寄存器和标志位不变, preserves_flags 成立.
// 注意: 写入的值会让设备做什么不在规约之内. 例如让设备向内核内存做 DMA, 这要由调用者排除.
// 注意: 返回时写操作可能还没有到达设备. 与其他访问的先后取决于窗口的内存类型.
// 注意: 在 TDX 中这条指令可能触发 #VE, 由处理程序解码后模拟. nostack 与压入的异常帧不冲突, 因为 OSDK 用 no-redzone 编译内核.
pub open spec fn write_once_8_asm(s: Cpu, win: ISet<int>, rp: int, rv: int, s2: Cpu) -> bool {
    s2 == write_i(s, win, 8, rp, rv)  // mov [rp], {rv}
}

pub open spec fn write_once_8_req(s: Cpu, win: ISet<int>, p: u64) -> bool {
    once_req(s, win, p, 8)
}

pub open spec fn write_once_8_ens(s: Cpu, win: ISet<int>, p: u64, val: u64, s2: Cpu) -> bool {
    write_ens(s, win, p, 8, val, s2)
}

pub proof fn write_once_8_ok(s: Cpu, win: ISet<int>, rp: int, rv: int, s2: Cpu)
    requires
        write_once_8_req(s, win, s.r[rp]),
        write_once_8_asm(s, win, rp, rv, s2),
    ensures
        write_once_8_ens(s, win, s.r[rp], s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    write_ok(s, win, 8, rp, rv);
}

pub proof fn write_once_8_sat() -> (r: (Cpu, ISet<int>))
    ensures
        write_once_8_req(r.0, r.1, 0x1000),
        in_win(r.1, 0x1000, 8),
{
    win_witness(8)
}

#[verifier::external_body]
pub unsafe fn write_once_8(
    ptr: *mut u64,
    tmp: u64,
    Tracked(win): Tracked<&WinTok>,
    Tracked(h): Tracked<&mut CpuTok>,
)
    requires
        write_once_8_req(old(h)@, win@, ptr as usize as u64),
    ensures
        write_once_8_ens(old(h)@, win@, ptr as usize as u64, tmp, final(h)@),
{
    unimplemented!()
}

// ============================================================ string instructions
pub open spec fn step(rflags: u64) -> int {
    if rflags & DF == 0 { 1 } else { -1 }
}

/// Registers and owned memory after `k` iterations of `rep movsb`. `obs(j)` is
/// the byte the j-th load saw. Device accesses are described by `dev_trace`.
pub open spec fn movsb_iter(s: Cpu, k: nat, obs: spec_fn(int) -> u8) -> Cpu
    decreases k,
{
    if k == 0 {
        s
    } else {
        let t = movsb_iter(s, (k - 1) as nat, obs);
        let t = Cpu { mem: store_byte(t.mem, t.r[RDI] as int, obs(k - 1)), ..t };
        let t = setr(t, RDI, (t.r[RDI] + step(t.rflags)) as u64);
        let t = setr(t, RSI, (t.r[RSI] + step(t.rflags)) as u64);
        setr(t, RCX, (t.r[RCX] - 1) as u64)
    }
}

/// The same for `rep stosb`, which stores `al`.
pub open spec fn stosb_iter(s: Cpu, k: nat) -> Cpu
    decreases k,
{
    if k == 0 {
        s
    } else {
        let t = stosb_iter(s, (k - 1) as nat);
        let t = Cpu { mem: store_byte(t.mem, t.r[RDI] as int, low(t.r[RAX], 1) as u8), ..t };
        let t = setr(t, RDI, (t.r[RDI] + step(t.rflags)) as u64);
        setr(t, RCX, (t.r[RCX] - 1) as u64)
    }
}

pub proof fn movsb_iter_ok(s: Cpu, k: nat, obs: spec_fn(int) -> u8)
    requires
        k <= s.r[RCX],
        s.rflags & DF == 0,
        s.r[RDI] + s.r[RCX] <= u64::MAX,
        s.r[RSI] + s.r[RCX] <= u64::MAX,
    ensures
        ({
            let t = movsb_iter(s, k, obs);
            &&& t == (Cpu { r: t.r, mem: t.mem, ..s })
            &&& t.mem == copied(s.mem, s.r[RDI] as int, k, obs)
            &&& t.r[RDI] == s.r[RDI] + k
            &&& t.r[RSI] == s.r[RSI] + k
            &&& t.r[RCX] == s.r[RCX] - k
            &&& only_regs(s.r, t.r, iset![RDI, RSI, RCX])
        }),
    decreases k,
{
    if k > 0 {
        movsb_iter_ok(s, (k - 1) as nat, obs);
    }
}

pub proof fn stosb_iter_ok(s: Cpu, k: nat)
    requires
        k <= s.r[RCX],
        s.rflags & DF == 0,
        s.r[RDI] + s.r[RCX] <= u64::MAX,
    ensures
        ({
            let t = stosb_iter(s, k);
            &&& t == (Cpu { r: t.r, mem: t.mem, ..s })
            &&& t.mem == copied(s.mem, s.r[RDI] as int, k, |i: int| low(s.r[RAX], 1) as u8)
            &&& t.r[RDI] == s.r[RDI] + k
            &&& t.r[RCX] == s.r[RCX] - k
            &&& only_regs(s.r, t.r, iset![RDI, RCX])
        }),
    decreases k,
{
    if k > 0 {
        stosb_iter_ok(s, (k - 1) as nat);
        assert(stosb_iter(s, (k - 1) as nat).r[RAX] == s.r[RAX]);
    }
}

/// The access `e` stores byte `b` at `a`.
pub open spec fn stores(e: Io, a: int, b: u8) -> bool {
    match e {
        Io::Store { addr, size, val } => addr <= a < addr + size && (val / pow256(
            (a - addr) as nat,
        )) % 256 == b,
        _ => false,
    }
}

/// The access `e` loads byte `b` from `a`.
pub open spec fn loads(e: Io, a: int, b: u8) -> bool {
    match e {
        Io::Load { addr, size, val } => addr <= a < addr + size && (val / pow256(
            (a - addr) as nat,
        )) % 256 == b,
        _ => false,
    }
}

/// Stores stay in the `k` completed bytes and carry the copied values. Loads
/// stay in the source range; byte `k` may have been loaded before a fault.
pub open spec fn event_ok(
    e: Io,
    win: ISet<int>,
    dst: int,
    src: int,
    k: nat,
    n: nat,
    obs: spec_fn(int) -> u8,
) -> bool {
    match e {
        Io::Store { addr, size, val } => {
            &&& size > 0 && in_win(win, addr, size as int)
            &&& dst <= addr && addr + size <= dst + k
            &&& forall|a: int| addr <= a < addr + size ==> #[trigger] stores(e, a, obs(a - dst))
        },
        Io::Load { addr, size, val } => {
            &&& size > 0 && in_win(win, addr, size as int)
            &&& src <= addr && addr + size <= src + n
        },
    }
}

pub open spec fn stored(ext: Seq<Io>, a: int, b: u8) -> bool {
    exists|i: int| 0 <= i < ext.len() && #[trigger] stores(ext[i], a, b)
}

pub open spec fn loaded(ext: Seq<Io>, a: int, b: u8) -> bool {
    exists|i: int| 0 <= i < ext.len() && #[trigger] loads(ext[i], a, b)
}

/// Device accesses made while copying `k` of `n` bytes. The hardware chooses
/// their number and widths; every device byte is covered.
pub open spec fn dev_trace(
    ext: Seq<Io>,
    win: ISet<int>,
    dst: int,
    src: int,
    k: nat,
    n: nat,
    obs: spec_fn(int) -> u8,
) -> bool {
    &&& forall|i: int| 0 <= i < ext.len() ==> event_ok(#[trigger] ext[i], win, dst, src, k, n, obs)
    &&& in_win(win, dst, n as int) ==> forall|j: int|
        0 <= j < k ==> stored(ext, dst + j, #[trigger] obs(j))
    &&& in_win(win, src, n as int) ==> forall|j: int|
        0 <= j < k ==> loaded(ext, src + j, #[trigger] obs(j))
}

/// `rep movsb` that stops after `k` of `rcx` bytes.
pub open spec fn rep_movsb_i(
    s: Cpu,
    win: ISet<int>,
    k: nat,
    obs: spec_fn(int) -> u8,
    ext: Seq<Io>,
    s2: Cpu,
) -> bool {
    let (dst, src, n) = (s.r[RDI] as int, s.r[RSI] as int, s.r[RCX] as nat);
    &&& k <= n
    &&& obs_ok(s.mem, dst, src, k, obs)
    &&& dev_trace(ext, win, dst, src, k, n, obs)
    &&& s2 == (Cpu { io: s.io + ext, ..movsb_iter(s, k, obs) })
}

/// What `k` copied bytes mean for memory and devices.
pub open spec fn copy_ens(
    s: Cpu,
    win: ISet<int>,
    dst: int,
    src: int,
    k: nat,
    n: nat,
    obs: spec_fn(int) -> u8,
    s2: Cpu,
) -> bool {
    &&& mem_frame(s.mem, s2.mem, dst, k as int)
    &&& owns(s.mem, dst, n as int) ==> forall|j: int|
        0 <= j < k ==> #[trigger] s2.mem[dst + j] == obs(j)
    &&& owns(s.mem, src, n as int) && disjoint(dst, src, n as int) ==> forall|j: int|
        0 <= j < k ==> #[trigger] obs(j) == s.mem[src + j]
    &&& s.io.is_prefix_of(s2.io)
    &&& dev_trace(s2.io.skip(s.io.len() as int), win, dst, src, k, n, obs)
    &&& owns(s.mem, dst, n as int) && owns(s.mem, src, n as int) ==> s2.io == s.io
}

pub proof fn rep_movsb_ok(
    s: Cpu,
    win: ISet<int>,
    k: nat,
    obs: spec_fn(int) -> u8,
    ext: Seq<Io>,
    s2: Cpu,
)
    requires
        rep_movsb_i(s, win, k, obs, ext, s2),
        s.rflags & DF == 0,
        win_ok(win, s.mem),
        s.r[RDI] + s.r[RCX] <= u64::MAX,
        s.r[RSI] + s.r[RCX] <= u64::MAX,
    ensures
        copy_ens(s, win, s.r[RDI] as int, s.r[RSI] as int, k, s.r[RCX] as nat, obs, s2),
        s2 == (Cpu { r: s2.r, mem: s2.mem, io: s2.io, ..s }),
        s2.r[RDI] == s.r[RDI] + k,
        s2.r[RSI] == s.r[RSI] + k,
        s2.r[RCX] == s.r[RCX] - k,
        only_regs(s.r, s2.r, iset![RDI, RSI, RCX]),
{
    let (dst, src, n) = (s.r[RDI] as int, s.r[RSI] as int, s.r[RCX] as int);
    movsb_iter_ok(s, k, obs);
    copied_ok(s.mem, dst, k, obs);
    assert(s2.io.skip(s.io.len() as int) =~= ext);
    if owns(s.mem, dst, n) {
        assert forall|j: int| 0 <= j < k implies #[trigger] s2.mem[dst + j] == obs(j) by {
            assert(s.mem.dom().contains(dst + j));
        }
    }
    if owns(s.mem, src, n) && disjoint(dst, src, n) {
        assert forall|j: int| 0 <= j < k implies #[trigger] obs(j) == s.mem[src + j] by {
            assert(s.mem.dom().contains(src + j));
            copied_ok(s.mem, dst, j as nat, obs);
        }
    }
    if owns(s.mem, dst, n) && owns(s.mem, src, n) && ext.len() > 0 {
        assert(event_ok(ext[0], win, dst, src, k, n as nat, obs));
        let a = match ext[0] {
            Io::Store { addr, .. } => addr,
            Io::Load { addr, .. } => addr,
        };
        assert(win.contains(a) && s.mem.dom().contains(a));
    }
    if ext.len() == 0 {
        assert(s.io + ext =~= s.io);
    }
}

/// Device stores made by `rep stosb`: all bytes are `v`.
pub open spec fn fill_trace(ext: Seq<Io>, win: ISet<int>, dst: int, n: nat, v: u8) -> bool {
    dev_trace(ext, win, dst, dst, n, n, |j: int| v) && forall|i: int|
        0 <= i < ext.len() ==> (#[trigger] ext[i]) is Store
}

// @site src/arch/x86/io/io_mem.rs:114 level=derived name=copy_mmio
// 作用: 用 rep movsb 在 MMIO 与普通内存之间复制 count 个字节. copy_from_mmio 和 copy_to_mmio 共用这个宏.
// 前提: 源和目的各自要么整个在有效的 MMIO 窗口内, 要么是调用者拥有的内存; 不越过地址空间末尾; 进入时 DF = 0 (Rust 的调用约定保证).
// 保证: 目的是普通内存时, 第 j 个字节变为读源得到的第 j 个字节, 其他内存不变. 源是普通内存且两段不重叠时, 读到的就是它原来的内容. 是 MMIO 的一边, 每个字节都被访问到, 访问不超出范围, 写入设备的字节等于从源读到的字节.
// 保证: 只改动 rdi, rsi, rcx, 都已声明为输出. 标志位不变, preserves_flags 成立.
// 注意: 对设备用多宽的访问, 分几次访问, 由硬件和窗口的内存类型决定, 规约不作保证. 要求固定访问宽度的寄存器不能用这个函数.
// 注意: 宏在 count = 0 时直接返回. 这个判断对正确性不是必需的, rcx = 0 时 rep movsb 什么都不做.
// 注意: 源码的安全说明没有提重叠. 一边是 MMIO, 一边是普通内存时, 不会重叠. 重叠时按地址从低到高逐字节复制, 后面读到的可能是刚写入的字节.
// 注意: 在 TDX 中走另一条路径 (cvm.rs), 不执行这条指令.
pub open spec fn copy_mmio_asm(
    s: Cpu,
    win: ISet<int>,
    obs: spec_fn(int) -> u8,
    ext: Seq<Io>,
    s2: Cpu,
) -> bool {
    rep_movsb_i(s, win, s.r[RCX] as nat, obs, ext, s2)  // rep movsb
}

pub open spec fn copy_side(s: Cpu, win: ISet<int>, a: u64, n: u64) -> bool {
    a + n <= u64::MAX && (owns(s.mem, a as int, n as int) || in_win(win, a as int, n as int))
}

pub open spec fn copy_mmio_req(s: Cpu, win: ISet<int>, dst: u64, src: u64, n: u64) -> bool {
    &&& s.rflags & DF == 0
    &&& win_ok(win, s.mem)
    &&& copy_side(s, win, dst, n)
    &&& copy_side(s, win, src, n)
}

pub open spec fn copy_mmio_ens(
    s: Cpu,
    win: ISet<int>,
    dst: u64,
    src: u64,
    n: u64,
    obs: spec_fn(int) -> u8,
    s2: Cpu,
) -> bool {
    &&& s2 == (Cpu { r: s2.r, mem: s2.mem, io: s2.io, ..s })
    &&& only_regs(s.r, s2.r, iset![RDI, RSI, RCX])
    &&& copy_ens(s, win, dst as int, src as int, n as nat, n as nat, obs, s2)
}

pub proof fn copy_mmio_ok(s: Cpu, win: ISet<int>, obs: spec_fn(int) -> u8, ext: Seq<Io>, s2: Cpu)
    requires
        copy_mmio_req(s, win, s.r[RDI], s.r[RSI], s.r[RCX]),
        copy_mmio_asm(s, win, obs, ext, s2),
    ensures
        copy_mmio_ens(s, win, s.r[RDI], s.r[RSI], s.r[RCX], obs, s2),
        only_regs(s.r, s2.r, iset![RDI, RSI, RCX]),
{
    rep_movsb_ok(s, win, s.r[RCX] as nat, obs, ext, s2);
}

/// A window at 0x1000 and 64 owned bytes at 0x2000.
pub proof fn copy_witness() -> (r: (Cpu, ISet<int>))
    ensures
        copy_mmio_req(r.0, r.1, 0x2000, 0x1000, 64),
        in_win(r.1, 0x1000, 64),
{
    assert(2u64 & 0x400 == 0) by (bit_vector);
    let s = Cpu { mem: IMap::new(|i: int| 0x2000 <= i < 0x2040, |i: int| 0u8), ..cpu0() };
    (s, ISet::new(|i: int| 0x1000 <= i < 0x1040))
}

pub proof fn copy_mmio_sat() -> (r: (Cpu, ISet<int>))
    ensures
        copy_mmio_req(r.0, r.1, 0x2000, 0x1000, 64),
{
    copy_witness()
}

#[verifier::external_body]
pub unsafe fn copy_mmio(
    dst: *mut u8,
    src: *const u8,
    count: usize,
    Tracked(win): Tracked<&WinTok>,
    Tracked(h): Tracked<&mut CpuTok>,
) -> (obs: Ghost<spec_fn(int) -> u8>)
    requires
        copy_mmio_req(old(h)@, win@, dst as usize as u64, src as usize as u64, count as u64),
    ensures
        copy_mmio_ens(
            old(h)@,
            win@,
            dst as usize as u64,
            src as usize as u64,
            count as u64,
            obs@,
            final(h)@,
        ),
{
    unimplemented!()
}

// @site src/arch/x86/io/io_mem.rs:131 level=derived name=memset_mmio
// 作用: 用 rep stosb 把 MMIO 中的 count 个字节都写成 value.
// 前提: 目的要么整个在有效的 MMIO 窗口内, 要么是调用者拥有的内存; 不越过地址空间末尾; 进入时 DF = 0 (Rust 的调用约定保证).
// 保证: 是 MMIO 时, 每个字节都被写成 value, 写不超出范围, 没有读. 是普通内存时, 这 count 个字节都变为 value, 其他内存不变.
// 保证: 只改动 rdi 和 rcx, 都已声明为输出. al 是输入, 不变. 标志位不变, preserves_flags 成立.
// 注意: 对设备用多宽的访问, 分几次访问, 由硬件和窗口的内存类型决定, 规约不作保证.
// 注意: 在 TDX 中走另一条路径 (cvm.rs), 不执行这条指令.
pub open spec fn memset_mmio_asm(s: Cpu, win: ISet<int>, ext: Seq<Io>, s2: Cpu) -> bool {
    // rep stosb
    &&& fill_trace(ext, win, s.r[RDI] as int, s.r[RCX] as nat, low(s.r[RAX], 1) as u8)
    &&& s2 == (Cpu { io: s.io + ext, ..stosb_iter(s, s.r[RCX] as nat) })
}

pub open spec fn memset_mmio_req(s: Cpu, win: ISet<int>, dst: u64, n: u64) -> bool {
    &&& s.rflags & DF == 0
    &&& win_ok(win, s.mem)
    &&& copy_side(s, win, dst, n)
}

pub open spec fn memset_mmio_ens(s: Cpu, win: ISet<int>, dst: u64, v: u8, n: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { r: s2.r, mem: s2.mem, io: s2.io, ..s })
    &&& only_regs(s.r, s2.r, iset![RDI, RCX])
    &&& mem_frame(s.mem, s2.mem, dst as int, n as int)
    &&& s.io.is_prefix_of(s2.io)
    &&& fill_trace(s2.io.skip(s.io.len() as int), win, dst as int, n as nat, v)
    &&& owns(s.mem, dst as int, n as int) ==> s2.io == s.io && forall|i: int|
        dst <= i < dst + n ==> #[trigger] s2.mem[i] == v
}

pub proof fn memset_mmio_ok(s: Cpu, win: ISet<int>, ext: Seq<Io>, s2: Cpu)
    requires
        memset_mmio_req(s, win, s.r[RDI], s.r[RCX]),
        memset_mmio_asm(s, win, ext, s2),
    ensures
        memset_mmio_ens(s, win, s.r[RDI], low(s.r[RAX], 1) as u8, s.r[RCX], s2),
        only_regs(s.r, s2.r, iset![RDI, RCX]),
{
    let (dst, n, v) = (s.r[RDI] as int, s.r[RCX] as nat, low(s.r[RAX], 1) as u8);
    stosb_iter_ok(s, n);
    copied_ok(s.mem, dst, n, |i: int| v);
    assert(s2.io.skip(s.io.len() as int) =~= ext);
    if owns(s.mem, dst, n as int) {
        if ext.len() > 0 {
            assert(event_ok(ext[0], win, dst, dst, n, n, |j: int| v));
            let a = ext[0]->Store_addr;
            assert(win.contains(a) && s.mem.dom().contains(a));
        }
        assert(s.io + ext =~= s.io);
        assert forall|i: int| dst <= i < dst + n implies #[trigger] s2.mem[i] == v by {
            assert(s.mem.dom().contains(i));
        }
    }
}

pub proof fn memset_mmio_sat() -> (r: (Cpu, ISet<int>))
    ensures
        memset_mmio_req(r.0, r.1, 0x1000, 64),
        in_win(r.1, 0x1000, 64),
{
    copy_witness()
}

#[verifier::external_body]
pub unsafe fn memset_mmio(
    dst: *mut u8,
    value: u8,
    count: usize,
    Tracked(win): Tracked<&WinTok>,
    Tracked(h): Tracked<&mut CpuTok>,
)
    requires
        memset_mmio_req(old(h)@, win@, dst as usize as u64, count as u64),
    ensures
        memset_mmio_ens(
            old(h)@,
            win@,
            dst as usize as u64,
            value,
            count as u64,
            final(h)@,
        ),
{
    unimplemented!()
}

// ============================================================ interrupts
/// Memory that interrupt handlers on this CPU may write.
pub uninterp spec fn irq_shared() -> ISet<int>;

/// `t` is a state in which the interrupted code may resume from `s`: iretq
/// restores registers and flags, handlers wrote only shared memory. Handlers drop
/// their guards before they return. Nothing is said about the other parts.
pub open spec fn resumed(s: Cpu, t: Cpu) -> bool {
    &&& cpu_kept(s, t)
    &&& t.r == s.r
    &&& t.rflags == s.rflags
    &&& t.mem.dom() == s.mem.dom()
    &&& forall|a: int| !irq_shared().contains(a) ==> #[trigger] t.mem[a] == s.mem[a]
}

// @site src/arch/x86/irq/ops.rs:36 level=derived name=enable_local_and_halt
// 作用: 开中断并让 CPU 停下, 直到有中断把它唤醒.
// 前提: 进入时 IF = 0; 调用者可以接受中断处理程序在这里运行, 也就是没有别的代码还依赖中断关闭.
// 保证: 返回时 IF = 1, 其他标志位和寄存器不变. 不在 TDX 客户机中时, 停机之前没有可屏蔽中断插进来, 所以之前没处理的中断一定会唤醒 CPU, 不会丢失唤醒. 中断处理程序可能写过的内存不作保证, 其他内存不变. GS 基址若原来正确, 返回后仍正确, 依赖中断关闭的代码仍然没有, 所以重新关中断后可以再次调用.
// 注意: 在 TDX 客户机中 (feature cvm_guest), 即使进入时 IF = 0 也可能丢失唤醒. hlt 触发 #VE, 此时 IF 已经是 1, trap_handler 因此先调用 enable_local_if 开中断, 然后才由 tdx-guest 发出 HLT 的 TDVMCALL. 中断若在这两步之间到来, 就在停机之前处理完了, CPU 仍会停下, 直到下一个中断. 源码注释的保证在这里不成立. 下面的 halt_lost_wakeup_tdx 给出了例子.
// 注意: "没有别的代码还依赖中断关闭" 写成幽灵量 IRQ_OFF_USERS = 0. 它数的是本 CPU 上还依赖中断关闭的守卫和调用者. 违反时处理程序可能改动别的代码正在用的数据, 或者死锁, 模型只记这个数, 不推导这些后果. halt_cpu 先用 forget 丢掉自己的守卫, 前面的 might_sleep 已检查没有别的守卫. 汇编规约都不增减这个数, 增减要由 disable_local 和守卫的规约给出, 这里还没有.
// 注意: nomem 不成立. 中断处理程序在 hlt 处运行, 会读写内存, 编译器却可以认为内存没有被访问过. 下面的 halt_nomem_false 给出了内存改变的例子. 用同样选项编译的小程序中, 等待普通静态变量的循环只读一次变量, 之后不再读; 去掉 nomem 就每次都读.
// 注意: 现有的三个调用者不受影响. timer/apic.rs 用 Once, kernel/tsc.rs 用原子变量, task/preempt/mod.rs 的 halt_cpu 自己不等待变量, 外层的空闲循环 (kernel/core/src/init.rs) 等的是 Once 和进程状态中的原子变量. 建议去掉 nomem.
// 注意: IF 从 0 变为 1. Rust 参考中 preserves_flags 只要求保持算术状态标志 (以及浮点状态), 不包括 IF, 所以这一项按字面没有违反.
// 注意: 函数没有标为 unsafe, 也没有检查 IF = 0, 源码的 FIXME 承认应当标为 unsafe. IF 已经是 1 时, 中断可以在 sti 与 hlt 之间到来, 下面的 halt_lost_wakeup 说明这时会丢失唤醒. 现有的三个调用者进入时 IF 都是 0.
// 注意: 只有 sti 之后的一条指令不响应可屏蔽中断. NMI 不受这个限制, 它若恰好在两条指令之间到来, 是否仍有保护, 规约没有涵盖.
// 注意: 唤醒 CPU 的也可能是 NMI 等其他事件, 所以返回不代表等待的条件已经成立, 调用者要重新检查. 处理程序若切换任务, 返回时可能已在另一个 CPU 上, 所以除了上面说的两条, 规约没有对系统寄存器等每 CPU 状态作保证.
/// Whether this kernel runs as a TDX guest.
pub uninterp spec fn tdx_guest() -> bool;

/// `early`: a maskable interrupt was taken after `sti` but before the CPU halts.
pub open spec fn enable_local_and_halt_asm(s: Cpu, tdx: bool, early: bool, s2: Cpu) -> bool {
    let t = Cpu { rflags: s.rflags | IF, ..s };  // sti
    // The shadow of sti covers the next boundary only if IF was 0. In a TDX guest
    // hlt raises #VE, whose handler enables interrupts before it halts.
    &&& s.rflags & IF == 0 && !tdx ==> !early
    &&& resumed(t, s2)  // hlt, handler, iretq
}

pub open spec fn enable_local_and_halt_req(s: Cpu) -> bool {
    s.rflags & IF == 0 && s.sys[IRQ_OFF_USERS] == 0
}

pub open spec fn enable_local_and_halt_ens(s: Cpu, tdx: bool, early: bool, s2: Cpu) -> bool {
    &&& !tdx ==> !early
    &&& cpu_kept(s, s2)
    &&& s2.sys[IRQ_OFF_USERS] == 0
    &&& s2.r == s.r
    &&& s2.rflags & IF == IF
    &&& s2.rflags & !IF == s.rflags & !IF
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|a: int| !irq_shared().contains(a) ==> #[trigger] s2.mem[a] == s.mem[a]
}

pub proof fn enable_local_and_halt_ok(s: Cpu, tdx: bool, early: bool, s2: Cpu)
    requires
        enable_local_and_halt_req(s),
        enable_local_and_halt_asm(s, tdx, early, s2),
    ensures
        enable_local_and_halt_ens(s, tdx, early, s2),
        s2.rflags & ARITH_FLAGS == s.rflags & ARITH_FLAGS,
        only_regs(s.r, s2.r, iset![]),
{
    let f = s.rflags;
    assert((f | 0x200) & 0x200 == 0x200) by (bit_vector);
    assert((f | 0x200) & !0x200u64 == f & !0x200u64) by (bit_vector);
    assert((f | 0x200) & 0x8D5 == f & 0x8D5) by (bit_vector);
}

pub proof fn enable_local_and_halt_sat() -> (r: (Cpu, Cpu))
    ensures
        enable_local_and_halt_req(r.0),
        enable_local_and_halt_asm(r.0, false, false, r.1),
{
    assert(2u64 & 0x200 == 0) by (bit_vector);
    let s = cpu0();
    (s, Cpu { rflags: s.rflags | IF, ..s })
}

/// `nomem` is false: owned memory that handlers share may differ afterwards.
pub proof fn halt_nomem_false(s: Cpu, a: int, v: u8) -> (s2: Cpu)
    requires
        enable_local_and_halt_req(s),
        s.mem.dom().contains(a),
        irq_shared().contains(a),
        v != s.mem[a],
    ensures
        enable_local_and_halt_asm(s, false, false, s2),
        s2.mem != s.mem,
{
    let s2 = Cpu { rflags: s.rflags | IF, mem: s.mem.insert(a, v), ..s };
    assert(s2.mem.dom() =~= s.mem.dom());
    assert(s2.mem[a] == v);
    s2
}

/// Without the precondition an interrupt may be handled before `hlt`.
pub proof fn halt_lost_wakeup() -> (r: (Cpu, Cpu))
    ensures
        !enable_local_and_halt_req(r.0),
        enable_local_and_halt_asm(r.0, false, true, r.1),
{
    assert(0x202u64 & 0x200 != 0) by (bit_vector);
    let s = Cpu { rflags: 0x202, ..cpu0() };
    (s, Cpu { rflags: s.rflags | IF, ..s })
}

/// In a TDX guest an interrupt may be handled before the halt even if IF was 0.
pub proof fn halt_lost_wakeup_tdx() -> (r: (Cpu, Cpu))
    ensures
        enable_local_and_halt_req(r.0),
        enable_local_and_halt_asm(r.0, true, true, r.1),
{
    enable_local_and_halt_sat()
}

#[verifier::external_body]
pub fn enable_local_and_halt(Tracked(h): Tracked<&mut CpuTok>) -> (early: Ghost<bool>)
    requires
        enable_local_and_halt_req(old(h)@),
    ensures
        enable_local_and_halt_ens(old(h)@, tdx_guest(), early@, final(h)@),
{
    unimplemented!()
}

// ============================================================ fallible user access
/// `s` with the per-CPU system state of `t`. Handling a page fault changes CR2,
/// and may sleep and resume on another CPU. The FPU then holds another task's
/// state: it is saved before the switch and reloaded only on return to user mode.
pub open spec fn percpu(s: Cpu, t: Cpu) -> Cpu {
    Cpu {
        sys: t.sys,
        fpu: t.fpu,
        vmcs: t.vmcs,
        vmcs_ptr: t.vmcs_ptr,
        vmx_on: t.vmx_on,
        ..s
    }
}

/// Without user addresses there is no page fault, so that state is unchanged.
pub open spec fn percpu_ok(s: Cpu, t: Cpu, kernel_only: bool) -> bool {
    cpu_kept(s, t) && (kernel_only ==> percpu(s, t) == s)
}

/// Code addresses named in `.ex_table`.
pub ghost enum Label {
    Move,
    MemcpyExit,
    Set,
    MemsetExit,
    Load,
    LoadFault,
    Cmpxchg,
    CmpxchgFault,
}

/// Where the linker put each label.
pub uninterp spec fn sym(l: Label) -> int;

/// The linked exception table: (faulting instruction, recovery address).
pub type ExTable = Seq<(int, int)>;

/// Shows the contents of the table in the running image.
pub type ExTok = Token<ExTable>;

/// `ExTable::find_recovery_inst_addr`: the first matching item.
pub open spec fn recovery(t: ExTable, ip: int) -> Option<int>
    decreases t.len(),
{
    if t.len() == 0 {
        None
    } else if t[0].0 == ip {
        Some(t[0].1)
    } else {
        recovery(t.drop_first(), ip)
    }
}

/// An unresolved user page fault at `ip` resumes at `fix`.
pub open spec fn has_fixup(t: ExTable, ip: Label, fix: Label) -> bool {
    recovery(t, sym(ip)) == Some(sym(fix))
}

/// The table of the x86-64 kernel: these four items. Their order does not matter.
pub open spec fn linked_ex() -> ExTable {
    seq![
        (sym(Label::Move), sym(Label::MemcpyExit)),
        (sym(Label::Set), sym(Label::MemsetExit)),
        (sym(Label::Load), sym(Label::LoadFault)),
        (sym(Label::Cmpxchg), sym(Label::CmpxchgFault)),
    ]
}

/// One table meets all four preconditions, as the labels are different addresses.
pub proof fn linked_ex_ok()
    requires
        sym(Label::Move) != sym(Label::Set),
        sym(Label::Move) != sym(Label::Load),
        sym(Label::Move) != sym(Label::Cmpxchg),
        sym(Label::Set) != sym(Label::Load),
        sym(Label::Set) != sym(Label::Cmpxchg),
        sym(Label::Load) != sym(Label::Cmpxchg),
    ensures
        has_fixup(linked_ex(), Label::Move, Label::MemcpyExit),
        has_fixup(linked_ex(), Label::Set, Label::MemsetExit),
        has_fixup(linked_ex(), Label::Load, Label::LoadFault),
        has_fixup(linked_ex(), Label::Cmpxchg, Label::CmpxchgFault),
{
    reveal_with_fuel(recovery, 5);
    let (t0, t1) = (linked_ex(), linked_ex().drop_first());
    let (t2, t3) = (t1.drop_first(), t1.drop_first().drop_first());
    assert(t1[0] == t0[1] && t2[0] == t0[2] && t3[0] == t0[3]);
}

pub open spec fn fallible_req(s: Cpu) -> bool {
    s.rflags & DF == 0 && no_user_owned(s.mem)
}

/// A CPU that owns the 4 zero bytes at 0xffff_ffff_8000_0000.
pub proof fn fallible_witness() -> (s: Cpu)
    ensures
        fallible_req(s),
        owns(s.mem, 0xffff_ffff_8000_0000, 4),
        rd(s.mem, 0xffff_ffff_8000_0000, 4) == 0,
        s.r[RDI] == 0xffff_ffff_8000_0000,
        s.r[RSI] == 0 && s.r[RDX] == 1,
        0xffff_ffff_8000_0000 >= max_user(),
        is_user(0, 1),
{
    axiom_max_user();
    assert(2u64 & 0x400 == 0) by (bit_vector);
    reveal_with_fuel(rd, 5);
    let p = 0xffff_ffff_8000_0000u64;
    Cpu {
        r: cpu0().r.insert(RDI, p).insert(RDX, 1),
        mem: IMap::new(|i: int| p <= i < p + 4, |i: int| 0u8),
        ..cpu0()
    }
}

// @site src/arch/x86/mm/util.rs:3 level=derived name=memcpy_fallible
// 作用: 用 rep movsb 复制 size 字节. 源或目的可以是用户内存. 遇到处理不了的缺页就停下, 返回还没有复制的字节数.
// 前提: 源和目的各自是下列之一: 调用者拥有的内核内存, 有效的 MMIO 窗口, 与别人共享的内核映射, 或整个在用户空间. 进入时 DF = 0 (调用约定保证); 异常表中有这条指令的表项.
// 保证: 返回值 r <= size, 前 size - r 个字节已复制, 目的中这一段以外的内存不变. 目的是调用者拥有的内存时, 写入的就是从源读到的字节. 源也是调用者拥有的内存且两段不重叠时, 读到的就是它原来的内容. 两边都不在用户空间时 r = 0, 并且系统寄存器, 浮点状态等每 CPU 状态不变. 只改动 rax, rcx, rsi, rdi, 都是调用者保存的寄存器. 标志位不变.
// 注意: 用户内存和共享内存随时可能被改写, 所以读到的内容只知道是"某个时刻的值", 写进去的内容不作保证.
// 注意: 有用户地址时可能发生缺页. 处理程序会改 CR2, 也可能睡眠. 睡眠时任务切换会换掉浮点寄存器, 醒来时也可能在别的 CPU 上. 所以这时规约对每 CPU 状态和浮点状态不作保证, 只保证 GS 基址若原来正确则仍正确, IRQ_OFF_USERS 不变.
// 注意: rep 指令可以在两次迭代之间被中断. 中断引起的任务切换没有建模, 所以每 CPU 状态和浮点状态不变这一条, 要求途中没有因中断而切换任务.
// 注意: 两段内存可以重叠. .S 文件的头部注释禁止虚拟地址重叠, 但 mm/io 的文档不禁止, 安全的 VmSpace::reader_writer 加上 read_fallible 就会以相同的源和目的调用它. 重叠时返回值和内存范围的保证仍成立, 只是后面读到的可能是刚写入的字节.
// 注意: 缺页时 rcx 等于最后一次成功迭代之后的值, 这是 SDM 对 REP 前缀的规定, 所以返回值准确.
// 注意: copy_from_mmio_fallible 用它从 MMIO 读到用户内存. 写用户内存缺页时, 这个字节可能已经从设备读出, 重试会再读一次, 放弃则会丢掉. 对读取有副作用的寄存器 (如 FIFO) 会丢数据.
// 注意: 异常表的内容由令牌 ExTok 给出, 前提 has_fixup 要求按源码的查找方法能找到正确的恢复地址. 表项由同一个 .S 文件放进 .ex_table 段, 链接脚本保留这个段. 没有表项或没有注入缺页处理函数时, 处理不了的缺页会 panic; 转写对没有正确表项的情形不作任何描述.
// 注意: 内核没有开启 SMAP, 所以这里没有 stac/clac. 将来开启时这四个文件都要改.
/// Runs until `rcx` is 0 or an access of byte `k` ends in the fixup.
pub open spec fn memcpy_fallible_asm(
    s: Cpu,
    win: ISet<int>,
    ex: ExTable,
    k: nat,
    obs: spec_fn(int) -> u8,
    ext: Seq<Io>,
    t: Cpu,
    s2: Cpu,
) -> bool {
    let (dst, src) = (s.r[RDI] as int, s.r[RSI] as int);
    let s1 = setr(s, RCX, s.r[RDX]);  // mov rcx, rdx
    let e = Cpu { io: s.io + ext, ..movsb_iter(s1, k, obs) };
    &&& rep_movsb_i(s1, win, k, obs, ext, e)  // rep movsb
    &&& k < s.r[RDX] ==> may_fault(dst + k) || may_fault(src + k)
    &&& percpu_ok(s, t, dst >= max_user() && src >= max_user())
    // Without the right table entry nothing is known after a fault.
    &&& k == s.r[RDX] || has_fixup(ex, Label::Move, Label::MemcpyExit) ==> s2 == percpu(
        setr(e, RAX, e.r[RCX]),  // mov rax, rcx; ret
        t,
    )
}

/// User memory, shared or owned kernel memory, or a device window.
pub open spec fn fallible_side(s: Cpu, win: ISet<int>, a: u64, n: u64) -> bool {
    &&& a + n <= u64::MAX
    &&& accessible(s.mem, a as int, n as int) || (a >= max_user() && in_win(win, a as int, n as int))
}

pub open spec fn memcpy_fallible_req(
    s: Cpu,
    win: ISet<int>,
    ex: ExTable,
    dst: u64,
    src: u64,
    n: u64,
) -> bool {
    &&& fallible_req(s)
    &&& has_fixup(ex, Label::Move, Label::MemcpyExit)
    &&& win_ok(win, s.mem)
    &&& fallible_side(s, win, dst, n)
    &&& fallible_side(s, win, src, n)
}

pub open spec fn memcpy_fallible_ens(
    s: Cpu,
    win: ISet<int>,
    dst: u64,
    src: u64,
    n: u64,
    ret: u64,
    obs: spec_fn(int) -> u8,
    s2: Cpu,
) -> bool {
    let kernel_only = dst >= max_user() && src >= max_user();
    &&& ret <= n
    &&& kernel_only ==> ret == 0
    &&& s2 == percpu(Cpu { r: s2.r, mem: s2.mem, io: s2.io, ..s }, s2)
    &&& only_regs(s.r, s2.r, iset![RAX, RCX, RSI, RDI])
    &&& percpu_ok(s, s2, kernel_only)
    &&& copy_ens(s, win, dst as int, src as int, (n - ret) as nat, n as nat, obs, s2)
}

pub proof fn memcpy_fallible_ok(
    s: Cpu,
    win: ISet<int>,
    ex: ExTable,
    k: nat,
    obs: spec_fn(int) -> u8,
    ext: Seq<Io>,
    t: Cpu,
    s2: Cpu,
)
    requires
        memcpy_fallible_req(s, win, ex, s.r[RDI], s.r[RSI], s.r[RDX]),
        memcpy_fallible_asm(s, win, ex, k, obs, ext, t, s2),
    ensures
        memcpy_fallible_ens(s, win, s.r[RDI], s.r[RSI], s.r[RDX], s2.r[RAX], obs, s2),
        only_regs(s.r, s2.r, iset![RAX, RCX, RSI, RDI]),
{
    let s1 = setr(s, RCX, s.r[RDX]);
    let e = Cpu { io: s.io + ext, ..movsb_iter(s1, k, obs) };
    rep_movsb_ok(s1, win, k, obs, ext, e);
}

pub open spec fn memcpy_ex() -> ExTable {
    seq![(sym(Label::Move), sym(Label::MemcpyExit))]
}

/// Copying one byte from user address 0 to owned memory faults at once.
pub proof fn memcpy_fallible_sat() -> (r: (Cpu, Cpu))
    ensures
        memcpy_fallible_req(r.0, iset![], memcpy_ex(), r.0.r[RDI], 0, 1),
        memcpy_fallible_asm(r.0, iset![], memcpy_ex(), 0, |i: int| 0u8, Seq::empty(), r.0, r.1),
{
    let s = fallible_witness();
    let e = Cpu { io: s.io + Seq::<Io>::empty(), ..setr(s, RCX, 1) };
    assert(owns(s.mem, s.r[RDI] as int, 1));
    let s2 = percpu(setr(e, RAX, 1), s);
    (s, s2)
}

/// A fault at the destination is also possible: from owned memory to user address 0.
pub proof fn memcpy_fallible_dst_fault() -> (r: (Cpu, Cpu))
    ensures
        memcpy_fallible_req(r.0, iset![], memcpy_ex(), 0, r.0.r[RSI], 1),
        r.0.r[RSI] >= max_user(),
        memcpy_fallible_asm(r.0, iset![], memcpy_ex(), 0, |i: int| 0u8, Seq::empty(), r.0, r.1),
        r.1.r[RAX] == 1,
{
    let w = fallible_witness();
    let s = setr(setr(w, RSI, w.r[RDI]), RDI, 0);
    let e = Cpu { io: s.io + Seq::<Io>::empty(), ..setr(s, RCX, 1) };
    assert(owns(s.mem, s.r[RSI] as int, 1));
    (s, percpu(setr(e, RAX, 1), s))
}

#[verifier::external_body]
pub unsafe fn memcpy_fallible(
    dst: *mut u8,
    src: *const u8,
    size: usize,
    Tracked(win): Tracked<&WinTok>,
    Tracked(ex): Tracked<&ExTok>,
    Tracked(h): Tracked<&mut CpuTok>,
) -> (ret: (usize, Ghost<spec_fn(int) -> u8>))
    requires
        memcpy_fallible_req(
            old(h)@,
            win@,
            ex@,
            dst as usize as u64,
            src as usize as u64,
            size as u64,
        ),
    ensures
        memcpy_fallible_ens(
            old(h)@,
            win@,
            dst as usize as u64,
            src as usize as u64,
            size as u64,
            ret.0 as u64,
            ret.1@,
            final(h)@,
        ),
{
    unimplemented!()
}

// @site src/arch/x86/mm/util.rs:4 level=derived name=memset_fallible
// 作用: 用 rep stosb 把 size 个字节都设为 value. 目的可以是用户内存. 遇到处理不了的缺页就停下, 返回还没有写的字节数.
// 前提: 目的是调用者拥有的内核内存, 与别人共享的内核映射, 或整个在用户空间; 进入时 DF = 0 (调用约定保证); 异常表中有这条指令的表项.
// 保证: 返回值 r <= size, 前 size - r 个字节已写成 value, 这一段以外的内存不变. 目的不在用户空间时 r = 0, 并且系统寄存器, 浮点状态等每 CPU 状态不变. 只改动 rax, rcx, rdi, 都是调用者保存的寄存器. 标志位不变.
// 注意: 用户内存和共享内存随时可能被改写, 所以写进去的内容不作保证.
// 注意: 有用户地址时可能发生缺页. 处理程序会改 CR2, 也可能睡眠. 睡眠时任务切换会换掉浮点寄存器, 醒来时也可能在别的 CPU 上. 所以这时规约对每 CPU 状态和浮点状态不作保证, 只保证 GS 基址若原来正确则仍正确, IRQ_OFF_USERS 不变.
// 注意: rep 指令可以在两次迭代之间被中断. 中断引起的任务切换没有建模, 所以每 CPU 状态和浮点状态不变这一条, 要求途中没有因中断而切换任务.
// 注意: 异常表的内容由令牌 ExTok 给出, 前提 has_fixup 要求按源码的查找方法能找到正确的恢复地址. 表项由同一个 .S 文件放进 .ex_table 段, 链接脚本保留这个段. 没有表项或没有注入缺页处理函数时, 处理不了的缺页会 panic; 转写对没有正确表项的情形不作任何描述.
// 注意: 缺页时 rcx 等于最后一次成功迭代之后的值, 这是 SDM 对 REP 前缀的规定, 所以返回值准确.
pub open spec fn memset_fallible_asm(s: Cpu, ex: ExTable, k: nat, t: Cpu, s2: Cpu) -> bool {
    let s1 = setr(s, RCX, s.r[RDX]);  // mov rcx, rdx
    let s1 = setr8(s1, RAX, s1.r[RSI]);  // mov al, sil
    let e = stosb_iter(s1, k);  // rep stosb
    &&& k <= s.r[RDX]
    &&& k < s.r[RDX] ==> may_fault(s.r[RDI] + k)
    &&& percpu_ok(s, t, s.r[RDI] >= max_user())
    // Without the right table entry nothing is known after a fault.
    &&& k == s.r[RDX] || has_fixup(ex, Label::Set, Label::MemsetExit) ==> s2 == percpu(
        setr(e, RAX, e.r[RCX]),  // mov rax, rcx; ret
        t,
    )
}

pub open spec fn memset_fallible_req(s: Cpu, ex: ExTable, dst: u64, n: u64) -> bool {
    &&& fallible_req(s)
    &&& has_fixup(ex, Label::Set, Label::MemsetExit)
    &&& dst + n <= u64::MAX
    &&& accessible(s.mem, dst as int, n as int)
}

pub open spec fn memset_fallible_ens(s: Cpu, dst: u64, v: u8, n: u64, ret: u64, s2: Cpu) -> bool {
    &&& ret <= n
    &&& dst >= max_user() ==> ret == 0
    &&& s2 == percpu(Cpu { r: s2.r, mem: s2.mem, ..s }, s2)
    &&& only_regs(s.r, s2.r, iset![RAX, RCX, RDI])
    &&& percpu_ok(s, s2, dst >= max_user())
    &&& mem_frame(s.mem, s2.mem, dst as int, n - ret)
    &&& forall|i: int|
        dst <= i < dst + n - ret && s.mem.dom().contains(i) ==> #[trigger] s2.mem[i] == v
}

pub proof fn memset_fallible_ok(s: Cpu, ex: ExTable, k: nat, t: Cpu, s2: Cpu)
    requires
        memset_fallible_req(s, ex, s.r[RDI], s.r[RDX]),
        memset_fallible_asm(s, ex, k, t, s2),
    ensures
        memset_fallible_ens(s, s.r[RDI], low(s.r[RSI], 1) as u8, s.r[RDX], s2.r[RAX], s2),
        only_regs(s.r, s2.r, iset![RAX, RCX, RDI]),
{
    let s1 = setr(s, RCX, s.r[RDX]);
    let s1 = setr8(s1, RAX, s1.r[RSI]);
    width_facts(s.r[RAX], s.r[RSI], 1);
    stosb_iter_ok(s1, k);
    copied_ok(s.mem, s.r[RDI] as int, k, |i: int| low(s1.r[RAX], 1) as u8);
}

pub open spec fn memset_ex() -> ExTable {
    seq![(sym(Label::Set), sym(Label::MemsetExit))]
}

pub proof fn memset_fallible_sat() -> (r: (Cpu, Cpu))
    ensures
        memset_fallible_req(r.0, memset_ex(), 0, 1),
        memset_fallible_asm(r.0, memset_ex(), 0, r.0, r.1),
{
    let w = fallible_witness();
    let s = setr(w, RDI, 0);
    let e = setr8(setr(s, RCX, 1), RAX, 0);
    (s, percpu(setr(e, RAX, 1), s))
}

#[verifier::external_body]
pub unsafe fn memset_fallible(
    dst: *mut u8,
    value: u8,
    size: usize,
    Tracked(ex): Tracked<&ExTok>,
    Tracked(h): Tracked<&mut CpuTok>,
) -> (ret: usize)
    requires
        memset_fallible_req(old(h)@, ex@, dst as usize as u64, size as u64),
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
pub open spec fn atomic_req(s: Cpu, p: u64) -> bool {
    &&& no_user_owned(s.mem)
    &&& p % 4 == 0
    &&& accessible(s.mem, p as int, 4)
}

/// The value seen by an atomic access: exact if we own the cell.
pub open spec fn sees(s: Cpu, p: u64, v: u32) -> bool {
    owns(s.mem, p as int, 4) ==> v == rd(s.mem, p as int, 4)
}

// @site src/arch/x86/mm/util.rs:6 level=derived name=atomic_load_fallible
// 作用: 原子地读一个 32 位值, 零扩展后返回. 缺页且处理不了时返回全 1 (u64::MAX).
// 前提: 地址按 4 字节对齐; 是调用者拥有的内核内存, 与别人共享的内核映射, 或在用户空间; 异常表中有这条指令的表项.
// 保证: 返回 u64::MAX 当且仅当缺页失败, 否则返回值小于 2^32, 是该地址某个时刻的值. 不在用户空间时一定成功, 并且系统寄存器, 浮点状态等每 CPU 状态不变. 内存和标志位不变, 只改动 rax.
// 注意: 异常表的内容由令牌 ExTok 给出, 前提 has_fixup 要求按源码的查找方法能找到正确的恢复地址. 表项由同一个 .S 文件放进 .ex_table 段, 链接脚本保留这个段. 没有表项或没有注入缺页处理函数时, 处理不了的缺页会 panic; 转写对没有正确表项的情形不作任何描述.
// 注意: 对齐的 4 字节 mov 是单次原子访问. 文档只要求 Relaxed.
// 注意: 有用户地址时可能发生缺页. 处理程序会改 CR2, 也可能睡眠. 睡眠时任务切换会换掉浮点寄存器, 醒来时也可能在别的 CPU 上. 所以这时规约对每 CPU 状态和浮点状态不作保证, 只保证 GS 基址若原来正确则仍正确, IRQ_OFF_USERS 不变.
pub open spec fn atomic_load_fallible_asm(s: Cpu, ex: ExTable, r: Option<u32>, t: Cpu, s2: Cpu) -> bool {
    let p = s.r[RDI];
    &&& percpu_ok(s, t, p >= max_user())
    &&& match r {
        // .load: mov eax, [rdi]; ret
        Some(v) => sees(s, p, v) && s2 == percpu(setr(s, RAX, part(s.r[RAX], 4, v as u64)), t),
        // .load_fault: mov rax, -1; ret
        None => may_fault(p as int) && (has_fixup(ex, Label::Load, Label::LoadFault) ==> s2
            == percpu(setr(s, RAX, u64::MAX), t)),
    }
}

pub open spec fn atomic_load_fallible_req(s: Cpu, ex: ExTable, p: u64) -> bool {
    atomic_req(s, p) && has_fixup(ex, Label::Load, Label::LoadFault)
}

pub open spec fn atomic_load_fallible_ens(s: Cpu, p: u64, ret: u64, s2: Cpu) -> bool {
    &&& ret == u64::MAX || (ret <= u32::MAX && sees(s, p, ret as u32))
    &&& p >= max_user() ==> ret != u64::MAX
    &&& s2 == percpu(Cpu { r: s2.r, ..s }, s2)
    &&& only_regs(s.r, s2.r, iset![RAX])
    &&& percpu_ok(s, s2, p >= max_user())
}

pub proof fn zext32(v: u32, old: u64)
    ensures
        part(old, 4, v as u64) == v,
{
    assert((v as u64) & 0xffff_ffff == v as u64) by (bit_vector);
}

pub proof fn atomic_load_fallible_ok(s: Cpu, ex: ExTable, r: Option<u32>, t: Cpu, s2: Cpu)
    requires
        atomic_load_fallible_req(s, ex, s.r[RDI]),
        atomic_load_fallible_asm(s, ex, r, t, s2),
    ensures
        atomic_load_fallible_ens(s, s.r[RDI], s2.r[RAX], s2),
        r is None <==> s2.r[RAX] == u64::MAX,
        only_regs(s.r, s2.r, iset![RAX]),
{
    if let Some(v) = r {
        zext32(v, s.r[RAX]);
    }
}

pub open spec fn load_ex() -> ExTable {
    seq![(sym(Label::Load), sym(Label::LoadFault))]
}

/// A user page fault that the table sends to the fixup.
pub proof fn atomic_load_fallible_fault() -> (r: (Cpu, Cpu))
    requires
        max_user() >= 4,
    ensures
        atomic_load_fallible_req(r.0, load_ex(), 0),
        atomic_load_fallible_asm(r.0, load_ex(), None, r.0, r.1),
        r.0.r[RDI] == 0 && r.1.r[RAX] == u64::MAX,
{
    let w = fallible_witness();
    let s = setr(w, RDI, 0);
    (s, percpu(setr(s, RAX, u64::MAX), s))
}

pub proof fn atomic_load_fallible_sat() -> (r: (Cpu, Cpu))
    ensures
        atomic_load_fallible_req(r.0, load_ex(), r.0.r[RDI]),
        atomic_load_fallible_asm(r.0, load_ex(), Some(0u32), r.0, r.1),
{
    let s = fallible_witness();
    (s, percpu(setr(s, RAX, part(s.r[RAX], 4, 0)), s))
}

#[verifier::external_body]
pub unsafe fn atomic_load_fallible(
    p: *const u32,
    Tracked(ex): Tracked<&ExTok>,
    Tracked(h): Tracked<&mut CpuTok>,
) -> (ret: u64)
    requires
        atomic_load_fallible_req(old(h)@, ex@, p as usize as u64),
    ensures
        atomic_load_fallible_ens(old(h)@, p as usize as u64, ret, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/mm/util.rs:7 level=derived name=atomic_cmpxchg_fallible
// 作用: 用 lock cmpxchg 实现 32 位比较并交换. 返回交换前的值, 缺页且处理不了时返回全 1 (u64::MAX).
// 前提: 地址按 4 字节对齐; 是调用者拥有的内核内存, 与别人共享的内核映射, 或在用户空间; 异常表中有这条指令的表项.
// 保证: 返回 u64::MAX 当且仅当缺页失败, 这时内存没有被改. 否则返回旧值的零扩展. 旧值不等于 old_val 时, 调用者拥有的内存不变. 旧值等于 old_val 时, 若这 4 个字节归调用者, 内存变为 new_val; 若是用户内存或共享内存, 别人随时可能再改, 写进去的内容不作保证. 不在用户空间时一定成功, 并且系统寄存器, 浮点状态等每 CPU 状态不变. 只改动 rax 和算术标志.
// 注意: 异常表的内容由令牌 ExTok 给出, 前提 has_fixup 要求按源码的查找方法能找到正确的恢复地址. 表项由同一个 .S 文件放进 .ex_table 段, 链接脚本保留这个段. 没有表项或没有注入缺页处理函数时, 处理不了的缺页会 panic; 转写对没有正确表项的情形不作任何描述.
// 注意: 与 RISC-V 的版本不同, 这里的返回值是零扩展的, 成功与失败不会混淆.
// 注意: 不会伪失败. 带 lock 前缀的指令比文档要求的 Relaxed 更强.
// 注意: 比较不相等时 cmpxchg 会把原值写回目的地址 (SDM), 所以对只读的用户页总会缺页.
// 注意: 有用户地址时可能发生缺页. 处理程序会改 CR2, 也可能睡眠. 睡眠时任务切换会换掉浮点寄存器, 醒来时也可能在别的 CPU 上. 所以这时规约对每 CPU 状态和浮点状态不作保证, 只保证 GS 基址若原来正确则仍正确, IRQ_OFF_USERS 不变.
pub open spec fn atomic_cmpxchg_fallible_asm(
    s: Cpu,
    ex: ExTable,
    r: Option<u32>,
    f: u64,
    t: Cpu,
    s2: Cpu,
) -> bool {
    let p = s.r[RDI];
    let s1 = setr(s, RAX, part(s.r[RAX], 4, s.r[RSI]));  // mov eax, esi
    &&& percpu_ok(s, t, p >= max_user())
    &&& match r {
        // lock cmpxchg [rdi], edx; ret. `f`: the flags of comparing eax with v.
        Some(v) => {
            let e = if low(s1.r[RAX], 4) == v {
                let m = if owns(s.mem, p as int, 4) {
                    wr(s.mem, p as int, 4, low(s.r[RDX], 4) as nat)
                } else {
                    s.mem
                };
                Cpu { mem: m, rflags: f, ..s1 }
            } else {
                Cpu { rflags: f, ..setr(s1, RAX, part(s1.r[RAX], 4, v as u64)) }
            };
            sees(s, p, v) && flags_ok(s.rflags, f) && s2 == percpu(e, t)
        },
        // .cmpxchg_fault: mov rax, -1; ret
        None => may_fault(p as int) && (has_fixup(ex, Label::Cmpxchg, Label::CmpxchgFault)
            ==> s2 == percpu(setr(s1, RAX, u64::MAX), t)),
    }
}

pub open spec fn atomic_cmpxchg_fallible_req(s: Cpu, ex: ExTable, p: u64) -> bool {
    atomic_req(s, p) && has_fixup(ex, Label::Cmpxchg, Label::CmpxchgFault)
}

pub open spec fn atomic_cmpxchg_fallible_ens(
    s: Cpu,
    p: u64,
    old_val: u32,
    new_val: u32,
    ret: u64,
    s2: Cpu,
) -> bool {
    &&& s2 == percpu(Cpu { r: s2.r, mem: s2.mem, rflags: s2.rflags, ..s }, s2)
    &&& only_regs(s.r, s2.r, iset![RAX])
    &&& percpu_ok(s, s2, p >= max_user())
    &&& flags_ok(s.rflags, s2.rflags)
    &&& mem_frame(s.mem, s2.mem, p as int, 4)
    &&& p >= max_user() ==> ret != u64::MAX
    &&& if ret == u64::MAX {
        s2.mem == s.mem
    } else {
        &&& ret <= u32::MAX
        &&& ret != old_val ==> s2.mem == s.mem
        &&& owns(s.mem, p as int, 4) ==> {
            &&& ret == rd(s.mem, p as int, 4)
            &&& ret == old_val ==> rd(s2.mem, p as int, 4) == new_val
        }
    }
}

pub proof fn atomic_cmpxchg_fallible_ok(s: Cpu, ex: ExTable, r: Option<u32>, f: u64, t: Cpu, s2: Cpu)
    requires
        atomic_cmpxchg_fallible_req(s, ex, s.r[RDI]),
        atomic_cmpxchg_fallible_asm(s, ex, r, f, t, s2),
    ensures
        atomic_cmpxchg_fallible_ens(
            s,
            s.r[RDI],
            low(s.r[RSI], 4) as u32,
            low(s.r[RDX], 4) as u32,
            s2.r[RAX],
            s2,
        ),
        r is None <==> s2.r[RAX] == u64::MAX,
        only_regs(s.r, s2.r, iset![RAX]),
{
    let p = s.r[RDI] as int;
    pow256_values();
    width_facts(s.r[RAX], s.r[RSI], 4);
    width_facts(0, s.r[RDX], 4);
    let new = low(s.r[RDX], 4) as nat;
    wr_at(s.mem, p, 4, new);
    rd_wr_same(s.mem, p, 4, new);
    if let Some(v) = r {
        zext32(v, setr(s, RAX, part(s.r[RAX], 4, s.r[RSI])).r[RAX]);
    }
}

pub open spec fn cmpxchg_ex() -> ExTable {
    seq![(sym(Label::Cmpxchg), sym(Label::CmpxchgFault))]
}

/// A user page fault that the table sends to the fixup.
pub proof fn atomic_cmpxchg_fallible_fault() -> (r: (Cpu, Cpu))
    requires
        max_user() >= 4,
    ensures
        atomic_cmpxchg_fallible_req(r.0, cmpxchg_ex(), 0),
        atomic_cmpxchg_fallible_asm(r.0, cmpxchg_ex(), None, r.0.rflags, r.0, r.1),
        r.0.r[RDI] == 0 && r.1.r[RAX] == u64::MAX,
{
    let w = fallible_witness();
    let s = setr(w, RDI, 0);
    (s, percpu(setr(setr(s, RAX, part(s.r[RAX], 4, s.r[RSI])), RAX, u64::MAX), s))
}

pub proof fn atomic_cmpxchg_fallible_sat() -> (r: (Cpu, Cpu))
    ensures
        atomic_cmpxchg_fallible_req(r.0, cmpxchg_ex(), r.0.r[RDI]),
        atomic_cmpxchg_fallible_asm(r.0, cmpxchg_ex(), Some(0u32), r.0.rflags, r.0, r.1),
{
    let s = fallible_witness();
    assert(0u64 & 0xffff_ffff == 0) by (bit_vector);
    let s1 = setr(s, RAX, part(s.r[RAX], 4, s.r[RSI]));
    let m = wr(s.mem, s.r[RDI] as int, 4, low(s.r[RDX], 4) as nat);
    (s, percpu(Cpu { mem: m, ..s1 }, s))
}

#[verifier::external_body]
pub unsafe fn atomic_cmpxchg_fallible(
    p: *mut u32,
    old_val: u32,
    new_val: u32,
    Tracked(ex): Tracked<&ExTok>,
    Tracked(h): Tracked<&mut CpuTok>,
) -> (ret: u64)
    requires
        atomic_cmpxchg_fallible_req(old(h)@, ex@, p as usize as u64),
    ensures
        atomic_cmpxchg_fallible_ens(old(h)@, p as usize as u64, old_val, new_val, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ VMX
/// One VMCS region. Whether it is active on some CPU is in `Vmx`.
pub ghost struct Region {
    pub fields: IMap<int, u64>,
    pub launched: bool,
    /// VMCLEAR has been executed on it since its frame was allocated. Before
    /// that `fields` and `launched` mean nothing.
    pub cleared: bool,
}

/// A CPU with its VMX state, always in root operation when `c.vmx_on`.
/// The tokens for `Vmx`, `Cpu` and the machine state of x86_sys.rs are not
/// connected: nothing here says how VMLAUNCH in `vcpu_run` changes `launched`.
/// `c.vmcs` holds the fields of the current VMCS; `regions[p].fields` is stale
/// for that one, see `fields_of`.
pub ghost struct Vmx {
    pub c: Cpu,
    pub vmxon_ptr: u64,
    /// Regions by physical address.
    pub regions: IMap<int, Region>,
    /// Active VMCSs on this CPU.
    pub active: ISet<int>,
    /// VMCSs that are active on some other CPU. Like the domain of `regions`, this
    /// is reliable only for a VMCS whose `state` lock (vmcs.rs) the caller holds:
    /// other CPUs activate and clear theirs at any time.
    pub active_elsewhere: ISet<int>,
    /// Frames that start with this CPU's VMCS revision identifier, bit 31 clear.
    pub formatted: ISet<int>,
    /// Virtual addresses that map VMXON and VMCS regions. The hardware may write
    /// them at any time, so they are never ordinary memory that we own.
    pub region_vas: ISet<int>,
    /// Cached translations derived from EPT, as opaque ids.
    pub ept_tlb: ISet<int>,
    /// IA32_VMX_EPT_VPID_CAP bits 20 (INVEPT) and 26 (all-context type).
    pub has_invept: bool,
    pub has_invept_all: bool,
    /// IA32_VMX_MISC bit 29: VMWRITE may write VM-exit information fields.
    pub ro_writable: bool,
    /// (field, value) pairs that the owner of the VMCS has checked: a VM entry
    /// or exit using them does not harm the host.
    pub vetted: ISet<(int, u64)>,
}

pub type VmxTok = Token<Vmx>;

/// 2^MAXPHYADDR.
pub uninterp spec fn phys_limit() -> int;

pub open spec fn pa_ok(pa: u64) -> bool {
    pa % 4096 == 0 && pa < phys_limit()
}

pub spec const CF_ZF: u64 = 0x41;
pub spec const VMXE: u64 = 0x2000;
pub spec const FEATURE_CONTROL: int = 0x3A;
pub spec const VMX_CR0_FIXED0: int = 0x486;
pub spec const VMX_CR0_FIXED1: int = 0x487;
pub spec const VMX_CR4_FIXED0: int = 0x488;
pub spec const VMX_CR4_FIXED1: int = 0x489;
/// The VM-instruction error field.
pub spec const INSTR_ERROR: int = 0x4400;

/// Only full (even) encodings are modelled: odd ones alias the upper half.
pub open spec fn even_dom(f: IMap<int, u64>) -> bool {
    forall|i: int| #[trigger] f.dom().contains(i) ==> i % 2 == 0
}

/// `paddr_to_vaddr(0)`: `LINEAR_MAPPING_BASE_VADDR`.
pub spec const LINEAR_BASE: int = 0xffff_8000_0000_0000;

/// The linear mapping of the frame at `p` belongs to the VMX hardware.
pub open spec fn frame_vas(v: Vmx, p: int) -> bool {
    forall|a: int|
        LINEAR_BASE + p <= a < LINEAR_BASE + p + 4096 ==> #[trigger] v.region_vas.contains(a)
}

pub open spec fn vmx_wf(v: Vmx) -> bool {
    &&& forall|a: int| #[trigger] v.region_vas.contains(a) ==> !v.c.mem.dom().contains(a)
    &&& even_dom(v.c.vmcs)
    &&& forall|p: int| #[trigger] v.regions.dom().contains(p) ==> even_dom(v.regions[p].fields)
    &&& v.c.vmcs_ptr matches Some(p) ==> v.active.contains(p as int) && v.regions.dom().contains(
        p as int,
    )
    &&& !v.c.vmx_on ==> v.c.vmcs_ptr is None && v.active == ISet::<int>::empty()
    &&& v.c.vmx_on ==> frame_vas(v, v.vmxon_ptr as int)
    &&& forall|p: int| #[trigger] v.regions.dom().contains(p) ==> frame_vas(v, p)
    &&& forall|p: int| #[trigger] v.active.contains(p) ==> !v.active_elsewhere.contains(p)
}

/// Every VMX function takes a `DisabledLocalIrqGuard`: no interrupt handler runs
/// between its instructions or changes the current VMCS.
pub open spec fn vmx_ready(v: Vmx) -> bool {
    vmx_wf(v) && v.c.rflags & IF == 0
}

/// The fields of the VMCS at `p`, wherever they are held.
pub open spec fn fields_of(v: Vmx, p: int) -> IMap<int, u64> {
    if v.c.vmcs_ptr matches Some(q) && q == p { v.c.vmcs } else { v.regions[p].fields }
}

/// VMX instructions set the arithmetic flags to exactly `z`.
pub open spec fn vflags(f: u64, z: u64) -> u64 {
    (f & !ARITH_FLAGS) | z
}

pub open spec fn with_c(v: Vmx, c: Cpu) -> Vmx {
    Vmx { c, ..v }
}

/// VMsucceed.
pub open spec fn vmsucceed_i(v: Vmx) -> Vmx {
    with_c(v, Cpu { rflags: vflags(v.c.rflags, 0), ..v.c })
}

/// VMfail: VMfailValid with error `err` if there is a current VMCS, else VMfailInvalid.
pub open spec fn vmfail_i(v: Vmx, err: u64) -> Vmx {
    if v.c.vmcs_ptr is Some {
        let vmcs = v.c.vmcs.insert(INSTR_ERROR, err);
        with_c(v, Cpu { rflags: vflags(v.c.rflags, ZF), vmcs, ..v.c })
    } else {
        with_c(v, Cpu { rflags: vflags(v.c.rflags, CF), ..v.c })
    }
}

/// setna r8: 1 if CF or ZF is set.
pub open spec fn setna_i(v: Vmx, rf: int) -> Vmx {
    with_c(v, setr8(v.c, rf, if v.c.rflags & CF_ZF == 0 { 0 } else { 1 }))
}

/// The byte `setna` left in `rf`.
pub open spec fn failed(v: Vmx, rf: int) -> u64 {
    low(v.c.r[rf], 1)
}

pub proof fn setna_ok(v: Vmx, err: u64, rf: int)
    ensures
        failed(setna_i(vmsucceed_i(v), rf), rf) == 0,
        failed(setna_i(vmfail_i(v, err), rf), rf) == 1,
        flags_ok(v.c.rflags, vmsucceed_i(v).c.rflags),
        flags_ok(v.c.rflags, vmfail_i(v, err).c.rflags),
        v.c.rflags & IF == 0 ==> vmsucceed_i(v).c.rflags & IF == 0,
        v.c.rflags & IF == 0 ==> vmfail_i(v, err).c.rflags & IF == 0,
{
    let f = v.c.rflags;
    assert(f & 0x200 == 0 ==> ((f & !0x8D5) | 0) & 0x200 == 0 && ((f & !0x8D5) | 0x40) & 0x200 == 0
        && ((f & !0x8D5) | 0x1) & 0x200 == 0) by (bit_vector);
    assert(((f & !0x8D5) | 0) & 0x41 == 0) by (bit_vector);
    assert(((f & !0x8D5) | 0x40) & 0x41 != 0) by (bit_vector);
    assert(((f & !0x8D5) | 0x1) & 0x41 != 0) by (bit_vector);
    assert(((f & !0x8D5) | 0) & !0x8D5 == f & !0x8D5) by (bit_vector);
    assert(((f & !0x8D5) | 0x40) & !0x8D5 == f & !0x8D5) by (bit_vector);
    assert(((f & !0x8D5) | 0x1) & !0x8D5 == f & !0x8D5) by (bit_vector);
    width_facts(vmsucceed_i(v).c.r[rf], 0, 1);
    width_facts(vmfail_i(v, err).c.r[rf], 1, 1);
    pow256_values();
}

/// Memory, system registers, FPU, devices and the non-arithmetic flags stay.
pub open spec fn vmx_frame(v: Vmx, v2: Vmx) -> bool {
    &&& v2.c == (Cpu {
        r: v2.c.r,
        rflags: v2.c.rflags,
        vmcs: v2.c.vmcs,
        vmcs_ptr: v2.c.vmcs_ptr,
        vmx_on: v2.c.vmx_on,
        ..v.c
    })
    &&& flags_ok(v.c.rflags, v2.c.rflags)
    &&& v2.c.r[RSP] == v.c.r[RSP]
    &&& v2.region_vas == v.region_vas
    &&& v2.formatted == v.formatted && v2.has_invept == v.has_invept && v2.has_invept_all
        == v.has_invept_all && v2.ro_writable == v.ro_writable
    &&& v2.active_elsewhere == v.active_elsewhere && v2.vetted == v.vetted
}

/// A failed instruction changes only the VM-instruction error field, if any.
/// The caller may go on using VMX.
pub open spec fn vmfail_ens(v: Vmx, v2: Vmx) -> bool {
    &&& vmx_ready(v2) && vmx_frame(v, v2)
    &&& v2 == (Vmx { c: v2.c, ..v })
    &&& v2.c.vmcs_ptr == v.c.vmcs_ptr && v2.c.vmx_on == v.c.vmx_on
    &&& v2.c.vmcs == (if v.c.vmcs_ptr is Some {
        v.c.vmcs.insert(INSTR_ERROR, v2.c.vmcs[INSTR_ERROR])
    } else {
        v.c.vmcs
    })
}

/// The 8-byte memory operand `[reg]`.
pub open spec fn operand(v: Vmx, rp: int) -> u64 {
    rd64(v.c.mem, v.c.r[rp] as int)
}

pub open spec fn vmx_mem_req(v: Vmx, p: u64, n: int) -> bool {
    owns(v.c.mem, p as int, n) && p + n <= u64::MAX
}

/// A kernel stack slot for the memory operands of the witnesses.
pub spec const SLOT: u64 = 0xffff_ffff_8000_0000;

/// In root operation, one VMCS at 0x1000 that is current, and another at 0x2000.
/// The VMXON region is at 0x3000.
pub proof fn vmx_witness() -> (v: Vmx)
    ensures
        vmx_ready(v),
        v.c.vmx_on,
        v.has_invept,
        v.c.vmcs_ptr == Some(0x1000u64),
        v.regions.dom().contains(0x2000) && v.regions[0x2000].cleared,
        v.vmxon_ptr == 0x3000 && !v.regions.dom().contains(0x3000),
        v.c.sys == cpu0().sys.insert(CR4, VMXE),
        v.active_elsewhere == ISet::<int>::empty(),
        v.c.vmcs.dom().contains(0x681E),
        owns(v.c.mem, SLOT as int, 16),
        forall|x: u64| rd64(#[trigger] wr64(v.c.mem, SLOT as int, x), SLOT as int) == x,
        forall|x: u64| owns(#[trigger] wr64(v.c.mem, SLOT as int, x), SLOT as int, 8),
        forall|x: u64| (#[trigger] wr64(v.c.mem, SLOT as int, x)).dom() == v.c.mem.dom(),
        rd64(v.c.mem, SLOT as int) == 0 && rd64(v.c.mem, SLOT + 8) == 0,
{
    assert(2u64 & 0x200 == 0) by (bit_vector);
    let fields = IMap::new(|i: int| i % 2 == 0, |i: int| 0u64);
    let v = Vmx {
        c: Cpu {
            mem: IMap::new(|i: int| SLOT <= i < SLOT + 16, |i: int| 0u8),
            vmcs: fields,
            vmcs_ptr: Some(0x1000),
            vmx_on: true,
            sys: cpu0().sys.insert(CR4, VMXE),
            ..cpu0()
        },
        vmxon_ptr: 0x3000,
        regions: IMap::new(
            |p: int| p == 0x1000 || p == 0x2000,
            |p: int| Region { fields, launched: false, cleared: true },
        ),
        active: iset![0x1000],
        active_elsewhere: ISet::empty(),
        formatted: ISet::full(),
        region_vas: ISet::new(|a: int| LINEAR_BASE <= a < LINEAR_BASE + 0x4000),
        ept_tlb: ISet::empty(),
        has_invept: true,
        has_invept_all: true,
        ro_writable: false,
        vetted: ISet::empty(),
    };
    assert(owns(v.c.mem, SLOT as int, 8));
    assert forall|x: u64| true implies ({
        let m = #[trigger] wr64(v.c.mem, SLOT as int, x);
        rd64(m, SLOT as int) == x && m.dom() == v.c.mem.dom() && owns(m, SLOT as int, 8)
    }) by {
        wr64_ok(v.c.mem, SLOT as int, x);
        owns_sub(v.c.mem, wr64(v.c.mem, SLOT as int, x), SLOT as int, 8, SLOT as int, 8);
    }
    reveal_with_fuel(rd, 9);
    v
}

// @site src/arch/x86/vm/vmx/instructions.rs:23 level=derived name=vmxon
// 作用: 执行 vmxon, 让本 CPU 进入 VMX root operation. 操作数是内存中的 8 字节, 内容为 VMXON 区域的物理地址.
// 前提: 本地中断已关闭 (函数要求传入 DisabledLocalIrqGuard); 本 CPU 不在 VMX operation 中; CR4.VMXE = 1; CR0 和 CR4 满足固定位要求; IA32_FEATURE_CONTROL 已锁定并允许在 SMX 之外使用 VMX. 违反这些会触发异常, 不会返回 failed. 存放物理地址的 8 字节归调用者. 物理地址指向的页交给 VMXON 使用: 它的线性映射不属于调用者拥有的内存, 它也不是 VMCS 区域.
// 保证: failed = 0 当且仅当物理地址按 4 KiB 对齐, 不超过物理地址宽度, 且区域开头写有正确的 revision id. 成功后处于 root operation, 没有当前 VMCS. 失败时仍在 VMX operation 之外.
// 保证: 内存, 系统寄存器和其他寄存器不变, 标志位只改算术标志. asm! 没有声明 preserves_flags, 这是对的.
// 注意: 成功之后到 vmxoff 之前, 软件不能访问或释放这个区域. 模型中, 处于 VMX operation 时区域的线性映射必须在 region_vas 里, 而 region_vas 与调用者拥有的内存不相交. 实际由 vmx/mod.rs 中的 VmxCpuState 保证. 源码先往区域里写 revision id 再执行 vmxon. 写完后把这一页从 mem 移交到 region_vas 是幽灵步骤, 模型没有给出, 调用者要另外说明.
// 注意: vmxon 还会影响 INIT 信号等状态, 模型里没有. CPU 若不允许在 VMX 中使用 Intel PT, 还会清除 IA32_RTIT_CTL.TraceEn, 这时 "系统寄存器不变" 不包括它. OSTD 不用 Intel PT.
// 注意: 这里的 Vmx 令牌与 vcpu_run (x86_sys.rs) 的 Mach 令牌, 以及 Cpu 令牌没有联系. 这里得到的 launch state 和当前 VMCS 不能直接用来满足 vcpu_run 的前提, 要靠人工对应.
pub open spec fn vmxon_asm(v: Vmx, rp: int, rf: int, v2: Vmx) -> bool {
    let pa = operand(v, rp);
    // vmxon [rp]
    let t = if pa_ok(pa) && v.formatted.contains(pa as int) {
        let v1 = Vmx { vmxon_ptr: pa, c: Cpu { vmx_on: true, vmcs_ptr: None, ..v.c }, ..v };
        vmsucceed_i(v1)
    } else {
        vmfail_i(v, 0)
    };
    v2 == setna_i(t, rf)  // setna rf
}

/// CR0 or CR4 has the bits that VMX operation needs.
pub open spec fn fixed_ok(cr: u64, fixed0: u64, fixed1: u64) -> bool {
    cr & fixed0 == fixed0 && cr & !fixed1 == 0
}

pub open spec fn vmxon_req(v: Vmx, rp: u64) -> bool {
    let sys = v.c.sys;
    &&& vmx_ready(v) && !v.c.vmx_on
    &&& sys[CR4] & VMXE == VMXE
    &&& fixed_ok(sys[CR0], sys[VMX_CR0_FIXED0], sys[VMX_CR0_FIXED1])
    &&& fixed_ok(sys[CR4], sys[VMX_CR4_FIXED0], sys[VMX_CR4_FIXED1])
    &&& sys[FEATURE_CONTROL] & 5 == 5  // locked, enabled outside SMX
    &&& vmx_mem_req(v, rp, 8)
    &&& frame_vas(v, rd64(v.c.mem, rp as int) as int)
    &&& !v.regions.dom().contains(rd64(v.c.mem, rp as int) as int)
}

pub open spec fn vmxon_ens(v: Vmx, rp: u64, failed: u64, v2: Vmx) -> bool {
    let pa = rd64(v.c.mem, rp as int);
    &&& failed == 0 || failed == 1
    &&& failed == 0 <==> pa_ok(pa) && v.formatted.contains(pa as int)
    &&& failed == 0 ==> {
        &&& vmx_ready(v2) && vmx_frame(v, v2)
        &&& v2 == (Vmx { c: v2.c, vmxon_ptr: pa, ..v })
        &&& v2.c.vmx_on && v2.c.vmcs_ptr is None
        &&& !v2.regions.dom().contains(v2.vmxon_ptr as int)
    }
    &&& failed == 1 ==> vmfail_ens(v, v2)
}

pub proof fn vmxon_ok(v: Vmx, rp: int, rf: int, v2: Vmx)
    requires
        vmxon_req(v, v.c.r[rp]),
        is_reg(rf),
        vmxon_asm(v, rp, rf, v2),
    ensures
        vmxon_ens(v, v.c.r[rp], failed(v2, rf), v2),
        only_regs(v.c.r, v2.c.r, iset![rf]),
{
    let pa = operand(v, rp);
    let v1 = Vmx { vmxon_ptr: pa, c: Cpu { vmx_on: true, vmcs_ptr: None, ..v.c }, ..v };
    setna_ok(v1, 0, rf);
    setna_ok(v, 0, rf);
}

pub proof fn vmxon_sat() -> (v: Vmx)
    ensures
        vmxon_req(v, SLOT),
        rd64(v.c.mem, SLOT as int) == 0x3000,
{
    let w = vmx_witness();
    let sys = w.c.sys.insert(FEATURE_CONTROL, 5).insert(
        VMX_CR0_FIXED1,
        u64::MAX,
    ).insert(VMX_CR4_FIXED1, u64::MAX);
    assert(0x2000u64 & 0x2000 == 0x2000 && 5u64 & 5 == 5) by (bit_vector);
    assert(forall|x: u64| #[trigger] (x & 0) == 0) by (bit_vector);
    assert(!0xffff_ffff_ffff_ffffu64 == 0) by (bit_vector);
    let mem = wr64(w.c.mem, SLOT as int, 0x3000);
    let c = Cpu { sys, mem, vmcs_ptr: None, vmx_on: false, ..w.c };
    Vmx { c, active: ISet::empty(), ..w }
}

#[verifier::external_body]
pub unsafe fn vmxon(region: *const u64, Tracked(h): Tracked<&mut VmxTok>) -> (failed: u8)
    requires
        vmxon_req(old(h)@, region as usize as u64),
    ensures
        vmxon_ens(old(h)@, region as usize as u64, failed as u64, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/vm/vmx/instructions.rs:49 level=derived name=vmxoff
// 作用: 执行 vmxoff, 让本 CPU 离开 VMX operation.
// 前提: 本地中断已关闭 (函数要求传入 DisabledLocalIrqGuard); 本 CPU 处于 VMX root operation; 本 CPU 上没有 active 的 VMCS, 即都已经 vmclear 过.
// 保证: failed = 0 时已离开 VMX operation. failed = 1 时状态不变, 仍在 VMX operation 中. 内存, 系统寄存器和其他寄存器不变, 标志位只改算术标志.
// 注意: 失败只在启用 SMM 双监控等少见情况下出现, 由硬件决定, 规约用参数 refuse 表示, 不排除失败. 调用者 disable_vmx 处理了失败.
// 注意: 硬件不检查是否还有 active 的 VMCS. 违反时这些 VMCS 的内容可能没有写回内存.
// 注意: 这里的 Vmx 令牌与 vcpu_run (x86_sys.rs) 的 Mach 令牌, 以及 Cpu 令牌没有联系. 这里得到的 launch state 和当前 VMCS 不能直接用来满足 vcpu_run 的前提, 要靠人工对应.
pub open spec fn vmxoff_asm(v: Vmx, refuse: bool, rf: int, v2: Vmx) -> bool {
    // vmxoff
    let t = if refuse {
        vmfail_i(v, 0)
    } else {
        vmsucceed_i(with_c(v, Cpu { vmx_on: false, ..v.c }))
    };
    v2 == setna_i(t, rf)  // setna rf
}

pub open spec fn vmxoff_req(v: Vmx) -> bool {
    vmx_ready(v) && v.c.vmx_on && v.active == ISet::<int>::empty()
}

pub open spec fn vmxoff_ens(v: Vmx, failed: u64, v2: Vmx) -> bool {
    &&& failed == 0 || failed == 1
    &&& failed == 0 ==> {
        &&& vmx_ready(v2) && vmx_frame(v, v2)
        &&& v2 == (Vmx { c: v2.c, ..v })
        &&& !v2.c.vmx_on && v2.c.vmcs_ptr is None
    }
    &&& failed == 1 ==> vmfail_ens(v, v2) && v2.c.vmx_on
}

pub proof fn vmxoff_ok(v: Vmx, refuse: bool, rf: int, v2: Vmx)
    requires
        vmxoff_req(v),
        is_reg(rf),
        vmxoff_asm(v, refuse, rf, v2),
    ensures
        vmxoff_ens(v, failed(v2, rf), v2),
        only_regs(v.c.r, v2.c.r, iset![rf]),
{
    if let Some(p) = v.c.vmcs_ptr {
        assert(v.active.contains(p as int));
    }
    setna_ok(with_c(v, Cpu { vmx_on: false, ..v.c }), 0, rf);
    setna_ok(v, 0, rf);
}

pub proof fn vmxoff_sat() -> (v: Vmx)
    ensures
        vmxoff_req(v),
{
    let w = vmx_witness();
    Vmx { c: Cpu { vmcs_ptr: None, ..w.c }, active: ISet::empty(), ..w }
}

#[verifier::external_body]
pub unsafe fn vmxoff(Tracked(h): Tracked<&mut VmxTok>) -> (failed: u8)
    requires
        vmxoff_req(old(h)@),
    ensures
        vmxoff_ens(old(h)@, failed as u64, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/vm/vmx/instructions.rs:76 level=derived name=vmptrst
// 作用: 把当前 VMCS 的物理地址写入内存.
// 前提: 本地中断已关闭 (函数要求传入 DisabledLocalIrqGuard); 本 CPU 处于 VMX root operation; 目的的 8 字节归调用者.
// 保证: 有当前 VMCS 时写入它的物理地址, 没有时写入全 1 (u64::MAX). 其他内存, VMX 状态, 系统寄存器和通用寄存器不变, 标志位只改算术标志.
// 注意: 代码没有检查失败标志. 前提成立时这条指令不会失败, 所以没有问题.
// 注意: 只有测试代码调用它.
// 注意: 这里的 Vmx 令牌与 vcpu_run (x86_sys.rs) 的 Mach 令牌, 以及 Cpu 令牌没有联系. 这里得到的 launch state 和当前 VMCS 不能直接用来满足 vcpu_run 的前提, 要靠人工对应.
pub open spec fn vmptrst_asm(v: Vmx, rp: int, v2: Vmx) -> bool {
    let p = match v.c.vmcs_ptr {
        Some(p) => p,
        None => u64::MAX,
    };
    // vmptrst [rp]
    v2 == vmsucceed_i(with_c(v, Cpu { mem: wr64(v.c.mem, v.c.r[rp] as int, p), ..v.c }))
}

pub open spec fn vmptrst_req(v: Vmx, p: u64) -> bool {
    vmx_ready(v) && v.c.vmx_on && vmx_mem_req(v, p, 8)
}

pub open spec fn vmptrst_ens(v: Vmx, p: u64, v2: Vmx) -> bool {
    &&& vmx_ready(v2)
    &&& v2 == with_c(v, Cpu { mem: v2.c.mem, rflags: v2.c.rflags, ..v.c })
    &&& flags_ok(v.c.rflags, v2.c.rflags)
    &&& mem_frame(v.c.mem, v2.c.mem, p as int, 8)
    &&& v.c.vmcs_ptr matches Some(q) ==> rd64(v2.c.mem, p as int) == q
    &&& v.c.vmcs_ptr is None ==> rd64(v2.c.mem, p as int) == u64::MAX
}

pub proof fn vmptrst_ok(v: Vmx, rp: int, v2: Vmx)
    requires
        vmptrst_req(v, v.c.r[rp]),
        vmptrst_asm(v, rp, v2),
    ensures
        vmptrst_ens(v, v.c.r[rp], v2),
        only_regs(v.c.r, v2.c.r, iset![]),
{
    let p = match v.c.vmcs_ptr {
        Some(p) => p,
        None => u64::MAX,
    };
    wr64_ok(v.c.mem, v.c.r[rp] as int, p);
    setna_ok(v, 0, 0);
}

pub proof fn vmptrst_sat() -> (v: Vmx)
    ensures
        vmptrst_req(v, SLOT),
{
    vmx_witness()
}

#[verifier::external_body]
pub unsafe fn vmptrst(p: *mut u64, Tracked(h): Tracked<&mut VmxTok>)
    requires
        vmptrst_req(old(h)@, p as usize as u64),
    ensures
        vmptrst_ens(old(h)@, p as usize as u64, final(h)@),
{
    unimplemented!()
}

/// `regions` with the current VMCS written back.
pub open spec fn regions_saved(v: Vmx) -> IMap<int, Region> {
    match v.c.vmcs_ptr {
        Some(q) => v.regions.insert(
            q as int,
            Region { fields: v.c.vmcs, ..v.regions[q as int] },
        ),
        None => v.regions,
    }
}

/// The VMCS named by the memory operand is one this CPU may use.
pub open spec fn vmcs_op_req(v: Vmx, rp: u64) -> bool {
    &&& vmx_ready(v) && v.c.vmx_on
    &&& vmx_mem_req(v, rp, 8)
    &&& v.regions.dom().contains(rd64(v.c.mem, rp as int) as int)
    &&& !v.active_elsewhere.contains(rd64(v.c.mem, rp as int) as int)
}

/// No VMCS lost or changed any field.
pub open spec fn fields_kept(v: Vmx, v2: Vmx) -> bool {
    &&& v2.regions.dom() == v.regions.dom()
    &&& forall|q: int| #[trigger]
        v.regions.dom().contains(q) ==> fields_of(v2, q) == fields_of(v, q)
}

pub proof fn vmcs_op_witness() -> (v: Vmx)
    ensures
        vmcs_op_req(v, SLOT),
        v.regions[rd64(v.c.mem, SLOT as int) as int].cleared,
{
    let w = vmx_witness();
    with_c(w, Cpu { mem: wr64(w.c.mem, SLOT as int, 0x2000), ..w.c })
}

// @site src/arch/x86/vm/vmx/instructions.rs:97 level=derived name=vmclear
// 作用: 执行 vmclear, 把一个 VMCS 写回内存, 使它不再 active, 并把 launch state 设为 clear.
// 前提: 本地中断已关闭 (函数要求传入 DisabledLocalIrqGuard); 本 CPU 处于 VMX root operation; 物理地址指向的 VMCS 区域归本 CPU 使用, 在别的 CPU 上不是 active. 存放物理地址的 8 字节归调用者.
// 保证: failed = 0 当且仅当地址按 4 KiB 对齐, 不超过物理地址宽度, 且不是 VMXON 区域. 成功后它不是 active, launch state 为 clear, 并记下它已执行过 vmclear (cleared); 若它原来是当前 VMCS, 现在就没有当前 VMCS. 所有 VMCS 的字段都不变.
// 保证: 失败时除了错误编号字段, VMX 状态不变. 调用者拥有的内存, 系统寄存器和其他寄存器不变, 标志位只改算术标志.
// 注意: 硬件会写 VMCS 区域所在的内存, 所以模型规定区域的映射不属于调用者拥有的内存 (region_vas).
// 注意: 硬件不检查这个 VMCS 是否在别的 CPU 上 active. 违反时两个 CPU 的缓存内容会冲突.
// 注意: 硬件也不检查 revision id, 但源码的安全说明要求区域已初始化. 第一次 vmclear 之前, 区域的字段没有意义.
// 注意: 失败且有当前 VMCS 时, 硬件会把错误编号写进当前 VMCS, 代码没有读它.
// 注意: 这里的 Vmx 令牌与 vcpu_run (x86_sys.rs) 的 Mach 令牌, 以及 Cpu 令牌没有联系. 这里得到的 launch state 和当前 VMCS 不能直接用来满足 vcpu_run 的前提, 要靠人工对应.
// 注意: 在别的 CPU 上不是 active 这一条, 写成物理地址不在幽灵量 active_elsewhere 中. 硬件不检查它. 别的 CPU 随时会激活或清除自己的 VMCS, 所以只有调用者持有这个 VMCS 的 state 锁时, 这个幽灵量才可靠.
pub open spec fn vmclear_asm(v: Vmx, rp: int, err: u64, rf: int, v2: Vmx) -> bool {
    let pa = operand(v, rp);
    // vmclear [rp]
    let t = if pa_ok(pa) && pa != v.vmxon_ptr {
        let m = regions_saved(v);
        let cur = if v.c.vmcs_ptr == Some(pa) { None } else { v.c.vmcs_ptr };
        vmsucceed_i(
            Vmx {
                c: Cpu { vmcs_ptr: cur, ..v.c },
                regions: m.insert(pa as int, Region { launched: false, cleared: true, ..m[pa as int] }),
                active: v.active.remove(pa as int),
                ..v
            },
        )
    } else {
        vmfail_i(v, err)
    };
    v2 == setna_i(t, rf)  // setna rf
}

pub open spec fn vmclear_req(v: Vmx, rp: u64) -> bool {
    vmcs_op_req(v, rp)
}

pub open spec fn vmclear_ens(v: Vmx, rp: u64, failed: u64, v2: Vmx) -> bool {
    let pa = rd64(v.c.mem, rp as int);
    &&& failed == 0 || failed == 1
    &&& failed == 0 <==> pa_ok(pa) && pa != v.vmxon_ptr
    &&& failed == 0 ==> {
        &&& vmx_ready(v2) && vmx_frame(v, v2) && fields_kept(v, v2)
        &&& v2.c.vmx_on && v2.vmxon_ptr == v.vmxon_ptr && v2.ept_tlb == v.ept_tlb
        &&& v2.active == v.active.remove(pa as int)
        &&& v2.c.vmcs_ptr == (if v.c.vmcs_ptr == Some(pa) { None } else { v.c.vmcs_ptr })
        &&& !v2.regions[pa as int].launched && v2.regions[pa as int].cleared
        &&& forall|q: int|
            q != pa ==> (#[trigger] v2.regions[q]).launched == v.regions[q].launched
                && v2.regions[q].cleared == v.regions[q].cleared
    }
    &&& failed == 1 ==> vmfail_ens(v, v2)
}

pub proof fn vmclear_ok(v: Vmx, rp: int, err: u64, rf: int, v2: Vmx)
    requires
        vmclear_req(v, v.c.r[rp]),
        is_reg(rf),
        vmclear_asm(v, rp, err, rf, v2),
    ensures
        vmclear_ens(v, v.c.r[rp], failed(v2, rf), v2),
        only_regs(v.c.r, v2.c.r, iset![rf]),
{
    let pa = operand(v, rp);
    let m = regions_saved(v);
    let cur = if v.c.vmcs_ptr == Some(pa) { None } else { v.c.vmcs_ptr };
    let v1 = Vmx {
        c: Cpu { vmcs_ptr: cur, ..v.c },
        regions: m.insert(pa as int, Region { launched: false, cleared: true, ..m[pa as int] }),
        active: v.active.remove(pa as int),
        ..v
    };
    setna_ok(v1, err, rf);
    setna_ok(v, err, rf);
    assert(v1.regions.dom() =~= v.regions.dom());
}

pub proof fn vmclear_sat() -> (v: Vmx)
    ensures
        vmclear_req(v, SLOT),
{
    vmcs_op_witness()
}

#[verifier::external_body]
pub unsafe fn vmclear(region: *const u64, Tracked(h): Tracked<&mut VmxTok>) -> (failed: u8)
    requires
        vmclear_req(old(h)@, region as usize as u64),
    ensures
        vmclear_ens(old(h)@, region as usize as u64, failed as u64, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/vm/vmx/instructions.rs:122 level=derived name=vmptrld
// 作用: 执行 vmptrld, 让一个 VMCS 在本 CPU 上成为 active 和当前 VMCS.
// 前提: 本地中断已关闭 (函数要求传入 DisabledLocalIrqGuard); 本 CPU 处于 VMX root operation; 物理地址指向的 VMCS 区域归本 CPU 使用, 在别的 CPU 上不是 active. 分配之后至少执行过一次 vmclear. 存放物理地址的 8 字节归调用者.
// 保证: failed = 0 当且仅当地址按 4 KiB 对齐, 不超过物理地址宽度, 不是 VMXON 区域, 且 revision id 正确. 成功后它是当前 VMCS, 也是 active; 原来的当前 VMCS 仍是 active. 所有 VMCS 的字段和 launch state 不变.
// 保证: 失败时除了错误编号字段, VMX 状态不变, 当前 VMCS 还是原来的. 调用者拥有的内存, 系统寄存器和其他寄存器不变, 标志位只改算术标志.
// 注意: 硬件不检查这个 VMCS 是否在别的 CPU 上 active, 调用者 do_activate 会先让那个 CPU 执行 vmclear.
// 注意: 源码的安全说明只要求区域已初始化, 没有要求先执行 vmclear. 手册要求第一次使用前先 vmclear, 否则 launch state 不确定. 形式前提加上了这一条, 调用者 do_activate 满足它.
// 注意: 这里的 Vmx 令牌与 vcpu_run (x86_sys.rs) 的 Mach 令牌, 以及 Cpu 令牌没有联系. 这里得到的 launch state 和当前 VMCS 不能直接用来满足 vcpu_run 的前提, 要靠人工对应.
// 注意: 在别的 CPU 上不是 active 这一条, 写成物理地址不在幽灵量 active_elsewhere 中. 硬件不检查它. 别的 CPU 随时会激活或清除自己的 VMCS, 所以只有调用者持有这个 VMCS 的 state 锁时, 这个幽灵量才可靠.
pub open spec fn vmptrld_asm(v: Vmx, rp: int, err: u64, rf: int, v2: Vmx) -> bool {
    let pa = operand(v, rp);
    // vmptrld [rp]
    let t = if pa_ok(pa) && pa != v.vmxon_ptr && v.formatted.contains(pa as int) {
        let m = regions_saved(v);
        vmsucceed_i(
            Vmx {
                c: Cpu { vmcs_ptr: Some(pa), vmcs: m[pa as int].fields, ..v.c },
                regions: m,
                active: v.active.insert(pa as int),
                ..v
            },
        )
    } else {
        vmfail_i(v, err)
    };
    v2 == setna_i(t, rf)  // setna rf
}

pub open spec fn vmptrld_req(v: Vmx, rp: u64) -> bool {
    vmcs_op_req(v, rp) && v.regions[rd64(v.c.mem, rp as int) as int].cleared
}

pub open spec fn vmptrld_ens(v: Vmx, rp: u64, failed: u64, v2: Vmx) -> bool {
    let pa = rd64(v.c.mem, rp as int);
    &&& failed == 0 || failed == 1
    &&& failed == 0 <==> pa_ok(pa) && pa != v.vmxon_ptr && v.formatted.contains(pa as int)
    &&& failed == 0 ==> {
        &&& vmx_ready(v2) && vmx_frame(v, v2) && fields_kept(v, v2)
        &&& v2.c.vmx_on && v2.vmxon_ptr == v.vmxon_ptr && v2.ept_tlb == v.ept_tlb
        &&& v2.active == v.active.insert(pa as int)
        &&& v2.regions[pa as int].cleared
        &&& v2.c.vmcs_ptr == Some(pa)
        &&& forall|q: int|
            (#[trigger] v2.regions[q]).launched == v.regions[q].launched && v2.regions[q].cleared
                == v.regions[q].cleared
    }
    &&& failed == 1 ==> vmfail_ens(v, v2)
}

pub proof fn vmptrld_ok(v: Vmx, rp: int, err: u64, rf: int, v2: Vmx)
    requires
        vmptrld_req(v, v.c.r[rp]),
        is_reg(rf),
        vmptrld_asm(v, rp, err, rf, v2),
    ensures
        vmptrld_ens(v, v.c.r[rp], failed(v2, rf), v2),
        only_regs(v.c.r, v2.c.r, iset![rf]),
{
    let pa = operand(v, rp);
    let m = regions_saved(v);
    let v1 = Vmx {
        c: Cpu { vmcs_ptr: Some(pa), vmcs: m[pa as int].fields, ..v.c },
        regions: m,
        active: v.active.insert(pa as int),
        ..v
    };
    setna_ok(v1, err, rf);
    setna_ok(v, err, rf);
    assert(m.dom() =~= v.regions.dom());
}

pub proof fn vmptrld_sat() -> (v: Vmx)
    ensures
        vmptrld_req(v, SLOT),
{
    vmcs_op_witness()
}

#[verifier::external_body]
pub unsafe fn vmptrld(region: *const u64, Tracked(h): Tracked<&mut VmxTok>) -> (failed: u8)
    requires
        vmptrld_req(old(h)@, region as usize as u64),
    ensures
        vmptrld_ens(old(h)@, region as usize as u64, failed as u64, final(h)@),
{
    unimplemented!()
}

/// The part of `v` a VMCS field can hold; bits 14:13 of the encoding give its width.
pub open spec fn fit(f: int, v: u64) -> u64 {
    if (f / 0x2000) % 4 == 0 {
        v & 0xffff
    } else if (f / 0x2000) % 4 == 2 {
        v & 0xffff_ffff
    } else {
        v
    }
}

/// The guest segment access-rights fields, ES (0x4814) to TR (0x4822).
pub open spec fn is_ar(f: int) -> bool {
    0x4814 <= f <= 0x4822
}

/// Bits of an access-rights field that are not reserved: 0-7, 12-16.
pub spec const AR_BITS: u64 = 0x1F0FF;

/// What VMWRITE stores. Some CPUs (`drop`) clear the reserved access-rights bits.
pub open spec fn stored_field(f: int, v: u64, drop: bool) -> u64 {
    if is_ar(f) && drop { fit(f, v) & AR_BITS } else { fit(f, v) }
}

/// VM-exit information fields: bits 11:10 of the encoding are 1.
pub open spec fn exit_info(f: int) -> bool {
    (f / 0x400) % 4 == 1
}

pub spec const LINK_PTR: int = 0x2800;
pub spec const CR0_SHADOW: int = 0x6004;
pub spec const CR4_SHADOW: int = 0x6006;
pub spec const HOST_CR0: int = 0x6C00;
pub spec const HOST_CR3: int = 0x6C02;
pub spec const HOST_CR4: int = 0x6C04;
pub spec const HOST_FS_BASE: int = 0x6C06;
pub spec const HOST_GS_BASE: int = 0x6C08;

/// Storing `x` in field `f` does not harm the host. Host registers that the model
/// has are saved as they are now; there is no shadow VMCS. Guest state and
/// VM-exit information cannot reach the host, and the CR0/CR4 read shadows only
/// change what the guest reads. The owner must vet all the rest: other host
/// fields and the controls (bits 11:10 of the encoding are 3 and 0).
pub open spec fn host_ok(v: Vmx, f: int, x: u64) -> bool {
    if f == HOST_CR0 {
        x == v.c.sys[CR0]
    } else if f == HOST_CR3 {
        x == v.c.sys[CR3]
    } else if f == HOST_CR4 {
        x == v.c.sys[CR4]
    } else if f == HOST_FS_BASE {
        x == v.c.sys[FS_BASE]
    } else if f == HOST_GS_BASE {
        x == v.c.sys[GS_BASE] && gs_is_cpu_local_base(v.c)
    } else if f == LINK_PTR {
        x == u64::MAX
    } else if f == CR0_SHADOW || f == CR4_SHADOW {
        true
    } else {
        (f / 0x400) % 4 == 1 || (f / 0x400) % 4 == 2 || v.vetted.contains((f, x))
    }
}

/// `f` is a full 32-bit encoding (bit 0 clear, upper half of the register zero).
pub open spec fn field_req(v: Vmx, f: u64) -> bool {
    &&& vmx_ready(v) && v.c.vmx_on
    &&& f <= u32::MAX && f % 2 == 0
}

// @site src/arch/x86/vm/vmx/instructions.rs:146 level=derived name=vmread
// 作用: 执行 vmread, 读当前 VMCS 的一个字段.
// 前提: 本地中断已关闭 (函数要求传入 DisabledLocalIrqGuard); 本 CPU 处于 VMX root operation; 字段编码不超过 32 位 (参数类型是 u32), 最低位为 0.
// 保证: failed = 0 当且仅当有当前 VMCS 且 CPU 支持这个字段. 成功时 value 是字段的值, 窄于 64 位的字段高位为 0, VMX 状态不变. 失败时除了错误编号字段, VMX 状态不变.
// 保证: 内存, 系统寄存器和其他寄存器不变, 标志位只改算术标志.
// 注意: 失败时 value 的内容没有意义, 代码此时返回 Err, 没有使用它.
// 注意: 最低位为 1 的编码访问 64 位字段的高 32 位, 与原字段重叠, 模型没有涵盖, 所以前提里排除了. 源码中没有检查这一点.
// 注意: 这里的 Vmx 令牌与 vcpu_run (x86_sys.rs) 的 Mach 令牌, 以及 Cpu 令牌没有联系. 这里得到的 launch state 和当前 VMCS 不能直接用来满足 vcpu_run 的前提, 要靠人工对应.
pub open spec fn vmread_asm(v: Vmx, rv: int, ri: int, err: u64, junk: u64, rf: int, v2: Vmx) -> bool {
    let f = v.c.r[ri] as int;
    // vmread rv, ri
    let t = if v.c.vmcs_ptr is Some && v.c.vmcs.dom().contains(f) {
        vmsucceed_i(with_c(v, setr(v.c, rv, fit(f, v.c.vmcs[f]))))
    } else {
        vmfail_i(with_c(v, setr(v.c, rv, junk)), err)
    };
    v2 == setna_i(t, rf)  // setna rf
}

pub open spec fn vmread_req(v: Vmx, field: u64) -> bool {
    field_req(v, field)
}

pub open spec fn vmread_ens(v: Vmx, field: u64, value: u64, failed: u64, v2: Vmx) -> bool {
    let f = field as int;
    &&& failed == 0 || failed == 1
    &&& failed == 0 <==> v.c.vmcs_ptr is Some && v.c.vmcs.dom().contains(f)
    &&& failed == 0 ==> {
        &&& value == fit(f, v.c.vmcs[f])
        &&& vmx_ready(v2)
        &&& v2 == with_c(v, Cpu { r: v2.c.r, rflags: v2.c.rflags, ..v.c })
        &&& v2.c.r[RSP] == v.c.r[RSP]
        &&& flags_ok(v.c.rflags, v2.c.rflags)
    }
    &&& failed == 1 ==> vmfail_ens(v, v2)
}

pub proof fn vmread_ok(v: Vmx, rv: int, ri: int, err: u64, junk: u64, rf: int, v2: Vmx)
    requires
        vmread_req(v, v.c.r[ri]),
        is_reg(rv) && is_reg(rf) && rv != rf,
        vmread_asm(v, rv, ri, err, junk, rf, v2),
    ensures
        vmread_ens(v, v.c.r[ri], v2.c.r[rv], failed(v2, rf), v2),
        only_regs(v.c.r, v2.c.r, iset![rv, rf]),
{
    let f = v.c.r[ri] as int;
    setna_ok(with_c(v, setr(v.c, rv, fit(f, v.c.vmcs[f]))), err, rf);
    setna_ok(with_c(v, setr(v.c, rv, junk)), err, rf);
}

pub proof fn vmread_sat() -> (v: Vmx)
    ensures
        vmread_req(v, 0x681E),
        v.c.vmcs_ptr is Some && v.c.vmcs.dom().contains(0x681E),
{
    vmx_witness()
}

#[verifier::external_body]
pub unsafe fn vmread(field: u64, Tracked(h): Tracked<&mut VmxTok>) -> (ret: (u64, u8))
    requires
        vmread_req(old(h)@, field),
    ensures
        vmread_ens(old(h)@, field, ret.0, ret.1 as u64, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/vm/vmx/instructions.rs:176 level=derived name=vmwrite
// 作用: 执行 vmwrite, 写当前 VMCS 的一个字段.
// 前提: 本地中断已关闭 (函数要求传入 DisabledLocalIrqGuard); 本 CPU 处于 VMX root operation; 字段编码不超过 32 位 (参数类型是 u32), 最低位为 0. 写客户机段的访问权限字段时, 保留位 (8 到 11 位, 17 到 31 位) 为 0. 写入的值不破坏宿主 (host_ok): 宿主的 CR0, CR3, CR4, FS 基址, GS 基址字段等于这些寄存器现在的值, VMCS link pointer 是全 1; 其他宿主状态字段和控制字段的值, 必须是调用者检查过的 (在 vetted 中). 其他客户机状态字段, VM exit 信息字段, 以及 CR0 和 CR4 的 read shadow 没有这项要求: read shadow 只影响客户机读到的值, load_guest_context 直接写入客户机给出的值.
// 保证: failed = 0 当且仅当有当前 VMCS, CPU 支持这个字段, 且字段可写. 成功时字段变为 value 截断到字段宽度的结果, 其他字段不变. 失败时除了错误编号字段, VMX 状态不变.
// 保证: 内存, 系统寄存器和其他寄存器不变, 标志位只改算术标志. 写完再读, 得到截断后的值 (vmwrite_read).
// 注意: 写入的值是否破坏宿主, 要到 VM entry 和 VM exit 时才看得出来, 所以 _ok 的证明没有用到 host_ok. vetted 只记录调用者检查过哪些值, 模型没有给出往里添加的步骤, 要由调用者自己的前提带进来. 检查的内容仍靠人工: 例如 EPT 要隔离客户机, 指向的页在 VM exit 之前要一直有效, HOST_RIP 要指向退出处理代码.
// 注意: 宿主字段等于现在的寄存器值, 还不等于 VM exit 时仍然正确. CR0, CR3, CR4 和 FS 基址每次运行前由 sync_host 重写, 从写入到 VM exit 之间不能切换任务. GS 基址等字段只在 VMCS 换到新的 CPU 时由 setup_fixed_host 写一次, 之后可以切换任务, 但不能换 CPU 而不重写. 这是后面代码的义务, 不能写成这条指令的前提.
// 注意: 有的 CPU 写访问权限字段时会丢掉保留位, 有的会留下, 所以前提要求保留位为 0. 代码用 vmcs_access_rights 逐位拼出这个值, 保留位总是 0.
// 注意: 截断会悄悄丢掉高位, 代码不会报错. 值是否合法, 硬件到 VM entry 时才检查.
// 注意: VM exit 信息字段是只读的, 只有 IA32_VMX_MISC 第 29 位为 1 的 CPU 才可以写. 最低位为 1 的编码没有涵盖, 同 vmread.
// 注意: 这里的 Vmx 令牌与 vcpu_run (x86_sys.rs) 的 Mach 令牌, 以及 Cpu 令牌没有联系. 这里得到的 launch state 和当前 VMCS 不能直接用来满足 vcpu_run 的前提, 要靠人工对应.
pub open spec fn vmwrite_asm(
    v: Vmx,
    ri: int,
    rv: int,
    drop: bool,
    err: u64,
    rf: int,
    v2: Vmx,
) -> bool {
    let f = v.c.r[ri] as int;
    let x = stored_field(f, v.c.r[rv], drop);
    // vmwrite ri, rv
    let t = if v.c.vmcs_ptr is Some && v.c.vmcs.dom().contains(f) && (exit_info(f)
        ==> v.ro_writable) {
        vmsucceed_i(with_c(v, Cpu { vmcs: v.c.vmcs.insert(f, x), ..v.c }))
    } else {
        vmfail_i(v, err)
    };
    v2 == setna_i(t, rf)  // setna rf
}

pub open spec fn vmwrite_req(v: Vmx, field: u64, value: u64) -> bool {
    &&& field_req(v, field)
    &&& is_ar(field as int) ==> fit(field as int, value) & !AR_BITS == 0
    &&& host_ok(v, field as int, fit(field as int, value))
}

pub open spec fn vmwrite_ens(v: Vmx, field: u64, value: u64, failed: u64, v2: Vmx) -> bool {
    let f = field as int;
    &&& failed == 0 || failed == 1
    &&& failed == 0 <==> v.c.vmcs_ptr is Some && v.c.vmcs.dom().contains(f) && (exit_info(f)
        ==> v.ro_writable)
    &&& failed == 0 ==> {
        &&& vmx_ready(v2)
        &&& v2 == with_c(v, Cpu { r: v2.c.r, rflags: v2.c.rflags, vmcs: v2.c.vmcs, ..v.c })
        &&& flags_ok(v.c.rflags, v2.c.rflags)
        &&& v2.c.vmcs == v.c.vmcs.insert(f, fit(f, value))
        &&& v2.c.vmcs.dom() == v.c.vmcs.dom()
        &&& v2.c.r[RSP] == v.c.r[RSP]
    }
    &&& failed == 1 ==> vmfail_ens(v, v2)
}

pub proof fn vmwrite_ok(v: Vmx, ri: int, rv: int, drop: bool, err: u64, rf: int, v2: Vmx)
    requires
        vmwrite_req(v, v.c.r[ri], v.c.r[rv]),
        is_reg(rf),
        vmwrite_asm(v, ri, rv, drop, err, rf, v2),
    ensures
        vmwrite_ens(v, v.c.r[ri], v.c.r[rv], failed(v2, rf), v2),
        only_regs(v.c.r, v2.c.r, iset![rf]),
{
    let f = v.c.r[ri] as int;
    let x = fit(f, v.c.r[rv]);
    assert(x & !0x1F0FF == 0 ==> x & 0x1F0FF == x) by (bit_vector);
    let v1 = with_c(v, Cpu { vmcs: v.c.vmcs.insert(f, x), ..v.c });
    setna_ok(v1, err, rf);
    setna_ok(v, err, rf);
    if v.c.vmcs.dom().contains(f) {
        assert(v1.c.vmcs.dom() =~= v.c.vmcs.dom());
    }
}

/// A read after a successful write returns the truncated value.
pub proof fn vmwrite_read(v: Vmx, f: u64, value: u64, v1: Vmx, got: u64, bad: u64, v2: Vmx)
    requires
        vmwrite_ens(v, f, value, 0, v1),
        vmread_ens(v1, f, got, bad, v2),
    ensures
        bad == 0,
        got == fit(f as int, value),
{
    assert((value & 0xffff) & 0xffff == value & 0xffff) by (bit_vector);
    assert((value & 0xffff_ffff) & 0xffff_ffff == value & 0xffff_ffff) by (bit_vector);
}

pub proof fn vmwrite_sat() -> (v: Vmx)
    ensures
        vmwrite_req(v, 0x681E, 0),
        v.c.vmcs_ptr is Some && v.c.vmcs.dom().contains(0x681E) && !exit_info(0x681E),
{
    vmx_witness()
}

#[verifier::external_body]
pub unsafe fn vmwrite(field: u64, value: u64, Tracked(h): Tracked<&mut VmxTok>) -> (failed: u8)
    requires
        vmwrite_req(old(h)@, field, value),
    ensures
        vmwrite_ens(old(h)@, field, value, failed as u64, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/vm/vmx/instructions.rs:211 level=derived name=invept_all_contexts
// 作用: 执行类型 2 的 invept, 让本 CPU 上由任何 EPT 得出的地址翻译缓存都失效.
// 前提: 本地中断已关闭 (函数要求传入 DisabledLocalIrqGuard); 本 CPU 处于 VMX root operation; CPU 支持 invept 指令, 否则触发 #UD; 类型操作数是 2 (代码里是常量); 16 字节描述符归调用者, 内容全为 0.
// 保证: failed = 0 当且仅当 CPU 支持类型 2. 成功后本 CPU 不再缓存之前由 EPT 得出的翻译. 失败时缓存不变, 除了错误编号字段, VMX 状态不变.
// 保证: 内存, 系统寄存器和其他寄存器不变, 标志位只改算术标志.
// 注意: 只影响本 CPU. 释放 EPT 用过的页之前, 每个 CPU 都要执行一次, 由 invept.rs 的 invalidate 发 IPI 完成.
// 注意: 之后再进入客户机, 会按当时的 EPT 重新缓存. 先改 EPT 再执行这条指令, 由调用者保证.
// 注意: 两项能力在启用 VMX 之前由 check_ept_support 检查. 调用者 flush_pending 对结果做 unwrap, 失败会 panic.
// 注意: 这里的 Vmx 令牌与 vcpu_run (x86_sys.rs) 的 Mach 令牌, 以及 Cpu 令牌没有联系. 这里得到的 launch state 和当前 VMCS 不能直接用来满足 vcpu_run 的前提, 要靠人工对应.
pub open spec fn invept_all_contexts_asm(v: Vmx, rt: int, rp: int, err: u64, rf: int, v2: Vmx) -> bool {
    // invept rt, [rp]: only type 2 is transcribed, other types are left open.
    let t = if v.has_invept_all {
        vmsucceed_i(Vmx { ept_tlb: ISet::empty(), ..v })
    } else {
        vmfail_i(v, err)
    };
    v.c.r[rt] == 2 ==> v2 == setna_i(t, rf)  // setna rf
}

pub open spec fn invept_all_contexts_req(v: Vmx, desc: u64) -> bool {
    &&& vmx_ready(v) && v.c.vmx_on && v.has_invept
    &&& vmx_mem_req(v, desc, 16)
    &&& rd64(v.c.mem, desc as int) == 0 && rd64(v.c.mem, desc + 8) == 0
}

pub open spec fn invept_all_contexts_ens(v: Vmx, failed: u64, v2: Vmx) -> bool {
    &&& failed == 0 || failed == 1
    &&& failed == 0 <==> v.has_invept_all
    &&& failed == 0 ==> {
        &&& vmx_ready(v2)
        &&& v2 == (Vmx {
            c: Cpu { r: v2.c.r, rflags: v2.c.rflags, ..v.c },
            ept_tlb: ISet::empty(),
            ..v
        })
        &&& v2.c.r[RSP] == v.c.r[RSP]
        &&& flags_ok(v.c.rflags, v2.c.rflags)
    }
    &&& failed == 1 ==> vmfail_ens(v, v2)
}

pub proof fn invept_all_contexts_ok(v: Vmx, rt: int, rp: int, err: u64, rf: int, v2: Vmx)
    requires
        invept_all_contexts_req(v, v.c.r[rp]),
        v.c.r[rt] == 2,
        is_reg(rf),
        invept_all_contexts_asm(v, rt, rp, err, rf, v2),
    ensures
        invept_all_contexts_ens(v, failed(v2, rf), v2),
        only_regs(v.c.r, v2.c.r, iset![rf]),
{
    setna_ok(Vmx { ept_tlb: ISet::empty(), ..v }, err, rf);
    setna_ok(v, err, rf);
}

pub proof fn invept_all_contexts_sat() -> (v: Vmx)
    ensures
        invept_all_contexts_req(v, SLOT),
{
    vmx_witness()
}

#[verifier::external_body]
pub unsafe fn invept_all_contexts(
    descriptor: *const [u64; 2],
    Tracked(h): Tracked<&mut VmxTok>,
) -> (failed: u8)
    requires
        invept_all_contexts_req(old(h)@, descriptor as *const u64 as usize as u64),
    ensures
        invept_all_contexts_ens(old(h)@, failed as u64, final(h)@),
{
    unimplemented!()
}

// ============================================================ control registers
// @site src/arch/x86/vm/x86.rs:5 level=derived name=write_cr2_raw
// 作用: 写 CR2. 进入客户机之前用它恢复客户机的 CR2.
// 前提: 在内核态执行 (CR2 可访问).
// 保证: CR2 = value. 其他系统寄存器, 内存和通用寄存器不变, 标志位只改算术标志. asm! 没有声明 preserves_flags, 这是对的.
// 注意: 本 CPU 上任何缺页都会改 CR2. 要让客户机看到这个值, 从这里到 VM entry 之间不能发生缺页, 也不能换 CPU. 函数的签名和注释没有写这一点. 唯一的调用者 load_run_state 是在关中断时调用的.
// 注意: asm! 没有写任何选项, 编译器按最保守的情况处理, 没有问题.
pub open spec fn write_cr2_raw_asm(s: Cpu, rv: int, f: u64, s2: Cpu) -> bool {
    // mov cr2, rv. The arithmetic flags are undefined afterwards.
    flags_ok(s.rflags, f) && s2 == Cpu { rflags: f, ..setsys(s, CR2, s.r[rv]) }
}

pub open spec fn write_cr2_raw_req(s: Cpu) -> bool {
    legal(s, CR2)
}

pub open spec fn write_cr2_raw_ens(s: Cpu, value: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { sys: s.sys.insert(CR2, value), rflags: s2.rflags, ..s })
    &&& s2.sys.dom() == s.sys.dom()
    &&& flags_ok(s.rflags, s2.rflags)
}

pub proof fn write_cr2_raw_ok(s: Cpu, rv: int, f: u64, s2: Cpu)
    requires
        write_cr2_raw_req(s),
        write_cr2_raw_asm(s, rv, f, s2),
    ensures
        write_cr2_raw_ens(s, s.r[rv], s2),
        only_regs(s.r, s2.r, iset![]),
{
    assert(s2.sys.dom() =~= s.sys.dom());
}

pub proof fn write_cr2_raw_sat() -> (s: Cpu)
    ensures
        write_cr2_raw_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn write_cr2_raw(value: u64, Tracked(h): Tracked<&mut CpuTok>)
    requires
        write_cr2_raw_req(old(h)@),
    ensures
        write_cr2_raw_ens(old(h)@, value, final(h)@),
{
    unimplemented!()
}

// @site src/arch/x86/vm/x86.rs:11 level=derived name=read_cr3_raw
// 作用: 读 CR3 的原始值, 用来填写 VMCS 中宿主的 CR3 字段.
// 前提: 在内核态执行 (CR3 可访问).
// 保证: 返回 CR3 的值, 包括低位的控制位. 其他寄存器, 内存和系统寄存器不变, 标志位只改算术标志. asm! 没有声明 preserves_flags, 这是对的.
// 注意: 切换任务会换 CR3. 要让这个值在 VM exit 时仍然正确, 从这里到 VM exit 之间不能切换任务. 唯一的调用者 sync_host 是在关中断时调用的.
pub open spec fn read_cr3_raw_asm(s: Cpu, d: int, f: u64, s2: Cpu) -> bool {
    // mov d, cr3. The arithmetic flags are undefined afterwards.
    flags_ok(s.rflags, f) && s2 == Cpu { rflags: f, ..setr(s, d, s.sys[CR3]) }
}

pub open spec fn read_cr3_raw_req(s: Cpu) -> bool {
    legal(s, CR3)
}

pub open spec fn read_cr3_raw_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.sys[CR3]
    &&& s2 == (Cpu { r: s2.r, rflags: s2.rflags, ..s })
    &&& s2.r[RSP] == s.r[RSP]
    &&& flags_ok(s.rflags, s2.rflags)
}

pub proof fn read_cr3_raw_ok(s: Cpu, d: int, f: u64, s2: Cpu)
    requires
        read_cr3_raw_req(s),
        is_reg(d),
        read_cr3_raw_asm(s, d, f, s2),
    ensures
        read_cr3_raw_ens(s, s2.r[d], s2),
        only_regs(s.r, s2.r, iset![d]),
{
}

pub proof fn read_cr3_raw_sat() -> (s: Cpu)
    ensures
        read_cr3_raw_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn read_cr3_raw(Tracked(h): Tracked<&mut CpuTok>) -> (value: usize)
    requires
        read_cr3_raw_req(old(h)@),
    ensures
        read_cr3_raw_ens(old(h)@, value as u64, final(h)@),
{
    unimplemented!()
}

} // verus!
