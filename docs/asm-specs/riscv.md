# RISC-V：逐处规约

由 `routes/asm-verus/gendoc.py` 生成，不要手工修改。中文说明后面是 Verus 中的前提和保证；
转写和证明在源码里。`derived` 表示已证明转写出的指令满足契约，`contract` 表示只有契约。

| 位置 | 名称 | 级别 |
| --- | --- | --- |
| `src/arch/riscv/boot/mod.rs:21` | [`bsp_boot`](#bsp_boot) | derived |
| `src/arch/riscv/boot/smp.rs:16` | [`ap_boot`](#ap_boot) | derived |
| `src/arch/riscv/cpu/context.rs:454` | [`fpu`](#fpu) | derived |
| `src/arch/riscv/cpu/local.rs:9` | [`get_base`](#get_base) | derived |
| `src/arch/riscv/mm/mod.rs:152` | [`cbo_inval`](#cbo_inval) | derived |
| `src/arch/riscv/mm/mod.rs:154` | [`cbo_clean`](#cbo_clean) | derived |
| `src/arch/riscv/mm/util.rs:5` | [`memcpy_fallible`](#memcpy_fallible) | derived |
| `src/arch/riscv/mm/util.rs:6` | [`memset_fallible`](#memset_fallible) | derived |
| `src/arch/riscv/mm/util.rs:8` | [`atomic_load_fallible`](#atomic_load_fallible) | derived |
| `src/arch/riscv/mm/util.rs:9` | [`atomic_cmpxchg_fallible`](#atomic_cmpxchg_fallible) | derived |
| `src/arch/riscv/mod.rs:143` | [`read_seed`](#read_seed) | derived |
| `src/arch/riscv/task/mod.rs:7` | [`context_switch`](#context_switch) | derived |
| `src/arch/riscv/timer/mod.rs:121` | [`set_stimecmp`](#set_stimecmp) | derived |
| `src/arch/riscv/trap/trap.rs:37` | [`trap`](#trap) | derived |
| `src/arch/riscv/trap/trap.rs:60` | [`clear_sscratch`](#clear_sscratch) | derived |
| `src/arch/riscv/trap/trap.rs:62` | [`set_stvec`](#set_stvec) | derived |
| `src/arch/riscv/vm/csr.rs:33` | [`hcsr_read`](#hcsr_read) | derived |
| `src/arch/riscv/vm/csr.rs:49` | [`hcsr_write`](#hcsr_write) | derived |
| `src/arch/riscv/vm/csr.rs:66` | [`hcsr_swap`](#hcsr_swap) | derived |

## bsp_boot

`src/arch/riscv/boot/mod.rs:21`，`bsp_boot.S`。[源码](../../routes/asm-verus/riscv.rs#L2518)

- **作用**：启动 CPU 的入口. 检查装载地址, 把虚实地址差写进 __kernel_loaded_offset, 填好 Sv39 和 Sv48 两套启动页表里指向内核的项, 打开分页 (先试 Sv48, 不支持再试 Sv39), 切到高地址的栈, 清零 .bss, 设 gp, 跳到 riscv_boot.
- **前提**：SBI 约定: a0 = hartid, a1 = 设备树地址 (s.k.hartid, s.k.dtb), S 模式 (s.k.smode), 中断关, satp = 0, 所以 PC 是物理地址. 镜像, 页表, .bss 都归它独占, 互不重叠; 只有一个 hart 进入, 这由令牌独占这些内存表达. __kernel_loaded_offset 按 8 对齐. 链接给出的 CPU-local 起始地址就是本 hart 的基址 (s.k.base).
- **前提**：静态写入的恒等映射和线性映射的页表项还在 (static_ptes): Sv48 根表的第 0, 256 项, Sv39 根表的第 0..128, 256..384 项. 开分页之后, 跳到高地址之前, 取指靠恒等映射.
- **前提**：镜像占用的 2 MiB 页不超过 511 个, 否则会写出 bsp_boot_l2pt. 汇编不检查这一点, 由链接脚本保证 (riscv64.ld.template 断言 __kernel_end <= 0xffffffffc0000000, 正好是 511 页).
- **保证**：到达 riscv_boot 时 a0, a1 不变; satp 指向硬件接受的那种模式 (s.k.mode) 的根表; 恒等映射和线性映射的页表项不变; 内核第 i 个 2 MiB 页映射到装载地址加 i*2 MiB; .bss 全为 0; sp 是启动栈顶, gp 是启动 CPU 的 CPU-local 基址, 所以 get_base 的前提从这时起成立.
- **保证**：除上面写到的地方外, 内存 (包括静态写好的页表项) 和其他 CSR 都不变.
- **注意**：装载地址没有按 2 MiB 对齐, 结尾超过 128 GiB, 或两种分页模式都不支持时, 代码停在死循环, 不会到达 riscv_boot. 这里的规约只描述到达的情形.
- **注意**：static_ptes 说的是内存里的页表项. 硬件按这些页表项翻译地址这一步没有建模.
- **注意**：退回 Sv39 后, Rust 一侧仍按 48 位布局计算地址 (已知缺陷). ra 和 s0 没有设置.

```rust
pub open spec fn bsp_boot_req(s: Hart, y: BspSyms) -> bool {
    &&& legal(s, SATP) && s.csr[SATP] == 0
    &&& s.k.smode && irq_off(s)
    &&& s.x[A0] == s.k.hartid && s.x[A1] == s.k.dtb
    &&& y.cpu_local_va == s.k.base
    &&& bsp_syms_ok(y)
    &&& y.offset_cell % 8 == 0
    &&& static_ptes(s.mem, y)
    &&& n_huge(y) <= 511  // asserted by the linker script
    &&& owns(s.mem, y.l2 as int, 4096)
    &&& owns(s.mem, y.l3_39 as int, 4096)
    &&& owns(s.mem, y.l3_48 as int, 4096)
    &&& owns(s.mem, y.l4_48 as int, 4096)
    &&& owns(s.mem, y.offset_cell as int, 8)
    &&& owns(s.mem, y.bss as int, y.bss_len as int)
}

pub open spec fn bsp_boot_ens(s: Hart, y: BspSyms, s2: Hart) -> bool {
    let m = s2.mem;
    &&& s2.x[A0] == s.k.hartid && s2.x[A1] == s.k.dtb
    &&& s2.x[SP] == y.stack_top_va && s2.x[GP] == y.cpu_local_va
    &&& s2.k == s.k && get_base_req(s2)
    &&& s.k.mode == 9 && s2.csr[SATP] == satp_of(y.l4_48, 9) || s.k.mode == 8 && s2.csr[SATP]
        == satp_of(y.l3_39, 8)
    &&& static_ptes(m, y)
    &&& rd64(m, y.offset_cell as int) == y.start_va - y.start
    &&& forall|i: int|
        0 <= i < n_huge(y) ==> pte_pa(#[trigger] rd64(m, y.l2 + 8 + i * 8)) == y.start + i * MB2
    &&& pte_pa(rd64(m, y.l3_39 + 510 * 8)) == y.l2
    &&& pte_pa(rd64(m, y.l3_48 + 510 * 8)) == y.l2
    &&& pte_pa(rd64(m, y.l4_48 + 511 * 8)) == y.l3_48
    &&& forall|i: int| y.bss <= i < y.bss + y.bss_len ==> #[trigger] m[i] == 0
    &&& m.dom() == s.mem.dom()
    // everything else, including the static page table entries, is as loaded
    &&& forall|i: int| !bsp_writes(y, i) ==> #[trigger] m[i] == s.mem[i]
    &&& forall|c: int| c != SATP ==> #[trigger] s2.csr[c] == s.csr[c]
    &&& cache_wf(s) ==> cache_wf(s2)
}
```

已证明：`pte_ok`、`static_kept`、`bsp_boot_ok`。

## ap_boot

`src/arch/riscv/boot/smp.rs:16`，`ap_boot.S`。[源码](../../routes/asm-verus/riscv.rs#L2772)

- **作用**：其他 CPU 的入口. 读启动 CPU 留下的页表根并打开分页, 用 lr.d/sc.d 原子地领取一个 CPU 编号, 按编号取自己的栈和 CPU-local 基址, 跳到 riscv_ap_early_entry(编号, hartid).
- **前提**：a0 = hartid (s.k.hartid), S 模式, 中断关, satp = 0, 所以 PC 是物理地址. 启动 CPU 已写好页表根, 信息数组的地址和内容, 并且这些写入对本 hart 可见, 也就是本 hart 的 mem 里就是这些值. 计数器按 8 对齐 (lr.d 要求). 领到的编号 id 满足 1 <= id < num_cpus, 数组第 id-1 项的第二个字是本 hart 的 CPU-local 基址.
- **前提**：页表根指向的页表符合本 hart 接受的分页模式的格式, 并且把启动代码同时映射在物理地址和高地址 (s.k.roots).
- **保证**：到达入口时 a0 = id, a1 = hartid; sp 和 gp 来自数组第 id-1 项, gp 是本 hart 的基址; fp = 0; satp 是启动 CPU 的页表根加本 hart 的模式; 计数器加 1, 所以每个 hart 领到的编号都不同.
- **注意**：计数器被多个 hart 同时修改, 这里把 lr.d/sc.d 循环当作一次原子的取值加 1. 编号互不相同由 ap_ids_distinct 说明.
- **注意**：启动 CPU 用普通写入准备这些数据, 之后没有 fence, 可见性依赖 SBI 固件. 本 hart 自己探测分页模式, 若与启动 CPU 的不同, 页表格式就对不上, 前提里 s.k.roots 一条就不成立.
- **注意**：源码的注释说, 到达这里时是 M 模式还是 S 模式取决于 SBI 实现. 按 SBI 的 HSM 扩展是 S 模式, 且 satp = 0, sstatus.SIE = 0. M 模式下 satp 不影响取指, 之后跳到高地址会失败.

```rust
pub open spec fn ap_boot_req(s: Hart, y: ApSyms, num_cpus: u64) -> bool {
    let arr = rd64(s.mem, y.arr_cell as int);
    let tail = y.tail_cell as int;
    let id = rd64(s.mem, tail);
    &&& legal(s, SATP) && s.csr[SATP] == 0
    &&& s.k.smode && irq_off(s)
    &&& s.x[A0] == s.k.hartid
    &&& s.k.roots.contains((rd64(s.mem, y.root_cell as int), s.k.mode))
    &&& y.root_cell % 8 == 0 && y.arr_cell % 8 == 0 && tail % 8 == 0 && arr % 8 == 0
    &&& ap_slot(s.mem, arr as int, id - 1).1 == s.k.base
    &&& owns(s.mem, y.root_cell as int, 8) && owns(s.mem, y.arr_cell as int, 8) && owns(
        s.mem,
        tail,
        8,
    )
    &&& 1 <= id < num_cpus
    &&& owns(s.mem, arr as int, (num_cpus - 1) * 16)
    &&& apart(tail, 8, arr as int, (num_cpus - 1) * 16)
    &&& apart(tail, 8, y.root_cell as int, 8) && apart(tail, 8, y.arr_cell as int, 8)
}

pub open spec fn ap_boot_ens(s: Hart, y: ApSyms, num_cpus: u64, s2: Hart) -> bool {
    let id = s2.x[A0];
    let arr = rd64(s2.mem, y.arr_cell as int);
    &&& 1 <= id < num_cpus
    &&& id == rd64(s.mem, y.tail_cell as int)
    &&& s2.x[A1] == s.k.hartid
    &&& s2.x[8] == 0  // fp: ends the call chain
    &&& s2.k == s.k && get_base_req(s2)
    &&& (s2.x[SP], s2.x[GP]) == ap_slot(s2.mem, arr as int, id - 1)
    &&& s2.csr[SATP] == satp_of(rd64(s.mem, y.root_cell as int), s.k.mode)
    &&& s.k.mode == 8 || s.k.mode == 9
    &&& rd64(s2.mem, y.tail_cell as int) == id + 1
    &&& mem_frame(s.mem, s2.mem, y.tail_cell as int, 8)
    &&& forall|c: int| c != SATP ==> #[trigger] s2.csr[c] == s.csr[c]
    &&& cache_wf(s) ==> cache_wf(s2)
}
```

已证明：`ap_boot_ok`、`ap_ids_distinct`。

## fpu

`src/arch/riscv/cpu/context.rs:454`，`fpu.S`。[源码](../../routes/asm-verus/riscv.rs#L1558)

- **作用**：保存或恢复 32 个浮点寄存器和 fcsr. F, D, Q 三种扩展各有一对函数, 只有寄存器宽度 w 不同 (4, 8, 16 字节).
- **前提**：w 等于硬件浮点寄存器的宽度 (s.k.flen), 也就是用硬件支持的最宽的扩展; 上下文内存 (32*w + 4 字节) 归调用者, 地址是 w 的倍数; 中断已关, 所以执行期间别的任务不会用到本 hart 的浮点.
- **保证**：保存后内存里依次是 f0..f31 和 fcsr, 浮点状态不变. 恢复后浮点寄存器等于内存中的值. 两者返回时 FS 都是 0 (浮点关闭), 其余 sstatus 位不变 (只读的汇总位 SD 随 FS 变化, 不作保证); 只改动 t0, t1.
- **保证**：先保存再恢复, 浮点状态与原来相同 (fpu_roundtrip).
- **注意**：在更宽的硬件上用较窄的函数会丢掉寄存器的高位, 恢复后也不等于原值, 所以前提要求宽度相等. FpuContext::new 按 Q, D, F 的次序选, 满足这一条.
- **注意**：函数无条件地把 FS 清为 0, 不恢复进入时的值.
- **注意**：Q 扩展每次访问 16 字节, 而 Rust 一侧的结构 QFpuContext 只保证 8 字节对齐, 未对齐时可能陷入, 所以 w = 16 时 Rust 的类型保证不了这里的对齐前提. Q 的 64 条指令是手工编码的, 用 GNU as 汇编 fsq, flq 逐条对比过, 编码一致.

```rust
pub open spec fn fpu_req(s: Hart, ctx: u64, w: nat) -> bool {
    &&& fpu_width(w) && w == s.k.flen
    &&& legal(s, SSTATUS)
    &&& irq_off(s)
    &&& ctx as int % w as int == 0
    &&& s.f.dom() == IMap::<int, nat>::new(|i: int| 0 <= i < 32, |i: int| 0).dom()
    &&& cells_fit(w, s.f, 32)
    &&& s.fcsr <= 0xff
    &&& owns(s.mem, ctx as int, fpu_size(w))
    &&& ctx + fpu_size(w) <= u64::MAX
}

pub open spec fn fpu_save_ens(s: Hart, ctx: u64, w: nat, s2: Hart) -> bool {
    &&& settled(s, Hart { x: s2.x, mem: s2.mem, csr: s2.csr, ..s }, s2)
    &&& fs_off(s.csr[SSTATUS], s2.csr[SSTATUS])
    &&& s2.csr =~= s.csr.insert(SSTATUS, s2.csr[SSTATUS])
    &&& mem_frame(s.mem, s2.mem, ctx as int, fpu_size(w))
    &&& holds_fpu(s2.mem, ctx as int, w, s.f, s.fcsr)
    &&& keeps_abi(s, s2)
}

pub open spec fn fpu_load_ens(s: Hart, ctx: u64, w: nat, s2: Hart) -> bool {
    &&& settled(s, Hart { x: s2.x, f: s2.f, fcsr: s2.fcsr, csr: s2.csr, ..s }, s2)
    &&& keeps_abi(s, s2)
    &&& fs_off(s.csr[SSTATUS], s2.csr[SSTATUS])
    &&& s2.csr =~= s.csr.insert(SSTATUS, s2.csr[SSTATUS])
    &&& forall|f: IMap<int, nat>, fcsr: u64|
        fcsr <= 0xff && f.dom() == s.f.dom() && #[trigger] holds_fpu(s.mem, ctx as int, w, f, fcsr)
            ==> s2.f == f && s2.fcsr == fcsr
}
```

已证明：`fs_roundtrip`、`fpu_save_ok`、`fpu_load_ok`、`fpu_roundtrip`。

## get_base

`src/arch/riscv/cpu/local.rs:9`，`fn get_base`。[源码](../../routes/asm-verus/riscv.rs#L333)

```rust
asm!(
            "mv {gp}, gp",
            gp = out(reg) gp,
            options(preserves_flags, nostack)
        )
```

- **作用**：把 gp 复制到编译器选的寄存器, 得到本 hart 的 CPU-local 基址.
- **前提**：输出寄存器不是 x0; gp 不变量成立 (gp 等于当前 hart 的基址 s.k.base).
- **保证**：返回 gp 的值, 即本 hart 的基址; 除输出寄存器外什么都不变.
- **注意**：指令本身没有前提. gp 不变量是把结果当作基址用时才需要的, 源码没有写出它.
- **注意**：返回后任务若迁移到别的 hart, 这个基址就过期. 使用期间要关中断或禁止抢占, 这条由调用者保证.
- **注意**：陷入返回时恢复旧的 gp, 任务在缺页处理中迁移后 gp 不变量会被破坏 (已知缺陷, 见 trap 一节的 gp_after_migration).

```rust
pub open spec fn get_base_req(s: Hart) -> bool {
    s.x[GP] == s.k.base
}

pub open spec fn get_base_ens(s: Hart, ret: u64, s2: Hart) -> bool {
    &&& ret == s.x[GP] && ret == s.k.base
    &&& same_but_x(s, s2)
}
```

已证明：`get_base_ok`。

## cbo_inval

`src/arch/riscv/mm/mod.rs:152`，`fn sync_dma_range`。[源码](../../routes/asm-verus/riscv.rs#L886)

```rust
asm!("cbo.inval ({})", in(reg) addr, options(nostack, preserves_flags))
```

- **作用**：让地址所在的缓存块失效, 使 CPU 之后读到设备写入内存的数据.
- **前提**：cbo.inval 可用: 硬件有 Zicbom, 固件设了 menvcfg.CBIE (s.k.cbo_inval; 代码只检查前者). 块大小 b 与硬件一致. 整个块都归调用者. 块内没有脏字节, 否则结果取决于固件的设置.
- **保证**：块内 CPU 看到的值变为主存中的值; 主存不变; 块外不变.
- **注意**：固件可以把 cbo.inval 设成先写回再失效 (CBIE=01) 或直接丢弃 (CBIE=11), 参数 flush 表示这两种情况. 有脏字节时, 前者会用旧数据盖掉设备写的数据, 后者会丢失 CPU 写的数据, 所以前提里要求没有脏字节. 源码没有写出这个要求.
- **注意**：其他汇编的规约在写过内存之后不再保留"哪些字节是脏的"这一信息, 所以中间隔着别的写入时, 要先 cbo.clean 才能满足这里的前提.

```rust
pub open spec fn cbo_inval_req(s: Hart, b: int, addr: u64) -> bool {
    &&& s.k.cbo_inval
    &&& cbo_req(s, b, addr)
    &&& forall|i: int| in_block(b, addr, i) ==> !#[trigger] s.dirty.contains(i)
}

pub open spec fn cbo_inval_ens(s: Hart, b: int, addr: u64, s2: Hart) -> bool {
    &&& s2 == (Hart { mem: s2.mem, cache: s2.cache, dirty: s2.dirty, ..s })
    &&& cache_wf(s2)
    &&& forall|i: int| #[trigger]
        s.mem.dom().contains(i) ==> s2.mem[i] == (if in_block(b, addr, i) {
            s.dram[i]
        } else {
            s.mem[i]
        })
    &&& s2.dirty.subset_of(s.dirty)
}

pub open spec fn fallible_req(s: Hart) -> bool {
    &&& legal(s, SSTATUS)
    &&& s.csr[SSTATUS] & SUM == 0
    &&& no_user_owned(s.mem)
}
```

已证明：`cbo_inval_ok`、`sum_roundtrip`。

## cbo_clean

`src/arch/riscv/mm/mod.rs:154`，`fn sync_dma_range`。[源码](../../routes/asm-verus/riscv.rs#L825)

```rust
asm!("cbo.clean ({})", in(reg) addr, options(nostack, preserves_flags))
```

- **作用**：把地址所在缓存块的脏数据写回内存, 使不参与缓存一致性的设备能读到 CPU 写的数据.
- **前提**：cbo.clean 可用: 硬件有 Zicbom, 固件设了 menvcfg.CBCFE (s.k.cbo_clean; 代码只检查前者). 块大小 b 与硬件一致 (s.k.cbom; 代码从设备树读). 整个块都归调用者.
- **保证**：块内每个脏字节在主存中的值变为 CPU 看到的值; CPU 看到的内存不变; 块外不变. 块里没有脏字节时主存不变.
- **注意**：硬件按整块写回. 块里只要有一个脏字节, 同一块里设备刚写的数据就可能被旧的缓存内容盖掉, 所以 CPU 和设备不能同时写同一块.
- **注意**：后面没有 fence, 写回与随后的门铃写入之间的顺序不在保证之内, 要由驱动自己加屏障.

```rust
pub open spec fn cbo_clean_req(s: Hart, b: int, addr: u64) -> bool {
    s.k.cbo_clean && cbo_req(s, b, addr)
}

pub open spec fn cbo_clean_ens(s: Hart, b: int, addr: u64, s2: Hart) -> bool {
    &&& s2 == (Hart { dram: s2.dram, dirty: s2.dirty, ..s })
    &&& cache_wf(s2)
    &&& forall|i: int| in_block(b, addr, i) && #[trigger] s.dirty.contains(i) ==> s2.dram[i] == s.mem[i]
    &&& forall|i: int|
        in_block(b, addr, i) ==> !s2.dirty.contains(i) && (#[trigger] s2.dram[i] == s.mem[i]
            || s2.dram[i] == s.dram[i])
    &&& forall|i: int| !in_block(b, addr, i) && s.mem.dom().contains(i) ==> #[trigger] s2.dram[i] == s.dram[i]
    &&& (forall|i: int| in_block(b, addr, i) ==> !#[trigger] s.dirty.contains(i)) ==> s2.dram == s.dram
    &&& s2.dirty.subset_of(s.dirty)  // nothing becomes dirty
}
```

已证明：`cbo_clean_ok`。

## memcpy_fallible

`src/arch/riscv/mm/util.rs:5`，`memcpy_fallible.S`。[源码](../../routes/asm-verus/riscv.rs#L999)

- **作用**：逐字节复制 size 字节. 源或目的可以是用户内存. 遇到处理不了的缺页就停下, 返回还没有复制的字节数.
- **前提**：源和目的各自是下面三种之一: 调用者拥有的内核内存; 映射好的共享内核内存 (如 MMIO, 与用户或设备共用的页); 整个在用户空间. 进入时 sstatus.SUM = 0; 有用户地址时, 陷入入口已装好 (stvec 指向 trap_entry, sscratch = 0), 并且 trap_handler 会查异常表 (s.k.ex_table).
- **保证**：返回值 r <= size, 恰好前 size - r 个字节被复制, 其余内存不变. 两边都是内核地址时 r = 0. 都归调用者且互不重叠时, 目的内容等于源. 返回时 SUM 恢复为 0, 只改动调用者保存的寄存器.
- **注意**：用户内存随时可能被别的线程改写, 所以从用户读到的内容只知道是"某个时刻的值", 写到用户的内容不作保证.
- **注意**：有用户地址时, 途中可能处理过若干次缺页, 处理程序还可能睡眠. 所以返回后 sepc, scause, stval 等 CSR 和浮点寄存器都不作保证, 哪怕返回值是 0. 只有内核地址时它们不变. 下面三个函数也是这样.
- **注意**：处理程序睡眠后, 任务可能在别的 hart 上醒来, 这时 gp 还是旧的, 而 s.k.base 已是新 hart 的基址. 所以中断开着时, 返回后不能推出 gp 不变量, 也就不能直接调用 get_base (已知缺陷, gp_after_migration). 调用时中断已关, 处理程序就不能睡眠, gp 不变量保持. 只关抢占也能防止迁移, 但状态里没有抢占计数, 这一情形没有写进保证.
- **注意**：源和目的可以重叠. 安全的 VmSpace::reader_writer 加上 read_fallible 就能造成重叠, 这时只保证改动的范围和字节数, 不保证内容等于源.
- **注意**：s.k.ex_table 的含义是: 在 .ex_table 列出的指令上发生处理不了的缺页时, trap_handler 只把返回地址改成表中的地址. 这是给定的条件, 没有从 trap_handler 的 Rust 代码证明. 异常表的内容与 .S 文件一致靠人工比对.

```rust
pub open spec fn memcpy_fallible_req(s: Hart, dst: u64, src: u64, n: u64) -> bool {
    &&& fallible_req(s)
    &&& dst + n <= u64::MAX && src + n <= u64::MAX
    &&& accessible(s.mem, dst as int, n as int)
    &&& accessible(s.mem, src as int, n as int)
    &&& fault_ready(s, dst >= max_user() && src >= max_user())
}

pub open spec fn memcpy_fallible_ens(
    s: Hart,
    dst: u64,
    src: u64,
    n: u64,
    ret: u64,
    s2: Hart,
) -> bool {
    let c = n - ret;
    &&& ret <= n
    &&& sum_restored(s, s2, dst >= max_user() && src >= max_user())
    &&& mem_frame(s.mem, s2.mem, dst as int, c)
    &&& dst >= max_user() && src >= max_user() ==> ret == 0
    &&& owns(s.mem, dst as int, n as int) && owns(s.mem, src as int, n as int) && disjoint(
        dst as int,
        src as int,
        n as int,
    ) ==> ret == 0 && forall|j: int|
        0 <= j < n ==> #[trigger] s2.mem[dst + j] == s.mem[src + j]
}
```

已证明：`memcpy_iter_ok`、`memcpy_fallible_ok`。

## memset_fallible

`src/arch/riscv/mm/util.rs:6`，`memset_fallible.S`。[源码](../../routes/asm-verus/riscv.rs#L1154)

- **作用**：把 size 个字节逐个设为 value. 目的可以是用户内存. 遇到处理不了的缺页就停下, 返回还没有写的字节数.
- **前提**：目的是调用者拥有的内核内存, 或映射好的共享内核内存, 或整个在用户空间; 进入时 sstatus.SUM = 0; 有用户地址时, 陷入入口已装好, 并且 trap_handler 会查异常表.
- **保证**：返回值 r <= size, 恰好前 size - r 个字节被写成 value, 其余内存不变. 目的是内核地址时 r = 0. 返回时 SUM 恢复为 0, 只改动调用者保存的寄存器.

```rust
pub open spec fn memset_fallible_req(s: Hart, dst: u64, n: u64) -> bool {
    &&& fallible_req(s)
    &&& dst + n <= u64::MAX
    &&& accessible(s.mem, dst as int, n as int)
    &&& fault_ready(s, dst >= max_user())
}

pub open spec fn memset_fallible_ens(
    s: Hart,
    dst: u64,
    v: u8,
    n: u64,
    ret: u64,
    s2: Hart,
) -> bool {
    &&& ret <= n
    &&& sum_restored(s, s2, dst >= max_user())
    &&& mem_frame(s.mem, s2.mem, dst as int, n - ret)
    &&& dst >= max_user() ==> ret == 0
    &&& owns(s.mem, dst as int, n as int) ==> ret == 0 && forall|i: int|
        dst <= i < dst + n ==> #[trigger] s2.mem[i] == v
}

pub open spec fn atomic_req(s: Hart, p: u64) -> bool {
    &&& fallible_req(s)
    &&& p % 4 == 0
    &&& accessible(s.mem, p as int, 4)
    &&& fault_ready(s, p >= max_user())
}
```

已证明：`memset_iter_ok`、`memset_fallible_ok`。

## atomic_load_fallible

`src/arch/riscv/mm/util.rs:8`，`atomic_load_fallible.S`。[源码](../../routes/asm-verus/riscv.rs#L1294)

- **作用**：原子地读一个 32 位值, 零扩展后返回. 缺页且处理不了时返回全 1 (u64::MAX).
- **前提**：地址按 4 字节对齐; 是调用者拥有的内核内存, 映射好的共享内核内存, 或在用户空间; 进入时 sstatus.SUM = 0; 有用户地址时, 陷入入口已装好, 并且 trap_handler 会查异常表.
- **保证**：返回 u64::MAX 表示缺页失败, 否则返回值小于 2^32, 是该地址某个时刻的值. 两种情况不会混淆. 内存不变, SUM 恢复为 0. 是内核内存时一定成功.
- **注意**：内存序是 Relaxed, 不与其他访问建立先后关系.

```rust
pub open spec fn atomic_load_fallible_req(s: Hart, p: u64) -> bool {
    atomic_req(s, p)
}

pub open spec fn atomic_load_fallible_ens(s: Hart, p: u64, ret: u64, s2: Hart) -> bool {
    &&& ret == u64::MAX || (ret <= u32::MAX && sees(s, p, ret as u32))
    &&& p >= max_user() ==> ret != u64::MAX
    &&& sum_restored(s, s2, p >= max_user()) && s2.mem == s.mem
}
```

已证明：`atomic_load_fallible_ok`、`atomic_witness`。

## atomic_cmpxchg_fallible

`src/arch/riscv/mm/util.rs:9`，`atomic_cmpxchg_fallible.S`。[源码](../../routes/asm-verus/riscv.rs#L1383)

- **作用**：用 lr.w/sc.w 循环实现 32 位比较并交换. 返回交换前的值, 缺页且处理不了时返回全 1.
- **前提**：地址按 4 字节对齐; 是调用者拥有的内核内存, 映射好的共享内核内存 (须支持 lr/sc, 不能是设备内存), 或在用户空间; 进入时 SUM = 0; 有用户地址时, 陷入入口已装好, 并且 trap_handler 会查异常表; 编译器按 ABI 把 u32 参数符号扩展后传入.
- **保证 (实际代码)**：返回值是旧值的符号扩展. 旧值等于 old_val 时内存变为 new_val, 否则不变. SUM 恢复为 0.
- **注意**：Rust 文档说返回旧值, 全 1 表示缺页, 返回类型是 u64, 意味着旧值应当零扩展. 代码没有做到. 旧值为 0xffffffff 时返回值与缺页失败无法区分, 而内存可能已经改了. 下面的 cmpxchg_ambiguous 证明了这一点.
- **注意**：用户地址若映射到设备内存, lr/sc 可能触发访问异常而不是缺页, 规约没有覆盖.
- **注意**：内存序是 Relaxed. 伪失败时重试, 因此不会因为 sc.w 失败而返回.

```rust
pub open spec fn atomic_cmpxchg_fallible_req(s: Hart, p: u64) -> bool {
    atomic_req(s, p) && (owns(s.mem, p as int, 4) || p < max_user() || lrsc_ok(p as int))
}

pub open spec fn atomic_cmpxchg_fallible_ens(
    s: Hart,
    p: u64,
    old_val: u32,
    new_val: u32,
    ret: u64,
    s2: Hart,
) -> bool {
    &&& sum_restored(s, s2, p >= max_user())
    &&& mem_frame(s.mem, s2.mem, p as int, 4)
    &&& ret == sext32(ret as u32)  // sign-extended: not what the Rust docs promise
    &&& owns(s.mem, p as int, 4) ==> {
        let v = rd(s.mem, p as int, 4) as u32;
        &&& ret as u32 == v
        &&& rd(s2.mem, p as int, 4) == (if v == old_val { new_val } else { v }) as nat
    }
}
```

已证明：`sext32_facts`、`atomic_cmpxchg_fallible_ok`、`cmpxchg_ambiguous`。

## read_seed

`src/arch/riscv/mod.rs:143`，`fn read_random`。[源码](../../routes/asm-verus/riscv.rs#L382)

```rust
asm!(
                    "csrrw {0}, seed, zero",
                    out(reg) seed_val,
                    options(nomem, nostack)
                )
```

- **作用**：用 csrrw 读一次 Zkr 的 seed CSR. 写入 zero 是规范要求的, 表示取走这次的熵.
- **前提**：seed 可访问. 这要求硬件有 Zkr, 并且 M 态固件设了 mseccfg.SSEED; 代码只检查了前者.
- **保证**：返回某个 64 位值, 高 32 位为 0, 第 30, 31 位是状态. 状态为 ES16 时低 16 位是新的熵. 其他状态都不变.
- **注意**：值由硬件决定, 规约不说它是随机的. 熵的质量不在规约之内.

```rust
pub open spec fn read_seed_req(s: Hart) -> bool {
    legal(s, SEED)
}

pub open spec fn read_seed_ens(s: Hart, ret: u64, s2: Hart) -> bool {
    &&& seed_value(ret)
    &&& same_but_x(s, s2)
}
```

已证明：`read_seed_ok`。

## context_switch

`src/arch/riscv/task/mod.rs:7`，`switch.S`。[源码](../../routes/asm-verus/riscv.rs#L1751)

- **作用**：把当前任务的 ra, sp, s0..s11 存进 cur, 再从 nxt 装入这些寄存器并跳到其中的 ra. first_context_switch 只做后一半. kernel_task_entry_wrapper 只是调用 kernel_task_entry 的栈底.
- **前提**：cur 和 nxt 两块 112 字节的上下文都归调用者, 地址是 8 的倍数, 互不重叠; 中断已关; nxt 里保存的是一个可以恢复的任务, 即其中的 14 个寄存器值在 s.k.resumable 里.
- **保证**：cur 里是切换前的寄存器; 切换后的寄存器来自 nxt; 其他内存, CSR, gp 都不变.
- **保证**：切换后 cur 里的任务可以恢复, nxt 里的任务正在运行, 不能再恢复一次 (switched). 所以之后切回 cur 的前提成立, 只要它的上下文没有被改 (usage.rs 的 switch_there_and_back).
- **保证**：任务被切走后, 只要上下文没有被改, 再切回来时 ra, sp, s0..s11 与切走前完全相同 (switch_roundtrip).
- **注意**："nxt 可以恢复" 是高阶的: ra 指向的代码从那个栈继续执行必须安全. 一个机器状态表达不了它, 所以用幽灵集合 s.k.resumable 表示. 新任务的初始上下文由创建它的代码说明, 这里没有证明. 任务退出后栈会释放, 它的上下文却还在集合里, 不再切换到它要由 Rust 一侧保证. 别的 CPU 切走的任务也不会自动进入本 CPU 的集合. Rust 一侧怎样用线性令牌表达这些, 见 routes/switch-spec/switch.rs.
- **注意**：函数在另一个任务的栈上返回, 所以没有为它写可执行的桩, 以免被误当作普通函数调用. gp 不保存, 任务可以迁移到别的 hart.

```rust
pub open spec fn context_switch_req(s: Hart, nxt: u64, cur: u64) -> bool {
    &&& irq_off(s)
    &&& cur % 8 == 0 && nxt % 8 == 0
    &&& can_resume(s, nxt)
    &&& owns(s.mem, cur as int, CTX_SIZE)
    &&& owns(s.mem, nxt as int, CTX_SIZE)
    &&& nxt + CTX_SIZE <= cur || cur + CTX_SIZE <= nxt
}

pub open spec fn context_switch_ens(s: Hart, nxt: u64, cur: u64, s2: Hart) -> bool {
    &&& settled(s, Hart { x: s2.x, mem: s2.mem, k: s2.k, ..s }, s2)
    &&& s2.k == switched(s.k, ctx_of(s.x), ctx_at(s.mem, nxt as int))
    &&& can_resume(s2, cur)
    &&& mem_frame(s.mem, s2.mem, cur as int, CTX_SIZE)
    &&& holds_regs(s2.mem, cur as int, s.x, ctx_slots())
    &&& holds_regs(s.mem, nxt as int, s2.x, ctx_slots())  // includes the new ra, i.e. the next pc
    &&& s2.x[RA] == rd64(s.mem, nxt + 0x68) && s2.x[SP] == rd64(s.mem, nxt as int)
    &&& s2.x[GP] == s.x[GP]
}
```

已证明：`ctx_slots_ok`、`context_switch_ok`、`switch_roundtrip`、`first_context_switch_ok`。

## set_stimecmp

`src/arch/riscv/timer/mod.rs:121`，`fn set_next_timer_sstc`。[源码](../../routes/asm-verus/riscv.rs#L435)

```rust
asm!("csrrw {}, stimecmp, {}", out(reg) _, in(reg) get_next_when())
```

- **作用**：把下一次时钟中断的时刻写入 stimecmp.
- **前提**：stimecmp 可访问. 这要求硬件有 Sstc, 并且 M 态固件设了 menvcfg.STCE 和 mcounteren.TM; 代码只检查了硬件.
- **保证**：stimecmp 等于写入的值; 旧值被丢弃; 除 sip 外其他 CSR 不变, 内存不变. 当 time >= stimecmp 时时钟中断挂起, 所以写入未来的时刻会撤销当前的中断.

```rust
pub open spec fn set_stimecmp_req(s: Hart) -> bool {
    legal(s, STIMECMP)
}

pub open spec fn set_stimecmp_ens(s: Hart, when: u64, s2: Hart) -> bool {
    &&& s2.csr[STIMECMP] == when
    &&& same_but_x(csrw(csrw(s, STIMECMP, when), SIP, s2.csr[SIP]), s2)
}
```

已证明：`set_stimecmp_ok`。

## trap

`src/arch/riscv/trap/trap.rs:37`，`trap.S`。[源码](../../routes/asm-verus/riscv.rs#L1930)

- **作用**：trap.S 是所有陷入的入口, 也包含进入用户态的 run_user. run_user 保存内核寄存器, 装入用户寄存器, sret 进入用户态. 用户态发生陷入时, trap_entry 把用户寄存器存回上下文, 恢复内核寄存器, 从 run_user 返回. 内核态发生陷入时, trap_entry 在当前栈上存一个 TrapFrame, 调用 trap_handler, 再原样恢复.
- **前提 (run_user)**：上下文 (34 个字) 和栈顶下方 112 字节归调用者, 互不重叠, 地址都是 8 的倍数; 上下文地址不为 0; 调用时中断已关; 用户上下文的 sstatus 满足 SPP = 0, SIE = 0; 有 H 扩展时 hstatus.SPV = 0; 分页已打开; 陷入入口已装好 (stvec 指向 trap_entry, sscratch = 0).
- **前提 (内核态陷入)**：陷入入口已装好, 中断是关的 (硬件在陷入时关掉), 栈下方至少有 272 字节可写, sp 是 8 的倍数.
- **保证 (用户态往返)**：run_user 返回时 sp, gp, ra, s0..s11 与调用前相同; 上下文里是陷入时的全部用户寄存器, sstatus 和 sepc; sscratch = 0; FS 和 SUM 已清除; 中断是关的; hstatus.SPV 仍为 0; stvec 和 satp 不变; scause, stval, sepc 是这次陷入的; 浮点寄存器仍是用户的.
- **保证 (内核态往返)**：只要 trap_handler 不改 TrapFrame, 且返回时中断是关的, 执行 sret 之前所有寄存器和 sepc 与刚陷入时相同, sstatus 的可写位 (SIE, SPIE, SPP, FS, SUM, MXR) 也相同. 随后 sret 按 sstatus 恢复特权级和中断开关.
- **注意**：csrw sstatus 只写可写位, UXL 是 WARL, 其余只读位和 SD 不受写入值影响 (sstatus_wr). 所以整个 sstatus 恢复原值还要求处理程序没有改动只读位, 并且保存的值里 SD 与 FS, VS, XS 一致.
- **注意**：用户态期间的假设写在 user_ran 里: 用户代码不能改动内核内存和特权 CSR, 只能经陷入离开. 它是关于硬件隔离和页表的公理, 没有证明.
- **注意**：SPP = 0, SIE = 0 这个前提源码没有写成 Safety 注释. SPP 不为 0 时 sret 会以内核权限跳到用户给的地址.
- **注意**：调用时中断必须已关, 因为写 sscratch 之后, 恢复 sstatus 之前, 当前的 SIE 仍起作用, 这时来的中断会被当作来自用户态. 源码用 DisabledLocalIrqGuard 参数表达它.
- **注意**：hstatus.SPV = 1 时 sret 进入的是客户机的 VU 模式, 用的是客户机页表. 目前没有代码写 hstatus, 所以没有问题; 将来虚拟化代码设了 SPV, 又在进入客户机之前回到 run_user, 就会出错. 源码没有写出这个前提.
- **注意**：陷入返回会恢复旧的 gp. 处理程序睡眠后若迁移到别的 hart, gp 就指向错误的 CPU (已知缺陷, gp_after_migration). tp 不保存: 从 run_user 返回后 tp 是用户的值, 内核不使用它. 从入口到清 sscratch 之间再次陷入会被误当作来自用户态.

```rust
pub open spec fn run_user_req(s: Hart, ctx: u64) -> bool {
    let sp = s.x[SP];
    &&& legal(s, SSTATUS) && legal(s, SEPC) && legal(s, SSCRATCH)
    &&& traps_ready(s)
    &&& irq_off(s)  // an interrupt after `csrw sscratch` would be taken for a user trap
    &&& spv_off(s)
    &&& sp % 8 == 0 && ctx % 8 == 0
    &&& s.csr[SATP] >> 60 != 0  // paging on; in Bare mode user code reaches all of memory
    &&& ctx != 0  // else trap_entry would take the user trap for a kernel one
    &&& sp >= KSAVE
    &&& owns(s.mem, sp - KSAVE, KSAVE)
    &&& owns(s.mem, ctx as int, FRAME_SIZE)
    &&& ctx + FRAME_SIZE <= sp - KSAVE || sp <= ctx
    &&& user_ctx_ok(s.mem, ctx as int)
}

pub open spec fn run_user_ens(s: Hart, ctx: u64, t: Hart, s2: Hart) -> bool {
    &&& s2.csr.dom() == s.csr.dom()
    &&& s2.k == s.k
    &&& s2.csr[STVEC] == s.csr[STVEC] && s2.csr[SATP] == s.csr[SATP]
    &&& irq_off(s2) && spv_off(s2)
    // scause, stval, sepc are those of the trap
    &&& forall|c: int| c != SSTATUS && c != SSCRATCH ==> #[trigger] s2.csr[c] == t.csr[c]
    &&& fpu_wf(s2) && s2.f == t.f && s2.fcsr == t.fcsr  // still the user's, for FpuContext::save
    &&& cache_wf(s) ==> cache_wf(s2)
    &&& s2.csr[SSCRATCH] == 0
    &&& s2.csr[SSTATUS] & (FS | SUM) == 0
    &&& s2.x[SP] == s.x[SP]
    &&& forall|i: int|
        0 <= i < 14 ==> s2.x[(#[trigger] kstack_slots()[i]).0] == s.x[kstack_slots()[i].0]
    &&& holds_frame(s2.mem, ctx as int, t.x, t.csr[SSTATUS], t.csr[SEPC])
    &&& user_ctx_ok(s2.mem, ctx as int)
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|i: int|
        !(s.x[SP] - KSAVE <= i < s.x[SP]) && !(ctx <= i < ctx + FRAME_SIZE)
            ==> #[trigger] s2.mem[i] == s.mem[i]
}
```

已证明：`frame_slots_ok`、`kstack_slots_ok`、`run_user_ok`、`trap_save_ok`、`save_low`、`trap_ok`、`kernel_trap_roundtrip`、`gp_after_migration`、`save_after_user`。

## clear_sscratch

`src/arch/riscv/trap/trap.rs:60`，`fn init_on_cpu`。[源码](../../routes/asm-verus/riscv.rs#L488)

```rust
asm!("csrw sscratch, zero")
```

- **作用**：把 sscratch 置 0. 陷入入口用它判断来源: 0 表示来自内核.
- **前提**：sscratch 可访问; 中断已关. 必须先于写 stvec, 且在任何陷入之前执行.
- **保证**：sscratch = 0; 其他都不变.
- **注意**："在任何陷入之前" 中能写成状态的只有关中断. 到写完 stvec 为止也不能发生同步异常 (如缺页), 这一条是关于后面的代码的, 不是这条指令的前提, 所以没有写进 clear_sscratch_req. "先于写 stvec" 由 set_stvec 的前提 sscratch = 0 表达.

```rust
pub open spec fn clear_sscratch_req(s: Hart) -> bool {
    legal(s, SSCRATCH) && irq_off(s)
}

pub open spec fn clear_sscratch_ens(s: Hart, s2: Hart) -> bool {
    s2 == csrw(s, SSCRATCH, 0)
}
```

已证明：`clear_sscratch_ok`。

## set_stvec

`src/arch/riscv/trap/trap.rs:62`，`fn init_on_cpu`。[源码](../../routes/asm-verus/riscv.rs#L533)

```rust
asm!("csrw stvec, {}", in(reg) trap_entry as *const () as usize)
```

- **作用**：把 stvec 设为陷入入口 trap_entry.
- **前提**：stvec 可访问; sscratch 已为 0; 入口地址按 4 字节对齐 (低两位是模式位, 0 表示所有陷入都进同一入口); 入口处的代码满足 trap 一节的规约, 并在每个使用中的页表里都有映射 (s.k.entries).
- **保证**：stvec 等于入口地址, 模式为 Direct; 其他都不变. 入口是 trap_entry 时, 之后的陷入都能被当作内核陷入处理 (traps_ready).
- **注意**："入口代码满足规约" 是高阶的, 一个机器状态表达不了, 所以用幽灵集合 s.k.entries 表示. 谁持有令牌谁负责说明它成立, 这里没有证明.

```rust
pub open spec fn set_stvec_req(s: Hart, entry: u64) -> bool {
    &&& legal(s, STVEC)
    &&& s.csr[SSCRATCH] == 0
    &&& entry % 4 == 0
    &&& s.k.entries.contains(entry)
}

pub open spec fn set_stvec_ens(s: Hart, entry: u64, s2: Hart) -> bool {
    &&& s2 == csrw(s, STVEC, entry)
    &&& s2.csr[STVEC] & 3 == 0  // Direct mode
    &&& entry == trap_entry_addr() ==> traps_ready(s2)
}
```

已证明：`set_stvec_ok`。

## hcsr_read

`src/arch/riscv/vm/csr.rs:33`，`fn read`。[源码](../../routes/asm-verus/riscv.rs#L585)

```rust
asm!(concat!("csrr {0}, ", stringify!($addr)), out(reg) r)
```

- **作用**：读一个 H 扩展的 CSR (宏为 27 个 CSR 各生成一份).
- **前提**：这个 CSR 可访问, 并且不是只在 RV32 存在的三个之一. ArchGuestMode 令牌只证明硬件有 H 扩展.
- **保证**：返回 CSR 的值; 除输出寄存器外什么都不变. hip, hvip, hgeip, vsip 四个反映中断状态, 可能随时变化, 只保证返回某个值 (hvip 只会因写入而变, 这里保守地同等对待).
- **注意**：名字带 h 后缀的三个 (vstimecmph, htimedeltah, henvcfgh) 只在 RV32 存在, 在 RV64 上访问会触发非法指令异常, 所以前提排除了它们. 宏仍然为它们生成了安全的 read.

```rust
pub open spec fn hcsr_read_req(s: Hart, c: int) -> bool {
    is_hcsr(c) && !rv32_only(c) && legal(s, c)
}

pub open spec fn hcsr_read_ens(s: Hart, c: int, ret: u64, s2: Hart) -> bool {
    (volatile_csr(c) || ret == s.csr[c]) && same_but_x(s, s2)
}
```

已证明：`hcsr_read_ok`。

## hcsr_write

`src/arch/riscv/vm/csr.rs:49`，`fn write`。[源码](../../routes/asm-verus/riscv.rs#L651)

```rust
asm!(concat!("csrw ", stringify!($addr), ", {0}"), in(reg) value)
```

- **作用**：写一个 H 扩展的 CSR.
- **前提**：这个 CSR 在 RV64 上存在, 可访问且可写 (hgeip 是只读的); 写入的值不破坏内核的不变量 (s.k.csr_ok), 例如 hgatp 必须指向有效的客户机页表.
- **保证**：CSR 变为写入值经硬件规整 (WARL) 之后的结果; 寄存器和内存不变. 写与中断有关的 CSR 时, 其他中断 CSR 可能跟着变; 写 henvcfg 时 vsstatus 可能跟着变; 其余 CSR 不变.
- **注意**：哪些值保持内核不变量, 取决于内核怎样使用每个 CSR, 这里不展开, 用幽灵集合 s.k.csr_ok 表示, 由调用者说明.
- **注意**：不保证读回等于写入. 规整函数 warl 没有给出定义, 因为它取决于具体硬件. 结果可以依赖别的 CSR, 例如能写 vsip 的哪些位取决于 hideleg, 所以它的参数是写入前的全部 CSR.

```rust
pub open spec fn hcsr_write_req(s: Hart, c: int, v: u64) -> bool {
    &&& is_hcsr(c) && !rv32_only(c) && legal(s, c)
    &&& !read_only(c)
    &&& s.k.csr_ok.contains((c, v))
}

pub open spec fn hcsr_write_ens(s: Hart, c: int, v: u64, s2: Hart) -> bool {
    hcsr_written(s.csr, c, v, s2.csr) && s2 == (Hart { csr: s2.csr, ..s })
}
```

已证明：`hcsr_write_ok`。

## hcsr_swap

`src/arch/riscv/vm/csr.rs:66`，`fn swap`。[源码](../../routes/asm-verus/riscv.rs#L725)

```rust
asm!(
                            concat!("csrrw {0}, ", stringify!($addr), ", {1}"),
                            out(reg) old,
                            in(reg) value,
                        )
```

- **作用**：一条指令内交换 CSR 与寄存器, 返回旧值.
- **前提**：同 hcsr_write.
- **保证**：返回旧值 (hip, hvip, vsip 除外, 只保证返回某个值); CSR 变为写入值规整后的结果; 读和写之间不会插入本 hart 的中断. 其余同 hcsr_write.

```rust
pub open spec fn hcsr_swap_req(s: Hart, c: int, v: u64) -> bool {
    hcsr_write_req(s, c, v)
}

pub open spec fn hcsr_swap_ens(s: Hart, c: int, v: u64, ret: u64, s2: Hart) -> bool {
    &&& volatile_csr(c) || ret == s.csr[c]
    &&& hcsr_written(s.csr, c, v, s2.csr)
    &&& s2 == (Hart { x: s2.x, csr: s2.csr, ..s }) && keeps_sp(s, s2)
}

pub open spec fn cbo_req(s: Hart, b: int, addr: u64) -> bool {
    &&& b > 0 && b == s.k.cbom
    &&& cache_wf(s)
    &&& forall|i: int| in_block(b, addr, i) ==> #[trigger] s.mem.dom().contains(i)
}
```

已证明：`hcsr_swap_ok`。
