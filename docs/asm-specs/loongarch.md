# LoongArch：逐处规约

由 `routes/asm-verus/gendoc.py` 生成，不要手工修改。中文说明后面是 Verus 中的前提和保证；
转写和证明在源码里。`derived` 表示已证明转写出的指令满足契约，`contract` 表示只有契约。

| 位置 | 名称 | 级别 |
| --- | --- | --- |
| `src/arch/loongarch/boot/mod.rs:22` | [`bsp_boot`](#bsp_boot) | derived |
| `src/arch/loongarch/cpu/context.rs:244` | [`read_fcsr`](#read_fcsr) | derived |
| `src/arch/loongarch/cpu/context.rs:254` | [`write_fcsr`](#write_fcsr) | derived |
| `src/arch/loongarch/cpu/context.rs:490` | [`fpu`](#fpu) | derived |
| `src/arch/loongarch/cpu/local.rs:9` | [`get_base`](#get_base) | derived |
| `src/arch/loongarch/mm/mod.rs:96` | [`tlb_flush_addr`](#tlb_flush_addr) | derived |
| `src/arch/loongarch/mm/mod.rs:111` | [`tlb_flush_nonglobal`](#tlb_flush_nonglobal) | derived |
| `src/arch/loongarch/mm/mod.rs:116` | [`tlb_flush_all`](#tlb_flush_all) | derived |
| `src/arch/loongarch/task/mod.rs:7` | [`context_switch`](#context_switch) | derived |
| `src/arch/loongarch/trap/trap.rs:7` | [`trap`](#trap) | derived |

## bsp_boot

`src/arch/loongarch/boot/mod.rs:22`，`bsp_boot.S`。[源码](../../routes/asm-verus/loongarch.rs#L2189)

- **作用**：启动 CPU 的入口. 设好直接映射窗口, 关掉浮点单元, 设好页表遍历的参数, 把空的 boot_l4pt 设为根页表, 清空 TLB, 打开地址翻译, 设 TLB 重填入口, 切到高地址和启动栈, 撤掉临时的恒等窗口, 设 r21, 跳到 loongarch_boot. 文件里还有 TLB 重填处理程序 _handle_tlb_refill.
- **前提**：固件约定: PLV0, 中断关; a0 说明是否由 UEFI 启动, a1 是命令行的物理地址, a2 是 EFI 系统表的物理地址; PC 是 _start 的物理地址, 而且能取指 (fetches_low: 处于直接地址模式, 或者 DMW1, DMW2 之一是恒等窗口); 镜像装在链接地址 0x200000. boot_l4pt 全 0 (静态数据), .bss 已由加载器清零. 链接给出的 CPU-local 起始地址和重填入口就是 s.k.base 和 s.k.refill. DMW3 没有打开任何特权级. TLBRERA.IsTLBR = 0 (复位值).
- **前提 (TLB 重填)**：页表遍历的参数是 bsp_boot 设的值; PGDL 和 PGDH 指向同一个根; 途中每一级页表都按 4 KiB 对齐并且可读 (walk_ok); 处于硬件进入重填时的状态 (TLBRERA.IsTLBR = 1, 直接地址模式).
- **保证**：到达 loongarch_boot 时 a0, a1, a2 不变, sp 是启动栈顶的高地址, 按 16 对齐, r21 是启动 CPU 的 CPU-local 基址, 所以 get_base 的前提从这时起成立; TLB 重填入口和页表遍历参数已设好 (refill_ready); 0x9000 窗口可缓存, 0x8000 窗口不可缓存, 两者只对 PLV0 有效, 没有别的窗口; 根页表里什么都没有映射; TLB 里没有有效的翻译; 分页已开, 不在 TLB 重填中, 中断关, 浮点关. 内存不变, boot_csrs 以外的 CSR 不变.
- **保证 (TLB 重填)**：处理程序按 4 级页表查出缺失地址所在的一对页, 把两个页表项填进 TLB; 某一级目录不存在时填入 0, 之后的访问会触发普通缺页. 通用寄存器和内存全部不变 (bsp_boot_refill_ok).
- **注意**：恒等窗口若只在 DMW0 里, 第一条写 DMW0 的 csrwr 就会撤掉它, 下一条指令取不到. 汇编没有写出这个要求. 固件实际用哪种方式没有核实.
- **注意**：a1 和 a2 指向的内容 (字符串以 0 结尾, 系统表格式正确) 是 loongarch_boot 用到的, 汇编不看, 这里只写出地址.
- **注意**：汇编没有写 DMW3. 固件若留下对 PLV3 有效的窗口, 用户程序就能绕过页表访问物理内存, 所以前提里要求它没有打开. 复位时 DMW 对各特权级都关闭 (手册 6.4), 所以只有固件会打开它. 固件的实际做法没有核实.
- **注意**：汇编也没有写 SAVE7, 而 trap_entry 要求它为 0. 按手册 6.4, SAVE 寄存器复位后的值不确定. save7_uninit 给出一个满足这里全部前提, 到达 Rust 时 SAVE7 却不为 0 的状态.
- **注意**：CRMD 写成 0x10, DATF 和 DATM 为 0. 手册 7.4.1 要求, 用软件处理 TLB 重填时, 把 PG 置 1 的同时要把 DATF 和 DATM 设成 0b01. 所以这是一处缺陷, 应写 0xb0. 重填时硬件切到直接地址模式, 这两个字段决定取指和读页表的存储类型, 0 表示强序不可缓存, 可能看不到还在缓存里的页表项. 在真实硬件上的影响没有确认. 模型里没有缓存, 规约只如实写出 0x10.
- **注意**：重填处理程序只清掉目录项的第 0 位就当作物理地址用. 目录项还可能有别的标志位 (new_pt 可以设第 10, 11 位, boot_pt 用 AVAIL1 标记固件的页表). 手册 5.4.5 说 lddir 和 ldpte 忽略没有定义的位, 照此不会出错; QEMU 会保留这些位, 地址就错了. 现在根页表是空的, 正式页表的目录项不带标志, 所以不触发. 前提 walk_ok 按较严的要求写, 不许有别的标志位. 大页也不支持.
- **注意**：汇编不检查装载地址, 链接脚本的注释也写明还不支持别的地址, 所以装载地址和 .bss 清零都写成前提. RISC-V 的启动代码自己做这两件事.
- **注意**：lddir, ldpte, tlbfill 的语义, DMW, PWCL, PWCH, TLBRELO 的字段是按我对手册的理解写的. 写 CSR 之后不需要屏障 (手册 7.3). 重填末尾的 ertn 用 TLBRERA 和 TLBRPRMD 返回, 没有建模.
- **注意**：STLBPS 那一行的注释说是 "根页表大小", 实际是 STLB 的页大小.

```rust
pub open spec fn bsp_boot_req(s: Cpu, pm: Mem, y: BootSyms) -> bool {
    &&& y.start == KERNEL_LMA && y.pc == y.start && fetches_low(s, y.pc)
    &&& s.x[A0] == y.efi_boot && s.x[A1] == y.cmdline && s.x[A2] == y.systab
    &&& y.cpu_local_va == s.k.base && y.refill == s.k.refill
    &&& forall|i: int| y.bss <= i < y.bss + y.bss_len ==> #[trigger] pm[i] == 0
    &&& forall|c: int| #[trigger] boot_csrs().contains(c) ==> legal(s, c)
    &&& legal(s, DMW3) && s.csr[DMW3] & 0xf == 0
    &&& not_refill(s)
    &&& plv0_irq_off(s)
    &&& boot_syms_ok(y)
    &&& forall|i: int| y.l4 <= i < y.l4 + 4096 ==> #[trigger] pm[i] == 0
}

pub open spec fn bsp_boot_ens(s: Cpu, pm: Mem, y: BootSyms, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, csr: s2.csr, tlb: s2.tlb, ..s })
    &&& forall|e: TlbEnt| #[trigger] s2.tlb.contains(e) ==> e.elo == 0  // no valid translation
    &&& only_regs(s.x, s2.x, iset![SP, R21, T0, T1])
    &&& s2.x[A0] == y.efi_boot && s2.x[A1] == y.cmdline && s2.x[A2] == y.systab
    &&& s2.x[SP] == y.stack_top + KOFF && s2.x[SP] % 16 == 0
    &&& s2.x[R21] == y.cpu_local_va && get_base_req(s2)
    &&& s2.x[T0] == y.entry_va  // the next pc
    &&& windows_ok(s2) && no_user_window(s2)
    &&& s2.csr[PGDL] == y.l4 && s2.csr[PGDH] == y.l4
    &&& forall|va: u64| #[trigger] pt_pte(pm, y.l4, va) == 0
    &&& walk_regs_ok(s2)
    &&& s2.csr[TLBRENTRY] == y.refill && refill_ready(s2)
    &&& s2.csr[STLBPS] == 12
    &&& s2.csr[CRMD] == 0x10  // PG = 1, DA = 0, PLV0, IE = 0, DATF = DATM = 0
    &&& paging_on(s2) && not_refill(s2)
    &&& s2.csr[PRMD] == 0
    &&& s2.csr[EUEN] == 0
    &&& s2.csr.dom() == s.csr.dom()
    &&& forall|c: int| !boot_csrs().contains(c) ==> #[trigger] s2.csr[c] == s.csr[c]
}

pub open spec fn bsp_boot_refill_req(s: Cpu, pm: Mem, root: u64, va: u64) -> bool {
    &&& legal(s, TLBRERA) && s.csr[TLBRERA] & 1 == 1  // set by the hardware
    &&& legal(s, CRMD) && s.csr[CRMD] & 0x1f == 8  // PLV0, IE = 0, DA = 1, PG = 0
    &&& walk_regs_ok(s)
    &&& legal(s, TLBRSAVE) && legal(s, SAVE0) && legal(s, TLBRELO0) && legal(s, TLBRELO1)
    &&& s.csr[PGDL] == root && s.csr[PGDH] == root
    &&& s.csr[TLBRBADV] == va
    &&& (s.csr[TLBREHI] >> 13) & 0x7_ffff_ffff == (va >> 13) & 0x7_ffff_ffff  // set by the hardware
    &&& walk_ok(pm, root, va)
}

pub open spec fn bsp_boot_refill_ens(s: Cpu, pm: Mem, root: u64, va: u64, s2: Cpu) -> bool {
    let asid = s.csr[ASID];
    let (e, o) = (pt_ent(asid, pm, root, va), pt_ent(asid, pm, root, buddy(va)));
    &&& s2 == (Cpu { x: s2.x, csr: s2.csr, tlb: s2.tlb, ..s })
    &&& only_regs(s.x, s2.x, iset![])  // no register is lost
    &&& same_csr(s, s2)
    &&& s2.tlb.contains(e) && s2.tlb.contains(o)
    &&& forall|i: TlbEnt| #[trigger] s2.tlb.contains(i) ==> s.tlb.contains(i) || i == e || i == o
}
```

已证明：`boot_windows_ok`、`bsp_boot_ok`、`zero_word`、`linear_map`、`boot_cpu0_ok`、`save7_uninit`、`walk_fields`、`refill_level_ok`、`halves`、`bsp_boot_refill_ok`、`refill_walkable`。

## read_fcsr

`src/arch/loongarch/cpu/context.rs:244`，`fn handle_trap`。[源码](../../routes/asm-verus/loongarch.rs#L667)

```rust
asm!("movfcsr2gr {}, $fcsr0", out(reg) fcsr, options(nostack))
```

- **作用**：用户程序触发浮点异常后, 读出 fcsr0, 以便报告异常原因.
- **前提**：浮点单元已打开 (EUEN.FPE = 1), 否则这条指令本身会触发异常.
- **保证**：返回 fcsr0 的 32 位值; 除输出寄存器外什么都不变.
- **注意**：源码的理由是 "发生了浮点异常, 所以 FPU 是打开的". 这还依赖 trap.S 不清 EUEN: 从用户态回到内核后, EUEN 仍是用户的值 (见 trap 的 run_user_ens). 源码没有把它写成不变量.
- **注意**：读到的是用户的值, 还要求从陷入到这里没有切换任务, 也没有执行别的浮点指令. handle_trap 持有关中断的 guard, 满足前一点; 后一点靠软浮点编译目标.

```rust
pub open spec fn read_fcsr_req(s: Cpu) -> bool {
    fp_on(s) && fcsr_wf(s)
}

pub open spec fn read_fcsr_ens(s: Cpu, ret: u32, s2: Cpu) -> bool {
    &&& ret as u64 == s.fcsr
    &&& same_but_x(s, s2)
    &&& only_regs(s.x, s2.x, reg_class())
}
```

已证明：`read_fcsr_ok`。

## write_fcsr

`src/arch/loongarch/cpu/context.rs:254`。[源码](../../routes/asm-verus/loongarch.rs#L719)

```rust
asm!(
                        "movgr2fcsr $fcsr0, {}",
                        in(reg) fcsr & !enabled_causes,
                        options(nostack),
                    )
```

- **作用**：把清掉 "已使能的 Cause 位" 之后的值写回 fcsr0, 使同一个浮点异常不留在用户状态里.
- **前提**：浮点单元已打开. 写入的值没有限制.
- **保证**：fcsr0 等于写入值的有效位; 其他都不变. 源码先读, 再清位, 再写, 合起来只清掉了已使能的 Cause 位, 舍入模式, 使能位, Flags 都不变 (clear_causes_ok).
- **注意**：即使写入的值里同一个异常的使能位和 Cause 位都是 1, movgr2fcsr 也不触发浮点异常 (手册 3.2.4.5). 所以先清位不是这条指令的安全条件, 只是为了不把已经处理的异常留给用户. 写入的值没有这种组合时, 写完后 fcsr0 也没有.
- **注意**：字段位置 (Enables 4:0, RM 9:8, Flags 20:16, Cause 28:24) 与手册表 6 一致.

```rust
pub open spec fn write_fcsr_req(s: Cpu, v: u32) -> bool {
    fp_on(s)
}

pub open spec fn write_fcsr_ens(s: Cpu, v: u32, s2: Cpu) -> bool {
    &&& s2 == (Cpu { fcsr: v as u64 & FCSR_BITS, ..s })
    &&& fcsr_wf(s2)
    &&& fcsr_quiet(v as u64) ==> fcsr_quiet(s2.fcsr)
}
```

已证明：`write_fcsr_ok`、`clear_causes_ok`。

## fpu

`src/arch/loongarch/cpu/context.rs:490`，`fpu.S`。[源码](../../routes/asm-verus/loongarch.rs#L831)

- **作用**：save_fpu_context 把浮点或向量寄存器, 8 个条件标志 fcc 和 fcsr0 存进上下文; load_fpu_context 从上下文恢复. 参数 units 是要用的单元 (EUEN 的位): 有 LASX 时每个寄存器存 32 字节, 否则有 LSX 时存 16 字节, 否则存 8 字节, 每个寄存器都占 32 字节的格子.
- **前提**：units 含 FPE, 并且只含硬件支持的单元; 上下文 (1056 字节, 地址是 32 的倍数) 归调用者; 中断已关; 这块内存可能经页表映射, 所以还要求 TLB 重填能正确进行 (refill_ready). 进入时 EUEN 可以是任意值.
- **保证**：保存后每格的低 w 字节是对应的寄存器, 后面是 fcc 和 fcsr, 其余字节和浮点状态都不变. 恢复后寄存器的低 w 字节, fcc, fcsr 来自内存, 内存不变. 两者返回时 EUEN 都回到进入时的值, 只改动 t0, t1.
- **保证**：units 是硬件支持的全部单元时, 先保存再恢复, 浮点状态与原来完全相同 (fpu_roundtrip). FpuContext 总是这样传参.
- **注意**：load 对上下文里的 fcsr 没有要求. rt_sigreturn 把用户栈上的浮点上下文原样读进 FpuContext, 其中的使能位和 Cause 位可以都是 1, 但 movgr2fcsr 本身不触发浮点异常 (手册 3.2.4.5). 没有定义的位由硬件丢掉.
- **注意**：load 改动全部浮点寄存器. 硬浮点 ABI 里 f24..f31 由被调用者保存, 所以这个函数只在软浮点目标 (loongarch64-unknown-none-softfloat) 下符合 ABI.
- **注意**：写 EUEN 后紧接着执行浮点指令不需要屏障, CSR 引起的冲突由硬件处理 (手册 7.3).

```rust
pub open spec fn fpu_req(s: Cpu, ctx: u64, units: u64) -> bool {
    &&& plv0_irq_off(s)
    &&& refill_ready(s)
    &&& legal(s, EUEN)
    &&& units & FPE != 0
    &&& units & !s.units == 0
    &&& fpu_wf(s)
    &&& ctx % 32 == 0
    &&& owns(s.mem, ctx as int, FPU_SIZE)
    &&& ctx + FPU_SIZE <= u64::MAX
}

pub open spec fn fpu_save_ens(s: Cpu, ctx: u64, units: u64, s2: Cpu) -> bool {
    let w = fpu_width(units);
    &&& s2 == (Cpu { x: s2.x, mem: s2.mem, csr: s2.csr, tlb: s2.tlb, ..s })
    &&& same_csr(s, s2)  // EUEN included
    &&& only_regs(s.x, s2.x, iset![T0, T1])
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|a: int|
        !cell_byte(ctx as int, w, 32, a) && !(ctx + FCC_OFFSET <= a < ctx + FCSR_OFFSET + 4)
            ==> #[trigger] s2.mem[a] == s.mem[a]
    &&& holds_fpu(s2.mem, ctx as int, w, s.f, s.fcc, s.fcsr)
}

pub open spec fn fpu_load_ens(s: Cpu, ctx: u64, units: u64, s2: Cpu) -> bool {
    let w = fpu_width(units);
    &&& s2 == (Cpu { x: s2.x, f: s2.f, fcc: s2.fcc, fcsr: s2.fcsr, csr: s2.csr, tlb: s2.tlb, ..s })
    &&& same_csr(s, s2)
    &&& only_regs(s.x, s2.x, iset![T0, T1])
    &&& fpu_wf(s2)
    &&& forall|i: int|
        0 <= i < 32 ==> #[trigger] s2.f[i] % pow256(w) == rd(s.mem, ctx + i * STRIDE, w)
    &&& forall|i: int|
        0 <= i < 8 ==> #[trigger] s2.fcc[i] == s.mem[ctx + FCC_OFFSET + i] as nat % 2
    &&& s2.fcsr == rd(s.mem, ctx + FCSR_OFFSET, 4) as u64 & FCSR_BITS
}
```

已证明：`pow256_pos`、`vec_save_ok`、`fpu_euen_ok`、`fpu_save_ok`、`fpu_load_ok`、`fpu_roundtrip`。

## get_base

`src/arch/loongarch/cpu/local.rs:9`，`fn get_base`。[源码](../../routes/asm-verus/loongarch.rs#L310)

```rust
asm!(
            "move {gp}, $r21",
            gp = out(reg) gp,
            options(preserves_flags, nostack)
        )
```

- **作用**：把 r21 复制到编译器选的寄存器, 得到本 CPU 的 CPU-local 基址.
- **前提**：输出寄存器不是 r0; r21 不变量成立 (r21 等于当前 CPU 的基址 s.k.base).
- **保证**：返回 r21 的值, 即本 CPU 的基址; 除输出寄存器外什么都不变.
- **注意**：指令本身没有前提. r21 不变量是把结果当作基址用时才需要的, 源码没有写出它. bsp_boot 建立它, run_user 保持它.
- **注意**：输出寄存器的范围 (reg_class) 按我对 Rust 参考手册中 reg 类的理解写, 它不含 r0, tp, sp, r21, fp, s8.
- **注意**：r21 在 psABI 中是保留寄存器, 编译器不会使用它, 所以内核能用它放基址. 这一点依赖编译目标, 没有检查.
- **注意**：内核态陷入返回时恢复旧的 r21. 目前 LoongArch 只支持一个 CPU (boot/smp.rs), 不会出错; 支持多核后, 任务在处理程序中迁移就会破坏 r21 不变量.

```rust
pub open spec fn get_base_req(s: Cpu) -> bool {
    s.x[R21] == s.k.base
}

pub open spec fn get_base_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.x[R21] && ret == s.k.base
    &&& same_but_x(s, s2)
    &&& only_regs(s.x, s2.x, reg_class())
}

pub open spec fn flush_req(s: Cpu) -> bool {
    plv0(s) && refill_ready(s)
}
```

已证明：`get_base_ok`、`walk_same`、`cpu0_flush`。

## tlb_flush_addr

`src/arch/loongarch/mm/mod.rs:96`，`fn tlb_flush_addr`。[源码](../../routes/asm-verus/loongarch.rs#L472)

```rust
asm!(
            "invtlb 0, $zero, {}",
            in(reg) vaddr
        )
```

- **作用**：函数名说的是使一个虚拟地址的 TLB 表项失效. 实际执行的是 invtlb 0, 它清空本 CPU 的整个 TLB.
- **前提**：处于 PLV0. 指令之后可能发生 TLB 重填, 所以还要求重填入口和页表遍历参数已设好 (refill_ready).
- **保证**：指令清空本 CPU 的 TLB, 全局表项也被清掉. 调用者的 mem 里有当前页表的各级表, 并且格式正确 (tables_in) 时, 返回时 TLB 里若有表项, 都是之后按当前页表重新填入的, 所以 vaddr 的旧翻译一定不在其中. 寄存器和内存不变, CSR 除 TLB 重填用的几个外不变.
- **注意**：操作码用错了. 按手册, 看地址的是 op 5 和 op 6, op 0 不看操作数. 结果是多刷, 不影响正确性, 只影响性能: tlb_flush_addr_range 刷 N 页会清空 N 次. tlb_flush_addr_overkill 给出了多刷的例子.
- **注意**：手册 4.2.4.7 说 op 不需要地址时 rk 应写 r0, 没有说写别的寄存器会怎样. 这里传了 vaddr. QEMU 忽略它, 转写也按忽略处理.
- **注意**：只作用于本 CPU. 改页表项的写入与 invtlb 之间是否需要 dbar, 没有在手册中核实. 当前页表给出哪些翻译由 walkable 表示, 它按 _handle_tlb_refill 的做法从 mem 里的页表算出 (refill_walkable). mem 里没有的页表它看不到, 所以这一条保证以 tables_in 为条件; 缺页处理程序这样的调用者没有整套页表, 仍可以调用, 但得不到关于重填内容的保证. 页表内存按 0x9000 窗口的地址查找.

```rust
pub open spec fn tlb_flush_addr_req(s: Cpu) -> bool {
    flush_req(s)
}

pub open spec fn tlb_flush_addr_ens(s: Cpu, va: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { tlb: s2.tlb, csr: s2.csr, ..s })
    &&& same_csr(s, s2)
    &&& tables_in(s.csr, s.mem) ==> forall|e: TlbEnt| #[trigger]
        s2.tlb.contains(e) ==> walkable(s.csr, s.mem).contains(e)  // for `va` and any other page
}
```

已证明：`tlb_flush_addr_ok`、`tlb_flush_addr_overkill`。

## tlb_flush_nonglobal

`src/arch/loongarch/mm/mod.rs:111`，`fn tlb_flush_all_excluding_global`。[源码](../../routes/asm-verus/loongarch.rs#L545)

```rust
asm!("invtlb 3, $zero, $zero")
```

- **作用**：清掉本 CPU 的 TLB 中所有非全局表项 (G = 0), 不分 ASID. 切换页表后调用.
- **前提**：处于 PLV0. 指令之后可能发生 TLB 重填, 所以还要求重填入口和页表遍历参数已设好 (refill_ready).
- **保证**：指令恰好留下原来的全局表项. 调用者的 mem 里有当前页表的各级表, 并且格式正确 (tables_in) 时, 返回时 TLB 里的表项要么是原来的全局表项, 要么是之后按当前页表重新填入的; 寄存器和内存不变, CSR 除 TLB 重填用的几个外不变.
- **注意**：只作用于本 CPU. 所有地址空间共用一个 ASID, 所以切换页表时必须调用它. activate_page_table 先写 PGDL, PGDH, 再调用它, 两步之间旧的用户翻译还可能被用到, 这段时间内核不能访问用户地址. 写 CSR 之后不需要屏障 (手册 7.3).
- **注意**：硬件把相邻的偶页和奇页放在一项里, 两页的 G 位都是 1 时这一项才算全局. 只有一页有映射的内核页对也会被清掉, 这只影响性能.

```rust
pub open spec fn tlb_flush_nonglobal_req(s: Cpu) -> bool {
    flush_req(s)
}

pub open spec fn tlb_flush_nonglobal_ens(s: Cpu, s2: Cpu) -> bool {
    &&& s2 == (Cpu { tlb: s2.tlb, csr: s2.csr, ..s })
    &&& same_csr(s, s2)
    &&& tables_in(s.csr, s.mem) ==> forall|e: TlbEnt| #[trigger]
        s2.tlb.contains(e) ==> s.tlb.contains(e) && e.g || walkable(s.csr, s.mem).contains(e)
}
```

已证明：`tlb_flush_nonglobal_ok`。

## tlb_flush_all

`src/arch/loongarch/mm/mod.rs:116`，`fn tlb_flush_all_including_global`。[源码](../../routes/asm-verus/loongarch.rs#L597)

```rust
asm!("invtlb 0, $zero, $zero")
```

- **作用**：清空本 CPU 的整个 TLB, 包括全局表项. 启用内核页表时每个 CPU 调用一次.
- **前提**：处于 PLV0. 指令之后可能发生 TLB 重填, 所以还要求重填入口和页表遍历参数已设好 (refill_ready).
- **保证**：指令清空本 CPU 的 TLB. 调用者的 mem 里有当前页表的各级表, 并且格式正确 (tables_in) 时, 返回时其中的表项都是之后按当前页表重新填入的; 寄存器和内存不变, CSR 除 TLB 重填用的几个外不变.
- **注意**：只作用于本 CPU. 与前后内存访问的顺序没有在手册中核实.

```rust
pub open spec fn tlb_flush_all_req(s: Cpu) -> bool {
    flush_req(s)
}

pub open spec fn tlb_flush_all_ens(s: Cpu, s2: Cpu) -> bool {
    &&& s2 == (Cpu { tlb: s2.tlb, csr: s2.csr, ..s })
    &&& same_csr(s, s2)
    &&& tables_in(s.csr, s.mem) ==> forall|e: TlbEnt| #[trigger]
        s2.tlb.contains(e) ==> walkable(s.csr, s.mem).contains(e)
}
```

已证明：`tlb_flush_all_ok`。

## context_switch

`src/arch/loongarch/task/mod.rs:7`，`switch.S`。[源码](../../routes/asm-verus/loongarch.rs#L1157)

- **作用**：把当前任务的 sp, fp, s0..s8, ra 存进 cur, 再从 nxt 装入这些寄存器并跳到其中的 ra. first_context_switch 只做后一半. kernel_task_entry_wrapper 只是调用 kernel_task_entry 的栈底, 没有转写.
- **前提**：cur 和 nxt 两块 96 字节的上下文都归调用者, 地址是 8 的倍数, 互不重叠; 中断已关; TLB 重填能正确进行 (refill_ready); nxt 里保存的是一个可以恢复的任务, 即其中的 12 个寄存器值在 s.k.resumable 里.
- **保证**：cur 里是切换前的寄存器; 切换后的寄存器来自 nxt, 其中 sp 在偏移 0, ra 在偏移 0x58, 与 TaskContext 的布局一致; 其他内存, 浮点状态, r21, tp 都不变. CSR 除 TLB 重填用的几个外不变.
- **保证**：切换后 cur 里的任务可以恢复, nxt 里的任务正在运行, 不能再恢复一次 (switched). 所以之后切回 cur 的前提成立, 只要它的上下文没有被改 (usage.rs 的 la_switch_there_and_back).
- **保证**：任务被切走后, 只要上下文没有被改, 再切回来时 sp, fp, s0..s8, ra 与切走前完全相同 (switch_roundtrip).
- **注意**："nxt 可以恢复" 是高阶的: ra 指向的代码从那个栈继续执行必须安全. 一个机器状态表达不了它, 所以用幽灵集合 s.k.resumable 表示. 新任务的初始上下文由创建它的代码说明, 这里没有证明. 任务退出后栈会释放, 它的上下文却还在集合里, 不再切换到它要由 Rust 一侧保证. Rust 一侧怎样用线性令牌表达这些, 见 routes/switch-spec/switch.rs.
- **注意**：函数在另一个任务的栈上返回, 所以没有为它写可执行的桩, 以免被误当作普通函数调用. r21 和 tp 不保存. 浮点寄存器也不保存, 由上层用 fpu 那一处的函数处理.

```rust
pub open spec fn context_switch_req(s: Cpu, nxt: u64, cur: u64) -> bool {
    &&& plv0_irq_off(s)
    &&& refill_ready(s)
    &&& can_resume(s, nxt)
    &&& cur % 8 == 0 && nxt % 8 == 0
    &&& owns(s.mem, cur as int, CTX_SIZE)
    &&& owns(s.mem, nxt as int, CTX_SIZE)
    &&& nxt + CTX_SIZE <= cur || cur + CTX_SIZE <= nxt
}

pub open spec fn context_switch_ens(s: Cpu, nxt: u64, cur: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, mem: s2.mem, csr: s2.csr, tlb: s2.tlb, k: s2.k, ..s })
    &&& s2.k == switched(s.k, ctx_of(s.x), ctx_at(s.mem, nxt as int))
    &&& can_resume(s2, cur)
    &&& same_csr(s, s2)
    &&& mem_frame(s.mem, s2.mem, cur as int, CTX_SIZE)
    &&& holds_regs(s2.mem, cur as int, s.x, ctx_slots())
    &&& holds_regs(s.mem, nxt as int, s2.x, ctx_slots())
    &&& s2.x[SP] == rd64(s.mem, nxt as int)  // set by set_stack_pointer
    &&& s2.x[RA] == rd64(s.mem, nxt + 0x58)  // the next pc, set by set_instruction_pointer
    &&& only_regs(s.x, s2.x, ctx_regs())  // tp and r21 stay
}
```

已证明：`ctx_slots_ok`、`context_switch_ok`、`switch_roundtrip`、`first_context_switch_ok`。

## trap

`src/arch/loongarch/trap/trap.rs:7`，`trap.S`。[源码](../../routes/asm-verus/loongarch.rs#L1345)

- **作用**：trap.S 是除 TLB 重填以外所有陷入的入口, 也包含进入用户态的 run_user. run_user 保存内核寄存器, 装入用户寄存器, ertn 进入用户态. 用户态发生陷入时, trap_entry 把用户寄存器存回上下文, 恢复内核寄存器, 从 run_user 返回. 内核态发生陷入时, trap_entry 在当前栈上存一个 TrapFrame, 调用 trap_handler, 再原样恢复.
- **前提 (run_user)**：上下文 (35 个字, 地址不为 0) 和栈顶下方 104 字节归调用者, 互不重叠, 上下文地址和 sp 都是 8 的倍数; 处于 PLV0 且中断已关; 分页已开 (PG = 1, DA = 0); 不在 TLB 重填中 (TLBRERA.IsTLBR = 0); EENTRY 指向 trap_entry 且 ECFG.VS = 0; 没有对 PLV3 打开的直接映射窗口; TLB 重填入口和页表遍历参数已设好 (refill_ready); SAVE7 = 0; 上下文的 prmd 低 3 位全为 1 (PLV3, 开中断), euen 只含硬件支持的单元.
- **前提 (内核态陷入)**：SAVE7 = 0, 栈下方至少有 280 字节可写, sp 是 8 的倍数, 分页已开, 不在 TLB 重填中, 陷入入口和 TLB 重填入口已设好.
- **前提 (trap_handler 返回时)**：sp 和 TrapFrame 完好, 只有 era 可以改 (异常表修复用它跳过出错的指令); 处于 PLV0, 中断关; SAVE7 = 0; fixed_csr 中除页表根和 EUEN 以外的 CSR 不变 (EUEN 由返回路径从帧里恢复); CRMD 的分页位不变; 仍在原来的 CPU 上.
- **保证 (用户态往返)**：run_user 返回时 sp, ra, tp, r21, fp, s0..s8 与调用前相同; 上下文里是陷入时的全部用户寄存器, prmd, era, euen, 并且仍满足上面的前提, 可以再次进入用户态; SAVE7 = 0; 处于 PLV0, 中断关; 页表根, 陷入入口, 直接映射窗口等 CSR (fixed_csr) 和 CRMD 的分页位不变; 除 SAVE7 和 TLB 重填用的 CSR 外, 所有 CSR 都是陷入时的值, 所以 BADV, BADI, ERA 和 ESTAT 的 Ecode 描述的就是用户的这次陷入; 浮点状态是用户陷入时的; 上下文和栈上那 104 字节以外的内存不变.
- **保证 (内核态往返)**：满足上面两条前提时, 执行 ertn 之前所有寄存器, prmd, euen 已与陷入时相同, era 是帧里的值; 执行 ertn 之后 PLV 和 IE 也恢复. trap_handler 没有动浮点状态的话, 浮点状态也相同 (kernel_trap_roundtrip). 返回后立刻再次陷入, 内核态陷入的前提仍然成立 (kernel_trap_again).
- **注意**：用户态期间的假设写在 user_ran 里: 用户代码不能改动内核内存和 fixed_csr 中的 CSR, 只能经陷入离开. 它是关于硬件隔离和页表的公理, 没有证明. 隔离靠页表, 所以前提要求分页已开. 用户页表只映射用户可以访问的内存, 这一条也包含在这个公理里. 其余 CSR (ESTAT, BADV, TLBEHI 等) 可以任意改变.
- **保证**：从 run_user 返回后用 fpu_save 保存浮点状态, 之后用 fpu_load 恢复, 就可以带着用户原来的浮点状态再次进入用户态 (run_user_fpu).
- **注意**：refill_ready 由 bsp_boot 建立, 之后没有代码改这几个 CSR. 源码没有把它写成 run_user 的前提.
- **注意**：启动时没有代码把 SAVE7 清零. trap_entry 靠 SAVE7 = 0 判断陷入来自内核, 但 bsp_boot.S 和 init_on_cpu 都不写它, 正确性依赖固件留下 0. 反例见 bsp_boot 一节的 save7_uninit. SAVE7 不为 0 时发生内核态陷入, 第一次判断 (看 SAVE7) 当作来自用户态, 第二次判断 (看 PPLV) 当作来自内核态, 结果把 SAVE7 的值当作帧地址写寄存器, 并以它为 sp 运行 trap_handler (save7_misroute).
- **注意**：内核态的帧是 280 字节, 不是 16 的倍数. 陷入时 sp 按 16 对齐的话, 调用 trap_handler 时 sp 就不对齐, 违反 psABI (kernel_trap_misaligned).
- **注意**：返回时 EUEN 是用户的值, 不像 RISC-V 那样清掉 FS. 内核态仍能执行浮点指令, 用户的浮点状态不被破坏只靠软浮点编译目标.
- **注意**：run_user 把 sp - 104 (sp 是进入 run_user 时的内核栈指针) 存进上下文第 0 个字 (general.zero), 返回后仍留在那里. 内核投递信号时, handle_pending_signal 用 copy_user_regs_from 把 general.zero 也复制进 ucontext, 再用 write_val 写到用户栈, 用户程序因此能读到内核栈地址. 这条路径是读源码确认的, 没有运行验证.
- **注意**：内核态陷入返回会恢复旧的 r21, 支持多核后与 RISC-V 的 gp 是同一个问题. 从 run_user 写 SAVE7 到 ertn 之间若发生普通异常, 会按上面 SAVE7 不为 0 的情形处理, 此时 trap_handler 的 sp 就是用户上下文的地址; 恢复 prmd, era 到 ertn 之间必须关中断. TLB 重填有自己的入口和 CSR, 可以在这些地方发生.

```rust
pub open spec fn run_user_req(s: Cpu, ctx: u64) -> bool {
    let sp = s.x[SP];
    &&& trap_csrs_legal(s)
    &&& paging_on(s)  // otherwise user accesses are not checked at all
    &&& not_refill(s)
    &&& trap_ready(s)
    &&& no_user_window(s)
    &&& s.csr[SAVE7] == 0
    &&& plv0_irq_off(s)
    &&& refill_ready(s)
    &&& sp >= KSAVE
    &&& sp % 8 == 0 && ctx % 8 == 0
    &&& owns(s.mem, sp - KSAVE, KSAVE)
    &&& ctx != 0  // 0 in SAVE7 means "from the kernel"
    &&& ctx + FRAME_SIZE <= u64::MAX
    &&& owns(s.mem, ctx as int, FRAME_SIZE)
    &&& ctx + FRAME_SIZE <= sp - KSAVE || sp <= ctx
    &&& user_ctx_ok(s.mem, ctx as int, s.units)
}

pub open spec fn run_user_ens(s: Cpu, ctx: u64, t: Cpu, s2: Cpu) -> bool {
    &&& s2.csr[SAVE7] == 0
    &&& plv0_irq_off(s2)
    &&& s2.csr[EUEN] == rd64(s.mem, ctx + 272)  // still the user's
    &&& s2.csr.dom() == s.csr.dom()
    &&& forall|c: int|
        legal(s, c) && fixed_csr(c) && c != EUEN ==> #[trigger] s2.csr[c] == s.csr[c]
    &&& crmd_kept(s, s2) && refill_kept(s, s2)
    // the CSRs that describe the trap are the user's: ERA, BADV, BADI, ...
    &&& forall|c: int|
        legal(t, c) && !refill_csr(c) && c != SAVE7 ==> #[trigger] s2.csr[c] == t.csr[c]
    &&& s2.ecode == t.ecode
    &&& only_regs(s.x, s2.x, caller_saved())
    &&& s2.f == t.f && s2.fcc == t.fcc && s2.fcsr == t.fcsr  // still the user's
    &&& s2.units == s.units && s2.k == s.k && fpu_wf(s2)  // ready for fpu_save
    &&& refill_ready(s2)
    &&& holds_frame(s2.mem, ctx as int, t.x, t.csr[PRMD], t.csr[ERA], t.csr[EUEN])
    &&& user_ctx_ok(s2.mem, ctx as int, s.units)
    &&& rd64(s2.mem, ctx as int) == s.x[SP] - KSAVE  // a kernel address left in general.zero
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|i: int|
        !(s.x[SP] - KSAVE <= i < s.x[SP]) && !(ctx <= i < ctx + FRAME_SIZE)
            ==> #[trigger] s2.mem[i] == s.mem[i]
}

pub open spec fn trap_from_kernel_req(t: Cpu) -> bool {
    &&& kernel_ready(t)
    &&& plv0_irq_off(t)  // the hardware did this on the trap
    &&& t.csr[PRMD] & 3 == 0
    &&& t.x[SP] >= FRAME_SIZE && t.x[SP] % 8 == 0
    &&& owns(t.mem, t.x[SP] - FRAME_SIZE, FRAME_SIZE)
}

pub open spec fn trap_from_kernel_ens(t: Cpu, ret: u64, h: Cpu) -> bool {
    let f = t.x[SP] - FRAME_SIZE;
    &&& h.x[SP] == f && h.x[A0] == f && h.x[RA] == ret
    &&& h == (Cpu { x: h.x, mem: h.mem, csr: h.csr, tlb: h.tlb, ..t })
    &&& same_csr(t, h)
    &&& only_regs(t.x, h.x, iset![RA, SP, A0, T0, T1, T2, T3])  // all in the frame
    &&& mem_frame(t.mem, h.mem, f, FRAME_SIZE)
    &&& holds_frame(h.mem, f, t.x, t.csr[PRMD], t.csr[ERA], t.csr[EUEN])
}
```

已证明：`frame_slots_ok`、`kstack_slots_ok`、`trap_return_ok`、`run_user_ok`、`trap_save_ok`、`save_above`、`trap_ok`、`trap_from_kernel_ok`、`kernel_trap_roundtrip`、`kernel_trap_again`、`save7_misroute`、`kernel_trap_misaligned`、`run_user_fpu`。
