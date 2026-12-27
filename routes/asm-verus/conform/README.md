# 检查转写和指令语义

`routes/asm-verus` 的证明依赖两条没有证明过的假设:

1. 每个 `_asm` 函数写的就是源码里的那些指令.
2. 手写的指令语义 (`csrrw`, `push`, `cmp32` 等辅助函数) 和硬件的行为一致.

这个目录用三种办法检查它们. 规约文件在运行时读入, 没有手抄的副本, 所以规约改动后重跑即可.

- `transcribe.py`: 每行末尾的注释写着原指令. 把这些注释依次与源码的指令比较. **它只比较注释和源码, 不检查注释旁边的 Verus 表达式是不是这条指令的意思.**
- `rv64.py`, `a64.py`, `la64.py`, `x64.py`: 在机器上运行指令, 记下运行前后的状态, 再对规约的表达式求值, 看等式是否成立. 单条指令和 OSTD 的整个 `.S` 函数都这样测. 整个函数的测试也补上了第一项的缺口: 它用真实代码检查 `_asm` 的表达式.
- 读 RISC-V 官方的 Sail 模型, 逐个对照 CSR 和陷入返回指令.

**QEMU 不是官方模型.** 它只是另一个实现, 会有自己的错 (下面就有几处), 也没有缓存. 结果一致只说明规约和 QEMU 在测过的输入上相同. x86 还在真实 CPU 上测了一遍 (KVM, 包括 ring 0).

## 结果

最近一次运行的全部数据在 `results.json`, 其中有版本和规约文件的 sha256. 版本: asterinas 2912c5390, QEMU 10.2.1, Verus 7c69201, AMD Ryzen 9 7945HX.

| 部分 | 项数 | 运行次数 | 一致 | 已知差别 | 未解释的差别 |
|---|---|---|---|---|---|
| x86, 真实 CPU (KVM) | 94 | 4340 | 92 | 2 | 0 |
| x86, QEMU 模拟 | 94 | 4340 | 88 | 6 | 0 |
| RISC-V, QEMU | 138 | 2989 | 132 | 6 | 0 |
| AArch64, QEMU | 70 | 3080 | 69 | 1 | 0 |
| LoongArch, QEMU | 66 | 2480 | 62 | 4 | 0 |
| 启动头的字节 (`headers.py`) | 5 | 5 | 5 | 0 | 0 |

"已知差别" 指测试里写明会不同, 而且确实不同的项. 如果它变得相同, 程序也会报错.

### 已知差别

| 项 | 差别 | 看法 |
|---|---|---|
| RISC-V `csrs`, `csrc` 改 sstatus.FS | 硬件同时重算只读位 SD, 规约不算 | 规约只对可写位作保证. `fpu_save_asm`, `fpu_load_asm` 已经放开 SD; `trap_save` 的注释写明没有建模 SD |
| RISC-V `csrw sepc`, `csrw stvec` 写任意值 | sepc 第 0 位恒为 0; stvec 的保留模式不被接受 | 规约里已写 `& !1`, 或由前提排除 |
| RISC-V `csrw satp` 写不支持的模式 | 整次写入无效 | 启动代码靠这一点探测模式, 规约用参数 mode 表示结果 |
| RISC-V `csrw sstatus` 写 UXL = 3 | QEMU 接受这个保留值; 写 0 时保持原值 | 规约中 UXL 是 WARL, 哪些值合法由 `uxl_legal` 决定, 测试按 QEMU 取 1, 2, 3. 按手册 3 是保留值, 这是 QEMU 的问题. 不改变 OSTD 的结论 |
| RISC-V 读 seed | QEMU 对 32 位值做符号扩展, 高 32 位为 1 | QEMU 与 Sail 不同. 规约与 Sail 相同. OSTD 不受影响 |
| x86 缺页时压入的 rflags | CPU 压入的副本里 RF = 1, `deliver` 压入 `t.rflags` | `deliver` 的注释说 t 取 CPU 保存的副本. 读的人要注意 t.rflags 必须含 RF. 不看 RF 时 40/40 相符 |
| x86 `rep movsb`, 源和目的重叠 | 会读到刚写入的字节 | 前提排除了重叠 |
| x86 `iretq`, `sysretq` (只在 QEMU 模拟时) | QEMU 不写入 VIF 和 VIP | 真实 CPU 与规约相同 |
| AArch64 `msr vbar_el1` 写任意值 | 低 11 位读回来是 0 | 前提要求 2048 字节对齐 |
| LoongArch 写 PWCL, PWCH, STLBPS, FCSR 的任意值 | QEMU 不接受某些值, 或保留了保留位 | 内核只写固定的值. 手册与 QEMU 谁对没有另外核实 |

### 转写

123 个位置里, 4 个启动头只有数据, 由 `headers.py` 汇编后逐字节比较. 其余 119 个:

- 90 个位置: 每条指令都有注释, 顺序相同, 没有多出来的.
- 29 个位置: 有指令没有单独的注释, 或者写法不同. 逐条看过, 判断写在 `transcribe.py` 的 `JUDGED` 表里. 没有判断的条目会让程序失败, 现在是 0 条.

| 判断 | 条数 | 位置数 | 意思 |
|---|---|---|---|
| merged | 884 | 15 | 效果并入一个表达式, 没有单独注释. 其中 558 条是浮点寄存器的逐个存取 (RISC-V 和 AArch64 的宏在保存和恢复里各算一遍), 其余多在启动代码 |
| short | 205 | 20 | 注释换了写法, 如 `STORE_SP x1, x3 ... x31` |
| control | 58 | 12 | 跳转和标号, 规约里是条件或递归 |
| after | 21 | 11 | 在规约函数的范围之外, 如末尾的 `sret`, 死循环 |
| scratch | 5 | 1 | 只影响没有建模的段选择子 |
| **silent** | 3 | 2 | **规约里完全没有**: RISC-V `bsp_boot.S:101`, `bsp_boot.S:133`, `ap_boot.S:62` 的 `sfence.vma` |

没有发现写错的指令, 也没有发现影响结果的顺序差别. 两点限制:

- 启动代码和浮点存取的规约是摘要, 注释按效果分组, 所以只查指令是否被提到, 顺序靠人读.
- 判断按源码的行号范围记录. 源码换了版本, 要重新读.

### 对照 RISC-V 的 Sail 模型

`riscv/sail-riscv`, 提交 `63268e3e764eba0fb5b2ae508a1ef15f25d35b33`. 路径相对于 `model/`. 这张表是读出来的, 没有运行 Sail.

| 规约的写法 | Sail | 结论 |
|---|---|---|
| `csrrw`, `csrs`, `csrc` | `extensions/Zicsr/zicsr_insts.sail:43` `doCSR` | 读写顺序相同, rs1 = x0 时 csrrs 和 csrrc 不写. 不同: Sail 写入时按 CSR 修正值, 见下面各行 |
| `csrw(SSCRATCH, v)` | `core/sys_regs.sail:1225` | 相同 |
| `csrw(SSTATUS, v)` | `core/sys_regs.sail:1154` `legalize_sstatus` | 相同 (`sstatus_wr`, 2026-12-27 改): SIE, SPIE, SPP, FS, SUM, MXR 可写, SD 重算, UXL 按 `uxl_legal`. 不同: 有 V 扩展时 VS 可写, 规约当它只读; SPELP, SDT 没有建模 |
| `csrw(SEPC, v & !1)` | `core/sys_regs.sail:879` `legalize_xepc` | 相同 |
| `set_stvec_asm` | `core/sys_regs.sail:772` `legalize_tvec` | 地址按 4 对齐时相同 |
| `csrw(SATP, satp_of(..))` | `core/sys_regs.sail:1331` `legalize_satp` | 模式受支持时相同. 不支持时保持原值 |
| `set_stimecmp_asm` | `extensions/Sstc/sstc.sail:33` | 相同 |
| `seed_value` | `extensions/K/zkr_control.sail:32` `read_seed_csr` | 相同 (零扩展) |
| `fscsr` 写 `t & 0xff` | `extensions/FD/fdext_regs.sail:440` | 相同 |
| `lr.w` 用 `sext32` | `extensions/A/zalrsc_insts.sail:41` | 相同 |
| `sc.w` 成功为 0, 失败非 0 | `extensions/A/zalrsc_insts.sail:66` | 相同 (Sail 失败时为 1) |
| `trap_return` 停在 `sret` 之前 | `extensions/I/base_insts.sail:666` | 规约没有写 `sret`. 注释里的描述与 Sail 相同: 特权级取自 SPP, SIE = SPIE, SPIE = 1, SPP = 0, pc = sepc |
| `hcsr_write_asm` 等 | vsstatus 等有修正 | 对合法的值相同. henvcfg.DTE = 0 时 vsstatus.SDT 读出 0, 规约已写明 |
| `cbo_*` | `extensions/Zicbom/zicbom_insts.sail:124` | 无法比较: Sail 没有缓存 |
| `sfence.vma` | `extensions/I/base_insts.sail:775` | 规约没有写它的效果 |

### 检查工具本身

- 求值程序 `vspec.py` 是自己写的, 可能把规约读错. `selftest.py` 随机挑 346 次函数调用, 让 Verus 证明结果与求值程序相同, 全部通过. 含量词的函数和少数越界的转换不在内.
- 改错规约里的 19 处, 每次一处, 测试都能发现. 这说明测试对这些地方敏感, 不说明对别处也敏感.

## 没有检查的

- 123 个位置中有 38 个没有完整的机器测试:
  - x86: `enable_local_and_halt`, 8 条 VMX 指令 (这台机器是 AMD; `vcpu_run` 里用假的指令代替), `run_user_mode` 的内联部分, `payload`, `legacy32_setup`, `enter_kernel32`, `setup_hlt`, `bsp_boot`, `ap_boot`.
  - RISC-V: `bsp_boot`, `ap_boot`; `cbo_clean`, `cbo_inval` 只看了寄存器和内存不变.
  - AArch64: 中断结束的两处, `wfi` 的两处, TLB 的六处, `psci_call`, `bsp_boot`; `dc_ivac`, `dc_cvac` 只看了寄存器.
  - LoongArch: TLB 的三处, `bsp_boot`.
- 缓存, TLB, 屏障的效果和多核的内存序. 单核的 QEMU 看不出来.
- 幽灵字段 (RISC-V 和 LoongArch 的 `k`, AArch64 的 `sw`), 比较时跳过. 量词只在有限个地址上求值.
- 前提和保证 (`_req`, `_ens`) 是否合理, 这里不看.
- `ext_*.rs` 里的外部 crate 指令.
- LoongArch 的 QEMU 对大多数 CSR 会保留保留位, 也不会因 FCSR 的使能位触发异常, 所以这部分的检查较弱.

## 重跑

在 WSL 里, 需要 `~/routes/asterinas`, 三个 `qemu-system-*`, 三套交叉 binutils, `/dev/kvm`; `selftest` 还需要 `~/routes/verus-7c69201`.

```
cd routes/asm-verus/conform
python3 run.py                 # 全部, 约 6 分钟, 写 results.json
python3 run.py -o /tmp/r.json rv64 a64     # 只跑几部分
python3 transcribe.py -v       # 列出每条判断
python3 rv64.py -v             # 看差别的例子
```

有未解释的差别, 未判断的条目, 或规约文件在运行中被改动时, `run.py` 的退出码是 1.
