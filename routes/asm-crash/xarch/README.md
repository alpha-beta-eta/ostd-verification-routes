# 非 x86 架构上的汇编缺陷复现

写汇编规约时在 RISC-V、Arm 和 LoongArch 的汇编和启动代码里发现了几个缺陷（见
[三层规约](../../../docs/asm-spec-catalog.md#缺陷)）。这里在未改动的发布版内核上把其中六个跑了出来。
与 x86 的两个崩溃（见[上一层](../README.md)）不同，这几个并非都是普通用户从外面就能打进来的：
三个是无特权用户可触发的（futex 挂死、别名读已释放页、信号上下文泄露内核指针），两个要特定硬件或
CPU 特性才出现（只支持 Sv39 的 CPU、支持 PAN 的 CPU）。

测试程序 `xinit.rs` 作为 `/init` 直接用裸机目标编译，不需要交叉 C 工具链，每个系统调用用通用的
Linux 调用号直接发出。场景由 `argv[1]` 选择。

## 场景与结果

| 场景 | 架构 | 触发方式 | 对应缺陷 | 结果 |
| --- | --- | --- | --- | --- |
| `rv-hello` | riscv64 | 打印一行后关机（对照） | | 正常跑到 `T done`，随后 init 退出触发 panic（见下） |
| `rv-futex` | riscv64 | `FUTEX_WAKE_OP`（`SET 0`、`ADD 1`），对值为 5 和 `0xffffffff` 的字各做一次 | `arch/riscv/.../atomic_cmpxchg_fallible.S` | 全部完成；`SET`/`ADD` 会把值改离 `0xffffffff`，重试时自愈，是对照 |
| `rv-futexor` | riscv64 | `FUTEX_WAKE_OP`（`OR 0`，幂等）对值为 `0xffffffff` 的字 | 同上 | **内核挂死**：cmpxchg 成功时返回符号扩展的 `0xffff…ffff`，与表示缺页的全 1 哨兵无法区分，内核当成缺页无限重试 |
| `rv-sv39` | riscv64 | 在只支持 Sv39 的 CPU（`sv48=false,sv57=false`）上启动 | `arch/riscv/boot/bsp_boot.S`、`arch/riscv/mm/mod.rs` | **启动即挂死**，无任何输出：Rust 一侧固定 4 级页表，而硬件退回 Sv39，早期读设备树缺页，此时 `stvec` 尚未设置 |
| `arm-hello` | aarch64 | 对照 | | 正常跑到 `T done` |
| `arm-pan` | aarch64 | 在支持 PAN 的 CPU（`-cpu max`）上启动 | `arch/arm/boot/bsp_boot.S`（`SCTLR_EL1.SPAN = 0`） | **启动到 `running /init` 后挂死**：内核访问用户内存全部出错，无法装载并运行 init，到不了用户态 |
| `arm-alias` | aarch64 | 通过高半区别名 `0xffff_0000_0000_0000 + va` 访问 `munmap` 后的页 | `arch/arm/mm/mod.rs` | **释放后仍可访问**：`munmap` 返回 0 后，经别名仍读出写进去的 `0x1122334455667788` |
| `la-hello` | loongarch64 | 对照 | | 正常跑到 `T done` |
| `la-sigctx` | loongarch64 | 发一个信号，在处理程序里读保存上下文中的零寄存器槽 | `arch/loongarch/trap/trap.S` 等 | **内核指针泄露**：零寄存器槽（应恒为 0）含内核地址 `0xffffdffff7a86b08`，即泄露的内核栈指针；同一上下文里 `regs[3]`（sp）是正常的用户栈地址 |

对照场景（`*-hello`）和所有跑到 `T done` 的场景，最后都有一条

```
[...] ERROR : Uncaught panic:
	The init process terminates with code 0
	at .../kernel/core/src/init.rs:120
```

这不是缺陷：这几个架构没实现关机（`reboot`）系统调用，`xinit` 退而调用 `exit_group`，init 进程一退出，
内核就按预期 panic。所以「跑到 `T done` 再 panic」是干净跑完的标志，用来和真正出错的场景区分。

## 可触发性

| 场景 | 前提 | 性质 |
| --- | --- | --- |
| `rv-futexor` | 默认 `rv64` CPU，无特权用户 | 拒绝服务：用户程序挂死整个内核 |
| `arm-alias` | 默认 Arm CPU，无特权用户 | 释放后使用：读出已 `munmap` 页的旧内容 |
| `la-sigctx` | 默认 LoongArch CPU，无特权用户 | 信息泄露：内核栈指针进入用户可读的信号上下文 |
| `rv-sv39` | 只支持 Sv39 的硬件 | 兼容性/启动：该类机器上根本起不来，不是用户触发 |
| `arm-pan` | 支持 PAN 的硬件 | 兼容性/启动：该类机器上无法运行用户程序，不是用户触发 |

## 文件

| 文件 | 内容 |
| --- | --- |
| `xinit.rs` | 作为 `/init` 运行的测试程序，`argv[1]` 选场景（`hello`/`futex`/`futexor`/`alias`/`sigctx`） |
| `run.sh` | 为三种架构各编译 `xinit.rs`、各打一个 initramfs，按下表逐个场景启动一次（`ONLY=<正则>` 只跑匹配的，`TO=<秒>` 设超时） |
| `logs/*.log` | 2026-12-28 原始运行的控制台输出，已去掉颜色控制码 |

## 版本

| 对象 | 版本 |
| --- | --- |
| 内核 | asterinas `2912c5390`（与 x86 复现同一提交），release 构建。QEMU 以 `-kernel` 直接启动的产物：<br>`riscv64.elf` sha256 `bbb19e59548b1c89d9c26d7747dc80b2a5d8c70ccf1c5244f212f7182da9637b`<br>`loongarch64.elf` sha256 `628d8c96f571725832a52661d90518dee145d23cf78a2e7b852f66e87620b484`<br>`aarch64.elf` sha256 `02731fb74e4fece3a341d79d2f73785193c19afade366f6c94762abb64932b81`（aarch64 用 OSDK 产出的扁平 `Image`，不是 ELF；QEMU `virt` 以 ELF 启动 aarch64 不成功） |
| 构建 | `cargo osdk build --target-arch <arch> --scheme <riscv\|aarch64\|loongarch> --release`，OSDK 0.19.0 以 `OSDK_LOCAL_DEV=1` 从该提交源码装出，工具链 nightly-2026-11-16，`VDSO_LIBRARY_DIR` 指向 asterinas `linux_vdso`（rev `8af5717`） |
| QEMU | 10.2.1 |
| `xinit` 编译器 | rustc 1.102.0-nightly（nightly-2026-11-16），裸机目标 `riscv64imac-unknown-none-elf`、`aarch64-unknown-none-softfloat`、`loongarch64-unknown-none-softfloat` |
| CPU 模型 | riscv64：`rv64,svpbmt=true,zkr=true`（`rv-sv39` 另加 `sv48=false,sv57=false`）；aarch64：`cortex-a72`（`arm-pan` 用 `max`）；loongarch64：默认 |

## 复现

需要 `rustc`（nightly-2026-11-16，装上三个裸机目标）、`cpio` 和三个 `qemu-system-*`。

```bash
bash run.sh /path/to/kernels out
# /path/to/kernels 里放 riscv64.elf、aarch64.elf、loongarch64.elf
```

要跑单个场景：

```bash
ONLY=rv-futexor bash run.sh /path/to/kernels out   # 内核挂死（超时退出 124）
ONLY=arm-alias  bash run.sh /path/to/kernels out   # munmap 后别名仍读出 0x1122334455667788
ONLY=la-sigctx  bash run.sh /path/to/kernels out   # 零寄存器槽含内核指针
```

六个缺陷均未报告上游。
