# 汇编处的内存序：herd7 litmus 测试

[`asm-verus`](../asm-verus/README.md) 假设单 CPU、顺序一致，内存序和别的 CPU 只写在 `注意` 里。
这里挑出其中内存序起作用的地方，各写一个 litmus 测试，用 herd7 判断不希望的结果会不会出现。
代码是 asterinas `2912c5390`。每个测试开头写明取自哪个文件哪一行。

```bash
bash run.sh      # 在 WSL 中执行，约 35 至 50 秒，同时运行 6 个 herd7；N=2 可以减少
```

`run.sh` 核对 65 个测试和 12 个探针的结果、28 处源码引用、herd7 的版本（7.58）和模型文件的指纹。
Ubuntu 的 `herdtools7` 包只有程序，没有 `.cat` 模型。脚本第一次运行时从 GitHub 下载同版本的源码包，
核对 sha512 后放在 `~/.cache/asm-litmus/`。也可以用 `HERDLIB` 指定已有的模型目录。

## 结果

"禁止"表示模型不允许不希望的结果（herd 输出 Never），"允许"表示可能出现（Sometimes）。
每组都有结论相反的变体，说明测试有鉴别力。对"禁止"的测试，脚本还检查其余条件能同时成立，
以免结论是空的。

| 处 | 问题 | 照代码 | 变体 | 没有建模的 |
|---|---|---|---|---|
| Arm 刷新 TLB<br>`arch/arm/mm/mod.rs:76` | 清除页表项并刷新后，本 CPU 还能用旧翻译吗 | 禁止（`nsh` 换成 `ish`，见下） | 去掉 `dsb nshst`、`tlbi`、后一个 `dsb`、`isb` 中任何一个：允许 | 按范围和按 ASID 刷新的循环 |
| Arm 远程刷新<br>`mm/tlb.rs:101`、`:251` | 收到请求的 CPU 刷新后还能用旧翻译吗 | 禁止（同上） | 去掉接收方的 `dsb nshst`：允许；页表项和解锁都用普通写：允许；只有解锁用普通写：禁止 | IPI 的送达。Arm 目前只有一个 CPU |
| Arm 激活页表<br>`mm/tlb.rs:91`、`mm/vm_space.rs:140` | 刷新方没看到这个 CPU 在用页表，而它却用了旧翻译 | 禁止（同上） | 改成 `load(Relaxed)`：允许；激活后不刷新：允许；改成 `load(Acquire)`：Arm 禁止，语言模型允许 | 写 `TTBR0_EL1`。RISC-V、x86 的页表遍历 |
| 发布页表项<br>`mm/page_table/node/mod.rs:238` | 经新映射读到页面初始化之前的内容 | 禁止（Arm） | 页表项用普通写：允许 | 同上 |
| 任务切换<br>`task/processor.rs:104`、`:134`，`switch.S` | 新 CPU 抢到任务，却读到保存之前的上下文 | 禁止（Arm、RISC-V、x86、C） | Arm、RISC-V 去掉 Release 或 Acquire：允许；x86 颠倒两次写：允许 | 只取一个寄存器槽代表整个上下文 |
| 用户 cmpxchg<br>`atomic_cmpxchg_fallible.S` | 下一个持有者抢到锁，却看不到前一个写的数据 | **允许**（Arm、RISC-V、C）；禁止（x86） | 加 release：禁止 | 从用户态陷入内核有没有次序作用 |
| futex 等待<br>`atomic_load_fallible.S` | 等待者读到旧值去睡，唤醒者又看到空队列 | 禁止（Arm、RISC-V） | Arm 上拿锁前就读：允许；解锁用普通写：允许 | 睡眠与唤醒本身 |
| RISC-V AP 启动<br>`arch/riscv/boot/smp.rs:150`、`ap_boot.S:100` | AP 读到没填的启动数据指针 | 禁止，但全靠固件（OpenSBI v1.7 的代码） | 固件不提供次序：允许；此时只在发布方加 `fence w,w`：仍允许；两边都加：禁止 | 别的 SBI 实现，页表指针，取指 |
| RISC-V AP 取 CPU 号<br>`ap_boot.S:94` | 两个 AP 拿到同一个号 | 禁止 | 换成普通读写：允许 | |
| x86 AP 启动，TDX 邮箱<br>`ap_boot.S:163` | AP 读到旧的启动数据 | 禁止 | 先写邮箱再填数据：允许 | 发 SIPI 的路 |
| RISC-V 远程调用<br>`smp.rs:124`、`:163` | 收到 IPI，拿到锁却看到空队列 | 禁止 | 上锁没有 `aq`、解锁也没有 fence：允许；只去掉 `aq`：禁止 | 中断的送达 |
| virtio 队列<br>`virtio/src/queue.rs:353`、`:361` | 设备读到旧的项；驱动与设备互相错过通知 | 禁止（发布：Arm、RISC-V；通知：RISC-V、x86） | 去掉 fence：允许 | 门铃，DMA。设备当作另一个 CPU 上的线程 |

## 发现

1. **用户 cmpxchg 没有 release 次序，用它解锁时次序没有保证。** 文档写明它是 Relaxed
   （`mm/io/mod.rs:825`），汇编与文档一致，问题在调用者。内核有两处替用户释放锁：
   - `robust_list.rs:160`，线程退出时把锁标成 OWNER_DIED。在这之前 `exit.rs:64` 用过一把内核锁。
     RISC-V 上解锁时的 `fence rw,w` 已足够（`riscv-ucmpxchg-after-unlock` 禁止）。Arm 上还要再拿一次
     锁（`arm-ucmpxchg-two-locks` 禁止），是否每条路径都有第二次，没有逐条查。
   - `futex.rs:315`，`FUTEX_WAKE_OP`。这时桶锁还没有释放，拿锁本身不够（`*-ucmpxchg-lock-held` 允许）。
     系统调用入口到这里之间有没有别的解锁，没有查。

   Linux v6.12 不依赖这种巧合：Arm 用 `ldxr`、`stlxr`、`dmb ish`，RISC-V 用 `lr.w.aqrl`、`sc.w.aqrl`。
   这是模型和读代码得出的，没有在硬件上重现。Arm 目前只支持一个 CPU，不会触发。
2. **RISC-V 的 AP 启动数据靠 OpenSBI 才可见。** v1.7 的 `sbi_hsm_hart_start` 用带 release 的
   cmpxchg 改状态，AP 读状态后有 `rmb`，所以没有问题。固件若不提供次序，只在 `hart_start` 前加一条
   `fence w,w` 也不够，AP 一侧也要有。SBI 规范有没有要求固件这样做，没有查。
3. **`fetch_or(0, Release)` 是必要的。** `VmSpace` 激活与刷新是 store buffering 的形状，双方各自先写后读。
   现在的写法让两边对同一个字做读改写，因此总有一方看到另一方。若改成 `load(Acquire)`，C++ 模型就允许
   漏掉刷新（`c-activate-plain-load`），Arm 上则因为 `stlr` 先于 `ldar` 仍被禁止。
4. **接收方的 `dsb nshst` 不能省。** 拿锁的 acquire 只约束后面的读写，不约束 `tlbi`。模型中起作用的是接收方
   自己写锁的那一步，经 `dsb nshst` 排在 `tlbi` 之前。

## herd7 表达不了的

`probes/` 记下了工具实际的反应。这些问题没有写成测试，下面的判断都来自读代码。

| 处 | 为什么 | 现有的判断 |
|---|---|---|
| Arm `dsb nsh`、`dsb nshst` | 模型只认 ISH、OSH、SY。照抄 NSH 得到"允许"（`arm-unmap-local-nsh`），这不是代码的结论 | 换成 `ish` 再测。`tlbi` 只作用于本 CPU，本 CPU 总在自己的 NSH 域内，所以我认为替换不影响结论。模型不能验证这一点 |
| Arm `dc ivac`、`dc cvac` 后没有 `dsb`<br>`arch/arm/mm/mod.rs:160`、`:162` | herd 接受这两条指令，但模型只有 `dc cvau` 的规则，也没有设备 | 缺陷仍在，见 `asm-verus/arm.rs` 的 `dc_cvac_not_done`。Linux 的对应函数以 `dsb sy` 结束 |
| RISC-V `cbo.*` | 不能解析 | 之后没有 fence |
| RISC-V `sfence.vma`，x86 `invlpg`、写 CR3 | 没有页表遍历，前两条不能解析 | 没有结论。`c-activate` 把页表遍历当作一次普通读，只检查协议 |
| 门铃之前的次序 | 没有设备读写，`fence w,o` 不能解析，`fence iorw,iorw` 只当作 `fence rw,rw` | virtio 和 NVMe 用 `fence(SeqCst)`。编译结果在 RISC-V 上是 `fence rw,rw`，不约束之后的设备写；在 Arm 上是 `dmb ish`，不包括域外的设备。Linux 的 `writel` 分别用 `fence w,o` 和 `dmb oshst` |
| x86 经 x2APIC 发 IPI<br>`arch/x86/kernel/apic/x2apic.rs:83` | 没有 `wrmsr` | 之前没有屏障，Linux 有 `weak_wrmsr_fence`。远程调用有队列锁保护；AP 启动数据是普通写，靠其间的长时间忙等 |
| `wfi`、`hlt`、`sti` | 不能解析，没有中断 | 没有结论 |
| GIC 寄存器，VMX，LoongArch | 没有模型 | 没有结论 |

另外，herd 7.58 对 x86 读改写的约束偏弱：允许一条 `cmpxchg` 或 `xchg` 的写排在它读到的写之前
（`x86-cmpxchg-weak`、`x86-xchg-weak`）。这只会多允许结果，所以 x86 的"禁止"可信。三个用到"允许"的
`-swapped` 变体在 `sc.cat` 下也允许，与这个问题无关。

## 与 Rust 内存模型的比较

Rust 沿用 C++20 的原子操作，这里用 `rc11.cat`，测试名以 `c-` 开头。

| 组 | Rust 的结论 | 与汇编比较 |
|---|---|---|
| 任务切换 | 禁止；改成 Relaxed 后上下文上有数据竞争，是未定义行为 | 一致 |
| 用户 cmpxchg | Relaxed 允许，Release 禁止 | 与 Arm、RISC-V 一致，x86 更强 |
| 激活页表 | 禁止；`load(Acquire)` 允许 | Arm 更强 |

Rust 模型里没有 TLB、页表遍历、缓存维护、设备和固件，所以前面涉及这些的各组不能用它得出结论。

## 信任什么

- 测试是手工从代码抽出来的，每个只保留一两个地址。锁不重试，只看第一次就成功的情形。
- 原子操作的指令取自 `nightly-2026-11-16` 对 `x86_64-unknown-none`、`aarch64-unknown-none-softfloat`、
  `riscv64imac-unknown-none-elf` 的编译结果，编译的是单独的小函数，不是内核本身。
- x86 的 `fence(SeqCst)` 编译成 `lock orl $0,(%rsp)`，herd 不支持，换成 `mfence`。
- Arm 的 `tlbi aside1` 换成 `tlbi vmalle1`。
- OpenSBI 的 `__sync_val_compare_and_swap` 没有编译，按 `lr.d.aqrl`、`sc.d.rl` 写。
- 用到内核锁的变体没有计入编译器对临界区的重排。
- 没有在真实硬件上运行。
