# 把汇编规约接进 vostd 的小试验

2026-12-27。对象是 vostd `d31b644c7` 的副本，没有改动 vostd 原来的仓库。只接了一小类：x86 的开中断、关中断和读
RFLAGS，以及使用它们的 `DisabledLocalIrqGuard`。

**后续**：任务切换和调度器入口已经接到真实的 `processor.rs`、`scheduler/mod.rs` 上，见 [`switch/`](switch/README.md)。那里改了本文的两处：去掉令牌里的
通用寄存器和内存，它们不该在那里；放宽 `cli` 的规约，不再假定中断打开期间任务留在原来的 CPU 上（按 `2912c5390` 的代码，这个假定目前成立）。

## 结果

1. **规约能被 vostd 的 Verus 接受。** 用 vostd 自己的 Verus（`0.2026.12.26.3b87d58`）验证提交 `d930561` 中的
   `routes/asm-verus`，982 项通过，0 个错误，一处都没有改。
2. **关中断守卫的函数体证出来了。** vostd 原来把 `DisabledLocalIrqGuard::new` 整个标为 `external_body`，没有规约。
   现在证明了：执行之后中断关闭，守卫记住的正是执行之前中断是否打开。
3. **嵌套的守卫也证了。** 客户函数 `nested_guards` 建两层守卫，证明里层结束时中断仍然关闭，外层结束时才重新打开。
4. 故意改错的 3 处（不关中断、记错标志、总是开中断）都被拒绝。整个 `ostd` crate 2,406 项通过，0 个错误（2026-12-27 重跑，输出见 [`results/asm-vostd-verify.log`](../../results/asm-vostd-verify.log)）。

信任的部分从“整个 `new`”缩小到三个只含指令的函数：`is_local_enabled`、`disable_local`、`enable_local`。其中 `cli` 的
保证由转写的指令证明（`cli_ok`），`sti` 和读 RFLAGS 的保证是直接写下的。

## 怎样接的

- 把 `common.rs` 和 `x86_state.rs` 复制到 `ostd/specs/arch/x86/asm/`，新写 `irq.rs`。
- 函数多一个可选的幽灵参数 `Tracked<Option<&mut CpuTok>>`。给了令牌才有保证，写法与 vostd 的 `IoPort::write` 相同。
- 没有验证的调用者一处都不用改。已验证的调用者要显式写出参数，一共 5 处，都传 `None`：`sync/guard.rs` 3 处，xAPIC 和 x2APIC 发送
  中断各 1 处。后两处是第一次验证整个 crate 时报错才发现的，只验证单个模块看不出来。

## 遇到的限制

- **`drop` 不能带幽灵参数。** 所以把函数体移到 `restore` 里证明，`drop` 只调用它。守卫离开作用域时的效果，
  验证器仍然看不到。这是接到锁和其他守卫上的主要障碍。
- **令牌还没有主人。** 锁一侧传的是 `None`，所以 `SpinLock` 还得不到“中断已关闭”。要解决这一点，得先定下由任务还是
  由 CPU 持有令牌，以及任务切换时怎样交接。任务切换一侧已经定下（[`switch/`](switch/README.md)），锁一侧还没有改。
- 带幽灵参数的宏会另外生成一个 `_VERUS_VERIFIED_` 开头的函数，重新导出时要用 `*`，否则找不到。

## 不能说明什么

- 只试了 x86 的一小类，不碰内存。页表和用户内存访问没有试；任务切换见 [`switch/`](switch/README.md)。
- `sti` 之后中断处理程序可能立即运行，所以规约对内存不作保证。多 CPU 没有涉及。
- 这里的开关中断来自外部 crate `x86_64`，它们在 `asm-verus` 中的规约是另外写的，两边没有自动保持一致。

## 复现

在 vostd `d31b644c7` 上执行 `git apply irq.patch`，编译好 Verus（`cargo dv bootstrap`），然后：

```bash
bash v.sh /path/to/vostd irq::guard
bash v.sh /path/to/vostd              # 整个 crate
```
