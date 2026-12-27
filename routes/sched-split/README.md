# 只验证 OSTD, 能对调度器说什么

`sched.rs` 是 `ostd/src/task/{processor.rs, scheduler/mod.rs}` 的**简化模型**, 不是真实代码: 任务用编号表示, CPU 轮流执行,
没有睡眠, 唤醒和退出. `bash run.sh` (WSL): 9 verified, 0 errors; 4 个改动都被拒绝.

1. 调度器没有任何约定时, 仍能证明"一个任务不会同时在两个 CPU 上运行". 真实代码靠 `switched_to_cpu` 的比较交换做到这一点.
2. 永远不运行任务 1 的调度器同样满足上面的安全性质, 所以只验证 OSTD 得不出"任务最终会运行".
3. 把约定写在 trait 上 (`FairScheduler`), 就能对任意 `dyn FairScheduler` 证明排在第 k 位的任务在 k + 1 次调度内运行.
4. FIFO 单独证明满足约定, 两边合起来得到具体结论 (`joined`).

真实接口 `mut_local_rq_with(&mut dyn FnMut(&mut dyn LocalRunQueue))` 用到 Verus 不支持的 `dyn FnMut`, 需要改写或隔离.
OSTD 不 panic 也依赖调度器遵守约定, 见 `docs/switch-spec.md` 第 6 节; 这里没有建模.
