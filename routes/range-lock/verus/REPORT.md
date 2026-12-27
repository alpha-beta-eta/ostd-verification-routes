# range_lock: Verus 结果

- 版本: Verus 0.2026.12.20.7c69201 (release, linux_x86_64), rustc 1.100.1.
- 结果: `verification results:: 48 verified, 0 errors`, 加 `--no-cheating` 结果相同.
- P1, P2, P3 对 `insert_lock_into_list` 和 `unlock` 都已证明, 没有弱化, 也没有发现反例.
- P1 的范围: 终止由 `decreases` 证明; 算术溢出, 下标, `expect`/`unwrap` 由 Verus 检查.
  不包括分配失败和 `Vec` 容量溢出的 panic, 因为 vstd 中 `Vec::push`/`insert` 的规约不描述它们.
- 复现: 在 WSL 中运行 `bash v.sh range_lock.rs`.

## 行数 (非空非注释)

| 类别 | 行数 |
|---|---|
| exec | 242 (原文件 224, 差额主要是签名换行) |
| spec | 93 (SPEC.md 的定义与 `overlap_spec` 44, 函数契约 49) |
| proof | 349 (引理 234, 辅助谓词 30, 代码中的 proof 块, ghost 变量与循环不变量 85) |
| 可满足性测试 | 26 |

单行访问函数的 `ensures` 与代码同行, 计入 exec.

## 对可执行代码的改动

已去掉注解, 与原文件逐行比较过, 改动只有以下三处. `position`, `skip`, `split_at_mut`, `swap`,
`expect` 等都直接被接受.

1. `unlock` 的循环条件: 原文 `while let Some(idx) = list.iter().skip(skipped).position(..)`
   改为 `while let Some(idx) = { let mut it = list.iter().skip(skipped); let r = it.position(..); r }`.
   只是给临时迭代器和结果命名, 以便在条件里放 proof 块, 调用和次序不变.
2. 两处闭包 `|lk| lk.owner() == lock.owner()` 加了参数类型, 返回类型和 `ensures`, 函数体不变.
3. `RangeLockType` 和 `RangeLockOwner` 的 derive 增加 `Structural`, 使 `==` 对应逻辑相等, 无运行时行为.

## 受信项

文件中没有 assume, admit, external_body, axiom, assume_specification. 仍然信任 Verus, Z3, rustc,
以及 vstd 自带的标准库规约 (`Vec`, slice, `Option`/`Result`, `Iterator::position`, `Skip`),
其中 `Skip` 的规约是 vstd 的 axiom.

## 对照

`mutants/run.py` 对每个变异体运行 Verus, 并把同一变异施加到原文件, 用 `native_check.rs` 原生运行
(偏移 0..=4, 2 个拥有者, 从空列表可达的全部状态). 原文件通过: 12961 个状态, 777660 次调用.
完整输出见 `mutants/results.txt`.

| 变异 | Verus | 原生运行 |
|---|---|---|
| m1 同类型合并判断 `<` 改 `<=` | 拒绝 | 结果错误 |
| m2 同类型分支去掉 swap | 拒绝 | 结果错误 |
| m3 拆分的右半起点改为 `pre_lock.start()` | 拒绝 | 结果错误 |
| m4 insert 的 Includes 分支不 remove | 拒绝 | 死循环 (10 秒超时) |
| m5 unlock 删除后多跳一把锁 | 拒绝 | 结果错误 |
| m6 unlock 的 `set_end` 用错端点 | 拒绝 | 结果错误 |
| m7 `merge` 的 end 比较反向 | 拒绝 | 结果错误 |
| m8 不同类型分支 `<=` 改 `<` | 拒绝 | `unwrap` panic |
| m9 `overlap_with` 的 `>=` 改 `>` | 拒绝 | 未发现错误 |
| m10 测试中写错期望值 | 拒绝 | 不适用 |

m9 违反的是我给 `overlap_with` 写的契约. 在上述有界范围内, 它不影响两个主函数的 P1-P3,
所以不能算作 P1-P3 抓到的错误.

m2 和 m4 首先失败的是代码中描述列表内容的 proof 断言, 不是最终的后置条件; 原生运行确认它们确实有错.

前提可满足: `test_insert_and_unlock` 构造 3 把锁的列表, 证明 `inv` 成立, 依次调用 insert 和 unlock,
并证明 6 个具体点上的 `at` 值.

## 成本

- Verus 运行 21 次: 开发 9 次 (第 9 次首次全部通过), 变异体 10 次, 最终复核 2 次. 见 `runs.log`.
- 最终验证的墙钟时间 6.6 至 10.4 秒 (机器上同时有其他重任务).
- 从开始到完成约 13 分钟, 由 AI agent 编写, 不代表人工工作量.

## 难点

- insert 的循环中, 移动的锁会与后面的锁重叠, `inv` 暂时不成立. 不变量改为: 去掉这把锁之后的列表是良构的,
  再单独描述这把锁与原列表的关系. 每个分支对应一条引理.
- `at` 用 `choose` 定义, 需要先证明一个点至多被一把锁覆盖, 为此要把 I3 从相邻推广到任意两把.
- 其余失败大多是触发器和序列外延相等: 经过 `split_at_mut` 或 `&mut list[idx]` 之后,
  需要手写 `assert(list@ =~= ..)`; `skip` 之后的下标对应也要手动给出.
