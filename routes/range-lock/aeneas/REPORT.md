# range_lock: Charon + Aeneas + Lean 4

## 结果

P1, P2, P3 对 `insert_lock_into_list` 和 `unlock` 都已证明, 没有 `sorry`, `native_decide` 或自加公理.
Rust 源码一字未改 (`rust/src/lib.rs` 与 `range_lock_core.rs` 逐字节相同). 没有发现反例.

顶层定理在 [`lean/RangeLock/Main.lean`](lean/RangeLock/Main.lean):

```lean
theorem insert_correct (L : alloc.vec.Vec RangeLock) (lock : RangeLock)
    (hinv : inv L.val) (hrange : lock.range.start.val < lock.range.end.val)
    (htype : lock.type_ ≠ RangeLockType.Unlock) (hcap : L.val.length + 2 ≤ Usize.max) :
    ∃ L', insert_lock_into_list L lock = ok L' ∧ inv L'.val ∧
      ∀ o x, lockAt L'.val o x =
        if o = lock.owner ∧ covers lock x then some lock.type_ else lockAt L.val o x
```

`unlock_correct` 同形, 去掉 `htype`, 区间内为 `none`. `= ok L'` 同时表示终止, 不 panic, 不溢出.
`inv` 与 `lockAt` 在 [`Spec.lean`](lean/RangeLock/Spec.lean), 按 `SPEC.md` 的 I1-I4 和 `at` 逐条写出.

`#print axioms` (两个定理相同): `propext`, `Classical.choice`, `Quot.sound`.

## 版本

| 组件 | 版本 |
|---|---|
| Charon | 0.1.343, bea3fcc27 |
| Aeneas | b8ec57b5 |
| Lean | 4.38.0-rc2 (f0762daa) |
| Mathlib | 3b556f815 (v4.38.0-rc2) |
| 原生对照 | rustc 1.100.1 |

## 代码量 (非空, 非注释行)

| 部分 | 文件 | 行数 |
|---|---|---|
| Rust | `lib.rs` | 224 |
| 生成 | `Types` 45, `Funs` 628 | 673 |
| 外部模型 (可信) | `TypesExternal` 9, `FunsExternal` 75 | 84 |
| 规约 | `Spec` 18, 加两个顶层定理的陈述约 11 | 29 |
| 证明 | `Pure` 512, `Proofs` 205, `Main` 345 (含上述陈述) | 1062 |
| 前提可满足性 | `Sanity` | 34 |

## 可信的部分

Aeneas 自带库没有的 6 个外部项, 手写了定义 (不是公理):

1. `Skip<I>`: 结构体 `{ iter, n }`.
2. `Iterator::skip`: 构造 `Skip`.
3. `Skip::next`: `nth(n)`, 然后 `n = 0` (含辅助定义 `nth_model`).
4. `Iterator::position` 默认方法: 反复调用 `next`, 计数加法有溢出检查. 标准库实际经 `try_fold` 实现,
   这里按可观察行为建模 (含辅助定义 `positionBody`).
5. `slice::Iter::position`: 与上一项相同的循环.
6. `Vec::remove`: 越界则 panic, 否则 `eraseIdx`.

闭包, `split_at_mut`, `swap`, `insert`, `push` 由 Aeneas 直接翻译或自带库提供.

对生成代码的唯一改动: `translate.sh` 从 `Skip` 的 `Iterator` 实例中机械地删去 `skip`, `position` 两个字段,
因为 Aeneas 库的 `Iterator` 结构没有这两个字段, 不删则不能通过类型检查. `unlock` 直接调用默认方法, 不经过这两个字段.

此外要信任 Charon, Aeneas 的翻译和自带库模型. 库中 `Vec` 的长度上限是 `usize::MAX`;
真实的 `Vec` 上限是 `isize::MAX` 字节, 内存也可能不足, 这两种失败不在模型内 (`SPEC.md` 的前提也是按 `usize::MAX` 写的).

## 前提可满足与变异测试

`Sanity.lean` 用 3 把锁, 2 个拥有者的具体列表证明了 `inv`, 并由两个定理算出若干点上的结果.

`mutants/run.sh` 改动 Rust, 重新翻译, 再检查未改动的证明. 原生程序在随机小列表上直接检查 P1-P3:
原代码 100 万个列表 (每个都测 `insert` 和 `unlock`) 全部通过.

| 变异 | 原生结果 | Lean |
|---|---|---|
| m1 同类型合并判断 `<` 改 `<=` | 违反不变量 | 失败 |
| m2 `InMiddle` 右半的起点改错 | 违反不变量 | 失败 |
| m3 `Includes` 不删除 | 20 秒内不结束 (死循环) | 失败 |
| m4 异类型判断 `<=` 改 `<` | panic | 失败 |
| m5 `unlock` 删除后多跳一个 | 区间内仍有锁 | 失败 |
| m6 `unlock` 的 `ToLeft` 起点改错 | 区间内仍有锁 | 失败 |

证明脚本贴着代码结构写, 等价的重构也可能使它失败, 所以 "Lean 失败" 要与原生的违反一起看.

## 耗时

- 总计约 30 分钟, 从读代码到变异测试结束. 其中到两个定理通过约 26 分钟, 包含下载和编译环境.
- Lean 运行: 纯列表引理在替身类型上 4 次, 工程构建 16 次 (含最后一次全新构建), 变异 6 次.
- 检查时间: 工程全新构建 18.4 秒 (Aeneas 库和 Mathlib 已编译). Charon + Aeneas 翻译 8.4 秒.
- 一次性环境: Aeneas Lean 库编译 2 分 15 秒; Mathlib 只取所需的 1520 个缓存文件, 约 50 秒;
  Lean 工具链 685 MB, 分段下载约 6 分钟.

## 难点

- 主要工作量在纯列表推理: 把 "同一拥有者的锁连续" 化为 `A ++ G ++ B`, 循环只改 `G`.
  循环每个分支对应一条引理, 多数由 `grind` 完成. 这部分不涉及 Aeneas.
- 从 `G` 回到整个列表的 I2, I3 要按下标分情况, `grind` 超出限额, 改为手工分类.
- 程序层: 每个分支先求出各调用的返回值, 再用 `simp` 化简循环体. 遇到的问题都是细节, 如 `simp` 把
  `Usize` 的比较改写成 `Nat` 的比较后假设对不上, 展开定义后 `Decidable` 实例不一致.
- `do` 中重复使用同一变量名时, 手写模型触发了一次内核报错 (free variables), 改名后消失.

## 复现

WSL 中: `translate.sh <crate> <工程目录>`, `build.sh <工程目录>`, `mutants/run.sh`. 工程依赖
`~/routes/night/rl-aeneas/aeneas-lean` (Aeneas Lean 库的副本, 已编译). 原 `~/routes/aeneas` 未改动.
Lean 4.38.0-rc2 工具链装到了 `~/.elan/toolchains`, 压缩包的 SHA-256 与 GitHub 发布页一致.
