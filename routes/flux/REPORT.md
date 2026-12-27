# Flux 在 Asterinas 代码上的实测

版本: Flux `9f00f61` (nightly-2026-12-25), 自带的 z3 与 fixpoint, 工具链 nightly-2026-11-23, WSL Ubuntu. 被测代码: Asterinas `2912c5390` 与 `12374d133`.

除特别说明外, 参数都是 `-Fcheck-overflow=strict -Fstd-extern-specs`. 第二个参数默认关闭, 不加时标准库函数没有规约, 例如越界的 `get_unchecked` 不会报错.

## 结论

- 区间算术, 下标, 溢出和结构体不变量适合用 Flux: 注解少, 每次几秒以内.
- `range_lock` 原样代码中, 两个主函数有 10 处 `expect`/`unwrap` 的前提证不出. 改写 3 行并加 7 行后全部通过. 终止性没有证明.
- I2, I3 和 P3 对 `Vec` 整体的陈述, 用 Flux 现有的 `Vec` 规约表达不了.
- 默认设置会漏报: `panic!`, `assert!` 和裸指针解引用都不报错.

## 第一部分: 五个函数

| 函数 | 原样, 无注解 | 证明的规约 | 与 Verus 版的差别 | 注解行数 | 错误变体 |
| --- | --- | --- | --- | --- | --- |
| `paddr_to_vaddr` | 报可能溢出 | `pa < 0x4000_0000_0000` 时返回 `pa + 0xffff_8000_0000_0000` | 相同 | 1 | 前提放宽到 `<= 0x8000_0000_0000`: 拒绝 |
| `next_free` | 通过 | 不越界, 不溢出, `r >= start`, `r > len` 时 `r == start` | 缺 `used[r] == 0` 和 "之前都非零": 切片的索引只有长度, 没有内容 | 4 | `<` 改 `<=`: 拒绝 |
| `cpu_id` | `get_unchecked` 处报错 | 不变量 `id < NR_CPUS`, `from_raw` 为 `Some` 当且仅当 `raw_id < NR_CPUS`; `storage_of` 是安全函数, 保留 `get_unchecked` | 相同, 另外还给出 id 的值 | 5 | `<` 改 `<=`: 拒绝 |
| `write_pte_ptr` | `ptr.add` 处报错 | `ptr.add(idx)` 在分配范围内 | 不能说明写入后的值, 也不能说明所有权; 见下 | 2 | 差一越界: **接受**; 越界更远: 拒绝 |
| `inc_count` | 通过 | 无 | 两边都没有功能规约 | 0 | 没有规约可违反, 未做变体 |

- 溢出检查用 `strict`. 用默认的 `none` 时, `paddr_to_vaddr` 的溢出变体会通过.
- `*ptr.add(idx) = pte` 这个写入本身不检查, 所以差一的变体被接受, 向空指针写入也被接受 (`controls/null_write.rs`). 把写入改成 `ptr.add(idx).write(pte)` 后能检查, 差一变体被拒绝 (`bench/write_pte_ptr_checked.rs`).
- 加上 `-Fno-panic`, 前四个函数仍通过. `inc_count` 报 `fetch_add` 可能 panic, 因为它没有规约.

## 第二部分: `range_lock_core.rs`

文件在 `../range-lock/flux/`, 运行 `bash run.sh` 重新生成并检查.

| | 原样代码 + 注解 | 改写后 + 注解 |
| --- | --- | --- |
| 文件 | `range_lock_flux.rs` | `range_lock_flux_rw.rs` |
| 结果 | 10 个错误 | 30 个函数 (含 derive 生成的) 全部通过, 0 个 trusted |
| 时间 | 12.0 s | 4.5 到 5.1 s, 其中 `insert_lock_into_list` 3.9 s |

不加任何注解时有 5 个错误.

**原样代码证不出的 10 处**: `insert_lock_into_list` 中 `merge_with`, `unwrap`, 两处 `set_start`, 两处 `set_end`; `unlock` 中两处 `set_start`, 两处 `set_end`. 原因: 对指向 `Vec` 元素的 `&mut`, Flux 只记元素类型, 不记当前值, 所以 `overlap_with` 的结果与后面的 `set_start` 联系不起来. 两个主函数中的下标, 溢出, `split_at_mut`, `swap`, `insert`, `remove` 在原样代码上都已通过.

**改写** (`rewrites.txt`): 3 处 `&mut` 取元素改为先 `clone` 到局部变量, 7 处修改之后写回列表. 真实内核中的 `RangeLockItem` 带等待队列, 这种改写不能直接照搬.

**性质**

| 性质 | 结果 (改写后) |
| --- | --- |
| P1 不 panic, 不溢出 | 已证, 但不含终止性, 也不含 `Vec` 超过 `isize::MAX` 字节时的容量 panic |
| P1 终止 | 没有证明: 文档和测试中没找到 `decreases` 一类的机制, `loop {}` 满足任何后置条件 |
| I1 `start < end` | 已证, 是 `FileRange` 的不变量 |
| I4 没有 `Unlock` | 已证, 是列表的元素类型 |
| 列表长度 | 已证: `insert` 后在 1 到 n + 2 之间, `unlock` 后不超过 n + 1 |
| 单个区间的功能 | 已证: `new`, `set_start`, `set_end`, `merge`, `overlap_with` 的结果都有精确规约 (返回的 `FileRangeChange` 是哪一种除外) |
| I2, I3 | 表达不了: `Vec<T>` 的索引只有长度, 元素类型对所有位置相同, 说不出相邻元素的关系 |
| P3 | `at(L, o, x)` 表达不了. "解锁区间内不再有该拥有者的锁" 可以写成元素类型, 但证不出 (`p3_unlock_attempt.rs`), 因为循环中途只有前一段列表满足它 |

换成自己定义的, 带内容索引的容器也许能表达 I2, I3 和 P3, 但要改数据结构并信任它的接口, 没有尝试.

**注解**: 插入 89 行 (含注释, 辅助定义, 3 个循环不变量提示), 另有 4 个行内字段注解; 原文件 261 行.

**信任的内容**: 没有 `trusted` 或 `assume`. 自己写了 3 个标准库规约, Flux 不检查它们: `Vec::insert`, `Vec::remove`, `[T]::swap`. 此外信任 Flux 自带的标准库规约.

**`-Fno-panic`**: 改写版还剩 8 个错误, 都是 Flux 认为标准库调用可能 panic: `discriminant_value`, 两处 `position`, `push`, 四处 `Vec` 下标. 下标的范围前提已经证明, 只是规约上缺 `no_panic` 标记.

**变体** (都基于改写版)

- 应当拒绝的 7 个 (`R1` 到 `R7`: 重叠边界, 循环条件, 用错端点, 删错位置, 插入 `Unlock`, 两处比较条件), 全部拒绝.
- 只破坏 I3 或 P3 的 3 个 (`A1` 不合并相邻锁, `A2` 删除后多跳过一个, `A3` 切错端点), 全部被接受. 这说明 Flux 的证明不覆盖这类功能错误.

## 零注解: 三个真实 crate 的原样文件

| crate | 函数数 (不含测试) | 错误 | 加 `-Fno-panic` |
| --- | --- | --- | --- |
| `jhash` | 8 | 30, 都是下标越界, 集中在 2 个函数 | 43 |
| `sparse-id-alloc` | 3, 另有 derive | 4, 在 `alloc` 和 `free`: 2 个溢出, 2 个 `unwrap` | 18 |
| `keyable-arc` | 29 | 0, 但也没有产生任何约束 | 15 |

- 三个 crate 都没有遇到 "不支持的特性" 错误. `cpio-decoder` 依赖别的 crate, 没有跑.
- `keyable-arc` 的 0 个错误不说明它的 `unsafe` 代码正确: 没有约束就是没有检查内容.
- `sparse-id-alloc` 的 4 个错误需要 `BTreeMap` 内容的不变量, 不是代码错误的证据.
- `jhash` 只加一条提示 `index + length <= n` (3 行), 8 个函数全部通过, 用时 1.3 s (`jhash/lib.rs`). 提示改成 `n + 1` 就有 15 个错误. 用 `-Fscrape-quals` 自动找提示没有成功.

## 限制

1. 不加 `-Fno-panic` 时, `panic!`, `assert!`, `unreachable!` 和没有规约的标准库调用 (如 `Vec::insert`) 都不报错 (`controls/panic_silent.rs`). 加上之后, 很多不会 panic 的标准库调用也会报.
2. 裸指针的 `*p` 读写不检查, 默认参数下也没有提示.
3. 只证明部分正确性.
4. 指向容器元素的 `&mut` 会丢失当前值.
5. 标准切片和 `Vec` 只有长度, 没有内容.

## 运行

`runs.log` 有 63 次运行 (含失败和对照), 多数不到 1 s, 最长 12.0 s. 从 01:43 到 01:51, 约 10 分钟.

目录: `bench/` 第一部分, `controls/` 错误变体与对照, `libs-out/` 零注解输出, `fx.sh` 与 `libs.sh` 运行脚本.
