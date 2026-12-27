# exFAT 空闲簇查找: Verus 结果

- 版本: Verus 0.2026.12.20.7c69201 (release, linux_x86_64), rustc 1.100.1. 被测代码来自 asterinas 2912c5390.
- `original.rs` (原代码加规约): 被拒绝, 34 verified, 1 errors, 报错位置就是已知 bug.
- `bitmap.rs` (改一行后): `35 verified, 0 errors`, 使用 `--no-cheating`.
- 对修复后的代码证明了: 无 panic, 溢出和越界; 终止; 可靠性; 完备性; 返回的是第一个满足条件的区间.
- 前提中有一条是任务描述里没有的: `num_clusters >= 1`. 长度为 0 时代码另有一处越界, 见下文.
- 复现: 在 WSL 的登录 shell 中运行 `bash -l v.sh bitmap.rs --no-cheating`.

## 前提

1. 位图良构: `self.num_clusters >= 2`, 且 `self.num_clusters - 2 <= 8 * bytes.len()`.
2. `search_start_cluster + num_clusters <= u32::MAX`. 函数第一行就计算这个和. 除此之外不需要限制位图大小,
   `self.num_clusters` 可以是任意 u32.
3. `num_clusters >= 1` (请求长度).

读过的调用者满足 2 和 3: `alloc_cluster_from_empty` 从簇 2 开始查找, 请求长度不超过空闲簇数;
`resize` 只在需要增加簇时调用, 新增目录项时至少有 2 项. 这是人工阅读的结论, 没有验证.

## 证明的结论

对 `find_next_unused_cluster_range` 和 `find_next_unused_cluster_range_by_bits` 都成立 (`search_post`):

- `Ok(c)`: `c` 的长度等于请求长度, `c.start >= search_start_cluster`, `c` 在 `2..self.num_clusters` 内,
  其中每个簇都空闲, 并且从 `search_start_cluster` 到 `c.start` 之间没有更早的可用起点.
- `Err`: 若 `search_start_cluster >= 2`, 则从它开始不存在满足条件的空闲区间.
  起点小于 2 时, 代码不查找就返回 Err, 所以完备性不包括这种参数. 第一次写的规约漏了这个条件, 被 Verus 拒绝.

## 目标 1: 原代码

`original.rs` 与 `bitmap.rs` 除文件头注释外只差一行. Verus 报两个错, 都在 `adjust_head_pos` 的循环中:

- `original.rs:268` `bytes[cur_unit_index as usize]`: `precondition not met: index in bounds for this access`. 这就是 bug.
- `original.rs:254` 循环不变量 `cur_unit_index <= total_cluster_num / 8` 不保持, 原因相同.

## 目标 2: 修复

`adjust_head_pos` 的循环条件由 `cur_unit_index < total_cluster_num` 改为 `cur_unit_index < total_cluster_num / unit_size`.
下标以字节为单位, 原来的上界以簇为单位.

## 长度为 0 时的另一处越界

`num_clusters == 0` 时, `find_next_unused_cluster_range_by_bits` 的 `search_end_index` 等于 `end_index + 1`,
循环会读第 `end_index` 位. 位图恰好占满字节时越界. 例: 8 个簇全空闲, 起点 10, 长度 0, 原生运行 panic.
去掉前提 3 后 (`mutants/no_nonzero_precondition.rs`), Verus 在 `is_used` 的前提处拒绝.
没有修复这一处, 只写成前提, 因为读过的调用者不会传 0. 长度为 0 时也没有证明任何性质.

## 行数 (非空非注释)

| 类别 | 行数 |
|---|---|
| exec, 函数与 impl | 111 (与原文件逐行对应) |
| exec, 文件头 (use, 类型, 常量, 宏等) | 13 |
| spec | 66 (定义 28, 函数契约 38) |
| proof | 210 (引理 93, 循环不变量, ghost 变量与 proof 块 117) |
| 可满足性测试 | 30 |

另有 11 行是因加契约和不变量而单独成行的 `{`.

## 对可执行代码的改动

- 上述一行修复.
- 签名中给返回值命名, `is_used` 拆成多行. 没有其他改动: 111 行已用脚本与 `../bitmap.rs` 逐行比较.
- `../bitmap.rs` 自身相对内核的简化 (`BitVec` 换成字节数组, 文件系统只留 `num_clusters`, 错误码换成 `()`) 见该文件开头.

## 受信项

- 文件中没有 assume, admit, external_body, axiom, assume_specification.
- 信任 Verus, Z3, rustc, 以及 vstd 的标准库规约: `u8::leading_zeros`, `u8::trailing_zeros`, `Ord::max`, `Vec` 和 slice 下标.
- 信任 vstd 的公理组 `group_layout_axioms`, 用于 `size_of::<u8>() == 1`.
- 使用 vstd 的 `axiom_u8_leading_zeros` 和 `axiom_u8_trailing_zeros`. 名字叫 axiom, 实际是有证明的引理.
  这一点和上一条是在本机 vstd 0.0.0-2026-11-22-0344 的源码中看到的, 发布包不带源码, 没有核对同版本.
- 自己的位向量引理都由 `by (bit_vector)` 证明: `lemma_bit1`, `lemma_zero_byte`, `lemma_shl`, `lemma_tail_mask`.

## 没有证明的

- 长度为 0, 以及起点与长度之和溢出 u32 的调用.
- 抽取与内核代码等价, 包括 `BitVec` 的位序与 `as_raw_slice`.
- 内核中的位图满足良构前提, 以及 `num_free_cluster`, 锁, `set_range` 等其余代码.

## 对照

`mutants/run.py` 对变异体运行 Verus, 并把同一变异施加到 `../bitmap.rs` 的修复版, 与暴力查找比较.
范围: 1 至 18 个簇的全部位图, 末尾不加或多加一个字节 (0 或 0xFF), 全部起点 (从 2 开始) 和长度 (从 1 开始),
共 512753652 次调用. 完整输出见 `mutants/results.txt`.

原代码: 2355712 次 panic, 没有其他错误. 修复后: 全部与暴力查找一致.

| 变异 | Verus | 原生运行 |
|---|---|---|
| m1 尾部比较放宽 1 | 拒绝 | 返回已用的簇, 或超出有效范围 |
| m2 中间字节少查一个 | 拒绝 | 返回已用的簇 |
| m3 不屏蔽最后一个字节的无效位 | 拒绝 | 超出有效范围 |
| m4 尾部失败后多跳一个起点 | 拒绝 | 漏掉空闲区间 |
| m5 `>= complete_unit_num` 改 `>` | 拒绝 | 超出有效范围, 或 panic |
| m6 按位查找的终点少 1 | 拒绝 | 漏掉空闲区间 |
| m7 去掉 `max` | 拒绝 | 起点早于 `search_start_cluster` |
| m8 `adjust_head_pos` 不前进 | 拒绝 | 死循环 (120 秒超时) |

- m1 和 m3 只在代码中的 proof 断言处失败, 报错没有直接指向后置条件; 原生运行确认它们确实有错.
- m4 最初在 17 个簇以内没有发现错误, 把范围扩大到 18 个簇后才出现, 所以上面的结果都是 18 个簇的.

前提可满足: `test_panic_input` 证明 `native.txt` 中让原代码 panic 的输入现在返回 Err;
`test_found` 证明一个具体位图返回 `3..13`.

## 成本

- Verus 调用 27 次, 见 `runs.log`: 1 次因 PATH 没有启动; 开发和对照 10 次; 变异体 8 个各跑 2 遍, 共 16 次.
- 修复版真正运行 4 次: 第 1 次只因规约漏掉起点条件失败, 第 2 次是新加测试代码的写法错误, 第 3 次全部通过, 第 4 次是复核.
- 单次验证约 1.8 秒 (机器上同时有其他任务).
- 从开始到写完报告约 13 分钟, 由 AI agent 编写, 不代表人工工作量.

## 难点

- 完备性要说明每次跳过的起点都不可行. 办法是在不变量中记录当前位置之前没有可行起点, 再对三种跳跃
  (字节最高位附近已用, 中间字节非零, 尾部有已用位) 各找出一个必被覆盖的已用位.
- 尾字节把有效范围和已用位合成一个字节, 需要位向量引理把它的每一位对应回 "在范围内且空闲".
- `leading_zeros` 和 `trailing_zeros` 的结论以移位表示, 要逐一换成位下标.
