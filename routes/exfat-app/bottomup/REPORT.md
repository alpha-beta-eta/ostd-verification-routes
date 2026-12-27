# exFAT 直接 I/O 的自底向上证明

代码: asterinas 2912c5390, `inode.rs` 的 `resize`, `read_direct_at`, `write_direct_at`. 文件: `proof.rs` (证明), `original.rs` (去掉全部修正), `mutants/` (`run.py` 生成并运行, 结果在 `result.txt`).

## 结果

- `proof.rs`: 148 verified, 0 errors (约 14 s).
- `original.rs`: 143 verified, 5 errors (`resize`, `read_direct_at`, `write_direct_at` 及其循环).
- 没有 assume/admit, 没有新增可信项. `--no-cheating` 不被接受: base.rs 已有的 `external_body` (第一处是 `ExWeak`) 就会报错.

## 各函数证明了什么

所有函数都不 panic (溢出, 除零, 下标, unwrap), 会终止, 并满足被调函数的前置条件; 特别是每次读写设备都落在数据区内.

- `is_block_aligned`, `min`, `max`, `align_down`, `align_up`: 返回值等于数学定义.
- `ExfatInode::inv` (不变式): 链恰好由簇序列 `s` 组成, 各簇都已分配且互不相同, `size <= size_allocated <= i64::MAX`, 簇数 = ceil(size_allocated / 簇大小).
- `resize`: 成功时不变式保持, `size_allocated = new_size`, `size = min(旧 size, new_size)`, 新簇原先空闲, 截掉的簇被释放. 扩大时若失败, 文件保持原样; 扩大时不影响其他文件的 FAT 项和簇.
- `read_direct_at`: 成功时返回 min(缓冲区长度, size - offset), 越过文件末尾则返回 0; 缓冲区内容等于文件对应的字节, 最后一块超出文件的部分填 0. 目录返回 EISDIR, 未对齐返回 EINVAL. EFAULT 只来自用户内存, EIO 只来自设备或页缓存故障.
- `write_direct_at`: 成功时全部写入, 新内容等于 pwrite 的结果 (原内容被覆盖, 空洞为 0). 无论成败, 不变式都保持, 其他文件的数据, FAT 项和簇都不变. 失败时, 旧文件中写入范围以外的字节不变 (若 offset 超过 size, 含旧末尾的那一块除外). 需要扩展时, 没有给出 EIO 的原因.
- `sat_direct`: 新建文件, 在空洞后写 4096 字节再读回, 由上述契约推出读到的是 4096 个 0 加所写数据. 这也说明前提可以满足.

## 缺陷

以下输入由阅读代码推出, 没有在内核上运行; Verus 对撤销单个修正的版本 (`mutants/undo_1.rs` 到 `undo_6.rs`) 都拒绝.

| 编号 | 问题 | 具体输入 | 撤销后的错误 |
|---|---|---|---|
| 1 | 物理块号按 `cluster_id * cluster_size` 计算, 没有减 2, 也没有加数据区起点 | 扇区 512, 簇 4096, 数据区从扇区 256 开始, 簇 5: 应为 143360, 实际为 20480, 在数据区之前; 写操作会破坏元数据区 | 块号断言, 溢出 (读和写) |
| 2 | `resize` 中簇数 `as u32` 截断 | 簇 4096, 文件占 1 簇, 在 2^44 - 4096 处写 4096 字节: 簇数 2^32 截断为 0, 文件唯一的簇被释放, 随后返回 EINVAL | `resize` 的不变式和后置条件 |
| 3 | 读的范围按扇区向下取整, 按块读 | 扇区 512, size 5000, 从 0 读 8192: 返回 4608, 只复制了 4096 字节; size 100 时返回 0, 末尾数据读不到 | 循环不变式 (长度, 缓冲区内容) |
| 4 | 走到链尾之后: 最后一块之后仍 `walk(1)`; offset 等于 size 时也先 walk | 使用 FAT 的 1 簇文件, size 4096, 簇 4096, 从 0 读 4096: 数据已复制, 却返回 EIO; 从 4096 读应返回 0, 也返回 EIO. 写最后一簇同样返回 EIO, 且 size 不更新 | `lemma_repr_at` 的前置条件 (读和写) |
| 5 | `resize` 缩小但簇数不变时不更新 `size` | 簇 8192, size 8192, `resize(4096)`: size 仍为 8192, 大于 size_allocated. 直接写只会扩大, 不触发 | `resize` 的不变式 |
| 6 | offset 超过 size 时空洞不清零, 但 size 越过了它 | 空文件, 簇 4096, 在 4096 处写 4096 字节: 读 0..4096 得到该簇以前的内容 (已删除的数据) | 写循环的不变式 |

修正 3 和 6 不只改一行: 新增 `zero_tail` 和 `zero_range`. 修正 2 返回 ENOSPC. 大多数错误出现在循环不变式或引理的前置条件处, 不是直接出现在后置条件处.

## 前提

- G1: 簇大小是 4096 的倍数. G2: 数据区起点按 4096 对齐 (mkfs). mount 不检查这两条, 簇小于 4096 的卷不在证明范围内.
- G3: 簇堆整个在设备上.
- `fat_cached`: 第一个 FAT 在页缓存容量内 (base.rs 已有, mount 不检查).
- offset + 长度 <= i64::MAX (系统调用层). 调用时 inode 不变式成立; 打开文件时建立它的代码不在范围内.
- 文件只用 O_DIRECT 访问, 没有脏页; inode 由调用者独占 (`&mut self`), 并发不在范围内.

## 可信部分 (全部来自 base.rs)

`PageCache`, `LruCache`, `Weak::upgrade`/`clone`/`downgrade`, `u32::to_le_bytes`, `write_to_disk`, `BlockDevice`, `DataOwn`, `VmWriter`, `VmReader`, `FileCache`.

## 对 FAT 层的改动

只加强契约及其证明, 没有改可执行代码: `read_next_fat`/`read_meta_at`/`new`/`walk`/`walk_to_cluster_at_offset` 说明出错原因, 分配函数说明失败时原有的簇仍被占用, `physical_cluster_start_offset` 给出上界, `read_super_block` 补了证明提示.

## 变异

24 个变异 (各改一处, m24 是移动一行), 21 个被拒绝, 3 个存活: m09, m15, m16 分别删去 `flush_range`, `invalidate_range`, `evict_range`. 原因是可信环境没有描述页缓存与数据区的关系, 所以直接 I/O 与缓冲 I/O 的一致性没有得到验证. m03 第一次误改了契约而不是代码, 改正后重跑, 被拒绝.

## 行数 (相对 base.rs 新增或改动的行, 由脚本粗略分类)

| | 代码 | 规约 | 证明 | 空行和注释 |
|---|---|---|---|---|
| 直接 I/O 部分 | 105 | 128 | 366 | 46 |
| FAT 层 | 0 | 23 | 21 | 3 |

代码一栏含修正, 改过的签名, `zero_tail`, `zero_range` 和 `sat_direct`.

## 时间 (2026-12-27)

- 15:22:56 开始. 读代码时 (15:25:58 之前) 已注意到缺陷 1, 2, 3, 4, 6.
- 15:27 左右 Verus 首次报出缺陷 1, 2 (循环加上不变式之后).
- 15:30:44 不 panic: 该次运行只剩后置条件错误, 没有溢出, 下标或前置条件错误. 没有单独做一次只含 panic 性质的完整验证.
- 15:31:42 全部通过 (147 verified). 15:32:26 加上 `sat_direct` 后 148 verified.
- 15:37 变异和 `original.rs` 完成.
