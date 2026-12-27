# exFAT 解析层: Verus 证明任意磁盘内容下不 panic

- 版本: Verus 0.2026.12.20.7c69201, 被测代码 asterinas 2912c5390 的 `dentry.rs`, `utils.rs`, `upcase_table.rs`, `super_block.rs`, 外加 `fs.rs` 的 `read_super_block`.
- 证明的是**修改后**的代码 (修复 P1 至 P5). `parse.rs`: 158 verified, 0 errors, 约 4 秒, 用 `--no-cheating`.
- `original.rs` (由 `mk_original.py` 撤销修复生成) 被拒绝: 153 verified, 5 errors (7 条报错).
- 四个文件共 46 个函数: 证明 44 个, 只靠受信函数 1 个, 没有覆盖 1 个.
- 复现 (WSL): `bash -l v.sh parse.rs --no-cheating`, `python3 mk_original.py`, `python3 mutants/run.py`, `cd native && cargo run`, `bash qemu/run.sh`.

## 证明了什么

- 磁盘读出的字节任意, 读也可能失败. 此时这些函数没有溢出, 越界, unwrap 失败, 切片错误, `panic!`, 循环都终止.
- `ExfatDentrySet::new` 成功时, 集合有 3 至 256 项, 第 0 项是 File, 第 1 项是 Stream. 所以两处 `panic!("Not possible")` 不可达.
- `ExfatDentryIterator::next` 每成功一次就向页缓存末尾前进一项, 所以遇错即停的调用循环会终止 (`scan` 证明了这种循环形状).
- `read_super_block` 成功时, 簇大小是 512 到 32 MB 的 2 的幂, 等等 (`mount_ok`). 这里保留了全部字段和检查, 比 `exfat-fat/fat.rs` 完整.
- **没有证明功能正确**, 例如校验和, 时区, 名字散列的值是否正确.

## 前提

都由调用者保证, 没有关于磁盘内容的前提.

| 函数 | 前提 | 谁保证 |
|---|---|---|
| `new(.., false)` | 第 0 项是 File | 唯一传 false 的调用者 `from` |
| `get/set_file_dentry`, `get/set_stream_dentry`, `get_name`, `to_le_bytes`, `update_checksum` | 集合由 `new` 得到 (前两个和 `update_checksum` 有的只要求第 0 项是 File) | `inode.rs:346-381`, `952-1020`, `1194-1202`; 字段私有 |
| `load_table_from_dentry` | `mount_ok`; 调用者持有 fs 的强引用 | `fs.rs:81-118` |
| `ExfatSuperBlock::try_from` | 三个字段已检查 | 唯一调用者 `fs.rs:281` |
| `get_value_from_range` | 范围合法 | 只传常量 |
| `to_dentries` | 长度不超过 `isize::MAX` | 任何 `Vec<u16>` 都满足, vstd 不知道 |

## 缺陷

P2, P4, S1, S2, V1 在 QEMU 里的真实内核上跑过 debug 和 release (`qemu/results.txt`). P1, P3, P5 只用原生程序跑过原来的算式 (`native/results.txt`), 内核中的可达性来自阅读调用者.

| 编号 | 位置 | 输入 | debug | release | 公开 |
|---|---|---|---|---|---|
| P2 | `upcase_table.rs:41,49` | upcase 项 size = 2^64-1, 2^63 或 2^40, 挂载 | panic | **panic** (依次为 `align_up` 的 unwrap, capacity overflow, 堆分配失败) | #4551, PR #4560 |
| P4 | `fs.rs:277`, `super_block.rs:57` | `sector_per_cluster_bits=0xF7`, 扇区 512 | panic: 加法溢出 | **panic**: 和绕回 0, 簇大小成为 1, 挂载时 `align_up` 断言失败 | #3799, #4383, PR #4391 |
| S1 | `inode.rs:1011` | 文件的 stream 项 size = 2^64-1, 列目录 | panic | **panic**: `align_up` 的 unwrap | **没有查到** |
| S2 | `inode.rs:1042` | 文件的 stream 项 valid_size = 2^64-1, 列目录 | panic | **panic**: 建页缓存时 `align_up` | **没有查到** |
| P1 | `dentry.rs:495` | 目录 valid_size >= 2^37 且全部可读 | panic: `entry += 1` 溢出 | 绕回 0, 不 panic | 没有查到 |
| P3 | `fat.rs:126` | upcase 项 `start_cluster=0` 或 1 | panic: 减法溢出 | 偏移错误, 不 panic | #3801, #4387, #4395 |
| P5 | `super_block.rs:53` | `cluster_count=0xFFFFFFFE` | panic: 加法溢出 | 簇数绕回 0, 不 panic | #3800, #4384, #4392, #4071 |
| V1 | `dentry.rs:39` `as_le_bytes` | 文件带一个 VendorAlloc 项 (0xE1), 校验和正确 | 不 panic, 列目录看不到该文件 | 同左 | 没有查到 |

- P1 要顺序读 2^32 个目录项 (128 GB 的内容, 可以让 FAT 自环来重复读同一个簇). 没有在内核上跑, 只有原生程序验证了溢出. 同一处的 `as u32` 还会截断 2^37 以上的偏移.
- S1, S2 不在这四个文件里, 是读调用者时发现的, 不在证明范围内. PR #3867 的 diff 仍保留 S1 处的 `align_up`.
- V1 是功能缺陷: `as_le_bytes` 漏了 VendorAlloc, 返回全 0, 校验和因此不符. Linux 能列出同一个镜像里的文件. 目录遍历遇错就停, 所以它后面的文件应当也看不到 (只凭阅读). 证明没有发现它, 因为不涉及 panic.
- 已知的时区符号错误 (`exfat-qemu` 的 `tz`) 和 `num_fat_sectors == 2` 都不是 panic, 保留原样.
- 公开情况: 下载了含 "exfat" 的 199 个 issue 和 PR 的标题与正文, 按关键词查找. 查不到不等于没有.

## 覆盖

| 文件 | 函数数 | 证明 | 其余 |
|---|---|---|---|
| `dentry.rs` | 30 | 29: `as_le_bytes`, `try_from`, `transit_to_next_state`, `ExfatDentrySet` 的 15 个 (含 `Checksum` 的 2 个), 迭代器的 `new` 和 `next`, `ExfatName` 的 8 个和 `clone` | `Display::fmt` 没有覆盖 (只调用 `from_utf16_lossy`) |
| `utils.rs` | 10 | 10 | `now` 只含非 ktest 分支, 时钟受信 |
| `upcase_table.rs` | 5 | 4: `empty`, `load_table_from_dentry`, `slice_to_upcase`, `char_to_upcase` | `str_to_upcase` 只包了受信的 `to_uppercase` |
| `super_block.rs` | 1 | 1: `try_from` | |

派生的 `Debug`, `Default`, `Clone`, `Pod` 不在范围内. 另外证明了 `read_super_block`, `align_up`, `physical_cluster_start_offset`, 以及 `ExfatChain::new` 的 `Some` 分支.

## 受信项

没有 assume 或 admit. 受信项都在标了 `#[verus::trusted]` 的模块 `env`, `time` 里, `--no-cheating` 会拒绝其他位置的假设.

| 受信项 | 内核实现是否支持 |
|---|---|
| `PageCache::read_bytes`: 任意字节或错误, 不 panic | 读过 `Vmo::read`: 长度按容量截断, 加法不溢出. 下层 (后端, 块设备) 没有核对 |
| `PageCache::size`: 4096 的倍数, 两次调用之间不变 | 是: `VmoOptions::alloc` 对齐; `resize` 要 `&mut` |
| `BlockDevice::read_val`: 任意值或错误 | 没有核对驱动 |
| `Pod::{from_bytes, as_bytes}`: 长度等于类型大小时不 panic | 是 (zerocopy). 12 个类型的大小另由 rustc 检查 (`--compile` 通过) |
| `zeroed_vec`: **不超过 128 KB 的分配成功** | 内存耗尽时不成立. vstd 的 `Vec` 也忽略内存耗尽 |
| `upgrade`, `clone_weak`, `downgrade`, `target`, `ExWeak` | 与 `exfat-fat` 相同. `downgrade` 只在 `sat` 中使用 |
| `SpinLock` | 不透明, 这些文件只传递它, 不加锁 |
| `encode_utf16`, `to_uppercase`, `is_exfat`, `u16_to_le_bytes` | 标准库函数的包装 |
| `Duration::{as_nanos, new}` | 标准库; `new` 的前提就是它的 panic 条件 |
| `read_real_time`: 任意 Duration | 没有核对时钟 |
| `time` crate 的 14 个函数和取值范围 | `native/` 用 time 0.3.53 跑了约 3900 万个输入, 覆盖全部 65536 个日期和部分时间, 没有反例 |

还信任 vstd, Verus, Z3, rustc, 以及抽取代码与内核代码一致 (改动靠人工列出, 用脚本逐行比对过).

## 对可执行代码的改动

- 修复: P1 `entry` 改为 `usize`; P2 限制 upcase 表不超过 128 KB; P3 小于 2 的簇号返回错误 (函数因此返回 `Result`); P4 用 `u32` 相加; P5 限制簇数.
- vstd 不支持而改写 (`CHG` 注释): `filter_map`, `flat_map`, `step_by`, `&mut` 切片的 `for` 换成循环; `vec!` 换成 `zeroed_vec`; `panic!` 换成要求不可达的 `unreached()`; `try_from` 改为普通函数, 因为 trait 方法不能加前提.
- 去掉 `warn!`, 错误消息, `Debug`/`Default`, `ExfatUpcaseTable::fs` 字段 (没有人读); `bitflags!` 换成结构体. 部分方法多了 ghost 参数.

## 检查

- 变异: 25 个各引入一处 panic 或死循环, 全部被拒绝 (`mutants/results.txt`).
- 前提不矛盾: 6 处插入 `assert(false)` 都被拒绝. `sat` 从任意磁盘依次挂载, 读 upcase 表, 读写目录项集合, 新建文件, 满足所有前提.

## 行数 (`count.py`, 按行估计)

exec 1031 (含类型定义), spec 117, proof 72, 受信 152, 可满足性检查 34.

## 没有证明的

- 功能正确性; `inode.rs` 中的调用者, 所以 S1, S2 一类问题仍可能存在; 内存耗尽; 页缓存与驱动内部; 死锁. 没有计算栈用量.
- 终止不等于快: P1 的输入在修复后仍要读 128 GB 才结束.
