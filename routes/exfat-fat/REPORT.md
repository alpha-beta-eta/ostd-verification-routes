# exFAT FAT 链: Verus 对带共享状态的内核代码的结果

- 版本: Verus 0.2026.12.20.7c69201, rustc 1.100.1, 被测代码 asterinas 2912c5390 (`fat.rs`, `fs.rs`, 以及精简的 `bitmap.rs`, `super_block.rs`).
- 四个阶段都做完了, 但证明的是**修改后**的代码. 原代码被拒绝.
- `stage_a.rs`: 90 verified, 0 errors, 约 3 秒. 磁盘内容任意, 不用令牌, 允许任意并发读写. 证明无 panic 和终止.
- `fat.rs`: 106 verified, 0 errors, 约 6 秒. 用锁不变量和 ghost 令牌证明功能正确性.
- `original.rs`: 由 `mk_original.py` 从 `stage_a.rs` 撤销修复生成. 80 verified, 10 errors (共 15 条报错).
- F10, F12, F15 和下面第 6 条已在 QEMU 里的真实内核上复现, 见 `routes/exfat-qemu/REPORT.md`. 其余的可达性只来自阅读调用者.
- 复现: WSL 中 `bash -l v.sh fat.rs`, `python3 mk_original.py`, `python3 mutants/run.py`.

## 证明了什么

| 阶段 | 文件 | 结论 | 前提 |
|---|---|---|---|
| A | stage_a | `read_next_fat`, `write_next_fat`, `new`, `count_clusters`, `walk`, `walk_to_cluster_at_offset`, `physical_cluster_start_offset`, `cluster_to_off` 无溢出, 越界, unwrap 失败; FAT 读写位置在第一份 FAT 内, 镜像写不进入数据区 | 超级块满足 `mount_ok`; 调用者持有 fs 的强引用 |
| B | stage_a | 上述循环都终止. 获取锁时的自旋不在内 (vstd 自己豁免了) | 同上 |
| C | fat | `walk(n)` 成功时返回第 n 个后继; `count_clusters` 返回的 n 使第 n-1 个后继存在, 第 n 个不存在; 缓存与 ghost FAT 一致 | 持有 `&FatOwn` |
| D1 | stage_a | `alloc_*`, `extend_clusters`, `remove_*` 在任意磁盘内容下无 panic, 终止 | 增加的簇数大于 0, 且与 `num_clusters` 之和不超过 u32 |
| D2 | fat | 成功的 `extend` 后, 链等于原链接上新取得的空闲簇, 无重复, 都标为已用, FAT 链以 EOF 结尾; 其他链的 FAT 项不变. 失败时非空的原链仍可走通. 成功的 `remove` 后, 链等于原链的前缀, 去掉的簇变为空闲 | 持有 `&mut FatOwn`; 输入链良构 (簇有效, 无重复, 已标为已用); FAT 在页缓存之内 (`fat_cached`) |

- `mount_ok` 不是假设: 对 `read_super_block` 与 `TryFrom` 合并后的代码 (修复 F1, F2, F10 后) 证明了它成立.
- **`fat_cached` 挂载时没有检查**, 见"缺陷"中的第 6 条.
- D2 不覆盖恶意磁盘上互相交叉的链. 那种情况只有 D1.

## 缺陷

"debug" 指只有开启溢出检查时才 panic. 公开情况按函数名和关键词用 `gh search issues` 查过, 查不到不等于没有.

### 没有查到公开记录的

1. **F10, 镜像 FAT 的条件写错, 所有构建, 正常镜像也可能触发.** `super_block.rs` 判断的是 `num_fat_sectors == 2`, 应为 `num_fats == 2`.
   - 输入: 扇区 512 字节, `num_fats=1`, `fat_length=2`, `fat_offset=24`, `cluster_offset=26`, 不超过 254 个簇. 挂载检查通过.
   - 后果: 每次写 FAT 项 c, 还会把同样 4 字节写到簇 2 的偏移 4c 处. 簇 2 常放分配位图. 反过来, 真有两份 FAT 时第二份不更新.
   - 布局是否常见 (复核时补充): `mkfs.exfat` 1.3.2 的默认参数在 FAT 后留有间隔, 不触发; `-b 512` 时, 1 MB 卷 4 KB 簇, 4 MB 卷 32 KB 簇, 16 MB 卷 128 KB 簇都会触发.
   - 更正 (QEMU 复现后): `-b 512` 的卷数据区没有按 4 KB 对齐, 会先被另一个问题写坏. 复现用的是手工移动 FAT 的合法布局.
2. **F12, 连续文件在卷尾无法追加, 所有构建, 正常镜像可触发.** `is_cluster_range_unused(..)?` 对超出卷尾的范围返回 EINVAL, 而注释说应改用 FAT 分配.
   - 输入: `num_clusters=102`, 连续文件占簇 100 和 101, 追加一个簇. 即使别处有空闲簇, 写入也返回 EINVAL.
3. **F15, 截断时的越界 panic, 所有构建, 需构造镜像.** `set_unused(0xFFFFFFFF)` 计算 `cluster + 1`.
   - 输入: 文件的 stream 目录项 `start_cluster=0xFFFFFFFF`, 用 FAT 链, 大小为一个簇; 然后 `ftruncate(fd, 0)`.
   - debug 在加法处 panic. release 中范围成为 `0xFFFFFFFF..0`, 通过有效性检查, 然后 `write_to_disk` 切片越界 panic. 原生小程序两种情况都复现. 公开的 PR #3867 会拒绝这种起始簇, 但没有提到这个后果.
4. **F8, `steps as u32` 截断, 所有构建, 需构造镜像.** `offset / cluster_size >= 2^32` 时返回错误的簇, 而不是 EINVAL. 例: 簇 4096 字节, 偏移 2^44 得到第 0 个簇. 没有核实页缓存会不会先拒绝这么大的文件.
5. **F3, `write_next_fat` 不检查簇号, 所有构建, 需构造镜像.** 单簇 FAT 文件的 `start_cluster=X` 无效时, 追加会把 4 字节写到 FAT 起点加 4X 处, 可落在数据区. 超出页缓存的写被静默丢弃. PR #3867 对链的校验应能挡住它.
6. **元数据页缓存的大小没有计入数据区起点** (已复现: 默认参数的 4 MB 卷挂载失败). 大小为 `num_clusters * cluster_size`, 但偏移从卷首算起. `Vmo::read` 对越界读返回 Ok 且不改缓冲区, 越界写返回 Ok 但丢弃.
   - 若数据区起点的偏移不小于这个大小, 位图会读成全 0, 即全部空闲. 小卷且数据区起点靠后时会这样.
7. **F13**, `current_end + num_to_be_allocated` 溢出. debug panic; release 中绕回后可能把空范围当作可用. 需要接近 2^32 个簇, 实际很难触发.
8. **F11**, `write_next_fat` 最后才更新缓存. 中途出错时页缓存已是新值, LRU 仍是旧值. 目前 `is_sync()` 恒为 false, 只有写镜像时的 I/O 错误能触发.
9. **F14**, 连续扩展时返回旧的起始簇, 与注释"返回第一个新簇"不符. 读过的调用者都忽略返回值.

### 已公开的

| 编号 | 问题 | 输入 | 影响 | 公开记录 |
|---|---|---|---|---|
| F9 | `count_clusters` 在循环 FAT 上不终止 | `FAT[root]=root`, 挂载 | release 挂起; debug 计数到 2^32 后 panic | #4432, #4519 |
| F7 | `physical_cluster_start_offset` 下溢 | upcase 目录项 `start_cluster` 为 0 或 1, 挂载 | debug panic; release 得到错误偏移 | #3801, #4387, #4395 |
| F4 | `cluster_to_off` 下溢 | 文件起始簇小于 2, 读取 | debug panic | #3803, #3867 |
| F1 | `u8` 相加溢出 | `sector_per_cluster_bits=0xFF` | debug panic | #3799, #4383, #4391 |
| F2 | `cluster_count + 2` 溢出 | `0xFFFFFFFE` | debug panic | #3800, #4384, #4392, #4071 |
| F5 | `is_valid_cluster` 用了 `<=` | `FAT[root]=num_clusters` | 多接受一个簇, 会读到 FAT 之后的 4 字节 | PR #3867 |
| F6 | 连续链的 `current + steps` 溢出 | 起始簇 `0xFFFFFFFF`, 连续, 两个簇, `walk(1)` | debug panic; release 绕回到 0 | PR #3867 |

另一处观察, 没有证明: 链比目录项声明的短时, `remove_cluster_fat` 先释放位图位再报错, inode 仍引用这些簇.

## 对可执行代码的改动

- 修复 F1 至 F15, 每处有注释. `stage_a.rs` 不含 F11, 因为没有令牌就无法表达缓存一致性.
- 锁: `write()`/`lock()` 换成 vstd `RwLock` 的 `acquire_write` 加显式 `release_write`. 因为 `?` 会提前返回, `extend_clusters` 和 `remove_clusters_from_tail` 各拆成加锁外壳与 `*_locked`.
- `Weak::upgrade` 换成受信函数 `upgrade`, `Weak::clone` 换成 `clone_weak`. 方法多了 ghost 参数 `Tracked(k)`, `Tracked(own)`, `Ghost(s)`.
- `bitflags!` 换成带 `u8` 的结构体; `errno!` 只留错误码; 去掉 `ClusterAllocator` trait; `fs.bitmap()` 换成直接访问字段.
- 缓冲区参数由 slice 改为 `[u8; 4]`. 超级块去掉 packed 和无关字段, `read_super_block` 与 `TryFrom` 合并.
- 位图: `BitVec` 换成 `Vec<bool>`; 按字节查找换成按位查找 (前者另有证明, 见 `routes/exfat-bitmap`); `write_to_disk` 不透明.

## 受信项

没有 assume 或 admit. **`--no-cheating` 不能通过**, 因为它禁止 `external_type_specification` 与 `external_body` 同用. `fat.rs` 的受信项:

- 类型: `PageCache`, `MetaOwn` (页缓存内容的令牌), `LruCache`, `ExWeak` (`std::sync::Weak`).
- 函数: `PageCache::{new, read_bytes, write_bytes, flush_range}`, `LruCache::{new, get, put}`, `upgrade`, `clone_weak`, `downgrade`, `ExfatBitmap::write_to_disk`.
- `assume_specification`: `u32::to_le_bytes`. 未解释函数: `target`, 以及 `PageCache`, `MetaOwn`, `LruCache` 的 view.
- 其中最需要审阅的假设: `write_to_disk` 不改动 FAT; 4 字节对齐的写失败时没有写入任何内容; 页缓存只返回 EIO.
- 信任 vstd 的 `RwLock`, `GhostVar`, 以及 Verus, Z3, rustc. `RwLock` 在 vstd 中有验证过的实现, 但它是自旋锁, 不是 OSTD 的锁.

## 规约检查

- 可满足性: `fat.rs` 的 `sat` 从任意磁盘构造 fs 和令牌, 数根链, 再对新文件扩展两次, 走一步, 截断, 并断言结果. `stage_a.rs` 也有一个. 位图和 LRU 作为参数传入或由受信函数给出.
- 在 5 处插入 `assert(false)`, 都被拒绝, 所以这些位置的前提不矛盾.

## 变异 (`mutants/results.txt`)

- 逐个撤销修复: 16 次运行, 全部被拒绝 (15 个修复, F13 在两个文件中各一次).
- 其他变异 18 个: 14 个被拒绝, 4 个存活.

| 存活的变异 | 原因 |
|---|---|
| `remove_cluster_fat` 接受提前结束的链 | D2 的前提要求链良构, 该分支不可达; D1 只证明无 panic |
| `read_next_fat` 不释放锁 | vstd 的锁不要求归还句柄, 死锁不在规约内 |
| 不写镜像 FAT | 规约没有描述第二份 FAT |
| `write_next_fat` 不刷盘 | 规约没有描述持久性 |

## 行数 (`count.py`, 按行估计, 非空非注释)

| 文件 | exec | spec | proof | trusted | 可满足性测试 |
|---|---|---|---|---|---|
| stage_a.rs | 614 | 163 | 112 | 35 | 25 |
| fat.rs | 663 | 327 | 409 | 77 | 64 |

exec 含类型, 常量和精简位图. 总用时约 35 分钟, 单次 Verus 运行不超过 13 秒.

## 锁, Weak 和内部可变性

**锁不变量可用.** 缓存锁的不变量是"每个缓存项等于 ghost FAT 的对应项", ghost FAT 一半在锁里 (`GhostVarAuth`), 一半在 `FatOwn` 里. 读只需 `&FatOwn`, 写需要 `&mut FatOwn`. F11 就是这样发现的.

难点:

1. **代码没有写明谁有权改 FAT.** `read_next_fat` 在查缓存与写缓存之间放开了锁, 若此时有并发写, 会留下旧值. 代码靠 inode 锁和 fs 锁避免, 但类型中看不出来. 证明里的 `FatOwn` 是一个全局令牌, **比内核严格**: 它不允许一个文件在读的同时另一个文件在扩展.
2. 更准确的做法是按链拆分令牌, 空闲簇的令牌放在位图锁里. 但恶意磁盘上的链可以交叉, 无法拆分, 所以仍需要一个不用令牌的版本. 这就是有两个文件的原因. 按链拆分没有尝试.
3. **guard.** vstd 的锁没有带 `DerefMut` 和自动释放的 guard. drop 时没有证明义务, 所以不能简单补一个. 每个提前返回都要手工释放或拆函数.
4. **Weak.** 本机 vstd 源码 (2026-11-22-0344) 中没有 `Weak` 的规约. 这里用 `Tracked<&Arc<ExfatFs>>` 证明对象仍存活, 普通的 `&Arc` 可以直接充当. 规约中 `Arc<T>` 等于 `T`, 分不清两个内容相同的对象, 所以这个受信规约只写给 `ExfatFs`, 不能推广到任意 `T`.
5. **递归类型.** 真实结构是 `ExfatFs` 含位图, 位图含 `ExfatChain`, 链含 `Weak<ExfatFs>`. 按本文件的 `Weak` 声明 (`reject_recursive_types`) 会被 Verus 拒绝, 所以精简位图不含链. 小例子中改用 `accept_recursive_types` 或不透明包装可以通过, 没有用到主文件.
6. **`dyn BlockDevice` 没有验证.** 它在页缓存以下, 被 `PageCache` 的受信规约整个盖住.
7. 证明本身的麻烦主要是触发器: 含 `r->Ok_0` 的存在量词要把它移出触发项; 循环不变量要重复写入口处的事实.

vstd 缺少: `Weak`, RAII guard, 睡眠锁, LRU 或类似容器, `u32::to_le_bytes`, 死锁与锁顺序检查.

## 没有做的

- 按链拆分的所有权, 并发读写下的功能正确性, 死锁, 持久性与崩溃一致性, 第二份 FAT 的内容.
- `find_next_unused_cluster` 的完备性, 即空闲数足够时分配一定成功.
- 抽取代码与内核代码等价. 改动由人工列出.
