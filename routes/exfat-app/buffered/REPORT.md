# 应用层定理: 从 O_DIRECT 扩到普通(带缓存的)读写

`proof.rs`: Verus 217 verified, 0 errors, 18 s (Verus 0.2026.12.20.7c69201). 没有 assume/admit. 原始代码 `original.rs`(撤销四处 FIX): 214 verified, 3 errors.

## 结论

| 条款 | 结果 |
|---|---|
| B1 `pwrite_buffered` | 已证, 需 FIX B1, B2 |
| B2 `pread_buffered` | 已证 |
| B3 `fsync` | 已证(对应 `SyncMode::Data`), 设备会出错时需 FIX B4 |
| B4 混用 | 已证, 需 FIX B2, B3, B4; 六个操作的前置条件只有 `wf` 和参数范围 |
| `save_and_load_buffered` | 已证, 任意偏移和长度 |
| `save_sync_load` | 已证, 对齐的情形 |

对 SPEC 的一处说明: 写入长度为 0 且偏移在文件末尾之后时, `splice` 会加长文件, 而内核和 POSIX 都不改变文件. 规约中长度 0 单独写成"文件不变".

直接读 `pread` 现在要先回写脏页, 所以参数由 `&Volume` 变成 `&mut Volume`, 并证明 `files` 不变.

## 页缓存

页缓存不是可信规约, 而是按 `vm/page_cache` 源码转写的可执行代码, 同样经过验证(`cache_load`, `cache_write`, `cache_fill_zeros`, `cache_resize`, `cache_read`, `cache_flush_range`, `cache_evict_range`, `cache_invalidate_range`), 源码行号写在注释里. 它调用已验证的 `submit_read_bio`, `submit_write_bio`, 所以扇区算错会使证明失败(突变 m01, m02). 影响最大的几条:

- 缺页时, 若页的起点不在文件大小之内, 不读磁盘, 填零; 否则读整页 (inode.rs:166, mod.rs:818).
- 整页覆盖的写入不读磁盘 (vmo/mod.rs:978).
- 扩大文件时 `resize` 只把最后一个不完整的页清零, 后面的页不管 (mod.rs:264); 容量变小时不删除后面的页 (mod.rs:284).
- `evict` 只移除干净页, 脏页留下 (vmo/mod.rs:1163).
- 回写失败的页标为干净 (mod.rs:870).

不变式: 干净且与文件有交的页等于磁盘内容. `Volume.wf` 可满足: `sat_dirty` 构造了一个有缓存脏页的卷, `sat_volume` 混用两种读写.

新增可信项(11 个函数): `read_blocks_async`, `write_blocks_async`, `BlockDevice::sync`, `alloc_uninit`, `PageMap` 的 `new/load/store/remove`, `copy_from_page`, `copy_to_page`, `VmReader::zeros`. 去掉了原来 `FileCache` 的 4 条可信规约. 前提中新增: 扇区大小整除 4096, 簇大小 = 每簇扇区数 * 扇区大小(均由 `read_super_block` 证出).

转写本身靠人工核对: 按顺序执行, 一批页逐页处理; 不含页锁, rmap, mmap, 后台回收, ENOMEM, 预读.

## 缺陷

均由读源码发现, 再由证明(单独撤销每处 FIX)确认. `sim.py` 把可信函数换成可运行的实现, 直接运行抽取出的代码, 输出在 `sim.txt`. 之后由主会话在真实内核上检查了第 2, 3 个, 见下一节.

1. **B1, 空洞泄露旧数据.** 新文件 `pwrite(fd, "x", 1, 8192)`, 再 `pread(fd, buf, 8193, 0)`: 前 8192 字节是磁盘上的旧内容(例如已删除文件的数据), 应为零. 违反 B1 的 `splice`. 修正: 写入前对空洞 `fill_zeros`.
2. **B2, 自死锁.** `write_at` 与 `write_direct_at` 持有 inode 写锁时调用 `page_cache.resize`, 最后一页不在缓存中时要读磁盘, `submit_read_bio` 又取 `inner.read()`, 永不返回.
   - `pwrite(fd, A, 100, 0)`, 再以 `O_DIRECT` `pwrite(fd, B, 4096, 0)`: 必然挂起, 因为前面的 `invalidate_range` 刚移除了这一页.
   - 重新挂载后, 对长度 100 的文件 `pwrite(fd, "x", 1, 100)`(追加一个字节): 挂起.

   违反的是 `submit_read_bio` 的前置条件(调用者不持有写锁), 即 B1, B4 的操作不返回. 锁在模型中是幽灵参数 `excl`.
3. **B3, 直接写入丢失.** 新文件 `pwrite(fd, p, 8192, 0)`, `p` 的第二页未映射, 返回 `EFAULT`; 再以 `O_DIRECT` `pwrite(fd, B, 4096, 0)` 成功; 普通 `pread` 读到 `p` 的旧数据, `fsync` 后磁盘上的 `B` 也被覆盖. 违反 B4(直接写的 `splice`). 修正: `invalidate_range` 移到 `resize` 之后, 范围延到写入末尾.
4. **B4, 回写失败后数据丢失, 仅在设备出错时.** `pwrite(fd, A, 4096, 0)`, `fsync` 返回 `EIO`, 再次 `fsync` 返回 0, 磁盘上没有 `A`, `O_DIRECT` `pread` 成功但读到旧内容. 违反 B3, B4. 源码注释说明这是有意的设计(避免无限重试), 所以是设计与本规约的冲突, 不一定是疏漏. 修正: 失败的页保持为脏.

## 真实内核上的检查 (主会话补充)

`qemu/run.sh`, 输出在 `qemu/result.txt`. `release` 是未改动的内核; `app` 只修好了先前发现的 `O_DIRECT` 位置和末簇问题. 8 秒没有返回记为挂起.

| 情形 | release | app | Linux |
|---|---|---|---|
| 普通写 100 字节, 再直接写 4096 字节 | 挂起 | 挂起 | 正常 |
| 已有 100 字节的文件, 未缓存, 追加 1 字节 | **挂起** | 挂起 | 正常 |
| 同上, 先读一次使页进入缓存 (对照) | 正常 | 正常 | 正常 |
| 普通写中途 `EFAULT`, 再直接写 | 受下面的问题干扰 | 新数据丢失, `fsync` 后磁盘上也是旧数据 | 正常 |

- 缺陷 2 在未改动的内核上重现. 对照说明起因是最后一页不在缓存中.
- 缺陷 3 在 `app` 上重现. 在 `release` 上, 直接写会写到错误的磁盘位置 (先前发现的问题), 掩盖了这个现象.
- 缺陷 1 与已公开的 asterinas/asterinas#4419 同类, PR #4614 修它, 这次没有重测. 缺陷 4 没有在真实内核上测.
- 缺陷 2, 3 没有找到公开记录; 涉及 exFAT 写入的未合并 PR 看来也没有修它们. 没有上报.

## 突变

18 个单行突变, 15 个被拒绝, 3 个存活 (`mutants/results.txt`):

- m04 填零的页不填零: 文件末尾之后的字节, FIX B1 总会在其可见之前写零; 只有 mmap 能看到.
- m15 去掉 `write_direct_at` 末尾的 `evict_range`: 它只防并发预读.
- m16 去掉 `block_device().sync()`: 设备的易失写缓存没有建模.

四个 `assert(false)` 探针都被拒绝, 前提不矛盾. m13(`invalidate_range` 只到旧末尾)单独确认 B3; `u_B3` 的部分报错只是恢复原次序后幽灵变量失配.

## 没有证明的

- 真实的 `fsync` 是 `SyncMode::Full`, 会先写位图和目录项; 这里只证 `SyncMode::Data`. 设备易失缓存和断电不在内.
- 并发, mmap, 预读, 后台回收, ENOMEM, 截断(`resize` 变小), 目录项写回.
- 位图写回 `ExfatBitmap::write_to_disk` 仍是可信函数, 证明默认它不改 FAT, 也不改任何文件的数据. 位图实际在数据区, 写错位置时"其他文件不变"不成立, 证明看不出来. 见上一级 [REPORT](../REPORT.md#前提与不包括的).
- 抽取代码与真实内核一致, 只靠人工核对.

## 规模与时间

相对 `base.rs` 新增或改动约(脚本按行归类): 代码 580, 规约 150, 证明 590, 注释 110. 全文件 4171 行.

16:07 开始; 约 16:09 至 16:20 读源码, 发现四处缺陷并写成初稿; 16:21 首次完整运行 209 verified, 7 errors; 16:23 B1 至 B4 和两个顶层定理在同一次运行中全部通过(216, 0); 16:24 加入有脏页的卷(217, 0); 16:27 原始代码和突变; 16:30 可运行的反例; 16:34 重跑完毕.
