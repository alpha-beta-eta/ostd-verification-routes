# 自顶向下验证 exFAT 直接 I/O

结果: `proof.rs` 154 verified, 0 errors. `spec.rs` 的每一条都已证明, 没有 assume/admit. 原始代码 (`original.rs`) 149 verified, 5 errors, 被拒绝.
`--no-cheating` 不接受本文件, 因为可信环境使用 `external_body`; `base.rs` 同样不被接受.

## 定理

程序把数据写入文件后立即读回, 若两个调用都成功, 读到的就是写入的数据; 无论成功与否, 其他文件的内容都不变. 文件内容由**设备上的字节**, 簇链和文件大小算出.
在没有 I/O 错误, 用户内存可访问, 且写入范围在文件之内时, 两个调用一定成功.
`pwrite` 单独保证: 旧内容保留, 旧末尾之后的空隙读作零. `pread` 单独保证: 返回的恰好是文件中的那一段, 在文件末尾截断.

与 `spec.rs` 文字上的差别只有一处: "其他文件" 的量词写明了 `0 <= g < files().len()`. 另外多证了 `pwrite` 不改变 `healthy()`, 以及 `save_and_load` 保持 `wf`.

## 分层

```
save_and_load                       写入后读回
  pwrite / pread                    文件是字节序列: files(), splice, slice
    lemma_others                    其他文件: 簇不相交 => 不变量和内容不变
    write_direct_at / read_direct_at  safe (grown + wf + foreign_kept), content == splice / slice
      zero_range (新增), resize     空隙清零; 簇链 s 变为 s2, 新簇原来空闲
      lemma_block, lemma_inj        文件的第 j 块 <-> 设备的一块, 不同的 (簇, 偏移) 对应不同的位置
      lemma_cursor_*                循环中的 (簇, 偏移) 始终指向第 j 块
        walk, extend_clusters       base.rs 的 FAT/分配层
```

下层的改动 (+42/-4 行, 代码未改):
- `extend_clusters` 及其内部函数: 增加 `kept` (出错时, 已用的簇也仍为已用); 出错时 `repr` 对空链也成立.
- `read_meta_at`, `read_next_fat`, `new`, `walk`, `walk_to_cluster_at_offset`: 增加 "没有 I/O 错误且链足够长时必定成功"; 后者还说明 `flags` 不变.

## 前提

`Volume.wf` 中:
- G1 簇大小是 4096 的倍数. 簇更小的卷不在定理范围之内.
- G2 簇堆的起点按 4096 对齐.
- G3 `DataOwn` 恰好覆盖簇堆.
- G4 第一个 FAT 在元数据缓存的范围之内 (`fat_cached`, 沿用 base.rs).
- F1 文件都是普通文件, 不是目录.
- F2 `size <= size_allocated`, 簇数 = `size_allocated` 除以簇大小, 向上取整.
- F3 不同文件的簇不相交, 且都在位图中标为已用.

文件大小不要求对齐. `wf` 可满足: `make_volume` 构造了含两个空文件的卷, `sat_volume` 再写入两个文件并核对内容. 设备, `DataOwn`, 文件缓存和位图作为参数给出, 所以没有为此增加可信项.

不在定理之内: 并发 (inode 锁被去掉), 与带缓存的读写混用, 崩溃与重新挂载 (大小和簇链取自内存中的 inode, 没有写回目录项的模型), 出错后空闲簇的泄漏.

## 可信项

- base.rs 原有的环境: 元数据缓存, LRU, `Weak`, 设备, 用户缓冲区, `FileCache` (不改变数据区), 位图写回 (`write_to_disk`, 不影响 FAT, 也没有模型说明它写数据区).
- 新增一项: `VmWriter::copy_from_block_limited`, 即 `limit(n)` 之后再复制. 原有的 `copy_from_block` 总是复制整块, 无法只返回文件末尾的部分, FIX 3 必须用到它.

## 缺陷

输入都用 `defects.py` (原始代码的可执行模型, 不是内核本身) 运行核对过. 卷: 扇区 512, 簇 4096, FAT 在 65536, 簇堆在 131072. 第 2 至 6 项在模型中先改正了第 1 项的地址.

| FIX | 缺陷 | 输入与结果 | 违反的条款 |
|---|---|---|---|
| 1 | 物理地址算成 `cluster_id * cluster_size`, 没有减 2, 也没有加簇堆的起点 | 写簇 16: 写到设备偏移 65536, 即 FAT | `write_block` 的前提 (数据区之内); `pread` 返回文件内容 |
| 2 | 每写完或读完一个簇就向后走一步, 最后一个簇之后也走 | FAT 链文件, 1 簇, 4096 字节: `pread(0, 4096)` 和 `pwrite(0, 4096)` 都返回 EIO | 不应有的错误 |
| 3 | 读取范围向下取整到扇区, 块数再向下取整 | 1000 字节的文件, `pread(0, 4096)`: 返回 512, 实际复制 0 字节 | `pread` 的内容和长度 |
| 4 | 在文件末尾读时仍然遍历簇链 | FAT 链文件, 4096 字节, `pread(4096, 4096)`: 返回 EIO, 应为 0 | 不应有的错误 |
| 5 | 旧末尾之后的空隙没有清零 | 空文件, `pwrite(4096, 4096)`: 前 4096 字节是簇中的旧数据 (信息泄漏) | `splice` 的零 |
| 6 | 新的簇数用 `as u32` 截断 | 1 簇的文件, `pwrite(2^44, 4096)` 返回 EINVAL, 但 `size_allocated` 变为 2^44+4096; 再 `pwrite(4096, 4096)` 改写了相邻文件的簇 | `wf`; 其他文件不变 |

逐个撤销 FIX, 每次都被拒绝. 错误与 FIX 的对应关系 (`original.rs`, 逐行见 `mutants/result.txt`):
- FIX 6: `resize` 的后置条件 (`wf`).
- FIX 1: `physical_bid` 溢出, `write_block` / `read_block` 的前提, `phys` 断言.
- FIX 2: 循环末尾的 `cursor`, "不应有的错误" 后置条件.
- FIX 3: `slice` 断言和 `r is Ok` 后置条件.
- FIX 5: `splice` 断言.
- FIX 4: 单独撤销时, 失败的只是我写的循环不变量 `0 < read_len`, 不足以说明代码有错. 因此另有已验证的 `probe-walk-past-end`: 在以 EOF 结尾的 FAT 链上, 走过最后一个簇必定出错 (对第 2, 4 项都适用).

读代码时还注意到: `resize` 缩小文件而簇数不变时, 不更新 `size`. 直接写不会走到这里, 定理没有涉及, 也没有修改.

## 变异

17 个单行变异全部被拒绝. 4 个 `assert(false)` 探针 (读, 写, 顶层函数, 可满足性示例的末尾) 也全部被拒绝, 说明这些位置的假设不矛盾. 运行 `python mutants/run.py` 重现.

## 行数 (不计空行和注释)

| | 行 |
|---|---|
| 被测代码 | 159 (原始 109, 含新增的 `zero_range`) |
| 规范 | 113 (应用层, `wf`, 层间谓词, 含 `save_and_load` 函数体) + 36 (内核函数契约) |
| 证明 | 257 (引理) + 163 (代码中的不变量和断言) + 37 (可满足性) |
| 新增可信项 | 13 |
| 下层改动 | +42/-4 |

## 时间 (2026-12-27)

- 15:22:55 开始.
- 15:25:54 记下首批缺陷. 它们是对照目标读代码时发现的, 早于第一次运行验证器; 后来由验证器的拒绝和 `defects.py` 确认.
- 15:29:36 直接 I/O 部分第一次完整运行, 剩 3 个错误, 都是地址计算的溢出上界.
- 15:30:12 顶层定理和可满足性示例通过.
- 15:37 变异, 撤销 FIX 和最终重跑完成.

环境: Verus 0.2026.12.20.7c69201.
