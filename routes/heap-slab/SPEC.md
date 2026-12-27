# OSTD 堆的 slab 分配器：两边共用的规约（实验前写定，不得削弱）

代码：asterinas `2912c5390` 的 `ostd/src/mm/heap/{slot_list,slab,slot}.rs`（`src/` 中有副本）。

一句话：**从一个 slab 分到的每个槽都在这个 slab 里，对齐，彼此不重叠，在归还之前不会再分给别人；分配器自己从不访问已经分出去的内存。**

| 编号 | 函数 | 要证明的 |
|---|---|---|
| H1 | `SlabSlotList::push`、`pop` | 每次裸指针读写都有有效、对齐、已初始化（读时）的内存权限。`push` 收下槽的内存权限，`pop` 交出表头的槽和它的完整权限（`SLOT_SIZE` 字节）；表的内容按后进先出变化；空表 `pop` 返回 `None` |
| H2 | `Slab::new` | 成功时表里恰好有 `PAGE_SIZE / SLOT_SIZE` 个槽，覆盖整页，互不重叠，按 `SLOT_SIZE` 对齐，`nr_allocated == 0`；循环终止，不 panic |
| H3 | `SlabMeta::alloc` | 有空闲槽时返回 `Ok`，槽在本 slab 内，与所有已分出的槽不重叠，`nr_allocated` 加 1 不溢出；没有空闲槽时返回 `Err`，状态不变 |
| H4 | `Slab::dealloc` | 不属于本 slab 的槽返回 `Err`，状态不变；本 slab 分出的槽归还后可以再分配，`nr_allocated` 减 1 不下溢 |
| H5 | 不变量 | 空闲槽数 + `nr_allocated` == 容量，H2 至 H4 都保持它 |
| H6 | `HeapSlot::alloc_large`、`dealloc_large` | 大小是整页倍数时不 panic；分出的权限覆盖 `size` 字节；归还时用的物理区间与分配时相同 |

不要求：`Send`/`Sync` 是否正确、并发、别名规则（Verus 不能表达）、`mod.rs` 里的全局分配器。

**可信项**另外单列：页帧分配、线性映射、`UniqueFrame` 与 `Segment` 的规约，来自哪里，有没有被证明过。
