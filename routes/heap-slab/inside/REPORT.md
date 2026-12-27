# 在 vostd 内验证 OSTD 堆的 slab 分配器

对象: asterinas `2912c5390` 的 `mm/heap/{slot_list,slab,slot}.rs`. 基线: vostd `d31b644c7`. 改动见 `inside.patch`, 变异结果见 `mutants.txt`.

## 结果

整个 `ostd` crate: **2416 verified, 0 errors** (最后一次运行 56 s). H1 到 H6 都已证明, 其中 H6 需要一个大小上限 (见缺陷 2).

| 编号 | 状态 | 证明的内容 |
|---|---|---|
| H1 | 完成 | `push` 收下槽的全部权限, `pop` 交出表头的槽和它的 `SLOT_SIZE` 字节权限. 表内容是指针序列, 后进先出. 读写都通过 `PointsTo<usize>` |
| H2 | 完成 | 第 `i` 个槽的地址是 `page + i * SLOT_SIZE`, 共 `PAGE_SIZE / SLOT_SIZE` 个, `nr_allocated == 0`. 循环终止 |
| H3 | 完成 | `Ok` 当且仅当有空闲槽. 槽在本页内, 且不再出现在空闲表里. `Err` 时状态不变. 计数不溢出 |
| H4 | 完成 | `Ok` 当且仅当地址在本页内. `Err` 时状态不变. 计数不下溢是证出来的 (权限互斥加上抽屉原理), 不是前置条件 |
| H5 | 完成 | `SlabMeta::inv_at(page)`: 空闲槽数 + `nr_allocated` == 容量, 且空闲槽都在本页内 |
| H6 | 完成, 有上限 | `size % PAGE_SIZE == 0` 且 `size <= isize::MAX - 4095` 时不 panic. 权限覆盖 `size` 字节. 归还的区间与分配时相同 |

客户端 (`heap/test.rs`, 没有 assume): 建一个 1024 字节的 slab, 分配全部 4 个槽, 证明满了之后返回 `Err`, 同时持有 4 份权限并写满每个槽, 乱序归还, 再分配, 最后释放 slab. 另有大槽的分配与释放.

## 缺陷

1. **安全代码可以造成 use-after-free.** `UniqueFrame::meta_mut`, `Link::deref_mut` 和 `SlabMeta::alloc` 都是公开的安全函数. 具体输入: 建两个空的 `Slab<1024>` A 和 B, 执行 `mem::swap(a.meta_mut(), b.meta_mut())`, 释放 B, 再从 A 分配. B 的元数据里 `nr_allocated == 0`, 所以 `on_drop` 不 panic. A 分出的槽在已释放的 B 页里. `metadata_swap_allocates_from_released_frame` 在 Verus 里证明了这个过程. 没有在真实内核里运行过. 因此 `slab_inv` 是前置条件, 而安全代码能破坏它.
2. **`alloc_large` 的 panic 条件写漏了.** `size = 1 << 63` 是整页倍数, 但 `alloc_segment_with` 里的 `Layout::from_size_align(..).unwrap()` 会 panic. 文档只说 "size 不是整页倍数时 panic". 这是读代码得出的, 没有运行过. 前置条件里写明了上限.

`dealloc` 还有一个前置条件: 地址在本页内的槽必须是 `SlabSlot(SLOT_SIZE)`. 这是 `push` 文档中的 panic 条件, 违反时 panic, 不是未定义行为.

## 可信项

本次新增 (都是 `external_body`, 代码里标了 TRUSTED):

- `FrameAllocOptions::alloc_segment_with` (`frame/allocator.rs:152`). vostd 里原来整个被注释掉. 函数体要调用全局页帧分配器, 它是 `extern` 静态量, vostd 没有模型.
- `SlabMeta::from_borrowed` 和 `from_borrowed_mut` (`heap/slab.rs:126`, `132`). 元数据的存储类型不能带常量参数 `SLOT_SIZE`, 需要引用转换. vostd 的 `Link` 也是这样处理的.

本次加强的已有可信契约: `alloc_frame_with` (`frame/allocator.rs:91`) 现在还交出整页内容的独占权限 `FrameContentPerm`. vostd 的页帧层原来没有页内容的权限.

依赖的已有可信项:

- `Link::from_borrowed`, `from_borrowed_mut` (`specs/mm/frame/linked_list/linked_list_owners.rs:124`, `129`): 每次 `meta_mut` 都用到
- `MetaSlot::addr_of` (`frame/meta.rs:354`): `start_paddr` 用到
- `MetaSlot::drop_meta_in_place` (`frame/meta.rs:858`) 和 `acquire_fence` (`frame/mod.rs:104`): 释放时用到
- vstd 的裸指针, `NonNull`, 原子操作和布局公理; vstd_extra 的 `is_null` 和 `NonNull` 规约

另外, 6 个 `Send`/`Sync` 实现标为 `external`, `AllocError` 有一个外部类型声明. `frame/` 里的 5 处 `assume` (`mod.rs:164`, `165`, `segment.rs:936`, `967`, `test.rs:43`) 不在用到的函数里. 这份清单是读代码和 grep 得到的, 不是工具算出的依赖闭包.

页帧层的两个缺口:

- **释放页帧时不要求交回内容权限.** 反复分配, 释放并保留权限, 原则上可以得到同一页的两份权限. 缺陷 1 的证明里, 页已是 `UNUSED`, 而槽的权限仍然有效.
- **`drop_meta_in_place` 不要求 `on_drop_pre`.** 还有槽没归还时调用 `slab.drop()` 也能通过验证 (临时试过, 7 verified, 0 errors), 真实代码会 panic.

## `mm/heap` 以外的改动

| 文件 | 改动 |
|---|---|
| `mm/mod.rs` | 启用 `heap` |
| `specs/mm/frame/content.rs` (新) | `FrameContentPerm` |
| `frame/allocator.rs` | 见上 |
| `frame/segment.rs` | `from_raw` 的后置条件加上 `raw_perms` 不变; 加引理 `lemma_size`. 都已证明 |
| `linked_list_owners.rs` | `MetaSlotSmall` 加 `Slab`; `StoredLink` 的 `Option<Vaddr>` 改成地址加布尔标志. 把标志各改成 8 字节后, `MetaSlot` 的 64 字节检查失败, 可见空间很紧 |
| `meta_owners.rs` | `MetaSlotStorage` 加 `LargeAlloc` |
| `frame/test.rs` | 宏接收新的返回值 |

别处的证明都不用改, 整个 crate 重新验证通过.

## 可执行代码的改动

每处都有注释. 主要有: `step_by` 改成 `while`; 内联 `const` 断言改成前置条件 `valid_slot_size`; `cast().read()/write()` 改成 vstd 的带权限版本; `try_into().unwrap()` 改成 `try_from_shared` 加 `match`; `meta_mut().free_list` 改成 `meta_mut().meta.free_list`; `drop(..)` 改成显式方法; `abort()` 改成不可达的 `panic!`. 沿用 vostd 的 `start_paddr()` 和返回 `()` 的 `zeroed`. `crate::error!` 可以直接用. `mod.rs` 的全局分配器仍在注释里.

## 变异

22 个, 20 个被拒绝, 2 个存活:

- 17, `on_drop` 只在计数为 1 时 panic: 规约没有说何时 panic.
- 22, `alloc_large` 改成清零: 与 H6 无关的等价改动.

第 2 个是被类型推断拒绝的, 补了类型后 (2b) 被证明拒绝.

## 行数 (`cargo dv count`)

| 文件 | 规约 | 证明 | 可执行 | 可信 |
|---|---|---|---|---|
| `slot_list.rs` | 76 | 121 | 48 | 0 |
| `slot.rs` | 137 | 112 | 86 | 0 |
| `slab.rs` | 197 | 274 | 88 | 8 |
| `test.rs` | 39 | 100 | 63 | 0 |

工具另把 253 行记为 unaccounted, 18 行记为证明兼可执行. `heap` 以外的 diff 共 108 个增删行 (不含新文件 `content.rs`).

## 时间线 (2026-12-27)

| 时刻 | 事件 |
|---|---|
| 16:12:41 | 开始, 读代码 |
| 16:21 | 第一次运行 |
| 16:27:46 | H1 |
| 16:28:29 | H2 到 H5 |
| 16:29:41 | H6 |
| 16:32:10 | 客户端和缺陷 1 的证明 |
| 16:33:31 | 整个 crate 通过 |
| 16:34 到 16:42 | 变异 |
| 16:43:53 | 整个 crate 最后一次通过 |

到客户端通过为止, 等待验证约 8 分钟 (约 25 次, 单模块多为 20 到 30 s). 整个 crate 两次共约 2 分钟, 变异和补充试验约 8 分钟.

花时间的地方: 页内容权限和元数据空间的设计, `Tracked` 返回值的宏写法, 带私有字段的类型在模块外不透明. 证明本身没有长时间卡住.

## 没有证明的

- `mod.rs` 的全局分配器, `Send`/`Sync`, 并发, 别名规则 (规约不要求)
- 释放 slab 时所有槽都已归还 (见页帧层的缺口)
- `alloc_large` 在 `size > isize::MAX - 4095` 时的行为
