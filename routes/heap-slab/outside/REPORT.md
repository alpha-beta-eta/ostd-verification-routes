# OSTD 堆 slab 分配器: 独立 Verus 验证 (不使用 vostd)

代码 asterinas `2912c5390`, Verus 0.2026.12.20.7c69201, x86_64. 结果: `proof.rs` **87 verified, 0 errors**, 5.6 s, 没有 `assume`/`admit`.
重跑: `bash v.sh proof.rs`; 变异: 在本目录的 WSL 中 `python3 mutants/run.py`.

## H1 至 H6

| 编号 | 结果 | 说明 |
|---|---|---|
| H1 | 完成 | `push` 收下槽的权限, 前 8 字节存 next; `pop` 交回 `SLOT_SIZE` 字节的完整权限; 内容按 LIFO 变化; 空表返回 `None` 且状态不变 |
| H2 | 完成 | 第 i 个槽的地址恰为 `页首 + i * SLOT_SIZE`, 共 `4096 / SLOT_SIZE` 个; 循环终止. 四个 `const assert` 写成前提. 页帧分配内部不 panic 是可信的 |
| H3 | 完成 | 有空闲槽时必为 `Ok`; 槽在 slab 记录的页内, 原先不在已分出集合中; 计数加 1 不溢出 |
| H4 | 完成 | 不在本页的槽 (任意大小或类型) 返回 `Err`, 状态不变; 本页的槽必是本 slab 分出的, 由权限推出, 不是前提; 计数不下溢 |
| H5 | 完成 | 是 `SlabMeta::wf` 的一条, 上述函数都保持它 |
| H6 | **有保留** | 只在 `size < 2^63` 时成立, 见缺陷 2. 归还的区间与 `into_raw` 忘掉的区间相同 |

额外证明了 `drop_slab`: `nr_allocated == 0` 时, 空闲槽的权限恰好拼回整页, 可以安全还给页帧分配器.
客户程序 `client_all_slots` 对任意合法 `SLOT_SIZE` 通过: 分完, 再分失败, 两两不重叠, 写入, 全部归还, 再分配, 释放整页.

## 缺陷

1. **安全代码能破坏 slab, 导致 use-after-free** (上游已知, asterinas#4252; 我在开工前读的 `docs/unsafe-verus.md` 中见过, 不算独立发现).
   `UniqueFrame::meta_mut` 是公开的安全函数. 对两个空 slab `a`, `b` 执行 `mem::swap(&mut **a.meta_mut(), &mut **b.meta_mut())`, 再从 `a` 分配, 得到的槽在 `b` 的页里, 而 `b.nr_allocated == 0`, 所以 drop `b` 不会 panic, 页被释放, 槽仍在使用.
   `defect_swap` 证明了 drop 之前的状态; 没有在真实内核上运行.
   因此 `Slab::dealloc` 和 drop 的前提 `slab_wf` (元数据属于自己这一页) **不能由安全 API 保证**, H4 以它为条件.
2. **`HeapSlot::alloc_large(1 << 63)` 会 panic**. 它是整页倍数, 文档说只有非整页倍数才 panic, 分配失败则返回错误. 原因是 `frame/allocator.rs:90` 对 `Layout::from_size_align(..)` 直接 `unwrap`. 所有 `>= 2^63` 的整页倍数都一样.
   读源码可知 OSDK 默认分配器能走到这里: `Layout { size: isize::MAX, align: 1 }` 向上取整恰为 `2^63`. 这是 panic, 不是 UB.
   在本机用标准库确认了 `from_size_align(1 << 63, 4096)` 是 `Err`; 没有在内核中触发. 没有查上游是否已知.

## 可信项

全部在 `proof.rs` 第 1 节. 三个堆文件中没有可信项. "有依据" 指我读过源码, 这些代码本身没有被我验证.

| 项 | 来源 | 依据 |
|---|---|---|
| `alloc_frame_with` | `frame/allocator.rs:54-68` | 有依据. 独占性来自 `from_unused` 对元数据的检查; 分配器给错地址时真实代码会 panic, 规约没有写 |
| `alloc_segment_with` | `frame/allocator.rs:79-105` | 同上; 前提就是缺陷 2 |
| `Frame::try_into` | `frame/unique.rs:189-205` | 有依据, 引用计数为 1 时成功 |
| `Segment::into_raw`, `from_raw`, `drop`, 凭证 `Forgotten` | `frame/segment.rs:224, 144, 52` | 有依据, 前提照抄 Safety 注释 |
| `free_unique_frame` | `frame/unique.rs:161-168` | 有依据 |
| 页的范围在线性映射内 (`good_range`) | `kspace/mod.rs:141, 243-262`, `segment.rs:107` | 部分. 映射覆盖到 `max_paddr`, 但没找到 `max_paddr` 不超过线性映射区的检查 |
| 线性映射只有一个 provenance, 且已 expose | `kspace/mod.rs:141` | 建模选择, Rust 没有规定 |
| 每页一个 ghost 表 `page_id` | 无对应代码 | 建模选择, 表达 "一页同时只有一个主人" |
| vstd 的裸指针, `NonNull`, `mem::swap` 规约 | vstd | Verus 自带 |

`UniqueFrame`, `Link`, `paddr_to_vaddr` 是函数体经过检查的模型: 元数据直接放在结构体里, 真实代码放在 `MetaSlot` 中.

## 对代码的改动

改动处都标了 `CHANGED`. 主要有: `step_by` 改成 `while`; 整数转指针用 exposed provenance; `is_null` 改成比较地址; `Range::contains`, `map_or`, `?`, `unwrap` 展开; `Link` 的 `Deref` 写成字段访问; 断言改成静态证明; 去掉日志; 加 ghost 字段.
`push`, `alloc_large`, `dealloc_large` 文档写明的 panic 条件写成前提.

## 变异

27 个改动全部被发现, 无存活. 另有 5 处 `assert(false)` 探针全部失败, 没有发现前提矛盾. 结果在 `mutants/result.txt`.

## 规模与时间

原代码三个文件 381 行 (含注释). `proof.rs` 非空非注释约 1,195 行, 按脚本粗分: 堆代码 (第 3 至 5 节) 可执行 177, 规约 163, 证明 403; 可信部分 110; 公共引理 193; 客户与缺陷 136.

2026-12-27, 从 16:07:48 开始. 首次运行 Verus 16:15:40.

| 时间 | 进展 |
|---|---|
| 16:16:38 | H1, H6 通过 |
| 16:17:17 | H3 通过 |
| 16:18:31 | H4 稳定通过 (16:17:17 过了一次, 之后又超限) |
| 16:19:10 | H2 稳定通过, H5 随之齐全 |
| 16:20:39 | 全文件通过, 含 `drop_slab` |
| 16:21:30 | 客户程序和缺陷见证通过 |
| 16:22:55 | 变异跑完 |

卡住的地方都是求解器超限: 取模与乘法 (改成 opaque 谓词 `aligned`, `slot_at`), 以及链表不变量 `r[i]` 引出 `r[i-1]` 的触发循环 (改用 `linked(r, i)`).

## 没有证明的

- 别名规则, 并发, `Send`/`Sync`, `mod.rs` 的全局分配器.
- 页帧分配, 元数据和页表代码本身.
- `on_drop` panic 之后的展开过程.
- 验证的是改写后的副本, 与原文件的对应靠人工对照.
