# unsafe-verus 定向验证报告：`ostd/src/mm/heap`

## 0. 调用与配置

```text
$unsafe-verus target=ostd/src/mm/heap \
  verus_path=/root/routes/verus-7c69201/verus-x86-linux/verus \
  kverus_path=/mnt/d/unsafe-verus/third_party/KVerus
```

- 被验证仓库：Asterinas `/root/routes/asterinas`，提交 `2912c5390`，未修改。
- 范围：`ostd/src/mm/heap/{mod.rs,slab.rs,slot.rs,slot_list.rs}`，以及向上
  回溯到的调用者（OSTD 宏 `ostd-macros/src/lib.rs` 中的
  `global_heap_allocator`、`global_heap_allocator_slot_map`，树内唯一使用者
  `osdk/deps/heap-allocator`，`kernel/core/src/vm/mod.rs` 中的注册点），
  向下只纳入与条件有关的 `Segment::from_raw`、`Frame::from_raw`/`drop`、
  `UniqueFrame`、`paddr_to_vaddr`、`FrameAllocOptions::alloc_segment_with`。
- 配置：x86-64，非 `ktest` 构建（默认 panic 处理函数直接 `abort()`，见
  `ostd/src/panic.rs`）；release 语义（`debug_assert!` 不生效）。`ktest`
  配置下 OSTD 使用 `unwinding` 的 `begin_panic`/`catch_unwind`，该配置下与
  栈展开有关的条款列为尚未验证。
- Verus：`0.2026.12.20.7c69201`（技能调优用的是 `966418d`，即本版加 3 个
  未合并提交）。本次未观察到与版本差异直接相关的问题；本版要求在 `ensures`
  中对 `&mut self` 写 `final(self)`，且 vstd 未给 `<*mut T>::is_null`
  提供规格（见第 6 节）。
- 验证方式：无法让 Verus 直接检查整个 OSTD crate（依赖帧分配器、元数据、宏
  等，且本机不允许整体 cargo 构建），因此在
  `/root/routes/unsafe-verus-trial/heap_model.rs` 中对四个文件做了**抽取模型**：
  可执行代码按原样转写，每处改动按 KVerus `exec-code-preservation` 规则用
  `Origin Rust:` 注释保留原文；OSTD 帧子系统、线性映射、`GlobalAlloc` 调用者
  换成标注 `[TRUSTED-*]` 的受信契约（第 5 节）。**所有“Verus 已验证”均指
  该抽取模型上的命题，不是对原始源码的直接验证。**

权限建模：空闲 slab slot 由 vstd `PointsTo<usize>`（slot 首个机器字，堆代码
只读写这 8 字节）表示；large slot 由不透明令牌 `LargeSegToken`（“一个已被
遗忘的 `Segment<LargeAllocFrameMeta>`，物理范围 start..end”）表示。
`HeapSlot` 带 `#[verifier::type_invariant]`，内容即 `HeapSlot::new` 的
Safety 条款（`slot_ok`），因此模型内每个构造点都必须证明该条款。

## 1. 结论摘要

| 编号 | 结论 |
| --- | --- |
| **F1** | **契约违例，可由 safe 代码触发。** `AllocDispatch::alloc`（mod.rs:111）只比较 `required_slot.size()` 与 `slot.size()`，不比较 `SlotInfo` 的种类；`AllocDispatch::dealloc`（mod.rs:139）却用 slot map 给出的种类重建 `HeapSlot`。`HeapSlot::dealloc_large` 的 SAFETY（slot.rs:125）依赖“`LargeSlot` ⇒ 来自 `alloc_large` 的已遗忘 segment”。Verus 在 mod.rs:139 处无法证明 `HeapSlot::new` 的前提，见证引理确认反例存在；改为比较完整 `SlotInfo` 后通过。 |
| F2 | `GlobalAlloc` 不得展开（unwind）。源码 mod.rs:98 自带 TODO；默认配置 panic 即 abort，`ktest` 配置未验证。 |
| 其余 | slot_list 的 4 处 unsafe 操作、slab.rs 的 2 处 unsafe 操作、`nr_allocated` 不溢出/不下溢、空闲链表只含本 slab 的 slot 等，在抽取模型上 Verus 已验证（依赖第 5 节受信契约）。 |

## 2. 操作与 Safety 条款登记表

类别缩写：**V** = Verus 已验证（抽取模型），**S** = 仅核查源码，
**T** = 依赖受信契约，**U** = 尚未验证 / 验证失败。一条记录可以同时依赖 T。

### 2.1 mod.rs

| ID | 位置 | 操作 / 条款 | UB 规则或契约出处 | 责任方 | 类别 | 规格 / 证据 |
| --- | --- | --- | --- | --- | --- | --- |
| M1 | mod.rs:66-67 | 读 `unsafe extern` 静态量 `__GLOBAL_HEAP_ALLOCATOR_REF`；SAFETY：“This up-call is redirected safely to Rust code by OSDK.” | 链接期符号须存在、类型一致、已初始化（`undefined.invalid`、`undefined.validity.reference-box`）；不可变静态无数据竞争 | 宏 `global_heap_allocator`（ostd-macros lib.rs:206-221） | S + T | 宏生成 `#[unsafe(no_mangle)] static __GLOBAL_HEAP_ALLOCATOR_REF: &'static dyn GlobalHeapAllocator = &#static_name;`，类型与声明一致；绕开宏自定义同名符号需要 `unsafe(no_mangle)`，责任转移给该 unsafe 属性的使用者。重复或缺失定义为链接错误。 |
| M2 | mod.rs:77-78 | 调用 `unsafe extern "Rust" fn __global_heap_slot_info_from_layout` | 调用端与被调者签名/ABI 一致（`undefined.call`） | 宏 `global_heap_allocator_slot_map`（lib.rs:240-264） | S + T | 宏生成同名 `const extern "Rust" fn (Layout) -> Option<SlotInfo>`，签名一致。 |
| M3 | mod.rs:70-73 | 文档：slot map 必须幂等（同一 `Layout` 返回同一结果） | dealloc 的 SAFETY 依赖此条 | 用户；宏用 `assert!(constness)` 强制 `const fn` | T | 模型：`slot_size_from_layout` 为 external_body，`ensures r == slot_map(layout)`（`slot_map` 为未解释函数）。`const fn` 的确定性视为受信。 |
| M4a | mod.rs:100 | `unsafe impl GlobalAlloc`：分配器不得展开 | std `GlobalAlloc` Safety：“It's undefined behavior if global allocators unwind”；`undefined.call` | OSTD + 用户分配器 | **U** | 用户 `GlobalHeapAllocator` 可能 panic（树内例如 `RefCell::borrow_mut`、`unwrap`、`expect`、`SlabMeta::on_drop` 的 `panic!`）。默认配置 panic→`abort()`，不展开（S）；`ktest` 配置下 panic 走 `unwinding::begin_panic`，未验证。源码 mod.rs:98 有对应 TODO。 |
| M4b | mod.rs:101-125 | `GlobalAlloc::alloc` 返回块须“fit” layout：对齐到 `layout.align()`，大小 ≥ `layout.size()` | std `GlobalAlloc::alloc` 文档 | `AllocDispatch::alloc` 的运行时检查 | **V** | `dispatch_alloc` 的 `ensures`：非空返回值满足 `block_ok_original`（含 `ptr % align == 0`、`size >= layout.size`、`slot_ok`）。Verus 通过。变异 M3（去掉对齐检查）后后置条件失败。 |
| M4c | mod.rs:101-125 | 返回块在 `dealloc` 前保持有效且不被重复分配 | std `GlobalAlloc` 文档 | `HeapSlot` 线性所有权 | V（首 8 字节）/ S（其余字节） | 模型中块所有权以 `PointsTo`/`LargeSegToken` 交给调用者，非 Copy，无法重复交出。slot 其余字节的有效性：slab slot 满足 `addr % S == 0` 且位于帧内、帧基址 `% S == 0`，故 `[addr, addr+S)` 落在同一帧内（源码核查，未写成 Verus 命题）；large slot 即整个 segment。 |
| M5 | mod.rs:136-139 | `HeapSlot::new(NonNull::new_unchecked(ptr), required_slot)`；SAFETY：“The validity of the pointer is guaranteed by the caller. The size must match … since we require `slot_size_from_layout` to be idempotent.” | `HeapSlot::new` Safety S1/S2（见 H1） | `AllocDispatch::alloc` 的检查 + `GlobalAlloc::dealloc` 调用者 | **U（验证失败，有反例）** | 见 F1。`dispatch_dealloc` 在 `HeapSlot::new` 前提处失败；`witness_kind_mismatch` 通过；`dispatch_alloc_fixed` + `dispatch_dealloc_fixed` 通过。 |
| M6 | mod.rs:139 | `NonNull::new_unchecked(ptr)` 要求非空 | `NonNull::new_unchecked` Safety；`undefined.validity.valid-range` | `GlobalAlloc::dealloc` 调用者（`ptr` 由 `alloc` 返回） | V + T | vstd 规格要求非空；由 `block_ok_original` 中 `slot_ok` 的 `addr != 0` 推出。调用者契约本身为受信（T-GA）。 |
| M7 | mod.rs:38-51 | `GlobalHeapAllocator` 文档：返回 slot 须满足 layout 且大小与 slot map 一致；每次 dealloc 对应一次 alloc | safe trait 文档，非 Safety 条款 | 用户 | S | trait 是 safe 的，OSTD 不能依赖它；`alloc` 一侧由运行时检查兜底（M4b），但**种类**未检查（F1）。 |

### 2.2 slot.rs

| ID | 位置 | 操作 / 条款 | 出处 | 责任方 | 类别 | 规格 / 证据 |
| --- | --- | --- | --- | --- | --- | --- |
| H1 | slot.rs:66-73 | `unsafe fn HeapSlot::new` Safety：S1 指针须是 Slab 或 Segment 中的空闲 slot；S2 size 须与 slab/segment 的 slot 大小一致 | Rustdoc `# Safety` | 调用者 | 规格已写 | `requires slot_ok(addr, info, perm)`。精确化：`info` 的种类须与来源一致（slab ↔ `PointsTo`，segment ↔ `LargeSegToken`，且 `seg.end - seg.start == size`）。条款原文没有明说“种类”，但 H4 的 SAFETY 依赖它，故按条款意图写入。三个调用点见 L5、B2、M5。 |
| H2 | slot.rs:18-19 | 文档保证：slab slot 地址对齐到其 size；segment slot 对齐到 `PAGE_SIZE` | `HeapSlot` 文档 | 构造者 | V + T | 写入 `slot_ok`（type invariant）；所有构造点证明：`Slab::new`（V）、`alloc_large`（由 T-FRAME 的页对齐 paddr 推出）、`pop`（V）。 |
| H3 | slot.rs:79-104 | `alloc_large`：`size % PAGE_SIZE == 0`（否则 panic）；`nframes == 0` 时 `alloc_segment_with` 返回 `Err`（allocator.rs:87） | — | 本函数 | V + T | 模型证明构造的 `HeapSlot` 满足 `slot_ok`（含 `start < end`，即 `Segment::from_raw` 的非空条件）。 |
| H4 | slot.rs:113-127 | `dealloc_large`：`Segment::<LargeAllocFrameMeta>::from_raw(range)`；SAFETY：“The segment was once forgotten when allocated.” | `Segment::from_raw` Safety（segment.rs:134-143）：range 须是类型 `M` 的已遗忘 Segment，且非空 | `HeapSlot` 不变量 | V（在不变量成立的前提下）/ **可被 F1 破坏** | 模型：`segment_from_raw_and_drop` 要求令牌范围与 `start..end` 相同。`dealloc_large` 从 type invariant 取得令牌，Verus 通过。但不变量可在 mod.rs:139 处被违反（F1），此时该 SAFETY 不成立。 |
| H5 | slot.rs:157 | `impl_frame_meta_for!(LargeAllocFrameMeta)` 生成 `unsafe impl AnyFrameMeta`；SAFETY：“`on_drop` won't read the page.” | `AnyFrameMeta` Safety（meta.rs:145-148） | 宏 | S | 默认 `on_drop` 不读页。 |

### 2.3 slot_list.rs

| ID | 位置 | 操作 / 条款 | 出处 | 类别 | 规格 / 证据 |
| --- | --- | --- | --- | --- | --- |
| L0 | slot_list.rs:19-24 | `unsafe impl Sync/Send for SlabSlotList`；SAFETY：对 `head` 所指数据的访问都需要 `&mut SlabSlotList`；`HeapSlot` 留在链表中期间不会被再次分配 | `undefined.race` | S | 逐个核查：`push`/`pop` 取 `&mut self`；`&self` 可达的只有派生的 `Debug`（只打印指针值，不解引用）。“不会被再次分配”在模型中由权限移交表达：slot 的 `PointsTo` 存在链表的 tracked map 中，外部不再持有。Verus 不能表达 `Send`/`Sync`（第 6 节）。 |
| L1 | slot_list.rs:58-59 | `push`：`NonNull::new_unchecked(slot_ptr)`；SAFETY：“A pointer to a slot must not be NULL;” | `NonNull` Safety | **V** | 由 `HeapSlot` type invariant 的 `addr != 0` 推出。 |
| L2 | slot_list.rs:61-67 | `push`：`slot_ptr.cast::<usize>().write(..)`；SAFETY：“A heap slot must be free so the pointer to the slot can be written to. The slot size is at least the size of a pointer.” | `undefined.pointer-access`、`undefined.misaligned.load-store`、`undefined.dangling` | **V** + T | `ptr_mut_write` 需要地址与来源（provenance）都匹配的 `PointsTo<usize>`，来自 slot 的权限；`SLOT_SIZE >= 8` 为 `wf()` 的合取项（对应 `const { assert! }`）。对齐：vstd 公理 `PointsTo::is_aligned`；在 `Slab::new` 中对齐另由算术独立证明（B2）。 |
| L3 | slot_list.rs:76-78 | `pop`：`original_head.as_ptr().cast::<usize>().read()`；SAFETY：“The head is a valid pointer to a free slot. The slot contains a pointer to the next slot.” | `undefined.pointer-access`、`undefined.validity.scalar`（须已初始化） | **V** | `wf()` 要求每个表中 slot 的 `PointsTo` `is_init()` 且值为下一 slot 地址（末尾为 0）；`push` 维持该不变量。 |
| L4 | slot_list.rs:78, 83-84 | `usize as *mut u8`，再 `NonNull::new_unchecked(next)`；SAFETY：“We already verified that the next slot is not NULL.” | `NonNull` Safety；来源（provenance）：`ptr as usize` 暴露来源，`usize as ptr` 等价于 `with_exposed_provenance` | **V** | 模型用 `expose_provenance`/`with_exposed_provenance` 精确表达暴露来源语义：`push` 暴露原 head 的来源并把令牌存入 tracked map，`pop` 用令牌恢复指针，证明其来源与下一 slot 的 `PointsTo` 一致；非空由 `is_null` 检查给出。 |
| L5 | slot_list.rs:87 | `pop`：`HeapSlot::new(original_head, SlabSlot(SLOT_SIZE))`，**源码无 SAFETY 注释** | H1 | **V** | 由 `wf()` 给出：非零、`% SLOT_SIZE == 0`、`SLOT_SIZE >= 8`、线性映射内、权限匹配。 |
| L6 | slot_list.rs:45-60 | `push` 的 panic 条件（非 slab slot；大小不等） | 文档 `# Panics` | S | 不是 UB；模型中以 `diverge()` 表示（第 5 节 T-PANIC）。`push` 的 `ensures` 由此给出“返回即说明 slot 为 `SlabSlot(SLOT_SIZE)`”。 |
| L7 | — | 链表无重复 slot（防止同一 slot 两次出链） | 由 L2/L3 推出的不变量 | **V** | `push` 中用 `PointsTo::is_disjoint` 证明新 slot 不在表中（同地址两个 `PointsTo<usize>` 必然重叠）。变异 M2（去掉此论证）后失败。 |

### 2.4 slab.rs

| ID | 位置 | 操作 / 条款 | 出处 | 类别 | 规格 / 证据 |
| --- | --- | --- | --- | --- | --- |
| B0a | slab.rs:43-44 | `unsafe impl Send/Sync for SlabMeta`，**无 SAFETY 注释** | `undefined.race` | S | 字段为 `SlabSlotList`（见 L0）与 `u16`；`&SlabMeta` 只暴露 `capacity`、`nr_allocated` 的读取。 |
| B0b | slab.rs:46-58 | `unsafe impl AnyFrameMeta for SlabMeta`；trait Safety：`on_drop` 若读页，须保证可读 | meta.rs:145-148 | S | `on_drop` 不读页，只检查 `nr_allocated`；`is_untyped` 返回 `false` 与文档一致。`on_drop` 在 `nr_allocated != 0` 时 `panic!`：默认配置即 abort；`ktest` 展开配置下帧释放中途 panic 的后果未验证（U，同 M4a）。 |
| B1 | slab.rs:110-111 | `NonNull::new_unchecked((head_vaddr + slot_offset) as *mut u8)`；SAFETY：“The slot is within the slab so it can't be NULL.” | `NonNull` Safety | **V** + T | 地址 ≥ `LINEAR_MAPPING_BASE_VADDR > 0`；整数到指针转换建模为 `with_exposed_provenance`，令牌来自 T-FRAME。 |
| B2 | slab.rs:112-115 | `HeapSlot::new(slot_ptr, SlabSlot(SLOT_SIZE))`；SAFETY：“The slot is newly allocated in the slab.” | H1 | **V** + T | 证明：`SLOT_SIZE % 8 == 0`（由 4 个 const assert 推出，`by (compute_only)` 枚举 8..=4096），帧基址 `% SLOT_SIZE == 0`，故每个 slot 地址 `% SLOT_SIZE == 0` 且 `% 8 == 0`，从而能从帧权限表中取出对应 `PointsTo`；地址互异、落在帧内。变异 M4（偏移 +4）后失败。 |
| B3 | slab.rs:19-23, 88-94 | `SLOT_SIZE >= size_of::<usize>()`、整除 `PAGE_SIZE`、`<= PAGE_SIZE`、容量 ≤ `u16::MAX` | 文档 + `const { assert! }` | V（作为前提） | 写成 `requires slab_size_ok(SLOT_SIZE)`，依据是能编译通过的单态化实例都满足它。 |
| B4 | slab.rs:33-40 | 字段不变量：“Slots not inside the slab should not be in the list”；不在表中的 slot 视为已分配 | 字段文档 | **V** | `SlabMeta::wf()`：表中地址均在 `[base, base + PAGE_SIZE)`，且 `nr_allocated + len == PAGE_SIZE / SLOT_SIZE`。`Slab::new`、`SlabMeta::alloc`、`Slab::dealloc` 均维持。 |
| B5 | slab.rs:77, 131 | `nr_allocated += 1` / `-= 1`（u16） | 非 UB（debug panic / release 回绕），但影响 `on_drop` 判断与调用方分类 | **V** | `alloc`：表非空 ⇒ `nr < cap ≤ 512`。`dealloc`：范围检查 + `push` 的后置条件 + 无重复 ⇒ 由 `lemma_bounded_distinct` 得 `len ≤ cap`，故 `nr ≥ 1`。变异 M1（去掉范围检查）后失败。 |

## 3. 调用路径与回溯停止点

### 3.1 `HeapSlot::new`（H1）的三个调用点

1. `Slab::new`（slab.rs:115）←公开 safe API。停止依据：本函数内建立（B2）。
   树内调用者 `SlabCache::alloc_slab`（heap-allocator slab_cache.rs:122-126）。
2. `SlabSlotList::pop`（slot_list.rs:87）←公开 safe API。停止依据：`wf()`
   不变量，表中元素只能经 `push` 进入，`push` 只接受满足 type invariant 的
   `HeapSlot`。树内调用者：`SlabMeta::alloc`（slab.rs:73）、
   `ObjectCache::alloc/dealloc`（heap-allocator allocator.rs:180-216）。
3. `AllocDispatch::dealloc`（mod.rs:139）←Rust 运行时 `__rust_dealloc`
   ←任意 `alloc` crate 调用者。停止依据：`GlobalAlloc::dealloc` 调用者契约
   （ptr 由本分配器以同一 layout 分配）+ `AllocDispatch::alloc` 的检查。
   **该处无法闭合（F1）。**

### 3.2 `Segment::from_raw`（H4）

`HeapSlot::dealloc_large`（slot.rs:126）←公开 safe API。生产端：唯一合法
生产者 `alloc_large`（slot.rs:97-103，`into_raw`）；**备用生产者**
`AllocDispatch::dealloc` 以 `SlotInfo::LargeSlot` 重建 `HeapSlot`
（mod.rs:139）。树内消费者：`HeapAllocator::dealloc`
（allocator.rs:306-310，在 `from_size(slot.size())` 为 `None` 时调用）。

### 3.3 树内分配器为何不触发 F1（仅核查源码）

`osdk/deps/heap-allocator`（`#![deny(unsafe_code)]`）的
`type_from_layout`（allocator.rs:88-98）对 slab 只给出 8..=2048，对 large
只给出 `PAGE_SIZE` 的整数倍（≥4096）；`HeapAllocator::alloc` 在
`CommonSizeClass::from_layout` 为 `None` 时调用 `alloc_large`，否则从 slab
取。两种大小区间不相交，因此 `size` 相等即可推出种类相等。这只是该具体
实现的性质，不是 `GlobalHeapAllocator` 契约的要求。

## 4. 发现：F1 详述

**违反的条款**：`HeapSlot::new` Safety（slot.rs:66-72）及其在
`dealloc_large` SAFETY（slot.rs:125）中的使用；最终违反
`Segment::from_raw` Safety（segment.rs:136-143：“The range must be a
forgotten `Segment` that matches the type `M`”）。

**触发条件**：
- slot map 对某个 layout 返回 `SlotInfo::LargeSlot(4096)`；
- 用户 `GlobalHeapAllocator::alloc` 对该 layout 返回一个 `Slab::<4096>`
  的 slot（`SlotInfo::SlabSlot(4096)`，地址页对齐）。`Slab::<4096>` 满足
  全部 const assert（模型中 `slab_size_ok(4096)` 已证）。

`AllocDispatch::alloc` 的三项检查全部通过（4096 == 4096；4096 ≥ size；页
对齐 ⇒ 满足 ≤4096 的对齐）。`dealloc` 时 OSTD 构造
`HeapSlot { addr, info: LargeSlot(4096) }`，而该地址属于一个 slab 帧。用户
`dealloc` 若按 `slot.info()` 分派并调用 `slot.dealloc_large()`（树内分配器
正是这样写的），即对 slab 帧执行
`Segment::<LargeAllocFrameMeta>::from_raw(paddr..paddr+4096)` 并 drop。

**可由 safe 代码到达**：以下路径只用到公开的 safe API
（`Slab::new`、`UniqueFrame::meta_mut`、`SlabMeta::alloc`、
`core::mem::forget`、`HeapSlot::info`、`HeapSlot::dealloc_large`，
以及两个 OSTD 属性宏），用户 crate 可以 `#![deny(unsafe_code)]`。示意如下
（未编译运行）：

```rust
#[ostd::global_heap_allocator_slot_map]
const fn slot_map(l: Layout) -> Option<SlotInfo> {
    if l.size() <= 4096 && l.align() <= 4096 { Some(SlotInfo::LargeSlot(4096)) } else { None }
}
impl GlobalHeapAllocator for MyAlloc {
    fn alloc(&self, _l: Layout) -> Result<HeapSlot, AllocError> {
        let mut slab = Slab::<4096>::new().map_err(|_| AllocError)?;
        let slot = slab.meta_mut().alloc()?;   // SlotInfo::SlabSlot(4096)
        core::mem::forget(slab);               // 保持帧存活
        Ok(slot)                               // 通过 AllocDispatch::alloc 全部检查
    }
    fn dealloc(&self, slot: HeapSlot) -> Result<(), AllocError> {
        match slot.info() {
            SlotInfo::LargeSlot(_) => { slot.dealloc_large(); Ok(()) } // 收到 LargeSlot(4096)
            SlotInfo::SlabSlot(_) => Err(AllocError),
        }
    }
}
```

**证据**：
- `dispatch_dealloc`（原始代码模型）：
  `verus heap_model.rs --crate-type lib --verify-root --verify-function dispatch_dealloc`
  → `0 verified, 1 errors`，失败点为 `HeapSlot::new` 的前提
  `slot_ok(addr.as_ptr(), info, perm@)`（模型 1160 行，对应 mod.rs:139）。
  单独这一失败不足以确认缺陷，故另有：
- `witness_kind_mismatch`（`1 verified`）：给定 slab 权限、页对齐地址、
  `slot_map(layout) == Some(LargeSlot(4096))`，证明
  `block_ok_original(...)`（原始 `alloc` 的全部后置事实）成立，同时
  `!slot_ok(ptr, slot_map(layout)->0, Slab{pt})`，即 mod.rs:139 的前提为假。
- 修复验证：`dispatch_alloc_fixed`（检查改为比较完整 `SlotInfo`）+
  `dispatch_dealloc_fixed`（原 dealloc 代码不变）均通过（`1 verified`）。

**契约违例与实际 UB 分开陈述**：
- 契约违例：已确认（上面的证据 + 源码路径）。
- 实际后果（仅核查源码，未在 Verus 中建模）：`Frame::<LargeAllocFrameMeta>::drop`
  对引用计数执行 `fetch_sub(1)`（frame/mod.rs:260-274）。slab 帧是
  `UniqueFrame`，计数为 `REF_COUNT_UNIQUE = u64::MAX - 1`，减一后落入
  meta.rs:100 定义的非法区间 `REF_COUNT_MAX..REF_COUNT_UNIQUE`，元数据被破坏。
  若用户先把 slab 转为 `Frame`（`From<UniqueFrame>`）并只保留一个句柄，
  `drop` 会走到 `drop_last_in_place`，由 `SlabMeta::on_drop`
  （`nr_allocated == 1`）panic；默认配置为 abort，`ktest` 展开配置下的后果
  （帧已释放而外部句柄仍在）未验证。**未证明默认配置下存在内存破坏之外的
  后续 UB**，所以这里报告为“safe 代码可触发的 unsafe 契约违例 + 帧引用计数
  元数据破坏”。
- 建议修复：mod.rs:111 将 `required_slot.size() != slot.size()` 改为
  `required_slot != slot.info()`（`SlotInfo` 已派生 `PartialEq`）。

## 5. 受信契约（模型中的 `[TRUSTED-*]`）

| 标签 | 内容 | 依据 |
| --- | --- | --- |
| T-KSPACE | `LINEAR_MAPPING_BASE_VADDR = 0xffff_8000_0000_0000`（x86-64 四级页表），`paddr < MAX_PADDR` 时 `paddr_to_vaddr` 不溢出；线性映射地址的整数到指针转换得到可用的暴露来源 | kspace/mod.rs:134-144（原函数仅 `debug_assert!`）；内核内存在 Rust 抽象机中没有对应的分配对象，这一点无法在 Rust 语义内证明 |
| T-FRAME | `alloc_slab_frame`：新 `UniqueFrame` 页对齐、独占，返回该页每个 8 字节对齐字的 `PointsTo<usize>` 与线性映射来源令牌；`alloc_large_segment`：`nframes > 0` 时返回页对齐 segment 与 `LargeSegToken` | `FrameAllocOptions::alloc_frame_with` / `alloc_segment_with`（allocator.rs:79-105）、`Segment::into_raw` |
| T-SEGMENT | `Segment::from_raw` + drop 的前提即其 Safety 条款（令牌范围相同、非空） | segment.rs:134-152 |
| T-EXTERN | `slot_size_from_layout` 返回 `slot_map(layout)`（幂等、链接到宏生成函数） | M2、M3 |
| T-GA | `GlobalAlloc::dealloc` 调用者返回 `alloc` 交出的块（ghost `AllocBlock`），且 layout 相同 | std `GlobalAlloc` 文档 |
| T-STD | `assume_specification` `<*mut T>::is_null` 返回 `p@.addr == 0` | core 文档（Rust 1.100）“Returns `true` if the pointer is null”；本版 vstd 未提供 |
| T-PANIC | `diverge()`：`external_body`，`ensures false`，表示 panic/abort 不返回 | vstd 的 `panic!` 规格为 `requires false`（要求证明不 panic），不符合本次只查 UB 的目标 |

## 6. 已在源码上核查但无法写成 Verus 规格的条款

- `Send`/`Sync` 的 unsafe impl（L0、B0a）：Verus 无法表达线程间共享的
  安全性条件；已逐方法核查。
- 不得展开（M4a、B0b）：Verus 不建模 panic 展开；`ktest` 配置未验证。
- extern 符号/ABI 一致（M1、M2）：链接期性质，只能核查宏展开。
- slot 除首字以外字节的有效性（M4c）：模型只跟踪首个 `usize`；剩余字节的
  范围论证见 M4c，未写成 Verus 命题。

## 7. 运行记录与非空性检查

`runs.log` 记录每次 Verus 调用及最后一行结果。关键结果：

| 命令（均为 `verus <file> --crate-type lib --triggers-mode silent`） | 结果 |
| --- | --- |
| `heap_model.rs`（整文件，原始目标命令） | `45 verified, 1 errors`；唯一错误为 `dispatch_dealloc` 中 mod.rs:139 的 `HeapSlot::new` 前提（F1，预期） |
| `heap_model.rs --verify-root --verify-function dispatch_dealloc` | `0 verified, 1 errors`（唯一匹配） |
| `heap_model.rs --verify-root --verify-function dispatch_dealloc_fixed` | `1 verified, 0 errors` |
| `heap_model.rs --verify-root --verify-function witness_kind_mismatch` | `1 verified, 0 errors` |
| `mutants/mut_m1.rs`：删去 `Slab::dealloc` 的范围检查 | 新增失败（范围不变量 / `nr -= 1`） |
| `mutants/mut_m2.rs`：删去 `push` 中的 `is_disjoint` 论证 | 新增失败（无重复不变量） |
| `mutants/mut_m3.rs`：删去 `alloc` 的对齐检查 | `dispatch_alloc` 后置条件失败 |
| `mutants/mut_m4.rs`：`Slab::new` 偏移 +4 | 取权限前提失败 |
| `mutants/mut_m5.rs`：`Slab::new` 末尾 `assert(false)` | 失败（上下文非空洞） |

## 8. 与原程序的差异（模型保真度）

均在 `heap_model.rs` 中以 `Origin Rust:` 注释逐处保留原文：
`step_by` 循环改为 `while`；`Range::contains`、`is_multiple_of` 改为显式比较
（`align > 0`）；`cast::<usize>().write/read` 改为 vstd
`ptr_mut_write`/`ptr_ref`；`as usize` / `as *mut u8` 改为
`expose_provenance`/`with_exposed_provenance`；`NonNull::new(..).unwrap()`
改为已证明非空后的 `new_unchecked`；`Option::map_or` 闭包改为 `match`；
`assert_eq!`/`panic!`/`abort` 改为 `diverge()`；`meta_mut()` 改为直接字段
访问；`dyn GlobalHeapAllocator` 改为泛型参数；`Layout` 用两字段结构体建模；
`HeapSlot::new` 与 `HeapSlot` 增加仅 ghost 的 `Tracked` 参数/字段。
`debug_assert!` 按 release 配置省略。
