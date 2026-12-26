# 用 Verus 验证 OSTD 的 unsafe 代码

会议纪要里的“unsafe-Verus”指自底向上地用 Verus 直接验证 OSTD 的 unsafe 代码，
由 agent 逐个函数推进；纪要指出这条路线的局限在于 Verus 不支持的特性。本文没有
找到叫这个名字的工具或提案，以上是按纪要理解的含义。如果它指的是扩展 Verus 本身，
下面的盘点仍然说明了要扩展哪些地方。

本文回答三个问题：OSTD 的 unsafe 代码用了哪些构造；Verus 对每种构造支持到什么
程度；vostd 现在实际验证了多少 unsafe 代码。

## 结论

1. **Verus 按设计不验证 unsafe Rust。** 它的项目目标写着不打算“verify unsafe Rust
   code (instead, verification will rely on Rust's type safety)”
   （`source/docs/project-goals.md:13`）。unsafe 操作要改写成 vstd 里带 ghost 权限的
   接口，这些接口本身是可信的。
2. **按构造算，OSTD 的 1,265 处 unsafe 中，Verus 原样能接受的占 44%。** 另有 11%
   改写成权限接口即可，24% 要新写可信规约，9% 完全不支持（汇编和 `static mut`），
   13% 无法归类。
3. **vostd 只验证了约五分之一的 unsafe 代码。** vostd 中含 unsafe 的 500 个可执行
   函数，113 个（23%）在 `verus!` 里得到验证，371 个（74%）在 `verus!` 之外，
   根本没有验证，16 个是 `external_body`。按 unsafe 块算是 525 块中的 111 块。
   `arch` 模块 253 个函数只验证了 1 个。
4. **已验证的部分也依赖偏弱的可信规约。** vostd 给 `slice::from_raw_parts` 写的
   规约没有前提，只保证长度，所以调用它的已验证代码不检查指针有效、对齐和越界。
5. **No-UB 有三处结构性缺口。** Verus 不建模别名规则（Stacked/Tree Borrows），
   原子操作按 SC 实现、没有弱内存模型，`global_asm!` 被静默跳过。这些不是补规约
   能解决的。

对路线选择的含义：

- 自底向上用 Verus 推进 unsafe 代码，`mm` 这类以指针运算和元数据为主的模块可行，
  vostd 已经证了其中 85 / 144 个函数。
- `arch` 一侧的瓶颈是汇编、MMIO 和 `static mut`，Verus 只能当作可信边界。这正是
  MachCSL 或其他机器码层工具要补的部分。
- 宣称 No-UB 时要写明：没有别名检查，原子操作按 SC，可信规约要单独审查。

## OSTD 用了哪些 unsafe 构造

工具 [`unsafe-inv`](../routes/unsafe-verus/unsafe-inv) 用 `syn` 解析
`ostd/src`（asterinas `2912c5390`）的每个文件，四个架构都算在内，记录每个 unsafe
上下文里出现的构造。结果在
[`results/unsafe-inv-ostd.jsonl`](../results/unsafe-inv-ostd.jsonl)，每行一个
JSON 对象。

| 种类 | 个数 |
| --- | --- |
| unsafe 块 | 844 |
| unsafe 函数体 | 308 |
| `unsafe impl`（多为 `Send`、`Sync`） | 79 |
| `global_asm!` | 34 |
| 合计 | 1,265 |

含 unsafe 的函数有 717 个，其中 `arch` 347 个，`mm` 216 个。

在 1,152 个 unsafe 块和函数体中，各构造出现的次数（一处可含多种）：

| 构造 | 处数 |
| --- | --- |
| 调用树内的其他 unsafe 函数 | 766 |
| 指针方法（`get`、`cast`、`write`、`add`、`read`、`as_ptr` 等） | 307 |
| 没有识别出的构造 | 180 |
| 指针相关函数（`from_raw_parts`、`transmute`、`write_bytes`、volatile 等） | 101 |
| 一元解引用 `*e` | 92 |
| 转成裸指针的 `as` | 88 |
| 内联汇编 | 74 |
| `static mut` | 9 |

**局限：** 这是语法层面的近似，没有类型信息。`*e` 也可能是解引用普通引用；
`get` 可能是 `UnsafeCell::get`，也可能是别的方法；转成裸指针的 `as` 分不出源是整数
还是指针。“调用 unsafe 函数”按函数名匹配，只认得树内声明的函数，调用外部 crate 的
unsafe 函数会落进“没有识别出”。嵌套的 unsafe 上下文会同时计入外层。

## Verus 对每种构造的支持

40 个探针在 [`routes/unsafe-verus/probes`](../routes/unsafe-verus/probes)，每个只含
一种构造，尽量照 OSTD 的写法。Verus 是 vostd 使用的 asterinas/verus fork
`68d80057`。原始结果在同目录的 `results.jsonl`。

| 构造 | 原样 | 说明 |
| --- | --- | --- |
| unsafe 函数的前提，调用时满足 | 能 | `requires` 写在 unsafe 函数上即可 |
| `get_unchecked`、`unreachable_unchecked` | 能 | vstd 的规约要求下标合法、分支不可达 |
| `MaybeUninit::assume_init` | 能 | |
| `dyn Trait`（单个 trait） | 能 | |
| unsafe trait 及其实现 | 能 | |
| 指针转整数（`as usize`、`addr()`） | 能 | |
| 指针之间的 `as` 转换 | 能 | |
| 原子 CAS（`compare_exchange`） | 能 | 只是可信规约，没有并发语义 |
| union 字段 | 能，要证明当前变体 | 探针没写变体前提，验证失败 |
| `#[repr(C)]` 的 `size_of` | 要声明 | 加 `global layout H is size == 16, align == 8` 后才能证明大小，声明只在编译时检查 |
| `*p`、`&*p`、`p.read()`、`p.write()` | 要改写 | 改用 `ptr_ref`、`ptr_mut_read`、`ptr_mut_write`，带 `PointsTo` 权限 |
| 整数转指针（`a as *mut T`） | 要改写 | 改用 `expose_provenance` 和 `with_exposed_provenance`，带 `IsExposed` 权限 |
| `p.add()`、`p.wrapping_add()`、`p.cast()` | 没有规约 | 报“is not supported”；`wrapping_add` 的规约在 verus-lang/verus#3062，仍未合并 |
| `slice::as_ptr` | 没有规约 | |
| `ptr::copy_nonoverlapping`、`write_bytes`、`drop_in_place` | 没有规约 | |
| `read_volatile`、`write_volatile` | 没有规约 | MMIO 只能信任 |
| `slice::from_raw_parts` | 没有规约 | vostd 自己补了一条，见下文 |
| `mem::transmute` | 没有规约 | |
| `Box::from_raw`、`Box::into_raw` | 没有规约 | |
| `AtomicU64::from_ptr` | 没有规约 | |
| `UnsafeCell` | 不支持该类型 | 改用 vstd 的 `PCell` |
| `unsafe impl Send/Sync` | 不允许 | 报“unsafe impl for `Sync` is not allowed”，只能写在 `verus!` 外面 |
| 函数指针类型 | 不支持 | |
| `extern "C"` 函数 | 不能检查 | |
| `static mut` | 不支持 | |
| `asm!` | 不支持 | |

“没有规约”的构造可以自己写 `assume_specification` 或包一层 `external_body`，但
那就成了可信代码。另外，`global_asm!` 不会报错，而是被直接跳过
（`rust_verify/src/rust_to_vir.rs:370`，旁边的注释是待办）。

## 把 OSTD 的每处 unsafe 归类

[`classify.py`](../routes/unsafe-verus/unsafe-inv/classify.py) 按上表给每种构造定
一个级别，每处 unsafe 取其中最难的一个：

| 级别 | 含义 | 处数 | 占比 |
| --- | --- | --- | --- |
| 原样 | Verus 原样接受，前提是被调函数有规约 | 552 | 44% |
| 改写 | 改写成 vstd 的权限接口即可 | 133 | 11% |
| 可信 | 要新写可信规约或 `external_body` | 299 | 24% |
| 不支持 | 汇编、`static mut` | 117 | 9% |
| 未知 | 没有识别出的构造 | 164 | 13% |

最常见的阻碍：汇编 108 处，`unsafe impl` 80 处，`get` 49 处，`cast` 43 处，
`add` 37 处，`as_ptr` 33 处，`from_raw_parts` 15 处，`transmute` 12 处。

按模块看：

| 模块 | 原样 | 改写 | 可信 | 不支持 | 未知 |
| --- | --- | --- | --- | --- | --- |
| `arch` | 233 | 51 | 91 | 114 | 126 |
| `mm` | 193 | 52 | 117 | 0 | 18 |
| `sync` | 26 | 4 | 48 | 0 | 3 |
| `cpu` | 28 | 16 | 18 | 3 | 3 |
| `io` | 33 | 6 | 11 | 0 | 4 |
| 其余 | 39 | 4 | 14 | 0 | 10 |

`mm` 没有汇编，阻碍主要是指针运算和类型转换，补上规约就能推进。`arch` 有
114 处根本不支持，126 处是调用外部 crate（`x86_64`、`riscv` 等）的 unsafe 函数。

“原样”一级的大多数只是调用了别的 unsafe 函数。它们能否验证，取决于被调函数是否
有规约并得到验证，所以这一级不等于“容易”。

## vostd 实际验证了多少

工具 [`vostd-inv`](../routes/unsafe-verus/vostd-inv) 用 Verus 自带的 `verus_syn`
解析 vostd（`d31b644c7`）的 `ostd/src`，包括 `verus!` 宏的内容，记录每个函数是否在
`verus!` 里、有没有 `external_body`、含几个 unsafe 块。结果在
[`results/vostd-inv.jsonl`](../results/vostd-inv.jsonl)。

| | 全部可执行函数 | 含 unsafe 的 | 其中的 unsafe 块 |
| --- | --- | --- | --- |
| 在 `verus!` 里验证 | 554 | 113 | 111 |
| `external_body` | 66 | 16 | 16 |
| 在 `verus!` 之外 | 1,292 | 371 | 398 |
| 合计 | 1,912 | 500 | 525 |

| 模块 | 验证 | `external_body` | 在 `verus!` 之外 |
| --- | --- | --- | --- |
| `arch` | 1 | 3 | 249 |
| `mm` | 85 | 13 | 46 |
| `sync` | 21 | 0 | 4 |
| `cpu` | 1 | 0 | 37 |
| `io` | 2 | 0 | 20 |

- 主线 OSTD 含 unsafe 的函数是 717 个，vostd 已验证的 113 个约占 16%。两棵树的
  代码不完全相同，这个比例只是量级。
- “在 `verus!` 里验证”只看了函数自身的属性。写在 `impl` 块或模块上的
  `external_body`、`external` 没有统计，所以这一行可能偏多。
- 这与 vostd 自己按行统计的 37.7% 覆盖率不矛盾：已验证的大多是不含 unsafe 的
  函数。

### 可信规约偏弱的例子

vostd 在 `verified_libs/vstd_extra/src/external/slice.rs:41` 给
`core::slice::from_raw_parts` 写的规约是：

```rust
pub assume_specification<'a, T>[ core::slice::from_raw_parts::<'a, T> ](
    data: *const T,
    len: usize,
) -> (ret: &'a [T])
    ensures
        ret.len() == len,
    no_unwind
;
```

它没有前提。标准库要求 `data` 对 `len` 个元素有效、对齐、总大小不超过
`isize::MAX`，违反就是 UB，这里一条都没有检查。已验证的
`VmIo::read_slice`（`ostd/src/mm/io.rs:1352`）就调用了 `from_raw_parts_mut`。这处
调用的指针来自一个切片，实际是安全的，但 Verus 并没有证明这一点。同一文件第 51 行
的 `from_raw_parts_mut` 也一样。

## Verus 的模型不检查什么

- **别名规则。** vstd 的 `raw_ptr.rs` 第 45 行说完整的 provenance 模型要用 Stacked
  Borrows 或 Tree Borrows，而这些模型都没有定稿，所以 vstd 只把 provenance 当作一个
  抽象类型。违反别名规则的 unsafe 代码可以通过验证。
- **弱内存。** vstd 的原子类型在实现里一律用 `Ordering::SeqCst`
  （`vstd/atomic.rs:176` 等）。OSTD 用到的 `Acquire`、`Release`、`Relaxed` 只能放进
  可信代码，或者按 SC 理解。
- **未初始化内存。** 权限只按整个值区分已初始化和未初始化，不跟踪字节级的初始化
  状态。
- **汇编和硬件。** `asm!` 被拒绝，`global_asm!` 被跳过，MMIO 只能信任。

## 文献

以下出自对 Verus 源码和公开资料的调研，引用都已核对：

- Verus 的项目目标明确不验证 unsafe Rust（`source/docs/project-goals.md:13`）。
- 指针的 `wrapping_add` 和 `wrapping_sub` 的规约在
  [verus-lang/verus#3062](https://github.com/verus-lang/verus/pull/3062)，
  2026-10-04 提交，至今未合并。
- Atmosphere 的做法是全部改用 `PPtr` 加线性 `PointsTo`，在 Verus 内重写内存管理，
  而不是验证原样的 unsafe 代码
  （[Atmosphere, SOSP 2025](https://mars-research.github.io/doc/2025-sosp-atmo.pdf)）。

## 版本

| 对象 | 版本 |
| --- | --- |
| Asterinas（盘点对象） | `2912c5390` |
| vostd（对照对象） | `d31b644c7` |
| Verus（探针）、`verus_syn` | asterinas/verus fork `68d80057`（0.2026.11.08） |
| `syn`（`unsafe-inv`） | 2.0.111 |

## 复现

```bash
cd routes/unsafe-verus/unsafe-inv && cargo build --release
./target/release/unsafe-inv /path/to/asterinas/ostd/src > unsafe-inv.jsonl
python3 summary.py unsafe-inv.jsonl && python3 classify.py unsafe-inv.jsonl

cd ../vostd-inv   # 先把 Cargo.toml 中 verus_syn 的路径指向 vostd 的 Verus 源码
cargo build --release && ./target/release/vostd-inv /path/to/vostd/ostd/src > vostd-inv.jsonl
python3 summary.py vostd-inv.jsonl

cd ../probes && for f in *.rs; do verus --crate-type=lib $f; done
```
