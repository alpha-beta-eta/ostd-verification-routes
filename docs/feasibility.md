# OSTD 与星绽内核的形式化验证：各路线的可行性

已有的文档只评估了 OSTD。本文补上星绽内核（Asterinas 的 `kernel/`），把两个目标放在
一起，回答三个问题：每条路线分别能在 OSTD 和内核上证明什么；要花多少成本；接下来
先做什么。所有实验都在 asterinas `2912c5390` 上做，由 AI agent 完成，日期是
2026-12-27。

## 结论

1. **OSTD 和内核是两个不同的验证问题，应当用不同的办法。** 内核的
   Rust 源码里没有一处 `unsafe`，而且除 9 个小库和 `nvme` 以外的 crate 都用
   `#![deny(unsafe_code)]` 强制这一点。因此只要 OSTD 的安全
   接口可靠，内核的 No-UB 就由 Rust 类型系统得到，不需要在内核里另外证明。内核真正
   要证的是 panic-free 和功能正确。
2. **内核最值得先证的性质是 panic-free。** 公开 issue 中按标题能认出约 157 个 panic
   或溢出类缺陷，而且内核默认把 panic 当作整机故障处理。OSTD 则相反，难点是裸指针、
   并发、汇编和类型不变量。
3. **内核的顺序代码可以由 agent 完整证明，成本已经很低。** 我们取了三个真实样本。
   前两个是文件锁的区间列表和 exFAT 的空闲簇查找。Verus 对两者都证明了无 panic、终止
   和完整的功能规约，各用约 13 分钟、约 13 万到 14 万 token。第三个样本是 exFAT 的 FAT
   链，含锁、`Weak` 和共享的磁盘状态。修复 15 处问题之后，Verus 也证明了它，用了 34 分钟、约 28 万
   token，但规约要手写 `Weak` 等可信部分，`dyn BlockDevice` 也没有进入证明。
4. **这种证明能找到真缺陷。** exFAT 的空闲簇查找在磁盘碎片化时会下标越界，使内核
   panic。原生穷举、Kani 和 Verus 都独立指向同一行，改一行后 Verus 证明了修复是
   正确的。FAT 链样本又暴露出多个没有公开记录的问题，其中一个会在合法的磁盘上写坏
   数据区。这些缺陷中影响最大的几个已在 QEMU 里的真实内核上复现。
5. **Kani 是最快的缺陷筛子，但不能当证明用。** 它不需要写任何标注，在约 70 分钟内对
   内核自动做了 3,234 个检查，65% 在给定的界内通过；OSTD 用同样的硬件模型后约一半通过。
   它还自动报出了五个已公开的缺陷（[#3800]、[#4416]、[#4532]、[#4533]、[#4534]）。
   但它在范围锁上连“列表里只有一把锁”的情形都没有跑完。
6. **原先对 Aeneas 的判断要分开说。** 它不适合 OSTD，这一点不变。但对抽取出来的
   安全代码，它不用改一行 Rust 就完成了同样的完整证明，并且由 Lean 内核检查。代价是
   证明长度约为 Verus 的 3 倍。直接翻译内核本体时，它仍然会崩溃。
7. **应用层性质可以证，而且能驱动证明。** 对修复后的 exFAT 读写代码，Verus 证明了“写进去的
   能原样读出来，别的文件不变”，普通读写与 `O_DIRECT` 混用时也成立。自顶向下与自底向上的
   成本没有看出差别，好处在于终点事先写定，证完就能对外说明。
8. **vostd 的框架没有妨碍 agent 推进。** OSTD 堆的 slab 分配器在 vostd 之内 32 分钟证完，之外
   16 分钟；之内的结论直接接在已有的页帧层上。这只是一个 381 行的顺序模块，不能外推到并发代码。
9. **调度器要分两半。** 只看 OSTD，就能证明任意调度器都不会让一个任务同时在两个 CPU 上运行；
   “任务最终会运行”则要给调度器写约定，再与内核一侧的证明合起来。目前只在简化模型上做过。

**建议的分工**

| 目标 | 主线 | 辅助 | 不建议 |
| --- | --- | --- | --- |
| OSTD 的 unsafe 与并发 | Verus（vostd） | Kani 有界扫描；Miri；AI 审查查漏 | Aeneas、Flux |
| OSTD 的汇编、启动、陷入 | MachCSL，只用在边界上 | 差分测试 | 源码层工具 |
| 内核的顺序代码 | Verus | Kani 先筛；Aeneas 用来交叉验证关键算法 | MachCSL、Anneal（目前） |
| 内核的并发协议 | 模型检查（Converos 的做法） | Verus 证明锁不变量 | Kani |
| 内核全体函数的无 panic | Kani 扫描加模糊测试，再逐模块用 Verus | Flux 查下标和溢出 | 一次性全证 |

## 两个目标有多大差别

行数不含空行和注释。内核的数字来自
[`routes/kernel-inv`](../routes/kernel-inv)，它按语法统计，不含测试，也没有类型信息，
所以是近似值。

| | OSTD | 内核 |
| --- | --- | --- |
| Rust 行数 | 33,949 | 158,618，约为 OSTD 的 4.7 倍 |
| unsafe | 1,265 处（见 [unsafe-Verus](unsafe-verus.md)） | 0 处 |
| 主要障碍 | 裸指针、原子操作、汇编、页表、中断 | 规模、`dyn`、锁、闭包、标准库容器 |
| 已有的证明 | vostd 覆盖 37.7% | 没有找到公开的证明，只有 Converos 的模型检查 |
| 最小目标 | No-UB 与 panic-free | panic-free；No-UB 依赖 OSTD |

内核的 10,378 个函数中：

- 8,087 个（78%）没有任何可能 panic 的语法点。
- 6,502 个（63%）不使用 `dyn`、锁、原子操作、闭包、用户态内存和 `Arc`，也就是顺序
  代码。这是当前工具最容易处理的部分。
- 含循环的有 737 个。需要写循环不变量的函数不会超过这个数太多。
- 可能 panic 的点有 5,484 处：显式的 1,939 处（主要是 `unwrap`，1,539 处），隐式的
  3,545 处（主要是加减乘溢出，2,462 处）。

隐式的点集中在少数模块，按密度排序就是验证的优先级：

| 模块 | 函数 | 显式 | 隐式 | 顺序函数 |
| --- | --- | --- | --- | --- |
| ext4 | 633 | 72 | 533 | 394 |
| mlsdisk | 639 | 164 | 494 | 380 |
| exFAT | 218 | 39 | 276 | 136 |
| vm | 338 | 76 | 190 | 218 |
| process | 932 | 129 | 163 | 539 |
| virtio | 381 | 290 | 133 | 260 |
| syscall | 466 | 59 | 124 | 217 |
| net | 817 | 103 | 103 | 507 |

有一点会影响“无溢出”的意义：release 构建没有打开溢出检查，溢出时回绕而不 panic，
只有 debug 构建会 panic。所以溢出在 release 下是功能错误，下标越界和 `unwrap` 在两种
构建下都会 panic。

panic 的后果也要说清楚。`kernel/core/src/thread/oops.rs` 中 `PANIC_ON_OOPS` 默认为
`true`，内核代码中任何一个线程 panic，整个内核就停止。

## 已知缺陷说明该证什么

我们用标题给 asterinas 的全部 1,305 个公开 issue（截至 2026-12-26）分了类，脚本是
[`routes/issues.py`](../routes/issues.py)。只看标题，所以数字是近似的，也包含少量
OSTD 的 issue。

| 类别 | 数量 | 其中未关闭 | 哪种办法能发现 |
| --- | --- | --- | --- |
| 算术溢出、下溢、除零 | 44 | 20 | Kani、Flux、Verus |
| `unwrap` 或 `expect` 失败 | 34 | 6 | 多数要跨函数的不变量，用 Verus |
| 断言、`unreachable`、`todo` | 15 | 6 | 同上 |
| 容量溢出或内存不足 | 18 | 6 | Verus 和 Aeneas 的标准库规约都没有描述，要另外处理 |
| 下标越界 | 3 | 1 | Kani、Flux、Verus |
| 其他 panic | 43 | 13 | 视情况而定，很多涉及挂载树等全局状态 |
| 死锁、挂起 | 39 | 7 | 模型检查；Verus 只能证明单个循环终止 |
| 可靠性（`C-soundness` 标签） | 18 | 4 | 见下 |

前六行合计 157 个。上游自己也有人给 Asterinas 写文件系统模糊测试
（[#4033]），并且得出相同的判断：
这个内核的文件系统层已经没有内存破坏类缺陷，剩下的主要是 panic 和语义错误。

18 个可靠性缺陷几乎都在 OSTD，其中至少 11 个在正文里注明由 AI 审查找出。它们的
原因大多不在单个函数的算术里：`Sync` 约束写错（[#4265]、[#3909]、[#3891]）、内存序太弱
（[#4270]）、中断在两步之间到来（[#4253]）、把可变引用交给了用户（[#4252]）。
**Verus 假设顺序一致，也不检查 `unsafe impl Sync` 是否正确，因此看不到其中一部分。**
所以对 OSTD 宣称 No-UB 时，证明之外还要有审查和 Miri。

## 正面对比：范围锁

样本取自 `kernel/core/src/fs/vfs/range_lock`，是 `fcntl` 文件锁的核心：把一把锁插入
按拥有者分组的区间列表，合并、切分重叠的区间。用户程序可以直接触发它，代码里有多处
`expect` 和 `unwrap`。我们把它抽成 224 行的独立文件（去掉等待队列，其余改动列在文件
头），写了一份公共规约 [`SPEC.md`](../routes/range-lock/SPEC.md)，让四条路线证明
同样三条性质：

- P1：不 panic，并且终止。
- P2：保持列表的不变量（区间非空、同一拥有者连续、有序且不重叠、类型合法）。
- P3：功能正确，即每个偏移上的锁状态都恰好按操作更新。

| | Verus | Aeneas + Lean | Flux | Kani |
| --- | --- | --- | --- | --- |
| P1 | 证明 | 证明 | 只证明不 panic，不含终止 | 没有跑完 |
| P2 | 证明 | 证明 | 四条中的两条 | 没有跑完 |
| P3 | 证明 | 证明 | 表达不了 | 没有跑完 |
| 对 Rust 代码的改动 | 3 处写法，语义不变 | 无 | 改写 3 行、加 7 行 | 无 |
| 规约与证明行数 | 93 + 349 | 18 + 1,062 | 93 行标注 | — |
| 可信的补充 | 无，只依赖 vstd | 手写 6 个标准库模型 | 3 个标准库规约 | — |
| 检查一次的时间 | 约 7 秒 | 约 19 秒（库已编译） | 约 4 秒 | 超过 100 秒 |
| agent 用时 | 13 分钟 | 30 分钟 | 11 分钟，含另两组实验 | — |
| agent token | 约 13.2 万 | 约 26.1 万 | 约 21.9 万，含另两组实验 | — |
| 变异体 | 10 个全部拒绝 | 6 个全部拒绝 | 该拒绝的 7 个都拒绝；3 个只破坏 P2、P3 的被接受 | — |

token 是 agent 框架报告的总用量，三条路线各只跑了一次，只能看数量级。

- **四者之外，我们还做了一次独立的穷举检查。** 代码只比较端点的大小，所以 n 把锁的
  列表只需要枚举 2(n+1) 个端点。对至多 3 把锁的全部 309,764 个列表做了 2,600 万次
  调用，没有错误。这个检查器自己也用 33 个变异体测过，抓到 20 个，其余 13 个不影响
  P1 到 P3。所以我们认为范围锁的核心没有这几类错误。
- **两份完整证明都由我们重新跑过。** Verus 加 `--no-cheating` 得到 48 个通过、0 个
  错误。Lean 从空目录重新编译，两条主定理只依赖 `propext`、`Classical.choice` 和
  `Quot.sound`。
- **两者都没有覆盖内存分配失败和 `Vec` 的容量上限**，因为标准库规约没有写。上表中
  “容量溢出或内存不足”一类的缺陷，这样的证明发现不了。
- **Kani 卡在 `Vec` 的符号内存上。** 列表为空时几秒通过。列表里有一把锁时，内存到
  9.4 GB 仍没有结束；换成数组实现、限制 6 GB 内存，同样没有得到结论。

## 第二个样本：exFAT 的空闲簇查找

`fs_impls/exfat/bitmap.rs` 的 `find_next_unused_cluster_range` 在位图里找一段连续的
空闲簇。`adjust_head_pos` 的循环用簇的个数作上界，却拿循环变量去索引字节数组：

```rust
while cur_unit_index < total_cluster_num {          // 上界是簇数
    let leading_zeros = bytes[cur_unit_index as usize].leading_zeros();   // 下标是字节
```

如果从起点到末尾的每个字节的最高位都被占用，循环就会走出数组，内核 panic。最小的例子
有 16 个簇，占用第 1 和第 15 簇，要求 14 个连续簇。

| 办法 | 结果 |
| --- | --- |
| 原生穷举（至多 20 个簇） | 387 万次调用中 17,100 次 panic，其余与朴素算法一致 |
| Kani（2 字节位图） | 94 秒，指向 `adjust_head_pos` 的下标 |
| Verus，原样代码加规约 | 拒绝，指向同一行 |
| Verus，改一行之后 | 证明无 panic、终止、返回的区间确实空闲、是第一个满足条件的区间，返回错误时确实不存在这样的区间 |

修复是把上界改成 `total_cluster_num / unit_size`。证明用了 66 行规约、210 行证明、
约 13 分钟、约 14.1 万 token，函数体不需要为 Verus 改写。8 个变异体全部被拒绝。

**触发条件。** 只读代码可以看到这样一条路径：对空文件 `ftruncate` 到超过 8 个簇的
大小，经 `resize`、`extend_clusters`、`alloc_cluster_from_empty` 到达这里，并且卷的
簇数是 8 的倍数，每个字节的最高位都已占用。这个缺陷已在 QEMU 里的真实内核上复现：在 6 MB 的卷上只用普通的文件操作，一次 36 KB 的写入就使内核 panic（见[复现报告](../routes/exfat-qemu/REPORT.md)）。

**是否已知。** 用函数名在上游的 issue 和 PR 里搜索，只找到同一文件的另一个问题
（[#4452]，步长算错，只影响性能）。issue 草稿已写好，
目前暂不发布，见[`issues/`](../routes/exfat-qemu/issues)。

另外两个顺带发现，也没有向上游报告：

- 同一个函数在请求长度为 0 时也会越界。读过的调用者都不会传 0。
- `exfat/utils.rs` 的 `adjust_time_zone` 对正负时区都做加法。本地时间换算成 UTC 时，
  正时区应当减去偏移，所以东区写入的文件时间会错。这是读 Kani 报错位置时看出来的，
  在上游没有搜到。在 QEMU 中已验证：标为 UTC+8 的文件，读出的时间差 16 小时。

## 第三个样本：exFAT 的 FAT 链（锁与共享状态）

前两个样本是自包含的算法，不能说明含锁的代码怎么样。所以又取了 `fat.rs` 的
`ExfatChain`，以及 `fs.rs` 中读写 FAT 的函数。这部分通过 `&self` 修改磁盘，经过
`RwLock` 里的 LRU 缓存、`Mutex` 里的位图和 `Weak<ExfatFs>`。磁盘内容不可信，规约允许
读出任意字节。

原代码被 Verus 拒绝（80 个通过，10 个错误）。逐处修复 15 个问题之后，得到两份证明，
我们都重新跑过：

| 文件 | 证明了什么 | 前提 | 结果 |
| --- | --- | --- | --- |
| `stage_a.rs` | 对任意磁盘内容，遍历、扩展和截断都不 panic 并且终止 | 超级块通过了修复后的挂载检查；调用者持有文件系统的强引用；扩展的簇数大于 0 且不使簇数溢出 | 90 个通过，约 4 秒 |
| `fat.rs` | `walk(n)` 返回第 n 个后继；成功的扩展只在链尾接上空闲簇，不改动其他链；成功的截断留下原链的前缀 | 除上面之外，输入的链良构，独占整个 FAT 的令牌，FAT 落在页缓存之内 | 106 个通过，约 9 秒 |

- 成本是 34 分钟、约 28.4 万 token。`fat.rs` 有 327 行规约、409 行证明、77 行可信
  代码，执行代码 663 行（含类型定义和精简后的位图）。
- 逐个撤销修复的 16 次运行全部被拒绝。另外 18 个变异体拒绝了 14 个；存活的 4 个是
  不释放锁、不写第二份 FAT、不刷盘，以及一处在前提下走不到的分支。前三个说明规约
  没有描述死锁、镜像和持久性。
- 这里不能用 `--no-cheating`，因为 `Weak` 的可信声明与它冲突。没有 `assume` 或
  `admit`，可信项都列在[报告](../routes/exfat-fat/REPORT.md)里。

**锁和共享状态能不能证？** 能，但比顺序代码麻烦：

- 锁不变量加 ghost 令牌的写法可用，还因此发现了一处缓存过时的问题。
- 代码没有写明谁有权修改 FAT，只靠外层的锁避免冲突。我们用一个全局令牌表示这个
  权限，它比内核严格：不允许一个文件在读的同时另一个文件在扩展。按链拆分令牌更准确，
  但没有尝试。
- vstd 没有 `Weak` 的规约，它的锁没有自动释放的 guard，也不检查死锁和忘记释放。锁
  区间里每个 `?` 都要拆开写。
- `dyn BlockDevice` 整个藏在页缓存的可信规约后面，所以真实模块里的 `dyn` 仍然没有验证过。
  小例子的结果见[下文](#verus-对-rust-特性的支持)。

**发现的缺陷。** 下面是没有查到公开记录、影响最大的四个，都已经在 QEMU 里的真实内核上
复现，debug 和 release 都一样（见[复现报告](../routes/exfat-qemu/REPORT.md)）：

1. **第二份 FAT 的判断写错了字段，合法的磁盘也可能被写坏。** `super_block.rs` 判断的是
   `num_fat_sectors == 2`，应当是 `num_fats == 2`。只有一份 FAT 且它恰好占 2 个扇区、
   数据区又紧跟其后时，每次写 FAT 都会把同样的 4 字节写进第 2 簇，那里常常是分配
   位图。实测中一次追加就使位图出错，重新挂载后新建的文件覆盖了旧文件的 64 KB。
   这种布局通过 `fsck.exfat`，但要手工调整，`mkfs.exfat` 的默认参数不会生成它。
2. **元数据页缓存的大小漏算了数据区起点。** 用默认参数格式化的 4 MB 卷因此挂载失败，
   返回 `EINVAL`；5 MB 以上的卷正常。
3. **连续存放的文件到了卷尾就不能追加。** 后面的簇超出卷尾时，
   `is_cluster_range_unused` 返回错误，`?` 直接把 `EINVAL` 传给用户，而注释说这时应当
   改用 FAT 分配。即使别处还有空闲簇，写入也会失败。
4. **截断可以使内核 panic，需要构造磁盘镜像。** 目录项的起始簇为 `0xFFFFFFFF` 时，
   `ftruncate(fd, 0)` 在 debug 和 release 下都会 panic。公开的
   [PR #3867](https://github.com/asterinas/asterinas/pull/3867) 会拒绝这种镜像，但没有
   提到这个后果。

准备复现时又发现两个会损坏数据的问题，它们不是证明找到的：`O_DIRECT` 读写算错物理位置，
会覆盖别的文件；数据区没有按 4 KB 对齐的卷（例如 `mkfs.exfat -b 512` 的 1 MB 卷）会读错并
写坏。这也说明，只证明 FAT 链和位图不够，`inode.rs` 才是数据损坏的主要风险所在。

其余几个更难触发，见报告。同一次证明还独立碰到了多个已经公开的问题，例如循环的 FAT
使挂载不终止（[#4432]）。

## 应用层定理：exFAT 的读写

在 FAT 链的证明之上，又证明了从应用程序看到的性质。顶层定理说：对任意一个良构的卷，应用把
数据写入文件再读回，

1. 写和读都成功时，读到的就是写入的内容；
2. 不论成功还是出错，其他文件的内容都不变；
3. 设备没有报错、用户内存可访问、写入范围在文件之内时，写和读一定成功。

文件内容由磁盘上的字节算出；有页缓存时，再叠加缓存中的页。

| | `O_DIRECT`，自顶向下 | `O_DIRECT`，自底向上 | 普通读写及混用 |
| --- | --- | --- | --- |
| 起点 | 写定的应用层规约 | 只要求不 panic，功能规约自定 | 写定的应用层规约 |
| 结果 | 154 个通过，0 个错误 | 148 个通过，0 个错误 | 217 个通过，0 个错误 |
| 总用时 | 15.6 分钟 | 15.6 分钟 | 27 分钟 |
| token | 17.8 万 | 18.6 万 | 31.4 万 |
| 变异体 | 17 个全部拒绝 | 24 个拒绝 21 个 | 18 个拒绝 15 个 |

- **自顶向下和自底向上找到同样的 5 类缺陷，成本也没有可见的差别。** 自底向上的 agent 这次自己
  写出了等价的强规约，但这没有保证。每种做法只跑了一次，而且底层事先已经证好。
- **页缓存没有当作可信规约**，而是按 `vm/page_cache` 的源码转写成可执行代码，一并验证。
- **又找到真缺陷。** 带缓存的部分有四处不符合规约，都是读代码时先看出来，再由证明确认。其中两处
  在 QEMU 里的真实内核上重现，没有查到公开记录，也没有上报：
  - 给已有的 100 字节文件追加 1 个字节，如果最后一页不在缓存中，写操作会等待自己持有的锁，
    永不返回。未改动的 release 内核上就能重现。
  - 普通写中途因 `EFAULT` 失败后，再用 `O_DIRECT` 写入的数据会丢失。这一条在修好 `O_DIRECT` 写错
    位置的内核上重现；未改动的内核上，它被那个老问题掩盖。
- **不包括的**：并发、`mmap`、目录项写回、断电、设备的易失缓存、内存耗尽、截断。结论只对修复后
  的代码成立，抽取件与内核一致靠人工比对。
- **一条要注意的可信假设**：位图写回（`write_to_disk`）没有验证，证明默认它不碰任何文件的数据。位图实际
  存放在数据区，所以“其他文件不变”依赖这条假设。

详见[应用层定理](../routes/exfat-app/REPORT.md)和
[带缓存的读写](../routes/exfat-app/buffered/REPORT.md)。各种说法的定义见 [claims.md](claims.md)。

## vostd 之内与之外：OSTD 堆的 slab 分配器

为了看 vostd 的框架是帮助还是妨碍 agent，我们把 `mm/heap` 的三个文件（381 行，用裸指针维护空闲
链表）按同一份规约各证一次。两边用同一个模型，互相看不到对方的工作。

| | 之外 | 之内 |
| --- | --- | --- |
| 结果 | 87 个通过，0 个错误 | 整个 crate 2,416 个通过，0 个错误 |
| 全部用时 | 16 分钟 | 32 分钟 |
| token | 20.0 万 | 34.2 万 |
| 变异体 | 27 个全部拒绝 | 22 个拒绝 20 个 |
| 页帧层 | 自己写的可信规约或模型 | 直接用 vostd 的，其中不少已经证过 |

- **之内更贵，但换来了连接。** 多出的部分主要用在接上页帧层和等待验证。之外的证明将来还要补这一步。
- **vostd 的页帧规约有两处缺口**：释放页帧时不要求交回读写权限；`drop_meta_in_place` 不检查 `on_drop`
  的前提，所以还有槽没归还时释放 slab 也能通过验证。要先补上，才能依赖它推出 No-UB。
- **不能说这个模块已证明 No-UB。** 安全代码可以交换两个 slab 的元数据，造成释放后使用（已公开，
  [#4252]）。证明以元数据属于自己的页为前提，而安全接口保证不了这一点。
- 每边只做了一次，没有涉及并发和页表，不能外推到 vostd 剩下的 12,065 行，也不能说明 vostd 过去为什么慢。

详见[对照报告](../routes/heap-slab/REPORT.md)。

## 调度器能否单独验证

OSTD 是框架，调度器由内核注入。我们用约一百行的简化模型（任务用编号表示，CPU 轮流执行，没有睡眠和
唤醒）检查两边各能证明什么。Verus 有 9 个通过、0 个错误，4 处改动都被拒绝。

| 性质 | 需要什么 |
| --- | --- |
| 一个任务不会同时在两个 CPU 上运行 | 只要 OSTD。对调度器不作任何假设 |
| 排在第 k 位的任务在 k + 1 次调度内运行 | 写在 trait 上的约定；对任意满足约定的 `dyn` 调度器成立 |
| 具体的调度器会让任务运行 | 上一条，加上这个调度器满足约定的证明（FIFO 已证） |

永远不运行某个任务的调度器同样满足第一条，所以只验证 OSTD 得不到活性。OSTD 不 panic 也依赖调度器
遵守约定，这类约定大多没有写进文档，见[任务切换的规约](switch-spec.md)第 6 节，模型没有包括。
详见[模型说明](../routes/sched-split/README.md)。

## 内核上的自动扫描：Kani

`cargo kani autoharness` 给每个函数自动生成“参数取任意值”的检查，不需要写标注。
通过表示在给定的界内、对任意参数都没有 panic、溢出和 Kani 能查的 UB；**失败不等于
缺陷**，因为自动生成的检查不知道函数的前提和类型不变量。

### OSTD

关闭 debug 断言，每个检查限时 20 秒。去掉 `derive` 生成的 `fmt`、`clone` 等函数后有
901 个，其中 358 个（40%）通过。全部 1,248 个检查用了 12.5 分钟。543 个没有通过的
原因很集中：

| 原因 | 数量 | 说明 |
| --- | --- | --- |
| 不支持的构造 | 307 | 225 个是内联汇编，主要是读 RFLAGS 和 `cpuid` |
| 算术溢出 | 124 | 73 个来自每 CPU 变量：Kani 不知道它们在链接脚本里的地址 |
| 其他 panic | 80 | 46 个是对 `None` 调用 `unwrap`，主要因为启动阶段的 `Once` 没有初始化 |
| 超时、展开不足 | 22 | |
| 内存错误 | 10 | 看过代码，都是缺少前提，没有真缺陷 |

于是我们给硬件原语写了一个单 CPU 的顺序模型
（[`model.py`](../routes/kani/sweep/model.py)，49 行）：每 CPU 变量就是普通静态
变量，开关中断改一个全局标志，`cpuid` 和端口读返回任意值，全局帧分配器总是报告耗尽。
重新扫描后，在两次都有的 823 个函数上，通过数从 358 增加到 432，即从 43% 到 53%。
**增幅不大，因为剩下的主要障碍不是硬件，而是类型不变量和初始化状态没有写出来。**
这部分要人或 agent 逐个写前提，与 Verus 的规约是同一份工作。

### 内核

在同样的模型上扫描了内核的几乎全部代码：33 个库与组件 crate，以及 `aster-core` 的各个
模块。每个检查限时 10 到 20 秒，去掉了 `derive` 生成的函数，共 3,234 个检查，通过
2,090 个（65%），总共约 70 分钟。

| 范围 | 检查数 | 通过 | 溢出 | 其他 panic | 内存错误 | 不支持 | 超时、展开不足 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| net | 468 | 388（83%） | 4 | 26 | 0 | 17 | 33 |
| 其他驱动与组件 | 434 | 262（60%） | 29 | 67 | 0 | 30 | 46 |
| 其他文件系统与 VFS | 428 | 240（56%） | 11 | 48 | 0 | 26 | 103 |
| process | 334 | 259（78%） | 6 | 30 | 0 | 30 | 9 |
| util | 206 | 109（53%） | 0 | 53 | 0 | 42 | 2 |
| aster-fuse | 184 | 174（95%） | 0 | 0 | 0 | 0 | 10 |
| 基础库 | 175 | 114（65%） | 33 | 18 | 4 | 3 | 3 |
| device | 172 | 108（63%） | 2 | 25 | 0 | 20 | 17 |
| aster-core 其余 | 172 | 69（40%） | 11 | 40 | 0 | 28 | 24 |
| virtio | 166 | 49（30%） | 85 | 21 | 2 | 0 | 9 |
| ext4 | 100 | 69（69%） | 6 | 2 | 0 | 14 | 9 |
| mlsdisk | 99 | 63（64%） | 11 | 12 | 0 | 0 | 13 |
| syscall | 91 | 53（58%） | 2 | 1 | 0 | 33 | 2 |
| aster-bigtcp | 71 | 62（87%） | 3 | 2 | 0 | 0 | 4 |
| vm | 62 | 43（69%） | 3 | 10 | 0 | 6 | 0 |
| sched | 49 | 14（29%） | 3 | 16 | 0 | 13 | 3 |
| exFAT | 23 | 14（61%） | 3 | 1 | 0 | 2 | 3 |
| 合计 | 3,234 | 2,090（65%） | 212 | 372 | 6 | 264 | 290 |

没有通过的检查，原因同样集中，而且多数不是缺陷。因 panic、溢出或内存错误失败的 590 个已逐个定类，
560 个是误报，没有发现新的、用户程序能触发的缺陷，见[判断报告](../routes/kani/sweep/TRIAGE.md)：

- `unwrap` 遇到 `None` 有 220 个，绝大多数是全局的 `Once` 或当前任务没有初始化。
- `field_ptr!` 这一个宏产生了 88 个溢出失败，也就是 virtio 失败多的原因。它生成的辅助
  函数接受任意偏移，而实际的偏移都是编译期常量。
- 不支持的构造中有 208 个是 `caller_location`，补上它就能多出一批结果。
- 从系统调用能直接到达的失败，我们看了六处：`clone3` 的栈范围、`mmap` 的地址提示、
  备用信号栈、ELF 重定位、socket 控制消息和 netlink 属性。它们的调用者都先做了检查，
  不是缺陷。

还有几点使用上的经验：

- 把 `aster-core` 整个编译一次，内存超过 12 GB 还没有结束。用正则限定到一个模块，
  多数模块约一分钟就能编译完，所以要分模块跑。有几组超过了
  17 GB 的限额，拆小后补跑了大部分；`init`、`power`、`vdso` 和几个顶层函数没有扫到。
- **没有给任何提示，它自动报出了五个已公开的缺陷**：exFAT 超级块的簇数加法溢出
  （[#3800]）、GPT 分区大小的减法下溢（[#4416]），以及 `aster-util` 中 `Coeff::new`、`Coeff::mul` 和 `SafePtr::byte_offset`
  的溢出（[#4533]、[#4534]、[#4532]）。`aster-util` 整个 crate 只用了 85 秒。
- 能自动生成检查的只是一部分函数。参数含 `dyn`、`Arc`、锁或没有构造办法的类型时，
  Kani 会跳过。exFAT 的 218 个函数里，非 `derive` 的检查只有 23 个，第二个样本中的
  越界就不在其中，要手写检查才能发现。

## 其他工具在内核代码上的接受程度

**Verus**（`7c69201`）。把三个内核库原样交给它，加一行 `use vstd`，再打开
`--no-external-by-default`：

- `jhash`：只要求给循环写 `decreases`。
- `sparse-id-alloc`：缺 4 个标准库规约（`BTreeMap::range`、`first_key_value`、
  `Option::filter` 等）。
- `keyable-arc`：缺 `alloc::sync::Weak` 的规约。

范围锁和位图两个样本也说明，**在内核的顺序安全代码上，Verus 的障碍主要是标准库规约不全，
不是语言特性**。这些规约写一次就能反复用，应当先集中补齐。它们是可信的，要单独审查。

### Verus 对 Rust 特性的支持

每种写法一个小例子，见 [`verus-features`](../routes/verus-features/README.md)：

| 写法 | 结果 |
| --- | --- |
| `dyn Trait` 的引用、`Box`、`Arc`、`Vec`，`dyn T + Send + Sync`，泛型 trait，父 trait，向上转换 | 支持，能用 trait 上的规约 |
| `impl Trait` 返回值、`async fn`、泛型闭包参数 | 支持，只试了最简单的例子 |
| `dyn Fn`、`dyn FnMut`、`dyn Any` | 不支持，要改写或隔离 |
| `asm!` | 报错 |
| `global_asm!` | 跳过而不提示，所以要自己列清单 |

按文本搜索（含注释），内核有 1,344 处 `dyn`，其中 `dyn Any` 40 处，`dyn Fn` 一类 36 处，所以多数 `dyn`
不会被工具直接拒绝。OSTD 有 154 处，两类各 9 处，调度器接口 `mut_local_rq_with` 就用到 `dyn FnMut`。小例子通过
只说明工具接受这种写法，不说明大模块容易证明。

### 其他工具


**Aeneas**（`b8ec57b5`，配 Charon 0.1.343）。

- 能完整翻译 `keyable-arc`、`sparse-id-alloc`、`jhash`、`cpio-decoder` 和
  `aster-rights`，没有错误，也没有 `sorry`；`typeflags-util` 和 `logo-ascii-art` 也
  产生了输出。标准库函数会变成公理，要自己补模型。
- `io-util` 不行，因为不支持 `dyn`。内核有 831 个函数用到 `dyn`，文件系统和驱动的
  接口几乎都是 `dyn`，所以这个限制很要紧。
- Charon 能在 67 秒内抽取整个 `aster-core`，得到 3.1 GB 的中间文件，只有 15 个函数
  体失败。但限定到单个模块再翻译，四个模块中有三个让 Aeneas 直接崩溃，第四个
  （`vmar/interval_set`）的结果里有 5 处 `sorry`。
- 因此目前的用法是先把算法抽成独立的 crate，再翻译。

**Flux**（`9f00f61`）。适合查下标、溢出和单个结构体的不变量，标注最少。但有三个问题：
默认设置下 `panic!`、`assert!` 和裸指针读写都不报错；`Vec` 只有长度，写不出相邻元素的
关系；不证明终止。用它时要加 `-Fno-panic` 和 `-Fcheck-overflow=strict`，结论也只能说
“下标和算术安全”。详见[Flux 实测](../routes/flux/REPORT.md)。
[TickTock](https://css.csail.mit.edu/6.858/2026/readings/ticktock.pdf)
（SOSP 2025）用它验证了 Tock 的进程隔离，2.2 万行代码约 3 分钟检查完，说明它在规模上
可行。

**Anneal**（`67c96c46a`）。两个样本的 15 个函数原样能捕获 9 个，主函数都不行。捕获遇到
第一个障碍就停，所以要逐层改写才看得到后面的：

- **第一层是三类标准库调用**：`Result::expect`、对 `Range` 的 `into_iter`、把闭包传给
  `Iterator::position`。改写掉之后能捕获 13 个。exFAT 位图的主函数只需把它调用的
  `check_mid_units` 里的 `for` 改成 `while`。
- **范围锁的两个主函数后面还有障碍**：`unlock` 还缺 `Vec::insert` 和 `Vec::remove`；
  `insert_lock_into_list` 另外还缺 `swap` 和对结构体切片的 `split_at_mut`，再往后没有测。

另外测了四个没有外部依赖的 crate，源码不改：`jhash` 的 8 个函数和 `align_ext` 的 10 个
都能捕获；`sparse-id-alloc` 的 3 个不行，缺 `BTreeMap` 和传闭包的 `Option::map`；
`keyable-arc` 的 10 个固有方法不行，缺 `Arc` 和 `Weak`。所以能不能捕获，主要看用了哪些
标准库类型。

证明做了三个：`FileRange::merge`，以及一字未改的 `jhash_2vals` 调用链和 `jhash_slice`。
agent 用的 token 在 `merge` 上约是 Verus 的 6 倍，在 `jhash_slice` 上约是 2 倍。见 [Anneal 报告](anneal.md#补充实验)。

**Miri**（tree borrows）。能直接运行内核库的单元测试。`jhash` 的 5 个和
`sparse-id-alloc` 的 7 个都通过。`cpio-decoder` 失败 1 个，是测试环境的问题，不用
Miri 也失败。`keyable-arc` 失败 1 个，暴露出一个隐患：它的 `Eq` 和 `Hash` 比较整个
胖指针，包含虚表地址，而 `Ord` 只比较数据地址，三者不一致。内核目前只把它放进
`BTreeMap`，用的是 `Ord`，所以没有后果。

星绽团队自己的 [KernMiri](https://arxiv.org/html/2506.03876v1) 给 Miri 加了约 1,200
行，模拟物理内存和页表，在 OSTD 的 `mm` 模块上跑了 134 个测试，覆盖 93% 的行，并且
找到了几处 UB。它的结论只覆盖测试走过的路径，但它能看到别名和数据竞争，正好补上
Verus 和 Kani 的缺口。

**模型检查**。[Converos](https://www.usenix.org/conference/atc25/presentation/tang)
（USENIX ATC 2025）用 PlusCal 和 TLC 检查了星绽的 12 个并发模块，包括自旋锁、读写锁、
futex、管道和范围锁，共 3,965 行代码。一名 TLA+ 专家用了 4 人月，找到 20 个缺陷，
其中 9 个直接由模型检查发现。它是有界的，代码与模型的一致性靠比对执行轨迹，不是证明。
对死锁和唤醒丢失这类问题，它是目前唯一在星绽上见效的办法。

**CortenMM**。[CortenMM](https://zhou-diyu.github.io/files/cortenmm-sosp25.pdf)
（SOSP 2025）在星绽的内存管理上用 Verus 证明了页表锁协议的互斥和页表操作的功能正确，
证明与代码之比为 5.2，约 8 人月。这说明 Verus 能证并发的核心协议，但成本远高于上面的
顺序样本。

## 各路线的可行性

“可行”指现在就能开始，并且我们或别人已有同类代码的成功例子。

| 路线 | OSTD | 内核 | 结论的强度 |
| --- | --- | --- | --- |
| Verus | 可行，主线。`arch`、汇编和弱内存序不在范围内 | 顺序代码可行，已有两个完整例子；含锁和共享状态的代码可行但更贵，已有 FAT 链和带缓存读写两个例子，都没有并发执行；`dyn Trait` 的小例子通过，真实模块没有试过 | 对所有输入成立。信任 Verus、Z3、标准库规约 |
| Kani | 可行，约半数函数不用写标注就有结论 | 可行，适合筛查；遇到 `Vec` 加循环常常跑不完 | 有界；自动生成的检查通过也只在界内成立 |
| Aeneas + Lean | 不可行 | 抽成独立 crate 的安全算法可行；内核本体不可行 | 对所有输入成立，由 Lean 内核检查。信任翻译器和手写的标准库模型 |
| Flux | 只适合少量安全代码 | 下标和算术可行，功能正确不行 | 对所有输入成立，但默认设置会漏报 |
| Anneal | 只适合叶子函数 | 只用整数、切片和简单结构体的函数可行，已证两个；用到 `Arc`、`BTreeMap`、闭包或 `Vec::insert` 的不行 | 对所有输入成立，由 Lean 内核检查；验证通过本身不说明不会 panic |
| MachCSL | 只用于汇编和启动 | 不可行，内核是 OSTD 的 4.7 倍，按指令计的成本更高 | 最强，直接针对机器码 |
| 模型检查 | 锁和唤醒协议可行 | 并发模块可行，已有 Converos | 有界，且针对模型而不是代码 |
| Miri | 可行，已有 KernMiri | 库可行；内核本体依赖 OSTD 的模拟 | 只覆盖执行过的路径 |

**关于整个内核的证明。** 把上面这些样本的成本按行数外推到 12 万行内核函数没有意义：
样本都很小，而内核有近四成函数涉及锁、`dyn`、用户态内存或共享
状态，`unwrap` 的正确性常常取决于挂载树这类全局不变量。这部分只有 FAT 链和 exFAT 读写的数据，而且没有并发。
现实的目标是逐模块推进，而不是给出一个总工期。

## 建议的步骤

1. **先交一份内核的 panic 扫描报告。** 扫描和 590 个失败项的
   [判断](../routes/kani/sweep/TRIAGE.md)都已完成，真实的问题几乎都已在上游公开。脚本是
   [`run.sh`](../routes/kani/sweep/run.sh)，每次上游更新后可以重跑。这是见效最快的成果。
2. **补一份内核常用的标准库规约。** 从 `BTreeMap`、`Weak`、`Option` 的组合子开始，
   集中放置，单独审查。它决定后面每个模块的成本。
3. **选一个完整模块做到“对任意磁盘镜像不 panic”。** 建议 exFAT：3,230 行函数，隐式
   panic 点密度高，已知缺陷多，位图和 FAT 链已经证完。它的结论也容易对外解释。如果团队
   更看重使用面，可以改选 ext4，工作量约为 2.5 倍。
4. **OSTD 继续走 vostd，优先补内核证明要依赖的接口。** 内核证明会把 OSTD 的接口当作
   可信规约，所以两边的规约应当是同一份。
5. **并发另走一条线。** 沿用 Converos 的模型，先覆盖近期报告过死锁的模块。

第 3 步的主要风险原本是锁的接口怎么写规约，FAT 链样本说明写得出来。`inode.rs`
（1,823 行）的读写路径也已证完，但那是单线程的抽取件。剩下的风险是 inode
之间的共享、目录操作和 `dyn` 接口。建议下一步先定好磁盘状态的令牌怎样按文件拆分，再证
`dentry.rs` 和 `inode.rs` 的其余部分。exFAT 已经发现的缺陷可以先交给
上游修，因为证明只对修复后的代码成立。

## 限制

- 三个样本、exFAT 读写和 slab 分配器都是我们挑的，规模小，不代表平均难度。
- 每条路线只让一个 agent 跑了一次。时间和 token 是数量级，不是统计结果。
- 内核的样本都是抽取出来的，FAT 链还精简了位图和页缓存。抽取件与内核代码一致靠人工
  比对，没有证明。调度器的实验是手写的模型，不是抽取的代码。
- issue 分类只看标题。
- Kani 的 590 个失败项靠人工阅读定类，不是证明；另有 554 个检查没有结论。
- 没有测试 Creusot、Prusti、RefinedRust 和 VeriFast 在内核上的表现。

## 版本

| 项目 | 版本 |
| --- | --- |
| asterinas | `2912c5390` |
| Verus | `0.2026.12.20.7c69201` |
| vostd | `d31b644c7` |
| Kani | 0.69.0，CBMC 6.11.0，内置 rustc 1.102.0-beta.1 |
| Charon、Aeneas、Lean | 0.1.343（`bea3fcc27`）、`b8ec57b5`、4.38.0-rc2 |
| Flux | `9f00f61`（nightly-2026-12-25） |
| Anneal | `67c96c46a` |
| Miri | nightly-2026-11-16，`-Zmiri-tree-borrows` |

## 复现

都在 WSL 中运行。机器有 32 核、23 GB 内存，编译 `ostd` 或 `aster-core` 的 Kani、
Charon 任务不要同时跑。

```bash
# 盘点
cargo run --release --manifest-path routes/kernel-inv/Cargo.toml -- /path/to/asterinas/kernel > inv.jsonl
python3 routes/kernel-inv/summary.py results/kernel-inv.jsonl

# Kani 扫描
S=routes/kani/sweep
$S/run.sh prepare /path/to/asterinas /path/to/x86_64-patched work
$S/run.sh ostd work
$S/run.sh crate work libs/aster-util
$S/run.sh core work vm '(^|<|aster_core::)vm::'
python3 $S/triage.py work/out/ostd.json out.jsonl

# 范围锁
bash routes/range-lock/verus/v.sh range_lock.rs --no-cheating
bash routes/range-lock/aeneas/build.sh           # 先按 aeneas/REPORT.md 准备 Lean 库
(cd routes/range-lock/flux && bash run.sh)
rustc -O -C overflow-checks=on routes/range-lock/exhaustive/main.rs -o ex && ./ex 3

# exFAT 位图
rustc --edition 2024 -O routes/exfat-bitmap/bitmap.rs -o bm && ./bm 20
kani routes/exfat-bitmap/bitmap.rs --harness no_panic
bash -l routes/exfat-bitmap/verus/v.sh bitmap.rs --no-cheating

# 在 QEMU 中复现 exFAT 缺陷（先按报告编译内核）
(cd routes/exfat-qemu && bash prep.sh && bash run.sh debug)

# exFAT 的 FAT 链
(cd routes/exfat-fat && bash -l v.sh stage_a.rs && bash -l v.sh fat.rs)

# exFAT 应用层定理
(cd routes/exfat-app && bash -l v.sh topdown proof.rs && bash -l v.sh bottomup proof.rs && bash -l v.sh buffered proof.rs)

# slab 分配器：之外；之内要先在 vostd d31b644c7 上应用 inside/inside.patch
bash routes/heap-slab/v.sh proof.rs
bash routes/heap-slab/v-in.sh

# Verus 特性与调度器模型
bash routes/verus-features/run.sh
bash routes/sched-split/run.sh

# Anneal 捕获探测
python3 routes/anneal-kernel/probe.py
python3 routes/anneal-kernel/more.py    # 逐层改写，以及四个库 crate
```

原始记录：`results/` 下的 `kernel-inv.jsonl`、`issues-asterinas.jsonl`、
`kani-sweep-ostd.jsonl`、`kani-sweep-ostd-model.jsonl`、`kani-sweep-kernel.jsonl`、
`kani-triage-kernel.jsonl`、`anneal-kernel-probes.jsonl` 和 `anneal-kernel-more.jsonl`。各样本的详细报告在各自目录的 `REPORT.md`。

[#3800]: https://github.com/asterinas/asterinas/issues/3800
[#3891]: https://github.com/asterinas/asterinas/issues/3891
[#3909]: https://github.com/asterinas/asterinas/issues/3909
[#4033]: https://github.com/asterinas/asterinas/issues/4033
[#4252]: https://github.com/asterinas/asterinas/issues/4252
[#4253]: https://github.com/asterinas/asterinas/issues/4253
[#4265]: https://github.com/asterinas/asterinas/issues/4265
[#4270]: https://github.com/asterinas/asterinas/issues/4270
[#4416]: https://github.com/asterinas/asterinas/issues/4416
[#4432]: https://github.com/asterinas/asterinas/issues/4432
[#4452]: https://github.com/asterinas/asterinas/issues/4452
[#4532]: https://github.com/asterinas/asterinas/issues/4532
[#4533]: https://github.com/asterinas/asterinas/issues/4533
[#4534]: https://github.com/asterinas/asterinas/issues/4534
