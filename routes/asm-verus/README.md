# OSTD 每处汇编的规约：Verus 与中文

对象是 asterinas `2912c5390` 的 `ostd/` 中全部 123 处 `asm!` 和 `global_asm!`，清单由
`sites.py` 生成，在 `results/asm-sites.jsonl`。每处有一份中文规约和一份能被 Verus 检查的
形式规约，两者写在同一段源码里。

## 每处的格式

```rust
// @site src/arch/riscv/cpu/local.rs:9 level=derived name=get_base
// 作用: 一两句说明这段汇编做什么.
// 前提: 调用者要保证什么.
// 保证: 返回后得到什么, 什么不变.
// 注意: 规约没有覆盖的事, 隐含的假设, 已知缺陷. 可以有多行, 也可以没有.
pub open spec fn get_base_asm(s, 操作数.., s2) -> bool   // 逐条转写指令, 行尾注释写原指令
pub open spec fn get_base_req(s, 参数..) -> bool         // 前提
pub open spec fn get_base_ens(s, 参数.., ret, s2) -> bool // 保证
pub proof fn get_base_ok(..)   // req 且 asm 推出 ens; 并证明只改动了声明过的寄存器 (only_regs)
pub proof fn get_base_sat()    // 给出满足 req 的具体状态, 说明前提不是空的
#[verifier::external_body] pub fn get_base(.., Tracked(h): Tracked<&mut Tok>) // 供调用者使用的桩
```

- `level=derived`：`_ok` 引理证明了转写出来的指令满足契约。
- `level=contract`：只有契约，没有转写。`注意` 里要写明原因。
- `global_asm!` 含多个函数时，一处可以有多组 `_asm`、`_req`、`_ens`、`_ok`，名字都以 `name` 开头，
  或在同一段里。

## 规则

1. 不许用 `assume`、`admit`。`external_body` 只能用在可执行的桩、`Token` 和名字以 `axiom_`
   开头的公理上，公理要写明来源。
2. 转写必须忠于汇编原文，包括代码里的错误。代码不满足文档承诺时，契约写代码实际做到的，另写一条
   引理给出反例，并在 `注意` 里说明。
3. 硬件给出的值（设备读、熵、模式探测结果）作为 `_asm` 的参数，表示任意值，不要写成确定的函数。
4. 状态中 `csr`、`sys` 这类映射的定义域表示"在这里可以合法访问"，前提要写出需要访问的寄存器。
5. 内存 `mem` 的定义域是调用者拥有的地址。用户内存不在其中。
6. `only_regs` 里的寄存器必须是 `asm!` 的输出、`clobber`，或 ABI 中调用者保存的寄存器。若代码
   实际改动了没有声明的寄存器，这是缺陷，要写进 `注意`。
7. 有用户地址的访问可能处理过缺页，途中处理程序还可能睡眠。这时异常寄存器和浮点寄存器不作保证。
8. `sp` 等寄存器不变要写进 `_ens`，否则前后两处规约接不起来。中文前提里没有形式化的条件要在 `注意` 里说明。

## 信任什么

- 指令语义（`setx`、`csrrw` 等）是手写的，没有与官方模型对照。
- 转写与原文是否一致靠人工比对。
- `Token` 是线性的，代表对一个 CPU 状态的独占描述。
- `max_user` 的范围（`axiom_max_user`）和 Arm 浮点控制寄存器能读回（`axiom_fpsys`）是公理。用户态代码的隔离（`user_ran`）是引理的假设。
- 设备对主存的写入一般没有建模（Arm 的 `wfi` 除外）。`dram` 不变只表示 CPU 没有改它。
- 单 CPU、顺序一致。内存序、别的 CPU 的并发访问写在 `注意` 里，没有建模。

## 运行

```bash
bash v.sh                 # 验证全部
bash v.sh --one riscv     # 只验证一个模块
python3 check.py          # 检查格式和覆盖: 123 处恰好各一份
python3 mutate.py riscv   # 变异测试: 改动转写或契约, 应当被拒绝
```
