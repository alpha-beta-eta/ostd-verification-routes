# 汇编规约的记法和格式

本文件规定 `specs/*.jsonl` 中每条规约的格式和记法。对象是 asterinas
`2912c5390` 中 OSTD 的 123 处汇编（`results/asm-classes.jsonl` 中 `kind` 为
`asm` 的行）。

## 每处汇编一条记录

每行一个 JSON 对象，`"kind": "site"`：

| 字段 | 类型 | 内容 |
| --- | --- | --- |
| `file`、`line`、`fn`、`what` | 与 `asm-classes.jsonl` 完全相同（`file` 相对于 `ostd/`） | 定位这处汇编 |
| `class`、`concept` | 同上 | 分类，照抄 |
| `summary` | 字符串 | 这段汇编实际做什么，一两句 |
| `rust_spec` | 对象 | 第一层：在 Rust 里相当于什么。见下文 |
| `compiler_contract` | 字符串数组 | 第二层：逐项核对 `asm!` 的操作数、`options`、clobber 与实际行为；`global_asm!` 则核对它导出的符号与 Rust 声明的调用约定 |
| `machine_spec` | 字符串 | 第三层：机器码一层的规约。一阶的可以写“同第一层，额外要求……”；高阶的写 Hoare 三元组 |
| `global_invariants` | 字符串数组 | 用到的全局不变量名字，必须在不变量表中定义 |
| `env_models` | 字符串数组 | 需要的环境模型，如 `isa:riscv:csr`、`device:gicv3`、`firmware:sbi` |
| `logic` | 枚举 | `none`、`first-order`、`separation`、`higher-order` 四选一，指机器码一层最少需要的逻辑 |
| `issues` | 对象数组 | 写规约时发现的问题，见下文；没有就写 `[]` |
| `confidence` | 枚举 | `read-all`（读完了这处汇编和直接调用者）或 `partial`（没读完，在 `notes` 里说明缺什么） |
| `notes` | 字符串 | 其他说明，可为空 |

`rust_spec` 的字段：

| 字段 | 内容 |
| --- | --- |
| `signature` | Rust 一侧的签名，或者“内联在 `fn` 中”，或者导出符号的 `extern` 声明 |
| `consumes` | 调用前交出的 ghost 资源 |
| `produces` | 返回后得到的 ghost 资源 |
| `requires` | 前置条件 |
| `ensures` | 后置条件 |
| `effects` | 对 Rust 不可见状态的影响，如“写 `stvec`” |

`issues` 中每项：`{"kind": ..., "text": ..., "evidence": ...}`。`kind` 取
`defect`（汇编或声明有错）、`mismatch`（`asm!` 声明与实际行为不符，如该写的
clobber 没写）、`unstated`（依赖一条源码里没有写出的假设）、`unknown`
（缺少规范或模型，写不出）。`evidence` 写 `路径:行号`，可附规范章节。

## 不变量表

每行一个 JSON 对象，`"kind": "invariant"`：`name`、`statement`（陈述）、
`maintained_by`（哪些代码负责保持）、`relied_on_by`（哪些汇编依赖它）。
共用的不变量在 `specs/invariants.jsonl`。新增的写在自己组的文件里，名字用
`INV-` 开头的大写短横线形式，不要与已有的重复。

## 记法

`rust_spec` 用类 Verus 的记法，`machine_spec` 用类 Iris 的记法。

资源（线性的 ghost 令牌，不能复制）：

| 记法 | 含义 |
| --- | --- |
| `Mem(p, n)` | 拥有 Rust 内存 `[p, p+n)`，可读写 |
| `MemRO(p, n)` | 只读的共享份额 |
| `UserMem(as, va, n)` | 用户地址空间 `as` 中的 `[va, va+n)`，访问可能缺页 |
| `SysReg(r, v)` | 系统寄存器 `r` 的值为 `v`，拥有写它的权利 |
| `Dev(d, s)` | 设备 `d` 处于抽象状态 `s` |
| `IrqOff` | 本 CPU 的中断已关 |
| `Running(t)`、`Suspended(t, k)` | 见 `docs/switch-spec.md` |
| `PT(root, m)` | 以 `root` 为根的页表表示映射 `m` |
| `Tlb(cpu, S)` | `cpu` 的 TLB 中可能缓存的映射集合 `S` |
| `CpuLocal(cpu)` | 本 CPU 的 CPU-local 区域 |

机器码一层的记法：`{P} code {Q}` 是 Hoare 三元组；`∗` 分离合取；`-∗` 分离蕴涵；
`▷` later；`□` 持久；`wp (pc := a, …) {Q}` 从给定寄存器状态执行的最弱前置条件；
`r = v` 指寄存器 `r` 的值；`[a] ↦ v` 指内存。

## 例子

RISC-V 的任务切换见 `specs/task-switch-riscv.jsonl`，它是按
`docs/switch-spec.md` 填写的，可以照着写。
