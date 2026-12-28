# x86 上用户态触发的两个内核崩溃

写汇编规约时发现的两个缺陷，在没有改动的发布版内核上复现。普通用户（`setuid(1000)` 之后）就能触发，
内核报 #GP 后 panic，整机停止。只记录在这里，没有报告上游。

RISC-V、Arm 和 LoongArch 上的六个缺陷复现在 [`xarch/`](xarch/README.md)。

| 场景 | 触发方式 | 出错的指令 | 结果 |
| --- | --- | --- | --- |
| `ok` | 进信号处理程序再返回，不改浮点状态（对照） | | 正常返回，`T survived` |
| `tls` | `clone(CLONE_SETTLS)`，TLS 基址为非规范地址 `0x8000000000000000` | `SuppUserContext::before_user_exec` 中写 FS.base（入口在 `clone.rs:709`） | #GP，panic |
| `mxcsr` | 在信号处理程序里把 FXSAVE 区的 MXCSR 保留位置 1，再 `rt_sigreturn` | `core::arch::x86_64::_xrstor64`（`rt_sigreturn.rs:49` 恢复的浮点状态） | #GP，panic |
| `xbv` | 在信号处理程序里把 XSAVE 头的 XSTATE_BV 第 62 位（不在 XCR0 中）置 1，再 `rt_sigreturn` | 同上 | #GP，panic |

出错指令由 `addr2line` 对内核 ELF 查得。panic 信息中的 `trapframe.rip` 和回溯见 `logs/`。

## 文件

| 文件 | 内容 |
| --- | --- |
| `init.c` | 作为 `/init` 运行的测试程序，参数选场景 |
| `vm.sh` | 启动一次 QEMU（KVM，`-cpu host`） |
| `run.sh` | 编译 `init.c`、打包 initramfs，四个场景各启动一次 |
| `logs/*.log` | 2026-12-27 原始运行的控制台输出，去掉了颜色控制码 |

## 版本

| 对象 | 版本 |
| --- | --- |
| 内核 | asterinas `2912c5390`，release 构建的 ELF，sha256 `6ccb1935192583095ac6cebd191b0999a2f0bce546c9e110fe492b74f95a4a3a`。构建于 09:54:18，早于同一源码树中 exFAT 修复的第一处改动（09:55:03） |
| QEMU | 10.2.1 |
| gcc | 15.2.0（静态链接 glibc） |
| CPU | AMD Ryzen 9 7945HX，经 KVM |

## 复现

```bash
bash run.sh /path/to/release.elf out
# ok     T survived
# tls    [     0.019] ERROR : Uncaught panic:
# mxcsr  [     0.017] ERROR : Uncaught panic:
# xbv    [     0.016] ERROR : Uncaught panic:
```

上面是 2026-12-27 用 `run.sh` 重跑的输出，结果与 `logs/` 中的原始运行一致。
