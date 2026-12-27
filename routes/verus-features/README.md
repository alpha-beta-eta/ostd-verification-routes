# Verus 支持哪些 Rust 特性

每种写法一个小文件, `bash run.sh` (WSL, 约十几秒) 逐个检查, 输出在 `result.txt`. Verus `0.2026.12.20.7c69201`.

| 写法 | 结果 |
|---|---|
| `&dyn T`, `&mut dyn T`, `&'static dyn T`, `Box<dyn T>`, `Arc<dyn T>`, `Vec<Box<dyn T>>` | 支持, 能用 trait 上的规约 |
| `dyn T + Send + Sync`, 泛型 trait, 父 trait 的方法, 向上转换, 带 `where Self: Sized` 方法的 trait | 支持 |
| `impl Trait` 返回值, `async fn`, 泛型闭包参数 | 支持 (只试了最简单的例子) |
| `dyn Fn`, `dyn FnMut` | 不支持 |
| `dyn Any` | 不支持, 声明为外部 trait 也不行 |
| `asm!` | 报错. `global_asm!` 被跳过而不提示, 见 `docs/feasibility.md` |

asterinas `2912c5390` 中按文本搜索 (含注释): 内核 1,344 处 `dyn`, 其中 `dyn Any` 40, `dyn Fn*` 36; OSTD 154 处, 分别为 9 和 9.
小例子通过只说明工具接受这种写法, 不说明大模块容易证明.
