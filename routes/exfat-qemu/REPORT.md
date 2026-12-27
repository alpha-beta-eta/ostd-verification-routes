# 在 QEMU 中复现 exFAT 缺陷

2026-12-27。真实的 Asterinas 内核 `2912c5390`，debug 与 release 两种构建，QEMU 10.2.1，KVM，
单 CPU，virtio-blk 磁盘。用户态只有一个静态程序 `init.c`，磁盘镜像由 `mkfs.exfat` 1.3.2 生成。

八个场景都有明确结果，debug 与 release 的现象一致（panic 的措辞不同）。同一个程序和同样的
镜像在 Linux（WSL 内核 6.18.33.2）上全部正常；构造的坏镜像 `trunc` 没有在 Linux 上跑。
`fix.patch` 是最小修复，应用后除 `b512` 之外的七项现象消失（debug 与 release 构建都测过）。

| 场景 | 操作 | 星绽的结果 | Linux | 修复后 |
| --- | --- | --- | --- | --- |
| `frag` | 写满 6 MB 卷，隔一个清空一个小文件，再写一个 36 KB 的文件 | **内核 panic**：`bitmap.rs:167`，长度 128，下标 128 | 写入成功 | 写入成功 |
| `direct` | 用 `O_DIRECT` 写一个 4 KB 文件，重新挂载后读回 | 4,096 字节全错，**另一个文件被覆盖 4,096 字节** | 正常 | 正常 |
| `mirror` | FAT 紧贴数据区的 1 MB 卷；追加一次，重新挂载，新建一个文件 | `fsck` 报位图错误；**原有文件被覆盖 65,536 字节** | 正常 | 正常 |
| `small` | 挂载默认参数的 4 MB 卷 | 挂载失败，`EINVAL` | 正常 | 正常 |
| `tail` | 文件到达卷尾，别处有一个空闲簇，追加 4 KB | `EINVAL`；随后另一个文件能用掉这个空闲簇 | 追加成功 | 追加成功 |
| `trunc` | 起始簇为 `0xFFFFFFFF` 的镜像，`ftruncate(fd, 0)` | **内核 panic**：debug 是加法溢出，release 是 `bitmap.rs:343` 切片越界 | 没有测 | 返回 `EINVAL` |
| `b512` | 挂载 `mkfs.exfat -b 512` 的 1 MB 卷，新建一个文件 | 旧文件读出 1,024 个错字节，**并在磁盘上被覆盖 1,024 字节**；新文件在 Linux 里看不到 | 正常 | 没有修，仍然出错 |
| `tz` | 读取修改时间标为 UTC+8 的文件 | 得到 1700028800，差 16 小时 | 1699971200（正确） | 1699971200 |

## 原因

- `frag`：`adjust_head_pos` 用簇数作上界，却索引字节数组。只需要普通的文件操作。
- `direct`：`write_direct_at` 和 `read_direct_at` 用 `cluster_id * cluster_size` 作物理位置，
  漏了减 2 和数据区起点。读写错在同一处，所以不重新挂载时读回来是对的，问题被掩盖。
  这是准备复现时读代码发现的，不是证明找到的。
- `mirror`：`num_fat_sectors == 2` 应为 `num_fats == 2`。
- `small`：元数据页缓存的大小是 `num_clusters * cluster_size`，没有计入数据区起点。大写表落在
  缓存之外，读越界不报错，于是校验和不符。默认参数下 4 MB 卷失败，5、6、8、16、64 MB 正常。
- `tail`：`is_cluster_range_unused(..)?` 对超出卷尾的范围返回错误。
- `trunc`：`set_unused` 计算 `cluster + 1`。
- `b512`：数据区从第 26 扇区开始，没有按 4 KB 对齐，而文件和目录按 4 KB 块读写，位置被向下取整。
- `tz`：`adjust_time_zone` 对东区也加偏移，应当减。

## 更正先前的说法

- 先前说 `mkfs.exfat -b 512` 的小卷会因 `num_fat_sectors` 写坏。这种卷确实满足那个条件，但它们先被
  `b512` 的对齐问题破坏。`mirror` 用的是另一种布局：把 FAT 从第 24 扇区移到第 30 扇区，使它紧贴
  已对齐的数据区。`fsck.exfat` 判定为 clean，但我们没有见过哪个工具默认生成它。所以这个缺陷
  是真的，实际触发的机会比先前说的小。
- 先前把页缓存大小列为“只凭阅读”的次要问题。它会让默认参数的 4 MB 卷挂载不上。

## 公开情况

按关键词搜索过上游的 issue 和 PR，这八项都没有查到专门的记录。查不到不等于没有。
[PR #3867](https://github.com/asterinas/asterinas/pull/3867) 会拒绝 `trunc` 的镜像。
已关闭的重构 PR [#3603](https://github.com/asterinas/asterinas/pull/3603) 替换了这些代码。

测试时避开了两个已公开的问题：小写文件名的散列错误（#4612，所以文件名都用大写），
以及删除文件不回收空间（#3424，所以用截断释放空间）。

## 上游 issue 草稿

`issues/` 里每个缺陷一份，英文，按上游的 Bug Report 模板写。**都没有发布，目前决定先不发（2026-12-27）。** 草稿中的复现程序和
输出由 `check_issues.sh` 直接从草稿里抽取、运行并核对。第一行注释是标题，发布时去掉。

## 局限

- `regress.sh` 跑了星绽自己的回归测试中用到 `/exfat` 的四项（`fdatasync`、普通与 `O_DIRECT` 的
  `empty_write`、`read_eof`），修复前后、debug 与 release 都通过，结果在 `results/regress.txt`。
  它们本来就没有碰到这八个缺陷，所以只能说明修复没有弄坏这几项，覆盖面很小。
- CI 还会在 exFAT 上跑 gVisor 等一致性测试，我们没有跑。`fix.patch` 也没有附带新的回归测试，
  还不是可以提交的补丁。
- 只测了 x86-64、单 CPU。没有测并发。

## 复现

在 WSL 中，内核放在 `~/routes/night/q/k/{debug,release,fixed,fixed-release}.elf`：

```bash
bash prep.sh          # 编译 init，生成镜像
bash run.sh debug     # 八个场景并行，约 15 秒；换成 release 或 fixed 同理
bash linux.sh         # Linux 对照
bash regress.sh       # 星绽自己的四项 exFAT 回归测试
```

内核用同一工作树里的 osdk 编译（`OSDK_LOCAL_DEV=1 cargo install --path osdk`），命令是
`cargo osdk build --boot-method vmm-direct --grub-boot-protocol multiboot`，release 加 `--release`，
并设 `VDSO_LIBRARY_DIR`。输出在 `results/`。
