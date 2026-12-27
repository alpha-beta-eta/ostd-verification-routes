# 应用层规约，扩到普通（带缓存的）读写。实验前写定，不得削弱

`base.rs` 是已完成的 `O_DIRECT` 证明。要加上 `inode.rs` 的 `read_at`、`write_at`（没有 `O_DIRECT` 标志的读写）、
页缓存回写和读入所走的 `submit_read_bio`、`submit_write_bio`、`get_sector_id`、`get_physical_cluster`，以及 `sync_data`。

`files(v)`：应用看到的每个文件的内容，即缓存中有的页取缓存，没有的取磁盘。

- B1 `pwrite_buffered(v, f, off, data)`：**任意**偏移和长度（off + len <= i64::MAX）。成功时返回 `data.len()`，`files[f]` 变成
  `splice(旧内容, off, data)`；不论成败，其他文件不变，`wf` 保持。写入范围在文件之内且设备正常、内存可访问时一定成功。
- B2 `pread_buffered(v, f, off, n)`：成功时返回 `slice(files[f], off, n)`；设备正常、内存可访问时一定成功。
- B3 `fsync(v, f)`：成功后，只看磁盘上的字节也得到同样的 `files[f]`；不论成败，`files` 不变。
- B4 混用：B1 至 B3 与已有的直接读写 `pwrite`、`pread` 可以按任意顺序交替调用，规约都成立。
- 顶层定理：`save_and_load_buffered`（写、读，任意偏移），以及 `save_sync_load`（带缓存写、fsync、丢弃缓存、直接读，对齐的情形），
  读出的都等于写入的，其他文件不变。

页缓存（`vm/page_cache`）本身可以作为可信规约，但必须按它的源码写，逐条注明 `file:line`，并说明源码不支持的地方。
不包括：并发、断电、目录项写回、mmap。
