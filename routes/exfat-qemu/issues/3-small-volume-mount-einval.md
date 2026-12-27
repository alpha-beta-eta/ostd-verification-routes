<!-- Title: exFAT: mounting a 4 MiB volume made by `mkfs.exfat` fails with `EINVAL` -->
<!-- Label: C-bug -->

### Describe the bug

A 4 MiB volume created by `mkfs.exfat` with default options cannot be mounted. Volumes of 5, 6, 8, 16 and 64 MiB mount fine.

[`ExfatFs::open`](https://github.com/asterinas/asterinas/blob/2912c53908ad0e910fa7659f3b4ba1cc6b1a2d0e/kernel/core/src/fs/fs_impls/exfat/fs.rs#L83) sizes the metadata page cache as

```rust
let fs_size = super_block.num_clusters as usize * super_block.cluster_size as usize;
```

but the cache is indexed by the offset from the start of the volume, so its size must also cover the area before the first data cluster. By default `mkfs.exfat` puts the data area at 2 MiB. On a 4 MiB volume `fs_size` is then 514 * 4096 = 2,105,344 bytes, and the up-case table at 2 MiB + 4096 extends past that. Reading beyond the end of the cache does not report an error, the buffer stays partly zero, and `load_table_from_dentry` fails with "invalid checksum".

The same applies to any volume where metadata lies beyond `num_clusters * cluster_size`.

### To Reproduce

1. Create the image:

```sh
truncate -s 4M exfat.img
mkfs.exfat exfat.img
```

2. Attach `exfat.img` as a virtio-blk disk. Build the program below statically and run it as root: `./repro /dev/vda /mnt`.

```c
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <unistd.h>

#define CLUSTER 4096

int main(int argc, char **argv)
{
	int ret = mount(argv[1], argv[2], "exfat", 0, "");

	printf("mount: %s\n", ret ? strerror(errno) : "ok");
	return ret;
}
```

On Asterinas:

```text
mount: Invalid argument
```

### Expected behavior

The volume mounts, as on Linux:

```text
mount: ok
```

### Environment

- Asterinas main at `2912c5390`, x86-64, debug and release builds
- QEMU 10.2.1 with KVM, one CPU, virtio-blk disk
- Images made with `mkfs.exfat` from exfatprogs 1.3.2

### Additional context

Computing the size as the end of the data area, both here and in `ExfatFs::fs_size`, makes the volume mount:

```rust
data_start_sector * sector_size + (num_clusters - EXFAT_RESERVED_CLUSTERS) * cluster_size
```

It may also be worth returning an error when a metadata read or write falls outside the cache.

This report was prepared with the help of an AI coding agent. The reproducer and the outputs above come from real runs.
