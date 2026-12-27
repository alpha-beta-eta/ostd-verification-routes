<!-- Title: exFAT: writing a file on a fragmented volume panics the kernel in `ExfatBitmap::adjust_head_pos` -->
<!-- Label: C-bug -->

### Describe the bug

Allocating more than 8 clusters at once can panic the kernel with an index out of bounds. It needs no crafted image, only ordinary writes on a fragmented volume.

[`ExfatBitmap::adjust_head_pos`](https://github.com/asterinas/asterinas/blob/2912c53908ad0e910fa7659f3b4ba1cc6b1a2d0e/kernel/core/src/fs/fs_impls/exfat/bitmap.rs#L158-L179) walks the allocation bitmap byte by byte, but its loop is bounded by the number of clusters instead of the number of bytes:

```rust
while cur_unit_index < total_cluster_num {
    let leading_zeros = bytes[cur_unit_index as usize].leading_zeros();
```

The loop moves on while the highest bit of the current byte is set. If that holds for every byte from the starting position to the end of the bitmap, the index runs past the end.

### To Reproduce

1. Create the image:

```sh
truncate -s 6M exfat.img
mkfs.exfat exfat.img
```

2. Attach `exfat.img` as a virtio-blk disk. Build the program below statically and run it as root: `./repro /dev/vda /mnt`.

The program fills the volume with one-cluster files, empties every other file, and then writes 36 KiB to one of the empty files.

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
	static char buf[9 * CLUSTER];
	char name[32];
	int fd, n;

	if (mount(argv[1], argv[2], "exfat", 0, "") || chdir(argv[2])) {
		perror("mount");
		return 1;
	}

	for (n = 0;; n++) {
		snprintf(name, sizeof(name), "F%d", n);
		fd = open(name, O_RDWR | O_CREAT, 0644);
		if (fd < 0 || write(fd, buf, CLUSTER) != CLUSTER)
			break;
		close(fd);
	}
	printf("%d files, then: %s\n", n, strerror(errno));

	/* Empty every other file. The last one keeps its cluster. */
	for (int i = n - 2; i >= 0; i -= 2) {
		snprintf(name, sizeof(name), "F%d", i);
		truncate(name, 0);
	}

	snprintf(name, sizeof(name), "F%d", n % 2);
	fd = open(name, O_RDWR);
	printf("writing %zu bytes to %s\n", sizeof(buf), name);
	fflush(stdout);
	printf("write returned %zd\n", write(fd, buf, sizeof(buf)));
	return 0;
}
```

### Expected behavior

The search finds no contiguous range, the allocation falls back to a FAT chain, and the write succeeds. Linux does this:

```text
997 files, then: No space left on device
writing 36864 bytes to F1
write returned 36864
```

### Logs

On Asterinas (release builds panic too):

```text
997 files, then: No space left on device
writing 36864 bytes to F1
[    13.275] ERROR : Uncaught panic:
	index out of bounds: the len is 128 but the index is 128
	at kernel/core/src/fs/fs_impls/exfat/bitmap.rs:167
```

### Environment

- Asterinas main at `2912c5390`, x86-64, debug and release builds
- QEMU 10.2.1 with KVM, one CPU, virtio-blk disk
- Images made with `mkfs.exfat` from exfatprogs 1.3.2

### Additional context

Bounding the loop by the length of the bitmap makes the reproducer pass:

```diff
-        while cur_unit_index < total_cluster_num {
+        while (cur_unit_index as usize) < bytes.len() {
```

#4452 is about another function in the same search and does not cover this panic.

The bug was found while verifying an extracted copy of this function with Verus.

This report was prepared with the help of an AI coding agent. The reproducer and the outputs above come from real runs.
