<!-- Title: exFAT: appending to a contiguous file at the end of the volume fails with `EINVAL` -->
<!-- Label: C-bug -->

### Describe the bug

When a contiguous file ends near the last cluster of the volume, appending to it fails with `EINVAL`, even though free clusters exist elsewhere.

[`ExfatChain::extend_clusters`](https://github.com/asterinas/asterinas/blob/2912c53908ad0e910fa7659f3b4ba1cc6b1a2d0e/kernel/core/src/fs/fs_impls/exfat/fat.rs#L316-L321) checks whether the clusters right after the file are free:

```rust
if bitmap.is_cluster_range_unused(clusters.clone())? {
    // Considering that the following clusters may be out of range, we should deal with this error here(just turn to fat allocation)
```

The comment describes the intended behavior, but `is_cluster_range_unused` returns `EINVAL` for a range past the end of the volume, and `?` passes that error to the user instead of falling back to FAT allocation.

### To Reproduce

1. Create the image:

```sh
truncate -s 6M exfat.img
mkfs.exfat exfat.img
```

2. Attach `exfat.img` as a virtio-blk disk. Build the program below statically and run it as root: `./repro /dev/vda /mnt`.

The program lets `B` grow to the end of the volume, frees one cluster by emptying `A`, and appends to `B`.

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
	static char buf[CLUSTER];
	int a, b;

	if (mount(argv[1], argv[2], "exfat", 0, "") || chdir(argv[2])) {
		perror("mount");
		return 1;
	}

	a = open("A", O_RDWR | O_CREAT, 0644);
	b = open("B", O_RDWR | O_CREAT, 0644);
	write(a, buf, CLUSTER);
	while (write(b, buf, CLUSTER) == CLUSTER)
		;
	printf("volume full: %s\n", strerror(errno));

	/* Free one cluster at the start of the volume. */
	ftruncate(a, 0);

	if (write(b, buf, CLUSTER) == CLUSTER)
		printf("append to B: ok\n");
	else
		printf("append to B: %s\n", strerror(errno));
	return 0;
}
```

On Asterinas:

```text
volume full: No space left on device
append to B: Invalid argument
```

### Expected behavior

The file switches to a FAT chain and uses the free cluster, as on Linux:

```text
volume full: No space left on device
append to B: ok
```

### Environment

- Asterinas main at `2912c5390`, x86-64, debug and release builds
- QEMU 10.2.1 with KVM, one CPU, virtio-blk disk
- Images made with `mkfs.exfat` from exfatprogs 1.3.2

### Additional context

Checking the range first makes the reproducer pass:

```diff
-            if bitmap.is_cluster_range_unused(clusters.clone())? {
+            if fs.is_cluster_range_valid(clusters.clone())
+                && bitmap.is_cluster_range_unused(clusters.clone())?
+            {
```

The bug was found while verifying an extracted copy of this code with Verus.

This report was prepared with the help of an AI coding agent. The reproducer and the outputs above come from real runs.
