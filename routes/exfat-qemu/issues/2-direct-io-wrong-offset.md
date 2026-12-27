<!-- Title: exFAT: `O_DIRECT` reads and writes use the wrong disk offset and overwrite other files -->
<!-- Label: C-bug -->

### Describe the bug

[`read_direct_at`](https://github.com/asterinas/asterinas/blob/2912c53908ad0e910fa7659f3b4ba1cc6b1a2d0e/kernel/core/src/fs/fs_impls/exfat/inode.rs#L710-L711) and [`write_direct_at`](https://github.com/asterinas/asterinas/blob/2912c53908ad0e910fa7659f3b4ba1cc6b1a2d0e/kernel/core/src/fs/fs_impls/exfat/inode.rs#L832-L833) compute the position on disk as

```rust
Bid::from_offset(cur_cluster.cluster_id() as usize * cluster_size + cur_offset)
```

The first data cluster has number 2 and lies at `data_start_sector`, so this offset is wrong unless the data area happens to start exactly two clusters into the volume. A direct write therefore goes somewhere else on the disk. Depending on the cluster number, that is the area before the data clusters (which holds the FAT) or another file.

Reads and writes make the same mistake, so reading the data back with `O_DIRECT` looks correct. The damage shows up in buffered reads after a remount.

### To Reproduce

1. Create the image:

```sh
truncate -s 6M exfat.img
mkfs.exfat exfat.img
```

2. Attach `exfat.img` as a virtio-blk disk. Build the program below statically and run it as root: `./repro /dev/vda /mnt`.

The program writes `KEEP` with buffered I/O, syncs it, writes `DIRECT` with `O_DIRECT`, remounts, and checks both files.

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

static void do_mount(char **argv)
{
	if (mount(argv[1], argv[2], "exfat", 0, "") || chdir(argv[2])) {
		perror("mount");
		exit(1);
	}
}

static void check(const char *name, char expected)
{
	char buf[CLUSTER];
	long wrong = 0, total = 0;
	ssize_t n;
	int fd = open(name, O_RDONLY);

	while ((n = read(fd, buf, sizeof(buf))) > 0) {
		total += n;
		for (int i = 0; i < n; i++)
			wrong += buf[i] != expected;
	}
	close(fd);
	printf("%s: %ld of %ld bytes are wrong\n", name, wrong, total);
}

int main(int argc, char **argv)
{
	static char buf[CLUSTER] __attribute__((aligned(CLUSTER)));
	int fd;

	do_mount(argv);

	fd = open("KEEP", O_RDWR | O_CREAT, 0644);
	memset(buf, 'K', CLUSTER);
	for (int i = 0; i < 600; i++)
		write(fd, buf, CLUSTER);
	fsync(fd);
	close(fd);

	fd = open("DIRECT", O_RDWR | O_CREAT | O_DIRECT, 0644);
	memset(buf, 'D', CLUSTER);
	printf("direct write returned %zd\n", write(fd, buf, CLUSTER));
	close(fd);

	sync();
	chdir("/");
	if (umount(argv[2]))
		perror("umount");
	do_mount(argv);

	check("KEEP", 'K');
	check("DIRECT", 'D');
	return 0;
}
```

On Asterinas:

```text
direct write returned 4096
KEEP: 4096 of 2457600 bytes are wrong
DIRECT: 4096 of 4096 bytes are wrong
```

### Expected behavior

Both files keep their contents, as on Linux:

```text
direct write returned 4096
KEEP: 0 of 2457600 bytes are wrong
DIRECT: 0 of 4096 bytes are wrong
```

### Environment

- Asterinas main at `2912c5390`, x86-64, debug and release builds
- QEMU 10.2.1 with KVM, one CPU, virtio-blk disk
- Images made with `mkfs.exfat` from exfatprogs 1.3.2

### Additional context

`ExfatChain::physical_cluster_start_offset` already computes the right position. Using it in both functions makes the reproducer pass:

```diff
-                Bid::from_offset(cur_cluster.cluster_id() as usize * cluster_size + cur_offset);
+                Bid::from_offset(cur_cluster.physical_cluster_start_offset() + cur_offset);
```

This report was prepared with the help of an AI coding agent. The reproducer and the outputs above come from real runs.
