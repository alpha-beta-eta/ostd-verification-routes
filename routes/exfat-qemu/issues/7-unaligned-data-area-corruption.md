<!-- Title: exFAT: volumes whose data area is not 4 KiB aligned are misread and corrupted -->
<!-- Label: C-bug -->

### Describe the bug

If the data area of a volume does not start on a 4 KiB boundary, file and directory I/O goes to the wrong place, and writes damage existing files. Such volumes are legal, for example `mkfs.exfat -b 512` creates a 1 MiB volume whose data area starts at sector 26.

`ExfatInode::submit_read_bio` and [`submit_write_bio`](https://github.com/asterinas/asterinas/blob/2912c53908ad0e910fa7659f3b4ba1cc6b1a2d0e/kernel/core/src/fs/fs_impls/exfat/inode.rs#L193-L200) convert the byte offset with

```rust
BlockId::from_offset(sector_id * inner.fs().sector_size())
```

A `BlockId` counts 4 KiB blocks, so the offset is rounded down. In this example every access to a file or directory lands 1,024 bytes too early. The volume still mounts, because the FAT, the bitmap and the up-case table go through the metadata cache, which is byte-addressed.

### To Reproduce

1. On Linux, create an image with one file:

```sh
truncate -s 1M exfat.img
mkfs.exfat -b 512 -c 4K exfat.img
mkdir -p mnt
sudo mount -o loop exfat.img mnt
head -c 8192 /dev/zero | tr '\0' H | sudo tee mnt/HELLO > /dev/null
sudo umount mnt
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
	static char buf[2 * CLUSTER];
	long wrong = 0;
	ssize_t n;
	int fd;

	if (mount(argv[1], argv[2], "exfat", 0, "") || chdir(argv[2])) {
		perror("mount");
		return 1;
	}

	fd = open("HELLO", O_RDONLY);
	n = read(fd, buf, sizeof(buf));
	for (ssize_t i = 0; i < n; i++)
		wrong += buf[i] != 'H';
	close(fd);
	printf("HELLO: %ld of %zd bytes are wrong\n", wrong, n);

	fd = open("NEW", O_RDWR | O_CREAT, 0644);
	memset(buf, 'N', CLUSTER);
	printf("write NEW: %zd\n", write(fd, buf, CLUSTER));
	close(fd);

	sync();
	chdir("/");
	if (umount(argv[2]))
		perror("umount");
	return 0;
}
```

On Asterinas:

```text
HELLO: 1024 of 8192 bytes are wrong
write NEW: 4096
```

3. Mount the image on Linux again. `NEW` is missing, and `HELLO` now has 1,024 wrong bytes on disk.

### Expected behavior

Asterinas either supports such volumes or refuses to mount them. On Linux the program prints the following, and both files are intact afterwards:

```text
HELLO: 0 of 8192 bytes are wrong
write NEW: 4096
```

### Environment

- Asterinas main at `2912c5390`, x86-64, debug and release builds
- QEMU 10.2.1 with KVM, one CPU, virtio-blk disk
- Images made with `mkfs.exfat` from exfatprogs 1.3.2

### Additional context

Until sub-page block I/O is available, rejecting volumes where `data_start_sector * sector_size` is not a multiple of 4096 would prevent the data loss. #3604 lists the lack of sub-page block I/O for clusters smaller than a page. This is a different trigger, since the clusters here are 4 KiB, but it may share the solution.

This report was prepared with the help of an AI coding agent. The reproducer and the outputs above come from real runs.
