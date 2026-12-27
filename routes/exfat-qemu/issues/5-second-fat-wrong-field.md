<!-- Title: exFAT: `num_fat_sectors == 2` is checked instead of `num_fats == 2`, which can corrupt the allocation bitmap -->
<!-- Label: C-bug -->

### Describe the bug

[`ExfatSuperBlock::try_from`](https://github.com/asterinas/asterinas/blob/2912c53908ad0e910fa7659f3b4ba1cc6b1a2d0e/kernel/core/src/fs/fs_impls/exfat/super_block.rs#L82-L84) decides whether the volume has a second FAT by looking at the wrong field:

```rust
if block.num_fat_sectors == 2 {
    block.fat2_start_sector += block.num_fat_sectors as u64;
}
```

`num_fat_sectors` is the length of one FAT in sectors. The number of FATs is `num_fats` in the boot sector. This has two effects:

- **One FAT that is two sectors long:** `write_next_fat` also writes every entry to the two sectors after the FAT. If the data area starts there, the write lands in cluster 2, which usually holds the allocation bitmap. After a remount, clusters in use can appear free, and new files overwrite old ones.
- **Two FATs of any other length:** the second FAT is never updated. I only read the code for this case.

### To Reproduce

The first case needs a volume whose FAT ends exactly where the data area starts. The exFAT specification allows this layout and `fsck.exfat` reports the image as clean, but `mkfs.exfat` leaves a gap by default, so the script below moves the FAT.

1. Save this as `move_fat.py`:

```python
import struct, sys

img = bytearray(open(sys.argv[1], "rb").read())
fat, length, data = struct.unpack_from("<III", img, 80)
new = data - length
assert length == 2 and new >= fat + length

entries = img[fat * 512:(fat + length) * 512]
img[fat * 512:(fat + length) * 512] = bytes(length * 512)
img[new * 512:data * 512] = entries

for boot in (0, 12 * 512):  # main and backup boot regions
    struct.pack_into("<I", img, boot + 80, new)
    s = 0
    for i in range(11 * 512):
        if i not in (106, 107, 112):
            s = ((s << 31 | s >> 1) + img[boot + i]) & 0xFFFFFFFF
    img[boot + 11 * 512:boot + 12 * 512] = struct.pack("<I", s) * 128

open(sys.argv[1], "wb").write(img)
```

2. Create the image:

```sh
truncate -s 1M exfat.img
mkfs.exfat -b 4K -c 4K exfat.img
python3 move_fat.py exfat.img
fsck.exfat -n exfat.img
```

3. Attach `exfat.img` as a virtio-blk disk. Build the program below statically and run it as root: `./repro /dev/vda /mnt`.

Appending to `A` turns it into a FAT chain, so FAT entries are written. `C` is created after a remount.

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

static char buf[240 * CLUSTER];

static void do_mount(char **argv)
{
	if (mount(argv[1], argv[2], "exfat", 0, "") || chdir(argv[2])) {
		perror("mount");
		exit(1);
	}
}

static void remount(char **argv)
{
	sync();
	chdir("/");
	if (umount(argv[2]))
		perror("umount");
	do_mount(argv);
}

static void append(const char *name, char byte, size_t len)
{
	int fd = open(name, O_RDWR | O_CREAT | O_APPEND, 0644);

	memset(buf, byte, len);
	printf("append %zu bytes to %s: %zd\n", len, name, write(fd, buf, len));
	close(fd);
}

static void check_b(void)
{
	long wrong = 0;
	int fd = open("B", O_RDONLY);
	ssize_t n = read(fd, buf, sizeof(buf));

	for (ssize_t i = 0; i < n; i++)
		wrong += buf[i] != 'B';
	close(fd);
	printf("B: %ld of %zd bytes are wrong\n", wrong, n);
}

int main(int argc, char **argv)
{
	do_mount(argv);
	append("A", 'A', CLUSTER);
	append("B", 'B', 240 * CLUSTER);
	append("A", 'A', CLUSTER);
	remount(argv);
	check_b();
	append("C", 'C', 16 * CLUSTER);
	remount(argv);
	check_b();
	return 0;
}
```

On Asterinas:

```text
append 4096 bytes to A: 4096
append 983040 bytes to B: 983040
append 4096 bytes to A: 4096
B: 0 of 983040 bytes are wrong
append 65536 bytes to C: 65536
B: 65536 of 983040 bytes are wrong
```

### Expected behavior

`B` is untouched. The volume has only 6 free clusters when `C` is written, so that write should be short or fail. On Linux:

```text
append 4096 bytes to A: 4096
append 983040 bytes to B: 983040
append 4096 bytes to A: 4096
B: 0 of 983040 bytes are wrong
append 65536 bytes to C: 24576
B: 0 of 983040 bytes are wrong
```

### Environment

- Asterinas main at `2912c5390`, x86-64, debug and release builds
- QEMU 10.2.1 with KVM, one CPU, virtio-blk disk
- Images made with `mkfs.exfat` from exfatprogs 1.3.2

### Additional context

Suggested fix, which makes the reproducer pass:

```diff
-        if block.num_fat_sectors == 2 {
+        if sector.num_fats == 2 {
```

The bug was found while verifying an extracted copy of this code with Verus.

This report was prepared with the help of an AI coding agent. The reproducer and the outputs above come from real runs.
