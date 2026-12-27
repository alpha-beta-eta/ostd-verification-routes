<!-- Title: exFAT: `ftruncate` on a file with start cluster `0xFFFFFFFF` panics the kernel -->
<!-- Label: C-bug -->

### Describe the bug

On a crafted image, a file whose stream entry has `start_cluster = 0xFFFFFFFF` can be opened, and truncating it to zero panics the kernel.

`remove_cluster_fat` passes the start cluster to [`ExfatBitmap::set_unused`](https://github.com/asterinas/asterinas/blob/2912c53908ad0e910fa7659f3b4ba1cc6b1a2d0e/kernel/core/src/fs/fs_impls/exfat/bitmap.rs#L79-L81), which computes `cluster..cluster + 1`:

- In debug builds the addition overflows and panics.
- In release builds the range becomes `0xFFFFFFFF..0`. `is_cluster_range_valid` accepts it, because it only compares the start with the lower bound and the end with the upper bound. `write_to_disk` then slices the bitmap out of range and panics.

### To Reproduce

1. Save this as `add_file.py`:

```python
import struct, sys

def add_empty_entry(path, name, tz, flags, start, size):
    """Add a file entry to the root directory. `name` must be upper-case ASCII."""
    img = bytearray(open(path, "rb").read())
    data, _, root = struct.unpack_from("<III", img, 88)
    cluster = 512 << img[109]
    pos = data * 512 + (root - 2) * cluster
    while img[pos] != 0:
        pos += 32

    raw = name.encode("utf-16-le")
    name_hash = 0
    for byte in raw:
        name_hash = ((name_hash << 15 | name_hash >> 1) + byte) & 0xFFFF
    # 2023-11-14 22:13:20
    stamp = (43 << 9 | 11 << 5 | 14) << 16 | 22 << 11 | 13 << 5 | 10
    entry = bytearray(96)
    struct.pack_into("<BBHHHIII", entry, 0, 0x85, 2, 0, 0x20, 0, stamp, stamp, stamp)
    entry[22:25] = bytes([tz] * 3)
    struct.pack_into("<BBBBHHQIIQ", entry, 32, 0xC0, flags, 0, len(name),
                     name_hash, 0, size, 0, start, size)
    struct.pack_into("<BB", entry, 64, 0xC1, 0)
    entry[66:66 + len(raw)] = raw
    checksum = 0
    for i, byte in enumerate(entry):
        if i not in (2, 3):
            checksum = ((checksum << 15 | checksum >> 1) + byte) & 0xFFFF
    struct.pack_into("<H", entry, 2, checksum)
    img[pos:pos + 96] = entry
    open(path, "wb").write(img)

add_empty_entry(sys.argv[1], "VICTIM", tz=0x80, flags=1, start=0xFFFFFFFF, size=4096)
```

2. Create the image:

```sh
truncate -s 6M exfat.img
mkfs.exfat exfat.img
python3 add_file.py exfat.img
```

3. Attach `exfat.img` as a virtio-blk disk. Build the program below statically and run it as root: `./repro /dev/vda /mnt`.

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
	int fd;

	if (mount(argv[1], argv[2], "exfat", 0, "") || chdir(argv[2])) {
		perror("mount");
		return 1;
	}
	fd = open("VICTIM", O_RDWR);
	printf("open: %s\n", fd < 0 ? strerror(errno) : "ok");
	fflush(stdout);
	printf("ftruncate: %s\n", ftruncate(fd, 0) ? strerror(errno) : "ok");
	return 0;
}
```

### Expected behavior

The kernel returns an error and keeps running.

### Logs

Debug build:

```text
open: ok
[     0.050] ERROR : Uncaught panic:
	attempt to add with overflow
	at kernel/core/src/fs/fs_impls/exfat/bitmap.rs:80
```

Release build:

```text
open: ok
[     0.019] ERROR : Uncaught panic:
	range start index 536870911 out of range for slice of length 128
	at kernel/core/src/fs/fs_impls/exfat/bitmap.rs:343
```

### Environment

- Asterinas main at `2912c5390`, x86-64, debug and release builds
- QEMU 10.2.1 with KVM, one CPU, virtio-blk disk
- Images made with `mkfs.exfat` from exfatprogs 1.3.2

### Additional context

#3867 validates the start cluster and should reject such an entry, but it does not mention this panic. This reproducer could serve as an extra test for it. I have not run it on that branch.

Using `checked_add` in `set_used` and `set_unused` and returning `EINVAL` on overflow also stops the panic. `is_cluster_range_valid` could additionally reject ranges whose start is greater than their end.

The bug was found while verifying an extracted copy of this code with Verus.

This report was prepared with the help of an AI coding agent. The reproducer and the outputs above come from real runs.
