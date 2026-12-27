<!-- Title: exFAT: timestamps with a positive UTC offset are converted in the wrong direction -->
<!-- Label: C-bug -->

### Describe the bug

exFAT stores local time together with its offset from UTC. To get UTC, a positive offset has to be subtracted. [`DosTimestamp::adjust_time_zone`](https://github.com/asterinas/asterinas/blob/2912c53908ad0e910fa7659f3b4ba1cc6b1a2d0e/kernel/core/src/fs/fs_impls/exfat/utils.rs#L160-L166) adds it:

```rust
if time_zone <= 0x3F {
    sec + Self::time_zone_sec(time_zone)
} else {
    sec + Self::time_zone_sec(0x80_u8 - time_zone)
}
```

Files written by a system that records local time east of UTC therefore show a time that is wrong by twice the offset. The branch for negative offsets is correct.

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

# 0x80 marks the offset as valid, 32 means 32 * 15 minutes = UTC+8.
add_empty_entry(sys.argv[1], "FILE", tz=0x80 | 32, flags=1, start=0, size=0)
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
	struct stat st;

	if (mount(argv[1], argv[2], "exfat", 0, "") || chdir(argv[2]) ||
	    stat("FILE", &st)) {
		perror("mount or stat");
		return 1;
	}
	printf("mtime %lld\n", (long long)st.st_mtime);
	return 0;
}
```

On Asterinas:

```text
mtime 1700028800
```

### Expected behavior

The file was modified at 22:13:20 in UTC+8, which is 14:13:20 UTC or 1699971200. Linux prints:

```text
mtime 1699971200
```

### Environment

- Asterinas main at `2912c5390`, x86-64
- QEMU 10.2.1 with KVM, one CPU, virtio-blk disk
- Image made with `mkfs.exfat` from exfatprogs 1.3.2

### Additional context

Suggested fix, which makes the reproducer print the expected value:

```diff
         if time_zone <= 0x3F {
-            sec + Self::time_zone_sec(time_zone)
+            sec.saturating_sub(Self::time_zone_sec(time_zone))
         } else {
```

This report was prepared with the help of an AI coding agent. The reproducer and the outputs above come from real runs.
