#!/bin/bash
# Build the guest program, initramfs and images in ~/routes/night/q/w (WSL).
set -e
here=$(cd "$(dirname "$0")" && pwd); w=~/routes/night/q/w; mkdir -p $w/root $w/mnt; cd $w
gcc -O1 -static -o root/init "$here/init.c" -Wno-unused
(cd root; echo init | cpio -o -H newc --quiet) > initramfs.cpio
python3 -B "$here/img.py" img
modprobe exfat
# A file with a known time (later marked as local time in UTC+8), and the victim file.
cp img/default.img img/tz.img; cp img/default.img img/trunc.img
mount -o loop img/tz.img mnt; touch -d @1700000000 mnt/T; umount mnt
mount -o loop img/trunc.img mnt; head -c 4096 /dev/zero > mnt/VICTIM; umount mnt
mount -o loop img/b512.img mnt; head -c 8192 /dev/zero | tr "\\0" h > mnt/HELLO; umount mnt
python3 -B -c "import sys; sys.argv=['x','/tmp/unused']; sys.path.insert(0,'$here'); import img; from pathlib import Path; img.craft_start(Path('img/trunc.img'),0xFFFFFFFF); img.craft_tz(Path('img/tz.img'))"
for i in default small mirror b512 tz trunc; do echo "$i: $(fsck.exfat -n img/$i.img 2>&1 | tail -1)"; done
