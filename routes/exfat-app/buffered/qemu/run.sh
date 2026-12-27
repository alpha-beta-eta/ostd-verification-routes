#!/bin/bash
# run.sh [kernel...]: buffered I/O checks on Asterinas kernels (~/routes/night/q/k/*.elf) and on Linux ("linux").
# release: unmodified kernel. app: O_DIRECT position and last-cluster defects fixed (../../qemu/direct-fix.patch), rest unmodified.
here=$(cd "$(dirname "$0")" && pwd); q=~/routes/night/q; w=$q/buf; mkdir -p $w/root; cd $w || exit 1
gcc -O1 -static -w -o root/init $here/init.c || exit 1
(cd root; echo init | cpio -o -H newc --quiet) > rd.cpio
truncate -s 0 base.img; truncate -s 6M base.img; mkfs.exfat base.img > /dev/null
l=$(losetup -f --show base.img); m=$(mktemp -d); mount -t exfat $l $m && head -c 100 /dev/zero | tr '\0' 'a' > $m/P; umount $m; losetup -d $l; rmdir $m
ss="${SS:-direct append append-cached fault}"
one() { o=$w/$1-$2; cp base.img $o.img
  if [ $1 = linux ]; then l=$(losetup -f --show $o.img); m=$(mktemp -d); timeout 60 root/init $2 $l $m > $o.log 2>&1; losetup -d $l; rmdir $m
  else RD=$w/rd.cpio bash $here/../../../exfat-qemu/vm.sh $q/k/$1.elf $2 $o.img $o.log; fi
  { echo "== $1 $2"; grep -a '^R \|anicked' $o.log | tr -d '\r'; } > $o.sum; }
ks="${*:-release app linux}"
for k in $ks; do for s in $ss; do one $k $s & done; done; wait
for k in $ks; do for s in $ss; do cat $k-$s.sum; done; done
