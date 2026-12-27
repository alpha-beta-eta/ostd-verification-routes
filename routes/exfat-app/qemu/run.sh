#!/bin/bash
# run.sh [kernel name...]: application-level checks on Asterinas kernels and on Linux (kernel name "linux").
here=$(cd "$(dirname "$0")" && pwd); q=~/routes/night/q; w=$q/app; mkdir -p $w/root; cd $w || exit 1
gcc -O1 -static -w -o root/init $here/init.c || exit 1
(cd root; echo init | cpio -o -H newc --quiet) > rd.cpio
truncate -s 0 base.img; truncate -s 6M base.img; mkfs.exfat base.img > /dev/null
one() { o=$w/$1-$2; cp base.img $o.img
  if [ $1 = linux ]; then l=$(losetup -f --show $o.img); m=$(mktemp -d); timeout 60 root/init $2 $l $m > $o.log 2>&1; losetup -d $l; rmdir $m
  else RD=$w/rd.cpio bash $here/../../exfat-qemu/vm.sh $q/k/$1.elf $2 $o.img $o.log; fi
  { echo "== $1 $2"; grep -a '^R \|anicked' $o.log | tr -d '\r'; } > $o.sum; }
ks="${*:-release fixed linux}"
for k in $ks; do for s in eoc part hole; do one $k $s & done; done; wait
for k in $ks; do for s in eoc part hole; do cat $k-$s.sum; done; done
