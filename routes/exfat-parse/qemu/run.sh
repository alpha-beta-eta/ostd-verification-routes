#!/bin/bash
# Boot each crafted image on the debug and release kernels built for ../../exfat-qemu; print a summary.
here=$(cd "$(dirname "$0")" && pwd); q=~/routes/night/q; w=$(mktemp -d)
python3 -B "$here/images.py" $q/w/img/tz.img $w
one() { cp $w/$2.img $w/$1-$2.img; T=30 bash "$here/../../exfat-qemu/vm.sh" $q/k/$1.elf ls $w/$1-$2.img $w/$1-$2.log; }
for k in debug release; do for i in ok up_max up_63 up_40 file_size file_valid vendor shift; do one $k $i & done; done; wait
for k in debug release; do for i in ok up_max up_63 up_40 file_size file_valid vendor shift; do
  echo "== $k $i"; grep -a -h -A3 '^R [memqc]\|anic\|out of memory\|lloc' $w/$k-$i.log $w/$k-$i.log.serial | grep -a -v '^--\|stack trace\|^ *$\|^ *[0-9]*: ' | tr -d '\r' | sed 's/\x1b\[[0-9;]*m//g; s/^\[ *[0-9.]*\] *//' | grep -a -v 'on CPU 0 by' | awk '!s[$0]++' | head -${N:-9}
done; done
m=$(mktemp -d); mount -o loop,ro $w/vendor.img $m && echo "== Linux vendor: $(ls -l $m | tail -n +2)"; umount $m; rmdir $m
rm -r $w
