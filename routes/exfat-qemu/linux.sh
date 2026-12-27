#!/bin/bash
# Control: the same program on the Linux exFAT driver (WSL kernel), on copies.
w=~/routes/night/q/w; cd $w; modprobe exfat
one() { # scenario image
  c=$(mktemp -d run.XXXX); cp img/$2.img $c/d.img; mkdir $c/m; l=$(losetup -f --show $c/d.img)
  { echo "== linux $1 $2"; ./root/init $1 $l $c/m
    [ $1 = mirror ] && { echo "R fsck $(fsck.exfat -n $l 2>&1|tail -1)"; ./root/init mirror2 $l $c/m; }
    umount $c/m 2>/dev/null; echo "R fsck $(fsck.exfat -n $l 2>&1 | tail -1)"; } > $c/log 2>&1
  losetup -d $l; cat $c/log; rm -r $c; }
one ls small; one frag default; one tail default; one mirror mirror; one ls b512; one ls tz; one direct default
