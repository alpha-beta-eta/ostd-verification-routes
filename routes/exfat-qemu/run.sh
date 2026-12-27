#!/bin/bash
# run.sh <kernel name> [scenario...]: boot each scenario on a fresh image copy, in parallel.
here=$(cd "$(dirname "$0")" && pwd); w=~/routes/night/q/w; k=$1; shift; cd $w; mkdir -p out/$k
one() { # name scenario image [second scenario]
  o=out/$k/$1; cp img/$3.img $o.img; bash $here/vm.sh ~/routes/night/q/k/$k.elf $2 $o.img $o.log
  echo "R host-fsck $(fsck.exfat -n $o.img 2>&1 | grep -v version | tail -3 | tr '\n' ';')" >> $o.log
  [ -n "$4" ] && { bash $here/vm.sh ~/routes/night/q/k/$k.elf $4 $o.img $o.2.log; cat $o.2.log >> $o.log; }
  [ $1 = b512 ] && { # what does Linux see afterwards?
    m=$(mktemp -d); mount -o loop,ro $o.img $m
    echo "R linux-sees $(ls $m | tr '\n' ' '); HELLO has $(tr -d h < $m/HELLO | wc -c) wrong bytes" >> $o.log; umount $m; rmdir $m; }
  { echo "== $k $1"; grep -a '^R \|panic\|anicked\|index out\|overflow\|range end\|slice index' $o.log | tr -d '\r'; } > $o.sum; }
sel="${*:-small frag tail trunc mirror b512 tz direct}"
for s in $sel; do case $s in
  small) one small ls small;; frag) one frag frag default;; tail) one tail tail default;;
  trunc) one trunc trunc trunc;; mirror) one mirror mirror mirror mirror2;;
  b512) one b512 ls b512;; tz) one tz ls tz;; direct) one direct direct default;; esac & done; wait
for s in $sel; do cat out/$k/$s.sum; done
