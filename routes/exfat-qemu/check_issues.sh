#!/bin/bash
# Extract the code from each issue draft, run it on Asterinas and Linux, and
# save the outputs. With "fill", put the outputs into the drafts.
here=$(cd "$(dirname "$0")" && pwd); q=~/routes/night/q; w=$q/iss; rm -rf $w; mkdir -p $w; modprobe exfat
cat > $w/init.c <<'C'
#include <stdio.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
int main(void) { mkdir("/dev", 0755); mkdir("/mnt", 0755); mount("dev", "/dev", "devtmpfs", 0, "");
  puts("BEGIN"); fflush(stdout);
  if (!fork()) { execl("/repro", "repro", "/dev/vda", "/mnt", NULL); _exit(9); }
  wait(0); puts("END"); fflush(stdout); sync(); reboot(RB_POWER_OFF); for (;;) pause(); }
C
gcc -O1 -static -o $w/init $w/init.c
one() { f=$1; n=$(basename $f .md); d=$w/$n; mkdir -p $d/root; cd $d
  python3 - $f <<'P'
import re,sys
s=open(sys.argv[1],encoding='utf8').read()
b=re.findall(r'```(\w+)\n(.*?)```',s,re.S)
get=lambda l:[x for t,x in b if t==l]
open('repro.c','w').write(get('c')[0]); open('mk.sh','w').write(get('sh')[0])
if get('python'): open(re.search(r'Save this as `(\S+)`',s)[1],'w').write(get('python')[0])
P
  gcc -Wall -Wno-unused-result -static -o root/repro repro.c 2> gcc.log; cp $w/init root/
  (cd root; printf 'init\nrepro\n' | cpio -o -H newc --quiet) > rd.cpio
  bash -e mk.sh > mk.log 2>&1 || echo "$n: image failed"
  for k in debug release fixed; do cp exfat.img $k.img; RD=$d/rd.cpio bash $here/vm.sh $q/k/$k.elf x $k.img $k.log
    sed 's/\x1b\[[0-9;?]*[a-zA-Z]//g' $k.log | tr -d '\r' | sed -n '/^BEGIN/,$p' | sed '1d;/^END/,$d' | grep -v '^R qemu\|on CPU' | grep -a -B99 -m1 '^\s*at /' > $k.out || \
    sed 's/\x1b\[[0-9;?]*[a-zA-Z]//g' $k.log | tr -d '\r' | sed -n '/^BEGIN/,$p' | sed '1d;/^END/,$d' > $k.out
    sed -i 's#/root/routes/night/q/tree/##' $k.out; done
  if [[ $n != 6-* ]]; then cp exfat.img lin.img; l=$(losetup -f --show lin.img); mkdir m; ./root/repro $l $d/m > linux.out 2>&1; cd /; umount $d/m 2>/dev/null; losetup -d $l; cd $d; fi
  if [[ $n = 7-* ]]; then for k in debug lin; do mkdir -p m2; mount -o loop,ro $k.img m2; echo "$k: $(ls m2 | tr '\n' ' ') HELLO wrong: $(tr -d H < m2/HELLO | wc -c)"; umount m2; done > after.out; fi
  if [[ $n = 5-* ]]; then fsck.exfat -n exfat.img | tail -1 > after.out; fi; }
for f in $here/issues/*.md; do one $f & done; wait
for d in $w/*/; do echo "######## $(basename $d)"; cat $d/gcc.log; for o in debug release fixed linux after; do [ -f $d/$o.out ] && { echo "-- $o"; cat $d/$o.out; }; done; done
[ "$1" = fill ] && python3 - $here/issues $w <<'P'
import sys,pathlib
for f in pathlib.Path(sys.argv[1]).glob('*.md'):
    s=f.read_text(encoding='utf8'); d=pathlib.Path(sys.argv[2])/f.stem
    for t,o in (('@ASTER@','debug'),('@RELEASE@','release'),('@LINUX@','linux')):
        if t in s: s=s.replace(t,(d/f'{o}.out').read_text().strip('\n'))
    f.write_bytes(s.encode())
P
exit 0
