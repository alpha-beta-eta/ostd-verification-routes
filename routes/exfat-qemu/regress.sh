#!/bin/bash
# regress.sh [kernel name...]: run Asterinas' own exFAT regression programs
# (test/initramfs/src/regression/fs/run_test.sh, the lines that use /exfat).
here=$(cd "$(dirname "$0")" && pwd); q=~/routes/night/q; w=$q/reg; src=$q/rel/test/initramfs/src/regression/fs
mkdir -p $w/root; cd $w
cat > init.c <<'C'
#include <stdio.h>
#include <stdlib.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
static void m(const char *t, const char *d, const char *p) { mkdir(p, 0755); if (mount(d, p, t, 0, "")) perror(p); }
static void run(const char *name, const char *prog, const char *k1, const char *v1, const char *k2, const char *v2) {
  int s; if (!fork()) { if (k1) setenv(k1, v1, 1); if (k2) setenv(k2, v2, 1); execl(prog, prog, NULL); _exit(127); }
  wait(&s); printf("R %s %s %d\n", name, WIFSIGNALED(s) ? "signal" : "exit", WIFSIGNALED(s) ? WTERMSIG(s) : WEXITSTATUS(s)); fflush(stdout); }
int main(void) {
  m("devtmpfs", "dev", "/dev"); m("proc", "proc", "/proc"); m("sysfs", "sysfs", "/sys");
  m("cgroup2", "none", "/sys/fs/cgroup"); m("exfat", "/dev/vda", "/exfat"); mkdir("/tmp", 0777);
  run("fdatasync", "/fdatasync", "SYNC_TEST_ROOT", "/exfat", 0, 0);
  run("empty_write", "/empty_write", "TEST_TMPDIR", "/exfat", "TEST_DIRECT", "0");
  run("empty_write_direct", "/empty_write", "TEST_TMPDIR", "/exfat", "TEST_DIRECT", "1");
  run("read_eof", "/read_eof", 0, 0, 0, 0);
  sync(); puts("R done"); fflush(stdout); reboot(RB_POWER_OFF); for (;;) pause(); }
C
set -e
gcc -O1 -static -o root/init init.c
gcc -static -w -o root/fdatasync $src/fdatasync/fdatasync.c
gcc -static -w -o root/empty_write $src/empty_write/empty_write.c
gcc -static -w -o root/read_eof $src/exfat/read_eof.c
(cd root; printf 'init\nfdatasync\nempty_write\nread_eof\n' | cpio -o -H newc --quiet) > rd.cpio
truncate -s 512M base.img; mkfs.exfat base.img > /dev/null   # same as test/initramfs/Makefile
set +e
one() { cp --sparse=always base.img $1.img; RD=$w/rd.cpio bash $here/vm.sh $q/k/$1.elf x $1.img $1.log
  echo "R fsck $(fsck.exfat -n $1.img 2>&1 | tail -1)" >> $1.log; }
ks="${*:-debug release fixed fixed-release}"
for k in $ks; do one $k & done; wait
for k in $ks; do echo "== $k"; grep -a '^R \|anicked\|failed' $k.log | tr -d '\r'; done
