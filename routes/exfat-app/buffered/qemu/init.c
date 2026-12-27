// Buffered I/O checks on a real kernel: init <scenario> [<device> <mountpoint>]. Each risky step runs in a child,
// so that a hang shows up as "HANG" after 8 seconds.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#define C 4096
static const char *dev = "/dev/vda", *mp = "/mnt";
static char al[4 * C] __attribute__((aligned(C)));
static char pb[256];
#define R(k, ...) do { printf("R %s ", k); printf(__VA_ARGS__); puts(""); fflush(stdout); } while (0)
static const char *E(long r) { return r < 0 ? strerrorname_np(errno) : "ok"; }
static int op(const char *n, int f) { snprintf(pb, sizeof pb, "%s/%s", mp, n); int fd = open(pb, O_RDWR | O_CREAT | f, 0644); if (fd < 0) R("open", "%s %s", n, E(fd)); return fd; }
static void rd(const char *what, int fd, size_t n, off_t o) {
    memset(al, '#', n); long r = pread(fd, al, n, o); const char *e = E(r); int c[256] = {0};
    for (long i = 0; i < r; i++) c[(unsigned char)al[i]]++;
    printf("R %s ask %zu at %ld got %ld %s:", what, n, (long)o, r, e);
    for (int i = 0; i < 256; i++) if (c[i]) { if (i > 32) printf(" %d*'%c'", c[i], i); else printf(" %d*\\%d", c[i], i); }
    puts(""); fflush(stdout);
}
static int guarded(const char *what, int fd, char ch, size_t n, off_t o) {
    pid_t p = fork();
    if (!p) { memset(al, ch, n); long w = pwrite(fd, al, n, o); R(what, "%ld %s", w, E(w)); _exit(0); }
    for (int i = 0; i < 80; i++) { if (waitpid(p, 0, WNOHANG) == p) return 0; usleep(100000); }
    R(what, "HANG (no return after 8 s)"); return 1;
}
int main(int c, char **v) {
    int guest = getpid() == 1, hung = 0; const char *s = c > 1 ? v[1] : "";
    if (guest) { mkdir("/dev", 0755); mkdir("/mnt", 0755); mount("dev", "/dev", "devtmpfs", 0, ""); }
    if (!guest && c > 3) { dev = v[2]; mp = v[3]; }
    int r = mount(dev, mp, "exfat", 0, ""); R("mount", "%s", E(r));
    if (r) goto out;
    if (!strcmp(s, "direct")) {            // 100 buffered bytes, then O_DIRECT over them
        int f = op("N", 0), d = op("N", O_DIRECT); hung = guarded("write-100", f, 'a', 100, 0);
        hung |= guarded("direct-write-4096", d, 'B', C, 0); if (!hung) rd("read", f, C, 0);
    } else if (!strcmp(s, "append")) {     // P: 100 bytes, already on the disk, not cached
        int f = op("P", 0); struct stat st; fstat(f, &st); R("size", "%ld", (long)st.st_size);
        hung = guarded("append-1", f, 'x', 1, 100); if (!hung) rd("read", f, 2 * C, 0);
    } else if (!strcmp(s, "append-cached")) {  // control: the same after a read has cached the page
        int f = op("P", 0); rd("read-first", f, 100, 0);
        hung = guarded("append-1", f, 'x', 1, 100); if (!hung) rd("read", f, 2 * C, 0);
    } else if (!strcmp(s, "fault")) {      // a buffered write that faults half way, then O_DIRECT
        char *m = mmap(0, 2 * C, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); munmap(m + C, C); memset(m, 'p', C);
        int f = op("F", 0), d = op("F", O_DIRECT); long w = pwrite(f, m, 2 * C, 0); R("faulting-write", "%ld %s", w, E(w));
        struct stat st; fstat(f, &st); R("size", "%ld", (long)st.st_size);
        hung = guarded("direct-write-4096", d, 'B', C, 0);
        if (!hung) { rd("buffered-read", f, C, 0); R("fsync", "%s", E(fsync(f))); rd("direct-read", d, C, 0); fdatasync(f); rd("direct-read-after-fdatasync", d, C, 0);
            sleep(1); rd("direct-read-1s-later", d, C, 0); sync(); rd("direct-read-after-sync", d, C, 0); }
    }
out:
    R("done", "%s", s);
    if (guest) { if (!hung) sync(); reboot(RB_POWER_OFF); for (;;) pause(); }
    for (int fd = 3; fd < 16; fd++) close(fd);
    umount(mp);
}
