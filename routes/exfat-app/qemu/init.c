// Application-level checks: what a program wrote is what it reads back.
// Runs as /init in the Asterinas guest, or on Linux: init <scenario> <device> <mountpoint>.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <unistd.h>
#define C 4096
static const char *dev = "/dev/vda", *mp = "/mnt";
static char al[64 * C] __attribute__((aligned(C)));
static char pb[256];
static const char *P(const char *n) { snprintf(pb, sizeof pb, "%s/%s", mp, n); return pb; }
#define R(k, ...) do { printf("R %s ", k); printf(__VA_ARGS__); puts(""); fflush(stdout); } while (0)
static const char *E(long r) { return r < 0 ? strerrorname_np(errno) : "ok"; }
static int op(const char *n, int f) { int fd = open(P(n), O_RDWR | O_CREAT | f, 0644); if (fd < 0) R("open", "%s %s", n, E(fd)); return fd; }
static long wr(int fd, char ch, size_t n, off_t o) { memset(al, ch, n); return pwrite(fd, al, n, o); }
// Read into a buffer of '#': report the return value and how many bytes have each value.
static void rd(const char *what, int fd, size_t n, off_t o) {
    memset(al, '#', n); long r = pread(fd, al, n, o); const char *e = E(r); int c[256] = {0};
    for (long i = 0; i < r; i++) c[(unsigned char)al[i]]++;
    printf("R %s ask %zu at %ld got %ld %s:", what, n, (long)o, r, e);
    for (int i = 0; i < 256; i++) if (c[i]) { if (i > 32) printf(" %d*'%c'", c[i], i); else printf(" %d*\\%d", c[i], i); }
    puts(""); fflush(stdout);
}
// A fragmented file (its chain goes through the FAT), read and written up to its last cluster.
static void eoc(void) {
    int a = op("A", 0), b = op("B", 0);
    R("setup", "%ld", wr(a, 'a', C, 0)); R("setup", "%ld", wr(b, 'b', C, 0)); R("setup", "%ld", wr(a, 'a', C, C));
    fsync(a); fsync(b);
    int d = op("A", O_DIRECT);
    rd("direct-read-first", d, C, 0); rd("direct-read-whole", d, 2 * C, 0);
    long w = wr(d, 'A', C, C); R("direct-write-last", "%ld %s", w, E(w));
    w = wr(d, 'Z', C, 2 * C); R("direct-append", "%ld %s", w, E(w));
    struct stat st; fstat(d, &st); R("size", "%ld (12288 expected)", (long)st.st_size);
    rd("buffered-read", a, 3 * C, 0);
}
// Files whose size is not a multiple of 4096, read with O_DIRECT.
static void part(void) {
    int s[] = {5120, 4196};
    for (int i = 0; i < 2; i++) {
        char n[8]; sprintf(n, "P%d", i); int f = op(n, 0); wr(f, 'p', s[i], 0); fsync(f);
        R("size", "%d", s[i]); int d = op(n, O_DIRECT); rd("direct-read", d, 2 * C, 0); rd("direct-read-tail", d, C, C);
        rd("buffered-read", f, 2 * C, 0);
    }
}
// Data of a deleted file must not show up in the hole of a new one.
static void hole(void) {
    int s = op("SECRET", 0); wr(s, 's', 64 * C, 0); fsync(s); close(s); sync();
    R("unlink", "%s", E(unlink(P("SECRET")))); sync();
    int h = op("H", 0); R("write", "%ld", wr(h, 'h', 1, 15 * C)); rd("buffered-hole", h, 15 * C, 0);
    int g = op("G", O_DIRECT); R("write-direct", "%ld", wr(g, 'g', C, 15 * C)); rd("direct-hole", g, 15 * C, 0);
    int t = op("T", 0); R("ftruncate", "%s", E(ftruncate(t, 15 * C))); rd("truncate-hole", t, 15 * C, 0);
}
int main(int c, char **v) {
    int guest = getpid() == 1; const char *s = c > 1 ? v[1] : "eoc";
    if (guest) { mkdir("/dev", 0755); mkdir("/mnt", 0755); mount("dev", "/dev", "devtmpfs", 0, ""); }
    if (!guest && c > 3) { dev = v[2]; mp = v[3]; }
    int r = mount(dev, mp, "exfat", 0, ""); R("mount", "%s", E(r));
    if (!r) { if (!strcmp(s, "eoc")) eoc(); else if (!strcmp(s, "part")) part(); else hole(); }
    R("done", "%s", s);
    if (guest) { sync(); reboot(RB_POWER_OFF); for (;;) pause(); }
    umount(mp);
}
