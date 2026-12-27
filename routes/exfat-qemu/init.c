// Runs as /init in the Asterinas guest, and as an ordinary program on Linux.
// usage: init <scenario> [device] [mountpoint]
// Every result line starts with "R " and has the form "R <key> <value>".
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <dirent.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <unistd.h>
#define C 4096
static const char *dev = "/dev/vda", *mp = "/mnt";
static char big[1 << 20], back[1 << 20];
static char pathbuf[256];
static const char *P(const char *n) { snprintf(pathbuf, sizeof pathbuf, "%s/%s", mp, n); return pathbuf; }
#define R(k, ...) do { printf("R %s ", k); printf(__VA_ARGS__); puts(""); fflush(stdout); } while (0)
static const char *E(long r) { return r < 0 ? strerrorname_np(errno) : "ok"; }
static int do_mount(void) { int r = mount(dev, mp, "exfat", 0, ""); R("mount", "%s", E(r)); return r; }
static void do_umount(void) { sync(); int r = umount(mp); R("umount", "%s", E(r)); }
static int mk(const char *n) { return open(P(n), O_RDWR | O_CREAT, 0644); }
static long app(int fd, char ch, size_t n) { memset(big, ch, n); lseek(fd, 0, SEEK_END); return write(fd, big, n); }

// Fill the volume with one-cluster files; empty every other one (keeping the
// last); then write one 36 KiB file.
static void frag(void) {
    if (do_mount()) return;
    int n = 0; char nm[32]; int fd;
    for (;; n++) {
        snprintf(nm, sizeof nm, "F%d", n);
        fd = mk(nm); if (fd < 0) break;
        long w = app(fd, 'x', C); close(fd);
        if (w != C) break;
    }
    R("files", "%d (stopped by %s)", n, strerrorname_np(errno));
    int freed = 0;
    for (int i = n - 2; i >= 0; i -= 2) {
        snprintf(nm, sizeof nm, "F%d", i);
        if (truncate(P(nm), 0) == 0) freed++;
    }
    R("emptied", "%d", freed);
    // f0 or f1 is empty now: reuse it, so that no new directory entry is needed.
    snprintf(nm, sizeof nm, "F%d", n % 2);
    fd = open(P(nm), O_RDWR);
    R("before-write", "36864 bytes to %s", nm);
    long w = app(fd, 'y', 9 * C);
    R("write", "%ld %s", w, E(w)); close(fd);
}

// B ends at the last cluster of the volume, one cluster is free elsewhere.
static void tail(void) {
    if (do_mount()) return;
    int a = mk("A"), b = mk("B"); long w, tot = 0;
    R("write-a", "%s", E(app(a, 'a', C)));
    while ((w = app(b, 'b', C)) == C) tot++;
    R("b-clusters", "%ld (stopped by %s)", tot, strerrorname_np(errno));
    R("empty-a", "%s", E(ftruncate(a, 0)));
    w = app(b, 'c', C); R("append-b", "%ld %s", w, E(w));
    w = app(a, 'a', C); R("append-a", "%ld %s", w, E(w));
}

// A file with a crafted start cluster is truncated.
static void trunc_(void) {
    if (do_mount()) return;
    int fd = open(P("VICTIM"), O_RDWR); R("open", "%s", E(fd));
    R("before-truncate", "-");
    R("truncate", "%s", E(ftruncate(fd, 0)));
}

static int check(const char *n, char ch, long from, long len) {
    int fd = open(P(n), O_RDONLY); if (fd < 0) return -1;
    long r = pread(fd, back, len, from), bad = 0; close(fd);
    for (long i = 0; i < r; i++) bad += back[i] != ch;
    R("check", "%s: %ld bytes read, %ld wrong", n, r, bad);
    return bad;
}
// A occupies one cluster, B the 240 after it. Appending to A breaks its
// contiguous chain, so FAT entries are written. After a remount C is written.
static void mirror(void) {
    if (do_mount()) return;
    int a = mk("A"), b = mk("B"), c;
    R("write-a", "%s", E(app(a, 'a', C)));
    R("write-b", "%s", E(app(b, 'b', 240 * C)));
    R("append-a", "%s", E(app(a, 'a', C)));
    close(a); close(b); check("B", 'b', 0, 240 * C);
    do_umount(); sync();
}
static void mirror2(void) {
    if (do_mount()) return;
    check("B", 'b', 0, 240 * C);
    int c = mk("C"); R("write-c", "%s", E(app(c, 'c', 16 * C))); close(c);
    do_umount();
    if (do_mount()) return;
    check("B", 'b', 0, 240 * C); check("C", 'c', 0, 16 * C);
    do_umount();
}
static void ls(void) {
    if (do_mount()) return;
    DIR *d = opendir(mp); struct dirent *e; struct stat st; int n = 0;
    if (!d) { R("opendir", "%s", E(-1)); return; }
    while ((e = readdir(d))) {
        if (e->d_name[0] == '.') continue;
        n++; stat(P(e->d_name), &st);
        R("entry", "%s size %ld mtime %ld", e->d_name, (long)st.st_size, (long)st.st_mtime);
    }
    R("entries", "%d", n);
    closedir(d);
    if (n && access(P("HELLO"), F_OK) == 0) check("HELLO", 'h', 0, 2 * C);
    int fd = mk("NEW"); R("create", "%s", E(fd));
    R("write-new", "%s", E(app(fd, 'n', C))); close(fd);
    do_umount();
}
// Write with O_DIRECT; the host then looks at the image.
static void direct(void) {
    if (do_mount()) return;
    int k = mk("KEEP"); for (int i = 0; i < 3; i++) R("write-keep", "%s", E(app(k, 'k', 200 * C))); fsync(k); close(k);
    int fd = open(P("D"), O_RDWR | O_CREAT | O_DIRECT, 0644); R("open", "%s", E(fd));
    static char al[2 * C] __attribute__((aligned(C)));
    memset(al, 'D', C);
    R("write-direct", "%s", E(pwrite(fd, al, C, 0)));
    memset(al, 0, C); long r = pread(fd, al, C, 0);
    R("read-direct", "%ld first byte %d", r, al[0]);
    close(fd);
    do_umount(); if (do_mount()) return;
    check("D", 'D', 0, C); for (int i = 0; i < 3; i++) check("KEEP", 'k', i * 200 * C, 200 * C);
    do_umount();
}
int main(int c, char **v) {
    int guest = getpid() == 1;
    const char *s = c > 1 ? v[1] : "ls";
    if (guest) { mkdir("/dev", 0755); mkdir("/mnt", 0755); mount("dev", "/dev", "devtmpfs", 0, ""); }
    if (c > 2 && !guest) dev = v[2];
    if (c > 3 && !guest) mp = v[3];
    R("scenario", "%s", s);
    if (!strcmp(s, "frag")) frag(); else if (!strcmp(s, "tail")) tail();
    else if (!strcmp(s, "trunc")) trunc_(); else if (!strcmp(s, "mirror")) mirror();
    else if (!strcmp(s, "mirror2")) mirror2(); else if (!strcmp(s, "direct")) direct();
    else ls();
    R("done", "%s", s);
    if (guest) { reboot(RB_POWER_OFF); for (;;) pause(); }
}
