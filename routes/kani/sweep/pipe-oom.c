// Fork children that each hold many pipes open, until memory runs out. Runs as an unprivileged uid.
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
int main(void) {
  setvbuf(stdout, 0, _IONBF, 0); puts("BEGIN");
  pid_t p = fork();
  if (!p) {
    if (setgid(1000) || setuid(1000)) puts("setuid failed");
    printf("uid %d\n", getuid());
    for (int c = 0; c < 200; c++) {
      int s[2]; pipe(s); pid_t k = fork();
      if (k < 0) { printf("fork: %s after %d children\n", strerror(errno), c); break; }
      if (!k) { int f[2], n = 0; while (!pipe(f)) n++; int e = errno; char b[64];
        int l = sprintf(b, "%d pipes: %s", n, strerror(e)); write(s[1], b, l + 1); for (;;) pause(); }
      close(s[1]); char b[64] = "child died"; read(s[0], b, 64); close(s[0]);
      if (c % 5 == 0 || !strstr(b, "Too many")) printf("child %d: %s\n", c, b);
    }
    _exit(0);
  }
  waitpid(p, 0, 0); puts("END"); sync(); reboot(RB_POWER_OFF); for (;;) pause();
}
