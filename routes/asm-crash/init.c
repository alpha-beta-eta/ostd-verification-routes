#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <signal.h>
#include <unistd.h>
#include <sched.h>
#include <sys/wait.h>
#include <sys/syscall.h>
#include <sys/reboot.h>
#include <ucontext.h>
static int mode;
static void h(int s, siginfo_t *i, void *u) {
    ucontext_t *c = u; unsigned char *f = (void *)c->uc_mcontext.fpregs;
    if (mode == 1) *(unsigned *)(f + 24) |= 0x80000000;       /* reserved MXCSR bit */
    if (mode == 2) *(unsigned long *)(f + 512) |= 1ul << 62;  /* component not in XCR0 */
}
int main(int ac, char **av) {
    int pid; const char *m = ac > 1 ? av[1] : "ok"; setvbuf(stdout, 0, _IONBF, 0);
    printf("T start %s uid-drop\n", m);
    if (!(pid = fork())) {
        if (setuid(1000)) printf("T setuid failed\n");
        if (!strcmp(m, "tls")) {
            static char st[65536];
            long r = syscall(SYS_clone, CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD | CLONE_SETTLS, st + 65000, 0, 0, 0x8000000000000000ul);
            if (r == 0) for (;;) syscall(SYS_exit, 0);
            printf("T clone returned %ld\n", r); usleep(300000);
        } else {
            mode = !strcmp(m, "mxcsr") ? 1 : !strcmp(m, "xbv") ? 2 : 0;
            struct sigaction a = { .sa_sigaction = h, .sa_flags = SA_SIGINFO }; sigaction(SIGUSR1, &a, 0);
            raise(SIGUSR1); printf("T back from the handler\n"); usleep(300000);
        }
        _exit(0);
    }
    int st; waitpid(pid, &st, 0); printf("T child status %x\nT survived\n", st);
    syscall(SYS_reboot, 0xfee1dead, 672274793, 0x4321fedc, 0); for (;;) pause();
}
