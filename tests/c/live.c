#define _GNU_SOURCE
#include "inline_hook.h"
#include "harness.h"
#include <errno.h>
#include <linux/filter.h>
#include <linux/futex.h>
#include <linux/seccomp.h>
#include <pthread.h>
#include <stddef.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <sched.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static atomic_int running;
static void *worker(void *p) {
    (void)p;
    while (atomic_load(&running))
        sched_yield();
    return NULL;
}

static void exercise(unsigned char *at, int rc, int call) {
    unsigned char saved[32];
    memcpy(saved, at, sizeof saved);
    sigset_t before, after;
    IH_CHECK_EQ(pthread_sigmask(SIG_SETMASK, NULL, &before), 0);
    ih_options o = {.flags = IH_LIVE};
    ih_site *s = NULL;
    IH_CHECK_EQ(ih_attach(at, &o, &s), rc);
    IH_CHECK_EQ(pthread_sigmask(SIG_SETMASK, NULL, &after), 0);
    for (int i = 1; i < NSIG; ++i)
        IH_CHECK(sigismember(&before, i) == sigismember(&after, i));
    if (!rc) {
        if (call)
            ((void (*)(void))at)();
        IH_CHECK_EQ(ih_detach(s), 0);
        IH_CHECK_EQ(ih_reclaim_quiescent(s), 0);
    } else
        IH_CHECK(!s);
    IH_CHECK(!memcmp(saved, at, sizeof saved));
}
/* Isolate the permanent filter and any blocked signals in a child. */
static void deny_publication_syscall(unsigned char *at, int deny_wait) {
    pid_t child = fork();
    IH_CHECK(child >= 0);
    if (child) {
        int status;
        IH_CHECK(waitpid(child, &status, 0) == child);
        IH_CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 0);
        return;
    }

    pthread_t sibling;
    if (deny_wait) {
        atomic_store(&running, 1);
        IH_CHECK_EQ(pthread_create(&sibling, NULL, worker, NULL), 0);
    }
    unsigned nr = deny_wait ? SYS_futex : SYS_rt_sigprocmask;
    unsigned arg =
        deny_wait ? offsetof(struct seccomp_data, args[1]) : offsetof(struct seccomp_data, args[0]);
    unsigned op = deny_wait ? FUTEX_WAIT_PRIVATE : SIG_SETMASK;
    struct sock_filter rules[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, nr, 0, 3),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, arg),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, op, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog filter = {sizeof rules / sizeof *rules, rules};
    IH_CHECK(!prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0));
    IH_CHECK(!prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &filter));
    if (deny_wait) {
        exercise(at, -EOPNOTSUPP, 0);
        struct sigaction current;
        IH_CHECK(!sigaction(SIGRTMAX, NULL, &current) && current.sa_handler == SIG_DFL);
        atomic_store(&running, 0);
        IH_CHECK_EQ(pthread_join(sibling, NULL), 0);
    } else {
        ih_options options = {.flags = IH_LIVE};
        ih_site *site = NULL;
        IH_CHECK(ih_attach(at, &options, &site) == -EPERM && site);
        IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
    }
    _exit(0);
}

static void occupied(int sig) {
    (void)sig;
    _exit(99);
}

static void *blocked_one(void *arg) {
    sigset_t set;
    sigemptyset(&set);
    sigaddset(&set, SIGRTMAX);
    IH_CHECK_EQ(pthread_sigmask(SIG_BLOCK, &set, NULL), 0);
    atomic_int *state = arg;
    atomic_store(state, 1);
    while (atomic_load(state) == 1)
        sched_yield();
    IH_CHECK_EQ(pthread_sigmask(SIG_UNBLOCK, &set, NULL), 0);
    return NULL;
}

static void *blocked_all(void *arg) {
    sigset_t set;
    sigemptyset(&set);
    for (int sig = 37; sig <= SIGRTMAX; ++sig)
        sigaddset(&set, sig);
    IH_CHECK_EQ(pthread_sigmask(SIG_BLOCK, &set, NULL), 0);
    atomic_int *state = arg;
    atomic_store(state, 1);
    while (atomic_load(state) == 1)
        sched_yield();
    /* A leftover queued signal would terminate us here. */
    IH_CHECK_EQ(pthread_sigmask(SIG_UNBLOCK, &set, NULL), 0);
    return NULL;
}

static void signal_cases(unsigned char *code) {
    pthread_t t;
    atomic_int state = 0;
    struct sigaction old[NSIG], current, handler = {.sa_handler = occupied};
    /* Masking only SIGRTMAX falls back cleanly to a lower SIG_DFL RT signal. */
    IH_CHECK_EQ(pthread_create(&t, NULL, blocked_one, &state), 0);
    while (!atomic_load(&state))
        sched_yield();
    exercise(code, 0, 1);
    IH_CHECK(!sigaction(SIGRTMAX, NULL, &current) && current.sa_handler == SIG_DFL);
    IH_CHECK(!sigaction(SIGRTMAX - 1, NULL, &current) && current.sa_handler == SIG_DFL);
    atomic_store(&state, 2);
    IH_CHECK_EQ(pthread_join(t, NULL), 0);

    /* Masking all candidate RT signals returns -EBUSY with zero queued signals. */
    state = 0;
    IH_CHECK_EQ(pthread_create(&t, NULL, blocked_all, &state), 0);
    while (!atomic_load(&state))
        sched_yield();
    exercise(code, -16, 0);
    for (int sig = 37; sig <= SIGRTMAX; ++sig)
        IH_CHECK(!sigaction(sig, NULL, &current) && current.sa_handler == SIG_DFL);
    atomic_store(&state, 2);
    IH_CHECK_EQ(pthread_join(t, NULL), 0);

    IH_CHECK(!sigaction(SIGRTMAX, &handler, &old[SIGRTMAX]));
    exercise(code, 0, 1);
    for (int sig = SIGRTMIN + 3; sig < SIGRTMAX; ++sig)
        IH_CHECK(!sigaction(sig, &handler, &old[sig]));
    exercise(code, -95, 0);
    /* An atomic window still works even with no spare signal. */
    exercise(code + 131, 0, 1);
    for (int sig = SIGRTMIN + 3; sig <= SIGRTMAX; ++sig) {
        IH_CHECK(!sigaction(sig, &old[sig], &current));
        IH_CHECK(current.sa_handler == occupied);
    }
}

static atomic_uchar entered, done;
static void *spin(void *arg) {
    ((void (*)(atomic_uchar *, atomic_uchar *))arg)(&entered, &done);
    return NULL;
}

static atomic_int hits;
static void count(ih_context *ctx, void *user) {
    (void)ctx;
    (void)user;
    atomic_fetch_add(&hits, 1);
}

__attribute__((noinline, noclone, patchable_function_entry(5))) static void trigger(void) {
    __asm__ volatile("");
}

static void real_entries(pthread_t thread) {
    ih_options o = {.entry = count, .leave = count, .flags = IH_LIVE};
    ih_site *site = NULL;
    IH_CHECK_EQ(ih_attach((void *)trigger, &o, &site), 0);
    trigger();
    IH_CHECK(atomic_load(&hits) == 2);
    IH_CHECK_EQ(ih_detach(site), 0);
#ifdef __GLIBC__
    ih_site *allocator = NULL;
    void *(*volatile allocate)(size_t) = malloc;
    IH_CHECK_EQ(ih_attach((void *)allocate, &o, &allocator), 0);
    void *p = allocate(64);
    IH_CHECK(p && atomic_load(&hits) >= 4);
    IH_CHECK_EQ(ih_detach(allocator), 0);
    free(p);
#endif
    /* The calling thread and the trigger may share a code page with worker. */
    atomic_store(&running, 0);
    IH_CHECK_EQ(pthread_join(thread, NULL), 0);
    IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
#ifdef __GLIBC__
    IH_CHECK_EQ(ih_reclaim_quiescent(allocator), 0);
#endif
}

IH_TEST(live_quiescence) {
    size_t size = (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *code =
        mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    IH_CHECK(code != MAP_FAILED);
    memset(code, 0x90, size);
    code[5] = 0xc3;
    const unsigned char landing[] = {0xf3, 0x0f, 0x1e, 0xfa, 0x90, 0x90, 0x90, 0x90, 0x90, 0xc3};
    memcpy(code + 32, landing, sizeof landing);
    const unsigned char prologue[] = {0xf3, 0x0f, 0x1e, 0xfa, 0x55, 0x48, 0x89, 0xe5, 0x5d, 0xc3};
    memcpy(code + 64, prologue, sizeof prologue);
    /* movb $1,(%rdi) then a five-byte cmpb/je loop entirely in the window. */
    const unsigned char loop[] = {0xc6, 0x07, 1, 0x80, 0x3e, 0, 0x74, 0xfb, 0xc3};
    memcpy(code + 400, loop, sizeof loop);
    const unsigned char nops[4][8] = {{0x0f, 0x1f, 0x44, 0, 0},
                                      {0x66, 0x0f, 0x1f, 0x44, 0, 0},
                                      {0x0f, 0x1f, 0x80, 0, 0, 0, 0},
                                      {0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0}};
    for (unsigned i = 0; i < 4; ++i) {
        unsigned char *at = code + 128 + i * 64 + 3 - i;
        memcpy(at, nops[i], 5 + i);
        at[5 + i] = 0xc3;
    }
    IH_CHECK(!mprotect(code, size, PROT_READ | PROT_EXEC));
    /* Offset 4 forces the five-byte jump across an aligned word. */
    deny_publication_syscall(code + 32, 1);
    deny_publication_syscall(code + 32, 0);
    exercise(code, 0, 1);
    exercise(code + 64, 0, 1);
    sigset_t mask, old;
    sigemptyset(&mask);
    sigaddset(&mask, SIGUSR1);
    IH_CHECK_EQ(pthread_sigmask(SIG_BLOCK, &mask, &old), 0);
    exercise(code, 0, 1);
    IH_CHECK_EQ(pthread_sigmask(SIG_SETMASK, &old, NULL), 0);
    pthread_t thread;
    atomic_store(&running, 1);
    IH_CHECK_EQ(pthread_create(&thread, NULL, worker, NULL), 0);
    exercise(code, 0, 1);
    exercise(code + 64, 0, 1);
    for (unsigned i = 0; i < 4; ++i)
        exercise(code + 128 + i * 64 + 3 - i, 0, 1);
    exercise(code + 32, 0, 1);
    signal_cases(code);
    pthread_t spinner;
    IH_CHECK_EQ(pthread_create(&spinner, NULL, spin, code + 400), 0);
    while (!atomic_load(&entered))
        sched_yield();
    exercise(code + 403, -16, 0);
    atomic_store(&done, 1);
    IH_CHECK_EQ(pthread_join(spinner, NULL), 0);
    exercise(code + 403, 0, 0);
    real_entries(thread);
    IH_CHECK(!munmap(code, size));
    puts(
        "Live NOP/prologue quiescence, signal masks, aligned 5/6/7/8B and thread quiescing passed");
}

int main(void) {
    IH_RUN_SUITE(live_quiescence);
}
