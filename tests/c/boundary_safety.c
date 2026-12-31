#define _GNU_SOURCE
#include "inline_hook.h"
#include "harness.h"
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* Count currently open file descriptors in /proc/self/fd to prove zero fd leaks. */
static int sigset_equal(const sigset_t *a, const sigset_t *b) {
    for (int s = 1; s < NSIG; ++s) {
        if (sigismember(a, s) != sigismember(b, s)) {
            return 0;
        }
    }
    return 1;
}

static int count_open_fds(void) {
    DIR *dir = opendir("/proc/self/fd");
    IH_CHECK(dir != NULL);
    int n = 0;
    while (readdir(dir) != NULL) {
        ++n;
    }
    closedir(dir);
    return n;
}

__attribute__((noipa, aligned(65536), section("boundary_probes"),
               patchable_function_entry(16, 0))) static long
boundary_target(long x) {
    return x * 3 + 1;
}

static long (*volatile boundary_slot)(long) = boundary_target;
static atomic_int entry_hits, leave_hits;
static int saved_errno_in_cb;

static void on_enter(ih_context *ctx, void *user) {
    (void)user;
    IH_CHECK(ctx->ip == (uintptr_t)boundary_target);
    saved_errno_in_cb = errno;
    atomic_fetch_add(&entry_hits, 1);
}

static void on_leave(ih_context *ctx, void *user) {
    (void)user;
    IH_CHECK(ctx->ip == (uintptr_t)boundary_target);
    IH_CHECK_EQ(errno, saved_errno_in_cb);
    atomic_fetch_add(&leave_hits, 1);
}

IH_TEST(boundary_safety) {
    unsigned char original[32];
    memcpy(original, (const void *)boundary_target, sizeof original);

    const int fds_before = count_open_fds();
    sigset_t original_mask, mask_before, mask_after, blocked;
    IH_CHECK(sigemptyset(&blocked) == 0 && sigaddset(&blocked, SIGUSR2) == 0);
    IH_CHECK(sigprocmask(SIG_BLOCK, &blocked, &original_mask) == 0);
    memset(&mask_before, 0, sizeof mask_before);
    memset(&mask_after, 0, sizeof mask_after);
    IH_CHECK(sigprocmask(SIG_SETMASK, NULL, &mask_before) == 0);

    /* 1. Every failing and succeeding control-plane call must preserve host errno. */
    const int sentinel = EAGAIN;
    ih_site *site = NULL;
    ih_options bad = {.entry = on_enter, .flags = ~0u};
    errno = sentinel;
    IH_CHECK(ih_attach((void *)boundary_target, &bad, &site) == -22 && site == NULL);
    IH_CHECK_EQ(errno, sentinel);

    errno = sentinel;
    IH_CHECK_EQ(ih_detach(NULL), -22);
    IH_CHECK_EQ(errno, sentinel);

    errno = sentinel;
    IH_CHECK_EQ(ih_enable(NULL), -22);
    IH_CHECK_EQ(errno, sentinel);

    errno = sentinel;
    IH_CHECK_EQ(ih_set_leave(NULL, on_leave), -22);
    IH_CHECK_EQ(errno, sentinel);

    errno = sentinel;
    IH_CHECK_EQ(ih_reclaim_quiescent(NULL), -22);
    IH_CHECK_EQ(errno, sentinel);

    void **found = NULL;
    errno = sentinel;
    IH_CHECK(ih_got_find("", "__verihook_nonexistent_symbol__", &found) == -95 && found == NULL);
    IH_CHECK_EQ(errno, sentinel);

    /* Refusal must come from the page gate, even for an undecodable entry. */
    uintptr_t page = (uintptr_t)sysconf(_SC_PAGESIZE);
    uintptr_t neighbor = ((uintptr_t)ih_attach & ~(page - 1)) + page / 2;
    void *critical[] = {(void *)ih_attach, (void *)ih_reclaim_quiescent, (void *)neighbor};
    for (size_t i = 0; i < sizeof critical / sizeof *critical; ++i) {
        unsigned char saved[16];
        memcpy(saved, critical[i], sizeof saved);
        ih_options self = {.entry = on_enter, .flags = IH_QUIESCENT};
        site = (ih_site *)1;
        errno = sentinel;
        IH_CHECK_EQ(ih_attach(critical[i], &self, &site), -EACCES);
        IH_CHECK(!site && errno == sentinel);
        IH_CHECK(!memcmp(saved, critical[i], sizeof saved));
    }

    /* 2. Full lifecycle across all 3 ABI modes preserves errno, fd count, and signal mask. */
    for (unsigned mode = 0; mode <= IH_INT_ONLY; mode += IH_FAST_ABI) {
        ih_options opts = {
            .entry = on_enter,
            .leave = on_leave,
            .flags = IH_QUIESCENT | mode,
        };
        atomic_store(&entry_hits, 0);
        atomic_store(&leave_hits, 0);

        errno = sentinel;
        IH_CHECK(ih_attach((void *)boundary_target, &opts, &site) == 0 && site != NULL);
        IH_CHECK_EQ(errno, sentinel);

        errno = EPERM;
        IH_CHECK(boundary_target(10) == 31);
        IH_CHECK_EQ(errno, EPERM);
        IH_CHECK(atomic_load(&entry_hits) == 1 && atomic_load(&leave_hits) == 1);

        errno = sentinel;
        IH_CHECK_EQ(ih_detach(site), 0);
        IH_CHECK_EQ(errno, sentinel);

        errno = sentinel;
        IH_CHECK_EQ(ih_enable(site), 0);
        IH_CHECK_EQ(errno, sentinel);
        IH_CHECK(boundary_target(5) == 16);
        IH_CHECK(atomic_load(&entry_hits) == 2 && atomic_load(&leave_hits) == 2);

        errno = sentinel;
        IH_CHECK_EQ(ih_detach(site), 0);
        IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
        IH_CHECK_EQ(errno, sentinel);
        IH_CHECK(memcmp((const void *)boundary_target, original, sizeof original) == 0);
    }

    /* 3. GOT hook + pointer replace also preserve errno and fd count. */
    ih_options got_opts = {.entry = on_enter, .leave = on_leave, .flags = IH_LIVE};
    errno = sentinel;
    IH_CHECK(ih_got_attach((void **)&boundary_slot, &got_opts, &site) == 0 && site != NULL);
    IH_CHECK_EQ(errno, sentinel);
    IH_CHECK(boundary_slot(4) == 13);
    errno = sentinel;
    IH_CHECK_EQ(ih_detach(site), 0);
    IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
    IH_CHECK(errno == sentinel && boundary_slot == boundary_target);

    /* 4. Live single-threaded path must leave signal mask untouched. */
#ifdef __x86_64__
    ih_options live_opts = {.entry = on_enter, .flags = IH_LIVE};
    errno = sentinel;
    int live_rc = ih_attach((void *)boundary_target, &live_opts, &site);
    IH_CHECK_EQ(errno, sentinel);
    IH_CHECK(sigprocmask(SIG_SETMASK, NULL, &mask_after) == 0);
    IH_CHECK(sigset_equal(&mask_before, &mask_after));
    if (live_rc == 0) {
        IH_CHECK(boundary_target(2) == 7);
        IH_CHECK_EQ(ih_detach(site), 0);
        IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
    }
#endif

    /* 5. Closing stdio fd 2 must trigger the fd < 3 safety guard (EBADF) without leaking. */
    int saved_stderr = dup(STDERR_FILENO);
    IH_CHECK(saved_stderr >= 3);
    IH_CHECK(close(STDERR_FILENO) == 0);
    ih_options stdio_opts = {.entry = on_enter, .flags = IH_QUIESCENT};
    errno = sentinel;
    int fd_rc = ih_attach((void *)boundary_target, &stdio_opts, &site);
    int fd_errno = errno;
    IH_CHECK(dup2(saved_stderr, STDERR_FILENO) == STDERR_FILENO);
    IH_CHECK(close(saved_stderr) == 0);
    IH_CHECK(fd_rc == -9 && site == NULL);
    IH_CHECK(fd_errno == sentinel);
    IH_CHECK(memcmp((const void *)boundary_target, original, sizeof original) == 0);

    /* 6. Verify zero open-fd leak and identical signal mask at exit. */
    IH_CHECK(count_open_fds() == fds_before);
    IH_CHECK(sigprocmask(SIG_SETMASK, NULL, &mask_after) == 0);
    IH_CHECK(sigset_equal(&mask_before, &mask_after));
    IH_CHECK(sigprocmask(SIG_SETMASK, &original_mask, NULL) == 0);
    puts("OS syscall boundary safety (errno, zero fd leak, fd<3 guard, sigmask) passed");
}

int main(void) {
    IH_RUN_SUITE(boundary_safety);
}
