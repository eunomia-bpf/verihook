#define _GNU_SOURCE
#include "inline_hook.h"
#include "harness.h"
#include <sched.h>
#include <signal.h>
#include <stdatomic.h>
#include <string.h>
#include <unistd.h>

enum { WORKERS = 8, CONTROLLERS = 2, CYCLES = 1024 };
extern uint64_t live_fixture(uint64_t), recursive_fixture(uint64_t);
extern int call(int);

typedef uint64_t (*function)(uint64_t);
static pthread_t workers[WORKERS];
static pthread_barrier_t start, drained, writers_only;
static atomic_uint finished, signals, got_hits, swaps;
static _Thread_local unsigned returns;
static void *slot;

struct controller {
    function target;
    atomic_uint entries, leaves;
};

/* Atomic first instruction: mov eax,42 on x86, NOP on Arm. */
#ifdef __aarch64__
__attribute__((patchable_function_entry(1)))
#endif
__attribute__((noipa, aligned(65536), section("mt_probes"))) static uint64_t
constant(uint64_t x) {
    (void)x;
    return 42;
}

static uint64_t original(uint64_t x) {
    return x + 1;
}

static uint64_t replacement(uint64_t x) {
    return x + 2;
}

static void interrupt(int sig) {
    (void)sig;
    atomic_fetch_add(&signals, 1);
}

static void count_return(ih_context *c, void *user) {
    (void)c;
    (void)user;
    ++returns;
}

static void count(ih_context *c, void *user) {
    (void)c;
    atomic_fetch_add((atomic_uint *)user, 1);
}

static void leave(ih_context *c, void *user) {
    struct controller *ctrl = user;
    IH_CHECK_EQ(c->retval, ctrl->target == constant ? 42 : 8);
    atomic_fetch_add(&ctrl->leaves, 1);
}

static void enter(ih_context *c, void *user) {
    struct controller *ctrl = user;
    IH_CHECK_EQ(c->args[0], 7);
    atomic_fetch_add(&ctrl->entries, 1);
}

static void *worker(void *unused) {
    (void)unused;
    ih_barrier(&start);
    unsigned round = 0;
    do {
        IH_CHECK_EQ(live_fixture(7), 8);
        IH_CHECK_EQ(constant(7), 42);
        IH_CHECK_EQ(call(-7), 7);
        function invoke = __atomic_load_n(&slot, __ATOMIC_ACQUIRE);
        uint64_t value = invoke(7);
        IH_CHECK(value == 8 || value == 9);
        if (value == 9)
            atomic_fetch_add(&swaps, 1);

        const unsigned depths[] = {2, 21, 32};
        unsigned depth = depths[round++ % 3];
        returns = 0;
        IH_CHECK_EQ(recursive_fixture(depth), depth);
        IH_CHECK_EQ(returns, depth < 22 ? depth + 1 : 22);
    } while (round < 6 || atomic_load(&finished) != CONTROLLERS + 1);
    ih_barrier(&drained);
    return NULL;
}

static void *control(void *arg) {
    struct controller *ctrl = arg;
    ih_options opts = {enter, leave, NULL, ctrl, IH_LIVE | IH_STACK_FRAME};
    ih_site *site;
    unsigned char saved[16];
    memcpy(saved, (void *)ctrl->target, sizeof saved);

    /* Independent handles contend for the registry while callers run. */
    ih_barrier(&start);
    ih_barrier(&writers_only);
    IH_CHECK_EQ(ih_attach(ctrl->target, &opts, &site), 0);
    while (!atomic_load(&ctrl->leaves))
        sched_yield();
    for (unsigned i = 0; i < CYCLES; ++i) {
        IH_CHECK_EQ(ih_set_leave(site, NULL), 0);
        IH_CHECK_EQ(ih_detach(site), 0);
        IH_CHECK_EQ(ih_enable(site), 0);
        IH_CHECK_EQ(ih_set_leave(site, leave), 0);
        if (i % 64 == 0)
            IH_CHECK_EQ(pthread_kill(workers[(i / 64) % WORKERS], SIGUSR1), 0);
    }
    unsigned before = atomic_load(&ctrl->leaves);
    while (atomic_load(&ctrl->leaves) == before)
        sched_yield();
    IH_CHECK_EQ(ih_detach(site), 0);
    atomic_fetch_add(&finished, 1);
    ih_barrier(&drained);
    /* No pending calls. Serialize the two cold restores. */
    if (ctrl->target == constant)
        ih_barrier(&writers_only);
    IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
    IH_CHECK_EQ(ih_enable(site), -EINVAL);
    IH_CHECK_EQ(memcmp(saved, (void *)ctrl->target, sizeof saved), 0);
    IH_CHECK(ctrl->entries >= ctrl->leaves);
    if (ctrl->target != constant)
        ih_barrier(&writers_only);
    return NULL;
}

IH_TEST(concurrent_hooks) {
    alarm(15);
    struct sigaction sa = {.sa_handler = interrupt}, old;
    IH_CHECK_EQ(sigaction(SIGUSR1, &sa, &old), 0);
    ih_options recursive = {.leave = count_return, .flags = IH_QUIESCENT | IH_STACK_FRAME};
    ih_options got = {.entry = count, .user = &got_hits, .flags = IH_LIVE};
    ih_site *nested, *wrapped;
    void **abs_slot;
    IH_CHECK_EQ(ih_attach(recursive_fixture, &recursive, &nested), 0);
    IH_CHECK_EQ(ih_got_find("", "abs", &abs_slot), 0);
    void *saved = *abs_slot;
    IH_CHECK_EQ(ih_got_attach(abs_slot, &got, &wrapped), 0);
    slot = original;
    struct controller controllers[] = {{.target = live_fixture}, {.target = constant}};
    pthread_t writers[CONTROLLERS];
    IH_CHECK_EQ(pthread_barrier_init(&writers_only, NULL, CONTROLLERS), 0);
    IH_CHECK_EQ(pthread_barrier_init(&start, NULL, WORKERS + CONTROLLERS + 1), 0);
    IH_CHECK_EQ(pthread_barrier_init(&drained, NULL, WORKERS + CONTROLLERS), 0);
    for (unsigned i = 0; i < WORKERS; ++i)
        IH_CHECK_EQ(pthread_create(&workers[i], NULL, worker, NULL), 0);
    for (unsigned i = 0; i < CONTROLLERS; ++i)
        IH_CHECK_EQ(pthread_create(&writers[i], NULL, control, &controllers[i]), 0);
    ih_barrier(&start);
    for (unsigned i = 0; i < 16; ++i) {
        IH_CHECK_EQ(ih_pointer_replace(&slot, original, replacement), 0);
        while (!atomic_load(&swaps))
            sched_yield();
        IH_CHECK_EQ(ih_pointer_replace(&slot, replacement, original), 0);
    }
    while (!atomic_load(&signals))
        sched_yield();
    atomic_fetch_add(&finished, 1);
    for (unsigned i = 0; i < WORKERS; ++i)
        IH_CHECK_EQ(pthread_join(workers[i], NULL), 0);
    for (unsigned i = 0; i < CONTROLLERS; ++i)
        IH_CHECK_EQ(pthread_join(writers[i], NULL), 0);
    IH_CHECK_EQ(pthread_barrier_destroy(&writers_only), 0);
    IH_CHECK_EQ(pthread_barrier_destroy(&drained), 0);
    IH_CHECK_EQ(pthread_barrier_destroy(&start), 0);
    IH_CHECK_EQ(sigaction(SIGUSR1, &old, NULL), 0);
    IH_CHECK(signals && got_hits && swaps && slot == original);
    IH_CHECK_EQ(ih_detach(wrapped), 0);
    IH_CHECK_EQ(ih_reclaim_quiescent(wrapped), 0);
    IH_CHECK(*abs_slot == saved);
    IH_CHECK_EQ(ih_detach(nested), 0);
    IH_CHECK_EQ(ih_reclaim_quiescent(nested), 0);
    alarm(0);
}

int main(void) {
    IH_RUN_SUITE(concurrent_hooks);
}
