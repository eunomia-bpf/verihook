#include "inline_hook.h"
#include "harness.h"
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
extern int hot(int);
static _Atomic unsigned stop, hits;
static void enter(ih_context *c, void *u) {
    (void)u;
    IH_CHECK(c->args[0] == 7);
    atomic_fetch_add(&hits, 1);
}

static void *worker(void *p) {
    (void)p;
    while (!atomic_load(&stop))
        IH_CHECK(hot(7) == 8);
    return 0;
}

static void exercise(uint64_t mode) {
    atomic_store(&stop, 0);
    atomic_store(&hits, 0);
    ih_site *s = 0;
    ih_options o = {enter, 0, 0, 0, IH_LIVE | mode};
    pthread_t t[8];
    for (unsigned i = 0; i < 8; i++)
        IH_CHECK_EQ(pthread_create(t + i, 0, worker, 0), 0);
    o.flags |= IH_HOTPATCH;
    IH_CHECK_EQ(ih_attach((void *)hot, &o, &s), 0);
    while (!atomic_load(&hits))
        sched_yield();
    for (unsigned i = 0; i < 20000; i++) {
        IH_CHECK_EQ(ih_detach(s), 0);
        IH_CHECK_EQ(ih_enable(s), 0);
    }
    atomic_store(&stop, 1);
    for (unsigned i = 0; i < 8; i++)
        IH_CHECK_EQ(pthread_join(t[i], 0), 0);
    IH_CHECK(hits);
    IH_CHECK_EQ(ih_detach(s), 0);
    IH_CHECK_EQ(ih_reclaim_quiescent(s), 0);
    IH_CHECK(hot(7) == 8);
    printf("hotpatch: 8 callers, 20000 cycles, hits=%u; live coverage 0/1 -> 1/1\n", hits);
}

IH_TEST(hotpatch) {
    exercise(0);
    exercise(IH_FAST_ABI);
    exercise(IH_INT_ONLY);
}

int main(void) {
    IH_RUN_SUITE(hotpatch);
}
