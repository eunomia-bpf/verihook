#define _GNU_SOURCE
#include "inline_hook.h"
#include "harness.h"
#include <stdatomic.h>
#include <stdlib.h>
#include <stdio.h>
#include <pthread.h>
#include <sched.h>
#include <dlfcn.h>
/* Calls go through an eagerly bound, full-RELRO JUMP_SLOT in this PIE. */
static _Atomic unsigned hits, returns, stop;
static void entry(ih_context *c, void *u) {
    (void)u;
    IH_CHECK((int)c->args[0] < 0);
    atomic_fetch_add(&hits, 1);
}

static void leave(ih_context *c, void *u) {
    (void)u;
    IH_CHECK(c->retval > 0);
    atomic_fetch_add(&returns, 1);
}

static void replace(ih_context *c, void *u) {
    (void)u;
    c->overridden = 1;
    c->override_value = 123;
}

static int replacement(int x) {
    (void)x;
    return 123;
}

extern int call(int);
static void *worker(void *p) {
    (void)p;
    while (!atomic_load(&stop))
        IH_CHECK(call(-7) == 7);
    return 0;
}

static void exercise(uint64_t mode) {
    atomic_store(&stop, 0);
    atomic_store(&hits, 0);
    atomic_store(&returns, 0);
    void **slot = 0;
    IH_CHECK_EQ(ih_got_find("", "abs", &slot), 0);
    IH_CHECK(slot);
    void *original = atomic_load((_Atomic(void *) *)slot);
    IH_CHECK_EQ(ih_pointer_replace(slot, original, (void *)replacement), 0);
    IH_CHECK(call(-7) == 123);
    IH_CHECK_EQ(ih_pointer_replace(slot, (void *)replacement, original), 0);
    IH_CHECK(call(-7) == 7);
    IH_CHECK_EQ(ih_got_find("", "missing_symbol_ih", &slot), -95);
    IH_CHECK_EQ(ih_got_find("", "abs", &slot), 0);
    ih_options o = {entry, leave, 0, 0, IH_LIVE | mode};
    ih_site *s = 0;
    pthread_t t[8];
    for (unsigned i = 0; i < 8; i++)
        IH_CHECK_EQ(pthread_create(t + i, 0, worker, 0), 0);
    IH_CHECK_EQ(ih_got_attach(slot, &o, &s), 0);
    ih_site *stale = s, *duplicate = 0;
    IH_CHECK_EQ(ih_got_attach(slot, &o, &duplicate), -17);
    IH_CHECK(!duplicate);
    while (!atomic_load(&hits))
        sched_yield();
    for (unsigned i = 0; i < 20000; i++) {
        IH_CHECK_EQ(ih_detach(s), 0);
        IH_CHECK_EQ(ih_enable(s), 0);
    }
    atomic_store(&stop, 1);
    for (unsigned i = 0; i < 8; i++)
        IH_CHECK_EQ(pthread_join(t[i], 0), 0);
    unsigned h = atomic_load(&hits), r = atomic_load(&returns);
    IH_CHECK(h && h == r);
    IH_CHECK_EQ(ih_detach(s), 0);
    IH_CHECK(call(-7) == 7);
    IH_CHECK_EQ(ih_reclaim_quiescent(s), 0);
    IH_CHECK_EQ(ih_reclaim_quiescent(stale), -22);
    IH_CHECK(*slot == original);
    o.entry = 0;
    o.leave = 0;
    o.replace = replace;
    IH_CHECK_EQ(ih_got_attach(slot, &o, &s), 0);
    IH_CHECK(call(-7) == 123);
    IH_CHECK(s != stale);
    IH_CHECK_EQ(ih_detach(stale), -22);
    IH_CHECK_EQ(ih_reclaim_quiescent(stale), -22);
    IH_CHECK(call(-7) == 123);
    IH_CHECK_EQ(ih_detach(s), 0);
    IH_CHECK_EQ(ih_reclaim_quiescent(s), 0);
    o.replace = 0;
    o.entry = entry;
    IH_CHECK_EQ(ih_got_attach(slot, &o, &s), 0);
    IH_CHECK(call(-7) == 7);
    IH_CHECK_EQ(atomic_load(&hits), h + 1);
    IH_CHECK_EQ(ih_detach(s), 0);
    IH_CHECK_EQ(ih_reclaim_quiescent(s), 0);
}

static void shared_library(uint64_t mode) {
    void **slot;
    ih_site *s;
    void *module = dlopen("./target/libgot_fixture.so", RTLD_NOW | RTLD_LOCAL);
    IH_CHECK(module);
    int (*cross)(int) = dlsym(module, "fixture_call");
    IH_CHECK(cross && cross(-7) == 7);
    IH_CHECK_EQ(ih_got_find("./target/libgot_fixture.so", "abs", &slot), 0);
    ih_options o = {entry, leave, NULL, NULL, IH_LIVE | mode};
    unsigned before = hits;
    IH_CHECK_EQ(ih_got_attach(slot, &o, &s), 0);
    IH_CHECK_EQ(cross(-7), 7);
    IH_CHECK_EQ(hits, before + 1);
    IH_CHECK_EQ(ih_detach(s), 0);
    IH_CHECK_EQ(ih_reclaim_quiescent(s), 0);
    IH_CHECK(dlclose(module) == 0);
}

IH_TEST(relro_slots) {
    exercise(0);
    exercise(IH_FAST_ABI);
    exercise(IH_INT_ONLY);
}

IH_TEST(module_filter) {
    shared_library(0);
    shared_library(IH_FAST_ABI);
    shared_library(IH_INT_ONLY);
}

int main(void) {
    IH_RUN_SUITE(relro_slots, module_filter);
}
