#include "inline_hook.h"
#include "harness.h"
#include <dlfcn.h>
#include <pthread.h>
#include <sched.h>
#include <setjmp.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>

#ifdef LATE_LOAD
#define API(name) static __typeof__(&ih_##name) name
#else
#define API(name) static __typeof__(&ih_##name) const name = ih_##name
#endif
API(attach);
API(got_attach);
API(set_leave);
API(detach);
API(reclaim_quiescent);

static jmp_buf escape;
static _Atomic int phase;
static unsigned entries, returns;
static uintptr_t entry_sp;
enum action { NORMAL, JUMP, BLOCK };

__attribute__((noipa, section("probes"), aligned(65536),
               patchable_function_entry(16, 0))) static long
target(long action) {
    if (action == JUMP)
        longjmp(escape, 1);
    if (action == BLOCK) {
        atomic_store(&phase, 1);
        while (atomic_load(&phase) == 1)
            sched_yield();
    }
    return 42;
}

static long (*volatile slot)(long) = target;

static void enter(ih_context *c, void *user) {
    IH_CHECK(user == &entries && c->ip == (uintptr_t)target);
    entry_sp = c->sp;
    entries++;
}

static void leave(ih_context *c, void *user) {
    IH_CHECK(user == &entries && c->ip == (uintptr_t)target);
    IH_CHECK(c->sp == entry_sp && c->retval == 42);
#ifdef __x86_64__
    IH_CHECK(!c->gpr[7] || c->gpr[7] == entry_sp + 8);
#else
    IH_CHECK(!c->gpr[31] || c->gpr[31] == entry_sp);
#endif
    returns++;
}

static void jump_out(void) {
    unsigned before = entries;
    if (!setjmp(escape)) {
        slot(JUMP);
        abort();
    }
    IH_CHECK(entries == before + 1);
}

static void *downgrade(void *site) {
    for (int i = 0; i < 65; i++) {
        while (atomic_load(&phase) != 1)
            sched_yield();
        IH_CHECK_EQ(set_leave(site, NULL), 0);
        atomic_store(&phase, 0);
    }
    return NULL;
}

static void exercise(unsigned mode, int got) {
    ih_site *site = NULL;
    ih_options o = {
        .entry = enter, .user = &entries, .flags = mode | (got ? IH_LIVE : IH_QUIESCENT)};
    entries = returns = 0;
    if (got)
        IH_CHECK_EQ(got_attach((void **)&slot, &o, &site), 0);
    else
        IH_CHECK_EQ(attach(target, &o, &site), 0);
    jump_out();
    IH_CHECK_EQ(set_leave(site, leave), 0);
    IH_CHECK(slot(NORMAL) == 42 && returns == 1);
    IH_CHECK_EQ(set_leave(site, NULL), 0);
    jump_out();
    IH_CHECK(slot(NORMAL) == 42 && entries == 4 && returns == 1);

    /* Reuse the same thread's TLS beyond capacity to expose any lost pop. */
    pthread_t worker;
    IH_CHECK_EQ(pthread_create(&worker, NULL, downgrade, site), 0);
    for (int i = 0; i < 65; i++) {
        IH_CHECK_EQ(set_leave(site, leave), 0);
        IH_CHECK(slot(BLOCK) == 42 && returns == 1);
    }
    IH_CHECK_EQ(pthread_join(worker, NULL), 0);
    IH_CHECK(entries == 69);
    IH_CHECK_EQ(set_leave(site, leave), 0);
    IH_CHECK(slot(NORMAL) == 42 && returns == 2);
    IH_CHECK_EQ(detach(site), 0);
    IH_CHECK_EQ(reclaim_quiescent(site), 0);
    IH_CHECK(set_leave(site, leave) == -22 && slot == target);
}

IH_TEST(dynamic_leave) {
    IH_CHECK_EQ(set_leave(NULL, leave), -22);
    for (unsigned mode = 0; mode <= IH_INT_ONLY; mode += IH_FAST_ABI)
        for (int got = 0; got <= 1; got++)
            exercise(mode, got);
}

int main(int argc, char **argv) {
#ifdef LATE_LOAD
    IH_CHECK(argc == 3 && !getenv("GLIBC_TUNABLES"));
    IH_CHECK(!dlopen(argv[1], RTLD_NOW | RTLD_NOLOAD));
    void *fixture = dlopen(argv[2], RTLD_NOW | RTLD_LOCAL);
    if (!fixture) {
        fprintf(stderr, "%s\n", dlerror());
        return 1;
    }
    void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!lib) {
        fprintf(stderr, "%s\n", dlerror());
        return 1;
    }
#define LOAD(name) IH_CHECK((name = dlsym(lib, "ih_" #name)))
    LOAD(attach);
    LOAD(got_attach);
    LOAD(set_leave);
    LOAD(detach);
    LOAD(reclaim_quiescent);
#else
    (void)argc;
    (void)argv;
#endif
    IH_RUN_SUITE(dynamic_leave);
#ifdef LATE_LOAD
    IH_CHECK(!dlclose(lib));
    IH_CHECK(!dlclose(fixture));
    puts("Late dlopen after 1000 bytes of initial-exec TLS without GLIBC_TUNABLES passed");
#endif
}
