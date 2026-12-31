#define _GNU_SOURCE
#include "../include/inline_hook.h"
#include "../tests/c/harness.h"
#include <stdatomic.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#ifdef USE_GUM
#include "frida-gum.h"
#endif

enum { ROUNDS = 21, STRIDE = 64, MAX_SITES = 4096, MAX_THREADS = 8 };
typedef uint64_t (*function)(uint64_t);
typedef double samples[ROUNDS];
static unsigned rounds = ROUNDS, iterations = 100000;
static int json, smoke;
static unsigned char *code;
static _Thread_local volatile uint64_t observed;

static int order(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double percentile(const double *sorted, unsigned pct) {
    return sorted[(rounds * pct - 1) / 100];
}

static void report(const char *suite, const char *name, unsigned threads, unsigned sites,
                   unsigned ops, samples ns, long rss_kib) {
    static unsigned rows;
    double mean = 0;
    for (unsigned i = 0; i < rounds; ++i)
        mean += ns[i] / rounds;
    IH_CHECK(mean > 0);
    qsort(ns, rounds, sizeof ns[0], order);
    char rss[32];
    if (!strcmp(suite, "scale"))
        snprintf(rss, sizeof rss, "%ld", rss_kib);
    else
        strcpy(rss, json ? "null" : "—");
    const char *format;
    if (json) {
        if (rows++)
            puts(",");
        format = "{\"suite\":\"%s\",\"case\":\"%s\",\"threads\":%u,\"sites\":%u,"
                 "\"rounds\":%u,\"ops_per_round\":%u,\"min_ns\":%.9g,\"p50_ns\":%.9g,"
                 "\"p95_ns\":%.9g,\"p99_ns\":%.9g,\"max_ns\":%.9g,\"mean_ns\":%.9g,"
                 "\"mops_s\":%.9g,\"rss_delta_kib\":%s}";
    } else {
        format = "| %s | %s | %u | %u | %u | %u | %.2f | %.2f | %.2f | %.2f | %.2f | %.2f | %.5g | "
                 "%s |\n";
    }
    printf(format, suite, name, threads, sites, rounds, ops, ns[0], percentile(ns, 50),
           percentile(ns, 95), percentile(ns, 99), ns[rounds - 1], mean, 1000 / mean, rss);
}

/* Identical register-only leaf at each site. Forming (but never using) an SP
 * alias prevents automatic frame selection so TLS and explicit frames differ. */
static void make_targets(size_t size) {
#ifdef __x86_64__
    /* 8-byte NOP; lea -8(%rsp),%r11; lea 1(%rdi),%rax; ret */
    const unsigned char body[] = {0x0f, 0x1f, 0x84, 0,    0,    0,    0,    0, 0x4c,
                                  0x8d, 0x5c, 0x24, 0xf8, 0x48, 0x8d, 0x47, 1, 0xc3};
#else
    /* nop; sub x9,sp,#16; add x0,x0,#1; ret */
    const uint32_t body[] = {0xd503201f, 0xd10043e9, 0x91000400, 0xd65f03c0};
#endif
    code = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    IH_CHECK(code != MAP_FAILED);
    for (size_t i = 0; i < size; i += STRIDE)
        memcpy(code + i, body, sizeof body);
    __builtin___clear_cache((char *)code, (char *)code + size);
    IH_CHECK_EQ(mprotect(code, size, PROT_READ | PROT_EXEC), 0);
}

struct caller {
    pthread_barrier_t *barrier;
    void *volatile *slot;
    unsigned increment;
    uint64_t begin[ROUNDS], end[ROUNDS];
};

static void *invoke(void *arg) {
    struct caller *caller = arg;
    for (unsigned i = 0; i <= rounds; ++i) {
        unsigned n = i ? iterations : iterations / 5;
        uint64_t sum = 0;
        ih_barrier(caller->barrier);
        uint64_t start = ih_now_ns();
        for (unsigned j = 0; j < n; ++j) {
            function fn = *caller->slot;
            sum += fn(j);
        }
        uint64_t end = ih_now_ns();
        IH_CHECK_EQ(sum, (uint64_t)n * (n - 1) / 2 + (uint64_t)n * caller->increment);
        if (i) {
            caller->begin[i - 1] = start;
            caller->end[i - 1] = end;
        }
    }
    return NULL;
}

static void measure(const char *suite, const char *name, void **slot, unsigned increment,
                    unsigned threads) {
    struct caller callers[MAX_THREADS];
    pthread_t ids[MAX_THREADS];
    pthread_barrier_t barrier;
    IH_CHECK_EQ(pthread_barrier_init(&barrier, NULL, threads), 0);
    for (unsigned i = 0; i < threads; ++i) {
        callers[i] = (struct caller){.barrier = &barrier, .slot = slot, .increment = increment};
        IH_CHECK_EQ(pthread_create(&ids[i], NULL, invoke, &callers[i]), 0);
    }
    for (unsigned i = 0; i < threads; ++i)
        IH_CHECK_EQ(pthread_join(ids[i], NULL), 0);
    IH_CHECK_EQ(pthread_barrier_destroy(&barrier), 0);

    /* Wall time across all callers, excluding thread creation and the barrier. */
    samples ns;
    unsigned ops = threads * iterations;
    for (unsigned r = 0; r < rounds; ++r) {
        uint64_t first = UINT64_MAX, last = 0;
        for (unsigned i = 0; i < threads; ++i) {
            if (callers[i].begin[r] < first)
                first = callers[i].begin[r];
            if (callers[i].end[r] > last)
                last = callers[i].end[r];
        }
        ns[r] = (double)(last - first) / ops;
    }
    report(suite, name, threads, !strcmp(name, "raw") ? 0 : 1, ops, ns, 0);
}

#ifdef USE_GUM
static void gum_enter(GumInvocationContext *c, void *user) {
    (void)user;
    observed += (uintptr_t)gum_invocation_context_get_nth_argument(c, 0);
}

static void gum_leave(GumInvocationContext *c, void *user) {
    (void)user;
    observed += (uintptr_t)gum_invocation_context_get_return_value(c);
}

static uint64_t gum_override(uint64_t x) {
    return x + 42;
}

static void gum_hot(void) {
    void *slot = code;
    gum_init_embedded();
    GumInterceptor *interceptor = gum_interceptor_obtain();
    measure("gum", "raw", &slot, 1, 1);
    for (int paired = 0; paired <= 1; ++paired) {
        GumInvocationListener *listener =
            paired ? gum_make_call_listener(gum_enter, gum_leave, NULL, NULL)
                   : gum_make_probe_listener(gum_enter, NULL, NULL);
        IH_CHECK_EQ(gum_interceptor_attach(interceptor, code, listener, NULL), GUM_ATTACH_OK);
        measure("gum", paired ? "entry+leave" : "entry", &slot, 1, 1);
        gum_interceptor_detach(interceptor, listener);
        IH_CHECK(gum_interceptor_flush(interceptor));
        g_object_unref(listener);
    }
    IH_CHECK_EQ(gum_interceptor_replace(interceptor, code, gum_override, NULL, NULL),
                GUM_REPLACE_OK);
    measure("gum", "replace", &slot, 42, 1);
    gum_interceptor_revert(interceptor, code);
    IH_CHECK(gum_interceptor_flush(interceptor));
    g_object_unref(interceptor);
    gum_deinit_embedded();
}
#else
static void enter(ih_context *c, void *user) {
    (void)user;
    observed += c->args[0];
}

static void leave(ih_context *c, void *user) {
    (void)user;
    observed += c->retval;
}

static void override(ih_context *c, void *user) {
    (void)user;
    c->overridden = 1;
    c->override_value = c->args[0] + 42;
}

static uint64_t direct(uint64_t x) {
    return x + 42;
}

enum path { RAW, INLINE, GOT, POINTER };
struct scenario {
    const char *name;
    enum path path;
    uint64_t flags;
    ih_callback leave, replace;
    int scaling;
};

static void hits(int mt) {
    const struct scenario cases[] = {
        {"raw", RAW, 0, NULL, NULL, 0},
        {"inline full", INLINE, 0, NULL, NULL, 1},
        {"inline fast ABI", INLINE, IH_FAST_ABI, NULL, NULL, 0},
        {"inline int only", INLINE, IH_INT_ONLY, NULL, NULL, 0},
        {"entry+leave TLS", INLINE, 0, leave, NULL, 1},
        {"entry+leave stack", INLINE, IH_STACK_FRAME, leave, NULL, 0},
        {"override", INLINE, 0, NULL, override, 0},
        {"GOT entry", GOT, 0, NULL, NULL, 1},
        {"pointer replace", POINTER, 0, NULL, NULL, 1},
    };
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        const struct scenario *s = &cases[i];
        if (mt && !s->scaling)
            continue;
        ih_options opts = {s->replace ? NULL : enter, s->leave, s->replace, NULL,
                           IH_LIVE | s->flags};
        void *slot = code;
        ih_site *site = NULL;
        if (s->path == INLINE)
            IH_CHECK_EQ(ih_attach(code, &opts, &site), 0);
        else if (s->path == GOT)
            IH_CHECK_EQ(ih_got_attach(&slot, &opts, &site), 0);
        else if (s->path == POINTER)
            IH_CHECK_EQ(ih_pointer_replace(&slot, code, direct), 0);

        unsigned increment = s->replace || s->path == POINTER ? 42 : 1;
        observed = 0;
        IH_CHECK_EQ(((function)slot)(7), 7 + increment);
        IH_CHECK_EQ(observed, site && !s->replace ? (s->leave ? 15 : 7) : 0);
        for (unsigned n = 1; n <= (mt ? MAX_THREADS : 1); n *= 2)
            measure(mt ? "mt" : "hot", s->name, &slot, increment, n);
        if (site) {
            IH_CHECK_EQ(ih_detach(site), 0);
            IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
        } else if (s->path == POINTER) {
            IH_CHECK_EQ(ih_pointer_replace(&slot, direct, code), 0);
        }
        IH_CHECK(slot == code);
        IH_CHECK_EQ(((function)slot)(7), 8);
    }
}

/* Force cooperative IH_LIVE publication on Linux (five separate NOPs on
 * x86, an ADD on Arm). The worker exits the target before we reclaim it. */
#ifdef __x86_64__
__attribute__((patchable_function_entry(5)))
#endif
__attribute__((noipa, section("control_probe"), aligned(65536))) static uint64_t
probe(uint64_t x) {
    return x + 1;
}

static atomic_int running, ready;
static uint64_t max_gap;

static void *load(void *unused) {
    (void)unused;
    IH_CHECK_EQ(probe(7), 8);
    uint64_t prev = ih_now_ns();
    atomic_store(&ready, 1);
    max_gap = 0;
    do {
        IH_CHECK_EQ(probe(7), 8);
        uint64_t now = ih_now_ns();
        if (now - prev > max_gap)
            max_gap = now - prev;
        prev = now;
        if (observed && atomic_load_explicit(&ready, memory_order_relaxed) == 1)
            atomic_store(&ready, 2);
    } while (atomic_load(&running));
    return NULL;
}

static void control(int live) {
    ih_options opts = {.entry = enter, .flags = live ? IH_LIVE : IH_QUIESCENT};
    samples attach, detach, enable, set_leave, reclaim, pause;
    for (unsigned i = 0; i <= rounds; ++i) {
        /* Overwrite sample zero after the warmup. */
        unsigned r = i ? i - 1 : 0;
        pthread_t thread;
        if (live) {
            atomic_store(&ready, 0);
            atomic_store(&running, 1);
            IH_CHECK_EQ(pthread_create(&thread, NULL, load, NULL), 0);
            while (!atomic_load(&ready))
                sched_yield();
        }
        ih_site *site;
        uint64_t start = ih_now_ns();
        IH_CHECK_EQ(ih_attach(probe, &opts, &site), 0);
        attach[r] = ih_now_ns() - start;
        /* Include the first caller timestamp after publication in the gap. */
        while (live && atomic_load(&ready) != 2)
            sched_yield();
        start = ih_now_ns();
        IH_CHECK_EQ(ih_detach(site), 0);
        detach[r] = ih_now_ns() - start;
        start = ih_now_ns();
        IH_CHECK_EQ(ih_enable(site), 0);
        enable[r] = ih_now_ns() - start;
        start = ih_now_ns();
        IH_CHECK_EQ(ih_set_leave(site, leave), 0);
        set_leave[r] = ih_now_ns() - start;
        observed = 0;
        IH_CHECK_EQ(probe(7), 8);
        IH_CHECK_EQ(observed, 15);
        IH_CHECK_EQ(ih_detach(site), 0);
        if (live) {
            atomic_store(&running, 0);
            IH_CHECK_EQ(pthread_join(thread, NULL), 0);
            pause[r] = max_gap;
        }
        start = ih_now_ns();
        IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
        reclaim[r] = ih_now_ns() - start;
    }
    report("control", live ? "live attach" : "idle attach", live, 1, 1, attach, 0);
    report("control", live ? "live detach" : "idle detach", live, 1, 1, detach, 0);
    report("control", live ? "live enable" : "idle enable", live, 1, 1, enable, 0);
    report("control", live ? "live set_leave" : "idle set_leave", live, 1, 1, set_leave, 0);
    report("control", live ? "live reclaim after drain" : "idle reclaim", 0, 1, 1, reclaim, 0);
    if (live)
        report("control", "live max caller gap", 1, 1, 1, pause, 0);
}

static long rss_kib(void) {
    FILE *file = fopen("/proc/self/smaps_rollup", "r");
    IH_CHECK(file);
    long rss = -1;
    char line[256];
    while (fgets(line, sizeof line, file))
        if (sscanf(line, "Rss: %ld", &rss) == 1)
            break;
    IH_CHECK_EQ(fclose(file), 0);
    IH_CHECK(rss >= 0);
    return rss;
}

static void scale(unsigned n) {
    static ih_site *sites[MAX_SITES];
    ih_options opts = {.entry = enter, .flags = IH_LIVE};
    samples attach, lookup, toggle;
    long before = rss_kib(), delta = 0;
    for (unsigned i = 0; i + 1 < n; ++i)
        IH_CHECK_EQ(ih_attach(code + STRIDE * i, &opts, &sites[i]), 0);

    /* Keep N-1 sites active and sample the marginal cost of the Nth site. */
    for (unsigned i = 0; i <= rounds; ++i) {
        unsigned r = i ? i - 1 : 0;
        unsigned char *target = code + STRIDE * (n - 1);
        ih_site *last;
        uint64_t start = ih_now_ns();
        IH_CHECK_EQ(ih_attach(target, &opts, &last), 0);
        attach[r] = ih_now_ns() - start;
        if (!i)
            delta = rss_kib() - before;
        IH_CHECK_EQ(((function)target)(7), 8);
        start = ih_now_ns();
        IH_CHECK_EQ(ih_enable(last), 0);
        lookup[r] = ih_now_ns() - start;
        start = ih_now_ns();
        IH_CHECK_EQ(ih_detach(last), 0);
        IH_CHECK_EQ(ih_enable(last), 0);
        toggle[r] = ih_now_ns() - start;
        IH_CHECK_EQ(ih_detach(last), 0);
        IH_CHECK_EQ(ih_reclaim_quiescent(last), 0);
    }
    for (unsigned i = 0; i + 1 < n; ++i) {
        IH_CHECK_EQ(ih_detach(sites[i]), 0);
        IH_CHECK_EQ(ih_reclaim_quiescent(sites[i]), 0);
    }
    report("scale", "attach Nth", 0, n, 1, attach, delta);
    report("scale", "lookup (enabled)", 0, n, 1, lookup, delta);
    report("scale", "detach+enable", 0, n, 1, toggle, delta);
}
#endif

enum suites { HOT = 1, MT = 2, CONTROL = 4, SCALE = 8, ALL = HOT | MT | CONTROL | SCALE };

int main(int argc, char **argv) {
    unsigned selected = 0;
    for (int i = 1; i < argc; ++i) {
        const char *arg = argv[i];
        if (!strcmp(arg, "--json"))
            json = 1;
        else if (!strcmp(arg, "--markdown"))
            json = 0;
        else if (!strcmp(arg, "--smoke"))
            smoke = 1;
        else if (!strcmp(arg, "--hot"))
            selected |= HOT;
        else if (!strcmp(arg, "--mt"))
            selected |= MT;
        else if (!strcmp(arg, "--control"))
            selected |= CONTROL;
        else if (!strcmp(arg, "--scale"))
            selected |= SCALE;
        else if (!strcmp(arg, "--all"))
            selected = ALL;
        else {
            fprintf(stderr,
                    "usage: %s [--hot --mt --control --scale | --all] [--smoke] [--json | "
                    "--markdown]\n",
                    argv[0]);
            return !strcmp(arg, "--help") ? 0 : 2;
        }
    }
#ifdef USE_GUM
    if (selected && selected != HOT) {
        fputs("Gum supports --hot only\n", stderr);
        return 2;
    }
#else
    if (!selected)
        selected = ALL;
#endif
    if (smoke) {
        rounds = 3;
        iterations = 1000;
    }
    size_t size = STRIDE * (selected & SCALE && !smoke ? MAX_SITES : 64);
    make_targets(size);
    if (json)
        puts("[");
    else
        puts("| suite | case | callers | sites | rounds | ops/round | min ns | p50 ns | p95 ns | "
             "p99 ns | max ns | mean ns | Mops/s | RSS Δ KiB |\n"
             "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|");
#ifdef USE_GUM
    gum_hot();
#else
    if (selected & HOT)
        hits(0);
    if (selected & MT)
        hits(1);
    if (selected & CONTROL) {
        control(0);
        control(1);
    }
    if (selected & SCALE) {
        scale(1);
        scale(64);
        if (!smoke) {
            scale(1024);
            scale(4096);
        }
    }
#endif
    if (json)
        puts("\n]");
    IH_CHECK_EQ(munmap(code, size), 0);
}
