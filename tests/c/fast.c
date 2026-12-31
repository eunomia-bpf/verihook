#include "inline_hook.h"
#include "harness.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdint.h>

#define PROBE                                                                                      \
    __attribute__((noipa, section("probes"), aligned(65536), patchable_function_entry(16, 0)))
typedef struct {
    double a, b;
} pair;
typedef struct {
    double a, b, c, d;
} quad;
typedef struct {
    uint64_t a, b, c;
} large;
static PROBE double sum(int n, ...) {
    va_list ap;
    va_start(ap, n);
    double x = 0;
    for (int i = 0; i < n; i++)
        x += va_arg(ap, double);
    va_end(ap);
    return x;
}

static PROBE pair two(double x) {
    return (pair){x, x + 1};
}

static PROBE quad four(double x) {
    return (quad){x, x + 1, x + 2, x + 3};
}

static PROBE large indirect(uint64_t x) {
    return (large){x, x + 1, x + 2};
}

static PROBE __int128 wide(uint64_t x) {
    return ((__int128)x << 64) | (x + 1);
}

static PROBE uint64_t add(uint64_t x) {
    return x + 5;
}

static volatile double noise = 0.5;
static unsigned hits;
static uintptr_t expected_sp, expected_fp;
static void integer(ih_context *c, void *u) {
    (void)u;
    IH_CHECK(!c->flags && !c->gpr[0]);
#ifdef __x86_64__
    IH_CHECK(c->gpr[7] == c->sp || c->gpr[7] == c->sp + 8);
    if (expected_sp)
        IH_CHECK(c->gpr[6] == expected_fp && c->gpr[7] == expected_sp);
#else
    IH_CHECK(c->gpr[31] == c->sp);
    if (expected_sp)
        IH_CHECK(c->gpr[29] == expected_fp);
#endif
    if (expected_sp)
        IH_CHECK(c->sp == expected_sp);
    hits++;
}

static void floating(ih_context *c, void *u) {
    integer(c, u);
    noise = noise * 0.5 + 1;
#ifdef __x86_64__
    __asm__ volatile(
        "pxor %%xmm0,%%xmm0; pxor %%xmm1,%%xmm1; pxor %%xmm2,%%xmm2; pxor %%xmm3,%%xmm3;"
        "pxor %%xmm4,%%xmm4; pxor %%xmm5,%%xmm5; pxor %%xmm6,%%xmm6; pxor %%xmm7,%%xmm7" ::
            : "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7");
#else
    __asm__ volatile("movi v0.16b,#0; movi v1.16b,#0; movi v2.16b,#0; movi v3.16b,#0;"
                     "movi v4.16b,#0; movi v5.16b,#0; movi v6.16b,#0; movi v7.16b,#0; mov x8,xzr" ::
                         : "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "x8");
#endif
}

static void replace(ih_context *c, void *u) {
    (void)u;
    IH_CHECK(add(7) == 12);
    c->overridden = 1;
    c->override_value = c->args[0] + 77;
}

static void drop(ih_site *s) {
    IH_CHECK_EQ(ih_detach(s), 0);
    IH_CHECK_EQ(ih_reclaim_quiescent(s), 0);
    IH_CHECK(hits == 2);
    hits = 0;
}

IH_TEST(fast_abi) {
    ih_site *s;
    ih_options o = {.flags = IH_LIVE | IH_INT_ONLY | IH_FAST_ABI};
    IH_CHECK(ih_attach(add, &o, &s) == -22 && !s);
    o.flags = IH_QUIESCENT | 64;
    IH_CHECK(ih_attach(add, &o, &s) == -22 && !s);
    for (unsigned mode = 8; mode <= 16; mode += 8) {
        o.flags = IH_QUIESCENT | mode;
        o.entry = o.leave = mode == IH_FAST_ABI ? floating : integer;
        o.replace = 0;
        IH_CHECK_EQ(ih_attach(sum, &o, &s), 0);
        IH_CHECK(sum(8, 1., 2., 3., 4., 5., 6., 7., 8.) == 36.);
        drop(s);
        IH_CHECK_EQ(ih_attach(two, &o, &s), 0);
        pair p = two(4.);
        IH_CHECK(p.a == 4 && p.b == 5);
        drop(s);
        IH_CHECK_EQ(ih_attach(four, &o, &s), 0);
        quad q = four(5.);
        IH_CHECK(q.a == 5 && q.b == 6 && q.c == 7 && q.d == 8);
        drop(s);
        IH_CHECK_EQ(ih_attach(indirect, &o, &s), 0);
        large a = indirect(9);
        IH_CHECK(a.a == 9 && a.b == 10 && a.c == 11);
        drop(s);
        IH_CHECK_EQ(ih_attach(wide, &o, &s), 0);
        IH_CHECK(wide(42) == (((__int128)42 << 64) | 43));
        drop(s);
        o.replace = replace;
        IH_CHECK_EQ(ih_attach(add, &o, &s), 0);
        uintptr_t sp;
#ifdef __x86_64__
        __asm__ volatile("mov %%rsp,%0; mov %%rbp,%1" : "=r"(sp), "=r"(expected_fp));
        expected_sp = sp - 8;
#else
        __asm__ volatile("mov %0,sp; mov %1,x29" : "=r"(sp), "=r"(expected_fp));
        expected_sp = sp;
#endif
        IH_CHECK(add(5) == 82 && hits == 1);
        expected_sp = 0;
        IH_CHECK_EQ(ih_detach(s), 0);
        IH_CHECK_EQ(add(5), 10);
        IH_CHECK_EQ(ih_enable(s), 0);
        IH_CHECK_EQ(add(6), 83);
        drop(s);
    }
    puts("Fast argument, return, nested override and lifecycle checks passed");
}

int main(void) {
    IH_RUN_SUITE(fast_abi);
}
