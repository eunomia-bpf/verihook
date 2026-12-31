#define _GNU_SOURCE
#include "inline_hook.h"
#include "harness.h"
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static void count(ih_context *c, void *u) {
    (void)c;
    ++*(unsigned *)u;
}

IH_TEST(capacity) {
    enum { N = 2048, STRIDE = 32 };
    size_t size = N * STRIDE + (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *code =
        mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    IH_CHECK(code != MAP_FAILED);
#ifdef __x86_64__
    const unsigned char body[] = {0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0, 0xb8, 42, 0, 0, 0, 0xc3};
#else
    const unsigned body[] = {0xd503201f, 0xd2800540, 0xd65f03c0};
#endif
    for (unsigned i = 0; i < N; ++i)
        memcpy(code + i * STRIDE, body, sizeof body);
    __builtin___clear_cache((char *)code, (char *)code + size);
    IH_CHECK(!mprotect(code, size, PROT_READ | PROT_EXEC));
    static ih_site *sites[N];
    static unsigned hits[N];
    double start = ih_now_ns() / 1e6;
    for (unsigned i = 0; i < N; ++i) {
        ih_options o = {.entry = count, .leave = count, .user = &hits[i], .flags = IH_LIVE};
        int rc = ih_attach(code + i * STRIDE, &o, &sites[i]);
        if (rc)
            fprintf(stderr, "attach site %u of %u failed: %d\n", i + 1, N, rc);
        IH_CHECK(!rc);
    }
    double attached = ih_now_ns() / 1e6;
    for (unsigned i = 0; i < N; ++i) {
        unsigned (*f)(void) = (void *)(code + i * STRIDE);
        IH_CHECK(f() == 42 && hits[i] == 2);
    }
    double called = ih_now_ns() / 1e6;
    for (unsigned i = 0; i < N; ++i)
        IH_CHECK_EQ(ih_detach(sites[i]), 0);
    double detached = ih_now_ns() / 1e6;
    for (unsigned i = 0; i < N; ++i)
        IH_CHECK_EQ(ih_reclaim_quiescent(sites[i]), 0);
    double reclaimed = ih_now_ns() / 1e6;
    for (unsigned i = 0; i < N; ++i) {
        unsigned (*f)(void) = (void *)(code + i * STRIDE);
        IH_CHECK(!memcmp(code + i * STRIDE, body, sizeof body) && f() == 42 && hits[i] == 2);
    }
    IH_CHECK(!munmap(code, size));
    printf("%d live sites (ms): attach %.3f, call %.3f, detach %.3f, reclaim %.3f, total %.3f\n", N,
           attached - start, called - attached, detached - called, reclaimed - detached,
           reclaimed - start);
}

int main(void) {
    IH_RUN_SUITE(capacity);
}
