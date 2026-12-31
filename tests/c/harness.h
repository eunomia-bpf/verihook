#ifndef IH_TEST_HARNESS_H
#define IH_TEST_HARNESS_H

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static const char *ih_case_name = "setup";

static _Noreturn void ih_fail(const char *file, int line, const char *expr, int64_t actual,
                              int64_t expected, int error) {
    fprintf(stderr, "[FAIL] %s at %s:%d: %s (expected %lld, actual %lld, errno %d)\n", ih_case_name,
            file, line, expr, (long long)expected, (long long)actual, error);
    abort();
}

/* Evaluate each operand once, even with NDEBUG. Read errno only on failure. */
#define IH_CHECK_EQ(expr, want)                                                                    \
    do {                                                                                           \
        int64_t ih_actual = (int64_t)(expr);                                                       \
        int64_t ih_expected = (int64_t)(want);                                                     \
        if (ih_actual != ih_expected)                                                              \
            ih_fail(__FILE__, __LINE__, #expr " == " #want, ih_actual, ih_expected, errno);        \
    } while (0)
#define IH_CHECK(expr)                                                                             \
    do {                                                                                           \
        if (!(expr))                                                                               \
            ih_fail(__FILE__, __LINE__, #expr, 0, 1, errno);                                       \
    } while (0)

static inline uint64_t ih_now_ns(void) {
    struct timespec ts;
    IH_CHECK_EQ(clock_gettime(CLOCK_MONOTONIC, &ts), 0);
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

#ifdef __linux__
#include <pthread.h>
#ifdef PTHREAD_BARRIER_SERIAL_THREAD
static inline void ih_barrier(pthread_barrier_t *barrier) {
    int rc = pthread_barrier_wait(barrier);
    IH_CHECK(rc == 0 || rc == PTHREAD_BARRIER_SERIAL_THREAD);
}
#endif
#endif

struct ih_test_case {
    const char *name;
    void (*run)(void);
};

#define IH_TEST(name)                                                                              \
    static void name##_test(void);                                                                 \
    static const struct ih_test_case name = {#name, name##_test};                                  \
    static void name##_test(void)

#define IH_RUN_SUITE(...)                                                                          \
    do {                                                                                           \
        const struct ih_test_case cases[] = {__VA_ARGS__};                                         \
        for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {                              \
            ih_case_name = cases[i].name;                                                          \
            uint64_t start = ih_now_ns();                                                          \
            cases[i].run();                                                                        \
            printf("[PASS] %s (%.2f ms)\n", ih_case_name, (ih_now_ns() - start) / 1e6);            \
        }                                                                                          \
    } while (0)

#endif
