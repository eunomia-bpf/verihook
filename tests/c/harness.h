#ifndef IH_TEST_HARNESS_H
#define IH_TEST_HARNESS_H

#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static const char *ih_case_name = "setup";
static void (*ih_before_abort)(void);

static _Noreturn void ih_fail(const char *file, int line, const char *expr,
			      int64_t actual, int64_t expected, int error)
{
	signal(SIGPIPE, SIG_IGN);
	fprintf(stderr,
		"[FAIL] %s at %s:%d: %s (expected %lld, actual %lld, errno %d)\n",
		ih_case_name, file, line, expr, (long long)expected,
		(long long)actual, error);
	if (ih_before_abort)
		ih_before_abort();
	abort();
}

/* Evaluate each operand once, even with NDEBUG. Read errno only on failure. */
#define IH_CHECK_EQ(expr, want)                                                \
	do {                                                                   \
		int64_t ih_actual = (int64_t)(expr);                           \
		int64_t ih_expected = (int64_t)(want);                         \
		if (ih_actual != ih_expected)                                  \
			ih_fail(__FILE__, __LINE__, #expr " == " #want,        \
				ih_actual, ih_expected, errno);                \
	} while (0)
#define IH_CHECK(expr)                                                         \
	do {                                                                   \
		if (!(expr))                                                   \
			ih_fail(__FILE__, __LINE__, #expr, 0, 1, errno);       \
	} while (0)

static inline uint64_t ih_now_ns(void)
{
	struct timespec ts;
	IH_CHECK_EQ(clock_gettime(CLOCK_MONOTONIC, &ts), 0);
	return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

#ifdef __linux__
#include <dirent.h>
#include <pthread.h>
#include <sched.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <unistd.h>

/* Hot workers keep calling their targets. Only passive waits yield. */
#define IH_WHILE(condition)                                                    \
	for (uint64_t ih_start = ih_now_ns();                                  \
	     (condition) && ih_in_time(ih_start, __FILE__, __LINE__,           \
				       "timeout (ms): " #condition);)
#define IH_WAIT_UNTIL(condition)                                               \
	do {                                                                   \
		IH_WHILE(!(condition)) sched_yield();                          \
	} while (0)

static inline int ih_in_time(uint64_t start, const char *file, int line,
			     const char *condition)
{
	uint64_t elapsed = ih_now_ns() - start;
	if (elapsed >= 30000000000ULL)
		ih_fail(file, line, condition, elapsed / 1000000, 30000,
			ETIMEDOUT);
	return 1;
}

static inline void ih_unblock(int sig)
{
	sigset_t set;
	IH_CHECK_EQ(sigemptyset(&set), 0);
	IH_CHECK_EQ(sigaddset(&set, sig), 0);
	IH_CHECK_EQ(pthread_sigmask(SIG_UNBLOCK, &set, NULL), 0);
}

static inline pid_t ih_fork(void)
{
	pid_t parent = getpid();
	pid_t pid = fork();
	if (!pid && (prctl(PR_SET_PDEATHSIG, SIGKILL) || getppid() != parent))
		_exit(127);
	return pid;
}

static inline int ih_wait_child(pid_t pid, int *status, uint64_t timeout_ns)
{
	uint64_t start = ih_now_ns();
	do {
		pid_t rc = waitpid(pid, status, WNOHANG);
		if (rc == pid)
			return 1;
		IH_CHECK(rc == 0 || (rc < 0 && errno == EINTR));
		sched_yield();
	} while (ih_now_ns() - start < timeout_ns);
	return 0;
}

static inline int ih_reap(pid_t pid)
{
	int status;
	if (!ih_wait_child(pid, &status, 30000000000ULL)) {
		kill(-pid, SIGKILL);
		kill(pid, SIGKILL);
		IH_CHECK(ih_wait_child(pid, &status, 5000000000ULL));
		ih_fail(__FILE__, __LINE__,
			"child timeout after 30000 ms (pid)", pid, 0,
			ETIMEDOUT);
	}
	return status;
}

#ifdef PTHREAD_BARRIER_SERIAL_THREAD
static inline void ih_barrier(pthread_barrier_t *barrier)
{
	int rc = pthread_barrier_wait(barrier);
	IH_CHECK(rc == 0 || rc == PTHREAD_BARRIER_SERIAL_THREAD);
}
#endif
#endif

/* pthread_join can return before the kernel unlinks the exiting TID. */
static inline void ih_wait_task_count(unsigned expected, uint64_t timeout_ms)
{
#ifdef __linux__
	uint64_t start = ih_now_ns();
	for (;;) {
		DIR *tasks = opendir("/proc/self/task");
		IH_CHECK(tasks);
		unsigned count = 0;
		struct dirent *entry;
		errno = 0;
		while ((entry = readdir(tasks)))
			if (strcmp(entry->d_name, ".") &&
			    strcmp(entry->d_name, ".."))
				++count;
		int error = errno;
		IH_CHECK_EQ(closedir(tasks), 0);
		IH_CHECK_EQ(error, 0);
		if (count == expected)
			return;
		if ((ih_now_ns() - start) / 1000000 >= timeout_ms)
			ih_fail(__FILE__, __LINE__, "task count", count,
				expected, ETIMEDOUT);
		nanosleep(&(struct timespec){ .tv_nsec = 1000000 }, NULL);
	}
#else
	(void)expected;
	(void)timeout_ms;
#endif
}

static inline void ih_wait_single_threaded(uint64_t timeout_ms)
{
	ih_wait_task_count(1, timeout_ms);
}

struct ih_test_case {
	const char *name;
	void (*run)(void);
};

#define IH_TEST(name)                                                          \
	static void name##_test(void);                                         \
	static const struct ih_test_case name = { #name, name##_test };        \
	static void name##_test(void)

#define IH_RUN_SUITE(...)                                                      \
	do {                                                                   \
		const struct ih_test_case cases[] = { __VA_ARGS__ };           \
		for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {  \
			ih_case_name = cases[i].name;                          \
			uint64_t start = ih_now_ns();                          \
			cases[i].run();                                        \
			printf("[PASS] %s (%.2f ms)\n", ih_case_name,          \
			       (ih_now_ns() - start) / 1e6);                   \
		}                                                              \
	} while (0)

#endif
