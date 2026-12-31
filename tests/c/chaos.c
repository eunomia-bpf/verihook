#define _GNU_SOURCE
#include "inline_hook.h"
#include "harness.h"
#include <dlfcn.h>
#include <fcntl.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdatomic.h>
#include <sys/wait.h>
#include <unistd.h>

extern uint64_t recursive_fixture(uint64_t), live_fixture(uint64_t);
extern int call(int);
static _Thread_local unsigned entered, left;
static sigjmp_buf escape;

static void enter(ih_context *ctx, void *user)
{
	(void)ctx;
	(void)user;
	++entered;
}

static void leave(ih_context *ctx, void *user)
{
	(void)ctx;
	(void)user;
	++left;
}

static void release(ih_site *site)
{
	IH_CHECK_EQ(ih_detach(site), 0);
	IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
}

static int reap(pid_t pid)
{
	int status;
	IH_CHECK_EQ(waitpid(pid, &status, 0), pid);
	return status;
}

#define PROBE                                                                  \
	__attribute__((noipa, section("chaos_probes"), aligned(65536),         \
		       patchable_function_entry(16)))

enum action { NORMAL, ESCAPE, EXIT_THREAD };

static PROBE int edge(enum action action)
{
	if (action == ESCAPE)
		siglongjmp(escape, 1);
	if (action == EXIT_THREAD)
		pthread_exit((void *)42);
	return 7;
}

static void *exit_worker(void *unused)
{
	(void)unused;
	IH_CHECK_EQ(edge(NORMAL), 7);
	IH_CHECK(entered == 1 && left == 1);
	edge(EXIT_THREAD);
	return NULL;
}

IH_TEST(nonlocal_returns)
{
	for (unsigned mode = 0; mode <= IH_STACK_FRAME;
	     mode += IH_STACK_FRAME) {
		ih_options opts = { enter, leave, NULL, NULL,
				    IH_QUIESCENT | mode };
		ih_site *site;
		IH_CHECK_EQ(ih_attach(edge, &opts, &site), 0);
		entered = left = 0;
		for (volatile int i = 0; i < 48; ++i) {
			if (!sigsetjmp(escape, 1)) {
				edge(ESCAPE);
				IH_CHECK(0);
			}
			IH_CHECK_EQ(edge(NORMAL), 7);
		}
		IH_CHECK(entered == 96 && left == 48);

		/* A departed thread cannot pop its pending frame on re-entry.
		 * Contain that retained reference in a separate process. */
		pid_t pid = fork();
		IH_CHECK(pid >= 0);
		if (!pid) {
			pthread_t worker;
			void *result;
			IH_CHECK_EQ(pthread_create(&worker, NULL, exit_worker,
						   NULL),
				    0);
			IH_CHECK_EQ(pthread_join(worker, &result), 0);
			IH_CHECK_EQ(result, 42);
			IH_CHECK_EQ(edge(NORMAL), 7);
			IH_CHECK(entered == 97 && left == 49);
			IH_CHECK_EQ(ih_detach(site), 0);
			IH_CHECK_EQ(ih_reclaim_quiescent(site), -EBUSY);
			_exit(0);
		}
		IH_CHECK_EQ(reap(pid), 0);
		release(site);

		IH_CHECK_EQ(ih_attach(recursive_fixture, &opts, &site), 0);
		entered = left = 0;
		IH_CHECK_EQ(recursive_fixture(48), 48);
		IH_CHECK_EQ(left, 22);
		IH_CHECK_EQ(recursive_fixture(0), 0);
		IH_CHECK_EQ(left, 23);
		release(site);
	}
}

IH_TEST(loader_cycles)
{
	const char *path = "./target/libgot_fixture.so";
	const char *symbols[] = { "fixture_weak", "fixture_ifunc" };
	ih_options opts = { enter, leave, NULL, NULL, IH_LIVE };
	for (int i = 0; i < 16; ++i) {
		void *module = dlopen(path, RTLD_NOW | RTLD_LOCAL);
		IH_CHECK(module);
		int (*cross)(int) = dlsym(module, "fixture_call");
		ih_site *site;
		void **slot;
		IH_CHECK(cross);
		IH_CHECK_EQ(ih_got_find(path, "abs", &slot), 0);
		IH_CHECK_EQ(ih_got_attach(slot, &opts, &site), 0);
		entered = left = 0;
		IH_CHECK_EQ(cross(-7), 7);
		release(site);
		IH_CHECK_EQ(cross(-7), 7);
		int (*fn)(int) = dlsym(module, symbols[i % 2]);
		IH_CHECK(fn);
		IH_CHECK_EQ(ih_attach(fn, &opts, &site), 0);
		IH_CHECK_EQ(fn(7), 8 + i % 2);
		release(site);
		IH_CHECK_EQ(fn(7), 8 + i % 2);
		IH_CHECK(entered == 2 && left == 2);
		IH_CHECK_EQ(dlclose(module), 0);
	}
}

enum { WORKERS = 8 };
static atomic_uint ready, cycles, stop;
static ih_site *toggle;

static void dispatch(void)
{
	entered = left = 0;
	errno = ERANGE;
	IH_CHECK_EQ(edge(NORMAL), 7);
	IH_CHECK_EQ(recursive_fixture(2), 2);
	IH_CHECK_EQ(call(-7), 7);
	IH_CHECK(entered == 5 && left == 5);
	IH_CHECK_EQ(live_fixture(7), 8);
	IH_CHECK_EQ(errno, ERANGE);
}

static void *worker(void *unused)
{
	(void)unused;
	dispatch();
	++ready;
	while (!stop)
		dispatch();
	return NULL;
}

static void *controller(void *unused)
{
	(void)unused;
	static long (*volatile slot)(long) = labs;
	ih_options opts = { .entry = enter, .flags = IH_LIVE };
	do {
		IH_CHECK_EQ(ih_set_leave(toggle, NULL), 0);
		IH_CHECK_EQ(ih_detach(toggle), 0);
		IH_CHECK_EQ(ih_enable(toggle), 0);
		IH_CHECK_EQ(ih_set_leave(toggle, leave), 0);
		/* Also race fork against registry mutation, on a private slot
		 * distinct from the child's attach target. */
		ih_site *temporary;
		IH_CHECK_EQ(ih_got_attach((void **)&slot, &opts, &temporary),
			    0);
		IH_CHECK_EQ(slot(-7), 7);
		release(temporary);
		++cycles;
	} while (!stop);
	return NULL;
}

/* Only the controller thread in the victim calls this target, so it can
 * reclaim the patch while the dispatch threads keep other sites busy. */
static PROBE int isolated(int n)
{
	return n + 1;
}

static void transaction(int snapshot)
{
	ih_options opts = { enter, leave, NULL, NULL, IH_LIVE };
	ih_site *site = NULL;
	int rc = ih_attach(isolated, &opts, &site);
	if (snapshot && rc == -EBUSY) {
		IH_CHECK(!site);
		IH_CHECK_EQ(ih_detach(toggle), -EBUSY);
		IH_CHECK_EQ(isolated(7), 8);
		return;
	}
	IH_CHECK_EQ(rc, 0);
	entered = left = 0;
	IH_CHECK_EQ(isolated(7), 8);
	IH_CHECK(entered == 1 && left == 1);
	release(site);
}

static void fork_exec(void)
{
	pid_t pid = fork();
	IH_CHECK(pid >= 0);
	if (!pid) {
		alarm(5);
		dispatch();
		transaction(1);
		char *args[] = { "/bin/true", NULL };
		execve(args[0], args, environ);
		_exit(127);
	}
	IH_CHECK_EQ(reap(pid), 0);
}

static void start_workers(pthread_t *threads, unsigned count)
{
	ready = stop = 0;
	for (unsigned i = 0; i < count; ++i)
		IH_CHECK_EQ(pthread_create(&threads[i], NULL, worker, NULL), 0);
	while (ready != count)
		sched_yield();
}

IH_TEST(fork_storm)
{
	pthread_t threads[WORKERS], control;
	start_workers(threads, WORKERS);
	IH_CHECK_EQ(pthread_create(&control, NULL, controller, NULL), 0);
	while (!cycles)
		sched_yield();
	for (unsigned i = 0; i < 24; ++i) {
		fork_exec();
		pid_t pid = vfork();
		if (!pid)
			_exit(0);
		IH_CHECK(pid > 0);
		IH_CHECK_EQ(reap(pid), 0);
	}
	stop = 1;
	IH_CHECK_EQ(pthread_join(control, NULL), 0);
	for (int i = 0; i < WORKERS; ++i)
		IH_CHECK_EQ(pthread_join(threads[i], NULL), 0);
	dispatch();
}

IH_TEST(kill_storm)
{
	for (int i = 0; i < 32; ++i) {
		int ack[2];
		IH_CHECK_EQ(pipe2(ack, O_CLOEXEC), 0);
		pid_t pid = fork();
		IH_CHECK(pid >= 0);
		if (!pid) {
			alarm(5);
			close(ack[0]);
			pthread_t threads[2];
			start_workers(threads, 2);
			/* Reap the grandchild before notifying the killer. */
			fork_exec();
			transaction(0);
			IH_CHECK_EQ(write(ack[1], "+", 1), 1);
			for (;;)
				transaction(0);
		}
		close(ack[1]);
		char byte;
		IH_CHECK_EQ(read(ack[0], &byte, 1), 1);
		close(ack[0]);
		IH_CHECK_EQ(usleep((i * 719) % 5001), 0);
		IH_CHECK_EQ(kill(pid, SIGKILL), 0);
		int status = reap(pid);
		IH_CHECK(WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL);
		dispatch();
		transaction(0);
	}
	fork_exec();
	IH_CHECK_EQ(waitpid(-1, NULL, WNOHANG), -1);
	IH_CHECK_EQ(errno, ECHILD);
}

int main(int argc, char **argv)
{
	(void)argv;
	alarm(30);
	unsigned (*hits)(void) = dlsym(RTLD_DEFAULT, "preload_hits");
	IH_CHECK(hits && hits() == 1);
	IH_RUN_SUITE(nonlocal_returns, loader_cycles);
	if (argc > 1) /* User-mode QEMU cannot exec the host utilities. */
		return 0;

	ih_site *plain, *stack, *got;
	void **slot;
	ih_options opts = { enter, leave, NULL, NULL, IH_QUIESCENT };
	IH_CHECK_EQ(ih_attach(edge, &opts, &plain), 0);
	opts.flags |= IH_STACK_FRAME;
	IH_CHECK_EQ(ih_attach(recursive_fixture, &opts, &stack), 0);
	opts.flags = IH_LIVE;
	IH_CHECK_EQ(ih_got_find("", "abs", &slot), 0);
	IH_CHECK_EQ(ih_got_attach(slot, &opts, &got), 0);
	IH_CHECK_EQ(ih_attach(live_fixture, &opts, &toggle), 0);
	IH_RUN_SUITE(fork_storm, kill_storm);
	release(toggle);
	release(got);
	release(stack);
	release(plain);
	alarm(0);
}
