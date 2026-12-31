#define _GNU_SOURCE
#include "inline_hook.h"
#include "harness.h"
#include <dlfcn.h>
#include <fcntl.h>
#include <poll.h>
#include <setjmp.h>
#include <signal.h>
#include <stdatomic.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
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
		pid_t pid = ih_fork();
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
		IH_CHECK_EQ(ih_reap(pid), 0);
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
	const char *path = "./libgot_fixture.so";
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
static atomic_uint ready, stop;
struct activity {
	atomic_uint dispatch_hits, attach_ops, fork_ops, worker_failed;
};
static struct activity *phase;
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
	IH_WHILE(!stop)
	{
		dispatch();
		++phase->dispatch_hits;
	}
	return NULL;
}

static void *controller(void *unused)
{
	(void)unused;
	static long (*volatile slot)(long) = labs;
	ih_options opts = { .entry = enter, .flags = IH_LIVE };
	IH_WHILE(!stop)
	{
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
		++phase->attach_ops;
	}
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

static void fork_exec(int concurrent)
{
	pid_t pid = ih_fork();
	IH_CHECK(pid >= 0);
	if (!pid) {
		alarm(5);
		dispatch();
		transaction(concurrent);
		char *args[] = { "/bin/true", NULL };
		execve(args[0], args, environ);
		_exit(126);
	}
	IH_CHECK_EQ(ih_reap(pid), 0);
}

static void start_workers(pthread_t *threads, unsigned count)
{
	ready = stop = 0;
	for (unsigned i = 0; i < count; ++i)
		IH_CHECK_EQ(pthread_create(&threads[i], NULL, worker, NULL), 0);
	IH_WAIT_UNTIL(ready == count);
}

IH_TEST(fork_storm)
{
	pthread_t threads[WORKERS], control;
	start_workers(threads, WORKERS);
	IH_CHECK_EQ(pthread_create(&control, NULL, controller, NULL), 0);
	IH_WAIT_UNTIL(phase->attach_ops);
	for (unsigned i = 0; i < 24; ++i) {
		fork_exec(1);
		char *args[] = { "/bin/true", NULL };
		pid_t pid = vfork();
		if (!pid)
			_exit(0);
		IH_CHECK(pid > 0);
		IH_CHECK_EQ(ih_reap(pid), 0);
		pid = vfork();
		if (!pid) {
			execve(args[0], args, environ);
			_exit(127);
		}
		IH_CHECK(pid > 0);
		IH_CHECK_EQ(ih_reap(pid), 0);
	}
	stop = 1;
	IH_CHECK_EQ(pthread_join(control, NULL), 0);
	for (int i = 0; i < WORKERS; ++i)
		IH_CHECK_EQ(pthread_join(threads[i], NULL), 0);
	IH_CHECK(!phase->worker_failed);
	ih_wait_single_threaded(5000);
	dispatch();
}

/* Only the single-threaded parent owns a victim across checks and waits.
 * Other forks go straight to ih_reap, which handles its own timeout. */
static pid_t victim;

static pid_t fork_victim(void)
{
	victim = ih_fork();
	IH_CHECK(victim >= 0);
	return victim;
}

/* A fork_exec in flight may finish, receive the parent-death signal, or
 * notice reparenting before arming it (127). Exec failure uses 126. */
static void kill_victim(pid_t pid)
{
	victim = 0; /* Cleanup checks must not recursively kill a reaped PID. */
	/* The active victim leads a group including any child that has
	 * not yet run its first instruction after fork. */
	int group_error = kill(-pid, SIGKILL) < 0 ? errno : 0;
	int rc = group_error ? kill(pid, SIGKILL) : 0;
	int leader = ih_reap(pid), status;
	pid_t child;
	IH_WHILE((child = waitpid(-1, &status, WNOHANG)) >= 0 || errno == EINTR)
	{
		if (child > 0)
			IH_CHECK(status == 0 ||
				 (WIFSIGNALED(status) &&
				  WTERMSIG(status) == SIGKILL) ||
				 (WIFEXITED(status) &&
				  WEXITSTATUS(status) == 127));
		else
			sched_yield();
	}
	IH_CHECK_EQ(errno, ECHILD);
	IH_CHECK(!group_error || group_error == ESRCH);
	IH_CHECK_EQ(rc, 0);
	IH_CHECK(WIFSIGNALED(leader) && WTERMSIG(leader) == SIGKILL);
	IH_CHECK(!phase->worker_failed);
}

static void cleanup_on_failure(void)
{
	/* A worker must not abort the process while its main thread is
	 * forking. Report its failure after the parent has reaped the child. */
	if (gettid() != getpid()) {
		phase->worker_failed = 1;
		pthread_exit(NULL);
	}
	if (victim > 0)
		kill_victim(victim);
}

/* Wave A races preload startup. Close-on-exec gives us the exec boundary
 * without waiting for a constructor or running prctl in a vfork child. */
IH_TEST(startup_kills)
{
	char *args[] = { "/bin/sleep", "60", NULL };
	for (int i = 0; i < 16; ++i) {
		int fds[2];
		IH_CHECK_EQ(pipe2(fds, O_CLOEXEC), 0);
		pid_t pid = fork_victim();
		if (!pid) {
			execve(args[0], args, environ);
			_exit(127);
		}
		IH_CHECK_EQ(close(fds[1]), 0);
		struct pollfd exec = { .fd = fds[0], .events = POLLIN };
		IH_CHECK_EQ(poll(&exec, 1, 5000), 1);
		IH_CHECK_EQ(exec.revents, POLLHUP);
		IH_CHECK_EQ(close(fds[0]), 0);
		if (i)
			IH_CHECK_EQ(usleep(i * 37), 0);
		kill_victim(pid);
	}
}

/* Wave B keeps dispatch, registry mutations and fork/exec running together.
 * Require progress from each after the first successful exec. */
IH_TEST(active_kills)
{
	for (int i = 0; i < 12; ++i) {
		phase->dispatch_hits = phase->attach_ops = phase->fork_ops = 0;
		pid_t pid = fork_victim();
		if (!pid) {
			pthread_t threads[2], control;
			IH_CHECK_EQ(setpgid(0, 0), 0);
			start_workers(threads, 2);
			IH_CHECK_EQ(pthread_create(&control, NULL, controller,
						   NULL),
				    0);
			IH_WHILE(1)
			{
				fork_exec(1);
				++phase->fork_ops;
			}
			_exit(1);
		}
		IH_WAIT_UNTIL(phase->fork_ops);
		unsigned hits = phase->dispatch_hits, ops = phase->attach_ops;
		IH_WAIT_UNTIL(phase->dispatch_hits > hits &&
			      phase->attach_ops > ops && phase->fork_ops >= 2);
		kill_victim(pid);
	}
}

/* Wave C must borrow a signal: two short x86 instructions cross the
 * five-byte patch, and the first Arm word is ADD, not a CMODX entry. */
extern int unpadded(int);
__asm__(".pushsection chaos_probes,\"ax\",%progbits\n"
	".p2align 16\n.global unpadded\nunpadded:\n"
#ifdef __x86_64__
	"lea 1(%rdi),%eax\nadd $1,%eax\nret\n"
#else
	"add w0,w0,#1\nadd w0,w0,#1\nret\n"
#endif
	".space 32\n.popsection\n");

static atomic_uint pause_calls, idle;

static void *hammer(void *unused)
{
	(void)unused;
	IH_WHILE(1)
	{
		IH_CHECK_EQ(unpadded(7), 9);
		++phase->dispatch_hits;
		if (pause_calls) {
			++idle;
			IH_WAIT_UNTIL(!pause_calls);
			--idle;
		}
	}
	return NULL;
}

static void quiesce_loop(void)
{
	ih_unblock(SIGRTMAX);
	pthread_t threads[2];
	for (int i = 0; i < 2; ++i)
		IH_CHECK_EQ(pthread_create(&threads[i], NULL, hammer, NULL), 0);
	IH_WAIT_UNTIL(phase->dispatch_hits);
	ih_options opts = { .entry = enter, .flags = IH_LIVE };
	IH_WHILE(1)
	{
		ih_site *site = NULL;
		int rc = ih_attach(unpadded, &opts, &site);
		/* A sibling may still be inside the displaced instructions. */
		if (rc == -EBUSY) {
			IH_CHECK(!site);
			continue;
		}
		IH_CHECK_EQ(rc, 0);
		entered = 0;
		IH_CHECK_EQ(unpadded(7), 9);
		IH_CHECK_EQ(entered, 1);
		IH_CHECK_EQ(ih_detach(site), 0);
		/* Reclaim requires an idle target, even after logical detach.
		 */
		pause_calls = 1;
		IH_WAIT_UNTIL(idle == 2);
		IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
		pause_calls = 0;
		IH_WAIT_UNTIL(idle == 0);
		++phase->attach_ops;
	}
}

/* Sample the kernel's caught-signal mask while the next publication is
 * underway. The exact instruction at delivery is scheduler-dependent. */
static int borrowing_signal(int fd)
{
	char buf[4096];
	ssize_t n = pread(fd, buf, sizeof buf - 1, 0);
	IH_CHECK(n > 0);
	buf[n] = 0;
	char *line = strstr(buf, "SigCgt:");
	unsigned long long caught;
	IH_CHECK(line && sscanf(line, "SigCgt: %llx", &caught) == 1);
	return (caught >> 36) != 0;
}

IH_TEST(quiescence_kills)
{
	for (int i = 0; i < 8; ++i) {
		phase->dispatch_hits = phase->attach_ops = 0;
		pid_t pid = fork_victim();
		if (!pid) {
			quiesce_loop();
			_exit(1);
		}
		char path[64];
		snprintf(path, sizeof path, "/proc/%d/status", pid);
		int fd = open(path, O_RDONLY | O_CLOEXEC);
		IH_CHECK(fd >= 0);
		IH_WAIT_UNTIL(phase->attach_ops >= 2 && borrowing_signal(fd));
		kill_victim(pid);
		IH_CHECK_EQ(close(fd), 0);
	}
}

int main(int argc, char **argv)
{
	(void)argv;
	alarm(120);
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
	phase = mmap(NULL, sizeof *phase, PROT_READ | PROT_WRITE,
		     MAP_SHARED | MAP_ANONYMOUS, -1, 0);
	IH_CHECK(phase != MAP_FAILED);
	IH_CHECK_EQ(prctl(PR_SET_CHILD_SUBREAPER, 1), 0);
	ih_before_abort = cleanup_on_failure;
	IH_RUN_SUITE(fork_storm, startup_kills, active_kills, quiescence_kills);
	ih_before_abort = NULL;
	dispatch();
	transaction(0);
	fork_exec(0);
	IH_CHECK_EQ(waitpid(-1, NULL, WNOHANG), -1);
	IH_CHECK_EQ(errno, ECHILD);
	IH_CHECK_EQ(munmap(phase, sizeof *phase), 0);
	release(toggle);
	release(got);
	release(stack);
	release(plain);
	alarm(0);
}
