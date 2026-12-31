extern "C" {
#include "inline_hook.h"
}
#include <initializer_list>
#include <cassert>
#include <cstdio>
#include <csignal>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <pthread.h>

static thread_local int destroyed, entries, leaves;
struct Scope {
	~Scope()
	{
		++destroyed;
	}
};

__attribute__((noipa, aligned(65536), section("probe"),
	       patchable_function_entry(16, 0))) static int
target(int n)
{
	Scope s;
	if (n < -1)
		return target(n + 1) - 1;
	if (n == -1)
		throw 42;
	if (n)
		return target(n - 1) + 1;
	return 7;
}

static void enter(ih_context *, void *)
{
	++entries;
}
static void leave(ih_context *, void *)
{
	++leaves;
}

static void exercise(bool pending, pthread_barrier_t *start)
{
	int rc = pthread_barrier_wait(start);
	assert(rc == 0 || rc == PTHREAD_BARRIER_SERIAL_THREAD);
	entries = leaves = destroyed = 0;
	int calls = 0;
	for (int i = 0; i < 100; ++i) {
		// Alternate shallow throws with a throw just
		// beyond the 22 saved links.
		int depth = i % 2 ? 24 : 3;
		calls += depth + 3;
		try {
			target(-depth);
			assert(false);
		} catch (int value) {
			assert(value == 42);
		}
		assert(target(2) == 9);
		if (pending && i == 0 && std::getenv("IH_STOP_ACTIVE"))
			std::raise(SIGSTOP);
	}
	assert(entries == calls && destroyed == calls &&
	       leaves == (pending ? 300 : 0));
}

int main(int argc, char **argv)
{
	constexpr int max_threads = 8;
	int threads = max_threads;
	if (argc != 1) {
		if (argc != 3 || std::strcmp(argv[1], "--threads") != 0)
			return 2;
		char *end;
		long count = std::strtol(argv[2], &end, 10);
		if (*end || count < 1 || count > max_threads)
			return 2;
		threads = count;
	}
	for (uint64_t mode :
	     { UINT64_C(0), IH_FAST_ABI, IH_INT_ONLY, IH_STACK_FRAME }) {
		for (bool pending : { false, true }) {
			ih_options opts{ enter, pending ? leave : nullptr,
					 nullptr, nullptr,
					 IH_QUIESCENT | mode };
			ih_site *site;
			assert(!ih_attach((void *)target, &opts, &site));
			pthread_barrier_t start;
			std::thread workers[max_threads];
			assert(!pthread_barrier_init(&start, nullptr, threads));
			for (int i = 0; i < threads; ++i)
				workers[i] =
					std::thread(exercise, pending, &start);
			for (int i = 0; i < threads; ++i)
				workers[i].join();
			assert(!pthread_barrier_destroy(&start));
			assert(!ih_detach(site) && !ih_reclaim_quiescent(site));
			std::printf("C++ unwind mode %lu pending %d passed\n",
				    mode, pending);
		}
	}
}
