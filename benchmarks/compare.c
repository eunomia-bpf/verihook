#define _GNU_SOURCE
#include "../include/inline_hook.h"
#include "../tests/c/harness.h"
#include <math.h>
#include <stdatomic.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#ifdef USE_GUM
#include "frida-gum.h"
#endif

enum { MAX_ROUNDS = 10000, STRIDE = 64, MAX_SITES = 256, MAX_THREADS = 8 };
typedef uint64_t (*function)(uint64_t);
typedef double samples[MAX_ROUNDS];
static unsigned rounds = 101, iterations = 32768;
static int json, smoke;
static unsigned char *code;

enum callbacks { RAW, ENTRY, PAIRED, REPLACE };
static _Thread_local volatile unsigned entries, leaves, replacements;
static _Thread_local volatile uint64_t verify_arg;

static void reset_hits(void)
{
	entries = leaves = replacements = 0;
}

static void check_hits(enum callbacks expected, unsigned n)
{
	IH_CHECK_EQ(entries, expected == ENTRY || expected == PAIRED ? n : 0);
	IH_CHECK_EQ(leaves, expected == PAIRED ? n : 0);
	IH_CHECK_EQ(replacements, expected == REPLACE ? n : 0);
}

/* Before timing, tag each call with its worker or site and sequence number.
 * Check counts after each return so a duplicate cannot offset a missed call.
 * Timed rounds check exact aggregates per worker and site after every round. */
static void verify_calls(function fn, enum callbacks expected, unsigned id)
{
	for (unsigned i = 1; i <= 8; ++i) {
		uint64_t arg = ((uint64_t)id << 32) | i;
		reset_hits();
		verify_arg = arg;
		IH_CHECK_EQ(fn(arg), arg + (expected == REPLACE ? 42 : 1));
		check_hits(expected, 1);
	}
	verify_arg = 0;
}

static void check_leave(uint64_t result)
{
	IH_CHECK_EQ(entries, 1);
	IH_CHECK_EQ(result, verify_arg + 1);
}

static int order(const void *a, const void *b)
{
	double x = *(const double *)a, y = *(const double *)b;
	return (x > y) - (x < y);
}

static double percentile(const double *sorted, unsigned pct)
{
	return sorted[(rounds * pct - 1) / 100];
}

static void report(const char *suite, const char *name, unsigned threads,
		   unsigned sites, unsigned ops, samples ns, long rss_kib,
		   unsigned busy_retries)
{
	static unsigned rows;
	double mean = 0;
	for (unsigned i = 0; i < rounds; ++i)
		mean += ns[i] / rounds;
	IH_CHECK(mean > 0);
	double sum_sq = 0;
	for (unsigned i = 0; i < rounds; ++i) {
		double diff = ns[i] - mean;
		sum_sq += diff * diff;
	}
	double stdev = sqrt(sum_sq / (rounds - 1));
	double ci95 = 1.96 * stdev / sqrt(rounds);
	const char *kind = !strcmp(suite, "control") ? "per_op_ns" :
						       "round_mean_ns_per_call";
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
		format =
			"{\"suite\":\"%s\",\"case\":\"%s\",\"metric_kind\":\"%s\",\"smoke\":%s,"
			"\"threads\":%u,\"sites\":%u,\"rounds\":%u,\"ops_per_round\":%u,"
			"\"min_ns\":%.12g,\"p50_ns\":%.12g,\"p95_ns\":%.12g,\"p99_ns\":%.12g,"
			"\"max_ns\":%.12g,\"mean_ns\":%.12g,\"stdev_ns\":%.12g,\"ci95_ns\":%.12g,"
			"\"mops_s\":%.12g,\"rss_delta_kib\":%s,\"busy_retries\":%u}";
	} else {
		format =
			"| %s | %s | %s | %s | %u | %u | %u | %u | %.3f | %.3f | %.3f | %.3f | "
			"%.3f | %.3f | %.3f | %.3f | %.5g | %s | %u |\n";
	}
	printf(format, suite, name, kind, smoke ? "true" : "false", threads,
	       sites, rounds, ops, ns[0], percentile(ns, 50),
	       percentile(ns, 95), percentile(ns, 99), ns[rounds - 1], mean,
	       stdev, ci95, 1000 / mean, rss, busy_retries);
}

/* Identical register-only leaf at each site. Forming (but never using) an SP
 * alias prevents automatic frame selection so TLS and explicit frames differ.
 */
static void make_targets(size_t size)
{
#ifdef __x86_64__
	/* 8-byte NOP; lea -8(%rsp),%r11; lea 1(%rdi),%rax; ret */
	const unsigned char body[] = { 0x0f, 0x1f, 0x84, 0,    0,    0,
				       0,    0,	   0x4c, 0x8d, 0x5c, 0x24,
				       0xf8, 0x48, 0x8d, 0x47, 1,    0xc3 };
#else
	/* nop; sub x9,sp,#16; add x0,x0,#1; ret */
	const uint32_t body[] = { 0xd503201f, 0xd10043e9, 0x91000400,
				  0xd65f03c0 };
#endif
	code = mmap(NULL, size, PROT_READ | PROT_WRITE,
		    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
	IH_CHECK(code != MAP_FAILED);
	for (size_t i = 0; i < size; i += STRIDE)
		memcpy(code + i, body, sizeof body);
	__builtin___clear_cache((char *)code, (char *)code + size);
	IH_CHECK_EQ(mprotect(code, size, PROT_READ | PROT_EXEC), 0);
}

struct caller {
	atomic_uint *arrived;
	void *volatile *slot;
	enum callbacks expected;
	unsigned threads, id;
	uint64_t begin[MAX_ROUNDS], end[MAX_ROUNDS];
};

/* Count arrivals at both edges of each round. No worker starts checking
 * hits until the last caller has stopped its clock. */
static void synchronize(struct caller *caller, unsigned phase)
{
	atomic_fetch_add(caller->arrived, 1);
	IH_WAIT_UNTIL(atomic_load(caller->arrived) >= phase * caller->threads);
}

static void join_worker(pthread_t thread)
{
	struct timespec deadline;
	IH_CHECK_EQ(clock_gettime(CLOCK_MONOTONIC, &deadline), 0);
	deadline.tv_sec += 30;
	IH_CHECK_EQ(pthread_clockjoin_np(thread, NULL, CLOCK_MONOTONIC,
					 &deadline),
		    0);
}

static void *invoke(void *arg)
{
	struct caller *caller = arg;
	unsigned increment = caller->expected == REPLACE ? 42 : 1;
	verify_calls(*caller->slot, caller->expected, caller->id);
	for (unsigned i = 0; i <= rounds; ++i) {
		unsigned n = i ? iterations : iterations / 5;
		uint64_t sum = 0;
		reset_hits();
		synchronize(caller, 2 * i + 1);
		uint64_t start = ih_now_ns();
		for (unsigned j = 0; j < n; ++j) {
			function fn = *caller->slot;
			sum += fn(j);
		}
		uint64_t end = ih_now_ns();
		synchronize(caller, 2 * i + 2);
		check_hits(caller->expected, n);
		IH_CHECK_EQ(sum, (uint64_t)n * (n - 1) / 2 +
					 (uint64_t)n * increment);
		if (i) {
			caller->begin[i - 1] = start;
			caller->end[i - 1] = end;
		}
	}
	return NULL;
}

static void measure(const char *suite, const char *name, void **slot,
		    enum callbacks expected, unsigned threads)
{
	static struct caller callers[MAX_THREADS];
	pthread_t ids[MAX_THREADS];
	atomic_uint arrived = 0;
	for (unsigned i = 0; i < threads; ++i) {
		callers[i].arrived = &arrived;
		callers[i].slot = slot;
		callers[i].expected = expected;
		callers[i].threads = threads;
		callers[i].id = i;
		IH_CHECK_EQ(pthread_create(&ids[i], NULL, invoke, &callers[i]),
			    0);
	}
	/* Monitor progress without competing for a CPU during the timed loop.
	 * Give each round its own timeout, then bound thread exit separately.
	 */
	for (unsigned r = 1; r <= rounds + 1; ++r) {
		IH_WHILE(atomic_load(&arrived) < 2 * r * threads)
		{
			nanosleep(&(struct timespec){ .tv_nsec = 1000000 },
				  NULL);
		}
	}
	for (unsigned i = 0; i < threads; ++i)
		join_worker(ids[i]);
#ifndef USE_GUM
	ih_wait_single_threaded(30000);
#endif

	/* Wall time across all callers, excluding thread creation and the
	 * barrier. */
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
	report(suite, name, threads, expected != RAW, ops, ns, 0, 0);
}

static uint64_t direct(uint64_t x)
{
	if (verify_arg)
		IH_CHECK_EQ(x, verify_arg);
	++replacements;
	return x + 42;
}

#ifdef USE_GUM
static void gum_enter(GumInvocationContext *c, void *user)
{
	(void)user;
	if (verify_arg)
		IH_CHECK_EQ((uintptr_t)gum_invocation_context_get_nth_argument(
				    c, 0),
			    verify_arg);
	++entries;
}

static void gum_leave(GumInvocationContext *c, void *user)
{
	(void)user;
	if (verify_arg)
		check_leave(
			(uintptr_t)gum_invocation_context_get_return_value(c));
	++leaves;
}

static void gum_hot(void)
{
	void *slot = code;
	gum_init_embedded();
	GumInterceptor *interceptor = gum_interceptor_obtain();
	measure("gum", "raw", &slot, RAW, 1);
	for (int paired = 0; paired <= 1; ++paired) {
		GumInvocationListener *listener =
			paired ? gum_make_call_listener(gum_enter, gum_leave,
							NULL, NULL) :
				 gum_make_probe_listener(gum_enter, NULL, NULL);
		IH_CHECK_EQ(gum_interceptor_attach(interceptor, code, listener,
						   NULL),
			    GUM_ATTACH_OK);
		measure("gum", paired ? "entry+leave" : "entry", &slot,
			paired ? PAIRED : ENTRY, 1);
		gum_interceptor_detach(interceptor, listener);
		IH_CHECK(gum_interceptor_flush(interceptor));
		g_object_unref(listener);
	}
	IH_CHECK_EQ(gum_interceptor_replace(interceptor, code, direct, NULL,
					    NULL),
		    GUM_REPLACE_OK);
	measure("gum", "replace", &slot, REPLACE, 1);
	gum_interceptor_revert(interceptor, code);
	IH_CHECK(gum_interceptor_flush(interceptor));
	g_object_unref(interceptor);
	gum_deinit_embedded();
}
#else
static void enter(ih_context *c, void *user)
{
	(void)user;
	if (verify_arg)
		IH_CHECK_EQ(c->args[0], verify_arg);
	++entries;
}

static void leave(ih_context *c, void *user)
{
	(void)user;
	if (verify_arg)
		check_leave(c->retval);
	++leaves;
}

static void override(ih_context *c, void *user)
{
	(void)user;
	if (verify_arg)
		IH_CHECK_EQ(c->args[0], verify_arg);
	++replacements;
	c->overridden = 1;
	c->override_value = c->args[0] + 42;
}

enum path { BASELINE, INLINE, GOT, POINTER };
struct scenario {
	const char *name;
	enum path path;
	uint64_t flags;
	ih_callback leave, replace;
	enum callbacks expected;
};

static void hits(int mt)
{
	const struct scenario cases[] = {
		{ "raw", BASELINE, 0, NULL, NULL, RAW },
		{ "inline full", INLINE, 0, NULL, NULL, ENTRY },
		{ "inline fast ABI", INLINE, IH_FAST_ABI, NULL, NULL, ENTRY },
		{ "inline int only", INLINE, IH_INT_ONLY, NULL, NULL, ENTRY },
		{ "entry+leave TLS", INLINE, 0, leave, NULL, PAIRED },
		{ "entry+leave stack", INLINE, IH_STACK_FRAME, leave, NULL,
		  PAIRED },
		{ "override", INLINE, 0, NULL, override, REPLACE },
		{ "GOT entry", GOT, 0, NULL, NULL, ENTRY },
		{ "pointer replace", POINTER, 0, NULL, NULL, REPLACE },
	};
	for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
		const struct scenario *s = &cases[i];
		ih_options opts = { s->replace ? NULL : enter, s->leave,
				    s->replace, NULL, IH_LIVE | s->flags };
		void *slot = code;
		ih_site *site = NULL;
		if (s->path == INLINE)
			IH_CHECK_EQ(ih_attach(code, &opts, &site), 0);
		else if (s->path == GOT)
			IH_CHECK_EQ(ih_got_attach(&slot, &opts, &site), 0);
		else if (s->path == POINTER)
			IH_CHECK_EQ(ih_pointer_replace(&slot, code, direct), 0);

		for (unsigned n = 1; n <= (mt ? MAX_THREADS : 1); n *= 2)
			measure(mt ? "mt" : "hot", s->name, &slot, s->expected,
				n);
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
probe(uint64_t x)
{
	return x + 1;
}

static atomic_int requested, checked;

static void check_probe(enum callbacks expected)
{
	verify_calls(probe, expected, 0);
}

/* Keep calling through publication. Check the new state before acknowledging
 * each request so it stays stable throughout the verification sequence. */
static void *load(void *unused)
{
	(void)unused;
	int state;
	IH_WHILE((state = atomic_load(&requested)) >= 0)
	{
		if (state != atomic_load(&checked)) {
			check_probe(state);
			atomic_store(&checked, state);
		} else {
			IH_CHECK_EQ(probe(7), 8);
		}
	}
	return NULL;
}

static void verify_probe(int live, enum callbacks expected)
{
	if (!live) {
		check_probe(expected);
		return;
	}
	atomic_store(&requested, expected);
	IH_WAIT_UNTIL(atomic_load(&checked) == (int)expected);
}

/* Only live attach parks siblings. A busy rendezvous precedes publication.
 * Never retry an error that left a handle requiring recovery. */
static double time_attach(const ih_options *opts, ih_site **site,
			  unsigned *busy_retries)
{
	enum { MAX_ATTEMPTS = 64 };
	for (unsigned attempt = 0; attempt < MAX_ATTEMPTS; ++attempt) {
		uint64_t start = ih_now_ns();
		int rc = ih_attach(probe, opts, site);
		uint64_t elapsed = ih_now_ns() - start;
		if (!rc)
			return elapsed;
		if (rc != -EBUSY || opts->flags != IH_LIVE || *site)
			ih_fail(__FILE__, __LINE__, "ih_attach", rc, 0, errno);
		++*busy_retries;
		sched_yield();
	}
	ih_fail(__FILE__, __LINE__, "ih_attach exhausted busy attempts",
		MAX_ATTEMPTS, 0, EBUSY);
}

static void control(int live)
{
	ih_options opts = { .entry = enter,
			    .flags = live ? IH_LIVE : IH_QUIESCENT };
	samples attach, detach, enable, set_leave, reclaim;
	unsigned busy_retries = 0;
	for (unsigned i = 0; i <= rounds; ++i) {
		/* Overwrite sample zero after the warmup. */
		unsigned r = i ? i - 1 : 0;
		pthread_t thread;
		if (live) {
			atomic_store(&checked, -1);
			atomic_store(&requested, RAW);
			IH_CHECK_EQ(pthread_create(&thread, NULL, load, NULL),
				    0);
			/* Only load() can acknowledge RAW, after pthread
			 * startup has restored the worker's signal mask. */
			IH_WAIT_UNTIL(atomic_load(&checked) == RAW);
		}
		ih_site *site = NULL;
		attach[r] = time_attach(&opts, &site, &busy_retries);
		verify_probe(live, ENTRY);
		uint64_t start = ih_now_ns();
		IH_CHECK_EQ(ih_detach(site), 0);
		detach[r] = ih_now_ns() - start;
		verify_probe(live, RAW);
		start = ih_now_ns();
		IH_CHECK_EQ(ih_enable(site), 0);
		enable[r] = ih_now_ns() - start;
		verify_probe(live, ENTRY);
		start = ih_now_ns();
		IH_CHECK_EQ(ih_set_leave(site, leave), 0);
		set_leave[r] = ih_now_ns() - start;
		verify_probe(live, PAIRED);
		IH_CHECK_EQ(ih_detach(site), 0);
		if (live) {
			atomic_store(&requested, -1);
			join_worker(thread);
			ih_wait_single_threaded(30000);
		}
		start = ih_now_ns();
		IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
		reclaim[r] = ih_now_ns() - start;
		check_probe(RAW);
	}
	report("control", live ? "live attach" : "idle attach", live, 1, 1,
	       attach, 0, busy_retries);
	report("control", live ? "live detach" : "idle detach", live, 1, 1,
	       detach, 0, 0);
	report("control", live ? "live enable" : "idle enable", live, 1, 1,
	       enable, 0, 0);
	report("control", live ? "live set_leave" : "idle set_leave", live, 1,
	       1, set_leave, 0, 0);
	report("control", live ? "live reclaim after drain" : "idle reclaim", 0,
	       1, 1, reclaim, 0, 0);
}

static long rss_kib(void)
{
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

static _Thread_local volatile unsigned site_hits[MAX_SITES];

static void count_site(ih_context *c, void *user)
{
	if (verify_arg) {
		IH_CHECK_EQ((uintptr_t)user, verify_arg >> 32);
		enter(c, user);
	}
	++site_hits[(uintptr_t)user];
}

static void scale(unsigned n)
{
	ih_site *sites[MAX_SITES];
	function targets[MAX_SITES];
	ih_options opts = { .entry = count_site, .flags = IH_LIVE };
	samples ns;
	long before = rss_kib();
	for (unsigned i = 0; i < n; ++i) {
		targets[i] = (function)(code + STRIDE * i);
		opts.user = (void *)(uintptr_t)i;
		IH_CHECK_EQ(ih_attach(targets[i], &opts, &sites[i]), 0);
	}
	long delta = rss_kib() - before;
	for (unsigned i = 0; i < n; ++i)
		verify_calls(targets[i], ENTRY, i);
	/* Complete sweeps keep the expected hit count identical for every site.
	 */
	unsigned sweeps = (iterations + n - 1) / n;
	for (unsigned i = 0; i <= rounds; ++i) {
		unsigned count = i ? sweeps : 1;
		for (unsigned j = 0; j < n; ++j)
			site_hits[j] = 0;
		uint64_t sum = 0;
		uint64_t start = ih_now_ns();
		for (unsigned k = 0; k < count; ++k)
			for (unsigned j = 0; j < n; ++j)
				sum += targets[j](j);
		uint64_t end = ih_now_ns();
		for (unsigned j = 0; j < n; ++j)
			IH_CHECK_EQ(site_hits[j], count);
		IH_CHECK_EQ(sum, (uint64_t)count * n * (n + 1) / 2);
		if (i)
			ns[i - 1] = (double)(end - start) / (count * n);
	}
	for (unsigned i = 0; i < n; ++i) {
		IH_CHECK_EQ(ih_detach(sites[i]), 0);
		IH_CHECK_EQ(ih_reclaim_quiescent(sites[i]), 0);
	}
	report("scale", "inline entry", 1, n, sweeps * n, ns, delta, 0);
}
#endif

enum suites {
	HOT = 1,
	MT = 2,
	CONTROL = 4,
	SCALE = 8,
	ALL = HOT | MT | CONTROL | SCALE
};

int main(int argc, char **argv)
{
	unsigned selected = 0;
	for (int i = 1; i < argc; ++i) {
		const char *arg = argv[i];
		if (!strcmp(arg, "--json"))
			json = 1;
		else if (!strcmp(arg, "--markdown"))
			json = 0;
		else if (!strcmp(arg, "--smoke"))
			smoke = 1;
		else if (!strcmp(arg, "--rounds")) {
			char *end;
			unsigned long value =
				i + 1 < argc ? strtoul(argv[++i], &end, 10) : 0;
			if (value < 2 || value > MAX_ROUNDS || *end) {
				fprintf(stderr,
					"--rounds requires an integer from 2 to %d\n",
					MAX_ROUNDS);
				return 2;
			}
			rounds = value;
		} else if (!strcmp(arg, "--hot"))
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
				"usage: %s [--hot --mt --control --scale | --all] [--rounds N] [--smoke] [--json | "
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
	size_t size = STRIDE * MAX_SITES;
	make_targets(size);
	if (json)
		puts("[");
	else
		puts("| suite | case | metric_kind | smoke | callers | sites | rounds | ops/round | "
		     "min ns | p50 ns | p95 ns | p99 ns | max ns | mean ns | stdev ns | CI95 ± ns | Mops/s | RSS Δ KiB | busy_retries |\n"
		     "|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|");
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
		scale(16);
		scale(64);
		scale(256);
	}
#endif
	if (json)
		puts("\n]");
	IH_CHECK_EQ(munmap(code, size), 0);
	if (fflush(stdout) != 0 || ferror(stdout)) {
		fputs("benchmark output failed\n", stderr);
		return EXIT_FAILURE;
	}
	return EXIT_SUCCESS;
}
