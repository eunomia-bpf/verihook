#include "inline_hook.h"
#include "harness.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <string.h>
typedef int (*function)(int);
extern int hot(int), mov89_90(int), mov89_cc(int), mov8b_90(int), mov8b_cc(int);
extern int hot_mov(int), hot_xor(int), hot_add(int), hot_test(int);
extern int seeded(int, function);
static _Atomic unsigned stop, hits, callers;
static _Thread_local int seen;
static void enter(ih_context *c, void *u)
{
	(void)u;
	IH_CHECK(c->args[0] == 7);
	if (!seen) {
		seen = 1;
		atomic_fetch_add(&callers, 1);
	}
	atomic_fetch_add(&hits, 1);
}

static void *worker(void *p)
{
	function fn = *(function *)p;
	IH_WHILE(!atomic_load(&stop))
	{
		IH_CHECK(fn(7) == 8);
	}
	return 0;
}

static void exercise(function fn, uint64_t mode)
{
	atomic_store(&stop, 0);
	atomic_store(&callers, 0);
	atomic_store(&hits, 0);
	ih_site *s = 0;
	ih_options o = { enter, 0, 0, 0, IH_LIVE | mode };
	pthread_t t[8];
	for (unsigned i = 0; i < 8; i++)
		IH_CHECK_EQ(pthread_create(t + i, 0, worker, &fn), 0);
	o.flags |= IH_HOTPATCH;
	IH_CHECK_EQ(ih_attach((void *)fn, &o, &s), 0);
	IH_WAIT_UNTIL(atomic_load(&callers) == 8);
	for (unsigned i = 0; i < 20000; i++) {
		IH_CHECK_EQ(ih_detach(s), 0);
		IH_CHECK_EQ(ih_enable(s), 0);
	}
	atomic_store(&stop, 1);
	for (unsigned i = 0; i < 8; i++)
		IH_CHECK_EQ(pthread_join(t[i], 0), 0);
	IH_CHECK(hits);
	IH_CHECK_EQ(ih_detach(s), 0);
	IH_CHECK_EQ(ih_reclaim_quiescent(s), 0);
	IH_CHECK(fn(7) == 8);
	printf("hotpatch: 8 callers, 20000 cycles, hits=%u\n", hits);
}

static void observable(function fn, int expected)
{
	unsigned char saved[7];
	const unsigned char *entry = (const unsigned char *)fn;
	memcpy(saved, entry - 5, sizeof saved);
	IH_CHECK_EQ(seeded(7, fn), expected);
	ih_site *s = NULL;
	ih_options opts = { .entry = enter, .flags = IH_LIVE | IH_HOTPATCH };
	atomic_store(&hits, 0);
	IH_CHECK_EQ(ih_attach(fn, &opts, &s), 0);
	IH_CHECK(entry[-5] == 0xe9 && entry[0] == 0xeb && entry[1] == 0xf9);
	IH_CHECK_EQ(seeded(7, fn), expected);
	IH_CHECK_EQ(hits, 1);
	IH_CHECK_EQ(ih_detach(s), 0);
	IH_CHECK_EQ(ih_reclaim_quiescent(s), 0);
	IH_CHECK_EQ(memcmp(entry - 5, saved, sizeof saved), 0);
}

IH_TEST(hotpatch)
{
	observable(hot_mov, 7);
	observable(hot_xor, 0);
	observable(hot_add, 20);
	observable(hot_test, 1);
	exercise(hot, 0);
	exercise(hot, IH_FAST_ABI);
	exercise(hot, IH_INT_ONLY);
	exercise(mov89_90, 0);
	exercise(mov89_cc, 0);
	exercise(mov8b_90, 0);
	exercise(mov8b_cc, 0);
}

int main(void)
{
	IH_RUN_SUITE(hotpatch);
}
