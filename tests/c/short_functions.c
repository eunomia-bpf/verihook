#define _GNU_SOURCE
#include "inline_hook.h"
#include "harness.h"
#include <string.h>

/* Keep target pages separate from the static patcher. Alignment also keeps the
 * tail jump long enough for a rel32 patch regardless of function ordering. */
#define LEAF __attribute__((noipa, section("short_probes"), aligned(65536)))
typedef unsigned (*function)(unsigned);
static volatile unsigned bias = 17, fallback = 3;

static LEAF unsigned zero(unsigned x)
{
	(void)x;
	return 0;
}

static LEAF unsigned constant(unsigned x)
{
	(void)x;
	return 42;
}

static LEAF unsigned arithmetic(unsigned x)
{
	return x * 3 + 5;
}

static LEAF unsigned tail(unsigned x)
{
	return arithmetic(x);
}

static LEAF unsigned global_load(unsigned x)
{
	return bias + x;
}

static LEAF unsigned conditional(unsigned x)
{
	if (x)
		return bias;
	return fallback;
}

static LEAF __attribute__((patchable_function_entry(8))) unsigned
padded(unsigned x)
{
	return x + 1;
}

static unsigned entries, leaves, replacements;

static void enter(ih_context *c, void *user)
{
	IH_CHECK_EQ(c->ip, user);
	++entries;
}

static void leave(ih_context *c, void *user)
{
	IH_CHECK_EQ(c->ip, user);
	++leaves;
}

static void replace(ih_context *c, void *user)
{
	(void)user;
	if (c->args[0] == 11) {
		++replacements;
		c->overridden = 1;
		c->override_value = 99;
	}
}

static void check_target(function fn, uint64_t flags, int expected)
{
	const unsigned char *start =
		(const unsigned char *)fn - ((flags & IH_HOTPATCH) ? 5 : 0);
	unsigned char saved[32];
	memcpy(saved, start, sizeof saved);
	unsigned at_zero = 0, at_seven = 0;
	if (!expected) {
		at_zero = fn(0);
		at_seven = fn(7);
	}
	ih_options opts = { enter, leave, replace, fn, flags };
	ih_site *site = NULL;
	entries = leaves = replacements = 0;
	int rc = ih_attach(fn, &opts, &site);
	if (rc != expected)
		fprintf(stderr, "target %p flags %#lx\n", (void *)fn,
			(unsigned long)flags);
	IH_CHECK_EQ(rc, expected);
	if (expected) {
		IH_CHECK(!site);
		IH_CHECK_EQ(memcmp(start, saved, sizeof saved), 0);
		return;
	}
	IH_CHECK_EQ(fn(0), at_zero);
	IH_CHECK_EQ(leaves, 1);
	IH_CHECK_EQ(ih_set_leave(site, NULL), 0);
	IH_CHECK_EQ(fn(7), at_seven);
	IH_CHECK_EQ(leaves, 1);
	IH_CHECK_EQ(ih_set_leave(site, leave), 0);
	IH_CHECK_EQ(fn(7), at_seven);
	IH_CHECK_EQ(leaves, 2);
	IH_CHECK_EQ(fn(11), 99);
	IH_CHECK_EQ(entries, 4);
	IH_CHECK_EQ(replacements, 1);
	IH_CHECK_EQ(leaves, 2);
	IH_CHECK_EQ(ih_detach(site), 0);
	IH_CHECK_EQ(ih_reclaim_quiescent(site), 0);
	IH_CHECK_EQ(memcmp(saved, start, sizeof saved), 0);
}

#ifdef __x86_64__
extern unsigned landing_zero(unsigned), split_instruction(unsigned),
	bad_padding(unsigned), hot(unsigned);
#else
/* Exact two-instruction entries even with QEMU's global entry padding.
 * The literal aliases the patch word. An exclusive load cannot be moved
 * independently of its matching store. */
extern unsigned unpadded(unsigned), self_literal(unsigned),
	exclusive_load(unsigned);
__asm__(".pushsection short_probes,\"ax\",%progbits\n"
	".p2align 16\n"
	".global unpadded, self_literal, exclusive_load\n"
	"unpadded: add w0,w0,#5\nret\n"
	"self_literal: ldr w0,.\nret\n"
	"exclusive_load: ldxr w0,[x0]\nret\n"
	".space 32\n.popsection\n");
#endif

IH_TEST(short_entries)
{
	const function targets[] = {
		constant,     arithmetic,  tail,
		global_load,  conditional, padded,
#ifdef __x86_64__
		landing_zero,
#else
		zero,
#endif
	};
	const uint64_t modes[] = { 0, IH_FAST_ABI, IH_INT_ONLY };
	for (size_t i = 0; i < sizeof modes / sizeof modes[0]; ++i) {
		for (unsigned frame = 0; frame <= IH_STACK_FRAME;
		     frame += IH_STACK_FRAME) {
			uint64_t flags = modes[i] | frame;
			for (size_t j = 0;
			     j < sizeof targets / sizeof targets[0]; ++j) {
				check_target(targets[j], flags | IH_QUIESCENT,
					     0);
				check_target(targets[j], flags | IH_LIVE, 0);
			}
#ifdef __x86_64__
			check_target(hot, flags | IH_LIVE | IH_HOTPATCH, 0);
			check_target(zero, flags | IH_QUIESCENT, -EOPNOTSUPP);
			check_target(zero, flags | IH_LIVE, -EOPNOTSUPP);
			check_target(split_instruction, flags | IH_QUIESCENT,
				     -EOPNOTSUPP);
			check_target(split_instruction, flags | IH_LIVE,
				     -EOPNOTSUPP);
			check_target(bad_padding, flags | IH_LIVE | IH_HOTPATCH,
				     -EOPNOTSUPP);
#else
			check_target(unpadded, flags | IH_QUIESCENT, 0);
			check_target(self_literal, flags | IH_QUIESCENT,
				     -EOPNOTSUPP);
			check_target(self_literal, flags | IH_LIVE,
				     -EOPNOTSUPP);
			check_target(exclusive_load, flags | IH_QUIESCENT,
				     -EOPNOTSUPP);
			check_target(exclusive_load, flags | IH_LIVE,
				     -EOPNOTSUPP);
#endif
		}
	}
}

int main(void)
{
	IH_RUN_SUITE(short_entries);
}
