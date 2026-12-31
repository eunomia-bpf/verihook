#include "inline_hook.h"
#include <errno.h>
#include <stdlib.h>
#include <unistd.h>

/* Use a private dispatch slot so every host exercises the library without
 * changing libc behavior. A separate inherited fd witnesses successful loads.
 */
static long (*volatile probe)(long) = labs;
static unsigned hits;

static void enter(ih_context *ctx, void *user)
{
	(void)user;
	if ((long)ctx->args[0] == -7)
		++hits;
}

__attribute__((constructor)) static void preload(void)
{
	int saved = errno;
	ih_site *site;
	ih_options opts = { .entry = enter, .flags = IH_LIVE };
	errno = EDOM;
	if (ih_got_attach((void **)&probe, &opts, &site) || probe(-7) != 7 ||
	    hits != 1 || ih_detach(site) || ih_reclaim_quiescent(site) ||
	    probe(-7) != 7 || hits != 1 || errno != EDOM)
		_exit(120);
	if (getenv("IH_REPORT_LOAD") && write(3, "+", 1) != 1)
		_exit(121);
	errno = saved;
}

unsigned preload_hits(void)
{
	return hits;
}
