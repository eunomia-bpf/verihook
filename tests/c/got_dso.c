#include <stdlib.h>
int fixture_call(int x)
{
	return abs(x);
}

__attribute__((weak, noipa, patchable_function_entry(8))) int
fixture_weak(int x)
{
	return x + 1;
}

__attribute__((noipa, patchable_function_entry(8))) static int resolved(int x)
{
	return x + 2;
}

static int (*resolve_fixture(void))(int)
{
	return resolved;
}

int fixture_ifunc(int) __attribute__((ifunc("resolve_fixture")));
