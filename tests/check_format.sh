#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

configs=$(find . -name .git -prune -o \( -name rustfmt.toml -o -name .rustfmt.toml \) -print)
if [ -n "$configs" ]; then
    printf 'Remove rustfmt overrides:\n%s\n' "$configs" >&2
    exit 1
fi
if grep -rn 'rustfmt::skip' src/ bindings/ fuzz/; then
    exit 1
else
    test "$?" -eq 1
fi
# Check all tracked Rust sources, including tests outside Cargo targets.
if git grep -nE 'rustfmt[[:space:]]*::[[:space:]]*skip' -- '*.rs'; then
    exit 1
else
    test "$?" -eq 1
fi

# Use the same C dialect and diagnostics as the Linux integration builds.
cc -std=c11 -O2 -Wall -Wextra -Werror -pthread -Iinclude -fsyntax-only tests/c/*.c tests/langs/native.c tests/langs/c_edge.c benchmarks/compare.c
# src/arch/dispatch.h is an assembly template, not a C header.
test "$(git hash-object .clang-format)" = b3813702dfd86482cd065b54a3b0c157d679a894
git ls-files -z '*.c' '*.cc' '*.cpp' '*.h' '*.hpp' ':!src/arch/dispatch.h' |
    xargs -0 clang-format-18 --dry-run --Werror
