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
cc -std=c11 -O2 -Wall -Wextra -Werror -pthread -Iinclude -fsyntax-only tests/c/*.c benchmarks/compare.c
# src/arch/dispatch.h is an assembly template, not a C header.
formatter=clang-format
if command -v clang-format-18 >/dev/null 2>&1; then
    formatter=clang-format-18
fi
if command -v "$formatter" >/dev/null 2>&1; then
    git ls-files -z '*.c' '*.cc' '*.cpp' '*.h' '*.hpp' ':!src/arch/dispatch.h' |
        xargs -0 "$formatter" --dry-run --Werror
elif [ "${CI:-}" = true ]; then
    echo 'clang-format is required in CI' >&2
    exit 1
else
    echo 'Skipping C/C++ formatting (install clang-format-18)' >&2
fi
