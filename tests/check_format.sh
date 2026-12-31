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
if command -v clang-format-18 >/dev/null 2>&1; then
    clang-format-18 --dry-run --Werror \
        --style='{BasedOnStyle: LLVM, IndentWidth: 4, ColumnLimit: 100, AllowShortFunctionsOnASingleLine: Empty, SortIncludes: Never}' \
        tests/c/*.c tests/c/harness.h benchmarks/compare.c
fi
