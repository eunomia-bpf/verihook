#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p benchmarks/out
if [ "${1:-}" = --gum ]; then
    shift
    kit=benchmarks/vendor/frida-gum-devkit-17.27.6-linux-x86_64.tar.xz
    if [ ! -f benchmarks/vendor/libfrida-gum.a ]; then
        if [ ! -f "$kit" ]; then
            mkdir -p benchmarks/vendor
            gh release download 17.27.6 -R frida/frida -p "${kit##*/}" -D benchmarks/vendor >&2
        fi
        echo "bc03338a2cd34fb33422174a0de1166ab6a108417c0815a7cee20fcf5b332722  $kit" | sha256sum -c - >&2
        tar -xJf "$kit" -C benchmarks/vendor
    fi
    cc -std=c11 -O2 -Wall -Wextra -Werror -DUSE_GUM -isystem benchmarks/vendor benchmarks/compare.c \
        -Lbenchmarks/vendor -lfrida-gum -lm -lresolv -latomic -ldl -lrt -pthread -o benchmarks/out/gum
    exec benchmarks/out/gum "$@"
fi
cargo build --release --locked -p inline-hook >&2
cc -std=c11 -O2 -Wall -Wextra -Werror benchmarks/compare.c -pthread \
    -Ltarget/release -linline_hook -Wl,-rpath,"$PWD/target/release" -o benchmarks/out/inline
exec benchmarks/out/inline "$@"
