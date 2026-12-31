#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
root=$(realpath -m "${CARGO_TARGET_DIR:-target}")
export CARGO_TARGET_DIR="$root"
out="$root/bench/native"
mkdir -p "$out"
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
        -Lbenchmarks/vendor -lfrida-gum -lm -lresolv -latomic -ldl -lrt -pthread -o "$out/gum"
    exec "$out/gum" "$@"
fi
cargo build --release --locked -p inline-hook >&2
cc -std=c11 -O2 -Wall -Wextra -Werror benchmarks/compare.c -pthread -lm \
    -L"$root/release" -linline_hook -Wl,-rpath,"$root/release" -o "$out/inline"
exec "$out/inline" "$@"
