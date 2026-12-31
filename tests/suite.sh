#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

suite=${1:-all}
arch=${2:-native}
usage() {
    echo "usage: $0 {format|unit|bench-smoke|sanitize|all} | {c|chaos|langs|abi} [native|aarch64]" >&2
    exit 2
}
case $suite in
    all|format|unit|sanitize) (( $# <= 1 )) || usage ;;
    bench-smoke) [[ $# == 1 || ( $# == 2 && $2 == --json ) ]] || usage ;;
    c|chaos|abi|langs) [[ $# -le 2 && ( $arch == native || $arch == aarch64 ) ]] || usage ;;
    *) usage ;;
esac

# Run each group in a fresh shell so errexit still catches intermediate failures.
if [[ $suite == all ]]; then
    results=()
    failed=0
    for group in format unit c langs abi bench-smoke sanitize 'c aarch64' 'langs aarch64' 'abi aarch64'; do
        echo "=== $group ==="
        start=$(date +%s%3N)
        if tests/suite.sh $group; then
            status=PASS
        else
            status=FAIL
            failed=1
        fi
        elapsed=$(($(date +%s%3N) - start))
        results+=("$(printf '%-24s %-5s %7d ms' "$group" "$status" "$elapsed")")
    done
    printf '\n%-24s %-5s %10s\n' 'Suite (c includes chaos)' Result Time
    printf '%s\n' "${results[@]}"
    exit "$failed"
fi

case $suite in
    format)
        tests/check_format.sh
        cargo fmt --all -- --check
        rustfmt --edition 2021 --check fuzz/input.rs tests/langs/rust_unwind/main.rs
        python3 .github/scripts/check_rust_style.py --self-test
        python3 .github/scripts/check_rust_style.py
        python3 tests/checks/check_lines.py
        exec python3 .github/scripts/check_pr_template.py --decisions DECISIONS.md ;;
    unit)
        cargo test --workspace --locked
        exec cargo test --workspace --locked --release ;;
    bench-smoke) exec benchmarks/run.sh --smoke "${@:2}" ;;
esac

cc=cc
cxx=g++
dir="$PWD/target/release"
runner=()
target=()
if [[ $arch == aarch64 ]]; then
    cc=aarch64-linux-gnu-gcc
    cxx=aarch64-linux-gnu-g++
    dir="$PWD/target/aarch64-unknown-linux-gnu/release"
    runner=(qemu-aarch64 -R 8G -L /usr/aarch64-linux-gnu)
    target=(--target aarch64-unknown-linux-gnu)
fi
cargo build --locked --release -p inline-hook "${target[@]}"
if [[ $suite == abi ]]; then
    tests/artifacts.sh "$arch"
    tests/check_abi.sh "$arch"
    exec tests/repro.sh "$arch"
fi

flags=(-std=c11 -O2 -Wall -Wextra -Werror -Iinclude -Wl,-z,now,-z,relro)
link=(-L"$dir" -Wl,-rpath,"$dir")
extra=()
asan_preload=
if [[ $suite == sanitize ]]; then
    extra=(-g -fsanitize=address,undefined -fno-sanitize-recover=all)
    export ASAN_OPTIONS=detect_leaks=0
    # libasan must load before instrumented DSOs, including after execve.
    asan_preload="$(cc -print-file-name=libasan.so):"
fi

tls="$PWD/target/libtls_fixture.so"
preload="$PWD/target/libpreload_chain.so"
chain="$dir/libinline_hook.so:$preload:$tls"
"$cc" "${flags[@]}" -shared -fPIC -ftls-model=initial-exec -x c -o "$tls" - <<'C'
static _Thread_local volatile unsigned char storage[1000];
__attribute__((constructor)) static void touch_tls(void) { storage[999] = 1; }
C
"$cc" "${flags[@]}" "${extra[@]}" -shared -fPIC tests/c/preload_chain.c "${link[@]}" -linline_hook -o "$preload"

# Require a successful hook in each separately loaded executable, including
# the utilities inside the substitutions. Keep trailing newlines observable.
pipelines() {
    local order rc expected
    for order in "$chain" "$tls:$preload:$dir/libinline_hook.so"; do
        for expected in 0 1 42; do
            rc=0
            LD_PRELOAD="$asan_preload$order" IH_REPORT_LOAD=1 /bin/sh -ec '
                result=$(printf "%s" "$(env sh -c "echo one; echo two" |
                    sed s/two/42/ | grep 42 | awk "{print}")")
                printf "<%s>\n" "$result"
                exit "$1"
            ' sh "$expected" >target/chain.out 2>target/chain.err 3>target/chain.loads || rc=$?
            if [[ $rc != "$expected" || -s target/chain.err ]]; then
                echo "Preload pipeline exited $rc (expected $expected) under $order" >&2
                cat target/chain.err >&2
                exit 1
            fi
            printf '<42>\n' | cmp - target/chain.out
            printf '++++++' | cmp - target/chain.loads
        done
    done
    echo '[PASS] preload pipelines'
}

if [[ $suite == langs ]]; then
    src=tests/langs
    out="$PWD/target/langs"
    mkdir -p "$out"
    "$cxx" -O2 -Iinclude "$src/cpp_unwind.cpp" "${link[@]}" -linline_hook -pthread -o "$out/cpp"
    if [[ $arch == aarch64 ]]; then
        exec "${runner[@]}" "$out/cpp"
    fi
    cc -Iinclude -O2 "$src/c_edge.c" -rdynamic -ldl -pthread -o "$out/c"
    "$out/c" "$dir/libinline_hook.so"
    g++ -Iinclude -O2 "$src/cpp_unwind.cpp" -Wl,--no-as-needed -l:libunwind.so.8 \
        "${link[@]}" -linline_hook -pthread -o "$out/cpp-unwind"
    "$out/cpp-unwind"
    rustc --edition 2021 -C panic=unwind -O "$src/rust_unwind/main.rs" -L "$dir" \
        -l inline_hook -C link-arg=-Wl,-rpath,"$dir" -o "$out/rust"
    "$out/rust"
    shared() {
        cc -O2 -shared -fPIC -Iinclude "$src/native.c" "${link[@]}" -linline_hook "$@"
    }
    shared -o "$out/libfixture.so"
    (cd "$src/go_goroutines" && CGO_LDFLAGS="-L$dir -Wl,-rpath,$dir -L$out -lfixture -Wl,-rpath,$out" go run .)
    shared -DNODE -I/usr/include/node -o "$out/probe.node"
    export PYTHONPATH=bindings/python
    # Stop only after a real hooked call, then reap and rerun the same workload.
    killed_then_clean() {
        python3 - "$chain" "$@" <<'PY'
import os, signal, subprocess, sys

def timeout(*_):
    raise TimeoutError(sys.argv[2])

signal.signal(signal.SIGALRM, timeout)
env = dict(os.environ, LD_PRELOAD=sys.argv[1])
with subprocess.Popen(sys.argv[2:], env=dict(env, IH_STOP_ACTIVE="1")) as child:
    try:
        signal.alarm(30)
        event = os.waitid(os.P_PID, child.pid, os.WSTOPPED | os.WEXITED | os.WNOWAIT)
        assert event.si_code == os.CLD_STOPPED and event.si_status == signal.SIGSTOP, event
    finally:
        signal.alarm(0)
        child.kill()
    assert child.wait(timeout=5) == -signal.SIGKILL
print("[PASS] SIGKILL", sys.argv[2], flush=True)
subprocess.run(sys.argv[2:], env=env, check=True, timeout=60)
PY
    }
    killed_then_clean "$out/cpp"
    killed_then_clean python3 -B "$src/python_ctypes.py" "$out/libfixture.so" "$dir/libinline_hook.so"
    killed_then_clean node --expose-gc "$src/node_v8.mjs" "$out/probe.node"
    jdk=$(dirname "$(dirname "$(readlink -f "$(command -v javac)")")")
    shared -DJVM -I"$jdk/include" -I"$jdk/include/linux" -o "$out/jni.so"
    javac -d "$out" "$src/JavaJniTest.java"
    exec java -cp "$out" JavaJniTest "$out/jni.so"
fi

"$cc" "${flags[@]}" -pedantic -x c -fsyntax-only include/inline_hook.h
"$cc" "${flags[@]}" "${extra[@]}" -shared -fPIC -fno-builtin tests/c/got_dso.c -o target/libgot_fixture.so
machine=$("$cc" -dumpmachine)
entry=()
short=()
if [[ $machine == x86_64-* ]]; then
    entry=(-fcf-protection=none)
    short=(tests/c/hotpatch.S)
elif [[ $arch == aarch64 ]]; then
    # QEMU exposes host helper TIDs. Publish a single NOP without RT rendezvous.
    short=(-fpatchable-function-entry=1)
fi

build() {
    local name=$1
    shift
    "$cc" "${flags[@]}" "${extra[@]}" -fPIE -pie "$@" "${link[@]}" "-l:libinline_hook.$ext" \
        -pthread -ldl -o "target/$name"
}
run_case() {
    build "$1" "tests/c/$1.c" "${@:2}"
    "${runner[@]}" "target/$1"
}
chaos() {
    build chaos tests/c/chaos.c tests/c/fixture.S tests/c/got_call.S
    if [[ $arch == aarch64 ]]; then
        "${runner[@]}" -E LD_PRELOAD="$chain" target/chaos --qemu
    else
        LD_PRELOAD="$asan_preload$chain" target/chaos
    fi
}

if [[ $arch == native ]]; then pipelines; fi
for ext in so a; do
    echo "Testing $arch .$ext"
    if [[ $suite == chaos ]]; then chaos; continue; fi
    run_case leave
    run_case fast
    run_case negative_security tests/c/fixture.S
    run_case got tests/c/got_call.S
    run_case boundary_safety
    run_case mt_stress "${entry[@]}" tests/c/fixture.S tests/c/got_call.S
    run_case short_functions "${entry[@]}" "${short[@]}"
    chaos
    if [[ $suite == sanitize ]]; then
        build compare benchmarks/compare.c
        target/compare --smoke
        extra=(-g -fsanitize=undefined -fno-sanitize-recover=all)
    else
        run_case capacity
        build stack_frame_unwind_fp -fno-omit-frame-pointer tests/c/stack_frame_unwind.c
        "${runner[@]}" target/stack_frame_unwind_fp
    fi
    run_case integration tests/c/fixture.S
    run_case stack_frame_unwind
    if [[ $machine == x86_64-* ]]; then
        run_case hotpatch tests/c/hotpatch.S
        run_case live
    fi
    if [[ $suite == sanitize ]]; then exit 0; fi
done
if [[ $suite == c ]]; then
    "$cc" "${flags[@]}" -fPIE -pie -DLATE_LOAD tests/c/leave.c -pthread -ldl -o target/late
    memsz=$(readelf -lW "$tls" | awk '$1=="TLS"{print $6}')
    [[ $((memsz)) == 1000 ]]
    readelf -rW "$tls" | grep -E 'R_X86_64_TPOFF64|R_AARCH64_TLS_TPREL'
    unset GLIBC_TUNABLES
    "${runner[@]}" target/late "$dir/libinline_hook.so" "$tls"
fi
