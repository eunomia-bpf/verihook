#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

suite=${1:-all}
arch=${2:-native}
usage() {
    echo "usage: $0 {format|unit|bench-smoke|san|sanitize|all} | {c|chaos|langs|abi} [native|aarch64]" >&2
    exit 2
}
case $suite in
    all|format|unit|bench-smoke|sanitize) (( $# <= 1 )) || usage ;;
    san) (( $# == 1 )) || usage; suite=sanitize ;;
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
        if timeout -k 5 1800 tests/suite.sh $group; then
            status=PASS
        else
            status=FAIL
            failed=1
        fi
        end=$(date +%s%3N)
        printf -v result '%-24s %-5s %7d ms' "$group" "$status" "$((end - start))"
        results+=("$result")
    done
    printf '\n%-24s %-5s %10s\n' 'Suite (c includes chaos)' Result Time
    printf '%s\n' "${results[@]}"
    exit "$failed"
fi

# Bound standalone tests as well as the individual programs in each group.
run() { timeout -k 5 180 "$@"; }

case $suite in
    bench-smoke)
        exec timeout -k 5 180 ./benchmarks/run.sh --smoke --json ;;
    format)
        run tests/check_format.sh
        run cargo fmt --all -- --check
        run rustfmt --edition 2021 --check fuzz/input.rs tests/langs/rust_unwind/main.rs
        run python3 .github/scripts/check_rust_style.py --self-test
        run python3 .github/scripts/check_rust_style.py
        run python3 tests/checks/check_lines.py
        exec timeout -k 5 180 python3 .github/scripts/check_pr_template.py --decisions DECISIONS.md ;;
    unit)
        timeout -k 5 600 cargo test --workspace --locked
        exec timeout -k 5 600 cargo test --workspace --locked --release ;;
esac

cc=cc
cxx=g++
root=$(realpath -m "${CARGO_TARGET_DIR:-target}")
export CARGO_TARGET_DIR="$root"
dir="$root/release"
out="$root/suite/$arch"
if [[ $suite == sanitize ]]; then out="$root/suite/san"; fi
if [[ $suite == langs ]]; then
    out="$root/suite/langs"
    if [[ $arch == aarch64 ]]; then out+=/aarch64; fi
fi
runner=()
target=()
if [[ $arch == aarch64 ]]; then
    cc=aarch64-linux-gnu-gcc
    cxx=aarch64-linux-gnu-g++
    dir="$root/aarch64-unknown-linux-gnu/release"
    runner=(qemu-aarch64 -R 8G -L /usr/aarch64-linux-gnu)
    target=(--target aarch64-unknown-linux-gnu)
fi
cargo build --locked --release -p inline-hook "${target[@]}"
if [[ $suite == abi ]]; then
    run tests/artifacts.sh "$arch"
    run tests/check_abi.sh "$arch"
    exec timeout -k 5 600 tests/repro.sh "$arch"
fi

mkdir -p "$out"
warnings=(-O2 -Wall -Wextra -Werror -Iinclude)
flags=(-std=c11 "${warnings[@]}" -Wl,-z,now,-z,relro)
link=(-L"$dir" -Wl,-rpath,"$dir")
extra=()
asan_preload=
if [[ $suite == sanitize ]]; then
    extra=(-g -fsanitize=address,undefined -fno-sanitize-recover=all)
    export ASAN_OPTIONS=detect_leaks=0
    # libasan must load before instrumented DSOs, including after execve.
    asan_preload=$(cc -print-file-name=libasan.so)
    asan_preload+=:
fi

tls="$out/libtls_fixture.so"
preload="$out/libpreload_chain.so"
chain="$dir/libinline_hook.so:$preload:$tls"
"$cc" "${flags[@]}" -shared -fPIC -ftls-model=initial-exec -x c -o "$tls" - <<'C'
static _Thread_local volatile unsigned char storage[1000];
__attribute__((constructor)) static void touch_tls(void) { storage[999] = 1; }
C
"$cc" "${flags[@]}" "${extra[@]}" -shared -fPIC tests/c/preload_chain.c "${link[@]}" -linline_hook -o "$preload"

# Require a successful hook in each separately loaded executable, including
# the utilities inside the pipeline. Keep trailing newlines observable.
pipelines() (
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    for order in "$chain" "$tls:$preload:$dir/libinline_hook.so"; do
        for expected in 0 1 42; do
            rc=0
            run env LD_PRELOAD="$asan_preload$order" IH_REPORT_LOAD=1 bash -o pipefail -c '
                (
                    env sh -ec "echo one; echo two" | sed s/two/42/ | grep 42 | awk "{print}"
                    stages=("${PIPESTATUS[@]}")
                    printf "%s\n" "${stages[@]}" >&4 || exit 125
                    for status in "${stages[@]}"; do
                        (( status == 0 )) || exit "$status"
                    done
                )
                inner=$?
                printf "%s\n" "$inner" >&4 || exit 125
                exit "$1"
            ' bash "$expected" >"$work/pipe.out" 2>"$work/chain.err" \
                3>"$work/chain.loads" 4>"$work/status" || rc=$?
            if [[ $rc != "$expected" || -s $work/chain.err ]] ||
                ! printf '0\n0\n0\n0\n0\n' | cmp - "$work/status"; then
                echo "Preload pipeline exited $rc (expected $expected) under $order" >&2
                cat "$work/status" "$work/chain.err" >&2
                exit 1
            fi
            printf '42\n' | cmp - "$work/pipe.out"
            printf '++++++' | cmp - "$work/chain.loads"
        done
    done
    echo '[PASS] preload pipelines'
)

if [[ $suite == langs ]]; then
    src=tests/langs
    "$cxx" "${warnings[@]}" "$src/cpp_unwind.cpp" "${link[@]}" -linline_hook -pthread -o "$out/cpp"
    if [[ $arch == aarch64 ]]; then
        exec timeout -k 5 180 "${runner[@]}" "$out/cpp"
    fi
    cc "${flags[@]}" "$src/c_edge.c" -rdynamic -ldl -pthread -o "$out/c"
    run "$out/c" "$dir/libinline_hook.so"
    g++ "${warnings[@]}" "$src/cpp_unwind.cpp" -Wl,--no-as-needed -l:libunwind.so.8 \
        "${link[@]}" -linline_hook -pthread -o "$out/cpp-unwind"
    # Concurrent throws race on libunwind.so.8 1.8.1's validate_mem pipe even without verihook.
    # Test .eh_frame in all four modes with one thread here. cpp uses eight threads on libgcc_s.
    run "$out/cpp-unwind" --threads 1
    rustc --edition 2021 -C panic=unwind -O "$src/rust_unwind/main.rs" -L "$dir" \
        -l inline_hook -C link-arg=-Wl,-rpath,"$dir" -o "$out/rust"
    run "$out/rust"
    shared() {
        cc "${flags[@]}" -shared -fPIC "$src/native.c" "${link[@]}" -linline_hook "$@"
    }
    shared -o "$out/libfixture.so"
    (cd "$src/go_goroutines" && CGO_LDFLAGS="-L$dir -Wl,-rpath,$dir -L$out -lfixture -Wl,-rpath,$out" \
        go build -o "$out/go" .)
    run "$out/go"
    shared -DNODE -I/usr/include/node -o "$out/probe.node"
    export PYTHONPATH=bindings/python
    # Stop only after a real hooked call, then reap and rerun the same workload.
    killed_then_clean() {
        run python3 - "$chain" "$@" <<'PY'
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
    javac=$(command -v javac)
    javac=$(readlink -f "$javac")
    jdk=${javac%/bin/javac}
    shared -DJVM -I"$jdk/include" -I"$jdk/include/linux" -o "$out/jni.so"
    javac -d "$out" "$src/JavaJniTest.java"
    exec timeout -k 5 180 java -cp "$out" JavaJniTest "$out/jni.so"
fi

"$cc" "${flags[@]}" -pedantic -x c -fsyntax-only include/inline_hook.h
"$cc" "${flags[@]}" "${extra[@]}" -shared -fPIC -fno-builtin tests/c/got_dso.c -o "$out/libgot_fixture.so"
machine=$("$cc" -dumpmachine)
entry=()
short=()
if [[ $machine == x86_64-* ]]; then
    entry=(-fcf-protection=none)
    short=(tests/c/hotpatch.S)
elif [[ $arch == aarch64 ]]; then
    # QEMU exposes host helper TIDs. Pad the live C targets for atomic
    # publication. The Arm assembly entries bypass this padding.
    short=(-fpatchable-function-entry=1)
fi

build() {
    local name=$1
    shift
    "$cc" "${flags[@]}" "${extra[@]}" -fPIE -pie "$@" "${link[@]}" "-l:libinline_hook.$ext" \
        -pthread -ldl -o "$out/$name"
}
run_case() {
    build "$1" "tests/c/$1.c" "${@:2}"
    (cd "$out" && run "${runner[@]}" "./$1")
}
chaos() (
    build chaos tests/c/chaos.c tests/c/fixture.S tests/c/got_call.S
    cd "$out"
    if [[ $arch == aarch64 ]]; then
        # User-mode QEMU covers nonlocal returns and loader cycles only.
        run "${runner[@]}" -E LD_PRELOAD="$chain" ./chaos --qemu
    else
        # Native x86-64 and Arm Linux also exercise real fork/exec and SIGKILL.
        run env LD_PRELOAD="$asan_preload$chain" ./chaos
    fi
)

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
        build compare benchmarks/compare.c -lm
        run "$out/compare" --smoke --json | python3 -m json.tool >/dev/null
        extra=(-g -fsanitize=undefined -fno-sanitize-recover=all)
    else
        run_case capacity
        build stack_frame_unwind_fp -fno-omit-frame-pointer tests/c/stack_frame_unwind.c
        run "${runner[@]}" "$out/stack_frame_unwind_fp"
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
    "$cc" "${flags[@]}" -fPIE -pie -DLATE_LOAD tests/c/leave.c -pthread -ldl -o "$out/late"
    memsz=$(readelf -lW "$tls" | awk '$1=="TLS"{print $6}')
    [[ $((memsz)) == 1000 ]]
    readelf -rW "$tls" | grep -E 'R_X86_64_TPOFF64|R_AARCH64_TLS_TPREL'
    unset GLIBC_TUNABLES
    run "${runner[@]}" "$out/late" "$dir/libinline_hook.so" "$tls"
fi
