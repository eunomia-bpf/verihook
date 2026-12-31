# Rebuilding the Linux release

Use one checkout, the committed Cargo.lock and the same compiler, linker,
target sysroot and path for both runs. This test isolates the build directories.
Changing machines, checkout paths, libc or tool versions is a separate experiment.

## Provisioning

Install Rust 1.98.1 (48a229ceaefd4985c50990b14116b6d856af0985, LLVM 22.1.8),
the two Linux GNU targets, GNU binutils, GCC and the cross libc development
files. The reference run used Debian GCC 14.2.0-19 for both targets. The
build script selects the Rust distribution's LLD. AArch64 uses +lse.
Populate the Cargo cache before disconnecting.

```sh
rustup toolchain install 1.98.1 --profile minimal --component clippy,rustfmt
export RUSTUP_TOOLCHAIN=1.98.1
rustup target add x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu
cargo fetch --locked
```

## Offline comparison

```sh
export RUSTUP_TOOLCHAIN=1.98.1 CARGO_NET_OFFLINE=true
./tests/suite.sh abi native
./tests/suite.sh abi aarch64
```

Each invocation runs two clean cargo build --frozen --release -p inline-hook
commands in separate empty target directories. The cross run adds
--target aarch64-unknown-linux-gnu. The script compares SHA-256 manifests
and the actual bytes of both outputs with cmp. These reference hashes are for
the PR #85 release sources based on `main@3559edd`.

| Target | File | SHA-256 |
| --- | --- | --- |
| x86-64 | libinline_hook.so | 355ba4d1c5a4527e6ed1940259cd4bf98cae30f4aa6a63f331b7c3542d07fb2d |
| x86-64 | libinline_hook.a | 151ad818a104dacea66c7fb0a28cd119174d859ec04b9f0957701809f50ac327 |
| AArch64 | libinline_hook.so | 4226cb9aca7e5ba64a395b3844a6a627fc8d15110760d9ccd9fcc9b1e8bdcdd3 |
| AArch64 | libinline_hook.a | bb8296b234fca8f59e98f0b8c1e9342d8bcc25bbc0c29f64457b0cc3317c0408 |

## Verification inputs

The release build requires neither Lean nor upstream ISA downloads. For
proof replay, prefetch the archives and package caches using the
[workflow](../.github/workflows/ci.yml) before going offline.

| Input | Pin | SHA-256 or dependency record |
| --- | --- | --- |
| Lean Linux x86-64 | 4.36.0 | 2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb |
| cargo-hax Linux x86-64 | 0.5.1 | 5ac30d212d682b9e4f83ae7de3611b03a9e1eb716a7c308909c166418e3941a9 |
| Aeneas | build-cfd79c8 | [backend pin](../verification/lakefile.toml) |
| hax-lean | v0.3.46 | [library pin](../verification/lakefile.toml) |
| jyh/x86lean | a27d5c2c185610c1b7aba965b9c9bb9c23b08512 | [source SHA-256 table](../tests/checks/public_isa.py) |
| leanprover/LNSym | 9dbef107d4ffc5d1e9b0816c5b3f70d97c4de57e | [source SHA-256 table](../tests/checks/public_isa.py) |

The network check runs python3 tests/checks/public_isa.py. It compares each marked
excerpt against hash-verified upstream files after removing comments and
tactic registrations. The checked-in excerpts compile offline. Keep the
generated Lake manifest, package directories, mathlib objects and extraction
tools at the same paths. For proof commands see [verification](verification.md).

For PR #85 the audit covers 15,173 declarations and 2,869 named theorems,
including 168 CFG theorems over 888 runtime bodies. All 319 extracted
functions occur in theorem statements and are reachable from
`universal_non_destruction`. Extraction covers 5,338 of 7,611 production
SLOC (70.14%).

```sh
./verification/extract.sh
(cd verification && lake build && lake build isa-check)
python3 tests/checks/check_proofs.py
python3 tests/checks/check_asm_proof_sync.py x86_64
python3 tests/checks/check_asm_proof_sync.py aarch64
python3 tests/checks/check_lines.py
```

## Tests

`./tests/suite.sh all` includes system ELF differential tests and the native
eight-caller hotpatch tests. The native property test compares every byte pair
against iced-x86. The CI interpreter subset samples this space and checks
rejection of `66 9D` (POPF) and every REX-prefixed `POPFQ`. Executable text,
raw system calls, signals, process creation and loader access require native
tests.

```sh
cargo +nightly-2026-11-25 miri test -p verihook --test relocation --test properties --test round3 --test negative_security -- --nocapture
```

Run `./tests/suite.sh c native` and `./tests/suite.sh abi native`, then repeat
both commands with `aarch64`. QEMU user mode needs the cross sysroot.
Run ./fuzz/run.sh for deterministic parser and relocation coverage.
For coverage-guided testing with a local Clang installation including
compiler-rt, run the following commands. The driver consumes raw byte
slices and exports LLVMFuzzerTestOneInput.

```sh
CLANG=clang-19 ./fuzz/run.sh libfuzzer
target/fuzz/fuzz -runs=5000
```

## Benchmarks

Run on native Linux with GCC, glibc with `pthread_clockjoin_np` and a
readable `/proc/self/smaps_rollup` for scale. The runner builds the locked
release library and puts benchmark executables in
`${CARGO_TARGET_DIR:-target}/bench/native/`. The test suite keeps its
sanitized executable in the separate `suite/san/` directory.

```sh
./tests/suite.sh bench-smoke | python3 -m json.tool
./benchmarks/run.sh --smoke
./benchmarks/run.sh --all --json > results.json
taskset -c 0 ./benchmarks/run.sh --hot --rounds 201 --markdown
./benchmarks/run.sh --mt --control --scale
./benchmarks/run.sh --gum --hot --json
```

The default runs all four suites as Markdown. Use any combination of suite
flags to select a subset. Only `--gum` (first argument, Linux x86-64, hot
cases only) needs the Frida Gum 17.27.6 devkit. Place it in
`benchmarks/vendor/` or let the runner fetch and checksum the pinned archive.

The [historical Gum records](results.md#benchmark-runner-revision) distinguish
the December 19 runner (`6bcfdfd`) from the December 21 five-sample,
one-million-call runner (`e005899`, preserved as the pre-PR #84 reference at
`7441590`). The current four-suite runner defaults to 101 rounds and requires
`--gum` to run Frida Gum.

Record the commit, compiler versions, CPU, kernel, power settings and CPU
affinity alongside the report. Choose an available CPU for pinned single-caller
comparisons. Leave enough CPUs available for concurrent callers. Repeat full
runs on an otherwise idle machine to assess run-to-run variability.

### What a sample measures

All timings use `CLOCK_MONOTONIC`. Each row discards one warmup. The default
is 101 measured rounds, configurable with `--rounds N` (2 to 10,000).
`--smoke` always uses three rounds and marks every row with `smoke=true`.
Use smoke for correctness only. It retains all worker and site counts.

- `--hot` times 32,768 indirect calls per round (1,000 in smoke). It compares
  the raw leaf, full, fast ABI and integer-only entry callbacks, TLS and stack
  return frames, override, GOT dispatch through a writable slot and direct
  pointer replacement. Gum uses the same worker for raw, entry, entry plus
  leave and replacement.
- `--mt` runs each hot scenario with 1, 2, 4 and 8 synchronized workers.
  The sample is wall time from the first start to the last finish divided
  by the combined call count. It measures aggregate throughput.
- `--scale` cycles through 1, 16, 64 and 256 active inline entry sites with
  one caller. Each round makes complete sweeps, rounding the call count up
  to a multiple of the site count. `rss_delta_kib` is the process RSS change
  from before to immediately after attaching that batch.
- `--control` times individual attach, detach, enable, set-leave and reclaim
  operations. Each row has one sample per round. Idle runs have no concurrent
  caller. Live runs keep a caller active during publication and verify the
  new callback state between operations. The worker acknowledges its first
  raw calls before live attach. Reclaim waits for the worker to exit and its
  task to disappear from `/proc/self/task`.

Live attach allows up to 64 attempts for a busy cooperative rendezvous
(`-EBUSY` with no published handle), yielding between attempts. Each sample
times only the successful attempt. The JSON and Markdown `busy_retries`
column totals all busy attempts for that row, including warmup. Exhausting
the budget or encountering any other error fails the run.

Before warmup, each hot, mt and Gum worker and each scale site runs eight
calls tagged by worker or site and sequence number. The harness checks each
call's callback counts and result separately. Entry and replacement callbacks
check the argument. A paired leave checks that exactly one entry has already
run and that the return value matches that invocation. Control uses the same
untimed sequence to check the requested state.

During timing, callbacks test the thread-local verification flag and increment
thread-local counters. After warmup and every measured throughput round, each
worker checks exact aggregate entry, leave and replacement counts and the sum
of return values. Scale checks each site's exact entry count and the round's
return-value sum. These totals cannot distinguish a missed callback from a
duplicate that offsets it. Only the untimed sequence checks individual calls.

Synchronization waits have 30-second monotonic deadlines.
A failed check, timeout or output error makes the run fail. Discard partial
reports from failed commands.

### Reading the statistics

JSON contains one object per row. `metric_kind` is `round_mean_ns_per_call`
for hot, mt, scale and Gum. The sampling unit is a round average, so even
p99 describes variation **between rounds**. For control, `per_op_ns` gives
the latency distribution of individual API calls. `ops_per_round` is the
number of calls in the denominator. Mops/s is 1,000 divided by `mean_ns`.

For `n = rounds`, `min_ns` and `max_ns` are the observed extremes.
`p50_ns`, `p95_ns` and `p99_ns` select sorted observations at one-based
ranks `ceil(p × n / 100)`. With 101 samples those ranks are 51, 96 and 100,
and max has rank 101. Values can tie, and below 100 samples p99 and max
share a rank.

`mean_ns` is the arithmetic mean. `stdev_ns` is the sample standard deviation
(divisor `n − 1`). `ci95_ns` is the half-width of the approximate 95% confidence
interval for the mean, `1.96 × stdev_ns / √n`. This normal approximation
assumes independent samples. Scheduling and thermal effects can correlate
successive rounds. The interval does not describe uncertainty in a percentile.
