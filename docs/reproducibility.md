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
./tests/repro.sh
./tests/repro.sh aarch64
```

Each invocation runs two clean cargo build --frozen --release -p inline-hook
commands in separate empty target directories. The cross run adds
--target aarch64-unknown-linux-gnu. The script compares SHA-256 manifests
and the actual bytes of both outputs with cmp. Reference results follow.

| Target | File | SHA-256 |
| --- | --- | --- |
| x86-64 | libinline_hook.so | 22ed81526ab500d7769bab5d346c9a8d256262006ca2a2e919f464c4e09af356 |
| x86-64 | libinline_hook.a | db4b0df1a2b0aa8d0fff92d6f312670e87d9881528b81074f3211c3a3df376a2 |
| AArch64 | libinline_hook.so | 79da703fe658bdef93658b0396c0262d3e3aab98704ac2b5cd6686cc301efc85 |
| AArch64 | libinline_hook.a | 11c86a41c2e8099dc3c2838e31d77b0035865d1759460faca89ad61c65b57b71 |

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

## Tests

Run `./tests/suite.sh all` on Linux x86-64 to get a timed result for each
group. It finishes the remaining groups after a failure and exits nonzero if
any group failed. The C group includes chaos. The older `tests/run.sh` and
`tests/langs/run_all.sh` commands forward to `c` and `langs`.

| Group after `./tests/suite.sh` | Coverage |
| --- | --- |
| `format` | Default rustfmt, Rust AST style, C diagnostics, clang-format, production budgets and decision quotes |
| `unit` | Locked workspace tests in debug and release |
| `c [native\|aarch64]` | Shared and static C harness, short functions, eight callers with two controllers, chaos and late loading after 1,000 bytes of static TLS |
| `chaos [native\|aarch64]` | Return-stack overflow, nonlocal returns, thread exit, weak and IFUNC targets, GOT and loader cycles |
| `langs` | Seven native languages, including SIGKILL and clean restarts of C++, Python and Node.js under three preloads |
| `langs aarch64` | Concurrent C++ exception unwinding under QEMU |
| `abi [native\|aarch64]` | ELF imports, ten visible functions, C and Rust layouts, reproducible release builds |
| `sanitize` | ASan and UBSan on C callers, preload fixtures, short functions, concurrent control, chaos and benchmark smoke. Unwind-sensitive cases use UBSan alone. |
| `bench-smoke` | `./benchmarks/run.sh --smoke`, with optional `--json` |

Install clang-format 18 and the Python packages `markdown-it-py==3.0.0`,
`tree-sitter==0.23.2` and `tree-sitter-rust==0.23.2` for the format group.
CI requires clang-format. Use `clang-format-18 -i <file>` to apply the repository
[`.clang-format`](../.clang-format) to C/C++ sources and headers. Tests and
benchmarks have no line-count limits.

The language group uses GCC/G++, libunwind.so.8, Rust, Go with cgo, Python 3,
Node.js with matching development headers and JDK 21. Cross groups need
`aarch64-linux-gnu-gcc`, `aarch64-linux-gnu-g++`, `qemu-aarch64` and the sysroot
at `/usr/aarch64-linux-gnu`. QEMU exposes host helper threads, so the short
functions use an atomic NOP there. Native Arm CI also tests unpadded entries.

Native chaos checks both preload orders, byte-exact pipeline output, silent
stderr and statuses 0, 1 and 42. Each executable reports a successful hook
on a separate descriptor. Eight callers race control changes across 24
fork/exec and vfork rounds. Each of 32 kill victims starts workers, reaps
its own child and completes a live transaction before the parent sends
SIGKILL. The parent checks the signal, exercises its own hooks and verifies
that no children remain. These host process tests run outside QEMU.

A thread that calls `pthread_exit` inside a return probe leaves a pending
reference. The test checks that reclamation reports `-EBUSY` in the isolated
child. Normal reclamation runs after callers drain. The contention tests
leave the public requirement to serialize cold operations unchanged.

Run `./fuzz/run.sh` for deterministic parser and relocation coverage.
For coverage-guided testing with a local Clang installation including
compiler-rt, run the following commands. The driver consumes raw byte
slices and exports LLVMFuzzerTestOneInput.

```sh
CLANG=clang-19 ./fuzz/run.sh libfuzzer
target/fuzz/fuzz -runs=5000
```

## Benchmarks

```sh
./benchmarks/run.sh --smoke
./benchmarks/run.sh --all --json > results.json
taskset -c 0 ./benchmarks/run.sh --hot --markdown
./benchmarks/run.sh --mt --control --scale
./benchmarks/run.sh --gum --hot     # optional Linux x86-64 comparison
```

The default runs all four suites as Markdown. Only `--gum` needs the Frida
Gum 17.27.6 devkit. Put it in `benchmarks/vendor/` or let that command fetch
the pinned archive. Record the CPU, affinity and compiler version with results.
Choose an available CPU for single-thread comparisons and leave multiple CPUs
available for scaling. Run cooperative control measurements on native Linux.

After one warmup, each row summarizes 21 rounds using nearest-rank percentiles
of round-average ns/op. Mops/s is 1,000 divided by mean ns/op. Smoke mode
uses three rounds, 1,000 calls per caller and at most 64 sites.

- `--hot` measures 100,000 calls per round through the same indirect call
  path, including the raw baseline and a writable slot for GOT dispatch.
- `--mt` divides elapsed wall time from first start to last finish by total
  calls from 1, 2, 4 or 8 synchronized callers. Thread startup is excluded.
- `--control` times each API call at idle and with one caller during cooperative
  live publication. The largest gap between caller timestamps includes scheduling
  delays. Reclaim starts only after the caller exits.
- `--scale` holds N−1 sites active and times the last attach at N = 1, 64,
  1,024 and 4,096. Lookup uses idempotent enable on that handle. A toggle
  includes detach and enable. RSS growth comes from `/proc/self/smaps_rollup`
  at N active sites relative to the start of that batch.
