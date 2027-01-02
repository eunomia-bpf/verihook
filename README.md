# verihook

[![CI](https://github.com/eunomia-bpf/verihook/actions/workflows/ci.yml/badge.svg)](https://github.com/eunomia-bpf/verihook/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Rust: no_std](https://img.shields.io/badge/rust-no__std-orange.svg)](src)
[![Lean 4: 0 sorry](https://img.shields.io/badge/Lean%204-0%20sorry%20%7C%203%20axioms-brightgreen.svg)](docs/verification.md)

**A zero-dependency `no_std` Rust hooking engine for Linux and macOS, with Lean 4 proofs for the safe core and dispatcher paths.** Formerly `bpftime-inline-hook`.

Instrument x86-64 and AArch64 functions at entry or return, override results, or replace a resolved slot. The Linux hot path uses no heap allocation, locks or background threads. Earlier [benchmarks](#performance) measured about 30 ns per fast callback override. See the [verification scope](docs/verification.md) for the supported instructions and platform obligations.

---

## Quickstart

### Install

For a submodule checkout, point the Rust dependency at the repository root.
The [C header](bindings/c/inline_hook.h), [Python ctypes declarations](bindings/python/verihook.py)
and [Go cgo package](bindings/go) use the same ten native exports. Build the C
library with `cargo build --release -p inline-hook`. Pass its path to Python's
`verihook.load` or add its directory to the Go link and runtime search paths.
Keep native callback pointers and user storage alive through reclaim.

For crates.io, add the runtime to `Cargo.toml` once 0.1.0 is published.

```toml
[dependencies]
verihook = "0.1"
```

For the C SDK, use Homebrew after the tap is updated.

```sh
brew install eunomia-bpf/tap/verihook
```

Alternatively, download the archive for your platform and `SHA256SUMS` from
[Releases](https://github.com/eunomia-bpf/verihook/releases). For example, on x86-64 Linux, verify and run the bundled example.

```sh
sdk=verihook-v0.1.0-x86_64-unknown-linux-gnu
awk -v file="$sdk.tar.gz" '$2 == file' SHA256SUMS | shasum -a 256 -c -
tar -xzf "$sdk.tar.gz"
cd "$sdk"
export PKG_CONFIG_PATH="$PWD/lib/pkgconfig"
cc -std=c11 examples/smoke.c $(pkg-config --cflags --libs verihook) -Wl,-rpath,"$PWD/lib" -o smoke
./smoke
```

The SDK includes the C header, shared and static libraries and a relocatable
`verihook.pc`. See [Releasing](docs/releasing.md) for supported targets and the tag process.

### C11

```c
#include "inline_hook.h"
#include <stdlib.h>

static volatile unsigned hits;

static void on_entry(ih_context *ctx, void *user) {
    (void)ctx;
    (void)user;
    ++hits;
}

int main(void) {
    void **slot = NULL;
    ih_site *site = NULL;
    ih_options opts = { .entry = on_entry, .flags = IH_LIVE | IH_FAST_ABI };

    /* Wrap an eagerly bound GOT slot without modifying target code pages */
    if (ih_got_find("", "abs", &slot) || ih_got_attach(slot, &opts, &site))
        return 1;

    volatile int x = -7;
    int y = abs(x);

    ih_detach(site);
    ih_reclaim_quiescent(site);
    return (y == 7 && hits == 1) ? 0 : 2;
}
```

Build and run the included example (`examples/hooks.c`) on Linux (`x86-64` or `AArch64`, glibc + GCC + Rust 1.98.1):

```sh
cargo build --release -p inline-hook
cc -std=c11 -O2 -fPIE -pie -fno-builtin-abs -Wl,-z,now,-z,relro \
  -Iinclude examples/hooks.c -Ltarget/release -linline_hook \
  -Wl,-rpath,"$PWD/target/release" -o target/inline_demo
./target/inline_demo
```

### Rust (`no_std`)

Depend directly on the [`verihook`](./Cargo.toml) crate (zero external runtime dependencies; callers supply their own panic handler in `no_std` builds — see [embedding guide](docs/bpftime-integration.md)):

```rust
use core::{ffi::c_void, ptr::null_mut};
use verihook::*;

extern "C" fn target() -> u64 { 42 }

unsafe extern "C" fn on_leave(ctx: *mut Context, user: *mut c_void) {
    *user.cast::<u64>() = (*ctx).retval;
}

let mut observed = 0u64;
let mut slot = target as *mut c_void;
let mut site: *mut Site = null_mut();
let opts = Options {
    entry: None, leave: None, replace: None,
    user: (&raw mut observed).cast(),
    flags: IH_LIVE | IH_FAST_ABI,
};
unsafe {
    assert_eq!(ih_got_attach(&raw mut slot, &opts, &raw mut site), 0);
    assert_eq!(ih_set_leave(site, Some(on_leave)), 0);
    let f: extern "C" fn() -> u64 = core::mem::transmute(slot);
    assert_eq!(f(), 42);
    assert_eq!(observed, 42);
    assert_eq!(ih_detach(site), 0);
    assert_eq!(ih_reclaim_quiescent(site), 0);
}
```

<details>
<summary><strong>macOS (Apple Silicon &amp; Intel) and CMake embedding</strong></summary>

#### macOS

Requires Rust 1.98.1 and Xcode Command Line Tools:

```sh
rustup component add llvm-tools-preview
cargo build --locked --release -p inline-hook
./tests/macos.sh arm64 target/release
```

Link `target/release/libinline_hook.dylib` (links only `/usr/lib/libSystem.B.dylib`) or `libinline_hook.a` with `include/inline_hook.h`. On macOS, `ih_got_find` returns `-95`; supply an already resolved, unsigned slot to `ih_got_attach` or `ih_pointer_replace`. With static linkage, isolate targets on separate executable pages outside `__TEXT,__text`. Overlap with critical code or a denied permission change returns `-13`. See [protection and shared resources](docs/verification.md#protection-and-shared-resources).

#### CMake (`add_subdirectory` / `pkg-config`)

```cmake
add_subdirectory(third_party/verihook)
target_link_libraries(my_app PRIVATE inline_hook::static) # or inline_hook::shared
```

```sh
cmake -S . -B target/cmake -DINLINE_HOOK_EXAMPLE=ON \
  -DCMAKE_INSTALL_PREFIX="$HOME/.local" -DCMAKE_INSTALL_LIBDIR=lib
cmake --build target/cmake && ./target/cmake/inline_demo
cmake --install target/cmake
```

For AArch64 cross-builds, pass `-DCMAKE_C_COMPILER=aarch64-linux-gnu-gcc -DINLINE_HOOK_RUST_TARGET=aarch64-unknown-linux-gnu` (requires `FEAT_LSE` / Armv8.1-A atomics).

</details>

---

## Why `verihook`?

| Dimension | `verihook` | Frida Gum | Linux Kernel `uprobe` | Dobby / funchook |
| :--- | :--- | :--- | :--- | :--- |
| **Fast-path Override** | **30.5 ns** (`IH_FAST_ABI`) / **2.1 ns** (`ih_pointer_replace`) | 258.1 ns | N/A (trap-based) | ~20–60 ns (manual) |
| **Entry / Return Hit** | **30–31 ns / 68–70 ns** (Armv9: **25.3 ns**) | 108.8 ns / 177.2 ns | ~1,500–4,000 ns (kernel trap) | ~20–80 ns |
| **Stripped Footprint** | **~20 KiB** (`.so`), 10 C11 symbols | **10.57 MiB** (`.so`) / 87.6 MiB (`.a`) | Kernel-resident | ~100–400 KiB |
| **Runtime Dependencies** | **Zero** (`no_std`, libc / libSystem only, no C++) | GLib, Capstone, libffi, allocator, threads | Root / `CAP_BPF` + kernel | C/C++ runtime, heap |
| **Linux Hot-Path Safety** | **Zero alloc, zero locks, zero syscalls, balanced signals & `fork` under the caller contract, `errno`-preserving** | Heap allocations & internal locks | Kernel context switch | Varies; not signal-safe |
| **Formal Verification** | **Lean 4** (whole-crate control flow, safe Rust values, `0 sorry`, 3 standard axioms, asm byte-synced) | None | None | None |
| **Platforms & Security** | Linux `x86-64`/`AArch64` (PAC/BTI/CET), macOS `arm64`/`x86-64` | Broad OS/arch | Linux only | Multi-OS/arch |

---

## Core Features & Primitives

- **Formally Verified Safe Core (Lean 4)**: All instruction decoding, PC-relative relocation, trampoline layout, ELF64/GOT parsing, near-page planning, return-stack reservation, and lifecycle rules live in `#![forbid(unsafe_code)]` Rust under `src/arch/`, `src/hook/` and `src/runtime/`. The same flat modules supply the Lean extraction. The [verification guide](docs/verification.md) details the iteration bounds, argument checks and return assumptions for synchronization and OS operations. The extraction covers Linux quiescence, slot admission, page allocation and rollback, synthesis retries, return-frame draining and the decision to reserve a leave frame. The audit finds `322/322` extracted functions in theorem statements and reaches all of them through dependencies. The [behavioral review](docs/verification.md#behavioral-specification-review) added or revised 52 specifications for results, rejection conditions and bounds. The proofs use only the three standard axioms, with `0 sorry`, `0 admit`, `0 axiom` and `0 bv_decide`. The x86 decoder rejects LOCK and indirect calls (`FF /2`, `FF /3`) before patching. [Public instruction proofs](docs/verification.md#public-instruction-rules) cover a subset of the relocation language.
- **Production Hot-Path Safety**: Zero heap allocations, zero locks, zero syscalls, zero worker threads, and zero logging on the Linux hit path. Preserves host `errno`, bounds recursive return probes at 22 frames/thread, routes callback-induced reentry cleanly to the original target, and supports async signals and `fork()`.
- **Three ABI Speed Tiers**:
  - `Full` *(default)*: Saves the documented register state (including 2,688-byte `XSAVE` on x86-64 and full NEON/FP state on AArch64) for nonstandard conventions or arbitrary instruction sites.
  - `IH_FAST_ABI`: Saves standard SysV / AAPCS64 integer + FP/SIMD argument/result registers (`XMM0–7`/`XMM0–1` or `Q0–7`/`Q0–3`); callbacks may use SIMD freely.
  - `IH_INT_ONLY`: Pure-integer fast path omitting vector saves (callbacks and callees must leave FP/SIMD untouched).
- **`IH_STACK_FRAME` (eBPF DWARF Stack-Delta Unwinder Mode)**: Optional return-probe mode (`IH_STACK_FRAME = 32`, combinable with `Full`, `IH_FAST_ABI`, or `IH_INT_ONLY` on both x86-64 and AArch64, Linux ELF & Darwin Mach-O) that allocates a standard 16-byte ABI frame with plain `CFA = sp + 16, FP = CFA - 16, RA = CFA - 8` `.eh_frame` metadata — zero `.cfi_signal_frame`, zero `DW_CFA_expression`, and zero `r15`/`x28` carrier dependence — so CFA/FP/RA-only eBPF unwinders traverse nested active return probes without truncating stacks. When `IH_STACK_FRAME` is not explicitly set, `ih_attach` runs the conservative `stack_args::register_only` analyzer on the target prologue and body. It selects `IH_STACK_FRAME` for accepted register-only targets and falls back to the zero-delta TLS-carrier mode for direct `call`/`bl`, potential stack arguments, escaped `SP`/`FP` or an exhausted CFG budget. `AcceptedRun` proves worklist exhaustion on success. For continuing steps without a branch target, `SafeStep` carries interval checks for ordinary x86 memory operands and Arm pair and immediate transfers. [Instruction proofs](docs/verification.md#caller-stack-preservation) cover selected frame sequences. General opcode correspondence remains open.
- **Tiny Embeddable Footprint**: Builds as `.so`, `.a`, `.dylib`, or a `no_std` Rust dependency with zero C++ compiler or runtime requirements, designed as the drop-in userspace hook backend for [bpftime](https://github.com/eunomia-bpf/bpftime/issues/1419) and production profilers.

### Choosing a Hook Primitive

| Primitive | When to Use | Key Constraint |
| :--- | :--- | :--- |
| `ih_attach` + `IH_QUIESCENT` | Target pages are idle during attach/reclaim | Target pages briefly transition `RX → RW → RX` (strict W^X) |
| `ih_attach` + `IH_LIVE \| IH_HOTPATCH` | Short x86-64 entry with caller-owned padding | Five unreachable `90` or `CC` bytes immediately precede one aligned, non-relative, non-terminal two-byte instruction |
| `ih_attach` + `IH_LIVE` | Other threads may actively call the target | Atomic window or single-threaded process (default `bpftime` contract: no RT signal handlers or sibling parking; multi-threaded non-atomic prologues return `-EOPNOTSUPP` in `bpftime`). Standalone Linux also supports [cooperative publication](docs/bpftime-integration.md) with temporary `RWX` on the target page |
| `ih_got_find` + `ih_got_attach` | Observe one module's calls with zero code patching | Requires eager binding (`-z now`) and `IH_LIVE`; entry/override work with x86 CET shadow stacks |
| `ih_pointer_replace` | Direct ABI-compatible replacement with near-zero overhead | Swaps a resolved GOT/data slot atomically; no generic callback dispatch or trampoline |

On x86-64, a five-byte jump after ENDBR64 keeps the landing pad intact.
For shorter entries such as ENDBR64 followed by RET, `IH_QUIESCENT` and
cooperative Linux `IH_LIVE` can patch from byte zero when IBT is inactive.
See the [publication requirements](docs/bpftime-integration.md).

Hotpatching accepts `66 90`, `89 FF`, `8B FF` and other two-byte instructions
that meet the decoder checks. The trampoline copies the instruction and
jumps back to entry + 2. The validator rejects prefixed `POPF`/`POPFQ` and
`STI` because the jump would become the next instruction for single-stepping
or delayed interrupt delivery. Immediate bytes `9D` and `FB` remain valid.

Without a pad, a terminal before five bytes rules out
an inline patch. Planning also rejects decoded jumps, conditional branches
and RIP-relative references back into the stolen bytes. Only a call to the
exact entry can re-enter that window. The scan follows the remaining bytes
of the 32-byte snapshot through the first terminal or until decoding stops.
Callers must still exclude other incoming edges.

During cooperative Linux publication, parked siblings check writer liveness
with `tgkill(pid, tid, 0)` after each futex wait while the event remains
unsignaled and never open `/proc` or file descriptors in the signal handler.
The writer probes private futex waits before installing a handler and checks
the 90 ms deadline immediately before commit. The 65,536 five-millisecond
wait slices give a nominal 327.68 s budget. Early returns can shorten it.
The writer checks for escape after committing. If cleanup or signal-mask
restoration fails after publication, retain the disabled handle returned
with the error for quiescent reclamation.

Inline and GOT hooks share **16,384 retained sites per process**.
`ih_detach` disables callbacks while retaining the slot and mappings.
Use `ih_enable` to reactivate the site or `ih_reclaim_quiescent` to release
it after draining all active and pending executions.

`ih_set_leave(site, cb)` toggles return probes. Each thread can hold 22
pending returns in 592 bytes of TLS. Deeper calls run without a new return
callback.

---

## Security & Trusted Computing Base

[`universal_non_destruction`](docs/verification.md#what-the-top-level-theorem-guarantees) covers each step of a retained-slot trace (connecting extracted Rust decisions to byte containment, saved return links, callback visibility and quiescent reclamation) and conjoins standalone `BoundaryGuarantees` module invariants alongside it. The graph construction checks RC11 and Arm order constraints for linearized observations. Full binary refinement and arbitrary hardware reorderings remain open. Executing CPUs need [synchronization after code changes](docs/verification.md#publication-instruction-fetch-and-nesting).

The control-flow checks distinguish named trait methods and cover protection
before 64-, 32- and 16-bit stores and volatile writes. On Darwin, failed
permission verification requests rollback to RX for text, READ for read-only
GOT slots and RW for fresh code. The OS must carry out the restore.

Linux CI runs C, C++, Rust, Go, Python, Node and OpenJDK across all three ABI modes on x86-64. QEMU AArch64 repeats the C++ unwind checks. Exceptions may leave observed functions. C callbacks must return normally. Darwin CI checks Mach-O text, `__eh_frame`, `__compact_unwind`, TLS, and C++ exception / `longjmp` unwinding across arm64 and Rosetta x86-64.

```text
+-------------------------------------------------------------------+
|  Safe Rust modules (arch, hook and runtime operations)           |
|  - x86-64 & AArch64 decoder, relocator, validator (fail-closed)   |
|  - Near-page planner, private W^X trampoline layout, ELF64/GOT    |
|  - Return-stack reservation, generation & lifecycle state rules   |
|             │  hax / Aeneas extraction (CI diff-checked)          |
|             ▼                                                     |
|  Lean 4 Proofs (322/322 fns referenced, 0 sorry, 3 std axioms)    |
+-------------------------------------------------------------------+
                               │
                               ▼
+-------------------------------------------------------------------+
|  Platform and ABI code (src/sys, 10 C11 exports, no heap)        |
|  - Charon CFG call-order proofs (call dominance, not lock/value)  |
|  - Raw syscalls / Mach VM, cache flush, initial-exec TLS          |
|  - x86_64.S / aarch64.S dispatchers (35 Linux FDE ranges checked) |
+-------------------------------------------------------------------+
|  Irreducible TCB: CPU ISA, OS kernel/loader ABI, libc/libSystem,  |
|  rustc/assembler/linker, Lean extraction, and caller contract     |
+-------------------------------------------------------------------+
```

| Safety Property | Verification / Enforcement | Scope & Boundary |
| :--- | :--- | :--- |
| **Instruction Decoding & Relocation** | Lean 4 proofs + `3,731,063` native ELF instruction lengths matched against `iced-x86` in the local library corpus + `16,075` concrete ISA steps (`x86-64` & `AArch64`) + `6,400` upstream `x86lean`/`LNSym` branch vectors | Unsupported/unsafe forms (`FF /2`, `FF /3`, out-of-range branches) rejected fail-closed before patching |
| **Dispatcher Machine Code** | `tests/checks/check_asm_proof_sync.py` verifies `889` x86-64 bytes and `258` AArch64 words (20 + 15 ELF `.eh_frame` ranges), including TLS-carrier and `IH_STACK_FRAME` return-stub CFI | Darwin Mach-O text, `__eh_frame`, `__compact_unwind` & TLS checked on both ISAs; macOS C++/`longjmp` unwind & Linux syscall-boundary tests in CI |
| **Memory & Rust UB Freedom** | `#![forbid(unsafe_code)]` core, Miri tests on core, `32,775` deterministic fuzz inputs, reproducible offline builds | Assembly/C ABI & OS syscalls sit outside Miri |
| **Concurrency, Signals & Reclaim** | [Interleaved ownership, fork, pinning and conditional recovery proofs](docs/verification.md#interleaved-linux-operations), 170 intraprocedural CFG theorems with exact event allowlists for 887/887 distinct bodies + 16-thread `160,000`-cycle live CMODX & `fork`/signal stress tests | Caller must serialize cold ops and ensure quiescence before `ih_reclaim_quiescent` |
| **Production Code Discipline** | `7,618` production SLOC, `5,362` (`70.39%`) in extraction scope, `unsafe fn <= 35`, `unsafe {} <= 114` (at most 123 inner SLOC), `max FFI CC <= 10`, at most 1 `transmute`, `#![deny(unsafe_op_in_unsafe_fn)]` | Default 100-column formatting without overrides or skips, `-D warnings`. See the [production source budget](docs/verification.md#production-source-budget). |

| Tracked production files | Physical lines | SLOC |
| --- | ---: | ---: |
| Extraction scope (crate root, architecture, hook and runtime Rust) | 6,069 | 5,362 |
| Unsafe boundary (`src/sys/*.rs`) | 2,032 | 1,582 |
| Assembly and macros (`src/arch/*.S`, `src/arch/dispatch.h`) | 667 | 605 |
| Build script (`build.rs`) | 38 | 36 |
| Public header (`bindings/c/inline_hook.h`) | 96 | 33 |
| Total | 8,902 | 7,618 |
| Extraction share | 68.18% | 70.39% |

The audit covers 15,554 declarations and 2,940 named theorems, including
170 CFG theorems over 887 distinct runtime bodies. All 322
extracted functions appear in theorem statements and are reachable from
`universal_non_destruction`.

The [synchronization proofs](docs/verification.md#interleaved-linux-operations)
establish visibility in RC11 and Arm order fragments for observed handoff
graphs whose atomic orderings match the checked `src/sys/` MIR sites.
The graph observations and signal-return contract are assumptions.
Linux quiescence tracks the active round from signal installation through
cleanup, including every accepted invitation. Each retry lowers the signal
ceiling within a 28-attempt budget. Installation errors release the gate
to zero except for `EIO`, which leaves it in retryable `DRAINING`.
Recovery requires a claimable gate and successful cleanup.
An abandoned active gate stays busy in its own process.
The [stack proofs](docs/verification.md#caller-stack-preservation) show that
every byte of the caller window survives each x86-64 or AArch64 step whose
writes satisfy the checked bounds. Register refinement additionally requires
a matching accepted path and value assumptions. Deriving all these conditions
from `register_only` remains open. The aligned Arm STP, MOV, LDP, RET
frame sequence runs under the public LNSym rules and instantiates the
master `.arm` action with synchronized fetch. The Intel return proof
covers both TLS RET 256 and the `IH_STACK_FRAME` jump to `ih_override`
under explicit ABI and memory assumptions. The FX path restores only
the legacy 512-byte state. Native adapters, kernel calls, compilation and linking remain
trusted.

---

## Performance

### x86-64 Latency, Control Plane & Footprint (`verihook` vs. Frida Gum 17.27.6)

Historical measurements before the ordering changes, on Linux (`Intel Core Ultra 9 285K`, pinned CPU 0, 64 hooked sites, median of 5 × 1,000,000 calls; baseline unmodified call: **2.04–2.15 ns**). See [`docs/results.md`](docs/results.md) for exact methodology, earlier rounds, and variance notes.

| Path / Metric | `verihook` (`IH_FAST_ABI`) | `verihook` (`IH_INT_ONLY`) | `verihook` (`Full`) | Frida Gum 17.27.6 | Speedup / Reduction vs. Frida |
| :--- | ---: | ---: | ---: | ---: | :--- |
| **Inline Override** | **30.6 ns** | **31.1 ns** | 103.6–115.0 ns | 258.1 ns | **~8.4× faster** |
| **GOT Override** | **31.1 ns** | **30.5 ns** | 102.6–115.0 ns | 258.1 ns | **~8.5× faster** |
| **Direct Slot (`ih_pointer_replace`)** | — | **2.08 ns** *(+0.05 ns)* | — | 258.1 ns | **~124× faster** |
| **Inline Entry** | **31.1 ns** | **31.4 ns** | 103.4–115.1 ns | 108.8 ns | **~3.5× faster** |
| **GOT Entry** | **30.2 ns** | **31.3 ns** | 103.5–115.7 ns | 108.8 ns | **~3.6× faster** |
| **Inline Return (entry + leave)** | **69.9 ns** | **69.6 ns** | 212.1–234.7 ns | 177.2 ns | **~2.5× faster** |
| **GOT Return (entry + leave)** | **68.3 ns** | **69.0 ns** | 211.9–235.0 ns | 177.2 ns | **~2.6× faster** |
| **Cold Attach (per site)** | — | — | **20.0 µs** | 70.7 µs | **~3.5× faster** |
| **Logical Disable / Restore** | — | — | **42–55 ns** | 3,375–3,831 ns | **~65–85× faster** |
| **Stripped Shared Library (`x86-64`)** | — | — | **~18–25 KiB** | **10.57 MiB** (`.a`: 87.6 MiB) | **~400–600× smaller** |
| **RSS Growth (64 sites)** | — | — | **+576–655 KiB** | **+2.38–2.51 MiB** | **~4× lower RSS growth** |

### Physical Armv9 Cortex-X925 (`AArch64`, Linux 6.17, Hardware PAC/BTI)

On a 20-core Armv9 Cortex-X925 (`paca pacg bti atomics`, pinned CPU 0, 64 sites, baseline **2.14–2.18 ns**):

- **Inline Entry**: **`25.32 ns`** (`IH_INT_ONLY`) / **`25.37 ns`** (`IH_FAST_ABI`) / `56.26 ns` (`Full`); **Direct Slot (`ih_pointer_replace`)**: **`1.80 ns`**; RSS delta **+576–580 KiB**.
- **Native Hardware Verification**: `147/147` AArch64 programs and **`10,113/10,113`** concrete steps matched Lean 4 byte-for-byte without emulation, plus `160,000` live CMODX cycles across 16 physical threads.

### Run the Linux tests and benchmarks

Use `./tests/suite.sh` for the same checks as Linux CI. The format group uses
default rustfmt and bpftime’s [`.clang-format`](.clang-format) with clang-format 18.

```sh
./tests/suite.sh all             # native and cross groups with a timed summary
./tests/suite.sh c native        # shared and static, including chaos and late TLS
./tests/suite.sh chaos aarch64   # portable cases under QEMU
./tests/suite.sh langs           # C, C++, Rust, Go, Python, Node.js, Java JNI
./tests/suite.sh san             # native sanitizers, including benchmark smoke
./tests/suite.sh bench-smoke     # all four suites, JSON, three rounds
./benchmarks/run.sh              # full Markdown report
./benchmarks/run.sh --json       # same measurements in JSON
./benchmarks/run.sh --gum --hot  # optional Frida Gum comparison
```

The [benchmark guide](docs/reproducibility.md#benchmarks) covers CPU affinity,
workloads and output fields. Each row excludes one warmup and summarizes 101
samples by default. Use `--rounds N` to change the count. `--smoke` marks
each row with `smoke=true` and uses three rounds for correctness checks.

| Suite | Sample represented by each percentile |
| --- | --- |
| `--hot` | Round-average ns/call for one caller, including a raw baseline |
| `--mt` | Round wall time divided by total calls across 1, 2, 4 or 8 workers |
| `--scale` | Round-average ns/call across 1, 16, 64 or 256 active sites |
| `--control` | Latency in ns of one attach, detach, enable, set-leave or reclaim operation |

Before timing, each worker and scale site runs eight tagged calls. The harness
checks each invocation's arguments, callback counts, entry-before-leave order
where applicable, and return value. Every timed throughput round checks exact
aggregate callback counts per worker and per site, plus return-value sums.
For live attach, only the successful attempt contributes to latency. JSON and
Markdown report all busy attempts in `busy_retries`, including warmup.

JSON identifies the first three as `round_mean_ns_per_call` and control
as `per_op_ns`. Only control percentiles describe individual operation
latencies. With 101 samples, nearest-rank p99 selects the 100th sorted value
and max selects the 101st. Ties are possible. `ci95_ns` is the approximate
95% confidence interval half-width for the mean, computed as
`1.96 × stdev_ns / √rounds` assuming independent samples.

On native x86-64 Linux, the C suite includes x86 hotpatch and live signal
tests. On native Arm Linux, run `c native` for AArch64 live publication
and real signal delivery. Both native runs exercise preload pipelines,
fork, vfork, exec and forced termination during concurrent hook activity.

On x86-64, `c aarch64` runs cross-built binaries under QEMU user mode.
It covers short entries, including unpadded relocation under IH_QUIESCENT,
atomic live entries, threaded callers, nonlocal returns and loader cycles.
The preload pipeline and process storms require a native kernel. The cross
language group (`langs aarch64`) covers C++ unwinding only.

---

## Repository Layout

```text
verihook/
├── src/                    # no_std Rust crate (verihook)
│   ├── lib.rs              # Flat public modules and runtime exports
│   ├── arch/               # Instruction handling, dispatch assembly and macros
│   ├── hook/               # Patch planning, lifecycle, registry, return stack and ELF/GOT
│   ├── runtime/            # ABI, maps, bounded operations and Linux quiescence
│   └── sys/                # C entrypoints, Rust facade, atomics and OS adapters
├── bindings/               # C (inline-hook cdylib/staticlib, inline_hook.h, exports.map), Go (cgo), Python (ctypes)
├── include/                # C header entrypoint (symlink -> bindings/c/inline_hook.h)
├── verification/           # Lean 4 proofs (Aeneas safe-core value semantics + Charon MIR call-order dominance)
├── tests/                  # Integration & verification harnesses
│   ├── *.rs, linux/        # Cargo Rust unit, property, differential, relocation & live Linux tests
│   ├── c/                  # C/C++/assembly fixtures for Linux and macOS (dylib/static, unwind, GOT, live)
│   ├── checks/             # Python proof-sync, source-budget, axiom, and concrete ISA conformance scripts
│   ├── langs/              # Cross-language unwind & interop matrix (C, C++, libunwind, Rust, Go, Python, Node, JNI)
│   └── *.sh                # Top-level test, ABI, format, reproducibility, macOS, and packaging runners
├── fuzz/                   # Deterministic relocation & validation fuzz harness
├── benchmarks/             # x86-64 / AArch64 latency & Frida Gum comparison benchmarks
├── examples/               # Standalone C11 hook & SDK smoke examples
├── packaging/              # Relocatable SDK & Homebrew formula templates
└── docs/                   # Formal verification scope, benchmarks, integration, reproducibility & release guides
```

---

## Documentation

- [Formal Verification & Proof Scope](docs/verification.md) — Lean 4 theorems, extraction coverage, axiom audit, and explicit TCB boundary
- [Benchmarks & Platform Test Results](docs/results.md) — Full x86-64, Armv9 Cortex-X925, QEMU AArch64, and macOS Apple Silicon / Rosetta data
- [Embedding & `bpftime` Integration Guide](docs/bpftime-integration.md) — Register mapping, recovery handles, `fork`, signals, and `no_std` Rust embedding
- [Reproducible Offline Builds](docs/reproducibility.md) — Byte-identical build verification across targets
- [Releasing](docs/releasing.md) — Supported release targets, crates.io publishing, SDK archives, and Homebrew tap updates
- [Contributing](CONTRIBUTING.md) · [Security Policy](SECURITY.md) · [MIT License](LICENSE)
