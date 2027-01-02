# CLAUDE.md

This file provides repository architecture, safety, and contribution rules inherited verbatim from `eunomia-bpf/bpftime` for working in `eunomia-bpf/verihook`. `AGENTS.md` is a symbolic link to this file.

## Project Overview

`verihook` (`inline-hook`) is a zero-dependency `#![no_std]` in-process inline and GOT hooking library for Linux and macOS on x86-64 and AArch64, with source-bound Rust-to-Lean 4 formal verification. It serves as the default Linux inline-hook backend for `bpftime`.

## Common Development Commands

```sh
# Linux checks (run ./tests/suite.sh all for the full matrix)
./tests/suite.sh format
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo clippy --workspace --release --locked -- -D warnings
./tests/suite.sh unit
./tests/suite.sh c native
./tests/suite.sh langs
./tests/suite.sh sanitize
./tests/suite.sh abi native

# Lean 4 extraction and proof checks (with pinned toolchain)
./verification/extract.sh
git diff --exit-code -- verification
python3 tests/checks/check_proofs.py
(cd verification && lake build && lake build isa-check)
python3 tests/checks/check_asm_proof_sync.py x86_64
python3 tests/checks/check_asm_proof_sync.py aarch64
python3 tests/checks/isa_diff.py
python3 tests/checks/isa_spec.py
```

## `verihook`-Specific Safety and Verification Redlines

In addition to the inherited `bpftime` invariants and `LD_PRELOAD` redlines below, `verihook` enforces these strict repository constraints (recorded with verbatim quotes in [`DECISIONS.md`](DECISIONS.md)):

1. **Zero internal locks, zero `spin_loop`, zero `pthread_atfork`, zero unbounded waits.** Production `src/` must not contain internal mutexes/spinlocks, `core::hint::spin_loop`, libc `pthread_atfork` calls, permanent lock poisoning, or unbounded `EINTR`/procfs/VMA/futex loops. Control-plane serialization uses lock-free atomic state transitions or caller serialization; any bounded wait has an explicit finite cap and fails open cleanly.
2. **Zero `print`/stdio output in production `src/`.** Production library code must never call `print!`, `println!`, `eprint!`, `eprintln!`, `dbg!`, `printf`, `fprintf`, `puts`, `fwrite`, or write to `stdout`/`stderr`.
3. **Default `IH_LIVE` never installs RT signal handlers or parks sibling threads.** Under `bpftime`'s default integration contract, `IH_LIVE` attaches only to atomic prologues or single-threaded processes and returns `-EOPNOTSUPP` on multi-threaded non-atomic prologues unless cooperative quiescing is explicitly opted in.
4. **Compiler-native Rust safety lints and uniform Rust-to-Lean 4 formalization.** Every workspace crate inherits `unsafe_code = "deny"` and `unsafe_op_in_unsafe_fn = "deny"` from `[workspace.lints.rust]` (with `#![forbid(unsafe_code)]` on domain modules and the extraction root, with boundary exceptions confined to `src/sys/`). Every production layer — including FFI, OS adapters, and assembly — must be brought under uniform source-bound Rust-to-Lean 4 unbounded verification.
5. **Default rustfmt and honest line counts.** Never add `rustfmt.toml` / `.rustfmt.toml`, never insert `#[rustfmt::skip]`, and never strip blank lines, useful comments, or tests to game line counts.
   - `tests/` and `benchmarks/` have **no line-count requirements**. `tests/checks/check_lines.py` budgets only production code in `src/`, `bindings/c/inline_hook.h` and `build.rs`.
   - Reduce non-comment production SLOC or keep it flat. Comments, tests and proofs are exempt from reduction targets.
   - CI enforces `unsafe fn <= 35`, `unsafe {} <= 114`, at most 123 SLOC inside those blocks, `max FFI CC <= 10`, at most one `transmute`, a production ceiling of 7,617 SLOC and an extraction share of at least 5,362/7,617. The current audit counts 5,362 of 7,617 SLOC (70.40%), with 35 unsafe signatures, 114 blocks, 123 inner SLOC, maximum complexity 10 and one transmute.
6. **Honest formal verification scope and boundaries.** Reporting proof boundaries never pauses the work under item 4 to shrink `unsafe` and extend formal proofs across all layers. Claims in code comments, docs, PRs, and `DECISIONS.md` must match exactly what Lean 4 checks:
   - Distinguish value proofs in `src/{arch,hook,runtime}/`, bounded iterations over abstract operations, finite-trace invariants and intraprocedural CFG checks. `Flow.Requires` checks call-name dominance only. The Lean audit covers 15,554 declarations and 2,940 named theorems, including 170 CFG theorems. Exact event tables cover 887/887 runtime bodies. Theorem statements reference 322/322 extracted functions, and all 322 are reachable from `universal_non_destruction`. These counts do not establish general correctness. Report the return assumptions in `Sync.lean` and `OsOps.lean`. Linux quiescence and hook operations use extracted Rust with abstract OS calls. The native adapters remain outside value extraction.
   - The x86 hotpatch validator excludes prefixed POPF/POPFQ and STI. Its rejection proofs do not cover hardware trap or interrupt delivery.
   - Never claim `Sync.lean` models multi-threaded OS interleaving, kernel futex wakeups, or wall-clock elapsed time (constant products such as `(FALLBACK_ITERS - YIELD_LIMIT) * CONTROL_SLICE_NS` are budget arithmetic, not elapsed-time theorems).
   - Never add dead tautology checks (such as `ensure!(budget_allows(step, LIMIT))` inside `for step in 0..LIMIT`) to manufacture vacuous `Flow.Requires` theorems, and never present standalone `BoundaryGuarantees` conjuncts or syntactic extraction-reference counts as dynamic trace proofs.
   - Document fork/address-space boundaries explicitly: `BoundedMutex` holds `DIRTY` across the full `attach`/`toggle` `change()` transaction until `MutexGuard::drop()` so a concurrent POSIX `fork()` fails closed, while `CLONE_VM` without `CLONE_THREAD` (foreign PID sharing the same address space) remains outside the caller contract alongside `noForeignExecutor`.

## Host-process safety invariants

Code loaded into a third-party process through `LD_PRELOAD`, runtime
injection, or a breakpoint/trap is a guest of that process. The host process
must keep running with its own semantics whenever bpftime itself fails. Every
invariant below is a review requirement: a change that weakens one must update
the tracking entry and the regression coverage in the same pull request.

1. **Never terminate the host.** No bpftime initialization, configuration,
   allocation, attach, or execution path may call `exit`, `_exit`, `abort`,
   `terminate`, or otherwise end the host because of an internal error.
   Return or record the error and disable only the affected bpftime
   operation. No C++ exception may cross an exported C or interposition
   boundary: under the 2026-12-18 zero-exception redline (#1281,
   `-fno-exceptions`) errors return explicit error codes, and the only
   residual `catch` blocks are temporary narrow guards around legacy Boost
   allocation calls that fail open until `boost::interprocess` is removed.
   Tracked residual sites are
   collected under issue #605. The text-segment transformer's `exit(1)`
   sites were removed in #761, which now returns the failure and leaves the
   untransformed segment running. Every `bpftime_shm` construction seeds
   the process-local `local_runtime_config` from the environment, so
   `get_runtime_config()` never dereferences an empty `std::optional` when
   no shared config exists.
2. **Fail open to the host operation.** When an interposed call, shim, or
   attach cannot be serviced, fall back to the original libc/syscall
   behavior (or skip the affected probe) instead of failing the host call.
3. **Leave host standard streams untouched.** Do not write to, close,
   redirect, or flush the host's stdin, stdout, or stderr unless the user
   explicitly selected console output (`BPFTIME_LOG_OUTPUT=console`). Route
   diagnostics and `bpf_trace_printk` through the configured bpftime sink;
   a sink setup failure falls back to a silent sink. A residual
   initialization-logging path is tracked under issue #692. When stdout is
   redirected and CI ends the process with an uncatchable `SIGKILL` timeout,
   fully-buffered output printed only after the run loop is lost; examples
   must emit their required contract output inside the loop and flush it
   (as in #799).
4. **Preserve host signal disposition.** Never replace a host signal handler
   without chaining to it or restoring the previous disposition. Trap/SIGTRAP
   handlers forward signals that do not originate from our breakpoints.
   Process-wide SIGSEGV handling for protected memory copies is opt-in,
   scoped to the protected-copy window, and rethrows faults that occur
   outside the window to the previous disposition.
5. **Fault-safe host memory access.** Helpers that dereference host pointers
   (`bpf_probe_read*`, `bpf_probe_write_user`, stack unwinding) must never
   dereference an unchecked pointer. A safe backend (`process_vm_readv`/
   `process_vm_writev`, a scoped signal-recovery backend, or a bounded stack
   snapshot) must be selected at build time; the bare-`memcpy` backend is an
   explicit, named opt-in for controlled benchmarks, never a silent default.
   Faults are reported as `-EFAULT`, never as a host crash. See the
   "Host memory access safety" section of `runtime/README.md`.
6. **Validate attach inputs against mapped extents.** Resolved hook
   addresses must be bounds-checked against the target module's mapped
   ranges before a trampoline is installed; malformed attach specs are
   rejected through the normal failure path. Tracked under issue #716.
7. **Admission of untrusted programs.** eBPF programs are externally
   supplied code. Where a verifier or helper whitelist exists, programs
   that fail it are rejected at load/link time; a rejected helper is never
   replaced with a silent no-op (load-time rejection of unregistered helper
   calls is implemented in #705). JIT compilation required for
   signal-context execution finishes before a probe is armed. The verifier
   is currently opt-in (`ENABLE_EBPF_VERIFIER`, default OFF); when built,
   it checks tracepoint, socket-filter and `BPF_PROG_TYPE_KPROBE` loads
   (libbpf kprobe, uprobe, USDT and GPU probes). Deployments built without
   it must treat probes as trusted (issue #699).
8. **Restore global host state and release resources.** CPU affinity,
   signal masks, page permissions, and dynamic linker state touched by
   bpftime are restored on every exit path. Neither `agent` nor `syscall-server` unlinks `/dev/shm/<name>` on exit,
   and `runtime/` creates no `/tmp/bpftime-shm-*.lock` or other non-SHM
   files; SHM is reset at the next idle `open_server_shm` startup or removed
   explicitly via `bpftime remove` (supersedes #701, #597, #639, #935, #1950;
   see `DECISIONS.md`, 2026-12-25). A forked child must stay inert until `execve`: stale
   Frida/shared-memory state in a single-threaded child can crash after a
   multi-threaded fork; the fork-guard behavior is covered by the bpftrace
   TRACE/INFO matrix in #802.
9. **Regression coverage is part of the invariant.** Each invariant needs
   a test that fails when it is violated: host exit status and default
   stdio silence under shm exhaustion, bad-pointer survival for every
   probe-read backend, signal chaining, attach bounds, and admission
   rejection. CI must observe the instrumented victim's real exit code;
   a victim segfault is a hard failure, never a retried flake
   (issue #743).

## `LD_PRELOAD` Production Safety Redlines

The agent is injected into arbitrary host processes, including short-lived
child utilities (`sh`, `sed`, `grep`, `awk`, `date`, `gcc`, `nvcc`) that
inherit `LD_PRELOAD`. These redlines extend the host-process safety
invariants above with hot-path and injection constraints; a change that
weakens one must update its tracking entry and regression coverage in the
same pull request.

1. **Zero-allocation early process admission.** Agent constructors must
   support a fast, zero-allocation early exit before touching shared memory,
   the logger, or Frida, so inherited injection never slows or breaks
   unrelated child utilities.
2. **Hot-path "Four Zeros", zero exceptions (`-fno-exceptions`), `runtime/` `std::` allowlist (zero heap containers), zero lock poisoning, zero internal `errno` mutation, minimal code.** Across `runtime/` and `attach/`: (a) zero C++ exceptions (`throw`, `<stdexcept>`, `try/catch` for error handling — return explicit error codes, use `std::get_if` instead of bare `std::get`, #1281, to be enforced via `-fno-exceptions` in #1315); (b) flat preallocated storage mapped once at setup — zero runtime dynamic allocation/deallocation, zero `std::` container data structures (`std::unordered_map`, `std::map`, `std::set`, `std::list`, `std::deque`, `std::vector`, heap `std::string`, `std::shared_ptr`, or `static` heap containers with `__cxa_atexit` destructors) in `runtime/`, and zero dynamic Boost `segment_manager` allocations (actively replace `boost::interprocess`, #1280); non-allocating, trivially destructible `std::` value/view primitives (`std::array`, `std::span`, `std::string_view`, lock-free `std::atomic`, trivial `std::optional`/`std::variant`, `<charconv>`) are allowed and preferred over raw C arrays and raw `(ptr, len)` pointers, using explicit bounds checks with `[]`, `has_value()`/`*opt`, and `std::get_if` (avoid `.at()`, `.value()`, and throwing `std::get`, tracking #1315); (c) prefer lock-free atomics and process/thread-local tables (#1282), zero non-robust cross-process locks, zero ad-hoc `std::mutex` in `runtime/`, and zero lock poisoning; (d) **zero unapproved active syscalls** (`write`,
   `read`, `socket`, `connect`, `sendmsg`, `recvmsg`, `open`, `mmap`,
   `eventfd`, etc.), **zero internal `errno` writes**, and **zero host `errno` save/restore wrappers** (`saved_errno`, `errno_guard`, `host_errno_guard`) across `runtime/` and `attach/` — return negative error codes directly instead of mutating `errno`, do not save and restore host `errno` at injection/helper/trampoline/syscall-server paths (sole exception: `syscall_trace_attach_impl::dispatch_syscall()` restores it once around its callbacks, #1407), and convert `-rc` to `errno = -rc; return -1` solely at the outermost `syscall-server/` POSIX emulation edge (both to avoid latency/blocking
   and to prevent `syscall_trace`/seccomp recursion or sandbox traps). Keep `runtime/` code as small as possible. Only
   maintainer-approved exemptions recorded in `DECISIONS.md` are permitted
   (contended/`EOWNERDEAD` `PTHREAD_MUTEX_ROBUST` `futex`; `process_vm_readv`
   for probe reads in the default build (`ENABLE_PROBE_READ_CHECK`), once per
   miss of the configured per-event read-ahead window and once per read outside
   an event; `process_vm_writev` once per `bpf_probe_write_user`
   (`ENABLE_PROBE_WRITE_CHECK`); one-time
   cold TLS/`.bss` identity initialization, and userspace vDSO
   `clock_gettime`). Prefer preallocated fixed-size lock-free atomics (L0, e.g.
   fixed atomic PID arrays, `epoch_state` atomic session counter, `ARRAY`, `PERCPU_ARRAY`,
   `PERF_EVENT_ARRAY`, `BLOOM_FILTER`, and lock-free `HASH` / `PERCPU_HASH`
   lookups; per-CPU maps and primary hash/array/bloom maps must never use a
   global `map_lock`). Host cross-process SHM locks use the Rust boundary
   proposed in `DECISIONS.md` for #1589. Only `runtime/src/sys/lock.rs` calls
   `pthread_mutex_*` and handles robust owner recovery on Linux.
   `runtime/src/shm/lock.rs` owns timed and bounded trylock dispatch.
   Native callers use the generated C ABI. Do not add parallel host lock
   wrappers, pthread or custom spinlocks,
   or Boost interprocess mutexes. GPU/PTX device spinlocks are out of scope.
   Adding any new lock, new lock callsite, or changing any existing lock in the
   L0–L3 inventory requires recording the explicit reason in `DECISIONS.md` and
   obtaining prior maintainer approval. On Linux, all SHM mutexes, including
   `map_lock`, recover without poisoning. Preallocate shared structures and
   keep updates crash-safe even when the writer dies mid-operation.
3. **No hijacking host global resources in constructors.** Never clobber
   host signal handlers (e.g. `SIGUSR1`); do not spawn unsolicited background
   threads under `LD_PRELOAD`; avoid reentrant `malloc`.
4. **`fork()`/`exec()` safety.** All internal fds (shared memory, eventfd,
   sockets) set `O_CLOEXEC`/`SOCK_CLOEXEC`; process-local locks
   (`ctx_mutex`, `detach_mutex`, logger) must not deadlock the child after a
   multi-threaded `fork()`.
5. **Static TLS reentrancy guard.** Uprobe/hook entrypoints use static
   (`initial-exec`) TLS recursion guards — no dynamic TLS allocation — to
   block hook->libc->hook recursion and signal-handler reentrancy.
6. **Strict glibc baseline and hidden visibility.** Keep injected `.so`
   binaries on a low glibc baseline (e.g. 2.17) and hide internal
   C++/Boost/spdlog/Frida symbols (`-fvisibility=hidden`) so they never
   collide with host CUDA/PyTorch/LLVM symbols.
7. **Silent stdout/stderr by default.** Never emit `[info]` logs to the
   target process stdout/stderr by default; it breaks `$(cmd)`
   command-substitution pipelines.
8. **Fail open, zero blocking.** On unavailable shared memory, a full
   ringbuf, or an `ENOTRECOVERABLE` mutex, degrade cleanly and skip tracing:
   never block indefinitely, never `abort()`, never alter the host exit
   status. Constructor/`__libc_start_main`/`SHM_OPEN_ONLY` init paths must
   never use `sleep`/`usleep`/`nanosleep`/`sleep_for` polling retries,
   unbounded `flock(LOCK_EX)`, or untimed IPC socket waits (`SO_SNDTIMEO` /
   `SO_RCVTIMEO` + `MSG_NOSIGNAL` are mandatory); use non-blocking acquisition
   and move startup ordering into the external CLI/orchestrator.

## Maintainer decisions

Design and process questions the maintainers have settled are recorded in
[`DECISIONS.md`](DECISIONS.md), newest first, each with its date, its pull
requests and the maintainer's words verbatim. **Read it before starting a
change.** Authors and reviewers check every pull request against it. A pull
request that reverses an entry is a design problem until a maintainer decides
again, and that new decision is added to `DECISIONS.md` before or in the change
that relies on it.
Against that record, every `DECISIONS.md` entry MUST quote the human author or
maintainer verbatim in a `>` blockquote IMMEDIATELY FIRST after its
`- **YYYY-MM-DD: ...**` title line and before any technical summary or
follow-up bullets; AI summaries, paraphrases, or automated closing comments
are not valid quotes. This is enforced by
`.github/scripts/check_pr_template.py --decisions DECISIONS.md`.

## Single-Purpose PRs, Minimal Change, Anti-Over-Engineering & Anti-Over-Testing

- **Requirement source and mechanisms up front.** Every pull request must open
  with `## Requirement Source (Verbatim Human Quote)` as its first section,
  quoting the human author/maintainer verbatim in a `>` blockquote (or citing
  concrete autonomous bug-fix evidence for zero-scope-expansion crash/race/CI
  fixes), and must include a `## Mechanisms & Simplicity` section. A verbatim
  human quote does not require a public issue or comment link and may be
  phrased as a question; do not block review solely on quote provenance or
  phrasing. Ship zero unnecessary caches or copies, add no unit tests purely
  for config/flag/env defaults or parsing, and keep cleanup/removal PRs
  net-negative lines with zero tombstone tests.
- **One PR, one thing (strictly no `and` bundling).** Every pull request must
  solve one independent root cause or deliver one cohesive capability (together
  with its own regression coverage and corresponding documentation). Never
  bundle two orthogonal changes that can be built, tested, merged, and reverted
  independently into a single PR (for example, combining a dependency update
  with runtime behavior changes, mixing two distinct bug fixes or refactors, or
  coupling a runtime/attach fix with unrelated CI workflow expansion). If a PR
  title needs `and` to join separate topics or its diff spans independent
  subsystems, split it immediately into separate atomic PRs against `master`.
- Make the smallest change that satisfies the task. Prefer deleting dead or
  duplicated code over adding new code.
- Do not modify files unrelated to the change. A refactor that moves a module
  must touch only that module, its build target, and the docs describing it;
  leave neighboring modules, formatting, and unrelated call sites untouched.
- Do not duplicate state or helpers that already exist in another layer. In
  particular, never keep a second fd/mmap ledger outside `syscall-server`.
- Before introducing a structure, enum, or register-layout type, check for an
  existing shared definition and reuse it instead of declaring a parallel one.

- Target single-purpose diffs of roughly 50-100 lines of production code where
  feasible. If a fix genuinely needs a larger diff, state the reason and the
  minimal scope in the pull request description.
- Do not introduce speculative abstractions, configuration or environment
  variable matrices, new shared-memory data structures, or new shared libraries
  (`.so`) unless a reproduced problem strictly requires them. Every new
  component must trace to a concrete failure mode or requirement. In
  particular:
  - **No speculative symmetric teardown/GC or hypothetical edge-case queues**
    when only forward/lazy attachment or insertion is needed and no real
    production caller exercises runtime removal or duplicate-target queuing;
  - **No test-only control-plane/IPC backdoors** (never add IPC commands,
    sockets, flags, or production overloads that stay off or uncalled in
    production solely to drive unit tests);
  - **No parallel rewrites of already-idempotent paths** (check whether the
    existing initializer/lookup already skips instantiated entries before
    writing a new `reconcile_*` or `refresh_*` state machine).
- Do not over-test, **do not add a new test file when an existing one covers
  the module**, and **forbid unnecessary mock tests**. When modifying existing
  production code, fold new test cases into the existing test file covering
  that module (for example
  `tools/cli/test_cli.cpp`, `syscall-server/test/test_*.cpp`, or
  `bpftime-verifier/test/simple.cpp`) rather than creating new standalone
  Python scripts or single-case `.cpp` test files; only create a new test file
  when strictly required or when introducing a new production code file. Add
  concise, high-signal regression tests that exercise the real `bpftime` binaries,
  shared-memory maps/handlers, attach paths, and target programs directly. Never
  write fake CLI/script stubs, slice production scripts with `sed`/`awk`, assert
  on source text via regexes in place of execution, or build mock harnesses
  where the real component can run; reserve fault injection strictly for crash
  or kernel conditions (such as `fork` + `SIGKILL`/`SIGSEGV` mid-lock) that
  cannot be reproduced deterministically otherwise. Do not re-test wiring,
  incidental defaults, or behavior that already has coverage.
- **Prefer upstream suites over large hand-written tests for general BPF
  behavior.** Delegate general BPF ISA, verifier, map and helper semantics, and
  baseline performance to the upstream Linux kernel
  `tools/testing/selftests/bpf` suites, `bpf_conformance`, unmodified
  `bcc`/`libbpf-tools`, and `microsoft/bpf_performance` (tracking #1216),
  instead of re-encoding them in large self-written Catch2 suites. Keep
  self-written Catch2 tests in `syscall-server/test/` strictly to
  `bpftime`-specific userspace boundaries the kernel suites cannot cover —
  shared-memory layout and crash recovery, `LD_PRELOAD` zero-allocation
  hot-path redlines, dead-owner recovery, cross-process races, and Frida/trap
  attach mechanics — and keep each one short and lean.
- **Start implementing directly; merging a new mechanism requires maintainer agreement.**
  Do not ask or block before writing code — once a direction is given, start
  implementing and submit changes directly as pull requests (an issue is not a
  prerequisite). For a new lock or synchronization primitive, a new
  shared-memory layout or attach path, a new thread, constructor, environment
  variable or protocol, describe the design and open questions in the pull
  request; merging a new mechanism still requires maintainer agreement (a
  maintainer's pull-request or issue comment is sufficient).
- **Alternative designs in reviews are options.** A review that suggests a
  different design writes it as an option for the maintainers to choose, not
  as a fix the author must make. Until a maintainer chooses it, it does not
  block the pull request, and once chosen it is recorded in `DECISIONS.md`.
- **Anti-ratchet simplicity gate.** Never add a persistent cache, hash table,
  or cross-call state machine unless a measured end-to-end bottleneck proves a
  stateless fix is too slow. If review finds edge cases in a cache or state
  machine added in the same pull request, delete the cache and fall back to the
  stateless implementation instead of extending it with more flags, arrays, or
  edge-case tests.
- **Test leanliness gate.** Never copy-paste more than 30 lines of test
  harness boilerplate between test cases; extract one shared helper in the
  existing test file, and keep the test diff proportional to the production
  diff.

Before opening or updating a pull request, self-review against this checklist:

1. Does this PR do strictly one thing (no independent changes bundled with
   `and` across unrelated files or subsystems)?
2. Is there any over-engineering (speculative abstractions, unused config knobs,
   unrelated refactors)?
3. Is there any over-testing or any unnecessary mock test (fake stubs, script slicing, source-regex checks, or mock scaffolding in place of real execution)?
4. Can more than half of the diff be cut while still fixing the root cause?
5. Are any new shared libraries or cross-process state strictly necessary?
6. Does it reverse an entry in `DECISIONS.md`, or attempt to merge a new
   mechanism without maintainer agreement?
7. Does the PR open with `## Requirement Source (Verbatim Human Quote)`
   quoting the human author/maintainer verbatim (or concrete autonomous
   bug-fix evidence) and include `## Mechanisms & Simplicity`, with no
   config/default-only unit tests and net-negative, zero-tombstone cleanup
   diffs?
