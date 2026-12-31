# CLAUDE.md

This file provides repository architecture, safety, and contribution rules inherited verbatim from `eunomia-bpf/bpftime` for working in `eunomia-bpf/verihook`. `AGENTS.md` is a symbolic link to this file.

## Project Overview

`verihook` (`inline-hook`) is a zero-dependency `#![no_std]` in-process inline and GOT hooking library for Linux and macOS on x86-64 and AArch64, with source-bound Rust-to-Lean 4 formal verification. It serves as the default Linux inline-hook backend for `bpftime`.

## Common Development Commands

```sh
# Format, AST style, and policy checks
./tests/check_format.sh
cargo fmt --all -- --check
rustfmt --edition 2021 --check fuzz/input.rs
python3 .github/scripts/check_rust_style.py --self-test
python3 .github/scripts/check_rust_style.py
python3 tests/checks/check_lines.py
python3 tests/checks/check_proofs.py
python3 .github/scripts/check_pr_template.py --decisions DECISIONS.md

# Build, lint, and test (Linux x86-64)
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo clippy --workspace --release --locked -- -D warnings
cargo test --workspace -- --nocapture
./tests/run.sh
./tests/artifacts.sh
./tests/check_abi.sh
./tests/repro.sh

# Lean 4 extraction and proof checks (with pinned toolchain)
./verification/extract.sh
git diff --exit-code -- verification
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
4. **Compiler-native Rust safety lints and uniform Rust-to-Lean 4 formalization.** Every workspace crate inherits `unsafe_code = "deny"` and `unsafe_op_in_unsafe_fn = "deny"` from `[workspace.lints.rust]` (with `#![forbid(unsafe_code)]` on `src/engine/mod.rs` and narrow boundary exceptions only where OS/ABI/assembly requires them). Every production layer — including FFI, OS adapters, and assembly — must be brought under uniform source-bound Rust-to-Lean 4 unbounded verification.
5. **Default rustfmt and honest line counts.** Never add `rustfmt.toml` / `.rustfmt.toml`, never insert `#[rustfmt::skip]`, and never strip blank lines, useful comments, or tests to game line counts.
   - Reduce non-comment production SLOC or keep it flat. Comments, tests and proofs are exempt from reduction targets.
   - CI enforces `unsafe fn <= 48`, `unsafe {} <= 155`, at most 166 SLOC inside those blocks, `max FFI CC <= 15` and a safe-core share of at least 57% of production SLOC.
6. **Honest formal verification scope and boundaries.** Reporting proof boundaries never pauses the work under item 4 to shrink `unsafe` and extend formal proofs across all layers. Claims in code comments, docs, PRs, and `DECISIONS.md` must match exactly what Lean 4 checks:
   - Distinguish extracted single-step pure decision specs (`src/engine/`), explicit finite-trace state-machine invariants, and intraprocedural CFG checks (`Flow.Requires` checks call-name dominance only — it does not verify operand/dataflow binding or loop termination; concrete loop bounds in `src/sync.rs` and OS adapters come from finite Rust `0..CONST` ranges and CI's `loop {` ban).
   - Never claim `Sync.lean` models multi-threaded OS interleaving, kernel futex wakeups, or wall-clock elapsed time (constant products such as `(FALLBACK_ITERS - YIELD_LIMIT) * CONTROL_SLICE_NS` are budget arithmetic, not elapsed-time theorems).
   - Never add dead tautology checks (such as `ensure!(budget_allows(step, LIMIT))` inside `for step in 0..LIMIT`) to manufacture vacuous `Flow.Requires` theorems, and never present standalone `BoundaryGuarantees` conjuncts or syntactic extraction-reference counts as dynamic trace proofs.
   - Document fork/address-space boundaries explicitly: `BoundedMutex` holds `DIRTY` across the full `attach`/`toggle` `change()` transaction until `MutexGuard::drop()` so a concurrent POSIX `fork()` fails closed, while `CLONE_VM` without `CLONE_THREAD` (foreign PID sharing the same address space) remains outside the caller contract alongside `noForeignExecutor`.

## Host-process safety invariants

Code loaded into a third-party process through `LD_PRELOAD`, runtime
injection, or in-process hooking is a guest of that process. The host process
must keep running with its own semantics whenever `verihook` itself fails. Every
invariant below is a review requirement (inherited from `eunomia-bpf/bpftime`):
a change that weakens one must update the tracking entry and the regression
coverage in the same pull request.

1. **Never terminate the host.** No initialization, configuration, allocation,
   attach, toggle, dispatch, or reclaim path may call `exit`, `_exit`, `abort`,
   `terminate`, or panic because of an internal error. Return an explicit
   negative error code and leave the target function untouched. Production
   artifacts link with `panic = "abort"` and reject any remaining reference to
   `ih_unreachable_panic` in `tests/artifacts.sh`.
2. **Fail open to the host operation.** When an attach, toggle, permission
   change, or quiescence attempt cannot be completed safely, leave the original
   target code intact (or restore the prior mapping permissions) and return a
   negative error code instead of corrupting host execution.
3. **Leave host standard streams untouched.** Do not write to, close, redirect,
   or flush the host's stdin, stdout, or stderr. Production library code must
   emit zero diagnostic output (`tests/checks/check_lines.py` and
   `tests/artifacts.sh` forbid stdio symbols in production sources and
   artifacts).
4. **Preserve host signal disposition.** Never replace a host signal handler
   without restoring the previous disposition, and never clobber a handler the
   host installed concurrently. Under default `IH_LIVE`, do not install
   real-time signal handlers or park sibling threads unless cooperative
   quiescing is explicitly opted in.
5. **Fault-safe host memory access and self-interference prevention.** Never
   dereference unchecked pointers or drop execute permission on pages
   overlapping active patcher code or required Darwin dyld stubs. Validate page
   bounds, mapping extents, and self-disjointness before any `mprotect` or
   `mach_vm_protect` transition.
6. **Validate attach inputs against mapped extents and decoded instructions.**
   Verify target alignment, mapped extents, executable permissions, instruction
   boundaries, and branch relocation range before mutating target bytes; reject
   malformed or unsupported prologues fail-closed.
7. **Admission of safe hook configurations.** Reject unsupported or out-of-range
   flags, overlapping hooks, invalid slots, and unsafe instruction forms before
   arming a site. All trampoline synthesis and cache invalidation complete
   before a patch is published.
8. **Restore global host state and release resources.** Signal masks, signal
   dispositions, and page permissions touched during patching are restored on
   every exit path. Every `/proc` descriptor uses `O_CLOEXEC` and is closed on
   all paths. A forked child inherits no poisoned or deadlocked control lock and
   recovers or fails closed cleanly without hanging.
9. **Regression coverage is part of the invariant.** Each invariant needs a
   real regression test that fails when violated (negative security inputs,
   failed permission transitions and rollbacks, live concurrent patching,
   `fork()`/signal stress, ABI/artifact/TLS verification, and sanitizer runs).
   CI must observe real process exit codes; a host crash is a hard failure,
   never a retried flake.

## `LD_PRELOAD` Production Safety Redlines

`verihook` is embedded inside agents injected into arbitrary host processes,
including short-lived child utilities (`sh`, `sed`, `grep`, `awk`, `date`, `gcc`,
`nvcc`) that inherit `LD_PRELOAD`. These redlines extend the host-process
safety invariants above with hot-path and injection constraints; a change that
weakens one must update its tracking entry and regression coverage in the same
pull request.

1. **Zero-allocation early path and `#![no_std]` library core.** Production
   library code links with zero `alloc`, zero libc heap allocation (`malloc`,
   `calloc`, `realloc`, `free`), and zero `__cxa_atexit` static destructors.
2. **Hot-path "Four Zeros", zero panics, zero lock poisoning, zero internal
   `errno` mutation, minimal code.** Across production `src/` and `bindings/`:
   (a) zero panics/aborts or exceptions across the C ABI boundary — return
   explicit negative error codes directly;
   (b) zero libc heap allocation and zero dynamic containers — use static
   preallocated tables and page-mapped trampolines only;
   (c) zero unbounded locks, zero `spin_loop`, zero permanent lock poisoning,
   and strict confinement of all atomic/lock primitives to `src/sys/atomic.rs`
   (or `src/sync.rs` prior to layout unification);
   (d) **zero unapproved active syscalls**, **zero internal `errno` writes**,
   and **zero host `errno` save/restore wrappers** — issue raw syscalls directly
   on Linux and return negative error codes without referencing
   `__errno_location` (enforced by `tests/artifacts.sh` and exact Lean 4
   `RuntimeOrder` event allowlists). Keep production code minimal and flat or
   net-negative in SLOC.
3. **No hijacking host global resources in constructors.** Never install
   unsolicited library constructors that touch host signals, spawn background
   threads, or call reentrant `malloc`.
4. **`fork()`/`exec()` safety.** All internal file descriptors set `O_CLOEXEC`;
   never call libc `pthread_atfork`; control-plane serialization and quiescence
   gates never deadlock or permanently poison a forked child.
5. **Static TLS reentrancy guard.** Dispatcher entrypoints use static
   (`initial-exec` / Mach-O TLV) TLS storage bounded to `<= 600` bytes
   (currently `592` bytes, verified by `tests/artifacts.sh` and
   `tests/checks/check_asm_proof_sync.py`) with zero `__tls_get_addr` calls,
   preventing hook-to-libc-to-hook recursion and signal-handler reentrancy.
6. **Strict glibc baseline and hidden visibility.** Keep `libinline_hook.so` on
   a minimal `DT_NEEDED` set (`ld-linux` + `libc.so.6` only, no `libgcc_s.so.1`),
   strict glibc symbol versions (`GLIBC_2.2.5`/`2.14` on x86-64, `GLIBC_2.17` on
   AArch64), and an explicit 10-symbol `bindings/c/exports.map` allowlist with
   all internal symbols hidden.
7. **Silent stdout/stderr by default.** Never emit logs or diagnostics to host
   stdout/stderr; it breaks `$(cmd)` command-substitution pipelines.
8. **Fail open, zero blocking.** Never block indefinitely on contended locks,
   `futex` waits, or `/proc` reads; every wait has an explicit finite bound and
   degrades cleanly with `-EBUSY` / `-EOPNOTSUPP` without altering host exit
   status.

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
follow-up bullets; summaries, paraphrases, or automated closing comments are
not valid quotes. This is enforced by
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
  independently into a single PR. If a PR title needs `and` to join separate
  topics or its diff spans independent subsystems, split it immediately into
  separate atomic PRs against `main`.
- Make the smallest change that satisfies the task. Prefer deleting dead or
  duplicated code over adding new code.
- Do not modify files unrelated to the change. A refactor that moves a module
  must touch only that module, its build target, and the docs describing it;
  leave neighboring modules, formatting, and unrelated call sites untouched.
- Do not duplicate state, helpers, or cross-crate files; share Rust code across
  crates only through Cargo dependencies, never relative `#[path = "../..."]`
  or `include!("../...")` across package boundaries (enforced by CI).
- Before introducing a structure, enum, or ABI type, check for an existing
  shared definition and reuse it instead of declaring a parallel one.
- Target single-purpose diffs of roughly 50-100 lines of production code where
  feasible. If a fix genuinely needs a larger diff, state the reason and the
  minimal scope in the pull request description.
- Do not introduce speculative abstractions, configuration or environment
  variable matrices, new shared libraries (`.so`), speculative teardown/GC
  state machines, test-only control-plane backdoors, or parallel rewrites of
  already-idempotent paths unless a reproduced problem strictly requires them.
- Do not over-test, **do not add a new test file when an existing one covers
  the module**, and **forbid unnecessary mock tests**. Fold new cases into the
  existing test file covering that module and exercise the real library,
  trampolines, ABI, and target binaries directly; reserve fault injection
  strictly for crash or OS conditions that cannot be reproduced deterministically
  otherwise.
- **Start implementing directly; merging a new mechanism requires maintainer
  agreement.** Once a direction is given, start implementing and submit changes
  directly as pull requests (an issue is not a prerequisite). Describe any new
  mechanism clearly in the pull request; merging a new mechanism still requires
  maintainer agreement.
- **Alternative designs in reviews are options.** A review that suggests a
  different design writes it as an option for the maintainers to choose, not as
  a fix the author must make. Until a maintainer chooses it, it does not block
  the pull request, and once chosen it is recorded in `DECISIONS.md`.
- **Anti-ratchet simplicity gate.** Never add a persistent cache, hash table, or
  cross-call state machine unless a measured end-to-end bottleneck proves a
  stateless fix is too slow.
- **Test leanliness gate.** Never copy-paste more than 30 lines of test harness
  boilerplate between test cases; extract one shared helper in the existing
  test file, and keep the test diff proportional to the production diff.

Before opening or updating a pull request, self-review against this checklist:

1. Does this PR do strictly one thing (no independent changes bundled with
   `and` across unrelated files or subsystems)?
2. Is there any over-engineering (speculative abstractions, unused config knobs,
   unrelated refactors)?
3. Is there any over-testing or any unnecessary mock test (fake stubs, script
   slicing, source-regex checks, or mock scaffolding in place of real
   execution)?
4. Can more than half of the diff be cut while still fixing the root cause?
5. Are any new shared libraries or global state strictly necessary?
6. Does it reverse an entry in `DECISIONS.md`, or attempt to merge a new
   mechanism without maintainer agreement?
7. Does the PR open with `## Requirement Source (Verbatim Human Quote)`
   quoting the human author/maintainer verbatim (or concrete autonomous
   bug-fix evidence) and include `## Mechanisms & Simplicity`, with no
   config/default-only unit tests and net-negative, zero-tombstone cleanup
   diffs?
