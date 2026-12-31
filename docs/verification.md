# Verification scope

Lean 4.36 checks both instruction sets and two complementary extractions.

* [Runtime](../verification/InlineHookCore/Runtime.lean) contains Charon control
  flow for the entire Rust library on Linux and macOS, x86-64 and AArch64.
  All 25 Rust source files contribute. Each of the 861 distinct bodies carries
  a kernel-checked proof that its entry exists and all successor indices are
  in bounds. Identical bodies share a definition across targets.
  [Flow](../verification/InlineHookCore/Verification/Flow.lean) permits every
  branch and unwind edge. Trait calls carry the declared trait and method
  name. Dynamic function pointers remain `Indirect`. Flow tags concrete `Drop` terminators with their exact
  Charon drop-glue symbol (e.g. `Drop(verihook::sys::atomic::MutexGuard::DropGlue)`,
  `Drop(verihook::sys::atomic::DirtyGuard::DropGlue)`,
  `Drop(verihook::sys::atomic::ReentrantLease::DropGlue)`).
  [RuntimeOrder](../verification/InlineHookCore/Verification/RuntimeOrder.lean)
  contains 158 named CFG theorems covering all 861 distinct bodies. Walks
  can include loops. `Flow.Requires` proves call-name dominance. `Flow.Guarded` proves
  via two-state abstract interpretation that `MutexGuard`, `DirtyGuard`,
  `ReentrantLease`, signal masks, and `/proc` descriptors remain actively held
  at the checked mutation/dispatch sites without intervening release, and
  `Flow.MustReachBefore` checks that paths from selected guard sites to
  `Return` or `UnwindResume` pass through the corresponding drop event.
  On normal returns from the masked commit in `patch_text_ops` and the
  callback in `os::with_proc`, it checks the explicit cleanup calls
  (`TextOs::restore_mask` and the close syscall, respectively).
  These intraprocedural CFG proofs do not establish
  cross-function reentrancy safety, fork safety, lock ordering or deadlock
  freedom. `Sync.lean` proves single-step decisions and the finite-trace
  gate/mutex invariants below. Selected checks compare operand text and
  extracted enum variants. They do not establish general dataflow, raw-pointer
  validity, kernel behavior, atomic memory effects or compiler/linker
  binary refinement.
* Aeneas gives executable Rust value semantics to the safe functions in
  `src/arch/`, `src/hook/` and `src/runtime/` through the production crate root.
  The flat Rust API exposes these modules directly. The extraction includes
  `src/runtime/quiesce.rs` and `src/hook/ops.rs`. The adapters in `src/sys/`
  remain outside the value extraction.
  [QuiesceOps](../verification/InlineHookCore/Verification/QuiesceOps.lean)
  proves decreasing range ranks for 15 production loops. The bounds include
  28 signal attempts, 16 settle attempts, eight park passes, one million
  directory reads per scan and at most 1,024 slots for a validated drain.
  The descending signal scan takes at most `top.saturating_sub(36)` steps.
  Saving a pending disposition takes at most four iterations. The signal
  number is published after the save loop returns. A different current
  handler is left unchanged. Slot retirement clears start time before TID.
  `quiesce_operands` checks the field and wait variants in the printed
  operations at the invitation, park, poll and drain sites.
  As in `OsOps.Counted`, completion assumes every reachable loop body returns.
  Kernel progress, scheduling and elapsed time remain outside the proof.
  `futex_refusal` proves that after a failed probe the writer runs
  `recover_if_pending`. If recovery returns, the writer keeps its resulting
  state and propagates its error or returns `EOPNOTSUPP` on success. Both
  branches preserve the callback. `futex_probe_before_recovery` separately
  checks that the probe dominates this recovery call in the CFG.
  `park_all_snapshot` extracts
  the final successful pass from any `Ok(true)` return. The two status reads
  bracket the task scan, `lifecycle::snapshot` accepts the counts, the clock
  is below the returned round's deadline and `outside` accepts the PCs.
  `settle_commit` connects this result to one unmasked, ready settle iteration
  and `commit_gate`. Given a successful parked scan and another clock sample
  before the deadline, the callback runs and the post-commit scan determines
  `escaped`. A failed precheck, clock error or expired deadline leaves the
  callback untouched. The OS supplies these observations. The proof does
  not infer continued exclusion between samples.

  `finish_data` applies the cleanup rule and then
  the escape rule. A failed release or restoration passes the draining flag
  to the gate. A fork child with an inherited gate clears inherited slots before restoration and
  skips the parent drain. Same-process recovery attempts that drain again.

  [HookOps](../verification/InlineHookCore/Verification/HookOps.lean) follows
  successful inline publication, lifecycle decisions through reclamation,
  validated protection requests, atomic patch words and read-only slot
  exchanges through restoration. It also checks callback selection, page
  construction and the successful automatic frame window.
  `attach_reserve_fail` follows release of the freshly allocated site.
  `attach_rollback` follows a failed change through a successful take of the
  same site, clearing the return slot to zero and releasing the site before
  returning the original error. The CFG witness separately pins the index
  and zero operand in rollback block 25, distinct from publication block 6.
  The native `HookTx` borrows the guard and binds a pointer from allocation
  or registry lookup. Integer arguments are checked against that binding.

  `patch_data` follows the address-free word load and successful qword merge.
  `patch_non_atomic_data` passes no word. Both reduce to `publishText`, which
  commits directly when unmasked. A mask failure skips the commit. After a
  successful mask, every returning commit is followed by restoration. A
  restoration error changes `Ok(0)` to `Ok(error)`, preserving ownership of
  published text. A nonzero publication status or an unpublished `Err` takes
  precedence. These equations assume the indicated trait results and valid
  preparation steps. Return processing covers reservation, one pop step,
  the initial cursor and a matching frame. `frame_round_trip` connects a
  successful save to both consumers, including the inverse bias adjustment.
  `slot_no_exchange` checks rejection and the protection-only retry after a
  previously successful exchange.
  The outer dispatch, callback execution, TLS access and pointer validity
  remain native obligations. These results are conjuncts of the master theorem
  alongside the trace guarantees.

  [Quiesce](../verification/InlineHookCore/Verification/Quiesce.lean) derives
  snapshot completeness from distinct live acknowledgements and the kernel
  count, checks slot ownership and drain histories, and proves the cleanup
  and RX error rules. The master theorem includes `partial_drain_preserves_pending`.
  Retiring any slot leaves every other pending slot owned and disjoint from
  retired slots. `retire_middle_example` checks two retries behind a stalled slot.
  [Live](../verification/InlineHookCore/Verification/Live.lean) proves that
  `stat_field` and `parse_stat_starttime` return `None` when the final newline
  is missing. Successful parses use the final closing parenthesis of the task
  name, which can itself contain newlines. `parse_stat_starttime` parses the
  twentieth token (field 22) as decimal using the extracted `parse_uint`.
  For arbitrary input slices, `parse_dirent64_spec` decodes the little-endian
  record length at offsets 16–17 and rejects lengths outside `20..=data.len()`
  or a missing NUL in `[19, reclen)`. Success returns exactly the bytes before
  the first NUL in that range and the tail starting at `reclen`.
  On 64-bit targets, `parse_uint_spec` proves the positional value of every
  nonempty decimal or hexadecimal string (both letter cases). Empty input,
  other bases, invalid digits and values at least `2^64` return `EBUSY`.
  `format_proc_status_spec` covers every 64-bit input. The returned start is
  at most 9. The path consists of `/proc/`, decimal digits in
  `[start + 6, 16)` and `/status\0` in `[16, 24)`. Below `10^10`, including
  all 32-bit TIDs, the digits have no leading zero except for zero itself
  and parse back to the input. Larger inputs fill all ten slots and parse
  back to the input modulo `10^10`, possibly with leading zeros.
  Quiesce also checks Linux write and BTI flags, unique status selection,
  VMA association and exact token bytes, the lifted quiesce slot predicates
  (`slot_parked_outside`, `slot_invite_action`) and 64-bit `signal_is_blocked`.
  Kernel `/proc` record fidelity and line splitting remain trusted.
  [Sync](../verification/InlineHookCore/Verification/Sync.lean) proves the
  total single-step decision functions: collision-free 32-bit PID+flags encoding
  (`encode_owner_spec`) and 64-bit single-word `(tid << 32) | (pid << 2) |
  flags` encoding (`encode_mutex_spec`), wake filtering (`needs_wake_spec`),
  non-zero bounded Darwin `__ulock_wait` microsecond clamping (`1..=100_000` us,
  ruling out XNU's `0 = infinite` wait), the `BoundedMutex` acquisition step
  (`mutex_step_result`, `mutex_step_safety`, `mutex_step_bounded`), including
  action-specific word and error constraints, zero-window
  same-thread `-EBUSY` re-entry rejection, clean foreign-PID recovery vs. `DIRTY`
  poisoning, attempt/deadline rejection, the 3.2 s constant arithmetic for the
  clock-less fallback, bounded sleep slice values, the PID-tagged gate acquisition
  and release values (`gate_acquire_spec`, `gate_release_spec`), the
  `BoundedEvent` wait predicate (`event_should_wait_spec`) and poll predicate
  (`poll_should_continue_spec`).
  The 3.2 s fallback and 2 s default timeout are arithmetic on constants.
  With returning adapter calls, `Runs` bounds the continuations of the
  extracted lock, gate, event, poll and depth loops by the remaining iterator
  length. Exhaustion performs no further attempt. The lock limit is
  1,000,000 attempts and the gate limit is eight. Event and poll limits
  come from the caller. `lock_data` binds the decision to CAS operands,
  the wait word and the sleep slice. `lock_poisoned` proves that a poisoned
  low word on the first load returns `EBUSY`. Same-thread re-entry on a held
  trace returns `EBUSY` before CAS. Unlock swaps zero and applies the wake predicate to
  the previous low word. The gate stores the release result. The event
  skips the writer check on its first wait. A signal ends the wait and a
  successful poll or an error ends polling. The shared poll bound assumes
  that `PollOs::check`, the clock and yield return. Linux implements the
  public `PollOs` interface for both `FnMut() -> Result<bool>` closures and
  `Wait`. The Linux implementation of `QuiesceOs::poll_wait` passes a
  `Wait` to `sync::wait_until_ops`. The value extraction treats that adapter
  call abstractly and proves the polling loop separately. `pc_check` follows a saved
  PC or probes the TID when the PC is zero. Exit proofs cover a missing
  thread and the signal mask of a live, leaving sibling with no recorded
  start time. The proofs do not imply that a sibling will acknowledge.

  `decrement_bound` allows any initial depth and assumes each `cas_depth`
  returns. At most 32 attempts are available. `decrement_data` follows
  `release_step` on each attempt. An invalid depth stops without a CAS.
  A valid depth requests its predecessor, stopping on success and retrying
  with the observed depth on failure. Exhaustion does not imply success.

  [OsOps](../verification/InlineHookCore/Verification/OsOps.lean) checks
  a strictly decreasing rank for every continuation of the read, line,
  token and Mach region loops. `Counted` derives finite completion when
  each reachable iteration returns, including its nested calls. The proof
  does not supply a return guarantee for arbitrary callbacks or syscalls.
  Both stat and auxv have a 64-read cap, including interrupted reads.
  `stat_success` and `aux_match` retain a `Reaches` witness from the zeroed
  buffer to the terminal iteration and identify the final `LinuxOs::read`
  result and adapter state. For stat, the returned suffix is written back
  into the reachable buffer. `parse_stat_starttime` receives exactly the
  nonempty prefix ending at the previous count plus the final read count,
  at most 512 bytes. For auxv, `read_step` supplies the byte endpoint.
  `layout.aux` parses the prefix of the returned buffer ending at that
  endpoint divided by eight and finds the key and value at adjacent indices.
  The line reader bounds reads by `MAX_PROC_READS`. Separate step equations
  bind read chunks to `feed`, and completed newline records to the visitor.
  These checks do not prove correct segmentation of every byte stream.

  The protection constructor terminates on all inputs. Both paths validate
  the request before applying it. A page overlap with active code during execute
  removal returns `EACCES` with the abstract state unchanged. On Darwin, after
  the callee guard passes when required and the first apply or writable
  copy retry succeeds, a permission mismatch triggers rollback. A failed
  query counts as zero. `restore_plan` proves that revalidation accepts
  RX, RW or READ on the same aligned span, assuming the span is disjoint
  from active code when the restore mask drops execute permission.
  `darwin_rollback` then reduces the extracted operation to an apply with
  that mask and copy disabled. For both zero and nonzero rollback status
  it returns `EACCES` with exactly the state returned by that apply. Actual
  restoration requires the OS to apply the requested permissions on success.
  `restore_arguments` checks the printed operands for RX on executable text,
  READ on read-only GOT slots and RW on fresh code.
  `RuntimeGuarantees` collects the value and loop results under
  `BoundaryGuarantees`. `RuntimeOrder` separately checks that `os_ops::validate`
  precedes the return from `protection`, the Linux apply and all three
  Darwin apply sites (initial, copy retry and rollback). It also checks
  `mutex_step` before `MutexOs::cas_u64`, `MutexOs::futex_wait`
  and `MutexOs::yield_now`. It checks the event and poll predicates before
  `EventOs::wait` and `PollOs::yield_now`, and `gate_release` before
  `GateOs::store`. The CFG does not prove which implementation runs
  or that it supplies the abstract operands.
  Neither extraction proves elapsed time or OS scheduling behavior.

  `attach` and `toggle` (`State::Reclaimed`) call `MutexGuard::mark_dirty()`
  before `reserve`/`change` and keep `DIRTY` set across nested `mutate()` calls
  until `MutexGuard::drop()` swaps `0`, so a concurrent POSIX `fork()` during
  `change` observes `DIRTY` and fails closed (`POISONED_U64`). A foreign PID is
  assumed to own a separate address space. This does not establish process
  death. `CLONE_VM` without `CLONE_THREAD` shares the address space and
  remains outside the caller contract (see the integration guide).

  For cooperative Linux parking, `event_should_wait_spec` proves that the
  wait predicate holds exactly when the event is unsignaled, the writer is
  reported alive and the wait count is below the cap.
  The first wait skips the writer check. On each subsequent unsignaled
  iteration, `writer_alive` requires nonzero PID and TID and treats
  `-ESRCH` from `tgkill(pid, tid, 0)` as writer death.

  `park_only_events` and `park_excludes_proc` check 14 bodies shared
  by Linux x86-64 and AArch64. On every walk, including its endpoint,
  `park_trampoline`, `on_park`, the slot accessors, the writer probe wrappers,
  `writer_alive`, `wait_bounded`, the event loop and its adapters have no direct call to `os::with_proc`,
  `os::read_proc_once`, `os::each_line` or `os::sys`. The event lists include
  the trampoline's pointer operations, the slot search and atomic accesses,
  the writer's `tgkill` probe, the wait loop's `EventOs` calls, futex wait
  and yield. The no-descriptor conclusion also relies on the callback being
  `writer_alive` and on the behavior of the callees. The CFG checks neither
  resolve indirect calls nor interpret syscall arguments. In particular,
  `tid`, `tgkill`, `futex_wait` and `yield_now` use `os::sys` internally.
  Sibling seccomp policies must account for `gettid`, `tgkill`, `futex`,
  `sched_yield` and `rt_sigreturn`. If `gettid` fails in the handler, it
  returns without saving a PC or marking the slot as leaving. A live sibling
  without an acknowledgement prevents publication and can leave cleanup in
  `DRAINING` until the send can be retired.

  The writer probes `FUTEX_WAIT_PRIVATE` with a mismatched word and a zero
  timeout before installing a handler. Even on denial, the writer retries
  pending `DRAINING` or post-`fork()` cleanup before refusing publication.
  This probe cannot test different filters on other threads.
  `commit_if_parked` relies on the sibling's bounded wait outlasting the
  90 ms round and the write through flush. The nominal sleep budget is
  `PARK_MAX_WAITS × PARK_SLICE_NS` (65,536 × 5 ms = 327.68 s). The cap
  also covers a zombie writer still answering `tgkill`. Interruptions,
  early wakes and immediate failures can shorten the wait. The writer can
  stall after its last clock sample. A post-commit escape reports `-EIO`
  unless a nonzero publication status already takes priority. Detection
  cannot undo concurrent execution. There is no unbounded kernel barrier.

  The master boundary guarantee includes the wait and yield ordering proofs.
  In `read_proc_once_ops`, `stat_read_before_slice` places
  `LinuxOs::read` before the prefix slice. Rust starts with a zeroed 512-byte buffer.
  The separate `stat_success` value proof checks the slice endpoint and
  parser result. The syscall's actual byte count and contents remain
  outside both proofs.

  Seven further CFG theorems cover publication and cleanup. In `settle`,
  both writer stores precede `park_all`, which precedes `commit_if_parked`.
  In `commit_if_parked`, `all_still_parked` precedes `Commit::commit` and
  runs again on every normal return from it. In `finish`, both writer clears
  follow `release`. The clears and both `lifecycle::finish` calls precede gate
  completion.
  A pre-commit escape rejects publication with `EBUSY`. An escape during
  commit reports `EIO` unless an RX error takes precedence. If the patch
  was written, `attach` retains the disabled handle and its trampoline.
  Only an incomplete drain or signal restoration
  leaves cleanup pending in `DRAINING`. Recovery clears the stale writer
  identity before retrying cleanup.

  The master boundary theorem includes six results for arbitrary finite traces.
  `gate_trace_never_poisons` restricts every reachable word to zero or a valid
  PID with an optional drain bit. `gate_trace_always_recoverable` proves that
  a different valid PID can claim either inherited state in one step. The
  same PID can claim a free or draining gate immediately. An active holder
  must first finish without retaining the gate. Both release outcomes then
  permit a claim, and a clean release returns zero.

  `MutexTrace` tracks outstanding guards separately from the packed word.
  `mutex_trace_mutual_exclusion` bounds their count by one.
  `mutex_trace_same_pid_never_poisons` excludes the sentinel in fork-free
  traces, including mutations and contention. A child inheriting a dirty
  mutex still fails closed. `mutex_trace_reentry_fails_immediately` gives
  `EBUSY` at attempt zero. `mutex_trace_unlock_wakes_waiters` proves the
  wake decision on unlock when the waiter bit is set.

  These finite-trace results assume atomic transitions and valid owner identities.
  They do not model multi-threaded OS interleaving or guarantee scheduling, a
  winning CAS, kernel wake delivery, or eventual signal restoration. A stalled
  sibling can keep cleanup pending across bounded retries. A slot records a task
  start time only when the samples before and after `tgkill` agree on a nonzero
  value. Only then can a later change in start time establish TID reuse during
  the drain. The runtime control-flow checks cover sampling before the send,
  sampling again after the send and before binding the timestamp, draining or fork reset
  before restoration, saving the disposition before installation and retrying
  pending cleanup before a guarded single-threaded live patch.

  The two extractions do not establish an end-to-end refinement of unsafe
  execution to the safe functions.

## Per-path syscall and OS-call allowlists

[CallPolicy](../verification/InlineHookCore/Verification/CallPolicy.lean)
assigns each checked body its own event set. Bodies share a row only when
their sets agree. `ExactEvents` proves `OnlyEvents` on every walk from entry,
including the endpoint, and checks that every listed event occurs in the
body. An event may occur only on an infeasible branch. `Restricted` derives
`Excludes` for every OS name outside the indicated subset and for explicitly
forbidden names. The sets include control flow, cleanup and unwind events.

The 158 named CFG theorems in `RuntimeOrder` include exact event checks
for all 861 distinct bodies, up from 391. This count excludes basic graph
validity proofs and generated equations. The audit evaluates the tables in
reachable `ExactEvents` statements and counts distinct body constants in
their rows. Any missing body fails the build, even if an ordering proof
mentions it. All ten C exports are included.

| Source | Distinct bodies with exact event sets |
| --- | ---: |
| `sys/mod.rs` | 140 |
| `sys/atomic.rs` | 62 |
| `sys/linux.rs` | 102 |
| `sys/darwin.rs` | 33 |
| `sys/got.rs` | 4 |
| `runtime/quiesce.rs` | 29 |
| `hook/ops.rs` | 23 |
| Remaining Rust sources | 468 |
| Total | 861 |

`Restricted` excludes direct `verihook::sys::os::` events and every name in
`hostCalls` from the 23 support bodies and the 436 bodies in `pureEvents`.
The latter also exclude `InlineAsm` and `Indirect`. Other paths
have their own permissions below. Exact sets constrain direct event names.
They do not characterize transitive effects, external callbacks, kernel
behavior or the compiled binary.

`BoundaryGuarantees` includes `DispatchGuarantees`, with all-input equations
for eleven decisions. They specify retry priority, publication length, atomic
eligibility and masking, clock conversion, PID admission, the signing stack
pointer, return mode, original destination selection, saved PC filtering,
carrier addressing, stub address and bias, and raw or signed PC resolution.
The retry decision permits a landing check. The caller still checks ENDBR64
and IBT before overwriting. `publication_order` and `LandingRetry` check
intraprocedural call order and selected operations separately. These facts
do not bind the returned values to the operands of subsequent calls or
prove that a retry loop terminates.

1. **Dispatch and return.** Both architectures' full and fast dispatchers,
   routing, leave reservation, pop, context, saved and resolved return PCs,
   pointer authentication and their atomic and lease helpers admit no direct
   OS, syscall, heap or stdio calls. The tables include the
   `ih_saved_return_pc` and `ih_resolve_return_pc` exports. The inline assembly
   checks pin signing, authentication and stripping. `ih_tls_address` and
   `ih_return_offset` are external assembly events with no local MIR body.
   Their implementations and user callbacks remain separate obligations.
2. **Linux park handler.** `park_syscall_closure` restricts the handler,
   writer probe, wait, callback shims and atomic helpers. For each named
   callee that constructs a request, `CallsSelecting` excludes the call if
   its variant is outside the tier's set. Only `os_tid_2`, `os_tgkill`,
   `os_futex_wait_2` and `os_yield_now_2` select requests, respectively
   `Sys::Tid`, `Signal`, `Futex` and `Yield`. They call `sys`, which constructs
   only `Call::Sys`. The shared raw dispatcher matches `Call::Protect` too.
   The checked park chain constructs no protection, file, mapping, action,
   mask, task enumeration, shadow stack, clock or PID request. The signal
   restorer is separate. The wait site names `writer_alive` in its operations.
   The conclusion assumes that `FnMut::call_mut` invokes that function.
3. **Lightweight control.** Slot locking and unlocking allow only PID, TID,
   time, futex wait/wake and yield. `ih_set_leave` and its helpers take the
   slot lock, validate the handle and callback and publish the pointer.
   Only Linux x86-64 uses `check_leave` to select `Sys::Shadow`. There is no
   direct procfs, mapping, signal, quiescence or patch call on these paths.
   `ih_detach` and `ih_enable` pass `Some(Disable)` and `Some(Enable)`.
   `hook_toggle_arguments` checks the corresponding `Hook::detach` and
   `Hook::enable` operands and the handle read before `toggle`.
   The extracted lifecycle decision cannot return `Reclaimed` for either
   request, for any input state or active count. The shared `toggle_ops` graph
   lists `change` and `release`. Both require the dirty mark on the
   true arm of the comparison with `Reclaimed`. The value result and CFG
   checks are separate. Binding that result to the branch remains assumed.
4. **Pointer and GOT paths.** `ih_pointer_replace` and its helpers use the
   slot lock, permission and page queries, VM setup, conditional protection
   and atomic exchange. They exclude mapping, unmapping, signal management
   and quiescence. Linux permission queries can read procfs. The exchange
   has no flush event. `ih_got_find` covers both Linux linker walks through
   `got_visit` and the Darwin unsupported path. Their event sets exclude all
   direct OS calls, including protection and procfs. The linker walk relies
   on readable, stable loader metadata.
5. **Installation, reclamation and adapters.** `ih_attach`, `ih_got_attach`
   and `ih_reclaim_quiescent` have exact lists along with preparation,
   synthesis, patching, commit, release and cooperative quiescence.
   Both `commit_text` graphs check `ops::protection` before `os::protect`
   and `os::protect` before every 64-, 32- and 16-bit atomic store and
   `write_volatile`. `publication_sites` enumerates these blocks and checks
   the atomic widths in the printed operations. Flush precedes the final
   RX request. These ordering checks do not establish OS success.
   [AdapterFacts](../verification/InlineHookCore/AdapterFacts.lean) preserves
   typed aggregate assignments, syscall discriminants and promoted C strings
   from the same four extractions. The checks compare all 20 Linux
   `Sys`/`Call` construction sites with a fixed list, check each constructor
   in `Block.operations`, check dispatch PCs and pin both syscall number
   tables for `Sys` and the raw assembly blocks. Construction and dispatch may occupy
   different blocks. Darwin lists the direct C calls per wrapper, including
   `dlsym`, and checks the promoted names `mach_vm_protect`,
   `mach_vm_region_recurse` and `sys_icache_invalidate` on both architectures.
   Field accesses and lookup sites are checked separately from the actual
   addresses and behavior of the resolved functions.

`PathGuarantees` is a conjunct of `BoundaryGuarantees`. The dependency audit
traces its proofs from `universal_non_destruction`. These are intraprocedural
MIR checks plus composition over named call events and extracted constructors.
They rely on extraction fidelity and the contracts of library code, callbacks,
assembly and the OS. They do not resolve `Indirect` targets, prove argument
dataflow or register values, or establish a dynamic interprocedural trace or
binary refinement.

## Production source budget

Run `./tests/check_format.sh`, `cargo fmt --all -- --check` and
`rustfmt --edition 2021 --check fuzz/input.rs` before `python3 tests/checks/check_lines.py`.
The workspace uses rustfmt defaults (100 columns). CI rejects both `rustfmt.toml`
and `.rustfmt.toml` anywhere in the checkout and rejects rustfmt skip attributes.
The fuzz driver is compiled directly with rustc, so it needs its own format check.

| Tracked production files | Physical lines | SLOC |
| --- | ---: | ---: |
| Extraction scope (crate root, architecture, hook and runtime Rust) | 5,886 | 5,219 |
| Unsafe boundary (`src/sys/*.rs`) | 2,114 | 1,665 |
| Assembly and macros (`src/arch/*.S`, `src/arch/dispatch.h`) | 660 | 598 |
| Build script (`build.rs`) | 38 | 36 |
| Public header (`bindings/c/inline_hook.h`) | 86 | 33 |
| Total | 8,784 | 7,551 |
| Extraction share | 67.01% | 69.12% |

Under #40, keep shrinking `unsafe` and extending source-bound proofs across
every production layer while reporting the current proof boundaries accurately.
The current ceiling includes ordinary Rust methods for all hook, atomic and
quiescence adapters. Each method is measured separately, including branches
introduced by `ensure!`. Keep production SLOC flat or reduce it from this
baseline. Comments, tests and proofs are exempt from reduction targets.

CI reports the per-file totals and enforces
`#![forbid(unsafe_code)]` on domain modules and the extraction root,
a fixed 5-file `unsafe` allowlist (`src/sys/{mod,atomic,linux,darwin,got}.rs`),
single-source concurrency primitives in `src/sys/atomic.rs` (forbidding raw atomics
elsewhere in `src/`), zero `loop {` blocks outside the extracted modules
(eight inside), no `unsafe` or `loop {` in `build.rs`,
zero `spin_loop` / `pthread_atfork` / `print` / stdio / `Mutex` / `RwLock`,
`#![deny(unsafe_op_in_unsafe_fn)]` in `src/lib.rs`, at most 1 `transmute`,
`unsafe fn <= 39`, `unsafe {} <= 120`, at most 131 SLOC inside those blocks,
maximum FFI function cyclomatic complexity `<= 13` (13 in `HookTx::prepare`),
at most 7,551 production SLOC and extraction share `>= 69%`. The platform
boundary accounts for 2,299 SLOC including assembly and the build script.
The theorem audit requires
at least 295 extracted value functions and direct references to every one.
The strength and hypotheses of each theorem vary.

Physical lines include blank lines and comments. SLOC excludes blank and
comment-only lines (`//` and `/* ... */`). A line with code and a comment counts
once. Braces, attributes, preprocessor directives, assembler directives and
labels count. Inner SLOC counts the code between each outermost `unsafe`
block's braces, including inline code and counting nested code only once.
Both totals use the same production files, including every
tracked file under `src/`. Tests, fuzz inputs and proofs are outside this
budget. The [counter](../tests/checks/check_lines.py) prints the per-file breakdown.

## What the top-level theorem guarantees

[MasterNonDestruction](../verification/InlineHookCore/Verification/MasterNonDestruction.lean)
proves the following statement for an arbitrary history and final state.

```lean
theorem universal_non_destruction (sys : SystemAssumptions) {xs s} (run : Trace sys xs s) :
    NonDestruction sys xs s
```

Induction on the history establishes a postcondition for every transition and
the pin invariant on both sides of it. The same event log determines every
atomic observation, the execution graph and the visible callback values.
CI elaborates a projection for an arbitrary member of the history, inspects
the proof dependencies and checks the package for forbidden declarations.
The only logical dependencies reported for this theorem are `propext`,
`Classical.choice` and `Quot.sound`.

* A successful attach uses the extracted lifecycle plan, registry plan and
  reservation. The registry checks all occupied keys and advances the
  generation. The patch adapters use extracted Intel or Arm output lengths
  and addresses, or an eight-byte pointer slot. Reading the written range
  gives the exact supplied bytes. Every byte outside it stays unchanged,
  including on recovery after a failed permission restore. A rejected
  pre-write attempt leaves host memory and the live handle unchanged.
  The FFI supplies the emitted bytes, valid nonwrapping range, original
  backup and the outcome of protection and pointer exchange operations.
  Fresh mappings, stack spills, TLS and output arguments are separate.
* Generated pages use RW and RX masks. The extracted permission policy
  selects RW for quiescent text changes and restoration. Live text writes
  and restores stay executable under RWX. Failed restoration can prolong
  that exposure until recovery.
  A failed post-write restore retains a disabled handle. The theorem checks
  mask selection. Kernel enforcement of the requested access remains trusted.
* Every install and reclaim step carries a successful extracted preflight
  for its actual window. `Installation.window_safe` rules out overflow and
  overlap with active code on every page touched. Both modes run the same
  preflight on install and reclaim. `IH_LIVE` keeps execute permission (RWX)
  during both writes, while `IH_QUIESCENT` uses RW.
  `BoundaryGuarantees` is conjoined into `NonDestruction` as a standalone
  bundle of separate protection, resource, and helper invariants alongside
  the trace proof; it is not derived dynamically from the trace transitions,
  so conjoining it packages those independent lemmas under one top-level
  theorem without strengthening the trace proof itself.
* A non-null leave must pass the extracted `abi::check_leave` on attach and
  callback replacement. With a faithful kernel status query an enabled
  shadow stack rules out that selection. Embedders must keep the status
  consistent across threads. On platforms without the Linux x86 query,
  compatibility of the return mechanism is an external obligation.
* For synchronized instruction observations the public x86lean and LNSym
  subsets give identical final states on every successful stream. The dispatch results cover the checked full, fast, integer-only, and
  `IH_STACK_FRAME` entry/return/bridge stubs on both Linux and Darwin (static
  `scan` SP-balance/SysV-ABI alignment for x86-64 `IH_STACK_FRAME` stubs,
  operational `steps` execution for x86-64 `stack_int_return` and AArch64
  `stack_fast_return`/`stack_int_return`/`stack_enter`/`bridge`, plus shared-segment
  Darwin round-trip proofs), live register sets, and TLS size.
  Object checks connect the shared instructions and TLS to the two binary
  formats. They do not verify every operating system helper or linker step.
* The extracted loaded-image search can return a slot only with bounded
  dynamic metadata and a resolution witness. Absence of the required
  witness excludes success. This leaves the raw pointer adapter and
  arbitrary malformed host memory outside the proof.

## Publication, instruction fetch and nesting

[WeakMemory](../verification/InlineHookCore/Verification/WeakMemory.lean)
describes a retained slot across successive generations, with an unbounded
number of callers and finite traces of arbitrary length. Attach prepares
the code page, publishes the site with release ordering, writes the window,
then publishes enabled or disabled state. Dispatch acquires the guard and
enabled flag, reads TLS depth and increments the active count. Entry and
callback, reservation, normal return, toggles, disable and reclaim can be
interleaved at transition boundaries. A return acquires the site and the
current leave pointer, including a switch to null, before dropping its pin.
Signals use the balanced-interruption relation. Fork projects the surviving
thread and preserves inherited pins.

The log uses separate input and output values for read-modify-write events.
Each location has an initial write. Program order follows thread-local
timestamps. Coherence orders modifications of the same cell. Reads and
synchronized fetches select the latest preceding write. The graph proof
derives uniqueness, indivisibility, acyclic order and the RC11 and Arm
constraints defined in this package. It also derives release sources for
every acquire load of the site, enabled flag, leave pointer and active
count. A successful reclaim identifies the release that supplied zero,
including a release decrement. No graph laws
are fields of `SystemAssumptions`.

This is a linearized operational semantics. Some multi-instruction paths
form one transition, including the successful CAS and its frame update.
Retry stuttering, arbitrary stale reads, mixed sizes, speculation, every
cross-site interleaving and compiler lowering are outside the refinement.
The result is one direction from these traces to the stated graph fragments.
It does not show that every RC11 or Arm execution of the binary is such a
trace. The separate live-window result allows old or new whole-window
observations under its explicit atomic fetch and propagation premises.

On Linux AArch64, the extracted CTR_EL0 calculation supplies separate data
and instruction strides. For every byte in the half-open range the loop
induction finds an aligned covering address in each walk. The log orders
all DC CVAU events before DSB ISH, then all IC IVAU events before DSB ISH
and ISB. The proof locates the write and final synchronization event in the
same log and constructs the instruction-cache edge. The ABI supplies valid
positive line sizes, a nonwrapping final increment, correct alignment by
masking and inner-shareable maintenance. Darwin uses the range contract of
`sys_icache_invalidate`. Remote Arm executors need context synchronization.

On Linux x86-64 the writer executes MFENCE followed by CPUID, saving RBX.
A writer-local barrier cannot serialize another core. Following the
[Intel SDM, Handling Self- and Cross-Modifying Code](https://cdrdv2-public.intel.com/835754/253668-sdm-vol-3a.pdf#page=289),
an executing CPU must observe completion through synchronization and execute
a serializing instruction before relying on the new instruction stream,
or restart under a quiescence protocol providing that guarantee. The
lockless paths require a safe old path. The Linux cooperative fallback
restarts parked threads via signal return after the writer flushes text. The
[Arm ordering example](../verification/InlineHookCore/Verification/ArmMemoryModel.lean)
likewise exhibits an old prefetched instruction without reader synchronization.

`SystemAssumptions` specifies synchronized CPU fetch, faithful kernel
shadow-stack status, normal ABI callbacks preserving protected host bytes
and the exclusion of uncounted executions at reclamation. Serialized
control, valid loader slices, the libc or libSystem ABI, instruction and
system-call semantics, FFI fidelity, extraction and the compiler,
assembler and linker remain trusted. These assumptions and the explicit
transition premises are distinct from the Lean kernel dependency audit.

## Public instruction rules

[PublicRules](../verification/InlineHookCore/Isa/PublicRules.lean) embeds
Apache-2.0 definitions from pinned x86lean and LNSym sources. CI checks
33 excerpts and 17 source file digests in [the source check](../tests/checks/public_isa.py).
It compares constructor signatures against x86lean syntax and the order and bit
width of eight Arm records against the LNSym decoder. The x86 subset uses
64-bit registers with high-byte selection disabled. The effective addresses
in this subset use RIP or a base register with a displacement.
See [the license](../verification/Apache-2.0.txt) and [rebuild inputs](reproducibility.md).
The adapters supply types, operands, flat memory, registers, flags and
fault representation. These are part of the trusted boundary.
[PublicIsaRefinement](../verification/InlineHookCore/Isa/PublicIsaRefinement.lean)
compares state transitions on arbitrary operands and states in these domains.
The two `stream` theorems follow instruction fetches from the changing PC and
memory for any number of steps. The public interpreters return no result for
unsupported operations. A successful run establishes equality of the final
states without caller-supplied decode or instruction-equivalence proofs.
The public interpreters accept a subset of the Rust relocation language.
The Intel entry proofs start from successful extracted builds, loaded bytes
and a canonical destination. They compare the complete fast and full entry
states with three and five x86lean instructions respectively. The Arm
branch proof covers both input and emitted words of extracted B/BL relocations.

| Domain | Compared semantics | Conditions |
| --- | --- | --- |
| Intel control | Jcc, direct, register and RIP-indirect JMP/CALL, RET, NOP | Canonical targets, normalized offsets, near RET without extra pop |
| Intel data | 64-bit register and immediate MOV, RIP MOV and LEA, register PUSH/POP, ADD/SUB immediate and arithmetic flags | Ordinary mapped memory, register-width operands |
| Arm control | B/BL, B.cond, RET, NOP | RET uses a general register below 31 |
| Arm data | MOV via ORR, MOVZ/MOVK, ADD/SUB SP, ADR/ADRP, LDR/STR and LDP/STP | 64-bit data, aligned SP, normalized offsets, no writeback, legal register combinations |

The [pinned LNSym rule](https://github.com/leanprover/LNSym/blob/9dbef107d4ffc5d1e9b0816c5b3f70d97c4de57e/Arm/Insts/BR/Uncond_branch_reg.lean#L21-L30)
accepts RET only. `upstream_br_unimplemented` proves its error on BR.
`br_agrees` proves the PC and register effects of the
[Arm BR rule](https://www.scs.stanford.edu/~zyedidia/arm64/br.html)
for every encoded Rn. The state omits BTYPE and guarded-page checks.
[RET](https://www.scs.stanford.edu/~zyedidia/arm64/ret.html) has a different
branch type and can consume a guarded control stack record. It cannot replace
the thunk's indirect jump. The pinned decoder also lacks literal LDR and the
hint rule accepts only NOP. The local Arm entry proof covers the literal
loads and assumes successful BTI landing. Extension
boundaries include XSAVE64/XRSTOR64 masks and layout, FS-based TLS,
ENDBR64 and CET enforcement, PACIASP/AUTIASP keys and authentication,
BTI landing enforcement and DC CVAU/IC IVAU/ISB effects. The local proofs
treat save state as opaque, assume suitable TLS and landing behavior,
and separate cache ordering from the instruction interpreter. There is
no whole-ISA equivalence claim for either upstream package.

### Intel length and relocation audit

| Rust path | Treatment and remaining limits |
| --- | --- |
| Prefixes | Reject LOCK even on valid atomic instructions, repeated groups (including F2/F3 or two segment overrides), repeated or misplaced REX, and 66/F2/F3/REX before VEX or EVEX. The length limit is 15 bytes per instruction. Mandatory SIMD prefixes are only partially checked. |
| Map 0 | Reject register-source LEA, nonzero extensions on 8F/C6/C7 (including XBEGIN), FE above /1, FF /7 and register FF /5. The allowlist spans ALU, immediate groups, MOV, LEA, stack, string, flag, shift and control instructions. The interpreter covers a subset. The interpreter can execute FF /2. The Rust decoder rejects FF /2 and /3 before relocation and retains terminal handling for /4 and /5. |
| 0F, 0F38, 0F3A | Reject 0F 1F outside /0, 0F 78/79 and unlisted maps and opcodes. The Rust tables include system, conditional, bit, scalar and vector operations. Only the explicitly decoded operations have local step semantics. |
| VEX2, VEX3, EVEX | Rust checks map and selected field restrictions. C5 F8 77 and C5 FC 77 clear the specified upper or full vector fields in the standard extended state. General SIMD and system behavior remains outside the proof. |
| ModRM, SIB and displacements | RIP-relative references require target reconstruction. EIP-relative forms with address override are rejected. The paired proof requires matching decodes and a boundary map for internal control transfers. |
| Emission and validation | Short branches expand, matching relative classes are re-decoded and the canonical emitted prefix is checked. This does not establish complete decoder agreement. |

`stack_sub_decode` and `vzeroupper_decode` cover the previously missing
48 83 EC 20 and C5 F8 77 forms with arbitrary trailing bytes. The
`verbatim` theorem proves whole-state equality except RIP for arbitrary
ready states and copies classified by `plainCopy`. The Rust relative
classification alone is insufficient. In 90 90 90 FF D0 the last two bytes
encode CALL RAX. The old decoder accepted a verbatim copy. The relocated
instruction would push a different return word, as shown by
`copied_call_differs`. The decoder now rejects this window.
`reject_indirect_call` proves rejection by the extracted addressing step
for any successfully read ModRM with the two high register bits equal to
01. `rank_capacity` bounds the shared near-page candidate count.
The dispatcher byte comparison covers Linux ELF and Darwin Mach-O.
The extracted Intel decoder and the local ISA decoder both exclude 0x91.
The UDF rejection theorem covers all 65,536 immediate values on aligned
AArch64 relocation requests. These exclusions do not extend the instruction
semantics to the full ISA.

`reject_lock` excludes F0 90 and every other leading LOCK. The extracted
decoder proofs also cover repeated 66 and both unprefixed FF call groups
for all ModR/M values. `reject_first` lifts decoder failure to nonempty
relocations. `reject_call_window` follows three NOPs through layout before
the rejected CALL. `accepted_nop` connects the extracted length, local
decode and public transition. Full decoder inclusion remains open. For
example, Rust accepts 91 (XCHG EAX, ECX) while the local decoder returns
invalid. On Arm the relocation fallback copies many unclassified words
unchanged. Public execution checks do not gate runtime acceptance.

## Execution checks

The differential suite runs 119 linked x86-64 programs (5,962 steps)
and 147 AArch64 programs (10,113 steps). Each comparison checks one
final observation or a fault at the expected PC. The suite covers all
64 combinations of CF/PF/AF/ZF/SF/OF, both x86 Jcc widths, arithmetic
boundary cases, all 16 Arm conditions across all NZCV combinations,
page crossings, displacement limits, RIP stores and loads, scalar and
vector literals, guard operations and FXSAVE/FXRSTOR. Fault cases include
UD2, misaligned MOVAPS, an unallocated Arm word and BRK. The x86 fixture
initializes FS before the comparison. PAC authentication, XSAVE hardware
variants and exhaustive opcode coverage remain outside this test.
Run `python3 tests/checks/isa_diff.py aarch64` on Arm Linux for native execution.

### Independent branch vectors

[The branch check](../tests/checks/isa_spec.py) verifies SHA-256 digests before
running selected upstream Lean definitions with a scalar state adapter.
It checks the local decoder output and steps, including condition selection,
destination, flags and fault status, at five signed displacements per width.

- [x86lean condition codes](https://github.com/jyh/x86lean/blob/a27d5c2c185610c1b7aba965b9c9bb9c23b08512/X86/Syntax.lean#L1103-L1131)
  and the [Jcc execution rule](https://github.com/jyh/x86lean/blob/a27d5c2c185610c1b7aba965b9c9bb9c23b08512/X86/Semantics.lean#L4831-L4832)
  follow the Intel SDM. The adapter supplies canonical PCs and normalized
  signed offsets. The 5,120 cases span 32 flag combinations, 16 conditions
  and two widths. AF does not participate in Jcc.
- [LNSym B.cond](https://github.com/leanprover/LNSym/blob/9dbef107d4ffc5d1e9b0816c5b3f70d97c4de57e/Arm/Insts/BR/Cond_branch_imm.lean)
  computes the condition and the PC-relative offset from imm19. The 1,280
  cases span 16 NZCV values and 16 conditions.

The inputs pair known encodings with their instruction fields. Upstream
decoders, exception systems and full packages are outside this comparison.
These 6,400 vectors are separate from the Linux and QEMU counts.

The negative tests count rejected inputs separately from recovery checks.
They cover instruction windows, relocation ranges, bounded ELF metadata
and relocation tables, registry reuse, stack overflow, API flags, slot
permissions, active reclamation, signals during a parked callback and
concurrent forks. The Arm relocator consumes complete words. Short Arm
inputs are checked at the byte-window boundary. Verbatim copying does
not imply that an arbitrary AArch64 word is architecturally valid.
These are finite test counts, with no universal rejection claim.

Miri is a concrete Rust UB check. It uses nightly-2026-11-25 for the core tests including
atomic return-stack operations. It scales down generated corpora and keeps
the exhaustive retention schedules. The external decoder and host tools
remain in stable CI. A full Miri run reported a Stacked Borrows violation
in iced-x86 1.22.0 at decoder/handlers/legacy.rs:58. The gate excludes
that integration target and does not check assembly or the C ABI.

## Round 9 measurement

Pinned x86-64 CPU 0 medians and differences from full mode, in ns per call.
See [test conditions](results.md#round-9-late-loading-and-live-return-probes).

| Path | Full | IH_FAST_ABI | Drop | IH_INT_ONLY | Drop |
| --- | ---: | ---: | ---: | ---: | ---: |
| Inline entry | 115.13 | 31.05 | 84.08 | 31.35 | 83.78 |
| Inline return | 234.71 | 69.94 | 164.77 | 69.62 | 165.09 |
| Inline override | 114.99 | 30.63 | 84.36 | 31.11 | 83.88 |
| GOT entry | 115.65 | 30.24 | 85.41 | 31.33 | 84.32 |
| GOT return | 234.98 | 68.34 | 166.64 | 69.01 | 165.97 |
| GOT override | 115.03 | 31.10 | 83.93 | 30.46 | 84.57 |

## Reproduction

Use cargo-hax 0.5.1 with the pinned Aeneas backend. The value extraction
runs sequentially with a 3,900,000 KiB virtual memory limit. Install the
four Rust targets for nightly-2026-11-25 as in [CI](../.github/workflows/ci.yml).

```sh
python3 tests/checks/check_proofs.py
python3 tests/checks/public_isa.py
./verification/extract.sh
git diff --exit-code -- verification
(cd verification && lake build && lake build isa-check)
python3 tests/checks/check_asm_proof_sync.py x86_64
python3 tests/checks/check_asm_proof_sync.py aarch64
python3 tests/checks/isa_diff.py
python3 tests/checks/isa_spec.py
```

[The source gate](../tests/checks/check_proofs.py) scans the Lean package recursively
before dependency installation. It skips line comments and nested block
comments, including documentation. The separate dependency audit in the
[package root](../verification/InlineHookCore.lean) covers the generated
files, both external templates and all proof modules. It rejects any
declaration whose transitive dependencies include axioms other than
`propext`, `Classical.choice` and `Quot.sound`. The instruction interpreters
use Std. The extraction retains its pinned translation libraries.

The audit finds all 303 value functions in theorem statements and reaches all 303
from `universal_non_destruction` through statement and proof dependencies. It counts extracted functions after filtering generated trait,
match and loop helpers. It counts names in theorem types separately from
functions reached from the master theorem through local declarations. It
requires 100% direct references and complete transitive reach.
The direct-reference count skips internal names and generated equation theorems.
A success hypothesis can still supply a direct reference. The count alone
does not establish a result for every input, termination or branch coverage.

### Behavioral specification review

The earlier review of 239 functions added or revised **52 public behavioral
statements**. Each contributes to `BoundaryGuarantees` and is a required
dependency of the main proof. The count includes three equivalent
restatements of exhaustive Boolean cases and excludes unchanged classifiers,
proof helpers and the conjunctions that group the results. A statement can
cover multiple functions, and a function can have several statements.

| Count | Earlier evidence | Current guarantee |
| ---: | --- | --- |
| 3 | `nop_classes` examples | `plain_spec`, `extended_spec` and `branch_class_spec` characterize the full opcode sets and branch masks. |
| 7 | Generated equations for six helpers | `smaller_spec` and `larger_spec` select the extrema. `prefixes_limit`, `prefixes_lock`, `operands_map` and `arm_literal_overlap` give rejection conditions. `emit_resume` proves checked resume arithmetic. |
| 4 | Layout capacity and last-emitter witnesses | `layout_bounds` bounds the count and consumed length. `emit_window`, `emitted_block` and `relocation_output` constrain the source read. |
| 3 | Entry validation, a tail offset and a branch witness | `validated_entry` connects the built bytes to the validated prefix. `intel_tail_offset` specifies the `E9` byte written at that offset. `arm_tail_branch` binds the first write to the little-endian input word. |
| 5 | Selected modes, partial stride and mapping bounds, copy examples and field projections | `select_modes`, `cache_stride`, `mapping_exact`, `mach_copy` and `protect_fields` bind the selected value, both cache fields, the acceptance predicate, the copy bit and all three protection getters. |
| 3 | Both Boolean cases enumerated | `map_private`, `fast_gpr_indices` and `signal_architecture` now quantify over the selector. |
| 5 | `retry_relro`, `recover_once` and `got_modes` | `slot_action_spec`, `exchange_result_spec`, `published_spec`, `reclaim_disabled` and `permitted_spec` cover retry decisions, error precedence, publication, disabled reclaim and policy admission. |
| 3 | `mutex_step_total`, `cleanup_pending` with `rx_precedence`, and the zero-depth case of `overflow_safe` | `mutex_step_result` constrains each action. `finish_spec` gives the status for every cleanup outcome. `release_spec` rejects zero and over-capacity depths and returns the predecessor otherwise. The existing `stack_full` covers reservation overflow. |
| 4 | `read_u32_bounds` and partial addressing facts | `read_u32_spec`, `x86_sib_spec`, `x86_is_trap_spec` and `x86_min_off_spec` specify byte order, register selection, trap detection and the exact stack floor. |
| 9 | Thirteen fixed stack examples | Nine quantified rules plus the existing width and register classifiers cover the cases listed below. |
| 6 | State and position bounds | `arm_wb_sound`, `arm_pair_op_sound`, `arm_single_op_sound`, `step_x86_sound`, `step_arm_sound` and `step_one_sound` carry the selected memory checks into accepted runs. |

## Instructions and control flow

The [instruction files](../verification/InlineHookCore/Isa) implement
byte-addressed little-endian memory, decoding, single steps and repeated
fetch and execution. Unsupported instructions set a fault flag. Memory
accesses assume mapped, ordinary memory. Privilege faults, asynchronous
exceptions and the concurrency of code publication are outside this semantics.

* AArch64 branch relocation connects the extracted function to execution
  for B and BL. The `arm_relocated_fetch` theorem derives the
  classification from the word loaded in memory. For the 19-bit and
  14-bit groups it reduces both steps to the same operation
  and destination with their respective fallthrough addresses. These
  groups include conditional, compare and test branches, literal loads
  and prefetch. ADR and ADRP preserve the destination register and
  reconstructed address, including page rounding. PACIASP takes a signing function, with identity as the
  default. This leaves key handling and authentication outside the proof.
* On x86-64, successful layout selects 1–32 steps and consumes at least
  the requested minimum. For a nonzero minimum, the last successful emitter
  produces the returned block and decodes a 1–15 byte instruction within
  the source slice.
  The instruction lemmas cover relative conditions, RIP operands, calls
  and the pre-entry jump. They do not establish that every emitted byte
  stream meets the instruction lemmas' hypotheses. The length decoder
  accepts more forms than the interpreter, including vector instructions.
* CALL pushes the following instruction address. BL writes it to x30.
  Relocation therefore changes these values. Branches inside an x86 block
  can also transfer to remapped instruction boundaries. Unconditional
  equality of all memory and register contents would be false.
* The [entry proofs](../verification/InlineHookCore/Isa/Thunks.lean)
  start with a successful extracted `thunk::build`. They use the extracted
  validator's slice comparisons to identify the bytes and reconstruct the
  two 64-bit addresses. The hypotheses require that the returned 80-byte
  array is loaded at its specified address and remains intact across
  scratch register spills, and that execution starts without a fault or
  halt. `intel_built_steps` fetches five instructions, saves R11 below
  the red zone, installs the site pointer in R11 and reaches the dispatcher
  with the original flags. `arm_built_steps` fetches seven instructions,
  saves X16, X17 and X30, loads the site and dispatcher into X16 and X17
  and branches to the dispatcher. Both results include the new stack pointer.
  The Arm validator also checks the tail prefix. The decoder identifies
  its three restore instructions.
  `fast_intel_steps` and `fast_arm_steps` start from a successful extracted
  `thunk::fast`. They reach dispatch in three and four steps respectively
  with the original SP and memory. The fast Intel body starts at 128. The
  fast Arm tail uses BTI at 64 and a branch at 68.
  The inline body is separate from the 80-byte array. The full x86 continuation
  starts at byte 116 and the body at 128. On Arm the tail starts at byte
  64. [Entry composition](../verification/InlineHookCore/Isa/EndToEnd.lean)
  joins the patched transfer and extracted thunk on both architectures.
  Arm uses the extracted branch encoder. Intel requires the loaded E9
  opcode and the resolved rel32 destination.

### Composition assumptions

`IntelPath` and `ArmPath` relate the initial machine state to an abstract
callback return state. Entry, spill and reload traces fetch from the
current memory. The linked external CALL or BL has a supplied displacement.
The proofs check its link, use the specified ABI return PC and frame
relations, and show where each dispatcher branches. Intel requires the
MOVAPS alignment conditions or the full frame location and a nonoverlapping
guard byte. The full dispatch theorem covers the non-nested callback route.
The return wrappers transfer separately to the shared dispatcher.

The body paths restore SP and reach the inline prologue. Override paths
reach the saved return address with the primary result present on arrival
at the stub. The callback contract supplies the selected destination.
The first relocated step is conditional on loading the relocated bytes.
For x86 the theorem uses the decoded canonical output and reports the
pushed link at the end of a relocated CALL. For Arm the extracted
relocator preserves the BL destination with a relocated X30, uses the
original conditional target or relocated fallthrough, and copies words
without a relocation target.

The two probe paths compose entry, dispatch and the continuation with
the relocated NOPs and the original suffix through byte 16. For sequential
Arm instructions, `arm_resume` establishes equality with the original
instruction after the branch back. `arm_conditional_path` takes one step
on the taken path and two on fallthrough. Both return the state produced
by the original B.cond at its own PC.

On Intel, `paired_execution` compares the decoded source with the installed
copy through canonical emission and validation. It allows different
instruction lengths and a supplied boundary map for internal transfers.
The external jump and call path uses the identity map. `intel_resume`
proves equality with sequential source execution at the resume address.
Its `Straight` premise checks the two decodings and offsets at every
instruction, including RIP operands and untaken conditional branches.
The trace must consume the exact original and emitted lengths, the
installed block must survive intervening writes and the final E9 must
resolve to the first untouched byte. The source execution starts with
the state at the prologue after dispatch.

These are conditional results. They do not derive the per-step fetches
from one initial disjoint layout, prove every x86 emission corresponds
to the original stream, or establish complete ABI preservation across
an arbitrary callback and arbitrary multi-instruction prologue.

## Dispatchers

The synchronization test assembles the same source through Rust
`global_asm!`, compares unresolved text byte for byte and checks RELA
offsets, kinds, names and addends on ELF. The ELF objects contain 20 Intel and 15 Arm
functions, including the bridge that passes the callee-saved carrier to fast
dispatch. The ELF tables cover 889 Intel bytes and 258 Arm words. The
Mach-O comparison covers 839 Intel bytes and 257 Arm words. It reads
the text and thread-local storage sections directly on Linux and macOS. The kernel checks the
decoded schedules, including both x86 save paths. The linker and its
choice of final addresses remain trusted.

The object check reads the hidden TLS symbol, section alignment, extent
and resolver references and compares them with each dispatcher's
`tlsLayout`. The `pt_tls_bound` theorems compute the byte count from
two words, four parallel arrays and an aligned guard field. The linked program
headers and dynamic symbols are checked separately by `tests/artifacts.sh`.

On x86, `call_alignment` proves that rounding RBP minus 2,696 down to a
64-byte boundary leaves room for the 2,688-byte state area below the
destination at RBP minus eight. The call pushes its link below the area.
`header_setup` executes the register moves, subtraction, mask, CLD and
eight forward zero stores. It checks R12, R14, RBP and the 64 bytes at
offset 512. `guard_release` checks the store through R14. The ABI requires
the dispatcher to preserve these callee-saved registers. Extended state
is opaque and assumes compatible save and restore masks.

Both `override_steps` results execute the synchronized override stubs
from memory, preserving the result present on arrival. The Arm full and
quick prefix proofs establish alignment immediately before the BL slot
under per-instruction fetch hypotheses. Intel integer halves use equality
of the current decoded instruction with the synchronized scan. The integer
halves preserve the vector bank on either side of the external call.
`saved_slice` handles arbitrary byte widths and `extended_roundtrip`
instantiates it for 2,688 bytes, assuming preservation of R12 and the
saved bytes. Establishing all dispatcher fetch and spill hypotheses
from a single initial disjoint memory layout remains open.

The frame proofs track the origin and lane of each saved stack byte.
A partial overwrite or a reload at the wrong offset loses the source register.
The kernel checks byte round trips and preservation outside the write range.
The Arm schedule places x0 through x30 at offsets 0 through 240, NZCV at
248, Q registers at 256 through 752, FPCR at 792 and FPSR at 796.
The original x16 and x17 reside at 768 and 776. The x86 check tracks
push and pop order, red-zone clearance and the opaque extended state
slot. It treats dispatch as a clobber and assumes saved slots survive.
These are symbolic transfer and alignment proofs. They do not yet prove
refinement to every memory write of the byte interpreter. A requested
override changes RAX or X0. Return probes can replace the return address
or LR. Exact preservation requires an unchanged frame and ABI-compliant
callback behavior.

Fast frame checks run over decoded instructions. They check the site or
return sentinel, frame pointer, SP used for PAC, saved argument order, pending return slot,
result replacement, callee-saved registers including the low halves of Arm
V8–V15, and final indirect target. The alignment lemma applies to arbitrary
64-bit incoming stack addresses with the ABI residue. The integer-state results quantify over any dispatcher that
preserves the vector bank. Separate disassembly checks inspect the optimized
archive for FP, SIMD and unexpected external calls. The shared objects have
their local symbols stripped. Callbacks remain the caller's responsibility.

The differential test links static programs at a known address
and supplies their .text sections to the same Lean fetch loops. It compares
selected registers, flags and the observation PC after native or emulated
execution. SP is compared with its expected restored value in Lean.
The tests sample instruction behavior and do not exercise every opcode,
the extended save area or every dispatcher route.

The return SP lemmas recover the caller's entry SP from the full and fast
spill areas. On x86 the return stub starts eight bytes above entry SP.
The saved integer frame therefore needs offsets 248 or 8. Arm uses 800,
128 or 64 bytes for full, fast or integer returns respectively. This also
recovers the modifier for authenticating the caller link.

## Live return probes

[Retention](../verification/InlineHookCore/Verification/Retention.lean)
proves that an accepted extracted `reserve_step` increments only below 22
and `release_step` recovers the previous depth. A full stack leaves the
original link in place. The extracted frame save and owning top read
recover the same site, SP, carrier and caller PC after wrapping bias
correction. The saved lane is represented by a snapshot. Preservation
of that lane by raw TLS and assembly accesses remains an ABI obligation.

The FFI publishes the reserved depth with a Release store. Decrement
uses AcqRel CAS with Acquire retry. The guard uses AcqRel exchange and
Release reset. The active increment is AcqRel. A Release
decrement pairs with the Acquire reclaim observation under external
quiescence. The graph tracks successful RMWs at their linearization
points. Each pin retains the published owner through callback changes.
The extracted reclaim decision and zero active observation imply the pin
list is empty. A caller must also exclude threads before increment, after
decrement, or holding old executable addresses. A zero count alone is
insufficient.

## Probe stubs, signals and publication

[Probe results](../verification/InlineHookCore/Verification/Probes.lean)
cover 16 bytes with or without ENDBR64 or BTI, no-op execution and the suffix
after a five-byte Intel or four-byte Arm patch. The Intel planner result is
conditional on the consumed length and landing offset. The Arm result assumes
the landing offset. Rust tests check actual acceptance. A universal acceptance
proof through both extracted decoding loops remains open. Single-byte Intel
NOP sequences require quiescence. Linux can establish it during live
publication. Atomic Intel windows contain one 5–8 byte instruction in
an aligned qword. Hotpatch padding has a separate contract.

[Interleaving](../verification/InlineHookCore/Verification/Interleaving.lean)
proves preservation of reserved outer slots under nested, normally returning
interruptions at arbitrary action boundaries. A fork drops peers and commutes
with finite hot-path action lists. This abstraction excludes nonlocal exits,
unbounded interruption, stalled callbacks, cold operations and reclamation
of counts inherited from vanished threads.

[Arm ordering](../verification/InlineHookCore/Verification/ArmMemoryModel.lean)
uses release, external reads-from, acquire and external from-read edges.
A reader that observes the release cannot also read the pre-initialization
field under the acyclicity condition. The cache proof assumes aligned atomic
word stores and inner-shareable maintenance. It proves intact old or new
fetches and a fresh fetch after reader synchronization. A writer-local ISB
alone leaves a remote prefetched old instruction possible. These results do
not establish hardware refinement or instantaneous global visibility.

## Extracted core

- A successful registry scan rules out a duplicate at every occupied index.
  Reservation advances the generation by one. Exhaustion fails closed.
  Removal clears the selected slot and preserves the epoch. Missing handles
  are rejected and a reclaimed lifecycle state has no outgoing transitions.
- The 128-byte entry slot and 384-byte body slot are disjoint. Each mapping
  belongs to one site. The allocator uses fixed, non-replacing mappings for
  inter-site exclusion. Accepted holes pass the exact branch predicate.
  On x86 the signed range starts at the next PC, five bytes after the opcode.
  On Arm both addresses must be word aligned and the byte displacement lies
  in [-134217728, 134217728).
- The GOT planner checks the 24-byte symbol stride, name window, load bias,
  pointer alignment and segment containment. The restore plan reverses the
  install pair. The actual atomic exchange remains in the ABI layer.
- A successful x86 plan backs up exactly the validated relocation's consumed
  bytes plus pre-entry padding, within 32 bytes. The atomic unpadded path
  needs one 5–8 byte instruction within an aligned qword. An Arm plan changes
  one aligned word and uses the extracted branch encoder.
- `intel_with_summary` connects both x86 plans to the saved byte sequence
  and restoration. At each position reached by the validator, a decoded
  terminal instruction ends exactly at the consumed length. `endbr64_skip`
  proves that a recognized ENDBR64 selects offset four unless overwrite is
  requested under quiescence with no pad. `endbr64_window` ties that offset
  to the patch address and the exact slice saved from the entry window.
- `ibt_active_spec` gives the exact field prefix and a whitespace-delimited
  token witness. A positive result or truncated feature field makes the
  visitor return an error. `RuntimeOrder` checks the Linux scan before
  `is_err`, its error result, and IBT call dominance at the overwrite retry
  on both x86 platforms. These checks assume accurate kernel reporting and
  propagation of visitor errors. They do not establish kernel CET enforcement
  or general operand dataflow through the runtime.

[Proof obligations](../verification/InlineHookCore/Verification/ProofObligations.lean)
import the [generated definitions](../verification/InlineHookCore/Extraction/Funs.lean).
The theorems quantify over arbitrary inputs of the extracted types, with
no test corpus or loop unwinding limit. Most are implications from success.
Those implications alone do not assert termination, acceptance of every valid encoding or
equivalence to an ISA specification.

- `delta_sound` proves signed fit and exact integer reconstruction for every
  accepted width from 1 through 64.
- Arm relocation requires aligned addresses and copies accepted
  non-PC-relative words unchanged. For the scaled immediate classes it
  preserves bits outside the mask and uses an in-range displacement to the
  original target. Validation preserves the decoded target and all bits
  outside the class mask, including the split ADR and ADRP immediate.
- Every accepted x86 decode consumes 1–15 bytes within its slice. Short
  jumps and conditions expand to five and six bytes. Successful nonempty
  relocation planning reserves five bytes in the 256-byte buffer. Hotpatch
  validation requires five padding bytes, an even PC and a two-byte decode.
- The x86 validator requires positive in-bounds lengths. Its target check
  requires equality to the expected address and exact rel32 reconstruction.
  This does not prove every step of internal target remapping.
- An accepted ELF segment read starts at the address minus the segment
  base and returns exactly the requested length inside the slice. Accepted
  thunk validation requires at least 38 bytes on x86 or 80 on Arm.
- Every depth below 22 reserves the next depth and checked subtraction
  recovers the original depth. All greater or equal depths are rejected.
  Reclamation succeeds exactly for a disabled site, asserted quiescence
  and zero active calls.

[Parsing](../verification/InlineHookCore/Verification/Parsing.lean) adds
ELF read widths, header extent, relocation record arithmetic, load bias
and segment bounds, mapping spans and auxiliary vector pairs. Extraction includes both stack update functions. The FFI executes the
atomic retries and supplies raw loader slices. Debug formatting is excluded. The safe loaded-image search is extracted. New results cover the following extracted paths.

- [Pages](../verification/InlineHookCore/Verification/Pages.lean) proves
  that a successful `layout::pages` result covers the requested bytes and
  lies within every other aligned cover. This implies uniqueness.
- [Landing](../verification/InlineHookCore/Verification/Landing.lean)
  derives an inductive description of the actual iterator prefix. BTI
  preserves the signing state. PACIASP can only change false to true.
  A successful stop excludes both PAC forms and all four BTI words.
- [Registry](../verification/InlineHookCore/Verification/Registry.lean)
  covers arbitrary serialized histories of successful mutations and
  lookups from an empty generation array. A removed generation cannot
  be found or removed again. Occupancy is bounded by 1,024 and conflicting
  reservations cannot succeed. The conflict key is a target for inline
  requests and a slot address for GOT requests.
- [StackArgs](../verification/InlineHookCore/Verification/StackArgs.lean) checks
  selected properties of the conservative `stack_args::register_only` static
  analyzer used to automatically select `IH_STACK_FRAME` on inline return-probe
  attaches. It proves the exact opcode sets and ranges for `is_x86_grp`,
  `is_x86_vec`, `is_x86_noop` and `is_x86_byte_op`, and the mask and field
  tests for `is_arm_reg_alu`. These are classifier results. The analyzer
  proofs are partial-correctness statements taking
  `f ... = ok ...` as a hypothesis: overflow-checked stack-interval containment
  (`range_ok_sound`), SIB-index and segment-override rejection
  (`mem_access_sound`), spilled caller-FP isolation and overwrite rules
  (`mem_load_sound`, `mem_store_sound` for both FP and non-FP stores),
  red-zone/step invariants (`x86_min_off_spec`, `step_x86_sound`,
  `step_arm_sound`; direct `call`/`bl` instructions fail closed in both step
  functions), worklist and seen-table invariants (`push_target_sound`),
  multi-step worklist exhaustion from the exact entry state `z`
  (`register_only_loop_sound` and `register_only_sound` witnessing
  `1 <= steps <= 256` `AcceptedRun` steps to `wl = 0` and `cont = false`).
  For a continuing step with no branch target, `SafeStep` carries `X86Memory` or `ArmMemory`. These connect ordinary
  x86 ModR/M memory operands (excluding NOP and LEA) and Arm pair and immediate
  transfers to the analyzer's access checks. The result is the non-stack
  sentinel `(0,0)` or a nonempty interval from the applicable stack floor
  through at most entry SP. This leaves implicit accesses and other forms
  outside the interval claim.

  `reject_stack_interval` covers caller-stack reads and accesses below the
  floor, including the post-call red zone. `reject_sp_in_sib_index`,
  `reject_saved_fp_leak`, `reject_sp_escape_mov` and `reject_x86_stack_imul_fp`
  quantify over states and operands. `reject_arm_prfm`, `reject_arm_str_reg_x29`,
  `arm_prfm_lit_preserves` and `reject_arm_multi` use instruction fields and
  dispatch conditions for prefetch, register-offset stores, literal prefetch
  and unhandled forms including CASP and ST64B. The general width and register
  classifiers subsume the FXSAVE, bit-test, XPACI and MTE examples. Separate
  rejection proofs cover EVEX compressed displacement and non-`/1` memory
  forms of `0x0f 0xc7`. [RuntimeOrder](../verification/InlineHookCore/Verification/RuntimeOrder.lean)
  additionally proves `alloc_site_pages` precedes `auto_frame` across all
  platform `prepare` graphs. **Trusted boundary**: correspondence between the
  per-opcode abstract decode/transfer rules in `step_x86`/`step_arm` and
  hardware x86-64/AArch64 execution semantics, together with the standard
  SysV/AAPCS64 balanced-`SP` `call`/`bl` ABI assumption (excluding non-ABI
  `call +0; pop` thunks), sits outside the Lean proof and is validated by
  adversarial unit and live tests.
- `remap_checked` reconstructs a paired path of whole decoded instructions
  from offset zero to the exact requested internal boundary. Internal
  RIP-relative data references cannot pass this remapping check.

[Loaded](../verification/InlineHookCore/Verification/Loaded.lean) follows
successful `Image::find` calls to a DT_NULL entry in the first 4,096 records
and a matching relocation. Reads fit a supplied segment. The symbol index
is below the supplied limit, its full 24-byte record is readable, the
name offset is in range and the slot is an aligned checked sum. Without
a SysV hash the limit is UINT64_MAX. GNU hash alone does not establish
a precise symbol count. The caller must provide truthful segment slices.

The x86 validator repeats relocation for the claimed source span before
independent decoding. `corruption_rejected` rules out acceptance of an
incorrect length, truncation or any difference inside the emitted prefix
for the same source, addresses and consumed length. It leaves unused array
padding unconstrained. This adds work on installation. `validated_execution`
connects the installed bytes to a step decoded from the canonical block.
`emitted_control` gives branch, call, NOP and RIP-relative effects conditional
on the decoded operation. A general proof that the emitter always chooses
the intended operation and target remains open.

## Release linkage and trusted boundary

Both ABI packages compile the same `no_std` sources in `src/` with no
external runtime dependencies. Unsafe Rust is confined to `src/sys/`. Direct Rust
consumers supply the panic handler and control final link settings. The
following checks cover the standalone C libraries. Their panic handler references the
deliberately undefined `ih_unreachable_panic`. Release LTO must eliminate
every reachable path to it for the shared link with `--no-undefined` to
succeed. An archive alone does not resolve references. The tests inspect
the symbol tables and link the archive into real executables using all ten
APIs. This evidence applies to the optimized artifacts, not debug builds,
undefined behavior, hardware faults or user callbacks.

```sh
./tests/run.sh && ./tests/artifacts.sh
./tests/run.sh aarch64 && ./tests/artifacts.sh aarch64
objdump -dr --disassemble=ih_dispatch target/release/libinline_hook.a
aarch64-linux-gnu-objdump -dr --disassemble=ih_dispatch target/aarch64-unknown-linux-gnu/release/libinline_hook.a
readelf --debug-dump=frames target/release/libinline_hook.so
readelf --debug-dump=frames target/aarch64-unknown-linux-gnu/release/libinline_hook.so
```

Both shared objects export exactly the ten functions in
[exports.map](../bindings/c/exports.map). The artifact checks require only libc
and the platform loader, initial-exec TLS without `__tls_get_addr`, and
GLIBC versions 2.2.5 or 2.14 on x86-64 and 2.17 on AArch64. TLS contains
a guard and depth at offsets 0 and 8. A common 592-byte layout on both
architectures places 22 return PCs at 16, `u16` site indices at 192, the save
guard at 236, predecessor registers at 240 (`+224` from the return base) and
saved SPs at 416, supporting up to 1,024 retained sites.
The compile-time assertions in `src/sys/mod.rs` check the 592-byte TLS size,
the absolute save guard offset (236) and the distance from `returns` to
`previous` (224). The other field offsets follow from the declared layout.
`check_asm_proof_sync.py` compares assembled text with the proof tables and
checks unwind metadata and TLS storage, including exactly 592 bytes for
ELF `PT_TLS.p_memsz` and Mach-O `__thread_bss`. It does not compare individual
assembly constants with Rust field offsets.
With `GLIBC_TUNABLES` unset, the late-load test loads a separate DSO
requiring 1,000 bytes of initial-exec TLS before loading the hook library
and exercising all six mode and hook combinations.

Trusted components include the compiler, linker, kernel, raw mappings,
syscalls, callback ABI, TLS implementation and cache maintenance. The
AArch64 release targets CPUs with FEAT_LSE (Armv8.1-A atomics).
Stable Rust 1.98.1 emits inline LSE instructions with `+lse`. The release
check rejects `getauxval` and out-of-line atomic calls in the integer path.
## Unwinding and operating system contracts

A pending return carries a TLS pointer in R15 or X28. By default the installed
PC is four bytes inside its stub. The ELF CIE marks a signal frame so that
phase two can distinguish the synthetic frame from the caller at the
same CFA. The initial CFA is SP+0. DWARF expressions load the call-site
PC at carrier+0 and the previous carrier at +224. The saved PC is one
byte before the return address, selecting the protected call range.
Normal returns add the byte back. On Linux x86-64, libunwind.so.8
requires ordinary CFI because it resumes a signal frame as a kernel
signal context. If both weak exception symbols resolve to its provider,
the dispatcher uses an unbiased PC and the adjacent ordinary FDE.
This selection adds no required shared library. The assembly check
inspects all 35 ELF FDE ranges and compares initial rules on all three
return stubs and their Intel alternatives against the Lean rows. Mach-O checks cover text, TLS, `__TEXT,__eh_frame` DWARF CIE/FDE unwind rows, and
`__LD,__compact_unwind` DWARF mode flags on both `x86_64-apple-darwin` and
`aarch64-apple-darwin`, synced against `darwinUnwindRow` and `darwinCompactUnwindMode`
in Lean 4. Native macOS CI (`tests/c/macos_unwind.cpp`) exercises C++ exception
unwinding (shallow and deep recursion exceeding TLS depth) and `setjmp`/`longjmp`
across all three ABI modes (`Full`, `IH_FAST_ABI`, `IH_INT_ONLY`).
Edge assembly stubs (`ih_tls_address`, `ih_bridge`, `ih_return_offset`,
`ih_plain_*_return`) and the Mach-O dispatcher decomposition (`darwinCode`) are
verified in `X86Dispatcher` and `AArch64Dispatcher`.
`check_asm_proof_sync.py` compares the assembled dispatcher bytes and unwind
records. The OS adapters enforce a separate typed interface.

### Protection and shared resources

`OS.verified_protect` unfolds the extracted `VerifiedProtect::new`.
For every successful request it proves nonempty input, checked rounding,
representable endpoints, and matching accessor values. `minimal_pages`
identifies the smallest aligned cover. If the new mask omits execute,
every PC in the supplied half-open execution range lies outside that
cover. This includes partial overlap at either end. `VM_PROT_COPY`
preserves the execute bit. `OS.page_disjoint` proves the corresponding
preflight result for an RW request.

Linux bounds the writable interval by the linker symbols for `vh_patch`.
The release build inlines the raw protection calls and cache maintenance
into the patch routine. Darwin uses the entire linked `__TEXT,__text`
section. Static clients should place hook targets in a separate executable
section on isolated pages. Rounding the target outwards includes every
page it shares with the execution range. Darwin resolves the three VM
and cache routines before changing permissions and checks their containing
regions before removing execute. Both backends pass a validated request to the raw protection operation. Tests check for refusal before decoding,
a cleared output handle, unchanged bytes, and subsequent normal operation.

`OS.boundary_trace` preserves executable critical PCs, readable and
unchanged protected slots, the saved signal mask, and exclusive ownership
of a temporary close-on-exec descriptor. Closing that descriptor and
restoring the mask recover the host views. `OS.exchange_disjoint`
excludes executable critical PCs from writable slot exchanges.
`OS.relro_restored` establishes read-only access at the slot after a
successful restore. The proof assumes serialized control, caller ownership
of replacement slots, accurate page size and linker bounds, stable symbol
resolution, and the specified syscall effects. It does not establish
progress of a failed kernel restore or binary refinement of the adapter.

[Boundary proofs](../verification/InlineHookCore/Verification/Boundary.lean)
cover SP pruning, register masks, permission and slot decisions, syscall
numbers and argument order. A strictly lower saved SP is bypassed on
entry. Equal SP retains a tail call with the same carrier. A normal
return discards intervening records until it reaches its owner. A bypass
drops its active reference without calling leave. Cleanup requires a
subsequent dispatch on the same downward-growing stack. A thread exiting
before cleanup can pin a site. Raw callbacks must return normally.
Unwinding inside generated relocation code is outside the contract.

Linux uses RAX or X8 for the syscall number and RAX or X0 for the result.
The object checks reject imports of heap allocation and errno accessors.
The raw syscall proof assumes kernel writes stay within supplied ranges
disjoint from host allocator state and errno. Linux procfs reads use
O_CLOEXEC and stack buffers without temporary mappings. The line reader
uses a 512-byte read chunk and a 512-byte line prefix. Only `with_proc`
constructs a private `ProcFd`, after rejecting descriptors below three.
Task start time uses a zeroed 512-byte buffer and at most 64 reads,
including interruptions and short reads. Parsing at EOF or a full buffer
preserves embedded newlines in the task name.
Kernel behavior, loader pointer validity and system-library internals remain trusted.
Quiescent text writes and fresh code use RW then RX. Live installation and
its restoration explicitly require transient RWX. On x86-64, aligned 5–8 byte single-instruction
windows publish via one hardware-atomic qword store (`AtomicSafe`, zero caller
quiescence obligation). For Linux cooperative publication on either ISA,
`CompleteSnapshot` requires exactly one saved PC per live thread other than
writer 0. The IDs must match the kernel's live-thread set for that generation,
and the parked case requires a nonempty snapshot. `LiveSafe` establishes a
masked writer and, for each live sibling, a matching parked PC outside the
half-open window via the extracted `pc_disjoint` predicate. The proof assumes
accurate kernel observations, continued parking through the flush, the signal
frame ABI, signal delivery, futex behavior and synchronization on signal
return. It does not verify the raw syscall implementation. The caller
excludes foreign `CLONE_VM` executors and suspended signal or fiber
continuations inside the patch window (`noForeignExecutor` and
`noSuspendedPatchPC`). A failed restore after publication
retains a disabled handle. Restoration of an already exchanged RELRO
slot can be retried. Darwin first requests ordinary permissions, then
tries VM_PROT_COPY for a denied write and checks the resulting mapping.
Darwin ih_got_find returns ENOTSUP (-95) for valid arguments and clears
the output. Supply an embedding-resolved unsigned slot for ih_got_attach.

Run `tests/langs/run_all.sh` on Linux for C, C++, Rust, Go, Python, Node
and OpenJDK across all three modes. C tests include a 16 KiB pthread,
a thread-local protection denial and a synthetic cyclic loader list.
C++ and Rust exercise exceptions from the observed function with and
without pending return callbacks. The other runtimes observe libc through
a private slot. The AArch64 runner repeats the C++ checks under QEMU.
See the [caller contract](bpftime-integration.md).
