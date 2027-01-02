# bpftime attach integration

The upstream files reviewed are `attach/base_attach_impl/base_attach_impl.hpp`,
`bpftime_pt_regs.hpp`, and the headers, sources and tests in
`attach/frida_uprobe_attach_impl/`. The design follows
[bpftime#1419](https://github.com/eunomia-bpf/bpftime/issues/1419) and its
[#1412](https://github.com/eunomia-bpf/bpftime/issues/1412) and
[#1417](https://github.com/eunomia-bpf/bpftime/issues/1417) audits. No bpftime source
is changed by this repository.

An implementation of `base_attach_impl` can keep one `ih_site*` and one
callback bundle per resolved function address. Continue resolving ELF file offsets,
symbols and modules in bpftime; this library accepts process virtual addresses.
A Rust attach backend can depend directly on the same implementation as the
C libraries. Point the dependency in `attach/inline_hook_attach_impl/Cargo.toml`
at the root of the submodule.

```toml
[target.'cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))'.dependencies]
verihook = { path = "../../third_party/bpftime-inline-hook" }
```

When moving to the root crate, run
`cargo build --offline --release -p bpftime_inline_hook` once in bpftime and
commit the resulting `Cargo.lock` update with the submodule pin. Subsequent
builds can use `--locked`.

Import `Context`, `Options`, `Callback`, the `IH_*` flags and the unsafe `ih_*` functions
from `verihook`. Store the opaque handle as `*mut verihook::Site` separately
from the listener bundle. Pass the bundle through `Options::user` and cast
the callback's `*mut c_void` back to that type. Each callback field accepts
`Some(callback)` or `None`. The final binary or library supplies the panic
handler. Link the engine once. This replaces the duplicate declarations
and patched archive build. The host's registration API remains separate.
Keep test doubles local to the adapter to avoid duplicate `ih_*` symbols.

C consumers can link the static archive or load the shared library with
enough static TLS available. Include `include/inline_hook.h`. The only system ABI
requirements are Linux with glibc-compatible initial-exec TLS, loader metadata and C memory
routines. The backend does not call an errno accessor. The library crates use `no_std`
and have no external runtime dependencies.

| bpftime operation | Backend operation |
| --- | --- |
| `ATTACH_UPROBE` (6) | `ih_options.entry` |
| `ATTACH_URETPROBE` (7) | `ih_options.leave` or `ih_set_leave(site, callback)` |
| `ATTACH_UPROBE_OVERRIDE` (1008) | `ih_options.replace`; set `overridden=1` only if the BPF helper requests it |
| `ATTACH_UREPLACE` (1009) | `ih_options.replace`; always set `overridden=1` and `override_value` |
| `detach_by_id` | Disable the corresponding listener in the embedding bundle; `ih_detach` when none remain |
| Final destruction | Establish external quiescence, then `ih_reclaim_quiescent`; free the bundle afterwards |

Inline and GOT hooks share 16,384 registry slots per process. A detached
site still occupies its slot until `ih_reclaim_quiescent` succeeds. When
the registry is full, a new distinct target returns `-ENOSPC` (`-28`).

Leave `ih_options.leave` null until the first return listener arrives. Publish
that callback with `ih_set_leave` and clear it with `ih_set_leave(site, NULL)`
when the last listener goes away. Serialize these calls with other control
operations. The update can race with hits. Entry samples the callback after
entry and replace, then a reserved return samples it again. A null observation
on return suppresses the callback and still releases the frame. A callback
already selected can run after the update. Keep its code and data alive
until quiescence. The x86 shadow-stack check runs for every non-null update.

Entry-only targets retain the caller's link and may exit nonlocally once
dispatch has finished. Clearing leave cannot undo an existing return stub.
On Linux an observed function may unwind through a pending return stub.
A skipped leave is discarded at the next suitable dispatch on that thread.
Keep the site alive until this happens. The dispatcher uses R15 or X28 as a
callee-saved carrier while the return is pending. Code that depends on an
incoming private value in that register is outside the ABI contract.
Entry, replace and the user pointer stay fixed. If several BPF links share a
function, bpftime must implement their listener collection and its lifetime
protocol. Do not mutate a vector that callbacks are traversing. Re-enable the
same bundle with `ih_enable`. Changing the bundle requires quiescent reclamation
and a new attach. Serialize cold attach/reclaim operations in the manager and exclude all
other uses of a handle during reclamation. A reclaimed handle is invalid.
`ih_enable` and `ih_detach` can race with callers; they do not wait for callbacks.

Use the default register contract for a complete snapshot. With either fast flag,
the entry argument registers, result, IP and SP have portable values. Both modes
also expose the live frame pointer in `gpr[6]` (x86) or `gpr[29]` (arm64), and
live SP in `gpr[7]` or `gpr[31]`. Return callbacks retain the original entry SP
in the separate `sp` field. Other GPR slots and flags remain zero.
See [calling-convention tiers](../README.md#core-features--primitives) for restrictions.

Convert the full callback snapshot into bpftime's existing `pt_regs` rather than
forwarding the original through a C function-pointer cast. On x86, `gpr[0..16]`
is `ax,bx,cx,dx,si,di,bp,sp,r8,r9,r10,r11,r12,r13,r14,r15`; `flags` and `ip`
are separate. Initialize `pt_regs` to zero and synthesize x86 user selectors
`cs=0x33`, `ss=0x2b`, matching the current upstream conversion. On arm64 it is `x0..x30,sp`; `flags` contains NZCV; clear the low four PSTATE mode bits for EL0t. `args` exposes
six x86 or eight arm64 integer argument registers, and `retval` is RAX or X0.
During a leave callback, `ih_saved_return_pc()` returns the caller's original
return address with the unwind bias removed. It returns zero outside leave.
To translate outer redirected return-stub addresses while walking a thread's
frame chain inside any callback, pass each frame's return address, a lower
bound `min_sp` (`c.sp` for the top slot or `fp + 1` for walked frames), and a
monotonic `cursor` initialized to `SIZE_MAX` to `ih_resolve_return_pc()`.
Outside callbacks or when no pending frame matches, it returns `pc` unchanged
without advancing `cursor`.
On return, the separate `sp` field identifies the original entry stack; other registers are the exit
snapshot. No argument count is inferred, so x86 `args[6..8]` are zero. For stack
arguments, use the saved entry stack according to the target's calling convention.
FP/vector arguments continue through the assembly unchanged; their values are
not currently exposed in the callback structure. Snapshot mutations are ignored
except `overridden` and `override_value` during entry/replace.

Install bpftime's `curr_thread_override_return_callback` with a scope guard for
that callback invocation. Its `ctx` can point to the current `ih_context`:

```cpp
static void set_override(void *raw, uint64_t, uint64_t value) noexcept {
    auto *ctx = static_cast<ih_context *>(raw);
    ctx->override_value = value;
    ctx->overridden = 1;
}
```

Restore the previous helper binding when the callback returns. Do not store this
scratch on the shared function entry. Use the existing callback-depth scope for
BPF helper state. The backend independently suppresses callback-induced reentry,
including signals arriving while a callback runs. Suppressed calls execute the
original and do not acquire a return frame. At depth 22, additional return probes
are skipped; their original calls still run. An override skips both the original
function and that invocation's return callback. Return callbacks observe values;
return-value replacement is currently an entry/replace operation only.

First attachment has two explicit modes. `IH_QUIESCENT` requires the manager to
exclude execution of the entire target page(s) while permissions change
RX -> RW -> RX. `IH_LIVE` requires no caller-established quiescence and keeps
the target executable through RX -> RWX -> RX. Kernel denial returns an error;
there is no fallback that removes execute permission from concurrent callers.
Generated trampoline code remains W^X in both modes. Zero flags return `-95`.
Unknown bits and mutually exclusive combinations return `-22`.

The x86 relocator rejects LOCK (including valid atomic updates), repeated
prefix groups, a prefix after REX, indirect calls, and instructions longer
than 15 bytes. A longer window remains valid when each instruction fits.

The atomic x86-64 path preserves ENDBR64. A single 5–8 byte instruction
that fits in one aligned qword is replaced by an atomic store preserving
neighboring bytes. Live AArch64 preserves BTI and PACIASP and installs an
aligned four-byte B followed by cache maintenance. A NOP, B, BL or BRK can
be replaced concurrently. These paths and x86 hotpatching send no signals.
Darwin requires a concurrent patch window for `IH_LIVE`.

For x86-64 entries starting with ENDBR64, planning first tries the five-byte
jump at offset four, including the Linux cooperative retry. Only an
unsupported plan can trigger an IBT check. If fewer than five relocatable
bytes remain through the return, `IH_QUIESCENT` or cooperative Linux
`IH_LIVE` can include ENDBR64 in the patch. Linux rejects this retry on
an `ibt` token in `x86_Thread_features:`, a truncated feature line or a
`/proc/self/status` read error. Darwin x86-64 has no IBT. The retry never
uses a hotpatch pad or a GOT slot. The full 32-byte entry window must still
be readable. Reclaim restores the original bytes.

On BTI-capable Linux AArch64 systems the writer reads the target VMA's
`VmFlags` in `/proc/self/smaps` before changing permissions. A guarded page
keeps `PROT_BTI` during a live write and regains it on every RX restore,
including reclaim. If the writer cannot determine the attribute, attachment
fails before modifying the page.

Under `bpftime`'s default `LD_PRELOAD` integration contract, default `IH_LIVE` attaches only to atomic prologues or single-threaded processes and returns `-EOPNOTSUPP` on multi-threaded non-atomic prologues so it never installs real-time signal handlers or parks sibling threads (`bpftime/attach/inline_hook_attach_impl` enforces this gate before calling `ih_attach`; `BPFTIME_INLINE_HOOK_QUIESCENT=1` remains fallback-only). In standalone `verihook`, other relocatable Linux entries can still enter cooperative publication when not gated by the embedder. Examples
include GCC's five one-byte NOPs, short x86 pushes and Arm STP or SUB.
The writer blocks maskable signals before cooperative publication. Failure
to block them skips the commit. If `/proc/self/status` reports one thread,
the writer handles any pending cleanup and commits directly. Otherwise it
probes `FUTEX_WAIT_PRIVATE` with a mismatched word and a zero timeout.
If the probe fails, including with `EPERM` or `ENOSYS`, the writer first
retries pending `DRAINING` cleanup or restores a borrowed disposition
inherited across `fork()`. The writer returns any cleanup error, otherwise
`-EOPNOTSUPP`, without installing a new handler or changing text.
If the probe succeeds, the writer borrows the highest available signal
from 64 down to 37 with disposition `SIG_DFL`.

Each sibling must permit `gettid`, `tgkill(pid, tid, 0)`, `futex`,
`sched_yield` and `rt_sigreturn`. The writer's probe cannot detect a
different seccomp filter on a sibling. The handler uses `gettid` to find
its slot, records the interrupted PC and parks without opening files.
If `gettid` fails, the handler returns without publishing a PC or a leaving
acknowledgement. The writer cannot commit on that missing acknowledgement.
Cleanup can stay in `DRAINING` until the thread exits or its slot can be
retired safely.

The writer reads `Threads:` in `/proc/self/status` before and after a fresh
`/proc/self/task` scan. Both counts must equal the number of parked siblings
plus the writer. The scan must find the same siblings and no new TIDs.
If a PC falls anywhere in the displaced bytes, the writer releases everyone
and retries. Once the window is clear it publishes and flushes the patch,
restores RX and wakes the siblings. Signal return synchronizes their
instruction streams.

For each selected signal the writer makes up to 16 attempts, sending at
most one signal per invited sibling per attempt. It can try a lower signal
when a sibling masks the selected one. All 28 candidate signals share the
same 90 ms publication deadline.
The handler uses `SA_RESTART`, but Linux does not restart `epoll_wait`,
`poll`, `select`, `nanosleep`, `clock_nanosleep`, `io_getevents`, `sigtimedwait`
or socket receives with `SO_RCVTIMEO` after a signal interrupts them.
Sibling threads should handle `EINTR` and early returns from `sleep` (see
[signal(7)](https://man7.org/linux/man-pages/man7/signal.7.html)).

Each attempt allows up to 1,024 sibling slots and eight scans.
Immediately before committing, `commit_if_parked` rechecks the slots and
requires a clock sample strictly before the deadline. Exclusion relies on
bounded sibling sleeps lasting through the write and flush. At full length,
`PARK_MAX_WAITS × PARK_SLICE_NS` is 65,536 × 5 ms = 327.68 s. A zombie
writer that still answers `tgkill` cannot extend the iteration cap. Early
wakes, interruptions or syscall failures can shorten this interval. The
writer can stall after the final check. The post-commit scan detects a
sibling marked as leaving, but cannot undo an escape. This protocol has
no unbounded kernel stop-the-world barrier.

A blocked signal or persistent PC conflict
can return `-16`. No free signal or insufficient slots returns `-95`.
Both leave the target untouched. The writer checks each sibling's signal
mask before sending. Every accepted send keeps its slot until the thread
exits or the handler acknowledges release and returns. The writer checks
that the kernel reports the signal unblocked again. If the sibling itself
later retries cleanup, reaching that call after acknowledgement proves it
has already returned, even with the writer's signal mask in effect.
The writer allows up to 100 ms after wakeup to drain the round, even when
publication timed out. Scheduling and syscall latency can extend these waits.

The writer restores the previous disposition only after draining all sends.
If draining or restoration fails, the gate enters `DRAINING` and the call
returns `-5` (`EIO`) unless RX restoration also failed, in which case the
RX error takes precedence. Later cooperative calls retry cleanup and return
`-16` (`EBUSY`) while it remains incomplete. Keep the library loaded and
the signal reserved until recovery completes. Normal rendezvous resumes
as soon as all slots drain and the disposition is restored.
If a sibling leaves during publication, the call also reports `EIO` or the
RX error even when cleanup succeeds. On error, a non-null output handle means
the patch was published and the site remains disabled. Retain that handle
for quiescent reclamation.

After a successful mask operation the writer attempts to restore its old
mask even on a failed commit. If publication otherwise succeeded, a failed
`rt_sigprocmask(SIG_SETMASK)` returns its negative error with the disabled
handle. An earlier publication or commit error takes precedence. A failed
restore can leave the writer's mask changed. The caller must ensure its
policy permits restoration.

Serialize cold calls and changes to signal dispositions. Keep the borrowed
signal available for delivery on every sibling and unused by the application,
including signal waiters. Exclude foreign `CLONE_VM` executors, branches into
the interior of the displaced window and suspended signal or fiber contexts
that could resume there. The handshake inspects only each thread's current
interrupted PC.

Detach retains executable code and callback state. Even zero active callbacks
cannot prove that no thread is between the target branch and the counter
increment, or still in the final instructions after a decrement. Only the caller
can establish final quiescence. Exclude future entries, parked target functions,
return stubs, signal handlers, and threads executing the shared dispatcher before
calling reclaim. For `IH_LIVE`, reclaim restores the original bytes under RWX,
so unrelated code on the same page can keep running. For `IH_QUIESCENT`,
reclaim uses RW, so quiesce all code on the affected pages, including thread
exit paths. If you cannot establish quiescence, leave the site mapped.
An in-flight return produces `-16`. This check alone cannot establish
quiescence.
Keep the target DSO, backend DSO, callbacks and user data alive until reclaim.

Hook execution, enable and detach work in a fork child with the calling
thread's inherited TLS. Exclude fork during initial publication, including
signal cleanup, and final reclaim: `attach` and `toggle` (`State::Reclaimed`)
call `MutexGuard::mark_dirty()` before `reserve`/`change` and hold `DIRTY`
until `MutexGuard::drop()`, so a child forked mid-transaction observes `DIRTY`
and fails closed (`POISONED_U64`) instead of taking over a half-applied slot.
Recovery by foreign PID assumes the previous owner is in another address space;
`CLONE_VM` without `CLONE_THREAD` is outside the contract. Callback code and its external state
must independently be fork-safe and async-signal-safe. A fork may strand counts from vanished
threads. The child can disable the site and retain it until process exit.
The backend has no PID cache or shared-memory owner to reset. It makes no
PID query on a hit. Keep the host descriptor table stable during cold
operations. A procfs open that obtains a descriptor below three closes it
immediately and fails with `-9`. Never allocate, perform stdio, throw, longjmp,
or change threads/stacks from a callback. Initial-exec TLS uses 592 bytes
per thread on both architectures. Late `dlopen` succeeds with glibc's
default surplus after a 1,000-byte initial-exec TLS fixture loads in the
integration tests. Other libraries can exhaust the remaining space.
Full x86 dispatch uses up to 2,759 bytes below the saved register frame for
alignment, destination and extended state. Budget additional stack space for
dispatch, callbacks and signal handlers.

Failures return negative Linux-style errors. Decoder/relocator/validator errors
leave target bytes unchanged. If restoring RX permissions fails after patching,
`ih_attach` returns the error **and a non-null handle**; keep that recovery handle
and repair page permissions before permitting execution. Reclaim likewise keeps
its handle if restoring RX fails. Never discard a non-null handle on an error.
No error path prints or calls abort.

Current limits: Linux x86_64 SysV and ordinary AAPCS64; integer/pointer override
only. There is no SVE/SME or AMX callback ABI. Avoid arbitrary
mid-function hooks, incoming branches into overwritten bytes, or call/pop PC
materialization. x86 return hooks are rejected when kernel shadow-stack status
is active. Active IBT landing pads are retained. Entry continuations restore SP after
the final indirect jump. Return dispatch resumes through the saved
address with a stack adjustment. ARM BTI and PACIASP are retained; signed return-stub pointers use the
original SP and PACA availability from auxv. The entry selector skips up to
two pads and rejects PACIBSP and repeated PACIASP within the inspected prefix.
Out-of-range relocations and ordinary short entries without enough
relocatable bytes fail closed.

## eBPF DWARF stack-delta unwinding (`IH_STACK_FRAME`)

The default return-probe stubs use zero-delta `DW_CFA_expression` rules keyed by
`r15` (x86-64) or `x28` (AArch64), which full DWARF unwinders (`libunwind`, `gdb`,
C++ EH) follow across nested frames without shifting `SP`. eBPF stack-delta
unwinders (such as `opentelemetry-ebpf-profiler`) only track `(PC, SP, FP, RA)`
and reject `DW_CFA_expression`.

Pass `IH_STACK_FRAME` (`32`, combinable with `Full`, `IH_FAST_ABI`, or
`IH_INT_ONLY` on both x86-64 and AArch64) to allocate a standard 16-byte ABI
return frame (`[sp-8] = caller_fp`, `[sp-16] = stub` on x86-64;
`stp x29, x30, [sp, #-16]!` on AArch64) with plain `.eh_frame` rules
(`CFA = sp + 16`, `FP = CFA - 16`, `RA = CFA - 8`, no `.cfi_signal_frame`, no
`DW_CFA_expression`, zero `r15`/`x28` dependence). This preserves `PT_TLS` at
592 bytes and supports PAC/BTI/CET, recursion, `longjmp`, and C++ exception
unwinding. Because it pushes 16 bytes below the caller's frame, `IH_STACK_FRAME` is only
valid for targets that do not read stack-passed arguments above entry `SP`.
When `IH_STACK_FRAME` is omitted, `ih_attach` runs the conservative static
analyzer (`stack_args::register_only`, which has partial-correctness helper
lemmas plus `AcceptedRun`/`SafeStep` worklist-exhaustion proofs in Lean 4; see
[verification.md](verification.md#extracted-core) for what is proved vs. the
TCB) over the target code window and automatically selects `IH_STACK_FRAME`
when the bounded CFG pass accepts all reachable paths; targets that contain
direct `call`/`bl` instructions, may read above entry `SP`, take variadic/stack
arguments, escape `SP`/`FP`, or contain unmodeled instructions fail closed to
the default zero-delta TLS-carrier mode. Explicit `IH_STACK_FRAME` skips the analyzer and
forces the 16-byte frame mode unconditionally.

## Pre-entry padding and GOT callbacks

On x86, `IH_LIVE | IH_HOTPATCH` requires one aligned two-byte instruction
that decodes as non-relative and non-terminal (including `66 90`, `89 FF`
and `8B FF`) and five preceding NOP or INT3 bytes in any combination.
The trampoline executes the original instruction and jumps to entry + 2.
Prefixed `POPF`/`POPFQ` can enable single-stepping and `STI` can defer
interrupts. The planner rejects both before writing the trampoline.
The caller must own the padding and exclude all execution of it before
attachment. The long branch goes in the padding first. The aligned
`EB F9` store redirects the entry to it. Reclamation restores all seven bytes.

For a stable glibc loader list, `ih_got_find` accepts an exact loaded name
or the empty string for the main PIE. It skips zero load biases. Build
with eager binding and keep loader state stable during lookup, attach
and restoration. Only ELF64 little-endian RELA JUMP_SLOT and GLOB_DAT
entries are searched. The first matching name wins without symbol version
selection. `ih_got_attach` accepts `IH_LIVE` and installs the same callback
bundle through a caller-owned slot. Other call paths are unaffected.
Before reclaiming a thunk, exclude all readers that could still use a
previously loaded slot pointer. A non-null error handle must be retained.

The [verification notes](verification.md) describe the proof boundaries
and execution assumptions. The audit covers 15,554 declarations and
2,940 named theorems. Extraction covers 5,362 of 7,618 production SLOC
(70.39%).

The optional `ih_pointer_replace(void **slot, void *expected, void *replacement)`
performs an atomic pointer compare/exchange after validating an aligned, readable,
non-executable slot. It temporarily makes RELRO data writable, then restores its
original permissions. Pass a slot from the embedding application or from `ih_got_find`. The
library does not intercept loader rebinding.
A mismatch returns `-17`. Reverse expected/replacement to restore the pointer.
The supplied replacement has the target's native ABI; this API does not synthesize
entry/return callbacks. Keep both function modules alive until callers finish.
If restoring permissions fails, inspect the slot: the exchange may already have
succeeded. Native tests exercise the real libc abs GOT entry and its PLT caller;
both architectures test a read-only pointer slot referencing libc abs.
