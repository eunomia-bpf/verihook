# Maintainer decisions

## Verbatim human quote first (enforced by CI)

> 必须是原话，不允许非原话写，上下文你可以补充 context

Every entry quotes the human author or maintainer verbatim in a `>`
blockquote immediately after its `- **YYYY-MM-DD: ...**` title line, before
any context or follow-up bullets. Automated summaries, paraphrases, or
closing boilerplate are forbidden; optional technical context may follow
after the blockquote. This is enforced by
`.github/scripts/check_pr_template.py --decisions DECISIONS.md`.

Newest first. Read before starting a change. A pull request that reverses an
entry is a design problem until a maintainer decides again. Every entry
quotes the maintainer verbatim; changing a decision means adding a new entry.

- **2026-12-31: extend x86-64 hotpatch heads and guard short entries (#85)**
  > 值得补齐：src/arch/hotpatch.rs 目前写死只认 66 90（2 字节 NOP），可安全扩展到常见 2 字节热补丁头（如 mov edi, edi 89 ff/8b ff 及可安全重定位的 2 字节首指令 + 5 字节 90/cc 前导填充），同步 Lean 证明；同时对 < 5 B 无前导短函数、或函数体内有内部跳转落进被覆写窗口的情况，保持严格 fail-closed 拒绝并补齐完整回归测试。是啊去做
  > 也要尽可能增加覆盖面。的都要覆盖
  > Both `66 9D` (`POPF`) and `48 9D` (`POPFQ`, and any REX/prefix + `0x9d`) can enable `TF` (Trap Flag), making the trampoline's inserted jump change which instruction executes before the `#DB` single-step exception!

  Require one aligned two-byte non-relative, non-terminal instruction and
  five caller-owned NOP or INT3 bytes. Exclude prefixed POPF/POPFQ and STI
  because inserting a jump changes the instruction following a trap-flag
  update or interrupt delay. Check decoded trailing references
  through the first terminal in the entry snapshot. Allow recursive calls
  to the exact entry. Other inbound edges remain a caller responsibility.
  The audit covers 15,173 declarations and 2,869 named theorems, including
  168 CFG theorems over 888 bodies. Extraction covers 5,338 of 7,611
  production SLOC (70.14%).

- **2026-12-31: exempt tests and benchmarks from line limits and align C/C++ format and security gates with bpftime**
  > test 和 benchmark 没有行数要求。另外接入 bpftime 同样的格式和安全限制

  Keep the production budget unchanged. Use the bpftime clang-format file
  and check release imports, visibility, TLS and ABI on both Linux targets.

- **2026-12-31: unify cross-language and process stress tests (#83)**
  > 各种不同语言也需要测试，混合一大堆 ld prealod，fork，强行kill 也要测试，越极端的完整场景越好。
  > 测试款家也不能散乱

  Use `tests/suite.sh` for local runs and CI, including preload chains,
  concurrent fork and forced termination under active hooks.

- **2026-12-31: expand short-function coverage and benchmark reporting (#83)**
  > verihook 功能测试是不是要更完整？代码质量？避免改来改去？工程质量做好一些？代码 unsafe 和混乱的压缩？更多的短函数多线程啥的要不要支持？
  > 包括 bench 和测试款家？

  Exercise short entries and concurrent callers on both Linux architectures.
  Keep timing measurements in the benchmark runner and functional checks in
  the shared C test harness.

- **2026-12-31: extract preparation and return routing (#40)**
  > 尽可能减少 unsafe, 不是说也不要区分engine 和别的吗? 目录也要改改?

  Check slot admission, page rollback, synthesis retries and frame draining
  in the safe core. Native adapters retain pointer lifetimes, system calls
  and atomic publication. Keep the 592-byte TLS layout and ten C exports.

- **2026-12-31: raise the per-process hook registry to 16,384 sites (#74)**
  > `verihook`'s per-process hook registry is currently capped at `pub const CAPACITY: usize = 1024` (`src/engine/registry.rs:3`), which causes the 1,025th distinct hook target in a single process to fail with `Error::Capacity` (`-ENOSPC` / `-28`).

  Keep the fixed registry and return-site table in zero-initialized storage.
  The larger tables add 600 KiB of virtual space per process. The existing
  `u16` indices keep the 592-byte per-thread layout unchanged.

- **2026-12-31: check interleaved control and Linux quiescence under #40**
  > 另外操作系统多线程也得建模吧
  > QUIESCE_LOCK 永久毒化（POISONED）确认 能不能形式化证明不存在类似的情况? 以后也不会出现任何可能死锁或者毒化的?
  > 那为啥没做? 优先做这个

  Check ownership, fork snapshots, cleanup and atomic operands against the
  extracted functions. A draining gate permits retry. An active same-PID
  gate still returns `EBUSY` after its owner exits without releasing it.

- **2026-12-31: extract Linux quiescence and hook transactions, tighten unsafe boundaries, and keep readable ordinary Rust (#40)**
  > 那为啥没做? 优先做这个
  > 尽可能减少 unsafe, 不是说也不要区分engine 和别的吗? 目录也要改改?
  > 代码量可以不需要过于死板, 但是代码质量一定要保证

  `src/runtime/quiesce.rs` and `src/hook/ops.rs` are extracted into Lean 4
  value semantics (`QuiesceOps.lean`, `HookOps.lean`), with `HookTx` pinning
  prepared/registered sites under the registry guard and `TextOs::load_word`
  deriving its target address from the retained patch. `patch_text_ops`
  propagates `restore_signals` errors while preserving published handle
  ownership, Linux probes `FUTEX_WAIT_PRIVATE` before borrowing a signal
  (while still running `recover_if_pending` first on probe failure),
  `commit_if_parked` enforces a pre-commit deadline check, and Linux preserves
  both closure and `Wait` implementations of `sync::PollOs`.

  Ordinary formatted adapter methods are retained without compression macros
  or unrelated file churn (7 production Rust files touched). The audit counts
  7,551 production SLOC with 5,219 extracted (69.12%, CI floor 69%), 39
  `unsafe fn`, 120 `unsafe {}` blocks (131 inner SLOC), maximum FFI
  cyclomatic complexity 13, 1 `transmute`, 303/303 extracted functions
  reached from `universal_non_destruction`, and 861/861 exact runtime CFG
  bodies (158 named CFG theorems). Multi-threaded OS interleaving over the
  extracted primitives follows next under #40.

- **2026-12-31: align `verihook` security docs, AST style check, crate-boundary gate, release clippy, and C sanitizers with `bpftime`**
  > verihook 的安全要求, 设计要求, CI 要求是不是和 bpftime 对齐?
  > 立刻修

  `verihook` adopts `bpftime`'s remaining mechanical CI and governance gates:
  `.github/scripts/check_rust_style.py` in `.github/workflows/pr-template-check.yml`,
  the cross-crate `#[path = "../..."]` / `include!("../...")` boundary check,
  `cargo clippy --workspace --all-targets --locked -- -D warnings` and
  `cargo clippy --workspace --release --locked -- -D warnings`, and C
  integration coverage under `-fsanitize=address,undefined` and
  `-fsanitize=undefined` in `.github/workflows/ci.yml`. `CLAUDE.md` retains the verbatim inherited `bpftime` host-process invariants
  and `LD_PRELOAD` redlines unchanged (per the 2026-12-27 decision) and updates
  Common Development Commands with the newly enforced AST style and locked
  Clippy checks.

- **2026-12-30: organize source by function and reduce the unsafe boundary**
  > 尽可能减少 unsafe, 不是说也不要区分engine 和别的吗? 目录也要改改?

  This layout change supersedes the earlier directory freeze for this refactor.
  The runtime and extraction share one module tree. Raw operations live in `src/sys/`.
  At this revision the 7,188 production SLOC include 4,405 in the extraction
  scope (61.28%). The five boundary files contain 41 unsafe function
  signatures and 132 explicit blocks with 143 inner SLOC. Maximum FFI
  complexity is 13. These counts supersede the limits in the previous entry.
  The 261 extracted functions have direct and transitive theorem references.
  Exact event sets cover 860 runtime bodies. The new loop proofs count
  iterations under explicit return assumptions. Kernel scheduling, pointer
  validity and wall-clock time remain outside those results.

- **2026-12-29: keep reducing `unsafe` and extending proofs across every production layer (#40)**
  > verihook 我们是不是原话说过好多次所有东西都必须证明? 为啥原话没有加进去?
  > unsafe 现在占据多少? 是不是也要大幅度压缩?
  > 所有的部分 syscall 都必须白名单?
  > 代码也要净减少?
  > 注释不算
  > 测试不算, lean 也不一定要减少

  The 2026-12-28 rule (#60/#62) forbids overstating current proofs. The
  2026-12-24 mandate (#40) remains in force. Keep shrinking `unsafe` and
  extending source-bound proofs to every production layer. CI enforces
  `unsafe fn <= 48`, `unsafe {} <= 155`, at most 166 SLOC inside those blocks,
  `max FFI CC <= 15` and `safe-core >= 57%` of production SLOC. Exact event
  allowlists cover 856/856 Runtime bodies under all per-path syscall and OS
  policies. Theorem statements reference 239/239 extracted core functions.
  Reduce non-comment production SLOC or keep it flat. Comments, tests and
  Lean proofs are exempt from reduction targets.

- **2026-12-28: state Lean 4 verification boundaries honestly, drop dead `budget_allows` checks, and hold `DIRTY` across `attach`/`toggle` `change()`**
  > Suggested fix: reword the claims in `src/engine/sync.rs`, `docs/verification.md` and the README to what is proved (single-step decision functions), drop the dead `budget_allows` checks or the termination claim built on them, and either extend `DIRTY` over the whole attach/toggle transaction or document that a fork during `change` is unsupported.
  > 里面有 agent.md 和 decision 说清楚边界吗

  For #60, `CLAUDE.md` (`AGENTS.md`), `docs/verification.md`,
  `docs/bpftime-integration.md`, `README.md`, and `src/runtime/sync.rs` state
  strictly what Lean 4 checks (extracted pure single-step decision functions
  and intraprocedural CFG call-name dominance / guard liveness) versus what
  stays outside Lean (multi-thread OS interleaving, operand/dataflow binding,
  wall-clock elapsed time, FFI `0..CONST` loop termination, and `CLONE_VM`
  without `CLONE_THREAD`). Dead `budget_allows` checks and vacuous
  `*_budget_before_*` theorems are removed, and `MutexGuard::mark_dirty()`
  holds `DIRTY` across `attach`/`toggle` `change()` transactions until
  `MutexGuard::drop()`.

- **2026-12-28: unify strictly bounded locks in `src/sync.rs`, forbid permanent `QUIESCE_LOCK` poisoning, and formally verify safety boundaries**
  > 我们这个里面的锁需要统一规范一下，禁止任何无界锁。这个里面可以参考 bpftime 的实现，然后 unsafe 也严格压缩到固定的文件里面去。
  > 锁在固定的文件里面写好之后，所有地方必须复用那里面的锁的原语，包括原子原语，不允许自己做任何类似锁一样的东西。然后所有东西都必须形式化验证，确保不会存在任何无界锁的可能性。
  > QUIESCE_LOCK 永久毒化（POISONED）确认 能不能形式化证明不存在类似的情况? 以后也不会出现任何可能死锁或者毒化的?
  > bpftime 的安全边界都必须被形式化证明

  For #58, the bounded process gate records unfinished cleanup as `DRAINING`.
  A later call retries the drain and signal restoration. A fork child discards
  inherited slots. Lean checks gate recovery and mutex ownership over finite
  traces, with separate fail-closed handling for a mutex inherited mid-mutation.

- **2026-12-27: inherit all `bpftime` safety and governance rules verbatim into `verihook` and track every violation as an issue**
  > inline_hook 那个仓库里面的各种各样的规则，尤其是安全的规则，要从 bpftime 里面原样提取并且继承进去，该有的文件都要有。
  > 看看有什么不符合规则的都要开 issue，然后一个一个去解决掉。

  `eunomia-bpf/verihook` inherits `eunomia-bpf/bpftime`'s safety invariants, `LD_PRELOAD` production redlines, `DECISIONS.md` verbatim-quote governance, PR template, and CommonMark AST validation workflow (`CLAUDE.md`, `AGENTS.md`, `DECISIONS.md`, `.github/pull_request_template.md`, `.github/scripts/check_pr_template.py`, `.github/workflows/pr-template-check.yml`). Every divergence from these rules is filed as a tracked issue and fixed incrementally in atomic pull requests.

- **2026-12-27: forbid internal locks, `spin_loop`, `pthread_atfork`, and `print`/stdio in `verihook`**
  > 什么叫做 lock 做 fork 重取？我们不是说完全不能有任何 lock 吗？完全有不能有任何锁和这个 print，为什么这个东西会出现？我们有没有完全写进去禁止这些东西出现在 verify log 里面？

  Production code in `verihook` must not introduce or retain internal locks (`CONTROL`, `QUIESCE_LOCK`, custom spinlocks/mutexes), `core::hint::spin_loop`, libc `pthread_atfork`, unbounded wait/retry loops, or any `print`/stdio output. Tracked for removal and CI/proof enforcement in #39, #40, #42, #43, and #47.

- **2026-12-24: forbid custom locks and ad-hoc concurrent data structures**
  > 直接用现有的 runtime/src/shm/ 做通用 SHM 并发数据结构层，把 runtime/src/map/ 退化成极薄的 BPF 语义适配层：对，明确记住，不允许其他自己做数据结构。也不允许除了我们指定的原语以外其他自己造锁。这样验证也简单

  Inherited from `bpftime`: no module may roll custom lock primitives or ad-hoc concurrent data structures outside approved lock-free / formally verified primitives.

- **2026-12-24: forbid gaming line counts by stripping blank lines, comments, or counting generated artifacts**
  > 去空行注释以后记住都不算，空行注释恢复
  > 明确通知所有人禁止头间耍滑

  Inherited from `bpftime`: code-size reductions must come strictly from eliminating redundant logic, never from stripping blank lines or useful comments, deleting tests, altering `rustfmt` rules, obfuscating variable names, or counting generated artifacts.

- **2026-12-24: forbid patching upstream tests or examples and forbid unapproved background mechanisms**
  > 去补充机制，不允许改 kernek test。
  > 记录，严格禁止改kernel test，或者对任何example 打补丁导致和上游不兼容。如果现在有任何类似的都砍掉
  > 要写进 decision 和 pr check。包括禁止任何后台机制，包括我说的别的

  Inherited from `bpftime`: never patch upstream compatibility tests or examples to hide a hooking or runtime defect, and never introduce unapproved background threads, daemons, or helper mechanisms in production `src/`.

- **2026-12-24: forbid changing rustfmt rules to compress line counts**
  > 03 你觉得还能怎么不牺牲fmt和可读性压缩？禁止任何修改 fmt 规则

  Inherited from `bpftime`: never add or edit `rustfmt.toml` / `.rustfmt.toml` or insert `#[rustfmt::skip]`. Enforced by `./tests/check_format.sh` and `.github/scripts/check_pr_template.py`.

- **2026-12-24: enforce uniform Rust-to-Lean 4 formalization across all layers including FFI**
  > inline hooj 还有啥问题；形式化怎么接入，要按照inline hook 一样的方式，必须是 rust lean 无界证明
  > 不。我要求任何一行代码不管在哪里都必须一致的形式化规则，ffi 全部需要形式化，我前掉很多遍了，所有代码必须都要，没的补充完整。去补充形式化。
  > 我觉得以后不要有 core 和 ffi 的分别，重名名这些dir

  Inherited from `bpftime`: formal verification follows source-bound Rust-to-Lean 4 unbounded proofs uniformly across all production code, including FFI, OS adapters, and assembly rather than leaving an unverified FFI split. Tracked in #40.

- **2026-12-23: default `IH_LIVE` never installs RT signal handlers or parks sibling threads**
  > inline hook 默认也要做
  >
  > 然后以后目录布局也不允许大改。

  Inherited from `bpftime`: default `IH_LIVE` attaches only to atomic prologues or single-threaded processes and returns `-EOPNOTSUPP` on multi-threaded non-atomic prologues so it never installs real-time signal handlers or parks sibling threads unless explicitly opted in. Tracked in #46.

- **2026-12-23: keep directory layout stable and keep single-purpose pull requests**
  > 然后以后目录布局也不允许大改。
  > 我觉得不改目录布局但是每一个文件夹里面的都得清晰啊
  > 不要and

  Inherited from `bpftime`: keep the repository directory layout stable while keeping files clear and minimal, and keep every pull request strictly scoped to a single independent change without `and` bundling.

- **2026-12-23: enforce Rust safety lints across the workspace**
  > 编译器的 warning 是不是可以开启？一堆 forbid 之类的也没必要，应该整个模块和编译器开启？

  Inherited from `bpftime`: every workspace crate inherits `unsafe_code = "deny"` and `unsafe_op_in_unsafe_fn = "deny"` from `[workspace.lints.rust]` in the root `Cargo.toml`, scoping `#[allow(unsafe_code)]` narrowly to justified boundaries with explicit `unsafe { ... }` blocks. Tracked in #45.

- **2026-12-22: share Rust code through Cargo dependencies**
  > code shared across crates MUST go through explicit Cargo crate boundaries and public Rust APIs, never reaching into another crate's private files via relative path attributes

  Inherited from `bpftime`: share Rust code across crates through explicit Cargo crate boundaries and public APIs rather than cross-crate relative `#[path = "../..."]` or `include!("../...")` attributes.

- **2026-12-20: safe Rust boundaries, silent stdio, and compiler-native `LD_PRELOAD` safety**
  > ci 要确保通过并且修复
  >
  > 要确保符合设计红线
  >
  > print 也是
  >
  > logger 也不允许随意输出导致污染宿主或者chenbao磁盘。你想想咋设计，以及想想还有啥坑
  >
  > 这些都要记录进，最好通过编译器原生机制解决，保证 safet rust，也不要额外用啥扫描。

  Inherited from `bpftime`: enforce `#![no_std]`, zero `alloc`, zero `print`/stdio, `panic = "abort"` with an undefined link sentinel, raw syscalls without mutating host `errno`, `O_CLOEXEC`, static `initial-exec` TLS, hidden symbol visibility, and compiler-native enforcement in preference to ad-hoc text scanners. Tracked in #43 and #47.

- **2026-12-20: start work directly and keep `verihook` external to `bpftime`**
  > 不要放在 bpftime 里面
  >
  > 别问我
  >
  > 禁止问我，说了必须开工，改掉错误的decisition，这不是我的原话
  >
  > 新机制合并还是要同意

  Inherited from `bpftime`: `verihook` stays an independent external repository consumed by `bpftime`; start implementation directly once a direction is set, while merging a new mechanism requires maintainer agreement.
