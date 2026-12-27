## Requirement Source (Verbatim Human Quote)

<!-- Required as the VERY FIRST section of every pull request, above every other section. Quote the human author or maintainer who requested this change verbatim in a Markdown blockquote (`> ...`); link a public issue, discussion, or comment if one exists. A verbatim human quote without a public link (including one phrased as a question from direct discussion) is valid and should not block review. Never substitute generated summaries, paraphrases, or automated closing comments for the human words. The only exception is a purely autonomous crash/race/CI fix with zero behavior or scope expansion: write `Autonomous bug fix (no new requirement)` and attach the concrete failing command, test, or error log that proves it. -->

## Real-World Trigger & Reproduction

<!-- Required: cite the workload, issue, failing command or input bytes, target, expected result, and actual result that triggered this change. Cite real observed evidence rather than speculative edge cases. -->

## Description

**Problem statement**:

<!-- State the exact reproduced bug, failure symptom, or missing capability this PR solves. Cite the failing command, test, workload, or issue. -->

**Necessity & why existing primitives are insufficient**:

<!-- Explain the root cause, why existing OS/library/core primitives cannot solve it directly, what changes, and what still fails closed. -->

**Scope & diff size (`prod +X/-Y`, `test +A/-B`, `proof +P/-Q`, `doc +C/-D`)**:

<!-- Keep to one independent root cause or cohesive capability (~50-100 prod lines target where feasible). Confirm zero unrelated refactors, speculative abstractions, or extra bundled changes. -->

## Mechanisms & Simplicity

- **Mechanism introduced**:
- **Measured value and real benefit**:
- **Simpler alternatives considered (and why ruled out)**:

## Type of change

<!-- Delete options that are not relevant. -->

- [ ] Bug fix (non-breaking change which fixes an issue)
- [ ] New feature (non-breaking change which adds functionality)
- [ ] Refactor / cleanup (simplifies or reduces code without changing behavior)
- [ ] Breaking change (fix or feature that would cause existing functionality to not work as expected)
- [ ] Documentation update

## How Has This Been Tested?

<!-- List the targets, toolchains, commands, and observed results. Include production LOC and safe-core share, extraction freshness (`./verification/extract.sh`), Lean coverage and axiom audit (`lake build && lake build isa-check`), dispatcher sync, TLS/ABI/artifact checks, and reproducible builds where applicable. -->

**Test Configuration**:

- OS / Kernel:
- Arch:
- Toolchain / Compiler:
- Checks run:

## Benchmark and performance impact

<!-- Required for every pull request. -->

**Performance impact analysis**:

<!-- Describe costs on installation, callback dispatch, and reclamation paths (instructions, atomics, allocations, syscalls). If this change touches no hot path, state which paths were checked and why they are unaffected. -->

**Benchmark** (main vs. this PR, same machine and build options; include hardware, flags, affinity, sample counts, and commands; mark unavailable comparisons explicitly):

| Workload | main | this PR | change |
| --- | --- | --- | --- |
|  |  |  |  |

- Command(s):
- Machine (CPU, cores) and runs per measurement:

## Checklist

<!-- Every checkbox must be checked before merge. If a conditional item does not apply, check the box and state the reason inline, e.g. `(N/A: ...)`. -->

- [ ] Requirement source & intent alignment: the Requirement Source section at the top quotes the human author/maintainer verbatim (or cites concrete autonomous bug-fix evidence), and the diff strictly matches that intent with no unrequested scope expansion
- [ ] Mechanism value & simpler alternative check: the Mechanisms & Simplicity section above justifies every introduced mechanism with measured value and confirms no simpler single-source alternative exists (no unnecessary caches, copies, or cross-layer data passing)
- [ ] My code follows the style guidelines and `AGENTS.md` of this project
- [ ] Single responsibility (one PR, one thing): addresses one independent root cause or cohesive capability without bundling orthogonal changes ("A and B")
- [ ] Necessity proven: explicitly stated the reproduced problem, why existing OS/library/core primitives cannot solve it directly, and exact `prod / test / proof / doc` line deltas with zero extra baggage
- [ ] Real-world trigger proven: the Real-World Trigger & Reproduction section above cites an observed failure, workload, benchmark bottleneck, or maintainer request, not a speculative edge case
- [ ] I have performed a self-review of my own code and my changes generate no new warnings
- [ ] No over-engineering: smallest necessary diff (~50-100 prod lines target where feasible), no speculative abstractions, unused config knobs, or unrelated refactors
- [ ] Anti-ratchet simplicity: no persistent cache, hash table, or cross-call state machine unless a measured end-to-end bottleneck proves a stateless fix is too slow
- [ ] No over-testing, no unnecessary new test files, and no unnecessary mock tests: fold new cases into existing test files unless strictly required; keep regression tests concise and real
- [ ] Test leanliness: no copy-pasted test harness block over 30 lines between cases, and the test diff stays proportional to the production diff
- [ ] Reverses no entry in `DECISIONS.md`; adds zero internal locks, zero `spin_loop`, zero `pthread_atfork`, zero unbounded waits, zero `print`/stdio output, zero `rustfmt` rule changes or `rustfmt::skip`, and zero unapproved background threads/mechanisms
- [ ] If touching `src/` or `bindings/`: verified `LD_PRELOAD` safety redlines and hot-path "Four Zeros" (zero libc heap alloc / no `__cxa_atexit` destructors, zero panics/aborts, zero internal locks or unbounded waits, zero unapproved active syscalls, zero internal `errno` writes and zero host `errno` save/restore wrappers; `O_CLOEXEC`; static `initial-exec` TLS; silent stdout/stderr; fail-open)
- [ ] I have filled in the benchmark and performance impact section above with measured numbers (or marked N/A explicitly for docs-only changes)
- [ ] New and existing unit, integration, ABI, and verification checks pass locally with my changes
- [ ] I have made corresponding changes to the documentation where applicable
