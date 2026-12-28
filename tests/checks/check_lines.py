"""Report production size, safe-core share, unsafe boundary hygiene, and unified bounded sync rules."""

import re
import subprocess
from pathlib import Path


# Preserve quoted strings, including URLs. Count lines with code beside a comment,
# preprocessor directives, assembly labels and Rust attributes as source.
tokens = re.compile(r'"(?:\\.|[^"\\])*"|//[^\n]*|/\*.*?\*/', re.DOTALL)

# Fixed allowlist of production Rust files permitted to contain `unsafe`.
ALLOWED_UNSAFE_FILES = {
    "src/lib.rs",
    "src/sync.rs",
    "src/linux.rs",
    "src/darwin.rs",
    "src/got.rs",
}

# Only `src/sync.rs` may import `core::sync::atomic` or construct raw atomics / spin loops.
FORBIDDEN_OUTSIDE_SYNC = re.compile(
    r"\b(?:core::sync::atomic|std::sync::atomic|AtomicBool|AtomicI8|AtomicI16|AtomicI32|"
    r"AtomicI64|AtomicIsize|AtomicU8|AtomicU16|AtomicU32|AtomicU64|AtomicUsize|AtomicPtr|"
    r"spin_loop|compiler_fence)\b|\bOrdering::|\bfence\s*\("
)
UNBOUNDED_LOOP = re.compile(r"\bloop\s*\{")
FORBIDDEN_PRELOAD_SYMBOLS = re.compile(
    r"\b(?:println|eprintln|print|eprint|dbg)!|"
    r"\b(?:printf|fprintf|puts|fputs|fwrite|stdout|stderr|Mutex|RwLock|spin_loop|pthread_atfork)\b"
)


def measure(*patterns):
    files = subprocess.check_output(["git", "ls-files", "-z", *patterns])
    physical = sloc = 0
    for name in files.decode().split("\0")[:-1]:
        source = Path(name).read_text()
        code = tokens.sub(strip_comment, source)
        lines = len(source.splitlines())
        count = sum(bool(line.strip()) for line in code.splitlines())
        print(f"{lines:8} {count:5}  {name}")
        physical += lines
        sloc += count
    return physical, sloc


def strip_comment(match):
    text = match.group()
    return "\n" * text.count("\n") if text.startswith("/") else text


def audit_unsafe_and_complexity():
    for safe_root in ("src/engine/mod.rs", "src/quiesce.rs"):
        if "#![forbid(unsafe_code)]" not in Path(safe_root).read_text():
            raise SystemExit(f"{safe_root} must declare #![forbid(unsafe_code)]")
    ffi_lib = Path("src/lib.rs").read_text()
    if "#![deny(unsafe_op_in_unsafe_fn)]" not in ffi_lib:
        raise SystemExit("src/lib.rs must declare #![deny(unsafe_op_in_unsafe_fn)]")

    max_cc = 0
    max_fn = ""
    total_ufn = total_ublk = total_xmute = 0
    fn_re = re.compile(
        r'^[ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(?:extern\s+"C"\s+)?fn\s+(\w+)',
        re.M,
    )
    for path in sorted(Path("src").rglob("*.rs")):
        rel = path.as_posix()
        raw = path.read_text()
        code = tokens.sub(strip_comment, raw)
        if m := FORBIDDEN_PRELOAD_SYMBOLS.search(code):
            raise SystemExit(f"Forbidden LD_PRELOAD token in production {rel}: {m.group(0)}")
        if not rel.startswith("src/engine/") and UNBOUNDED_LOOP.search(code):
            raise SystemExit(f"Unbounded `loop {{` is forbidden in runtime/FFI source: {rel}")
        if rel != "src/sync.rs":
            hit = FORBIDDEN_OUTSIDE_SYNC.search(code)
            if hit:
                raise SystemExit(
                    f"Raw atomic/lock primitive `{hit.group(0)}` forbidden outside src/sync.rs: {rel}"
                )
        if rel not in ALLOWED_UNSAFE_FILES:
            if re.search(r"\bunsafe\b", code):
                raise SystemExit(f"`unsafe` is forbidden outside fixed allowlist {sorted(ALLOWED_UNSAFE_FILES)}: {rel}")
            continue

        total_ufn += len(re.findall(r'\bunsafe\s+(?:extern\s+"C"\s+)?fn\b', code))
        total_ublk += len(re.findall(r"\bunsafe\s*\{", code))
        total_xmute += len(re.findall(r"\btransmute\b", code))
        matches = list(fn_re.finditer(raw))
        for idx, m in enumerate(matches):
            end = matches[idx + 1].start() if idx + 1 < len(matches) else len(raw)
            body = tokens.sub(strip_comment, raw[m.start():end])
            cc = len(re.findall(r"\b(?:if|else if|for|while|loop|match)\b|&&|\|\||\?|=>", body)) + 1
            if cc > max_cc:
                max_cc = cc
                max_fn = f"{rel}:{m.group(1)}"

    print(
        f"Unsafe boundary audit: forbid(unsafe_code) in core+quiesce, "
        f"fixed unsafe allowlist={len(ALLOWED_UNSAFE_FILES)} files, "
        f"unified sync.rs, 0 unbounded loops; "
        f"{total_ufn} unsafe fn, {total_ublk} explicit unsafe blocks, "
        f"{total_xmute} transmute, max ffi fn CC={max_cc} ({max_fn})"
    )
    if total_xmute > 1:
        raise SystemExit(f"Unexpected transmute growth in ffi: {total_xmute}")
    if max_cc > 16:
        raise SystemExit(f"FFI function complexity too high: {max_fn} CC={max_cc} > 16")


def audit_preload_redlines():
    stdio_re = re.compile(
        r"\b(?:println|eprintln|print|eprint|dbg)!|\b(?:printf|fprintf|puts|fputs|fwrite|stdout|stderr)\b"
    )
    lock_re = re.compile(r"\b(?:Mutex|RwLock)\b")
    spin_count = atfork_count = 0
    for path in sorted(Path("src").rglob("*.rs")):
        code = tokens.sub(strip_comment, path.read_text())
        if m := stdio_re.search(code):
            raise SystemExit(f"Forbidden print/stdio token in production {path}: {m.group(0)}")
        if m := lock_re.search(code):
            raise SystemExit(f"Forbidden lock type in production {path}: {m.group(0)}")
        spin_count += len(re.findall(r"\bspin_loop\b", code))
        atfork_count += len(re.findall(r"\bpthread_atfork\b", code))
    print(
        f"LD_PRELOAD redline audit: 0 print/stdio, 0 Mutex/RwLock, "
        f"{spin_count} spin_loop, {atfork_count} pthread_atfork"
    )
    if spin_count:
        raise SystemExit(f"spin_loop in src/: {spin_count} > 0 (must stay 0)")
    if atfork_count:
        raise SystemExit(f"pthread_atfork in src/: {atfork_count} > 0 (must stay 0)")


print("Physical  SLOC  File")
core_lines, core_sloc = measure("src/engine/*.rs")
ffi_lines, ffi_sloc = measure(":(glob)src/*", "build.rs")
header_lines, header_sloc = measure("bindings/c/inline_hook.h")
abi_lines, abi_sloc = ffi_lines + header_lines, ffi_sloc + header_sloc
lines = core_lines + abi_lines
sloc = core_sloc + abi_sloc
print(f"{lines:8} {sloc:5}  Total")
print(f"{core_lines:8} {core_sloc:5}  Safe core "
      f"({core_lines / lines:.2%} physical, {core_sloc / sloc:.2%} SLOC)")
print(f"{ffi_lines:8} {ffi_sloc:5}  Platform boundary (including assembly and build script)")
audit_unsafe_and_complexity()
audit_preload_redlines()
if 100 * core_sloc < 50 * sloc:
    raise SystemExit("Safe core is below 50% of production SLOC")
