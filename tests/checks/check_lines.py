"""Report production size, extracted share, unsafe boundary hygiene, and unified bounded sync rules."""

import re
import subprocess
import tomllib
from pathlib import Path


# Preserve quoted strings, including URLs. Count lines with code beside a comment,
# preprocessor directives, assembly labels and Rust attributes as source.
tokens = re.compile(r'"(?:\\.|[^"\\])*"|//[^\n]*|/\*.*?\*/', re.DOTALL)
block_tokens = re.compile(tokens.pattern + r"|'[{}]'|\bunsafe\s*\{|[{}]", re.DOTALL)

# Fixed allowlist of production Rust files permitted to contain `unsafe`.
ALLOWED_UNSAFE_FILES = {
    "src/sys/mod.rs",
    "src/sys/atomic.rs",
    "src/sys/linux.rs",
    "src/sys/darwin.rs",
    "src/sys/got.rs",
}

# Only `src/sys/atomic.rs` may import `core::sync::atomic` or construct raw atomics / spin loops.
FORBIDDEN_OUTSIDE_SYNC = re.compile(
    r"\b(?:core::sync::atomic|std::sync::atomic|AtomicBool|AtomicI8|AtomicI16|AtomicI32|"
    r"AtomicI64|AtomicIsize|AtomicU8|AtomicU16|AtomicU32|AtomicU64|AtomicUsize|AtomicPtr|"
    r"spin_loop|compiler_fence)\b|\bOrdering::|\bfence\s*\("
)
UNBOUNDED_LOOP = re.compile(r"\bloop\s*\{")
FORBIDDEN_PRELOAD_SYMBOLS = re.compile(
    r"\b(?:println|eprintln|print|eprint|dbg)!|"
    # A captured Output.stdout field is not a standard stream accessor.
    r"\b(?:stdout|stderr)\b(?=\s*\()|(?<!\.)\b(?:stdout|stderr)\b|"
    r"\b(?:printf|fprintf|puts|fputs|fwrite|Mutex|RwLock|spin_loop|pthread_atfork)\b"
)


def count_sloc(code):
    return sum(bool(line.strip()) for line in code.splitlines())


def measure(*patterns):
    files = subprocess.check_output(["git", "ls-files", "-z", *patterns])
    physical = sloc = 0
    for name in files.decode().split("\0")[:-1]:
        source = Path(name).read_text()
        code = tokens.sub(strip_comment, source)
        lines = len(source.splitlines())
        count = count_sloc(code)
        print(f"{lines:8} {count:5}  {name}")
        physical += lines
        sloc += count
    return physical, sloc


def strip_comment(match):
    text = match.group()
    return "\n" * text.count("\n") if text.startswith("/") else text


def unsafe_block_stats(code):
    # Count every block, but measure nested code only once. Ignore quoted braces.
    blocks = lines = depth = 0
    for match in block_tokens.finditer(code):
        token = match.group()
        if token.startswith("unsafe"):
            blocks += 1
            if depth == 0:
                start = match.end()
            depth += 1
        elif depth and token == "{":
            depth += 1
        elif depth and token == "}":
            depth -= 1
            if depth == 0:
                lines += count_sloc(code[start:match.start()])
    if depth:
        raise SystemExit("Unclosed unsafe block")
    return blocks, lines


def check_unsafe_limits(functions, blocks, inner):
    for metric, count, limit in (
        ("unsafe fn", functions, 36),
        ("explicit unsafe blocks", blocks, 115),
        ("SLOC inside unsafe blocks", inner, 124),
    ):
        if count > limit:
            raise SystemExit(f"Exceeded limit for {metric}: {count} > {limit}")


def audit_unsafe_and_complexity():
    if "/src/**" not in tomllib.loads(Path("Cargo.toml").read_text())["package"]["include"]:
        raise SystemExit("Package must include /src/**")
    ffi_lib = Path("src/lib.rs").read_text()
    if "#![deny(unsafe_op_in_unsafe_fn)]" not in ffi_lib:
        raise SystemExit("src/lib.rs must declare #![deny(unsafe_op_in_unsafe_fn)]")

    max_cc = 0
    max_functions = []
    total_ufn = total_ublk = total_inner = total_xmute = 0
    fn_re = re.compile(
        r'^[ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:const\s+)?(?:unsafe\s+)?(?:extern\s+"C"\s+)?fn\s+(\w+)',
        re.M,
    )
    extracted_loops = 0
    for path in [Path("build.rs"), *sorted(Path("src").rglob("*.rs"))]:
        rel = path.as_posix()
        raw = path.read_text()
        code = tokens.sub(strip_comment, raw)
        checked = re.sub(r'\bprintln!(?=\("cargo:)', "", code) if rel == "build.rs" else code
        if m := FORBIDDEN_PRELOAD_SYMBOLS.search(checked):
            raise SystemExit(f"Forbidden LD_PRELOAD token in production {rel}: {m.group(0)}")
        loops = len(UNBOUNDED_LOOP.findall(code))
        if loops and rel not in verified:
            raise SystemExit(f"`loop {{` is forbidden outside extracted Rust: {rel}")
        extracted_loops += loops
        if rel != "src/sys/atomic.rs":
            hit = FORBIDDEN_OUTSIDE_SYNC.search(code)
            if hit:
                raise SystemExit(
                    f"Raw atomic/lock primitive `{hit.group(0)}` forbidden outside src/sys/atomic.rs: {rel}"
                )
        total_xmute += len(re.findall(r"\btransmute\b", code))
        if rel not in ALLOWED_UNSAFE_FILES:
            attr = ("#![cfg_attr(not(ih_runtime), forbid(unsafe_code))]" if rel == "src/lib.rs"
                    else "#![forbid(unsafe_code)]")
            if rel != "build.rs" and attr not in code:
                raise SystemExit(f"{rel} must declare {attr}")
            if re.search(r"\bunsafe\b", code):
                raise SystemExit(f"`unsafe` is forbidden outside fixed allowlist {sorted(ALLOWED_UNSAFE_FILES)}: {rel}")
            continue

        total_ufn += len(re.findall(r'\bunsafe\s+(?:extern\s+"C"\s+)?fn\b', code))
        blocks, inner = unsafe_block_stats(code)
        total_ublk += blocks
        total_inner += inner
        # Stop at the method's matching brace. Extern declarations, following
        # impl headers and adjacent macros are not part of its control flow.
        source = tokens.sub(lambda m: m[0] if m[0] == '"C"' else '""', code)
        for m in fn_re.finditer(source):
            depth = 0
            for mark in re.finditer(r"[{};\[\]]", source[m.end():]):
                # An array type in the signature can contain a semicolon.
                if mark[0] in "{[":
                    depth += 1
                elif mark[0] in "}]":
                    depth -= 1
                if not depth and mark[0] in "};":
                    break
            if mark[0] == ";":
                continue
            body = source[m.end():m.end() + mark.end()]
            cc = len(re.findall(r"\b(?:if|else if|for|while|loop|match)\b|ensure!|&&|\|\||\?|=>", body)) + 1
            if cc > max_cc:
                max_cc = cc
                max_functions.clear()
            if cc == max_cc:
                max_functions.append(f"{rel}:{m.group(1)}")

    print(
        f"Unsafe boundary audit: forbid(unsafe_code) in domain modules, "
        f"fixed unsafe allowlist={len(ALLOWED_UNSAFE_FILES)} files, "
        f"isolated atomics, {extracted_loops} loop blocks in extracted Rust, 0 elsewhere; "
        f"{total_ufn} unsafe fn, {total_ublk} explicit unsafe blocks ({total_inner} inner SLOC), "
        f"{total_xmute} transmute, max ffi fn CC={max_cc} ({', '.join(max_functions)})"
    )
    check_unsafe_limits(total_ufn, total_ublk, total_inner)
    if total_xmute > 1:
        raise SystemExit(f"Unexpected transmute growth in production: {total_xmute}")
    if max_cc > 10:
        raise SystemExit(f"FFI function complexity too high: {', '.join(max_functions)} CC={max_cc} > 10")


print("Physical  SLOC  File")
verified = {"src/lib.rs"} | {
    p.as_posix() for folder in ("arch", "hook", "runtime")
    for p in Path("src", folder).glob("*.rs")
}
core_lines, core_sloc = measure(*sorted(verified))
ffi_lines, ffi_sloc = measure("src", "build.rs", *(":!" + p for p in verified))
header_lines, header_sloc = measure("bindings/c/inline_hook.h")
abi_lines, abi_sloc = ffi_lines + header_lines, ffi_sloc + header_sloc
lines = core_lines + abi_lines
sloc = core_sloc + abi_sloc
print(f"{lines:8} {sloc:5}  Total")
print(f"{core_lines:8} {core_sloc:5}  Extracted Rust "
      f"({core_lines / lines:.2%} physical, {core_sloc / sloc:.2%} SLOC)")
print(f"{ffi_lines:8} {ffi_sloc:5}  Platform boundary (including assembly and build script)")
audit_unsafe_and_complexity()
violations = []
# Use the measured fraction directly so rounding cannot change the floor.
sloc_ceiling = 7600
extracted_baseline = 5332
if sloc > sloc_ceiling:
    violations.append(f"Production SLOC exceeds {sloc_ceiling} by {sloc - sloc_ceiling}")
if sloc_ceiling * core_sloc < extracted_baseline * sloc:
    violations.append(
        f"Extracted Rust share {core_sloc}/{sloc} is below {extracted_baseline}/{sloc_ceiling}"
    )
if violations:
    raise SystemExit("\n".join(violations))
