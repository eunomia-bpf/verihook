"""Lower every local Charon ULLBC body to a Lean control-flow graph.

Edges come from the serialized AST, including unwinds. The block payload
preserves Charon's disassembly with operands, independently of the edges.
Identical graphs are shared between targets.
"""
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import subprocess

cache = Path(os.getenv("XDG_CACHE_HOME", Path.home() / ".cache"))
charon = cache / "hax/tools/charon/nightly-2026.12.03/charon"
work = Path("verification/llbc")
output = Path("verification/InlineHookCore/Runtime.lean")
targets = {
    "LinuxX86": "x86_64-unknown-linux-gnu",
    "LinuxArm": "aarch64-unknown-linux-gnu",
    "DarwinX86": "x86_64-apple-darwin",
    "DarwinArm": "aarch64-apple-darwin",
}


def symbol(meta):
    parts = []
    for part in meta["name"]:
        if "Ident" in part:
            name, index = part["Ident"]
        elif "Builtin" in part:
            name, index = part["Builtin"]
        else:
            continue
        if not isinstance(name, str):
            continue
        parts.append(name + (str(index) if index else ""))
    return "::".join(parts)


def exit_edges(term, names, methods):
    if isinstance(term, str):
        return term, []
    [(kind, data)] = term.items()
    if kind == "Switch":
        return kind, data["branches"]
    if kind == "Goto":
        return kind, [data["target"]]
    if kind == "UnwindTerminate":
        return kind, []
    if kind == "InlineAsm":
        successors = [data["fallthrough"], *data["labels"], data["on_unwind"]]
    elif kind in ("Call", "Assert", "Drop"):
        successors = [data["target"], data["on_unwind"]]
        if kind == "Call":
            fn = data["call"]["func"]
            callee = fn.get("Regular", {}).get("kind", {})
            if "Fun" in callee:
                kind = names[callee["Fun"]]
            elif "Trait" in callee:
                ref, index = callee["Trait"]
                key = ref["Value"][0] if "Value" in ref else ref["Deduplicated"]
                kind = symbol(methods[key][index]["skip_binder"]["item_meta"])
            elif "Dynamic" in fn:
                kind = "Indirect"
            else:
                raise ValueError(fn)
        elif kind == "Drop":
            callee = data.get("fn_ptr", {}).get("kind", {})
            if isinstance(callee, dict) and "Fun" in callee:
                kind = f"Drop({names[callee['Fun']]})"
    else:
        raise ValueError(term)
    return kind, [i for i in successors if i is not None]


def adapter_facts(crate, label, out):
    # Keep the enum discriminants and promoted C strings lost in the printed CFG.
    enums = {}
    for ty in crate["type_decls"]:
        if not ty:
            continue
        name = symbol(ty["item_meta"])
        if name in ("verihook::sys::os::Sys", "verihook::sys::os::Call"):
            variants = ty["kind"]["Enum"]
            enums[ty["def_id"]] = [name.split("::")[-1] + "::" + v["name"] for v in variants]
            if name == "verihook::sys::os::Sys":
                numbers = [f'("{v["name"]}", {v["discriminant"]["Unsigned"][1]})' for v in variants]
                print(f"def numbers{label} : List (String × Nat) := [{', '.join(numbers)}]", file=out)
    if label.startswith("Darwin"):
        chars = {}
        strings = []
        for glob in crate["global_decls"]:
            if not glob or not symbol(glob["item_meta"]).startswith("verihook::sys::os::vm::PromotedConst"):
                continue
            fields = glob["value"]["Value"][1][0]["Adt"][1]
            data = []
            for byte in fields[0]["Value"][1][0]["Array"]:
                if "Value" in byte:
                    idx, (value, _) = byte["Value"]
                    chars[idx] = int(value["Integer"]["Signed"][1])
                else:
                    idx = byte["Deduplicated"]
                data.append(chars[idx])
            strings.append(data)
        print(f"def symbols{label} : List (List UInt8) := {strings}", file=out)
    return enums


def extract(target, label, out):
    path = work / (target + ".ullbc")
    # The rlib needs no cross-linker. Include the C library's panic handler.
    subprocess.run([charon, "cargo", "--ullbc", "--sysroot", "default",
                    "--rustc-arg=--cfg=ih_standalone", "--dest-file", path,
                    "--", "--locked", "-p", "verihook", "--lib", "--target", target],
                   check=True)
    # Charon interns trait references separately from types and spans. The
    # first occurrence can be outside a call (e.g. in a generic argument).
    traits = {}

    def collect_ref(obj):
        value = obj.get("Value")
        if isinstance(value, list) and len(value) == 2:
            key, ref = value
            if isinstance(ref, dict) and "trait_decl_ref" in ref:
                traits[key] = ref["trait_decl_ref"]["id"]
        return obj

    raw = json.loads(path.read_text(), object_hook=collect_ref)
    if raw["has_errors"]:
        raise ValueError(target)
    crate = raw["translated"]
    methods = {key: crate["trait_decls"][tid]["methods"] for key, tid in traits.items()}
    enums = adapter_facts(crate, label, out)
    functions = []
    names = {}
    for f in crate["fun_decls"]:
        if not f:
            continue
        meta = f["item_meta"]
        names[f["def_id"]] = symbol(meta)
        if not meta["is_local"] or "Extern" in f["body"]:
            continue
        if "Unstructured" not in f["body"] or meta["has_errors"]:
            raise ValueError(meta)
        functions.append(f)

    # Ask the printer for just these bodies, in the same order as the AST.
    crate["ordered_decls"] = [{"Fun": {"NonRec": f["def_id"]}} for f in functions]
    ordered = work / "ordered.ullbc"
    ordered.write_text(json.dumps(raw))
    text = subprocess.check_output([charon, "pretty-print", ordered], text=True)
    printed = iter(re.findall(r"^    bb(\d+)(?: \((?:cleanup|terminate)\))?: \{\n(.*?)^    \}$",
                               text, re.MULTILINE | re.DOTALL))
    for f in functions:
        meta = f["item_meta"]
        span = meta["span"]["Untagged"]["data"]
        source = os.path.normpath(crate["files"][span["file_id"]]["name"]["Local"])
        blocks = []
        constructors = []
        for i, b in enumerate(f["body"]["Unstructured"]["body"]):
            for stmt in b["statements"]:
                kind = stmt["kind"]
                if not isinstance(kind, dict) or "Assign" not in kind:
                    continue
                rhs = kind["Assign"][1]
                aggregate = rhs.get("Aggregate", [None])[0]
                if isinstance(aggregate, dict) and "Adt" in aggregate:
                    ty, variant, _ = aggregate["Adt"]
                    if ty["id"] in enums:
                        constructors.append((i, enums[ty["id"]][variant]))
            index, ops = next(printed)
            if int(index) != i:
                raise ValueError((target, meta["name"], index, i))
            event, edges = exit_edges(b["terminator"]["kind"], names, methods)
            blocks.append((event, tuple(edges), " ".join(l.strip() for l in ops.splitlines())))
        yield names[f["def_id"]], source, span["beg"]["line"], tuple(blocks), tuple(constructors)
    if next(printed, None) is not None:
        raise ValueError("extra printed blocks")


def generate():
    graphs = defaultdict(list)
    facts = output.with_name("AdapterFacts.lean")
    with facts.open("w") as out:
        print("-- Generated from the same four inputs as Runtime.lean.",
              "import InlineHookCore.Runtime", "", "namespace Flow.Runtime", "", sep="\n", file=out)
        for label, target in targets.items():
            for graph in extract(target, label, out):
                graphs[graph].append(label)
    sources = {source for _, source, _, _, _ in graphs}
    if missing := {str(p) for p in Path("src").rglob("*.rs")} - sources:
        raise ValueError(missing)
    sites = []
    serial = defaultdict(int)
    with output.open("w") as out:
        print("-- Generated by verification/extract.sh from Charon ULLBC.",
              "import InlineHookCore.Verification.Flow", "", "namespace Flow.Runtime",
              "set_option maxRecDepth 8192", "set_option maxHeartbeats 4000000", sep="\n", file=out)
        for (name, source, line, blocks, constructors), labels in sorted(graphs.items()):
            base = name.removeprefix("verihook::").removeprefix("sys::").replace("::", "_")
            serial[base] += 1
            suffix = "" if serial[base] == 1 else f"_{serial[base]}"
            for pc, tag in constructors:
                sites.append(f'  ("{name}", «{base}{suffix}», {pc}, "{tag}")')
            print(f"\n-- {source}:{line} {name} ({', '.join(labels)})", file=out)
            print(f"def «{base}{suffix}» : Body := ⟨[", file=out)
            rows = [f"  ⟨{json.dumps(event)}, {list(edges)}, {json.dumps(ops, ensure_ascii=False)}⟩"
                    for event, edges, ops in blocks]
            print(",\n".join(rows) + "], by decide +kernel⟩", file=out)
        print("\nend Flow.Runtime", file=out)
    with facts.open("a") as out:
        print("\ndef constructors : List (String × Body × Nat × String) := [", file=out)
        print(",\n".join(sites) + "]\n\nend Flow.Runtime", file=out)
    print(f"{len(graphs)} distinct bodies from {len(sources)} Rust sources")


if __name__ == "__main__":
    generate()
