#!/usr/bin/env bash
# Check that every public function in solmath-fields/src and solmath-hash/src
# has a row in proofs/coverage.tsv, every named theorem exists in its Lean
# file, and no Lean file in proofs/lean (including SolmathFields/ and
# SolmathHash/, excluding only the unimported template) contains sorry, axiom,
# native_decide, admit, unsafe, opaque, or implemented_by.
set -euo pipefail

proofs_dir=$(cd "$(dirname "$0")" && pwd)
fields_dir=$(cd "$proofs_dir/.." && pwd)
hash_dir=$(cd "$fields_dir/../solmath-hash" && pwd)

python3 "$proofs_dir/generate_checked.py" --check
python3 - "$fields_dir" "$hash_dir" "$proofs_dir" <<'PY'
import os
import re
import sys

fields_dir, hash_dir, proofs_dir = sys.argv[1], sys.argv[2], sys.argv[3]
lean_dir = os.path.join(proofs_dir, "lean")
tsv_path = os.path.join(proofs_dir, "coverage.tsv")

errors = []

def extract_rust_pub_fns(crate_name, root):
    items = []
    for dirpath, _, filenames in sorted(os.walk(root)):
        for fn in sorted(filenames):
            if not fn.endswith(".rs"):
                continue
            path = os.path.join(dirpath, fn)
            rel = os.path.relpath(path, root)
            mod_base = rel[:-3]
            if mod_base.endswith("/mod"):
                mod_base = mod_base[:-4]
            mod_base = mod_base.replace("/", "::")
            if mod_base == "lib":
                mod_base = ""
            with open(path, encoding="utf-8") as f:
                lines = f.readlines()
            depth = 0
            stack = []
            in_block_comment = False
            for idx, raw in enumerate(lines, 1):
                line = raw
                out = []
                i = 0
                while i < len(line):
                    if in_block_comment:
                        if line[i:i+2] == "*/":
                            in_block_comment = False
                            i += 2
                        else:
                            i += 1
                    else:
                        if line[i:i+2] == "/*":
                            in_block_comment = True
                            i += 2
                        elif line[i:i+2] == "//":
                            break
                        else:
                            out.append(line[i])
                            i += 1
                code = "".join(out)
                s = code.strip()
                m_mod = re.match(r"^pub\s+mod\s+([A-Za-z0-9_]+)\s*\{", s)
                if m_mod:
                    stack.append(("mod", m_mod.group(1), depth))
                m_impl = re.match(
                    r"^impl(?:<[^>]*>)?\s+(?:[A-Za-z0-9_:<>]+\s+for\s+)?([A-Za-z0-9_]+)",
                    s,
                )
                if m_impl and "{" in s:
                    stack.append(("impl", m_impl.group(1), depth))
                m_fn = re.match(r"^pub\s+(?:const\s+)?fn\s+([A-Za-z0-9_]+)\b", s)
                if m_fn:
                    mods = [mod_base] if mod_base else []
                    impls = []
                    for k, n, _ in stack:
                        if k == "mod":
                            mods.append(n)
                        elif k == "impl":
                            impls.append(n)
                    mod_str = "::".join(mods)
                    item = ("::".join(impls) + "::" if impls else "") + m_fn.group(1)
                    items.append((crate_name, mod_str, item, f"{crate_name}/src/{rel}:{idx}"))
                depth += code.count("{") - code.count("}")
                while stack and depth <= stack[-1][2]:
                    stack.pop()
    return items

fields_items = extract_rust_pub_fns("solmath-fields", os.path.join(fields_dir, "src"))
hash_items = extract_rust_pub_fns("solmath-hash", os.path.join(hash_dir, "src"))
rust_items = fields_items + hash_items
rust_keys = [(c, m, it) for c, m, it, _ in rust_items]

if not os.path.isfile(tsv_path):
    sys.exit(f"missing {tsv_path}")

rows = []
seen = set()
with open(tsv_path, encoding="utf-8") as f:
    for lineno, line in enumerate(f, 1):
        line = line.rstrip("\n")
        if not line:
            continue
        parts = line.split("\t")
        if lineno == 1 and parts == ["crate", "module", "item", "theorem", "file"]:
            continue
        if len(parts) != 5:
            errors.append(f"coverage.tsv:{lineno}: expected 5 tab-separated columns, got {len(parts)}")
            continue
        crate, mod, item, thm, lean_file = parts
        key = (crate, mod, item)
        if key in seen:
            errors.append(f"coverage.tsv:{lineno}: duplicate row for {crate} {mod}::{item}")
        seen.add(key)
        rows.append((lineno, crate, mod, item, thm, lean_file))

rust_key_set = set(rust_keys)
if len(fields_items) != 435:
    errors.append(f"expected 435 public functions in solmath-fields, got {len(fields_items)}")
if len(hash_items) != 56:
    errors.append(f"expected 56 public functions in solmath-hash, got {len(hash_items)}")
if len(rust_key_set) != len(rust_keys) or len(rust_keys) != 491:
    errors.append(f"expected 491 distinct public functions total, got {len(rust_key_set)}")

for crate, mod, item, loc in rust_items:
    if (crate, mod, item) not in seen:
        errors.append(f"uncovered public function: {crate} {mod}::{item} ({loc})")
for lineno, crate, mod, item, _, _ in rows:
    if (crate, mod, item) not in rust_key_set:
        errors.append(f"coverage.tsv:{lineno}: no matching pub fn for {crate} {mod}::{item}")

def index_lean_theorems(path):
    thms = set()
    ns_stack = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)\b", s)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            m_end = re.match(r"^end\s+([A-Za-z0-9_.]+)\b", s)
            if m_end:
                if ns_stack and ns_stack[-1] == m_end.group(1):
                    ns_stack.pop()
                continue
            m_thm = re.match(r"^(?:@\[[^\]]*\]\s+)?(?:theorem|lemma)\s+([A-Za-z0-9._']+)", s)
            if m_thm:
                name = m_thm.group(1)
                full = ".".join(ns_stack + [name]) if ns_stack else name
                thms.add(full)
    return thms

lean_index = {}
for lineno, crate, mod, item, thm_field, lean_file in rows:
    fpath = os.path.join(lean_dir, lean_file)
    if not os.path.isfile(fpath):
        errors.append(f"coverage.tsv:{lineno}: Lean file not found: {lean_file}")
        continue
    if lean_file not in lean_index:
        lean_index[lean_file] = index_lean_theorems(fpath)
    for thm in [t.strip() for t in thm_field.split(",") if t.strip()]:
        if thm not in lean_index[lean_file]:
            errors.append(f"coverage.tsv:{lineno}: theorem {thm} not found in {lean_file}")

checked_theorems = set()
for group in ("M31", "Goldilocks", "BabyBear", "KoalaBear", "Poseidon", "Tower"):
    checked_theorems.update(index_lean_theorems(os.path.join(lean_dir, f"Checked{group}.lean")))
for lineno, crate, mod, item, thm_field, _ in rows:
    off_ns = "SolmathHash" if crate == "solmath-hash" else "SolmathFields"
    on_ns = "SolmathHashChecked" if crate == "solmath-hash" else "SolmathFieldsChecked"
    for name in thm_field.split(","):
        checked = name.strip().replace(off_ns + ".", on_ns + ".", 1)
        if checked not in checked_theorems:
            errors.append(f"coverage.tsv:{lineno}: missing checked theorem {checked}")

forbidden_re = re.compile(r"\b(sorry|axiom|native_decide|admit|unsafe|opaque|implemented_by)\b")
import_template_re = re.compile(r"^\s*(?:public\s+)?import\b.*\bFunsExternal_Template\b")

def strip_lean_comments(lines):
    block_depth = 0
    for lineno, line in enumerate(lines, 1):
        out = []
        i = 0
        n = len(line)
        in_str = False
        while i < n:
            if block_depth > 0:
                if line[i:i+2] == "/-":
                    block_depth += 1
                    i += 2
                elif line[i:i+2] == "-/":
                    block_depth -= 1
                    i += 2
                else:
                    i += 1
            elif in_str:
                out.append(line[i])
                if line[i] == "\\" and i + 1 < n:
                    out.append(line[i + 1])
                    i += 2
                elif line[i] == '"':
                    in_str = False
                    i += 1
                else:
                    i += 1
            else:
                if line[i:i+2] == "/-":
                    block_depth += 1
                    i += 2
                elif line[i:i+2] == "--":
                    break
                elif line[i] == '"':
                    in_str = True
                    out.append(line[i])
                    i += 1
                else:
                    out.append(line[i])
                    i += 1
        yield lineno, "".join(out)

checked_lean_files = 0
for dirpath, dirnames, filenames in sorted(os.walk(lean_dir)):
    for fn in sorted(filenames):
        if not fn.endswith(".lean"):
            continue
        fpath = os.path.join(dirpath, fn)
        rel_p = os.path.relpath(fpath, lean_dir)
        if rel_p == os.path.join("SolmathFields", "FunsExternal_Template.lean"):
            continue
        checked_lean_files += 1
        with open(fpath, encoding="utf-8") as f:
            for lineno, code_line in strip_lean_comments(f):
                m = forbidden_re.search(code_line)
                if m:
                    errors.append(f"{rel_p}:{lineno}: forbidden token '{m.group(1)}'")
                if import_template_re.search(code_line):
                    errors.append(f"{rel_p}:{lineno}: forbidden reference to FunsExternal_Template")

if errors:
    for e in errors:
        print(f"FAIL: {e}", file=sys.stderr)
    sys.exit(1)

f_rows = sum(1 for r in rows if r[1] == "solmath-fields")
h_rows = sum(1 for r in rows if r[1] == "solmath-hash")
print(
    f"solmath-fields: {f_rows}/{len(fields_items)} public functions (both overflow settings); "
    f"solmath-hash: {h_rows}/{len(hash_items)} public functions (both overflow settings); "
    f"total: {len(rows)}/{len(rust_items)}, {len(checked_theorems)} checked theorems, "
    f"{checked_lean_files} Lean proof files free of sorry/axiom/native_decide/admit/unsafe/opaque/implemented_by"
)
PY
