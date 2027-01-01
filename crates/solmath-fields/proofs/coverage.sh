#!/usr/bin/env bash
# Check that every public function in src/ has a row in proofs/coverage.tsv,
# every named theorem exists in its Lean file, and no Lean file in proofs/lean
# (including SolmathFields/, excluding only the unimported template) contains
# sorry, axiom, native_decide, or admit.
set -euo pipefail

proofs_dir=$(cd "$(dirname "$0")" && pwd)
crate_dir=$(cd "$proofs_dir/.." && pwd)

python3 "$proofs_dir/generate_checked.py" --check
python3 - "$crate_dir" "$proofs_dir" <<'PY'
import os
import re
import sys

crate_dir, proofs_dir = sys.argv[1], sys.argv[2]
src_dir = os.path.join(crate_dir, "src")
lean_dir = os.path.join(proofs_dir, "lean")
tsv_path = os.path.join(proofs_dir, "coverage.tsv")

errors = []

# (a) Extract every `pub fn` / `pub const fn` from src/, tracking nested pub mod and impl blocks.
def extract_rust_pub_fns(root):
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
            stack = []  # (kind, name, open_depth)
            in_block_comment = False
            for idx, raw in enumerate(lines, 1):
                # Strip block and line comments for brace/item tracking.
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
                    items.append((mod_str, item, f"{rel}:{idx}"))
                depth += code.count("{") - code.count("}")
                while stack and depth <= stack[-1][2]:
                    stack.pop()
    return items

rust_items = extract_rust_pub_fns(src_dir)
rust_keys = [(m, it) for m, it, _ in rust_items]

# Load coverage.tsv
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
        if lineno == 1 and parts == ["module", "item", "theorem", "file"]:
            continue
        if len(parts) != 4:
            errors.append(f"coverage.tsv:{lineno}: expected 4 tab-separated columns, got {len(parts)}")
            continue
        mod, item, thm, lean_file = parts
        key = (mod, item)
        if key in seen:
            errors.append(f"coverage.tsv:{lineno}: duplicate row for {mod}::{item}")
        seen.add(key)
        rows.append((lineno, mod, item, thm, lean_file))

# (b) Every public function must have a row, and every row must match an existing public function.
rust_key_set = set(rust_keys)
if len(rust_key_set) != len(rust_keys) or len(rust_keys) != 477:
    errors.append("expected 477 distinct public functions")
for mod, item, loc in rust_items:
    if (mod, item) not in seen:
        errors.append(f"uncovered public function: {mod}::{item} ({loc})")
for lineno, mod, item, _, _ in rows:
    if (mod, item) not in rust_key_set:
        errors.append(f"coverage.tsv:{lineno}: no matching pub fn for {mod}::{item}")

# (c) Index theorems (with namespace qualification) per Lean file and verify every row.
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
for lineno, mod, item, thm_field, lean_file in rows:
    fpath = os.path.join(lean_dir, lean_file)
    if not os.path.isfile(fpath):
        errors.append(f"coverage.tsv:{lineno}: Lean file not found: {lean_file}")
        continue
    if lean_file not in lean_index:
        lean_index[lean_file] = index_lean_theorems(fpath)
    for thm in [t.strip() for t in thm_field.split(",") if t.strip()]:
        if thm not in lean_index[lean_file]:
            errors.append(f"coverage.tsv:{lineno}: theorem {thm} not found in {lean_file}")

# The generator checks the mapping of each row to the exact translated name.
# Lean checks that at least one theorem per row mentions that constant.
checked_theorems = set()
for group in ("M31", "Goldilocks", "BabyBear", "KoalaBear", "Poseidon", "Tower"):
    checked_theorems.update(index_lean_theorems(os.path.join(lean_dir, f"Checked{group}.lean")))
for lineno, mod, item, thm_field, _ in rows:
    for name in thm_field.split(","):
        checked = name.strip().replace("SolmathFields.", "SolmathFieldsChecked.", 1)
        if checked not in checked_theorems:
            errors.append(f"coverage.tsv:{lineno}: missing checked theorem {checked}")

# (d) Fail on any sorry, axiom, native_decide, or admit in proofs/lean, including
# SolmathFields/ (skipping only the unimported Aeneas template file
# SolmathFields/FunsExternal_Template.lean, and verifying nothing imports it).
forbidden_re = re.compile(r"\b(sorry|axiom|native_decide|admit)\b")
import_template_re = re.compile(r"^\s*(?:public\s+)?import\b.*\bFunsExternal_Template\b")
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
            for lineno, line in enumerate(f, 1):
                m = forbidden_re.search(line)
                if m:
                    errors.append(f"{rel_p}:{lineno}: forbidden token '{m.group(1)}'")
                if import_template_re.search(line):
                    errors.append(f"{rel_p}:{lineno}: forbidden reference to FunsExternal_Template")

if errors:
    for e in errors:
        print(f"FAIL: {e}", file=sys.stderr)
    sys.exit(1)

print(
    f"overflow checks off: {len(rows)}/{len(rust_items)} public functions, "
    f"overflow checks on: {len(rows)}/{len(rust_items)} public functions, "
    f"{len(checked_theorems)} theorem references per setting, "
    f"{checked_lean_files} Lean proof files free of sorry/axiom/native_decide/admit"
)
PY
