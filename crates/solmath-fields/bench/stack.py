#!/usr/bin/env python3
"""Stack-frame use per function of an sBPF v3 ELF.

    stack.py LLVM_BIN ELF [PREFIX]

sBPF v3 gives every call a fixed 4,096-byte frame addressed downward from r10.
The SBF backend places a function's stack objects from the bottom of the
frame, so the bytes a function uses are 4096 minus the lowest offset `o` in
any `[r10 - o]` access, plus that access's width. The figure is read from the
disassembly of the code as compiled; the `.stack_sizes` section (when built
with -Z emit-stack-sizes) is printed next to it for comparison.
"""
import re, subprocess, sys
llvm, elf = sys.argv[1], sys.argv[2]
prefix = sys.argv[3] if len(sys.argv) > 3 else ""
dis = subprocess.run([f"{llvm}/llvm-objdump", "-d", "--no-show-raw-insn", elf], capture_output=True, text=True).stdout
width = {"b": 1, "h": 2, "w": 4, "dw": 8}
use, cur = {}, None
for l in dis.splitlines():
    m = re.match(r"^[0-9a-f]+ <(.*)>:", l)
    if m:
        cur = m.group(1); use[cur] = 0; continue
    m = re.search(r"\b(?:ldx|stx|st)(dw|w|h|b)\b.*\[r10 - 0x([0-9a-f]+)\]", l)
    if m and cur:
        o = int(m.group(2), 16)
        use[cur] = max(use[cur], 4096 - o + width[m.group(1)])
ss = {}
r = subprocess.run([f"{llvm}/llvm-readobj", "--stack-sizes", elf], capture_output=True, text=True).stdout
for fs, sz in re.findall(r"Functions: \[(.*?)\]\s+Size: (0x[0-9a-f]+)", r):
    for f in fs.split(", "):
        ss[f] = int(sz, 16)
def idents(f):
    """Identifiers of a v0-mangled Rust symbol (crate disambiguators skipped)."""
    out, i = [], 2 if f.startswith("_R") else 0
    while i < len(f):
        c = f[i]
        if c == "s" and i > 0 and f[i - 1] in "CNMXY" or c == "s" and f[i - 1] == "C":
            j = f.find("_", i)
            i = j + 1 if j >= 0 else len(f)
            continue
        if c.isdigit():
            j = i
            while j < len(f) and f[j].isdigit():
                j += 1
            n = int(f[i:j])
            if j < len(f) and f[j] == "_":
                j += 1
            out.append(f[j:j + n])
            i = j + n
            continue
        i += 1
    return out
def name(f):
    if f.startswith("probe_"):
        return f[6:]
    ids = [t for t in idents(f) if t != "solmath_fields"]
    return "(own frame) " + "::".join(ids) if ids else f
rows = [(use[f], ss.get(f, ""), name(f)) for f in use if f.startswith(prefix) or "solmath_fields" in f]
for u, s, n in sorted(rows, key=lambda x: (-x[0], x[2])):
    flag = "  ABOVE 2 KiB" if u > 2048 else ""
    print(f"{u}\t{s}\t{n}{flag}")
