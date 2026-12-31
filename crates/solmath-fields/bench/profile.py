#!/usr/bin/env python3
"""Instruction-level profile of one benchmark opcode on the executed path.

    profile.py RUNNER_TRACE ELF LLVM_BIN OP LO HI PER

Runs the opcode at step counts LO and HI with Mollusk register tracing, takes
the difference of the two traces (so setup cancels) and divides by
(HI - LO) * PER. Prints executed instructions per operation by function and by
instruction class (mod64, mul, alu, load, store, branch, call, memcpy, ...).
Every sBPF instruction costs 1 CU, so the totals equal the CU figure.
"""
import collections, glob, os, re, struct, subprocess, sys, tempfile

def symbols(llvm, elf):
    out = subprocess.run([f"{llvm}/llvm-readelf", "-s", "-S", elf], capture_output=True, text=True).stdout
    text = None
    for l in out.splitlines():
        m = re.search(r"\]\s+\.text\s+PROGBITS\s+([0-9a-f]+)", l)
        if m:
            text = int(m.group(1), 16)
    syms = []
    for l in out.splitlines():
        p = l.split()
        if len(p) >= 8 and p[3] == "FUNC" and int(p[2]) > 0:
            syms.append((int(p[1], 16), int(p[2]), p[7]))
    syms.sort()
    return text, syms

def demangle(s):
    try:
        r = subprocess.run(["rustfilt"], input=s, capture_output=True, text=True)
        if r.returncode == 0 and r.stdout.strip():
            return r.stdout.strip()
    except FileNotFoundError:
        pass
    m = re.findall(r"\d+([A-Za-z_][A-Za-z0-9_]*)", s)
    return "::".join(m[-3:]) if m else s

def mnemonics(llvm, elf):
    """Address -> mnemonic from llvm-objdump (which knows the emitted encoding)."""
    out = subprocess.run([f"{llvm}/llvm-objdump", "-d", "--no-show-raw-insn", elf],
                         capture_output=True, text=True).stdout
    mn = {}
    for l in out.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)", l)
        if m:
            mn[int(m.group(1), 16)] = m.group(2)
    return mn

def classify(m):
    if m.startswith("mod") or m.startswith("urem") or m.startswith("srem"):
        return "mod"
    if m.startswith("mul") or m.startswith("lmul") or m.startswith("uhmul"):
        return "mul"
    if "div" in m:
        return "div"
    if m.startswith("ldx"):
        return "load"
    if m.startswith("st"):
        return "store"
    if m == "lddw":
        return "lddw"
    if m.startswith("mov"):
        return "mov"
    if m.startswith("call"):
        return "call"
    if m in ("exit", "return"):
        return "exit"
    if m == "ja":
        return "jump"
    if m.startswith("j"):
        return "branch"
    return "alu"

def trace(runner, elf, op, n):
    d = tempfile.mkdtemp()
    subprocess.run([runner, "profile", elf, str(op), str(n), d], check=True,
                   capture_output=True, env=dict(os.environ, RUST_LOG="off"))
    regs = glob.glob(f"{d}/*.regs")
    assert len(regs) == 1, regs
    base = regs[0][:-5]
    r = open(regs[0], "rb").read()
    ins = open(base + ".insns", "rb").read()
    pcs = [struct.unpack_from("<Q", r, 96 * i + 88)[0] for i in range(len(r) // 96)]
    opcs = [ins[8 * i] for i in range(len(ins) // 8)]
    return pcs, opcs

def histo(pcs, opcs, text, syms, mn):
    import bisect
    starts = [s[0] for s in syms]
    by_fn = collections.Counter()
    by_cls = collections.Counter()
    by_fn_cls = collections.Counter()
    for pc, o in zip(pcs, opcs):
        a = text + 8 * pc
        k = bisect.bisect_right(starts, a) - 1
        f = syms[k][2] if k >= 0 and a < syms[k][0] + syms[k][1] else "?"
        c = classify(mn.get(a, "?"))
        by_fn[f] += 1
        by_cls[c] += 1
        by_fn_cls[(f, c)] += 1
    return by_fn, by_cls, by_fn_cls

def main():
    runner, elf, llvm, op, lo, hi, per = sys.argv[1:8]
    lo, hi, per = int(lo), int(hi), int(per)
    text, syms = symbols(llvm, elf)
    mn = mnemonics(llvm, elf)
    a = histo(*trace(runner, elf, op, lo), text, syms, mn)
    b = histo(*trace(runner, elf, op, hi), text, syms, mn)
    k = (hi - lo) * per
    total = sum(b[1].values()) - sum(a[1].values())
    print(f"op {op}: {total / k:.2f} instructions per operation")
    print("  by class: " + ", ".join(
        f"{c} {(b[1][c] - a[1][c]) / k:.2f}" for c in sorted(b[1], key=lambda c: -(b[1][c] - a[1][c]))
        if b[1][c] != a[1][c]))
    for f in sorted(b[0], key=lambda f: -(b[0][f] - a[0][f])):
        dv = b[0][f] - a[0][f]
        if dv == 0:
            continue
        parts = ", ".join(f"{c} {(b[2][(f, c)] - a[2][(f, c)]) / k:.2f}"
                          for c in sorted({c for (g, c) in b[2] if g == f},
                                          key=lambda c: -(b[2][(f, c)] - a[2][(f, c)]))
                          if b[2][(f, c)] != a[2][(f, c)])
        print(f"  {dv / k:10.2f}  {demangle(f)}: {parts}")

main()
