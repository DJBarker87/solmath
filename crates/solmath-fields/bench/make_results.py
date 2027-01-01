#!/usr/bin/env python3
"""Collect bench/out/*.tsv (and bench/experiments/measured.tsv) into one JSON
document on stdout, and write bench/out/TABLES.md with the same numbers.

    make_results.py PLATFORM_TOOLS_DIR
"""
import hashlib, json, os, re, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, "out")
tools = sys.argv[1]


def sh(*a, cwd=here):
    try:
        return subprocess.run(a, capture_output=True, text=True, cwd=cwd).stdout.strip()
    except FileNotFoundError:
        return ""


def cu(path):
    rows = {}
    for l in open(path):
        k, lib, name, op, per, lo, hi, a, b, c = l.rstrip("\n").split("\t")
        rows[(k, lib)] = dict(key=k, library=lib, operation=name, opcode=int(op), ops_per_step=int(per),
                              steps_lo=int(lo), steps_hi=int(hi), cu_lo=int(a), cu_hi=int(b), cu=float(c))
    return rows


off = cu(os.path.join(out, "cu-overflow-off.tsv"))
on = cu(os.path.join(out, "cu-overflow-on.tsv"))
rows = []
for k, r in off.items():
    rows.append(dict(key=r["key"], library=r["library"], operation=r["operation"], opcode=r["opcode"],
                     cu_overflow_checks_off=r["cu"], cu_overflow_checks_on=on[k]["cu"],
                     raw_off=[r["steps_lo"], r["steps_hi"], r["ops_per_step"], r["cu_lo"], r["cu_hi"]],
                     raw_on=[on[k]["steps_lo"], on[k]["steps_hi"], on[k]["ops_per_step"], on[k]["cu_lo"], on[k]["cu_hi"]]))

size = []
for l in open(os.path.join(out, "size.tsv")):
    f, so, text, ro = l.split("\t")
    size.append(dict(features=f, elf_bytes=int(so), text_bytes=int(text), rodata_bytes=int(ro)))
stack = []
for l in open(os.path.join(out, "stack.tsv")):
    u, s, n = l.rstrip("\n").split("\t")
    stack.append(dict(function=n.replace("  ABOVE 2 KiB", ""), frame_bytes=int(u),
                      llvm_stack_sizes=int(s) if s else None))
exp = []
mp = os.path.join(here, "experiments", "measured.tsv")
if os.path.exists(mp):
    for l in open(mp):
        p, of, k, b, t = l.rstrip("\n").split("\t")
        exp.append(dict(patch=p, overflow_checks=of == "true", key=k, baseline=float(b) if b else None, patched=float(t)))

root = sh("git", "rev-parse", "--show-toplevel")
meta = dict(
    measured="all figures are measured compute units from Mollusk; none are estimated",
    method="CU(high step count) - CU(low step count), divided by (steps difference x operations per step); setup cancels",
    source_revision=os.environ.get("SOURCE_REVISION") or sh("git", "rev-parse", "HEAD"),
    translation_funs_sha256=hashlib.sha256(open(os.path.join(here, "../proofs/lean/SolmathFields/Funs.lean"), "rb").read()).hexdigest(),
    translation_types_sha256=hashlib.sha256(open(os.path.join(here, "../proofs/lean/SolmathFields/Types.lean"), "rb").read()).hexdigest(),
    src_dirty=bool(sh("git", "status", "--porcelain", "--", "../src")),
    target="sbpfv3-solana-solana (sBPF v3)",
    platform_tools=open(os.path.join(tools, "version.md")).read().split()[0] + " (Anza platform-tools v1.57; anza-xyz/rust commit)",
    rustc=sh(os.path.join(tools, "rust/bin/rustc"), "--version"),
    profile="opt-level 3, lto fat, codegen-units 1, panic abort",
    mollusk="mollusk-svm 0.17.1, loader v3, compute_unit_limit 40,000,000 (per-op figures are differences)",
    competitors={
        "Plonky3": "p3-* 0.8.0 from crates.io (p3-baby-bear, p3-goldilocks, p3-koala-bear, p3-mersenne-31, p3-field, p3-poseidon2, p3-symmetric)",
        "Starkraft": "stark-field, github.com/blueshift-gg/starkraft rev 447769e3bcf8faa72374bd6f17f6032a1df48454 (MIT), used as a dependency, nothing copied",
        "sbpf-stark-preview": "sbpf-stark-preview, github.com/Impius-Lab/sbpf-zk-bilinear rev 8a8839bb91c61b7afa2a813e6a27468b867ce688 (MIT OR Apache-2.0), used as a dependency, nothing copied",
        "risc0-core": "3.0.2 from crates.io",
        "Aspis Pool": "permute24_pool and merkle_node_compress_24_pool, vendored verbatim in bench/program/src/aspis_pool_w24.rs from public Aspis main 0313798f83b01c4b0bf468e8a402b617ec88c245",
        "ed25519-pokos": "solana-ed25519-pokos-verifier, github.com/solana-program/ed25519-pokos-program rev 7dfab6fd35a6d69329cfbbc234346fb974274001 (Apache-2.0), used as a dependency, nothing copied",
        "aten-constraints": "aten-constraints, github.com/kaylum54/aten rev a9401253150da7bccd3df85391e709e55ee5ed75 (Apache-2.0), used as a dependency, nothing copied",
        "zqash-core": "zqash-core (features = [bench-sets]), github.com/Zqashxyz/zqash rev ad3ab6f2f71e1062d3efe91244be647eeeed9cbd (MIT), used as a dependency, nothing copied",
        "audren-stark-core": "audren-stark-core (default-features = false), github.com/audren-xyz/audren rev 9192e4a0a5a5117593654e7ddfefcceb3f618810 (Apache-2.0), used as a dependency, nothing copied",
        "zk9-withdraw-arith": "github.com/cryptoghost1ng/zk9-solana-pq-reference rev 848c8bee50fada04f5ac68be93565cf81c4356a3 (Apache-2.0); work/solana-beta-withdraw-v1/crates/arithmetic/src/field.rs vendored unmodified in bench/third_party/zk9 with LICENSE and NOTICE (upstream crate depends on untracked generated/seed.bin)",
        "murkl": "github.com/exidz/murkl rev e13c5f97a57b0ddf28829ea50ff7cd5264c469f8: skipped; programs/stark-verifier is an Anchor 0.30 program with no license field in its Cargo.toml and no LICENSE file in the repository",
    },
)
doc = dict(meta=meta, cu=rows, elf_size=size, stack_frames=stack, experiments=exp)
json.dump(doc, sys.stdout, indent=1)
print()

# ---- markdown tables
LIBS = [
    "solmath-fields",
    "solmath-fields (wide)",
    "Plonky3 0.8.0",
    "Starkraft stark-field",
    "sbpf-stark-preview (8a8839bb)",
    "risc0-core 3.0.2",
    "Aspis Pool (vendored)",
    "ed25519-pokos (7dfab6fd)",
    "aten-constraints (a9401253)",
    "zqash-core (ad3ab6f2)",
    "audren-stark-core (9192e4a0)",
    "zk9-withdraw-arith (848c8bee)",
]
by = {}
for r in rows:
    by.setdefault(r["key"], {})[r["library"]] = r


def fmt(x):
    if x is None:
        return ""
    return f"{x:,.0f}" if x >= 100 else f"{x:.2f}".rstrip("0").rstrip(".") if x < 10 else f"{x:.1f}"


md = []
order = []
for r in rows:
    if r["key"] not in order:
        order.append(r["key"])
md.append("| key | operation | " + " | ".join(LIBS) + " |")
md.append("|:--|:--|" + "--:|" * len(LIBS))
for k in order:
    d = by[k]
    if "reference kernel" in d:
        continue
    name = d.get("solmath-fields", next(iter(d.values())))["operation"]
    cells = []
    for lib in LIBS:
        r = d.get(lib)
        if not r:
            cells.append("")
            continue
        a, b = r["cu_overflow_checks_off"], r["cu_overflow_checks_on"]
        cells.append(fmt(a) if abs(a - b) <= max(0.05, 0.005 * a) else f"{fmt(a)} / {fmt(b)}")
    md.append(f"| `{k}` | {name} | " + " | ".join(cells) + " |")
md.append("")
md.append("Reference kernels (not library code):")
md.append("")
md.append("| key | kernel | CU (checks off / on) |")
md.append("|:--|:--|--:|")
for k in order:
    r = by[k].get("reference kernel")
    if r:
        md.append(f"| `{k}` | {r['operation']} | {fmt(r['cu_overflow_checks_off'])} / {fmt(r['cu_overflow_checks_on'])} |")
md.append("")
md.append("Negation net of the `black_box` that keeps the chain from folding (derived: measured row minus measured baseline row):")
md.append("")
md.append("| key | library | net CU (checks off / on) |")
md.append("|:--|:--|--:|")
for k in order:
    if not k.endswith(".neg") and not k.endswith("_neg"):
        continue
    if k.startswith(("bb8", "bb5.", "kb5.")):
        continue
    bkey = (
        "baseline.black_box16" if k.startswith(("qm31", "kb4", "gl2."))
        else "baseline.black_box40" if k.startswith(("gl5.", "bb10.", "kb10."))
        else "baseline.black_box8" if k.startswith("gl.")
        else "baseline.black_box"
    )
    base = by[bkey]["reference kernel"]
    for lib, r in by[k].items():
        a = r["cu_overflow_checks_off"] - base["cu_overflow_checks_off"]
        b = r["cu_overflow_checks_on"] - base["cu_overflow_checks_on"]
        md.append(f"| `{k}` | {lib} | {a:.2f} / {b:.2f} |")
md.append("")
md.append("| features | ELF bytes | .text bytes | .rodata bytes |")
md.append("|:--|--:|--:|--:|")
for s in size:
    md.append(f"| {s['features']} | {s['elf_bytes']:,} | {s['text_bytes']:,} | {s['rodata_bytes']:,} |")
md.append("")
md.append("| function | frame bytes |")
md.append("|:--|--:|")
for s in stack:
    if s["frame_bytes"] > 0:
        md.append(f"| {s['function']} | {s['frame_bytes']} |")
open(os.path.join(out, "TABLES.md"), "w").write("\n".join(md) + "\n")
