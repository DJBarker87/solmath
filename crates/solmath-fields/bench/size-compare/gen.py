#!/usr/bin/env python3
"""Writes Cargo.toml, src/lib.rs and cases.tsv of the size-compare probe.

The same kind of program as bench/size-cases, for four libraries: solmath-fields
with solmath-hash (`ours`), Starkraft `stark-field` (`starkraft`),
`sbpf-stark-preview` (`preview`) and Plonky3 0.8.0 (`p3`), at the revisions of
bench/RESULTS.md. Each case is one cargo feature `c_LIBRARY_ROW`; with it the
entrypoint calls one operation of that library, or the operations of one set, on
inputs read from instruction data. `LIBRARY_nocall` depends on the library and
calls nothing. A row exists for a library only when the library has the operation.

The `ours` bodies are the probes of bench/stack/gen.py, as in bench/size-cases.
Every other body builds its operands with the library's own constructor from
integers and writes the result back the same way.

cases.tsv: case, library, row, CU key and implementation name in
bench/out/cu-overflow-*.tsv (empty when the CU bench has no such row), functions.
"""
import os

here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, "..", "stack", "gen.py")).read()
head = src.split("src = ['''")[0].replace("os.chdir(os.path.dirname(os.path.abspath(__file__)))", "")
scope = {}
exec(head, scope)
ours = dict(scope["probes"])

IMPL = {"ours": "solmath-fields", "starkraft": "Starkraft stark-field",
        "preview": "sbpf-stark-preview (8a8839bb)", "p3": "Plonky3 0.8.0"}
# row -> library -> (body, functions called, CU key)
rows = {}
order = []


def add(row, lib, body, fns, cu=None):
    if row not in rows:
        rows[row] = {}
        order.append(row)
    rows[row][lib] = (body, fns, row if cu is None else cu)


# ---------------------------------------------------------------- ours
def o(row, probe, cu=None):
    add(row, "ours", ours[probe], probe, cu)


for f, t, e in [("m31", "m31", "qm31"), ("bb", "babybear", "babybearext4"), ("kb", "koalabear", "koalabearext4")]:
    for op, fn in [("reduce", "reduce"), ("add", "add"), ("sub", "sub"), ("mul", "mul"), ("square", "square"), ("inv", "try_inv")]:
        o(f"{f}.{op}", f"{t}_{fn}")
    q = "qm31" if f == "m31" else f + "4"
    for op, fn in [("add", "add"), ("sub", "sub"), ("mul", "mul"), ("square", "square"), ("inv", "try_inv")]:
        o(f"{q}.{op}", f"{e}_{fn}")
o("gl.mul", "goldilocks_mul")
o("gl.inv", "goldilocks_try_inv")
o("gl.inv_vartime", "goldilocks_try_inv_vartime")
o("gl5.mul", "goldilocksext5_mul")
o("gl5.inv", "goldilocksext5_try_inv")
o("gl5.inv_vartime", "goldilocksext5_try_inv_vartime")
LAYOUTS = [("m31w24", "m31_w24"), ("bbw16", "babybear_w16"), ("bbw24", "babybear_w24"), ("kbw16", "koalabear_w16"),
           ("kbw24", "koalabear_w24"), ("glw8", "goldilocks_w8"), ("glw12", "goldilocks_w12"), ("glw16", "goldilocks_w16")]
for key, name in LAYOUTS:
    o(f"p2.{key}.perm", f"p2_{name}_permute")
    o(f"p2.{key}.compress", f"p2_{name}_compress")
    o(f"p2.{key}.hash64", f"p2_{name}_hash64")
    o(f"p2.{key}.merkle", f"p2_{name}_merkle_verify", f"p2.{key}.merkle20_verify")

# ---------------------------------------------------------------- Starkraft stark-field (BabyBear, quartic extension)
sf = lambda k: f"Fp::from_u32(rd(i,{k}) as u32)"
se = lambda k: f"Ext([{sf(k)},{sf(k + 1)},{sf(k + 2)},{sf(k + 3)}])"
SK = "use stark_field::{Ext, Fp}; "
for op, expr, fn in [("add", f"{sf(0)} + {sf(1)}", "add"), ("sub", f"{sf(0)} - {sf(1)}", "sub"), ("mul", f"{sf(0)} * {sf(1)}", "mul"),
                     ("square", f"{sf(0)}.square()", "square"), ("inv", f"{sf(0)}.inverse()", "inverse")]:
    add(f"bb.{op}", "starkraft", f"{SK}wr(o, ({expr}).as_u32() as u64)", f"Fp::{fn}")
sk_ext = [("add", f"{se(0)} + {se(4)}", "add"), ("sub", f"{se(0)} - {se(4)}", "sub"), ("mul", f"{se(0)} * {se(4)}", "mul"),
          ("square", f"{se(0)}.square()", "square"), ("inv", f"{se(0)}.inverse()", "inverse"),
          ("mul_base", f"{se(0)}.mul_base({sf(4)})", "mul_base")]
for op, expr, fn in sk_ext:
    add(f"bb4.{op}", "starkraft", f"{SK}let x = {expr}; wr(o, x.0[0].as_u32() as u64 ^ x.0[3].as_u32() as u64)", f"Ext::{fn}")

# ---------------------------------------------------------------- sbpf-stark-preview (QM31 and BabyBear quartic: add and multiply)
pq = lambda T, k: f"sbpf_stark_preview::{T}::new([rd(i,{k}) as u32, rd(i,{k + 1}) as u32, rd(i,{k + 2}) as u32, rd(i,{k + 3}) as u32])"
pout = "let x = ({e}).to_array(); wr(o, x[0] as u64 ^ x[3] as u64)"
add("m31.reduce", "preview", "wr(o, sbpf_stark_preview::m31_reduce64(rd(i,0)) as u64)", "m31_reduce64")
for row, T, fn in [("qm31.add", "Qm31", "add"), ("qm31.mul", "Qm31", "mul_rank7"), ("qm31.mul_karatsuba9", "Qm31", "mul_karatsuba9"),
                   ("bb4.add", "BabyBear4", "add"), ("bb4.mul", "BabyBear4", "mul_rank7"), ("bb4.mul_schoolbook", "BabyBear4", "mul_schoolbook")]:
    add(row, "preview", pout.format(e=f"{pq(T, 0)}.{fn}({pq(T, 4)})"), f"{T}::{fn}")

# ---------------------------------------------------------------- Plonky3 0.8.0
P3 = {"m31": ("p3_mersenne_31::Mersenne31", "p3_mersenne_31::QM31", "qm31"),
      "bb": ("p3_baby_bear::BabyBear", "BinomialExtensionField<F, 4>", "bb4"),
      "kb": ("p3_koala_bear::KoalaBear", "BinomialExtensionField<F, 4>", "kb4"),
      "gl": ("p3_goldilocks::Goldilocks", "BinomialExtensionField<F, 5>", "gl5")}


METHOD = {"add": "add", "sub": "sub", "mul": "mul", "square": "square", "inv": "try_inverse", "mul_base": "mul(base)"}


def p3el(f, k):
    return f"F::from_u64(rd(i,{k}))" if f == "gl" else f"F::from_u32(rd(i,{k}) as u32)"


def p3get(f, x):
    return f"{x}.as_canonical_u64()" if f == "gl" else f"{x}.as_canonical_u32() as u64"


def p3ext(f, k):
    j = f"j+{k}" if k else "j"
    return "<E as BasedVectorSpace<F>>::from_basis_coefficients_fn(|j| " + p3el(f, j) + ")"


for f, (F, E, q) in P3.items():
    use = f"use {F} as F; type E = {E}; "
    base = [("add", f"{p3el(f, 0)} + {p3el(f, 1)}"), ("sub", f"{p3el(f, 0)} - {p3el(f, 1)}"), ("mul", f"{p3el(f, 0)} * {p3el(f, 1)}"),
            ("square", f"{p3el(f, 0)}.square()"), ("inv", f"{{ let a = {p3el(f, 0)}; a.try_inverse().unwrap_or(a) }}")]
    ext = [("add", f"{p3ext(f, 0)} + {p3ext(f, 4)}"), ("sub", f"{p3ext(f, 0)} - {p3ext(f, 4)}"), ("mul", f"{p3ext(f, 0)} * {p3ext(f, 5 if f == 'gl' else 4)}"),
           ("square", f"{p3ext(f, 0)}.square()"), ("inv", f"{{ let a = {p3ext(f, 0)}; a.try_inverse().unwrap_or(a) }}"),
           ("mul_base", f"{p3ext(f, 0)} * {p3el(f, 4)}")]
    last = 4 if f == "gl" else 3
    for op, expr in base:
        add(f"{f}.{op}", "p3", f"{use}let x = {expr}; wr(o, {p3get(f, 'x')})", f"{F.split('::')[1]}::{METHOD[op]}")
    for op, expr in ext:
        add(f"{q}.{op}", "p3", f"{use}let x: E = {expr}; let c = BasedVectorSpace::<F>::as_basis_coefficients_slice(&x); "
            f"wr(o, {p3get(f, 'c[0]')} ^ {p3get(f, 'c[' + str(last) + ']')})",
            f"{E.replace('p3_mersenne_31::', '').replace('<F, ', '<' + F.split('::')[1] + ',')}::{METHOD[op]}")
    for v in ("gl", "gl5"):
        if f == "gl":
            r = rows[f"{v}.inv"]["p3"]
            add(f"{v}.inv_vartime", "p3", r[0], r[1])
# Plonky3's own constructions over its permutations, as in the CU bench:
# PaddingFreeSponge<P, W, R, DG> and TruncatedPermutation<P, 2, DG, W>.
P3P2 = [("m31w24", "m31", "p3_mersenne_31::default_mersenne31_poseidon2_24", 24, 14, 10),
        ("bbw16", "bb", "p3_baby_bear::default_babybear_poseidon2_16", 16, 8, 8),
        ("bbw24", "bb", "p3_baby_bear::default_babybear_poseidon2_24", 24, 16, 8),
        ("kbw16", "kb", "p3_koala_bear::default_koalabear_poseidon2_16", 16, 8, 8),
        ("kbw24", "kb", "p3_koala_bear::default_koalabear_poseidon2_24", 24, 16, 8),
        ("glw8", "gl", "p3_goldilocks::default_goldilocks_poseidon2_8", 8, 4, 4),
        ("glw12", "gl", "p3_goldilocks::default_goldilocks_poseidon2_12", 12, 8, 4),
        ("glw16", "gl", "p3_goldilocks::default_goldilocks_poseidon2_16", 16, 12, 4)]
for key, f, ctor, W, R, DG in P3P2:
    use = f"use {P3[f][0]} as F; let perm = {ctor}(); "
    arr = lambda n, k: f"core::array::from_fn(|j| {p3el(f, 'j+' + str(k))})"
    add(f"p2.{key}.perm", "p3", f"{use}let mut s: [F; {W}] = {arr(W, 0)}; perm.permute_mut(&mut s); wr(o, {p3get(f, 's[0]')})", "permute_mut")
    add(f"p2.{key}.compress", "p3", f"{use}let c = TruncatedPermutation::<_, 2, {DG}, {W}>::new(perm); let l: [F; {DG}] = {arr(DG, 0)}; "
        f"let r: [F; {DG}] = {arr(DG, DG)}; wr(o, {p3get(f, 'c.compress([l, r])[0]')})", "TruncatedPermutation::compress")
    add(f"p2.{key}.hash64", "p3", f"{use}let h = PaddingFreeSponge::<_, {W}, {R}, {DG}>::new(perm); let v: [F; 64] = {arr(64, 0)}; "
        f"let d: [F; {DG}] = h.hash_slice(&v); wr(o, {p3get(f, 'd[0]')})", "PaddingFreeSponge::hash_slice")
    add(f"p2.{key}.merkle", "p3", f"{use}let c = TruncatedPermutation::<_, 2, {DG}, {W}>::new(perm); let l: [F; {DG}] = {arr(DG, 0)}; "
        f"let p: [[F; {DG}]; 2] = [{arr(DG, 1)}, {arr(DG, 2)}]; let r: [F; {DG}] = {arr(DG, 3)}; "
        f"wr(o, (path_root(l, &p, 1, |a, b| c.compress([*a, *b])) == r) as u64)",
        "TruncatedPermutation::compress in the path loop of the CU bench (`merkle`)", f"p2.{key}.merkle20")

# ---------------------------------------------------------------- sets: several operations in one program
SETS = [
    ("set.bb_core", "BabyBear and its quartic extension: base add, sub, mul, inverse; extension add, sub, mul, square, inverse, mul by base",
     ["bb.add", "bb.sub", "bb.mul", "bb.inv", "bb4.add", "bb4.sub", "bb4.mul", "bb4.square", "bb4.inv", "bb4.mul_base"]),
    ("set.m31_core", "M31 and QM31: base add, sub, mul, inverse; extension add, sub, mul, square, inverse, mul by base",
     ["m31.add", "m31.sub", "m31.mul", "m31.inv", "qm31.add", "qm31.sub", "qm31.mul", "qm31.square", "qm31.inv", "qm31.mul_base"]),
    ("set.qm31_add_mul", "QM31 add and mul", ["qm31.add", "qm31.mul"]),
    ("set.bb4_add_mul", "BabyBear quartic extension add and mul", ["bb4.add", "bb4.mul"]),
    ("set.m31w24_hash_merkle", "Poseidon2 M31 width 24: hash of 64 elements and Merkle path check", ["p2.m31w24.hash64", "p2.m31w24.merkle"]),
    ("set.bbw24_hash_merkle", "Poseidon2 BabyBear width 24: hash of 64 elements and Merkle path check", ["p2.bbw24.hash64", "p2.bbw24.merkle"]),
    ("set.m31_core_hash_merkle", "set.m31_core with set.m31w24_hash_merkle",
     ["m31.add", "m31.sub", "m31.mul", "m31.inv", "qm31.add", "qm31.sub", "qm31.mul", "qm31.square", "qm31.inv", "qm31.mul_base",
      "p2.m31w24.hash64", "p2.m31w24.merkle"]),
]
add("bb4.mul_base", "ours", ours["babybearext4_mul_base"], "babybearext4_mul_base")
add("qm31.mul_base", "ours", ours["qm31_mul_m31"], "qm31_mul_m31")
LABEL = {}
cases = []  # (case, library, row, cu key, functions, [bodies])
for row in order:
    if row.endswith(".mul_base"):
        continue  # only used inside the sets
    if row not in ("qm31.mul_karatsuba9", "bb4.mul_schoolbook") and ("ours" not in rows[row] or len(rows[row]) < 2):
        continue  # a row needs ours and one other library; the two named rows are second multiplies of sbpf-stark-preview
    for lib, (body, fns, cu) in rows[row].items():
        cases.append((f"{lib}_{row.replace('.', '_')}", lib, row, cu, fns, [body]))
for name, label, members in SETS:
    LABEL[name] = label
    for lib in IMPL:
        if all(lib in rows[m] for m in members):
            cases.append((f"{lib}_{name.replace('.', '_')}", lib, name, "", ", ".join(rows[m][lib][1] for m in members),
                          [rows[m][lib][0] for m in members]))
for lib in IMPL:
    cases.append((f"{lib}_nocall", lib, "nocall", "", "", []))

features = "\n".join(f'c_{c[0]} = ["lib_{c[1]}"]' for c in cases)
open(os.path.join(here, "Cargo.toml"), "w").write(f'''# Generated by bench/size-compare/gen.py; do not edit.
[workspace]

[package]
name = "size-compare"
version = "0.0.0"
edition = "2021"
publish = false

[lib]
crate-type = ["cdylib"]

# One `lib_*` feature per library; each `c_LIBRARY_ROW` feature makes the
# entrypoint call one operation (or one set of operations) of that library.
[features]
lib_ours = ["dep:solmath-fields", "dep:solmath-hash"]
lib_starkraft = ["dep:stark-field"]
lib_preview = ["dep:sbpf-stark-preview"]
lib_p3 = ["dep:p3-baby-bear", "dep:p3-field", "dep:p3-goldilocks", "dep:p3-koala-bear", "dep:p3-mersenne-31", "dep:p3-poseidon2", "dep:p3-symmetric"]
{features}

# Comparator revisions as in bench/program/Cargo.toml (bench/RESULTS.md, "Revisions").
[dependencies]
solmath-fields = {{ path = "../..", optional = true }}
solmath-hash = {{ path = "../../../solmath-hash", optional = true }}
stark-field = {{ git = "https://github.com/blueshift-gg/starkraft", rev = "447769e3bcf8faa72374bd6f17f6032a1df48454", optional = true }}
sbpf-stark-preview = {{ git = "https://github.com/Impius-Lab/sbpf-zk-bilinear", rev = "8a8839bb91c61b7afa2a813e6a27468b867ce688", optional = true }}
p3-baby-bear = {{ version = "=0.8.0", default-features = false, optional = true }}
p3-field = {{ version = "=0.8.0", default-features = false, optional = true }}
p3-goldilocks = {{ version = "=0.8.0", default-features = false, optional = true }}
p3-koala-bear = {{ version = "=0.8.0", default-features = false, optional = true }}
p3-mersenne-31 = {{ version = "=0.8.0", default-features = false, optional = true }}
p3-poseidon2 = {{ version = "=0.8.0", default-features = false, optional = true }}
p3-symmetric = {{ version = "=0.8.0", default-features = false, optional = true }}

# The build profile is set by bench/size-cases.sh through CARGO_PROFILE_RELEASE_*.
[profile.release]
panic = "abort"
''')
lib = ['''//! One program per case: with feature `c_LIBRARY_ROW` the entrypoint calls one
//! operation, or one set of operations, of one library (cases.tsv) on inputs
//! read from instruction data. Without any feature it is the bare entrypoint.
//! Generated by bench/size-compare/gen.py; do not edit.
#![no_std]
#![cfg_attr(feature = "lib_p3", feature(alloc_error_handler))]
#![allow(unused, clippy::all)]
#[cfg(feature = "lib_ours")]
use solmath_fields::*;
#[cfg(feature = "lib_ours")]
use solmath_hash as _;
#[cfg(feature = "lib_starkraft")]
use stark_field as _;
#[cfg(feature = "lib_preview")]
use sbpf_stark_preview as _;
#[cfg(feature = "lib_p3")]
use p3::*;
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
/// Plonky3 0.8.0 links `alloc`: a bump allocator over the program heap, and the
/// traits and the Merkle path loop its cases use.
#[cfg(feature = "lib_p3")]
mod p3 {
    extern crate alloc;
    use core::alloc::{GlobalAlloc, Layout};
    pub use p3_field::{extension::BinomialExtensionField, BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField32, PrimeField64};
    pub use p3_symmetric::{CryptographicHasher, PaddingFreeSponge, Permutation, PseudoCompressionFunction, TruncatedPermutation};
    struct Bump;
    const HEAP: usize = 0x3_0000_0000;
    unsafe impl GlobalAlloc for Bump {
        unsafe fn alloc(&self, l: Layout) -> *mut u8 {
            let p = HEAP as *mut usize;
            let mut cur = *p;
            if cur == 0 {
                cur = HEAP + 32 * 1024;
            }
            cur = cur.saturating_sub(l.size()) & !(l.align() - 1);
            if cur < HEAP + 8 {
                return core::ptr::null_mut();
            }
            *p = cur;
            cur as *mut u8
        }
        unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
    }
    #[global_allocator]
    static A: Bump = Bump;
    #[alloc_error_handler]
    fn oom(_: Layout) -> ! {
        loop {}
    }
    /// The path loop of the CU bench (`merkle` in bench/program/src/lib.rs).
    #[inline(always)]
    pub fn path_root<D: Copy>(leaf: D, sib: &[D], idx: u64, c: impl Fn(&D, &D) -> D) -> D {
        let mut cur = leaf;
        let mut i = 0;
        while i < sib.len() {
            cur = if (idx >> i) & 1 == 1 { c(&sib[i], &cur) } else { c(&cur, &sib[i]) };
            i += 1;
        }
        cur
    }
}
#[inline(always)]
fn rd(i: *const u64, k: usize) -> u64 {
    unsafe { i.add(k).read_unaligned() }
}
#[inline(always)]
fn wr(o: *mut u64, v: u64) {
    unsafe { o.write_unaligned(v) }
}
#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *const u8) -> u64 {
    let i = input.add(16) as *const u64;
    let o = input.add(16) as *mut u64;
''']
for case, l, row, cu, fns, bodies in cases:
    if not bodies:
        continue
    lib.append(f'    #[cfg(feature = "c_{case}")]\n    {{\n')
    if len(bodies) == 1:
        lib.append(f"        {bodies[0]};\n")
    else:
        lib.append("        match *input.add(8) {\n")
        for k, b in enumerate(bodies):
            lib.append(f"            {k} => {{ {b}; }}\n")
        lib.append("            _ => {}\n        }\n")
    lib.append("    }\n")
lib.append("    0\n}\n")
open(os.path.join(here, "src", "lib.rs"), "w").write("".join(lib))
out = ["bare\t\t\t\t"]
for case, l, row, cu, fns, bodies in cases:
    out.append(f"{case}\t{l}\t{row}\t{cu + '|' + IMPL[l] if cu else ''}\t{fns}")
open(os.path.join(here, "cases.tsv"), "w").write("\n".join(out) + "\n")
open(os.path.join(here, "rows.tsv"), "w").write("\n".join(f"{n}\t{t}" for n, t in LABEL.items()) + "\n")
