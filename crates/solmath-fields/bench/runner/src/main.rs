//! Runs the benchmark ELF in Mollusk and prints one tab-separated line per
//! measurement: `key  library  operation  op  per  lo  hi  cu_lo  cu_hi  cu_per_op`.
//!
//!   runner bench ELF            the whole table
//!   runner one ELF OP N         CU of one invocation
//!   runner profile ELF OP N DIR register trace of one invocation (feature `trace`)
//!   runner diff                 differential test of sbpf-stark-preview against solmath-fields
use mollusk_svm::Mollusk;
use solana_instruction::Instruction;

/// (key, library, operation, opcode, operations per step, low and high step counts)
type Row = (&'static str, &'static str, &'static str, u16, u64, u8, u8);

const C: (u64, u8, u8) = (8, 20, 120); // cheap chained op
const I: (u64, u8, u8) = (8, 1, 3); // inversion
const P: (u64, u8, u8) = (1, 1, 9); // one permutation / one call
const H: (u64, u8, u8) = (1, 1, 5); // a few permutations per call
const M: (u64, u8, u8) = (1, 1, 3); // a Merkle path (20 permutations)

macro_rules! r {
    ($k:expr, $l:expr, $o:expr, $op:expr, $c:expr) => {
        ($k, $l, $o, $op, $c.0, $c.1, $c.2)
    };
}

const OURS: &str = "solmath-fields";
const P3: &str = "Plonky3 0.6.1";
const SR: &str = "Starkraft stark-field";
const SBPF: &str = "sbpf-stark-preview (8a8839bb)";
const R0: &str = "risc0-core 3.0.2";
const POOL: &str = "Aspis Pool (vendored)";
const REF: &str = "reference kernel";

fn rows() -> Vec<Row> {
    let mut v: Vec<Row> = vec![
        // M31
        r!("m31.add", OURS, "M31 add", 1, C),
        r!("m31.sub", OURS, "M31 sub", 2, C),
        r!("m31.neg", OURS, "M31 neg incl. black_box", 3, C),
        r!("m31.mul", OURS, "M31 mul", 4, C),
        r!("m31.square", OURS, "M31 square", 5, C),
        r!("m31.reduce", OURS, "M31 reduce(u64) incl. one xor", 6, C),
        r!("m31.inv", OURS, "M31 inverse", 7, I),
        r!("m31.bytes", OURS, "M31 to/from_le_bytes round trip", 8, C),
        r!("m31.u32", OURS, "M31 get/new round trip", 9, C),
        r!("m31.add", P3, "M31 add", 110, C),
        r!("m31.sub", P3, "M31 sub", 111, C),
        r!("m31.neg", P3, "M31 neg incl. black_box", 112, C),
        r!("m31.mul", P3, "M31 mul", 113, C),
        r!("m31.square", P3, "M31 square", 114, C),
        r!("m31.inv", P3, "M31 inverse", 115, I),
        r!("m31.u32", P3, "M31 as_canonical_u32/from_u32 round trip", 116, C),
        // QM31
        r!("qm31.add", OURS, "QM31 add", 10, C),
        r!("qm31.sub", OURS, "QM31 sub", 11, C),
        r!("qm31.neg", OURS, "QM31 neg incl. black_box", 15, C),
        r!("qm31.mul", OURS, "QM31 mul", 12, C),
        r!("qm31.square", OURS, "QM31 square", 223, C),
        r!("qm31.mul_base", OURS, "QM31 mul by M31", 13, C),
        r!("qm31.inv", OURS, "QM31 inverse", 224, I),
        r!("qm31.bytes", OURS, "QM31 to/from_le_bytes round trip", 14, C),
        r!("qm31.add", P3, "QM31 add", 117, C),
        r!("qm31.sub", P3, "QM31 sub", 242, C),
        r!("qm31.mul", P3, "QM31 mul", 118, C),
        r!("qm31.square", P3, "QM31 square", 119, C),
        r!("qm31.inv", P3, "QM31 inverse", 241, I),
        r!("m31.reduce", SBPF, "M31 reduce(u64) incl. one xor", 243, C),
        r!("qm31.add", SBPF, "QM31 add", 244, C),
        r!("qm31.mul", SBPF, "QM31 mul (mul_rank7)", 245, C),
        r!("qm31.mul_karatsuba9", SBPF, "QM31 mul (mul_karatsuba9)", 246, C),
        // Quintic, Decic
        r!("quintic.add", OURS, "Quintic add", 16, C),
        r!("quintic.sub", OURS, "Quintic sub", 17, C),
        r!("quintic.mul", OURS, "Quintic mul", 18, C),
        r!("quintic.square", OURS, "Quintic square", 19, C),
        r!("quintic.mul_base", OURS, "Quintic mul by M31", 22, C),
        r!("quintic.inv", OURS, "Quintic inverse", 20, I),
        r!("quintic.bytes", OURS, "Quintic to/from_le_bytes round trip", 21, C),
        r!("decic.add", OURS, "Decic add", 23, C),
        r!("decic.sub", OURS, "Decic sub", 24, C),
        r!("decic.mul", OURS, "Decic mul", 25, C),
        r!("decic.square", OURS, "Decic square", 26, C),
        r!("decic.inv", OURS, "Decic inverse", 27, I),
        r!("decic.bytes", OURS, "Decic to/from_le_bytes round trip", 28, C),
    ];
    // BabyBear and KoalaBear share layouts.
    for (f, ob, oe, pb, pe, name) in [
        ("bb", 30u16, 40u16, 120u16, 127u16, "BabyBear"),
        ("kb", 50, 60, 132, 139, "KoalaBear"),
    ] {
        let leak = |s: String| -> &'static str { Box::leak(s.into_boxed_str()) };
        let base = [
            ("add", "add", 0u16, C),
            ("sub", "sub", 1, C),
            ("neg", "neg incl. black_box", 2, C),
            ("mul", "mul", 3, C),
            ("square", "square", 4, C),
            ("reduce", "reduce(u64) incl. one xor", 5, C),
            ("inv", "inverse", 6, I),
            ("bytes", "to/from_le_bytes round trip", 7, C),
            ("u32", "get/new round trip", 8, C),
            ("monty", "to/from_monty round trip", 9, C),
        ];
        for (k, o, d, c) in base {
            v.push(r!(leak(format!("{f}.{k}")), OURS, leak(format!("{name} {o}")), ob + d, c));
        }
        let p3base = [("add", 0u16), ("sub", 1), ("neg", 2), ("mul", 3), ("square", 4), ("inv", 5), ("u32", 6)];
        for (k, d) in p3base {
            let c = if k == "inv" { I } else { C };
            let o = if k == "u32" { "as_canonical_u32/from_u32 round trip".to_string() } else if k == "inv" { "inverse".into() } else if k == "neg" { "neg incl. black_box".into() } else { k.into() };
            v.push(r!(leak(format!("{f}.{k}")), P3, leak(format!("{name} {o}")), pb + d, c));
        }
        let ext = [
            ("add", "add", 0u16, C),
            ("sub", "sub", 1, C),
            ("mul", "mul", 2, C),
            ("square", "square", 3, C),
            ("mul_base", "mul by base", 4, C),
            ("inv", "inverse", 5, I),
            ("bytes", "to/from_le_bytes round trip", 6, C),
        ];
        for (k, o, d, c) in ext {
            v.push(r!(leak(format!("{f}4.{k}")), OURS, leak(format!("{name} Ext4 {o}")), oe + d, c));
        }
        for (k, d, c) in [("add", 0u16, C), ("mul", 1, C), ("square", 2, C), ("inv", 3, I), ("sub", 4, C)] {
            let o = if k == "inv" { "inverse" } else { k };
            v.push(r!(leak(format!("{f}4.{k}")), P3, leak(format!("{name} Ext4 {o}")), pe + d, c));
        }
        if f == "bb" {
            v.push(r!("bb4.add", SBPF, "BabyBear Ext4 add", 247, C));
            v.push(r!("bb4.mul", SBPF, "BabyBear Ext4 mul (mul_rank7)", 248, C));
            v.push(r!("bb4.mul_schoolbook", SBPF, "BabyBear Ext4 mul (mul_schoolbook)", 249, C));
        }
    }
    v.extend([
        r!("bb.add", SR, "BabyBear add", 185, C),
        r!("bb.sub", SR, "BabyBear sub", 186, C),
        r!("bb.neg", SR, "BabyBear neg incl. black_box", 187, C),
        r!("bb.mul", SR, "BabyBear mul", 188, C),
        r!("bb.square", SR, "BabyBear square", 189, C),
        r!("bb.inv", SR, "BabyBear inverse", 190, I),
        r!("bb.u32", SR, "BabyBear as_u32/new_canonical round trip", 191, C),
        r!("bb.monty", SR, "BabyBear to/from_monty round trip", 199, C),
        r!("bb4.add", SR, "BabyBear Ext4 add", 192, C),
        r!("bb4.sub", SR, "BabyBear Ext4 sub", 193, C),
        r!("bb4.mul", SR, "BabyBear Ext4 mul", 194, C),
        r!("bb4.square", SR, "BabyBear Ext4 square", 195, C),
        r!("bb4.inv", SR, "BabyBear Ext4 inverse", 196, I),
        r!("bb4.bytes", SR, "BabyBear Ext4 to/from_monty_bytes round trip", 197, C),
        r!("bb.add", R0, "BabyBear add", 200, C),
        r!("bb.mul", R0, "BabyBear mul", 201, C),
        r!("bb.inv", R0, "BabyBear inverse", 202, I),
        r!("bb4.add", R0, "BabyBear Ext4 add", 203, C),
        r!("bb4.mul", R0, "BabyBear Ext4 mul", 204, C),
        r!("bb4.inv", R0, "BabyBear Ext4 inverse", 205, I),
        r!("bb.mul_monty_inline", REF, "BabyBear inline Montgomery mul", 215, C),
        r!("kb.mul_monty_inline", REF, "KoalaBear inline Montgomery mul", 216, C),
        r!("baseline.black_box", REF, "black_box of a 4-byte value (neg baseline)", 217, C),
        r!("baseline.black_box16", REF, "black_box of a 16-byte value (QM31 neg baseline)", 218, C),
    ]);
    // Poseidon2 families: (key, name, our base opcode index, Plonky3 index)
    let fams = [
        ("m31w24", "M31 width 24"),
        ("bbw16", "BabyBear width 16"),
        ("bbw24", "BabyBear width 24"),
        ("kbw16", "KoalaBear width 16"),
        ("kbw24", "KoalaBear width 24"),
    ];
    let leak = |s: String| -> &'static str { Box::leak(s.into_boxed_str()) };
    let kinds = [
        ("perm", "Poseidon2 permutation", P),
        ("hash8", "hash of 8 elements", P),
        ("hash16", "hash of 16 elements", P),
        ("hash64", "hash of 64 elements", H),
        ("compress", "2-to-1 compress", P),
        ("merkle20", "depth-20 Merkle path", M),
        ("pair32", "hash of two 32-byte values", P),
    ];
    for (fi, (fk, fname)) in fams.iter().enumerate() {
        for (ki, (kk, kname, c)) in kinds.iter().enumerate() {
            let ours = if ki < 5 { 70 + 5 * ki + fi } else { 95 + 5 * (ki - 5) + fi } as u16;
            let p3 = (145 + 5 * ki + fi) as u16;
            let key = leak(format!("p2.{fk}.{kk}"));
            let name = leak(format!("{fname} {kname}"));
            v.push(r!(key, OURS, name, ours, *c));
            v.push(r!(key, P3, name, p3, *c));
        }
    }
    v.extend([
        r!("p2.m31w24.perm", POOL, "M31 width 24 Poseidon2 permutation", 210, P),
        r!("p2.m31w24.compress", POOL, "M31 width 24 2-to-1 compress", 212, P),
        r!("p2.m31w24.merkle20", POOL, "M31 width 24 depth-20 Merkle path", 211, M),
        r!("ip.m31", OURS, "M31 1,000-term inner product", 105, P),
        r!("ip.bb", OURS, "BabyBear 1,000-term inner product", 106, P),
        r!("ip.kb", OURS, "KoalaBear 1,000-term inner product", 107, P),
        r!("ip.m31", P3, "M31 1,000-term inner product", 180, P),
        r!("ip.bb", P3, "BabyBear 1,000-term inner product", 181, P),
        r!("ip.kb", P3, "KoalaBear 1,000-term inner product", 182, P),
        r!("ip.bb", SR, "BabyBear 1,000-term inner product", 198, P),
        r!("dot.m31", OURS, "M31 dot_product, 1,000 terms", 220, P),
        r!("dot.bb", OURS, "BabyBear dot_product, 1,000 terms", 221, P),
        r!("dot.kb", OURS, "KoalaBear dot_product, 1,000 terms", 222, P),
        r!("m31.sum", OURS, "M31 sum, 1,000 terms", 225, P),
        r!("m31.eval_poly", OURS, "M31 eval_poly, 1,000 terms", 226, P),
        r!("m31.batch_inv", OURS, "M31 batch_inv, 64 elements", 227, P),
        r!("m31.batch_inv_in_place", OURS, "M31 batch_inv_in_place, 64 elements", 228, P),
        r!("bb.batch_inv", OURS, "BabyBear batch_inv, 64 elements", 229, P),
        r!("bb.eval_poly", OURS, "BabyBear eval_poly, 1,000 terms", 230, P),
        r!("bb4.dot_base", OURS, "BabyBear Ext4 dot_base, 256 terms", 231, P),
        r!("bb4.dot_product", OURS, "BabyBear Ext4 dot_product, 256 terms", 232, P),
        r!("bb4.batch_inv", OURS, "BabyBear Ext4 batch_inv, 64 elements", 233, P),
        r!("bb4.eval_poly", OURS, "BabyBear Ext4 eval_poly, 64 terms", 234, P),
        r!("kb.batch_inv", OURS, "KoalaBear batch_inv, 64 elements", 235, P),
        r!("kb.eval_poly", OURS, "KoalaBear eval_poly, 1,000 terms", 236, P),
        r!("kb4.dot_base", OURS, "KoalaBear Ext4 dot_base, 256 terms", 237, P),
        r!("kb4.dot_product", OURS, "KoalaBear Ext4 dot_product, 256 terms", 238, P),
        r!("kb4.batch_inv", OURS, "KoalaBear Ext4 batch_inv, 64 elements", 239, P),
        r!("kb4.eval_poly", OURS, "KoalaBear Ext4 eval_poly, 64 terms", 240, P),
        // Goldilocks base
        r!("gl.add", OURS, "Goldilocks add", 250, C),
        r!("gl.sub", OURS, "Goldilocks sub", 251, C),
        r!("gl.neg", OURS, "Goldilocks neg incl. black_box", 252, C),
        r!("gl.mul", OURS, "Goldilocks mul", 253, C),
        r!("gl.square", OURS, "Goldilocks square", 254, C),
        r!("gl.reduce", OURS, "Goldilocks reduce(u64) incl. one xor", 255, C),
        r!("gl.inv", OURS, "Goldilocks inverse", 256, I),
        r!("gl.pow", OURS, "Goldilocks pow(64-bit exp)", 257, I),
        r!("gl.bytes", OURS, "Goldilocks to/from_le_bytes round trip", 258, C),
        r!("gl.u64", OURS, "Goldilocks get/new round trip", 259, C),
        r!("gl.add", P3, "Goldilocks add", 310, C),
        r!("gl.sub", P3, "Goldilocks sub", 311, C),
        r!("gl.neg", P3, "Goldilocks neg incl. black_box", 312, C),
        r!("gl.mul", P3, "Goldilocks mul", 313, C),
        r!("gl.square", P3, "Goldilocks square", 314, C),
        r!("gl.inv", P3, "Goldilocks inverse", 315, I),
        r!("gl.u64", P3, "Goldilocks as_canonical_u64/from_u64 round trip", 316, C),
        r!("gl.pow", P3, "Goldilocks pow(64-bit exp)", 317, I),
        // Goldilocks Ext2
        r!("gl2.add", OURS, "Goldilocks Ext2 add", 260, C),
        r!("gl2.sub", OURS, "Goldilocks Ext2 sub", 261, C),
        r!("gl2.neg", OURS, "Goldilocks Ext2 neg incl. black_box", 262, C),
        r!("gl2.mul", OURS, "Goldilocks Ext2 mul", 263, C),
        r!("gl2.square", OURS, "Goldilocks Ext2 square", 264, C),
        r!("gl2.mul_base", OURS, "Goldilocks Ext2 mul by base", 265, C),
        r!("gl2.inv", OURS, "Goldilocks Ext2 inverse", 266, I),
        r!("gl2.bytes", OURS, "Goldilocks Ext2 to/from_le_bytes round trip", 267, C),
        r!("gl2.add", P3, "Goldilocks Ext2 add", 318, C),
        r!("gl2.sub", P3, "Goldilocks Ext2 sub", 319, C),
        r!("gl2.neg", P3, "Goldilocks Ext2 neg incl. black_box", 320, C),
        r!("gl2.mul", P3, "Goldilocks Ext2 mul", 321, C),
        r!("gl2.square", P3, "Goldilocks Ext2 square", 322, C),
        r!("gl2.inv", P3, "Goldilocks Ext2 inverse", 323, I),
        // Goldilocks Ext5
        r!("gl5.add", OURS, "Goldilocks Ext5 add", 268, C),
        r!("gl5.sub", OURS, "Goldilocks Ext5 sub", 269, C),
        r!("gl5.neg", OURS, "Goldilocks Ext5 neg incl. black_box", 270, C),
        r!("gl5.mul", OURS, "Goldilocks Ext5 mul", 271, C),
        r!("gl5.square", OURS, "Goldilocks Ext5 square", 272, C),
        r!("gl5.mul_base", OURS, "Goldilocks Ext5 mul by base", 273, C),
        r!("gl5.inv", OURS, "Goldilocks Ext5 inverse", 274, I),
        r!("gl5.bytes", OURS, "Goldilocks Ext5 to/from_le_bytes round trip", 275, C),
        r!("gl5.add", P3, "Goldilocks Ext5 add", 324, C),
        r!("gl5.sub", P3, "Goldilocks Ext5 sub", 325, C),
        r!("gl5.neg", P3, "Goldilocks Ext5 neg incl. black_box", 326, C),
        r!("gl5.mul", P3, "Goldilocks Ext5 mul", 327, C),
        r!("gl5.square", P3, "Goldilocks Ext5 square", 328, C),
        r!("gl5.inv", P3, "Goldilocks Ext5 inverse", 329, I),
        // Goldilocks batch / inner products / poly
        r!("ip.gl", OURS, "Goldilocks 1,000-term inner product", 276, P),
        r!("ip.gl", P3, "Goldilocks 1,000-term inner product", 351, P),
        r!("dot.gl", OURS, "Goldilocks dot_product, 1,000 terms", 277, P),
        r!("gl.sum", OURS, "Goldilocks sum, 1,000 terms", 278, P),
        r!("gl.eval_poly", OURS, "Goldilocks eval_poly, 1,000 terms", 279, P),
        r!("gl.batch_inv", OURS, "Goldilocks batch_inv, 64 elements", 280, P),
        r!("gl2.dot_base", OURS, "Goldilocks Ext2 dot_base, 256 terms", 281, P),
        r!("gl2.dot_product", OURS, "Goldilocks Ext2 dot_product, 256 terms", 282, P),
        r!("gl2.batch_inv", OURS, "Goldilocks Ext2 batch_inv, 64 elements", 283, P),
        r!("gl2.eval_poly", OURS, "Goldilocks Ext2 eval_poly, 64 terms", 284, P),
        r!("gl5.dot_base", OURS, "Goldilocks Ext5 dot_base, 256 terms", 285, P),
        r!("gl5.dot_product", OURS, "Goldilocks Ext5 dot_product, 256 terms", 286, P),
        r!("gl5.batch_inv", OURS, "Goldilocks Ext5 batch_inv, 64 elements", 287, P),
        r!("gl5.eval_poly", OURS, "Goldilocks Ext5 eval_poly, 64 terms", 288, P),
        r!("gl.inv_vartime", OURS, "Goldilocks variable-time inverse (same chain as gl.inv)", 354, I),
        r!("gl.inv_vartime_fresh", OURS, "Goldilocks variable-time inverse, fresh input each time, incl. one reduce(x ^ k)", 355, I),
        r!("gl.inv_fresh", OURS, "Goldilocks inverse, fresh input each time, incl. one reduce(x ^ k)", 361, I),
        r!("gl2.inv_vartime", OURS, "Goldilocks Ext2 variable-time inverse", 356, I),
        r!("gl5.inv_vartime", OURS, "Goldilocks Ext5 variable-time inverse", 357, I),
        r!("gl.batch_inv_vartime", OURS, "Goldilocks batch_inv_vartime, 64 elements", 358, P),
        r!("gl2.batch_inv_vartime", OURS, "Goldilocks Ext2 batch_inv_vartime, 64 elements", 359, P),
        r!("gl5.batch_inv_vartime", OURS, "Goldilocks Ext5 batch_inv_vartime, 64 elements", 360, P),
        r!("baseline.black_box8", REF, "black_box of an 8-byte value (Goldilocks neg baseline)", 352, C),
        r!("baseline.black_box40", REF, "black_box of a 40-byte value (Goldilocks Ext5 neg baseline)", 353, C),
    ]);
    let gl_fams = [
        ("glw8", "Goldilocks width 8"),
        ("glw12", "Goldilocks width 12"),
        ("glw16", "Goldilocks width 16"),
    ];
    for (fi, (fk, fname)) in gl_fams.iter().enumerate() {
        for (ki, (kk, kname, c)) in kinds.iter().enumerate() {
            let ours = (289 + 7 * fi + ki) as u16;
            let p3 = (330 + 7 * fi + ki) as u16;
            let key = leak(format!("p2.{fk}.{kk}"));
            let name = leak(format!("{fname} {kname}"));
            v.push(r!(key, OURS, name, ours, *c));
            v.push(r!(key, P3, name, p3, *c));
        }
    }
    v
}

fn data(op: u16, n: u8) -> Vec<u8> {
    let mut d = if op < 250 {
        vec![op as u8, n, 0, 0, 0, 0, 0, 0]
    } else {
        let [lo, hi] = op.to_le_bytes();
        vec![255, n, lo, hi, 0, 0, 0, 0]
    };
    for i in 0..24u32 {
        d.extend((((i as u64 + 1) * 1_234_567_891) % 2_013_265_921).to_le_bytes()[..4].iter());
    }
    d
}

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn run_sbpf_diff() {
    use sbpf_stark_preview::{
        m31_reduce64, BabyBear4, Qm31 as SbpfQm31, BABYBEAR_P as SBPF_BB_P, M31_P as SBPF_M31_P,
    };
    use solmath_fields::{
        baby_bear::{BabyBear, BabyBearExt4, P as BB_P},
        Qm31, M31, P as M31_P,
    };

    assert_eq!(SBPF_M31_P, M31_P, "M31 modulus mismatch");
    assert_eq!(SBPF_BB_P, BB_P, "BabyBear modulus mismatch");

    const N_RANDOM: usize = 100_000;
    let mut seed = 0x501a_cafe_babe_0388u64;

    // 1. M31::reduce vs m31_reduce64: edge values + 100,000 random u64 values.
    let m31_p64 = M31_P as u64;
    let m31_edges = [
        0u64,
        1,
        2,
        m31_p64 - 1,
        m31_p64,
        m31_p64 + 1,
        2 * m31_p64 - 1,
        2 * m31_p64,
        2 * m31_p64 + 1,
        (m31_p64 - 1) * (m31_p64 - 1),
        1u64 << 31,
        1u64 << 32,
        1u64 << 62,
        1u64 << 63,
        u64::MAX - 1,
        u64::MAX,
    ];
    for &x in &m31_edges {
        let ours = M31::reduce(x).get();
        let theirs = m31_reduce64(x);
        assert!(theirs < M31_P, "m31_reduce64 non-canonical for {x}: {theirs}");
        assert_eq!(ours, theirs, "m31_reduce64 mismatch for edge {x}");
    }
    for _ in 0..N_RANDOM {
        let x = splitmix64(&mut seed);
        let ours = M31::reduce(x).get();
        let theirs = m31_reduce64(x);
        assert!(theirs < M31_P, "m31_reduce64 non-canonical for {x}: {theirs}");
        assert_eq!(ours, theirs, "m31_reduce64 mismatch for {x}");
    }

    // 2. Qm31 add / mul_rank7 / mul_karatsuba9: all pairs of edge values + 100,000 random pairs.
    let max_m31 = M31_P - 1;
    let qm31_edges: [[u32; 4]; 12] = [
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [max_m31, max_m31, max_m31, max_m31],
        [0, 0, max_m31, max_m31],
        [max_m31, max_m31, 0, 0],
        [max_m31, 0, max_m31, 0],
        [0, max_m31, 0, max_m31],
        [1, max_m31, 1, max_m31],
        [max_m31 - 1, 1, max_m31 - 1, 1],
    ];
    let check_qm31 = |a: [u32; 4], b: [u32; 4]| {
        let oa = Qm31::new(
            M31::new(a[0]).unwrap(),
            M31::new(a[1]).unwrap(),
            M31::new(a[2]).unwrap(),
            M31::new(a[3]).unwrap(),
        );
        let ob = Qm31::new(
            M31::new(b[0]).unwrap(),
            M31::new(b[1]).unwrap(),
            M31::new(b[2]).unwrap(),
            M31::new(b[3]).unwrap(),
        );
        let sa = SbpfQm31::from_canonical(a).unwrap();
        let sb = SbpfQm31::from_canonical(b).unwrap();

        let o_add = oa.add(ob).coords().map(M31::get);
        let s_add = sa.add(sb).to_array();
        assert!(s_add.iter().all(|&c| c < M31_P));
        assert_eq!(o_add, s_add, "Qm31 add mismatch for {a:?}, {b:?}");

        let o_mul = oa.mul(ob).coords().map(M31::get);
        let s_r7 = sa.mul_rank7(sb).to_array();
        let s_k9 = sa.mul_karatsuba9(sb).to_array();
        assert!(s_r7.iter().all(|&c| c < M31_P));
        assert!(s_k9.iter().all(|&c| c < M31_P));
        assert_eq!(o_mul, s_r7, "Qm31 mul_rank7 mismatch for {a:?}, {b:?}");
        assert_eq!(o_mul, s_k9, "Qm31 mul_karatsuba9 mismatch for {a:?}, {b:?}");
    };
    for &a in &qm31_edges {
        for &b in &qm31_edges {
            check_qm31(a, b);
        }
    }
    for _ in 0..N_RANDOM {
        let a = [
            (splitmix64(&mut seed) % m31_p64) as u32,
            (splitmix64(&mut seed) % m31_p64) as u32,
            (splitmix64(&mut seed) % m31_p64) as u32,
            (splitmix64(&mut seed) % m31_p64) as u32,
        ];
        let b = [
            (splitmix64(&mut seed) % m31_p64) as u32,
            (splitmix64(&mut seed) % m31_p64) as u32,
            (splitmix64(&mut seed) % m31_p64) as u32,
            (splitmix64(&mut seed) % m31_p64) as u32,
        ];
        check_qm31(a, b);
    }

    // 3. BabyBearExt4 add / mul_rank7 / mul_schoolbook: all pairs of edge values + 100,000 random pairs.
    let bb_p64 = BB_P as u64;
    let max_bb = BB_P - 1;
    let bb4_edges: [[u32; 4]; 12] = [
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [max_bb, max_bb, max_bb, max_bb],
        [0, 0, max_bb, max_bb],
        [max_bb, max_bb, 0, 0],
        [max_bb, 0, max_bb, 0],
        [0, max_bb, 0, max_bb],
        [1, max_bb, 1, max_bb],
        [max_bb - 1, 1, max_bb - 1, 1],
    ];
    let check_bb4 = |a: [u32; 4], b: [u32; 4]| {
        let oa = BabyBearExt4::new(
            BabyBear::new(a[0]).unwrap(),
            BabyBear::new(a[1]).unwrap(),
            BabyBear::new(a[2]).unwrap(),
            BabyBear::new(a[3]).unwrap(),
        );
        let ob = BabyBearExt4::new(
            BabyBear::new(b[0]).unwrap(),
            BabyBear::new(b[1]).unwrap(),
            BabyBear::new(b[2]).unwrap(),
            BabyBear::new(b[3]).unwrap(),
        );
        let sa = BabyBear4::from_canonical(a).unwrap();
        let sb = BabyBear4::from_canonical(b).unwrap();

        let o_add = oa.add(ob).coords().map(BabyBear::get);
        let s_add = sa.add(sb).to_array();
        assert!(s_add.iter().all(|&c| c < BB_P));
        assert_eq!(o_add, s_add, "BabyBear4 add mismatch for {a:?}, {b:?}");

        let o_mul = oa.mul(ob).coords().map(BabyBear::get);
        let s_r7 = sa.mul_rank7(sb).to_array();
        let s_sb = sa.mul_schoolbook(sb).to_array();
        assert!(s_r7.iter().all(|&c| c < BB_P));
        assert!(s_sb.iter().all(|&c| c < BB_P));
        assert_eq!(o_mul, s_r7, "BabyBear4 mul_rank7 mismatch for {a:?}, {b:?}");
        assert_eq!(o_mul, s_sb, "BabyBear4 mul_schoolbook mismatch for {a:?}, {b:?}");
    };
    for &a in &bb4_edges {
        for &b in &bb4_edges {
            check_bb4(a, b);
        }
    }
    for _ in 0..N_RANDOM {
        let a = [
            (splitmix64(&mut seed) % bb_p64) as u32,
            (splitmix64(&mut seed) % bb_p64) as u32,
            (splitmix64(&mut seed) % bb_p64) as u32,
            (splitmix64(&mut seed) % bb_p64) as u32,
        ];
        let b = [
            (splitmix64(&mut seed) % bb_p64) as u32,
            (splitmix64(&mut seed) % bb_p64) as u32,
            (splitmix64(&mut seed) % bb_p64) as u32,
            (splitmix64(&mut seed) % bb_p64) as u32,
        ];
        check_bb4(a, b);
    }

    println!(
        "diff OK: m31_reduce64 ({} edges + {} random), Qm31 add/mul_rank7/mul_karatsuba9 ({} edge pairs + {} random), BabyBear4 add/mul_rank7/mul_schoolbook ({} edge pairs + {} random)",
        m31_edges.len(),
        N_RANDOM,
        qm31_edges.len() * qm31_edges.len(),
        N_RANDOM,
        bb4_edges.len() * bb4_edges.len(),
        N_RANDOM,
    );
}

#[cfg(test)]
mod tests {
    #[test]
    fn sbpf_stark_preview_differential() {
        super::run_sbpf_diff();
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.get(1).map(String::as_str) == Some("diff") {
        run_sbpf_diff();
        return;
    }
    let elf = std::fs::read(&a[2]).unwrap();
    if a[1] == "profile" {
        // Mollusk reads SBF_TRACE_DIR when it is constructed.
        std::env::set_var("SBF_TRACE_DIR", &a[5]);
    }
    let id = [7u8; 32].into();
    let mut m = Mollusk::default();
    m.add_program_with_loader_and_elf(&id, &mollusk_svm::program::loader_keys::LOADER_V3, &elf);
    // Above the 1.4M transaction limit so that multi-path runs fit; per-op figures are differences.
    m.compute_budget.compute_unit_limit = 40_000_000;
    let run = |m: &Mollusk, op: u16, n: u8| {
        let r = m.process_instruction(
            &Instruction { program_id: id, accounts: vec![], data: data(op, n) },
            &[],
        );
        (r.program_result.is_ok(), r.compute_units_consumed, r.raw_result)
    };
    match a[1].as_str() {
        "bench" => {
            for (key, lib, name, op, per, lo, hi) in rows() {
                let (x, y) = (run(&m, op, lo), run(&m, op, hi));
                assert!(x.0 && y.0, "{lib} {name} (op {op}) failed: {:?} {:?}", x.2, y.2);
                let cu = (y.1 - x.1) as f64 / ((hi - lo) as u64 * per) as f64;
                println!("{key}\t{lib}\t{name}\t{op}\t{per}\t{lo}\t{hi}\t{}\t{}\t{cu:.2}", x.1, y.1);
            }
        }
        "one" | "profile" => {
            let (op, n) = (a[3].parse().unwrap(), a[4].parse().unwrap());
            let x = run(&m, op, n);
            assert!(x.0, "op {op} failed: {:?}", x.2);
            println!("{}", x.1);
        }
        _ => panic!("usage: runner diff | bench|one|profile ELF [OP N [DIR]]"),
    }
}
