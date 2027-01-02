//! Runs the benchmark ELF in Mollusk and prints one tab-separated line per
//! measurement: `key  library  operation  op  per  lo  hi  cu_lo  cu_hi  cu_per_op`.
//!
//!   runner bench ELF            the whole table
//!   runner one ELF OP N         CU of one invocation
//!   runner profile ELF OP N DIR register trace of one invocation (feature `trace`)
//!   runner diff                 differential test of sbpf-stark-preview against solmath-fields
use mollusk_svm::Mollusk;
use solana_instruction::Instruction;

mod diff;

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
const OURS_WIDE: &str = "solmath-fields (wide)";
const P3: &str = "Plonky3 0.8.0";
const SR: &str = "Starkraft stark-field";
const SBPF: &str = "sbpf-stark-preview (8a8839bb)";
const R0: &str = "risc0-core 3.0.2";
const POOL: &str = "Aspis Pool (vendored)";
const POKOS: &str = "ed25519-pokos (7dfab6fd)";
const ATEN: &str = "aten-constraints (a9401253)";
const ZQASH: &str = "zqash-core (ad3ab6f2)";
const AUDREN: &str = "audren-stark-core (9192e4a0)";
const ZK9: &str = "zk9-withdraw-arith (848c8bee)";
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
        r!("dot.bb", P3, "BabyBear dot_product, 1,000 terms", 628, P),
        r!("dot.kb", OURS, "KoalaBear dot_product, 1,000 terms", 222, P),
        r!("dot.kb", P3, "KoalaBear dot_product, 1,000 terms", 629, P),
        r!("m31.sum", OURS, "M31 sum, 1,000 terms", 225, P),
        r!("m31.eval_poly", OURS, "M31 eval_poly, 1,000 terms", 226, P),
        r!("m31.batch_inv_into", OURS, "M31 batch_inv_into, 64 elements", 227, P),
        r!("m31.batch_inv", OURS, "M31 batch_inv, 64 elements", 228, P),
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
        // ed25519-pokos-program (verifier/src/raw.rs and raw_air.rs)
        r!("kb4.add", POKOS, "KoalaBear Ext4 add (raw::Ext [u64; 4])", 250, C),
        r!("kb4.sub", POKOS, "KoalaBear Ext4 sub (raw::Ext [u64; 4])", 251, C),
        r!("kb4.mul", POKOS, "KoalaBear Ext4 mul (raw::Ext [u64; 4])", 252, C),
        r!("kb4.mul_base", POKOS, "KoalaBear Ext4 mul by base (raw::Ext)", 253, C),
        r!("kb4.rawext_add", POKOS, "KoalaBear Ext4 add (RawExt [u32; 4])", 254, C),
        r!("kb4.rawext_sub", POKOS, "KoalaBear Ext4 sub (RawExt [u32; 4])", 255, C),
        r!("kb4.rawext_neg", POKOS, "KoalaBear Ext4 neg incl. black_box (RawExt)", 256, C),
        r!("kb4.rawext_mul", POKOS, "KoalaBear Ext4 mul (RawExt [u32; 4])", 257, C),
        // kaylum54/aten (aten-constraints QM31)
        r!("qm31.add", ATEN, "QM31 add", 260, C),
        r!("qm31.sub", ATEN, "QM31 sub", 261, C),
        r!("qm31.neg", ATEN, "QM31 neg incl. black_box", 262, C),
        r!("qm31.mul", ATEN, "QM31 mul", 263, C),
        r!("qm31.square", ATEN, "QM31 square (x * x)", 264, C),
        r!("qm31.inv", ATEN, "QM31 inverse", 265, I),
        // Zqashxyz/zqash (zqash-core)
        r!("kb.mul", ZQASH, "KoalaBear mul", 270, C),
        r!("kb.inv", ZQASH, "KoalaBear inverse", 271, I),
        r!("kb5.add", ZQASH, "KoalaBear Ext5 add", 272, C),
        r!("kb5.sub", ZQASH, "KoalaBear Ext5 sub", 273, C),
        r!("kb5.mul", ZQASH, "KoalaBear Ext5 mul", 274, C),
        r!("kb5.mul_base", ZQASH, "KoalaBear Ext5 mul by base", 275, C),
        r!("kb5.inv", ZQASH, "KoalaBear Ext5 inverse", 276, I),
        r!("kb5.dot_base", ZQASH, "KoalaBear Ext5 dot, 256 terms", 277, P),
        r!("kb5.horner_base", ZQASH, "KoalaBear Ext5 horner_base, 64 terms", 278, P),
        r!("kb8.add", ZQASH, "KoalaBear Ext8 add", 279, C),
        r!("kb8.sub", ZQASH, "KoalaBear Ext8 sub", 280, C),
        r!("kb8.mul", ZQASH, "KoalaBear Ext8 mul", 281, C),
        r!("kb8.mul_base", ZQASH, "KoalaBear Ext8 mul by base", 282, C),
        r!("kb8.inv", ZQASH, "KoalaBear Ext8 inverse", 283, I),
        r!("kb8.dot_base", ZQASH, "KoalaBear Ext8 dot, 256 terms", 284, P),
        r!("kb8.eval_poly", ZQASH, "KoalaBear Ext8 horner_base, 64 terms", 285, P),
        r!("p2.kbw16.perm", ZQASH, "KoalaBear width 16 Poseidon2 permutation", 286, P),
        r!("p2.kbw16.compress_dm", ZQASH, "KoalaBear width 16 Davies-Meyer compress", 287, P),
        // audren-xyz/audren (audren-stark-core)
        r!("kb.add", AUDREN, "KoalaBear add", 290, C),
        r!("kb.sub", AUDREN, "KoalaBear sub", 291, C),
        r!("kb.neg", AUDREN, "KoalaBear neg incl. black_box", 292, C),
        r!("kb.mul", AUDREN, "KoalaBear mul", 293, C),
        r!("kb.square", AUDREN, "KoalaBear square", 294, C),
        r!("kb.reduce", AUDREN, "KoalaBear from_u64 incl. one xor", 295, C),
        r!("kb.inv", AUDREN, "KoalaBear inverse", 296, I),
        r!("kb.u32", AUDREN, "KoalaBear as_u32/from_canonical round trip", 297, C),
        r!("kb4.add", AUDREN, "KoalaBear Ext4 add", 298, C),
        r!("kb4.sub", AUDREN, "KoalaBear Ext4 sub", 299, C),
        r!("kb4.neg", AUDREN, "KoalaBear Ext4 neg incl. black_box", 300, C),
        r!("kb4.mul", AUDREN, "KoalaBear Ext4 mul", 301, C),
        r!("kb4.square", AUDREN, "KoalaBear Ext4 square", 302, C),
        r!("kb4.mul_base", AUDREN, "KoalaBear Ext4 mul by base", 303, C),
        r!("kb4.inv", AUDREN, "KoalaBear Ext4 inverse", 304, I),
        r!("dot.kb", AUDREN, "KoalaBear dot_kb_base, 1,000 terms", 305, P),
        r!("kb4.dot_base", AUDREN, "KoalaBear Ext4 dot_kb4_base, 256 terms", 306, P),
        r!("kb4.dot_product_128", AUDREN, "KoalaBear Ext4 dot_kb4_kb4, 128 terms", 307, P),
        r!("p2.kbw32.perm", AUDREN, "KoalaBear width 32 Poseidon2 permutation (untweaked)", 308, P),
        r!("p2.kbw32.perm_tweaked", AUDREN, "KoalaBear width 32 Poseidon2 permutation (tweaked)", 309, P),
        // cryptoghost1ng/zk9-solana-pq-reference (zk9-solana-withdraw-arithmetic)
        r!("bb.add", ZK9, "BabyBear add", 320, C),
        r!("bb.sub", ZK9, "BabyBear sub", 321, C),
        r!("bb.neg", ZK9, "BabyBear neg incl. black_box", 322, C),
        r!("bb.mul", ZK9, "BabyBear mul", 323, C),
        r!("bb.inv", ZK9, "BabyBear inverse", 324, I),
        r!("bb.u32", ZK9, "BabyBear canonical/new round trip", 325, C),
        r!("bb.monty", ZK9, "BabyBear montgomery/from_montgomery round trip", 326, C),
        r!("bb8.add", ZK9, "BabyBear Ext8 add", 327, C),
        r!("bb8.sub", ZK9, "BabyBear Ext8 sub", 328, C),
        r!("bb8.neg", ZK9, "BabyBear Ext8 neg incl. black_box", 329, C),
        r!("bb8.mul", ZK9, "BabyBear Ext8 mul", 330, C),
        r!("bb8.mul_base", ZK9, "BabyBear Ext8 mul by base", 331, C),
        r!("bb8.inv", ZK9, "BabyBear Ext8 inverse", 332, I),
        r!("bb8.bytes", ZK9, "BabyBear Ext8 encode/decode round trip", 333, C),
        // Plonky3 0.8.0 width-32 Poseidon2 reference
        r!("p2.kbw32.perm", P3, "KoalaBear width 32 Poseidon2 permutation", 340, P),
        r!("p2.bbw32.perm", P3, "BabyBear width 32 Poseidon2 permutation", 341, P),
        // solmath-fields 0.2.0 wide variants, batch_inv_into, and merkle::verify_path
        r!("m31.mul", OURS_WIDE, "M31 mul_wide (u64)", 350, C),
        r!("bb.mul", OURS_WIDE, "BabyBear mul_wide (u64)", 351, C),
        r!("kb.mul", OURS_WIDE, "KoalaBear mul_wide (u64)", 352, C),
        r!("bb4.add", OURS_WIDE, "BabyBear Ext4Wide add ([u64; 4])", 353, C),
        r!("bb4.sub", OURS_WIDE, "BabyBear Ext4Wide sub ([u64; 4])", 354, C),
        r!("bb4.mul", OURS_WIDE, "BabyBear Ext4Wide mul ([u64; 4])", 355, C),
        r!("bb4.square", OURS_WIDE, "BabyBear Ext4Wide square ([u64; 4])", 356, C),
        r!("bb4.mul_base", OURS_WIDE, "BabyBear Ext4Wide mul_base ([u64; 4])", 357, C),
        r!("kb4.add", OURS_WIDE, "KoalaBear Ext4Wide add ([u64; 4])", 358, C),
        r!("kb4.sub", OURS_WIDE, "KoalaBear Ext4Wide sub ([u64; 4])", 359, C),
        r!("kb4.mul", OURS_WIDE, "KoalaBear Ext4Wide mul ([u64; 4])", 360, C),
        r!("kb4.square", OURS_WIDE, "KoalaBear Ext4Wide square ([u64; 4])", 361, C),
        r!("kb4.mul_base", OURS_WIDE, "KoalaBear Ext4Wide mul_base ([u64; 4])", 362, C),
        r!("bb.batch_inv_into", OURS, "BabyBear batch_inv_into, 64 elements", 363, P),
        r!("bb4.batch_inv_into", OURS, "BabyBear Ext4 batch_inv_into, 64 elements", 364, P),
        r!("kb.batch_inv_into", OURS, "KoalaBear batch_inv_into, 64 elements", 365, P),
        r!("kb4.batch_inv_into", OURS, "KoalaBear Ext4 batch_inv_into, 64 elements", 366, P),
        r!("p2.m31w24.merkle20_verify", OURS, "M31 width 24 merkle::verify_path depth 20", 367, M),
        r!("p2.bbw16.merkle20_verify", OURS, "BabyBear width 16 merkle::verify_path depth 20", 368, M),
        r!("p2.bbw24.merkle20_verify", OURS, "BabyBear width 24 merkle::verify_path depth 20", 369, M),
        r!("p2.kbw16.merkle20_verify", OURS, "KoalaBear width 16 merkle::verify_path depth 20", 370, M),
        r!("p2.kbw24.merkle20_verify", OURS, "KoalaBear width 24 merkle::verify_path depth 20", 371, M),
    ]);
    // BabyBear and KoalaBear Ext5 / Ext10 (0.2.0)
    for (f, o5, p5, o10, name) in [
        ("bb", 400u16, 416u16, 424u16, "BabyBear"),
        ("kb", 440u16, 456u16, 464u16, "KoalaBear"),
    ] {
        let e5 = [
            ("add", "add", 0u16, C),
            ("sub", "sub", 1, C),
            ("neg", "neg incl. black_box", 2, C),
            ("mul", "mul", 3, C),
            ("square", "square", 4, C),
            ("mul_base", "mul by base", 5, C),
            ("frobenius", "frobenius", 6, C),
            ("inv", "inverse", 7, I),
            ("bytes", "to/from_le_bytes round trip", 8, C),
            ("dot_base", "dot_base, 256 terms", 9, P),
            ("dot_product", "dot_product, 256 terms", 10, P),
            ("batch_inv", "batch_inv, 64 elements", 11, P),
            ("eval_poly", "eval_poly, 64 terms", 12, P),
            ("mul_add", "mul_add", 13, C),
            ("mul_double", "mul_double", 14, C),
        ];
        for (k, o, d, c) in e5 {
            v.push(r!(leak(format!("{f}5.{k}")), OURS, leak(format!("{name} Ext5 {o}")), o5 + d, c));
        }
        let p3e5 = [
            ("add", "add", 0u16, C),
            ("sub", "sub", 1, C),
            ("mul", "mul", 2, C),
            ("square", "square", 3, C),
            ("inv", "inverse", 4, I),
            ("frobenius", "frobenius", 5, C),
        ];
        for (k, o, d, c) in p3e5 {
            v.push(r!(leak(format!("{f}5.{k}")), P3, leak(format!("{name} Ext5 {o}")), p5 + d, c));
        }
        let e10 = [
            ("add", "add", 0u16, C),
            ("sub", "sub", 1, C),
            ("neg", "neg incl. black_box", 2, C),
            ("mul", "mul", 3, C),
            ("square", "square", 4, C),
            ("mul_base", "mul by base", 5, C),
            ("mul_f", "mul by Ext5", 6, C),
            ("inv", "inverse", 7, I),
            ("bytes", "to/from_le_bytes round trip", 8, C),
            ("dot_f", "dot_f, 64 terms", 9, P),
            ("dot_product", "dot_product, 64 terms", 10, P),
            ("batch_inv", "batch_inv, 64 elements", 11, P),
            ("dot_base", "dot_base, 64 terms", 12, P),
            ("mul_add", "mul_add", 13, C),
        ];
        for (k, o, d, c) in e10 {
            v.push(r!(leak(format!("{f}10.{k}")), OURS, leak(format!("{name} Ext10 {o}")), o10 + d, c));
        }
    }
    // Goldilocks (opcodes 500..=603, shifted +250 from standalone goldilocks branch)
    v.extend([
        // Goldilocks base
        r!("gl.add", OURS, "Goldilocks add", 500, C),
        r!("gl.sub", OURS, "Goldilocks sub", 501, C),
        r!("gl.neg", OURS, "Goldilocks neg incl. black_box", 502, C),
        r!("gl.mul", OURS, "Goldilocks mul", 503, C),
        r!("gl.square", OURS, "Goldilocks square", 504, C),
        r!("gl.reduce", OURS, "Goldilocks reduce(u64) incl. one xor", 505, C),
        r!("gl.inv", OURS, "Goldilocks inverse (fixed chain; Plonky3 is variable-time)", 506, I),
        r!("gl.pow", OURS, "Goldilocks pow(64-bit exp)", 507, I),
        r!("gl.bytes", OURS, "Goldilocks to/from_le_bytes round trip", 508, C),
        r!("gl.u64", OURS, "Goldilocks get/new round trip", 509, C),
        r!("gl.add", P3, "Goldilocks add", 560, C),
        r!("gl.sub", P3, "Goldilocks sub", 561, C),
        r!("gl.neg", P3, "Goldilocks neg incl. black_box", 562, C),
        r!("gl.mul", P3, "Goldilocks mul", 563, C),
        r!("gl.square", P3, "Goldilocks square", 564, C),
        r!("gl.inv", P3, "Goldilocks inverse (variable-time)", 565, I),
        r!("gl.u64", P3, "Goldilocks as_canonical_u64/from_u64 round trip", 566, C),
        r!("gl.pow", P3, "Goldilocks pow(64-bit exp)", 567, I),
        // Goldilocks Ext2
        r!("gl2.add", OURS, "Goldilocks Ext2 add", 510, C),
        r!("gl2.sub", OURS, "Goldilocks Ext2 sub", 511, C),
        r!("gl2.neg", OURS, "Goldilocks Ext2 neg incl. black_box", 512, C),
        r!("gl2.mul", OURS, "Goldilocks Ext2 mul", 513, C),
        r!("gl2.square", OURS, "Goldilocks Ext2 square", 514, C),
        r!("gl2.mul_base", OURS, "Goldilocks Ext2 mul by base", 515, C),
        r!("gl2.inv", OURS, "Goldilocks Ext2 inverse (fixed chain; Plonky3 is variable-time)", 516, I),
        r!("gl2.bytes", OURS, "Goldilocks Ext2 to/from_le_bytes round trip", 517, C),
        r!("gl2.add", P3, "Goldilocks Ext2 add", 568, C),
        r!("gl2.sub", P3, "Goldilocks Ext2 sub", 569, C),
        r!("gl2.neg", P3, "Goldilocks Ext2 neg incl. black_box", 570, C),
        r!("gl2.mul", P3, "Goldilocks Ext2 mul", 571, C),
        r!("gl2.square", P3, "Goldilocks Ext2 square", 572, C),
        r!("gl2.inv", P3, "Goldilocks Ext2 inverse (variable-time)", 573, I),
        // Goldilocks Ext5
        r!("gl5.add", OURS, "Goldilocks Ext5 add", 518, C),
        r!("gl5.sub", OURS, "Goldilocks Ext5 sub", 519, C),
        r!("gl5.neg", OURS, "Goldilocks Ext5 neg incl. black_box", 520, C),
        r!("gl5.mul", OURS, "Goldilocks Ext5 mul", 521, C),
        r!("gl5.square", OURS, "Goldilocks Ext5 square", 522, C),
        r!("gl5.mul_base", OURS, "Goldilocks Ext5 mul by base", 523, C),
        r!("gl5.inv", OURS, "Goldilocks Ext5 inverse (fixed chain; Plonky3 is variable-time)", 524, I),
        r!("gl5.bytes", OURS, "Goldilocks Ext5 to/from_le_bytes round trip", 525, C),
        r!("gl5.add", P3, "Goldilocks Ext5 add", 574, C),
        r!("gl5.sub", P3, "Goldilocks Ext5 sub", 575, C),
        r!("gl5.neg", P3, "Goldilocks Ext5 neg incl. black_box", 576, C),
        r!("gl5.mul", P3, "Goldilocks Ext5 mul", 577, C),
        r!("gl5.square", P3, "Goldilocks Ext5 square", 578, C),
        r!("gl5.inv", P3, "Goldilocks Ext5 inverse (variable-time)", 579, I),
        // Goldilocks batch / inner products / poly
        r!("ip.gl", OURS, "Goldilocks 1,000-term inner product", 526, P),
        r!("ip.gl", P3, "Goldilocks 1,000-term inner product", 601, P),
        r!("dot.gl", OURS, "Goldilocks dot_product, 1,000 terms", 527, P),
        r!("gl.sum", OURS, "Goldilocks sum, 1,000 terms", 528, P),
        r!("gl.eval_poly", OURS, "Goldilocks eval_poly, 1,000 terms", 529, P),
        r!("gl.batch_inv", OURS, "Goldilocks batch_inv, 64 elements", 530, P),
        r!("gl2.dot_base", OURS, "Goldilocks Ext2 dot_base, 256 terms", 531, P),
        r!("gl2.dot_product", OURS, "Goldilocks Ext2 dot_product, 256 terms", 532, P),
        r!("gl2.batch_inv", OURS, "Goldilocks Ext2 batch_inv, 64 elements", 533, P),
        r!("gl2.eval_poly", OURS, "Goldilocks Ext2 eval_poly, 64 terms", 534, P),
        r!("gl5.dot_base", OURS, "Goldilocks Ext5 dot_base, 256 terms", 535, P),
        r!("gl5.dot_product", OURS, "Goldilocks Ext5 dot_product, 256 terms", 536, P),
        r!("gl5.batch_inv", OURS, "Goldilocks Ext5 batch_inv, 64 elements", 537, P),
        r!("gl5.eval_poly", OURS, "Goldilocks Ext5 eval_poly, 64 terms", 538, P),
        r!("baseline.black_box8", REF, "black_box of an 8-byte value (Goldilocks neg baseline)", 602, C),
        r!("baseline.black_box40", REF, "black_box of a 40-byte value (Goldilocks Ext5 neg baseline)", 603, C),
        r!("gl.inv_vartime", OURS, "Goldilocks variable-time inverse (same inputs as gl.inv)", 620, I),
        r!("gl.inv_vartime", P3, "Goldilocks variable-time inverse (Plonky3 try_inverse; same inputs as gl.inv)", 565, I),
        r!("gl.inv_vartime_fresh", OURS, "Goldilocks variable-time inverse, fresh input each time, incl. one reduce(x ^ k)", 621, I),
        r!("gl.inv_fresh", OURS, "Goldilocks fixed-chain inverse, fresh input each time, incl. one reduce(x ^ k)", 627, I),
        r!("gl2.inv_vartime", OURS, "Goldilocks Ext2 variable-time inverse", 622, I),
        r!("gl2.inv_vartime", P3, "Goldilocks Ext2 variable-time inverse (Plonky3 try_inverse)", 573, I),
        r!("gl5.inv_vartime", OURS, "Goldilocks Ext5 variable-time inverse", 623, I),
        r!("gl5.inv_vartime", P3, "Goldilocks Ext5 variable-time inverse (Plonky3 try_inverse)", 579, I),
        r!("gl.batch_inv_vartime", OURS, "Goldilocks batch_inv_vartime, 64 elements", 624, P),
        r!("gl2.batch_inv_vartime", OURS, "Goldilocks Ext2 batch_inv_vartime, 64 elements", 625, P),
        r!("gl5.batch_inv_vartime", OURS, "Goldilocks Ext5 batch_inv_vartime, 64 elements", 626, P),
    ]);
    let gl_fams = [
        ("glw8", "Goldilocks width 8"),
        ("glw12", "Goldilocks width 12"),
        ("glw16", "Goldilocks width 16"),
    ];
    for (fi, (fk, fname)) in gl_fams.iter().enumerate() {
        for (ki, (kk, kname, c)) in kinds.iter().enumerate() {
            let ours = (539 + 7 * fi + ki) as u16;
            let p3 = (580 + 7 * fi + ki) as u16;
            let key = leak(format!("p2.{fk}.{kk}"));
            let name = leak(format!("{fname} {kname}"));
            v.push(r!(key, OURS, name, ours, *c));
            v.push(r!(key, P3, name, p3, *c));
        }
    }
    // 0.2.0 merged additions: batch_inv_into on ext5/ext10/goldilocks and Goldilocks merkle::verify_path
    v.extend([
        r!("bb5.batch_inv_into", OURS, "BabyBear Ext5 batch_inv_into, 64 elements", 610, P),
        r!("bb10.batch_inv_into", OURS, "BabyBear Ext10 batch_inv_into, 64 elements", 611, P),
        r!("kb5.batch_inv_into", OURS, "KoalaBear Ext5 batch_inv_into, 64 elements", 612, P),
        r!("kb10.batch_inv_into", OURS, "KoalaBear Ext10 batch_inv_into, 64 elements", 613, P),
        r!("gl.batch_inv_into", OURS, "Goldilocks batch_inv_into, 64 elements", 614, P),
        r!("gl2.batch_inv_into", OURS, "Goldilocks Ext2 batch_inv_into, 64 elements", 615, P),
        r!("gl5.batch_inv_into", OURS, "Goldilocks Ext5 batch_inv_into, 64 elements", 616, P),
        r!("p2.glw8.merkle20_verify", OURS, "Goldilocks width 8 merkle::verify_path depth 20", 617, M),
        r!("p2.glw12.merkle20_verify", OURS, "Goldilocks width 12 merkle::verify_path depth 20", 618, M),
        r!("p2.glw16.merkle20_verify", OURS, "Goldilocks width 16 merkle::verify_path depth 20", 619, M),
    ]);
    v
}

fn data(op: u16, n: u8) -> Vec<u8> {
    let mut d = vec![(op & 0xff) as u8, n, (op >> 8) as u8, 0, 0, 0, 0, 0];
    for i in 0..24u32 {
        d.extend((((i as u64 + 1) * 1_234_567_891) % 2_013_265_921).to_le_bytes()[..4].iter());
    }
    d
}

#[cfg(test)]
mod tests {
    #[test]
    fn sbpf_stark_preview_differential() {
        super::diff::run_sbpf_diff();
    }
    #[test]
    fn ed25519_pokos_differential() {
        super::diff::run_ed25519_pokos_diff();
    }
    #[test]
    fn aten_constraints_differential() {
        super::diff::run_aten_diff();
    }
    #[test]
    fn zqash_core_differential() {
        super::diff::run_zqash_diff();
    }
    #[test]
    fn audren_stark_core_differential() {
        super::diff::run_audren_diff();
    }
    #[test]
    fn zk9_withdraw_arithmetic_differential() {
        super::diff::run_zk9_diff();
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.get(1).map(String::as_str) == Some("diff") {
        diff::run_all_diffs();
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
            let (op, n): (u16, u8) = (a[3].parse().unwrap(), a[4].parse().unwrap());
            let x = run(&m, op, n);
            assert!(x.0, "op {op} failed: {:?}", x.2);
            println!("{}", x.1);
        }
        _ => panic!("usage: runner diff | bench|one|profile ELF [OP N [DIR]]"),
    }
}
