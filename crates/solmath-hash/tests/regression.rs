//! Regression and boundary-value test suite for `solmath-hash`.
#![cfg(all(
    feature = "m31",
    feature = "baby-bear",
    feature = "koala-bear",
    feature = "goldilocks"
))]
#![deny(unused_must_use)]
#![allow(clippy::needless_range_loop, clippy::type_complexity)]

use p3_baby_bear::{
    default_babybear_poseidon2_16, default_babybear_poseidon2_24, BabyBear as P3BabyBear,
};
use p3_field::{PrimeCharacteristicRing, PrimeField32, PrimeField64};
use p3_goldilocks::{
    default_goldilocks_poseidon2_12, default_goldilocks_poseidon2_16,
    default_goldilocks_poseidon2_8, Goldilocks as P3Goldilocks,
};
use p3_koala_bear::{
    default_koalabear_poseidon2_16, default_koalabear_poseidon2_24, KoalaBear as P3KoalaBear,
};
use p3_mersenne_31::{default_mersenne31_poseidon2_24, Mersenne31};
use p3_symmetric::{Permutation, PseudoCompressionFunction, TruncatedPermutation};
use solmath_fields::{BabyBear, Goldilocks, KoalaBear, M31};
use solmath_hash::poseidon2 as hash_p2;

const MP: u64 = 0x7fff_ffff;
const BP: u64 = 0x7800_0001;
const KP: u64 = 0x7f00_0001;
const GP: u64 = 0xFFFF_FFFF_0000_0001;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn lim(&mut self, p: u64) -> u64 {
        match self.next() % 8 {
            0 => 0,
            1 => 1,
            2 => p - 1,
            3 => p - 2,
            _ => self.next() % p,
        }
    }
}

fn addm(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 + b as u128) % p as u128) as u64
}
fn m(x: u64) -> M31 {
    M31::new(x as u32).unwrap()
}
fn bb(x: u64) -> BabyBear {
    BabyBear::new(x as u32).unwrap()
}
fn kb(x: u64) -> KoalaBear {
    KoalaBear::new(x as u32).unwrap()
}
fn gl(x: u64) -> Goldilocks {
    Goldilocks::new(x).unwrap()
}

#[test]
fn failure_returns_are_must_use_and_checked() {
    let leaf = hash_p2::m31::merkle::leaf(hash_p2::m31::merkle::LEAF_DOMAIN, &[m(1)]);
    let wrong_root = [m(9); hash_p2::m31::DIGEST];
    assert!(!hash_p2::m31::merkle::verify_path(
        &wrong_root,
        &leaf,
        0,
        &[leaf],
        1
    ));
    let gleaf = hash_p2::goldilocks::w8::merkle::leaf(gl(1), &[gl(1)]);
    assert!(!hash_p2::goldilocks::w8::merkle::verify_path(
        &[gl(9); 4],
        &gleaf,
        0,
        &[gleaf],
        1
    ));
    let bleaf = hash_p2::baby_bear::w16::merkle::leaf(bb(1), &[bb(1)]);
    assert!(!hash_p2::baby_bear::w16::merkle::verify_path(
        &[bb(9); 8],
        &bleaf,
        0,
        &[bleaf],
        1
    ));
    assert_eq!(
        hash_p2::m31::hash(m(0), &[m(1)]).len(),
        hash_p2::m31::DIGEST
    );

    fn collect_rs(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                collect_rs(&path, out);
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                out.push(path);
            }
        }
    }
    let mut files = Vec::new();
    collect_rs(
        &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src"),
        &mut files,
    );
    files.sort();
    let mut checked = 0usize;
    for path in files {
        let src = std::fs::read_to_string(&path).unwrap();
        let lines: Vec<&str> = src.lines().collect();
        for (i, line) in lines.iter().enumerate() {
            let t = line.trim();
            let rest = match t
                .strip_prefix("pub fn ")
                .or_else(|| t.strip_prefix("pub const fn "))
            {
                Some(r) => r,
                None => continue,
            };
            let name = rest
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .next()
                .unwrap();
            let mut sig = String::from(t);
            let mut j = i + 1;
            while !sig.contains('{') && j < lines.len() {
                sig.push(' ');
                sig.push_str(lines[j].trim());
                j += 1;
            }
            let head = sig.split('{').next().unwrap();
            let needs_must_use = head.contains("-> bool")
                || head.contains("-> Option<")
                || matches!(name, "hash" | "compress" | "root_from_path");
            if needs_must_use {
                let mut k = i;
                let mut found = false;
                while k > 0 {
                    k -= 1;
                    let prev = lines[k].trim();
                    if prev.starts_with("#[must_use") {
                        found = true;
                        break;
                    }
                    if !prev.starts_with("#[") {
                        break;
                    }
                }
                assert!(
                    found,
                    "missing #[must_use] on {name} at {}:{}: {t}",
                    path.display(),
                    i + 1
                );
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 32, "expected 32 #[must_use] public functions");
}

/// Regression test (`src/poseidon2/m31.rs`, `compress`): for every single-block
/// input `x` of length `0..=14`, with `pad` equal to `x` zero-padded to 14
/// elements, `hash(d, &x)` equals `compress(M31::ZERO, &pad[..10], &[pad[10], pad[11], pad[12], pad[13], d, M31::reduce(x.len() as u64), 0, 0, 0, 0])`.
#[test]
fn m31_compress_doc_formula_for_lengths_0_to_14() {
    let mut r = Rng(0x14);
    for len in 0..=14usize {
        let x: Vec<M31> = (0..len).map(|_| m(r.lim(MP))).collect();
        let d = m(r.lim(MP));
        let mut pad = [M31::ZERO; 14];
        pad[..len].copy_from_slice(&x);
        let left: [M31; 10] = core::array::from_fn(|i| pad[i]);
        let right = |lane15: u64| -> [M31; 10] {
            [
                pad[10],
                pad[11],
                pad[12],
                pad[13],
                d,
                M31::reduce(lane15),
                M31::ZERO,
                M31::ZERO,
                M31::ZERO,
                M31::ZERO,
            ]
        };
        let h = hash_p2::m31::hash(d, &x);
        // Documented formula: lane 15 carries `x.len()`.
        assert_eq!(
            h,
            hash_p2::m31::compress(M31::ZERO, &left, &right(len as u64)),
            "len={len}"
        );
        // Literal 14 in lane 15 matches only at length 14.
        let with_14 = hash_p2::m31::compress(M31::ZERO, &left, &right(14));
        assert_eq!(h == with_14, len == 14, "len={len}");
    }
}

/// Behaviour to know (documented): `root_from_path` reads only the low
/// `path.len()` bits of `index`, so on its own it accepts any index that
/// agrees in those bits. Only `verify_path` rejects an out-of-range index.
#[test]
fn root_from_path_ignores_high_index_bits() {
    use hash_p2::m31::merkle;
    let l0 = merkle::leaf(merkle::LEAF_DOMAIN, &[m(1)]);
    let l1 = merkle::leaf(merkle::LEAF_DOMAIN, &[m(2)]);
    let root = merkle::node(&l0, &l1);
    assert_eq!(merkle::root_from_path(&l1, 1, &[l0]), root);
    assert_eq!(merkle::root_from_path(&l1, 3, &[l0]), root);
    assert_eq!(merkle::root_from_path(&l1, u64::MAX, &[l0]), root);
    assert!(merkle::verify_path(&root, &l1, 1, &[l0], 1));
    assert!(!merkle::verify_path(&root, &l1, 3, &[l0], 1));
    assert!(!merkle::verify_path(&root, &l1, u64::MAX, &[l0], 1));
}

// ---------------------------------------------------------------------------
// Poseidon2 against Plonky3 0.8.0 on edge states
// (all zero, all P - 1, zero-sum blocks), sponge with every input at P - 1,
// compression against `TruncatedPermutation`, and Merkle edge cases.
// ---------------------------------------------------------------------------

fn hard_states<const W: usize>(p: u64, r: &mut Rng) -> Vec<[u64; W]> {
    let mut v = vec![[0u64; W], [p - 1; W], [1u64; W], [p / 2; W], [p / 2 + 1; W]];
    // Every 4-lane block sums to zero modulo p; every column sums to zero.
    v.push(core::array::from_fn(|i| if i % 2 == 0 { 1 } else { p - 1 }));
    v.push(core::array::from_fn(|i| if i % 4 < 2 { p - 1 } else { 1 }));
    v.push(core::array::from_fn(|i| {
        if (i / 4) % 2 == 0 {
            5
        } else {
            p - 5
        }
    }));
    v.push(core::array::from_fn(|i| {
        if i == 0 {
            1
        } else if i == W - 1 {
            p - 1
        } else {
            0
        }
    }));
    v.push(core::array::from_fn(|i| if i == 0 { 0 } else { p - 1 }));
    v.push(core::array::from_fn(|i| if i == 0 { p - 1 } else { 0 }));
    for _ in 0..3_000 {
        v.push(core::array::from_fn(|_| r.lim(p)));
    }
    v
}

#[test]
fn permutations_match_plonky3_on_zero_max_and_zero_sum_states() {
    let mut r = Rng(0x9e2);
    let p3 = default_mersenne31_poseidon2_24();
    for s in hard_states::<24>(MP, &mut r) {
        let mut got = s.map(m);
        hash_p2::m31::permute(&mut got);
        let want = p3.permute(s.map(|v| Mersenne31::from_u32(v as u32)));
        assert_eq!(
            got.map(|v| v.get()),
            want.map(|v| v.as_canonical_u32()),
            "m31 {s:?}"
        );
    }
    macro_rules! p32 {
        ($w:literal, $p:expr, $f:ident, $perm:path, $p3:expr, $p3ty:ty) => {{
            let p3 = $p3;
            for s in hard_states::<$w>($p, &mut r) {
                let mut got = s.map($f);
                $perm(&mut got);
                let want = p3.permute(s.map(|v| <$p3ty>::from_u32(v as u32)));
                assert_eq!(
                    got.map(|v| v.get()),
                    want.map(|v| v.as_canonical_u32()),
                    "{s:?}"
                );
            }
        }};
    }
    p32!(
        16,
        BP,
        bb,
        hash_p2::baby_bear::permute_16,
        default_babybear_poseidon2_16(),
        P3BabyBear
    );
    p32!(
        24,
        BP,
        bb,
        hash_p2::baby_bear::permute_24,
        default_babybear_poseidon2_24(),
        P3BabyBear
    );
    p32!(
        16,
        KP,
        kb,
        hash_p2::koala_bear::permute_16,
        default_koalabear_poseidon2_16(),
        P3KoalaBear
    );
    p32!(
        24,
        KP,
        kb,
        hash_p2::koala_bear::permute_24,
        default_koalabear_poseidon2_24(),
        P3KoalaBear
    );
    macro_rules! p64 {
        ($w:literal, $perm:path, $p3:expr) => {{
            let p3 = $p3;
            for s in hard_states::<$w>(GP, &mut r) {
                let mut got = s.map(gl);
                $perm(&mut got);
                let want = p3.permute(s.map(P3Goldilocks::new));
                assert_eq!(
                    got.map(|v| v.get()),
                    want.map(|v| v.as_canonical_u64()),
                    "{s:?}"
                );
            }
        }};
    }
    p64!(
        8,
        hash_p2::goldilocks::permute_8,
        default_goldilocks_poseidon2_8()
    );
    p64!(
        12,
        hash_p2::goldilocks::permute_12,
        default_goldilocks_poseidon2_12()
    );
    p64!(
        16,
        hash_p2::goldilocks::permute_16,
        default_goldilocks_poseidon2_16()
    );
    // The re-exported names are the same functions as the module ones.
    let mut a = [bb(3); 16];
    let mut b = a;
    hash_p2::baby_bear::permute_16(&mut a);
    hash_p2::baby_bear::w16::permute(&mut b);
    assert_eq!(a, b);
}

/// Sponge model written from the doc comment of `hash`: domain in lane RATE,
/// length in lane RATE + 1, blocks added into lanes `0..RATE`, one permutation
/// per block (one for the empty input), digest from the first lanes.
fn model<const W: usize>(
    p: u64,
    rate: usize,
    domain: u64,
    input: &[u64],
    perm: &dyn Fn([u64; W]) -> [u64; W],
) -> ([u64; W], [u64; W]) {
    let mut st = [0u64; W];
    st[rate] = domain;
    st[rate + 1] = input.len() as u64 % p;
    let mut before = st;
    if input.is_empty() {
        return (before, perm(st));
    }
    for block in input.chunks(rate) {
        for (lane, v) in block.iter().enumerate() {
            st[lane] = addm(st[lane], *v, p);
        }
        before = st;
        st = perm(st);
    }
    (before, st)
}

#[test]
fn sponge_compress_and_merkle_against_plonky3_for_all_eight_layouts() {
    let mut r = Rng(0x5b0);
    macro_rules! layout {
        (
            $module:path, $w:literal, $p:expr, $f:ident, $perm:expr,
            compress = $compress:expr, node_domain = $node_domain:expr, p3compress = $p3c:expr
        ) => {{
            use $module as lay;
            let p: u64 = $p;
            let perm = $perm;
            // Sponge: every length from 0 to 3 RATE + 2, inputs all at P - 1,
            // random, and sparse, for several domains including P - 1.
            for len in 0..=(3 * lay::RATE + 2) {
                for dom in [0u64, 1, 2, p - 1] {
                    for pat in 0..3 {
                        let inp: Vec<u64> = (0..len)
                            .map(|i| match pat {
                                0 => p - 1,
                                1 => r.lim(p),
                                _ => {
                                    if i % lay::RATE == lay::RATE - 1 {
                                        p - 1
                                    } else {
                                        0
                                    }
                                }
                            })
                            .collect();
                        let (before, after) = model::<$w>(p, lay::RATE, dom, &inp, &perm);
                        let ours: Vec<_> = inp.iter().map(|&v| $f(v)).collect();
                        let got = lay::hash($f(dom), &ours);
                        assert_eq!(
                            got.map(|v| v.get() as u64)[..],
                            after[..lay::DIGEST],
                            "hash len={len}"
                        );
                        assert_eq!(lay::merkle::leaf($f(dom), &ours), got);
                        // The digest is a prefix of one permutation output, so it
                        // is the permutation of the state just before the last call.
                        let mut st = before.map($f);
                        lay::permute(&mut st);
                        assert_eq!(st[..lay::DIGEST], got[..]);
                    }
                }
            }
            // Inputs that differ only by trailing zeros, or only in the domain,
            // reach different states and different digests.
            let base: Vec<_> = (0..lay::RATE - 1).map(|i| $f(i as u64 + 1)).collect();
            let mut padded = base.clone();
            padded.push($f(0));
            assert_ne!(lay::hash($f(1), &base), lay::hash($f(1), &padded));
            assert_ne!(lay::hash($f(1), &base), lay::hash($f(2), &base));
            assert_ne!(lay::hash($f(0), &[]), lay::hash($f(0), &[$f(0)]));
            let mut two_blocks = padded.clone();
            two_blocks.extend((0..lay::RATE).map(|_| $f(0)));
            assert_ne!(lay::hash($f(1), &padded), lay::hash($f(1), &two_blocks));
            // Compression: digests at P - 1, random, zero; against the model
            // state and against Plonky3's TruncatedPermutation at domain zero.
            for pat in 0..40 {
                let pickv = |r: &mut Rng| match pat {
                    0 => p - 1,
                    1 => 0,
                    _ => r.lim(p),
                };
                let l: [u64; lay::DIGEST] = core::array::from_fn(|_| pickv(&mut r));
                let rt: [u64; lay::DIGEST] = core::array::from_fn(|_| pickv(&mut r));
                let (lf, rf) = (l.map($f), rt.map($f));
                let mut st = [0u64; $w];
                st[..lay::DIGEST].copy_from_slice(&l);
                st[lay::DIGEST..2 * lay::DIGEST].copy_from_slice(&rt);
                if let Some(d) = $node_domain {
                    st[$w - 1] = d;
                }
                let want = perm(st);
                let got = $compress(&lf, &rf);
                assert_eq!(got.map(|v| v.get() as u64)[..], want[..lay::DIGEST], "node");
                assert_eq!(lay::merkle::node(&lf, &rf), got);
                let p3want: [u64; lay::DIGEST] = $p3c(l, rt);
                let zero_dom: [u64; lay::DIGEST] = {
                    let mut st = [0u64; $w];
                    st[..lay::DIGEST].copy_from_slice(&l);
                    st[lay::DIGEST..2 * lay::DIGEST].copy_from_slice(&rt);
                    core::array::from_fn(|i| perm(st)[i])
                };
                assert_eq!(
                    p3want, zero_dom,
                    "TruncatedPermutation is the zero-domain compression"
                );
            }
            // Merkle: depth 0, an 8-leaf tree, out-of-range indices, wrong
            // lengths, and the depths at which the index check changes (63, 64, 65).
            let leaves: Vec<lay::Digest> = (0..8u64)
                .map(|i| lay::merkle::leaf($f(1), &[$f(i), $f(p - 1 - i)]))
                .collect();
            let l1: Vec<lay::Digest> = leaves
                .chunks(2)
                .map(|c| lay::merkle::node(&c[0], &c[1]))
                .collect();
            let l2: Vec<lay::Digest> = l1
                .chunks(2)
                .map(|c| lay::merkle::node(&c[0], &c[1]))
                .collect();
            let root = lay::merkle::node(&l2[0], &l2[1]);
            assert!(lay::merkle::verify_path(&leaves[0], &leaves[0], 0, &[], 0));
            assert!(!lay::merkle::verify_path(&leaves[0], &leaves[0], 1, &[], 0));
            assert!(!lay::merkle::verify_path(
                &leaves[0],
                &leaves[0],
                u64::MAX,
                &[],
                0
            ));
            assert!(!lay::merkle::verify_path(&leaves[1], &leaves[0], 0, &[], 0));
            assert_eq!(lay::merkle::root_from_path(&leaves[3], 99, &[]), leaves[3]);
            for i in 0..8usize {
                let path = [leaves[i ^ 1], l1[(i >> 1) ^ 1], l2[(i >> 2) ^ 1]];
                assert!(lay::merkle::verify_path(
                    &root, &leaves[i], i as u64, &path, 3
                ));
                assert_eq!(
                    lay::merkle::root_from_path(&leaves[i], i as u64, &path),
                    root
                );
                for wrong in (0..8u64).filter(|&j| j != i as u64) {
                    assert!(!lay::merkle::verify_path(
                        &root, &leaves[i], wrong, &path, 3
                    ));
                }
                for high in [8u64, 16, 1 << 40, 1 << 63] {
                    assert!(!lay::merkle::verify_path(
                        &root,
                        &leaves[i],
                        i as u64 | high,
                        &path,
                        3
                    ));
                }
                assert!(!lay::merkle::verify_path(
                    &root, &leaves[i], i as u64, &path, 2
                ));
                assert!(!lay::merkle::verify_path(
                    &root, &leaves[i], i as u64, &path, 4
                ));
                assert!(!lay::merkle::verify_path(
                    &root,
                    &leaves[i],
                    i as u64,
                    &path[..2],
                    3
                ));
                assert!(!lay::merkle::verify_path(
                    &root,
                    &leaves[i],
                    i as u64,
                    &path[..2],
                    2
                ));
                // An internal node offered as a leaf one level up is accepted only
                // at the shorter depth: the depth is what tells the two apart.
                assert!(lay::merkle::verify_path(
                    &root,
                    &l1[i >> 1],
                    (i >> 1) as u64,
                    &path[1..],
                    2
                ));
                assert!(!lay::merkle::verify_path(
                    &root,
                    &l1[i >> 1],
                    (i >> 1) as u64,
                    &path[1..],
                    3
                ));
                let mut bad = path;
                bad[1][0] = bad[1][0].add($f(1));
                assert!(!lay::merkle::verify_path(
                    &root, &leaves[i], i as u64, &bad, 3
                ));
            }
            for depth in [63usize, 64, 65, 70] {
                let path = vec![leaves[5]; depth];
                for index in [0u64, 1, 1 << 62, (1 << 63) - 1, 1 << 63, u64::MAX] {
                    let top = lay::merkle::root_from_path(&leaves[2], index, &path);
                    let in_range = depth >= 64 || index >> depth == 0;
                    assert_eq!(
                        lay::merkle::verify_path(&top, &leaves[2], index, &path, depth),
                        in_range,
                        "depth {depth} index {index:x}"
                    );
                    assert!(!lay::merkle::verify_path(
                        &top,
                        &leaves[2],
                        index,
                        &path,
                        depth + 1
                    ));
                    assert!(!lay::merkle::verify_path(
                        &top,
                        &leaves[2],
                        index,
                        &path[1..],
                        depth
                    ));
                }
            }
        }};
    }

    let p3m = default_mersenne31_poseidon2_24();
    let tm = TruncatedPermutation::<_, 2, 10, 24>::new(default_mersenne31_poseidon2_24());
    layout!(
        solmath_hash::poseidon2::m31,
        24,
        MP,
        m,
        |s: [u64; 24]| p3m
            .permute(s.map(|v| Mersenne31::from_u32(v as u32)))
            .map(|v| v.as_canonical_u32() as u64),
        compress = |l: &hash_p2::m31::Digest, rt: &hash_p2::m31::Digest| hash_p2::m31::compress(
            hash_p2::m31::merkle::NODE_DOMAIN,
            l,
            rt
        ),
        node_domain = Some(2u64),
        p3compress = |l: [u64; 10], rt: [u64; 10]| tm
            .compress([
                l.map(|v| Mersenne31::from_u32(v as u32)),
                rt.map(|v| Mersenne31::from_u32(v as u32))
            ])
            .map(|v| v.as_canonical_u32() as u64)
    );
    macro_rules! layout32 {
        ($module:path, $w:literal, $d:literal, $p:expr, $f:ident, $p3:expr, $p3ty:ty, $nd:expr, $compress:expr) => {{
            let p3 = $p3;
            let t = TruncatedPermutation::<_, 2, $d, $w>::new($p3);
            layout!(
                $module,
                $w,
                $p,
                $f,
                |s: [u64; $w]| p3
                    .permute(s.map(|v| <$p3ty>::from_u32(v as u32)))
                    .map(|v| v.as_canonical_u32() as u64),
                compress = $compress,
                node_domain = $nd,
                p3compress = |l: [u64; $d], rt: [u64; $d]| t
                    .compress([
                        l.map(|v| <$p3ty>::from_u32(v as u32)),
                        rt.map(|v| <$p3ty>::from_u32(v as u32))
                    ])
                    .map(|v| v.as_canonical_u32() as u64)
            );
        }};
    }
    layout32!(
        solmath_hash::poseidon2::baby_bear::w16,
        16,
        8,
        BP,
        bb,
        default_babybear_poseidon2_16(),
        P3BabyBear,
        None::<u64>,
        |l: &[BabyBear; 8], rt: &[BabyBear; 8]| hash_p2::baby_bear::w16::compress(l, rt)
    );
    layout32!(
        solmath_hash::poseidon2::baby_bear::w24,
        24,
        8,
        BP,
        bb,
        default_babybear_poseidon2_24(),
        P3BabyBear,
        Some(2u64),
        |l: &[BabyBear; 8], rt: &[BabyBear; 8]| hash_p2::baby_bear::w24::compress(bb(2), l, rt)
    );
    layout32!(
        solmath_hash::poseidon2::koala_bear::w16,
        16,
        8,
        KP,
        kb,
        default_koalabear_poseidon2_16(),
        P3KoalaBear,
        None::<u64>,
        |l: &[KoalaBear; 8], rt: &[KoalaBear; 8]| hash_p2::koala_bear::w16::compress(l, rt)
    );
    layout32!(
        solmath_hash::poseidon2::koala_bear::w24,
        24,
        8,
        KP,
        kb,
        default_koalabear_poseidon2_24(),
        P3KoalaBear,
        Some(2u64),
        |l: &[KoalaBear; 8], rt: &[KoalaBear; 8]| hash_p2::koala_bear::w24::compress(kb(2), l, rt)
    );
    macro_rules! layout64 {
        ($module:path, $w:literal, $p3:expr, $nd:expr, $compress:expr) => {{
            let p3 = $p3;
            let t = TruncatedPermutation::<_, 2, 4, $w>::new($p3);
            layout!(
                $module,
                $w,
                GP,
                gl,
                |s: [u64; $w]| p3
                    .permute(s.map(P3Goldilocks::new))
                    .map(|v| v.as_canonical_u64()),
                compress = $compress,
                node_domain = $nd,
                p3compress = |l: [u64; 4], rt: [u64; 4]| t
                    .compress([l.map(P3Goldilocks::new), rt.map(P3Goldilocks::new)])
                    .map(|v| v.as_canonical_u64())
            );
        }};
    }
    layout64!(
        solmath_hash::poseidon2::goldilocks::w8,
        8,
        default_goldilocks_poseidon2_8(),
        None::<u64>,
        |l: &[Goldilocks; 4], rt: &[Goldilocks; 4]| hash_p2::goldilocks::w8::compress(l, rt)
    );
    layout64!(
        solmath_hash::poseidon2::goldilocks::w12,
        12,
        default_goldilocks_poseidon2_12(),
        Some(2u64),
        |l: &[Goldilocks; 4], rt: &[Goldilocks; 4]| hash_p2::goldilocks::w12::compress(
            gl(2),
            l,
            rt
        )
    );
    layout64!(
        solmath_hash::poseidon2::goldilocks::w16,
        16,
        default_goldilocks_poseidon2_16(),
        Some(2u64),
        |l: &[Goldilocks; 4], rt: &[Goldilocks; 4]| hash_p2::goldilocks::w16::compress(
            gl(2),
            l,
            rt
        )
    );
}

/// The statements the docs make about which public calls collide by
/// construction, each checked in both directions (the stated overlap exists;
/// the stated separation holds on every single-block state).
#[test]
fn documented_overlaps_are_exact() {
    let mut r = Rng(0x0e1);
    // Width 24 over BabyBear and KoalaBear, widths 12 and 16 over Goldilocks:
    // the only single-block overlap with a zero-domain compression is the
    // empty input at domain zero.
    macro_rules! only_zero_overlap {
        ($module:path, $f:ident, $p:expr) => {{
            use $module as lay;
            let z = [$f(0); lay::DIGEST];
            assert_eq!(lay::hash($f(0), &[]), lay::compress($f(0), &z, &z));
            assert_ne!(lay::hash($f(1), &[]), lay::compress($f(0), &z, &z));
            assert_ne!(lay::hash($f(0), &[]), lay::compress($f(1), &z, &z));
            assert_ne!(lay::hash($f(0), &[]), lay::merkle::node(&z, &z));
            // For every single-block input the state before the permutation has
            // a zero last lane, and lane RATE + 1 holds a non-zero length: a
            // compression state has lane RATE + 1 (inside its zero run or its
            // right digest) fixed by the caller, so equality needs these exact
            // digests; with the node domain in the last lane it cannot hold.
            for len in 0..=lay::RATE {
                let x: Vec<_> = (0..len).map(|_| $f(r.lim($p))).collect();
                let d = $f(r.lim($p));
                let mut st = [$f(0); lay::WIDTH];
                st[..len].copy_from_slice(&x);
                st[lay::RATE] = d;
                st[lay::RATE + 1] = $f(len as u64);
                assert_eq!(
                    st[lay::WIDTH - 1],
                    $f(0),
                    "last lane of a single-block state"
                );
                let mut after = st;
                lay::permute(&mut after);
                assert_eq!(lay::hash(d, &x)[..], after[..lay::DIGEST]);
                // Read the state back as (left, right, tail). A node has the
                // domain 2 in the last lane; this state has zero there.
                let left: lay::Digest = core::array::from_fn(|i| st[i]);
                let right: lay::Digest = core::array::from_fn(|i| st[lay::DIGEST + i]);
                assert_ne!(lay::merkle::node(&left, &right), lay::hash(d, &x));
                let tail_zero = st[2 * lay::DIGEST..].iter().all(|&v| v == $f(0));
                assert_eq!(
                    lay::compress($f(0), &left, &right) == lay::hash(d, &x),
                    tail_zero,
                    "zero-domain compression equals the hash exactly when the tail is zero"
                );
            }
        }};
    }
    only_zero_overlap!(solmath_hash::poseidon2::baby_bear::w24, bb, BP);
    only_zero_overlap!(solmath_hash::poseidon2::koala_bear::w24, kb, KP);
    only_zero_overlap!(solmath_hash::poseidon2::goldilocks::w12, gl, GP);
    only_zero_overlap!(solmath_hash::poseidon2::goldilocks::w16, gl, GP);
    only_zero_overlap!(solmath_hash::poseidon2::m31, m, MP);
}
