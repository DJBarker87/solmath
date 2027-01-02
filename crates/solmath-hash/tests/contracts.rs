//! Regression and contract tests for solmath-hash Poseidon2 layouts and
//! Merkle path verification.
#![cfg(all(
    feature = "m31",
    feature = "baby-bear",
    feature = "koala-bear",
    feature = "goldilocks"
))]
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
use p3_symmetric::{
    CryptographicHasher, PaddingFreeSponge, Permutation, PseudoCompressionFunction,
    TruncatedPermutation,
};
use solmath_fields::{baby_bear, goldilocks, koala_bear, BabyBear, Goldilocks, KoalaBear, M31, P};
use solmath_hash::poseidon2 as hash_p2;

const BB_P: u32 = baby_bear::P;
const KB_P: u32 = koala_bear::P;
const GL_P: u64 = goldilocks::P;

fn m(x: u32) -> M31 {
    M31::new(x).unwrap()
}
fn bb(x: u32) -> BabyBear {
    BabyBear::new(x).unwrap()
}
fn kb(x: u32) -> KoalaBear {
    KoalaBear::new(x).unwrap()
}
fn gl(x: u64) -> Goldilocks {
    Goldilocks::new(x).unwrap()
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

// ---------------------------------------------------------------------------
// Item 4: documented multi-block leaf/node overlap on w16 and gl w8, and
// fixed-depth verification remedy; sponge vs Plonky3 PaddingFreeSponge.
// ---------------------------------------------------------------------------

#[test]
fn regression_w16_multi_block_leaf_overlap_and_fixed_depth_remedy() {
    use hash_p2::baby_bear::w16;
    let d = bb(7);
    for len in [9usize, 13, 16, 17, 24, 33] {
        let x: Vec<BabyBear> = (0..len as u32).map(|i| bb(1000 + i)).collect();
        let mut st = [BabyBear::ZERO; 16];
        st[8] = d;
        st[9] = bb(len as u32);
        let blocks: Vec<&[BabyBear]> = x.chunks(8).collect();
        for (k, block) in blocks.iter().enumerate() {
            for (lane, v) in block.iter().enumerate() {
                st[lane] = st[lane].add(*v);
            }
            if k + 1 < blocks.len() {
                w16::permute(&mut st);
            }
        }
        let left: [BabyBear; 8] = core::array::from_fn(|i| st[i]);
        let right: [BabyBear; 8] = core::array::from_fn(|i| st[8 + i]);
        let leaf = w16::merkle::leaf(d, &x);
        assert_eq!(leaf, w16::merkle::node(&left, &right));
        assert_eq!(w16::hash(d, &x), w16::compress(&left, &right));

        let s0 = w16::hash(bb(1), &[bb(1)]);
        let s1 = w16::hash(bb(1), &[bb(2)]);
        let root = w16::merkle::root_from_path(&leaf, 0b10, &[s0, s1]);
        assert!(w16::merkle::verify_path(&root, &leaf, 0b10, &[s0, s1], 2));
        // Program-fixed depth 2 rejects the depth-3 opening of `left`.
        assert!(!w16::merkle::verify_path(
            &root,
            &left,
            0b100,
            &[right, s0, s1],
            2
        ));
    }
}

#[test]
fn regression_kb_w16_and_gl_w8_multi_block_leaf_overlap() {
    {
        use hash_p2::koala_bear::w16;
        let d = kb(7);
        let x: Vec<KoalaBear> = (0..19u32).map(|i| kb(1000 + i)).collect();
        let mut st = [KoalaBear::ZERO; 16];
        st[8] = d;
        st[9] = kb(19);
        let blocks: Vec<&[KoalaBear]> = x.chunks(8).collect();
        for (k, block) in blocks.iter().enumerate() {
            for (lane, v) in block.iter().enumerate() {
                st[lane] = st[lane].add(*v);
            }
            if k + 1 < blocks.len() {
                w16::permute(&mut st);
            }
        }
        let left: [KoalaBear; 8] = core::array::from_fn(|i| st[i]);
        let right: [KoalaBear; 8] = core::array::from_fn(|i| st[8 + i]);
        assert_eq!(w16::merkle::leaf(d, &x), w16::merkle::node(&left, &right));
    }
    {
        use hash_p2::goldilocks::w8;
        let d = gl(7);
        let x: Vec<Goldilocks> = (0..11u64).map(|i| gl(1000 + i)).collect();
        let mut st = [Goldilocks::ZERO; 8];
        st[4] = d;
        st[5] = gl(11);
        let blocks: Vec<&[Goldilocks]> = x.chunks(4).collect();
        for (k, block) in blocks.iter().enumerate() {
            for (lane, v) in block.iter().enumerate() {
                st[lane] = st[lane].add(*v);
            }
            if k + 1 < blocks.len() {
                w8::permute(&mut st);
            }
        }
        let left: [Goldilocks; 4] = core::array::from_fn(|i| st[i]);
        let right: [Goldilocks; 4] = core::array::from_fn(|i| st[4 + i]);
        assert_eq!(w8::merkle::leaf(d, &x), w8::merkle::node(&left, &right));
    }
}

#[test]
fn regression_hash_differs_from_p3_sponge_while_compress_matches() {
    use hash_p2::baby_bear::w16;
    let perm = default_babybear_poseidon2_16();
    let sponge = PaddingFreeSponge::<_, 16, 8, 8>::new(perm.clone());
    let compress = TruncatedPermutation::<_, 2, 8, 16>::new(perm);
    let mut r = Rng(0xfeed);
    for len in [0usize, 1, 7, 8, 9, 16, 21] {
        let raw: Vec<u32> = (0..len).map(|_| (r.next() % BB_P as u64) as u32).collect();
        let ours_in: Vec<BabyBear> = raw.iter().map(|&v| bb(v)).collect();
        let want: [P3BabyBear; 8] = sponge.hash_iter(raw.iter().map(|&v| P3BabyBear::from_u32(v)));
        let want = want.map(|v| v.as_canonical_u32());
        for d in [0u32, 1, 2, len as u32, BB_P - 1] {
            assert_ne!(w16::hash(bb(d), &ours_in).map(BabyBear::get), want);
        }
    }
    let l: [u32; 8] = core::array::from_fn(|_| (r.next() % BB_P as u64) as u32);
    let rr: [u32; 8] = core::array::from_fn(|_| (r.next() % BB_P as u64) as u32);
    let want = compress
        .compress([l.map(P3BabyBear::from_u32), rr.map(P3BabyBear::from_u32)])
        .map(|v| v.as_canonical_u32());
    assert_eq!(
        w16::compress(&l.map(bb), &rr.map(bb)).map(BabyBear::get),
        want
    );
}

#[test]
fn regression_merkle_domains_match_hash_and_compress() {
    let x = [m(10), m(20)];
    let y = [m(30)];
    let left = hash_p2::m31::hash(hash_p2::m31::merkle::LEAF_DOMAIN, &x);
    let right = hash_p2::m31::hash(hash_p2::m31::merkle::LEAF_DOMAIN, &y);
    assert_eq!(
        left,
        hash_p2::m31::merkle::leaf(hash_p2::m31::merkle::LEAF_DOMAIN, &x)
    );
    assert_eq!(
        hash_p2::m31::compress(hash_p2::m31::merkle::NODE_DOMAIN, &left, &right),
        hash_p2::m31::merkle::node(&left, &right)
    );
}

// ---------------------------------------------------------------------------
// Sound: sponge layout against an independent model over the Plonky3
// permutations, for every layout and every length around the rate boundary.
// ---------------------------------------------------------------------------

fn model_sponge<const W: usize>(
    p: u64,
    rate: usize,
    domain: u64,
    input: &[u64],
    perm: &dyn Fn([u64; W]) -> [u64; W],
) -> [u64; W] {
    let mut st = [0u64; W];
    st[rate] = domain % p;
    st[rate + 1] = (input.len() as u64) % p;
    if input.is_empty() {
        return perm(st);
    }
    for block in input.chunks(rate) {
        for (lane, v) in block.iter().enumerate() {
            st[lane] = ((st[lane] as u128 + *v as u128) % p as u128) as u64;
        }
        st = perm(st);
    }
    st
}

#[test]
fn sound_sponge_matches_model_for_all_layouts_and_lengths() {
    let mut r = Rng(0x5eed);
    {
        let p3 = default_mersenne31_poseidon2_24();
        let perm = |s: [u64; 24]| {
            p3.permute(s.map(|v| Mersenne31::from_u32(v as u32)))
                .map(|v| v.as_canonical_u32() as u64)
        };
        for len in 0..=(3 * hash_p2::m31::RATE + 2) {
            for dom in [0u64, 1, 2, P as u64 - 1] {
                let inp: Vec<u64> = (0..len).map(|_| r.next() % P as u64).collect();
                let want = model_sponge::<24>(P as u64, hash_p2::m31::RATE, dom, &inp, &perm);
                let ours: Vec<M31> = inp.iter().map(|&v| m(v as u32)).collect();
                let got = hash_p2::m31::hash(m(dom as u32), &ours);
                assert_eq!(
                    got.map(|v| v.get() as u64)[..],
                    want[..hash_p2::m31::DIGEST]
                );
            }
        }
    }
    macro_rules! check32 {
        ($modp:expr, $w:literal, $module:path, $p3perm:expr, $p3ty:ty, $ctor:ident) => {{
            use $module as lay;
            let p3 = $p3perm;
            let perm = |s: [u64; $w]| {
                p3.permute(s.map(|v| <$p3ty>::from_u32(v as u32)))
                    .map(|v| v.as_canonical_u32() as u64)
            };
            for len in 0..=(3 * lay::RATE + 2) {
                for dom in [0u64, 1, 2, $modp as u64 - 1] {
                    let inp: Vec<u64> = (0..len).map(|_| r.next() % $modp as u64).collect();
                    let want = model_sponge::<$w>($modp as u64, lay::RATE, dom, &inp, &perm);
                    let ours: Vec<_> = inp.iter().map(|&v| $ctor(v as u32)).collect();
                    let got = lay::hash($ctor(dom as u32), &ours);
                    assert_eq!(got.map(|v| v.get() as u64)[..], want[..lay::DIGEST]);
                    assert_eq!(got, lay::merkle::leaf($ctor(dom as u32), &ours));
                }
            }
        }};
    }
    check32!(
        BB_P,
        16,
        hash_p2::baby_bear::w16,
        default_babybear_poseidon2_16(),
        P3BabyBear,
        bb
    );
    check32!(
        BB_P,
        24,
        hash_p2::baby_bear::w24,
        default_babybear_poseidon2_24(),
        P3BabyBear,
        bb
    );
    check32!(
        KB_P,
        16,
        hash_p2::koala_bear::w16,
        default_koalabear_poseidon2_16(),
        P3KoalaBear,
        kb
    );
    check32!(
        KB_P,
        24,
        hash_p2::koala_bear::w24,
        default_koalabear_poseidon2_24(),
        P3KoalaBear,
        kb
    );
    macro_rules! check64 {
        ($w:literal, $module:path, $p3perm:expr) => {{
            use $module as lay;
            let p3 = $p3perm;
            let perm = |s: [u64; $w]| {
                p3.permute(s.map(P3Goldilocks::new))
                    .map(|v| v.as_canonical_u64())
            };
            for len in 0..=(3 * lay::RATE + 2) {
                for dom in [0u64, 1, 2, GL_P - 1] {
                    let inp: Vec<u64> = (0..len)
                        .map(|i| {
                            if i % 5 == 4 {
                                GL_P - 1
                            } else {
                                r.next() % GL_P
                            }
                        })
                        .collect();
                    let want = model_sponge::<$w>(GL_P, lay::RATE, dom, &inp, &perm);
                    let ours: Vec<_> = inp.iter().map(|&v| gl(v)).collect();
                    let got = lay::hash(gl(dom), &ours);
                    assert_eq!(got.map(Goldilocks::get)[..], want[..lay::DIGEST]);
                }
            }
        }};
    }
    check64!(8, hash_p2::goldilocks::w8, default_goldilocks_poseidon2_8());
    check64!(
        12,
        hash_p2::goldilocks::w12,
        default_goldilocks_poseidon2_12()
    );
    check64!(
        16,
        hash_p2::goldilocks::w16,
        default_goldilocks_poseidon2_16()
    );
}

fn structured_states<const W: usize>(p: u64) -> Vec<[u64; W]> {
    let mut v = Vec::new();
    for lane in 0..W {
        for val in [1u64, 2, p - 1, p - 2, p / 2, p / 2 + 1] {
            let mut s = [0u64; W];
            s[lane] = val;
            v.push(s);
            let mut s = [p - 1; W];
            s[lane] = val % 3;
            v.push(s);
        }
    }
    v.push(core::array::from_fn(|i| if i % 2 == 0 { 0 } else { p - 1 }));
    v.push(core::array::from_fn(|i| if i % 2 == 0 { p - 1 } else { 0 }));
    v.push(core::array::from_fn(|i| if i % 4 == 0 { p - 1 } else { 1 }));
    v.push(core::array::from_fn(|i| (i as u64 + 1) % p));
    v.push(core::array::from_fn(|i| p - 1 - i as u64));
    v
}

#[test]
fn sound_permutations_match_plonky3_on_structured_states() {
    let p3 = default_mersenne31_poseidon2_24();
    for s in structured_states::<24>(P as u64) {
        let mut got = s.map(|v| m(v as u32));
        hash_p2::m31::permute(&mut got);
        let want = p3.permute(s.map(|v| Mersenne31::from_u32(v as u32)));
        assert_eq!(got.map(M31::get), want.map(|v| v.as_canonical_u32()));
    }
    let p3 = default_babybear_poseidon2_16();
    for s in structured_states::<16>(BB_P as u64) {
        let mut got = s.map(|v| bb(v as u32));
        hash_p2::baby_bear::permute_16(&mut got);
        let want = p3.permute(s.map(|v| P3BabyBear::from_u32(v as u32)));
        assert_eq!(got.map(BabyBear::get), want.map(|v| v.as_canonical_u32()));
    }
    let p3 = default_babybear_poseidon2_24();
    for s in structured_states::<24>(BB_P as u64) {
        let mut got = s.map(|v| bb(v as u32));
        hash_p2::baby_bear::permute_24(&mut got);
        let want = p3.permute(s.map(|v| P3BabyBear::from_u32(v as u32)));
        assert_eq!(got.map(BabyBear::get), want.map(|v| v.as_canonical_u32()));
    }
    let p3 = default_koalabear_poseidon2_16();
    for s in structured_states::<16>(KB_P as u64) {
        let mut got = s.map(|v| kb(v as u32));
        hash_p2::koala_bear::permute_16(&mut got);
        let want = p3.permute(s.map(|v| P3KoalaBear::from_u32(v as u32)));
        assert_eq!(got.map(KoalaBear::get), want.map(|v| v.as_canonical_u32()));
    }
    let p3 = default_koalabear_poseidon2_24();
    for s in structured_states::<24>(KB_P as u64) {
        let mut got = s.map(|v| kb(v as u32));
        hash_p2::koala_bear::permute_24(&mut got);
        let want = p3.permute(s.map(|v| P3KoalaBear::from_u32(v as u32)));
        assert_eq!(got.map(KoalaBear::get), want.map(|v| v.as_canonical_u32()));
    }
    let p3 = default_goldilocks_poseidon2_8();
    for s in structured_states::<8>(GL_P) {
        let mut got = s.map(gl);
        hash_p2::goldilocks::permute_8(&mut got);
        let want = p3.permute(s.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|v| v.as_canonical_u64()));
    }
    let p3 = default_goldilocks_poseidon2_12();
    for s in structured_states::<12>(GL_P) {
        let mut got = s.map(gl);
        hash_p2::goldilocks::permute_12(&mut got);
        let want = p3.permute(s.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|v| v.as_canonical_u64()));
    }
    let p3 = default_goldilocks_poseidon2_16();
    for s in structured_states::<16>(GL_P) {
        let mut got = s.map(gl);
        hash_p2::goldilocks::permute_16(&mut got);
        let want = p3.permute(s.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|v| v.as_canonical_u64()));
    }
}

#[test]
fn sound_merkle_verify_path_index_and_depth_checks() {
    use hash_p2::m31::merkle;
    let leaves: Vec<hash_p2::m31::Digest> = (0..8u32)
        .map(|i| merkle::leaf(merkle::LEAF_DOMAIN, &[m(i), m(i + 100)]))
        .collect();
    let l1: Vec<_> = leaves
        .chunks(2)
        .map(|c| merkle::node(&c[0], &c[1]))
        .collect();
    let l2: Vec<_> = l1.chunks(2).map(|c| merkle::node(&c[0], &c[1])).collect();
    let root = merkle::node(&l2[0], &l2[1]);
    for idx in 0..8usize {
        let path = [leaves[idx ^ 1], l1[(idx >> 1) ^ 1], l2[(idx >> 2) ^ 1]];
        assert!(merkle::verify_path(
            &root,
            &leaves[idx],
            idx as u64,
            &path,
            3
        ));
        assert!(!merkle::verify_path(
            &root,
            &leaves[idx],
            idx as u64 + 8,
            &path,
            3
        ));
        assert!(!merkle::verify_path(
            &root,
            &leaves[idx],
            idx as u64 | (1 << 63),
            &path,
            3
        ));
        assert_eq!(
            merkle::root_from_path(&leaves[idx], idx as u64 + 8, &path),
            root
        );
        assert!(!merkle::verify_path(
            &root,
            &leaves[idx],
            idx as u64,
            &path,
            2
        ));
        assert!(!merkle::verify_path(
            &root,
            &leaves[idx],
            idx as u64,
            &path[..2],
            3
        ));
        assert!(!merkle::verify_path(
            &root,
            &leaves[idx],
            idx as u64,
            &path,
            4
        ));
        assert!(!merkle::verify_path(
            &root,
            &l1[idx >> 1],
            (idx >> 1) as u64,
            &path[1..],
            3
        ));
        assert!(!merkle::verify_path(
            &root,
            &leaves[idx],
            (idx ^ 1) as u64,
            &path,
            3
        ));
    }
    assert!(merkle::verify_path(&leaves[0], &leaves[0], 0, &[], 0));
    assert!(!merkle::verify_path(&leaves[0], &leaves[0], 1, &[], 0));
    let long = vec![leaves[1]; 70];
    let r = merkle::root_from_path(&leaves[0], u64::MAX, &long);
    assert!(merkle::verify_path(&r, &leaves[0], u64::MAX, &long, 70));
}
