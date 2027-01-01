//! Regression and contract tests for solmath-fields 0.2.0.
//!
//! Covers canonicality enforcement on public constructors, `Prepared` table
//! immutability, `QuinticCirclePoint` curve-equation checks, slice truncation,
//! fixed-arity `pack_base4`, the uniform `batch_inv`/`batch_inv_into` failure
//! contract, Poseidon2 sponge/compression layouts, and structured boundary
//! cross-products.
#![cfg(all(
    feature = "m31",
    feature = "baby-bear",
    feature = "koala-bear",
    feature = "goldilocks",
    feature = "poseidon2"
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
use solmath_fields::{
    baby_bear, goldilocks, koala_bear, poseidon2, quintic, BabyBear, BabyBearExt10, BabyBearExt4,
    BabyBearExt5, Decic, Goldilocks, GoldilocksExt2, GoldilocksExt5, KoalaBear, KoalaBearExt10,
    KoalaBearExt4, KoalaBearExt5, Qm31, Quintic, M31, P,
};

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
fn q5(limbs: [u32; 5]) -> Quintic {
    Quintic::from_limbs(limbs).unwrap()
}
fn bb5(limbs: [u32; 5]) -> BabyBearExt5 {
    BabyBearExt5::from_limbs(limbs).unwrap()
}
fn kb5(limbs: [u32; 5]) -> KoalaBearExt5 {
    KoalaBearExt5::from_limbs(limbs).unwrap()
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
// Item 1: non-canonical elements rejected by checked constructors; accessors
// match constructed values; QuinticCirclePoint enforces x^2 + y^2 = 1.
// ---------------------------------------------------------------------------

#[test]
fn regression_noncanonical_limbs_rejected_and_circle_point_checked() {
    for k in 0..5 {
        let mut limbs = [0u32; 5];
        limbs[k] = P;
        assert_eq!(Quintic::from_limbs(limbs), None);
        let mut bytes = [0u8; 20];
        bytes[4 * k..4 * k + 4].copy_from_slice(&P.to_le_bytes());
        assert_eq!(Quintic::from_le_bytes(&bytes), None);

        limbs[k] = BB_P;
        assert_eq!(BabyBearExt5::from_limbs(limbs), None);
        bytes[4 * k..4 * k + 4].copy_from_slice(&BB_P.to_le_bytes());
        assert_eq!(BabyBearExt5::from_le_bytes(&bytes), None);

        limbs[k] = KB_P;
        assert_eq!(KoalaBearExt5::from_limbs(limbs), None);
        bytes[4 * k..4 * k + 4].copy_from_slice(&KB_P.to_le_bytes());
        assert_eq!(KoalaBearExt5::from_le_bytes(&bytes), None);
    }

    // QuinticCirclePoint enforces x^2 + y^2 == 1 and Default is (1, 0).
    let def = quintic::QuinticCirclePoint::default();
    assert_eq!(def.x(), Quintic::ONE);
    assert_eq!(def.y(), Quintic::ZERO);
    assert_eq!(def.x().square().add(def.y().square()), Quintic::ONE);
    assert_eq!(quintic::QuinticCirclePoint::new(Quintic::ONE, Quintic::ZERO), Some(def));
    assert_eq!(quintic::QuinticCirclePoint::new(Quintic::ZERO, Quintic::ZERO), None);
    assert_eq!(quintic::QuinticCirclePoint::new(Quintic::ONE, Quintic::ONE), None);
    let pt = quintic::circle_point_from_param_f(Quintic::X).unwrap();
    assert_eq!(quintic::QuinticCirclePoint::new(pt.x(), pt.y()), Some(pt));
    assert_eq!(quintic::QuinticCirclePoint::new(pt.x(), pt.y().add(Quintic::ONE)), None);

    // Decic accessors on all three fields.
    let d_m = Decic::new(q5([1, 2, 3, 4, 5]), q5([6, 7, 8, 9, 10]));
    assert_eq!(d_m.lo(), q5([1, 2, 3, 4, 5]));
    assert_eq!(d_m.hi(), q5([6, 7, 8, 9, 10]));
    let d_b = BabyBearExt10::new(bb5([1, 2, 3, 4, 5]), bb5([6, 7, 8, 9, 10]));
    assert_eq!(d_b.lo(), bb5([1, 2, 3, 4, 5]));
    assert_eq!(d_b.hi(), bb5([6, 7, 8, 9, 10]));
    let d_k = KoalaBearExt10::new(kb5([1, 2, 3, 4, 5]), kb5([6, 7, 8, 9, 10]));
    assert_eq!(d_k.lo(), kb5([1, 2, 3, 4, 5]));
    assert_eq!(d_k.hi(), kb5([6, 7, 8, 9, 10]));
}

#[test]
fn regression_quintic_from_limbs_rejects_max_u32_limbs() {
    let raw = [u32::MAX; 5];
    assert_eq!(Quintic::from_limbs(raw), None);
    assert_eq!(BabyBearExt5::from_limbs(raw), None);
    assert_eq!(KoalaBearExt5::from_limbs(raw), None);
}

#[test]
fn regression_ext5_ext10_batch_inv_leaves_vals_unchanged_on_zero() {
    assert_eq!(BabyBearExt5::from_limbs([BB_P, 0, 0, 0, 0]), None);
    assert_eq!(KoalaBearExt5::from_limbs([KB_P, 0, 0, 0, 0]), None);

    let good = bb5([1, 2, 3, 4, 5]);
    let mut vals = [good, BabyBearExt5::ZERO];
    let mut scratch = [BabyBearExt5::ZERO; 2];
    assert!(!BabyBearExt5::batch_inv(&mut vals, &mut scratch));
    assert_eq!(vals, [good, BabyBearExt5::ZERO]);

    let good_k = kb5([1, 2, 3, 4, 5]);
    let mut vals_k = [good_k, KoalaBearExt5::ZERO];
    let mut scratch_k = [KoalaBearExt5::ZERO; 2];
    assert!(!KoalaBearExt5::batch_inv(&mut vals_k, &mut scratch_k));
    assert_eq!(vals_k, [good_k, KoalaBearExt5::ZERO]);

    let good10 = BabyBearExt10::new(bb5([1, 2, 3, 4, 5]), bb5([6, 7, 8, 9, 10]));
    let mut vals10 = [good10, BabyBearExt10::ZERO];
    let mut scratch10 = [BabyBearExt10::ZERO; 2];
    assert!(!BabyBearExt10::batch_inv(&mut vals10, &mut scratch10));
    assert_eq!(vals10, [good10, BabyBearExt10::ZERO]);
}

#[test]
fn regression_prepared_value_accessor_matches_multiplier() {
    let a = q5([3, 1, 4, 1, 5]);
    let x = q5([2, 7, 1, 8, 2]);
    let p = quintic::Prepared::new(a);
    assert_eq!(p.value(), a);
    assert_eq!(p.mul(x), a.mul(x));

    let ba = bb5([3, 1, 4, 1, 5]);
    let bx = bb5([2, 7, 1, 8, 2]);
    let bp = baby_bear::quintic::Prepared::new(ba);
    assert_eq!(bp.value(), ba);
    assert_eq!(bp.mul(bx), ba.mul(bx));

    let ka = kb5([3, 1, 4, 1, 5]);
    let kx = kb5([2, 7, 1, 8, 2]);
    let kp = koala_bear::quintic::Prepared::new(ka);
    assert_eq!(kp.value(), ka);
    assert_eq!(kp.mul(kx), ka.mul(kx));
}

// ---------------------------------------------------------------------------
// Item 2: m31_dot truncates both ways; pack_base4 takes &[T; 4] and is
// injective on base-field elements.
// ---------------------------------------------------------------------------

#[test]
fn regression_m31_dot_truncates_when_weights_are_shorter() {
    for nx in 0..10usize {
        for nw in 0..10usize {
            let x: Vec<Quintic> = (0..nx as u32)
                .map(|i| q5([i + 1, i + 2, i + 3, i + 4, i + 5]))
                .collect();
            let w: Vec<M31> = (0..nw as u32).map(|i| m(i + 7)).collect();
            let common = nx.min(nw);
            assert_eq!(quintic::m31_dot(&x, &w), quintic::m31_dot(&x[..common], &w[..common]));
        }
    }
}

#[test]
fn regression_m31_dot_and_siblings_truncate_both_ways() {
    let x = [q5([1, 2, 3, 4, 5]); 5];
    let w = [m(7); 4];
    assert_eq!(quintic::m31_dot(&x, &w), quintic::m31_dot(&x[..4], &w));
    let w_long = [m(7); 9];
    assert_eq!(quintic::m31_dot(&x[..4], &w_long), quintic::m31_dot(&x[..4], &w_long[..4]));

    let bx = [bb5([1, 2, 3, 4, 5]); 5];
    let bw = [bb(7); 4];
    assert_eq!(
        baby_bear::quintic::base_dot(&bx, &bw),
        baby_bear::quintic::base_dot(&bx[..4], &bw)
    );
    let kx = [kb5([1, 2, 3, 4, 5]); 5];
    let kw = [kb(7); 4];
    assert_eq!(
        koala_bear::quintic::base_dot(&kx, &kw),
        koala_bear::quintic::base_dot(&kx[..4], &kw)
    );
}

#[test]
fn regression_pack_base4_fixed_arity_and_injectivity_domain() {
    // Fixed-arity &[T; 4] prevents short-slice panics at compile time.
    let base_m = [
        Quintic::from_m31(m(3)),
        Quintic::from_m31(m(5)),
        Quintic::from_m31(m(7)),
        Quintic::from_m31(m(11)),
    ];
    assert_eq!(quintic::pack_base4(&base_m).to_limbs(), [3, 5, 7, 11, 0]);
    // On base-field inputs, distinct 4-tuples map to distinct outputs.
    let base_m2 = [
        Quintic::from_m31(m(3)),
        Quintic::from_m31(m(5)),
        Quintic::from_m31(m(7)),
        Quintic::from_m31(m(12)),
    ];
    assert_ne!(quintic::pack_base4(&base_m), quintic::pack_base4(&base_m2));
    // On arbitrary extension inputs, X + 0*X = 0 + 1*X (documented).
    let z = Quintic::ZERO;
    assert_eq!(
        quintic::pack_base4(&[Quintic::X, z, z, z]),
        quintic::pack_base4(&[z, Quintic::ONE, z, z])
    );

    let base_b = [
        BabyBearExt5::from_base(bb(3)),
        BabyBearExt5::from_base(bb(5)),
        BabyBearExt5::from_base(bb(7)),
        BabyBearExt5::from_base(bb(11)),
    ];
    assert_eq!(baby_bear::quintic::pack_base4(&base_b).to_limbs(), [3, 5, 7, 11, 0]);
    let bz = BabyBearExt5::ZERO;
    assert_eq!(
        baby_bear::quintic::pack_base4(&[BabyBearExt5::X, bz, bz, bz]),
        baby_bear::quintic::pack_base4(&[bz, BabyBearExt5::ONE, bz, bz])
    );

    let base_k = [
        KoalaBearExt5::from_base(kb(3)),
        KoalaBearExt5::from_base(kb(5)),
        KoalaBearExt5::from_base(kb(7)),
        KoalaBearExt5::from_base(kb(11)),
    ];
    assert_eq!(koala_bear::quintic::pack_base4(&base_k).to_limbs(), [3, 5, 7, 11, 0]);
    let kz = KoalaBearExt5::ZERO;
    assert_eq!(
        koala_bear::quintic::pack_base4(&[KoalaBearExt5::X, kz, kz, kz]),
        koala_bear::quintic::pack_base4(&[kz, KoalaBearExt5::ONE, kz, kz])
    );
}

// ---------------------------------------------------------------------------
// Item 3: uniform batch_inv / batch_inv_into failure and length contracts.
// ---------------------------------------------------------------------------

#[test]
fn regression_batch_inv_into_zero_and_length_contract() {
    let xs = [m(3), m(5), M31::ZERO, m(7)];
    let mut out = [m(1); 4];
    assert!(!M31::batch_inv_into(&xs, &mut out));

    let xs = [bb(3), bb(5), BabyBear::ZERO, bb(7)];
    let mut out = [bb(1); 4];
    assert!(!BabyBear::batch_inv_into(&xs, &mut out));

    let xs = [kb(3), kb(5), KoalaBear::ZERO, kb(7)];
    let mut out = [kb(1); 4];
    assert!(!KoalaBear::batch_inv_into(&xs, &mut out));

    let xs = [gl(3), gl(5), Goldilocks::ZERO, gl(7)];
    let mut out = [gl(1); 4];
    assert!(!Goldilocks::batch_inv_into(&xs, &mut out));

    let e = BabyBearExt4::new(bb(1), bb(2), bb(3), bb(4));
    let mut out = [e; 2];
    assert!(!BabyBearExt4::batch_inv_into(&[e, BabyBearExt4::ZERO], &mut out));

    let x = bb5([1, 2, 3, 4, 5]);
    let mut xs = [x; 65];
    xs[64] = BabyBearExt5::ZERO;
    let mut out = [BabyBearExt5::ZERO; 65];
    assert!(!BabyBearExt5::batch_inv_into(&xs, &mut out));
}

#[test]
fn regression_batch_inv_length_conventions_match_contract() {
    // Documented contract: `batch_inv` requires `scratch.len() >= vals.len()`,
    // while `batch_inv_into` requires `out.len() == xs.len()`.
    let mut vals = [m(3), m(5)];
    let mut scratch = [M31::ZERO; 5];
    assert!(M31::batch_inv(&mut vals, &mut scratch));
    assert_eq!(vals[0].mul(m(3)), M31::ONE);
    assert_eq!(vals[1].mul(m(5)), M31::ONE);

    let xs = [m(3), m(5)];
    let mut out_long = [M31::ZERO; 5];
    assert!(!M31::batch_inv_into(&xs, &mut out_long));
    let mut out_short = [M31::ZERO; 1];
    assert!(!M31::batch_inv_into(&xs, &mut out_short));
}

// ---------------------------------------------------------------------------
// Item 4: documented multi-block leaf/node overlap on w16 and gl w8, and
// fixed-depth verification remedy; sponge vs Plonky3 PaddingFreeSponge.
// ---------------------------------------------------------------------------

#[test]
fn regression_w16_multi_block_leaf_overlap_and_fixed_depth_remedy() {
    use baby_bear::poseidon2::w16;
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
        assert!(!w16::merkle::verify_path(&root, &left, 0b100, &[right, s0, s1], 2));
    }
}

#[test]
fn regression_kb_w16_and_gl_w8_multi_block_leaf_overlap() {
    {
        use koala_bear::poseidon2::w16;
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
        use goldilocks::poseidon2::w8;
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
    use baby_bear::poseidon2::w16;
    let perm = default_babybear_poseidon2_16();
    let sponge = PaddingFreeSponge::<_, 16, 8, 8>::new(perm.clone());
    let compress = TruncatedPermutation::<_, 2, 8, 16>::new(perm);
    let mut r = Rng(0xfeed);
    for len in [0usize, 1, 7, 8, 9, 16, 21] {
        let raw: Vec<u32> = (0..len).map(|_| (r.next() % BB_P as u64) as u32).collect();
        let ours_in: Vec<BabyBear> = raw.iter().map(|&v| bb(v)).collect();
        let want: [P3BabyBear; 8] =
            sponge.hash_iter(raw.iter().map(|&v| P3BabyBear::from_u32(v)));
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
    assert_eq!(w16::compress(&l.map(bb), &rr.map(bb)).map(BabyBear::get), want);
}

#[test]
fn regression_merkle_domains_match_hash_and_compress() {
    let x = [m(10), m(20)];
    let y = [m(30)];
    let left = poseidon2::hash(poseidon2::merkle::LEAF_DOMAIN, &x);
    let right = poseidon2::hash(poseidon2::merkle::LEAF_DOMAIN, &y);
    assert_eq!(left, poseidon2::merkle::leaf(poseidon2::merkle::LEAF_DOMAIN, &x));
    assert_eq!(
        poseidon2::compress(poseidon2::merkle::NODE_DOMAIN, &left, &right),
        poseidon2::merkle::node(&left, &right)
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
        for len in 0..=(3 * poseidon2::RATE + 2) {
            for dom in [0u64, 1, 2, P as u64 - 1] {
                let inp: Vec<u64> = (0..len).map(|_| r.next() % P as u64).collect();
                let want = model_sponge::<24>(P as u64, poseidon2::RATE, dom, &inp, &perm);
                let ours: Vec<M31> = inp.iter().map(|&v| m(v as u32)).collect();
                let got = poseidon2::hash(m(dom as u32), &ours);
                assert_eq!(got.map(|v| v.get() as u64)[..], want[..poseidon2::DIGEST]);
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
    check32!(BB_P, 16, baby_bear::poseidon2::w16, default_babybear_poseidon2_16(), P3BabyBear, bb);
    check32!(BB_P, 24, baby_bear::poseidon2::w24, default_babybear_poseidon2_24(), P3BabyBear, bb);
    check32!(KB_P, 16, koala_bear::poseidon2::w16, default_koalabear_poseidon2_16(), P3KoalaBear, kb);
    check32!(KB_P, 24, koala_bear::poseidon2::w24, default_koalabear_poseidon2_24(), P3KoalaBear, kb);
    macro_rules! check64 {
        ($w:literal, $module:path, $p3perm:expr) => {{
            use $module as lay;
            let p3 = $p3perm;
            let perm = |s: [u64; $w]| p3.permute(s.map(P3Goldilocks::new)).map(|v| v.as_canonical_u64());
            for len in 0..=(3 * lay::RATE + 2) {
                for dom in [0u64, 1, 2, GL_P - 1] {
                    let inp: Vec<u64> = (0..len)
                        .map(|i| if i % 5 == 4 { GL_P - 1 } else { r.next() % GL_P })
                        .collect();
                    let want = model_sponge::<$w>(GL_P, lay::RATE, dom, &inp, &perm);
                    let ours: Vec<_> = inp.iter().map(|&v| gl(v)).collect();
                    let got = lay::hash(gl(dom), &ours);
                    assert_eq!(got.map(Goldilocks::get)[..], want[..lay::DIGEST]);
                }
            }
        }};
    }
    check64!(8, goldilocks::poseidon2::w8, default_goldilocks_poseidon2_8());
    check64!(12, goldilocks::poseidon2::w12, default_goldilocks_poseidon2_12());
    check64!(16, goldilocks::poseidon2::w16, default_goldilocks_poseidon2_16());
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
        poseidon2::permute(&mut got);
        let want = p3.permute(s.map(|v| Mersenne31::from_u32(v as u32)));
        assert_eq!(got.map(M31::get), want.map(|v| v.as_canonical_u32()));
    }
    let p3 = default_babybear_poseidon2_16();
    for s in structured_states::<16>(BB_P as u64) {
        let mut got = s.map(|v| bb(v as u32));
        baby_bear::poseidon2::permute_16(&mut got);
        let want = p3.permute(s.map(|v| P3BabyBear::from_u32(v as u32)));
        assert_eq!(got.map(BabyBear::get), want.map(|v| v.as_canonical_u32()));
    }
    let p3 = default_babybear_poseidon2_24();
    for s in structured_states::<24>(BB_P as u64) {
        let mut got = s.map(|v| bb(v as u32));
        baby_bear::poseidon2::permute_24(&mut got);
        let want = p3.permute(s.map(|v| P3BabyBear::from_u32(v as u32)));
        assert_eq!(got.map(BabyBear::get), want.map(|v| v.as_canonical_u32()));
    }
    let p3 = default_koalabear_poseidon2_16();
    for s in structured_states::<16>(KB_P as u64) {
        let mut got = s.map(|v| kb(v as u32));
        koala_bear::poseidon2::permute_16(&mut got);
        let want = p3.permute(s.map(|v| P3KoalaBear::from_u32(v as u32)));
        assert_eq!(got.map(KoalaBear::get), want.map(|v| v.as_canonical_u32()));
    }
    let p3 = default_koalabear_poseidon2_24();
    for s in structured_states::<24>(KB_P as u64) {
        let mut got = s.map(|v| kb(v as u32));
        koala_bear::poseidon2::permute_24(&mut got);
        let want = p3.permute(s.map(|v| P3KoalaBear::from_u32(v as u32)));
        assert_eq!(got.map(KoalaBear::get), want.map(|v| v.as_canonical_u32()));
    }
    let p3 = default_goldilocks_poseidon2_8();
    for s in structured_states::<8>(GL_P) {
        let mut got = s.map(gl);
        goldilocks::poseidon2::permute_8(&mut got);
        let want = p3.permute(s.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|v| v.as_canonical_u64()));
    }
    let p3 = default_goldilocks_poseidon2_12();
    for s in structured_states::<12>(GL_P) {
        let mut got = s.map(gl);
        goldilocks::poseidon2::permute_12(&mut got);
        let want = p3.permute(s.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|v| v.as_canonical_u64()));
    }
    let p3 = default_goldilocks_poseidon2_16();
    for s in structured_states::<16>(GL_P) {
        let mut got = s.map(gl);
        goldilocks::poseidon2::permute_16(&mut got);
        let want = p3.permute(s.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|v| v.as_canonical_u64()));
    }
}

fn gl_edges() -> Vec<u64> {
    let mut v = vec![
        0,
        1,
        2,
        3,
        7,
        0xFFFF_FFFE,
        0xFFFF_FFFF,
        0x1_0000_0000,
        0x1_0000_0001,
        0x7FFF_FFFF_FFFF_FFFF,
        0x8000_0000_0000_0000,
        0x7FFF_FFFF_8000_0000,
        0x7FFF_FFFF_8000_0001,
        0xFFFF_FFFE_FFFF_FFFF,
        0xFFFF_FFFE_0000_0000,
        0xFFFF_FFFF_0000_0000,
        0xFFFF_FFFE_FFFF_FFFE,
        0xFFFF_FFFD_FFFF_FFFF,
        0x0000_0001_FFFF_FFFF,
        0xFFFF_FFFF_0000_0000 - 0xFFFF_FFFF,
        GL_P - 1,
        GL_P - 2,
        GL_P - 3,
        GL_P / 2,
        GL_P / 2 + 1,
        GL_P / 3,
        GL_P / 7,
    ];
    let mut r = Rng(99);
    for _ in 0..24 {
        v.push(r.next() % GL_P);
    }
    v.retain(|x| *x < GL_P);
    v
}

fn mulm(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % GL_P as u128) as u64
}
fn addm(a: u64, b: u64) -> u64 {
    ((a as u128 + b as u128) % GL_P as u128) as u64
}
fn subm(a: u64, b: u64) -> u64 {
    ((a as u128 + GL_P as u128 - b as u128) % GL_P as u128) as u64
}

#[test]
fn sound_goldilocks_edge_cross_product() {
    let e = gl_edges();
    for &a in &e {
        let ga = gl(a);
        assert_eq!(ga.square().get(), mulm(a, a));
        assert_eq!(ga.neg().get(), subm(0, a));
        assert_eq!(Goldilocks::reduce(a), ga);
        match ga.try_inv() {
            None => assert_eq!(a, 0),
            Some(i) => {
                assert_eq!(mulm(a, i.get()), 1);
                assert!(i.get() < GL_P);
                assert_eq!(ga.try_inv_vartime(), Some(i));
            }
        }
        for &b in &e {
            let gb = gl(b);
            assert_eq!(ga.mul(gb).get(), mulm(a, b));
            assert_eq!(ga.add(gb).get(), addm(a, b));
            assert_eq!(ga.sub(gb).get(), subm(a, b));
            let x = GoldilocksExt2::new(ga, gb);
            let y = GoldilocksExt2::new(gb, ga);
            let want0 = addm(mulm(a, b), mulm(7, mulm(b, a)));
            let want1 = addm(mulm(a, a), mulm(b, b));
            assert_eq!(x.mul(y).coords().map(Goldilocks::get), [want0, want1]);
            let sq0 = addm(mulm(a, a), mulm(7, mulm(b, b)));
            let sq1 = mulm(2, mulm(a, b));
            assert_eq!(x.square().coords().map(Goldilocks::get), [sq0, sq1]);
            match x.try_inv() {
                None => assert!(a == 0 && b == 0),
                Some(i) => {
                    assert_eq!(x.mul(i), GoldilocksExt2::ONE);
                    assert_eq!(x.try_inv_vartime(), Some(i));
                }
            }
        }
    }
    for x in [GL_P, GL_P + 1, u64::MAX, u64::MAX - 1, 0xFFFF_FFFF_0000_0002] {
        assert_eq!(Goldilocks::reduce(x).get(), x % GL_P);
        assert_eq!(Goldilocks::new(x), None);
        assert_eq!(Goldilocks::from_le_bytes(x.to_le_bytes()), None);
    }
}

fn naive_gl5_mul(a: [u64; 5], b: [u64; 5]) -> [u64; 5] {
    let mut c = [0u64; 9];
    for i in 0..5 {
        for j in 0..5 {
            c[i + j] = addm(c[i + j], mulm(a[i], b[j]));
        }
    }
    for k in (5..9).rev() {
        c[k - 5] = addm(c[k - 5], mulm(3, c[k]));
    }
    [c[0], c[1], c[2], c[3], c[4]]
}

#[test]
fn sound_goldilocks_ext5_edges_and_slices() {
    let e = gl_edges();
    let mut r = Rng(5);
    let pick = |r: &mut Rng| e[(r.next() % e.len() as u64) as usize];
    for k in 0..20_000 {
        let a: [u64; 5] = match k {
            0 => [0; 5],
            1 => [GL_P - 1; 5],
            2 => [0, 0, 0, 0, GL_P - 1],
            _ => core::array::from_fn(|_| pick(&mut r)),
        };
        let b: [u64; 5] = match k {
            1 => [GL_P - 1; 5],
            _ => core::array::from_fn(|_| pick(&mut r)),
        };
        let [a0, a1, a2, a3, a4] = a.map(gl);
        let [b0, b1, b2, b3, b4] = b.map(gl);
        let x = GoldilocksExt5::new(a0, a1, a2, a3, a4);
        let y = GoldilocksExt5::new(b0, b1, b2, b3, b4);
        assert_eq!(x.mul(y).coords().map(Goldilocks::get), naive_gl5_mul(a, b));
        assert_eq!(x.square().coords().map(Goldilocks::get), naive_gl5_mul(a, a));
        match x.try_inv() {
            None => assert_eq!(a, [0; 5]),
            Some(i) => {
                assert_eq!(x.mul(i), GoldilocksExt5::ONE);
                assert_eq!(x.try_inv_vartime(), Some(i));
            }
        }
        assert_eq!(GoldilocksExt5::dot_product(&[x, y], &[y, x]), x.mul(y).add(x.mul(y)));
    }
}

#[test]
fn sound_goldilocks_slices_at_maximal_values_and_chunk_boundaries() {
    for n in [0usize, 1, 3, 4, 5, 7, 8, 9, 1_048_575, 1_048_576, 1_048_577, 2_097_153] {
        let a = vec![gl(GL_P - 1); n];
        assert_eq!(Goldilocks::dot_product(&a, &a).get(), (n as u64) % GL_P);
        assert_eq!(Goldilocks::sum(&a).get(), subm(0, n as u64));
        if n > 2 {
            assert_eq!(Goldilocks::dot_product(&a, &a[..n - 2]).get(), (n as u64 - 2) % GL_P);
        }
    }
    for n in [0usize, 1, 2, 3, 4, 5, 8, 9, 1001] {
        let c = vec![gl(GL_P - 1); n];
        let want = if n % 2 == 1 { GL_P - 1 } else { 0 };
        assert_eq!(Goldilocks::eval_poly(&c, gl(GL_P - 1)).get(), want);
    }
    let n = 524_289usize;
    let e2 = GoldilocksExt2::new(gl(GL_P - 1), gl(GL_P - 1));
    let a2 = vec![e2; n];
    let term = e2.mul(e2);
    let want = term.mul_base(gl(n as u64));
    assert_eq!(GoldilocksExt2::dot_product(&a2, &a2), want);
    let b = vec![gl(GL_P - 1); n];
    assert_eq!(GoldilocksExt2::dot_base(&a2, &b), e2.mul_base(gl(GL_P - 1)).mul_base(gl(n as u64)));
    let m1 = gl(GL_P - 1);
    let e5 = GoldilocksExt5::new(m1, m1, m1, m1, m1);
    let a5 = vec![e5; n];
    assert_eq!(GoldilocksExt5::dot_product(&a5, &a5), e5.mul(e5).mul_base(gl(n as u64)));
    assert_eq!(GoldilocksExt5::dot_base(&a5, &b), e5.mul_base(m1).mul_base(gl(n as u64)));
}

#[test]
fn sound_31_bit_fields_edge_cross_product_and_max_slices() {
    macro_rules! field {
        ($ty:ident, $p:expr, $ctor:ident) => {{
            let p = $p as u64;
            let edges: Vec<u64> = vec![0, 1, 2, 3, p / 2, p / 2 + 1, p - 3, p - 2, p - 1];
            for &a in &edges {
                let fa = $ctor(a as u32);
                assert_eq!(fa.neg().get() as u64, (p - a) % p);
                assert_eq!(fa.square().get() as u64, a * a % p);
                match fa.try_inv() {
                    None => assert_eq!(a, 0),
                    Some(i) => assert_eq!(a * i.get() as u64 % p, 1),
                }
                for &b in &edges {
                    let fb = $ctor(b as u32);
                    assert_eq!(fa.add(fb).get() as u64, (a + b) % p);
                    assert_eq!(fa.sub(fb).get() as u64, (a + p - b) % p);
                    assert_eq!(fa.mul(fb).get() as u64, a * b % p);
                    assert_eq!($ty::add_wide(a, b), (a + b) % p);
                    assert_eq!($ty::sub_wide(a, b), (a + p - b) % p);
                    assert_eq!($ty::mul_wide(a, b), a * b % p);
                }
            }
            for x in [p, p + 1, u32::MAX as u64] {
                assert!($ty::new(x as u32).is_none());
                assert!($ty::from_le_bytes((x as u32).to_le_bytes()).is_none());
                assert_eq!($ty::reduce(x).get() as u64, x % p);
            }
            assert_eq!($ty::reduce(u64::MAX).get() as u64, u64::MAX % p);
            for n in [0usize, 1, 3, 4, 7, 8, 9, 15, 16, 17, 1000, 1001, 1003] {
                let a = vec![$ctor((p - 1) as u32); n];
                assert_eq!($ty::dot_product(&a, &a).get() as u64, n as u64 % p);
                let want = if n % 2 == 1 { p - 1 } else { 0 };
                assert_eq!($ty::eval_poly(&a, $ctor((p - 1) as u32)).get() as u64, want);
                if n > 0 {
                    assert_eq!($ty::dot_product(&a, &a[..n - 1]).get() as u64, (n as u64 - 1) % p);
                    let mut v = a.clone();
                    let mut s = vec![$ty::ZERO; n];
                    assert!($ty::batch_inv(&mut v, &mut s));
                    assert!(v.iter().all(|x| x.get() as u64 == p - 1));
                    let mut o = vec![$ty::ZERO; n];
                    assert!($ty::batch_inv_into(&a, &mut o));
                    assert_eq!(o, v);
                    let mut v2 = a.clone();
                    assert!(!$ty::batch_inv(&mut v2, &mut s[..n - 1]));
                    assert_eq!(v2, a);
                    for z in [0, n / 2, n - 1] {
                        let mut v3 = a.clone();
                        v3[z] = $ty::ZERO;
                        let before = v3.clone();
                        assert!(!$ty::batch_inv(&mut v3, &mut s));
                        assert_eq!(v3, before);
                    }
                }
            }
            let mut e: [$ty; 0] = [];
            let mut s: [$ty; 0] = [];
            assert!($ty::batch_inv(&mut e, &mut s));
            assert!($ty::batch_inv_into(&e, &mut s));
            assert_eq!($ty::dot_product(&e, &e), $ty::ZERO);
            assert_eq!($ty::eval_poly(&e, $ty::ONE), $ty::ZERO);
        }};
    }
    field!(M31, P, m);
    field!(BabyBear, BB_P, bb);
    field!(KoalaBear, KB_P, kb);
    for n in [0usize, 31, 32, 33, 1_048_575, 1_048_576, 1_048_577, 2_097_200] {
        let a = vec![m(P - 1); n];
        let want = (P as u64 - (n as u64 % P as u64)) % P as u64;
        assert_eq!(M31::sum(&a).get() as u64, want);
    }
}

#[test]
fn sound_quartic_extensions_at_maximal_coordinates() {
    let p = BB_P - 1;
    let e = BabyBearExt4::new(bb(p), bb(p), bb(p), bb(p));
    let i = e.try_inv().unwrap();
    assert_eq!(e.mul(i), BabyBearExt4::ONE);
    assert_eq!(e.square(), e.mul(e));
    for n in [1usize, 2, 3, 4, 5, 64, 255, 256, 257] {
        let v = vec![e; n];
        let base = vec![bb(p); n];
        assert_eq!(BabyBearExt4::dot_product(&v, &v), e.mul(e).mul_base(bb(n as u32)));
        assert_eq!(BabyBearExt4::dot_base(&v, &base), e.mul_base(bb(p)).mul_base(bb(n as u32)));
        let mut w = v.clone();
        let mut s = vec![BabyBearExt4::ZERO; n];
        assert!(BabyBearExt4::batch_inv(&mut w, &mut s));
        assert!(w.iter().all(|x| *x == i));
    }
    let p = KB_P - 1;
    let e = KoalaBearExt4::new(kb(p), kb(p), kb(p), kb(p));
    let i = e.try_inv().unwrap();
    assert_eq!(e.mul(i), KoalaBearExt4::ONE);
    assert_eq!(e.square(), e.mul(e));
    for n in [1usize, 2, 3, 4, 5, 64, 255, 256, 257] {
        let v = vec![e; n];
        let base = vec![kb(p); n];
        assert_eq!(KoalaBearExt4::dot_product(&v, &v), e.mul(e).mul_base(kb(n as u32)));
        assert_eq!(KoalaBearExt4::dot_base(&v, &base), e.mul_base(kb(p)).mul_base(kb(n as u32)));
        let mut w = v.clone();
        let mut s = vec![KoalaBearExt4::ZERO; n];
        assert!(KoalaBearExt4::batch_inv(&mut w, &mut s));
        assert!(w.iter().all(|x| *x == i));
    }
    let q = Qm31::new(m(P - 1), m(P - 1), m(P - 1), m(P - 1));
    assert_eq!(q.mul(q.try_inv().unwrap()), Qm31::ONE);
    assert_eq!(q.square(), q.mul(q));
    assert!(Qm31::ZERO.try_inv().is_none());
}

fn divmod_limbs(u: &mut [u32; 8], p: u64) -> u64 {
    let mut rem = 0u64;
    for k in (0..8).rev() {
        let cur = (rem << 32) | u[k] as u64;
        u[k] = (cur / p) as u32;
        rem = cur % p;
    }
    rem
}

fn ref_digits(block: &[u8; 32], p: u64) -> [u64; 9] {
    let mut u: [u32; 8] =
        core::array::from_fn(|i| u32::from_le_bytes(block[4 * i..4 * i + 4].try_into().unwrap()));
    core::array::from_fn(|_| divmod_limbs(&mut u, p))
}

fn ref_gamma(block: &[u8; 32], p: u64) -> [u32; 5] {
    let d = ref_digits(block, p);
    let mut s = [0u64; 6];
    let mut carry = 0u64;
    for i in 0..5 {
        let t = d[i] + if i < 4 { d[5 + i] } else { 0 } + carry;
        s[i] = t % p;
        carry = t / p;
    }
    s[5] = carry;
    let is_all_max = |s: &[u64; 6]| s[5] == 0 && s[..5].iter().all(|&x| x == p - 1);
    let mut v = s;
    if v[5] == 1 {
        v[5] = 0;
        let mut c = 1u64;
        for x in v.iter_mut().take(5) {
            let t = *x + c;
            *x = t % p;
            c = t / p;
        }
        assert_eq!(c, 0);
    }
    if is_all_max(&v) {
        v = [0; 6];
    }
    let mut c = 1u64;
    for x in v.iter_mut().take(5) {
        let t = *x + c;
        *x = t % p;
        c = t / p;
    }
    assert_eq!(c, 0);
    core::array::from_fn(|i| v[i] as u32)
}

#[test]
fn sound_m31_quintic_samplers_match_long_division() {
    let p = P as u64;
    let mut r = Rng(0xabc);
    let mut blocks: Vec<[u8; 32]> = vec![[0u8; 32], [0xff; 32]];
    let from_digits = |d: [u64; 9]| -> [u8; 32] {
        let mut acc = [0u64; 9];
        for &digit in d.iter().rev() {
            let mut carry = digit;
            for limb in acc.iter_mut() {
                let t = *limb * p + carry;
                *limb = t & 0xffff_ffff;
                carry = t >> 32;
            }
        }
        assert_eq!(acc[8], 0);
        let mut b = [0u8; 32];
        for i in 0..8 {
            b[4 * i..4 * i + 4].copy_from_slice(&(acc[i] as u32).to_le_bytes());
        }
        b
    };
    let pm = p - 1;
    blocks.push(from_digits([pm, pm, pm, pm, pm, 0, 0, 0, 0]));
    blocks.push(from_digits([0, 0, 0, 0, 0, 1, 0, 0, 0]));
    blocks.push(from_digits([pm - 1, pm, pm, pm, pm, 0, 0, 0, 0]));
    blocks.push(from_digits([pm - 1, pm, pm, pm, pm, 1, 0, 0, 0]));
    blocks.push(from_digits([pm, pm, pm, pm, pm, pm, pm, pm, 0]));
    blocks.push(from_digits([pm, pm, pm, pm, pm, pm, pm, pm, 255]));
    blocks.push(from_digits([0, 0, 0, 0, pm, pm, pm, pm, 255]));
    blocks.push(from_digits([pm, 0, 0, 0, pm, 0, pm, pm, 1]));
    for _ in 0..20_000 {
        let mut b = [0u8; 32];
        for c in b.chunks_exact_mut(8) {
            c.copy_from_slice(&r.next().to_le_bytes());
        }
        for c in b.chunks_exact_mut(4) {
            match r.next() % 6 {
                0 => c.copy_from_slice(&[0xff; 4]),
                1 => c.copy_from_slice(&[0; 4]),
                _ => {}
            }
        }
        blocks.push(b);
    }
    for b in &blocks {
        let d = ref_digits(b, p);
        let ord = quintic::ordinary_sample_f(b);
        assert_eq!(ord.to_limbs().map(|x| x as u64), [d[0], d[1], d[2], d[3], d[4]]);
        let gam = quintic::gamma_sample_f(b);
        assert_eq!(gam.to_limbs(), ref_gamma(b, p));
        assert_ne!(gam, Quintic::ZERO);
        assert!(gam.to_limbs().iter().all(|&l| l < P));
    }
}

#[test]
fn sound_merkle_verify_path_index_and_depth_checks() {
    use poseidon2::merkle;
    let leaves: Vec<poseidon2::Digest> = (0..8u32)
        .map(|i| merkle::leaf(merkle::LEAF_DOMAIN, &[m(i), m(i + 100)]))
        .collect();
    let l1: Vec<_> = leaves.chunks(2).map(|c| merkle::node(&c[0], &c[1])).collect();
    let l2: Vec<_> = l1.chunks(2).map(|c| merkle::node(&c[0], &c[1])).collect();
    let root = merkle::node(&l2[0], &l2[1]);
    for idx in 0..8usize {
        let path = [leaves[idx ^ 1], l1[(idx >> 1) ^ 1], l2[(idx >> 2) ^ 1]];
        assert!(merkle::verify_path(&root, &leaves[idx], idx as u64, &path, 3));
        assert!(!merkle::verify_path(&root, &leaves[idx], idx as u64 + 8, &path, 3));
        assert!(!merkle::verify_path(&root, &leaves[idx], idx as u64 | (1 << 63), &path, 3));
        assert_eq!(merkle::root_from_path(&leaves[idx], idx as u64 + 8, &path), root);
        assert!(!merkle::verify_path(&root, &leaves[idx], idx as u64, &path, 2));
        assert!(!merkle::verify_path(&root, &leaves[idx], idx as u64, &path[..2], 3));
        assert!(!merkle::verify_path(&root, &leaves[idx], idx as u64, &path, 4));
        assert!(!merkle::verify_path(&root, &l1[idx >> 1], (idx >> 1) as u64, &path[1..], 3));
        assert!(!merkle::verify_path(&root, &leaves[idx], (idx ^ 1) as u64, &path, 3));
    }
    assert!(merkle::verify_path(&leaves[0], &leaves[0], 0, &[], 0));
    assert!(!merkle::verify_path(&leaves[0], &leaves[0], 1, &[], 0));
    let long = vec![leaves[1]; 70];
    let r = merkle::root_from_path(&leaves[0], u64::MAX, &long);
    assert!(merkle::verify_path(&r, &leaves[0], u64::MAX, &long, 70));
}

fn nq_mul(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    let p = P as u128;
    let mut c = [0u128; 9];
    for i in 0..5 {
        for j in 0..5 {
            c[i + j] += a[i] as u128 * b[j] as u128;
        }
    }
    for k in (5..9).rev() {
        let h = c[k] % p;
        c[k - 4] += h;
        c[k - 5] += 6 * h;
    }
    core::array::from_fn(|i| (c[i] % p) as u32)
}
fn nq_add(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    core::array::from_fn(|i| ((a[i] as u64 + b[i] as u64) % P as u64) as u32)
}
fn nq_sub(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    core::array::from_fn(|i| ((a[i] as u64 + P as u64 - b[i] as u64) % P as u64) as u32)
}
fn nq_scale(a: [u32; 5], s: u32) -> [u32; 5] {
    a.map(|x| (x as u64 * s as u64 % P as u64) as u32)
}
fn nq_pow(a: [u32; 5], mut e: u64) -> [u32; 5] {
    let mut base = a;
    let mut acc = [1, 0, 0, 0, 0];
    while e > 0 {
        if e & 1 == 1 {
            acc = nq_mul(acc, base);
        }
        base = nq_mul(base, base);
        e >>= 1;
    }
    acc
}

#[test]
fn sound_m31_quintic_and_decic_helpers_match_schoolbook() {
    let mut r = Rng(0x51);
    let limb = |r: &mut Rng| -> u32 {
        match r.next() % 8 {
            0 => 0,
            1 => 1,
            2 => P - 1,
            3 => P - 2,
            _ => (r.next() % P as u64) as u32,
        }
    };
    let rand5 = |r: &mut Rng| -> [u32; 5] { core::array::from_fn(|_| limb(r)) };
    let red = |v: [u64; 5]| -> [u32; 5] { v.map(|x| (x % P as u64) as u32) };
    for k in 0..20_000 {
        let (a, b, c, d) = if k == 0 {
            ([P - 1; 5], [P - 1; 5], [P - 1; 5], [P - 1; 5])
        } else {
            (rand5(&mut r), rand5(&mut r), rand5(&mut r), rand5(&mut r))
        };
        let (x, y, z, w) = (q5(a), q5(b), q5(c), q5(d));
        let ab = nq_mul(a, b);
        assert_eq!(red(x.mul_raw(y)), ab);
        assert!(x.mul_raw(y).iter().all(|&l| l < 8 * P as u64));
        assert_eq!(red(x.mul_lazy(y)), ab);
        assert_eq!(x.mul_double(y).to_limbs(), nq_add(ab, ab));
        assert_eq!(x.add(y).to_limbs(), nq_add(a, b));
        assert_eq!(x.sub(y).to_limbs(), nq_sub(a, b));
        assert_eq!(x.neg().to_limbs(), nq_sub([0; 5], a));
        assert_eq!(x.double().to_limbs(), nq_add(a, a));
        assert_eq!(x.pow5().to_limbs(), nq_pow(a, 5));
        let s = limb(&mut r);
        assert_eq!(x.mul_m31(m(s)).to_limbs(), nq_scale(a, s));
        assert_eq!(x.add_m31(s).to_limbs(), nq_add(a, [s, 0, 0, 0, 0]));
        let x1 = nq_mul(b, [0, 1, 0, 0, 0]);
        let x2 = nq_mul(c, [0, 0, 1, 0, 0]);
        let x3 = nq_mul(d, [0, 0, 0, 1, 0]);
        assert_eq!(
            quintic::pack_base4(&[x, y, z, w]).to_limbs(),
            nq_add(nq_add(a, x1), nq_add(x2, x3))
        );
        let cd = nq_mul(c, d);
        assert_eq!(quintic::sum_products2([x, z], [y, w]).to_limbs(), nq_add(ab, cd));
        let aa = nq_mul(a, a);
        assert_eq!(quintic::sum_products3([x, z, x], [y, w, x]).to_limbs(), nq_add(nq_add(ab, cd), aa));
        let bd = nq_mul(b, d);
        assert_eq!(
            quintic::sum_products4([x, z, x, y], [y, w, x, w]).to_limbs(),
            nq_add(nq_add(ab, cd), nq_add(aa, bd))
        );
        let pr = [quintic::Prepared::new(x), quintic::Prepared::new(z), quintic::Prepared::new(x)];
        assert_eq!(
            quintic::sum_products3_prepared(&pr, &[y, w, x]).to_limbs(),
            nq_add(nq_add(ab, cd), aa)
        );
        let g = Decic::new(x, y);
        let h = Decic::new(z, w);
        let lo = nq_sub(nq_mul(a, c), nq_mul(b, d));
        let hi = nq_add(nq_mul(a, d), nq_mul(b, c));
        let gh = g.mul(h);
        assert_eq!((gh.lo().to_limbs(), gh.hi().to_limbs()), (lo, hi));
        let gg = g.square();
        assert_eq!(
            (gg.lo().to_limbs(), gg.hi().to_limbs()),
            (nq_sub(nq_mul(a, a), nq_mul(b, b)), nq_add(ab, ab))
        );
        let ma = g.mul_add(h, g);
        assert_eq!((ma.lo().to_limbs(), ma.hi().to_limbs()), (nq_add(lo, a), nq_add(hi, b)));
        let mf = g.mul_f(z);
        assert_eq!((mf.lo().to_limbs(), mf.hi().to_limbs()), (nq_mul(a, c), nq_mul(b, c)));
        let mfa = g.mul_f_add(z, h);
        assert_eq!((mfa.lo().to_limbs(), mfa.hi().to_limbs()), (nq_add(nq_mul(a, c), c), nq_add(nq_mul(b, c), d)));
        assert_eq!(g.add_f(z).lo().to_limbs(), nq_add(a, c));
        assert_eq!(g.sub_f(z).lo().to_limbs(), nq_sub(a, c));
        assert_eq!(g.mul_m31(m(s)).hi().to_limbs(), nq_scale(b, s));
        if k < 3_000 {
            match g.try_inv() {
                None => assert_eq!(g, Decic::ZERO),
                Some(i) => assert_eq!(g.mul(i), Decic::ONE),
            }
            assert_eq!(quintic::inv_f(x), x.try_inv());
            assert_eq!(quintic::frob_apply(x, &quintic::FROB1).to_limbs(), nq_pow(a, P as u64));
            assert_eq!(
                quintic::frob_apply(x, &quintic::FROB2),
                quintic::frob_apply(quintic::frob_apply(x, &quintic::FROB1), &quintic::FROB1)
            );
            let e = r.next() >> (r.next() % 64);
            assert_eq!(x.pow(e).to_limbs(), nq_pow(a, e));
            let in_base = a[1] | a[2] | a[3] | a[4] == 0;
            match quintic::circle_point_from_param_f(x) {
                None => assert!(in_base),
                Some(pt) => {
                    assert!(!in_base);
                    assert_eq!(pt.x().square().add(pt.y().square()), Quintic::ONE);
                    assert_eq!(
                        quintic::double_x_f(pt.x()),
                        pt.x().square().sub(pt.y().square())
                    );
                }
            }
        }
    }
    for n in 0..40usize {
        let xs: Vec<[u32; 5]> = (0..n).map(|i| if i % 3 == 0 { [P - 1; 5] } else { rand5(&mut r) }).collect();
        let ys: Vec<[u32; 5]> = (0..n).map(|i| if i % 3 == 0 { [P - 1; 5] } else { rand5(&mut r) }).collect();
        let ws: Vec<u32> = (0..n).map(|i| if i % 2 == 0 { P - 1 } else { limb(&mut r) }).collect();
        let mut dd = quintic::DenseDot::new();
        let mut sd = quintic::ScalarDot::new();
        let mut gf = solmath_fields::decic::DenseDotGF::new();
        let mut want_dd = [0u32; 5];
        let mut want_sd = [0u32; 5];
        for i in 0..n {
            dd.push(q5(xs[i]), q5(ys[i]));
            sd.push(q5(xs[i]), m(ws[i]));
            gf.push(Decic::new(q5(xs[i]), q5(ys[i])), q5(ys[i]));
            want_dd = nq_add(want_dd, nq_mul(xs[i], ys[i]));
            want_sd = nq_add(want_sd, nq_scale(xs[i], ws[i]));
        }
        assert_eq!(dd.finish().to_limbs(), want_dd);
        assert_eq!(sd.finish().to_limbs(), want_sd);
        let gfv = gf.finish();
        assert_eq!(gfv.lo().to_limbs(), want_dd);
        let xq: Vec<Quintic> = xs.iter().map(|&v| q5(v)).collect();
        let wm: Vec<M31> = ws.iter().map(|&v| m(v)).collect();
        assert_eq!(quintic::m31_dot(&xq, &wm).to_limbs(), want_sd);
    }
    let mx = q5([P - 1; 5]);
    let mut dd = quintic::DenseDot::new();
    for _ in 0..4096 {
        dd.push(mx, mx);
    }
    assert_eq!(dd.finish().to_limbs(), nq_scale(nq_mul([P - 1; 5], [P - 1; 5]), 4096));
    let b0 = [0xa5u8; 32];
    let b1 = [0x3cu8; 32];
    let o = solmath_fields::decic::ordinary_sample_g(&b0, &b1);
    assert_eq!((o.lo(), o.hi()), (quintic::ordinary_sample_f(&b0), quintic::ordinary_sample_f(&b1)));
    let g = solmath_fields::decic::gamma_sample_g(&b0, &b1);
    assert_eq!((g.lo(), g.hi()), (quintic::gamma_sample_f(&b0), quintic::ordinary_sample_f(&b1)));
}

#[test]
fn sound_batch_inv_failure_contract_on_all_twelve_types() {
    macro_rules! contract {
        ($ty:ty, $gen:expr, $extra:expr) => {{
            let make = $gen;
            for n in [1usize, 2, 3, 4, 5, 8, 63, 64, 65, 66, 129] {
                let vals: Vec<$ty> = (0..n).map(|i| make(i as u32 + 1)).collect();
                let mut scratch = vec![<$ty>::ZERO; n];
                let mut inv = vals.clone();
                assert!(<$ty>::batch_inv(&mut inv, &mut scratch));
                for i in 0..n {
                    assert_eq!(vals[i].mul(inv[i]), <$ty>::ONE);
                    assert_eq!(Some(inv[i]), vals[i].try_inv());
                }
                let mut out = vec![<$ty>::ZERO; n];
                assert!(<$ty>::batch_inv_into(&vals, &mut out));
                assert_eq!(out, inv);
                // Longer scratch is accepted by `batch_inv`.
                let mut inv_long = vals.clone();
                let mut scratch_long = vec![<$ty>::ZERO; n + 3];
                assert!(<$ty>::batch_inv(&mut inv_long, &mut scratch_long));
                assert_eq!(inv_long, inv);
                for z in [0, n / 2, n - 1] {
                    let mut v = vals.clone();
                    v[z] = <$ty>::ZERO;
                    let before = v.clone();
                    assert!(!<$ty>::batch_inv(&mut v, &mut scratch));
                    assert_eq!(v, before);
                    assert!(!<$ty>::batch_inv_into(&before, &mut out));
                    $extra(&before, &mut scratch);
                }
                let mut v = vals.clone();
                assert!(!<$ty>::batch_inv(&mut v, &mut scratch[..n - 1]));
                assert_eq!(v, vals);
                let mut short = vec![<$ty>::ZERO; n - 1];
                assert!(!<$ty>::batch_inv_into(&vals, &mut short));
                let mut long = vec![<$ty>::ZERO; n + 1];
                assert!(!<$ty>::batch_inv_into(&vals, &mut long));
                assert!(long.iter().all(|x| *x == <$ty>::ZERO));
            }
            let mut e: [$ty; 0] = [];
            let mut s: [$ty; 0] = [];
            assert!(<$ty>::batch_inv(&mut e, &mut s));
            assert!(<$ty>::batch_inv_into(&e, &mut s));
        }};
    }
    fn none<T>(_: &[T], _: &mut [T]) {}
    contract!(M31, |i: u32| m(i * 7919 % P), none);
    contract!(BabyBear, |i: u32| bb(i * 7919 % BB_P), none);
    contract!(KoalaBear, |i: u32| kb(i * 7919 % KB_P), none);
    contract!(
        BabyBearExt4,
        |i: u32| BabyBearExt4::new(bb(i), bb(BB_P - i), bb(i * i), bb(0)),
        none
    );
    contract!(
        KoalaBearExt4,
        |i: u32| KoalaBearExt4::new(kb(i), kb(KB_P - i), kb(i * i), kb(0)),
        none
    );
    contract!(BabyBearExt5, |i: u32| bb5([i, BB_P - i, 0, i * 3, 1]), none);
    contract!(KoalaBearExt5, |i: u32| kb5([i, KB_P - i, 0, i * 3, 1]), none);
    contract!(
        BabyBearExt10,
        |i: u32| BabyBearExt10::new(bb5([i, 0, 0, 0, 0]), bb5([0, i, BB_P - 1, 0, 0])),
        none
    );
    contract!(
        KoalaBearExt10,
        |i: u32| KoalaBearExt10::new(kb5([i, 0, 0, 0, 0]), kb5([0, i, KB_P - 1, 0, 0])),
        none
    );
    contract!(Goldilocks, |i: u32| gl(GL_P - i as u64), |v: &[Goldilocks], s: &mut [Goldilocks]| {
        let mut w = v.to_vec();
        assert!(!Goldilocks::batch_inv_vartime(&mut w, s));
        assert_eq!(w, v);
    });
    contract!(
        GoldilocksExt2,
        |i: u32| GoldilocksExt2::new(gl(i as u64), gl(GL_P - i as u64)),
        |v: &[GoldilocksExt2], s: &mut [GoldilocksExt2]| {
            let mut w = v.to_vec();
            assert!(!GoldilocksExt2::batch_inv_vartime(&mut w, s));
            assert_eq!(w, v);
        }
    );
    contract!(
        GoldilocksExt5,
        |i: u32| GoldilocksExt5::new(gl(i as u64), gl(0), gl(GL_P - 1), gl(i as u64), gl(1)),
        |v: &[GoldilocksExt5], s: &mut [GoldilocksExt5]| {
            let mut w = v.to_vec();
            assert!(!GoldilocksExt5::batch_inv_vartime(&mut w, s));
            assert_eq!(w, v);
        }
    );
    let vals: Vec<Goldilocks> = (1..200u64).map(|i| gl(GL_P - i * i)).collect();
    let mut a = vals.clone();
    let mut b = vals.clone();
    let mut s = vec![Goldilocks::ZERO; vals.len()];
    assert!(Goldilocks::batch_inv(&mut a, &mut s));
    assert!(Goldilocks::batch_inv_vartime(&mut b, &mut s));
    assert_eq!(a, b);
}
