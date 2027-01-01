//! Differential and algebraic-axiom tests for BabyBear and KoalaBear degree-5
//! and degree-10 extensions.
//!
//! - `baby_bear::quintic` is differential-tested against Plonky3 0.8.0
//!   `BinomialExtensionField<p3_baby_bear::BabyBear, 5>`.
//! - `koala_bear::quintic` is differential-tested against Plonky3 0.8.0
//!   `QuinticTrinomialExtensionField<p3_koala_bear::KoalaBear>`.
//! - `baby_bear::decic` (`Y^2 - 11`) and `koala_bear::decic` (`Y^2 - 3`) are
//!   differential-tested against independent `u128` schoolbook arithmetic.
#![cfg(all(feature = "baby-bear", feature = "koala-bear"))]

use p3_baby_bear::BabyBear as P3BabyBear;
use p3_field::extension::{BinomialExtensionField, HasFrobenius, QuinticTrinomialExtensionField};
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::KoalaBear as P3KoalaBear;
use solmath_fields::baby_bear::{
    decic as bb_decic, quintic as bb_quintic, BabyBear, BabyBearExt10, BabyBearExt5, P as BB_P,
};
use solmath_fields::koala_bear::{
    decic as kb_decic, quintic as kb_quintic, KoalaBear, KoalaBearExt10, KoalaBearExt5, P as KB_P,
};

const N: usize = 100_000;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn limb_mod(&mut self, p: u32) -> u32 {
        match self.next() % 8 {
            0 => 0,
            1 => 1,
            2 => p - 1,
            3 => p - 2,
            _ => (self.next() % p as u64) as u32,
        }
    }
    fn limbs_mod<const K: usize>(&mut self, p: u32) -> [u32; K] {
        core::array::from_fn(|_| self.limb_mod(p))
    }
    fn block32(&mut self) -> [u8; 32] {
        let mut b = [0u8; 32];
        for chunk in b.chunks_exact_mut(8) {
            chunk.copy_from_slice(&self.next().to_le_bytes());
        }
        b
    }
}

fn p3_bb5(limbs: [u32; 5]) -> BinomialExtensionField<P3BabyBear, 5> {
    BinomialExtensionField::from_basis_coefficients_fn(|i| P3BabyBear::from_u32(limbs[i]))
}

fn p3_bb5_limbs(x: BinomialExtensionField<P3BabyBear, 5>) -> [u32; 5] {
    let s: &[P3BabyBear] = x.as_basis_coefficients_slice();
    core::array::from_fn(|i| s[i].as_canonical_u32())
}

fn p3_kb5(limbs: [u32; 5]) -> QuinticTrinomialExtensionField<P3KoalaBear> {
    QuinticTrinomialExtensionField::from_basis_coefficients_fn(|i| P3KoalaBear::from_u32(limbs[i]))
}

fn p3_kb5_limbs(x: QuinticTrinomialExtensionField<P3KoalaBear>) -> [u32; 5] {
    let s: &[P3KoalaBear] = x.as_basis_coefficients_slice();
    core::array::from_fn(|i| s[i].as_canonical_u32())
}

/// Independent big-integer (256-bit) base-`p` digits for sampler reference.
fn ref_base_p_ordinary(block: &[u8; 32], p: u64) -> [u32; 5] {
    let mut u = [0u64; 8];
    for i in 0..8 {
        u[i] = u32::from_le_bytes([
            block[4 * i],
            block[4 * i + 1],
            block[4 * i + 2],
            block[4 * i + 3],
        ]) as u64;
    }
    let mut out = [0u32; 5];
    for d in &mut out {
        let mut rem = 0u128;
        for k in (0..8).rev() {
            let cur = (rem << 32) + u[k] as u128;
            u[k] = (cur / p as u128) as u64;
            rem = cur % p as u128;
        }
        *d = rem as u32;
    }
    out
}

fn ref_base_p_gamma(block: &[u8; 32], p: u64) -> [u32; 5] {
    // Exact 9-digit base-p decomposition N = lo + hi * p^5, then (lo + hi) mod (p^5 - 1) + 1.
    let mut u = [0u64; 8];
    for i in 0..8 {
        u[i] = u32::from_le_bytes([
            block[4 * i],
            block[4 * i + 1],
            block[4 * i + 2],
            block[4 * i + 3],
        ]) as u64;
    }
    let mut digits = [0u64; 9];
    for d in &mut digits[..8] {
        let mut rem = 0u128;
        for k in (0..8).rev() {
            let cur = (rem << 32) + u[k] as u128;
            u[k] = (cur / p as u128) as u64;
            rem = cur % p as u128;
        }
        *d = rem as u64;
    }
    digits[8] = u[0];
    assert!(u[1..].iter().all(|&x| x == 0));
    let mut sum = [0u64; 5];
    let mut carry = 1u64;
    for i in 0..5 {
        let hi = if i < 4 { digits[5 + i] } else { 0 };
        let s = digits[i] + hi + carry;
        sum[i] = s % p;
        carry = s / p;
    }
    while carry > 0 {
        for slot in &mut sum {
            let s = *slot + carry;
            *slot = s % p;
            carry = s / p;
            if carry == 0 {
                break;
            }
        }
    }
    core::array::from_fn(|i| sum[i] as u32)
}

/// Independent schoolbook degree-5 multiplication in u128.
fn naive_bb5_mul(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    let p = BB_P as u128;
    let mut c = [0u128; 9];
    for i in 0..5 {
        for j in 0..5 {
            c[i + j] += a[i] as u128 * b[j] as u128;
        }
    }
    [
        ((c[0] + 2 * c[5]) % p) as u32,
        ((c[1] + 2 * c[6]) % p) as u32,
        ((c[2] + 2 * c[7]) % p) as u32,
        ((c[3] + 2 * c[8]) % p) as u32,
        (c[4] % p) as u32,
    ]
}

fn naive_kb5_mul(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    let p = KB_P as u128;
    let mut c = [0u128; 9];
    for i in 0..5 {
        for j in 0..5 {
            c[i + j] += a[i] as u128 * b[j] as u128;
        }
    }
    for k in (5..9).rev() {
        let h = c[k] % p;
        c[k - 5] += h;
        c[k - 3] = (c[k - 3] + p - h) % p;
    }
    core::array::from_fn(|i| (c[i] % p) as u32)
}

fn naive_ext5_add(a: [u32; 5], b: [u32; 5], p: u32) -> [u32; 5] {
    core::array::from_fn(|i| ((a[i] as u64 + b[i] as u64) % p as u64) as u32)
}

fn naive_ext5_sub(a: [u32; 5], b: [u32; 5], p: u32) -> [u32; 5] {
    core::array::from_fn(|i| ((a[i] as u64 + p as u64 - b[i] as u64) % p as u64) as u32)
}

fn naive_decic_mul(
    a: ([u32; 5], [u32; 5]),
    b: ([u32; 5], [u32; 5]),
    p: u32,
    w: u64,
    mul5: fn([u32; 5], [u32; 5]) -> [u32; 5],
) -> ([u32; 5], [u32; 5]) {
    let lo_lo = mul5(a.0, b.0);
    let hi_hi = mul5(a.1, b.1);
    let lo_hi = mul5(a.0, b.1);
    let hi_lo = mul5(a.1, b.0);
    let w_hi_hi: [u32; 5] = core::array::from_fn(|i| ((w * hi_hi[i] as u64) % p as u64) as u32);
    let lo = naive_ext5_add(lo_lo, w_hi_hi, p);
    let hi = naive_ext5_add(lo_hi, hi_lo, p);
    (lo, hi)
}

#[test]
fn baby_bear_quintic_differential_and_axioms() {
    let mut rng = Rng(0xbb05_2027_0101_0001);

    // Edge cases: ZERO, ONE, X, non-canonical limbs, bad byte lengths
    assert_eq!(BabyBearExt5::ZERO.try_inv(), None);
    assert_eq!(bb_quintic::inv_f(BabyBearExt5::ZERO), None);
    assert_eq!(BabyBearExt5::ONE.try_inv(), Some(BabyBearExt5::ONE));
    assert_eq!(
        BabyBearExt5::X.pow5(),
        BabyBearExt5::from_base(BabyBear::reduce(2))
    );
    assert_eq!(BabyBearExt5::from_limbs([BB_P, 0, 0, 0, 0]), None);
    assert_eq!(BabyBearExt5::from_limbs([0, 0, 0, 0, BB_P]), None);
    assert_eq!(BabyBearExt5::from_le_bytes(&[0u8; 19]), None);
    assert_eq!(BabyBearExt5::from_le_bytes(&[0u8; 21]), None);

    for _ in 0..N {
        let a_l = rng.limbs_mod::<5>(BB_P);
        let b_l = rng.limbs_mod::<5>(BB_P);
        let c_l = rng.limbs_mod::<5>(BB_P);
        let s_u = rng.limb_mod(BB_P);

        let a = BabyBearExt5::from_limbs(a_l).unwrap();
        let b = BabyBearExt5::from_limbs(b_l).unwrap();
        let c = BabyBearExt5::from_limbs(c_l).unwrap();
        let s = BabyBear::new(s_u).unwrap();

        let pa = p3_bb5(a_l);
        let pb = p3_bb5(b_l);
        let pc = p3_bb5(c_l);
        let ps = P3BabyBear::from_u32(s_u);

        // Basic arithmetic vs Plonky3 0.8.0
        assert_eq!(a.add(b).to_limbs(), p3_bb5_limbs(pa + pb));
        assert_eq!(a.sub(b).to_limbs(), p3_bb5_limbs(pa - pb));
        assert_eq!(a.neg().to_limbs(), p3_bb5_limbs(-pa));
        assert_eq!(a.double().to_limbs(), p3_bb5_limbs(pa.double()));
        assert_eq!(a.mul(b).to_limbs(), p3_bb5_limbs(pa * pb));
        assert_eq!(a.square().to_limbs(), p3_bb5_limbs(pa.square()));
        assert_eq!(a.mul_base(s).to_limbs(), p3_bb5_limbs(pa * ps));
        assert_eq!(a.add_base(s_u).to_limbs(), p3_bb5_limbs(pa + ps));
        assert_eq!(a.mul_add(b, c).to_limbs(), p3_bb5_limbs(pa * pb + pc));
        assert_eq!(a.mul_double(b).to_limbs(), p3_bb5_limbs((pa * pb).double()));
        assert_eq!(a.pow5().to_limbs(), p3_bb5_limbs(pa.exp_u64(5)));

        // Delayed-reduction helpers
        let raw = a.mul_raw(b);
        assert!(raw.iter().all(|&l| l < 3 * bb_quintic::P_U64));
        assert_eq!(raw.map(bb_quintic::red_u64), a.mul(b).to_limbs());

        let lazy = a.mul_lazy(b);
        assert_eq!(lazy.map(bb_quintic::red1), a.mul(b).to_limbs());

        // Prepared
        let prep = bb_quintic::Prepared::new(b);
        assert_eq!(prep.mul(a), a.mul(b));
        assert_eq!(prep.mul_add(a, c), a.mul_add(b, c));

        // Frobenius vs Plonky3 + order 5 + norm in base field
        let f1 = a.frobenius();
        let f2 = a.frobenius2();
        assert_eq!(f1.to_limbs(), p3_bb5_limbs(pa.frobenius()));
        assert_eq!(f2.to_limbs(), p3_bb5_limbs(pa.repeated_frobenius(2)));
        assert_eq!(bb_quintic::frob_apply(a, &bb_quintic::FROB1), f1);
        assert_eq!(bb_quintic::frob_apply(a, &bb_quintic::FROB2), f2);
        assert_eq!(f1.frobenius(), f2);
        assert_eq!(f2.frobenius2().frobenius(), a);

        // Norm lies in base field
        let f3 = f1.frobenius2();
        let f4 = f2.frobenius2();
        let norm = a.mul(f1).mul(f2).mul(f3).mul(f4);
        assert_eq!(&norm.to_limbs()[1..], &[0, 0, 0, 0]);

        // Inverse vs Plonky3 + field axiom
        match a.try_inv() {
            None => {
                assert_eq!(a, BabyBearExt5::ZERO);
                assert_eq!(pa.try_inverse(), None);
            }
            Some(inv) => {
                assert!(inv.to_limbs().iter().all(|&l| l < BB_P));
                assert_eq!(inv.to_limbs(), p3_bb5_limbs(pa.try_inverse().unwrap()));
                assert_eq!(a.mul(inv), BabyBearExt5::ONE);
            }
        }

        // Bytes roundtrip
        let bytes = a.to_le_bytes();
        assert_eq!(BabyBearExt5::from_le_bytes(&bytes), Some(a));
    }

    // Pow, pack_base4, DenseDot, ScalarDot, sum_products, dot_base, dot_product, batch_inv, eval_poly, samplers
    for _ in 0..2_000 {
        let a = BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap();
        let exp = rng.next() & 0xffff;
        assert_eq!(
            a.pow(exp).to_limbs(),
            p3_bb5_limbs(p3_bb5(a.to_limbs()).exp_u64(exp))
        );

        let xs: [BabyBearExt5; 4] =
            core::array::from_fn(|_| BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap());
        let ys: [BabyBearExt5; 4] =
            core::array::from_fn(|_| BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap());
        let packed = bb_quintic::pack_base4(&xs);
        let x2 = BabyBearExt5::X.square();
        let x3 = x2.mul(BabyBearExt5::X);
        let expected_pack = xs[0]
            .add(xs[1].mul(BabyBearExt5::X))
            .add(xs[2].mul(x2))
            .add(xs[3].mul(x3));
        assert_eq!(packed, expected_pack);

        assert_eq!(
            bb_quintic::sum_products2([xs[0], xs[1]], [ys[0], ys[1]]),
            xs[0].mul(ys[0]).add(xs[1].mul(ys[1]))
        );
        assert_eq!(
            bb_quintic::sum_products3([xs[0], xs[1], xs[2]], [ys[0], ys[1], ys[2]]),
            xs[0].mul(ys[0]).add(xs[1].mul(ys[1])).add(xs[2].mul(ys[2]))
        );
        let preps = [
            bb_quintic::Prepared::new(xs[0]),
            bb_quintic::Prepared::new(xs[1]),
            bb_quintic::Prepared::new(xs[2]),
        ];
        assert_eq!(
            bb_quintic::sum_products3_prepared(&preps, &[ys[0], ys[1], ys[2]]),
            bb_quintic::sum_products3([xs[0], xs[1], xs[2]], [ys[0], ys[1], ys[2]])
        );
        assert_eq!(
            bb_quintic::sum_products4(xs, ys),
            xs[0]
                .mul(ys[0])
                .add(xs[1].mul(ys[1]))
                .add(xs[2].mul(ys[2]))
                .add(xs[3].mul(ys[3]))
        );

        let block = rng.block32();
        let ord = bb_quintic::ordinary_sample_f(&block);
        assert_eq!(ord.to_limbs(), ref_base_p_ordinary(&block, BB_P as u64));
        let gam = bb_quintic::gamma_sample_f(&block);
        assert_ne!(gam, BabyBearExt5::ZERO);
        assert_eq!(gam.to_limbs(), ref_base_p_gamma(&block, BB_P as u64));
    }

    // Slice routines across varied lengths
    for len in [0usize, 1, 2, 3, 4, 5, 7, 8, 17, 64] {
        let a: Vec<BabyBearExt5> = (0..len)
            .map(|_| BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap())
            .collect();
        let b: Vec<BabyBearExt5> = (0..len)
            .map(|_| BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap())
            .collect();
        let s: Vec<BabyBear> = (0..len)
            .map(|_| BabyBear::new(rng.limb_mod(BB_P)).unwrap())
            .collect();

        // dot_base / base_dot / ScalarDot
        let mut expected_base = BabyBearExt5::ZERO;
        let mut sdot = bb_quintic::ScalarDot::new();
        for i in 0..len {
            expected_base = expected_base.add(a[i].mul_base(s[i]));
            sdot.push(a[i], s[i]);
        }
        assert_eq!(BabyBearExt5::dot_base(&a, &s), expected_base);
        assert_eq!(bb_quintic::base_dot(&a, &s), expected_base);
        assert_eq!(sdot.finish(), expected_base);

        // dot_product / DenseDot
        let mut expected_dot = BabyBearExt5::ZERO;
        let mut ddot = bb_quintic::DenseDot::new();
        for i in 0..len {
            expected_dot = expected_dot.add(a[i].mul(b[i]));
            ddot.push(a[i], b[i]);
        }
        assert_eq!(BabyBearExt5::dot_product(&a, &b), expected_dot);
        assert_eq!(ddot.finish(), expected_dot);

        // eval_poly
        let x = BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap();
        let mut expected_poly = BabyBearExt5::ZERO;
        for &c in a.iter().rev() {
            expected_poly = expected_poly.mul(x).add(c);
        }
        assert_eq!(BabyBearExt5::eval_poly(&a, x), expected_poly);

        // batch_inv (nonzero)
        let orig: Vec<BabyBearExt5> = (0..len)
            .map(|_| {
                let mut v = BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap();
                if v == BabyBearExt5::ZERO {
                    v = BabyBearExt5::ONE;
                }
                v
            })
            .collect();
        let mut vals = orig.clone();
        let mut scratch = vec![BabyBearExt5::ZERO; len];
        assert!(BabyBearExt5::batch_inv(&mut vals, &mut scratch));
        for i in 0..len {
            assert_eq!(orig[i].mul(vals[i]), BabyBearExt5::ONE);
        }
        // Short scratch rejected, vals unchanged
        if len > 0 {
            let mut vals2 = orig.clone();
            let mut short = vec![BabyBearExt5::ZERO; len - 1];
            assert!(!BabyBearExt5::batch_inv(&mut vals2, &mut short));
            assert_eq!(vals2, orig);
            // Zero entry rejected, vals unchanged
            let mut vals3 = orig.clone();
            vals3[len / 2] = BabyBearExt5::ZERO;
            let snap = vals3.clone();
            assert!(!BabyBearExt5::batch_inv(&mut vals3, &mut scratch));
            assert_eq!(vals3, snap);
        }
    }
}

#[test]
fn koala_bear_quintic_differential_and_axioms() {
    let mut rng = Rng(0xab05_2027_0101_0002);

    assert_eq!(KoalaBearExt5::ZERO.try_inv(), None);
    assert_eq!(kb_quintic::inv_f(KoalaBearExt5::ZERO), None);
    assert_eq!(KoalaBearExt5::ONE.try_inv(), Some(KoalaBearExt5::ONE));
    // X^5 + X^2 - 1 = 0 => X^5 = 1 - X^2
    assert_eq!(
        KoalaBearExt5::X.pow5(),
        KoalaBearExt5::ONE.sub(KoalaBearExt5::X.square())
    );
    assert_eq!(KoalaBearExt5::from_limbs([KB_P, 0, 0, 0, 0]), None);
    assert_eq!(KoalaBearExt5::from_le_bytes(&[0u8; 19]), None);

    for _ in 0..N {
        let a_l = rng.limbs_mod::<5>(KB_P);
        let b_l = rng.limbs_mod::<5>(KB_P);
        let c_l = rng.limbs_mod::<5>(KB_P);
        let s_u = rng.limb_mod(KB_P);

        let a = KoalaBearExt5::from_limbs(a_l).unwrap();
        let b = KoalaBearExt5::from_limbs(b_l).unwrap();
        let c = KoalaBearExt5::from_limbs(c_l).unwrap();
        let s = KoalaBear::new(s_u).unwrap();

        let pa = p3_kb5(a_l);
        let pb = p3_kb5(b_l);
        let pc = p3_kb5(c_l);
        let ps = P3KoalaBear::from_u32(s_u);

        // Basic arithmetic vs Plonky3 0.8.0
        assert_eq!(a.add(b).to_limbs(), p3_kb5_limbs(pa + pb));
        assert_eq!(a.sub(b).to_limbs(), p3_kb5_limbs(pa - pb));
        assert_eq!(a.neg().to_limbs(), p3_kb5_limbs(-pa));
        assert_eq!(a.double().to_limbs(), p3_kb5_limbs(pa.double()));
        assert_eq!(a.mul(b).to_limbs(), p3_kb5_limbs(pa * pb));
        assert_eq!(a.square().to_limbs(), p3_kb5_limbs(pa.square()));
        assert_eq!(a.mul_base(s).to_limbs(), p3_kb5_limbs(pa * ps));
        assert_eq!(a.add_base(s_u).to_limbs(), p3_kb5_limbs(pa + ps));
        assert_eq!(a.mul_add(b, c).to_limbs(), p3_kb5_limbs(pa * pb + pc));
        assert_eq!(a.mul_double(b).to_limbs(), p3_kb5_limbs((pa * pb).double()));
        assert_eq!(a.pow5().to_limbs(), p3_kb5_limbs(pa.exp_u64(5)));

        // Delayed-reduction helpers
        let raw = a.mul_raw(b);
        assert!(raw.iter().all(|&l| l < 4 * kb_quintic::P_U64));
        assert_eq!(raw.map(kb_quintic::red_u64), a.mul(b).to_limbs());

        let lazy = a.mul_lazy(b);
        assert_eq!(lazy.map(kb_quintic::red1), a.mul(b).to_limbs());

        // Prepared
        let prep = kb_quintic::Prepared::new(b);
        assert_eq!(prep.mul(a), a.mul(b));
        assert_eq!(prep.mul_add(a, c), a.mul_add(b, c));

        // Frobenius vs Plonky3 + order 5 + norm in base field
        let f1 = a.frobenius();
        let f2 = a.frobenius2();
        assert_eq!(f1.to_limbs(), p3_kb5_limbs(pa.frobenius()));
        assert_eq!(f2.to_limbs(), p3_kb5_limbs(pa.repeated_frobenius(2)));
        assert_eq!(kb_quintic::frob_apply(a, &kb_quintic::FROB1), f1);
        assert_eq!(kb_quintic::frob_apply(a, &kb_quintic::FROB2), f2);
        assert_eq!(f1.frobenius(), f2);
        assert_eq!(f2.frobenius2().frobenius(), a);

        let f3 = f1.frobenius2();
        let f4 = f2.frobenius2();
        let norm = a.mul(f1).mul(f2).mul(f3).mul(f4);
        assert_eq!(&norm.to_limbs()[1..], &[0, 0, 0, 0]);

        // Inverse vs Plonky3 + field axiom
        match a.try_inv() {
            None => {
                assert_eq!(a, KoalaBearExt5::ZERO);
                assert_eq!(pa.try_inverse(), None);
            }
            Some(inv) => {
                assert!(inv.to_limbs().iter().all(|&l| l < KB_P));
                assert_eq!(inv.to_limbs(), p3_kb5_limbs(pa.try_inverse().unwrap()));
                assert_eq!(a.mul(inv), KoalaBearExt5::ONE);
            }
        }

        let bytes = a.to_le_bytes();
        assert_eq!(KoalaBearExt5::from_le_bytes(&bytes), Some(a));
    }

    for _ in 0..2_000 {
        let a = KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap();
        let exp = rng.next() & 0xffff;
        assert_eq!(
            a.pow(exp).to_limbs(),
            p3_kb5_limbs(p3_kb5(a.to_limbs()).exp_u64(exp))
        );

        let xs: [KoalaBearExt5; 4] =
            core::array::from_fn(|_| KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap());
        let ys: [KoalaBearExt5; 4] =
            core::array::from_fn(|_| KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap());
        let packed = kb_quintic::pack_base4(&xs);
        let x2 = KoalaBearExt5::X.square();
        let x3 = x2.mul(KoalaBearExt5::X);
        let expected_pack = xs[0]
            .add(xs[1].mul(KoalaBearExt5::X))
            .add(xs[2].mul(x2))
            .add(xs[3].mul(x3));
        assert_eq!(packed, expected_pack);

        assert_eq!(
            kb_quintic::sum_products2([xs[0], xs[1]], [ys[0], ys[1]]),
            xs[0].mul(ys[0]).add(xs[1].mul(ys[1]))
        );
        assert_eq!(
            kb_quintic::sum_products3([xs[0], xs[1], xs[2]], [ys[0], ys[1], ys[2]]),
            xs[0].mul(ys[0]).add(xs[1].mul(ys[1])).add(xs[2].mul(ys[2]))
        );
        let preps = [
            kb_quintic::Prepared::new(xs[0]),
            kb_quintic::Prepared::new(xs[1]),
            kb_quintic::Prepared::new(xs[2]),
        ];
        assert_eq!(
            kb_quintic::sum_products3_prepared(&preps, &[ys[0], ys[1], ys[2]]),
            kb_quintic::sum_products3([xs[0], xs[1], xs[2]], [ys[0], ys[1], ys[2]])
        );
        assert_eq!(
            kb_quintic::sum_products4(xs, ys),
            xs[0]
                .mul(ys[0])
                .add(xs[1].mul(ys[1]))
                .add(xs[2].mul(ys[2]))
                .add(xs[3].mul(ys[3]))
        );

        let block = rng.block32();
        let ord = kb_quintic::ordinary_sample_f(&block);
        assert_eq!(ord.to_limbs(), ref_base_p_ordinary(&block, KB_P as u64));
        let gam = kb_quintic::gamma_sample_f(&block);
        assert_ne!(gam, KoalaBearExt5::ZERO);
        assert_eq!(gam.to_limbs(), ref_base_p_gamma(&block, KB_P as u64));
    }

    for len in [0usize, 1, 2, 3, 4, 5, 7, 8, 17, 64] {
        let a: Vec<KoalaBearExt5> = (0..len)
            .map(|_| KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap())
            .collect();
        let b: Vec<KoalaBearExt5> = (0..len)
            .map(|_| KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap())
            .collect();
        let s: Vec<KoalaBear> = (0..len)
            .map(|_| KoalaBear::new(rng.limb_mod(KB_P)).unwrap())
            .collect();

        let mut expected_base = KoalaBearExt5::ZERO;
        let mut sdot = kb_quintic::ScalarDot::new();
        for i in 0..len {
            expected_base = expected_base.add(a[i].mul_base(s[i]));
            sdot.push(a[i], s[i]);
        }
        assert_eq!(KoalaBearExt5::dot_base(&a, &s), expected_base);
        assert_eq!(kb_quintic::base_dot(&a, &s), expected_base);
        assert_eq!(sdot.finish(), expected_base);

        let mut expected_dot = KoalaBearExt5::ZERO;
        let mut ddot = kb_quintic::DenseDot::new();
        for i in 0..len {
            expected_dot = expected_dot.add(a[i].mul(b[i]));
            ddot.push(a[i], b[i]);
        }
        assert_eq!(KoalaBearExt5::dot_product(&a, &b), expected_dot);
        assert_eq!(ddot.finish(), expected_dot);

        let x = KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap();
        let mut expected_poly = KoalaBearExt5::ZERO;
        for &c in a.iter().rev() {
            expected_poly = expected_poly.mul(x).add(c);
        }
        assert_eq!(KoalaBearExt5::eval_poly(&a, x), expected_poly);

        let orig: Vec<KoalaBearExt5> = (0..len)
            .map(|_| {
                let mut v = KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap();
                if v == KoalaBearExt5::ZERO {
                    v = KoalaBearExt5::ONE;
                }
                v
            })
            .collect();
        let mut vals = orig.clone();
        let mut scratch = vec![KoalaBearExt5::ZERO; len];
        assert!(KoalaBearExt5::batch_inv(&mut vals, &mut scratch));
        for i in 0..len {
            assert_eq!(orig[i].mul(vals[i]), KoalaBearExt5::ONE);
        }
        if len > 0 {
            let mut vals2 = orig.clone();
            let mut short = vec![KoalaBearExt5::ZERO; len - 1];
            assert!(!KoalaBearExt5::batch_inv(&mut vals2, &mut short));
            assert_eq!(vals2, orig);
            let mut vals3 = orig.clone();
            vals3[len / 2] = KoalaBearExt5::ZERO;
            let snap = vals3.clone();
            assert!(!KoalaBearExt5::batch_inv(&mut vals3, &mut scratch));
            assert_eq!(vals3, snap);
        }
    }
}

#[test]
fn baby_bear_decic_differential_and_axioms() {
    let mut rng = Rng(0xbb10_2027_0101_0003);

    assert_eq!(BabyBearExt10::ZERO.try_inv(), None);
    assert_eq!(BabyBearExt10::ONE.try_inv(), Some(BabyBearExt10::ONE));
    assert_eq!(
        BabyBearExt10::Y.square(),
        BabyBearExt10::from_base(BabyBear::reduce(11))
    );
    assert_eq!(BabyBearExt10::from_le_bytes(&[0u8; 39]), None);

    for _ in 0..N {
        let a_lo = rng.limbs_mod::<5>(BB_P);
        let a_hi = rng.limbs_mod::<5>(BB_P);
        let b_lo = rng.limbs_mod::<5>(BB_P);
        let b_hi = rng.limbs_mod::<5>(BB_P);
        let c_lo = rng.limbs_mod::<5>(BB_P);
        let c_hi = rng.limbs_mod::<5>(BB_P);
        let f_l = rng.limbs_mod::<5>(BB_P);
        let s_u = rng.limb_mod(BB_P);

        let a = BabyBearExt10::new(
            BabyBearExt5::from_limbs(a_lo).unwrap(),
            BabyBearExt5::from_limbs(a_hi).unwrap(),
        );
        let b = BabyBearExt10::new(
            BabyBearExt5::from_limbs(b_lo).unwrap(),
            BabyBearExt5::from_limbs(b_hi).unwrap(),
        );
        let c = BabyBearExt10::new(
            BabyBearExt5::from_limbs(c_lo).unwrap(),
            BabyBearExt5::from_limbs(c_hi).unwrap(),
        );
        let f = BabyBearExt5::from_limbs(f_l).unwrap();
        let s = BabyBear::new(s_u).unwrap();

        let ref_mul = naive_decic_mul((a_lo, a_hi), (b_lo, b_hi), BB_P, 11, naive_bb5_mul);
        let m = a.mul(b);
        assert_eq!((m.lo().to_limbs(), m.hi().to_limbs()), ref_mul);

        let ma = a.mul_add(b, c);
        assert_eq!(
            (ma.lo().to_limbs(), ma.hi().to_limbs()),
            (
                naive_ext5_add(ref_mul.0, c_lo, BB_P),
                naive_ext5_add(ref_mul.1, c_hi, BB_P)
            )
        );

        let sq = a.square();
        assert_eq!(sq, a.mul(a));

        assert_eq!(
            (a.add(b).lo().to_limbs(), a.add(b).hi().to_limbs()),
            (
                naive_ext5_add(a_lo, b_lo, BB_P),
                naive_ext5_add(a_hi, b_hi, BB_P)
            )
        );
        assert_eq!(
            (a.sub(b).lo().to_limbs(), a.sub(b).hi().to_limbs()),
            (
                naive_ext5_sub(a_lo, b_lo, BB_P),
                naive_ext5_sub(a_hi, b_hi, BB_P)
            )
        );
        assert_eq!(a.add(a.neg()), BabyBearExt10::ZERO);
        assert_eq!(a.double(), a.add(a));
        assert_eq!(a.add_f(f), a.add(BabyBearExt10::from_f(f)));
        assert_eq!(a.sub_f(f), a.sub(BabyBearExt10::from_f(f)));
        assert_eq!(a.mul_base(s), a.mul(BabyBearExt10::from_base(s)));
        assert_eq!(a.mul_f(f), a.mul(BabyBearExt10::from_f(f)));
        assert_eq!(a.mul_f_add(f, c), a.mul_f(f).add(c));

        match a.try_inv() {
            None => assert_eq!(a, BabyBearExt10::ZERO),
            Some(inv) => {
                assert!(inv.lo().to_limbs().iter().all(|&l| l < BB_P));
                assert!(inv.hi().to_limbs().iter().all(|&l| l < BB_P));
                assert_eq!(a.mul(inv), BabyBearExt10::ONE);
            }
        }

        let bytes = a.to_le_bytes();
        assert_eq!(BabyBearExt10::from_le_bytes(&bytes), Some(a));
    }

    // Slice routines & samplers
    for len in [0usize, 1, 2, 5, 16, 64] {
        let a: Vec<BabyBearExt10> = (0..len)
            .map(|_| {
                BabyBearExt10::new(
                    BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap(),
                    BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap(),
                )
            })
            .collect();
        let b: Vec<BabyBearExt10> = (0..len)
            .map(|_| {
                BabyBearExt10::new(
                    BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap(),
                    BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap(),
                )
            })
            .collect();
        let fs: Vec<BabyBearExt5> = (0..len)
            .map(|_| BabyBearExt5::from_limbs(rng.limbs_mod(BB_P)).unwrap())
            .collect();
        let bs: Vec<BabyBear> = (0..len)
            .map(|_| BabyBear::new(rng.limb_mod(BB_P)).unwrap())
            .collect();

        let mut exp_base = BabyBearExt10::ZERO;
        let mut exp_f = BabyBearExt10::ZERO;
        let mut exp_g = BabyBearExt10::ZERO;
        let mut dot_gf = bb_decic::DenseDotGF::new();
        for i in 0..len {
            exp_base = exp_base.add(a[i].mul_base(bs[i]));
            exp_f = exp_f.add(a[i].mul_f(fs[i]));
            exp_g = exp_g.add(a[i].mul(b[i]));
            dot_gf.push(a[i], fs[i]);
        }
        assert_eq!(BabyBearExt10::dot_base(&a, &bs), exp_base);
        assert_eq!(BabyBearExt10::dot_f(&a, &fs), exp_f);
        assert_eq!(dot_gf.finish(), exp_f);
        assert_eq!(BabyBearExt10::dot_product(&a, &b), exp_g);

        let orig: Vec<BabyBearExt10> = (0..len)
            .map(|i| {
                if a[i] == BabyBearExt10::ZERO {
                    BabyBearExt10::ONE
                } else {
                    a[i]
                }
            })
            .collect();
        let mut vals = orig.clone();
        let mut scratch = vec![BabyBearExt10::ZERO; len];
        assert!(BabyBearExt10::batch_inv(&mut vals, &mut scratch));
        for i in 0..len {
            assert_eq!(orig[i].mul(vals[i]), BabyBearExt10::ONE);
        }
        if len > 0 {
            let mut vals2 = orig.clone();
            vals2[len / 2] = BabyBearExt10::ZERO;
            let snap = vals2.clone();
            assert!(!BabyBearExt10::batch_inv(&mut vals2, &mut scratch));
            assert_eq!(vals2, snap);
        }
    }

    for _ in 0..1_000 {
        let b0 = rng.block32();
        let b1 = rng.block32();
        let ord = bb_decic::ordinary_sample_g(&b0, &b1);
        assert_eq!(ord.lo(), bb_quintic::ordinary_sample_f(&b0));
        assert_eq!(ord.hi(), bb_quintic::ordinary_sample_f(&b1));
        let gam = bb_decic::gamma_sample_g(&b0, &b1);
        assert_ne!(gam, BabyBearExt10::ZERO);
        assert_eq!(gam.lo(), bb_quintic::gamma_sample_f(&b0));
        assert_eq!(gam.hi(), bb_quintic::ordinary_sample_f(&b1));
    }
}

#[test]
fn koala_bear_decic_differential_and_axioms() {
    let mut rng = Rng(0xab10_2027_0101_0004);

    assert_eq!(KoalaBearExt10::ZERO.try_inv(), None);
    assert_eq!(KoalaBearExt10::ONE.try_inv(), Some(KoalaBearExt10::ONE));
    assert_eq!(
        KoalaBearExt10::Y.square(),
        KoalaBearExt10::from_base(KoalaBear::reduce(3))
    );
    assert_eq!(KoalaBearExt10::from_le_bytes(&[0u8; 39]), None);

    for _ in 0..N {
        let a_lo = rng.limbs_mod::<5>(KB_P);
        let a_hi = rng.limbs_mod::<5>(KB_P);
        let b_lo = rng.limbs_mod::<5>(KB_P);
        let b_hi = rng.limbs_mod::<5>(KB_P);
        let c_lo = rng.limbs_mod::<5>(KB_P);
        let c_hi = rng.limbs_mod::<5>(KB_P);
        let f_l = rng.limbs_mod::<5>(KB_P);
        let s_u = rng.limb_mod(KB_P);

        let a = KoalaBearExt10::new(
            KoalaBearExt5::from_limbs(a_lo).unwrap(),
            KoalaBearExt5::from_limbs(a_hi).unwrap(),
        );
        let b = KoalaBearExt10::new(
            KoalaBearExt5::from_limbs(b_lo).unwrap(),
            KoalaBearExt5::from_limbs(b_hi).unwrap(),
        );
        let c = KoalaBearExt10::new(
            KoalaBearExt5::from_limbs(c_lo).unwrap(),
            KoalaBearExt5::from_limbs(c_hi).unwrap(),
        );
        let f = KoalaBearExt5::from_limbs(f_l).unwrap();
        let s = KoalaBear::new(s_u).unwrap();

        let ref_mul = naive_decic_mul((a_lo, a_hi), (b_lo, b_hi), KB_P, 3, naive_kb5_mul);
        let m = a.mul(b);
        assert_eq!((m.lo().to_limbs(), m.hi().to_limbs()), ref_mul);

        let ma = a.mul_add(b, c);
        assert_eq!(
            (ma.lo().to_limbs(), ma.hi().to_limbs()),
            (
                naive_ext5_add(ref_mul.0, c_lo, KB_P),
                naive_ext5_add(ref_mul.1, c_hi, KB_P)
            )
        );

        let sq = a.square();
        assert_eq!(sq, a.mul(a));

        assert_eq!(
            (a.add(b).lo().to_limbs(), a.add(b).hi().to_limbs()),
            (
                naive_ext5_add(a_lo, b_lo, KB_P),
                naive_ext5_add(a_hi, b_hi, KB_P)
            )
        );
        assert_eq!(
            (a.sub(b).lo().to_limbs(), a.sub(b).hi().to_limbs()),
            (
                naive_ext5_sub(a_lo, b_lo, KB_P),
                naive_ext5_sub(a_hi, b_hi, KB_P)
            )
        );
        assert_eq!(a.add(a.neg()), KoalaBearExt10::ZERO);
        assert_eq!(a.double(), a.add(a));
        assert_eq!(a.add_f(f), a.add(KoalaBearExt10::from_f(f)));
        assert_eq!(a.sub_f(f), a.sub(KoalaBearExt10::from_f(f)));
        assert_eq!(a.mul_base(s), a.mul(KoalaBearExt10::from_base(s)));
        assert_eq!(a.mul_f(f), a.mul(KoalaBearExt10::from_f(f)));
        assert_eq!(a.mul_f_add(f, c), a.mul_f(f).add(c));

        match a.try_inv() {
            None => assert_eq!(a, KoalaBearExt10::ZERO),
            Some(inv) => {
                assert!(inv.lo().to_limbs().iter().all(|&l| l < KB_P));
                assert!(inv.hi().to_limbs().iter().all(|&l| l < KB_P));
                assert_eq!(a.mul(inv), KoalaBearExt10::ONE);
            }
        }

        let bytes = a.to_le_bytes();
        assert_eq!(KoalaBearExt10::from_le_bytes(&bytes), Some(a));
    }

    for len in [0usize, 1, 2, 5, 16, 64] {
        let a: Vec<KoalaBearExt10> = (0..len)
            .map(|_| {
                KoalaBearExt10::new(
                    KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap(),
                    KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap(),
                )
            })
            .collect();
        let b: Vec<KoalaBearExt10> = (0..len)
            .map(|_| {
                KoalaBearExt10::new(
                    KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap(),
                    KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap(),
                )
            })
            .collect();
        let fs: Vec<KoalaBearExt5> = (0..len)
            .map(|_| KoalaBearExt5::from_limbs(rng.limbs_mod(KB_P)).unwrap())
            .collect();
        let bs: Vec<KoalaBear> = (0..len)
            .map(|_| KoalaBear::new(rng.limb_mod(KB_P)).unwrap())
            .collect();

        let mut exp_base = KoalaBearExt10::ZERO;
        let mut exp_f = KoalaBearExt10::ZERO;
        let mut exp_g = KoalaBearExt10::ZERO;
        let mut dot_gf = kb_decic::DenseDotGF::new();
        for i in 0..len {
            exp_base = exp_base.add(a[i].mul_base(bs[i]));
            exp_f = exp_f.add(a[i].mul_f(fs[i]));
            exp_g = exp_g.add(a[i].mul(b[i]));
            dot_gf.push(a[i], fs[i]);
        }
        assert_eq!(KoalaBearExt10::dot_base(&a, &bs), exp_base);
        assert_eq!(KoalaBearExt10::dot_f(&a, &fs), exp_f);
        assert_eq!(dot_gf.finish(), exp_f);
        assert_eq!(KoalaBearExt10::dot_product(&a, &b), exp_g);

        let orig: Vec<KoalaBearExt10> = (0..len)
            .map(|i| {
                if a[i] == KoalaBearExt10::ZERO {
                    KoalaBearExt10::ONE
                } else {
                    a[i]
                }
            })
            .collect();
        let mut vals = orig.clone();
        let mut scratch = vec![KoalaBearExt10::ZERO; len];
        assert!(KoalaBearExt10::batch_inv(&mut vals, &mut scratch));
        for i in 0..len {
            assert_eq!(orig[i].mul(vals[i]), KoalaBearExt10::ONE);
        }
        if len > 0 {
            let mut vals2 = orig.clone();
            vals2[len / 2] = KoalaBearExt10::ZERO;
            let snap = vals2.clone();
            assert!(!KoalaBearExt10::batch_inv(&mut vals2, &mut scratch));
            assert_eq!(vals2, snap);
        }
    }

    for _ in 0..1_000 {
        let b0 = rng.block32();
        let b1 = rng.block32();
        let ord = kb_decic::ordinary_sample_g(&b0, &b1);
        assert_eq!(ord.lo(), kb_quintic::ordinary_sample_f(&b0));
        assert_eq!(ord.hi(), kb_quintic::ordinary_sample_f(&b1));
        let gam = kb_decic::gamma_sample_g(&b0, &b1);
        assert_ne!(gam, KoalaBearExt10::ZERO);
        assert_eq!(gam.lo(), kb_quintic::gamma_sample_f(&b0));
        assert_eq!(gam.hi(), kb_quintic::ordinary_sample_f(&b1));
    }
}

#[test]
fn ext5_ext10_batch_inv_into_matches_batch_inv() {
    let mut r = Rng(0x5011_0200);
    // BabyBearExt5
    {
        let mut empty: [BabyBearExt5; 0] = [];
        let mut one = [BabyBearExt5::ZERO; 1];
        assert!(BabyBearExt5::batch_inv_into(&[], &mut empty));
        assert!(!BabyBearExt5::batch_inv_into(&[], &mut one));
        assert!(!BabyBearExt5::batch_inv_into(
            &[BabyBearExt5::ONE, BabyBearExt5::ONE],
            &mut one
        ));
        for len in [1usize, 2, 7, 16, 63, 64, 65, 128, 129, 200] {
            let xs: Vec<BabyBearExt5> = (0..len)
                .map(|_| {
                    let mut l = r.limbs_mod::<5>(BB_P);
                    if l == [0; 5] {
                        l[0] = 1;
                    }
                    BabyBearExt5::from_limbs(l).unwrap()
                })
                .collect();
            let mut out = vec![BabyBearExt5::ZERO; len];
            let mut inp = xs.clone();
            let mut scratch = vec![BabyBearExt5::ZERO; len];
            assert!(BabyBearExt5::batch_inv_into(&xs, &mut out));
            assert!(BabyBearExt5::batch_inv(&mut inp, &mut scratch));
            assert_eq!(out, inp);
            for i in 0..len {
                assert_eq!(xs[i].mul(out[i]), BabyBearExt5::ONE);
                assert_eq!(xs[i].try_inv(), Some(out[i]));
            }
            // A zero at the first, middle or last position is rejected and
            // the in-place form leaves its input untouched.
            for pos in [0, len / 2, len - 1] {
                let mut with_zero = xs.clone();
                with_zero[pos] = BabyBearExt5::ZERO;
                let snap = with_zero.clone();
                assert!(!BabyBearExt5::batch_inv_into(&with_zero, &mut out));
                assert!(!BabyBearExt5::batch_inv(&mut with_zero, &mut scratch));
                assert_eq!(with_zero, snap);
            }
        }
    }
    // BabyBearExt10
    {
        let mut empty: [BabyBearExt10; 0] = [];
        let mut one = [BabyBearExt10::ZERO; 1];
        assert!(BabyBearExt10::batch_inv_into(&[], &mut empty));
        assert!(!BabyBearExt10::batch_inv_into(&[], &mut one));
        assert!(!BabyBearExt10::batch_inv_into(
            &[BabyBearExt10::ONE, BabyBearExt10::ONE],
            &mut one
        ));
        for len in [1usize, 2, 7, 16, 63, 64, 65, 128, 129, 200] {
            let xs: Vec<BabyBearExt10> = (0..len)
                .map(|_| {
                    let mut a = r.limbs_mod::<5>(BB_P);
                    let b = r.limbs_mod::<5>(BB_P);
                    if a == [0; 5] && b == [0; 5] {
                        a[0] = 1;
                    }
                    BabyBearExt10::new(
                        BabyBearExt5::from_limbs(a).unwrap(),
                        BabyBearExt5::from_limbs(b).unwrap(),
                    )
                })
                .collect();
            let mut out = vec![BabyBearExt10::ZERO; len];
            let mut inp = xs.clone();
            let mut scratch = vec![BabyBearExt10::ZERO; len];
            assert!(BabyBearExt10::batch_inv_into(&xs, &mut out));
            assert!(BabyBearExt10::batch_inv(&mut inp, &mut scratch));
            assert_eq!(out, inp);
            for i in 0..len {
                assert_eq!(xs[i].mul(out[i]), BabyBearExt10::ONE);
                assert_eq!(xs[i].try_inv(), Some(out[i]));
            }
            // A zero at the first, middle or last position is rejected and
            // the in-place form leaves its input untouched.
            for pos in [0, len / 2, len - 1] {
                let mut with_zero = xs.clone();
                with_zero[pos] = BabyBearExt10::ZERO;
                let snap = with_zero.clone();
                assert!(!BabyBearExt10::batch_inv_into(&with_zero, &mut out));
                assert!(!BabyBearExt10::batch_inv(&mut with_zero, &mut scratch));
                assert_eq!(with_zero, snap);
            }
        }
    }
    // KoalaBearExt5
    {
        let mut empty: [KoalaBearExt5; 0] = [];
        let mut one = [KoalaBearExt5::ZERO; 1];
        assert!(KoalaBearExt5::batch_inv_into(&[], &mut empty));
        assert!(!KoalaBearExt5::batch_inv_into(&[], &mut one));
        assert!(!KoalaBearExt5::batch_inv_into(
            &[KoalaBearExt5::ONE, KoalaBearExt5::ONE],
            &mut one
        ));
        for len in [1usize, 2, 7, 16, 63, 64, 65, 128, 129, 200] {
            let xs: Vec<KoalaBearExt5> = (0..len)
                .map(|_| {
                    let mut l = r.limbs_mod::<5>(KB_P);
                    if l == [0; 5] {
                        l[0] = 1;
                    }
                    KoalaBearExt5::from_limbs(l).unwrap()
                })
                .collect();
            let mut out = vec![KoalaBearExt5::ZERO; len];
            let mut inp = xs.clone();
            let mut scratch = vec![KoalaBearExt5::ZERO; len];
            assert!(KoalaBearExt5::batch_inv_into(&xs, &mut out));
            assert!(KoalaBearExt5::batch_inv(&mut inp, &mut scratch));
            assert_eq!(out, inp);
            for i in 0..len {
                assert_eq!(xs[i].mul(out[i]), KoalaBearExt5::ONE);
                assert_eq!(xs[i].try_inv(), Some(out[i]));
            }
            // A zero at the first, middle or last position is rejected and
            // the in-place form leaves its input untouched.
            for pos in [0, len / 2, len - 1] {
                let mut with_zero = xs.clone();
                with_zero[pos] = KoalaBearExt5::ZERO;
                let snap = with_zero.clone();
                assert!(!KoalaBearExt5::batch_inv_into(&with_zero, &mut out));
                assert!(!KoalaBearExt5::batch_inv(&mut with_zero, &mut scratch));
                assert_eq!(with_zero, snap);
            }
        }
    }
    // KoalaBearExt10
    {
        let mut empty: [KoalaBearExt10; 0] = [];
        let mut one = [KoalaBearExt10::ZERO; 1];
        assert!(KoalaBearExt10::batch_inv_into(&[], &mut empty));
        assert!(!KoalaBearExt10::batch_inv_into(&[], &mut one));
        assert!(!KoalaBearExt10::batch_inv_into(
            &[KoalaBearExt10::ONE, KoalaBearExt10::ONE],
            &mut one
        ));
        for len in [1usize, 2, 7, 16, 63, 64, 65, 128, 129, 200] {
            let xs: Vec<KoalaBearExt10> = (0..len)
                .map(|_| {
                    let mut a = r.limbs_mod::<5>(KB_P);
                    let b = r.limbs_mod::<5>(KB_P);
                    if a == [0; 5] && b == [0; 5] {
                        a[0] = 1;
                    }
                    KoalaBearExt10::new(
                        KoalaBearExt5::from_limbs(a).unwrap(),
                        KoalaBearExt5::from_limbs(b).unwrap(),
                    )
                })
                .collect();
            let mut out = vec![KoalaBearExt10::ZERO; len];
            let mut inp = xs.clone();
            let mut scratch = vec![KoalaBearExt10::ZERO; len];
            assert!(KoalaBearExt10::batch_inv_into(&xs, &mut out));
            assert!(KoalaBearExt10::batch_inv(&mut inp, &mut scratch));
            assert_eq!(out, inp);
            for i in 0..len {
                assert_eq!(xs[i].mul(out[i]), KoalaBearExt10::ONE);
                assert_eq!(xs[i].try_inv(), Some(out[i]));
            }
            // A zero at the first, middle or last position is rejected and
            // the in-place form leaves its input untouched.
            for pos in [0, len / 2, len - 1] {
                let mut with_zero = xs.clone();
                with_zero[pos] = KoalaBearExt10::ZERO;
                let snap = with_zero.clone();
                assert!(!KoalaBearExt10::batch_inv_into(&with_zero, &mut out));
                assert!(!KoalaBearExt10::batch_inv(&mut with_zero, &mut scratch));
                assert_eq!(with_zero, snap);
            }
        }
    }
}
