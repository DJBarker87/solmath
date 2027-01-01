//! Every kernel against an independent implementation: Plonky3 0.8.0 for M31,
//! QM31, BabyBear, KoalaBear, Goldilocks, their binomial extensions, and
//! Poseidon2;
//! naive polynomial arithmetic for the M31 extensions.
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
use p3_field::extension::{BinomialExtensionField, BinomiallyExtendable};
use p3_field::{
    BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField32, PrimeField64,
    RawDataSerializable,
};
use p3_goldilocks::{
    default_goldilocks_poseidon2_12, default_goldilocks_poseidon2_16,
    default_goldilocks_poseidon2_8, Goldilocks as P3Goldilocks,
};
use p3_koala_bear::{
    default_koalabear_poseidon2_16, default_koalabear_poseidon2_24, KoalaBear as P3KoalaBear,
};
use p3_mersenne_31::{default_mersenne31_poseidon2_24, Mersenne31, QM31 as P3Qm31};
use p3_symmetric::{Permutation, PseudoCompressionFunction, TruncatedPermutation};
use solmath_fields::{
    baby_bear, goldilocks, koala_bear, poseidon2, quintic, BabyBear, BabyBearExt4, Decic,
    Goldilocks, GoldilocksExt2, GoldilocksExt5, KoalaBear, KoalaBearExt4, Qm31, Quintic, M31, P,
};

const N: usize = 100_000;

/// A field element from an integer the generator already keeps below `P`.
fn m(x: u32) -> M31 {
    M31::new(x).unwrap()
}

fn q(a: [u32; 4]) -> Qm31 {
    let [a, b, c, d] = a.map(m);
    Qm31::new(a, b, c, d)
}

fn bb(x: u32) -> BabyBear {
    BabyBear::new(x).unwrap()
}

fn bb4(a: [u32; 4]) -> BabyBearExt4 {
    let [a, b, c, d] = a.map(bb);
    BabyBearExt4::new(a, b, c, d)
}

fn kb(x: u32) -> KoalaBear {
    KoalaBear::new(x).unwrap()
}

fn kb4(a: [u32; 4]) -> KoalaBearExt4 {
    let [a, b, c, d] = a.map(kb);
    KoalaBearExt4::new(a, b, c, d)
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
    /// Canonical modulo `p`, with the boundary values heavily over-represented.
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
    fn limb(&mut self) -> u32 {
        self.limb_mod(P)
    }
    fn limbs<const K: usize>(&mut self) -> [u32; K] {
        self.limbs_mod(P)
    }
}

fn poly_mul(a: &[u32], b: &[u32]) -> Vec<u128> {
    let mut c = vec![0u128; a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            c[i + j] += *x as u128 * *y as u128;
        }
    }
    c
}

/// Reduce modulo `X^5 - X - 6`.
fn naive_quintic(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    let mut c = poly_mul(&a, &b);
    for k in (5..9).rev() {
        let h = c[k] % P as u128;
        c[k - 4] += h;
        c[k - 5] += 6 * h;
    }
    core::array::from_fn(|i| (c[i] % P as u128) as u32)
}

/// Schoolbook over the basis `1, i, u, iu`, one basis product at a time.
fn naive_qm31(a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
    // basis product e_x * e_y as signed coefficients
    fn basis(x: usize, y: usize) -> [i128; 4] {
        let (ix, ux, iy, uy) = (x & 1, x >> 1, y & 1, y >> 1);
        // i^(ix + iy)
        let (mut re, mut im) = match ix + iy {
            0 => (1i128, 0i128),
            1 => (0, 1),
            _ => (-1, 0),
        };
        if ux + uy == 2 {
            (re, im) = (2 * re - im, re + 2 * im);
        }
        if (ux + uy) == 1 {
            [0, 0, re, im]
        } else {
            [re, im, 0, 0]
        }
    }
    let mut c = [0i128; 4];
    for (x, &ax) in a.iter().enumerate() {
        for (y, &by) in b.iter().enumerate() {
            for (k, e) in basis(x, y).iter().enumerate() {
                c[k] += e * ax as i128 * by as i128;
            }
        }
    }
    c.map(|v| v.rem_euclid(P as i128) as u32)
}

#[test]
fn m31_matches_plonky3() {
    let mut r = Rng(1);
    for _ in 0..N {
        let (a, b) = (r.limb(), r.limb());
        let (x, y) = (Mersenne31::from_u32(a), Mersenne31::from_u32(b));
        assert_eq!(m(a).add(m(b)).get(), (x + y).as_canonical_u32());
        assert_eq!(m(a).sub(m(b)).get(), (x - y).as_canonical_u32());
        assert_eq!(m(a).mul(m(b)).get(), (x * y).as_canonical_u32());
        assert_eq!(m(a).neg().get(), (-x).as_canonical_u32());
        match m(a).try_inv() {
            Some(i) => assert_eq!(i.mul(m(a)), M31::ONE),
            None => assert_eq!(a, 0),
        }
    }
    assert_eq!(M31::reduce(u64::MAX).get() as u64, u64::MAX % P as u64);
}

#[test]
fn qm31_matches_schoolbook() {
    let mut r = Rng(2);
    for _ in 0..N {
        let (a, b): ([u32; 4], [u32; 4]) = (r.limbs(), r.limbs());
        assert_eq!(q(a).mul(q(b)), q(naive_qm31(a, b)));
        let c = q(a).add(q(b));
        assert_eq!(c.sub(q(b)), q(a));
        let neg = a.map(|v| if v == 0 { 0 } else { P - v });
        assert_eq!(q(a).neg(), q(neg));
        assert_eq!(q(a).neg().add(q(a)), Qm31::ZERO);
    }
    let top = [P - 1; 4];
    assert_eq!(q(top).mul(q(top)), q(naive_qm31(top, top)));
}

#[test]
fn qm31_matches_plonky3() {
    let mut r = Rng(20);
    let to_p3 = |a: [u32; 4]| P3Qm31::from_basis_coefficients_fn(|i| Mersenne31::from_u32(a[i]));
    let from_p3 = |e: P3Qm31| -> [u32; 4] {
        let c: &[Mersenne31] = e.as_basis_coefficients_slice();
        [
            c[0].as_canonical_u32(),
            c[1].as_canonical_u32(),
            c[2].as_canonical_u32(),
            c[3].as_canonical_u32(),
        ]
    };
    for k in 0..N {
        let (a, b): ([u32; 4], [u32; 4]) = match k {
            0 => ([0; 4], [0; 4]),
            1 => ([P - 1; 4], [P - 1; 4]),
            2 => ([0, 1, 0, 0], [0, 1, 0, 0]),
            3 => ([0, 0, 1, 0], [0, 0, 1, 0]),
            _ => (r.limbs(), r.limbs()),
        };
        let s = r.limb();
        let (x, y) = (to_p3(a), to_p3(b));
        assert_eq!(q(a).add(q(b)).coords().map(|v| v.get()), from_p3(x + y));
        assert_eq!(q(a).sub(q(b)).coords().map(|v| v.get()), from_p3(x - y));
        assert_eq!(q(a).neg().coords().map(|v| v.get()), from_p3(-x));
        assert_eq!(q(a).mul(q(b)).coords().map(|v| v.get()), from_p3(x * y));
        assert_eq!(q(a).square().coords().map(|v| v.get()), from_p3(x * x));
        assert_eq!(
            q(a).mul_m31(m(s)).coords().map(|v| v.get()),
            from_p3(x * Mersenne31::from_u32(s))
        );
        if k < 5_000 {
            match q(a).try_inv() {
                Some(inv) => {
                    assert_eq!(inv.mul(q(a)), Qm31::ONE);
                    assert_eq!(
                        inv.coords().map(|v| v.get()),
                        from_p3(x.try_inverse().unwrap())
                    );
                }
                None => assert_eq!(a, [0; 4]),
            }
        }
    }
}

#[test]
fn quintic_matches_schoolbook() {
    let mut r = Rng(3);
    for _ in 0..N {
        let (a, b, c): ([u32; 5], [u32; 5], [u32; 5]) = (r.limbs(), r.limbs(), r.limbs());
        let want = naive_quintic(a, b);
        let (x, y) = (Quintic::from_limbs(a).unwrap(), Quintic::from_limbs(b).unwrap());
        let c_q = Quintic::from_limbs(c).unwrap();
        let want_q = Quintic::from_limbs(want).unwrap();
        assert_eq!(x.mul(y).to_limbs(), want);
        assert_eq!(x.square().to_limbs(), naive_quintic(a, a));
        assert_eq!(x.mul_add(y, c_q), want_q.add(c_q));
        let p = quintic::Prepared::new(x);
        assert_eq!(p.value(), x);
        assert_eq!(p.mul(y).to_limbs(), want);
        assert_eq!(p.mul_add(y, c_q), want_q.add(c_q));
    }
    for _ in 0..2_000 {
        let x = Quintic::from_limbs(r.limbs()).unwrap();
        match x.try_inv() {
            Some(i) => assert_eq!(i.mul(x), Quintic::ONE),
            None => assert_eq!(x, Quintic::ZERO),
        }
    }
}

#[test]
fn decic_matches_naive_tower() {
    let mut r = Rng(4);
    for _ in 0..N {
        let (a, b, c, d) = (r.limbs(), r.limbs(), r.limbs(), r.limbs());
        let got = Decic::new(Quintic::from_limbs(a).unwrap(), Quintic::from_limbs(b).unwrap())
            .mul(Decic::new(Quintic::from_limbs(c).unwrap(), Quintic::from_limbs(d).unwrap()));
        let f = |x, y| Quintic::from_limbs(naive_quintic(x, y)).unwrap();
        assert_eq!(got.lo(), f(a, c).sub(f(b, d)));
        assert_eq!(got.hi(), f(a, d).add(f(b, c)));
    }
}

#[test]
fn poseidon2_matches_plonky3() {
    let reference = default_mersenne31_poseidon2_24();
    let mut r = Rng(5);
    for k in 0..20_000 {
        let a: [u32; 24] = match k {
            0 => [0; 24],
            1 => [P - 1; 24],
            _ => r.limbs(),
        };
        let mut got = a.map(m);
        poseidon2::permute(&mut got);
        let want = reference.permute(a.map(Mersenne31::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }
}

#[test]
fn baby_bear_matches_plonky3() {
    let mut r = Rng(11);
    let p = baby_bear::P;
    for _ in 0..N {
        let (a, b) = (r.limb_mod(p), r.limb_mod(p));
        let (x, y) = (P3BabyBear::from_u32(a), P3BabyBear::from_u32(b));
        assert_eq!(bb(a).add(bb(b)).get(), (x + y).as_canonical_u32());
        assert_eq!(bb(a).sub(bb(b)).get(), (x - y).as_canonical_u32());
        assert_eq!(bb(a).mul(bb(b)).get(), (x * y).as_canonical_u32());
        assert_eq!(bb(a).square().get(), (x * x).as_canonical_u32());
        assert_eq!(bb(a).neg().get(), (-x).as_canonical_u32());
        assert_eq!(BabyBear::from_le_bytes(bb(a).to_le_bytes()), Some(bb(a)));
        assert_eq!(bb(a).to_monty(), x.to_unique_u32());
        assert_eq!(BabyBear::from_monty(x.to_unique_u32()), Some(bb(a)));
        match bb(a).try_inv() {
            Some(inv) => {
                assert_eq!(inv.mul(bb(a)), BabyBear::ONE);
                assert_eq!(inv.get(), x.try_inverse().unwrap().as_canonical_u32());
            }
            None => assert_eq!(a, 0),
        }
    }
    assert_eq!(BabyBear::reduce(u64::MAX).get() as u64, u64::MAX % p as u64);
    for &(la, lb) in &[
        (0usize, 0usize),
        (0, 5),
        (5, 0),
        (1, 1),
        (2, 2),
        (3, 3),
        (4, 4),
        (5, 5),
        (6, 6),
        (7, 10),
        (10, 7),
        (100, 100),
    ] {
        let a: Vec<BabyBear> = (0..la).map(|_| bb(r.limb_mod(p))).collect();
        let b: Vec<BabyBear> = (0..lb).map(|_| bb(r.limb_mod(p))).collect();
        let want = a
            .iter()
            .zip(&b)
            .fold(P3BabyBear::ZERO, |acc, (x, y)| {
                acc + P3BabyBear::from_u32(x.get()) * P3BabyBear::from_u32(y.get())
            })
            .as_canonical_u32();
        assert_eq!(BabyBear::dot_product(&a, &b).get(), want);
    }
    let maxv = [bb(p - 1); 7];
    let want_max = maxv
        .iter()
        .fold(P3BabyBear::ZERO, |acc, x| {
            acc + P3BabyBear::from_u32(x.get()) * P3BabyBear::from_u32(x.get())
        })
        .as_canonical_u32();
    assert_eq!(BabyBear::dot_product(&maxv, &maxv).get(), want_max);
}

#[test]
fn baby_bear_ext4_matches_plonky3() {
    type P3Ext = BinomialExtensionField<P3BabyBear, 4>;
    let mut r = Rng(12);
    let p = baby_bear::P;
    let to_p3 = |a: [u32; 4]| P3Ext::from_basis_coefficients_fn(|i| P3BabyBear::from_u32(a[i]));
    let from_p3 = |e: P3Ext| -> [u32; 4] {
        let c: &[P3BabyBear] = e.as_basis_coefficients_slice();
        [
            c[0].as_canonical_u32(),
            c[1].as_canonical_u32(),
            c[2].as_canonical_u32(),
            c[3].as_canonical_u32(),
        ]
    };
    for k in 0..N {
        let (a, b): ([u32; 4], [u32; 4]) = match k {
            0 => ([0; 4], [0; 4]),
            1 => ([p - 1; 4], [p - 1; 4]),
            _ => (r.limbs_mod(p), r.limbs_mod(p)),
        };
        let s = r.limb_mod(p);
        let (x, y) = (to_p3(a), to_p3(b));
        assert_eq!(bb4(a).add(bb4(b)).coords().map(|v| v.get()), from_p3(x + y));
        assert_eq!(bb4(a).sub(bb4(b)).coords().map(|v| v.get()), from_p3(x - y));
        assert_eq!(bb4(a).neg().coords().map(|v| v.get()), from_p3(-x));
        assert_eq!(bb4(a).mul(bb4(b)).coords().map(|v| v.get()), from_p3(x * y));
        assert_eq!(bb4(a).square().coords().map(|v| v.get()), from_p3(x * x));
        assert_eq!(
            bb4(a).mul_base(bb(s)).coords().map(|v| v.get()),
            from_p3(x * P3BabyBear::from_u32(s))
        );
        assert_eq!(
            BabyBearExt4::from_le_bytes(&bb4(a).to_le_bytes()),
            Some(bb4(a))
        );
        if k < 5_000 {
            match bb4(a).try_inv() {
                Some(inv) => {
                    assert_eq!(inv.mul(bb4(a)), BabyBearExt4::ONE);
                    assert_eq!(
                        inv.coords().map(|v| v.get()),
                        from_p3(x.try_inverse().unwrap())
                    );
                }
                None => assert_eq!(a, [0; 4]),
            }
        }
    }
}

#[test]
fn baby_bear_poseidon2_matches_plonky3() {
    let p = baby_bear::P;
    let ref16 = default_babybear_poseidon2_16();
    let mut r = Rng(13);
    for k in 0..20_000 {
        let a: [u32; 16] = match k {
            0 => [0; 16],
            1 => [p - 1; 16],
            _ => r.limbs_mod(p),
        };
        let mut got = a.map(bb);
        baby_bear::poseidon2::permute_16(&mut got);
        let want = ref16.permute(a.map(P3BabyBear::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }

    let ref24 = default_babybear_poseidon2_24();
    for k in 0..20_000 {
        let a: [u32; 24] = match k {
            0 => [0; 24],
            1 => [p - 1; 24],
            _ => r.limbs_mod(p),
        };
        let mut got = a.map(bb);
        baby_bear::poseidon2::permute_24(&mut got);
        let want = ref24.permute(a.map(P3BabyBear::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }
}

#[test]
fn koala_bear_matches_plonky3() {
    let mut r = Rng(21);
    let p = koala_bear::P;
    for _ in 0..N {
        let (a, b) = (r.limb_mod(p), r.limb_mod(p));
        let (x, y) = (P3KoalaBear::from_u32(a), P3KoalaBear::from_u32(b));
        assert_eq!(kb(a).add(kb(b)).get(), (x + y).as_canonical_u32());
        assert_eq!(kb(a).sub(kb(b)).get(), (x - y).as_canonical_u32());
        assert_eq!(kb(a).mul(kb(b)).get(), (x * y).as_canonical_u32());
        assert_eq!(kb(a).square().get(), (x * x).as_canonical_u32());
        assert_eq!(kb(a).neg().get(), (-x).as_canonical_u32());
        assert_eq!(KoalaBear::from_le_bytes(kb(a).to_le_bytes()), Some(kb(a)));
        assert_eq!(kb(a).to_monty(), x.to_unique_u32());
        assert_eq!(KoalaBear::from_monty(x.to_unique_u32()), Some(kb(a)));
        match kb(a).try_inv() {
            Some(inv) => {
                assert_eq!(inv.mul(kb(a)), KoalaBear::ONE);
                assert_eq!(inv.get(), x.try_inverse().unwrap().as_canonical_u32());
            }
            None => assert_eq!(a, 0),
        }
    }
    assert_eq!(
        KoalaBear::reduce(u64::MAX).get() as u64,
        u64::MAX % p as u64
    );
    for &(la, lb) in &[
        (0usize, 0usize),
        (0, 5),
        (5, 0),
        (1, 1),
        (2, 2),
        (3, 3),
        (4, 4),
        (5, 5),
        (6, 6),
        (7, 10),
        (10, 7),
        (100, 100),
    ] {
        let a: Vec<KoalaBear> = (0..la).map(|_| kb(r.limb_mod(p))).collect();
        let b: Vec<KoalaBear> = (0..lb).map(|_| kb(r.limb_mod(p))).collect();
        let want = a
            .iter()
            .zip(&b)
            .fold(P3KoalaBear::ZERO, |acc, (x, y)| {
                acc + P3KoalaBear::from_u32(x.get()) * P3KoalaBear::from_u32(y.get())
            })
            .as_canonical_u32();
        assert_eq!(KoalaBear::dot_product(&a, &b).get(), want);
    }
    let maxv = [kb(p - 1); 7];
    let want_max = maxv
        .iter()
        .fold(P3KoalaBear::ZERO, |acc, x| {
            acc + P3KoalaBear::from_u32(x.get()) * P3KoalaBear::from_u32(x.get())
        })
        .as_canonical_u32();
    assert_eq!(KoalaBear::dot_product(&maxv, &maxv).get(), want_max);
}

#[test]
fn koala_bear_ext4_matches_plonky3() {
    type P3Ext = BinomialExtensionField<P3KoalaBear, 4>;
    let mut r = Rng(22);
    let p = koala_bear::P;
    let to_p3 = |a: [u32; 4]| P3Ext::from_basis_coefficients_fn(|i| P3KoalaBear::from_u32(a[i]));
    let from_p3 = |e: P3Ext| -> [u32; 4] {
        let c: &[P3KoalaBear] = e.as_basis_coefficients_slice();
        [
            c[0].as_canonical_u32(),
            c[1].as_canonical_u32(),
            c[2].as_canonical_u32(),
            c[3].as_canonical_u32(),
        ]
    };
    for k in 0..N {
        let (a, b): ([u32; 4], [u32; 4]) = match k {
            0 => ([0; 4], [0; 4]),
            1 => ([p - 1; 4], [p - 1; 4]),
            _ => (r.limbs_mod(p), r.limbs_mod(p)),
        };
        let s = r.limb_mod(p);
        let (x, y) = (to_p3(a), to_p3(b));
        assert_eq!(kb4(a).add(kb4(b)).coords().map(|v| v.get()), from_p3(x + y));
        assert_eq!(kb4(a).sub(kb4(b)).coords().map(|v| v.get()), from_p3(x - y));
        assert_eq!(kb4(a).neg().coords().map(|v| v.get()), from_p3(-x));
        assert_eq!(kb4(a).mul(kb4(b)).coords().map(|v| v.get()), from_p3(x * y));
        assert_eq!(kb4(a).square().coords().map(|v| v.get()), from_p3(x * x));
        assert_eq!(
            kb4(a).mul_base(kb(s)).coords().map(|v| v.get()),
            from_p3(x * P3KoalaBear::from_u32(s))
        );
        assert_eq!(
            KoalaBearExt4::from_le_bytes(&kb4(a).to_le_bytes()),
            Some(kb4(a))
        );
        if k < 5_000 {
            match kb4(a).try_inv() {
                Some(inv) => {
                    assert_eq!(inv.mul(kb4(a)), KoalaBearExt4::ONE);
                    assert_eq!(
                        inv.coords().map(|v| v.get()),
                        from_p3(x.try_inverse().unwrap())
                    );
                }
                None => assert_eq!(a, [0; 4]),
            }
        }
    }
}

#[test]
fn koala_bear_poseidon2_matches_plonky3() {
    let p = koala_bear::P;
    let ref16 = default_koalabear_poseidon2_16();
    let mut r = Rng(23);
    for k in 0..20_000 {
        let a: [u32; 16] = match k {
            0 => [0; 16],
            1 => [p - 1; 16],
            _ => r.limbs_mod(p),
        };
        let mut got = a.map(kb);
        koala_bear::poseidon2::permute_16(&mut got);
        let want = ref16.permute(a.map(P3KoalaBear::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }

    let ref24 = default_koalabear_poseidon2_24();
    for k in 0..20_000 {
        let a: [u32; 24] = match k {
            0 => [0; 24],
            1 => [p - 1; 24],
            _ => r.limbs_mod(p),
        };
        let mut got = a.map(kb);
        koala_bear::poseidon2::permute_24(&mut got);
        let want = ref24.permute(a.map(P3KoalaBear::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }
}

#[test]
fn decoders_reject_non_canonical_limbs() {
    assert_eq!(M31::from_le_bytes(P.to_le_bytes()), None);
    assert_eq!(M31::from_le_bytes((P - 1).to_le_bytes()), M31::new(P - 1));
    for i in 0..4 {
        let mut b = [0u8; 16];
        b[4 * i..4 * i + 4].copy_from_slice(&P.to_le_bytes());
        assert_eq!(Qm31::from_le_bytes(&b), None);
    }
    for i in 0..5 {
        let mut b = [0u8; 20];
        b[4 * i..4 * i + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(Quintic::from_le_bytes(&b), None);
    }

    let bp = baby_bear::P;
    assert_eq!(BabyBear::from_le_bytes(bp.to_le_bytes()), None);
    assert_eq!(BabyBear::from_monty(bp), None);
    assert_eq!(BabyBear::from_monty(u32::MAX), None);
    assert_eq!(
        BabyBear::from_le_bytes((bp - 1).to_le_bytes()),
        BabyBear::new(bp - 1)
    );
    for i in 0..4 {
        let mut b = [0u8; 16];
        b[4 * i..4 * i + 4].copy_from_slice(&bp.to_le_bytes());
        assert_eq!(BabyBearExt4::from_le_bytes(&b), None);
    }

    let kp = koala_bear::P;
    assert_eq!(KoalaBear::from_le_bytes(kp.to_le_bytes()), None);
    assert_eq!(KoalaBear::from_monty(kp), None);
    assert_eq!(KoalaBear::from_monty(u32::MAX), None);
    assert_eq!(
        KoalaBear::from_le_bytes((kp - 1).to_le_bytes()),
        KoalaBear::new(kp - 1)
    );
    for i in 0..4 {
        let mut b = [0u8; 16];
        b[4 * i..4 * i + 4].copy_from_slice(&kp.to_le_bytes());
        assert_eq!(KoalaBearExt4::from_le_bytes(&b), None);
    }
}

#[test]
fn sponge_and_compress_smoke() {
    let d1 = BabyBear::reduce(1);
    let d2 = BabyBear::reduce(2);
    let h0 = baby_bear::poseidon2::w16::hash(d1, &[]);
    let h1 = baby_bear::poseidon2::w16::hash(d1, &[d1, d2]);
    assert_ne!(h0, h1);
    let c16 = baby_bear::poseidon2::w16::compress(&h0, &h1);
    assert_ne!(c16, h0);
    let h24 = baby_bear::poseidon2::w24::hash(d1, &[d1; 20]);
    let c24 = baby_bear::poseidon2::w24::compress(d2, &h24, &h0);
    assert_ne!(c24, h24);

    let kd1 = KoalaBear::reduce(1);
    let kd2 = KoalaBear::reduce(2);
    let kh0 = koala_bear::poseidon2::w16::hash(kd1, &[]);
    let kh1 = koala_bear::poseidon2::w16::hash(kd1, &[kd1, kd2]);
    assert_ne!(kh0, kh1);
    let kc16 = koala_bear::poseidon2::w16::compress(&kh0, &kh1);
    assert_ne!(kc16, kh0);
    let kh24 = koala_bear::poseidon2::w24::hash(kd1, &[kd1; 20]);
    let kc24 = koala_bear::poseidon2::w24::compress(kd2, &kh24, &kh0);
    assert_ne!(kc24, kh24);
}

#[test]
fn baby_bear_fri_and_sumcheck_kernels_match_plonky3() {
    type P3Ext = BinomialExtensionField<P3BabyBear, 4>;
    let mut r = Rng(31);
    let p = baby_bear::P;
    let to_p3 = |a: [u32; 4]| P3Ext::from_basis_coefficients_fn(|i| P3BabyBear::from_u32(a[i]));
    let from_p3 = |e: P3Ext| -> [u32; 4] {
        let c: &[P3BabyBear] = e.as_basis_coefficients_slice();
        [
            c[0].as_canonical_u32(),
            c[1].as_canonical_u32(),
            c[2].as_canonical_u32(),
            c[3].as_canonical_u32(),
        ]
    };

    // 100,000 random + edge checks for base try_inv, Ext4 try_inv, and Ext4 bytes.
    for k in 0..100_000usize {
        let v = match k {
            0 => 0,
            1 => 1,
            2 => p - 1,
            _ => r.limb_mod(p),
        };
        let pv = P3BabyBear::from_u32(v);
        match bb(v).try_inv() {
            Some(inv) => assert_eq!(inv.get(), pv.try_inverse().unwrap().as_canonical_u32()),
            None => assert_eq!(v, 0),
        }
        let a: [u32; 4] = match k {
            0 => [0; 4],
            1 => [1, 0, 0, 0],
            2 => [p - 1; 4],
            3 => [0, 1, 0, 0],
            4 => [0, 0, p - 1, 0],
            5 => [0, 0, 0, p - 1],
            _ => r.limbs_mod(p),
        };
        let x = to_p3(a);
        assert_eq!(
            BabyBearExt4::from_le_bytes(&bb4(a).to_le_bytes()),
            Some(bb4(a))
        );
        match bb4(a).try_inv() {
            Some(inv) => assert_eq!(
                inv.coords().map(|c| c.get()),
                from_p3(x.try_inverse().unwrap())
            ),
            None => assert_eq!(a, [0; 4]),
        }
    }

    // Base batch_inv: empty, short scratch, zero element, lengths 1..65, and 100k total.
    let mut empty: [BabyBear; 0] = [];
    let mut empty_s: [BabyBear; 0] = [];
    assert!(BabyBear::batch_inv(&mut empty, &mut empty_s));
    let orig3 = [bb(1), bb(2), bb(3)];
    let mut v3 = orig3;
    let mut short_s = [BabyBear::ZERO; 2];
    assert!(!BabyBear::batch_inv(&mut v3, &mut short_s));
    assert_eq!(v3, orig3);
    for zpos in 0..5 {
        let mut vals = [bb(1), bb(2), bb(3), bb(4), bb(5)];
        vals[zpos] = BabyBear::ZERO;
        let saved = vals;
        let mut scratch = [BabyBear::ZERO; 5];
        assert!(!BabyBear::batch_inv(&mut vals, &mut scratch));
        assert_eq!(vals, saved);
    }
    for n in [1usize, 2, 3, 4, 5, 7, 8, 9, 15, 16, 31, 32, 64, 1000] {
        let mut vals: Vec<BabyBear> = (0..n)
            .map(|i| {
                bb(if i == 0 {
                    p - 1
                } else {
                    (r.limb_mod(p - 1)) + 1
                })
            })
            .collect();
        let orig = vals.clone();
        let mut scratch = vec![BabyBear::ZERO; n + 2];
        assert!(BabyBear::batch_inv(&mut vals, &mut scratch));
        for (a, inv) in orig.iter().zip(&vals) {
            assert_eq!(a.mul(*inv), BabyBear::ONE);
            assert_eq!(
                inv.get(),
                P3BabyBear::from_u32(a.get())
                    .try_inverse()
                    .unwrap()
                    .as_canonical_u32()
            );
        }
    }

    // Ext4 batch_inv: empty, short scratch, zero element, lengths 1..65, 1000.
    let mut e_empty: [BabyBearExt4; 0] = [];
    let mut e_empty_s: [BabyBearExt4; 0] = [];
    assert!(BabyBearExt4::batch_inv(&mut e_empty, &mut e_empty_s));
    let e_orig = [
        bb4([1, 2, 3, 4]),
        bb4([5, 6, 7, 8]),
        bb4([p - 1, 0, p - 1, 0]),
    ];
    let mut ev3 = e_orig;
    let mut es2 = [BabyBearExt4::ZERO; 2];
    assert!(!BabyBearExt4::batch_inv(&mut ev3, &mut es2));
    assert_eq!(ev3, e_orig);
    for zpos in 0..4 {
        let mut vals = [
            bb4([1, 2, 3, 4]),
            bb4([0, 1, 0, 0]),
            bb4([0, 0, 1, 0]),
            bb4([p - 1; 4]),
        ];
        vals[zpos] = BabyBearExt4::ZERO;
        let saved = vals;
        let mut scratch = [BabyBearExt4::ZERO; 4];
        assert!(!BabyBearExt4::batch_inv(&mut vals, &mut scratch));
        assert_eq!(vals, saved);
    }
    for n in [1usize, 2, 3, 4, 5, 8, 16, 64, 500] {
        let mut vals: Vec<BabyBearExt4> = (0..n)
            .map(|i| {
                let mut limbs = if i == 0 {
                    [p - 1; 4]
                } else if i == 1 {
                    [0, 1, 0, 0]
                } else {
                    r.limbs_mod(p)
                };
                if limbs == [0; 4] {
                    limbs[0] = 1;
                }
                bb4(limbs)
            })
            .collect();
        let orig = vals.clone();
        let mut scratch = vec![BabyBearExt4::ZERO; n + 1];
        assert!(BabyBearExt4::batch_inv(&mut vals, &mut scratch));
        for (a, inv) in orig.iter().zip(&vals) {
            assert_eq!(a.mul(*inv), BabyBearExt4::ONE);
            let want = from_p3(to_p3(a.coords().map(|c| c.get())).try_inverse().unwrap());
            assert_eq!(inv.coords().map(|c| c.get()), want);
        }
    }

    // Base eval_poly and Ext4 eval_poly across lengths 0..20 and 100.
    for n in [0usize, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 64, 100] {
        for edge in 0..4 {
            let coeffs: Vec<BabyBear> = (0..n)
                .map(|_| {
                    bb(if edge == 0 {
                        p - 1
                    } else if edge == 1 {
                        0
                    } else {
                        r.limb_mod(p)
                    })
                })
                .collect();
            let x = bb(match edge {
                0 => p - 1,
                1 => 0,
                2 => 1,
                _ => r.limb_mod(p),
            });
            let px = P3BabyBear::from_u32(x.get());
            let mut want = P3BabyBear::ZERO;
            for c in coeffs.iter().rev() {
                want = want * px + P3BabyBear::from_u32(c.get());
            }
            assert_eq!(
                BabyBear::eval_poly(&coeffs, x).get(),
                want.as_canonical_u32()
            );

            let ecoeffs: Vec<BabyBearExt4> = (0..n)
                .map(|_| {
                    bb4(if edge == 0 {
                        [p - 1; 4]
                    } else if edge == 1 {
                        [0; 4]
                    } else {
                        r.limbs_mod(p)
                    })
                })
                .collect();
            let ex = bb4(match edge {
                0 => [p - 1; 4],
                1 => [0; 4],
                2 => [1, 0, 0, 0],
                _ => r.limbs_mod(p),
            });
            let pex = to_p3(ex.coords().map(|c| c.get()));
            let mut ewant = P3Ext::ZERO;
            for c in ecoeffs.iter().rev() {
                ewant = ewant * pex + to_p3(c.coords().map(|v| v.get()));
            }
            assert_eq!(
                BabyBearExt4::eval_poly(&ecoeffs, ex)
                    .coords()
                    .map(|c| c.get()),
                from_p3(ewant)
            );
        }
    }

    // Ext4 dot_base and dot_product across mismatched, short, long, and P-1 edge slices.
    for &(la, lb) in &[
        (0usize, 0usize),
        (0, 5),
        (5, 0),
        (1, 1),
        (2, 2),
        (3, 3),
        (4, 4),
        (5, 5),
        (7, 11),
        (11, 7),
        (8, 8),
        (15, 15),
        (16, 16),
        (17, 17),
        (100, 100),
    ] {
        let ea: Vec<BabyBearExt4> = (0..la).map(|_| bb4(r.limbs_mod(p))).collect();
        let eb: Vec<BabyBearExt4> = (0..lb).map(|_| bb4(r.limbs_mod(p))).collect();
        let sb: Vec<BabyBear> = (0..lb).map(|_| bb(r.limb_mod(p))).collect();
        let want_db = ea.iter().zip(&sb).fold(P3Ext::ZERO, |acc, (x, y)| {
            acc + to_p3(x.coords().map(|c| c.get())) * P3BabyBear::from_u32(y.get())
        });
        assert_eq!(
            BabyBearExt4::dot_base(&ea, &sb).coords().map(|c| c.get()),
            from_p3(want_db)
        );
        let want_dp = ea.iter().zip(&eb).fold(P3Ext::ZERO, |acc, (x, y)| {
            acc + to_p3(x.coords().map(|c| c.get())) * to_p3(y.coords().map(|c| c.get()))
        });
        assert_eq!(
            BabyBearExt4::dot_product(&ea, &eb)
                .coords()
                .map(|c| c.get()),
            from_p3(want_dp)
        );
    }
    let emax = [bb4([p - 1; 4]); 17];
    let smax = [bb(p - 1); 17];
    let want_db_max = emax.iter().zip(&smax).fold(P3Ext::ZERO, |acc, (x, y)| {
        acc + to_p3(x.coords().map(|c| c.get())) * P3BabyBear::from_u32(y.get())
    });
    assert_eq!(
        BabyBearExt4::dot_base(&emax, &smax)
            .coords()
            .map(|c| c.get()),
        from_p3(want_db_max)
    );
    let want_dp_max = emax.iter().zip(&emax).fold(P3Ext::ZERO, |acc, (x, y)| {
        acc + to_p3(x.coords().map(|c| c.get())) * to_p3(y.coords().map(|c| c.get()))
    });
    assert_eq!(
        BabyBearExt4::dot_product(&emax, &emax)
            .coords()
            .map(|c| c.get()),
        from_p3(want_dp_max)
    );
}

#[test]
fn koala_bear_fri_and_sumcheck_kernels_match_plonky3() {
    type P3Ext = BinomialExtensionField<P3KoalaBear, 4>;
    let mut r = Rng(32);
    let p = koala_bear::P;
    let to_p3 = |a: [u32; 4]| P3Ext::from_basis_coefficients_fn(|i| P3KoalaBear::from_u32(a[i]));
    let from_p3 = |e: P3Ext| -> [u32; 4] {
        let c: &[P3KoalaBear] = e.as_basis_coefficients_slice();
        [
            c[0].as_canonical_u32(),
            c[1].as_canonical_u32(),
            c[2].as_canonical_u32(),
            c[3].as_canonical_u32(),
        ]
    };

    for k in 0..100_000usize {
        let v = match k {
            0 => 0,
            1 => 1,
            2 => p - 1,
            _ => r.limb_mod(p),
        };
        let pv = P3KoalaBear::from_u32(v);
        match kb(v).try_inv() {
            Some(inv) => assert_eq!(inv.get(), pv.try_inverse().unwrap().as_canonical_u32()),
            None => assert_eq!(v, 0),
        }
        let a: [u32; 4] = match k {
            0 => [0; 4],
            1 => [1, 0, 0, 0],
            2 => [p - 1; 4],
            3 => [0, 1, 0, 0],
            4 => [0, 0, p - 1, 0],
            5 => [0, 0, 0, p - 1],
            _ => r.limbs_mod(p),
        };
        let x = to_p3(a);
        assert_eq!(
            KoalaBearExt4::from_le_bytes(&kb4(a).to_le_bytes()),
            Some(kb4(a))
        );
        match kb4(a).try_inv() {
            Some(inv) => assert_eq!(
                inv.coords().map(|c| c.get()),
                from_p3(x.try_inverse().unwrap())
            ),
            None => assert_eq!(a, [0; 4]),
        }
    }

    let mut empty: [KoalaBear; 0] = [];
    let mut empty_s: [KoalaBear; 0] = [];
    assert!(KoalaBear::batch_inv(&mut empty, &mut empty_s));
    let orig3 = [kb(1), kb(2), kb(3)];
    let mut v3 = orig3;
    let mut short_s = [KoalaBear::ZERO; 2];
    assert!(!KoalaBear::batch_inv(&mut v3, &mut short_s));
    assert_eq!(v3, orig3);
    for zpos in 0..5 {
        let mut vals = [kb(1), kb(2), kb(3), kb(4), kb(5)];
        vals[zpos] = KoalaBear::ZERO;
        let saved = vals;
        let mut scratch = [KoalaBear::ZERO; 5];
        assert!(!KoalaBear::batch_inv(&mut vals, &mut scratch));
        assert_eq!(vals, saved);
    }
    for n in [1usize, 2, 3, 4, 5, 7, 8, 9, 15, 16, 31, 32, 64, 1000] {
        let mut vals: Vec<KoalaBear> = (0..n)
            .map(|i| {
                kb(if i == 0 {
                    p - 1
                } else {
                    (r.limb_mod(p - 1)) + 1
                })
            })
            .collect();
        let orig = vals.clone();
        let mut scratch = vec![KoalaBear::ZERO; n + 2];
        assert!(KoalaBear::batch_inv(&mut vals, &mut scratch));
        for (a, inv) in orig.iter().zip(&vals) {
            assert_eq!(a.mul(*inv), KoalaBear::ONE);
            assert_eq!(
                inv.get(),
                P3KoalaBear::from_u32(a.get())
                    .try_inverse()
                    .unwrap()
                    .as_canonical_u32()
            );
        }
    }

    let mut e_empty: [KoalaBearExt4; 0] = [];
    let mut e_empty_s: [KoalaBearExt4; 0] = [];
    assert!(KoalaBearExt4::batch_inv(&mut e_empty, &mut e_empty_s));
    let e_orig = [
        kb4([1, 2, 3, 4]),
        kb4([5, 6, 7, 8]),
        kb4([p - 1, 0, p - 1, 0]),
    ];
    let mut ev3 = e_orig;
    let mut es2 = [KoalaBearExt4::ZERO; 2];
    assert!(!KoalaBearExt4::batch_inv(&mut ev3, &mut es2));
    assert_eq!(ev3, e_orig);
    for zpos in 0..4 {
        let mut vals = [
            kb4([1, 2, 3, 4]),
            kb4([0, 1, 0, 0]),
            kb4([0, 0, 1, 0]),
            kb4([p - 1; 4]),
        ];
        vals[zpos] = KoalaBearExt4::ZERO;
        let saved = vals;
        let mut scratch = [KoalaBearExt4::ZERO; 4];
        assert!(!KoalaBearExt4::batch_inv(&mut vals, &mut scratch));
        assert_eq!(vals, saved);
    }
    for n in [1usize, 2, 3, 4, 5, 8, 16, 64, 500] {
        let mut vals: Vec<KoalaBearExt4> = (0..n)
            .map(|i| {
                let mut limbs = if i == 0 {
                    [p - 1; 4]
                } else if i == 1 {
                    [0, 1, 0, 0]
                } else {
                    r.limbs_mod(p)
                };
                if limbs == [0; 4] {
                    limbs[0] = 1;
                }
                kb4(limbs)
            })
            .collect();
        let orig = vals.clone();
        let mut scratch = vec![KoalaBearExt4::ZERO; n + 1];
        assert!(KoalaBearExt4::batch_inv(&mut vals, &mut scratch));
        for (a, inv) in orig.iter().zip(&vals) {
            assert_eq!(a.mul(*inv), KoalaBearExt4::ONE);
            let want = from_p3(to_p3(a.coords().map(|c| c.get())).try_inverse().unwrap());
            assert_eq!(inv.coords().map(|c| c.get()), want);
        }
    }

    for n in [0usize, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 64, 100] {
        for edge in 0..4 {
            let coeffs: Vec<KoalaBear> = (0..n)
                .map(|_| {
                    kb(if edge == 0 {
                        p - 1
                    } else if edge == 1 {
                        0
                    } else {
                        r.limb_mod(p)
                    })
                })
                .collect();
            let x = kb(match edge {
                0 => p - 1,
                1 => 0,
                2 => 1,
                _ => r.limb_mod(p),
            });
            let px = P3KoalaBear::from_u32(x.get());
            let mut want = P3KoalaBear::ZERO;
            for c in coeffs.iter().rev() {
                want = want * px + P3KoalaBear::from_u32(c.get());
            }
            assert_eq!(
                KoalaBear::eval_poly(&coeffs, x).get(),
                want.as_canonical_u32()
            );

            let ecoeffs: Vec<KoalaBearExt4> = (0..n)
                .map(|_| {
                    kb4(if edge == 0 {
                        [p - 1; 4]
                    } else if edge == 1 {
                        [0; 4]
                    } else {
                        r.limbs_mod(p)
                    })
                })
                .collect();
            let ex = kb4(match edge {
                0 => [p - 1; 4],
                1 => [0; 4],
                2 => [1, 0, 0, 0],
                _ => r.limbs_mod(p),
            });
            let pex = to_p3(ex.coords().map(|c| c.get()));
            let mut ewant = P3Ext::ZERO;
            for c in ecoeffs.iter().rev() {
                ewant = ewant * pex + to_p3(c.coords().map(|v| v.get()));
            }
            assert_eq!(
                KoalaBearExt4::eval_poly(&ecoeffs, ex)
                    .coords()
                    .map(|c| c.get()),
                from_p3(ewant)
            );
        }
    }

    for &(la, lb) in &[
        (0usize, 0usize),
        (0, 5),
        (5, 0),
        (1, 1),
        (2, 2),
        (3, 3),
        (4, 4),
        (5, 5),
        (7, 11),
        (11, 7),
        (8, 8),
        (15, 15),
        (16, 16),
        (17, 17),
        (100, 100),
    ] {
        let ea: Vec<KoalaBearExt4> = (0..la).map(|_| kb4(r.limbs_mod(p))).collect();
        let eb: Vec<KoalaBearExt4> = (0..lb).map(|_| kb4(r.limbs_mod(p))).collect();
        let sb: Vec<KoalaBear> = (0..lb).map(|_| kb(r.limb_mod(p))).collect();
        let want_db = ea.iter().zip(&sb).fold(P3Ext::ZERO, |acc, (x, y)| {
            acc + to_p3(x.coords().map(|c| c.get())) * P3KoalaBear::from_u32(y.get())
        });
        assert_eq!(
            KoalaBearExt4::dot_base(&ea, &sb).coords().map(|c| c.get()),
            from_p3(want_db)
        );
        let want_dp = ea.iter().zip(&eb).fold(P3Ext::ZERO, |acc, (x, y)| {
            acc + to_p3(x.coords().map(|c| c.get())) * to_p3(y.coords().map(|c| c.get()))
        });
        assert_eq!(
            KoalaBearExt4::dot_product(&ea, &eb)
                .coords()
                .map(|c| c.get()),
            from_p3(want_dp)
        );
    }
    let emax = [kb4([p - 1; 4]); 17];
    let smax = [kb(p - 1); 17];
    let want_db_max = emax.iter().zip(&smax).fold(P3Ext::ZERO, |acc, (x, y)| {
        acc + to_p3(x.coords().map(|c| c.get())) * P3KoalaBear::from_u32(y.get())
    });
    assert_eq!(
        KoalaBearExt4::dot_base(&emax, &smax)
            .coords()
            .map(|c| c.get()),
        from_p3(want_db_max)
    );
    let want_dp_max = emax.iter().zip(&emax).fold(P3Ext::ZERO, |acc, (x, y)| {
        acc + to_p3(x.coords().map(|c| c.get())) * to_p3(y.coords().map(|c| c.get()))
    });
    assert_eq!(
        KoalaBearExt4::dot_product(&emax, &emax)
            .coords()
            .map(|c| c.get()),
        from_p3(want_dp_max)
    );
}

#[test]
fn baby_bear_wide_and_batch_inv_into_100k() {
    use solmath_fields::BabyBearExt4Wide;
    type P3Ext = BinomialExtensionField<P3BabyBear, 4>;
    let to_p3 =
        |a: [u32; 4]| P3Ext::from_basis_coefficients_slice(&a.map(P3BabyBear::from_u32)).unwrap();
    let from_p3 = |e: P3Ext| -> [u32; 4] {
        let s = BasedVectorSpace::<P3BabyBear>::as_basis_coefficients_slice(&e);
        core::array::from_fn(|i| s[i].as_canonical_u32())
    };
    let p = baby_bear::P;
    let p64 = p as u64;
    let mut r = Rng(0xbb02_0200);

    // Wide constructor bounds
    assert_eq!(BabyBearExt4Wide::new(p64, 0, 0, 0), None);
    assert_eq!(BabyBearExt4Wide::new(0, p64, 0, 0), None);
    assert_eq!(BabyBearExt4Wide::new(0, 0, p64, 0), None);
    assert_eq!(BabyBearExt4Wide::new(0, 0, 0, p64), None);
    assert_eq!(
        BabyBearExt4Wide::new(0, 0, 0, 0),
        Some(BabyBearExt4Wide::ZERO)
    );
    assert_eq!(
        BabyBearExt4Wide::new(1, 0, 0, 0),
        Some(BabyBearExt4Wide::ONE)
    );
    assert_eq!(BabyBearExt4Wide::from_base(bb(7)).coords(), [7, 0, 0, 0]);

    let edges = [0u32, 1, 2, p - 2, p - 1];
    for &x in &edges {
        for &y in &edges {
            let bx = bb(x);
            let by = bb(y);
            let px = P3BabyBear::from_u32(x);
            let py = P3BabyBear::from_u32(y);
            assert_eq!(
                BabyBear::add_wide(x as u64, y as u64),
                bx.add(by).get() as u64
            );
            assert_eq!(
                BabyBear::sub_wide(x as u64, y as u64),
                bx.sub(by).get() as u64
            );
            assert_eq!(
                BabyBear::mul_wide(x as u64, y as u64),
                bx.mul(by).get() as u64
            );
            assert_eq!(
                BabyBear::add_wide(x as u64, y as u64),
                (px + py).as_canonical_u32() as u64
            );
            assert_eq!(
                BabyBear::sub_wide(x as u64, y as u64),
                (px - py).as_canonical_u32() as u64
            );
            assert_eq!(
                BabyBear::mul_wide(x as u64, y as u64),
                (px * py).as_canonical_u32() as u64
            );
        }
    }

    for _ in 0..N {
        let a_arr = r.limbs_mod(p);
        let b_arr = r.limbs_mod(p);
        let s = r.limb_mod(p);
        let a = bb4(a_arr);
        let b = bb4(b_arr);
        let bs = bb(s);
        let wa = BabyBearExt4Wide::from_ext4(a);
        let wb = BabyBearExt4Wide::from_ext4(b);
        assert_eq!(wa.to_ext4(), a);
        assert_eq!(
            BabyBearExt4Wide::new(
                a_arr[0] as u64,
                a_arr[1] as u64,
                a_arr[2] as u64,
                a_arr[3] as u64
            ),
            Some(wa)
        );
        assert_eq!(
            BabyBear::add_wide(a_arr[0] as u64, b_arr[0] as u64),
            a.coords()[0].add(b.coords()[0]).get() as u64
        );
        assert_eq!(
            BabyBear::sub_wide(a_arr[0] as u64, b_arr[0] as u64),
            a.coords()[0].sub(b.coords()[0]).get() as u64
        );
        assert_eq!(
            BabyBear::mul_wide(a_arr[0] as u64, b_arr[0] as u64),
            a.coords()[0].mul(b.coords()[0]).get() as u64
        );

        let pa = to_p3(a_arr);
        let pb = to_p3(b_arr);
        let ps = P3BabyBear::from_u32(s);
        assert_eq!(wa.add(wb).to_ext4(), a.add(b));
        assert_eq!(wa.sub(wb).to_ext4(), a.sub(b));
        assert_eq!(wa.neg().to_ext4(), a.neg());
        assert_eq!(wa.mul(wb).to_ext4(), a.mul(b));
        assert_eq!(wa.square().to_ext4(), a.square());
        assert_eq!(wa.mul_base(s as u64).to_ext4(), a.mul_base(bs));

        assert_eq!(
            wa.add(wb).to_ext4().coords().map(|c| c.get()),
            from_p3(pa + pb)
        );
        assert_eq!(
            wa.sub(wb).to_ext4().coords().map(|c| c.get()),
            from_p3(pa - pb)
        );
        assert_eq!(wa.neg().to_ext4().coords().map(|c| c.get()), from_p3(-pa));
        assert_eq!(
            wa.mul(wb).to_ext4().coords().map(|c| c.get()),
            from_p3(pa * pb)
        );
        assert_eq!(
            wa.square().to_ext4().coords().map(|c| c.get()),
            from_p3(pa * pa)
        );
        assert_eq!(
            wa.mul_base(s as u64).to_ext4().coords().map(|c| c.get()),
            from_p3(pa * ps)
        );
    }

    // batch_inv_into for BabyBear and BabyBearExt4
    let mut empty_out: [BabyBear; 0] = [];
    let mut non_empty_out = [BabyBear::ZERO; 1];
    assert!(BabyBear::batch_inv_into(&[], &mut empty_out));
    assert!(!BabyBear::batch_inv_into(&[], &mut non_empty_out));
    assert!(!BabyBear::batch_inv_into(
        &[bb(3), bb(5)],
        &mut non_empty_out
    ));

    let mut e_empty_out: [BabyBearExt4; 0] = [];
    let mut e_non_empty_out = [BabyBearExt4::ZERO; 1];
    assert!(BabyBearExt4::batch_inv_into(&[], &mut e_empty_out));
    assert!(!BabyBearExt4::batch_inv_into(&[], &mut e_non_empty_out));
    assert!(!BabyBearExt4::batch_inv_into(
        &[BabyBearExt4::ONE, BabyBearExt4::ONE],
        &mut e_non_empty_out
    ));

    for len in [1usize, 2, 3, 4, 5, 7, 8, 16, 63, 64, 65, 200] {
        let xs: Vec<BabyBear> = (0..len)
            .map(|_| {
                let v = r.limb_mod(p);
                bb(if v == 0 { 1 } else { v })
            })
            .collect();
        let mut out = vec![BabyBear::ZERO; len];
        let mut inp = xs.clone();
        let mut scratch = vec![BabyBear::ZERO; len];
        assert!(BabyBear::batch_inv_into(&xs, &mut out));
        assert!(BabyBear::batch_inv(&mut inp, &mut scratch));
        assert_eq!(out, inp);
        for i in 0..len {
            assert_eq!(xs[i].mul(out[i]), BabyBear::ONE);
        }
        let mut with_zero = xs.clone();
        with_zero[len / 2] = BabyBear::ZERO;
        assert!(!BabyBear::batch_inv_into(&with_zero, &mut out));

        let exs: Vec<BabyBearExt4> = (0..len)
            .map(|_| {
                let mut l = r.limbs_mod(p);
                if l == [0; 4] {
                    l[0] = 1;
                }
                bb4(l)
            })
            .collect();
        let mut eout = vec![BabyBearExt4::ZERO; len];
        let mut einp = exs.clone();
        let mut escratch = vec![BabyBearExt4::ZERO; len];
        assert!(BabyBearExt4::batch_inv_into(&exs, &mut eout));
        assert!(BabyBearExt4::batch_inv(&mut einp, &mut escratch));
        assert_eq!(eout, einp);
        for i in 0..len {
            assert_eq!(exs[i].mul(eout[i]), BabyBearExt4::ONE);
        }
        let mut ezero = exs.clone();
        ezero[len / 2] = BabyBearExt4::ZERO;
        assert!(!BabyBearExt4::batch_inv_into(&ezero, &mut eout));
    }

    // 100,000 elements through batch_inv_into for both BabyBear and BabyBearExt4
    let big: Vec<BabyBear> = (0..N)
        .map(|_| {
            let v = r.limb_mod(p);
            bb(if v == 0 { 1 } else { v })
        })
        .collect();
    let mut big_out = vec![BabyBear::ZERO; N];
    assert!(BabyBear::batch_inv_into(&big, &mut big_out));
    for i in 0..N {
        assert_eq!(big[i].mul(big_out[i]), BabyBear::ONE);
    }
    let ebig: Vec<BabyBearExt4> = (0..N)
        .map(|_| {
            let mut l = r.limbs_mod(p);
            if l == [0; 4] {
                l[0] = 1;
            }
            bb4(l)
        })
        .collect();
    let mut ebig_out = vec![BabyBearExt4::ZERO; N];
    assert!(BabyBearExt4::batch_inv_into(&ebig, &mut ebig_out));
    for i in 0..N {
        assert_eq!(ebig[i].mul(ebig_out[i]), BabyBearExt4::ONE);
    }
}

#[test]
fn koala_bear_wide_and_batch_inv_into_100k() {
    use solmath_fields::KoalaBearExt4Wide;
    type P3Ext = BinomialExtensionField<P3KoalaBear, 4>;
    let to_p3 =
        |a: [u32; 4]| P3Ext::from_basis_coefficients_slice(&a.map(P3KoalaBear::from_u32)).unwrap();
    let from_p3 = |e: P3Ext| -> [u32; 4] {
        let s = BasedVectorSpace::<P3KoalaBear>::as_basis_coefficients_slice(&e);
        core::array::from_fn(|i| s[i].as_canonical_u32())
    };
    let p = koala_bear::P;
    let p64 = p as u64;
    let mut r = Rng(0x7b02_0200);

    // Wide constructor bounds
    assert_eq!(KoalaBearExt4Wide::new(p64, 0, 0, 0), None);
    assert_eq!(KoalaBearExt4Wide::new(0, p64, 0, 0), None);
    assert_eq!(KoalaBearExt4Wide::new(0, 0, p64, 0), None);
    assert_eq!(KoalaBearExt4Wide::new(0, 0, 0, p64), None);
    assert_eq!(
        KoalaBearExt4Wide::new(0, 0, 0, 0),
        Some(KoalaBearExt4Wide::ZERO)
    );
    assert_eq!(
        KoalaBearExt4Wide::new(1, 0, 0, 0),
        Some(KoalaBearExt4Wide::ONE)
    );
    assert_eq!(KoalaBearExt4Wide::from_base(kb(7)).coords(), [7, 0, 0, 0]);

    let edges = [0u32, 1, 2, p - 2, p - 1];
    for &x in &edges {
        for &y in &edges {
            let bx = kb(x);
            let by = kb(y);
            let px = P3KoalaBear::from_u32(x);
            let py = P3KoalaBear::from_u32(y);
            assert_eq!(
                KoalaBear::add_wide(x as u64, y as u64),
                bx.add(by).get() as u64
            );
            assert_eq!(
                KoalaBear::sub_wide(x as u64, y as u64),
                bx.sub(by).get() as u64
            );
            assert_eq!(
                KoalaBear::mul_wide(x as u64, y as u64),
                bx.mul(by).get() as u64
            );
            assert_eq!(
                KoalaBear::add_wide(x as u64, y as u64),
                (px + py).as_canonical_u32() as u64
            );
            assert_eq!(
                KoalaBear::sub_wide(x as u64, y as u64),
                (px - py).as_canonical_u32() as u64
            );
            assert_eq!(
                KoalaBear::mul_wide(x as u64, y as u64),
                (px * py).as_canonical_u32() as u64
            );
        }
    }

    for _ in 0..N {
        let a_arr = r.limbs_mod(p);
        let b_arr = r.limbs_mod(p);
        let s = r.limb_mod(p);
        let a = kb4(a_arr);
        let b = kb4(b_arr);
        let bs = kb(s);
        let wa = KoalaBearExt4Wide::from_ext4(a);
        let wb = KoalaBearExt4Wide::from_ext4(b);
        assert_eq!(wa.to_ext4(), a);
        assert_eq!(
            KoalaBearExt4Wide::new(
                a_arr[0] as u64,
                a_arr[1] as u64,
                a_arr[2] as u64,
                a_arr[3] as u64
            ),
            Some(wa)
        );
        assert_eq!(
            KoalaBear::add_wide(a_arr[0] as u64, b_arr[0] as u64),
            a.coords()[0].add(b.coords()[0]).get() as u64
        );
        assert_eq!(
            KoalaBear::sub_wide(a_arr[0] as u64, b_arr[0] as u64),
            a.coords()[0].sub(b.coords()[0]).get() as u64
        );
        assert_eq!(
            KoalaBear::mul_wide(a_arr[0] as u64, b_arr[0] as u64),
            a.coords()[0].mul(b.coords()[0]).get() as u64
        );

        let pa = to_p3(a_arr);
        let pb = to_p3(b_arr);
        let ps = P3KoalaBear::from_u32(s);
        assert_eq!(wa.add(wb).to_ext4(), a.add(b));
        assert_eq!(wa.sub(wb).to_ext4(), a.sub(b));
        assert_eq!(wa.neg().to_ext4(), a.neg());
        assert_eq!(wa.mul(wb).to_ext4(), a.mul(b));
        assert_eq!(wa.square().to_ext4(), a.square());
        assert_eq!(wa.mul_base(s as u64).to_ext4(), a.mul_base(bs));

        assert_eq!(
            wa.add(wb).to_ext4().coords().map(|c| c.get()),
            from_p3(pa + pb)
        );
        assert_eq!(
            wa.sub(wb).to_ext4().coords().map(|c| c.get()),
            from_p3(pa - pb)
        );
        assert_eq!(wa.neg().to_ext4().coords().map(|c| c.get()), from_p3(-pa));
        assert_eq!(
            wa.mul(wb).to_ext4().coords().map(|c| c.get()),
            from_p3(pa * pb)
        );
        assert_eq!(
            wa.square().to_ext4().coords().map(|c| c.get()),
            from_p3(pa * pa)
        );
        assert_eq!(
            wa.mul_base(s as u64).to_ext4().coords().map(|c| c.get()),
            from_p3(pa * ps)
        );
    }

    // batch_inv_into for KoalaBear and KoalaBearExt4
    let mut empty_out: [KoalaBear; 0] = [];
    let mut non_empty_out = [KoalaBear::ZERO; 1];
    assert!(KoalaBear::batch_inv_into(&[], &mut empty_out));
    assert!(!KoalaBear::batch_inv_into(&[], &mut non_empty_out));
    assert!(!KoalaBear::batch_inv_into(
        &[kb(3), kb(5)],
        &mut non_empty_out
    ));

    let mut e_empty_out: [KoalaBearExt4; 0] = [];
    let mut e_non_empty_out = [KoalaBearExt4::ZERO; 1];
    assert!(KoalaBearExt4::batch_inv_into(&[], &mut e_empty_out));
    assert!(!KoalaBearExt4::batch_inv_into(&[], &mut e_non_empty_out));
    assert!(!KoalaBearExt4::batch_inv_into(
        &[KoalaBearExt4::ONE, KoalaBearExt4::ONE],
        &mut e_non_empty_out
    ));

    for len in [1usize, 2, 3, 4, 5, 7, 8, 16, 63, 64, 65, 200] {
        let xs: Vec<KoalaBear> = (0..len)
            .map(|_| {
                let v = r.limb_mod(p);
                kb(if v == 0 { 1 } else { v })
            })
            .collect();
        let mut out = vec![KoalaBear::ZERO; len];
        let mut inp = xs.clone();
        let mut scratch = vec![KoalaBear::ZERO; len];
        assert!(KoalaBear::batch_inv_into(&xs, &mut out));
        assert!(KoalaBear::batch_inv(&mut inp, &mut scratch));
        assert_eq!(out, inp);
        for i in 0..len {
            assert_eq!(xs[i].mul(out[i]), KoalaBear::ONE);
        }
        let mut with_zero = xs.clone();
        with_zero[len / 2] = KoalaBear::ZERO;
        assert!(!KoalaBear::batch_inv_into(&with_zero, &mut out));

        let exs: Vec<KoalaBearExt4> = (0..len)
            .map(|_| {
                let mut l = r.limbs_mod(p);
                if l == [0; 4] {
                    l[0] = 1;
                }
                kb4(l)
            })
            .collect();
        let mut eout = vec![KoalaBearExt4::ZERO; len];
        let mut einp = exs.clone();
        let mut escratch = vec![KoalaBearExt4::ZERO; len];
        assert!(KoalaBearExt4::batch_inv_into(&exs, &mut eout));
        assert!(KoalaBearExt4::batch_inv(&mut einp, &mut escratch));
        assert_eq!(eout, einp);
        for i in 0..len {
            assert_eq!(exs[i].mul(eout[i]), KoalaBearExt4::ONE);
        }
        let mut ezero = exs.clone();
        ezero[len / 2] = KoalaBearExt4::ZERO;
        assert!(!KoalaBearExt4::batch_inv_into(&ezero, &mut eout));
    }

    // 100,000 elements through batch_inv_into for both KoalaBear and KoalaBearExt4
    let big: Vec<KoalaBear> = (0..N)
        .map(|_| {
            let v = r.limb_mod(p);
            kb(if v == 0 { 1 } else { v })
        })
        .collect();
    let mut big_out = vec![KoalaBear::ZERO; N];
    assert!(KoalaBear::batch_inv_into(&big, &mut big_out));
    for i in 0..N {
        assert_eq!(big[i].mul(big_out[i]), KoalaBear::ONE);
    }
    let ebig: Vec<KoalaBearExt4> = (0..N)
        .map(|_| {
            let mut l = r.limbs_mod(p);
            if l == [0; 4] {
                l[0] = 1;
            }
            kb4(l)
        })
        .collect();
    let mut ebig_out = vec![KoalaBearExt4::ZERO; N];
    assert!(KoalaBearExt4::batch_inv_into(&ebig, &mut ebig_out));
    for i in 0..N {
        assert_eq!(ebig[i].mul(ebig_out[i]), KoalaBearExt4::ONE);
    }
}

fn gl(x: u64) -> Goldilocks {
    Goldilocks::new(x).unwrap()
}

fn gl2(a: [u64; 2]) -> GoldilocksExt2 {
    GoldilocksExt2::new(gl(a[0]), gl(a[1]))
}

fn gl5(a: [u64; 5]) -> GoldilocksExt5 {
    GoldilocksExt5::new(gl(a[0]), gl(a[1]), gl(a[2]), gl(a[3]), gl(a[4]))
}

impl Rng {
    fn limb_gl(&mut self) -> u64 {
        let p = goldilocks::P;
        match self.next() % 16 {
            0 => 0,
            1 => 1,
            2 => p - 1,
            3 => p - 2,
            4 => 0xFFFF_FFFF,
            5 => 0x1_0000_0000,
            6 => 0xFFFF_FFFE_FFFF_FFFF,
            7 => 1u64 << 63,
            _ => self.next() % p,
        }
    }
    fn limbs_gl<const K: usize>(&mut self) -> [u64; K] {
        core::array::from_fn(|_| self.limb_gl())
    }
}

#[test]
fn goldilocks_matches_plonky3() {
    let mut r = Rng(101);
    let p = goldilocks::P;
    assert_eq!(p, P3Goldilocks::ORDER_U64);
    let edges = [
        0u64,
        1,
        2,
        3,
        7,
        0xFFFF_FFFF,
        0x1_0000_0000,
        1u64 << 61,
        1u64 << 62,
        1u64 << 63,
        p - 2,
        p - 1,
    ];
    for &a in &edges {
        for &b in &edges {
            let (x, y) = (P3Goldilocks::new(a), P3Goldilocks::new(b));
            assert_eq!(gl(a).add(gl(b)).get(), (x + y).as_canonical_u64());
            assert_eq!(gl(a).sub(gl(b)).get(), (x - y).as_canonical_u64());
            assert_eq!(gl(a).mul(gl(b)).get(), (x * y).as_canonical_u64());
        }
        let x = P3Goldilocks::new(a);
        assert_eq!(gl(a).square().get(), (x * x).as_canonical_u64());
        assert_eq!(gl(a).neg().get(), (-x).as_canonical_u64());
        let p3_bytes: Vec<u8> = x.into_bytes().into_iter().collect();
        assert_eq!(gl(a).to_le_bytes().as_slice(), p3_bytes.as_slice());
        assert_eq!(Goldilocks::from_le_bytes(gl(a).to_le_bytes()), Some(gl(a)));
        match gl(a).try_inv() {
            Some(inv) => {
                assert_eq!(inv.mul(gl(a)), Goldilocks::ONE);
                assert_eq!(inv.get(), x.try_inverse().unwrap().as_canonical_u64());
            }
            None => assert_eq!(a, 0),
        }
    }
    for &bad in &[p, p + 1, u64::MAX - 1, u64::MAX] {
        assert_eq!(Goldilocks::new(bad), None);
        assert_eq!(Goldilocks::from_le_bytes(bad.to_le_bytes()), None);
        assert_eq!(Goldilocks::reduce(bad).get(), bad % p);
    }

    for _ in 0..N {
        let (a, b) = (r.limb_gl(), r.limb_gl());
        let (x, y) = (P3Goldilocks::new(a), P3Goldilocks::new(b));
        assert_eq!(gl(a).add(gl(b)).get(), (x + y).as_canonical_u64());
        assert_eq!(gl(a).sub(gl(b)).get(), (x - y).as_canonical_u64());
        assert_eq!(gl(a).mul(gl(b)).get(), (x * y).as_canonical_u64());
        assert_eq!(gl(a).square().get(), (x * x).as_canonical_u64());
        assert_eq!(gl(a).neg().get(), (-x).as_canonical_u64());
        assert_eq!(Goldilocks::from_le_bytes(gl(a).to_le_bytes()), Some(gl(a)));
        let e = match r.next() % 8 {
            0 => 0,
            1 => 1,
            2 => 2,
            3 => 7,
            4 => p - 1,
            5 => p - 2,
            6 => u64::MAX,
            _ => r.next(),
        };
        assert_eq!(gl(a).pow(e).get(), x.exp_u64(e).as_canonical_u64());
        match gl(a).try_inv() {
            Some(inv) => {
                assert_eq!(inv.mul(gl(a)), Goldilocks::ONE);
                assert_eq!(inv.get(), x.try_inverse().unwrap().as_canonical_u64());
            }
            None => assert_eq!(a, 0),
        }
    }

    // sum, dot_product, eval_poly, batch_inv
    for &(la, lb) in &[
        (0usize, 0usize),
        (0, 5),
        (5, 0),
        (1, 1),
        (2, 2),
        (3, 3),
        (4, 4),
        (5, 5),
        (7, 11),
        (11, 7),
        (8, 8),
        (15, 15),
        (16, 16),
        (17, 17),
        (100, 100),
        (1000, 1000),
    ] {
        let a: Vec<Goldilocks> = (0..la).map(|_| gl(r.limb_gl())).collect();
        let b: Vec<Goldilocks> = (0..lb).map(|_| gl(r.limb_gl())).collect();
        let want_sum: P3Goldilocks = a.iter().map(|v| P3Goldilocks::new(v.get())).sum();
        assert_eq!(Goldilocks::sum(&a).get(), want_sum.as_canonical_u64());
        let want_dot: P3Goldilocks = a
            .iter()
            .zip(&b)
            .map(|(u, v)| P3Goldilocks::new(u.get()) * P3Goldilocks::new(v.get()))
            .sum();
        assert_eq!(
            Goldilocks::dot_product(&a, &b).get(),
            want_dot.as_canonical_u64()
        );
    }
    let amax = vec![gl(p - 1); 1000];
    let want_sum_max: P3Goldilocks = amax.iter().map(|v| P3Goldilocks::new(v.get())).sum();
    assert_eq!(
        Goldilocks::sum(&amax).get(),
        want_sum_max.as_canonical_u64()
    );
    let want_dot_max: P3Goldilocks = amax
        .iter()
        .map(|v| P3Goldilocks::new(v.get()) * P3Goldilocks::new(v.get()))
        .sum();
    assert_eq!(
        Goldilocks::dot_product(&amax, &amax).get(),
        want_dot_max.as_canonical_u64()
    );

    for n in [0usize, 1, 2, 3, 4, 5, 7, 8, 16, 64, 100] {
        for edge in 0..4 {
            let coeffs: Vec<Goldilocks> = (0..n)
                .map(|_| {
                    gl(match edge {
                        0 => p - 1,
                        1 => 0,
                        _ => r.limb_gl(),
                    })
                })
                .collect();
            let x = gl(match edge {
                0 => p - 1,
                1 => 0,
                2 => 1,
                _ => r.limb_gl(),
            });
            let px = P3Goldilocks::new(x.get());
            let mut want = P3Goldilocks::ZERO;
            for c in coeffs.iter().rev() {
                want = want * px + P3Goldilocks::new(c.get());
            }
            assert_eq!(
                Goldilocks::eval_poly(&coeffs, x).get(),
                want.as_canonical_u64()
            );
        }
    }

    let mut empty: [Goldilocks; 0] = [];
    let mut empty_s: [Goldilocks; 0] = [];
    assert!(Goldilocks::batch_inv(&mut empty, &mut empty_s));
    let orig3 = [gl(3), gl(7), gl(p - 1)];
    let mut v3 = orig3;
    let mut s2 = [Goldilocks::ZERO; 2];
    assert!(!Goldilocks::batch_inv(&mut v3, &mut s2));
    assert_eq!(v3, orig3);
    for zpos in 0..5 {
        let mut vals = [gl(3), gl(7), gl(11), gl(p - 1), gl(1)];
        vals[zpos] = Goldilocks::ZERO;
        let saved = vals;
        let mut scratch = [Goldilocks::ZERO; 5];
        assert!(!Goldilocks::batch_inv(&mut vals, &mut scratch));
        assert_eq!(vals, saved);
    }
    for n in [1usize, 2, 3, 4, 5, 8, 16, 64, 500] {
        let mut vals: Vec<Goldilocks> = (0..n)
            .map(|i| {
                let mut v = if i == 0 { p - 1 } else { r.limb_gl() };
                if v == 0 {
                    v = 1;
                }
                gl(v)
            })
            .collect();
        let orig = vals.clone();
        let mut scratch = vec![Goldilocks::ZERO; n + 2];
        assert!(Goldilocks::batch_inv(&mut vals, &mut scratch));
        for (a, inv) in orig.iter().zip(&vals) {
            assert_eq!(a.mul(*inv), Goldilocks::ONE);
            assert_eq!(
                inv.get(),
                P3Goldilocks::new(a.get())
                    .try_inverse()
                    .unwrap()
                    .as_canonical_u64()
            );
        }
    }
}

#[test]
fn goldilocks_ext2_matches_plonky3() {
    type P3Ext2 = BinomialExtensionField<P3Goldilocks, 2>;
    assert_eq!(
        goldilocks::W2.get(),
        <P3Goldilocks as BinomiallyExtendable<2>>::W.as_canonical_u64()
    );
    let to_p3 = |a: [u64; 2]| P3Ext2::new(a.map(P3Goldilocks::new));
    let from_p3 = |x: P3Ext2| -> [u64; 2] {
        let s: &[P3Goldilocks] = x.as_basis_coefficients_slice();
        [s[0].as_canonical_u64(), s[1].as_canonical_u64()]
    };
    let mut r = Rng(102);
    let p = goldilocks::P;

    for k_idx in 0..N {
        let (a, b) = (r.limbs_gl::<2>(), r.limbs_gl::<2>());
        let k = r.limb_gl();
        let (x, y) = (to_p3(a), to_p3(b));
        assert_eq!(
            gl2(a).add(gl2(b)).coords().map(Goldilocks::get),
            from_p3(x + y)
        );
        assert_eq!(
            gl2(a).sub(gl2(b)).coords().map(Goldilocks::get),
            from_p3(x - y)
        );
        assert_eq!(gl2(a).neg().coords().map(Goldilocks::get), from_p3(-x));
        assert_eq!(
            gl2(a).mul(gl2(b)).coords().map(Goldilocks::get),
            from_p3(x * y)
        );
        assert_eq!(
            gl2(a).square().coords().map(Goldilocks::get),
            from_p3(x * x)
        );
        assert_eq!(
            gl2(a).mul_base(gl(k)).coords().map(Goldilocks::get),
            from_p3(x * P3Goldilocks::new(k))
        );
        assert_eq!(
            GoldilocksExt2::from_base(gl(k))
                .coords()
                .map(Goldilocks::get),
            from_p3(P3Ext2::from(P3Goldilocks::new(k)))
        );
        let bytes = gl2(a).to_le_bytes();
        if k_idx < 1_000 {
            let p3_bytes: Vec<u8> = x.into_bytes().into_iter().collect();
            assert_eq!(bytes.as_slice(), p3_bytes.as_slice());
        }
        assert_eq!(GoldilocksExt2::from_le_bytes(&bytes), Some(gl2(a)));
        match gl2(a).try_inv() {
            Some(inv) => {
                assert_eq!(inv.mul(gl2(a)), GoldilocksExt2::ONE);
                assert_eq!(
                    inv.coords().map(Goldilocks::get),
                    from_p3(x.try_inverse().unwrap())
                );
            }
            None => assert_eq!(a, [0, 0]),
        }
    }
    // Non-canonical byte rejection
    let mut bad = [0u8; 16];
    bad[0..8].copy_from_slice(&p.to_le_bytes());
    assert_eq!(GoldilocksExt2::from_le_bytes(&bad), None);
    let mut bad2 = [0u8; 16];
    bad2[8..16].copy_from_slice(&p.to_le_bytes());
    assert_eq!(GoldilocksExt2::from_le_bytes(&bad2), None);

    // dot_base, dot_product, eval_poly, batch_inv
    for &(la, lb) in &[
        (0usize, 0usize),
        (0, 5),
        (5, 0),
        (1, 1),
        (2, 2),
        (4, 4),
        (7, 11),
        (17, 17),
        (100, 100),
    ] {
        let ea: Vec<GoldilocksExt2> = (0..la).map(|_| gl2(r.limbs_gl())).collect();
        let eb: Vec<GoldilocksExt2> = (0..lb).map(|_| gl2(r.limbs_gl())).collect();
        let sb: Vec<Goldilocks> = (0..lb).map(|_| gl(r.limb_gl())).collect();
        let want_db = ea.iter().zip(&sb).fold(P3Ext2::ZERO, |acc, (u, v)| {
            acc + to_p3(u.coords().map(Goldilocks::get)) * P3Goldilocks::new(v.get())
        });
        assert_eq!(
            GoldilocksExt2::dot_base(&ea, &sb)
                .coords()
                .map(Goldilocks::get),
            from_p3(want_db)
        );
        let want_dp = ea.iter().zip(&eb).fold(P3Ext2::ZERO, |acc, (u, v)| {
            acc + to_p3(u.coords().map(Goldilocks::get)) * to_p3(v.coords().map(Goldilocks::get))
        });
        assert_eq!(
            GoldilocksExt2::dot_product(&ea, &eb)
                .coords()
                .map(Goldilocks::get),
            from_p3(want_dp)
        );
    }
    for n in [0usize, 1, 2, 4, 8, 32, 64] {
        let coeffs: Vec<GoldilocksExt2> = (0..n).map(|_| gl2(r.limbs_gl())).collect();
        let x = gl2(r.limbs_gl());
        let px = to_p3(x.coords().map(Goldilocks::get));
        let mut want = P3Ext2::ZERO;
        for c in coeffs.iter().rev() {
            want = want * px + to_p3(c.coords().map(Goldilocks::get));
        }
        assert_eq!(
            GoldilocksExt2::eval_poly(&coeffs, x)
                .coords()
                .map(Goldilocks::get),
            from_p3(want)
        );
    }
    let mut e_empty: [GoldilocksExt2; 0] = [];
    let mut s_empty: [GoldilocksExt2; 0] = [];
    assert!(GoldilocksExt2::batch_inv(&mut e_empty, &mut s_empty));
    for zpos in 0..4 {
        let mut vals = [gl2([1, 2]), gl2([0, 1]), gl2([p - 1, p - 1]), gl2([7, 3])];
        vals[zpos] = GoldilocksExt2::ZERO;
        let saved = vals;
        let mut scratch = [GoldilocksExt2::ZERO; 4];
        assert!(!GoldilocksExt2::batch_inv(&mut vals, &mut scratch));
        assert_eq!(vals, saved);
    }
    for n in [1usize, 2, 4, 8, 64, 200] {
        let mut vals: Vec<GoldilocksExt2> = (0..n)
            .map(|i| {
                let mut l = if i == 0 { [p - 1, p - 1] } else { r.limbs_gl() };
                if l == [0, 0] {
                    l[0] = 1;
                }
                gl2(l)
            })
            .collect();
        let orig = vals.clone();
        let mut scratch = vec![GoldilocksExt2::ZERO; n + 1];
        assert!(GoldilocksExt2::batch_inv(&mut vals, &mut scratch));
        for (a, inv) in orig.iter().zip(&vals) {
            assert_eq!(a.mul(*inv), GoldilocksExt2::ONE);
            let want = from_p3(
                to_p3(a.coords().map(Goldilocks::get))
                    .try_inverse()
                    .unwrap(),
            );
            assert_eq!(inv.coords().map(Goldilocks::get), want);
        }
    }
}

#[test]
fn goldilocks_ext5_matches_plonky3() {
    type P3Ext5 = BinomialExtensionField<P3Goldilocks, 5>;
    assert_eq!(
        goldilocks::W5.get(),
        <P3Goldilocks as BinomiallyExtendable<5>>::W.as_canonical_u64()
    );
    let to_p3 = |a: [u64; 5]| P3Ext5::new(a.map(P3Goldilocks::new));
    let from_p3 = |x: P3Ext5| -> [u64; 5] {
        let s: &[P3Goldilocks] = x.as_basis_coefficients_slice();
        [
            s[0].as_canonical_u64(),
            s[1].as_canonical_u64(),
            s[2].as_canonical_u64(),
            s[3].as_canonical_u64(),
            s[4].as_canonical_u64(),
        ]
    };
    let mut r = Rng(103);
    let p = goldilocks::P;

    for k_idx in 0..N {
        let (a, b) = (r.limbs_gl::<5>(), r.limbs_gl::<5>());
        let k = r.limb_gl();
        let (x, y) = (to_p3(a), to_p3(b));
        assert_eq!(
            gl5(a).add(gl5(b)).coords().map(Goldilocks::get),
            from_p3(x + y)
        );
        assert_eq!(
            gl5(a).sub(gl5(b)).coords().map(Goldilocks::get),
            from_p3(x - y)
        );
        assert_eq!(gl5(a).neg().coords().map(Goldilocks::get), from_p3(-x));
        assert_eq!(
            gl5(a).mul(gl5(b)).coords().map(Goldilocks::get),
            from_p3(x * y)
        );
        assert_eq!(
            gl5(a).square().coords().map(Goldilocks::get),
            from_p3(x * x)
        );
        assert_eq!(
            gl5(a).mul_base(gl(k)).coords().map(Goldilocks::get),
            from_p3(x * P3Goldilocks::new(k))
        );
        assert_eq!(
            GoldilocksExt5::from_base(gl(k))
                .coords()
                .map(Goldilocks::get),
            from_p3(P3Ext5::from(P3Goldilocks::new(k)))
        );
        let bytes = gl5(a).to_le_bytes();
        if k_idx < 1_000 {
            let p3_bytes: Vec<u8> = x.into_bytes().into_iter().collect();
            assert_eq!(bytes.as_slice(), p3_bytes.as_slice());
        }
        assert_eq!(GoldilocksExt5::from_le_bytes(&bytes), Some(gl5(a)));
        match gl5(a).try_inv() {
            Some(inv) => {
                assert_eq!(inv.mul(gl5(a)), GoldilocksExt5::ONE);
                assert_eq!(
                    inv.coords().map(Goldilocks::get),
                    from_p3(x.try_inverse().unwrap())
                );
            }
            None => assert_eq!(a, [0; 5]),
        }
    }
    for limb in 0..5 {
        let mut bad = [0u8; 40];
        bad[8 * limb..8 * limb + 8].copy_from_slice(&p.to_le_bytes());
        assert_eq!(GoldilocksExt5::from_le_bytes(&bad), None);
    }

    for &(la, lb) in &[
        (0usize, 0usize),
        (0, 5),
        (5, 0),
        (1, 1),
        (2, 2),
        (4, 4),
        (7, 11),
        (17, 17),
        (64, 64),
    ] {
        let ea: Vec<GoldilocksExt5> = (0..la).map(|_| gl5(r.limbs_gl())).collect();
        let eb: Vec<GoldilocksExt5> = (0..lb).map(|_| gl5(r.limbs_gl())).collect();
        let sb: Vec<Goldilocks> = (0..lb).map(|_| gl(r.limb_gl())).collect();
        let want_db = ea.iter().zip(&sb).fold(P3Ext5::ZERO, |acc, (u, v)| {
            acc + to_p3(u.coords().map(Goldilocks::get)) * P3Goldilocks::new(v.get())
        });
        assert_eq!(
            GoldilocksExt5::dot_base(&ea, &sb)
                .coords()
                .map(Goldilocks::get),
            from_p3(want_db)
        );
        let want_dp = ea.iter().zip(&eb).fold(P3Ext5::ZERO, |acc, (u, v)| {
            acc + to_p3(u.coords().map(Goldilocks::get)) * to_p3(v.coords().map(Goldilocks::get))
        });
        assert_eq!(
            GoldilocksExt5::dot_product(&ea, &eb)
                .coords()
                .map(Goldilocks::get),
            from_p3(want_dp)
        );
    }
    for n in [0usize, 1, 2, 4, 8, 32, 64] {
        let coeffs: Vec<GoldilocksExt5> = (0..n).map(|_| gl5(r.limbs_gl())).collect();
        let x = gl5(r.limbs_gl());
        let px = to_p3(x.coords().map(Goldilocks::get));
        let mut want = P3Ext5::ZERO;
        for c in coeffs.iter().rev() {
            want = want * px + to_p3(c.coords().map(Goldilocks::get));
        }
        assert_eq!(
            GoldilocksExt5::eval_poly(&coeffs, x)
                .coords()
                .map(Goldilocks::get),
            from_p3(want)
        );
    }
    let mut e_empty: [GoldilocksExt5; 0] = [];
    let mut s_empty: [GoldilocksExt5; 0] = [];
    assert!(GoldilocksExt5::batch_inv(&mut e_empty, &mut s_empty));
    for zpos in 0..4 {
        let mut vals = [
            gl5([1, 2, 3, 4, 5]),
            gl5([0, 1, 0, 0, 0]),
            gl5([p - 1; 5]),
            gl5([7, 3, 1, 0, 2]),
        ];
        vals[zpos] = GoldilocksExt5::ZERO;
        let saved = vals;
        let mut scratch = [GoldilocksExt5::ZERO; 4];
        assert!(!GoldilocksExt5::batch_inv(&mut vals, &mut scratch));
        assert_eq!(vals, saved);
    }
    for n in [1usize, 2, 4, 8, 64] {
        let mut vals: Vec<GoldilocksExt5> = (0..n)
            .map(|i| {
                let mut l = if i == 0 { [p - 1; 5] } else { r.limbs_gl() };
                if l == [0; 5] {
                    l[0] = 1;
                }
                gl5(l)
            })
            .collect();
        let orig = vals.clone();
        let mut scratch = vec![GoldilocksExt5::ZERO; n + 1];
        assert!(GoldilocksExt5::batch_inv(&mut vals, &mut scratch));
        for (a, inv) in orig.iter().zip(&vals) {
            assert_eq!(a.mul(*inv), GoldilocksExt5::ONE);
            let want = from_p3(
                to_p3(a.coords().map(Goldilocks::get))
                    .try_inverse()
                    .unwrap(),
            );
            assert_eq!(inv.coords().map(Goldilocks::get), want);
        }
    }
}

#[test]
fn goldilocks_poseidon2_matches_plonky3() {
    let p = goldilocks::P;
    let p8 = default_goldilocks_poseidon2_8();
    let p12 = default_goldilocks_poseidon2_12();
    let p16 = default_goldilocks_poseidon2_16();
    let mut r = Rng(104);

    for k in 0..20_000 {
        let a: [u64; 8] = match k {
            0 => [0; 8],
            1 => [p - 1; 8],
            2 => [0, 1, 2, 3, 4, 5, 6, 7],
            _ => r.limbs_gl(),
        };
        let mut got = a.map(gl);
        goldilocks::poseidon2::permute_8(&mut got);
        let want = p8.permute(a.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|x| x.as_canonical_u64()));
    }
    for k in 0..20_000 {
        let a: [u64; 12] = match k {
            0 => [0; 12],
            1 => [p - 1; 12],
            2 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            _ => r.limbs_gl(),
        };
        let mut got = a.map(gl);
        goldilocks::poseidon2::permute_12(&mut got);
        let want = p12.permute(a.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|x| x.as_canonical_u64()));
    }
    for k in 0..20_000 {
        let a: [u64; 16] = match k {
            0 => [0; 16],
            1 => [p - 1; 16],
            2 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
            _ => r.limbs_gl(),
        };
        let mut got = a.map(gl);
        goldilocks::poseidon2::permute_16(&mut got);
        let want = p16.permute(a.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|x| x.as_canonical_u64()));
    }

    // Verify compress against Plonky3 TruncatedPermutation (w8) and direct permute definitions (w8/w12/w16)
    let l: [Goldilocks; 4] = r.limbs_gl::<4>().map(gl);
    let ri: [Goldilocks; 4] = r.limbs_gl::<4>().map(gl);
    let dom = gl(r.limb_gl());
    {
        let p3_comp8 = TruncatedPermutation::<_, 2, 4, 8>::new(p8.clone());
        let want_p3 = p3_comp8.compress([
            l.map(|v| P3Goldilocks::new(v.get())),
            ri.map(|v| P3Goldilocks::new(v.get())),
        ]);
        assert_eq!(
            goldilocks::poseidon2::w8::compress(&l, &ri).map(Goldilocks::get),
            want_p3.map(|x| x.as_canonical_u64())
        );
        let mut st = [l[0], l[1], l[2], l[3], ri[0], ri[1], ri[2], ri[3]];
        goldilocks::poseidon2::w8::permute(&mut st);
        assert_eq!(
            goldilocks::poseidon2::w8::compress(&l, &ri),
            [st[0], st[1], st[2], st[3]]
        );
    }
    {
        let mut st_p3 = [P3Goldilocks::ZERO; 12];
        for j in 0..4 {
            st_p3[j] = P3Goldilocks::new(l[j].get());
            st_p3[4 + j] = P3Goldilocks::new(ri[j].get());
        }
        st_p3[11] = P3Goldilocks::new(dom.get());
        let want_p3 = p12.permute(st_p3);
        assert_eq!(
            goldilocks::poseidon2::w12::compress(dom, &l, &ri).map(Goldilocks::get),
            [
                want_p3[0].as_canonical_u64(),
                want_p3[1].as_canonical_u64(),
                want_p3[2].as_canonical_u64(),
                want_p3[3].as_canonical_u64(),
            ]
        );
    }
    {
        let mut st_p3 = [P3Goldilocks::ZERO; 16];
        for j in 0..4 {
            st_p3[j] = P3Goldilocks::new(l[j].get());
            st_p3[4 + j] = P3Goldilocks::new(ri[j].get());
        }
        st_p3[15] = P3Goldilocks::new(dom.get());
        let want_p3 = p16.permute(st_p3);
        assert_eq!(
            goldilocks::poseidon2::w16::compress(dom, &l, &ri).map(Goldilocks::get),
            [
                want_p3[0].as_canonical_u64(),
                want_p3[1].as_canonical_u64(),
                want_p3[2].as_canonical_u64(),
                want_p3[3].as_canonical_u64(),
            ]
        );
    }
    for len in [0usize, 1, 3, 4, 5, 8, 9, 12, 13, 25] {
        let inp: Vec<Goldilocks> = (0..len).map(|_| gl(r.limb_gl())).collect();
        // w8
        let mut st8 = [Goldilocks::ZERO; 8];
        st8[4] = dom;
        st8[5] = Goldilocks::reduce(len as u64);
        if inp.is_empty() {
            goldilocks::poseidon2::w8::permute(&mut st8);
        } else {
            for ch in inp.chunks(4) {
                for (j, &v) in ch.iter().enumerate() {
                    st8[j] = st8[j].add(v);
                }
                goldilocks::poseidon2::w8::permute(&mut st8);
            }
        }
        assert_eq!(
            goldilocks::poseidon2::w8::hash(dom, &inp),
            [st8[0], st8[1], st8[2], st8[3]]
        );
        // w12
        let mut st12 = [Goldilocks::ZERO; 12];
        st12[8] = dom;
        st12[9] = Goldilocks::reduce(len as u64);
        if inp.is_empty() {
            goldilocks::poseidon2::w12::permute(&mut st12);
        } else {
            for ch in inp.chunks(8) {
                for (j, &v) in ch.iter().enumerate() {
                    st12[j] = st12[j].add(v);
                }
                goldilocks::poseidon2::w12::permute(&mut st12);
            }
        }
        assert_eq!(
            goldilocks::poseidon2::w12::hash(dom, &inp),
            [st12[0], st12[1], st12[2], st12[3]]
        );
        // w16
        let mut st16 = [Goldilocks::ZERO; 16];
        st16[12] = dom;
        st16[13] = Goldilocks::reduce(len as u64);
        if inp.is_empty() {
            goldilocks::poseidon2::w16::permute(&mut st16);
        } else {
            for ch in inp.chunks(12) {
                for (j, &v) in ch.iter().enumerate() {
                    st16[j] = st16[j].add(v);
                }
                goldilocks::poseidon2::w16::permute(&mut st16);
            }
        }
        assert_eq!(
            goldilocks::poseidon2::w16::hash(dom, &inp),
            [st16[0], st16[1], st16[2], st16[3]]
        );
    }
}

#[test]
fn goldilocks_batch_inv_into_matches_batch_inv() {
    let mut r = Rng(2027);
    // Base Goldilocks
    let mut empty_out: [Goldilocks; 0] = [];
    let mut one_out = [Goldilocks::ZERO; 1];
    assert!(Goldilocks::batch_inv_into(&[], &mut empty_out));
    assert!(!Goldilocks::batch_inv_into(&[], &mut one_out));
    assert!(!Goldilocks::batch_inv_into(&[gl(3), gl(5)], &mut one_out));
    for len in [1usize, 2, 3, 7, 16, 64] {
        let xs: Vec<Goldilocks> = (0..len)
            .map(|_| {
                let v = r.limb_gl();
                gl(if v == 0 { 1 } else { v })
            })
            .collect();
        let mut out = vec![Goldilocks::ZERO; len];
        let mut inp = xs.clone();
        let mut scratch = vec![Goldilocks::ZERO; len];
        assert!(Goldilocks::batch_inv_into(&xs, &mut out));
        assert!(Goldilocks::batch_inv(&mut inp, &mut scratch));
        assert_eq!(out, inp);
        for i in 0..len {
            assert_eq!(xs[i].mul(out[i]), Goldilocks::ONE);
        }
        let mut with_zero = xs.clone();
        with_zero[len / 2] = Goldilocks::ZERO;
        assert!(!Goldilocks::batch_inv_into(&with_zero, &mut out));
    }

    // GoldilocksExt2
    let mut e2_empty: [GoldilocksExt2; 0] = [];
    let mut e2_one = [GoldilocksExt2::ZERO; 1];
    assert!(GoldilocksExt2::batch_inv_into(&[], &mut e2_empty));
    assert!(!GoldilocksExt2::batch_inv_into(&[], &mut e2_one));
    assert!(!GoldilocksExt2::batch_inv_into(
        &[GoldilocksExt2::ONE, GoldilocksExt2::ONE],
        &mut e2_one
    ));
    for len in [1usize, 2, 5, 16, 64] {
        let xs: Vec<GoldilocksExt2> = (0..len)
            .map(|_| {
                let mut l = r.limbs_gl::<2>();
                if l == [0; 2] {
                    l[0] = 1;
                }
                gl2(l)
            })
            .collect();
        let mut out = vec![GoldilocksExt2::ZERO; len];
        let mut inp = xs.clone();
        let mut scratch = vec![GoldilocksExt2::ZERO; len];
        assert!(GoldilocksExt2::batch_inv_into(&xs, &mut out));
        assert!(GoldilocksExt2::batch_inv(&mut inp, &mut scratch));
        assert_eq!(out, inp);
        for i in 0..len {
            assert_eq!(xs[i].mul(out[i]), GoldilocksExt2::ONE);
        }
        let mut with_zero = xs.clone();
        with_zero[len / 2] = GoldilocksExt2::ZERO;
        assert!(!GoldilocksExt2::batch_inv_into(&with_zero, &mut out));
    }

    // GoldilocksExt5
    let mut e5_empty: [GoldilocksExt5; 0] = [];
    let mut e5_one = [GoldilocksExt5::ZERO; 1];
    assert!(GoldilocksExt5::batch_inv_into(&[], &mut e5_empty));
    assert!(!GoldilocksExt5::batch_inv_into(&[], &mut e5_one));
    assert!(!GoldilocksExt5::batch_inv_into(
        &[GoldilocksExt5::ONE, GoldilocksExt5::ONE],
        &mut e5_one
    ));
    for len in [1usize, 2, 5, 16, 64] {
        let xs: Vec<GoldilocksExt5> = (0..len)
            .map(|_| {
                let mut l = r.limbs_gl::<5>();
                if l == [0; 5] {
                    l[0] = 1;
                }
                gl5(l)
            })
            .collect();
        let mut out = vec![GoldilocksExt5::ZERO; len];
        let mut inp = xs.clone();
        let mut scratch = vec![GoldilocksExt5::ZERO; len];
        assert!(GoldilocksExt5::batch_inv_into(&xs, &mut out));
        assert!(GoldilocksExt5::batch_inv(&mut inp, &mut scratch));
        assert_eq!(out, inp);
        for i in 0..len {
            assert_eq!(xs[i].mul(out[i]), GoldilocksExt5::ONE);
        }
        let mut with_zero = xs.clone();
        with_zero[len / 2] = GoldilocksExt5::ZERO;
        assert!(!GoldilocksExt5::batch_inv_into(&with_zero, &mut out));
    }
}

#[test]
fn poseidon2_compress_matches_plonky3_all_widths() {
    let mut r = Rng(0xc0de_0800);
    // Widths whose `compress` equals Plonky3 0.8.0 `TruncatedPermutation` directly.
    {
        let p3_bb16 = TruncatedPermutation::<_, 2, 8, 16>::new(default_babybear_poseidon2_16());
        for _ in 0..256 {
            let l: [u32; 8] = r.limbs_mod(baby_bear::P);
            let ri: [u32; 8] = r.limbs_mod(baby_bear::P);
            let want = p3_bb16
                .compress([l.map(P3BabyBear::from_u32), ri.map(P3BabyBear::from_u32)])
                .map(|x| x.as_canonical_u32());
            let got = baby_bear::poseidon2::w16::compress(&l.map(bb), &ri.map(bb))
                .map(BabyBear::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_kb16 = TruncatedPermutation::<_, 2, 8, 16>::new(default_koalabear_poseidon2_16());
        for _ in 0..256 {
            let l: [u32; 8] = r.limbs_mod(koala_bear::P);
            let ri: [u32; 8] = r.limbs_mod(koala_bear::P);
            let want = p3_kb16
                .compress([l.map(P3KoalaBear::from_u32), ri.map(P3KoalaBear::from_u32)])
                .map(|x| x.as_canonical_u32());
            let got = koala_bear::poseidon2::w16::compress(&l.map(kb), &ri.map(kb))
                .map(KoalaBear::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_gl8 = TruncatedPermutation::<_, 2, 4, 8>::new(default_goldilocks_poseidon2_8());
        for _ in 0..256 {
            let l: [u64; 4] = r.limbs_gl();
            let ri: [u64; 4] = r.limbs_gl();
            let want = p3_gl8
                .compress([l.map(P3Goldilocks::new), ri.map(P3Goldilocks::new)])
                .map(|x| x.as_canonical_u64());
            let got = goldilocks::poseidon2::w8::compress(&l.map(gl), &ri.map(gl))
                .map(Goldilocks::get);
            assert_eq!(got, want);
        }
    }
    // Domain-separated widths equal Plonky3 `TruncatedPermutation` when `domain == ZERO`.
    {
        let p3_m24 = TruncatedPermutation::<_, 2, 10, 24>::new(default_mersenne31_poseidon2_24());
        for _ in 0..128 {
            let l: [u32; 10] = r.limbs();
            let ri: [u32; 10] = r.limbs();
            let want = p3_m24
                .compress([l.map(Mersenne31::from_u32), ri.map(Mersenne31::from_u32)])
                .map(|x| x.as_canonical_u32());
            let got = poseidon2::compress(M31::ZERO, &l.map(m), &ri.map(m)).map(M31::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_bb24 = TruncatedPermutation::<_, 2, 8, 24>::new(default_babybear_poseidon2_24());
        for _ in 0..128 {
            let l: [u32; 8] = r.limbs_mod(baby_bear::P);
            let ri: [u32; 8] = r.limbs_mod(baby_bear::P);
            let want = p3_bb24
                .compress([l.map(P3BabyBear::from_u32), ri.map(P3BabyBear::from_u32)])
                .map(|x| x.as_canonical_u32());
            let got = baby_bear::poseidon2::w24::compress(BabyBear::ZERO, &l.map(bb), &ri.map(bb))
                .map(BabyBear::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_kb24 = TruncatedPermutation::<_, 2, 8, 24>::new(default_koalabear_poseidon2_24());
        for _ in 0..128 {
            let l: [u32; 8] = r.limbs_mod(koala_bear::P);
            let ri: [u32; 8] = r.limbs_mod(koala_bear::P);
            let want = p3_kb24
                .compress([l.map(P3KoalaBear::from_u32), ri.map(P3KoalaBear::from_u32)])
                .map(|x| x.as_canonical_u32());
            let got =
                koala_bear::poseidon2::w24::compress(KoalaBear::ZERO, &l.map(kb), &ri.map(kb))
                    .map(KoalaBear::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_gl12 = TruncatedPermutation::<_, 2, 4, 12>::new(default_goldilocks_poseidon2_12());
        for _ in 0..128 {
            let l: [u64; 4] = r.limbs_gl();
            let ri: [u64; 4] = r.limbs_gl();
            let want = p3_gl12
                .compress([l.map(P3Goldilocks::new), ri.map(P3Goldilocks::new)])
                .map(|x| x.as_canonical_u64());
            let got =
                goldilocks::poseidon2::w12::compress(Goldilocks::ZERO, &l.map(gl), &ri.map(gl))
                    .map(Goldilocks::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_gl16 = TruncatedPermutation::<_, 2, 4, 16>::new(default_goldilocks_poseidon2_16());
        for _ in 0..128 {
            let l: [u64; 4] = r.limbs_gl();
            let ri: [u64; 4] = r.limbs_gl();
            let want = p3_gl16
                .compress([l.map(P3Goldilocks::new), ri.map(P3Goldilocks::new)])
                .map(|x| x.as_canonical_u64());
            let got =
                goldilocks::poseidon2::w16::compress(Goldilocks::ZERO, &l.map(gl), &ri.map(gl))
                    .map(Goldilocks::get);
            assert_eq!(got, want);
        }
    }
}
