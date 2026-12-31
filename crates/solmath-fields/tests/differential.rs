//! Every kernel against an independent implementation: Plonky3 0.6.1 for M31,
//! BabyBear, KoalaBear, their quartic binomial extensions, and Poseidon2;
//! naive polynomial arithmetic for the M31 extensions.
use p3_baby_bear::{
    default_babybear_poseidon2_16, default_babybear_poseidon2_24, BabyBear as P3BabyBear,
};
use p3_field::extension::BinomialExtensionField;
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::{
    default_koalabear_poseidon2_16, default_koalabear_poseidon2_24, KoalaBear as P3KoalaBear,
};
use p3_mersenne_31::{default_mersenne31_poseidon2_24, Mersenne31};
use p3_symmetric::Permutation;
use solmath_fields::{
    baby_bear, koala_bear, poseidon2, quintic, BabyBear, BabyBearExt4, Decic, KoalaBear,
    KoalaBearExt4, Qm31, Quintic, M31, P,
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
    for x in 0..4 {
        for y in 0..4 {
            for (k, e) in basis(x, y).iter().enumerate() {
                c[k] += e * a[x] as i128 * b[y] as i128;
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
fn quintic_matches_schoolbook() {
    let mut r = Rng(3);
    for _ in 0..N {
        let (a, b, c): ([u32; 5], [u32; 5], [u32; 5]) = (r.limbs(), r.limbs(), r.limbs());
        let want = naive_quintic(a, b);
        let (x, y) = (Quintic(a), Quintic(b));
        assert_eq!(x.mul(y).0, want);
        assert_eq!(x.square().0, naive_quintic(a, a));
        assert_eq!(x.mul_add(y, Quintic(c)), Quintic(want).add(Quintic(c)));
        let p = quintic::Prepared::new(x);
        assert_eq!(p.mul(y).0, want);
        assert_eq!(p.mul_add(y, Quintic(c)), Quintic(want).add(Quintic(c)));
    }
    for _ in 0..2_000 {
        let x = Quintic(r.limbs());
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
        let got = Decic::new(Quintic(a), Quintic(b)).mul(Decic::new(Quintic(c), Quintic(d)));
        let f = |x, y| Quintic(naive_quintic(x, y));
        assert_eq!(got.lo, f(a, c).sub(f(b, d)));
        assert_eq!(got.hi, f(a, d).add(f(b, c)));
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
