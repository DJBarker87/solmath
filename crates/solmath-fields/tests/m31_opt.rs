//! Differential tests (100,000 random + boundary inputs) for the optimised
//! M31, QM31, and M31 width-24 Poseidon2 kernels and new STARK verifier primitives.
#![cfg(all(feature = "m31", feature = "poseidon2"))]
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_mersenne_31::{default_mersenne31_poseidon2_24, Mersenne31};
use p3_symmetric::Permutation;
use solmath_fields::{poseidon2, Qm31, M31, P};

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
    fn limb(&mut self) -> u32 {
        match self.next() % 8 {
            0 => 0,
            1 => 1,
            2 => P - 1,
            3 => P - 2,
            _ => (self.next() % P as u64) as u32,
        }
    }
    fn nonzero_limb(&mut self) -> u32 {
        loop {
            let v = self.limb();
            if v != 0 {
                return v;
            }
        }
    }
    fn limbs<const K: usize>(&mut self) -> [u32; K] {
        core::array::from_fn(|_| self.limb())
    }
}

fn m(x: u32) -> M31 {
    M31::new(x).unwrap()
}

fn q(a: [u32; 4]) -> Qm31 {
    let [a, b, c, d] = a.map(m);
    Qm31::new(a, b, c, d)
}

#[test]
fn m31_dot_sum_eval_batch_inv() {
    let mut r = Rng(101);
    // Exhaustive small & boundary lengths for dot_product, sum, eval_poly, batch_inv
    for len in [
        0usize, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 100, 1000,
    ] {
        let a: Vec<M31> = (0..len).map(|_| m(r.limb())).collect();
        let b: Vec<M31> = (0..len).map(|_| m(r.limb())).collect();
        let want_dot = a
            .iter()
            .zip(&b)
            .fold(Mersenne31::ZERO, |acc, (x, y)| {
                acc + Mersenne31::from_u32(x.get()) * Mersenne31::from_u32(y.get())
            })
            .as_canonical_u32();
        assert_eq!(M31::dot_product(&a, &b).get(), want_dot);

        let want_sum = a
            .iter()
            .fold(Mersenne31::ZERO, |acc, x| {
                acc + Mersenne31::from_u32(x.get())
            })
            .as_canonical_u32();
        assert_eq!(M31::sum(&a).get(), want_sum);

        let x = m(r.limb());
        let px = Mersenne31::from_u32(x.get());
        let want_eval = a
            .iter()
            .rev()
            .fold(Mersenne31::ZERO, |acc, c| {
                acc * px + Mersenne31::from_u32(c.get())
            })
            .as_canonical_u32();
        assert_eq!(M31::eval_poly(&a, x).get(), want_eval);

        // batch_inv_into and batch_inv on all-nonzero inputs
        let nz: Vec<M31> = (0..len).map(|_| m(r.nonzero_limb())).collect();
        let mut out = vec![M31::ZERO; len];
        assert!(M31::batch_inv_into(&nz, &mut out));
        for i in 0..len {
            assert_eq!(out[i].mul(nz[i]), M31::ONE);
            assert_eq!(Some(out[i]), nz[i].try_inv());
        }
        let mut inp = nz.clone();
        let mut scratch = vec![M31::ZERO; len];
        assert!(M31::batch_inv(&mut inp, &mut scratch));
        assert_eq!(inp, out);

        // Reject zero anywhere in the slice; batch_inv leaves vals untouched
        if len > 0 {
            let mut with_zero = nz.clone();
            with_zero[len / 2] = M31::ZERO;
            let orig = with_zero.clone();
            let mut out2 = vec![M31::ZERO; len];
            assert!(!M31::batch_inv_into(&with_zero, &mut out2));
            assert!(!M31::batch_inv(&mut with_zero, &mut scratch));
            assert_eq!(with_zero, orig);
        }
    }

    // Mismatched lengths
    let a = [m(2), m(3), m(5), m(7), m(11)];
    let b = [m(13), m(17)];
    assert_eq!(
        M31::dot_product(&a, &b).get(),
        m(2).mul(m(13)).add(m(3).mul(m(17))).get()
    );
    assert_eq!(
        M31::dot_product(&b, &a).get(),
        m(2).mul(m(13)).add(m(3).mul(m(17))).get()
    );
    let mut short = [M31::ZERO; 1];
    assert!(!M31::batch_inv_into(&b, &mut short));
    let mut b_mut = b;
    assert!(!M31::batch_inv(&mut b_mut, &mut short));
    assert_eq!(b_mut, b);

    // Worst-case all-(P-1) boundary inputs for u64 overflow safety
    let maxv = [m(P - 1); 37];
    let want_max_dot = maxv
        .iter()
        .fold(Mersenne31::ZERO, |acc, x| {
            let v = Mersenne31::from_u32(x.get());
            acc + v * v
        })
        .as_canonical_u32();
    assert_eq!(M31::dot_product(&maxv, &maxv).get(), want_max_dot);
    let want_max_eval = maxv
        .iter()
        .rev()
        .fold(Mersenne31::ZERO, |acc, c| {
            acc * Mersenne31::from_u32(P - 1) + Mersenne31::from_u32(c.get())
        })
        .as_canonical_u32();
    assert_eq!(M31::eval_poly(&maxv, m(P - 1)).get(), want_max_eval);
    let want_max_sum = maxv
        .iter()
        .fold(Mersenne31::ZERO, |acc, x| {
            acc + Mersenne31::from_u32(x.get())
        })
        .as_canonical_u32();
    assert_eq!(M31::sum(&maxv).get(), want_max_sum);
}

#[test]
fn qm31_square_and_inv_100k() {
    let mut r = Rng(202);
    assert_eq!(Qm31::ZERO.square(), Qm31::ZERO);
    assert_eq!(Qm31::ZERO.try_inv(), None);
    assert_eq!(Qm31::ONE.try_inv(), Some(Qm31::ONE));
    let top = q([P - 1; 4]);
    assert_eq!(top.square(), top.mul(top));
    let inv_top = top.try_inv().unwrap();
    assert_eq!(inv_top.mul(top), Qm31::ONE);

    for _ in 0..N {
        let a = q(r.limbs());
        assert_eq!(a.square(), a.mul(a));
        match a.try_inv() {
            Some(inv) => assert_eq!(inv.mul(a), Qm31::ONE),
            None => assert_eq!(a, Qm31::ZERO),
        }
    }
}

#[test]
fn poseidon2_m31_100k_matches_plonky3() {
    let reference = default_mersenne31_poseidon2_24();
    let mut r = Rng(303);
    for k in 0..N {
        let a: [u32; 24] = match k {
            0 => [0; 24],
            1 => [P - 1; 24],
            2 => [1; 24],
            3 => core::array::from_fn(|i| if i % 2 == 0 { P - 1 } else { 0 }),
            _ => r.limbs(),
        };
        let mut got = a.map(m);
        poseidon2::permute(&mut got);
        let want = reference.permute(a.map(Mersenne31::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }
}

#[test]
fn m31_wide_and_neg_100k_matches_plonky3() {
    let mut r = Rng(404);
    let edges = [0u32, 1, 2, P - 2, P - 1];
    for &x in &edges {
        let mx = m(x);
        let px = Mersenne31::from_u32(x);
        assert_eq!(mx.neg().get(), (-px).as_canonical_u32());
        assert_eq!(mx.neg().get(), ((P as u64 - x as u64) % P as u64) as u32);
        for &y in &edges {
            let my = m(y);
            let py = Mersenne31::from_u32(y);
            assert_eq!(M31::add_wide(x as u64, y as u64), mx.add(my).get() as u64);
            assert_eq!(M31::sub_wide(x as u64, y as u64), mx.sub(my).get() as u64);
            assert_eq!(M31::mul_wide(x as u64, y as u64), mx.mul(my).get() as u64);
            assert_eq!(
                M31::add_wide(x as u64, y as u64),
                (px + py).as_canonical_u32() as u64
            );
            assert_eq!(
                M31::sub_wide(x as u64, y as u64),
                (px - py).as_canonical_u32() as u64
            );
            assert_eq!(
                M31::mul_wide(x as u64, y as u64),
                (px * py).as_canonical_u32() as u64
            );
        }
    }
    for _ in 0..N {
        let x = r.limb();
        let y = r.limb();
        let mx = m(x);
        let my = m(y);
        let px = Mersenne31::from_u32(x);
        let py = Mersenne31::from_u32(y);
        assert_eq!(mx.neg().get(), (-px).as_canonical_u32());
        assert_eq!(M31::add_wide(x as u64, y as u64), mx.add(my).get() as u64);
        assert_eq!(M31::sub_wide(x as u64, y as u64), mx.sub(my).get() as u64);
        assert_eq!(M31::mul_wide(x as u64, y as u64), mx.mul(my).get() as u64);
        assert_eq!(
            M31::add_wide(x as u64, y as u64),
            (px + py).as_canonical_u32() as u64
        );
        assert_eq!(
            M31::sub_wide(x as u64, y as u64),
            (px - py).as_canonical_u32() as u64
        );
        assert_eq!(
            M31::mul_wide(x as u64, y as u64),
            (px * py).as_canonical_u32() as u64
        );
    }
}
