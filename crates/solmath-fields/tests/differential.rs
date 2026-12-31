//! Every kernel against an independent implementation: Plonky3 for the base
//! field and Poseidon2, naive polynomial arithmetic for the extensions.
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_mersenne_31::{default_mersenne31_poseidon2_24, Mersenne31};
use p3_symmetric::Permutation;
use solmath_fields::{poseidon2, quintic, Decic, Qm31, Quintic, M31, P};

const N: usize = 100_000;

/// A field element from an integer the generator already keeps below `P`.
fn m(x: u32) -> M31 {
    M31::new(x).unwrap()
}

fn q(a: [u32; 4]) -> Qm31 {
    let [a, b, c, d] = a.map(m);
    Qm31::new(a, b, c, d)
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
    /// Canonical, with the boundary values heavily over-represented.
    fn limb(&mut self) -> u32 {
        match self.next() % 8 {
            0 => 0,
            1 => 1,
            2 => P - 1,
            3 => P - 2,
            _ => (self.next() % P as u64) as u32,
        }
    }
    fn limbs<const K: usize>(&mut self) -> [u32; K] {
        core::array::from_fn(|_| self.limb())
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
}
