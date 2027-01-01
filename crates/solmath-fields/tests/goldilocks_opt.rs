//! Differential tests for the optimised Goldilocks code: 1,000,000 random
//! inputs per kernel plus boundary values, against `u128` arithmetic and
//! against the previous implementation, whose source files are kept in
//! `tests/oracle_ed968ae` and compiled into this test as the oracle.
#![cfg(feature = "goldilocks")]

// The crate source is compiled a second time into this test so that the
// crate-private kernels, which accept unreduced inputs, can be called directly.
#[allow(dead_code, unused_imports, clippy::all)]
#[path = "../src/goldilocks/mod.rs"]
mod src;

use solmath_fields::{goldilocks::P, Goldilocks};

const N: usize = 1_000_000;
const EPS: u64 = 0xFFFF_FFFF;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// Any `u64`, biased towards boundary values and sparse bit patterns.
    fn any(&mut self) -> u64 {
        match self.next() % 16 {
            0 => EDGES[(self.next() % EDGES.len() as u64) as usize],
            1 => self.next() & EPS,
            2 => self.next() << 32,
            3 => (self.next() << 32) | (self.next() % 4),
            4 => u64::MAX - (self.next() % (1 << 33)),
            5 => P.wrapping_add(self.next() % 8).wrapping_sub(4),
            _ => self.next(),
        }
    }
    /// A canonical value with the same bias.
    fn canon(&mut self) -> u64 {
        self.any() % P
    }
}

/// Boundary values: the ones named in the task plus the neighbours of `P`,
/// `2^32`, `2^63` and `2^64`.
const EDGES: [u64; 28] = [
    0,
    1,
    2,
    3,
    7,
    EPS - 1,
    EPS,
    EPS + 1,
    EPS + 2,
    (1 << 33) - 1,
    1 << 33,
    (1 << 63) - 1,
    1 << 63,
    (1 << 63) + 1,
    P - 2,
    P - 1,
    P,
    P + 1,
    P + 2,
    0xFFFF_FFFF_0000_0000 - 1,
    0xFFFF_FFFE_FFFF_FFFF,
    0xFFFF_FFFE_0000_0001,
    0x0000_0001_0000_0001,
    0x8000_0000_8000_0000,
    0xFFFF_FFFF_7FFF_FFFF,
    u64::MAX - 2,
    u64::MAX - 1,
    u64::MAX,
];

fn mulmod(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % P as u128) as u64
}

/// The previous implementation (the two source files at commit ed968ae,
/// unmodified), compiled into this test as the oracle.
#[allow(dead_code, unused_imports, clippy::all)]
#[path = "oracle_ed968ae/mod.rs"]
mod old;

/// The fixed 72-operation chain of the previous `try_inv`.
fn old_inv(x: u64) -> Option<u64> {
    old::Goldilocks::new(x).unwrap().try_inv().map(old::Goldilocks::get)
}

#[test]
fn wide_products_are_exact() {
    let check = |a: u64, b: u64| {
        let (lo, hi) = src::mul_wide(a, b);
        assert_eq!(((hi as u128) << 64) | lo as u128, a as u128 * b as u128, "mul_wide {a:#x} {b:#x}");
        let (lo, hi) = src::square_wide(a);
        assert_eq!(((hi as u128) << 64) | lo as u128, a as u128 * a as u128, "square_wide {a:#x}");
    };
    for &a in &EDGES {
        for &b in &EDGES {
            check(a, b);
        }
    }
    let mut r = Rng(0x1001);
    for _ in 0..N {
        check(r.any(), r.any());
    }
}

#[test]
fn wide_reductions() {
    let check = |lo: u64, hi: u64| {
        let want = ((((hi as u128) << 64) | lo as u128) % P as u128) as u64;
        assert_eq!(src::reduce_wide(lo, hi), want, "reduce_wide {lo:#x} {hi:#x}");
        let lazy = src::reduce_wide_lazy(lo, hi);
        assert_eq!(lazy % P, want, "reduce_wide_lazy {lo:#x} {hi:#x}");
    };
    for &lo in &EDGES {
        for &hi in &EDGES {
            check(lo, hi);
        }
    }
    let mut r = Rng(0x1002);
    for _ in 0..N {
        // `any()` produces `hi` with a zero low half about once in eight
        // draws: the negative branch of the reduction.
        check(r.any(), r.any());
    }
}

#[test]
fn mul_and_square_match_previous_and_u128() {
    let check = |a: u64, b: u64| {
        // Unreduced inputs against u128.
        assert_eq!(src::mul_raw(a, b), mulmod(a, b), "mul_raw {a:#x} {b:#x}");
        assert_eq!(src::square_raw(a), mulmod(a, a), "square_raw {a:#x}");
        assert_eq!(src::mul_lazy(a, b) % P, mulmod(a, b), "mul_lazy {a:#x} {b:#x}");
        assert_eq!(src::square_lazy(a) % P, mulmod(a, a), "square_lazy {a:#x}");
        // Canonical inputs against the previous kernels and through the public API.
        let (x, y) = (a % P, b % P);
        assert_eq!(src::mul_raw(x, y), old::mul_raw(x, y));
        assert_eq!(src::square_raw(x), old::square_raw(x));
        let (gx, gy) = (Goldilocks::new(x).unwrap(), Goldilocks::new(y).unwrap());
        assert_eq!(gx.mul(gy).get(), old::mul_raw(x, y));
        assert_eq!(gx.square().get(), old::square_raw(x));
    };
    for &a in &EDGES {
        for &b in &EDGES {
            check(a, b);
        }
    }
    let mut r = Rng(0x1003);
    for _ in 0..N {
        check(r.any(), r.any());
    }
}

#[test]
fn inverse_and_pow_match_previous() {
    let mut r = Rng(0x1004);
    for i in 0..20_000 {
        let x = if i < EDGES.len() { EDGES[i] % P } else { r.canon() };
        let g = Goldilocks::new(x).unwrap();
        assert_eq!(g.try_inv().map(Goldilocks::get), old_inv(x), "try_inv {x:#x}");
        let e = r.any();
        let mut want = 1u64;
        for bit in (0..64).rev() {
            want = mulmod(want, want);
            if (e >> bit) & 1 == 1 {
                want = mulmod(want, x);
            }
        }
        assert_eq!(g.pow(e).get(), want, "pow {x:#x} {e:#x}");
    }
}

#[test]
fn vartime_inverse_matches_fixed_chain() {
    use solmath_fields::{GoldilocksExt2, GoldilocksExt5};
    let g = |x: u64| Goldilocks::new(x).unwrap();
    assert_eq!(Goldilocks::ZERO.try_inv_vartime(), None);
    let mut r = Rng(0x1005);
    // Consecutive Fibonacci numbers give the longest quotient sequences.
    let (mut f0, mut f1) = (1u64, 1u64);
    let mut fibs = Vec::new();
    while let Some(f2) = f0.checked_add(f1) {
        fibs.push(f1 % P);
        fibs.push(P - f1 % P);
        (f0, f1) = (f1, f2);
    }
    for i in 0..N + EDGES.len() + fibs.len() {
        let x = if i < EDGES.len() {
            EDGES[i] % P
        } else if i < EDGES.len() + fibs.len() {
            fibs[i - EDGES.len()]
        } else {
            r.canon()
        };
        let got = g(x).try_inv_vartime().map(Goldilocks::get);
        if x == 0 {
            assert_eq!(got, None);
        } else {
            let inv = got.unwrap();
            assert!(inv < P);
            assert_eq!(mulmod(inv, x), 1, "try_inv_vartime {x:#x}");
            if i < 50_000 {
                assert_eq!(got, old_inv(x));
            }
        }
    }
    for i in 0..20_000 {
        let mut c = [0u64; 5];
        for (k, v) in c.iter_mut().enumerate() {
            *v = if i % 7 == k { 0 } else { r.canon() };
        }
        let e2 = GoldilocksExt2::new(g(c[0]), g(c[1]));
        assert_eq!(e2.try_inv_vartime(), e2.try_inv());
        let e5 = GoldilocksExt5::new(g(c[0]), g(c[1]), g(c[2]), g(c[3]), g(c[4]));
        assert_eq!(e5.try_inv_vartime(), e5.try_inv());
    }
    assert_eq!(GoldilocksExt2::ZERO.try_inv_vartime(), None);
    assert_eq!(GoldilocksExt5::ZERO.try_inv_vartime(), None);
    // Batch inversions: same results and same failure behaviour.
    for len in [0usize, 1, 2, 3, 17, 64] {
        for zero_at in [None, Some(0usize), Some(len / 2)] {
            let mut b: Vec<Goldilocks> = (0..len).map(|_| g(r.canon().max(1))).collect();
            let mut b2: Vec<GoldilocksExt2> = (0..len).map(|_| GoldilocksExt2::new(g(r.canon().max(1)), g(r.canon()))).collect();
            let mut b5: Vec<GoldilocksExt5> = (0..len)
                .map(|_| GoldilocksExt5::new(g(r.canon().max(1)), g(r.canon()), g(r.canon()), g(r.canon()), g(r.canon())))
                .collect();
            if let Some(z) = zero_at {
                if z < len {
                    b[z] = Goldilocks::ZERO;
                    b2[z] = GoldilocksExt2::ZERO;
                    b5[z] = GoldilocksExt5::ZERO;
                }
            }
            let (mut v, mut w) = (b.clone(), b.clone());
            let mut s = vec![Goldilocks::ZERO; len];
            assert_eq!(Goldilocks::batch_inv_vartime(&mut v, &mut s), Goldilocks::batch_inv(&mut w, &mut s));
            assert_eq!(v, w);
            let (mut v, mut w) = (b2.clone(), b2.clone());
            let mut s = vec![GoldilocksExt2::ZERO; len];
            assert_eq!(GoldilocksExt2::batch_inv_vartime(&mut v, &mut s), GoldilocksExt2::batch_inv(&mut w, &mut s));
            assert_eq!(v, w);
            let (mut v, mut w) = (b5.clone(), b5.clone());
            let mut s = vec![GoldilocksExt5::ZERO; len];
            assert_eq!(GoldilocksExt5::batch_inv_vartime(&mut v, &mut s), GoldilocksExt5::batch_inv(&mut w, &mut s));
            assert_eq!(v, w);
            if len > 0 {
                let mut short = vec![Goldilocks::ZERO; len - 1];
                let mut v = b.clone();
                assert!(!Goldilocks::batch_inv_vartime(&mut v, &mut short));
                assert_eq!(v, b);
            }
        }
    }
}

#[cfg(feature = "poseidon2")]
#[test]
fn sbox_matches_previous() {
    let mut r = Rng(0x1006);
    for i in 0..N + EDGES.len() {
        let x = if i < EDGES.len() { EDGES[i] } else { r.any() };
        let want = mulmod(mulmod(mulmod(x, x), mulmod(x, x)), mulmod(mulmod(x, x), x));
        assert_eq!(src::poseidon2::sbox(x), want, "sbox {x:#x}");
        assert_eq!(src::poseidon2::sbox(x % P), old::poseidon2::sbox(x % P));
    }
}

#[cfg(feature = "poseidon2")]
#[test]
fn poseidon2_matches_previous() {
    use solmath_fields::goldilocks::poseidon2 as new_p2;
    const STATES: usize = 100_000;
    let mut r = Rng(0x1007);
    macro_rules! width {
        ($w:literal, $m:ident) => {{
            for i in 0..STATES {
                // The first states are constant and single-lane edge states.
                let vals: [u64; $w] = core::array::from_fn(|k| {
                    if i < EDGES.len() {
                        EDGES[i] % P
                    } else if i < EDGES.len() * ($w + 1) {
                        if (i / EDGES.len()) - 1 == k {
                            EDGES[i % EDGES.len()] % P
                        } else {
                            0
                        }
                    } else {
                        r.canon()
                    }
                });
                let mut a: [Goldilocks; $w] = core::array::from_fn(|k| Goldilocks::new(vals[k]).unwrap());
                let mut b: [old::Goldilocks; $w] = core::array::from_fn(|k| old::Goldilocks::new(vals[k]).unwrap());
                new_p2::$m::permute(&mut a);
                old::poseidon2::$m::permute(&mut b);
                for k in 0..$w {
                    assert_eq!(a[k].get(), b[k].get(), "width {} state {i} lane {k}", $w);
                }
            }
        }};
    }
    width!(8, w8);
    width!(12, w12);
    width!(16, w16);
    // Sponge and compression entry points on a few thousand inputs.
    for i in 0..2_000usize {
        let len = i % 40;
        let input: Vec<u64> = (0..len).map(|_| r.canon()).collect();
        let d = r.canon();
        let a: Vec<Goldilocks> = input.iter().map(|&v| Goldilocks::new(v).unwrap()).collect();
        let b: Vec<old::Goldilocks> = input.iter().map(|&v| old::Goldilocks::new(v).unwrap()).collect();
        let (da, db) = (Goldilocks::new(d).unwrap(), old::Goldilocks::new(d).unwrap());
        let l: [u64; 4] = core::array::from_fn(|_| r.canon());
        let rr: [u64; 4] = core::array::from_fn(|_| r.canon());
        let ln = l.map(|v| Goldilocks::new(v).unwrap());
        let rn = rr.map(|v| Goldilocks::new(v).unwrap());
        let lo = l.map(|v| old::Goldilocks::new(v).unwrap());
        let ro = rr.map(|v| old::Goldilocks::new(v).unwrap());
        assert_eq!(new_p2::w8::hash(da, &a).map(Goldilocks::get), old::poseidon2::w8::hash(db, &b).map(old::Goldilocks::get));
        assert_eq!(new_p2::w12::hash(da, &a).map(Goldilocks::get), old::poseidon2::w12::hash(db, &b).map(old::Goldilocks::get));
        assert_eq!(new_p2::w16::hash(da, &a).map(Goldilocks::get), old::poseidon2::w16::hash(db, &b).map(old::Goldilocks::get));
        assert_eq!(new_p2::w8::compress(&ln, &rn).map(Goldilocks::get), old::poseidon2::w8::compress(&lo, &ro).map(old::Goldilocks::get));
        assert_eq!(new_p2::w12::compress(da, &ln, &rn).map(Goldilocks::get), old::poseidon2::w12::compress(db, &lo, &ro).map(old::Goldilocks::get));
        assert_eq!(new_p2::w16::compress(da, &ln, &rn).map(Goldilocks::get), old::poseidon2::w16::compress(db, &lo, &ro).map(old::Goldilocks::get));
    }
}
