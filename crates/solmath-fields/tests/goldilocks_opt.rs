//! Differential tests for the optimised Goldilocks kernels: 1,000,000 random
//! inputs per kernel plus boundary values, against `u128` arithmetic and
//! against the previous implementations, which are kept below as oracles.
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

// ---------------------------------------------------------------------------
// The previous kernels (commit ed968ae), kept verbatim as oracles.
// ---------------------------------------------------------------------------
mod old {
    use super::{EPS, P};

    pub fn reduce_parts(lo: u64, hi_lo: u64, hi_hi: u64) -> u64 {
        let mut t0 = lo.wrapping_sub(hi_hi);
        if lo < hi_hi {
            t0 = t0.wrapping_sub(EPS);
        }
        let t1 = hi_lo.wrapping_mul(EPS);
        let c = P.wrapping_sub(t1);
        if t0 >= c {
            t0.wrapping_sub(c)
        } else {
            t0.wrapping_add(t1)
        }
    }

    pub fn add_raw(a: u64, b: u64) -> u64 {
        let t = P.wrapping_sub(b);
        if a >= t {
            a.wrapping_sub(t)
        } else {
            a.wrapping_add(b)
        }
    }

    pub fn mul_raw(a: u64, b: u64) -> u64 {
        let lo = a.wrapping_mul(b);
        let a0 = a & EPS;
        let a1 = a >> 32u32;
        let b0 = b & EPS;
        let b1 = b >> 32u32;
        let p00 = a0.wrapping_mul(b0);
        let p01 = a0.wrapping_mul(b1);
        let p10 = a1.wrapping_mul(b0);
        let p11 = a1.wrapping_mul(b1);
        let mid = p01.wrapping_add(p10);
        let mut hi = p11.wrapping_add(mid >> 32u32);
        if lo < p00 {
            hi = hi.wrapping_add(1);
        }
        let mut hi_hi = hi >> 32u32;
        if mid < p01 {
            hi_hi = hi_hi.wrapping_add(1);
        }
        reduce_parts(lo, hi & EPS, hi_hi)
    }

    pub fn square_raw(a: u64) -> u64 {
        let lo = a.wrapping_mul(a);
        let a0 = a & EPS;
        let a1 = a >> 32u32;
        let p00_hi = a0.wrapping_mul(a0) >> 32u32;
        let p01 = a0.wrapping_mul(a1);
        let p11 = a1.wrapping_mul(a1);
        let m = p00_hi.wrapping_add((p01 & EPS) << 1u32);
        let hi = p11
            .wrapping_add((p01 >> 32u32) << 1u32)
            .wrapping_add(m >> 32u32);
        reduce_parts(lo, hi & EPS, hi >> 32u32)
    }

    pub fn pow2_raw(mut x: u64, k: usize) -> u64 {
        for _ in 0..k {
            x = square_raw(x);
        }
        x
    }

    /// The fixed 72-operation chain of the previous `try_inv`.
    pub fn inv(x: u64) -> Option<u64> {
        if x == 0 {
            return None;
        }
        let a2 = mul_raw(square_raw(x), x);
        let a3 = mul_raw(square_raw(a2), x);
        let a6 = mul_raw(pow2_raw(a3, 3), a3);
        let a12 = mul_raw(pow2_raw(a6, 6), a6);
        let a24 = mul_raw(pow2_raw(a12, 12), a12);
        let a30 = mul_raw(pow2_raw(a24, 6), a6);
        let a31 = mul_raw(square_raw(a30), x);
        let b = mul_raw(pow2_raw(a31, 32), a31);
        Some(mul_raw(square_raw(b), x))
    }

    pub fn sbox(x: u64) -> u64 {
        let x2 = square_raw(x);
        let x3 = mul_raw(x2, x);
        let x6 = square_raw(x3);
        mul_raw(x6, x)
    }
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
        assert_eq!(g.try_inv().map(Goldilocks::get), old::inv(x), "try_inv {x:#x}");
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
