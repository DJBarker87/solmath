//! Goldilocks prime field (`p = 2^64 - 2^32 + 1`), its Plonky3 quadratic
//! binomial extension `F[X] / (X^2 - 7)` and degree-5 binomial extension
//! `F[X] / (X^5 - 3)`.

/// The Goldilocks prime `2^64 - 2^32 + 1 = 18446744069414584321`.
pub const P: u64 = 0xFFFF_FFFF_0000_0001;

/// Raw and lazy 64-bit lane operations for Goldilocks (`p = 2^64 - 2^32 + 1`).
///
/// Downstream hash functions and verifiers can run unreduced `u64` lane
/// arithmetic directly with these helpers and wrap final canonical lanes with
/// [`Goldilocks::from_canonical`](super::Goldilocks::from_canonical). Each
/// function documents the exact input and output range proved by its Lean 4
/// theorem.
pub mod lanes {
    /// The Goldilocks prime `2^64 - 2^32 + 1 = 18446744069414584321`.
    pub use super::P;

    /// `2^64 - P = 2^32 - 1 = 0xFFFF_FFFF`.
    pub const EPS: u64 = 0xFFFF_FFFF;

    /// Canonical `(a + b) mod P`.
    ///
    /// Input range: `a < P` and `b < P`.
    /// Output range: canonical residue in `[0, P)` congruent to `a + b (mod P)`.
    ///
    /// ```
    /// use solmath_fields::goldilocks::lanes::{add_raw, P};
    /// assert_eq!(add_raw(P - 1, 2), 1);
    /// assert_eq!(add_raw(0, 0), 0);
    /// ```
    #[inline(always)]
    pub const fn add_raw(a: u64, b: u64) -> u64 {
        let t = P.wrapping_sub(b);
        if a >= t {
            a.wrapping_sub(t)
        } else {
            a.wrapping_add(b)
        }
    }

    /// Canonical `(a - b) mod P` (also accepts `P` on either operand).
    ///
    /// Input range: `a <= P` and `b <= P`.
    /// Output range: congruent to `a - b (mod P)` in `[0, P]`, and strictly in
    /// `[0, P)` whenever `a < P` (even when `b == P`, such as a weak negation
    /// `P - x` of `x = 0`).
    ///
    /// ```
    /// use solmath_fields::goldilocks::lanes::{sub_raw, P};
    /// assert_eq!(sub_raw(1, 2), P - 1);
    /// assert_eq!(sub_raw(5, P), 5);
    /// ```
    #[inline(always)]
    pub const fn sub_raw(a: u64, b: u64) -> u64 {
        let d = a.wrapping_sub(b);
        if a < b {
            d.wrapping_add(P)
        } else {
            d
        }
    }

    /// The exact 128-bit product `a * b = lo + hi * 2^64`.
    ///
    /// Input range: any `a, b` in `[0, 2^64)`.
    /// Output range: `(lo, hi)` with `lo, hi` in `[0, 2^64)` satisfying
    /// `lo + hi * 2^64 = a * b` over the integers.
    ///
    /// sBPF v3 (`SBPFVersion::V3`) does not enable the PQR instruction class
    /// (`uhmul64`), so `u128` multiplication lowers to a ~52-CU call to `__multi3`.
    /// The low word is one wrapping `mul64`; the high word comes from the four
    /// 32x32->64 products with a single carry test:
    ///
    /// * `t = p01 + (p00 >> 32) <= (2^32 - 1)^2 + 2^32 - 1 < 2^64` never wraps;
    /// * `m = (t + p10) mod 2^64` wrapped exactly when `m < p10`, and a wrap is
    ///   worth `2^64 * 2^32`, that is `2^32` in the high word;
    /// * `hi = p11 + (m >> 32) + carry * 2^32 < 2^64` is the exact high word.
    ///
    /// ```
    /// use solmath_fields::goldilocks::lanes::mul_wide;
    /// let (lo, hi) = mul_wide(u64::MAX, u64::MAX);
    /// assert_eq!((lo as u128) + ((hi as u128) << 64), (u64::MAX as u128) * (u64::MAX as u128));
    /// ```
    #[inline(always)]
    pub const fn mul_wide(a: u64, b: u64) -> (u64, u64) {
        let lo = a.wrapping_mul(b);
        let a0 = a & EPS;
        let a1 = a >> 32u32;
        let b0 = b & EPS;
        let b1 = b >> 32u32;
        let p00 = a0.wrapping_mul(b0);
        let p01 = a0.wrapping_mul(b1);
        let p10 = a1.wrapping_mul(b0);
        let p11 = a1.wrapping_mul(b1);
        let t = p01.wrapping_add(p00 >> 32u32);
        let m = t.wrapping_add(p10);
        let mut hi = p11.wrapping_add(m >> 32u32);
        if m < p10 {
            hi = hi.wrapping_add(0x1_0000_0000);
        }
        (lo, hi)
    }

    /// The exact 128-bit square `a^2 = lo + hi * 2^64`, with no carry test.
    ///
    /// Input range: any `a` in `[0, 2^64)`.
    /// Output range: `(lo, hi)` with `lo, hi` in `[0, 2^64)` satisfying
    /// `lo + hi * 2^64 = a^2` over the integers.
    ///
    /// `a^2 = p00 + 2 * p01 * 2^32 + p11 * 2^64`, so
    /// `hi = p11 + floor((2 * p01 + (p00 >> 32)) / 2^32)
    ///     = p11 + ((p01 + (p00 >> 33)) >> 31)`,
    /// and `p01 + (p00 >> 33) <= (2^32 - 1)^2 + 2^31 - 1 < 2^64` never wraps.
    ///
    /// ```
    /// use solmath_fields::goldilocks::lanes::square_wide;
    /// let (lo, hi) = square_wide(u64::MAX);
    /// assert_eq!((lo as u128) + ((hi as u128) << 64), (u64::MAX as u128) * (u64::MAX as u128));
    /// ```
    #[inline(always)]
    pub const fn square_wide(a: u64) -> (u64, u64) {
        let lo = a.wrapping_mul(a);
        let a0 = a & EPS;
        let a1 = a >> 32u32;
        let p00 = a0.wrapping_mul(a0);
        let p01 = a0.wrapping_mul(a1);
        let p11 = a1.wrapping_mul(a1);
        let hi = p11.wrapping_add(p01.wrapping_add(p00 >> 33u32) >> 31u32);
        (lo, hi)
    }

    /// Canonical `(lo + hi * 2^64) mod P`.
    ///
    /// Input range: any `lo, hi` in `[0, 2^64)`.
    /// Output range: canonical residue in `[0, P)` congruent to
    /// `lo + hi * 2^64 (mod P)`.
    ///
    /// Write `hi = hi_hi * 2^32 + hi_lo`. From `2^64 = EPS` and `2^96 = -1`
    /// (mod `P`), `hi * 2^64 = hi_lo * EPS - hi_hi`. Because
    /// `(2^32 + 1) * EPS = 2^64 - 1`, the single product
    /// `v = (hi + (hi >> 32)) * EPS mod 2^64` is `hi_lo * EPS - hi_hi mod 2^64`,
    /// with no need to split `hi`. The exact value `hi_lo * EPS - hi_hi` lies in
    /// `[-(2^32 - 1), (2^32 - 1)^2] = [-(2^32 - 1), P - 2^32]`, so it is negative
    /// exactly when `v >= P` (one case in `2^32` on random inputs).
    ///
    /// * `v < P`: `z = (lo + v) mod 2^64`. If the sum wrapped (`z < v`), the lost
    ///   `2^64` is `EPS` and `z + EPS <= P - 2`. Otherwise `z` is below `2^64`
    ///   and one conditional subtraction of `P` (adding `EPS` mod `2^64`)
    ///   finishes.
    /// * `v >= P`: `v = 2^64 - d` with `d = hi_hi` in `[1, 2^32 - 1]`, and
    ///   `z = (lo - d) mod 2^64`. If `lo >= d` (`z < v`) then `z = lo - d`, at
    ///   most one subtraction of `P` away from canonical. Otherwise
    ///   `z = 2^64 + lo - d` and the answer `P + lo - d` is `z - EPS`.
    ///
    /// ```
    /// use solmath_fields::goldilocks::lanes::{reduce_wide, EPS, P};
    /// assert_eq!(reduce_wide(0, 1), EPS);
    /// assert_eq!(reduce_wide(P, 0), 0);
    /// ```
    #[inline(always)]
    pub const fn reduce_wide(lo: u64, hi: u64) -> u64 {
        let v = hi.wrapping_add(hi >> 32u32).wrapping_mul(EPS);
        let mut z = lo.wrapping_add(v);
        if v >= P {
            if z < v {
                if z >= P {
                    z = z.wrapping_add(EPS);
                }
            } else {
                z = z.wrapping_sub(EPS);
            }
        } else {
            if z < v {
                z = z.wrapping_add(EPS);
            }
            if z >= P {
                z = z.wrapping_add(EPS);
            }
        }
        z
    }

    /// Unreduced representative of `(lo + hi * 2^64) mod P`.
    ///
    /// Input range: any `lo, hi` in `[0, 2^64)`.
    /// Output range: any `u64` in `[0, 2^64)` congruent to `lo + hi * 2^64 (mod P)`
    /// (omits the final conditional subtraction of `P` from [`reduce_wide`]).
    ///
    /// ```
    /// use solmath_fields::goldilocks::lanes::{reduce_wide_lazy, EPS, P};
    /// assert_eq!(reduce_wide_lazy(0, 1) % P, EPS);
    /// assert_eq!(reduce_wide_lazy(u64::MAX, u64::MAX) % P, (((u64::MAX as u128) + ((u64::MAX as u128) << 64)) % (P as u128)) as u64);
    /// ```
    #[inline(always)]
    pub const fn reduce_wide_lazy(lo: u64, hi: u64) -> u64 {
        let v = hi.wrapping_add(hi >> 32u32).wrapping_mul(EPS);
        let mut z = lo.wrapping_add(v);
        if v >= P {
            if z >= v {
                z = z.wrapping_sub(EPS);
            }
        } else if z < v {
            z = z.wrapping_add(EPS);
        }
        z
    }

    /// Canonical `(a * b) mod P`.
    ///
    /// Input range: any `a, b` in `[0, 2^64)` (reduced or unreduced).
    /// Output range: canonical residue in `[0, P)` congruent to `a * b (mod P)`.
    ///
    /// ```
    /// use solmath_fields::goldilocks::lanes::{mul_raw, P};
    /// assert_eq!(mul_raw(P - 1, P - 1), 1);
    /// assert_eq!(mul_raw(u64::MAX, 2), ((((u64::MAX as u128) * 2) % (P as u128)) as u64));
    /// ```
    #[inline(always)]
    pub const fn mul_raw(a: u64, b: u64) -> u64 {
        let (lo, hi) = mul_wide(a, b);
        reduce_wide(lo, hi)
    }

    /// Canonical `a^2 mod P`, using four `mul64` instructions and no carry test.
    ///
    /// Input range: any `a` in `[0, 2^64)` (reduced or unreduced).
    /// Output range: canonical residue in `[0, P)` congruent to `a^2 (mod P)`.
    ///
    /// ```
    /// use solmath_fields::goldilocks::lanes::{square_raw, P};
    /// assert_eq!(square_raw(P - 1), 1);
    /// ```
    #[inline(always)]
    pub const fn square_raw(a: u64) -> u64 {
        let (lo, hi) = square_wide(a);
        reduce_wide(lo, hi)
    }

    /// Unreduced representative of `(a * b) mod P`.
    ///
    /// Input range: any `a, b` in `[0, 2^64)` (reduced or unreduced).
    /// Output range: any `u64` in `[0, 2^64)` congruent to `a * b (mod P)`.
    ///
    /// ```
    /// use solmath_fields::goldilocks::lanes::{mul_lazy, P};
    /// assert_eq!(mul_lazy(P - 1, P - 1) % P, 1);
    /// ```
    #[inline(always)]
    pub const fn mul_lazy(a: u64, b: u64) -> u64 {
        let (lo, hi) = mul_wide(a, b);
        reduce_wide_lazy(lo, hi)
    }

    /// Unreduced representative of `a^2 mod P`.
    ///
    /// Input range: any `a` in `[0, 2^64)` (reduced or unreduced).
    /// Output range: any `u64` in `[0, 2^64)` congruent to `a^2 (mod P)`.
    ///
    /// ```
    /// use solmath_fields::goldilocks::lanes::{square_lazy, P};
    /// assert_eq!(square_lazy(P - 1) % P, 1);
    /// ```
    #[inline(always)]
    pub const fn square_lazy(a: u64) -> u64 {
        let (lo, hi) = square_wide(a);
        reduce_wide_lazy(lo, hi)
    }
}

use lanes::{add_raw, mul_lazy, mul_raw, reduce_wide, square_lazy, square_raw, sub_raw, EPS};

/// Non-residue `W2 = 7` for the quadratic extension `Goldilocks[X] / (X^2 - 7)`.
pub const W2: Goldilocks = Goldilocks(7);

/// Non-residue `W5 = 3` for the degree-5 extension `Goldilocks[X] / (X^5 - 3)`.
pub const W5: Goldilocks = Goldilocks(3);

/// Primitive 5th root of unity `ZETA = 3^((P - 1) / 5) mod P` for Frobenius in `GoldilocksExt5`.
const ZETA: u64 = 0x0e73_6627_a0ae_b983;
const ZETA2: u64 = 0xdb8e_dc80_2dc0_b266;
const ZETA3: u64 = 0x02ef_b5c2_a6f3_5241;
const ZETA4: u64 = 0x130e_0794_8a9d_41d6;

/// Reduce `lo + hi * 2^64` modulo `P` when `hi < 2^32`.
///
/// `t1 = hi * EPS <= (2^32 - 1)^2 = P - 2^32`, so `c = P - t1 >= 2^32` and a
/// single comparison `lo >= c` produces a canonical residue below `P`.
#[inline(always)]
pub(crate) const fn reduce_lo_hi(lo: u64, hi: u64) -> u64 {
    let t1 = hi.wrapping_mul(EPS);
    let c = P.wrapping_sub(t1);
    if lo >= c {
        lo.wrapping_sub(c)
    } else {
        lo.wrapping_add(t1)
    }
}

/// Canonical `(-a) mod P` for `a < P`.
#[inline(always)]
pub(crate) const fn neg_raw(a: u64) -> u64 {
    P.wrapping_sub(a) % P
}

/// Canonical `(3 * x) mod P` for `x < P`, using `3x = 4x - x`.
#[inline(always)]
const fn mul3_raw(x: u64) -> u64 {
    let x4 = x << 2u32;
    let lo = x4.wrapping_sub(x);
    let mut hi = x >> 62u32;
    if x4 < x {
        hi = hi.wrapping_sub(1);
    }
    reduce_lo_hi(lo, hi)
}

/// Canonical `(7 * x) mod P` for `x < P`, using `7x = 8x - x`.
#[inline(always)]
const fn mul7_raw(x: u64) -> u64 {
    let x8 = x << 3u32;
    let lo = x8.wrapping_sub(x);
    let mut hi = x >> 61u32;
    if x8 < x {
        hi = hi.wrapping_sub(1);
    }
    reduce_lo_hi(lo, hi)
}

/// Canonical `b0 * 2^64 + b1 * 2^96 + b2 * 2^128 - (n0 + n1 * 2^32 + n2 * 2^64)
/// (mod P)` for three columns kept as `n = -(sum) mod 2^64` with twice the
/// number of borrows in `k` (`k0, k2 <= 2^21`, `k1 <= 2^22`).
#[inline(always)]
const fn finish_borrow(n0: u64, k0: u64, n1: u64, k1: u64, n2: u64, k2: u64) -> u64 {
    // n1 * 2^32 = (n1 mod 2^32) * 2^32 + (n1 >> 32) * 2^64.
    let mid = reduce_lo_hi(n1 << 32u32, n1 >> 32u32);
    let neg = add_raw(reduce_wide(n0, n2), mid);
    // 2^64 = EPS, 2^96 = -1, 2^128 = -2^32 (mod P); both sides are below 2^54.
    let pos = (k0 >> 1u32).wrapping_mul(EPS);
    let corr = sub_raw(pos, (k1 >> 1u32).wrapping_add((k2 >> 1u32) << 32u32));
    sub_raw(corr, neg)
}

/// Inner product of a chunk of up to `1_048_576` canonical `Goldilocks` pairs
/// in four 32-bit `ldxw` passes and a single final reduction.
///
/// Each column of 32x32 products is kept as `n = -(sum) mod 2^64` with twice
/// its number of borrows in `k`, so that `sum = (k / 2) * 2^64 - n` exactly.
/// A product step is `jge n, p; add k, 2; sub n, p`: two and a half
/// instructions on average.
#[inline(never)]
fn dot_chunk(a: &[Goldilocks], b: &[Goldilocks]) -> u64 {
    let mut n0 = 0u64;
    let mut k0 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0 as u32 as u64).wrapping_mul(pb[0].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[1].0 as u32 as u64).wrapping_mul(pb[1].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[2].0 as u32 as u64).wrapping_mul(pb[2].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[3].0 as u32 as u64).wrapping_mul(pb[3].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0 as u32 as u64).wrapping_mul(pb[0].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }

    let mut n1 = 0u64;
    let mut k1 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0 as u32 as u64).wrapping_mul(pb[0].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[1].0 as u32 as u64).wrapping_mul(pb[1].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[2].0 as u32 as u64).wrapping_mul(pb[2].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[3].0 as u32 as u64).wrapping_mul(pb[3].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0 as u32 as u64).wrapping_mul(pb[0].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }

    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0 >> 32u32).wrapping_mul(pb[0].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[1].0 >> 32u32).wrapping_mul(pb[1].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[2].0 >> 32u32).wrapping_mul(pb[2].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[3].0 >> 32u32).wrapping_mul(pb[3].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0 >> 32u32).wrapping_mul(pb[0].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }

    let mut n2 = 0u64;
    let mut k2 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0 >> 32u32).wrapping_mul(pb[0].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[1].0 >> 32u32).wrapping_mul(pb[1].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[2].0 >> 32u32).wrapping_mul(pb[2].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[3].0 >> 32u32).wrapping_mul(pb[3].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0 >> 32u32).wrapping_mul(pb[0].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }

    finish_borrow(n0, k0, n1, k1, n2, k2)
}

/// `acc - p (mod P)` as an unreduced representative in `[0, 2^64)`, for any
/// `acc` and any `p <= 2^64 - 2^32` (in particular a product of two 32-bit
/// halves, at most `(2^32 - 1)^2`, or a canonical value).
///
/// A borrow leaves `acc - p + 2^64`, which is `EPS` too large modulo `P`;
/// adding `P` modulo `2^64` subtracts `EPS`, and cannot borrow a second time
/// because `acc - p + 2^64 >= 2^32 > EPS`.
///
/// Column sums are accumulated negated with this step because the
/// subtract-and-compare compiles to three instructions on sBPF, where the
/// add-and-compare of the positive form compiles to six.
#[inline(always)]
pub(crate) const fn acc_sub(acc: u64, p: u64) -> u64 {
    let d = acc.wrapping_sub(p);
    if acc < p {
        d.wrapping_add(P)
    } else {
        d
    }
}

/// Canonical `-(n0 + n1 * 2^32 + n2 * 2^64) (mod P)` for any three `u64`
/// negated column sums.
#[inline(always)]
const fn finish_neg_cols(n0: u64, n1: u64, n2: u64) -> u64 {
    // n1 * 2^32 = (n1 mod 2^32) * 2^32 + (n1 >> 32) * 2^64.
    let mid = reduce_lo_hi(n1 << 32u32, n1 >> 32u32);
    neg_raw(add_raw(reduce_wide(n0, n2), mid))
}

/// Fixed 3-term inner product with one final reduction.
///
/// The three columns of 32x32 products (weights `1`, `2^32`, `2^64`) are
/// accumulated negated, modulo `P`, as unreduced `u64` values by [`acc_sub`].
#[inline(always)]
const fn dot3_raw(a: [u64; 3], b: [u64; 3]) -> u64 {
    let mut n0 = 0u64;
    let mut n1 = 0u64;
    let mut n2 = 0u64;
    let mut i = 0usize;
    while i < 3 {
        let a0 = a[i] & EPS;
        let a1 = a[i] >> 32u32;
        let b0 = b[i] & EPS;
        let b1 = b[i] >> 32u32;
        n0 = acc_sub(n0, a0.wrapping_mul(b0));
        n1 = acc_sub(n1, a0.wrapping_mul(b1));
        n1 = acc_sub(n1, a1.wrapping_mul(b0));
        n2 = acc_sub(n2, a1.wrapping_mul(b1));
        i = i.wrapping_add(1);
    }
    finish_neg_cols(n0, n1, n2)
}

/// Fixed 5-term inner product with one final reduction (see [`dot3_raw`]).
#[inline(always)]
const fn dot5_raw(a: [u64; 5], b: [u64; 5]) -> u64 {
    let mut n0 = 0u64;
    let mut n1 = 0u64;
    let mut n2 = 0u64;
    let mut i = 0usize;
    while i < 5 {
        let a0 = a[i] & EPS;
        let a1 = a[i] >> 32u32;
        let b0 = b[i] & EPS;
        let b1 = b[i] >> 32u32;
        n0 = acc_sub(n0, a0.wrapping_mul(b0));
        n1 = acc_sub(n1, a0.wrapping_mul(b1));
        n1 = acc_sub(n1, a1.wrapping_mul(b0));
        n2 = acc_sub(n2, a1.wrapping_mul(b1));
        i = i.wrapping_add(1);
    }
    finish_neg_cols(n0, n1, n2)
}

/// `a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3] + c (mod P)`,
/// canonical, for any `u64` factors and `c <= P` (see [`dot3_raw`]).
#[inline(always)]
const fn dot4_add_raw(a: [u64; 4], b: [u64; 4], c: u64) -> u64 {
    // -c modulo P, in [0, P].
    let mut n0 = P.wrapping_sub(c);
    let mut n1 = 0u64;
    let mut n2 = 0u64;
    let mut i = 0usize;
    while i < 4 {
        let a0 = a[i] & EPS;
        let a1 = a[i] >> 32u32;
        let b0 = b[i] & EPS;
        let b1 = b[i] >> 32u32;
        n0 = acc_sub(n0, a0.wrapping_mul(b0));
        n1 = acc_sub(n1, a0.wrapping_mul(b1));
        n1 = acc_sub(n1, a1.wrapping_mul(b0));
        n2 = acc_sub(n2, a1.wrapping_mul(b1));
        i = i.wrapping_add(1);
    }
    finish_neg_cols(n0, n1, n2)
}

/// An element of Goldilocks, always stored canonically in `[0, P)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(transparent)]
pub struct Goldilocks(pub(crate) u64);

#[allow(clippy::should_implement_trait)]
impl Goldilocks {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self(0);
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self(1);

    /// Accept an integer already below `P`; `None` otherwise.
    #[must_use = "returns None on non-canonical or invalid input"]
    #[inline(always)]
    pub const fn new(x: u64) -> Option<Self> {
        if x < P {
            Some(Self(x))
        } else {
            None
        }
    }

    /// Wrap an integer that the caller guarantees is already canonical (`x < P`).
    ///
    /// Accepts `x` in `[0, P)` and returns a canonical `Goldilocks` in `[0, P)`
    /// with `self.get() == x` at zero runtime cost in release builds. Panics in
    /// debug builds (`cfg(debug_assertions)`) if `x >= P`.
    ///
    /// Passing `x >= P` is a contract violation; results computed from the
    /// returned value can be wrong, some functions can panic when overflow
    /// checks are on, and other functions' documented guarantees no longer
    /// hold. Passing `x >= P` can never cause memory unsafety.
    ///
    /// ```
    /// use solmath_fields::goldilocks::{Goldilocks, P};
    /// let x = Goldilocks::from_canonical(P - 1);
    /// assert_eq!(x.get(), P - 1);
    /// ```
    #[inline(always)]
    pub const fn from_canonical(x: u64) -> Self {
        debug_assert!(x < P);
        Self(x)
    }

    /// Reduce any `u64` modulo `P`.
    #[inline(always)]
    pub const fn reduce(x: u64) -> Self {
        Self(x % P)
    }

    /// The canonical integer, below `P`.
    #[inline(always)]
    pub const fn get(self) -> u64 {
        self.0
    }

    /// Field addition `(self + rhs) mod P`.
    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self(add_raw(self.0, rhs.0))
    }

    /// Field subtraction `(self - rhs) mod P`.
    #[inline(always)]
    pub const fn sub(self, rhs: Self) -> Self {
        Self(sub_raw(self.0, rhs.0))
    }

    /// Field additive inverse `(-self) mod P`.
    #[inline(always)]
    pub const fn neg(self) -> Self {
        Self(neg_raw(self.0))
    }

    /// Field multiplication `(self * rhs) mod P`.
    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        Self(mul_raw(self.0, rhs.0))
    }

    /// Field squaring `self^2 mod P`.
    #[inline(always)]
    pub const fn square(self) -> Self {
        Self(square_raw(self.0))
    }

    /// Field exponentiation `self^exp mod P` by binary square-and-multiply.
    ///
    /// ```
    /// use solmath_fields::Goldilocks;
    /// assert_eq!(Goldilocks::reduce(3).pow(5).get(), 243);
    /// ```
    pub fn pow(self, mut exp: u64) -> Self {
        let mut acc = 1u64;
        let mut base = self.0;
        while exp > 0 {
            if (exp & 1) != 0 {
                acc = mul_raw(acc, base);
            }
            exp >>= 1u32;
            if exp > 0 {
                base = square_raw(base);
            }
        }
        Self(acc)
    }

    /// Multiplicative inverse, or `None` for zero.
    ///
    /// Uses a fixed 72-operation addition chain for
    /// `P - 2 = 2^64 - 2^32 - 1 = ((2^31 - 1) * (2^32 + 1)) * 2 + 1`
    /// (63 squarings and 9 multiplications): the same sequence of field
    /// operations for every nonzero input.
    ///
    /// The base-field inversion follows a fixed addition chain for nonzero
    /// inputs. The zero test and modular corrections depend on the data,
    /// so this function has no constant-time guarantee.
    #[must_use = "returns None when the input is zero"]
    pub fn try_inv(self) -> Option<Self> {
        if self.0 == 0 {
            return None;
        }
        let x = self.0;
        // Every intermediate power is an unreduced representative in
        // `[0, 2^64)`; the last multiplication returns the canonical one.
        let a2 = mul_lazy(square_lazy(x), x); // x^(2^2 - 1)
        let a3 = mul_lazy(square_lazy(a2), x); // x^(2^3 - 1)
        let a6 = mul_lazy(pow2_raw(a3, 3), a3); // x^(2^6 - 1)
        let a12 = mul_lazy(pow2_raw(a6, 6), a6); // x^(2^12 - 1)
        let a24 = mul_lazy(pow2_raw(a12, 12), a12); // x^(2^24 - 1)
        let a30 = mul_lazy(pow2_raw(a24, 6), a6); // x^(2^30 - 1)
        let a31 = mul_lazy(square_lazy(a30), x); // x^(2^31 - 1)
        let b = mul_lazy(pow2_raw(a31, 32), a31); // x^((2^31 - 1) * (2^32 + 1))
        Some(Self(mul_raw(square_lazy(b), x))) // x^(P - 2)
    }

    /// Multiplicative inverse by the classical Euclidean algorithm, or `None`
    /// for zero. **Variable time**: the number of division steps (about 37 on
    /// average, at most 92) depends on the value, so use it on public data
    /// only. [`Self::try_inv`] is the fixed chain.
    ///
    /// On sBPF a 64-bit `div64` or `mod64` costs one compute unit, so a
    /// division step is seven instructions.
    ///
    /// ```
    /// use solmath_fields::Goldilocks;
    /// let x = Goldilocks::reduce(7);
    /// assert_eq!(x.try_inv_vartime(), x.try_inv());
    /// assert_eq!(Goldilocks::ZERO.try_inv_vartime(), None);
    /// ```
    #[must_use = "returns None when the input is zero"]
    pub fn try_inv_vartime(self) -> Option<Self> {
        if self.0 == 0 {
            return None;
        }
        Some(Self(inv_vartime_raw(self.0)))
    }

    /// Inner product over the common length of `a` and `b`.
    ///
    /// Processes chunks of up to `1_048_576` terms with four zero-carry 32-bit
    /// passes and one reduction per chunk.
    ///
    /// ```
    /// use solmath_fields::Goldilocks;
    /// let a = [Goldilocks::reduce(2), Goldilocks::reduce(3)];
    /// let b = [Goldilocks::reduce(4), Goldilocks::reduce(5)];
    /// assert_eq!(Goldilocks::dot_product(&a, &b).get(), 23);
    /// ```
    pub fn dot_product(a: &[Self], b: &[Self]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut a = &a[..n];
        let mut b = &b[..n];
        let mut acc = 0u64;
        while !a.is_empty() && !b.is_empty() {
            let chunk = if a.len() > 1_048_576 {
                1_048_576
            } else {
                a.len()
            };
            let part = dot_chunk(&a[..chunk], &b[..chunk]);
            acc = add_raw(acc, part);
            a = &a[chunk..];
            b = &b[chunk..];
        }
        Self(acc)
    }

    /// Sum of a slice with one modular reduction per `1_048_576` terms.
    ///
    /// One pass per chunk: the running sum is kept negated modulo `2^64`
    /// together with a count of the borrows (three instructions per term and
    /// one more on a borrow).
    ///
    /// ```
    /// use solmath_fields::Goldilocks;
    /// let xs = [Goldilocks::reduce(10), Goldilocks::reduce(20), Goldilocks::reduce(30)];
    /// assert_eq!(Goldilocks::sum(&xs).get(), 60);
    /// ```
    pub fn sum(mut xs: &[Self]) -> Self {
        let mut acc = 0u64;
        while !xs.is_empty() {
            let chunk_len = if xs.len() > 1_048_576 {
                1_048_576
            } else {
                xs.len()
            };
            let chunk = &xs[..chunk_len];
            // n = -(sum of the chunk) mod 2^64 and k = twice the number of
            // borrows: sum = (k / 2) * 2^64 - n exactly, with k <= 2^21.
            let mut n = 0u64;
            let mut k = 0u64;
            let mut s = chunk;
            while s.len() >= 8 {
                let v = s[0].0;
                if n < v {
                    k = k.wrapping_add(2);
                }
                n = n.wrapping_sub(v);
                let v = s[1].0;
                if n < v {
                    k = k.wrapping_add(2);
                }
                n = n.wrapping_sub(v);
                let v = s[2].0;
                if n < v {
                    k = k.wrapping_add(2);
                }
                n = n.wrapping_sub(v);
                let v = s[3].0;
                if n < v {
                    k = k.wrapping_add(2);
                }
                n = n.wrapping_sub(v);
                let v = s[4].0;
                if n < v {
                    k = k.wrapping_add(2);
                }
                n = n.wrapping_sub(v);
                let v = s[5].0;
                if n < v {
                    k = k.wrapping_add(2);
                }
                n = n.wrapping_sub(v);
                let v = s[6].0;
                if n < v {
                    k = k.wrapping_add(2);
                }
                n = n.wrapping_sub(v);
                let v = s[7].0;
                if n < v {
                    k = k.wrapping_add(2);
                }
                n = n.wrapping_sub(v);
                s = &s[8..];
            }
            while !s.is_empty() {
                let v = s[0].0;
                if n < v {
                    k = k.wrapping_add(2);
                }
                n = n.wrapping_sub(v);
                s = &s[1..];
            }
            // 2^64 = EPS (mod P), and (k / 2) * EPS < 2^52 is canonical.
            let part = sub_raw((k >> 1u32).wrapping_mul(EPS), n % P);
            acc = add_raw(acc, part);
            xs = &xs[chunk_len..];
        }
        Self(acc)
    }

    /// Evaluate `coeffs[0] + coeffs[1] * x + ... + coeffs[n - 1] * x^(n - 1)`
    /// via degree-4 Horner: each step folds four coefficients with sixteen
    /// 32x32 products in three negated columns and one reduction. Returns `ZERO`
    /// for an empty slice.
    ///
    /// ```
    /// use solmath_fields::Goldilocks;
    /// let coeffs = [Goldilocks::reduce(1), Goldilocks::reduce(2), Goldilocks::reduce(3)];
    /// assert_eq!(Goldilocks::eval_poly(&coeffs, Goldilocks::reduce(5)).get(), 86);
    /// ```
    #[inline(never)]
    pub fn eval_poly(coeffs: &[Self], x: Self) -> Self {
        let xv = x.0;
        let x2 = square_raw(xv);
        let x3 = mul_raw(x2, xv);
        let x4 = square_raw(x2);
        let xs = [x4, x3, x2, xv];
        let mut acc = 0u64;
        let mut rem = coeffs;
        while rem.len() >= 4 {
            let base = rem.len().wrapping_sub(4);
            let ch = &rem[base..];
            acc = dot4_add_raw([acc, ch[3].0, ch[2].0, ch[1].0], xs, ch[0].0);
            rem = &rem[..base];
        }
        while !rem.is_empty() {
            let last = rem.len().wrapping_sub(1);
            acc = add_raw(mul_raw(acc, xv), rem[last].0);
            rem = &rem[..last];
        }
        Self(acc)
    }

    /// Invert every element of `vals` in place using Montgomery's trick and
    /// caller-provided `scratch`.
    ///
    /// Requires `scratch.len() >= vals.len()` (only `scratch[..vals.len()]` is
    /// used). Returns `false` if `scratch.len() < vals.len()` or if any entry of
    /// `vals` is zero; on `false`, `vals` is unchanged and the contents of
    /// `scratch` are unspecified. Overwrites `vals` in place; for the
    /// out-of-place form that writes into a second slice, use
    /// [`Goldilocks::batch_inv_into`].
    ///
    /// ```
    /// use solmath_fields::Goldilocks;
    /// let orig = [Goldilocks::reduce(3), Goldilocks::reduce(7)];
    /// let mut vals = orig;
    /// let mut scratch = [Goldilocks::ZERO; 2];
    /// assert!(Goldilocks::batch_inv(&mut vals, &mut scratch));
    /// assert_eq!(orig[0].mul(vals[0]), Goldilocks::ONE);
    /// assert_eq!(orig[1].mul(vals[1]), Goldilocks::ONE);
    /// ```
    ///
    /// The base-field inversion follows a fixed addition chain for nonzero
    /// inputs. The zero test and modular corrections depend on the data,
    /// so this function has no constant-time guarantee.
    #[must_use = "returns false and leaves vals unchanged on a zero entry or short scratch"]
    pub fn batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool {
        let n = vals.len();
        if n == 0 {
            return true;
        }
        if scratch.len() < n {
            return false;
        }
        let scratch = &mut scratch[..n];
        let mut acc = 1u64;
        let mut i = 0usize;
        while i < n {
            scratch[i] = Self(acc);
            acc = mul_raw(acc, vals[i].0);
            i = i.wrapping_add(1);
        }
        let mut inv = match Self(acc).try_inv() {
            Some(v) => v.0,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            let cur = vals[j].0;
            vals[j] = Self(mul_raw(scratch[j].0, inv));
            inv = mul_raw(inv, cur);
        }
        true
    }

    /// [`Self::batch_inv`] with the base-field inversion done by
    /// [`Goldilocks::try_inv_vartime`]. **Variable time**: public data only.
    ///
    /// Requires `scratch.len() >= vals.len()` (only `scratch[..vals.len()]` is
    /// used). Returns `false` if `scratch.len() < vals.len()` or if any entry of
    /// `vals` is zero; on `false`, `vals` is unchanged and the contents of
    /// `scratch` are unspecified.
    #[must_use = "returns false and leaves vals unchanged on a zero entry or short scratch"]
    pub fn batch_inv_vartime(vals: &mut [Self], scratch: &mut [Self]) -> bool {
        let n = vals.len();
        if n == 0 {
            return true;
        }
        if scratch.len() < n {
            return false;
        }
        let scratch = &mut scratch[..n];
        let mut acc = 1u64;
        let mut i = 0usize;
        while i < n {
            scratch[i] = Self(acc);
            acc = mul_raw(acc, vals[i].0);
            i = i.wrapping_add(1);
        }
        let mut inv = match Self(acc).try_inv_vartime() {
            Some(v) => v.0,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            let cur = vals[j].0;
            vals[j] = Self(mul_raw(scratch[j].0, inv));
            inv = mul_raw(inv, cur);
        }
        true
    }

    /// Decode eight little-endian bytes, rejecting values that are not below `P`.
    #[must_use = "returns None on wrong length or non-canonical input"]
    #[inline(always)]
    pub const fn from_le_bytes(b: [u8; 8]) -> Option<Self> {
        Self::new(u64::from_le_bytes(b))
    }

    /// Encode the canonical residue as eight little-endian bytes.
    #[inline(always)]
    pub const fn to_le_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    /// Invert every element of `xs` into `out` using Montgomery's trick, using
    /// `out` as scratch so no separate scratch buffer is needed.
    ///
    /// Requires `out.len() == xs.len()`. Returns `false` if `out.len() != xs.len()`
    /// or if any entry of `xs` is zero; on `false`, `xs` is unchanged and the
    /// contents of `out` are unspecified. Writes the inverses into `out` and
    /// leaves `xs` unchanged on `true`; for the in-place form that overwrites
    /// its first argument, use [`Goldilocks::batch_inv`].
    ///
    /// ```
    /// use solmath_fields::Goldilocks;
    /// let xs = [Goldilocks::reduce(3), Goldilocks::reduce(7)];
    /// let mut out = [Goldilocks::ZERO; 2];
    /// assert!(Goldilocks::batch_inv_into(&xs, &mut out));
    /// assert_eq!(xs[0].mul(out[0]), Goldilocks::ONE);
    /// assert_eq!(xs[1].mul(out[1]), Goldilocks::ONE);
    /// ```
    ///
    /// The base-field inversion follows a fixed addition chain for nonzero
    /// inputs. The zero test and modular corrections depend on the data,
    /// so this function has no constant-time guarantee.
    #[must_use = "returns false if xs contains zero or out.len() != xs.len()"]
    pub fn batch_inv_into(xs: &[Self], out: &mut [Self]) -> bool {
        let n = xs.len();
        if out.len() != n {
            return false;
        }
        if n == 0 {
            return true;
        }
        let mut acc = 1u64;
        let mut i = 0usize;
        while i < n {
            out[i] = Self(acc);
            acc = mul_raw(acc, xs[i].0);
            i = i.wrapping_add(1);
        }
        let mut inv = match Self(acc).try_inv() {
            Some(v) => v.0,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            out[j] = Self(mul_raw(out[j].0, inv));
            inv = mul_raw(inv, xs[j].0);
        }
        true
    }
}

/// One division step of [`inv_vartime_raw`]: replace `(r0, t0)` by
/// `(r0 mod r1, t0 + (r0 div r1) * t1)`, or return `$done` when `r1` divides
/// `r0`.
///
/// The quotient is taken as `(r0 - 1) / r1`, which equals `r0 / r1` because
/// the remainder is nonzero at that point. Written as `r0 / r1` next to
/// `r0 % r1`, the compiler replaces the `mod64` by a multiply and a subtract
/// (eight instructions per step instead of seven).
macro_rules! euclid_step {
    ($r0:ident, $r1:ident, $t0:ident, $t1:ident, $done:expr) => {
        let r = $r0 % $r1;
        if r == 0 {
            return $done;
        }
        let q = $r0.wrapping_sub(1) / $r1;
        $r0 = r;
        $t0 = $t0.wrapping_add(q.wrapping_mul($t1));
    };
}

/// Canonical `a^-1 mod P` for `0 < a < P` by the classical Euclidean algorithm
/// on `(P, a)` with unsigned cofactors (variable time).
///
/// Invariants before every division step, with `x` the input:
///
/// * `x * t1 = r1` and `x * t0 = -r0` (mod `P`);
/// * `t0 * r1 + t1 * r0 = P` as integers, so a cofactor is at most `P` while
///   the other remainder is nonzero: no cofactor update can wrap;
/// * the divisor of the step is nonzero.
///
/// When a remainder reaches zero the divisor divides `P` and is below `P`, so
/// it is `1` and its cofactor is the inverse up to the recorded sign.
///
/// The loop body holds six steps so that the four values rotate through
/// registers without a copy at the loop edge.
#[inline(never)]
fn inv_vartime_raw(a: u64) -> u64 {
    let mut r0 = P;
    let mut r1 = a;
    let mut t0 = 0u64;
    let mut t1 = 1u64;
    loop {
        euclid_step!(r0, r1, t0, t1, t1);
        euclid_step!(r1, r0, t1, t0, P.wrapping_sub(t0));
        euclid_step!(r0, r1, t0, t1, t1);
        euclid_step!(r1, r0, t1, t0, P.wrapping_sub(t0));
        euclid_step!(r0, r1, t0, t1, t1);
        euclid_step!(r1, r0, t1, t0, P.wrapping_sub(t0));
    }
}

/// `x^(2^k) mod P` up to a multiple of `P`: any `u64` in, any `u64` out.
#[inline(never)]
fn pow2_raw(mut x: u64, mut k: usize) -> u64 {
    while k >= 2 {
        x = square_lazy(x);
        x = square_lazy(x);
        k = k.wrapping_sub(2);
    }
    if k != 0 {
        x = square_lazy(x);
    }
    x
}

/// Quadratic binomial extension `Goldilocks[X] / (X^2 - 7)`, matching Plonky3's
/// `BinomialExtensionField<Goldilocks, 2>`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(transparent)]
pub struct GoldilocksExt2(pub(crate) [u64; 2]);

/// Alias for [`GoldilocksExt2`].
pub type Ext2 = GoldilocksExt2;

#[allow(clippy::should_implement_trait)]
impl GoldilocksExt2 {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self([0; 2]);
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self([1, 0]);

    /// Build from the coordinates of `1, X`.
    #[inline(always)]
    pub const fn new(a: Goldilocks, b: Goldilocks) -> Self {
        Self([a.0, b.0])
    }

    /// The coordinates of `1, X`.
    #[inline(always)]
    pub const fn coords(self) -> [Goldilocks; 2] {
        [Goldilocks(self.0[0]), Goldilocks(self.0[1])]
    }

    /// Embed a base-field `Goldilocks` element into `GoldilocksExt2`.
    #[inline(always)]
    pub const fn from_base(v: Goldilocks) -> Self {
        Self([v.0, 0])
    }

    /// Extension-field addition.
    #[inline(always)]
    pub const fn add(self, r: Self) -> Self {
        Self([add_raw(self.0[0], r.0[0]), add_raw(self.0[1], r.0[1])])
    }

    /// Extension-field subtraction.
    #[inline(always)]
    pub const fn sub(self, r: Self) -> Self {
        Self([sub_raw(self.0[0], r.0[0]), sub_raw(self.0[1], r.0[1])])
    }

    /// Extension-field additive inverse.
    #[inline(always)]
    pub const fn neg(self) -> Self {
        Self([neg_raw(self.0[0]), neg_raw(self.0[1])])
    }

    /// Multiplication in `Goldilocks[X] / (X^2 - 7)` via Karatsuba (three base
    /// multiplications and a shift-subtract multiply by `7`).
    #[inline(always)]
    pub const fn mul(self, r: Self) -> Self {
        let a0 = self.0[0];
        let a1 = self.0[1];
        let b0 = r.0[0];
        let b1 = r.0[1];
        let v0 = mul_raw(a0, b0);
        let v1 = mul_raw(a1, b1);
        let sa = add_raw(a0, a1);
        let sb = add_raw(b0, b1);
        let v2 = mul_raw(sa, sb);
        let c0 = add_raw(v0, mul7_raw(v1));
        let c1 = sub_raw(sub_raw(v2, v0), v1);
        Self([c0, c1])
    }

    /// Squaring in `Goldilocks[X] / (X^2 - 7)`: `(a0^2 + 7 a1^2, 2 a0 a1)`.
    #[inline(always)]
    pub const fn square(self) -> Self {
        let a0 = self.0[0];
        let a1 = self.0[1];
        let s0 = square_raw(a0);
        let s1 = square_raw(a1);
        let p = mul_raw(a0, a1);
        let c0 = add_raw(s0, mul7_raw(s1));
        let c1 = add_raw(p, p);
        Self([c0, c1])
    }

    /// Multiply each coordinate by a base-field `Goldilocks` scalar.
    #[inline(always)]
    pub const fn mul_base(self, r: Goldilocks) -> Self {
        Self([mul_raw(self.0[0], r.0), mul_raw(self.0[1], r.0)])
    }

    /// Multiplicative inverse, or `None` for zero.
    ///
    /// Computes `(a0 - a1 X) / (a0^2 - 7 a1^2)` with one base-field inversion.
    ///
    /// The base-field inversion follows a fixed addition chain for nonzero
    /// inputs. The zero test and modular corrections depend on the data,
    /// so this function has no constant-time guarantee.
    #[must_use = "returns None when the input is zero"]
    pub fn try_inv(self) -> Option<Self> {
        let a0 = self.0[0];
        let a1 = self.0[1];
        let norm = sub_raw(square_raw(a0), mul7_raw(square_raw(a1)));
        let inv = match Goldilocks(norm).try_inv() {
            Some(v) => v.0,
            None => return None,
        };
        let c0 = mul_raw(a0, inv);
        let c1 = mul_raw(neg_raw(a1), inv);
        Some(Self([c0, c1]))
    }

    /// [`Self::try_inv`] with the base-field inversion done by
    /// [`Goldilocks::try_inv_vartime`]. **Variable time**: public data only.
    #[must_use = "returns None when the input is zero"]
    pub fn try_inv_vartime(self) -> Option<Self> {
        let a0 = self.0[0];
        let a1 = self.0[1];
        let norm = sub_raw(square_raw(a0), mul7_raw(square_raw(a1)));
        let inv = match Goldilocks(norm).try_inv_vartime() {
            Some(v) => v.0,
            None => return None,
        };
        let c0 = mul_raw(a0, inv);
        let c1 = mul_raw(neg_raw(a1), inv);
        Some(Self([c0, c1]))
    }

    /// Inner product of an extension slice with a base-field slice over their
    /// common length.
    ///
    /// ```
    /// use solmath_fields::{Goldilocks, GoldilocksExt2};
    /// let e = GoldilocksExt2::new(Goldilocks::reduce(1), Goldilocks::reduce(2));
    /// assert_eq!(GoldilocksExt2::dot_base(&[e], &[Goldilocks::reduce(5)]), e.mul_base(Goldilocks::reduce(5)));
    /// ```
    pub fn dot_base(a: &[Self], b: &[Goldilocks]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut a = &a[..n];
        let mut b = &b[..n];
        let mut c0 = 0u64;
        let mut c1 = 0u64;
        while !a.is_empty() && !b.is_empty() {
            let chunk = if a.len() > 1_048_576 {
                1_048_576
            } else {
                a.len()
            };
            let (p0, p1) = ext2_dot_base_chunk(&a[..chunk], &b[..chunk]);
            c0 = add_raw(c0, p0);
            c1 = add_raw(c1, p1);
            a = &a[chunk..];
            b = &b[chunk..];
        }
        Self([c0, c1])
    }

    /// Inner product of two extension slices over their common length,
    /// accumulating the three unreduced degree coefficients per chunk and
    /// applying `X^2 = 7` once per chunk.
    ///
    /// ```
    /// use solmath_fields::{Goldilocks, GoldilocksExt2};
    /// let x = GoldilocksExt2::new(Goldilocks::reduce(1), Goldilocks::reduce(2));
    /// let y = GoldilocksExt2::new(Goldilocks::reduce(3), Goldilocks::reduce(4));
    /// assert_eq!(GoldilocksExt2::dot_product(&[x], &[y]), x.mul(y));
    /// ```
    pub fn dot_product(a: &[Self], b: &[Self]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut a = &a[..n];
        let mut b = &b[..n];
        let mut c0 = 0u64;
        let mut c1 = 0u64;
        while !a.is_empty() && !b.is_empty() {
            let chunk = if a.len() > 524_288 { 524_288 } else { a.len() };
            let (p0, p1) = ext2_dot_chunk(&a[..chunk], &b[..chunk]);
            c0 = add_raw(c0, p0);
            c1 = add_raw(c1, p1);
            a = &a[chunk..];
            b = &b[chunk..];
        }
        Self([c0, c1])
    }

    /// Invert every element of `vals` in place using norm-based Montgomery
    /// batch inversion and caller-provided `scratch` (length at least
    /// `vals.len()`).
    ///
    /// Reduces all inversions to a single base-field `Goldilocks::try_inv`.
    /// Requires `scratch.len() >= vals.len()` (only `scratch[..vals.len()]` is
    /// used). Returns `false` if `scratch.len() < vals.len()` or if any entry of
    /// `vals` is zero; on `false`, `vals` is unchanged and the contents of
    /// `scratch` are unspecified. Overwrites `vals` in place; for the
    /// out-of-place form that writes into a second slice, use
    /// [`GoldilocksExt2::batch_inv_into`].
    ///
    /// ```
    /// use solmath_fields::{Goldilocks, GoldilocksExt2};
    /// let e = GoldilocksExt2::new(Goldilocks::reduce(1), Goldilocks::reduce(2));
    /// let mut vals = [e];
    /// let mut scratch = [GoldilocksExt2::ZERO; 1];
    /// assert!(GoldilocksExt2::batch_inv(&mut vals, &mut scratch));
    /// assert_eq!(e.mul(vals[0]), GoldilocksExt2::ONE);
    /// ```
    ///
    /// The base-field inversion follows a fixed addition chain for nonzero
    /// inputs. The zero test and modular corrections depend on the data,
    /// so this function has no constant-time guarantee.
    #[must_use = "returns false and leaves vals unchanged on a zero entry or short scratch"]
    pub fn batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool {
        let n = vals.len();
        if n == 0 {
            return true;
        }
        if scratch.len() < n {
            return false;
        }
        let scratch = &mut scratch[..n];
        let mut acc = 1u64;
        let mut i = 0usize;
        while i < n {
            let a0 = vals[i].0[0];
            let a1 = vals[i].0[1];
            let norm = sub_raw(square_raw(a0), mul7_raw(square_raw(a1)));
            scratch[i] = Self([acc, norm]);
            acc = mul_raw(acc, norm);
            i = i.wrapping_add(1);
        }
        let mut inv_acc = match Goldilocks(acc).try_inv() {
            Some(v) => v.0,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            let prefix = scratch[j].0[0];
            let norm = scratch[j].0[1];
            let inv = mul_raw(prefix, inv_acc);
            inv_acc = mul_raw(inv_acc, norm);
            let a0 = vals[j].0[0];
            let a1 = vals[j].0[1];
            vals[j] = Self([mul_raw(a0, inv), mul_raw(neg_raw(a1), inv)]);
        }
        true
    }

    /// [`Self::batch_inv`] with the base-field inversion done by
    /// [`Goldilocks::try_inv_vartime`]. **Variable time**: public data only.
    ///
    /// Requires `scratch.len() >= vals.len()` (only `scratch[..vals.len()]` is
    /// used). Returns `false` if `scratch.len() < vals.len()` or if any entry of
    /// `vals` is zero; on `false`, `vals` is unchanged and the contents of
    /// `scratch` are unspecified.
    #[must_use = "returns false and leaves vals unchanged on a zero entry or short scratch"]
    pub fn batch_inv_vartime(vals: &mut [Self], scratch: &mut [Self]) -> bool {
        let n = vals.len();
        if n == 0 {
            return true;
        }
        if scratch.len() < n {
            return false;
        }
        let scratch = &mut scratch[..n];
        let mut acc = 1u64;
        let mut i = 0usize;
        while i < n {
            let a0 = vals[i].0[0];
            let a1 = vals[i].0[1];
            let norm = sub_raw(square_raw(a0), mul7_raw(square_raw(a1)));
            scratch[i] = Self([acc, norm]);
            acc = mul_raw(acc, norm);
            i = i.wrapping_add(1);
        }
        let mut inv_acc = match Goldilocks(acc).try_inv_vartime() {
            Some(v) => v.0,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            let prefix = scratch[j].0[0];
            let norm = scratch[j].0[1];
            let inv = mul_raw(prefix, inv_acc);
            inv_acc = mul_raw(inv_acc, norm);
            let a0 = vals[j].0[0];
            let a1 = vals[j].0[1];
            vals[j] = Self([mul_raw(a0, inv), mul_raw(neg_raw(a1), inv)]);
        }
        true
    }

    /// Evaluate `coeffs[0] + coeffs[1] * x + ... + coeffs[n - 1] * x^(n - 1)`
    /// via Horner's method. Returns `ZERO` for an empty slice.
    ///
    /// ```
    /// use solmath_fields::{Goldilocks, GoldilocksExt2};
    /// let c0 = GoldilocksExt2::from_base(Goldilocks::reduce(1));
    /// let c1 = GoldilocksExt2::from_base(Goldilocks::reduce(2));
    /// let x = GoldilocksExt2::from_base(Goldilocks::reduce(5));
    /// assert_eq!(GoldilocksExt2::eval_poly(&[c0, c1], x), GoldilocksExt2::from_base(Goldilocks::reduce(11)));
    /// ```
    #[inline(never)]
    pub fn eval_poly(coeffs: &[Self], x: Self) -> Self {
        let mut acc = Self::ZERO;
        let mut i = coeffs.len();
        while i > 0 {
            i = i.wrapping_sub(1);
            acc = acc.mul(x).add(coeffs[i]);
        }
        acc
    }

    /// Decode 16 little-endian bytes, rejecting non-canonical limbs.
    #[must_use = "returns None on wrong length or non-canonical input"]
    #[inline(always)]
    pub const fn from_le_bytes(b: &[u8; 16]) -> Option<Self> {
        let a = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        let c = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
        if a < P && c < P {
            Some(Self([a, c]))
        } else {
            None
        }
    }

    /// Encode the two canonical coordinates as 16 little-endian bytes.
    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&self.0[0].to_le_bytes());
        out[8..16].copy_from_slice(&self.0[1].to_le_bytes());
        out
    }

    /// Invert every element of `xs` into `out` via base-field norms, using
    /// `out` as scratch so no separate scratch buffer is needed.
    ///
    /// Requires `out.len() == xs.len()`. Returns `false` if `out.len() != xs.len()`
    /// or if any entry of `xs` is zero; on `false`, `xs` is unchanged and the
    /// contents of `out` are unspecified. Writes the inverses into `out` and
    /// leaves `xs` unchanged on `true`; for the in-place form that overwrites
    /// its first argument, use [`GoldilocksExt2::batch_inv`].
    ///
    /// ```
    /// use solmath_fields::{Goldilocks, GoldilocksExt2};
    /// let e = GoldilocksExt2::new(Goldilocks::reduce(1), Goldilocks::reduce(2));
    /// let xs = [e];
    /// let mut out = [GoldilocksExt2::ZERO; 1];
    /// assert!(GoldilocksExt2::batch_inv_into(&xs, &mut out));
    /// assert_eq!(xs[0].mul(out[0]), GoldilocksExt2::ONE);
    /// ```
    ///
    /// The base-field inversion follows a fixed addition chain for nonzero
    /// inputs. The zero test and modular corrections depend on the data,
    /// so this function has no constant-time guarantee.
    #[must_use = "returns false if xs contains zero or out.len() != xs.len()"]
    pub fn batch_inv_into(xs: &[Self], out: &mut [Self]) -> bool {
        let n = xs.len();
        if out.len() != n {
            return false;
        }
        if n == 0 {
            return true;
        }
        let mut acc = 1u64;
        let mut i = 0usize;
        while i < n {
            let a0 = xs[i].0[0];
            let a1 = xs[i].0[1];
            let norm = sub_raw(square_raw(a0), mul7_raw(square_raw(a1)));
            out[i] = Self([acc, norm]);
            acc = mul_raw(acc, norm);
            i = i.wrapping_add(1);
        }
        let mut inv_acc = match Goldilocks(acc).try_inv() {
            Some(v) => v.0,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            let prefix = out[j].0[0];
            let norm = out[j].0[1];
            let inv = mul_raw(prefix, inv_acc);
            inv_acc = mul_raw(inv_acc, norm);
            let a0 = xs[j].0[0];
            let a1 = xs[j].0[1];
            out[j] = Self([mul_raw(a0, inv), mul_raw(neg_raw(a1), inv)]);
        }
        true
    }
}

/// Accumulate `sum(a[i].0[k] * b[i].0)` for one coordinate `k` of `Ext2` (up to `1_048_576` terms).
#[inline(never)]
fn ext2_dot_coord_base(a: &[GoldilocksExt2], b: &[Goldilocks], k: usize) -> u64 {
    if k >= 2 {
        return 0;
    }
    let mut n0 = 0u64;
    let mut k0 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[k] as u32 as u64).wrapping_mul(pb[0].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[1].0[k] as u32 as u64).wrapping_mul(pb[1].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[2].0[k] as u32 as u64).wrapping_mul(pb[2].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[3].0[k] as u32 as u64).wrapping_mul(pb[3].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[k] as u32 as u64).wrapping_mul(pb[0].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut n1 = 0u64;
    let mut k1 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[k] as u32 as u64).wrapping_mul(pb[0].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[1].0[k] as u32 as u64).wrapping_mul(pb[1].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[2].0[k] as u32 as u64).wrapping_mul(pb[2].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[3].0[k] as u32 as u64).wrapping_mul(pb[3].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[k] as u32 as u64).wrapping_mul(pb[0].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[k] >> 32u32).wrapping_mul(pb[0].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[1].0[k] >> 32u32).wrapping_mul(pb[1].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[2].0[k] >> 32u32).wrapping_mul(pb[2].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[3].0[k] >> 32u32).wrapping_mul(pb[3].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[k] >> 32u32).wrapping_mul(pb[0].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut n2 = 0u64;
    let mut k2 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[k] >> 32u32).wrapping_mul(pb[0].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[1].0[k] >> 32u32).wrapping_mul(pb[1].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[2].0[k] >> 32u32).wrapping_mul(pb[2].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[3].0[k] >> 32u32).wrapping_mul(pb[3].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[k] >> 32u32).wrapping_mul(pb[0].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    finish_borrow(n0, k0, n1, k1, n2, k2)
}

#[inline(never)]
fn ext2_dot_base_chunk(a: &[GoldilocksExt2], b: &[Goldilocks]) -> (u64, u64) {
    (ext2_dot_coord_base(a, b, 0), ext2_dot_coord_base(a, b, 1))
}

/// Accumulate `sum(a[i].0[ka] * b[i].0[kb])` over a chunk of `Ext2` pairs.
#[inline(never)]
fn ext2_dot_pair(a: &[GoldilocksExt2], b: &[GoldilocksExt2], ka: usize, kb: usize) -> u64 {
    if ka >= 2 || kb >= 2 {
        return 0;
    }
    let mut n0 = 0u64;
    let mut k0 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[ka] as u32 as u64).wrapping_mul(pb[0].0[kb] as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[1].0[ka] as u32 as u64).wrapping_mul(pb[1].0[kb] as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[2].0[ka] as u32 as u64).wrapping_mul(pb[2].0[kb] as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[3].0[ka] as u32 as u64).wrapping_mul(pb[3].0[kb] as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[ka] as u32 as u64).wrapping_mul(pb[0].0[kb] as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut n1 = 0u64;
    let mut k1 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[ka] as u32 as u64).wrapping_mul(pb[0].0[kb] >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[1].0[ka] as u32 as u64).wrapping_mul(pb[1].0[kb] >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[2].0[ka] as u32 as u64).wrapping_mul(pb[2].0[kb] >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[3].0[ka] as u32 as u64).wrapping_mul(pb[3].0[kb] >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[ka] as u32 as u64).wrapping_mul(pb[0].0[kb] >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[ka] >> 32u32).wrapping_mul(pb[0].0[kb] as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[1].0[ka] >> 32u32).wrapping_mul(pb[1].0[kb] as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[2].0[ka] >> 32u32).wrapping_mul(pb[2].0[kb] as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[3].0[ka] >> 32u32).wrapping_mul(pb[3].0[kb] as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[ka] >> 32u32).wrapping_mul(pb[0].0[kb] as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut n2 = 0u64;
    let mut k2 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[ka] >> 32u32).wrapping_mul(pb[0].0[kb] >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[1].0[ka] >> 32u32).wrapping_mul(pb[1].0[kb] >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[2].0[ka] >> 32u32).wrapping_mul(pb[2].0[kb] >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[3].0[ka] >> 32u32).wrapping_mul(pb[3].0[kb] >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[ka] >> 32u32).wrapping_mul(pb[0].0[kb] >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    finish_borrow(n0, k0, n1, k1, n2, k2)
}

#[inline(never)]
fn ext2_dot_chunk(a: &[GoldilocksExt2], b: &[GoldilocksExt2]) -> (u64, u64) {
    let d0 = ext2_dot_pair(a, b, 0, 0);
    let d2 = ext2_dot_pair(a, b, 1, 1);
    let d1a = ext2_dot_pair(a, b, 0, 1);
    let d1b = ext2_dot_pair(a, b, 1, 0);
    (add_raw(d0, mul7_raw(d2)), add_raw(d1a, d1b))
}

/// Degree-5 binomial extension `Goldilocks[X] / (X^5 - 3)`, matching Plonky3's
/// `BinomialExtensionField<Goldilocks, 5>`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(transparent)]
pub struct GoldilocksExt5(pub(crate) [u64; 5]);

/// Alias for [`GoldilocksExt5`].
pub type Ext5 = GoldilocksExt5;

#[allow(clippy::should_implement_trait)]
impl GoldilocksExt5 {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self([0; 5]);
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);

    /// Build from the coordinates of `1, X, X^2, X^3, X^4`.
    #[inline(always)]
    pub const fn new(
        a: Goldilocks,
        b: Goldilocks,
        c: Goldilocks,
        d: Goldilocks,
        e: Goldilocks,
    ) -> Self {
        Self([a.0, b.0, c.0, d.0, e.0])
    }

    /// The coordinates of `1, X, X^2, X^3, X^4`.
    #[inline(always)]
    pub const fn coords(self) -> [Goldilocks; 5] {
        [
            Goldilocks(self.0[0]),
            Goldilocks(self.0[1]),
            Goldilocks(self.0[2]),
            Goldilocks(self.0[3]),
            Goldilocks(self.0[4]),
        ]
    }

    /// Embed a base-field `Goldilocks` element into `GoldilocksExt5`.
    #[inline(always)]
    pub const fn from_base(v: Goldilocks) -> Self {
        Self([v.0, 0, 0, 0, 0])
    }

    /// Extension-field addition.
    #[inline(always)]
    pub const fn add(self, r: Self) -> Self {
        Self([
            add_raw(self.0[0], r.0[0]),
            add_raw(self.0[1], r.0[1]),
            add_raw(self.0[2], r.0[2]),
            add_raw(self.0[3], r.0[3]),
            add_raw(self.0[4], r.0[4]),
        ])
    }

    /// Extension-field subtraction.
    #[inline(always)]
    pub const fn sub(self, r: Self) -> Self {
        Self([
            sub_raw(self.0[0], r.0[0]),
            sub_raw(self.0[1], r.0[1]),
            sub_raw(self.0[2], r.0[2]),
            sub_raw(self.0[3], r.0[3]),
            sub_raw(self.0[4], r.0[4]),
        ])
    }

    /// Extension-field additive inverse.
    #[inline(always)]
    pub const fn neg(self) -> Self {
        Self([
            neg_raw(self.0[0]),
            neg_raw(self.0[1]),
            neg_raw(self.0[2]),
            neg_raw(self.0[3]),
            neg_raw(self.0[4]),
        ])
    }

    /// Multiplication in `Goldilocks[X] / (X^5 - 3)` with pre-scaled `3 * b`
    /// coordinates and one lazy reduction per output coordinate.
    #[inline(always)]
    pub const fn mul(self, r: Self) -> Self {
        let a = self.0;
        let b0 = r.0[0];
        let b1 = r.0[1];
        let b2 = r.0[2];
        let b3 = r.0[3];
        let b4 = r.0[4];
        let tb1 = mul3_raw(b1);
        let tb2 = mul3_raw(b2);
        let tb3 = mul3_raw(b3);
        let tb4 = mul3_raw(b4);
        let c0 = dot5_raw(a, [b0, tb4, tb3, tb2, tb1]);
        let c1 = dot5_raw(a, [b1, b0, tb4, tb3, tb2]);
        let c2 = dot5_raw(a, [b2, b1, b0, tb4, tb3]);
        let c3 = dot5_raw(a, [b3, b2, b1, b0, tb4]);
        let c4 = dot5_raw(a, [b4, b3, b2, b1, b0]);
        Self([c0, c1, c2, c3, c4])
    }

    /// Squaring in `Goldilocks[X] / (X^5 - 3)` with 15 products and 5 reductions.
    #[inline(always)]
    pub const fn square(self) -> Self {
        let a0 = self.0[0];
        let a1 = self.0[1];
        let a2 = self.0[2];
        let a3 = self.0[3];
        let a4 = self.0[4];
        let d0 = add_raw(a0, a0);
        let d1 = add_raw(a1, a1);
        let d2 = add_raw(a2, a2);
        let d3 = add_raw(a3, a3);
        let t3 = mul3_raw(a3);
        let t4 = mul3_raw(a4);
        let c0 = dot3_raw([a0, d1, d2], [a0, t4, t3]);
        let c1 = dot3_raw([d0, d2, a3], [a1, t4, t3]);
        let c2 = dot3_raw([d0, a1, d3], [a2, a1, t4]);
        let c3 = dot3_raw([d0, d1, a4], [a3, a2, t4]);
        let c4 = dot3_raw([d0, d1, a2], [a4, a3, a2]);
        Self([c0, c1, c2, c3, c4])
    }

    /// Multiply each coordinate by a base-field `Goldilocks` scalar.
    #[inline(always)]
    pub const fn mul_base(self, r: Goldilocks) -> Self {
        Self([
            mul_raw(self.0[0], r.0),
            mul_raw(self.0[1], r.0),
            mul_raw(self.0[2], r.0),
            mul_raw(self.0[3], r.0),
            mul_raw(self.0[4], r.0),
        ])
    }

    /// Multiplicative inverse, or `None` for zero.
    ///
    /// Computes the conjugate product `conj = sigma(a) * sigma^2(a) * sigma^3(a) * sigma^4(a)`
    /// in two `GoldilocksExt5` multiplications via the Frobenius automorphism
    /// `sigma(X) = ZETA * X`, then divides by the base-field norm `a * conj`.
    ///
    /// The base-field inversion follows a fixed addition chain for nonzero
    /// inputs. The zero test and modular corrections depend on the data,
    /// so this function has no constant-time guarantee.
    #[must_use = "returns None when the input is zero"]
    pub fn try_inv(self) -> Option<Self> {
        let f1 = frob1(self);
        let f2 = frob2(self);
        let p12 = f1.mul(f2);
        let p34 = frob2(p12);
        let conj = p12.mul(p34);
        let norm = dot5_raw(
            self.0,
            [
                conj.0[0],
                mul3_raw(conj.0[4]),
                mul3_raw(conj.0[3]),
                mul3_raw(conj.0[2]),
                mul3_raw(conj.0[1]),
            ],
        );
        let inv = match Goldilocks(norm).try_inv() {
            Some(v) => v.0,
            None => return None,
        };
        Some(conj.mul_base(Goldilocks(inv)))
    }

    /// [`Self::try_inv`] with the base-field inversion done by
    /// [`Goldilocks::try_inv_vartime`]. **Variable time**: public data only.
    #[must_use = "returns None when the input is zero"]
    pub fn try_inv_vartime(self) -> Option<Self> {
        let f1 = frob1(self);
        let f2 = frob2(self);
        let p12 = f1.mul(f2);
        let p34 = frob2(p12);
        let conj = p12.mul(p34);
        let norm = dot5_raw(
            self.0,
            [
                conj.0[0],
                mul3_raw(conj.0[4]),
                mul3_raw(conj.0[3]),
                mul3_raw(conj.0[2]),
                mul3_raw(conj.0[1]),
            ],
        );
        let inv = match Goldilocks(norm).try_inv_vartime() {
            Some(v) => v.0,
            None => return None,
        };
        Some(conj.mul_base(Goldilocks(inv)))
    }

    /// Inner product of an extension slice with a base-field slice over their
    /// common length.
    ///
    /// ```
    /// use solmath_fields::{Goldilocks, GoldilocksExt5};
    /// let e = GoldilocksExt5::new(
    ///     Goldilocks::reduce(1), Goldilocks::reduce(2), Goldilocks::reduce(3),
    ///     Goldilocks::reduce(4), Goldilocks::reduce(5),
    /// );
    /// assert_eq!(GoldilocksExt5::dot_base(&[e], &[Goldilocks::reduce(6)]), e.mul_base(Goldilocks::reduce(6)));
    /// ```
    pub fn dot_base(a: &[Self], b: &[Goldilocks]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut a = &a[..n];
        let mut b = &b[..n];
        let mut acc = [0u64; 5];
        while !a.is_empty() && !b.is_empty() {
            let chunk = if a.len() > 1_048_576 {
                1_048_576
            } else {
                a.len()
            };
            let mut k = 0usize;
            while k < 5 {
                let part = ext5_dot_coord_base(&a[..chunk], &b[..chunk], k);
                acc[k] = add_raw(acc[k], part);
                k = k.wrapping_add(1);
            }
            a = &a[chunk..];
            b = &b[chunk..];
        }
        Self(acc)
    }

    /// Inner product of two extension slices over their common length,
    /// accumulating the nine unreduced degree coefficients per chunk and
    /// applying `X^5 = 3` once per chunk.
    ///
    /// ```
    /// use solmath_fields::{Goldilocks, GoldilocksExt5};
    /// let x = GoldilocksExt5::new(
    ///     Goldilocks::reduce(1), Goldilocks::reduce(2), Goldilocks::reduce(3),
    ///     Goldilocks::reduce(4), Goldilocks::reduce(5),
    /// );
    /// let y = GoldilocksExt5::new(
    ///     Goldilocks::reduce(6), Goldilocks::reduce(7), Goldilocks::reduce(8),
    ///     Goldilocks::reduce(9), Goldilocks::reduce(10),
    /// );
    /// assert_eq!(GoldilocksExt5::dot_product(&[x], &[y]), x.mul(y));
    /// ```
    pub fn dot_product(a: &[Self], b: &[Self]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut a = &a[..n];
        let mut b = &b[..n];
        let mut acc = Self::ZERO;
        while !a.is_empty() && !b.is_empty() {
            let chunk = if a.len() > 524_288 { 524_288 } else { a.len() };
            let part = ext5_dot_chunk(&a[..chunk], &b[..chunk]);
            acc = acc.add(part);
            a = &a[chunk..];
            b = &b[chunk..];
        }
        acc
    }

    /// Invert every element of `vals` in place using Montgomery's trick and
    /// caller-provided `scratch` (length at least `vals.len()`).
    ///
    /// Requires `scratch.len() >= vals.len()` (only `scratch[..vals.len()]` is
    /// used). Returns `false` if `scratch.len() < vals.len()` or if any entry of
    /// `vals` is zero; on `false`, `vals` is unchanged and the contents of
    /// `scratch` are unspecified. Overwrites `vals` in place; for the
    /// out-of-place form that writes into a second slice, use
    /// [`GoldilocksExt5::batch_inv_into`].
    ///
    /// ```
    /// use solmath_fields::{Goldilocks, GoldilocksExt5};
    /// let e = GoldilocksExt5::new(
    ///     Goldilocks::reduce(1), Goldilocks::reduce(2), Goldilocks::reduce(3),
    ///     Goldilocks::reduce(4), Goldilocks::reduce(5),
    /// );
    /// let mut vals = [e];
    /// let mut scratch = [GoldilocksExt5::ZERO; 1];
    /// assert!(GoldilocksExt5::batch_inv(&mut vals, &mut scratch));
    /// assert_eq!(e.mul(vals[0]), GoldilocksExt5::ONE);
    /// ```
    ///
    /// The base-field inversion follows a fixed addition chain for nonzero
    /// inputs. The zero test and modular corrections depend on the data,
    /// so this function has no constant-time guarantee.
    #[must_use = "returns false and leaves vals unchanged on a zero entry or short scratch"]
    pub fn batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool {
        let n = vals.len();
        if n == 0 {
            return true;
        }
        if scratch.len() < n {
            return false;
        }
        let scratch = &mut scratch[..n];
        let mut acc = Self::ONE;
        let mut i = 0usize;
        while i < n {
            scratch[i] = acc;
            acc = acc.mul(vals[i]);
            i = i.wrapping_add(1);
        }
        let mut inv = match acc.try_inv() {
            Some(v) => v,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            let cur = vals[j];
            vals[j] = scratch[j].mul(inv);
            inv = inv.mul(cur);
        }
        true
    }

    /// [`Self::batch_inv`] with the base-field inversion done by
    /// [`Goldilocks::try_inv_vartime`]. **Variable time**: public data only.
    ///
    /// Requires `scratch.len() >= vals.len()` (only `scratch[..vals.len()]` is
    /// used). Returns `false` if `scratch.len() < vals.len()` or if any entry of
    /// `vals` is zero; on `false`, `vals` is unchanged and the contents of
    /// `scratch` are unspecified.
    #[must_use = "returns false and leaves vals unchanged on a zero entry or short scratch"]
    pub fn batch_inv_vartime(vals: &mut [Self], scratch: &mut [Self]) -> bool {
        let n = vals.len();
        if n == 0 {
            return true;
        }
        if scratch.len() < n {
            return false;
        }
        let scratch = &mut scratch[..n];
        let mut acc = Self::ONE;
        let mut i = 0usize;
        while i < n {
            scratch[i] = acc;
            acc = acc.mul(vals[i]);
            i = i.wrapping_add(1);
        }
        let mut inv = match acc.try_inv_vartime() {
            Some(v) => v,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            let cur = vals[j];
            vals[j] = scratch[j].mul(inv);
            inv = inv.mul(cur);
        }
        true
    }

    /// Evaluate `coeffs[0] + coeffs[1] * x + ... + coeffs[n - 1] * x^(n - 1)`
    /// via Horner's method with pre-scaled `3 * x` coordinates. Returns `ZERO`
    /// for an empty slice.
    ///
    /// ```
    /// use solmath_fields::{Goldilocks, GoldilocksExt5};
    /// let c0 = GoldilocksExt5::from_base(Goldilocks::reduce(1));
    /// let c1 = GoldilocksExt5::from_base(Goldilocks::reduce(2));
    /// let x = GoldilocksExt5::from_base(Goldilocks::reduce(5));
    /// assert_eq!(GoldilocksExt5::eval_poly(&[c0, c1], x), GoldilocksExt5::from_base(Goldilocks::reduce(11)));
    /// ```
    #[inline(never)]
    pub fn eval_poly(coeffs: &[Self], x: Self) -> Self {
        let b0 = x.0[0];
        let b1 = x.0[1];
        let b2 = x.0[2];
        let b3 = x.0[3];
        let b4 = x.0[4];
        let tb1 = mul3_raw(b1);
        let tb2 = mul3_raw(b2);
        let tb3 = mul3_raw(b3);
        let tb4 = mul3_raw(b4);
        let mut a = [0u64; 5];
        let mut i = coeffs.len();
        while i > 0 {
            i = i.wrapping_sub(1);
            let d = coeffs[i].0;
            let c0 = add_raw(dot5_raw(a, [b0, tb4, tb3, tb2, tb1]), d[0]);
            let c1 = add_raw(dot5_raw(a, [b1, b0, tb4, tb3, tb2]), d[1]);
            let c2 = add_raw(dot5_raw(a, [b2, b1, b0, tb4, tb3]), d[2]);
            let c3 = add_raw(dot5_raw(a, [b3, b2, b1, b0, tb4]), d[3]);
            let c4 = add_raw(dot5_raw(a, [b4, b3, b2, b1, b0]), d[4]);
            a = [c0, c1, c2, c3, c4];
        }
        Self(a)
    }

    /// Decode 40 little-endian bytes, rejecting non-canonical limbs.
    #[must_use = "returns None on wrong length or non-canonical input"]
    #[inline(always)]
    pub const fn from_le_bytes(b: &[u8; 40]) -> Option<Self> {
        let a0 = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        let a1 = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
        let a2 = u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]);
        let a3 = u64::from_le_bytes([b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]]);
        let a4 = u64::from_le_bytes([b[32], b[33], b[34], b[35], b[36], b[37], b[38], b[39]]);
        if a0 < P && a1 < P && a2 < P && a3 < P && a4 < P {
            Some(Self([a0, a1, a2, a3, a4]))
        } else {
            None
        }
    }

    /// Encode the five canonical coordinates as 40 little-endian bytes.
    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 40] {
        let mut out = [0u8; 40];
        out[0..8].copy_from_slice(&self.0[0].to_le_bytes());
        out[8..16].copy_from_slice(&self.0[1].to_le_bytes());
        out[16..24].copy_from_slice(&self.0[2].to_le_bytes());
        out[24..32].copy_from_slice(&self.0[3].to_le_bytes());
        out[32..40].copy_from_slice(&self.0[4].to_le_bytes());
        out
    }

    /// Invert every element of `xs` into `out` using Montgomery's trick, using
    /// `out` as scratch so no separate scratch buffer is needed.
    ///
    /// Requires `out.len() == xs.len()`. Returns `false` if `out.len() != xs.len()`
    /// or if any entry of `xs` is zero; on `false`, `xs` is unchanged and the
    /// contents of `out` are unspecified. Writes the inverses into `out` and
    /// leaves `xs` unchanged on `true`; for the in-place form that overwrites
    /// its first argument, use [`GoldilocksExt5::batch_inv`].
    ///
    /// ```
    /// use solmath_fields::{Goldilocks, GoldilocksExt5};
    /// let e = GoldilocksExt5::new(
    ///     Goldilocks::reduce(1), Goldilocks::reduce(2), Goldilocks::reduce(3),
    ///     Goldilocks::reduce(4), Goldilocks::reduce(5),
    /// );
    /// let xs = [e];
    /// let mut out = [GoldilocksExt5::ZERO; 1];
    /// assert!(GoldilocksExt5::batch_inv_into(&xs, &mut out));
    /// assert_eq!(xs[0].mul(out[0]), GoldilocksExt5::ONE);
    /// ```
    ///
    /// The base-field inversion follows a fixed addition chain for nonzero
    /// inputs. The zero test and modular corrections depend on the data,
    /// so this function has no constant-time guarantee.
    #[must_use = "returns false if xs contains zero or out.len() != xs.len()"]
    pub fn batch_inv_into(xs: &[Self], out: &mut [Self]) -> bool {
        let n = xs.len();
        if out.len() != n {
            return false;
        }
        if n == 0 {
            return true;
        }
        let mut acc = Self::ONE;
        let mut i = 0usize;
        while i < n {
            out[i] = acc;
            acc = acc.mul(xs[i]);
            i = i.wrapping_add(1);
        }
        let mut inv = match acc.try_inv() {
            Some(v) => v,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            out[j] = out[j].mul(inv);
            inv = inv.mul(xs[j]);
        }
        true
    }
}

/// Frobenius automorphism `sigma(a0 + a1 X + a2 X^2 + a3 X^3 + a4 X^4)`.
#[inline(always)]
const fn frob1(a: GoldilocksExt5) -> GoldilocksExt5 {
    GoldilocksExt5([
        a.0[0],
        mul_raw(a.0[1], ZETA),
        mul_raw(a.0[2], ZETA2),
        mul_raw(a.0[3], ZETA3),
        mul_raw(a.0[4], ZETA4),
    ])
}

/// Squared Frobenius automorphism `sigma^2`.
#[inline(always)]
const fn frob2(a: GoldilocksExt5) -> GoldilocksExt5 {
    GoldilocksExt5([
        a.0[0],
        mul_raw(a.0[1], ZETA2),
        mul_raw(a.0[2], ZETA4),
        mul_raw(a.0[3], ZETA),
        mul_raw(a.0[4], ZETA3),
    ])
}

/// Accumulate `sum(a[i].0[k] * b[i].0)` for one coordinate `k` of `Ext5`.
#[inline(never)]
fn ext5_dot_coord_base(a: &[GoldilocksExt5], b: &[Goldilocks], k: usize) -> u64 {
    if k >= 5 {
        return 0;
    }
    let mut n0 = 0u64;
    let mut k0 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[k] as u32 as u64).wrapping_mul(pb[0].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[1].0[k] as u32 as u64).wrapping_mul(pb[1].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[2].0[k] as u32 as u64).wrapping_mul(pb[2].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[3].0[k] as u32 as u64).wrapping_mul(pb[3].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[k] as u32 as u64).wrapping_mul(pb[0].0 as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut n1 = 0u64;
    let mut k1 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[k] as u32 as u64).wrapping_mul(pb[0].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[1].0[k] as u32 as u64).wrapping_mul(pb[1].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[2].0[k] as u32 as u64).wrapping_mul(pb[2].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[3].0[k] as u32 as u64).wrapping_mul(pb[3].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[k] as u32 as u64).wrapping_mul(pb[0].0 >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[k] >> 32u32).wrapping_mul(pb[0].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[1].0[k] >> 32u32).wrapping_mul(pb[1].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[2].0[k] >> 32u32).wrapping_mul(pb[2].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[3].0[k] >> 32u32).wrapping_mul(pb[3].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[k] >> 32u32).wrapping_mul(pb[0].0 as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut n2 = 0u64;
    let mut k2 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[k] >> 32u32).wrapping_mul(pb[0].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[1].0[k] >> 32u32).wrapping_mul(pb[1].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[2].0[k] >> 32u32).wrapping_mul(pb[2].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[3].0[k] >> 32u32).wrapping_mul(pb[3].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[k] >> 32u32).wrapping_mul(pb[0].0 >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    finish_borrow(n0, k0, n1, k1, n2, k2)
}

/// Accumulate `sum(a[i].0[ka] * b[i].0[kb])` over a chunk of `Ext5` pairs.
#[inline(never)]
fn ext5_dot_pair(a: &[GoldilocksExt5], b: &[GoldilocksExt5], ka: usize, kb: usize) -> u64 {
    if ka >= 5 || kb >= 5 {
        return 0;
    }
    let mut n0 = 0u64;
    let mut k0 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[ka] as u32 as u64).wrapping_mul(pb[0].0[kb] as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[1].0[ka] as u32 as u64).wrapping_mul(pb[1].0[kb] as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[2].0[ka] as u32 as u64).wrapping_mul(pb[2].0[kb] as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        let p = (pa[3].0[ka] as u32 as u64).wrapping_mul(pb[3].0[kb] as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[ka] as u32 as u64).wrapping_mul(pb[0].0[kb] as u32 as u64);
        if n0 < p {
            k0 = k0.wrapping_add(2);
        }
        n0 = n0.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut n1 = 0u64;
    let mut k1 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[ka] as u32 as u64).wrapping_mul(pb[0].0[kb] >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[1].0[ka] as u32 as u64).wrapping_mul(pb[1].0[kb] >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[2].0[ka] as u32 as u64).wrapping_mul(pb[2].0[kb] >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[3].0[ka] as u32 as u64).wrapping_mul(pb[3].0[kb] >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[ka] as u32 as u64).wrapping_mul(pb[0].0[kb] >> 32u32);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[ka] >> 32u32).wrapping_mul(pb[0].0[kb] as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[1].0[ka] >> 32u32).wrapping_mul(pb[1].0[kb] as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[2].0[ka] >> 32u32).wrapping_mul(pb[2].0[kb] as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        let p = (pa[3].0[ka] >> 32u32).wrapping_mul(pb[3].0[kb] as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[ka] >> 32u32).wrapping_mul(pb[0].0[kb] as u32 as u64);
        if n1 < p {
            k1 = k1.wrapping_add(2);
        }
        n1 = n1.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    let mut n2 = 0u64;
    let mut k2 = 0u64;
    let mut pa = a;
    let mut pb = b;
    while pa.len() >= 4 && pb.len() >= 4 {
        let p = (pa[0].0[ka] >> 32u32).wrapping_mul(pb[0].0[kb] >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[1].0[ka] >> 32u32).wrapping_mul(pb[1].0[kb] >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[2].0[ka] >> 32u32).wrapping_mul(pb[2].0[kb] >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        let p = (pa[3].0[ka] >> 32u32).wrapping_mul(pb[3].0[kb] >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        pa = &pa[4..];
        pb = &pb[4..];
    }
    while !pa.is_empty() && !pb.is_empty() {
        let p = (pa[0].0[ka] >> 32u32).wrapping_mul(pb[0].0[kb] >> 32u32);
        if n2 < p {
            k2 = k2.wrapping_add(2);
        }
        n2 = n2.wrapping_sub(p);
        pa = &pa[1..];
        pb = &pb[1..];
    }
    finish_borrow(n0, k0, n1, k1, n2, k2)
}

#[inline(never)]
fn ext5_dot_chunk(a: &[GoldilocksExt5], b: &[GoldilocksExt5]) -> GoldilocksExt5 {
    let d0 = ext5_dot_pair(a, b, 0, 0);
    let d1 = add_raw(ext5_dot_pair(a, b, 0, 1), ext5_dot_pair(a, b, 1, 0));
    let d2 = add_raw(
        add_raw(ext5_dot_pair(a, b, 0, 2), ext5_dot_pair(a, b, 1, 1)),
        ext5_dot_pair(a, b, 2, 0),
    );
    let d3 = add_raw(
        add_raw(ext5_dot_pair(a, b, 0, 3), ext5_dot_pair(a, b, 1, 2)),
        add_raw(ext5_dot_pair(a, b, 2, 1), ext5_dot_pair(a, b, 3, 0)),
    );
    let d4 = add_raw(
        add_raw(
            add_raw(ext5_dot_pair(a, b, 0, 4), ext5_dot_pair(a, b, 1, 3)),
            add_raw(ext5_dot_pair(a, b, 2, 2), ext5_dot_pair(a, b, 3, 1)),
        ),
        ext5_dot_pair(a, b, 4, 0),
    );
    let d5 = add_raw(
        add_raw(ext5_dot_pair(a, b, 1, 4), ext5_dot_pair(a, b, 2, 3)),
        add_raw(ext5_dot_pair(a, b, 3, 2), ext5_dot_pair(a, b, 4, 1)),
    );
    let d6 = add_raw(
        add_raw(ext5_dot_pair(a, b, 2, 4), ext5_dot_pair(a, b, 3, 3)),
        ext5_dot_pair(a, b, 4, 2),
    );
    let d7 = add_raw(ext5_dot_pair(a, b, 3, 4), ext5_dot_pair(a, b, 4, 3));
    let d8 = ext5_dot_pair(a, b, 4, 4);
    GoldilocksExt5([
        add_raw(d0, mul3_raw(d5)),
        add_raw(d1, mul3_raw(d6)),
        add_raw(d2, mul3_raw(d7)),
        add_raw(d3, mul3_raw(d8)),
        d4,
    ])
}
