use crate::m31::{lanes::P64, M31};

/// `(a + b i) + (c + d i) u` with `i^2 = -1` and `u^2 = 2 + i`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(transparent)]
pub struct Qm31(pub(crate) [u32; 4]);

/// `P^2`: added before a subtraction so that no intermediate goes negative.
const BIAS: u64 = P64 * P64;

#[allow(clippy::should_implement_trait)]
impl Qm31 {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self([0; 4]);
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self([1, 0, 0, 0]);

    /// Build from the coordinates of `1, i, u, i u`.
    #[inline(always)]
    pub const fn new(a: M31, b: M31, c: M31, d: M31) -> Self {
        Self([a.0, b.0, c.0, d.0])
    }

    /// The coordinates of `1, i, u, i u`.
    #[inline(always)]
    pub const fn coords(self) -> [M31; 4] {
        [
            M31(self.0[0]),
            M31(self.0[1]),
            M31(self.0[2]),
            M31(self.0[3]),
        ]
    }

    /// Embed a base-field `M31` element into `Qm31`.
    #[inline(always)]
    pub const fn from_m31(v: M31) -> Self {
        Self([v.0, 0, 0, 0])
    }

    /// Extension-field addition.
    #[inline(always)]
    pub const fn add(self, r: Self) -> Self {
        let (a, b) = (self.0, r.0);
        Self([
            M31(a[0]).add(M31(b[0])).0,
            M31(a[1]).add(M31(b[1])).0,
            M31(a[2]).add(M31(b[2])).0,
            M31(a[3]).add(M31(b[3])).0,
        ])
    }

    /// Extension-field subtraction.
    #[inline(always)]
    pub const fn sub(self, r: Self) -> Self {
        let (a, b) = (self.0, r.0);
        Self([
            M31(a[0]).sub(M31(b[0])).0,
            M31(a[1]).sub(M31(b[1])).0,
            M31(a[2]).sub(M31(b[2])).0,
            M31(a[3]).sub(M31(b[3])).0,
        ])
    }

    /// Extension-field additive inverse.
    #[inline(always)]
    pub const fn neg(self) -> Self {
        let a = self.0;
        Self([
            M31(a[0]).neg().0,
            M31(a[1]).neg().0,
            M31(a[2]).neg().0,
            M31(a[3]).neg().0,
        ])
    }

    /// Sixteen products and six reductions. Canonical inputs keep every
    /// intermediate below `2^64`.
    #[inline(always)]
    pub const fn mul(self, r: Self) -> Self {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let b0 = r.0[0] as u64;
        let b1 = r.0[1] as u64;
        let b2 = r.0[2] as u64;
        let b3 = r.0[3] as u64;
        // (re, im) of c = hi(a) * hi(b), then c * (2 + i) = (2 re - im, re + 2 im).
        let re = (a2 * b2 + BIAS - a3 * b3) % P64;
        let im = (a2 * b3 + a3 * b2) % P64;
        Self([
            ((a0 * b0 + BIAS - a1 * b1 + 2 * re + P64 - im) % P64) as u32,
            ((a0 * b1 + a1 * b0 + re + 2 * im) % P64) as u32,
            ((a0 * b2 + a2 * b0 + 2 * BIAS - a1 * b3 - a3 * b1) % P64) as u32,
            ((a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) % P64) as u32,
        ])
    }

    /// Squaring in `Qm31` with eight products and six reductions.
    /// Uses `(a + b)(a + P - b)` for `a^2 - b^2` and reuses `P - a1` in `r2`,
    /// avoiding any 64-bit `P^2` bias constant.
    ///
    /// ```
    /// use solmath_fields::{Qm31, M31};
    /// let a = Qm31::new(M31::reduce(2), M31::reduce(3), M31::reduce(5), M31::reduce(7));
    /// assert_eq!(a.square(), a.mul(a));
    /// ```
    #[inline(always)]
    pub const fn square(self) -> Self {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let na1 = P64.wrapping_sub(a1);
        // hi^2 = (a2^2 - a3^2, 2 a2 a3), then hi^2 * (2 + i) = (2 re - im, re + 2 im).
        let re = a2
            .wrapping_add(a3)
            .wrapping_mul(a2.wrapping_add(P64).wrapping_sub(a3))
            % P64;
        let im = (a2.wrapping_mul(a3) << 1u32) % P64;
        let r0 = a0
            .wrapping_add(a1)
            .wrapping_mul(a0.wrapping_add(na1))
            .wrapping_add(re << 1u32)
            .wrapping_add(P64)
            .wrapping_sub(im)
            % P64;
        let r1 = (a0.wrapping_mul(a1) << 1u32)
            .wrapping_add(re)
            .wrapping_add(im << 1u32)
            % P64;
        let r2 = (a0.wrapping_mul(a2).wrapping_add(na1.wrapping_mul(a3)) << 1u32) % P64;
        let r3 = (a0.wrapping_mul(a3).wrapping_add(a1.wrapping_mul(a2)) << 1u32) % P64;
        Self([r0 as u32, r1 as u32, r2 as u32, r3 as u32])
    }

    /// Multiplicative inverse in `Qm31`, or `None` for zero.
    ///
    /// Computes the norm `N = A0^2 - (2 + i) A1^2` in `M31[i]`, its base-field
    /// norm `d = N0^2 + N1^2`, one [`M31::try_inv`], and `(A0 - A1 u) * N^-1`.
    ///
    /// ```
    /// use solmath_fields::{Qm31, M31};
    /// let a = Qm31::new(M31::reduce(2), M31::reduce(3), M31::reduce(5), M31::reduce(7));
    /// let inv = a.try_inv().unwrap();
    /// assert_eq!(a.mul(inv), Qm31::ONE);
    /// assert!(Qm31::ZERO.try_inv().is_none());
    /// ```
    #[must_use = "returns None when the input is zero"]
    pub fn try_inv(self) -> Option<Self> {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let re1 = a2
            .wrapping_add(a3)
            .wrapping_mul(a2.wrapping_add(P64).wrapping_sub(a3))
            % P64;
        let im1 = (a2.wrapping_mul(a3) << 1u32) % P64;
        let nre1 = P64.wrapping_sub(re1);
        let n0 = a0
            .wrapping_add(a1)
            .wrapping_mul(a0.wrapping_add(P64).wrapping_sub(a1))
            .wrapping_add(nre1 << 1u32)
            .wrapping_add(im1)
            % P64;
        let n1 = (a0.wrapping_mul(a1) << 1u32)
            .wrapping_add(nre1)
            .wrapping_add(P64.wrapping_sub(im1) << 1u32)
            % P64;
        let d = n0.wrapping_mul(n0).wrapping_add(n1.wrapping_mul(n1)) % P64;
        let inv_d = match M31(d as u32).try_inv() {
            Some(v) => v.0 as u64,
            None => return None,
        };
        let q0 = n0.wrapping_mul(inv_d) % P64;
        let mq1 = n1.wrapping_mul(inv_d) % P64;
        let q1 = P64.wrapping_sub(mq1);
        let mq0 = P64.wrapping_sub(q0);
        let r0 = a0.wrapping_mul(q0).wrapping_add(a1.wrapping_mul(mq1)) % P64;
        let r1 = a0.wrapping_mul(q1).wrapping_add(a1.wrapping_mul(q0)) % P64;
        let r2 = a3.wrapping_mul(q1).wrapping_add(a2.wrapping_mul(mq0)) % P64;
        let r3 = a2.wrapping_mul(mq1).wrapping_add(a3.wrapping_mul(mq0)) % P64;
        Some(Self([r0 as u32, r1 as u32, r2 as u32, r3 as u32]))
    }

    /// Multiply each coordinate by a base-field `M31` scalar.
    #[inline(always)]
    pub const fn mul_m31(self, r: M31) -> Self {
        let a = self.0;
        Self([
            M31(a[0]).mul(r).0,
            M31(a[1]).mul(r).0,
            M31(a[2]).mul(r).0,
            M31(a[3]).mul(r).0,
        ])
    }

    /// Decode 16 little-endian bytes, rejecting non-canonical limbs.
    #[must_use = "returns None on wrong length or non-canonical input"]
    #[inline(always)]
    pub fn from_le_bytes(b: &[u8; 16]) -> Option<Self> {
        let a = M31::from_le_bytes([b[0], b[1], b[2], b[3]]);
        let c = M31::from_le_bytes([b[4], b[5], b[6], b[7]]);
        let d = M31::from_le_bytes([b[8], b[9], b[10], b[11]]);
        let e = M31::from_le_bytes([b[12], b[13], b[14], b[15]]);
        match (a, c, d, e) {
            (Some(a), Some(c), Some(d), Some(e)) => Some(Self::new(a, c, d, e)),
            _ => None,
        }
    }

    /// Encode the four canonical coordinates as 16 little-endian bytes.
    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 16] {
        let a = self.0[0].to_le_bytes();
        let b = self.0[1].to_le_bytes();
        let c = self.0[2].to_le_bytes();
        let d = self.0[3].to_le_bytes();
        [
            a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3], c[0], c[1], c[2], c[3], d[0], d[1],
            d[2], d[3],
        ]
    }
}
