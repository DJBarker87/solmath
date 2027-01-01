//! Tuned delayed-reduction arithmetic for F = M31[X] / (X^5 - X - 6).
//!
//! Includes 15-multiplication squaring, single-fold delayed reduction, `DenseDot` /
//! `ScalarDot` accumulators, Itoh-Tsujii inversion via precomputed Frobenius matrices,
//! rational circle parameterisation over F \ M31, and full-field / nonzero samplers.
#![allow(clippy::should_implement_trait)]

use super::M31;

pub(crate) const P_U64: u64 = 2_147_483_647;
const P_U32: u32 = 2_147_483_647;

#[inline(always)]
const fn fold_m31(x: u64) -> u64 {
    x % P_U64
}

/// Constant-instruction remainder reduction (`mod64` on sBPF v3) for any `x: u64`.
#[inline(always)]
pub(crate) const fn red1(x: u64) -> u32 {
    (x % P_U64) as u32
}

/// Constant-instruction remainder reduction (`mod64` on sBPF v3) for any `x: u64`.
#[inline(always)]
const fn red_u64(x: u64) -> u32 {
    (x % P_U64) as u32
}

/// Element of the degree-5 extension `F = M31[X]/(X^5 - X - 6)` in canonical limbs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Quintic(pub [u32; 5]);

impl Quintic {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self([0; 5]);
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);
    /// Extension generator `X` satisfying `X^5 = X + 6`.
    pub const X: Self = Self([0, 1, 0, 0, 0]);

    /// Embed an `M31` element into `Quintic`.
    #[inline(always)]
    pub const fn from_m31(v: M31) -> Self {
        Self([v.0, 0, 0, 0, 0])
    }

    /// Construct from five canonical `u32` limbs, returning `None` if any limb is `>= P`.
    #[inline(always)]
    pub fn from_limbs(limbs: [u32; 5]) -> Option<Self> {
        if limbs[0] < P_U32
            && limbs[1] < P_U32
            && limbs[2] < P_U32
            && limbs[3] < P_U32
            && limbs[4] < P_U32
        {
            Some(Self(limbs))
        } else {
            None
        }
    }

    /// Return the five canonical `u32` limbs.
    #[inline(always)]
    pub const fn to_limbs(self) -> [u32; 5] {
        self.0
    }

    /// Decode 20 little-endian bytes, rejecting non-canonical limbs.
    #[inline(always)]
    pub fn from_le_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != 20 {
            return None;
        }
        let l0 = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
        let l1 = u32::from_le_bytes([b[4], b[5], b[6], b[7]]);
        let l2 = u32::from_le_bytes([b[8], b[9], b[10], b[11]]);
        let l3 = u32::from_le_bytes([b[12], b[13], b[14], b[15]]);
        let l4 = u32::from_le_bytes([b[16], b[17], b[18], b[19]]);
        Self::from_limbs([l0, l1, l2, l3, l4])
    }

    /// Encode the five canonical limbs as 20 little-endian bytes.
    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 20] {
        let mut out = [0u8; 20];
        self.write_le_bytes(&mut out);
        out
    }

    /// Write the 20 little-endian bytes of `self` into `out`.
    #[inline(always)]
    pub fn write_le_bytes(self, out: &mut [u8; 20]) {
        out[0..4].copy_from_slice(&self.0[0].to_le_bytes());
        out[4..8].copy_from_slice(&self.0[1].to_le_bytes());
        out[8..12].copy_from_slice(&self.0[2].to_le_bytes());
        out[12..16].copy_from_slice(&self.0[3].to_le_bytes());
        out[16..20].copy_from_slice(&self.0[4].to_le_bytes());
    }

    /// Extension-field addition.
    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        let mut out = [0u32; 5];
        let mut i = 0;
        while i < 5 {
            out[i] = ((self.0[i] as u64)
                .wrapping_add(rhs.0[i] as u64)
                .wrapping_add(P_U64)
                % P_U64) as u32;
            i = i.wrapping_add(1);
        }
        Self(out)
    }

    /// Extension-field subtraction.
    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let mut out = [0u32; 5];
        let mut i = 0;
        while i < 5 {
            out[i] = ((((self.0[i] as u64) << 31u32)
                .wrapping_add(P_U64)
                .wrapping_sub(rhs.0[i] as u64))
                % P_U64) as u32;
            i = i.wrapping_add(1);
        }
        Self(out)
    }

    /// Extension-field additive inverse.
    #[inline(always)]
    pub fn neg(self) -> Self {
        let mut out = [0u32; 5];
        let mut i = 0;
        while i < 5 {
            out[i] = (P_U64.wrapping_sub(self.0[i] as u64) % P_U64) as u32;
            i = i.wrapping_add(1);
        }
        Self(out)
    }

    /// Compute `self + self`.
    #[inline(always)]
    pub fn double(self) -> Self {
        self.add(self)
    }

    /// Multiply each limb by a base-field `M31` scalar.
    #[inline(always)]
    pub fn mul_m31(self, rhs: M31) -> Self {
        let s = rhs.0 as u64;
        Self([
            red1((self.0[0] as u64).wrapping_mul(s)),
            red1((self.0[1] as u64).wrapping_mul(s)),
            red1((self.0[2] as u64).wrapping_mul(s)),
            red1((self.0[3] as u64).wrapping_mul(s)),
            red1((self.0[4] as u64).wrapping_mul(s)),
        ])
    }

    /// Raw product modulo X^5 - X - 6; each limb is strictly below 8 * P < 2^34.
    /// Computes high convolution limbs c5..c8 first so c0..c4 never coexist in registers.
    #[inline(always)]
    fn mul_raw(self, rhs: Self) -> [u64; 5] {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let a4 = self.0[4] as u64;
        let b0 = rhs.0[0] as u64;
        let b1 = rhs.0[1] as u64;
        let b2 = rhs.0[2] as u64;
        let b3 = rhs.0[3] as u64;
        let b4 = rhs.0[4] as u64;

        let c5 = fold_m31(
            a1.wrapping_mul(b4)
                .wrapping_add(a2.wrapping_mul(b3))
                .wrapping_add(a3.wrapping_mul(b2))
                .wrapping_add(a4.wrapping_mul(b1)),
        );
        let c6 = fold_m31(
            a2.wrapping_mul(b4)
                .wrapping_add(a3.wrapping_mul(b3))
                .wrapping_add(a4.wrapping_mul(b2)),
        );
        let c7 = fold_m31(a3.wrapping_mul(b4).wrapping_add(a4.wrapping_mul(b3)));
        let c8 = fold_m31(a4.wrapping_mul(b4));

        let r0 = fold_m31(a0.wrapping_mul(b0)).wrapping_add(6u64.wrapping_mul(c5));
        let r1 = fold_m31(a0.wrapping_mul(b1).wrapping_add(a1.wrapping_mul(b0)))
            .wrapping_add(c5)
            .wrapping_add(6u64.wrapping_mul(c6));
        let r2 = fold_m31(
            a0.wrapping_mul(b2)
                .wrapping_add(a1.wrapping_mul(b1))
                .wrapping_add(a2.wrapping_mul(b0)),
        )
        .wrapping_add(c6)
        .wrapping_add(6u64.wrapping_mul(c7));
        let r3 = fold_m31(
            a0.wrapping_mul(b3)
                .wrapping_add(a1.wrapping_mul(b2))
                .wrapping_add(a2.wrapping_mul(b1))
                .wrapping_add(a3.wrapping_mul(b0)),
        )
        .wrapping_add(c7)
        .wrapping_add(6u64.wrapping_mul(c8));
        let r4 = fold_m31(
            fold_m31(
                a0.wrapping_mul(b4)
                    .wrapping_add(a1.wrapping_mul(b3))
                    .wrapping_add(a2.wrapping_mul(b2))
                    .wrapping_add(a3.wrapping_mul(b1)),
            )
            .wrapping_add(a4.wrapping_mul(b0)),
        )
        .wrapping_add(c8);
        [r0, r1, r2, r3, r4]
    }

    /// Lazy product for canonical limbs (`< p`): high limbs `c5..c8` are reduced to `< p`,
    /// giving `r0 <= p^2 + 6p`, `r1 <= 2p^2 + 7p`, `r2 <= 3p^2 + 7p`, `r3 <= 4p^2 + 7p < 2^64`
    /// and `r4 <= p^2 + 2p` (inner four-product sum reduced first).
    #[inline(always)]
    pub(crate) fn mul_lazy(self, rhs: Self) -> [u64; 5] {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let a4 = self.0[4] as u64;
        let b0 = rhs.0[0] as u64;
        let b1 = rhs.0[1] as u64;
        let b2 = rhs.0[2] as u64;
        let b3 = rhs.0[3] as u64;
        let b4 = rhs.0[4] as u64;
        let c5 = a1
            .wrapping_mul(b4)
            .wrapping_add(a2.wrapping_mul(b3))
            .wrapping_add(a3.wrapping_mul(b2))
            .wrapping_add(a4.wrapping_mul(b1))
            % P_U64;
        let c6 = a2
            .wrapping_mul(b4)
            .wrapping_add(a3.wrapping_mul(b3))
            .wrapping_add(a4.wrapping_mul(b2))
            % P_U64;
        let c7 = a3.wrapping_mul(b4).wrapping_add(a4.wrapping_mul(b3)) % P_U64;
        let c8 = a4.wrapping_mul(b4) % P_U64;
        [
            a0.wrapping_mul(b0).wrapping_add(6u64.wrapping_mul(c5)),
            a0.wrapping_mul(b1)
                .wrapping_add(a1.wrapping_mul(b0))
                .wrapping_add(c5)
                .wrapping_add(6u64.wrapping_mul(c6)),
            a0.wrapping_mul(b2)
                .wrapping_add(a1.wrapping_mul(b1))
                .wrapping_add(a2.wrapping_mul(b0))
                .wrapping_add(c6)
                .wrapping_add(6u64.wrapping_mul(c7)),
            a0.wrapping_mul(b3)
                .wrapping_add(a1.wrapping_mul(b2))
                .wrapping_add(a2.wrapping_mul(b1))
                .wrapping_add(a3.wrapping_mul(b0))
                .wrapping_add(c7)
                .wrapping_add(6u64.wrapping_mul(c8)),
            (a0.wrapping_mul(b4)
                .wrapping_add(a1.wrapping_mul(b3))
                .wrapping_add(a2.wrapping_mul(b2))
                .wrapping_add(a3.wrapping_mul(b1))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(b0))
                .wrapping_add(c8),
        ]
    }

    /// Computes `2 * (self * rhs)` with 12 `mod64` reductions.
    #[inline(always)]
    pub(crate) fn mul_double(self, rhs: Self) -> Self {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let a4 = self.0[4] as u64;
        let b0 = rhs.0[0] as u64;
        let b1 = rhs.0[1] as u64;
        let b2 = rhs.0[2] as u64;
        let b3 = rhs.0[3] as u64;
        let b4 = rhs.0[4] as u64;
        let c5 = a1
            .wrapping_mul(b4)
            .wrapping_add(a2.wrapping_mul(b3))
            .wrapping_add(a3.wrapping_mul(b2))
            .wrapping_add(a4.wrapping_mul(b1))
            % P_U64;
        let c6 = a2
            .wrapping_mul(b4)
            .wrapping_add(a3.wrapping_mul(b3))
            .wrapping_add(a4.wrapping_mul(b2))
            % P_U64;
        let c7 = a3.wrapping_mul(b4).wrapping_add(a4.wrapping_mul(b3)) % P_U64;
        let c8 = a4.wrapping_mul(b4) % P_U64;
        let s0 = a0.wrapping_mul(b0).wrapping_add(6u64.wrapping_mul(c5));
        let s1 = a0
            .wrapping_mul(b1)
            .wrapping_add(a1.wrapping_mul(b0))
            .wrapping_add(c5)
            .wrapping_add(6u64.wrapping_mul(c6));
        let s2 = (a0
            .wrapping_mul(b2)
            .wrapping_add(a1.wrapping_mul(b1))
            .wrapping_add(a2.wrapping_mul(b0))
            % P_U64)
            .wrapping_add(c6)
            .wrapping_add(6u64.wrapping_mul(c7));
        let s3 = (a0
            .wrapping_mul(b3)
            .wrapping_add(a1.wrapping_mul(b2))
            .wrapping_add(a2.wrapping_mul(b1))
            .wrapping_add(a3.wrapping_mul(b0))
            % P_U64)
            .wrapping_add(c7)
            .wrapping_add(6u64.wrapping_mul(c8));
        let s4 = (a0
            .wrapping_mul(b4)
            .wrapping_add(a1.wrapping_mul(b3))
            .wrapping_add(a2.wrapping_mul(b2))
            .wrapping_add(a3.wrapping_mul(b1))
            % P_U64)
            .wrapping_add(a4.wrapping_mul(b0))
            .wrapping_add(c8);
        Self([
            red1(s0.wrapping_add(s0)),
            red1(s1.wrapping_add(s1)),
            red1(s2.wrapping_add(s2)),
            red1(s3.wrapping_add(s3)),
            red1(s4.wrapping_add(s4)),
        ])
    }

    /// Extension-field multiplication modulo `X^5 - X - 6`.
    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let r = self.mul_lazy(rhs);
        Self([red1(r[0]), red1(r[1]), red1(r[2]), red1(r[3]), red1(r[4])])
    }

    /// Fused multiply-add for Horner evaluation: `self * rhs + add`, single final fold.
    #[inline(always)]
    pub fn mul_add(self, rhs: Self, add: Self) -> Self {
        let r = self.mul_lazy(rhs);
        Self([
            red1(r[0].wrapping_add(add.0[0] as u64)),
            red1(r[1].wrapping_add(add.0[1] as u64)),
            red1(r[2].wrapping_add(add.0[2] as u64)),
            red1(r[3].wrapping_add(add.0[3] as u64)),
            red1(r[4].wrapping_add(add.0[4] as u64)),
        ])
    }

    /// Dedicated 15-multiplication squaring modulo X^5 - X - 6.
    /// Computes high limbs c5..c8 first to minimize SBF register pressure.
    #[inline(always)]
    pub fn square(self) -> Self {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let a4 = self.0[4] as u64;

        let t5 = a1.wrapping_mul(a4).wrapping_add(a2.wrapping_mul(a3));
        let c5 = t5.wrapping_add(t5) % P_U64;
        let t6 = a2.wrapping_mul(a4);
        let c6 = t6.wrapping_add(t6).wrapping_add(a3.wrapping_mul(a3)) % P_U64;
        let t7 = a3.wrapping_mul(a4);
        let c7 = t7.wrapping_add(t7) % P_U64;
        let c8 = a4.wrapping_mul(a4) % P_U64;

        let r0 = red1(a0.wrapping_mul(a0).wrapping_add(6u64.wrapping_mul(c5)));
        let t1 = a0.wrapping_mul(a1);
        let r1 = red1(
            t1.wrapping_add(t1)
                .wrapping_add(c5)
                .wrapping_add(6u64.wrapping_mul(c6)),
        );
        let t2 = a0.wrapping_mul(a2);
        let r2 = red1(
            t2.wrapping_add(t2)
                .wrapping_add(a1.wrapping_mul(a1))
                .wrapping_add(c6)
                .wrapping_add(6u64.wrapping_mul(c7)),
        );
        let t3 = a0.wrapping_mul(a3).wrapping_add(a1.wrapping_mul(a2));
        let r3 = red1(
            t3.wrapping_add(t3)
                .wrapping_add(c7)
                .wrapping_add(6u64.wrapping_mul(c8)),
        );
        let t4 = a0.wrapping_mul(a4).wrapping_add(a1.wrapping_mul(a3));
        let r4 = red1(
            (t4.wrapping_add(t4) % P_U64)
                .wrapping_add(a2.wrapping_mul(a2))
                .wrapping_add(c8),
        );
        Self([r0, r1, r2, r3, r4])
    }

    /// Compute `self^5`.
    #[inline(always)]
    pub fn pow5(self) -> Self {
        let s = self.square();
        s.square().mul(self)
    }

    /// Compute `self^exp` by binary exponentiation.
    #[inline(always)]
    pub fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(base);
            }
            exp >>= 1u32;
            if exp > 0 {
                base = base.square();
            }
        }
        acc
    }

    /// Add a canonical `M31` constant `c` to the degree-0 limb.
    #[inline(always)]
    pub fn add_m31(self, c: u32) -> Self {
        let l0 = ((self.0[0] as u64).wrapping_add(c as u64).wrapping_add(P_U64) % P_U64) as u32;
        Self([l0, self.0[1], self.0[2], self.0[3], self.0[4]])
    }

    /// Multiplicative inverse in `Quintic`, or `None` for zero.
    #[inline(always)]
    pub fn try_inv(self) -> Option<Self> {
        inv_f(self)
    }
}

/// Precomputed modular multiplication coefficients for a fixed multiplier `b` in
/// F = M31[X] / (X^5 - X - 6). Computing each output limb sequentially keeps only
/// `a0..a4` plus two scratch accumulators live in SBF registers.
#[derive(Clone, Copy)]
pub struct Prepared {
    /// Underlying `Quintic` element.
    pub value: Quintic,
    m1: u32,
    m2: u32,
    m3: u32,
    m4: u32,
    s0: u32,
    s1: u32,
    s2: u32,
    s3: u32,
}

impl Prepared {
    /// Precompute shifted multiples of `value` for repeated multiplication.
    #[inline(always)]
    pub fn new(value: Quintic) -> Self {
        let [b0, b1, b2, b3, b4] = value.0;
        let m1 = red1(6u64.wrapping_mul(b1 as u64));
        let m2 = red1(6u64.wrapping_mul(b2 as u64));
        let m3 = red1(6u64.wrapping_mul(b3 as u64));
        let m4 = red1(6u64.wrapping_mul(b4 as u64));
        let s0 = red1((b0 as u64).wrapping_add(b4 as u64));
        let s1 = red1((b1 as u64).wrapping_add(m2 as u64));
        let s2 = red1((b2 as u64).wrapping_add(m3 as u64));
        let s3 = red1((b3 as u64).wrapping_add(m4 as u64));
        Self { value, m1, m2, m3, m4, s0, s1, s2, s3 }
    }

    /// Compute `self.value * x + add` using precomputed multiples.
    #[inline(always)]
    pub fn mul_add(&self, x: Quintic, add: Quintic) -> Quintic {
        let a0 = x.0[0] as u64;
        let a1 = x.0[1] as u64;
        let a2 = x.0[2] as u64;
        let a3 = x.0[3] as u64;
        let a4 = x.0[4] as u64;
        let [b0, b1, b2, b3, b4] = self.value.0;
        let r0 = red1(
            (a0.wrapping_mul(b0 as u64)
                .wrapping_add(a1.wrapping_mul(self.m4 as u64))
                .wrapping_add(a2.wrapping_mul(self.m3 as u64))
                % P_U64)
                .wrapping_add(a3.wrapping_mul(self.m2 as u64))
                .wrapping_add(a4.wrapping_mul(self.m1 as u64))
                .wrapping_add(add.0[0] as u64),
        );
        let r1 = red1(
            (a0.wrapping_mul(b1 as u64)
                .wrapping_add(a1.wrapping_mul(self.s0 as u64))
                .wrapping_add(a2.wrapping_mul(self.s3 as u64))
                % P_U64)
                .wrapping_add(a3.wrapping_mul(self.s2 as u64))
                .wrapping_add(a4.wrapping_mul(self.s1 as u64))
                .wrapping_add(add.0[1] as u64),
        );
        let r2 = red1(
            (a0.wrapping_mul(b2 as u64)
                .wrapping_add(a1.wrapping_mul(b1 as u64))
                .wrapping_add(a2.wrapping_mul(self.s0 as u64))
                % P_U64)
                .wrapping_add(a3.wrapping_mul(self.s3 as u64))
                .wrapping_add(a4.wrapping_mul(self.s2 as u64))
                .wrapping_add(add.0[2] as u64),
        );
        let r3 = red1(
            (a0.wrapping_mul(b3 as u64)
                .wrapping_add(a1.wrapping_mul(b2 as u64))
                .wrapping_add(a2.wrapping_mul(b1 as u64))
                % P_U64)
                .wrapping_add(a3.wrapping_mul(self.s0 as u64))
                .wrapping_add(a4.wrapping_mul(self.s3 as u64))
                .wrapping_add(add.0[3] as u64),
        );
        let r4 = red1(
            (a0.wrapping_mul(b4 as u64)
                .wrapping_add(a1.wrapping_mul(b3 as u64))
                .wrapping_add(a2.wrapping_mul(b2 as u64))
                % P_U64)
                .wrapping_add(a3.wrapping_mul(b1 as u64))
                .wrapping_add(a4.wrapping_mul(self.s0 as u64))
                .wrapping_add(add.0[4] as u64),
        );
        Quintic([r0, r1, r2, r3, r4])
    }

    /// Compute `self.value * x` using precomputed multiples.
    #[inline(always)]
    pub fn mul(&self, x: Quintic) -> Quintic {
        let a0 = x.0[0] as u64;
        let a1 = x.0[1] as u64;
        let a2 = x.0[2] as u64;
        let a3 = x.0[3] as u64;
        let a4 = x.0[4] as u64;
        let [b0, b1, b2, b3, b4] = self.value.0;
        let r0 = red1(
            (a0.wrapping_mul(b0 as u64)
                .wrapping_add(a1.wrapping_mul(self.m4 as u64))
                .wrapping_add(a2.wrapping_mul(self.m3 as u64))
                % P_U64)
                .wrapping_add(a3.wrapping_mul(self.m2 as u64))
                .wrapping_add(a4.wrapping_mul(self.m1 as u64)),
        );
        let r1 = red1(
            (a0.wrapping_mul(b1 as u64)
                .wrapping_add(a1.wrapping_mul(self.s0 as u64))
                .wrapping_add(a2.wrapping_mul(self.s3 as u64))
                % P_U64)
                .wrapping_add(a3.wrapping_mul(self.s2 as u64))
                .wrapping_add(a4.wrapping_mul(self.s1 as u64)),
        );
        let r2 = red1(
            (a0.wrapping_mul(b2 as u64)
                .wrapping_add(a1.wrapping_mul(b1 as u64))
                .wrapping_add(a2.wrapping_mul(self.s0 as u64))
                % P_U64)
                .wrapping_add(a3.wrapping_mul(self.s3 as u64))
                .wrapping_add(a4.wrapping_mul(self.s2 as u64)),
        );
        let r3 = red1(
            (a0.wrapping_mul(b3 as u64)
                .wrapping_add(a1.wrapping_mul(b2 as u64))
                .wrapping_add(a2.wrapping_mul(b1 as u64))
                % P_U64)
                .wrapping_add(a3.wrapping_mul(self.s0 as u64))
                .wrapping_add(a4.wrapping_mul(self.s3 as u64)),
        );
        let r4 = red1(
            (a0.wrapping_mul(b4 as u64)
                .wrapping_add(a1.wrapping_mul(b3 as u64))
                .wrapping_add(a2.wrapping_mul(b2 as u64))
                % P_U64)
                .wrapping_add(a3.wrapping_mul(b1 as u64))
                .wrapping_add(a4.wrapping_mul(self.s0 as u64)),
        );
        Quintic([r0, r1, r2, r3, r4])
    }
}

/// Injective base-4 packing in F using the M31-linearly independent basis {1, X, X^2, X^3}.
#[inline(always)]
pub fn pack_base4(x: &[Quintic]) -> Quintic {
    let x0 = x[0].0;
    let x1 = x[1].0;
    let x2 = x[2].0;
    let x3 = x[3].0;
    let t0 = (x1[4] as u64)
        .wrapping_add(x2[3] as u64)
        .wrapping_add(x3[2] as u64);
    let t1 = (x2[4] as u64).wrapping_add(x3[3] as u64);
    Quintic([
        red1((x0[0] as u64).wrapping_add(6u64.wrapping_mul(t0))),
        red1(
            (x0[1] as u64)
                .wrapping_add(x1[0] as u64)
                .wrapping_add(t0)
                .wrapping_add(6u64.wrapping_mul(t1)),
        ),
        red1(
            (x0[2] as u64)
                .wrapping_add(x1[1] as u64)
                .wrapping_add(x2[0] as u64)
                .wrapping_add(t1)
                .wrapping_add(6u64.wrapping_mul(x3[4] as u64)),
        ),
        red1(
            (x0[3] as u64)
                .wrapping_add(x1[2] as u64)
                .wrapping_add(x2[1] as u64)
                .wrapping_add(x3[0] as u64)
                .wrapping_add(x3[4] as u64),
        ),
        red1(
            (x0[4] as u64)
                .wrapping_add(x1[3] as u64)
                .wrapping_add(x2[2] as u64)
                .wrapping_add(x3[1] as u64),
        ),
    ])
}

/// Delayed-reduction dense dot product in F.
/// Each raw product limb is < 8 * P < 2^34, so up to 4096 terms stay < 2^46 << 2^64.
#[derive(Clone, Copy)]
pub struct DenseDot {
    sums: [u64; 5],
}

impl DenseDot {
    /// Create a zero-initialised `Quintic` inner-product accumulator.
    #[inline(always)]
    pub fn new() -> Self {
        Self { sums: [0; 5] }
    }

    /// Accumulate `x * y` into the running sum.
    #[inline(always)]
    pub fn push(&mut self, x: Quintic, y: Quintic) {
        let r = x.mul_raw(y);
        self.sums[0] = self.sums[0].wrapping_add(r[0]);
        self.sums[1] = self.sums[1].wrapping_add(r[1]);
        self.sums[2] = self.sums[2].wrapping_add(r[2]);
        self.sums[3] = self.sums[3].wrapping_add(r[3]);
        self.sums[4] = self.sums[4].wrapping_add(r[4]);
    }

    /// Finalise and reduce the accumulated `Quintic` value.
    #[inline(always)]
    pub fn finish(self) -> Quintic {
        Quintic([
            red_u64(self.sums[0]),
            red_u64(self.sums[1]),
            red_u64(self.sums[2]),
            red_u64(self.sums[3]),
            red_u64(self.sums[4]),
        ])
    }
}

/// Delayed-reduction scalar dot product in F (4-product fold cadence).
#[derive(Clone, Copy)]
pub struct ScalarDot {
    sums: [u64; 5],
    count: usize,
}

impl ScalarDot {
    /// Create a zero-initialised `Quintic`-by-`M31` inner-product accumulator.
    #[inline(always)]
    pub fn new() -> Self {
        Self {
            sums: [0; 5],
            count: 0,
        }
    }

    /// Accumulate `x * y` into the running sum.
    #[inline(always)]
    pub fn push(&mut self, x: Quintic, y: M31) {
        let s = y.0 as u64;
        self.sums[0] = self.sums[0].wrapping_add((x.0[0] as u64).wrapping_mul(s));
        self.sums[1] = self.sums[1].wrapping_add((x.0[1] as u64).wrapping_mul(s));
        self.sums[2] = self.sums[2].wrapping_add((x.0[2] as u64).wrapping_mul(s));
        self.sums[3] = self.sums[3].wrapping_add((x.0[3] as u64).wrapping_mul(s));
        self.sums[4] = self.sums[4].wrapping_add((x.0[4] as u64).wrapping_mul(s));
        self.count = self.count.wrapping_add(1);
        if self.count & 3 == 0 {
            self.sums[0] = fold_m31(self.sums[0]);
            self.sums[1] = fold_m31(self.sums[1]);
            self.sums[2] = fold_m31(self.sums[2]);
            self.sums[3] = fold_m31(self.sums[3]);
            self.sums[4] = fold_m31(self.sums[4]);
        }
    }

    /// Finalise and reduce the accumulated `Quintic` value.
    #[inline(always)]
    pub fn finish(self) -> Quintic {
        Quintic([
            red_u64(self.sums[0]),
            red_u64(self.sums[1]),
            red_u64(self.sums[2]),
            red_u64(self.sums[3]),
            red_u64(self.sums[4]),
        ])
    }
}

/// Scalar inner product `sum_i x[i] * w[i]` in F, reducing once per four terms
/// (`4 (P - 1)^2 + (P - 1) < 2^64`) without per-term counter branches.
#[inline(always)]
pub fn m31_dot(mut x: &[Quintic], mut w: &[M31]) -> Quintic {
    let mut s0 = 0u64;
    let mut s1 = 0u64;
    let mut s2 = 0u64;
    let mut s3 = 0u64;
    let mut s4 = 0u64;
    while x.len() >= 4 && w.len() >= 4 {
        let w0 = w[0].0 as u64;
        let w1 = w[1].0 as u64;
        let w2 = w[2].0 as u64;
        let w3 = w[3].0 as u64;
        s0 = s0
            .wrapping_add((x[0].0[0] as u64).wrapping_mul(w0))
            .wrapping_add((x[1].0[0] as u64).wrapping_mul(w1))
            .wrapping_add((x[2].0[0] as u64).wrapping_mul(w2))
            .wrapping_add((x[3].0[0] as u64).wrapping_mul(w3))
            % P_U64;
        s1 = s1
            .wrapping_add((x[0].0[1] as u64).wrapping_mul(w0))
            .wrapping_add((x[1].0[1] as u64).wrapping_mul(w1))
            .wrapping_add((x[2].0[1] as u64).wrapping_mul(w2))
            .wrapping_add((x[3].0[1] as u64).wrapping_mul(w3))
            % P_U64;
        s2 = s2
            .wrapping_add((x[0].0[2] as u64).wrapping_mul(w0))
            .wrapping_add((x[1].0[2] as u64).wrapping_mul(w1))
            .wrapping_add((x[2].0[2] as u64).wrapping_mul(w2))
            .wrapping_add((x[3].0[2] as u64).wrapping_mul(w3))
            % P_U64;
        s3 = s3
            .wrapping_add((x[0].0[3] as u64).wrapping_mul(w0))
            .wrapping_add((x[1].0[3] as u64).wrapping_mul(w1))
            .wrapping_add((x[2].0[3] as u64).wrapping_mul(w2))
            .wrapping_add((x[3].0[3] as u64).wrapping_mul(w3))
            % P_U64;
        s4 = s4
            .wrapping_add((x[0].0[4] as u64).wrapping_mul(w0))
            .wrapping_add((x[1].0[4] as u64).wrapping_mul(w1))
            .wrapping_add((x[2].0[4] as u64).wrapping_mul(w2))
            .wrapping_add((x[3].0[4] as u64).wrapping_mul(w3))
            % P_U64;
        x = &x[4..];
        w = &w[4..];
    }
    let mut i = 0usize;
    while i < x.len() {
        let wi = w[i].0 as u64;
        s0 = s0.wrapping_add((x[i].0[0] as u64).wrapping_mul(wi));
        s1 = s1.wrapping_add((x[i].0[1] as u64).wrapping_mul(wi));
        s2 = s2.wrapping_add((x[i].0[2] as u64).wrapping_mul(wi));
        s3 = s3.wrapping_add((x[i].0[3] as u64).wrapping_mul(wi));
        s4 = s4.wrapping_add((x[i].0[4] as u64).wrapping_mul(wi));
        i = i.wrapping_add(1);
    }
    Quintic([red_u64(s0), red_u64(s1), red_u64(s2), red_u64(s3), red_u64(s4)])
}

/// Compute `sum_{i=0..3} x[i].value * y[i]` using prepared left operands.
#[inline(always)]
pub fn sum_products3_prepared(x: &[Prepared; 3], y: &[Quintic; 3]) -> Quintic {
    let mut dot = DenseDot::new();
    dot.push(x[0].value, y[0]);
    dot.push(x[1].value, y[1]);
    dot.push(x[2].value, y[2]);
    dot.finish()
}

/// Compute `x[0] * y[0] + x[1] * y[1]`.
#[inline(always)]
pub fn sum_products2(x: [Quintic; 2], y: [Quintic; 2]) -> Quintic {
    let mut dot = DenseDot::new();
    dot.push(x[0], y[0]);
    dot.push(x[1], y[1]);
    dot.finish()
}

/// Compute `sum_{i=0..3} x[i] * y[i]`.
#[inline(always)]
pub fn sum_products3(x: [Quintic; 3], y: [Quintic; 3]) -> Quintic {
    let mut dot = DenseDot::new();
    dot.push(x[0], y[0]);
    dot.push(x[1], y[1]);
    dot.push(x[2], y[2]);
    dot.finish()
}

/// Compute `sum_{i=0..4} x[i] * y[i]`.
#[inline(always)]
pub fn sum_products4(x: [Quintic; 4], y: [Quintic; 4]) -> Quintic {
    let mut dot = DenseDot::new();
    dot.push(x[0], y[0]);
    dot.push(x[1], y[1]);
    dot.push(x[2], y[2]);
    dot.push(x[3], y[3]);
    dot.finish()
}

/// Precomputed Frobenius matrices for F = M31[X]/(X^5 - X - 6), p = 2^31 - 1.
/// FROB1[k] = X^((k+1) * p) mod (X^5 - X - 6) for k = 0..4.
const FROB1: [[u64; 5]; 4] = [
    [89_056_166, 821_439_466, 1_434_984_012, 274_035_591, 962_421_616],
    [1_575_193_960, 802_879_846, 352_792_069, 921_634_472, 178_491_197],
    [1_384_575_885, 125_794_270, 759_165_359, 842_415_153, 2_027_376_526],
    [1_613_317_352, 106_202_965, 661_889_874, 1_681_444_307, 130_836_958],
];

/// FROB2[k] = X^((k+1) * p^2) mod (X^5 - X - 6) for k = 0..4.
const FROB2: [[u64; 5]; 4] = [
    [860_940_477, 237_334_376, 920_720_767, 310_683_805, 534_437_139],
    [1_066_539_686, 1_064_181_584, 1_092_209_854, 460_519_946, 1_888_050_863],
    [850_474_374, 1_721_539_716, 569_344_784, 579_314_972, 10_648_856],
    [238_597_175, 1_745_097_225, 396_497_684, 1_266_063_310, 238_624_444],
];

#[inline(always)]
fn frob_apply(a: Quintic, mat: &[[u64; 5]; 4]) -> Quintic {
    let a0 = a.0[0] as u64;
    let a1 = a.0[1] as u64;
    let a2 = a.0[2] as u64;
    let a3 = a.0[3] as u64;
    let a4 = a.0[4] as u64;
    let r0 = red1(
        a0.wrapping_add(a1.wrapping_mul(mat[0][0]))
            .wrapping_add(a2.wrapping_mul(mat[1][0]))
            .wrapping_add(a3.wrapping_mul(mat[2][0]))
            .wrapping_add(a4.wrapping_mul(mat[3][0])),
    );
    let r1 = red1(
        a1.wrapping_mul(mat[0][1])
            .wrapping_add(a2.wrapping_mul(mat[1][1]))
            .wrapping_add(a3.wrapping_mul(mat[2][1]))
            .wrapping_add(a4.wrapping_mul(mat[3][1])),
    );
    let r2 = red1(
        a1.wrapping_mul(mat[0][2])
            .wrapping_add(a2.wrapping_mul(mat[1][2]))
            .wrapping_add(a3.wrapping_mul(mat[2][2]))
            .wrapping_add(a4.wrapping_mul(mat[3][2])),
    );
    let r3 = red1(
        a1.wrapping_mul(mat[0][3])
            .wrapping_add(a2.wrapping_mul(mat[1][3]))
            .wrapping_add(a3.wrapping_mul(mat[2][3]))
            .wrapping_add(a4.wrapping_mul(mat[3][3])),
    );
    let r4 = red1(
        a1.wrapping_mul(mat[0][4])
            .wrapping_add(a2.wrapping_mul(mat[1][4]))
            .wrapping_add(a3.wrapping_mul(mat[2][4]))
            .wrapping_add(a4.wrapping_mul(mat[3][4])),
    );
    Quintic([r0, r1, r2, r3, r4])
}

#[inline(always)]
fn m31_mul_fast(a: M31, b: M31) -> M31 {
    M31(red1(a.0 as u64 * b.0 as u64))
}

#[inline(always)]
fn m31_sqn(mut a: M31, n: usize) -> M31 {
    let mut i = 0;
    while i < n {
        a = m31_mul_fast(a, a);
        i += 1;
    }
    a
}

/// Optimal addition-chain inversion in M31: x^(2^31 - 3).
#[inline(always)]
pub(crate) fn m31_inv(x: M31) -> M31 {
    let x2 = m31_mul_fast(m31_mul_fast(x, x), x);
    let x3 = m31_mul_fast(m31_mul_fast(x2, x2), x);
    let x6 = m31_mul_fast(m31_sqn(x3, 3), x3);
    let x12 = m31_mul_fast(m31_sqn(x6, 6), x6);
    let x15 = m31_mul_fast(m31_sqn(x12, 3), x3);
    let x29 = m31_mul_fast(m31_sqn(x15, 14), m31_mul_fast(m31_sqn(x12, 2), x2));
    m31_mul_fast(m31_sqn(x29, 2), x)
}

/// 38-multiplication sequential addition chain for x^(2^31 - 3) with low register pressure.
#[inline(always)]
fn m31_inv_chain(x: M31) -> M31 {
    let u2 = m31_mul_fast(m31_mul_fast(x, x), x);
    let u3 = m31_mul_fast(m31_mul_fast(u2, u2), x);
    let u6 = m31_mul_fast(m31_sqn(u3, 3), u3);
    let u7 = m31_mul_fast(m31_mul_fast(u6, u6), x);
    let u14 = m31_mul_fast(m31_sqn(u7, 7), u7);
    let u28 = m31_mul_fast(m31_sqn(u14, 14), u14);
    let u29 = m31_mul_fast(m31_mul_fast(u28, u28), x);
    m31_mul_fast(m31_sqn(u29, 2), x)
}

/// Itoh-Tsujii inversion in F = M31[X]/(X^5 - X - 6).
/// Computes `adj = x^(p + p^2 + p^3 + p^4)` sequentially (`x -> x^p -> x^(1+p) -> x^(p+p^2) -> x^(p^3+p^4)`)
/// so the two Frobenius evaluations do not coexist in registers.
#[inline(never)]
pub(crate) fn inv_f(x: Quintic) -> Option<Quintic> {
    if x == Quintic::ZERO {
        return None;
    }
    let t1 = frob_apply(x, &FROB1);
    let a = x.mul(t1);
    let b = frob_apply(a, &FROB1);
    let c = frob_apply(b, &FROB2);
    let adj = b.mul(c);
    let c5 = (x.0[1] as u64)
        .wrapping_mul(adj.0[4] as u64)
        .wrapping_add((x.0[2] as u64).wrapping_mul(adj.0[3] as u64))
        .wrapping_add((x.0[3] as u64).wrapping_mul(adj.0[2] as u64))
        .wrapping_add((x.0[4] as u64).wrapping_mul(adj.0[1] as u64))
        % P_U64;
    let norm = M31(red1(
        (x.0[0] as u64)
            .wrapping_mul(adj.0[0] as u64)
            .wrapping_add(6u64.wrapping_mul(c5)),
    ));
    let n_inv = m31_inv_chain(norm);
    Some(adj.mul_m31(n_inv))
}

/// Affine point `(x, y)` on the circle `x^2 + y^2 = 1` over `Quintic`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct QuinticCirclePoint {
    /// First circle coordinate `x`.
    pub x: Quintic,
    /// Second circle coordinate `y`.
    pub y: Quintic,
}

/// Circle doubling map `2 * x^2 - 1` on the `x`-coordinate.
#[inline(always)]
pub fn double_x_f(x: Quintic) -> Quintic {
    let s = x.square();
    s.add(s).sub(Quintic::ONE)
}

/// Rational circle parameterisation phi(t) = ((1 - t^2)/(1 + t^2), 2t/(1 + t^2)) over F \ M31.
/// Because p = 2^31 - 1 == 3 (mod 4) and 5 is odd, -1 is a non-square in F, so 1 + t^2 != 0
/// on all of F and phi maps F \ M31 bijectively onto C(F) \ C(M31).
#[inline(never)]
pub fn circle_point_from_param_f(t: Quintic) -> Option<QuinticCirclePoint> {
    if (t.0[1] | t.0[2] | t.0[3] | t.0[4]) == 0 {
        return None;
    }
    let t2 = t.square();
    let den = t2.add(Quintic::ONE);
    let inv = inv_f(den)?;
    let num_x = Quintic::ONE.sub(t2);
    let num_y = t.double();
    Some(QuinticCirclePoint {
        x: num_x.mul(inv),
        y: num_y.mul(inv),
    })
}

/// Sample five base-p digits from a 256-bit block: `rank(block) mod P^5`.
#[inline(always)]
pub fn ordinary_sample_f(block: &[u8; 32]) -> Quintic {
    const M: u64 = P_U64;
    let x0 = u32::from_le_bytes(block[0..4].try_into().unwrap()) as u64;
    let x1 = u32::from_le_bytes(block[4..8].try_into().unwrap()) as u64;
    let x2 = u32::from_le_bytes(block[8..12].try_into().unwrap()) as u64;
    let x3 = u32::from_le_bytes(block[12..16].try_into().unwrap()) as u64;
    let x4 = u32::from_le_bytes(block[16..20].try_into().unwrap()) as u64;
    let x5 = u32::from_le_bytes(block[20..24].try_into().unwrap()) as u64;
    let x6 = u32::from_le_bytes(block[24..28].try_into().unwrap()) as u64;
    let x7 = u32::from_le_bytes(block[28..32].try_into().unwrap()) as u64;
    let a = x0
        .wrapping_add(2u64.wrapping_mul(x1))
        .wrapping_add(4u64.wrapping_mul(x2))
        .wrapping_add(8u64.wrapping_mul(x3))
        .wrapping_add(16u64.wrapping_mul(x4))
        .wrapping_add(32u64.wrapping_mul(x5))
        .wrapping_add(64u64.wrapping_mul(x6))
        .wrapping_add(128u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d0 = t.wrapping_sub(e.wrapping_mul(M)) as u32;
    let carry = h.wrapping_add(e);
    let a = carry
        .wrapping_add(2u64.wrapping_mul(x1))
        .wrapping_add(8u64.wrapping_mul(x2))
        .wrapping_add(24u64.wrapping_mul(x3))
        .wrapping_add(64u64.wrapping_mul(x4))
        .wrapping_add(160u64.wrapping_mul(x5))
        .wrapping_add(384u64.wrapping_mul(x6))
        .wrapping_add(896u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d1 = t.wrapping_sub(e.wrapping_mul(M)) as u32;
    let carry = h.wrapping_add(e);
    let a = carry
        .wrapping_add(4u64.wrapping_mul(x2))
        .wrapping_add(24u64.wrapping_mul(x3))
        .wrapping_add(96u64.wrapping_mul(x4))
        .wrapping_add(320u64.wrapping_mul(x5))
        .wrapping_add(960u64.wrapping_mul(x6))
        .wrapping_add(2688u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d2 = t.wrapping_sub(e.wrapping_mul(M)) as u32;
    let carry = h.wrapping_add(e);
    let a = carry
        .wrapping_add(8u64.wrapping_mul(x3))
        .wrapping_add(64u64.wrapping_mul(x4))
        .wrapping_add(320u64.wrapping_mul(x5))
        .wrapping_add(1280u64.wrapping_mul(x6))
        .wrapping_add(4480u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d3 = t.wrapping_sub(e.wrapping_mul(M)) as u32;
    let carry = h.wrapping_add(e);
    let a = carry
        .wrapping_add(16u64.wrapping_mul(x4))
        .wrapping_add(160u64.wrapping_mul(x5))
        .wrapping_add(960u64.wrapping_mul(x6))
        .wrapping_add(4480u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d4 = t.wrapping_sub(e.wrapping_mul(M)) as u32;
    Quintic([d0, d1, d2, d3, d4])
}

/// Sample a nonzero element of F: `(rank(block) mod (P^5 - 1)) + 1`.
/// Because `P^5 == 1 (mod P^5 - 1)`, write `rank = lo + hi * P^5` where `lo < P^5`
/// and `hi <= 257 * P^3 < P^5 - 1`. Computing `lo + hi + 1` in base P with one
/// end-around carry out of digit 4 yields `(rank mod (P^5 - 1)) + 1` exactly.
#[inline(never)]
pub fn gamma_sample_f(block: &[u8; 32]) -> Quintic {
    const M: u64 = P_U64;
    let x0 = u32::from_le_bytes(block[0..4].try_into().unwrap()) as u64;
    let x1 = u32::from_le_bytes(block[4..8].try_into().unwrap()) as u64;
    let x2 = u32::from_le_bytes(block[8..12].try_into().unwrap()) as u64;
    let x3 = u32::from_le_bytes(block[12..16].try_into().unwrap()) as u64;
    let x4 = u32::from_le_bytes(block[16..20].try_into().unwrap()) as u64;
    let x5 = u32::from_le_bytes(block[20..24].try_into().unwrap()) as u64;
    let x6 = u32::from_le_bytes(block[24..28].try_into().unwrap()) as u64;
    let x7 = u32::from_le_bytes(block[28..32].try_into().unwrap()) as u64;
    let a = x0
        .wrapping_add(2u64.wrapping_mul(x1))
        .wrapping_add(4u64.wrapping_mul(x2))
        .wrapping_add(8u64.wrapping_mul(x3))
        .wrapping_add(16u64.wrapping_mul(x4))
        .wrapping_add(32u64.wrapping_mul(x5))
        .wrapping_add(64u64.wrapping_mul(x6))
        .wrapping_add(128u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d0 = t.wrapping_sub(e.wrapping_mul(M));
    let carry = h.wrapping_add(e);
    let a = carry
        .wrapping_add(2u64.wrapping_mul(x1))
        .wrapping_add(8u64.wrapping_mul(x2))
        .wrapping_add(24u64.wrapping_mul(x3))
        .wrapping_add(64u64.wrapping_mul(x4))
        .wrapping_add(160u64.wrapping_mul(x5))
        .wrapping_add(384u64.wrapping_mul(x6))
        .wrapping_add(896u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d1 = t.wrapping_sub(e.wrapping_mul(M));
    let carry = h.wrapping_add(e);
    let a = carry
        .wrapping_add(4u64.wrapping_mul(x2))
        .wrapping_add(24u64.wrapping_mul(x3))
        .wrapping_add(96u64.wrapping_mul(x4))
        .wrapping_add(320u64.wrapping_mul(x5))
        .wrapping_add(960u64.wrapping_mul(x6))
        .wrapping_add(2688u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d2 = t.wrapping_sub(e.wrapping_mul(M));
    let carry = h.wrapping_add(e);
    let a = carry
        .wrapping_add(8u64.wrapping_mul(x3))
        .wrapping_add(64u64.wrapping_mul(x4))
        .wrapping_add(320u64.wrapping_mul(x5))
        .wrapping_add(1280u64.wrapping_mul(x6))
        .wrapping_add(4480u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d3 = t.wrapping_sub(e.wrapping_mul(M));
    let carry = h.wrapping_add(e);
    let a = carry
        .wrapping_add(16u64.wrapping_mul(x4))
        .wrapping_add(160u64.wrapping_mul(x5))
        .wrapping_add(960u64.wrapping_mul(x6))
        .wrapping_add(4480u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d4 = t.wrapping_sub(e.wrapping_mul(M));
    let carry = h.wrapping_add(e);
    let a = carry
        .wrapping_add(32u64.wrapping_mul(x5))
        .wrapping_add(384u64.wrapping_mul(x6))
        .wrapping_add(2688u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d5 = t.wrapping_sub(e.wrapping_mul(M));
    let carry = h.wrapping_add(e);
    let a = carry
        .wrapping_add(64u64.wrapping_mul(x6))
        .wrapping_add(896u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d6 = t.wrapping_sub(e.wrapping_mul(M));
    let carry = h.wrapping_add(e);
    let a = carry.wrapping_add(128u64.wrapping_mul(x7));
    let h = a >> 31u32;
    let t = (a & M).wrapping_add(h);
    let e = t.wrapping_add(1) >> 31u32;
    let d7 = t.wrapping_sub(e.wrapping_mul(M));
    let d8 = h.wrapping_add(e); // < 257 < P

    let lo = [d0, d1, d2, d3, d4];
    let hi = [d5, d6, d7, d8, 0];
    let mut out = [0u32; 5];
    let mut c = 1u64;
    let mut i = 0;
    while i < 5 {
        let s = lo[i].wrapping_add(hi[i]).wrapping_add(c);
        if s >= 2u64.wrapping_mul(M) {
            out[i] = s.wrapping_sub(2u64.wrapping_mul(M)) as u32;
            c = 2;
        } else if s >= M {
            out[i] = s.wrapping_sub(M) as u32;
            c = 1;
        } else {
            out[i] = s as u32;
            c = 0;
        }
        i = i.wrapping_add(1);
    }
    if c > 0 {
        let mut i = 0;
        while i < 5 && c > 0 {
            let s = (out[i] as u64).wrapping_add(c);
            if s >= M {
                out[i] = s.wrapping_sub(M) as u32;
                c = 1;
            } else {
                out[i] = s as u32;
                c = 0;
            }
            i = i.wrapping_add(1);
        }
    }
    Quintic(out)
}
