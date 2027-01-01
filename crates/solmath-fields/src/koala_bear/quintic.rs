//! Tuned delayed-reduction arithmetic for `F = KoalaBear[X] / (X^5 + X^2 - 1)`,
//! matching Plonky3 0.8.0's `QuinticTrinomialExtensionField<KoalaBear>`.
//!
//! Because `5` does not divide `P - 1 = 127 * 2^24`, no binomial `X^5 - c` is
//! irreducible over `KoalaBear`; Plonky3 uses the trinomial `X^5 + X^2 - 1`
//! (`X^5 = 1 - X^2`, `X^6 = X - X^3`, `X^7 = X^2 - X^4`, `X^8 = -1 + X^2 + X^3`),
//! whose reduction coefficients are all in `{-1, 0, 1}` with zero constant
//! multiplications.
//!
//! # Overflow bounds (`P = 2^31 - 2^24 + 1 = 2_130_706_433`)
//!
//! `(P - 1)^2 = 4_539_909_903_627_583_488`, so
//! `4 * (P - 1)^2 = 18_159_639_614_510_333_952 < u64::MAX` with headroom
//! `u64::MAX - 4 * (P - 1)^2 = 287_104_459_199_217_663 > 1.34 * 10^8 * P`.
//! Five products exceed `u64::MAX`, so every inner convolution reduces after
//! at most four products.
#![allow(clippy::should_implement_trait)]

use super::KoalaBear;

// --- Delayed-reduction constants and scalar reducers ---

/// The KoalaBear prime `P = 2^31 - 2^24 + 1 = 2_130_706_433` as `u64`.
pub const P_U64: u64 = 2_130_706_433;

/// The KoalaBear prime `P = 2^31 - 2^24 + 1 = 2_130_706_433` as `u32`.
pub const P_U32: u32 = 2_130_706_433;

/// Remainder reduction modulo `P = 2_130_706_433` returning `u64` (`mod64` on sBPF v3).
#[inline(always)]
pub const fn fold_u64(x: u64) -> u64 {
    x % P_U64
}

/// Remainder reduction modulo `P = 2_130_706_433` returning a canonical `u32` (`mod64` on sBPF v3).
#[inline(always)]
pub const fn red1(x: u64) -> u32 {
    (x % P_U64) as u32
}

/// Remainder reduction modulo `P = 2_130_706_433` returning a canonical `u32` (`mod64` on sBPF v3).
#[inline(always)]
pub const fn red_u64(x: u64) -> u32 {
    (x % P_U64) as u32
}

/// Element of the degree-5 extension `F = KoalaBear[X] / (X^5 + X^2 - 1)` in canonical limbs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Quintic(pub(crate) [u32; 5]);

impl Quintic {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self([0; 5]);
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);
    /// Extension generator `X` satisfying `X^5 = 1 - X^2`.
    pub const X: Self = Self([0, 1, 0, 0, 0]);

    /// Embed a `KoalaBear` element into `Quintic`.
    #[inline(always)]
    pub const fn from_base(v: KoalaBear) -> Self {
        Self([v.0, 0, 0, 0, 0])
    }

    /// Construct from five canonical `u32` limbs, returning `None` if any limb is `>= P`.
    #[must_use = "returns None if any limb is >= P"]
    #[inline(always)]
    pub const fn from_limbs(limbs: [u32; 5]) -> Option<Self> {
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
    #[must_use = "returns None on wrong length or non-canonical input"]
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

    /// Extension-field addition. Offsets each sum by `P` so LLVM keeps `mod64`.
    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self([
            red1(
                (self.0[0] as u64)
                    .wrapping_add(rhs.0[0] as u64)
                    .wrapping_add(P_U64),
            ),
            red1(
                (self.0[1] as u64)
                    .wrapping_add(rhs.0[1] as u64)
                    .wrapping_add(P_U64),
            ),
            red1(
                (self.0[2] as u64)
                    .wrapping_add(rhs.0[2] as u64)
                    .wrapping_add(P_U64),
            ),
            red1(
                (self.0[3] as u64)
                    .wrapping_add(rhs.0[3] as u64)
                    .wrapping_add(P_U64),
            ),
            red1(
                (self.0[4] as u64)
                    .wrapping_add(rhs.0[4] as u64)
                    .wrapping_add(P_U64),
            ),
        ])
    }

    /// Extension-field subtraction. Offsets each difference by `2 * P` so LLVM keeps `mod64`.
    #[inline(always)]
    pub const fn sub(self, rhs: Self) -> Self {
        const P2: u64 = 2 * P_U64;
        Self([
            red1(
                (self.0[0] as u64)
                    .wrapping_add(P2)
                    .wrapping_sub(rhs.0[0] as u64),
            ),
            red1(
                (self.0[1] as u64)
                    .wrapping_add(P2)
                    .wrapping_sub(rhs.0[1] as u64),
            ),
            red1(
                (self.0[2] as u64)
                    .wrapping_add(P2)
                    .wrapping_sub(rhs.0[2] as u64),
            ),
            red1(
                (self.0[3] as u64)
                    .wrapping_add(P2)
                    .wrapping_sub(rhs.0[3] as u64),
            ),
            red1(
                (self.0[4] as u64)
                    .wrapping_add(P2)
                    .wrapping_sub(rhs.0[4] as u64),
            ),
        ])
    }

    /// Extension-field additive inverse.
    #[inline(always)]
    pub const fn neg(self) -> Self {
        Self([
            red1(P_U64.wrapping_sub(self.0[0] as u64)),
            red1(P_U64.wrapping_sub(self.0[1] as u64)),
            red1(P_U64.wrapping_sub(self.0[2] as u64)),
            red1(P_U64.wrapping_sub(self.0[3] as u64)),
            red1(P_U64.wrapping_sub(self.0[4] as u64)),
        ])
    }

    /// Compute `self + self`.
    #[inline(always)]
    pub const fn double(self) -> Self {
        self.add(self)
    }

    /// Multiply each limb by a base-field `KoalaBear` scalar.
    #[inline(always)]
    pub const fn mul_base(self, rhs: KoalaBear) -> Self {
        let s = rhs.0 as u64;
        Self([
            red1((self.0[0] as u64).wrapping_mul(s)),
            red1((self.0[1] as u64).wrapping_mul(s)),
            red1((self.0[2] as u64).wrapping_mul(s)),
            red1((self.0[3] as u64).wrapping_mul(s)),
            red1((self.0[4] as u64).wrapping_mul(s)),
        ])
    }

    /// Add a canonical `KoalaBear` residue `c < P` to the degree-0 limb.
    #[inline(always)]
    pub const fn add_base(self, c: u32) -> Self {
        let l0 = red1(
            (self.0[0] as u64)
                .wrapping_add(c as u64)
                .wrapping_add(P_U64),
        );
        Self([l0, self.0[1], self.0[2], self.0[3], self.0[4]])
    }

    // --- Delayed-reduction multiplication helpers ---

    /// Unreduced product modulo `X^5 + X^2 - 1`, folding each inner convolution
    /// sum modulo `P` before combining limbs.
    ///
    /// Precondition: every limb of `self` and `rhs` must be canonical (`< P`).
    ///
    /// Result bound: returns five unreduced `u64` limbs congruent modulo `P` to
    /// `self * rhs`, with `r[0] < 3 * P`, `r[1] < 2 * P`, `r[2] < 4 * P`,
    /// `r[3] < 3 * P`, `r[4] < 2 * P`. Up to 4,096 results stay below
    /// `16,384 * P < 2^45 << 2^64`.
    #[inline(always)]
    pub const fn mul_raw(self, rhs: Self) -> [u64; 5] {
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

        let c5 = fold_u64(
            a1.wrapping_mul(b4)
                .wrapping_add(a2.wrapping_mul(b3))
                .wrapping_add(a3.wrapping_mul(b2))
                .wrapping_add(a4.wrapping_mul(b1)),
        );
        let c6 = fold_u64(
            a2.wrapping_mul(b4)
                .wrapping_add(a3.wrapping_mul(b3))
                .wrapping_add(a4.wrapping_mul(b2)),
        );
        let c7 = fold_u64(a3.wrapping_mul(b4).wrapping_add(a4.wrapping_mul(b3)));
        let c8 = fold_u64(a4.wrapping_mul(b4));

        let r0 = fold_u64(a0.wrapping_mul(b0))
            .wrapping_add(c5)
            .wrapping_add(P_U64)
            .wrapping_sub(c8);
        let r1 = fold_u64(a0.wrapping_mul(b1).wrapping_add(a1.wrapping_mul(b0))).wrapping_add(c6);
        let r2 = fold_u64(
            a0.wrapping_mul(b2)
                .wrapping_add(a1.wrapping_mul(b1))
                .wrapping_add(a2.wrapping_mul(b0)),
        )
        .wrapping_add(c7)
        .wrapping_add(c8)
        .wrapping_add(P_U64)
        .wrapping_sub(c5);
        let r3 = fold_u64(
            a0.wrapping_mul(b3)
                .wrapping_add(a1.wrapping_mul(b2))
                .wrapping_add(a2.wrapping_mul(b1))
                .wrapping_add(a3.wrapping_mul(b0)),
        )
        .wrapping_add(c8)
        .wrapping_add(P_U64)
        .wrapping_sub(c6);
        let r4 = fold_u64(
            fold_u64(
                a0.wrapping_mul(b4)
                    .wrapping_add(a1.wrapping_mul(b3))
                    .wrapping_add(a2.wrapping_mul(b2))
                    .wrapping_add(a3.wrapping_mul(b1)),
            )
            .wrapping_add(a4.wrapping_mul(b0)),
        )
        .wrapping_add(P_U64)
        .wrapping_sub(c7);
        [r0, r1, r2, r3, r4]
    }

    /// Lazy product modulo `X^5 + X^2 - 1`, reducing only `c5..c8` and the
    /// four-product prefix of limb 4 (5 `mod64` reductions total).
    ///
    /// Precondition: every limb of `self` and `rhs` must be canonical (`< P`).
    ///
    /// Result bound: returns five unreduced `u64` limbs congruent modulo `P` to
    /// `self * rhs`, with:
    /// - `r[0] <= (P - 1)^2 + 2 * P - 1`
    /// - `r[1] <= 2 * (P - 1)^2 + P - 1`
    /// - `r[2] <= 3 * (P - 1)^2 + 3 * P - 2`
    /// - `r[3] <= 4 * (P - 1)^2 + 2 * P - 1 = 18_159_639_618_771_746_817`
    /// - `r[4] <= (P - 1)^2 + 2 * P - 1`
    ///
    /// Every limb is non-negative without underflow and leaves more than
    /// `1.34 * 10^8 * P` of headroom below `u64::MAX`.
    #[inline(always)]
    pub const fn mul_lazy(self, rhs: Self) -> [u64; 5] {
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
            a0.wrapping_mul(b0)
                .wrapping_add(c5)
                .wrapping_add(P_U64)
                .wrapping_sub(c8),
            a0.wrapping_mul(b1)
                .wrapping_add(a1.wrapping_mul(b0))
                .wrapping_add(c6),
            a0.wrapping_mul(b2)
                .wrapping_add(a1.wrapping_mul(b1))
                .wrapping_add(a2.wrapping_mul(b0))
                .wrapping_add(c7)
                .wrapping_add(c8)
                .wrapping_add(P_U64)
                .wrapping_sub(c5),
            a0.wrapping_mul(b3)
                .wrapping_add(a1.wrapping_mul(b2))
                .wrapping_add(a2.wrapping_mul(b1))
                .wrapping_add(a3.wrapping_mul(b0))
                .wrapping_add(c8)
                .wrapping_add(P_U64)
                .wrapping_sub(c6),
            (a0.wrapping_mul(b4)
                .wrapping_add(a1.wrapping_mul(b3))
                .wrapping_add(a2.wrapping_mul(b2))
                .wrapping_add(a3.wrapping_mul(b1))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(b0))
                .wrapping_add(P_U64)
                .wrapping_sub(c7),
        ]
    }

    /// Computes `2 * (self * rhs)` modulo `X^5 + X^2 - 1` in 12 `mod64` reductions.
    ///
    /// Bounds before doubling: `s0 <= (P - 1)^2 + 2P - 1`, `s1 <= 2(P - 1)^2 + P - 1`,
    /// `s2 <= 4P - 3`, `s3 <= 3P - 2`, `s4 <= (P - 1)^2 + 2P - 1`, so `2 * s_k < 2^64`
    /// for all `k` (worst case `2 * s1 <= 4(P - 1)^2 + 2P - 2 < 2^64`).
    #[inline(always)]
    pub const fn mul_double(self, rhs: Self) -> Self {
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

        let s0 = a0
            .wrapping_mul(b0)
            .wrapping_add(c5)
            .wrapping_add(P_U64)
            .wrapping_sub(c8);
        let s1 = a0
            .wrapping_mul(b1)
            .wrapping_add(a1.wrapping_mul(b0))
            .wrapping_add(c6);
        let s2 = (a0
            .wrapping_mul(b2)
            .wrapping_add(a1.wrapping_mul(b1))
            .wrapping_add(a2.wrapping_mul(b0))
            % P_U64)
            .wrapping_add(c7)
            .wrapping_add(c8)
            .wrapping_add(P_U64)
            .wrapping_sub(c5);
        let s3 = (a0
            .wrapping_mul(b3)
            .wrapping_add(a1.wrapping_mul(b2))
            .wrapping_add(a2.wrapping_mul(b1))
            .wrapping_add(a3.wrapping_mul(b0))
            % P_U64)
            .wrapping_add(c8)
            .wrapping_add(P_U64)
            .wrapping_sub(c6);
        let s4 = (a0
            .wrapping_mul(b4)
            .wrapping_add(a1.wrapping_mul(b3))
            .wrapping_add(a2.wrapping_mul(b2))
            .wrapping_add(a3.wrapping_mul(b1))
            % P_U64)
            .wrapping_add(a4.wrapping_mul(b0))
            .wrapping_add(P_U64)
            .wrapping_sub(c7);

        Self([
            red1(s0.wrapping_add(s0)),
            red1(s1.wrapping_add(s1)),
            red1(s2.wrapping_add(s2)),
            red1(s3.wrapping_add(s3)),
            red1(s4.wrapping_add(s4)),
        ])
    }

    /// Extension-field multiplication modulo `X^5 + X^2 - 1` (25 muls, 10 `mod64`s).
    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        let r = self.mul_lazy(rhs);
        Self([red1(r[0]), red1(r[1]), red1(r[2]), red1(r[3]), red1(r[4])])
    }

    /// Fused multiply-add: `self * rhs + add` with a single final reduction per limb.
    #[inline(always)]
    pub const fn mul_add(self, rhs: Self, add: Self) -> Self {
        let r = self.mul_lazy(rhs);
        Self([
            red1(r[0].wrapping_add(add.0[0] as u64)),
            red1(r[1].wrapping_add(add.0[1] as u64)),
            red1(r[2].wrapping_add(add.0[2] as u64)),
            red1(r[3].wrapping_add(add.0[3] as u64)),
            red1(r[4].wrapping_add(add.0[4] as u64)),
        ])
    }

    /// Dedicated 15-multiplication, 10-reduction squaring modulo `X^5 + X^2 - 1`.
    #[inline(always)]
    pub const fn square(self) -> Self {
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

        let r0 = red1(
            a0.wrapping_mul(a0)
                .wrapping_add(c5)
                .wrapping_add(P_U64)
                .wrapping_sub(c8),
        );
        let t1 = a0.wrapping_mul(a1);
        let r1 = red1(t1.wrapping_add(t1).wrapping_add(c6));
        let t2 = a0.wrapping_mul(a2);
        let r2 = red1(
            t2.wrapping_add(t2)
                .wrapping_add(a1.wrapping_mul(a1))
                .wrapping_add(c7)
                .wrapping_add(c8)
                .wrapping_add(P_U64)
                .wrapping_sub(c5),
        );
        let t3 = a0.wrapping_mul(a3).wrapping_add(a1.wrapping_mul(a2));
        let r3 = red1(
            t3.wrapping_add(t3)
                .wrapping_add(c8)
                .wrapping_add(P_U64)
                .wrapping_sub(c6),
        );
        let t4 = a0.wrapping_mul(a4).wrapping_add(a1.wrapping_mul(a3));
        let r4 = red1(
            (t4.wrapping_add(t4) % P_U64)
                .wrapping_add(a2.wrapping_mul(a2))
                .wrapping_add(P_U64)
                .wrapping_sub(c7),
        );
        Self([r0, r1, r2, r3, r4])
    }

    /// Compute `self^5`.
    #[inline(always)]
    pub const fn pow5(self) -> Self {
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

    /// Apply the Frobenius endomorphism `x -> x^P`.
    #[inline(always)]
    pub const fn frobenius(self) -> Self {
        frob_apply(self, &FROB1)
    }

    /// Apply the squared Frobenius endomorphism `x -> x^(P^2)`.
    #[inline(always)]
    pub const fn frobenius2(self) -> Self {
        frob_apply(self, &FROB2)
    }

    /// Multiplicative inverse in `Quintic`, or `None` for zero.
    #[must_use = "returns None when the input is zero"]
    #[inline(always)]
    pub fn try_inv(self) -> Option<Self> {
        inv_f(self)
    }

    /// Inner product of a `Quintic` slice with a `KoalaBear` slice over their
    /// common length, reducing once per four products per limb
    /// (`4 * (P - 1)^2 + (P - 1) < 2^64`).
    pub fn dot_base(a: &[Self], b: &[KoalaBear]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut a = &a[..n];
        let mut b = &b[..n];
        let mut s0 = 0u64;
        let mut s1 = 0u64;
        let mut s2 = 0u64;
        let mut s3 = 0u64;
        let mut s4 = 0u64;
        while a.len() >= 4 && b.len() >= 4 {
            let w0 = b[0].0 as u64;
            let w1 = b[1].0 as u64;
            let w2 = b[2].0 as u64;
            let w3 = b[3].0 as u64;
            s0 = s0
                .wrapping_add((a[0].0[0] as u64).wrapping_mul(w0))
                .wrapping_add((a[1].0[0] as u64).wrapping_mul(w1))
                .wrapping_add((a[2].0[0] as u64).wrapping_mul(w2))
                .wrapping_add((a[3].0[0] as u64).wrapping_mul(w3))
                % P_U64;
            s1 = s1
                .wrapping_add((a[0].0[1] as u64).wrapping_mul(w0))
                .wrapping_add((a[1].0[1] as u64).wrapping_mul(w1))
                .wrapping_add((a[2].0[1] as u64).wrapping_mul(w2))
                .wrapping_add((a[3].0[1] as u64).wrapping_mul(w3))
                % P_U64;
            s2 = s2
                .wrapping_add((a[0].0[2] as u64).wrapping_mul(w0))
                .wrapping_add((a[1].0[2] as u64).wrapping_mul(w1))
                .wrapping_add((a[2].0[2] as u64).wrapping_mul(w2))
                .wrapping_add((a[3].0[2] as u64).wrapping_mul(w3))
                % P_U64;
            s3 = s3
                .wrapping_add((a[0].0[3] as u64).wrapping_mul(w0))
                .wrapping_add((a[1].0[3] as u64).wrapping_mul(w1))
                .wrapping_add((a[2].0[3] as u64).wrapping_mul(w2))
                .wrapping_add((a[3].0[3] as u64).wrapping_mul(w3))
                % P_U64;
            s4 = s4
                .wrapping_add((a[0].0[4] as u64).wrapping_mul(w0))
                .wrapping_add((a[1].0[4] as u64).wrapping_mul(w1))
                .wrapping_add((a[2].0[4] as u64).wrapping_mul(w2))
                .wrapping_add((a[3].0[4] as u64).wrapping_mul(w3))
                % P_U64;
            a = &a[4..];
            b = &b[4..];
        }
        let rem = if a.len() < b.len() { a.len() } else { b.len() };
        let mut i = 0usize;
        while i < rem {
            let wi = b[i].0 as u64;
            s0 = s0.wrapping_add((a[i].0[0] as u64).wrapping_mul(wi));
            s1 = s1.wrapping_add((a[i].0[1] as u64).wrapping_mul(wi));
            s2 = s2.wrapping_add((a[i].0[2] as u64).wrapping_mul(wi));
            s3 = s3.wrapping_add((a[i].0[3] as u64).wrapping_mul(wi));
            s4 = s4.wrapping_add((a[i].0[4] as u64).wrapping_mul(wi));
            i = i.wrapping_add(1);
        }
        Self([
            red_u64(s0),
            red_u64(s1),
            red_u64(s2),
            red_u64(s3),
            red_u64(s4),
        ])
    }

    /// Inner product of two `Quintic` slices over their common length.
    ///
    /// Accumulates the nine degree coefficients `d0..d8` across three
    /// low-register passes (reducing after at most 4 products plus running
    /// residue, always `< 4 * (P - 1)^2 + (P - 1) < 2^64`), then performs one
    /// final reduction modulo `X^5 + X^2 - 1`.
    pub fn dot_product(a: &[Self], b: &[Self]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let a_eq = &a[..n];
        let b_eq = &b[..n];

        // Pass 1: d0, d1, d7, d8 (2 terms per mod).
        let mut d0 = 0u64;
        let mut d1 = 0u64;
        let mut d7 = 0u64;
        let mut d8 = 0u64;
        let mut pa = a_eq;
        let mut pb = b_eq;
        while pa.len() >= 2 && pb.len() >= 2 {
            let a0 = pa[0].0[0] as u64;
            let a1 = pa[0].0[1] as u64;
            let b0 = pb[0].0[0] as u64;
            let b1 = pb[0].0[1] as u64;
            d0 = d0.wrapping_add(a0.wrapping_mul(b0));
            d1 = d1
                .wrapping_add(a0.wrapping_mul(b1))
                .wrapping_add(a1.wrapping_mul(b0));
            let a0 = pa[1].0[0] as u64;
            let a1 = pa[1].0[1] as u64;
            let b0 = pb[1].0[0] as u64;
            let b1 = pb[1].0[1] as u64;
            d0 = d0.wrapping_add(a0.wrapping_mul(b0)) % P_U64;
            d1 = d1
                .wrapping_add(a0.wrapping_mul(b1))
                .wrapping_add(a1.wrapping_mul(b0))
                % P_U64;
            let a3 = pa[0].0[3] as u64;
            let a4 = pa[0].0[4] as u64;
            let b3 = pb[0].0[3] as u64;
            let b4 = pb[0].0[4] as u64;
            d7 = d7
                .wrapping_add(a3.wrapping_mul(b4))
                .wrapping_add(a4.wrapping_mul(b3));
            d8 = d8.wrapping_add(a4.wrapping_mul(b4));
            let a3 = pa[1].0[3] as u64;
            let a4 = pa[1].0[4] as u64;
            let b3 = pb[1].0[3] as u64;
            let b4 = pb[1].0[4] as u64;
            d7 = d7
                .wrapping_add(a3.wrapping_mul(b4))
                .wrapping_add(a4.wrapping_mul(b3))
                % P_U64;
            d8 = d8.wrapping_add(a4.wrapping_mul(b4)) % P_U64;
            pa = &pa[2..];
            pb = &pb[2..];
        }
        if !pa.is_empty() && !pb.is_empty() {
            let a0 = pa[0].0[0] as u64;
            let a1 = pa[0].0[1] as u64;
            let a3 = pa[0].0[3] as u64;
            let a4 = pa[0].0[4] as u64;
            let b0 = pb[0].0[0] as u64;
            let b1 = pb[0].0[1] as u64;
            let b3 = pb[0].0[3] as u64;
            let b4 = pb[0].0[4] as u64;
            d0 = d0.wrapping_add(a0.wrapping_mul(b0)) % P_U64;
            d1 = d1
                .wrapping_add(a0.wrapping_mul(b1))
                .wrapping_add(a1.wrapping_mul(b0))
                % P_U64;
            d7 = d7
                .wrapping_add(a3.wrapping_mul(b4))
                .wrapping_add(a4.wrapping_mul(b3))
                % P_U64;
            d8 = d8.wrapping_add(a4.wrapping_mul(b4)) % P_U64;
        }

        // Pass 2: d2, d3, d6.
        let mut d2 = 0u64;
        let mut d3 = 0u64;
        let mut d6 = 0u64;
        let mut pa = a_eq;
        let mut pb = b_eq;
        while !pa.is_empty() && !pb.is_empty() {
            d2 = d2
                .wrapping_add((pa[0].0[0] as u64).wrapping_mul(pb[0].0[2] as u64))
                .wrapping_add((pa[0].0[1] as u64).wrapping_mul(pb[0].0[1] as u64))
                .wrapping_add((pa[0].0[2] as u64).wrapping_mul(pb[0].0[0] as u64))
                % P_U64;
            d3 = d3
                .wrapping_add((pa[0].0[0] as u64).wrapping_mul(pb[0].0[3] as u64))
                .wrapping_add((pa[0].0[1] as u64).wrapping_mul(pb[0].0[2] as u64))
                .wrapping_add((pa[0].0[2] as u64).wrapping_mul(pb[0].0[1] as u64))
                .wrapping_add((pa[0].0[3] as u64).wrapping_mul(pb[0].0[0] as u64))
                % P_U64;
            d6 = d6
                .wrapping_add((pa[0].0[2] as u64).wrapping_mul(pb[0].0[4] as u64))
                .wrapping_add((pa[0].0[3] as u64).wrapping_mul(pb[0].0[3] as u64))
                .wrapping_add((pa[0].0[4] as u64).wrapping_mul(pb[0].0[2] as u64))
                % P_U64;
            pa = &pa[1..];
            pb = &pb[1..];
        }

        // Pass 3: d4, d5.
        let mut d4 = 0u64;
        let mut d5 = 0u64;
        let mut pa = a_eq;
        let mut pb = b_eq;
        while !pa.is_empty() && !pb.is_empty() {
            d4 = (d4
                .wrapping_add((pa[0].0[0] as u64).wrapping_mul(pb[0].0[4] as u64))
                .wrapping_add((pa[0].0[1] as u64).wrapping_mul(pb[0].0[3] as u64))
                .wrapping_add((pa[0].0[2] as u64).wrapping_mul(pb[0].0[2] as u64))
                .wrapping_add((pa[0].0[3] as u64).wrapping_mul(pb[0].0[1] as u64))
                % P_U64)
                .wrapping_add((pa[0].0[4] as u64).wrapping_mul(pb[0].0[0] as u64))
                % P_U64;
            d5 = d5
                .wrapping_add((pa[0].0[1] as u64).wrapping_mul(pb[0].0[4] as u64))
                .wrapping_add((pa[0].0[2] as u64).wrapping_mul(pb[0].0[3] as u64))
                .wrapping_add((pa[0].0[3] as u64).wrapping_mul(pb[0].0[2] as u64))
                .wrapping_add((pa[0].0[4] as u64).wrapping_mul(pb[0].0[1] as u64))
                % P_U64;
            pa = &pa[1..];
            pb = &pb[1..];
        }

        // Single final reduction mod X^5 + X^2 - 1.
        Self([
            red1(d0.wrapping_add(d5).wrapping_add(P_U64).wrapping_sub(d8)),
            red1(d1.wrapping_add(d6)),
            red1(
                d2.wrapping_add(d7)
                    .wrapping_add(d8)
                    .wrapping_add(P_U64)
                    .wrapping_sub(d5),
            ),
            red1(d3.wrapping_add(d8).wrapping_add(P_U64).wrapping_sub(d6)),
            red1(d4.wrapping_add(P_U64).wrapping_sub(d7)),
        ])
    }

    /// Invert every element of `vals` in place using Montgomery's trick and
    /// caller-provided `scratch` (length at least `vals.len()`).
    ///
    /// Requires `scratch.len() >= vals.len()` (only `scratch[..vals.len()]` is
    /// used). Returns `false` if `scratch.len() < vals.len()` or if any entry of
    /// `vals` is zero; on `false`, `vals` is unchanged and the contents of
    /// `scratch` are unspecified. Overwrites `vals` in place; for the
    /// out-of-place form that writes inverses into `out`, use
    /// [`Quintic::batch_inv_into`].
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
        let mut inv = match inv_f(acc) {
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

    /// Invert every element of `xs` into `out` using Montgomery's trick, using
    /// `out` as scratch so no separate scratch buffer is needed.
    ///
    /// Requires `out.len() == xs.len()`. Returns `false` if `out.len() != xs.len()`
    /// or if any entry of `xs` is zero; on `false`, `xs` is unchanged and the
    /// contents of `out` are unspecified. Writes the inverses into `out` and
    /// leaves `xs` unchanged on `true`. For the in-place form that overwrites
    /// its first argument, use [`Quintic::batch_inv`].
    ///
    /// ```
    /// use solmath_fields::KoalaBearExt5;
    /// let xs = [
    ///     KoalaBearExt5::from_limbs([1, 2, 3, 4, 5]).unwrap(),
    ///     KoalaBearExt5::from_limbs([7, 0, 1, 2, 3]).unwrap(),
    /// ];
    /// let mut out = [KoalaBearExt5::ZERO; 2];
    /// assert!(KoalaBearExt5::batch_inv_into(&xs, &mut out));
    /// assert_eq!(xs[0].mul(out[0]), KoalaBearExt5::ONE);
    /// assert_eq!(xs[1].mul(out[1]), KoalaBearExt5::ONE);
    /// ```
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
        let mut inv = match inv_f(acc) {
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

    /// Evaluate `coeffs[0] + coeffs[1] * x + ... + coeffs[n - 1] * x^(n - 1)`
    /// via Horner's method with a [`Prepared`] multiplier. Returns `ZERO` for an
    /// empty slice.
    #[inline(never)]
    pub fn eval_poly(coeffs: &[Self], x: Self) -> Self {
        let px = Prepared::new(x);
        let mut acc = Self::ZERO;
        let mut i = coeffs.len();
        while i > 0 {
            i = i.wrapping_sub(1);
            acc = px.mul_add(acc, coeffs[i]);
        }
        acc
    }
}

/// Precomputed modular multiplication coefficients for a fixed multiplier `b` in
/// `F = KoalaBear[X] / (X^5 + X^2 - 1)`.
#[derive(Clone, Copy)]
pub struct Prepared {
    /// Underlying `Quintic` element.
    pub(crate) value: Quintic,
    d0: u32,
    d1: u32,
    d2: u32,
    d3: u32,
}

impl Prepared {
    /// Precompute the four shifted differences for repeated multiplication by `value`.
    #[inline(always)]
    pub const fn new(value: Quintic) -> Self {
        let [b0, b1, b2, b3, b4] = value.0;
        let d0 = red1((b0 as u64).wrapping_add(P_U64).wrapping_sub(b3 as u64));
        let d1 = red1((b1 as u64).wrapping_add(P_U64).wrapping_sub(b4 as u64));
        let d2 = red1((b4 as u64).wrapping_add(P_U64).wrapping_sub(b2 as u64));
        let d3 = red1((b3 as u64).wrapping_add(P_U64).wrapping_sub(d1 as u64));
        Self {
            value,
            d0,
            d1,
            d2,
            d3,
        }
    }

    /// Return the underlying `Quintic` element.
    #[inline(always)]
    pub const fn value(&self) -> Quintic {
        self.value
    }

    /// Compute `self.value * x + add` using precomputed coefficients.
    #[inline(always)]
    pub const fn mul_add(&self, x: Quintic, add: Quintic) -> Quintic {
        let a0 = x.0[0] as u64;
        let a1 = x.0[1] as u64;
        let a2 = x.0[2] as u64;
        let a3 = x.0[3] as u64;
        let a4 = x.0[4] as u64;
        let [b0, b1, b2, b3, b4] = self.value.0;
        let r0 = red1(
            (a0.wrapping_mul(b0 as u64)
                .wrapping_add(a1.wrapping_mul(b4 as u64))
                .wrapping_add(a2.wrapping_mul(b3 as u64))
                .wrapping_add(a3.wrapping_mul(b2 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.d1 as u64))
                .wrapping_add(add.0[0] as u64),
        );
        let r1 = red1(
            (a0.wrapping_mul(b1 as u64)
                .wrapping_add(a1.wrapping_mul(b0 as u64))
                .wrapping_add(a2.wrapping_mul(b4 as u64))
                .wrapping_add(a3.wrapping_mul(b3 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(b2 as u64))
                .wrapping_add(add.0[1] as u64),
        );
        let r2 = red1(
            (a0.wrapping_mul(b2 as u64)
                .wrapping_add(a1.wrapping_mul(self.d1 as u64))
                .wrapping_add(a2.wrapping_mul(self.d0 as u64))
                .wrapping_add(a3.wrapping_mul(self.d2 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.d3 as u64))
                .wrapping_add(add.0[2] as u64),
        );
        let r3 = red1(
            (a0.wrapping_mul(b3 as u64)
                .wrapping_add(a1.wrapping_mul(b2 as u64))
                .wrapping_add(a2.wrapping_mul(self.d1 as u64))
                .wrapping_add(a3.wrapping_mul(self.d0 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.d2 as u64))
                .wrapping_add(add.0[3] as u64),
        );
        let r4 = red1(
            (a0.wrapping_mul(b4 as u64)
                .wrapping_add(a1.wrapping_mul(b3 as u64))
                .wrapping_add(a2.wrapping_mul(b2 as u64))
                .wrapping_add(a3.wrapping_mul(self.d1 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.d0 as u64))
                .wrapping_add(add.0[4] as u64),
        );
        Quintic([r0, r1, r2, r3, r4])
    }

    /// Compute `self.value * x` using precomputed coefficients.
    #[inline(always)]
    pub const fn mul(&self, x: Quintic) -> Quintic {
        let a0 = x.0[0] as u64;
        let a1 = x.0[1] as u64;
        let a2 = x.0[2] as u64;
        let a3 = x.0[3] as u64;
        let a4 = x.0[4] as u64;
        let [b0, b1, b2, b3, b4] = self.value.0;
        let r0 = red1(
            (a0.wrapping_mul(b0 as u64)
                .wrapping_add(a1.wrapping_mul(b4 as u64))
                .wrapping_add(a2.wrapping_mul(b3 as u64))
                .wrapping_add(a3.wrapping_mul(b2 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.d1 as u64)),
        );
        let r1 = red1(
            (a0.wrapping_mul(b1 as u64)
                .wrapping_add(a1.wrapping_mul(b0 as u64))
                .wrapping_add(a2.wrapping_mul(b4 as u64))
                .wrapping_add(a3.wrapping_mul(b3 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(b2 as u64)),
        );
        let r2 = red1(
            (a0.wrapping_mul(b2 as u64)
                .wrapping_add(a1.wrapping_mul(self.d1 as u64))
                .wrapping_add(a2.wrapping_mul(self.d0 as u64))
                .wrapping_add(a3.wrapping_mul(self.d2 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.d3 as u64)),
        );
        let r3 = red1(
            (a0.wrapping_mul(b3 as u64)
                .wrapping_add(a1.wrapping_mul(b2 as u64))
                .wrapping_add(a2.wrapping_mul(self.d1 as u64))
                .wrapping_add(a3.wrapping_mul(self.d0 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.d2 as u64)),
        );
        let r4 = red1(
            (a0.wrapping_mul(b4 as u64)
                .wrapping_add(a1.wrapping_mul(b3 as u64))
                .wrapping_add(a2.wrapping_mul(b2 as u64))
                .wrapping_add(a3.wrapping_mul(self.d1 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.d0 as u64)),
        );
        Quintic([r0, r1, r2, r3, r4])
    }
}

/// Compute `x[0] + x[1]*X + x[2]*X^2 + x[3]*X^3` in `F`.
///
/// This map is injective on base-field inputs (each `x[k]` of the form
/// `Quintic::from_base(_)`) because `{1, X, X^2, X^3}` is linearly independent
/// over `KoalaBear`; it is not injective on arbitrary `Quintic` elements.
#[inline(always)]
pub fn pack_base4(x: &[Quintic; 4]) -> Quintic {
    let x0 = x[0].0;
    let x1 = x[1].0;
    let x2 = x[2].0;
    let x3 = x[3].0;
    let t0 = (x1[4] as u64)
        .wrapping_add(x2[3] as u64)
        .wrapping_add(x3[2] as u64);
    let t1 = (x2[4] as u64).wrapping_add(x3[3] as u64);
    let t2 = x3[4] as u64;
    const P2: u64 = 2 * P_U64;
    const P3: u64 = 3 * P_U64;
    Quintic([
        red1((x0[0] as u64).wrapping_add(t0)),
        red1((x0[1] as u64).wrapping_add(x1[0] as u64).wrapping_add(t1)),
        red1(
            (x0[2] as u64)
                .wrapping_add(x1[1] as u64)
                .wrapping_add(x2[0] as u64)
                .wrapping_add(t2)
                .wrapping_add(P3)
                .wrapping_sub(t0),
        ),
        red1(
            (x0[3] as u64)
                .wrapping_add(x1[2] as u64)
                .wrapping_add(x2[1] as u64)
                .wrapping_add(x3[0] as u64)
                .wrapping_add(P2)
                .wrapping_sub(t1),
        ),
        red1(
            (x0[4] as u64)
                .wrapping_add(x1[3] as u64)
                .wrapping_add(x2[2] as u64)
                .wrapping_add(x3[1] as u64)
                .wrapping_add(P_U64)
                .wrapping_sub(t2),
        ),
    ])
}

/// Delayed-reduction dense dot product in `F`.
///
/// Each raw product limb is at most `4 * P = 8_522_825_732`, so up to
/// `2_164_392_967` calls to [`DenseDot::push`] keep every `u64` accumulator
/// limb strictly below `2^64`.
#[derive(Clone, Copy)]
pub struct DenseDot {
    sums: [u64; 5],
}

impl DenseDot {
    /// Create a zero-initialised `Quintic` inner-product accumulator.
    #[inline(always)]
    pub const fn new() -> Self {
        Self { sums: [0; 5] }
    }

    /// Accumulate `x * y` into the running sum.
    ///
    /// Correct for up to `2_164_392_967` calls to `push` on one accumulator;
    /// past that limit the `u64` accumulator limbs wrap modulo `2^64`.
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
    pub const fn finish(self) -> Quintic {
        Quintic([
            red_u64(self.sums[0]),
            red_u64(self.sums[1]),
            red_u64(self.sums[2]),
            red_u64(self.sums[3]),
            red_u64(self.sums[4]),
        ])
    }
}

/// Delayed-reduction scalar dot product in `F` (4-product fold cadence).
#[derive(Clone, Copy)]
pub struct ScalarDot {
    sums: [u64; 5],
    count: usize,
}

impl ScalarDot {
    /// Create a zero-initialised `Quintic`-by-`KoalaBear` inner-product accumulator.
    #[inline(always)]
    pub const fn new() -> Self {
        Self {
            sums: [0; 5],
            count: 0,
        }
    }

    /// Accumulate `x * y` into the running sum.
    ///
    /// Folds the accumulators every four terms. The total number of calls to
    /// `push` on one accumulator must stay below `usize::MAX` so the internal
    /// term counter does not wrap.
    #[inline(always)]
    pub fn push(&mut self, x: Quintic, y: KoalaBear) {
        let s = y.0 as u64;
        self.sums[0] = self.sums[0].wrapping_add((x.0[0] as u64).wrapping_mul(s));
        self.sums[1] = self.sums[1].wrapping_add((x.0[1] as u64).wrapping_mul(s));
        self.sums[2] = self.sums[2].wrapping_add((x.0[2] as u64).wrapping_mul(s));
        self.sums[3] = self.sums[3].wrapping_add((x.0[3] as u64).wrapping_mul(s));
        self.sums[4] = self.sums[4].wrapping_add((x.0[4] as u64).wrapping_mul(s));
        self.count = self.count.wrapping_add(1);
        if self.count & 3 == 0 {
            self.sums[0] = fold_u64(self.sums[0]);
            self.sums[1] = fold_u64(self.sums[1]);
            self.sums[2] = fold_u64(self.sums[2]);
            self.sums[3] = fold_u64(self.sums[3]);
            self.sums[4] = fold_u64(self.sums[4]);
        }
    }

    /// Finalise and reduce the accumulated `Quintic` value.
    #[inline(always)]
    pub const fn finish(self) -> Quintic {
        Quintic([
            red_u64(self.sums[0]),
            red_u64(self.sums[1]),
            red_u64(self.sums[2]),
            red_u64(self.sums[3]),
            red_u64(self.sums[4]),
        ])
    }
}

/// Scalar inner product `sum_i x[i] * w[i]` in `F`, reducing once per four terms.
#[inline(always)]
pub fn base_dot(x: &[Quintic], w: &[KoalaBear]) -> Quintic {
    Quintic::dot_base(x, w)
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

// --- Frobenius matrices and Itoh-Tsujii inversion ---

/// Precomputed Frobenius matrix for `x -> x^P` in `F = KoalaBear[X] / (X^5 + X^2 - 1)`,
/// matching Plonky3 0.8.0's `TrinomialQuinticData::FROBENIUS_COEFFS`.
/// Row `k` holds the five canonical limbs (`< P`) of `X^((k + 1) * P)` for `k = 0..=3`.
pub const FROB1: [[u64; 5]; 4] = [
    [
        1_576_402_667,
        1_173_144_480,
        1_567_662_457,
        1_206_866_823,
        2_428_146,
    ],
    [
        1_680_345_488,
        1_381_986,
        615_237_464,
        1_380_104_858,
        295_431_824,
    ],
    [
        441_230_756,
        323_126_830,
        704_986_542,
        1_445_620_072,
        503_505_220,
    ],
    [
        1_364_444_097,
        1_144_738_982,
        2_008_416_047,
        143_367_062,
        1_027_410_849,
    ],
];

/// Precomputed Frobenius matrix for `x -> x^(P^2)` in `F = KoalaBear[X] / (X^5 + X^2 - 1)`.
/// Row `k` holds the five canonical limbs (`< P`) of `X^((k + 1) * P^2)` for `k = 0..=3`.
pub const FROB2: [[u64; 5]; 4] = [
    [
        361_322_221,
        1_970_254_932,
        446_925_412,
        2_022_674_657,
        1_632_465_862,
    ],
    [38_642_385, 43_998_532, 505_661_721, 64_403_975, 183_375_883],
    [
        606_751_683,
        704_817_071,
        1_858_809_488,
        1_011_252_806,
        1_228_083_580,
    ],
    [
        29_971_245,
        1_609_062_143,
        1_047_268_670,
        49_952_075,
        774_243_406,
    ],
];

/// Apply a `4 x 5` linear map `mat` to limbs `1..5` of `a`, adding `a.0[0]` to limb 0.
///
/// Precondition: every limb of `a` and every entry of `mat` must be `< P`
/// (so each 4-product-plus-limb sum stays `<= 4 * (P - 1)^2 + (P - 1) < 2^64`).
#[inline(always)]
pub const fn frob_apply(a: Quintic, mat: &[[u64; 5]; 4]) -> Quintic {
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

/// Itoh-Tsujii multiplicative inversion in `F = KoalaBear[X] / (X^5 + X^2 - 1)`.
///
/// Computes `adj = x^(P + P^2 + P^3 + P^4)` sequentially using [`FROB1`] and
/// [`FROB2`], extracts the base-field norm `N(x) = (x * adj)_0 = c0 + c5 - c8`,
/// and inverts `N(x)` with `KoalaBear::try_inv` (fixed 37-op addition chain;
/// the only data-dependent branch is the zero test on `N(x)`).
#[must_use = "returns None when the input is zero"]
#[inline(never)]
pub fn inv_f(x: Quintic) -> Option<Quintic> {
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
    let c8 = (x.0[4] as u64).wrapping_mul(adj.0[4] as u64) % P_U64;
    let norm = KoalaBear(red1(
        (x.0[0] as u64)
            .wrapping_mul(adj.0[0] as u64)
            .wrapping_add(c5)
            .wrapping_add(P_U64)
            .wrapping_sub(c8),
    ));
    let n_inv = match norm.try_inv() {
        Some(v) => v,
        None => return None,
    };
    Some(adj.mul_base(n_inv))
}

// --- 256-bit uniform and nonzero samplers ---

/// Divide an 8-limb little-endian `u32` integer by `P_U64` in place, returning the remainder `< P`.
///
/// At every step `rem < P < 2^31`, so `(rem << 32) + u[k] < P * 2^32 < 2^63 < 2^64`
/// and the quotient `(cur / P_U64) < 2^32` fits in `u32`.
#[inline(always)]
fn div_mod_p_limbs(u: &mut [u32; 8]) -> u32 {
    let mut rem = 0u64;
    let mut k = 8usize;
    while k > 0 {
        k = k.wrapping_sub(1);
        let cur = (rem << 32u32).wrapping_add(u[k] as u64);
        u[k] = (cur / P_U64) as u32;
        rem = cur % P_U64;
    }
    rem as u32
}

/// Decode 32 little-endian bytes into eight `u32` limbs.
#[inline(always)]
fn block_to_u32_limbs(block: &[u8; 32]) -> [u32; 8] {
    [
        u32::from_le_bytes([block[0], block[1], block[2], block[3]]),
        u32::from_le_bytes([block[4], block[5], block[6], block[7]]),
        u32::from_le_bytes([block[8], block[9], block[10], block[11]]),
        u32::from_le_bytes([block[12], block[13], block[14], block[15]]),
        u32::from_le_bytes([block[16], block[17], block[18], block[19]]),
        u32::from_le_bytes([block[20], block[21], block[22], block[23]]),
        u32::from_le_bytes([block[24], block[25], block[26], block[27]]),
        u32::from_le_bytes([block[28], block[29], block[30], block[31]]),
    ]
}

/// Sample five base-`P` digits from a 256-bit block: `rank(block) mod P^5`.
#[inline(always)]
pub fn ordinary_sample_f(block: &[u8; 32]) -> Quintic {
    let mut u = block_to_u32_limbs(block);
    let d0 = div_mod_p_limbs(&mut u);
    let d1 = div_mod_p_limbs(&mut u);
    let d2 = div_mod_p_limbs(&mut u);
    let d3 = div_mod_p_limbs(&mut u);
    let d4 = div_mod_p_limbs(&mut u);
    Quintic([d0, d1, d2, d3, d4])
}

/// Sample a nonzero element of `F`: `(rank(block) mod (P^5 - 1)) + 1`.
///
/// Writes `rank = lo + hi * P^5` where `lo < P^5` and `hi <= 275 * P^3 < P^5 - 1`,
/// then computes `lo + hi + 1` in base `P` with one end-around carry out of digit 4.
#[inline(never)]
pub fn gamma_sample_f(block: &[u8; 32]) -> Quintic {
    let mut u = block_to_u32_limbs(block);
    let d0 = div_mod_p_limbs(&mut u) as u64;
    let d1 = div_mod_p_limbs(&mut u) as u64;
    let d2 = div_mod_p_limbs(&mut u) as u64;
    let d3 = div_mod_p_limbs(&mut u) as u64;
    let d4 = div_mod_p_limbs(&mut u) as u64;
    let d5 = div_mod_p_limbs(&mut u) as u64;
    let d6 = div_mod_p_limbs(&mut u) as u64;
    let d7 = div_mod_p_limbs(&mut u) as u64;
    let d8 = u[0] as u64; // < 2^256 / P^8 < 275 < P

    let lo = [d0, d1, d2, d3, d4];
    let hi = [d5, d6, d7, d8, 0];
    let mut out = [0u32; 5];
    let mut c = 1u64;
    let mut i = 0usize;
    while i < 5 {
        let s = lo[i].wrapping_add(hi[i]).wrapping_add(c);
        if s >= 2u64.wrapping_mul(P_U64) {
            out[i] = s.wrapping_sub(2u64.wrapping_mul(P_U64)) as u32;
            c = 2;
        } else if s >= P_U64 {
            out[i] = s.wrapping_sub(P_U64) as u32;
            c = 1;
        } else {
            out[i] = s as u32;
            c = 0;
        }
        i = i.wrapping_add(1);
    }
    if c > 0 {
        let mut i = 0usize;
        while i < 5 && c > 0 {
            let s = (out[i] as u64).wrapping_add(c);
            if s >= P_U64 {
                out[i] = s.wrapping_sub(P_U64) as u32;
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
