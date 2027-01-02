//! Tuned delayed-reduction arithmetic for `F = BabyBear[X] / (X^5 - 2)`,
//! matching Plonky3 0.8.0's `BinomialExtensionField<BabyBear, 5>`.
//!
//! Includes 9-reduction 15-multiplication squaring, delayed-reduction helpers
//! (`fold_u64`, `red1`, `red_u64`, `mul_raw`, `mul_lazy`, `mul_double`),
//! `Prepared` multipliers, `DenseDot` / `ScalarDot` accumulators, diagonal
//! Frobenius maps (`X^P = DTH_ROOT * X`), Itoh-Tsujii inversion with a fixed
//! base-field chain, batch inversion, polynomial evaluation, and 32-byte
//! samplers.
//!
//! # Overflow bounds (`P = 15 * 2^27 + 1 = 2_013_265_921`)
//!
//! `(P - 1)^2 = 4_053_239_664_633_446_400`, so
//! `4 * (P - 1)^2 = 16_212_958_658_533_785_600 < u64::MAX` with headroom
//! `u64::MAX - 4 * (P - 1)^2 = 2_233_785_415_175_766_015 > 1.1 * 10^9 * P`.
//! Five products exceed `u64::MAX`, so every inner convolution reduces after
//! at most four products.
#![allow(clippy::should_implement_trait)]

use super::BabyBear;

// --- Delayed-reduction constants and scalar reducers ---

/// The BabyBear prime `P = 15 * 2^27 + 1 = 2_013_265_921` as `u64`.
pub const P_U64: u64 = 2_013_265_921;

/// The BabyBear prime `P = 15 * 2^27 + 1 = 2_013_265_921` as `u32`.
pub const P_U32: u32 = 2_013_265_921;

/// Non-residue `W = 2` for `BabyBear[X] / (X^5 - 2)` (matching Plonky3 0.8.0).
pub const W_U64: u64 = 2;

/// Fifth-root Frobenius factor `2^((P - 1) / 5) mod P = 815_036_133` (`X^P = DTH_ROOT * X`).
pub const DTH_ROOT: u64 = 815_036_133;

/// `DTH_ROOT^2 mod P`.
const DTH_ROOT_2: u64 = 609_564_788;
/// `DTH_ROOT^3 mod P`.
const DTH_ROOT_3: u64 = 1_956_349_769;
/// `DTH_ROOT^4 mod P`.
const DTH_ROOT_4: u64 = 645_581_151;

/// Remainder reduction modulo `P = 2_013_265_921` returning `u64` (`mod64` on sBPF v3).
#[inline(always)]
pub const fn fold_u64(x: u64) -> u64 {
    x % P_U64
}

/// Remainder reduction modulo `P = 2_013_265_921` returning a canonical `u32` (`mod64` on sBPF v3).
#[inline(always)]
pub const fn red1(x: u64) -> u32 {
    (x % P_U64) as u32
}

/// Remainder reduction modulo `P = 2_013_265_921` returning a canonical `u32` (`mod64` on sBPF v3).
#[inline(always)]
pub const fn red_u64(x: u64) -> u32 {
    (x % P_U64) as u32
}

/// Element of the degree-5 extension `F = BabyBear[X] / (X^5 - 2)` in canonical limbs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Quintic(pub(crate) [u32; 5]);

impl Quintic {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self([0; 5]);
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);
    /// Extension generator `X` satisfying `X^5 = 2`.
    pub const X: Self = Self([0, 1, 0, 0, 0]);

    /// Embed a `BabyBear` element into `Quintic`.
    #[inline(always)]
    pub const fn from_base(v: BabyBear) -> Self {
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

    /// Multiply each limb by a base-field `BabyBear` scalar.
    #[inline(always)]
    pub const fn mul_base(self, rhs: BabyBear) -> Self {
        let s = rhs.0 as u64;
        Self([
            red1((self.0[0] as u64).wrapping_mul(s)),
            red1((self.0[1] as u64).wrapping_mul(s)),
            red1((self.0[2] as u64).wrapping_mul(s)),
            red1((self.0[3] as u64).wrapping_mul(s)),
            red1((self.0[4] as u64).wrapping_mul(s)),
        ])
    }

    /// Add a canonical `BabyBear` residue `c < P` to the degree-0 limb.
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

    /// Unreduced product modulo `X^5 - 2`, folding each inner convolution sum
    /// modulo `P` before combining limbs.
    ///
    /// Precondition: every limb of `self` and `rhs` must be canonical (`< P`).
    ///
    /// Result bound: returns five unreduced `u64` limbs congruent modulo `P` to
    /// `self * rhs`, with `r[0..=3] <= 3 * (P - 1) < 3 * P` and `r[4] <= P - 1 < P`.
    /// Up to 4,096 results stay below `12,288 * P < 2^45 << 2^64`.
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
        let r0 = fold_u64(a0.wrapping_mul(b0)).wrapping_add(c5 << 1u32);

        let c6 = fold_u64(
            a2.wrapping_mul(b4)
                .wrapping_add(a3.wrapping_mul(b3))
                .wrapping_add(a4.wrapping_mul(b2)),
        );
        let r1 = fold_u64(a0.wrapping_mul(b1).wrapping_add(a1.wrapping_mul(b0)))
            .wrapping_add(c6 << 1u32);

        let c7 = fold_u64(a3.wrapping_mul(b4).wrapping_add(a4.wrapping_mul(b3)));
        let r2 = fold_u64(
            a0.wrapping_mul(b2)
                .wrapping_add(a1.wrapping_mul(b1))
                .wrapping_add(a2.wrapping_mul(b0)),
        )
        .wrapping_add(c7 << 1u32);

        let c8 = fold_u64(a4.wrapping_mul(b4));
        let r3 = fold_u64(
            a0.wrapping_mul(b3)
                .wrapping_add(a1.wrapping_mul(b2))
                .wrapping_add(a2.wrapping_mul(b1))
                .wrapping_add(a3.wrapping_mul(b0)),
        )
        .wrapping_add(c8 << 1u32);

        let r4 = fold_u64(
            fold_u64(
                a0.wrapping_mul(b4)
                    .wrapping_add(a1.wrapping_mul(b3))
                    .wrapping_add(a2.wrapping_mul(b2))
                    .wrapping_add(a3.wrapping_mul(b1)),
            )
            .wrapping_add(a4.wrapping_mul(b0)),
        );
        [r0, r1, r2, r3, r4]
    }

    /// Lazy product modulo `X^5 - 2`, reducing only `c5..c8` and the
    /// four-product prefix of limb 4 (5 `mod64` reductions total).
    ///
    /// Precondition: every limb of `self` and `rhs` must be canonical (`< P`).
    ///
    /// Result bound: returns five unreduced `u64` limbs congruent modulo `P` to
    /// `self * rhs`, with:
    /// - `r[0] <= (P - 1)^2 + 2 * (P - 1)`
    /// - `r[1] <= 2 * (P - 1)^2 + 2 * (P - 1)`
    /// - `r[2] <= 3 * (P - 1)^2 + 2 * (P - 1)`
    /// - `r[3] <= 4 * (P - 1)^2 + 2 * (P - 1) = 16_212_958_662_560_317_440`
    /// - `r[4] <= (P - 1)^2 + (P - 1)`
    ///
    /// Every limb leaves more than `10^9 * P` of headroom below `u64::MAX`.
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
        let r0 = a0.wrapping_mul(b0).wrapping_add(c5 << 1u32);

        let c6 = a2
            .wrapping_mul(b4)
            .wrapping_add(a3.wrapping_mul(b3))
            .wrapping_add(a4.wrapping_mul(b2))
            % P_U64;
        let r1 = a0
            .wrapping_mul(b1)
            .wrapping_add(a1.wrapping_mul(b0))
            .wrapping_add(c6 << 1u32);

        let c7 = a3.wrapping_mul(b4).wrapping_add(a4.wrapping_mul(b3)) % P_U64;
        let r2 = a0
            .wrapping_mul(b2)
            .wrapping_add(a1.wrapping_mul(b1))
            .wrapping_add(a2.wrapping_mul(b0))
            .wrapping_add(c7 << 1u32);

        let c8 = a4.wrapping_mul(b4) % P_U64;
        let r3 = a0
            .wrapping_mul(b3)
            .wrapping_add(a1.wrapping_mul(b2))
            .wrapping_add(a2.wrapping_mul(b1))
            .wrapping_add(a3.wrapping_mul(b0))
            .wrapping_add(c8 << 1u32);

        let r4 = (a0
            .wrapping_mul(b4)
            .wrapping_add(a1.wrapping_mul(b3))
            .wrapping_add(a2.wrapping_mul(b2))
            .wrapping_add(a3.wrapping_mul(b1))
            % P_U64)
            .wrapping_add(a4.wrapping_mul(b0));
        [r0, r1, r2, r3, r4]
    }

    /// Computes `2 * (self * rhs)` modulo `X^5 - 2` in 12 `mod64` reductions.
    ///
    /// Bounds before doubling: `s0 <= (P - 1)^2 + 2(P - 1)`, `s1 <= 2(P - 1)^2 + 2(P - 1)`,
    /// `s2 <= 3(P - 1)`, `s3 <= 3(P - 1)`, `s4 <= (P - 1)^2 + (P - 1)`, so `2 * s_k < 2^64`
    /// for all `k` (worst case `2 * s1 <= 4(P - 1)^2 + 4(P - 1) = 16_212_958_666_586_849_280`).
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
        let s0 = a0.wrapping_mul(b0).wrapping_add(c5 << 1u32);

        let c6 = a2
            .wrapping_mul(b4)
            .wrapping_add(a3.wrapping_mul(b3))
            .wrapping_add(a4.wrapping_mul(b2))
            % P_U64;
        let s1 = a0
            .wrapping_mul(b1)
            .wrapping_add(a1.wrapping_mul(b0))
            .wrapping_add(c6 << 1u32);

        let c7 = a3.wrapping_mul(b4).wrapping_add(a4.wrapping_mul(b3)) % P_U64;
        let s2 = (a0
            .wrapping_mul(b2)
            .wrapping_add(a1.wrapping_mul(b1))
            .wrapping_add(a2.wrapping_mul(b0))
            % P_U64)
            .wrapping_add(c7 << 1u32);

        let c8 = a4.wrapping_mul(b4) % P_U64;
        let s3 = (a0
            .wrapping_mul(b3)
            .wrapping_add(a1.wrapping_mul(b2))
            .wrapping_add(a2.wrapping_mul(b1))
            .wrapping_add(a3.wrapping_mul(b0))
            % P_U64)
            .wrapping_add(c8 << 1u32);

        let s4 = (a0
            .wrapping_mul(b4)
            .wrapping_add(a1.wrapping_mul(b3))
            .wrapping_add(a2.wrapping_mul(b2))
            .wrapping_add(a3.wrapping_mul(b1))
            % P_U64)
            .wrapping_add(a4.wrapping_mul(b0));

        Self([
            red1(s0.wrapping_add(s0)),
            red1(s1.wrapping_add(s1)),
            red1(s2.wrapping_add(s2)),
            red1(s3.wrapping_add(s3)),
            red1(s4.wrapping_add(s4)),
        ])
    }

    /// Extension-field multiplication modulo `X^5 - 2` (25 muls, 10 `mod64`s).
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

    /// Dedicated 15-multiplication, 9-reduction squaring modulo `X^5 - 2`.
    ///
    /// Pre-reduces `2*a3`, `2*a4`, `4*a3`, `4*a4` modulo `P` (4 `mod64`s) so
    /// every output limb accumulates at most `4 * (P - 1)^2 < 2^64` before a
    /// single final `mod64` (5 `mod64`s).
    #[inline(always)]
    pub const fn square(self) -> Self {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let a4 = self.0[4] as u64;

        let d3_2 = (a3 << 1u32) % P_U64;
        let d4_2 = (a4 << 1u32) % P_U64;
        let d3_4 = (a3 << 2u32) % P_U64;
        let d4_4 = (a4 << 2u32) % P_U64;

        let r0 = red1(
            a0.wrapping_mul(a0)
                .wrapping_add(a1.wrapping_mul(d4_4))
                .wrapping_add(a2.wrapping_mul(d3_4)),
        );
        let t1 = a0.wrapping_mul(a1);
        let r1 = red1(
            t1.wrapping_add(t1)
                .wrapping_add(a2.wrapping_mul(d4_4))
                .wrapping_add(a3.wrapping_mul(d3_2)),
        );
        let t2 = a0.wrapping_mul(a2);
        let r2 = red1(
            t2.wrapping_add(t2)
                .wrapping_add(a1.wrapping_mul(a1))
                .wrapping_add(a3.wrapping_mul(d4_4)),
        );
        let t3 = a1.wrapping_mul(a2);
        let r3 = red1(
            a0.wrapping_mul(d3_2)
                .wrapping_add(t3.wrapping_add(t3))
                .wrapping_add(a4.wrapping_mul(d4_2)),
        );
        let r4 = red1(
            a0.wrapping_mul(d4_2)
                .wrapping_add(a1.wrapping_mul(d3_2))
                .wrapping_add(a2.wrapping_mul(a2)),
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

    /// Apply the Frobenius endomorphism `x -> x^P` using the diagonal action
    /// `X^P = DTH_ROOT * X` (4 muls, 4 `mod64`s).
    #[inline(always)]
    pub const fn frobenius(self) -> Self {
        Self([
            self.0[0],
            red1((self.0[1] as u64).wrapping_mul(DTH_ROOT)),
            red1((self.0[2] as u64).wrapping_mul(DTH_ROOT_2)),
            red1((self.0[3] as u64).wrapping_mul(DTH_ROOT_3)),
            red1((self.0[4] as u64).wrapping_mul(DTH_ROOT_4)),
        ])
    }

    /// Apply the squared Frobenius endomorphism `x -> x^(P^2)` (4 muls, 4 `mod64`s).
    #[inline(always)]
    pub const fn frobenius2(self) -> Self {
        Self([
            self.0[0],
            red1((self.0[1] as u64).wrapping_mul(DTH_ROOT_2)),
            red1((self.0[2] as u64).wrapping_mul(DTH_ROOT_4)),
            red1((self.0[3] as u64).wrapping_mul(DTH_ROOT)),
            red1((self.0[4] as u64).wrapping_mul(DTH_ROOT_3)),
        ])
    }

    /// Multiplicative inverse in `Quintic`, or `None` for zero.
    #[must_use = "returns None when the input is zero"]
    #[inline(always)]
    pub fn try_inv(self) -> Option<Self> {
        inv_f(self)
    }

    /// Inner product of a `Quintic` slice with a `BabyBear` slice over their
    /// common length, reducing once per four products per limb
    /// (`4 * (P - 1)^2 + (P - 1) < 2^64`).
    pub fn dot_base(a: &[Self], b: &[BabyBear]) -> Self {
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
    /// final reduction modulo `X^5 - 2`.
    pub fn dot_product(a: &[Self], b: &[Self]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let a_eq = &a[..n];
        let b_eq = &b[..n];

        // Pass 1: d0 (1 prod/term), d1 (2 prods/term), d7 (2 prods/term), d8 (1 prod/term).
        // Unrolled by 2: at most 4 products + residue per reduction.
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

        // Pass 2: d2 (3 prods), d3 (4 prods), d6 (3 prods).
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

        // Pass 3: d4 (4 + 1 prods), d5 (4 prods).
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

        // Single final reduction mod X^5 - 2.
        Self([
            red1(d0.wrapping_add(d5 << 1u32)),
            red1(d1.wrapping_add(d6 << 1u32)),
            red1(d2.wrapping_add(d7 << 1u32)),
            red1(d3.wrapping_add(d8 << 1u32)),
            d4 as u32,
        ])
    }

    /// Invert every element of `vals` in place with one base-field inversion
    /// and caller-provided `scratch` (length at least `vals.len()`).
    ///
    /// Each entry is replaced by its adjoint `x^(P + P^2 + P^3 + P^4)`, the
    /// base-field norms `x * adjoint` go through Montgomery's trick, and each
    /// adjoint is scaled by the inverse of its norm; `scratch[i]` holds the
    /// prefix product and the norm of entry `i`.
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
        // `vals` is overwritten below, so zero entries are rejected first.
        let mut nonzero = true;
        let mut i = 0usize;
        while i < n {
            let v = vals[i].0;
            if v[0] | v[1] | v[2] | v[3] | v[4] == 0 {
                nonzero = false;
            }
            i = i.wrapping_add(1);
        }
        if !nonzero {
            return false;
        }
        let mut acc = 1u64;
        let mut i = 0usize;
        while i < n {
            let (adj, norm) = adj_norm(vals[i]);
            scratch[i] = Self([acc as u32, norm, 0, 0, 0]);
            vals[i] = adj;
            acc = acc.wrapping_mul(norm as u64) % P_U64;
            i = i.wrapping_add(1);
        }
        let mut inv = match BabyBear(acc as u32).try_inv() {
            Some(v) => v.0 as u64,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            let s = (scratch[j].0[0] as u64).wrapping_mul(inv) % P_U64;
            inv = inv.wrapping_mul(scratch[j].0[1] as u64) % P_U64;
            vals[j] = vals[j].mul_base(BabyBear(s as u32));
        }
        true
    }

    /// Invert every element of `xs` into `out` with one base-field inversion
    /// per 64 entries and no caller-provided scratch buffer.
    ///
    /// `out` receives the adjoints `x^(P + P^2 + P^3 + P^4)`; the prefix
    /// products and base-field norms of one 64-entry chunk are held in 512
    /// bytes of stack while Montgomery's trick runs on the norms.
    ///
    /// Requires `out.len() == xs.len()`. Returns `false` if `out.len() != xs.len()`
    /// or if any entry of `xs` is zero; on `false`, `xs` is unchanged and the
    /// contents of `out` are unspecified. Writes the inverses into `out` and
    /// leaves `xs` unchanged on `true`. For the in-place form that overwrites
    /// its first argument, use [`Quintic::batch_inv`].
    ///
    /// ```
    /// use solmath_fields::BabyBearExt5;
    /// let xs = [
    ///     BabyBearExt5::from_limbs([1, 2, 3, 4, 5]).unwrap(),
    ///     BabyBearExt5::from_limbs([7, 0, 1, 2, 3]).unwrap(),
    /// ];
    /// let mut out = [BabyBearExt5::ZERO; 2];
    /// assert!(BabyBearExt5::batch_inv_into(&xs, &mut out));
    /// assert_eq!(xs[0].mul(out[0]), BabyBearExt5::ONE);
    /// assert_eq!(xs[1].mul(out[1]), BabyBearExt5::ONE);
    /// ```
    #[must_use = "returns false if xs contains zero or out.len() != xs.len()"]
    pub fn batch_inv_into(xs: &[Self], out: &mut [Self]) -> bool {
        let n = xs.len();
        if out.len() != n {
            return false;
        }
        let mut pre = [0u32; BATCH_CHUNK];
        let mut nrm = [0u32; BATCH_CHUNK];
        let mut base = 0usize;
        while base < n {
            let rem = n.wrapping_sub(base);
            let c = if rem < BATCH_CHUNK { rem } else { BATCH_CHUNK };
            if !batch_inv_chunk(xs, out, base, c, &mut pre, &mut nrm) {
                return false;
            }
            base = base.wrapping_add(c);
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
/// `F = BabyBear[X] / (X^5 - 2)`.
#[derive(Clone, Copy)]
pub struct Prepared {
    /// Underlying `Quintic` element.
    pub(crate) value: Quintic,
    m1: u32,
    m2: u32,
    m3: u32,
    m4: u32,
}

impl Prepared {
    /// Precompute `2 * b_k mod P` for `k = 1..=4` for repeated multiplication.
    #[inline(always)]
    pub const fn new(value: Quintic) -> Self {
        let [_, b1, b2, b3, b4] = value.0;
        let m1 = red1((b1 as u64) << 1u32);
        let m2 = red1((b2 as u64) << 1u32);
        let m3 = red1((b3 as u64) << 1u32);
        let m4 = red1((b4 as u64) << 1u32);
        Self {
            value,
            m1,
            m2,
            m3,
            m4,
        }
    }

    /// Return the underlying `Quintic` element.
    #[inline(always)]
    pub const fn value(&self) -> Quintic {
        self.value
    }

    /// Compute `self.value * x + add` using precomputed multiples.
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
                .wrapping_add(a1.wrapping_mul(self.m4 as u64))
                .wrapping_add(a2.wrapping_mul(self.m3 as u64))
                .wrapping_add(a3.wrapping_mul(self.m2 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.m1 as u64))
                .wrapping_add(add.0[0] as u64),
        );
        let r1 = red1(
            (a0.wrapping_mul(b1 as u64)
                .wrapping_add(a1.wrapping_mul(b0 as u64))
                .wrapping_add(a2.wrapping_mul(self.m4 as u64))
                .wrapping_add(a3.wrapping_mul(self.m3 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.m2 as u64))
                .wrapping_add(add.0[1] as u64),
        );
        let r2 = red1(
            (a0.wrapping_mul(b2 as u64)
                .wrapping_add(a1.wrapping_mul(b1 as u64))
                .wrapping_add(a2.wrapping_mul(b0 as u64))
                .wrapping_add(a3.wrapping_mul(self.m4 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.m3 as u64))
                .wrapping_add(add.0[2] as u64),
        );
        let r3 = red1(
            (a0.wrapping_mul(b3 as u64)
                .wrapping_add(a1.wrapping_mul(b2 as u64))
                .wrapping_add(a2.wrapping_mul(b1 as u64))
                .wrapping_add(a3.wrapping_mul(b0 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.m4 as u64))
                .wrapping_add(add.0[3] as u64),
        );
        let r4 = red1(
            (a0.wrapping_mul(b4 as u64)
                .wrapping_add(a1.wrapping_mul(b3 as u64))
                .wrapping_add(a2.wrapping_mul(b2 as u64))
                .wrapping_add(a3.wrapping_mul(b1 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(b0 as u64))
                .wrapping_add(add.0[4] as u64),
        );
        Quintic([r0, r1, r2, r3, r4])
    }

    /// Compute `self.value * x` using precomputed multiples.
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
                .wrapping_add(a1.wrapping_mul(self.m4 as u64))
                .wrapping_add(a2.wrapping_mul(self.m3 as u64))
                .wrapping_add(a3.wrapping_mul(self.m2 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.m1 as u64)),
        );
        let r1 = red1(
            (a0.wrapping_mul(b1 as u64)
                .wrapping_add(a1.wrapping_mul(b0 as u64))
                .wrapping_add(a2.wrapping_mul(self.m4 as u64))
                .wrapping_add(a3.wrapping_mul(self.m3 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.m2 as u64)),
        );
        let r2 = red1(
            (a0.wrapping_mul(b2 as u64)
                .wrapping_add(a1.wrapping_mul(b1 as u64))
                .wrapping_add(a2.wrapping_mul(b0 as u64))
                .wrapping_add(a3.wrapping_mul(self.m4 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.m3 as u64)),
        );
        let r3 = red1(
            (a0.wrapping_mul(b3 as u64)
                .wrapping_add(a1.wrapping_mul(b2 as u64))
                .wrapping_add(a2.wrapping_mul(b1 as u64))
                .wrapping_add(a3.wrapping_mul(b0 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(self.m4 as u64)),
        );
        let r4 = red1(
            (a0.wrapping_mul(b4 as u64)
                .wrapping_add(a1.wrapping_mul(b3 as u64))
                .wrapping_add(a2.wrapping_mul(b2 as u64))
                .wrapping_add(a3.wrapping_mul(b1 as u64))
                % P_U64)
                .wrapping_add(a4.wrapping_mul(b0 as u64)),
        );
        Quintic([r0, r1, r2, r3, r4])
    }
}

/// Compute `x[0] + x[1]*X + x[2]*X^2 + x[3]*X^3` in `F`.
///
/// This map is injective on base-field inputs (each `x[k]` of the form
/// `Quintic::from_base(_)`) because `{1, X, X^2, X^3}` is linearly independent
/// over `BabyBear`; it is not injective on arbitrary `Quintic` elements.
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
    Quintic([
        red1((x0[0] as u64).wrapping_add(t0 << 1u32)),
        red1(
            (x0[1] as u64)
                .wrapping_add(x1[0] as u64)
                .wrapping_add(t1 << 1u32),
        ),
        red1(
            (x0[2] as u64)
                .wrapping_add(x1[1] as u64)
                .wrapping_add(x2[0] as u64)
                .wrapping_add(t2 << 1u32),
        ),
        red1(
            (x0[3] as u64)
                .wrapping_add(x1[2] as u64)
                .wrapping_add(x2[1] as u64)
                .wrapping_add(x3[0] as u64),
        ),
        red1(
            (x0[4] as u64)
                .wrapping_add(x1[3] as u64)
                .wrapping_add(x2[2] as u64)
                .wrapping_add(x3[1] as u64),
        ),
    ])
}

/// Delayed-reduction dense dot product in `F`.
///
/// Each raw product limb is at most `3 * (P - 1) = 6_039_797_760`, so up to
/// `3_054_198_966` calls to [`DenseDot::push`] keep every `u64` accumulator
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
    /// Correct for up to `3_054_198_966` calls to `push` on one accumulator;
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
    /// Create a zero-initialised `Quintic`-by-`BabyBear` inner-product accumulator.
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
    pub fn push(&mut self, x: Quintic, y: BabyBear) {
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
pub fn base_dot(x: &[Quintic], w: &[BabyBear]) -> Quintic {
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

/// Precomputed Frobenius matrix for `x -> x^P` in `F = BabyBear[X] / (X^5 - 2)`.
/// Row `k` holds the five canonical limbs of `X^((k + 1) * P)` for `k = 0..=3`.
pub const FROB1: [[u64; 5]; 4] = [
    [0, DTH_ROOT, 0, 0, 0],
    [0, 0, DTH_ROOT_2, 0, 0],
    [0, 0, 0, DTH_ROOT_3, 0],
    [0, 0, 0, 0, DTH_ROOT_4],
];

/// Precomputed Frobenius matrix for `x -> x^(P^2)` in `F = BabyBear[X] / (X^5 - 2)`.
/// Row `k` holds the five canonical limbs of `X^((k + 1) * P^2)` for `k = 0..=3`.
pub const FROB2: [[u64; 5]; 4] = [
    [0, DTH_ROOT_2, 0, 0, 0],
    [0, 0, DTH_ROOT_4, 0, 0],
    [0, 0, 0, DTH_ROOT, 0],
    [0, 0, 0, 0, DTH_ROOT_3],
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

/// Itoh-Tsujii multiplicative inversion in `F = BabyBear[X] / (X^5 - 2)`.
///
/// Uses the diagonal Frobenius maps (`frobenius` and `frobenius2`) to compute
/// `adj = x^(P + P^2 + P^3 + P^4)` in 2 quintic multiplications and 12 base
/// multiplications, extracts the base-field norm `N(x) = (x * adj)_0`, and
/// inverts `N(x)` with `BabyBear::try_inv` (fixed 37-op addition chain; the
/// only data-dependent branch is the zero test on `N(x)`).
#[must_use = "returns None when the input is zero"]
#[inline(never)]
pub fn inv_f(x: Quintic) -> Option<Quintic> {
    let (adj, norm) = adj_norm(x);
    let n_inv = match BabyBear(norm).try_inv() {
        Some(v) => v,
        None => return None,
    };
    Some(adj.mul_base(n_inv))
}

/// Itoh-Tsujii adjoint `adj = x^(P + P^2 + P^3 + P^4)` and base-field norm
/// `N(x) = x * adj`, both canonical, for a canonical `x`.
///
/// `N(x)` is zero exactly when `x` is zero, and `x^-1 = adj * N(x)^-1`.
#[inline(always)]
pub(crate) const fn adj_norm(x: Quintic) -> (Quintic, u32) {
    let t1 = x.frobenius();
    let a = x.mul(t1);
    let b = a.frobenius();
    let c = b.frobenius2();
    let adj = b.mul(c);
    let c5 = (x.0[1] as u64)
        .wrapping_mul(adj.0[4] as u64)
        .wrapping_add((x.0[2] as u64).wrapping_mul(adj.0[3] as u64))
        .wrapping_add((x.0[3] as u64).wrapping_mul(adj.0[2] as u64))
        .wrapping_add((x.0[4] as u64).wrapping_mul(adj.0[1] as u64))
        % P_U64;
    let norm = red1(
        (x.0[0] as u64)
            .wrapping_mul(adj.0[0] as u64)
            .wrapping_add(c5 << 1u32),
    );
    (adj, norm)
}

/// Elements handled per base-field inversion by [`Quintic::batch_inv_into`].
const BATCH_CHUNK: usize = 64;

/// Invert `xs[base..base + c]` into `out[base..base + c]` (`c <= BATCH_CHUNK`)
/// with one base-field inversion, holding the prefix products and norms of
/// the chunk in `pre` and `nrm`. Returns `false` if an entry is zero.
#[inline(always)]
fn batch_inv_chunk(
    xs: &[Quintic],
    out: &mut [Quintic],
    base: usize,
    c: usize,
    pre: &mut [u32; BATCH_CHUNK],
    nrm: &mut [u32; BATCH_CHUNK],
) -> bool {
    let mut acc = 1u64;
    let mut i = 0usize;
    while i < c {
        let k = base.wrapping_add(i);
        let (adj, norm) = adj_norm(xs[k]);
        out[k] = adj;
        pre[i] = acc as u32;
        nrm[i] = norm;
        acc = acc.wrapping_mul(norm as u64) % P_U64;
        i = i.wrapping_add(1);
    }
    let mut inv = match BabyBear(acc as u32).try_inv() {
        Some(v) => v.0 as u64,
        None => return false,
    };
    let mut j = c;
    while j > 0 {
        j = j.wrapping_sub(1);
        let k = base.wrapping_add(j);
        let s = (pre[j] as u64).wrapping_mul(inv) % P_U64;
        inv = inv.wrapping_mul(nrm[j] as u64) % P_U64;
        out[k] = out[k].mul_base(BabyBear(s as u32));
    }
    true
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
/// Writes `rank = lo + hi * P^5` where `lo < P^5` and `hi <= 435 * P^3 < P^5 - 1`,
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
    let d8 = u[0] as u64; // < 2^256 / P^8 < 435 < P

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
