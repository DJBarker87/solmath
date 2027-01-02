//! Quadratic extension G = F[Y] / (Y^2 + 1) over F = M31[X] / (X^5 - X - 6).
//!
//! Because p = 2^31 - 1 == 3 (mod 4) and [F : M31] = 5 is odd, (p^5 - 1)/2 is odd,
//! so (-1)^((p^5 - 1)/2) = -1 in F and Y^2 + 1 is irreducible over F.
//! Thus |G| = p^10 ~ 2^310.000000 and Karatsuba multiplication uses 3 F::mul_raw with
//! zero constant multiplications for Y^2 = -1.
#![allow(clippy::should_implement_trait)]

use super::quintic::{gamma_sample_f, inv_f, ordinary_sample_f, red1, DenseDot, Quintic as F, P_U64};
use super::M31;

/// Element of the degree-10 extension `G = F[Y]/(Y^2 + 1)` over `F = Quintic`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Decic {
    /// Constant (`1`) coordinate in `Quintic`.
    pub(crate) lo: F,
    /// Imaginary (`Y`) coordinate in `Quintic`.
    pub(crate) hi: F,
}

impl Decic {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self { lo: F::ZERO, hi: F::ZERO };
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self { lo: F::ONE, hi: F::ZERO };
    /// Quadratic generator `Y` satisfying `Y^2 = -1`.
    pub const Y: Self = Self { lo: F::ZERO, hi: F::ONE };

    /// Construct `lo + hi * Y`.
    #[inline(always)]
    pub const fn new(lo: F, hi: F) -> Self {
        Self { lo, hi }
    }

    /// Return the constant (`1`) coordinate in `Quintic`.
    #[inline(always)]
    pub const fn lo(self) -> F {
        self.lo
    }

    /// Return the imaginary (`Y`) coordinate in `Quintic`.
    #[inline(always)]
    pub const fn hi(self) -> F {
        self.hi
    }

    /// Embed a `Quintic` element into `Decic`.
    #[inline(always)]
    pub const fn from_f(lo: F) -> Self {
        Self { lo, hi: F::ZERO }
    }

    /// Embed an `M31` element into `Decic`.
    #[inline(always)]
    pub const fn from_m31(v: M31) -> Self {
        Self { lo: F::from_m31(v), hi: F::ZERO }
    }

    /// Decode 40 little-endian bytes (`lo` then `hi`), rejecting non-canonical limbs.
    #[must_use = "returns None on wrong length or non-canonical input"]
    #[inline(always)]
    pub fn from_le_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != 40 {
            return None;
        }
        let lo = F::from_le_bytes(&b[..20])?;
        let hi = F::from_le_bytes(&b[20..40])?;
        Some(Self { lo, hi })
    }

    /// Encode as 40 little-endian bytes (`lo` then `hi`).
    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 40] {
        let mut out = [0u8; 40];
        out[..20].copy_from_slice(&self.lo.to_le_bytes());
        out[20..40].copy_from_slice(&self.hi.to_le_bytes());
        out
    }

    /// Extension-field addition.
    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self { lo: self.lo.add(rhs.lo), hi: self.hi.add(rhs.hi) }
    }

    /// Add a `Quintic` element to the `lo` coordinate.
    #[inline(always)]
    pub fn add_f(self, rhs: F) -> Self {
        Self { lo: self.lo.add(rhs), hi: self.hi }
    }

    /// Extension-field subtraction.
    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self { lo: self.lo.sub(rhs.lo), hi: self.hi.sub(rhs.hi) }
    }

    /// Subtract a `Quintic` element from the `lo` coordinate.
    #[inline(always)]
    pub fn sub_f(self, rhs: F) -> Self {
        Self { lo: self.lo.sub(rhs), hi: self.hi }
    }

    /// Extension-field additive inverse.
    #[inline(always)]
    pub fn neg(self) -> Self {
        Self { lo: self.lo.neg(), hi: self.hi.neg() }
    }

    /// Compute `self + self`.
    #[inline(always)]
    pub fn double(self) -> Self {
        Self { lo: self.lo.double(), hi: self.hi.double() }
    }

    /// Multiply by a base-field `M31` scalar.
    #[inline(always)]
    pub fn mul_m31(self, rhs: M31) -> Self {
        Self { lo: self.lo.mul_m31(rhs), hi: self.hi.mul_m31(rhs) }
    }

    /// Mixed G x F multiplication: (lo + hi*Y) * f = (lo*f) + (hi*f)*Y (2 F::mul).
    #[inline(always)]
    pub fn mul_f(self, rhs: F) -> Self {
        Self { lo: self.lo.mul(rhs), hi: self.hi.mul(rhs) }
    }

    /// Mixed fused multiply-add: self * f + add (2 F::mul_add).
    #[inline(always)]
    pub fn mul_f_add(self, rhs: F, add: Self) -> Self {
        Self {
            lo: self.lo.mul_add(rhs, add.lo),
            hi: self.hi.mul_add(rhs, add.hi),
        }
    }

    /// Delayed-reduction Karatsuba multiplication in G = F[Y]/(Y^2 + 1).
    /// Reduces `p1 = self.hi * rhs.hi` to canonical `[u32; 5]` and keeps `p0` and `p2` lazy.
    /// Since `lo = p0 - p1 (mod P)`, we have `p0 + p1 = lo + 2*p1 (mod P)`, so `p0` dies
    /// before `p2` is computed.
    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let p1 = self.hi.mul(rhs.hi);
        let p0 = self.lo.mul_lazy(rhs.lo);
        let lo = F([
            red1(p0[0].wrapping_add(P_U64).wrapping_sub(p1.0[0] as u64)),
            red1(p0[1].wrapping_add(P_U64).wrapping_sub(p1.0[1] as u64)),
            red1(p0[2].wrapping_add(P_U64).wrapping_sub(p1.0[2] as u64)),
            red1(p0[3].wrapping_add(P_U64).wrapping_sub(p1.0[3] as u64)),
            red1(p0[4].wrapping_add(P_U64).wrapping_sub(p1.0[4] as u64)),
        ]);
        let sa = self.lo.add(self.hi);
        let sb = rhs.lo.add(rhs.hi);
        let p2 = sa.mul_lazy(sb);
        const OFF3: u64 = 3 * P_U64;
        let hi = F([
            red1(
                p2[0]
                    .wrapping_add(OFF3)
                    .wrapping_sub(lo.0[0] as u64)
                    .wrapping_sub((p1.0[0] as u64).wrapping_add(p1.0[0] as u64)),
            ),
            red1(
                p2[1]
                    .wrapping_add(OFF3)
                    .wrapping_sub(lo.0[1] as u64)
                    .wrapping_sub((p1.0[1] as u64).wrapping_add(p1.0[1] as u64)),
            ),
            red1(
                p2[2]
                    .wrapping_add(OFF3)
                    .wrapping_sub(lo.0[2] as u64)
                    .wrapping_sub((p1.0[2] as u64).wrapping_add(p1.0[2] as u64)),
            ),
            red1(
                p2[3]
                    .wrapping_add(OFF3)
                    .wrapping_sub(lo.0[3] as u64)
                    .wrapping_sub((p1.0[3] as u64).wrapping_add(p1.0[3] as u64)),
            ),
            red1(
                p2[4]
                    .wrapping_add(OFF3)
                    .wrapping_sub(lo.0[4] as u64)
                    .wrapping_sub((p1.0[4] as u64).wrapping_add(p1.0[4] as u64)),
            ),
        ]);
        Self { lo, hi }
    }

    /// Fused delayed-reduction Karatsuba multiply-add: self * rhs + add.
    #[inline(always)]
    pub fn mul_add(self, rhs: Self, add: Self) -> Self {
        let p1 = self.hi.mul(rhs.hi);
        let p0 = self.lo.mul_lazy(rhs.lo);
        let lo = F([
            red1(
                p0[0]
                    .wrapping_add(P_U64)
                    .wrapping_sub(p1.0[0] as u64)
                    .wrapping_add(add.lo.0[0] as u64),
            ),
            red1(
                p0[1]
                    .wrapping_add(P_U64)
                    .wrapping_sub(p1.0[1] as u64)
                    .wrapping_add(add.lo.0[1] as u64),
            ),
            red1(
                p0[2]
                    .wrapping_add(P_U64)
                    .wrapping_sub(p1.0[2] as u64)
                    .wrapping_add(add.lo.0[2] as u64),
            ),
            red1(
                p0[3]
                    .wrapping_add(P_U64)
                    .wrapping_sub(p1.0[3] as u64)
                    .wrapping_add(add.lo.0[3] as u64),
            ),
            red1(
                p0[4]
                    .wrapping_add(P_U64)
                    .wrapping_sub(p1.0[4] as u64)
                    .wrapping_add(add.lo.0[4] as u64),
            ),
        ]);
        let s0 = red1(
            (lo.0[0] as u64)
                .wrapping_add((p1.0[0] as u64) << 1u32)
                .wrapping_add(P_U64)
                .wrapping_sub(add.lo.0[0] as u64),
        ) as u64;
        let s1 = red1(
            (lo.0[1] as u64)
                .wrapping_add((p1.0[1] as u64) << 1u32)
                .wrapping_add(P_U64)
                .wrapping_sub(add.lo.0[1] as u64),
        ) as u64;
        let s2 = red1(
            (lo.0[2] as u64)
                .wrapping_add((p1.0[2] as u64) << 1u32)
                .wrapping_add(P_U64)
                .wrapping_sub(add.lo.0[2] as u64),
        ) as u64;
        let s3 = red1(
            (lo.0[3] as u64)
                .wrapping_add((p1.0[3] as u64) << 1u32)
                .wrapping_add(P_U64)
                .wrapping_sub(add.lo.0[3] as u64),
        ) as u64;
        let s4 = red1(
            (lo.0[4] as u64)
                .wrapping_add((p1.0[4] as u64) << 1u32)
                .wrapping_add(P_U64)
                .wrapping_sub(add.lo.0[4] as u64),
        ) as u64;
        let sa = self.lo.add(self.hi);
        let sb = rhs.lo.add(rhs.hi);
        let p2 = sa.mul_lazy(sb);
        let hi = F([
            red1(p2[0].wrapping_add(P_U64).wrapping_sub(s0).wrapping_add(add.hi.0[0] as u64)),
            red1(p2[1].wrapping_add(P_U64).wrapping_sub(s1).wrapping_add(add.hi.0[1] as u64)),
            red1(p2[2].wrapping_add(P_U64).wrapping_sub(s2).wrapping_add(add.hi.0[2] as u64)),
            red1(p2[3].wrapping_add(P_U64).wrapping_sub(s3).wrapping_add(add.hi.0[3] as u64)),
            red1(p2[4].wrapping_add(P_U64).wrapping_sub(s4).wrapping_add(add.hi.0[4] as u64)),
        ]);
        Self { lo, hi }
    }

    /// 2-multiplication squaring: (a + b*Y)^2 = (a - b)(a + b) + 2*a*b*Y.
    /// Uses single-P subtraction `(a + P - b) % P` to avoid `lddw 2*P` register pressure
    /// inside the squaring kernel, and 12-mod `mul_double` for `2*a*b`.
    #[inline(always)]
    pub fn square(self) -> Self {
        let diff = F([
            red1((self.lo.0[0] as u64).wrapping_add(P_U64).wrapping_sub(self.hi.0[0] as u64)),
            red1((self.lo.0[1] as u64).wrapping_add(P_U64).wrapping_sub(self.hi.0[1] as u64)),
            red1((self.lo.0[2] as u64).wrapping_add(P_U64).wrapping_sub(self.hi.0[2] as u64)),
            red1((self.lo.0[3] as u64).wrapping_add(P_U64).wrapping_sub(self.hi.0[3] as u64)),
            red1((self.lo.0[4] as u64).wrapping_add(P_U64).wrapping_sub(self.hi.0[4] as u64)),
        ]);
        let sum = F([
            red1((self.lo.0[0] as u64).wrapping_add(self.hi.0[0] as u64)),
            red1((self.lo.0[1] as u64).wrapping_add(self.hi.0[1] as u64)),
            red1((self.lo.0[2] as u64).wrapping_add(self.hi.0[2] as u64)),
            red1((self.lo.0[3] as u64).wrapping_add(self.hi.0[3] as u64)),
            red1((self.lo.0[4] as u64).wrapping_add(self.hi.0[4] as u64)),
        ]);
        let lo = diff.mul(sum);
        let hi = self.lo.mul_double(self.hi);
        Self { lo, hi }
    }

    /// Exact multiplicative inverse in G = F[Y]/(Y^2 + 1): (a + bY)^-1 = (a - bY) / (a^2 + b^2).
    #[must_use = "returns None when the input is zero"]
    #[inline(never)]
    pub fn try_inv(self) -> Option<Self> {
        let norm = sum_of_squares(self.lo, self.hi);
        let inv_norm = match inv_f(norm) {
            Some(v) => v,
            None => return None,
        };
        Some(Self {
            lo: self.lo.mul(inv_norm),
            hi: self.hi.mul(inv_norm).neg(),
        })
    }
}

/// Fused `a^2 + b^2` in F = M31[X]/(X^5 - X - 6), sharing the degree-5 reduction and
/// using 15 `mod64` reductions instead of 25 (`a.square() + b.square()`).
#[inline(always)]
fn sum_of_squares(a: F, b: F) -> F {
    let a0 = a.0[0] as u64;
    let a1 = a.0[1] as u64;
    let a2 = a.0[2] as u64;
    let a3 = a.0[3] as u64;
    let a4 = a.0[4] as u64;
    let b0 = b.0[0] as u64;
    let b1 = b.0[1] as u64;
    let b2 = b.0[2] as u64;
    let b3 = b.0[3] as u64;
    let b4 = b.0[4] as u64;

    let t5a = a1.wrapping_mul(a4).wrapping_add(a2.wrapping_mul(a3));
    let t5b = b1.wrapping_mul(b4).wrapping_add(b2.wrapping_mul(b3));
    let c5 = (t5a.wrapping_add(t5a) % P_U64).wrapping_add(t5b.wrapping_add(t5b) % P_U64);

    let t6a = a2.wrapping_mul(a4);
    let t6b = b2.wrapping_mul(b4);
    let c6 = (t6a.wrapping_add(t6a).wrapping_add(a3.wrapping_mul(a3)) % P_U64)
        .wrapping_add(t6b.wrapping_add(t6b).wrapping_add(b3.wrapping_mul(b3)) % P_U64);

    let t7 = a3.wrapping_mul(a4).wrapping_add(b3.wrapping_mul(b4));
    let c7 = t7.wrapping_add(t7) % P_U64;
    let c8 = a4.wrapping_mul(a4).wrapping_add(b4.wrapping_mul(b4)) % P_U64;

    let r0 = red1(
        a0.wrapping_mul(a0)
            .wrapping_add(b0.wrapping_mul(b0))
            .wrapping_add(6u64.wrapping_mul(c5)),
    );
    let t1 = a0.wrapping_mul(a1).wrapping_add(b0.wrapping_mul(b1));
    let r1 = red1(
        t1.wrapping_add(t1)
            .wrapping_add(c5)
            .wrapping_add(6u64.wrapping_mul(c6)),
    );
    let t2a = a0.wrapping_mul(a2);
    let t2b = b0.wrapping_mul(b2);
    let r2 = red1(
        (t2a.wrapping_add(t2a).wrapping_add(a1.wrapping_mul(a1)) % P_U64)
            .wrapping_add(t2b.wrapping_add(t2b))
            .wrapping_add(b1.wrapping_mul(b1))
            .wrapping_add(c6)
            .wrapping_add(6u64.wrapping_mul(c7)),
    );
    let t3a = a0.wrapping_mul(a3).wrapping_add(a1.wrapping_mul(a2));
    let t3b = b0.wrapping_mul(b3).wrapping_add(b1.wrapping_mul(b2));
    let r3 = red1(
        (t3a.wrapping_add(t3a) % P_U64)
            .wrapping_add(t3b.wrapping_add(t3b))
            .wrapping_add(c7)
            .wrapping_add(6u64.wrapping_mul(c8)),
    );
    let t4a = a0.wrapping_mul(a4).wrapping_add(a1.wrapping_mul(a3));
    let t4b = b0.wrapping_mul(b4).wrapping_add(b1.wrapping_mul(b3));
    let r4 = red1(
        (t4a.wrapping_add(t4a) % P_U64)
            .wrapping_add(t4b.wrapping_add(t4b) % P_U64)
            .wrapping_add(a2.wrapping_mul(a2))
            .wrapping_add(b2.wrapping_mul(b2))
            .wrapping_add(c8),
    );
    F([r0, r1, r2, r3, r4])
}

/// Delayed-reduction dot product of G elements with F scalars: sum_i g_i * f_i.
pub struct DenseDotGF {
    lo: DenseDot,
    hi: DenseDot,
}

impl DenseDotGF {
    /// Create a zero-initialised `Decic`-by-`Quintic` inner-product accumulator.
    #[inline(always)]
    pub fn new() -> Self {
        Self { lo: DenseDot::new(), hi: DenseDot::new() }
    }

    /// Accumulate `g * f` into the running sum.
    ///
    /// Correct for up to `134_217_728` (`2^27`) calls to `push` on one
    /// accumulator (each coordinate delegates to [`DenseDot::push`]); past
    /// that limit the `u64` accumulator limbs wrap modulo `2^64`.
    #[inline(always)]
    pub fn push(&mut self, g: Decic, f: F) {
        self.lo.push(g.lo, f);
        self.hi.push(g.hi, f);
    }

    /// Finalise and reduce the accumulated `Decic` value.
    #[inline(always)]
    pub fn finish(self) -> Decic {
        Decic { lo: self.lo.finish(), hi: self.hi.finish() }
    }
}

impl Default for DenseDotGF {
    fn default() -> Self {
        Self::new()
    }
}

/// Sample a uniform element of G from two domain-separated 256-bit SHA-256 blocks.
/// Exact maximum atom: a_5^2 = 2^-310.000000.
#[inline(always)]
pub fn ordinary_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {
    Decic {
        lo: ordinary_sample_f(block0),
        hi: ordinary_sample_f(block1),
    }
}

/// Sample a nonzero element of (F \ {0}) x F subset G \ {0} from two 256-bit blocks.
/// Zero abort probability; exact maximum atom: a_{5,nz} * a_5 = 2^-310.000000.
#[inline(always)]
pub fn gamma_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {
    Decic {
        lo: gamma_sample_f(block0),
        hi: ordinary_sample_f(block1),
    }
}
