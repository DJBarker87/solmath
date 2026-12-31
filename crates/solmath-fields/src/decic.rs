//! Quadratic extension G = F[Y] / (Y^2 + 1) over F = M31[X] / (X^5 - X - 6).
//!
//! Because p = 2^31 - 1 == 3 (mod 4) and [F : M31] = 5 is odd, (p^5 - 1)/2 is odd,
//! so (-1)^((p^5 - 1)/2) = -1 in F and Y^2 + 1 is irreducible over F.
//! Thus |G| = p^10 ~ 2^310.000000 and Karatsuba multiplication uses 3 F::mul_raw with
//! zero constant multiplications for Y^2 = -1.
#![allow(clippy::should_implement_trait)]

use super::quintic::{gamma_sample_f, inv_f, ordinary_sample_f, red1, DenseDot, Quintic as F, P_U64};
use super::M31;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Decic {
    pub lo: F,
    pub hi: F,
}

impl Decic {
    pub const ZERO: Self = Self { lo: F::ZERO, hi: F::ZERO };
    pub const ONE: Self = Self { lo: F::ONE, hi: F::ZERO };
    pub const Y: Self = Self { lo: F::ZERO, hi: F::ONE };

    #[inline(always)]
    pub const fn new(lo: F, hi: F) -> Self {
        Self { lo, hi }
    }

    #[inline(always)]
    pub const fn from_f(lo: F) -> Self {
        Self { lo, hi: F::ZERO }
    }

    #[inline(always)]
    pub const fn from_m31(v: M31) -> Self {
        Self { lo: F::from_m31(v), hi: F::ZERO }
    }

    #[inline(always)]
    pub fn from_le_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != 40 {
            return None;
        }
        let lo = F::from_le_bytes(&b[..20])?;
        let hi = F::from_le_bytes(&b[20..40])?;
        Some(Self { lo, hi })
    }

    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 40] {
        let mut out = [0u8; 40];
        out[..20].copy_from_slice(&self.lo.to_le_bytes());
        out[20..40].copy_from_slice(&self.hi.to_le_bytes());
        out
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self { lo: self.lo.add(rhs.lo), hi: self.hi.add(rhs.hi) }
    }

    #[inline(always)]
    pub fn add_f(self, rhs: F) -> Self {
        Self { lo: self.lo.add(rhs), hi: self.hi }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self { lo: self.lo.sub(rhs.lo), hi: self.hi.sub(rhs.hi) }
    }

    #[inline(always)]
    pub fn sub_f(self, rhs: F) -> Self {
        Self { lo: self.lo.sub(rhs), hi: self.hi }
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        Self { lo: self.lo.neg(), hi: self.hi.neg() }
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        Self { lo: self.lo.double(), hi: self.hi.double() }
    }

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

    /// Delayed-reduction Karatsuba multiplication in G = F[Y]/(Y^2 + 1) (3 F::mul_raw).
    /// Each raw limb of p0, p1, p2 is strictly below 50*P, so:
    ///   p0[k] + 64*P - p1[k]          in (14*P, 114*P) < P * 2^31
    ///   p2[k] + 128*P - p0[k] - p1[k] in (28*P, 178*P) < P * 2^31
    /// Both reduce canonically with a single `red1`.
    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let p0 = self.lo.mul_raw(rhs.lo);
        let p1 = self.hi.mul_raw(rhs.hi);
        let sa = self.lo.add(self.hi);
        let sb = rhs.lo.add(rhs.hi);
        let p2 = sa.mul_raw(sb);
        const OFF64: u64 = 64 * P_U64;
        const OFF128: u64 = 128 * P_U64;
        Self {
            lo: F([
                red1(p0[0] + OFF64 - p1[0]),
                red1(p0[1] + OFF64 - p1[1]),
                red1(p0[2] + OFF64 - p1[2]),
                red1(p0[3] + OFF64 - p1[3]),
                red1(p0[4] + OFF64 - p1[4]),
            ]),
            hi: F([
                red1(p2[0] + OFF128 - p0[0] - p1[0]),
                red1(p2[1] + OFF128 - p0[1] - p1[1]),
                red1(p2[2] + OFF128 - p0[2] - p1[2]),
                red1(p2[3] + OFF128 - p0[3] - p1[3]),
                red1(p2[4] + OFF128 - p0[4] - p1[4]),
            ]),
        }
    }

    /// Fused delayed-reduction Karatsuba multiply-add: self * rhs + add.
    #[inline(always)]
    pub fn mul_add(self, rhs: Self, add: Self) -> Self {
        let p0 = self.lo.mul_raw(rhs.lo);
        let p1 = self.hi.mul_raw(rhs.hi);
        let sa = self.lo.add(self.hi);
        let sb = rhs.lo.add(rhs.hi);
        let p2 = sa.mul_raw(sb);
        const OFF64: u64 = 64 * P_U64;
        const OFF128: u64 = 128 * P_U64;
        Self {
            lo: F([
                red1(p0[0] + OFF64 - p1[0] + add.lo.0[0] as u64),
                red1(p0[1] + OFF64 - p1[1] + add.lo.0[1] as u64),
                red1(p0[2] + OFF64 - p1[2] + add.lo.0[2] as u64),
                red1(p0[3] + OFF64 - p1[3] + add.lo.0[3] as u64),
                red1(p0[4] + OFF64 - p1[4] + add.lo.0[4] as u64),
            ]),
            hi: F([
                red1(p2[0] + OFF128 - p0[0] - p1[0] + add.hi.0[0] as u64),
                red1(p2[1] + OFF128 - p0[1] - p1[1] + add.hi.0[1] as u64),
                red1(p2[2] + OFF128 - p0[2] - p1[2] + add.hi.0[2] as u64),
                red1(p2[3] + OFF128 - p0[3] - p1[3] + add.hi.0[3] as u64),
                red1(p2[4] + OFF128 - p0[4] - p1[4] + add.hi.0[4] as u64),
            ]),
        }
    }

    /// 2-multiplication squaring: (a + b*Y)^2 = (a - b)(a + b) + 2*a*b*Y.
    #[inline(always)]
    pub fn square(self) -> Self {
        let lo = self.lo.sub(self.hi).mul(self.lo.add(self.hi));
        let r = self.lo.mul_raw(self.hi);
        let hi = F([
            red1(2 * r[0]),
            red1(2 * r[1]),
            red1(2 * r[2]),
            red1(2 * r[3]),
            red1(2 * r[4]),
        ]);
        Self { lo, hi }
    }

    /// Exact multiplicative inverse in G = F[Y]/(Y^2 + 1): (a + bY)^-1 = (a - bY) / (a^2 + b^2).
    #[inline(never)]
    pub fn try_inv(self) -> Option<Self> {
        let norm = self.lo.square().add(self.hi.square());
        let inv_norm = inv_f(norm)?;
        Some(Self {
            lo: self.lo.mul(inv_norm),
            hi: self.hi.neg().mul(inv_norm),
        })
    }
}

/// Delayed-reduction dot product of G elements with F scalars: sum_i g_i * f_i.
pub struct DenseDotGF {
    lo: DenseDot,
    hi: DenseDot,
}

impl DenseDotGF {
    #[inline(always)]
    pub fn new() -> Self {
        Self { lo: DenseDot::new(), hi: DenseDot::new() }
    }

    #[inline(always)]
    pub fn push(&mut self, g: Decic, f: F) {
        self.lo.push(g.lo, f);
        self.hi.push(g.hi, f);
    }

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
