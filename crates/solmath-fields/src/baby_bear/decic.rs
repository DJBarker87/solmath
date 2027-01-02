//! Quadratic extension `G = F[Y] / (Y^2 - 11)` over `F = BabyBear[X] / (X^5 - 2)`.
//!
//! Because `11` is the smallest positive quadratic non-residue in `BabyBear`
//! (`11^((P - 1)/2) = -1 mod P`) and `[F : BabyBear] = 5` is odd,
//! `11^((P^5 - 1)/2) = (11^((P - 1)/2))^(1 + P + P^2 + P^3 + P^4) = (-1)^5 = -1`
//! in `F`, so `Y^2 - 11` is irreducible over `F` and `|G| = P^10 ~ 2^309.07`.
#![allow(clippy::should_implement_trait)]

use super::quintic::{
    adj_norm, gamma_sample_f, inv_f, ordinary_sample_f, red1, DenseDot, Quintic as F, P_U64,
};
use super::BabyBear;

/// Quadratic non-residue `W = 11` for `G = F[Y] / (Y^2 - 11)`.
pub const W_U64: u64 = 11;

/// Element of the degree-10 extension `G = F[Y] / (Y^2 - 11)` over `F = baby_bear::quintic::Quintic`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Decic {
    /// Constant (`1`) coordinate in `F`.
    pub(crate) lo: F,
    /// Quadratic (`Y`) coordinate in `F`.
    pub(crate) hi: F,
}

impl Decic {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self {
        lo: F::ZERO,
        hi: F::ZERO,
    };
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self {
        lo: F::ONE,
        hi: F::ZERO,
    };
    /// Quadratic generator `Y` satisfying `Y^2 = 11`.
    pub const Y: Self = Self {
        lo: F::ZERO,
        hi: F::ONE,
    };

    /// Construct `lo + hi * Y`.
    #[inline(always)]
    pub const fn new(lo: F, hi: F) -> Self {
        Self { lo, hi }
    }

    /// Return the constant (`1`) coordinate in `F`.
    #[inline(always)]
    pub const fn lo(self) -> F {
        self.lo
    }

    /// Return the quadratic (`Y`) coordinate in `F`.
    #[inline(always)]
    pub const fn hi(self) -> F {
        self.hi
    }

    /// Embed a `Quintic` element into `Decic`.
    #[inline(always)]
    pub const fn from_f(lo: F) -> Self {
        Self { lo, hi: F::ZERO }
    }

    /// Embed a `BabyBear` element into `Decic`.
    #[inline(always)]
    pub const fn from_base(v: BabyBear) -> Self {
        Self {
            lo: F::from_base(v),
            hi: F::ZERO,
        }
    }

    /// Decode 40 little-endian bytes (`lo` then `hi`), rejecting non-canonical limbs.
    #[must_use = "returns None on wrong length or non-canonical input"]
    #[inline(always)]
    pub fn from_le_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != 40 {
            return None;
        }
        let lo = match F::from_le_bytes(&b[..20]) {
            Some(v) => v,
            None => return None,
        };
        let hi = match F::from_le_bytes(&b[20..40]) {
            Some(v) => v,
            None => return None,
        };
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
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            lo: self.lo.add(rhs.lo),
            hi: self.hi.add(rhs.hi),
        }
    }

    /// Add a `Quintic` element to the `lo` coordinate.
    #[inline(always)]
    pub const fn add_f(self, rhs: F) -> Self {
        Self {
            lo: self.lo.add(rhs),
            hi: self.hi,
        }
    }

    /// Extension-field subtraction.
    #[inline(always)]
    pub const fn sub(self, rhs: Self) -> Self {
        Self {
            lo: self.lo.sub(rhs.lo),
            hi: self.hi.sub(rhs.hi),
        }
    }

    /// Subtract a `Quintic` element from the `lo` coordinate.
    #[inline(always)]
    pub const fn sub_f(self, rhs: F) -> Self {
        Self {
            lo: self.lo.sub(rhs),
            hi: self.hi,
        }
    }

    /// Extension-field additive inverse.
    #[inline(always)]
    pub const fn neg(self) -> Self {
        Self {
            lo: self.lo.neg(),
            hi: self.hi.neg(),
        }
    }

    /// Compute `self + self`.
    #[inline(always)]
    pub const fn double(self) -> Self {
        Self {
            lo: self.lo.double(),
            hi: self.hi.double(),
        }
    }

    /// Multiply by a base-field `BabyBear` scalar.
    #[inline(always)]
    pub const fn mul_base(self, rhs: BabyBear) -> Self {
        Self {
            lo: self.lo.mul_base(rhs),
            hi: self.hi.mul_base(rhs),
        }
    }

    /// Mixed `G x F` multiplication: `(lo + hi * Y) * f = (lo * f) + (hi * f) * Y`.
    #[inline(always)]
    pub const fn mul_f(self, rhs: F) -> Self {
        Self {
            lo: self.lo.mul(rhs),
            hi: self.hi.mul(rhs),
        }
    }

    /// Mixed fused multiply-add: `self * rhs + add`.
    #[inline(always)]
    pub const fn mul_f_add(self, rhs: F, add: Self) -> Self {
        Self {
            lo: self.lo.mul_add(rhs, add.lo),
            hi: self.hi.mul_add(rhs, add.hi),
        }
    }

    /// Delayed-reduction Karatsuba multiplication in `G = F[Y] / (Y^2 - 11)`.
    ///
    /// Reduces `p1 = self.hi * rhs.hi` to canonical limbs and keeps `p0` and `p2` lazy.
    /// Since `lo = p0 + 11 * p1 (mod P)`, we have `p0 + p1 = lo - 10 * p1 (mod P)`, so
    /// `hi = p2 - p0 - p1 = p2 + P - lo + 10 * p1 (mod P)` without underflow or overflow
    /// (max limb `<= 4 * (P - 1)^2 + 13 * P < 2^64`).
    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        let p1 = self.hi.mul(rhs.hi);
        let p0 = self.lo.mul_lazy(rhs.lo);
        let lo = F([
            red1(p0[0].wrapping_add(W_U64.wrapping_mul(p1.0[0] as u64))),
            red1(p0[1].wrapping_add(W_U64.wrapping_mul(p1.0[1] as u64))),
            red1(p0[2].wrapping_add(W_U64.wrapping_mul(p1.0[2] as u64))),
            red1(p0[3].wrapping_add(W_U64.wrapping_mul(p1.0[3] as u64))),
            red1(p0[4].wrapping_add(W_U64.wrapping_mul(p1.0[4] as u64))),
        ]);
        let sa = self.lo.add(self.hi);
        let sb = rhs.lo.add(rhs.hi);
        let p2 = sa.mul_lazy(sb);
        const WM1: u64 = W_U64 - 1;
        let hi = F([
            red1(
                p2[0]
                    .wrapping_add(P_U64)
                    .wrapping_sub(lo.0[0] as u64)
                    .wrapping_add(WM1.wrapping_mul(p1.0[0] as u64)),
            ),
            red1(
                p2[1]
                    .wrapping_add(P_U64)
                    .wrapping_sub(lo.0[1] as u64)
                    .wrapping_add(WM1.wrapping_mul(p1.0[1] as u64)),
            ),
            red1(
                p2[2]
                    .wrapping_add(P_U64)
                    .wrapping_sub(lo.0[2] as u64)
                    .wrapping_add(WM1.wrapping_mul(p1.0[2] as u64)),
            ),
            red1(
                p2[3]
                    .wrapping_add(P_U64)
                    .wrapping_sub(lo.0[3] as u64)
                    .wrapping_add(WM1.wrapping_mul(p1.0[3] as u64)),
            ),
            red1(
                p2[4]
                    .wrapping_add(P_U64)
                    .wrapping_sub(lo.0[4] as u64)
                    .wrapping_add(WM1.wrapping_mul(p1.0[4] as u64)),
            ),
        ]);
        Self { lo, hi }
    }

    /// Fused delayed-reduction Karatsuba multiply-add: `self * rhs + add`.
    ///
    /// Since `lo = p0 + 11 * p1 + add.lo (mod P)`, we have
    /// `hi = p2 - p0 - p1 + add.hi = p2 + P - lo + 10 * p1 + add.lo + add.hi (mod P)`.
    #[inline(always)]
    pub const fn mul_add(self, rhs: Self, add: Self) -> Self {
        let p1 = self.hi.mul(rhs.hi);
        let p0 = self.lo.mul_lazy(rhs.lo);
        let lo = F([
            red1(
                p0[0]
                    .wrapping_add(W_U64.wrapping_mul(p1.0[0] as u64))
                    .wrapping_add(add.lo.0[0] as u64),
            ),
            red1(
                p0[1]
                    .wrapping_add(W_U64.wrapping_mul(p1.0[1] as u64))
                    .wrapping_add(add.lo.0[1] as u64),
            ),
            red1(
                p0[2]
                    .wrapping_add(W_U64.wrapping_mul(p1.0[2] as u64))
                    .wrapping_add(add.lo.0[2] as u64),
            ),
            red1(
                p0[3]
                    .wrapping_add(W_U64.wrapping_mul(p1.0[3] as u64))
                    .wrapping_add(add.lo.0[3] as u64),
            ),
            red1(
                p0[4]
                    .wrapping_add(W_U64.wrapping_mul(p1.0[4] as u64))
                    .wrapping_add(add.lo.0[4] as u64),
            ),
        ]);
        let sa = self.lo.add(self.hi);
        let sb = rhs.lo.add(rhs.hi);
        let p2 = sa.mul_lazy(sb);
        const WM1: u64 = W_U64 - 1;
        let hi = F([
            red1(
                p2[0]
                    .wrapping_add(P_U64)
                    .wrapping_sub(lo.0[0] as u64)
                    .wrapping_add(WM1.wrapping_mul(p1.0[0] as u64))
                    .wrapping_add(add.lo.0[0] as u64)
                    .wrapping_add(add.hi.0[0] as u64),
            ),
            red1(
                p2[1]
                    .wrapping_add(P_U64)
                    .wrapping_sub(lo.0[1] as u64)
                    .wrapping_add(WM1.wrapping_mul(p1.0[1] as u64))
                    .wrapping_add(add.lo.0[1] as u64)
                    .wrapping_add(add.hi.0[1] as u64),
            ),
            red1(
                p2[2]
                    .wrapping_add(P_U64)
                    .wrapping_sub(lo.0[2] as u64)
                    .wrapping_add(WM1.wrapping_mul(p1.0[2] as u64))
                    .wrapping_add(add.lo.0[2] as u64)
                    .wrapping_add(add.hi.0[2] as u64),
            ),
            red1(
                p2[3]
                    .wrapping_add(P_U64)
                    .wrapping_sub(lo.0[3] as u64)
                    .wrapping_add(WM1.wrapping_mul(p1.0[3] as u64))
                    .wrapping_add(add.lo.0[3] as u64)
                    .wrapping_add(add.hi.0[3] as u64),
            ),
            red1(
                p2[4]
                    .wrapping_add(P_U64)
                    .wrapping_sub(lo.0[4] as u64)
                    .wrapping_add(WM1.wrapping_mul(p1.0[4] as u64))
                    .wrapping_add(add.lo.0[4] as u64)
                    .wrapping_add(add.hi.0[4] as u64),
            ),
        ]);
        Self { lo, hi }
    }

    /// Squaring `(a + b*Y)^2 = (a^2 + 11 * b^2) + (2 * a * b) * Y`.
    #[inline(always)]
    pub const fn square(self) -> Self {
        let a2 = self.lo.square();
        let b2 = self.hi.square();
        let lo = F([
            red1((a2.0[0] as u64).wrapping_add(W_U64.wrapping_mul(b2.0[0] as u64))),
            red1((a2.0[1] as u64).wrapping_add(W_U64.wrapping_mul(b2.0[1] as u64))),
            red1((a2.0[2] as u64).wrapping_add(W_U64.wrapping_mul(b2.0[2] as u64))),
            red1((a2.0[3] as u64).wrapping_add(W_U64.wrapping_mul(b2.0[3] as u64))),
            red1((a2.0[4] as u64).wrapping_add(W_U64.wrapping_mul(b2.0[4] as u64))),
        ]);
        let hi = self.lo.mul_double(self.hi);
        Self { lo, hi }
    }

    /// Exact multiplicative inverse in `G = F[Y] / (Y^2 - 11)`:
    /// `(a + b*Y)^-1 = (a - b*Y) / (a^2 - 11 * b^2)`.
    #[must_use = "returns None when the input is zero"]
    #[inline(never)]
    pub fn try_inv(self) -> Option<Self> {
        let norm = norm_sq_diff(self.lo, self.hi);
        let inv_norm = match inv_f(norm) {
            Some(v) => v,
            None => return None,
        };
        Some(Self {
            lo: self.lo.mul(inv_norm),
            hi: self.hi.mul(inv_norm).neg(),
        })
    }

    /// Inner product of a `Decic` slice with a `BabyBear` slice over their common length.
    pub fn dot_base(a: &[Self], b: &[BabyBear]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut lo = super::quintic::ScalarDot::new();
        let mut i = 0usize;
        while i < n {
            lo.push(a[i].lo, b[i]);
            i = i.wrapping_add(1);
        }
        let mut hi = super::quintic::ScalarDot::new();
        let mut i = 0usize;
        while i < n {
            hi.push(a[i].hi, b[i]);
            i = i.wrapping_add(1);
        }
        Self {
            lo: lo.finish(),
            hi: hi.finish(),
        }
    }

    /// Inner product of a `Decic` slice with a `Quintic` slice over their common length.
    pub fn dot_f(a: &[Self], b: &[F]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut lo = F::ZERO;
        let mut i = 0usize;
        while i < n {
            lo = a[i].lo.mul_add(b[i], lo);
            i = i.wrapping_add(1);
        }
        let mut hi = F::ZERO;
        let mut i = 0usize;
        while i < n {
            hi = a[i].hi.mul_add(b[i], hi);
            i = i.wrapping_add(1);
        }
        Self { lo, hi }
    }

    /// Inner product of two `Decic` slices over their common length.
    pub fn dot_product(a: &[Self], b: &[Self]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut s0 = F::ZERO;
        let mut i = 0usize;
        while i < n {
            s0 = a[i].lo.mul_add(b[i].lo, s0);
            i = i.wrapping_add(1);
        }
        let mut s1 = F::ZERO;
        let mut i = 0usize;
        while i < n {
            s1 = a[i].hi.mul_add(b[i].hi, s1);
            i = i.wrapping_add(1);
        }
        let mut s2 = F::ZERO;
        let mut i = 0usize;
        while i < n {
            s2 = a[i].lo.add(a[i].hi).mul_add(b[i].lo.add(b[i].hi), s2);
            i = i.wrapping_add(1);
        }
        let lo = F([
            red1((s0.0[0] as u64).wrapping_add(W_U64.wrapping_mul(s1.0[0] as u64))),
            red1((s0.0[1] as u64).wrapping_add(W_U64.wrapping_mul(s1.0[1] as u64))),
            red1((s0.0[2] as u64).wrapping_add(W_U64.wrapping_mul(s1.0[2] as u64))),
            red1((s0.0[3] as u64).wrapping_add(W_U64.wrapping_mul(s1.0[3] as u64))),
            red1((s0.0[4] as u64).wrapping_add(W_U64.wrapping_mul(s1.0[4] as u64))),
        ]);
        let hi = s2.sub(s0).sub(s1);
        Self { lo, hi }
    }

    /// Invert every element of `vals` in place using norm-based Montgomery
    /// batch inversion down to the base field and caller-provided `scratch`
    /// (length at least `vals.len()`).
    ///
    /// Reduces all inversions to a single base-field inversion: each `F`-norm
    /// `a^2 - 11 * b^2` is reduced to its adjoint and base-field norm, and
    /// Montgomery's trick runs on the base-field norms, storing
    /// `(adjoint, prefix, norm)` in `scratch[i]`. Requires
    /// `scratch.len() >= vals.len()` (only `scratch[..vals.len()]` is used).
    /// Returns `false` if `scratch.len() < vals.len()` or if any entry of
    /// `vals` is zero; on `false`, `vals` is unchanged and the contents of
    /// `scratch` are unspecified. Overwrites `vals` in place; for the
    /// out-of-place form that writes inverses into `out`, use
    /// [`Decic::batch_inv_into`].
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
            let (adj, norm) = adj_norm(norm_sq_diff(vals[i].lo, vals[i].hi));
            scratch[i] = Self {
                lo: adj,
                hi: F([acc as u32, norm, 0, 0, 0]),
            };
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
            let s = (scratch[j].hi.0[0] as u64).wrapping_mul(inv) % P_U64;
            inv = inv.wrapping_mul(scratch[j].hi.0[1] as u64) % P_U64;
            let inv_norm = scratch[j].lo.mul_base(BabyBear(s as u32));
            vals[j] = Self {
                lo: vals[j].lo.mul(inv_norm),
                hi: vals[j].hi.mul(inv_norm).neg(),
            };
        }
        true
    }

    /// Invert every element of `xs` into `out` using norm-based Montgomery
    /// batch inversion down to the base field (one base-field inversion),
    /// using `out` as scratch so no separate scratch buffer is needed.
    ///
    /// Requires `out.len() == xs.len()`. Returns `false` if `out.len() != xs.len()`
    /// or if any entry of `xs` is zero; on `false`, `xs` is unchanged and the
    /// contents of `out` are unspecified. Writes the inverses into `out` and
    /// leaves `xs` unchanged on `true`. For the in-place form that overwrites
    /// its first argument, use [`Decic::batch_inv`].
    ///
    /// ```
    /// use solmath_fields::{BabyBearExt10, BabyBearExt5};
    /// let e = BabyBearExt10::new(
    ///     BabyBearExt5::from_limbs([1, 2, 3, 4, 5]).unwrap(),
    ///     BabyBearExt5::from_limbs([6, 7, 8, 9, 10]).unwrap(),
    /// );
    /// let xs = [e];
    /// let mut out = [BabyBearExt10::ZERO; 1];
    /// assert!(BabyBearExt10::batch_inv_into(&xs, &mut out));
    /// assert_eq!(xs[0].mul(out[0]), BabyBearExt10::ONE);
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
        let mut acc = 1u64;
        let mut i = 0usize;
        while i < n {
            let (adj, norm) = adj_norm(norm_sq_diff(xs[i].lo, xs[i].hi));
            out[i] = Self {
                lo: adj,
                hi: F([acc as u32, norm, 0, 0, 0]),
            };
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
            let s = (out[j].hi.0[0] as u64).wrapping_mul(inv) % P_U64;
            inv = inv.wrapping_mul(out[j].hi.0[1] as u64) % P_U64;
            let inv_norm = out[j].lo.mul_base(BabyBear(s as u32));
            out[j] = Self {
                lo: xs[j].lo.mul(inv_norm),
                hi: xs[j].hi.mul(inv_norm).neg(),
            };
        }
        true
    }
}

/// Norm `a^2 - 11 * b^2` in `F = BabyBear[X] / (X^5 - 2)`.
///
/// Each limb computes `(a2[k] + 11 * P - 11 * b2[k]) % P`, which is always in
/// `[11, 12 * P)` (no underflow, no overflow).
#[inline(always)]
const fn norm_sq_diff(a: F, b: F) -> F {
    const WP: u64 = W_U64 * P_U64;
    let a2 = a.square();
    let b2 = b.square();
    F([
        red1(
            (a2.0[0] as u64)
                .wrapping_add(WP)
                .wrapping_sub(W_U64.wrapping_mul(b2.0[0] as u64)),
        ),
        red1(
            (a2.0[1] as u64)
                .wrapping_add(WP)
                .wrapping_sub(W_U64.wrapping_mul(b2.0[1] as u64)),
        ),
        red1(
            (a2.0[2] as u64)
                .wrapping_add(WP)
                .wrapping_sub(W_U64.wrapping_mul(b2.0[2] as u64)),
        ),
        red1(
            (a2.0[3] as u64)
                .wrapping_add(WP)
                .wrapping_sub(W_U64.wrapping_mul(b2.0[3] as u64)),
        ),
        red1(
            (a2.0[4] as u64)
                .wrapping_add(WP)
                .wrapping_sub(W_U64.wrapping_mul(b2.0[4] as u64)),
        ),
    ])
}

/// Delayed-reduction dot product of `Decic` elements with `Quintic` scalars: `sum_i g_i * f_i`.
pub struct DenseDotGF {
    lo: DenseDot,
    hi: DenseDot,
}

impl DenseDotGF {
    /// Create a zero-initialised `Decic`-by-`Quintic` inner-product accumulator.
    #[inline(always)]
    pub const fn new() -> Self {
        Self {
            lo: DenseDot::new(),
            hi: DenseDot::new(),
        }
    }

    /// Accumulate `g * f` into the running sum.
    ///
    /// Correct for up to `3_054_198_966` calls to `push` on one accumulator
    /// (each coordinate delegates to [`DenseDot::push`]); past that limit the
    /// `u64` accumulator limbs wrap modulo `2^64`.
    #[inline(always)]
    pub fn push(&mut self, g: Decic, f: F) {
        self.lo.push(g.lo, f);
        self.hi.push(g.hi, f);
    }

    /// Finalise and reduce the accumulated `Decic` value.
    #[inline(always)]
    pub const fn finish(self) -> Decic {
        Decic {
            lo: self.lo.finish(),
            hi: self.hi.finish(),
        }
    }
}

impl Default for DenseDotGF {
    fn default() -> Self {
        Self::new()
    }
}

/// Sample a uniform element of `G` from two domain-separated 256-bit blocks.
#[inline(always)]
pub fn ordinary_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {
    Decic {
        lo: ordinary_sample_f(block0),
        hi: ordinary_sample_f(block1),
    }
}

/// Sample a nonzero element of `(F \ {0}) x F subset G \ {0}` from two 256-bit blocks.
#[inline(always)]
pub fn gamma_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {
    Decic {
        lo: gamma_sample_f(block0),
        hi: ordinary_sample_f(block1),
    }
}
