//! KoalaBear prime field (`p = 2^31 - 2^24 + 1`) and its Plonky3 degree-4,
//! degree-5 and degree-10 extensions.

#[allow(clippy::question_mark, clippy::new_without_default)]
pub mod decic;
#[allow(clippy::question_mark, clippy::new_without_default)]
pub mod quintic;

/// Degree-10 quadratic extension `KoalaBearExt5[Y] / (Y^2 - 3)`.
pub use decic::Decic as KoalaBearExt10;
/// Degree-5 trinomial extension `KoalaBear[X] / (X^5 + X^2 - 1)`, matching
/// Plonky3's `QuinticTrinomialExtensionField<KoalaBear>`.
pub use quintic::Quintic as KoalaBearExt5;
/// Alias for [`KoalaBearExt5`].
pub type Ext5 = KoalaBearExt5;
/// Alias for [`KoalaBearExt10`].
pub type Ext10 = KoalaBearExt10;

/// The KoalaBear prime `2^31 - 2^24 + 1 = 2130706433`.
pub const P: u32 = 0x7f00_0001;

/// Unreduced 64-bit lane constants for KoalaBear (`p = 2^31 - 2^24 + 1`).
///
/// Downstream hash functions and verifiers that keep KoalaBear state in `u64`
/// lanes can pair [`P64`] with [`KoalaBear::add_wide`](super::KoalaBear::add_wide),
/// [`KoalaBear::sub_wide`](super::KoalaBear::sub_wide),
/// [`KoalaBear::mul_wide`](super::KoalaBear::mul_wide),
/// [`KoalaBear::reduce`](super::KoalaBear::reduce), and
/// [`KoalaBear::from_canonical`](super::KoalaBear::from_canonical).
pub mod lanes {
    /// The KoalaBear prime `2^31 - 2^24 + 1` (`0x7f00_0001`).
    pub use super::P;

    /// The KoalaBear prime `2^31 - 2^24 + 1` widened to `u64` for 64-bit lane arithmetic.
    pub const P64: u64 = super::P as u64;
}

use lanes::P64;

/// Non-residue `W = 3` for the quartic extension `KoalaBear[X] / (X^4 - 3)`.
pub const W: KoalaBear = KoalaBear(3);
const W64: u64 = 3;

/// An element of KoalaBear, always stored canonically in `[0, P)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(transparent)]
pub struct KoalaBear(pub(crate) u32);

#[allow(clippy::should_implement_trait)]
impl KoalaBear {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self(0);
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self(1);

    /// Accept an integer already below `P`; `None` otherwise.
    #[must_use = "returns None on non-canonical or invalid input"]
    #[inline(always)]
    pub const fn new(x: u32) -> Option<Self> {
        if x < P {
            Some(Self(x))
        } else {
            None
        }
    }

    /// Wrap an integer that the caller guarantees is already canonical (`x < P`).
    ///
    /// Accepts `x` in `[0, P)` and returns a canonical `KoalaBear` in `[0, P)`
    /// with `self.get() == x` at zero runtime cost in release builds. Panics in
    /// debug builds (`cfg(debug_assertions)`) if `x >= P`.
    ///
    /// Passing `x >= P` is a contract violation; results computed from the
    /// returned value can be wrong, some functions can panic when overflow
    /// checks are on, and other functions' documented guarantees no longer
    /// hold. Passing `x >= P` can never cause memory unsafety.
    ///
    /// ```
    /// use solmath_fields::koala_bear::{KoalaBear, P};
    /// let x = KoalaBear::from_canonical(P - 1);
    /// assert_eq!(x.get(), P - 1);
    /// ```
    #[inline(always)]
    pub const fn from_canonical(x: u32) -> Self {
        debug_assert!(x < P);
        Self(x)
    }

    /// Reduce any `u64`. One `mod64` instruction on sBPF.
    #[inline(always)]
    pub const fn reduce(x: u64) -> Self {
        Self((x % P64) as u32)
    }

    /// The canonical integer, below `P`.
    #[inline(always)]
    pub const fn get(self) -> u32 {
        self.0
    }

    /// The sum is offset by `P` so that it may reach `3 P`: with a bound
    /// below `2 P` LLVM replaces the 1-CU `mod64` by a compare and branch.
    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self::reduce((self.0 as u64).wrapping_add(rhs.0 as u64).wrapping_add(P64))
    }

    /// Field subtraction `(self - rhs) mod P`.
    #[inline(always)]
    pub const fn sub(self, rhs: Self) -> Self {
        Self::reduce(
            (self.0 as u64)
                .wrapping_add(2 * P64)
                .wrapping_sub(rhs.0 as u64),
        )
    }

    /// Additive inverse `-self mod P`.
    #[inline(always)]
    pub const fn neg(self) -> Self {
        Self::reduce(P64.wrapping_sub(self.0 as u64))
    }

    /// Field multiplication `(self * rhs) mod P`.
    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        Self::reduce((self.0 as u64).wrapping_mul(rhs.0 as u64))
    }

    /// Wide field addition `(a + b) mod P` on `u64` operands for hot loops,
    /// avoiding `u32 -> u64` zero-extension shifts across loop headers.
    ///
    /// Requires `a < P` and `b < P` (valid for any `a, b` with `a + b + P < 2^64`).
    /// Returns a canonical residue in `[0, P)`.
    #[inline(always)]
    pub const fn add_wide(a: u64, b: u64) -> u64 {
        a.wrapping_add(b).wrapping_add(P64) % P64
    }

    /// Wide field subtraction `(a - b) mod P` on `u64` operands for hot loops,
    /// avoiding `u32 -> u64` zero-extension shifts across loop headers.
    ///
    /// Requires `a < P` and `b < P` (valid for any `a, b` with `b <= a + 2 P`
    /// and `a + 2 P < 2^64`). Returns a canonical residue in `[0, P)`.
    #[inline(always)]
    pub const fn sub_wide(a: u64, b: u64) -> u64 {
        a.wrapping_add(2 * P64).wrapping_sub(b) % P64
    }

    /// Wide field multiplication `(a * b) mod P` on `u64` operands for hot loops,
    /// avoiding `u32 -> u64` zero-extension shifts across loop headers.
    ///
    /// Requires `a < P` and `b < P` (valid for any `a, b` with `a * b < 2^64`).
    /// Returns a canonical residue in `[0, P)`.
    #[inline(always)]
    pub const fn mul_wide(a: u64, b: u64) -> u64 {
        a.wrapping_mul(b) % P64
    }

    /// Field squaring `self^2 mod P`.
    #[inline(always)]
    pub const fn square(self) -> Self {
        self.mul(self)
    }

    /// Inner product over the common length of `a` and `b`. Four products
    /// and the running residue are summed before each reduction, which keeps
    /// the sum below `4 (P - 1)^2 + (P - 1) < 2^64`; unrolled to eight terms
    /// per iteration on equal-length slices so one length counter suffices.
    pub fn dot_product(a: &[Self], b: &[Self]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut a = &a[..n];
        let mut b = &b[..n];
        let mut acc = 0u64;
        while a.len() >= 8 && b.len() >= 8 {
            acc = acc
                .wrapping_add((a[0].0 as u64).wrapping_mul(b[0].0 as u64))
                .wrapping_add((a[1].0 as u64).wrapping_mul(b[1].0 as u64))
                .wrapping_add((a[2].0 as u64).wrapping_mul(b[2].0 as u64))
                .wrapping_add((a[3].0 as u64).wrapping_mul(b[3].0 as u64))
                % P64;
            acc = acc
                .wrapping_add((a[4].0 as u64).wrapping_mul(b[4].0 as u64))
                .wrapping_add((a[5].0 as u64).wrapping_mul(b[5].0 as u64))
                .wrapping_add((a[6].0 as u64).wrapping_mul(b[6].0 as u64))
                .wrapping_add((a[7].0 as u64).wrapping_mul(b[7].0 as u64))
                % P64;
            a = &a[8..];
            b = &b[8..];
        }
        let rem = if a.len() < b.len() { a.len() } else { b.len() };
        let mut i = 0usize;
        while i < rem {
            acc = acc.wrapping_add((a[i].0 as u64).wrapping_mul(b[i].0 as u64)) % P64;
            i = i.wrapping_add(1);
        }
        Self(acc as u32)
    }

    /// Multiplicative inverse, or `None` for zero.
    ///
    /// Uses a fixed 37-operation addition chain for `P - 2`; the only
    /// data-dependent branch is the zero test.
    #[must_use = "returns None when the input is zero"]
    pub fn try_inv(self) -> Option<Self> {
        if self.0 == 0 {
            return None;
        }
        // P - 2 = 0x7eff_ffff = 63 * (2^25 + 2^18 + 2^12 + 2^6 + 1).
        // 30 squarings + 7 multiplications = 37 field operations.
        let x3 = self.square().mul(self); // x^3
        let u3 = x3.square().mul(self); // x^7
        let y = pow2(u3, 3).mul(u3); // x^63
        let t1 = pow2(y, 7).mul(y);
        let t2 = pow2(t1, 6).mul(y);
        let t3 = pow2(t2, 6).mul(y);
        Some(pow2(t3, 6).mul(y))
    }

    /// Invert every element of `vals` in place using Montgomery's trick and
    /// caller-provided `scratch`.
    ///
    /// Requires `scratch.len() >= vals.len()` (only `scratch[..vals.len()]` is
    /// used). Returns `false` if `scratch.len() < vals.len()` or if any entry of
    /// `vals` is zero; on `false`, `vals` is unchanged and the contents of
    /// `scratch` are unspecified. Overwrites `vals` in place; for the
    /// out-of-place form that writes into a second slice, use
    /// [`KoalaBear::batch_inv_into`].
    ///
    /// ```
    /// use solmath_fields::KoalaBear;
    /// let orig = [KoalaBear::reduce(3), KoalaBear::reduce(7)];
    /// let mut vals = orig;
    /// let mut scratch = [KoalaBear::ZERO; 2];
    /// assert!(KoalaBear::batch_inv(&mut vals, &mut scratch));
    /// assert_eq!(orig[0].mul(vals[0]), KoalaBear::ONE);
    /// assert_eq!(orig[1].mul(vals[1]), KoalaBear::ONE);
    /// ```
    #[must_use = "returns false and leaves vals unchanged on a zero entry or short scratch"]
    pub fn batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool {
        let n = vals.len();
        if scratch.len() < n {
            return false;
        }
        if n == 0 {
            return true;
        }
        let acc = batch_inv_prefixes(vals, scratch);
        let inv_all = match Self(acc).try_inv() {
            Some(v) => v,
            None => return false,
        };
        batch_inv_finish_in_place(vals, scratch, inv_all);
        true
    }

    /// Montgomery batch inversion into `out`, using one [`KoalaBear::try_inv`]
    /// and `3 (n - 1)` multiplications with `out` itself as scratch space (no
    /// heap).
    ///
    /// Requires `out.len() == xs.len()`. Returns `false` if `out.len() != xs.len()`
    /// or if any entry of `xs` is zero; on `false`, `xs` is unchanged and the
    /// contents of `out` are unspecified. Writes the inverses into `out` and
    /// leaves `xs` unchanged on `true`; for the in-place form that overwrites
    /// its first argument, use [`KoalaBear::batch_inv`].
    ///
    /// ```
    /// use solmath_fields::KoalaBear;
    /// let xs = [KoalaBear::reduce(3), KoalaBear::reduce(7)];
    /// let mut out = [KoalaBear::ZERO; 2];
    /// assert!(KoalaBear::batch_inv_into(&xs, &mut out));
    /// assert_eq!(xs[0].mul(out[0]), KoalaBear::ONE);
    /// assert_eq!(xs[1].mul(out[1]), KoalaBear::ONE);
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
        let acc = batch_inv_prefixes(xs, out);
        let inv_all = match Self(acc).try_inv() {
            Some(v) => v,
            None => return false,
        };
        let mut inv_acc = inv_all.0 as u64;
        let mut j = n;
        while j >= 5 && j <= n {
            let x0 = xs[j - 1].0 as u64;
            out[j - 1] = Self(((out[j - 1].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
            inv_acc = inv_acc.wrapping_mul(x0) % P64;

            let x1 = xs[j - 2].0 as u64;
            out[j - 2] = Self(((out[j - 2].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
            inv_acc = inv_acc.wrapping_mul(x1) % P64;

            let x2 = xs[j - 3].0 as u64;
            out[j - 3] = Self(((out[j - 3].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
            inv_acc = inv_acc.wrapping_mul(x2) % P64;

            let x3 = xs[j - 4].0 as u64;
            out[j - 4] = Self(((out[j - 4].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
            inv_acc = inv_acc.wrapping_mul(x3) % P64;

            j -= 4;
        }
        while j > 1 && j <= n {
            let xj = xs[j - 1].0 as u64;
            out[j - 1] = Self(((out[j - 1].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
            inv_acc = inv_acc.wrapping_mul(xj) % P64;
            j -= 1;
        }
        out[0] = Self(inv_acc as u32);
        true
    }

    /// Evaluate `coeffs[0] + coeffs[1] * x + ... + coeffs[n - 1] * x^(n - 1)`
    /// via 4-step Horner accumulation (four products plus the constant term
    /// stay below `4 (P - 1)^2 + (P - 1) < 2^64`). Returns `ZERO` for an
    /// empty slice.
    ///
    /// ```
    /// use solmath_fields::KoalaBear;
    /// let coeffs = [KoalaBear::reduce(1), KoalaBear::reduce(2), KoalaBear::reduce(3)];
    /// assert_eq!(KoalaBear::eval_poly(&coeffs, KoalaBear::reduce(5)).get(), 86);
    /// ```
    pub fn eval_poly(mut coeffs: &[Self], x: Self) -> Self {
        let x1 = x.0 as u64;
        let mut acc = 0u64;
        if coeffs.len() >= 4 {
            let x2 = x1.wrapping_mul(x1) % P64;
            let x3 = x2.wrapping_mul(x1) % P64;
            let x4 = x2.wrapping_mul(x2) % P64;
            while coeffs.len() >= 4 {
                let k = coeffs.len().wrapping_sub(4);
                let tail = &coeffs[k..];
                acc = acc
                    .wrapping_mul(x4)
                    .wrapping_add((tail[3].0 as u64).wrapping_mul(x3))
                    .wrapping_add((tail[2].0 as u64).wrapping_mul(x2))
                    .wrapping_add((tail[1].0 as u64).wrapping_mul(x1))
                    .wrapping_add(tail[0].0 as u64)
                    % P64;
                coeffs = &coeffs[..k];
            }
        }
        let mut i = coeffs.len();
        while i > 0 {
            i = i.wrapping_sub(1);
            acc = acc.wrapping_mul(x1).wrapping_add(coeffs[i].0 as u64) % P64;
        }
        Self(acc as u32)
    }

    /// Decode four little-endian bytes, rejecting values that are not below `P`.
    #[must_use = "returns None on wrong length or non-canonical input"]
    #[inline(always)]
    pub const fn from_le_bytes(b: [u8; 4]) -> Option<Self> {
        Self::new(u32::from_le_bytes(b))
    }

    /// Encode the canonical residue as four little-endian bytes.
    #[inline(always)]
    pub const fn to_le_bytes(self) -> [u8; 4] {
        self.0.to_le_bytes()
    }

    /// Plonky3's Montgomery representation `x 2^32 mod P` (the integer that
    /// Plonky3 stores and hashes).
    #[inline(always)]
    pub const fn to_monty(self) -> u32 {
        (((self.0 as u64) << 32u32) % P64) as u32
    }

    /// Decode Plonky3's Montgomery representation, rejecting `m >= P`.
    #[must_use = "returns None if raw is outside the canonical range"]
    #[inline(always)]
    pub const fn from_monty(m: u32) -> Option<Self> {
        if m < P {
            Some(Self(((m as u64).wrapping_mul(R_INV as u64) % P64) as u32))
        } else {
            None
        }
    }
}

/// `2^-32 mod P`, so that `to_monty` and `from_monty` are inverse.
pub const R_INV: u32 = 0x3f01_0000;

#[inline(always)]
fn batch_inv_prefixes(xs: &[KoalaBear], prefixes: &mut [KoalaBear]) -> u32 {
    let n = xs.len();
    prefixes[0] = KoalaBear::ONE;
    let mut acc = xs[0].0 as u64;
    let mut i = 1usize;
    if n >= 4 {
        let limit = n - 3;
        while i < limit {
            let x3 = xs[i + 3].0 as u64;
            let x2 = xs[i + 2].0 as u64;
            let x1 = xs[i + 1].0 as u64;
            let x0 = xs[i].0 as u64;
            prefixes[i] = KoalaBear(acc as u32);
            acc = acc.wrapping_mul(x0) % P64;
            prefixes[i + 1] = KoalaBear(acc as u32);
            acc = acc.wrapping_mul(x1) % P64;
            prefixes[i + 2] = KoalaBear(acc as u32);
            acc = acc.wrapping_mul(x2) % P64;
            prefixes[i + 3] = KoalaBear(acc as u32);
            acc = acc.wrapping_mul(x3) % P64;
            i += 4;
        }
    }
    while i < n {
        prefixes[i] = KoalaBear(acc as u32);
        acc = acc.wrapping_mul(xs[i].0 as u64) % P64;
        i += 1;
    }
    acc as u32
}

#[inline(always)]
fn batch_inv_finish_in_place(xs: &mut [KoalaBear], prefixes: &[KoalaBear], inv_all: KoalaBear) {
    let n = xs.len();
    let mut inv_acc = inv_all.0 as u64;
    let mut j = n;
    while j >= 5 && j <= n {
        let x0 = xs[j - 1].0 as u64;
        xs[j - 1] = KoalaBear(((prefixes[j - 1].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
        inv_acc = inv_acc.wrapping_mul(x0) % P64;

        let x1 = xs[j - 2].0 as u64;
        xs[j - 2] = KoalaBear(((prefixes[j - 2].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
        inv_acc = inv_acc.wrapping_mul(x1) % P64;

        let x2 = xs[j - 3].0 as u64;
        xs[j - 3] = KoalaBear(((prefixes[j - 3].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
        inv_acc = inv_acc.wrapping_mul(x2) % P64;

        let x3 = xs[j - 4].0 as u64;
        xs[j - 4] = KoalaBear(((prefixes[j - 4].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
        inv_acc = inv_acc.wrapping_mul(x3) % P64;

        j -= 4;
    }
    while j > 1 && j <= n {
        let xj = xs[j - 1].0 as u64;
        xs[j - 1] = KoalaBear(((prefixes[j - 1].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
        inv_acc = inv_acc.wrapping_mul(xj) % P64;
        j -= 1;
    }
    xs[0] = KoalaBear(inv_acc as u32);
}

#[inline(always)]
fn pow2(mut x: KoalaBear, mut k: u32) -> KoalaBear {
    while k > 0 {
        x = x.square();
        k = k.wrapping_sub(1);
    }
    x
}

/// Degree-4 binomial extension `KoalaBear[X] / (X^4 - 3)`, matching Plonky3's
/// `BinomialExtensionField<KoalaBear, 4>`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(transparent)]
pub struct KoalaBearExt4(pub(crate) [u32; 4]);

/// Alias for [`KoalaBearExt4`].
pub type Ext4 = KoalaBearExt4;

#[allow(clippy::should_implement_trait)]
impl KoalaBearExt4 {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self([0; 4]);
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self([1, 0, 0, 0]);

    /// Build from the coordinates of `1, X, X^2, X^3`.
    #[inline(always)]
    pub const fn new(a: KoalaBear, b: KoalaBear, c: KoalaBear, d: KoalaBear) -> Self {
        Self([a.0, b.0, c.0, d.0])
    }

    /// The coordinates of `1, X, X^2, X^3`.
    #[inline(always)]
    pub const fn coords(self) -> [KoalaBear; 4] {
        [
            KoalaBear(self.0[0]),
            KoalaBear(self.0[1]),
            KoalaBear(self.0[2]),
            KoalaBear(self.0[3]),
        ]
    }

    /// Embed a base-field `KoalaBear` element into `KoalaBearExt4`.
    #[inline(always)]
    pub const fn from_base(v: KoalaBear) -> Self {
        Self([v.0, 0, 0, 0])
    }

    /// Extension-field addition.
    #[inline(always)]
    pub const fn add(self, r: Self) -> Self {
        let (a, b) = (self.0, r.0);
        Self([
            KoalaBear(a[0]).add(KoalaBear(b[0])).0,
            KoalaBear(a[1]).add(KoalaBear(b[1])).0,
            KoalaBear(a[2]).add(KoalaBear(b[2])).0,
            KoalaBear(a[3]).add(KoalaBear(b[3])).0,
        ])
    }

    /// Extension-field subtraction.
    #[inline(always)]
    pub const fn sub(self, r: Self) -> Self {
        let (a, b) = (self.0, r.0);
        Self([
            KoalaBear(a[0]).sub(KoalaBear(b[0])).0,
            KoalaBear(a[1]).sub(KoalaBear(b[1])).0,
            KoalaBear(a[2]).sub(KoalaBear(b[2])).0,
            KoalaBear(a[3]).sub(KoalaBear(b[3])).0,
        ])
    }

    /// Extension-field additive inverse.
    #[inline(always)]
    pub const fn neg(self) -> Self {
        let a = self.0;
        Self([
            KoalaBear(a[0]).neg().0,
            KoalaBear(a[1]).neg().0,
            KoalaBear(a[2]).neg().0,
            KoalaBear(a[3]).neg().0,
        ])
    }

    /// Multiplication in `KoalaBear[X] / (X^4 - 3)`. The products that wrap
    /// past `X^3` are summed (at most `3 (P - 1)^2`) and reduced before the
    /// multiplication by `W = 3`, so every intermediate stays below
    /// `4 (P - 1)^2 < 2^64`.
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
        let t0 = a1
            .wrapping_mul(b3)
            .wrapping_add(a2.wrapping_mul(b2))
            .wrapping_add(a3.wrapping_mul(b1))
            % P64;
        let c0 = a0.wrapping_mul(b0).wrapping_add(W64.wrapping_mul(t0)) % P64;
        let t1 = a2.wrapping_mul(b3).wrapping_add(a3.wrapping_mul(b2)) % P64;
        let c1 = a0
            .wrapping_mul(b1)
            .wrapping_add(a1.wrapping_mul(b0))
            .wrapping_add(W64.wrapping_mul(t1))
            % P64;
        let t2 = a3.wrapping_mul(b3) % P64;
        let c2 = a0
            .wrapping_mul(b2)
            .wrapping_add(a1.wrapping_mul(b1))
            .wrapping_add(a2.wrapping_mul(b0))
            .wrapping_add(W64.wrapping_mul(t2))
            % P64;
        let c3 = a0
            .wrapping_mul(b3)
            .wrapping_add(a1.wrapping_mul(b2))
            .wrapping_add(a2.wrapping_mul(b1))
            .wrapping_add(a3.wrapping_mul(b0))
            % P64;
        Self([c0 as u32, c1 as u32, c2 as u32, c3 as u32])
    }

    /// Squaring with twelve products and six reductions. With `wa2 = W a2`
    /// and `wa3 = W a3` reduced, every output is a sum bounded by
    /// `4 (P - 1)^2 < 2^64`.
    #[inline(always)]
    pub const fn square(self) -> Self {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let wa2 = W64.wrapping_mul(a2) % P64;
        let wa3 = W64.wrapping_mul(a3) % P64;
        let c0 = a0
            .wrapping_mul(a0)
            .wrapping_add(a1.wrapping_add(a1).wrapping_mul(wa3))
            .wrapping_add(a2.wrapping_mul(wa2))
            % P64;
        let c1 = a0.wrapping_mul(a1).wrapping_add(wa2.wrapping_mul(a3));
        let c1 = c1.wrapping_add(c1) % P64;
        let c2 = a0
            .wrapping_add(a0)
            .wrapping_mul(a2)
            .wrapping_add(a1.wrapping_mul(a1))
            .wrapping_add(wa3.wrapping_mul(a3))
            % P64;
        let c3 = a0.wrapping_mul(a3).wrapping_add(a1.wrapping_mul(a2));
        let c3 = c3.wrapping_add(c3) % P64;
        Self([c0 as u32, c1 as u32, c2 as u32, c3 as u32])
    }

    /// Multiply each coordinate by a base-field `KoalaBear` scalar.
    #[inline(always)]
    pub const fn mul_base(self, r: KoalaBear) -> Self {
        let a = self.0;
        Self([
            KoalaBear(a[0]).mul(r).0,
            KoalaBear(a[1]).mul(r).0,
            KoalaBear(a[2]).mul(r).0,
            KoalaBear(a[3]).mul(r).0,
        ])
    }

    /// Multiplicative inverse, or `None` for zero.
    ///
    /// Computes the norm into `F[Y] / (Y^2 - W)` and then into `F` in `u64`
    /// with branchless `P - x` negations; every accumulated sum stays below
    /// `4 P^2 < 2^64`.
    #[must_use = "returns None when the input is zero"]
    pub fn try_inv(self) -> Option<Self> {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let wa2 = W64.wrapping_mul(a2) % P64;
        let wa3 = W64.wrapping_mul(a3) % P64;
        let na1 = P64.wrapping_sub(a1);
        let na3 = P64.wrapping_sub(a3);
        let n0 = a0
            .wrapping_mul(a0)
            .wrapping_add(a2.wrapping_mul(wa2))
            .wrapping_add((na1 << 1u32).wrapping_mul(wa3))
            % P64;
        let n1 = (a0 << 1u32)
            .wrapping_mul(a2)
            .wrapping_add(na1.wrapping_mul(a1))
            .wrapping_add(na3.wrapping_mul(wa3))
            % P64;
        let nn1 = P64.wrapping_sub(n1);
        let norm = n0
            .wrapping_mul(n0)
            .wrapping_add(W64.wrapping_mul(nn1.wrapping_mul(n1)))
            % P64;
        let inv = match KoalaBear(norm as u32).try_inv() {
            Some(v) => v.0 as u64,
            None => return None,
        };
        let d0 = n0.wrapping_mul(inv) % P64;
        let d1 = nn1.wrapping_mul(inv) % P64;
        let wd1 = W64.wrapping_mul(d1);
        let c0 = a0.wrapping_mul(d0).wrapping_add(a2.wrapping_mul(wd1)) % P64;
        let c1 = na1.wrapping_mul(d0).wrapping_add(na3.wrapping_mul(wd1)) % P64;
        let c2 = a0.wrapping_mul(d1).wrapping_add(a2.wrapping_mul(d0)) % P64;
        let c3 = na1.wrapping_mul(d1).wrapping_add(na3.wrapping_mul(d0)) % P64;
        Some(Self([c0 as u32, c1 as u32, c2 as u32, c3 as u32]))
    }

    /// Inner product of an extension slice with a base-field slice over their
    /// common length. Four products per coordinate plus the running residue
    /// stay below `4 (P - 1)^2 + (P - 1) < 2^64`.
    ///
    /// ```
    /// use solmath_fields::{KoalaBear, KoalaBearExt4};
    /// let e = KoalaBearExt4::new(KoalaBear::reduce(1), KoalaBear::reduce(2), KoalaBear::reduce(3), KoalaBear::reduce(4));
    /// let res = KoalaBearExt4::dot_base(&[e], &[KoalaBear::reduce(5)]);
    /// assert_eq!(res, e.mul_base(KoalaBear::reduce(5)));
    /// ```
    pub fn dot_base(a: &[Self], b: &[KoalaBear]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut a = &a[..n];
        let mut b = &b[..n];
        let mut c0 = 0u64;
        let mut c1 = 0u64;
        let mut c2 = 0u64;
        let mut c3 = 0u64;
        while a.len() >= 4 && b.len() >= 4 {
            let y0 = b[0].0 as u64;
            c0 = c0.wrapping_add((a[0].0[0] as u64).wrapping_mul(y0));
            c1 = c1.wrapping_add((a[0].0[1] as u64).wrapping_mul(y0));
            c2 = c2.wrapping_add((a[0].0[2] as u64).wrapping_mul(y0));
            c3 = c3.wrapping_add((a[0].0[3] as u64).wrapping_mul(y0));
            let y1 = b[1].0 as u64;
            c0 = c0.wrapping_add((a[1].0[0] as u64).wrapping_mul(y1));
            c1 = c1.wrapping_add((a[1].0[1] as u64).wrapping_mul(y1));
            c2 = c2.wrapping_add((a[1].0[2] as u64).wrapping_mul(y1));
            c3 = c3.wrapping_add((a[1].0[3] as u64).wrapping_mul(y1));
            let y2 = b[2].0 as u64;
            c0 = c0.wrapping_add((a[2].0[0] as u64).wrapping_mul(y2));
            c1 = c1.wrapping_add((a[2].0[1] as u64).wrapping_mul(y2));
            c2 = c2.wrapping_add((a[2].0[2] as u64).wrapping_mul(y2));
            c3 = c3.wrapping_add((a[2].0[3] as u64).wrapping_mul(y2));
            let y3 = b[3].0 as u64;
            c0 = c0.wrapping_add((a[3].0[0] as u64).wrapping_mul(y3)) % P64;
            c1 = c1.wrapping_add((a[3].0[1] as u64).wrapping_mul(y3)) % P64;
            c2 = c2.wrapping_add((a[3].0[2] as u64).wrapping_mul(y3)) % P64;
            c3 = c3.wrapping_add((a[3].0[3] as u64).wrapping_mul(y3)) % P64;
            a = &a[4..];
            b = &b[4..];
        }
        let rem = if a.len() < b.len() { a.len() } else { b.len() };
        let mut i = 0usize;
        while i < rem {
            let y = b[i].0 as u64;
            c0 = c0.wrapping_add((a[i].0[0] as u64).wrapping_mul(y)) % P64;
            c1 = c1.wrapping_add((a[i].0[1] as u64).wrapping_mul(y)) % P64;
            c2 = c2.wrapping_add((a[i].0[2] as u64).wrapping_mul(y)) % P64;
            c3 = c3.wrapping_add((a[i].0[3] as u64).wrapping_mul(y)) % P64;
            i = i.wrapping_add(1);
        }
        Self([c0 as u32, c1 as u32, c2 as u32, c3 as u32])
    }

    /// Inner product of two extension slices over their common length.
    ///
    /// Accumulates the seven unreduced degree coefficients across two low-register
    /// passes (deferring multiplication by `W` to a single final reduction mod
    /// `X^4 - W`), keeping every `u64` sum below `4 (P - 1)^2 + (P - 1) < 2^64`.
    ///
    /// ```
    /// use solmath_fields::{KoalaBear, KoalaBearExt4};
    /// let x = KoalaBearExt4::new(KoalaBear::reduce(1), KoalaBear::reduce(2), KoalaBear::reduce(3), KoalaBear::reduce(4));
    /// let y = KoalaBearExt4::new(KoalaBear::reduce(5), KoalaBear::reduce(6), KoalaBear::reduce(7), KoalaBear::reduce(8));
    /// assert_eq!(KoalaBearExt4::dot_product(&[x], &[y]), x.mul(y));
    /// ```
    pub fn dot_product(a: &[Self], b: &[Self]) -> Self {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let a_eq = &a[..n];
        let b_eq = &b[..n];
        // Pass 1: degree-0, 1, 5, 6 coefficients (4 accumulators, 2 terms/mod).
        let mut d0 = 0u64;
        let mut d1 = 0u64;
        let mut d5 = 0u64;
        let mut d6 = 0u64;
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
            d0 = d0.wrapping_add(a0.wrapping_mul(b0)) % P64;
            d1 = d1
                .wrapping_add(a0.wrapping_mul(b1))
                .wrapping_add(a1.wrapping_mul(b0))
                % P64;
            let a2 = pa[0].0[2] as u64;
            let a3 = pa[0].0[3] as u64;
            let b2 = pb[0].0[2] as u64;
            let b3 = pb[0].0[3] as u64;
            d5 = d5
                .wrapping_add(a2.wrapping_mul(b3))
                .wrapping_add(a3.wrapping_mul(b2));
            d6 = d6.wrapping_add(a3.wrapping_mul(b3));
            let a2 = pa[1].0[2] as u64;
            let a3 = pa[1].0[3] as u64;
            let b2 = pb[1].0[2] as u64;
            let b3 = pb[1].0[3] as u64;
            d5 = d5
                .wrapping_add(a2.wrapping_mul(b3))
                .wrapping_add(a3.wrapping_mul(b2))
                % P64;
            d6 = d6.wrapping_add(a3.wrapping_mul(b3)) % P64;
            pa = &pa[2..];
            pb = &pb[2..];
        }
        if !pa.is_empty() && !pb.is_empty() {
            let a0 = pa[0].0[0] as u64;
            let a1 = pa[0].0[1] as u64;
            let a2 = pa[0].0[2] as u64;
            let a3 = pa[0].0[3] as u64;
            let b0 = pb[0].0[0] as u64;
            let b1 = pb[0].0[1] as u64;
            let b2 = pb[0].0[2] as u64;
            let b3 = pb[0].0[3] as u64;
            d0 = d0.wrapping_add(a0.wrapping_mul(b0)) % P64;
            d1 = d1
                .wrapping_add(a0.wrapping_mul(b1))
                .wrapping_add(a1.wrapping_mul(b0))
                % P64;
            d5 = d5
                .wrapping_add(a2.wrapping_mul(b3))
                .wrapping_add(a3.wrapping_mul(b2))
                % P64;
            d6 = d6.wrapping_add(a3.wrapping_mul(b3)) % P64;
        }
        // Pass 2: degree-2, 3, 4 coefficients (3 accumulators).
        let mut d2 = 0u64;
        let mut d3 = 0u64;
        let mut d4 = 0u64;
        let mut pa = a_eq;
        let mut pb = b_eq;
        while !pa.is_empty() && !pb.is_empty() {
            d2 = d2
                .wrapping_add((pa[0].0[0] as u64).wrapping_mul(pb[0].0[2] as u64))
                .wrapping_add((pa[0].0[1] as u64).wrapping_mul(pb[0].0[1] as u64))
                .wrapping_add((pa[0].0[2] as u64).wrapping_mul(pb[0].0[0] as u64))
                % P64;
            d3 = d3
                .wrapping_add((pa[0].0[0] as u64).wrapping_mul(pb[0].0[3] as u64))
                .wrapping_add((pa[0].0[1] as u64).wrapping_mul(pb[0].0[2] as u64))
                .wrapping_add((pa[0].0[2] as u64).wrapping_mul(pb[0].0[1] as u64))
                .wrapping_add((pa[0].0[3] as u64).wrapping_mul(pb[0].0[0] as u64))
                % P64;
            d4 = d4
                .wrapping_add((pa[0].0[1] as u64).wrapping_mul(pb[0].0[3] as u64))
                .wrapping_add((pa[0].0[2] as u64).wrapping_mul(pb[0].0[2] as u64))
                .wrapping_add((pa[0].0[3] as u64).wrapping_mul(pb[0].0[1] as u64))
                % P64;
            pa = &pa[1..];
            pb = &pb[1..];
        }
        // Single final reduction mod X^4 - W.
        let c0 = d0.wrapping_add(W64.wrapping_mul(d4)) % P64;
        let c1 = d1.wrapping_add(W64.wrapping_mul(d5)) % P64;
        let c2 = d2.wrapping_add(W64.wrapping_mul(d6)) % P64;
        Self([c0 as u32, c1 as u32, c2 as u32, d3 as u32])
    }

    /// Invert every element of `vals` in place using norm-based Montgomery
    /// batch inversion and caller-provided `scratch` (length at least
    /// `vals.len()`).
    ///
    /// Reduces all inversions to a single base-field `try_inv` on the product
    /// of the base-field norms, storing `(n0, n1, prefix, norm)` in
    /// `scratch[i]`. Requires `scratch.len() >= vals.len()` (only
    /// `scratch[..vals.len()]` is used). Returns `false` if
    /// `scratch.len() < vals.len()` or if any entry of `vals` is zero; on
    /// `false`, `vals` is unchanged and the contents of `scratch` are
    /// unspecified. Overwrites `vals` in place; for the out-of-place form that
    /// writes into a second slice, use [`KoalaBearExt4::batch_inv_into`].
    ///
    /// ```
    /// use solmath_fields::{KoalaBear, KoalaBearExt4};
    /// let e = KoalaBearExt4::new(KoalaBear::reduce(1), KoalaBear::reduce(2), KoalaBear::reduce(3), KoalaBear::reduce(4));
    /// let mut vals = [e];
    /// let mut scratch = [KoalaBearExt4::ZERO; 1];
    /// assert!(KoalaBearExt4::batch_inv(&mut vals, &mut scratch));
    /// assert_eq!(e.mul(vals[0]), KoalaBearExt4::ONE);
    /// ```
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
            let a0 = vals[i].0[0] as u64;
            let a1 = vals[i].0[1] as u64;
            let a2 = vals[i].0[2] as u64;
            let a3 = vals[i].0[3] as u64;
            let wa2 = W64.wrapping_mul(a2) % P64;
            let wa3 = W64.wrapping_mul(a3) % P64;
            let na1 = P64.wrapping_sub(a1);
            let na3 = P64.wrapping_sub(a3);
            let n0 = a0
                .wrapping_mul(a0)
                .wrapping_add(a2.wrapping_mul(wa2))
                .wrapping_add((na1 << 1u32).wrapping_mul(wa3))
                % P64;
            let n1 = (a0 << 1u32)
                .wrapping_mul(a2)
                .wrapping_add(na1.wrapping_mul(a1))
                .wrapping_add(na3.wrapping_mul(wa3))
                % P64;
            let norm = n0
                .wrapping_mul(n0)
                .wrapping_add(W64.wrapping_mul(P64.wrapping_sub(n1).wrapping_mul(n1)))
                % P64;
            scratch[i] = Self([n0 as u32, n1 as u32, acc as u32, norm as u32]);
            acc = acc.wrapping_mul(norm) % P64;
            i = i.wrapping_add(1);
        }
        let mut inv_acc = match KoalaBear(acc as u32).try_inv() {
            Some(v) => v.0 as u64,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            let n0 = scratch[j].0[0] as u64;
            let n1 = scratch[j].0[1] as u64;
            let prefix = scratch[j].0[2] as u64;
            let norm = scratch[j].0[3] as u64;
            let inv = prefix.wrapping_mul(inv_acc) % P64;
            inv_acc = inv_acc.wrapping_mul(norm) % P64;
            let d0 = n0.wrapping_mul(inv) % P64;
            let d1 = P64.wrapping_sub(n1).wrapping_mul(inv) % P64;
            let wd1 = W64.wrapping_mul(d1);
            let a0 = vals[j].0[0] as u64;
            let na1 = P64.wrapping_sub(vals[j].0[1] as u64);
            let a2 = vals[j].0[2] as u64;
            let na3 = P64.wrapping_sub(vals[j].0[3] as u64);
            let c0 = a0.wrapping_mul(d0).wrapping_add(a2.wrapping_mul(wd1)) % P64;
            let c1 = na1.wrapping_mul(d0).wrapping_add(na3.wrapping_mul(wd1)) % P64;
            let c2 = a0.wrapping_mul(d1).wrapping_add(a2.wrapping_mul(d0)) % P64;
            let c3 = na1.wrapping_mul(d1).wrapping_add(na3.wrapping_mul(d0)) % P64;
            vals[j] = Self([c0 as u32, c1 as u32, c2 as u32, c3 as u32]);
        }
        true
    }

    /// Norm-based Montgomery batch inversion into `out`, using `out` itself to
    /// hold the intermediate `(n0, n1, prefix, norm)` values during the forward
    /// pass (no extra scratch slice, no heap).
    ///
    /// Requires `out.len() == xs.len()`. Returns `false` if `out.len() != xs.len()`
    /// or if any entry of `xs` is zero; on `false`, `xs` is unchanged and the
    /// contents of `out` are unspecified. Writes the inverses into `out` and
    /// leaves `xs` unchanged on `true`; for the in-place form that overwrites
    /// its first argument, use [`KoalaBearExt4::batch_inv`].
    ///
    /// ```
    /// use solmath_fields::{KoalaBear, KoalaBearExt4};
    /// let e = KoalaBearExt4::new(KoalaBear::reduce(1), KoalaBear::reduce(2), KoalaBear::reduce(3), KoalaBear::reduce(4));
    /// let xs = [e];
    /// let mut out = [KoalaBearExt4::ZERO; 1];
    /// assert!(KoalaBearExt4::batch_inv_into(&xs, &mut out));
    /// assert_eq!(xs[0].mul(out[0]), KoalaBearExt4::ONE);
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
            let a0 = xs[i].0[0] as u64;
            let a1 = xs[i].0[1] as u64;
            let a2 = xs[i].0[2] as u64;
            let a3 = xs[i].0[3] as u64;
            let wa2 = W64.wrapping_mul(a2) % P64;
            let wa3 = W64.wrapping_mul(a3) % P64;
            let na1 = P64.wrapping_sub(a1);
            let na3 = P64.wrapping_sub(a3);
            let n0 = a0
                .wrapping_mul(a0)
                .wrapping_add(a2.wrapping_mul(wa2))
                .wrapping_add((na1 << 1u32).wrapping_mul(wa3))
                % P64;
            let n1 = (a0 << 1u32)
                .wrapping_mul(a2)
                .wrapping_add(na1.wrapping_mul(a1))
                .wrapping_add(na3.wrapping_mul(wa3))
                % P64;
            let norm = n0
                .wrapping_mul(n0)
                .wrapping_add(W64.wrapping_mul(P64.wrapping_sub(n1).wrapping_mul(n1)))
                % P64;
            out[i] = Self([n0 as u32, n1 as u32, acc as u32, norm as u32]);
            acc = acc.wrapping_mul(norm) % P64;
            i = i.wrapping_add(1);
        }
        let mut inv_acc = match KoalaBear(acc as u32).try_inv() {
            Some(v) => v.0 as u64,
            None => return false,
        };
        let mut j = n;
        while j > 0 {
            j = j.wrapping_sub(1);
            let n0 = out[j].0[0] as u64;
            let n1 = out[j].0[1] as u64;
            let prefix = out[j].0[2] as u64;
            let norm = out[j].0[3] as u64;
            let inv = prefix.wrapping_mul(inv_acc) % P64;
            inv_acc = inv_acc.wrapping_mul(norm) % P64;
            let d0 = n0.wrapping_mul(inv) % P64;
            let d1 = P64.wrapping_sub(n1).wrapping_mul(inv) % P64;
            let wd1 = W64.wrapping_mul(d1);
            let a0 = xs[j].0[0] as u64;
            let na1 = P64.wrapping_sub(xs[j].0[1] as u64);
            let a2 = xs[j].0[2] as u64;
            let na3 = P64.wrapping_sub(xs[j].0[3] as u64);
            let c0 = a0.wrapping_mul(d0).wrapping_add(a2.wrapping_mul(wd1)) % P64;
            let c1 = na1.wrapping_mul(d0).wrapping_add(na3.wrapping_mul(wd1)) % P64;
            let c2 = a0.wrapping_mul(d1).wrapping_add(a2.wrapping_mul(d0)) % P64;
            let c3 = na1.wrapping_mul(d1).wrapping_add(na3.wrapping_mul(d0)) % P64;
            out[j] = Self([c0 as u32, c1 as u32, c2 as u32, c3 as u32]);
        }
        true
    }

    /// Evaluate `coeffs[0] + coeffs[1] * x + ... + coeffs[n - 1] * x^(n - 1)`
    /// via Horner's method with pre-scaled `W * x` coordinates and fused
    /// addition. Returns `ZERO` for an empty slice.
    ///
    /// ```
    /// use solmath_fields::{KoalaBear, KoalaBearExt4};
    /// let c0 = KoalaBearExt4::from_base(KoalaBear::reduce(1));
    /// let c1 = KoalaBearExt4::from_base(KoalaBear::reduce(2));
    /// let x = KoalaBearExt4::from_base(KoalaBear::reduce(5));
    /// assert_eq!(KoalaBearExt4::eval_poly(&[c0, c1], x), KoalaBearExt4::from_base(KoalaBear::reduce(11)));
    /// ```
    #[inline(never)]
    pub fn eval_poly(coeffs: &[Self], x: Self) -> Self {
        let b0 = x.0[0] as u64;
        let b1 = x.0[1] as u64;
        let b2 = x.0[2] as u64;
        let b3 = x.0[3] as u64;
        let wb1 = W64.wrapping_mul(b1) % P64;
        let wb2 = W64.wrapping_mul(b2) % P64;
        let wb3 = W64.wrapping_mul(b3) % P64;
        let mut a0 = 0u64;
        let mut a1 = 0u64;
        let mut a2 = 0u64;
        let mut a3 = 0u64;
        let mut i = coeffs.len();
        while i > 0 {
            i = i.wrapping_sub(1);
            let d = coeffs[i].0;
            let c0 = a0
                .wrapping_mul(b0)
                .wrapping_add(a1.wrapping_mul(wb3))
                .wrapping_add(a2.wrapping_mul(wb2))
                .wrapping_add(a3.wrapping_mul(wb1))
                .wrapping_add(d[0] as u64)
                % P64;
            let c1 = a0
                .wrapping_mul(b1)
                .wrapping_add(a1.wrapping_mul(b0))
                .wrapping_add(a2.wrapping_mul(wb3))
                .wrapping_add(a3.wrapping_mul(wb2))
                .wrapping_add(d[1] as u64)
                % P64;
            let c2 = a0
                .wrapping_mul(b2)
                .wrapping_add(a1.wrapping_mul(b1))
                .wrapping_add(a2.wrapping_mul(b0))
                .wrapping_add(a3.wrapping_mul(wb3))
                .wrapping_add(d[2] as u64)
                % P64;
            let c3 = a0
                .wrapping_mul(b3)
                .wrapping_add(a1.wrapping_mul(b2))
                .wrapping_add(a2.wrapping_mul(b1))
                .wrapping_add(a3.wrapping_mul(b0))
                .wrapping_add(d[3] as u64)
                % P64;
            a0 = c0;
            a1 = c1;
            a2 = c2;
            a3 = c3;
        }
        Self([a0 as u32, a1 as u32, a2 as u32, a3 as u32])
    }

    /// Decode 16 little-endian bytes, rejecting non-canonical limbs.
    #[must_use = "returns None on wrong length or non-canonical input"]
    #[inline(always)]
    pub const fn from_le_bytes(b: &[u8; 16]) -> Option<Self> {
        let a = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
        let c = u32::from_le_bytes([b[4], b[5], b[6], b[7]]);
        let d = u32::from_le_bytes([b[8], b[9], b[10], b[11]]);
        let e = u32::from_le_bytes([b[12], b[13], b[14], b[15]]);
        if a < P && c < P && d < P && e < P {
            Some(Self([a, c, d, e]))
        } else {
            None
        }
    }

    /// Encode the four canonical coordinates as 16 little-endian bytes.
    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0..4].copy_from_slice(&self.0[0].to_le_bytes());
        out[4..8].copy_from_slice(&self.0[1].to_le_bytes());
        out[8..12].copy_from_slice(&self.0[2].to_le_bytes());
        out[12..16].copy_from_slice(&self.0[3].to_le_bytes());
        out
    }
}

/// Unpacked `[u64; 4]` form of [`KoalaBearExt4`] for hot loops.
///
/// Keeping coordinates in 64-bit limbs eliminates `lsh64; rsh64` loop-header
/// zero-extensions on sBPF while retaining canonical `< P` limbs and
/// `overflow-checks`-independent wrapping arithmetic. Narrow back to
/// [`KoalaBearExt4`] with [`KoalaBearExt4Wide::to_ext4`] at slice or wire
/// boundaries.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(transparent)]
pub struct KoalaBearExt4Wide(pub(crate) [u64; 4]);

/// Alias for [`KoalaBearExt4Wide`].
pub type Ext4Wide = KoalaBearExt4Wide;

#[allow(clippy::should_implement_trait)]
impl KoalaBearExt4Wide {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self([0; 4]);
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self([1, 0, 0, 0]);

    /// Construct from four canonical `u64` coordinates strictly below `P`;
    /// returns `None` if any coordinate is `>= P`.
    #[must_use = "returns None on non-canonical or invalid input"]
    #[inline(always)]
    pub const fn new(a: u64, b: u64, c: u64, d: u64) -> Option<Self> {
        if a < P64 && b < P64 && c < P64 && d < P64 {
            Some(Self([a, b, c, d]))
        } else {
            None
        }
    }

    /// The four canonical `u64` coordinates, each strictly below `P`.
    #[inline(always)]
    pub const fn coords(self) -> [u64; 4] {
        self.0
    }

    /// Widen a packed [`KoalaBearExt4`] into four canonical `u64` limbs.
    #[inline(always)]
    pub const fn from_ext4(x: KoalaBearExt4) -> Self {
        Self([x.0[0] as u64, x.0[1] as u64, x.0[2] as u64, x.0[3] as u64])
    }

    /// Narrow back to a packed [`KoalaBearExt4`].
    #[inline(always)]
    pub const fn to_ext4(self) -> KoalaBearExt4 {
        KoalaBearExt4([
            self.0[0] as u32,
            self.0[1] as u32,
            self.0[2] as u32,
            self.0[3] as u32,
        ])
    }

    /// Embed a base-field [`KoalaBear`] element into `KoalaBearExt4Wide`.
    #[inline(always)]
    pub const fn from_base(v: KoalaBear) -> Self {
        Self([v.0 as u64, 0, 0, 0])
    }

    /// Extension-field addition on canonical `< P` limbs.
    #[inline(always)]
    pub const fn add(self, r: Self) -> Self {
        let (a, b) = (self.0, r.0);
        Self([
            a[0].wrapping_add(b[0]).wrapping_add(P64) % P64,
            a[1].wrapping_add(b[1]).wrapping_add(P64) % P64,
            a[2].wrapping_add(b[2]).wrapping_add(P64) % P64,
            a[3].wrapping_add(b[3]).wrapping_add(P64) % P64,
        ])
    }

    /// Extension-field subtraction on canonical `< P` limbs.
    #[inline(always)]
    pub const fn sub(self, r: Self) -> Self {
        let (a, b) = (self.0, r.0);
        Self([
            a[0].wrapping_add(2 * P64).wrapping_sub(b[0]) % P64,
            a[1].wrapping_add(2 * P64).wrapping_sub(b[1]) % P64,
            a[2].wrapping_add(2 * P64).wrapping_sub(b[2]) % P64,
            a[3].wrapping_add(2 * P64).wrapping_sub(b[3]) % P64,
        ])
    }

    /// Extension-field additive inverse on canonical `< P` limbs.
    #[inline(always)]
    pub const fn neg(self) -> Self {
        let a = self.0;
        Self([
            P64.wrapping_sub(a[0]) % P64,
            P64.wrapping_sub(a[1]) % P64,
            P64.wrapping_sub(a[2]) % P64,
            P64.wrapping_sub(a[3]) % P64,
        ])
    }

    /// Multiplication in `KoalaBear[X] / (X^4 - 3)` on canonical `< P` limbs.
    #[inline(always)]
    pub const fn mul(self, r: Self) -> Self {
        let a0 = self.0[0];
        let a1 = self.0[1];
        let a2 = self.0[2];
        let a3 = self.0[3];
        let b0 = r.0[0];
        let b1 = r.0[1];
        let b2 = r.0[2];
        let b3 = r.0[3];
        let t0 = a1
            .wrapping_mul(b3)
            .wrapping_add(a2.wrapping_mul(b2))
            .wrapping_add(a3.wrapping_mul(b1))
            % P64;
        let c0 = a0.wrapping_mul(b0).wrapping_add(W64.wrapping_mul(t0)) % P64;
        let t1 = a2.wrapping_mul(b3).wrapping_add(a3.wrapping_mul(b2)) % P64;
        let c1 = a0
            .wrapping_mul(b1)
            .wrapping_add(a1.wrapping_mul(b0))
            .wrapping_add(W64.wrapping_mul(t1))
            % P64;
        let t2 = a3.wrapping_mul(b3) % P64;
        let c2 = a0
            .wrapping_mul(b2)
            .wrapping_add(a1.wrapping_mul(b1))
            .wrapping_add(a2.wrapping_mul(b0))
            .wrapping_add(W64.wrapping_mul(t2))
            % P64;
        let c3 = a0
            .wrapping_mul(b3)
            .wrapping_add(a1.wrapping_mul(b2))
            .wrapping_add(a2.wrapping_mul(b1))
            .wrapping_add(a3.wrapping_mul(b0))
            % P64;
        Self([c0, c1, c2, c3])
    }

    /// Squaring in `KoalaBear[X] / (X^4 - 3)` on canonical `< P` limbs.
    #[inline(always)]
    pub const fn square(self) -> Self {
        let a0 = self.0[0];
        let a1 = self.0[1];
        let a2 = self.0[2];
        let a3 = self.0[3];
        let wa2 = W64.wrapping_mul(a2) % P64;
        let wa3 = W64.wrapping_mul(a3) % P64;
        let c0 = a0
            .wrapping_mul(a0)
            .wrapping_add(a1.wrapping_add(a1).wrapping_mul(wa3))
            .wrapping_add(a2.wrapping_mul(wa2))
            % P64;
        let c1 = a0.wrapping_mul(a1).wrapping_add(wa2.wrapping_mul(a3));
        let c1 = c1.wrapping_add(c1) % P64;
        let c2 = a0
            .wrapping_add(a0)
            .wrapping_mul(a2)
            .wrapping_add(a1.wrapping_mul(a1))
            .wrapping_add(wa3.wrapping_mul(a3))
            % P64;
        let c3 = a0.wrapping_mul(a3).wrapping_add(a1.wrapping_mul(a2));
        let c3 = c3.wrapping_add(c3) % P64;
        Self([c0, c1, c2, c3])
    }

    /// Multiply each coordinate by a canonical `u64` base-field scalar `r`.
    ///
    /// Requires `r < P` (valid for any `r` with `(P - 1) * r < 2^64`).
    #[inline(always)]
    pub const fn mul_base(self, r: u64) -> Self {
        let a = self.0;
        Self([
            a[0].wrapping_mul(r) % P64,
            a[1].wrapping_mul(r) % P64,
            a[2].wrapping_mul(r) % P64,
            a[3].wrapping_mul(r) % P64,
        ])
    }
}
