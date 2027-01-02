//! Mersenne-31 prime field (`p = 2^31 - 1`).

/// The Mersenne prime `2^31 - 1`.
pub const P: u32 = 0x7fff_ffff;

/// Unreduced 64-bit lane constants for Mersenne-31 (`p = 2^31 - 1`).
///
/// Downstream hash functions and verifiers that keep M31 state in `u64` lanes
/// can pair [`P64`] with [`M31::add_wide`](super::M31::add_wide),
/// [`M31::sub_wide`](super::M31::sub_wide), [`M31::mul_wide`](super::M31::mul_wide),
/// [`M31::reduce`](super::M31::reduce), and
/// [`M31::from_canonical`](super::M31::from_canonical).
pub mod lanes {
    /// The Mersenne prime `2^31 - 1` (`0x7fff_ffff`).
    pub use super::P;

    /// The Mersenne prime `2^31 - 1` widened to `u64` for 64-bit lane arithmetic.
    pub const P64: u64 = super::P as u64;
}

use lanes::P64;

/// An element of the base field, always stored canonically in `[0, P)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(transparent)]
pub struct M31(pub(crate) u32);

#[allow(clippy::should_implement_trait)]
impl M31 {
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
    /// Accepts `x` in `[0, P)` and returns a canonical `M31` in `[0, P)` with
    /// `self.get() == x` at zero runtime cost in release builds. Panics in debug
    /// builds (`cfg(debug_assertions)`) if `x >= P`.
    ///
    /// Passing `x >= P` is a contract violation; results computed from the
    /// returned value can be wrong, some functions can panic when overflow
    /// checks are on, and other functions' documented guarantees no longer
    /// hold. Passing `x >= P` can never cause memory unsafety.
    ///
    /// ```
    /// use solmath_fields::{M31, P};
    /// let x = M31::from_canonical(P - 1);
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

    /// Field addition `(self + rhs) mod P`.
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
    ///
    /// Because `P = 2^31 - 1`, every canonical `x < P` satisfies
    /// `x ^ P = P - x`, so reducing `(self.0 as u64) ^ P64` maps `0` to `0`
    /// and every non-zero `x` to `P - x` in two sBPF instructions.
    #[inline(always)]
    pub const fn neg(self) -> Self {
        Self::reduce((self.0 as u64) ^ P64)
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

    /// Field doubling `2 * self mod P`. Accepts any canonical `M31` (`< P`)
    /// and returns a canonical `M31` strictly below `P`.
    ///
    /// ```
    /// use solmath_fields::{M31, P};
    /// assert_eq!(M31::reduce(7).double().get(), 14);
    /// assert_eq!(M31::reduce(P as u64 - 1).double().get(), P - 2);
    /// ```
    #[inline(always)]
    pub const fn double(self) -> Self {
        self.add(self)
    }

    /// Inner product over the common length of `a` and `b`. Four products
    /// and the running residue are summed before each reduction, which keeps
    /// the sum below `4 (P - 1)^2 + P < 2^64`.
    ///
    /// ```
    /// use solmath_fields::M31;
    /// let a = [M31::reduce(2), M31::reduce(3)];
    /// let b = [M31::reduce(4), M31::reduce(5)];
    /// assert_eq!(M31::dot_product(&a, &b).get(), 23);
    /// ```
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
        let mut i = 0usize;
        while i < a.len() && i < b.len() {
            acc = acc.wrapping_add((a[i].0 as u64).wrapping_mul(b[i].0 as u64)) % P64;
            i = i.wrapping_add(1);
        }
        Self(acc as u32)
    }

    /// Sum of a slice with one `mod64` reduction per `1_048_576` terms.
    /// Processes thirty-two elements per loop step; within each chunk the unreduced
    /// accumulator stays below `(1_048_576 + 1) * (P - 1) < 2^52 < 2^64`.
    ///
    /// ```
    /// use solmath_fields::M31;
    /// let xs = [M31::reduce(10), M31::reduce(20), M31::reduce(30)];
    /// assert_eq!(M31::sum(&xs).get(), 60);
    /// ```
    pub fn sum(mut xs: &[Self]) -> Self {
        let mut acc = 0u64;
        while !xs.is_empty() {
            let chunk_len = if xs.len() > 1_048_576 {
                1_048_576
            } else {
                xs.len()
            };
            let mut s = &xs[..chunk_len];
            while s.len() >= 32 {
                acc = sum16(acc, s);
                acc = sum16(acc, &s[16..]);
                s = &s[32..];
            }
            let mut i = 0usize;
            while i < s.len() {
                acc = acc.wrapping_add(s[i].0 as u64);
                i = i.wrapping_add(1);
            }
            acc %= P64;
            xs = &xs[chunk_len..];
        }
        Self(acc as u32)
    }

    /// Evaluate the polynomial `coeffs[0] + coeffs[1] x + ... + coeffs[n - 1] x^(n - 1)`
    /// using degree-4 Horner blocks with one `mod64` per four coefficients
    /// (`4 (P - 1)^2 + (P - 1) < 2^64`). Returns `M31::ZERO` on an empty slice.
    ///
    /// ```
    /// use solmath_fields::M31;
    /// let coeffs = [M31::reduce(1), M31::reduce(2), M31::reduce(3)];
    /// assert_eq!(M31::eval_poly(&coeffs, M31::reduce(5)).get(), 86);
    /// ```
    pub fn eval_poly(mut coeffs: &[Self], x: Self) -> Self {
        if coeffs.is_empty() {
            return Self::ZERO;
        }
        let x1 = x.0 as u64;
        let x2 = x1.wrapping_mul(x1) % P64;
        let x3 = x2.wrapping_mul(x1) % P64;
        let x4 = x2.wrapping_mul(x2) % P64;
        let mut acc = 0u64;
        while coeffs.len() >= 4 {
            let base = coeffs.len().wrapping_sub(4);
            let t = &coeffs[base..];
            acc = acc
                .wrapping_mul(x4)
                .wrapping_add((t[3].0 as u64).wrapping_mul(x3))
                .wrapping_add((t[2].0 as u64).wrapping_mul(x2))
                .wrapping_add((t[1].0 as u64).wrapping_mul(x1))
                .wrapping_add(t[0].0 as u64)
                % P64;
            coeffs = &coeffs[..base];
        }
        let mut i = coeffs.len();
        while i > 0 {
            i = i.wrapping_sub(1);
            acc = acc.wrapping_mul(x1).wrapping_add(coeffs[i].0 as u64) % P64;
        }
        Self(acc as u32)
    }

    /// Montgomery batch inversion into `out`, using one [`M31::try_inv`] and
    /// `3 (n - 1)` multiplications with `out` itself as scratch space (no heap).
    ///
    /// Requires `out.len() == xs.len()`. Returns `false` if `out.len() != xs.len()`
    /// or if any entry of `xs` is zero; on `false`, `xs` is unchanged and the
    /// contents of `out` are unspecified. Writes the inverses into `out` and
    /// leaves `xs` unchanged on `true`; for the in-place form that overwrites
    /// its first argument, use [`M31::batch_inv`].
    ///
    /// ```
    /// use solmath_fields::M31;
    /// let xs = [M31::reduce(3), M31::reduce(7)];
    /// let mut out = [M31::ZERO; 2];
    /// assert!(M31::batch_inv_into(&xs, &mut out));
    /// assert_eq!(xs[0].mul(out[0]), M31::ONE);
    /// assert_eq!(xs[1].mul(out[1]), M31::ONE);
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

    /// In-place Montgomery batch inversion using caller-provided `scratch`,
    /// with one [`M31::try_inv`] and `3 (n - 1)` multiplications (no heap).
    ///
    /// Requires `scratch.len() >= vals.len()` (only `scratch[..vals.len()]` is
    /// used). Returns `false` if `scratch.len() < vals.len()` or if any entry of
    /// `vals` is zero; on `false`, `vals` is unchanged and the contents of
    /// `scratch` are unspecified. Overwrites `vals` in place; for the
    /// out-of-place form that writes into a second slice, use
    /// [`M31::batch_inv_into`].
    ///
    /// ```
    /// use solmath_fields::M31;
    /// let orig = [M31::reduce(3), M31::reduce(7)];
    /// let mut vals = orig;
    /// let mut scratch = [M31::ZERO; 2];
    /// assert!(M31::batch_inv(&mut vals, &mut scratch));
    /// assert_eq!(orig[0].mul(vals[0]), M31::ONE);
    /// assert_eq!(orig[1].mul(vals[1]), M31::ONE);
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

    /// Multiplicative inverse, or `None` for zero.
    ///
    /// Uses a fixed 37-multiplication addition chain for
    /// `P - 2 = 2^31 - 3 = (2^28 - 1) * 8 + 5` (30 squarings and 7
    /// multiplications); the only data-dependent branch is the zero test.
    #[must_use = "returns None when the input is zero"]
    pub fn try_inv(self) -> Option<Self> {
        if self.0 == 0 {
            return None;
        }
        let x2 = self.square();
        let x4 = x2.square();
        let x5 = x4.mul(self);
        let p1 = x5.square().mul(x5); // x^15 = x^(2^4 - 1)
        let p2 = pow2(p1, 4).mul(p1); // x^(2^8 - 1)
        let p3 = pow2(p2, 4).mul(p1); // x^(2^12 - 1)
        let p6 = pow2(p3, 12).mul(p3); // x^(2^24 - 1)
        let p7 = pow2(p6, 4).mul(p1); // x^(2^28 - 1)
        Some(pow2(p7, 3).mul(x5)) // x^(2^31 - 3)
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
}

#[inline(always)]
fn sum16(acc: u64, s: &[M31]) -> u64 {
    acc.wrapping_add(s[0].0 as u64)
        .wrapping_add(s[1].0 as u64)
        .wrapping_add(s[2].0 as u64)
        .wrapping_add(s[3].0 as u64)
        .wrapping_add(s[4].0 as u64)
        .wrapping_add(s[5].0 as u64)
        .wrapping_add(s[6].0 as u64)
        .wrapping_add(s[7].0 as u64)
        .wrapping_add(s[8].0 as u64)
        .wrapping_add(s[9].0 as u64)
        .wrapping_add(s[10].0 as u64)
        .wrapping_add(s[11].0 as u64)
        .wrapping_add(s[12].0 as u64)
        .wrapping_add(s[13].0 as u64)
        .wrapping_add(s[14].0 as u64)
        .wrapping_add(s[15].0 as u64)
}

#[inline(always)]
fn batch_inv_prefixes(xs: &[M31], prefixes: &mut [M31]) -> u32 {
    let n = xs.len();
    prefixes[0] = M31::ONE;
    let mut acc = xs[0].0 as u64;
    let mut i = 1usize;
    if n >= 4 {
        let limit = n - 3;
        while i < limit {
            let x3 = xs[i + 3].0 as u64;
            let x2 = xs[i + 2].0 as u64;
            let x1 = xs[i + 1].0 as u64;
            let x0 = xs[i].0 as u64;
            prefixes[i] = M31(acc as u32);
            acc = acc.wrapping_mul(x0) % P64;
            prefixes[i + 1] = M31(acc as u32);
            acc = acc.wrapping_mul(x1) % P64;
            prefixes[i + 2] = M31(acc as u32);
            acc = acc.wrapping_mul(x2) % P64;
            prefixes[i + 3] = M31(acc as u32);
            acc = acc.wrapping_mul(x3) % P64;
            i += 4;
        }
    }
    while i < n {
        prefixes[i] = M31(acc as u32);
        acc = acc.wrapping_mul(xs[i].0 as u64) % P64;
        i += 1;
    }
    acc as u32
}

#[inline(always)]
fn batch_inv_finish_in_place(xs: &mut [M31], prefixes: &[M31], inv_all: M31) {
    let n = xs.len();
    let mut inv_acc = inv_all.0 as u64;
    let mut j = n;
    while j >= 5 && j <= n {
        let x0 = xs[j - 1].0 as u64;
        xs[j - 1] = M31(((prefixes[j - 1].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
        inv_acc = inv_acc.wrapping_mul(x0) % P64;

        let x1 = xs[j - 2].0 as u64;
        xs[j - 2] = M31(((prefixes[j - 2].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
        inv_acc = inv_acc.wrapping_mul(x1) % P64;

        let x2 = xs[j - 3].0 as u64;
        xs[j - 3] = M31(((prefixes[j - 3].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
        inv_acc = inv_acc.wrapping_mul(x2) % P64;

        let x3 = xs[j - 4].0 as u64;
        xs[j - 4] = M31(((prefixes[j - 4].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
        inv_acc = inv_acc.wrapping_mul(x3) % P64;

        j -= 4;
    }
    while j > 1 && j <= n {
        let xj = xs[j - 1].0 as u64;
        xs[j - 1] = M31(((prefixes[j - 1].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
        inv_acc = inv_acc.wrapping_mul(xj) % P64;
        j -= 1;
    }
    xs[0] = M31(inv_acc as u32);
}

#[inline(always)]
fn pow2(mut x: M31, mut k: u32) -> M31 {
    while k > 0 {
        x = x.square();
        k = k.wrapping_sub(1);
    }
    x
}
