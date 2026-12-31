/// The Mersenne prime `2^31 - 1`.
pub const P: u32 = 0x7fff_ffff;
pub(crate) const P64: u64 = P as u64;

/// An element of the base field, always stored canonically in `[0, P)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(transparent)]
pub struct M31(pub(crate) u32);

#[allow(clippy::should_implement_trait)]
impl M31 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    /// Accept an integer already below `P`; `None` otherwise.
    #[inline(always)]
    pub const fn new(x: u32) -> Option<Self> {
        if x < P {
            Some(Self(x))
        } else {
            None
        }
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

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self::reduce((self.0 as u64).wrapping_add(rhs.0 as u64).wrapping_add(P64))
    }

    #[inline(always)]
    pub const fn sub(self, rhs: Self) -> Self {
        Self::reduce((self.0 as u64).wrapping_add(2 * P64).wrapping_sub(rhs.0 as u64))
    }

    #[inline(always)]
    pub const fn neg(self) -> Self {
        Self::reduce(P64.wrapping_sub(self.0 as u64))
    }

    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        Self::reduce((self.0 as u64).wrapping_mul(rhs.0 as u64))
    }

    #[inline(always)]
    pub const fn square(self) -> Self {
        self.mul(self)
    }

    /// Inner product over the common length of `a` and `b`. Four products
    /// and the running residue are summed before each reduction, which keeps
    /// the sum below `4 (P - 1)^2 + P < 2^64`.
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
    /// Processes sixteen elements per loop step; within each chunk the unreduced
    /// accumulator stays below `(1_048_576 + 1) * (P - 1) < 2^52 < 2^64`.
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
                acc = acc
                    .wrapping_add(s[0].0 as u64)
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
                    .wrapping_add(s[16].0 as u64)
                    .wrapping_add(s[17].0 as u64)
                    .wrapping_add(s[18].0 as u64)
                    .wrapping_add(s[19].0 as u64)
                    .wrapping_add(s[20].0 as u64)
                    .wrapping_add(s[21].0 as u64)
                    .wrapping_add(s[22].0 as u64)
                    .wrapping_add(s[23].0 as u64)
                    .wrapping_add(s[24].0 as u64)
                    .wrapping_add(s[25].0 as u64)
                    .wrapping_add(s[26].0 as u64)
                    .wrapping_add(s[27].0 as u64)
                    .wrapping_add(s[28].0 as u64)
                    .wrapping_add(s[29].0 as u64)
                    .wrapping_add(s[30].0 as u64)
                    .wrapping_add(s[31].0 as u64);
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
            acc = acc
                .wrapping_mul(x1)
                .wrapping_add(coeffs[i].0 as u64)
                % P64;
        }
        Self(acc as u32)
    }

    /// Montgomery batch inversion into `out` (`out.len() == xs.len()`), using
    /// one [`M31::try_inv`] and `3 (n - 1)` multiplications with `out` itself as
    /// scratch space (no heap). Returns `false` if lengths differ or any entry
    /// of `xs` is zero.
    pub fn batch_inv(xs: &[Self], out: &mut [Self]) -> bool {
        let n = xs.len();
        if out.len() != n {
            return false;
        }
        if n == 0 {
            return true;
        }
        let xs = &xs[..n];
        let out = &mut out[..n];
        out[0] = Self::ONE;
        let mut acc = xs[0].0 as u64;
        let mut i = 1usize;
        if n >= 4 {
            let limit = n - 3;
            while i < limit {
                let x3 = xs[i + 3].0 as u64;
                let x2 = xs[i + 2].0 as u64;
                let x1 = xs[i + 1].0 as u64;
                let x0 = xs[i].0 as u64;
                out[i] = Self(acc as u32);
                acc = acc.wrapping_mul(x0) % P64;
                out[i + 1] = Self(acc as u32);
                acc = acc.wrapping_mul(x1) % P64;
                out[i + 2] = Self(acc as u32);
                acc = acc.wrapping_mul(x2) % P64;
                out[i + 3] = Self(acc as u32);
                acc = acc.wrapping_mul(x3) % P64;
                i += 4;
            }
        }
        while i < n {
            out[i] = Self(acc as u32);
            acc = acc.wrapping_mul(xs[i].0 as u64) % P64;
            i += 1;
        }
        let inv_all = match Self(acc as u32).try_inv() {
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

    /// In-place Montgomery batch inversion using caller-provided `scratch`
    /// (`scratch.len() >= xs.len()`), with one [`M31::try_inv`] and `3 (n - 1)`
    /// multiplications (no heap). Returns `false` (leaving `xs` unchanged) if
    /// `scratch` is too short or any entry of `xs` is zero.
    pub fn batch_inv_in_place(xs: &mut [Self], scratch: &mut [Self]) -> bool {
        let n = xs.len();
        if scratch.len() < n {
            return false;
        }
        if n == 0 {
            return true;
        }
        let xs = &mut xs[..n];
        let scratch = &mut scratch[..n];
        scratch[0] = Self::ONE;
        let mut acc = xs[0].0 as u64;
        let mut i = 1usize;
        if n >= 4 {
            let limit = n - 3;
            while i < limit {
                let x3 = xs[i + 3].0 as u64;
                let x2 = xs[i + 2].0 as u64;
                let x1 = xs[i + 1].0 as u64;
                let x0 = xs[i].0 as u64;
                scratch[i] = Self(acc as u32);
                acc = acc.wrapping_mul(x0) % P64;
                scratch[i + 1] = Self(acc as u32);
                acc = acc.wrapping_mul(x1) % P64;
                scratch[i + 2] = Self(acc as u32);
                acc = acc.wrapping_mul(x2) % P64;
                scratch[i + 3] = Self(acc as u32);
                acc = acc.wrapping_mul(x3) % P64;
                i += 4;
            }
        }
        while i < n {
            scratch[i] = Self(acc as u32);
            acc = acc.wrapping_mul(xs[i].0 as u64) % P64;
            i += 1;
        }
        let inv_all = match Self(acc as u32).try_inv() {
            Some(v) => v,
            None => return false,
        };
        let mut inv_acc = inv_all.0 as u64;
        let mut j = n;
        while j >= 5 && j <= n {
            let x0 = xs[j - 1].0 as u64;
            xs[j - 1] = Self(((scratch[j - 1].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
            inv_acc = inv_acc.wrapping_mul(x0) % P64;

            let x1 = xs[j - 2].0 as u64;
            xs[j - 2] = Self(((scratch[j - 2].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
            inv_acc = inv_acc.wrapping_mul(x1) % P64;

            let x2 = xs[j - 3].0 as u64;
            xs[j - 3] = Self(((scratch[j - 3].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
            inv_acc = inv_acc.wrapping_mul(x2) % P64;

            let x3 = xs[j - 4].0 as u64;
            xs[j - 4] = Self(((scratch[j - 4].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
            inv_acc = inv_acc.wrapping_mul(x3) % P64;

            j -= 4;
        }
        while j > 1 && j <= n {
            let xj = xs[j - 1].0 as u64;
            xs[j - 1] = Self(((scratch[j - 1].0 as u64).wrapping_mul(inv_acc) % P64) as u32);
            inv_acc = inv_acc.wrapping_mul(xj) % P64;
            j -= 1;
        }
        xs[0] = Self(inv_acc as u32);
        true
    }

    /// Multiplicative inverse, or `None` for zero.
    ///
    /// Uses a 37-multiplication addition chain for `P - 2 = 2^31 - 3 = (2^28 - 1) * 8 + 5`
    /// (30 squarings and 7 multiplications).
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
    #[inline(always)]
    pub const fn from_le_bytes(b: [u8; 4]) -> Option<Self> {
        Self::new(u32::from_le_bytes(b))
    }

    #[inline(always)]
    pub const fn to_le_bytes(self) -> [u8; 4] {
        self.0.to_le_bytes()
    }
}

#[inline(always)]
fn pow2(mut x: M31, mut k: u32) -> M31 {
    while k > 0 {
        x = x.square();
        k = k.wrapping_sub(1);
    }
    x
}
