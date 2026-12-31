//! KoalaBear prime field (`p = 2^31 - 2^24 + 1`), its Plonky3 degree-4 binomial
//! extension `F[X] / (X^4 - 3)`, and Poseidon2 at widths 16 and 24.

#[cfg(feature = "poseidon2")]
pub mod poseidon2;

/// The KoalaBear prime `2^31 - 2^24 + 1 = 2130706433`.
pub const P: u32 = 0x7f00_0001;
pub(crate) const P64: u64 = P as u64;

/// Non-residue `W = 3` for the quartic extension `KoalaBear[X] / (X^4 - 3)`.
pub const W: KoalaBear = KoalaBear(3);
const W64: u64 = 3;

/// An element of KoalaBear, always stored canonically in `[0, P)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(transparent)]
pub struct KoalaBear(pub(crate) u32);

#[allow(clippy::should_implement_trait)]
impl KoalaBear {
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

    /// The sum is offset by `P` so that it may reach `3 P`: with a bound
    /// below `2 P` LLVM replaces the 1-CU `mod64` by a compare and branch.
    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self::reduce((self.0 as u64).wrapping_add(rhs.0 as u64).wrapping_add(P64))
    }

    #[inline(always)]
    pub const fn sub(self, rhs: Self) -> Self {
        Self::reduce(
            (self.0 as u64)
                .wrapping_add(2 * P64)
                .wrapping_sub(rhs.0 as u64),
        )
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

    /// Inner product over the common length of `a` and `b`. Three products
    /// and the running residue are summed before each reduction, which keeps
    /// the sum below `3 (P - 1)^2 + P < 2^64`.
    pub fn dot_product(mut a: &[Self], mut b: &[Self]) -> Self {
        let mut acc = 0u64;
        while a.len() >= 3 && b.len() >= 3 {
            let x0 = a[0].0 as u64;
            let x1 = a[1].0 as u64;
            let x2 = a[2].0 as u64;
            let y0 = b[0].0 as u64;
            let y1 = b[1].0 as u64;
            let y2 = b[2].0 as u64;
            acc = acc
                .wrapping_add(x0.wrapping_mul(y0))
                .wrapping_add(x1.wrapping_mul(y1))
                .wrapping_add(x2.wrapping_mul(y2))
                % P64;
            a = &a[3..];
            b = &b[3..];
        }
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut i = 0usize;
        while i < n {
            acc = acc.wrapping_add((a[i].0 as u64).wrapping_mul(b[i].0 as u64)) % P64;
            i = i.wrapping_add(1);
        }
        Self(acc as u32)
    }

    /// Multiplicative inverse, or `None` for zero.
    pub fn try_inv(self) -> Option<Self> {
        if self.0 == 0 {
            return None;
        }
        // P - 2 = 127 * 2^24 - 1 = 63 * 2^25 + (2^24 - 1).
        let x2 = self.square();
        let x3 = x2.mul(self);
        let u3 = x3.square().mul(self); // x^(2^3 - 1)
        let u6 = pow2(u3, 3).mul(u3); // x^(2^6 - 1)
        let u12 = pow2(u6, 6).mul(u6); // x^(2^12 - 1)
        let u24 = pow2(u12, 12).mul(u12); // x^(2^24 - 1)
        let p24 = u24.mul(self); // x^(2^24)
        let p25 = p24.square(); // x^(2^25)
        let q3 = p25.square().mul(p25).square().mul(p25); // p25^7
        let q6 = pow2(q3, 3).mul(q3); // p25^63 = x^(63 * 2^25)
        Some(q6.mul(u24))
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

    /// Plonky3's Montgomery representation `x 2^32 mod P` (the integer that
    /// Plonky3 stores and hashes).
    #[inline(always)]
    pub const fn to_monty(self) -> u32 {
        (((self.0 as u64) << 32u32) % P64) as u32
    }

    /// Decode Plonky3's Montgomery representation, rejecting `m >= P`.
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
    pub const ZERO: Self = Self([0; 4]);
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

    #[inline(always)]
    pub const fn from_base(v: KoalaBear) -> Self {
        Self([v.0, 0, 0, 0])
    }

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
    pub fn try_inv(self) -> Option<Self> {
        let [a0, a1, a2, a3] = self.coords();
        // Norm into F[Y] / (Y^2 - W) where Y = X^2.
        let a0_sq = a0.square();
        let a1_sq = a1.square();
        let a2_sq = a2.square();
        let a3_sq = a3.square();
        let two_a1a3 = a1.mul(a3).add(a1.mul(a3));
        let two_a0a2 = a0.mul(a2).add(a0.mul(a2));
        let n0 = a0_sq.add(W.mul(a2_sq)).sub(W.mul(two_a1a3));
        let n1 = two_a0a2.sub(a1_sq).sub(W.mul(a3_sq));
        // Norm into F.
        let norm = n0.square().sub(W.mul(n1.square()));
        let inv_norm = match norm.try_inv() {
            Some(v) => v,
            None => return None,
        };
        let d0 = n0.mul(inv_norm);
        let d1 = n1.neg().mul(inv_norm);
        let c0 = a0.mul(d0).add(W.mul(a2.mul(d1)));
        let c2 = a0.mul(d1).add(a2.mul(d0));
        let c1 = a1.mul(d0).add(W.mul(a3.mul(d1))).neg();
        let c3 = a1.mul(d1).add(a3.mul(d0)).neg();
        Some(Self::new(c0, c1, c2, c3))
    }

    /// Decode 16 little-endian bytes, rejecting non-canonical limbs.
    #[inline(always)]
    pub const fn from_le_bytes(b: &[u8; 16]) -> Option<Self> {
        let a = KoalaBear::from_le_bytes([b[0], b[1], b[2], b[3]]);
        let c = KoalaBear::from_le_bytes([b[4], b[5], b[6], b[7]]);
        let d = KoalaBear::from_le_bytes([b[8], b[9], b[10], b[11]]);
        let e = KoalaBear::from_le_bytes([b[12], b[13], b[14], b[15]]);
        match (a, c, d, e) {
            (Some(a), Some(c), Some(d), Some(e)) => Some(Self::new(a, c, d, e)),
            _ => None,
        }
    }

    #[inline(always)]
    pub const fn to_le_bytes(self) -> [u8; 16] {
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
