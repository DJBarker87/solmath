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
        Self::reduce((self.0 as u64).wrapping_add(rhs.0 as u64))
    }

    #[inline(always)]
    pub const fn sub(self, rhs: Self) -> Self {
        Self::reduce((self.0 as u64).wrapping_add(P64).wrapping_sub(rhs.0 as u64))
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

    /// Multiplicative inverse, or `None` for zero.
    pub fn try_inv(self) -> Option<Self> {
        if self.0 == 0 {
            None
        } else {
            Some(crate::quintic::m31_inv(self))
        }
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
