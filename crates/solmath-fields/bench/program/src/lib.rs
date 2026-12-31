//! One kernel per opcode, called in a chain. The runner divides out the setup.
#![no_std]
#![feature(alloc_error_handler)]
#[alloc_error_handler]
fn oom(_: Layout) -> ! {
    loop {}
}
extern crate alloc;
use core::{
    alloc::{GlobalAlloc, Layout},
    hint::black_box,
    panic::PanicInfo,
};
struct Bump;
const HEAP: usize = 0x3_0000_0000;
unsafe impl GlobalAlloc for Bump {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = HEAP as *mut usize;
        let mut cur = *p;
        if cur == 0 {
            cur = HEAP + 32 * 1024;
        }
        cur = cur.saturating_sub(l.size()) & !(l.align() - 1);
        if cur < HEAP + 8 {
            return core::ptr::null_mut();
        }
        *p = cur;
        cur as *mut u8
    }
    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}
#[global_allocator]
static A: Bump = Bump;
#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

macro_rules! chain {
    ($n:expr, $x:ident, $e:expr) => {{
        for _ in 0..$n {
            $x = $e;
            $x = $e;
            $x = $e;
            $x = $e;
            $x = $e;
            $x = $e;
            $x = $e;
            $x = $e;
        }
        let _ = black_box($x);
    }};
}

/// Like `chain!`, but both operands change at every step: `(x, y) <- (y, f(x, y))`,
/// so no work on either operand can be hoisted out of the loop.
macro_rules! fib {
    ($n:expr, $x:ident, $y:ident, $e:expr) => {{
        for _ in 0..$n {
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
            let t = $e;
            $x = $y;
            $y = t;
        }
        let _ = black_box(($x, $y));
    }};
}

/// Unsigned-addition Montgomery reduction (`MU_NEG = -P^-1 mod 2^32`).
#[inline(always)]
const fn monty_mul_add<const P: u32, const MU_NEG: u32>(a: u32, b: u32) -> u32 {
    let prod = (a as u64).wrapping_mul(b as u64);
    let q = (prod as u32).wrapping_mul(MU_NEG);
    let t = (prod.wrapping_add((q as u64).wrapping_mul(P as u64)) >> 32) as u32;
    if t >= P {
        t.wrapping_sub(P)
    } else {
        t
    }
}

#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *const u8) -> u64 {
    // no accounts: [0u64 count][u64 len][data]
    let d = input.add(16);
    let op = *d;
    let n = *d.add(1) as u32;
    let w = |i: usize| (d.add(8 + 4 * i) as *const u32).read_unaligned();
    use solmath_fields::*;
    match op {
        // M31 (solmath-fields)
        1 => {
            let mut x = M31::reduce(w(0) as u64);
            let y = M31::reduce(w(1) as u64);
            chain!(n, x, x.mul(y));
        }
        2 => {
            let v = |i| M31::reduce(w(i) as u64);
            let mut x = Qm31::new(v(0), v(1), v(2), v(3));
            let y = Qm31::new(v(4), v(5), v(6), v(7));
            chain!(n, x, x.mul(y));
        }
        3 => {
            let mut x = Quintic([w(0), w(1), w(2), w(3), w(4)]);
            let y = Quintic([w(5), w(6), w(7), w(8), w(9)]);
            chain!(n, x, x.mul(y));
        }
        4 => {
            let mut s: [M31; 24] = core::array::from_fn(|i| M31::reduce(w(i) as u64));
            for _ in 0..n {
                poseidon2::permute(&mut s);
            }
            let _ = black_box(s);
        }
        5 => {
            let mut x = Decic::new(
                Quintic([w(0), w(1), w(2), w(3), w(4)]),
                Quintic([w(5), w(6), w(7), w(8), w(9)]),
            );
            let y = x;
            chain!(n, x, x.mul(y));
        }

        // BabyBear (solmath-fields)
        10 => {
            let mut x = BabyBear::reduce(w(0) as u64);
            let y = BabyBear::reduce(w(1) as u64);
            chain!(n, x, x.mul(y));
        }
        11 => {
            let v = |i| BabyBear::reduce(w(i) as u64);
            let mut x = BabyBearExt4::new(v(0), v(1), v(2), v(3));
            let mut y = BabyBearExt4::new(v(4), v(5), v(6), v(7));
            fib!(n, x, y, x.mul(y));
        }
        12 => {
            let mut s: [BabyBear; 16] = core::array::from_fn(|i| BabyBear::reduce(w(i) as u64));
            for _ in 0..n {
                baby_bear::poseidon2::permute_16(&mut s);
            }
            let _ = black_box(s);
        }
        13 => {
            let mut s: [BabyBear; 24] = core::array::from_fn(|i| BabyBear::reduce(w(i) as u64));
            for _ in 0..n {
                baby_bear::poseidon2::permute_24(&mut s);
            }
            let _ = black_box(s);
        }
        // Inline Montgomery BabyBear multiply (-P^-1 mod 2^32 = 0x77ff_ffff)
        14 => {
            let mut x = w(0);
            let y = w(1);
            chain!(n, x, monty_mul_add::<0x7800_0001, 0x77ff_ffff>(x, y));
        }

        // KoalaBear (solmath-fields)
        15 => {
            let mut x = KoalaBear::reduce(w(0) as u64);
            let y = KoalaBear::reduce(w(1) as u64);
            chain!(n, x, x.mul(y));
        }
        16 => {
            let v = |i| KoalaBear::reduce(w(i) as u64);
            let mut x = KoalaBearExt4::new(v(0), v(1), v(2), v(3));
            let mut y = KoalaBearExt4::new(v(4), v(5), v(6), v(7));
            fib!(n, x, y, x.mul(y));
        }
        17 => {
            let mut s: [KoalaBear; 16] = core::array::from_fn(|i| KoalaBear::reduce(w(i) as u64));
            for _ in 0..n {
                koala_bear::poseidon2::permute_16(&mut s);
            }
            let _ = black_box(s);
        }
        18 => {
            let mut s: [KoalaBear; 24] = core::array::from_fn(|i| KoalaBear::reduce(w(i) as u64));
            for _ in 0..n {
                koala_bear::poseidon2::permute_24(&mut s);
            }
            let _ = black_box(s);
        }
        // Inline Montgomery KoalaBear multiply (-P^-1 mod 2^32 = 0x7eff_ffff)
        19 => {
            let mut x = w(0);
            let y = w(1);
            chain!(n, x, monty_mul_add::<0x7f00_0001, 0x7eff_ffff>(x, y));
        }

        // Plonky3 0.6.1 baselines
        21 => {
            use p3_field::PrimeCharacteristicRing;
            use p3_mersenne_31::Mersenne31;
            let mut x = Mersenne31::from_u32(w(0));
            let y = Mersenne31::from_u32(w(1));
            chain!(n, x, x * y);
        }
        24 => {
            use p3_field::PrimeCharacteristicRing;
            use p3_mersenne_31::*;
            use p3_symmetric::Permutation;
            let p = default_mersenne31_poseidon2_24();
            let mut s: [Mersenne31; 24] = core::array::from_fn(|i| Mersenne31::from_u32(w(i)));
            for _ in 0..n {
                p.permute_mut(&mut s);
            }
            let _ = black_box(s);
        }
        30 => {
            use p3_baby_bear::BabyBear as P3BB;
            use p3_field::PrimeCharacteristicRing;
            let mut x = P3BB::from_u32(w(0));
            let y = P3BB::from_u32(w(1));
            chain!(n, x, x * y);
        }
        31 => {
            use p3_baby_bear::BabyBear as P3BB;
            use p3_field::extension::BinomialExtensionField;
            use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
            type E = BinomialExtensionField<P3BB, 4>;
            let mut x = E::from_basis_coefficients_fn(|i| P3BB::from_u32(w(i)));
            let mut y = E::from_basis_coefficients_fn(|i| P3BB::from_u32(w(i + 4)));
            fib!(n, x, y, x * y);
        }
        32 => {
            use p3_baby_bear::{default_babybear_poseidon2_16, BabyBear as P3BB};
            use p3_field::PrimeCharacteristicRing;
            use p3_symmetric::Permutation;
            let p = default_babybear_poseidon2_16();
            let mut s: [P3BB; 16] = core::array::from_fn(|i| P3BB::from_u32(w(i)));
            for _ in 0..n {
                p.permute_mut(&mut s);
            }
            let _ = black_box(s);
        }
        33 => {
            use p3_baby_bear::{default_babybear_poseidon2_24, BabyBear as P3BB};
            use p3_field::PrimeCharacteristicRing;
            use p3_symmetric::Permutation;
            let p = default_babybear_poseidon2_24();
            let mut s: [P3BB; 24] = core::array::from_fn(|i| P3BB::from_u32(w(i)));
            for _ in 0..n {
                p.permute_mut(&mut s);
            }
            let _ = black_box(s);
        }
        35 => {
            use p3_field::PrimeCharacteristicRing;
            use p3_koala_bear::KoalaBear as P3KB;
            let mut x = P3KB::from_u32(w(0));
            let y = P3KB::from_u32(w(1));
            chain!(n, x, x * y);
        }
        36 => {
            use p3_field::extension::BinomialExtensionField;
            use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
            use p3_koala_bear::KoalaBear as P3KB;
            type E = BinomialExtensionField<P3KB, 4>;
            let mut x = E::from_basis_coefficients_fn(|i| P3KB::from_u32(w(i)));
            let mut y = E::from_basis_coefficients_fn(|i| P3KB::from_u32(w(i + 4)));
            fib!(n, x, y, x * y);
        }
        37 => {
            use p3_field::PrimeCharacteristicRing;
            use p3_koala_bear::{default_koalabear_poseidon2_16, KoalaBear as P3KB};
            use p3_symmetric::Permutation;
            let p = default_koalabear_poseidon2_16();
            let mut s: [P3KB; 16] = core::array::from_fn(|i| P3KB::from_u32(w(i)));
            for _ in 0..n {
                p.permute_mut(&mut s);
            }
            let _ = black_box(s);
        }
        38 => {
            use p3_field::PrimeCharacteristicRing;
            use p3_koala_bear::{default_koalabear_poseidon2_24, KoalaBear as P3KB};
            use p3_symmetric::Permutation;
            let p = default_koalabear_poseidon2_24();
            let mut s: [P3KB; 24] = core::array::from_fn(|i| P3KB::from_u32(w(i)));
            for _ in 0..n {
                p.permute_mut(&mut s);
            }
            let _ = black_box(s);
        }

        // risc0-core 3.0.2 BabyBear baselines
        40 => {
            use risc0_core::field::baby_bear::BabyBearElem;
            let mut x = BabyBearElem::new(w(0));
            let y = BabyBearElem::new(w(1));
            chain!(n, x, x * y);
        }
        41 => {
            use risc0_core::field::baby_bear::{BabyBearElem, BabyBearExtElem};
            let v = |i| BabyBearElem::new(w(i));
            let mut x = BabyBearExtElem::new(v(0), v(1), v(2), v(3));
            let mut y = BabyBearExtElem::new(v(4), v(5), v(6), v(7));
            fib!(n, x, y, x * y);
        }

        // Further solmath-fields operations
        50 => {
            let mut x = BabyBear::reduce(w(0) as u64);
            let y = BabyBear::reduce(w(1) as u64);
            chain!(n, x, x.add(y));
        }
        51 => {
            let v = |i| BabyBear::reduce(w(i) as u64);
            let mut x = BabyBearExt4::new(v(0), v(1), v(2), v(3));
            chain!(n, x, x.square());
        }
        52 => {
            let mut x = BabyBear::reduce(w(0) as u64);
            chain!(n, x, x.try_inv().unwrap_or(x));
        }
        53 => {
            let v = |i| BabyBear::reduce(w(i) as u64);
            let mut x = BabyBearExt4::new(v(0), v(1), v(2), v(3));
            chain!(n, x, x.try_inv().unwrap_or(x));
        }
        70 => {
            let mut x = KoalaBear::reduce(w(0) as u64);
            let y = KoalaBear::reduce(w(1) as u64);
            chain!(n, x, x.add(y));
        }
        71 => {
            let v = |i| KoalaBear::reduce(w(i) as u64);
            let mut x = KoalaBearExt4::new(v(0), v(1), v(2), v(3));
            chain!(n, x, x.square());
        }
        72 => {
            let mut x = KoalaBear::reduce(w(0) as u64);
            chain!(n, x, x.try_inv().unwrap_or(x));
        }
        73 => {
            let v = |i| KoalaBear::reduce(w(i) as u64);
            let mut x = KoalaBearExt4::new(v(0), v(1), v(2), v(3));
            chain!(n, x, x.try_inv().unwrap_or(x));
        }

        // Starkraft stark-field (blueshift-gg/starkraft, BabyBear only)
        54 => {
            use stark_field::Fp;
            let mut x = Fp::from_u32(w(0));
            let y = Fp::from_u32(w(1));
            chain!(n, x, x * y);
        }
        55 => {
            use stark_field::{Ext, Fp};
            let v = |i| Fp::from_u32(w(i));
            let mut x = Ext([v(0), v(1), v(2), v(3)]);
            let mut y = Ext([v(4), v(5), v(6), v(7)]);
            fib!(n, x, y, x * y);
        }
        56 => {
            use stark_field::Fp;
            let mut x = Fp::from_u32(w(0));
            let y = Fp::from_u32(w(1));
            chain!(n, x, x + y);
        }
        57 => {
            use stark_field::{Ext, Fp};
            let v = |i| Fp::from_u32(w(i));
            let mut x = Ext([v(0), v(1), v(2), v(3)]);
            chain!(n, x, x.square());
        }
        58 => {
            use stark_field::Fp;
            let mut x = Fp::from_u32(w(0));
            chain!(n, x, x.inverse());
        }
        59 => {
            use stark_field::{Ext, Fp};
            let v = |i| Fp::from_u32(w(i));
            let mut x = Ext([v(0), v(1), v(2), v(3)]);
            chain!(n, x, x.inverse());
        }

        // Further Plonky3 operations
        60 => {
            use p3_baby_bear::BabyBear as P3BB;
            use p3_field::PrimeCharacteristicRing;
            let mut x = P3BB::from_u32(w(0));
            let y = P3BB::from_u32(w(1));
            chain!(n, x, x + y);
        }
        61 => {
            use p3_baby_bear::BabyBear as P3BB;
            use p3_field::extension::BinomialExtensionField;
            use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
            type E = BinomialExtensionField<P3BB, 4>;
            let mut x = E::from_basis_coefficients_fn(|i| P3BB::from_u32(w(i)));
            chain!(n, x, x.square());
        }
        62 => {
            use p3_baby_bear::BabyBear as P3BB;
            use p3_field::{Field, PrimeCharacteristicRing};
            let mut x = P3BB::from_u32(w(0));
            chain!(n, x, x.try_inverse().unwrap_or(x));
        }
        63 => {
            use p3_baby_bear::BabyBear as P3BB;
            use p3_field::extension::BinomialExtensionField;
            use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing};
            type E = BinomialExtensionField<P3BB, 4>;
            let mut x = E::from_basis_coefficients_fn(|i| P3BB::from_u32(w(i)));
            chain!(n, x, x.try_inverse().unwrap_or(x));
        }
        80 => {
            use p3_field::PrimeCharacteristicRing;
            use p3_koala_bear::KoalaBear as P3KB;
            let mut x = P3KB::from_u32(w(0));
            let y = P3KB::from_u32(w(1));
            chain!(n, x, x + y);
        }
        81 => {
            use p3_field::extension::BinomialExtensionField;
            use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
            use p3_koala_bear::KoalaBear as P3KB;
            type E = BinomialExtensionField<P3KB, 4>;
            let mut x = E::from_basis_coefficients_fn(|i| P3KB::from_u32(w(i)));
            chain!(n, x, x.square());
        }
        82 => {
            use p3_field::{Field, PrimeCharacteristicRing};
            use p3_koala_bear::KoalaBear as P3KB;
            let mut x = P3KB::from_u32(w(0));
            chain!(n, x, x.try_inverse().unwrap_or(x));
        }
        83 => {
            use p3_field::extension::BinomialExtensionField;
            use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing};
            use p3_koala_bear::KoalaBear as P3KB;
            type E = BinomialExtensionField<P3KB, 4>;
            let mut x = E::from_basis_coefficients_fn(|i| P3KB::from_u32(w(i)));
            chain!(n, x, x.try_inverse().unwrap_or(x));
        }

        _ => return 1,
    }
    0
}
