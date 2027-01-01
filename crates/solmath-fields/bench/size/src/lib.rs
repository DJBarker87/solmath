//! Minimal program for ELF size: the entrypoint uses every arithmetic
//! operation of the selected field and its extension (and, with `poseidon2`,
//! the permutations, `hash` and `compress`), on inputs from instruction data.
#![no_std]
#![allow(unused, clippy::all)]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
#[inline(always)]
unsafe fn rd(d: *const u8, k: usize) -> u64 {
    (d.add(8 * k) as *const u64).read_unaligned()
}

#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *const u8) -> u64 {
    let d = input.add(16);
    let op = *d;
    let mut r = 0u64;
    #[cfg(feature = "m31")]
    {
        use solmath_fields::{Qm31, M31};
        let a = M31::reduce(rd(d, 1));
        let b = M31::reduce(rd(d, 2));
        let x = match op {
            0 => a.add(b),
            1 => a.sub(b),
            2 => a.neg(),
            3 => a.mul(b),
            4 => a.try_inv().unwrap_or(a),
            5 => M31::from_le_bytes((rd(d, 3) as u32).to_le_bytes()).unwrap_or(a),
            _ => a,
        };
        let e = Qm31::new(a, b, x, a);
        let f = Qm31::new(b, x, a, b);
        let y = match op {
            8 => e.add(f),
            9 => e.sub(f),
            10 => e.mul(f),
            11 => e.mul_m31(x),
            12 => Qm31::from_le_bytes(&(rd(d, 4) as u128 | (rd(d, 5) as u128) << 64).to_le_bytes()).unwrap_or(e),
            13 => e.square(),
            14 => e.try_inv().unwrap_or(e),
            _ => e.neg(),
        };
        r ^= x.get() as u64 ^ y.to_le_bytes()[0] as u64;
        #[cfg(feature = "poseidon2")]
        {
            use solmath_fields::poseidon2;
            let mut s = [x; 24];
            s[1] = a;
            match op {
                20 => poseidon2::permute(&mut s),
                21 => s[0] = poseidon2::hash(a, &s[..20])[0],
                22 => s[0] = poseidon2::compress(a, &[b; 10], &[x; 10])[0],
                _ => {}
            }
            r ^= s[0].get() as u64;
        }
    }
    macro_rules! bear {
        ($T:ident, $E:ident, $m:ident) => {{
            use solmath_fields::{$E, $T};
            let a = $T::reduce(rd(d, 1));
            let b = $T::reduce(rd(d, 2));
            let x = match op {
                0 => a.add(b),
                1 => a.sub(b),
                2 => a.neg(),
                3 => a.mul(b),
                4 => a.try_inv().unwrap_or(a),
                5 => $T::from_le_bytes((rd(d, 3) as u32).to_le_bytes()).unwrap_or(a),
                6 => $T::from_monty(rd(d, 3) as u32).unwrap_or(a),
                7 => $T::reduce(a.to_monty() as u64),
                _ => a,
            };
            let e = $E::new(a, b, x, a);
            let f = $E::new(b, x, a, b);
            let y = match op {
                8 => e.add(f),
                9 => e.sub(f),
                10 => e.mul(f),
                11 => e.mul_base(x),
                12 => $E::from_le_bytes(&(rd(d, 4) as u128 | (rd(d, 5) as u128) << 64).to_le_bytes()).unwrap_or(e),
                13 => e.square(),
                14 => e.try_inv().unwrap_or(e),
                _ => e.neg(),
            };
            r ^= x.get() as u64 ^ y.to_le_bytes()[0] as u64;
            #[cfg(feature = "poseidon2")]
            {
                use solmath_fields::$m::poseidon2::{w16, w24};
                let mut s = [x; 24];
                s[1] = a;
                let mut t = [x; 16];
                t[1] = b;
                match op {
                    20 => w24::permute(&mut s),
                    21 => s[0] = w24::hash(a, &s[..20])[0],
                    22 => s[0] = w24::compress(a, &[b; 8], &[x; 8])[0],
                    23 => w16::permute(&mut t),
                    24 => t[0] = w16::hash(a, &t[..12])[0],
                    25 => t[0] = w16::compress(&[b; 8], &[x; 8])[0],
                    _ => {}
                }
                r ^= s[0].get() as u64 ^ t[0].get() as u64;
            }
        }};
    }
    #[cfg(feature = "baby-bear")]
    bear!(BabyBear, BabyBearExt4, baby_bear);
    #[cfg(feature = "koala-bear")]
    bear!(KoalaBear, KoalaBearExt4, koala_bear);
    r
}
