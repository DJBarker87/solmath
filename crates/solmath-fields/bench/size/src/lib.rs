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
        #[cfg(feature = "m31-poseidon2")]
        {
            use solmath_hash::poseidon2::m31 as poseidon2;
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
        ($T:ident, $E:ident, $m:ident, $p2feat:literal) => {{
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
            #[cfg(feature = $p2feat)]
            {
                use solmath_hash::poseidon2::$m::{w16, w24};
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
    bear!(BabyBear, BabyBearExt4, baby_bear, "baby-bear-poseidon2");
    #[cfg(feature = "koala-bear")]
    bear!(KoalaBear, KoalaBearExt4, koala_bear, "koala-bear-poseidon2");
    #[cfg(feature = "goldilocks")]
    {
        use solmath_fields::{Goldilocks, GoldilocksExt2, GoldilocksExt5};
        let a = Goldilocks::reduce(rd(d, 1));
        let b = Goldilocks::reduce(rd(d, 2));
        let x = match op {
            0 => a.add(b),
            1 => a.sub(b),
            2 => a.neg(),
            3 => a.mul(b),
            4 => a.square(),
            5 => a.try_inv().unwrap_or(a),
            6 => Goldilocks::from_le_bytes(rd(d, 3).to_le_bytes()).unwrap_or(a),
            _ => a,
        };
        let e2 = GoldilocksExt2::new(a, b);
        let f2 = GoldilocksExt2::new(b, x);
        let y2 = match op {
            8 => e2.add(f2),
            9 => e2.sub(f2),
            10 => e2.mul(f2),
            11 => e2.mul_base(x),
            12 => GoldilocksExt2::from_le_bytes(&(rd(d, 4) as u128 | (rd(d, 5) as u128) << 64).to_le_bytes()).unwrap_or(e2),
            13 => e2.square(),
            14 => e2.try_inv().unwrap_or(e2),
            _ => e2.neg(),
        };
        let e5 = GoldilocksExt5::new(a, b, x, a, b);
        let f5 = GoldilocksExt5::new(b, x, a, b, x);
        let y5 = match op {
            16 => e5.add(f5),
            17 => e5.sub(f5),
            18 => e5.mul(f5),
            19 => e5.mul_base(x),
            20 => GoldilocksExt5::from_le_bytes(&e5.to_le_bytes()).unwrap_or(e5),
            21 => e5.square(),
            22 => e5.try_inv().unwrap_or(e5),
            _ => e5.neg(),
        };
        r ^= x.get() ^ y2.to_le_bytes()[0] as u64 ^ y5.to_le_bytes()[0] as u64;
        #[cfg(feature = "goldilocks-poseidon2")]
        {
            use solmath_hash::poseidon2::goldilocks::{w12, w16, w8};
            let mut s8 = [x; 8];
            s8[1] = a;
            let mut s12 = [x; 12];
            s12[1] = b;
            let mut s16 = [x; 16];
            s16[1] = a;
            match op {
                24 => w8::permute(&mut s8),
                25 => s8[0] = w8::hash(a, &s8[..6])[0],
                26 => s8[0] = w8::compress(&[b; 4], &[x; 4])[0],
                27 => w12::permute(&mut s12),
                28 => s12[0] = w12::hash(a, &s12[..10])[0],
                29 => s12[0] = w12::compress(a, &[b; 4], &[x; 4])[0],
                30 => w16::permute(&mut s16),
                31 => s16[0] = w16::hash(a, &s16[..14])[0],
                32 => s16[0] = w16::compress(a, &[b; 4], &[x; 4])[0],
                _ => {}
            }
            r ^= s8[0].get() ^ s12[0].get() ^ s16[0].get();
        }
    }
    r
}
