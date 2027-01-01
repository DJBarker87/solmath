//! sBPF compute-unit benchmark kernels. Each opcode runs one kernel `n` times;
//! the runner subtracts a low-`n` run from a high-`n` run, so setup cancels.
//! Every family lives in its own `#[inline(never)]` function so that each
//! keeps a separate stack frame.
#![no_std]
#![feature(alloc_error_handler)]
#![allow(clippy::all)]
#[alloc_error_handler]
fn oom(_: Layout) -> ! {
    loop {}
}
extern crate alloc;
use alloc::vec::Vec;
use core::{
    alloc::{GlobalAlloc, Layout},
    hint::black_box,
    panic::PanicInfo,
};
mod aspis_pool_w24;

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

/// `x <- e` eight times per step.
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

/// `(x, y) <- (y, e(x, y))` eight times per step: no work on either operand
/// can be hoisted out of the loop.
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

const XK: u64 = 0x1234_5678_9abc_def1;

/// Instruction data: op, n, then 6 pad bytes, then 24 little-endian u32 words
/// (each below 2013265921, so canonical in every field here).
pub struct In {
    d: *const u8,
}
impl In {
    #[inline(always)]
    fn w(&self, i: usize) -> u32 {
        unsafe { (self.d.add(8 + 4 * (i % 24)) as *const u32).read_unaligned() }
    }
    #[inline(always)]
    fn bytes64(&self) -> [u8; 64] {
        let mut b = [0u8; 64];
        let mut i = 0;
        while i < 64 {
            b[i] = unsafe { *self.d.add(8 + i) };
            i += 1;
        }
        b
    }
    /// A deterministic element source: word `i` of a stream seeded by the input.
    #[inline(always)]
    fn s(&self, i: usize) -> u32 {
        ((self.w(i) as u64 + (i as u64) * 0x9E37_79B9) % 2_013_265_921) as u32
    }
    /// Full-width 64-bit canonical Goldilocks element seeded by the input.
    #[inline(always)]
    fn w64(&self, j: usize) -> u64 {
        let mut z = (self.w(2 * j) as u64)
            | ((self.w(2 * j + 1) as u64) << 32)
            ^ ((j as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        z ^= z >> 30;
        z = z.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z % solmath_fields::goldilocks::P
    }
}

/// Two 32-byte values split into 3-byte little-endian limbs (21 limbs and one
/// final 1-byte limb), so every limb is below 2^24 and the map is injective.
#[inline(always)]
fn limbs22(b: &[u8; 64]) -> [u32; 22] {
    let mut out = [0u32; 22];
    let mut i = 0;
    while i < 21 {
        out[i] = b[3 * i] as u32 | (b[3 * i + 1] as u32) << 8 | (b[3 * i + 2] as u32) << 16;
        i += 1;
    }
    out[21] = b[63] as u32;
    out
}

/// Two 32-byte values split into 7-byte little-endian limbs (9 limbs and one
/// final 1-byte limb), so every limb is below 2^56 < P and the map is injective.
#[inline(always)]
fn limbs10(b: &[u8; 64]) -> [u64; 10] {
    let mut out = [0u64; 10];
    let mut i = 0;
    while i < 9 {
        let k = 7 * i;
        out[i] = b[k] as u64
            | (b[k + 1] as u64) << 8
            | (b[k + 2] as u64) << 16
            | (b[k + 3] as u64) << 24
            | (b[k + 4] as u64) << 32
            | (b[k + 5] as u64) << 40
            | (b[k + 6] as u64) << 48;
        i += 1;
    }
    out[9] = b[63] as u64;
    out
}

/// Recompute a Merkle root from a leaf, 20 siblings and the leaf index.
#[inline(always)]
fn merkle<D: Copy>(leaf: D, sib: &[D], idx: u32, c: impl Fn(&D, &D) -> D) -> D {
    let mut cur = leaf;
    let mut i = 0;
    while i < sib.len() {
        cur = if (idx >> i) & 1 == 1 {
            c(&sib[i], &cur)
        } else {
            c(&cur, &sib[i])
        };
        i += 1;
    }
    cur
}

const IP_LEN: usize = 1000;
const MERKLE_IDX: u32 = 0b1011_0110_0101_1100_1010;

#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *const u8) -> u64 {
    // no accounts: [0u64 count][u64 len][data]
    let d = input.add(16);
    let op = (*d as u16) | ((*d.add(2) as u16) << 8);
    let n = *d.add(1) as u32;
    let i = In { d };
    let ok = match op {
        1..=9 => ours_m31(op as u8, n, &i),
        10..=28 => ours_m31_ext(op as u8, n, &i),
        30..=39 => ours_bb((op - 30) as u8, n, &i),
        40..=46 => ours_bb4((op - 40) as u8, n, &i),
        50..=59 => ours_kb((op - 50) as u8, n, &i),
        60..=66 => ours_kb4((op - 60) as u8, n, &i),
        70..=107 => ours_hash(op as u8, n, &i),
        110..=119 => p3_m31((op - 110) as u8, n, &i),
        120..=131 => p3_bb((op - 120) as u8, n, &i),
        132..=143 => p3_kb((op - 132) as u8, n, &i),
        145..=182 => p3_hash(op as u8, n, &i),
        185..=199 => starkraft((op - 185) as u8, n, &i),
        200..=205 => risc0((op - 200) as u8, n, &i),
        210..=212 => pool((op - 210) as u8, n, &i),
        215..=218 => monty_ref((op - 215) as u8, n, &i),
        220..=240 => ours_new((op - 220) as u8, n, &i),
        241..=242 => p3_qm31_extra((op - 241) as u8, n, &i),
        243..=249 => sbpf_preview((op - 243) as u8, n, &i),
        250..=257 => ed25519_pokos((op - 250) as u8, n, &i),
        260..=265 => aten((op - 260) as u8, n, &i),
        270..=287 => zqash((op - 270) as u8, n, &i),
        290..=309 => audren((op - 290) as u8, n, &i),
        320..=333 => zk9((op - 320) as u8, n, &i),
        340..=341 => p3_w32((op - 340) as u8, n, &i),
        350..=371 => ours_v020((op - 350) as u8, n, &i),
        400..=414 => ours_bb5((op - 400) as u8, n, &i),
        416..=421 => p3_bb5((op - 416) as u8, n, &i),
        424..=437 => ours_bb10((op - 424) as u8, n, &i),
        440..=454 => ours_kb5((op - 440) as u8, n, &i),
        456..=461 => p3_kb5((op - 456) as u8, n, &i),
        464..=477 => ours_kb10((op - 464) as u8, n, &i),
        500..=509 => ours_gl((op - 500) as u8, n, &i),
        510..=517 => ours_gl2((op - 510) as u8, n, &i),
        518..=525 => ours_gl5((op - 518) as u8, n, &i),
        526..=538 => ours_gl_batch((op - 526) as u8, n, &i),
        539..=559 => ours_gl_hash((op - 539) as u8, n, &i),
        560..=579 => p3_gl((op - 560) as u8, n, &i),
        580..=601 => p3_gl_hash((op - 580) as u8, n, &i),
        602..=603 => gl_ref((op - 602) as u8, n, &i),
        610..=619 => ours_v020_merged((op - 610) as u8, n, &i),
        620..=627 => ours_gl_vartime((op - 620) as u8, n, &i),
        628..=629 => p3_dot((op - 628) as u8, n, &i),
        _ => false,
    };
    if ok {
        0
    } else {
        1
    }
}

// ---------------------------------------------------------------- solmath-fields

macro_rules! ours_base {
    ($fname:ident, $T:ty, $monty:expr) => {
        #[inline(never)]
        fn $fname(k: u8, n: u32, i: &In) -> bool {
            type T = $T;
            let mut x = T::reduce(i.w(0) as u64);
            let y = T::reduce(i.w(1) as u64);
            match k {
                0 => chain!(n, x, x.add(y)),
                1 => chain!(n, x, x.sub(y)),
                2 => chain!(n, x, black_box(x).neg()),
                3 => chain!(n, x, x.mul(y)),
                4 => chain!(n, x, x.square()),
                5 => chain!(n, x, T::reduce((x.get() as u64) ^ XK)),
                6 => chain!(n, x, x.try_inv().unwrap_or(x)),
                7 => chain!(n, x, T::from_le_bytes(black_box(x.to_le_bytes())).unwrap_or(x)),
                8 => chain!(n, x, T::new(black_box(x.get())).unwrap_or(x)),
                9 => {
                    if !$monty {
                        return false;
                    }
                    monty_rt!(n, x, T)
                }
                _ => return false,
            }
            true
        }
    };
}
macro_rules! monty_rt {
    ($n:expr, $x:ident, M31) => {{
        let _ = $n;
        let _ = $x;
    }};
    ($n:expr, $x:ident, $T:ty) => {
        chain!($n, $x, <$T>::from_monty(black_box($x.to_monty())).unwrap_or($x))
    };
}

#[inline(never)]
fn ours_m31(op: u8, n: u32, i: &In) -> bool {
    use solmath_fields::M31;
    let mut x = M31::reduce(i.w(0) as u64);
    let y = M31::reduce(i.w(1) as u64);
    match op {
        1 => chain!(n, x, x.add(y)),
        2 => chain!(n, x, x.sub(y)),
        3 => chain!(n, x, black_box(x).neg()),
        4 => chain!(n, x, x.mul(y)),
        5 => chain!(n, x, x.square()),
        6 => chain!(n, x, M31::reduce((x.get() as u64) ^ XK)),
        7 => chain!(n, x, x.try_inv().unwrap_or(x)),
        8 => chain!(n, x, M31::from_le_bytes(black_box(x.to_le_bytes())).unwrap_or(x)),
        9 => chain!(n, x, M31::new(black_box(x.get())).unwrap_or(x)),
        _ => return false,
    }
    true
}

ours_base!(ours_bb, solmath_fields::BabyBear, true);
ours_base!(ours_kb, solmath_fields::KoalaBear, true);

#[inline(never)]
fn ours_m31_ext(op: u8, n: u32, i: &In) -> bool {
    use solmath_fields::{Decic, Qm31, Quintic, M31};
    let v = |k| M31::reduce(i.w(k) as u64);
    let q = |k: usize| {
        Quintic::from_limbs([i.w(k), i.w(k + 1), i.w(k + 2), i.w(k + 3), i.w(k + 4)])
            .unwrap_or(Quintic::ZERO)
    };
    let mut a = Qm31::new(v(0), v(1), v(2), v(3));
    let mut b = Qm31::new(v(4), v(5), v(6), v(7));
    let mut qa = q(0);
    let mut qb = q(5);
    let mut da = Decic::new(q(0), q(5));
    let mut db = Decic::new(q(10), q(15));
    let s = v(20);
    match op {
        10 => fib!(n, a, b, a.add(b)),
        11 => fib!(n, a, b, a.sub(b)),
        12 => fib!(n, a, b, a.mul(b)),
        13 => chain!(n, a, a.mul_m31(s)),
        14 => chain!(n, a, Qm31::from_le_bytes(&black_box(a.to_le_bytes())).unwrap_or(a)),
        15 => chain!(n, a, black_box(a).neg()),
        16 => fib!(n, qa, qb, qa.add(qb)),
        17 => fib!(n, qa, qb, qa.sub(qb)),
        18 => fib!(n, qa, qb, qa.mul(qb)),
        19 => chain!(n, qa, qa.square()),
        20 => chain!(n, qa, qa.try_inv().unwrap_or(qa)),
        21 => chain!(n, qa, Quintic::from_le_bytes(&black_box(qa.to_le_bytes())).unwrap_or(qa)),
        22 => chain!(n, qa, qa.mul_m31(s)),
        23 => fib!(n, da, db, da.add(db)),
        24 => fib!(n, da, db, da.sub(db)),
        25 => fib!(n, da, db, da.mul(db)),
        26 => chain!(n, da, da.square()),
        27 => chain!(n, da, da.try_inv().unwrap_or(da)),
        28 => chain!(n, da, Decic::from_le_bytes(&black_box(da.to_le_bytes())).unwrap_or(da)),
        _ => return false,
    }
    true
}

macro_rules! ours_ext4 {
    ($fname:ident, $B:ty, $E:ty) => {
        #[inline(never)]
        fn $fname(k: u8, n: u32, i: &In) -> bool {
            type B = $B;
            type E = $E;
            let v = |k| B::reduce(i.w(k) as u64);
            let mut x = E::new(v(0), v(1), v(2), v(3));
            let mut y = E::new(v(4), v(5), v(6), v(7));
            let s = v(8);
            match k {
                0 => fib!(n, x, y, x.add(y)),
                1 => fib!(n, x, y, x.sub(y)),
                2 => fib!(n, x, y, x.mul(y)),
                3 => chain!(n, x, x.square()),
                4 => chain!(n, x, x.mul_base(s)),
                5 => chain!(n, x, x.try_inv().unwrap_or(x)),
                6 => chain!(n, x, E::from_le_bytes(&black_box(x.to_le_bytes())).unwrap_or(x)),
                _ => return false,
            }
            true
        }
    };
}
ours_ext4!(ours_bb4, solmath_fields::BabyBear, solmath_fields::BabyBearExt4);
ours_ext4!(ours_kb4, solmath_fields::KoalaBear, solmath_fields::KoalaBearExt4);

/// One Poseidon2 family of this crate: permutation, `hash` of 8/16/64
/// elements, compression, a depth-20 Merkle path, a 32-byte pair hash.
macro_rules! ours_p2 {
    ($k:expr, $n:expr, $i:expr, $F:ty, $W:expr, $DG:expr, $perm:path, $hash:path, $comp:expr) => {{
        type F = $F;
        let (k, n, i) = ($k, $n, $i);
        let el = |j: usize| F::reduce(i.s(j) as u64);
        let dom = F::reduce(7);
        match k {
            0 => {
                let mut s: [F; $W] = core::array::from_fn(el);
                for _ in 0..n {
                    $perm(&mut s);
                }
                let _ = black_box(s);
            }
            1 | 2 | 3 => {
                let len = [8usize, 16, 64][(k - 1) as usize];
                let mut buf: Vec<F> = (0..len).map(el).collect();
                for _ in 0..n {
                    let h = $hash(dom, black_box(&buf[..]));
                    buf[0] = h[0];
                }
                let _ = black_box(&buf);
            }
            4 => {
                let mut l: [F; $DG] = core::array::from_fn(el);
                let r: [F; $DG] = core::array::from_fn(|j| el(j + 40));
                for _ in 0..n {
                    l = $comp(dom, black_box(&l), &r);
                }
                let _ = black_box(l);
            }
            5 => {
                let sib: Vec<[F; $DG]> = (0..20)
                    .map(|a| core::array::from_fn(|j| el(100 + 10 * a + j)))
                    .collect();
                let leaf: [F; $DG] = core::array::from_fn(el);
                let c = |a: &[F; $DG], b: &[F; $DG]| $comp(dom, a, b);
                let root = merkle(leaf, &sib, MERKLE_IDX, &c);
                let mut good = true;
                for _ in 0..n {
                    good &= merkle(black_box(leaf), &sib, MERKLE_IDX, &c) == root;
                }
                if !black_box(good) {
                    return false;
                }
            }
            6 => {
                let bytes = i.bytes64();
                let mut acc = 0u32;
                for _ in 0..n {
                    let lb = limbs22(black_box(&bytes));
                    let e: [F; 22] = core::array::from_fn(|j| F::new(lb[j]).unwrap());
                    acc ^= $hash(dom, &e)[0].get();
                }
                let _ = black_box(acc);
            }
            _ => return false,
        }
        true
    }};
}

#[inline(never)]
fn ours_hash(op: u8, n: u32, i: &In) -> bool {
    use solmath_fields::{baby_bear::poseidon2 as bp, koala_bear::poseidon2 as kp, poseidon2 as mp};
    use solmath_fields::{BabyBear, KoalaBear, M31};
    if op >= 105 {
        return ours_ip(op - 105, n, i);
    }
    let (fam, k) = if op < 95 {
        ((op - 70) % 5, if op < 75 { 0 } else { (op - 75) / 5 + 1 })
    } else {
        ((op - 95) % 5, (op - 95) / 5 + 5)
    };
    match fam {
        0 => ours_p2!(k, n, i, M31, 24, 10, mp::permute, mp::hash, mp::compress),
        1 => ours_p2!(k, n, i, BabyBear, 16, 8, bp::w16::permute, bp::w16::hash,
            |_d, a, b| bp::w16::compress(a, b)),
        2 => ours_p2!(k, n, i, BabyBear, 24, 8, bp::w24::permute, bp::w24::hash, bp::w24::compress),
        3 => ours_p2!(k, n, i, KoalaBear, 16, 8, kp::w16::permute, kp::w16::hash,
            |_d, a, b| kp::w16::compress(a, b)),
        _ => ours_p2!(k, n, i, KoalaBear, 24, 8, kp::w24::permute, kp::w24::hash, kp::w24::compress),
    }
}

/// 1,000-term inner product through the public API: `acc += a[j] * b[j]`.
#[inline(never)]
fn ours_ip(k: u8, n: u32, i: &In) -> bool {
    macro_rules! ip {
        ($T:ty) => {{
            let a: Vec<$T> = (0..IP_LEN).map(|j| <$T>::reduce(i.s(j) as u64)).collect();
            let b: Vec<$T> = (0..IP_LEN).map(|j| <$T>::reduce(i.s(j + 7) as u64)).collect();
            let mut acc = <$T>::ZERO;
            for _ in 0..n {
                let (a, b) = (black_box(&a[..]), black_box(&b[..]));
                let mut s = <$T>::ZERO;
                for (x, y) in a.iter().zip(b) {
                    s = s.add(x.mul(*y));
                }
                acc = acc.add(s);
            }
            let _ = black_box(acc);
        }};
    }
    match k {
        0 => ip!(solmath_fields::M31),
        1 => ip!(solmath_fields::BabyBear),
        2 => ip!(solmath_fields::KoalaBear),
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- Plonky3 0.8.0

#[inline(always)]
fn p3_base_ops<F: p3_field::PrimeField32>(k: u8, n: u32, i: &In) -> bool {
    let mut x = F::from_u32(i.w(0));
    let y = F::from_u32(i.w(1));
    match k {
        0 => chain!(n, x, x + y),
        1 => chain!(n, x, x - y),
        2 => chain!(n, x, -black_box(x)),
        3 => chain!(n, x, x * y),
        4 => chain!(n, x, x.square()),
        5 => chain!(n, x, x.try_inverse().unwrap_or(x)),
        6 => chain!(n, x, F::from_u32(black_box(x.as_canonical_u32()))),
        _ => return false,
    }
    true
}

#[inline(always)]
fn p3_ext_ops<F, E>(k: u8, n: u32, i: &In) -> bool
where
    F: p3_field::PrimeField32,
    E: p3_field::ExtensionField<F>,
{
    let mut x = E::from_basis_coefficients_fn(|j| F::from_u32(i.w(j)));
    let mut y = E::from_basis_coefficients_fn(|j| F::from_u32(i.w(j + 4)));
    match k {
        0 => fib!(n, x, y, x + y),
        1 => fib!(n, x, y, x * y),
        2 => chain!(n, x, x.square()),
        3 => chain!(n, x, x.try_inverse().unwrap_or(x)),
        4 => fib!(n, x, y, x - y),
        _ => return false,
    }
    true
}

#[inline(never)]
fn p3_m31(k: u8, n: u32, i: &In) -> bool {
    use p3_mersenne_31::{Mersenne31, QM31};
    match k {
        0..=6 => p3_base_ops::<Mersenne31>(k, n, i),
        7 => p3_ext_ops::<Mersenne31, QM31>(0, n, i),
        8 => p3_ext_ops::<Mersenne31, QM31>(1, n, i),
        9 => p3_ext_ops::<Mersenne31, QM31>(2, n, i),
        _ => false,
    }
}
#[inline(never)]
fn p3_bb(k: u8, n: u32, i: &In) -> bool {
    use p3_baby_bear::BabyBear as F;
    type E = p3_field::extension::BinomialExtensionField<F, 4>;
    match k {
        0..=6 => p3_base_ops::<F>(k, n, i),
        7..=11 => p3_ext_ops::<F, E>(k - 7, n, i),
        _ => false,
    }
}
#[inline(never)]
fn p3_kb(k: u8, n: u32, i: &In) -> bool {
    use p3_koala_bear::KoalaBear as F;
    type E = p3_field::extension::BinomialExtensionField<F, 4>;
    match k {
        0..=6 => p3_base_ops::<F>(k, n, i),
        7..=11 => p3_ext_ops::<F, E>(k - 7, n, i),
        _ => false,
    }
}

/// Plonky3's own constructions over the same permutations:
/// `PaddingFreeSponge` and `TruncatedPermutation`.
#[inline(always)]
fn p3_p2<F, P, const W: usize, const R: usize, const DG: usize>(k: u8, n: u32, i: &In, perm: P) -> bool
where
    F: p3_field::PrimeField32,
    P: p3_symmetric::CryptographicPermutation<[F; W]>,
{
    use p3_symmetric::{CryptographicHasher, PaddingFreeSponge, PseudoCompressionFunction, TruncatedPermutation};
    let el = |j: usize| F::from_u32(i.s(j));
    match k {
        0 => {
            let mut s: [F; W] = core::array::from_fn(el);
            for _ in 0..n {
                perm.permute_mut(&mut s);
            }
            let _ = black_box(s);
        }
        1 | 2 | 3 => {
            let h = PaddingFreeSponge::<P, W, R, DG>::new(perm);
            let len = [8usize, 16, 64][(k - 1) as usize];
            let mut buf: Vec<F> = (0..len).map(el).collect();
            for _ in 0..n {
                let o = h.hash_slice(black_box(&buf[..]));
                buf[0] = o[0];
            }
            let _ = black_box(&buf);
        }
        4 => {
            let c = TruncatedPermutation::<P, 2, DG, W>::new(perm);
            let mut l: [F; DG] = core::array::from_fn(el);
            let r: [F; DG] = core::array::from_fn(|j| el(j + 40));
            for _ in 0..n {
                l = c.compress([black_box(l), r]);
            }
            let _ = black_box(l);
        }
        5 => {
            let c = TruncatedPermutation::<P, 2, DG, W>::new(perm);
            let sib: Vec<[F; DG]> = (0..20)
                .map(|a| core::array::from_fn(|j| el(100 + 10 * a + j)))
                .collect();
            let leaf: [F; DG] = core::array::from_fn(el);
            let f = |a: &[F; DG], b: &[F; DG]| c.compress([*a, *b]);
            let root = merkle(leaf, &sib, MERKLE_IDX, &f);
            let mut good = true;
            for _ in 0..n {
                good &= merkle(black_box(leaf), &sib, MERKLE_IDX, &f) == root;
            }
            if !black_box(good) {
                return false;
            }
        }
        6 => {
            let h = PaddingFreeSponge::<P, W, R, DG>::new(perm);
            let bytes = i.bytes64();
            let mut acc = 0u32;
            for _ in 0..n {
                let lb = limbs22(black_box(&bytes));
                let e: [F; 22] = core::array::from_fn(|j| F::from_u32(lb[j]));
                acc ^= h.hash_slice(&e)[0].as_canonical_u32();
            }
            let _ = black_box(acc);
        }
        _ => return false,
    }
    true
}

#[inline(never)]
fn p3_hash(op: u8, n: u32, i: &In) -> bool {
    if op >= 180 {
        return p3_ip(op - 180, n, i);
    }
    let rel = op - 145;
    let (fam, k) = (rel % 5, rel / 5);
    match fam {
        0 => p3_p2::<_, _, 24, 14, 10>(k, n, i, p3_mersenne_31::default_mersenne31_poseidon2_24()),
        1 => p3_p2::<_, _, 16, 8, 8>(k, n, i, p3_baby_bear::default_babybear_poseidon2_16()),
        2 => p3_p2::<_, _, 24, 16, 8>(k, n, i, p3_baby_bear::default_babybear_poseidon2_24()),
        3 => p3_p2::<_, _, 16, 8, 8>(k, n, i, p3_koala_bear::default_koalabear_poseidon2_16()),
        _ => p3_p2::<_, _, 24, 16, 8>(k, n, i, p3_koala_bear::default_koalabear_poseidon2_24()),
    }
}

#[inline(always)]
fn p3_ip_of<F: p3_field::PrimeField32>(n: u32, i: &In) {
    let a: Vec<F> = (0..IP_LEN).map(|j| F::from_u32(i.s(j))).collect();
    let b: Vec<F> = (0..IP_LEN).map(|j| F::from_u32(i.s(j + 7))).collect();
    let mut acc = F::ZERO;
    for _ in 0..n {
        let (a, b) = (black_box(&a[..]), black_box(&b[..]));
        let mut s = F::ZERO;
        for (x, y) in a.iter().zip(b) {
            s += *x * *y;
        }
        acc += s;
    }
    let _ = black_box(acc);
}
#[inline(never)]
fn p3_ip(k: u8, n: u32, i: &In) -> bool {
    match k {
        0 => p3_ip_of::<p3_mersenne_31::Mersenne31>(n, i),
        1 => p3_ip_of::<p3_baby_bear::BabyBear>(n, i),
        2 => p3_ip_of::<p3_koala_bear::KoalaBear>(n, i),
        _ => return false,
    }
    true
}

#[inline(always)]
fn p3_dot_of<F: p3_field::PrimeField32>(n: u32, i: &In) {
    let a: Vec<F> = (0..IP_LEN).map(|j| F::from_u32(i.s(j))).collect();
    let b: Vec<F> = (0..IP_LEN).map(|j| F::from_u32(i.s(j + 7))).collect();
    let a_arr: &[F; IP_LEN] = (&a[..]).try_into().unwrap();
    let b_arr: &[F; IP_LEN] = (&b[..]).try_into().unwrap();
    let mut acc = F::ZERO;
    for _ in 0..n {
        acc += F::dot_product::<IP_LEN>(black_box(a_arr), black_box(b_arr));
    }
    let _ = black_box(acc);
}

#[inline(never)]
fn p3_dot(k: u8, n: u32, i: &In) -> bool {
    match k {
        0 => p3_dot_of::<p3_baby_bear::BabyBear>(n, i),
        1 => p3_dot_of::<p3_koala_bear::KoalaBear>(n, i),
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- Starkraft stark-field

#[inline(never)]
fn starkraft(k: u8, n: u32, i: &In) -> bool {
    use stark_field::{Ext, Fp};
    let mut x = Fp::from_u32(i.w(0));
    let y = Fp::from_u32(i.w(1));
    let v = |j| Fp::from_u32(i.w(j));
    let mut ea = Ext([v(0), v(1), v(2), v(3)]);
    let mut eb = Ext([v(4), v(5), v(6), v(7)]);
    match k {
        0 => chain!(n, x, x + y),
        1 => chain!(n, x, x - y),
        2 => chain!(n, x, -black_box(x)),
        3 => chain!(n, x, x * y),
        4 => chain!(n, x, x.square()),
        5 => chain!(n, x, x.inverse()),
        6 => chain!(n, x, Fp::new_canonical(black_box(x.as_u32())).unwrap_or(x)),
        7 => fib!(n, ea, eb, ea + eb),
        8 => fib!(n, ea, eb, ea - eb),
        9 => fib!(n, ea, eb, ea * eb),
        10 => chain!(n, ea, ea.square()),
        11 => chain!(n, ea, ea.inverse()),
        12 => chain!(n, ea, {
            let mut b = [0u8; 16];
            ea.to_monty_bytes(&mut b);
            Ext::from_monty_bytes(black_box(&b)).unwrap_or(ea)
        }),
        13 => {
            let a: Vec<Fp> = (0..IP_LEN).map(|j| Fp::from_u32(i.s(j))).collect();
            let b: Vec<Fp> = (0..IP_LEN).map(|j| Fp::from_u32(i.s(j + 7))).collect();
            let mut acc = Fp::ZERO;
            for _ in 0..n {
                let (a, b) = (black_box(&a[..]), black_box(&b[..]));
                let mut s = Fp::ZERO;
                for (x, y) in a.iter().zip(b) {
                    s += *x * *y;
                }
                acc += s;
            }
            let _ = black_box(acc);
        }
        14 => chain!(n, x, Fp::from_monty(black_box(x.to_monty())).unwrap_or(x)),
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- risc0-core 3.0.2

#[inline(never)]
fn risc0(k: u8, n: u32, i: &In) -> bool {
    use risc0_core::field::baby_bear::{BabyBearElem, BabyBearExtElem};
    use risc0_core::field::Elem;
    let mut x = BabyBearElem::new(i.w(0));
    let y = BabyBearElem::new(i.w(1));
    let v = |j| BabyBearElem::new(i.w(j));
    let mut ea = BabyBearExtElem::new(v(0), v(1), v(2), v(3));
    let mut eb = BabyBearExtElem::new(v(4), v(5), v(6), v(7));
    match k {
        0 => chain!(n, x, x + y),
        1 => chain!(n, x, x * y),
        2 => chain!(n, x, x.inv()),
        3 => fib!(n, ea, eb, ea + eb),
        4 => fib!(n, ea, eb, ea * eb),
        5 => chain!(n, ea, ea.inv()),
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- Aspis Pool (vendored)

#[inline(never)]
fn pool(k: u8, n: u32, i: &In) -> bool {
    use aspis_pool_w24::{compress, permute, Digest24, M31};
    let el = |j: usize| M31((i.s(j) as u64 % 0x7fff_ffff) as u32);
    match k {
        0 => {
            let mut s: [M31; 24] = core::array::from_fn(el);
            for _ in 0..n {
                permute(&mut s);
            }
            let _ = black_box(s);
        }
        1 => {
            let sib: Vec<Digest24> = (0..20)
                .map(|a| core::array::from_fn(|j| el(100 + 10 * a + j)))
                .collect();
            let leaf: Digest24 = core::array::from_fn(el);
            let root = merkle(leaf, &sib, MERKLE_IDX, compress);
            let mut good = true;
            for _ in 0..n {
                good &= merkle(black_box(leaf), &sib, MERKLE_IDX, compress) == root;
            }
            if !black_box(good) {
                return false;
            }
        }
        2 => {
            let mut l: Digest24 = core::array::from_fn(el);
            let r: Digest24 = core::array::from_fn(|j| el(j + 40));
            for _ in 0..n {
                l = compress(black_box(&l), &r);
            }
            let _ = black_box(l);
        }
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- reference kernels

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

#[inline(never)]
fn monty_ref(k: u8, n: u32, i: &In) -> bool {
    let mut x = i.w(0);
    let y = i.w(1);
    match k {
        0 => chain!(n, x, monty_mul_add::<0x7800_0001, 0x77ff_ffff>(x, y)),
        1 => chain!(n, x, monty_mul_add::<0x7f00_0001, 0x7eff_ffff>(x, y)),
        // black_box alone, the baseline for the `neg` rows
        2 => chain!(n, x, black_box(x)),
        3 => {
            let mut q = [x, y, x, y];
            chain!(n, q, black_box(q))
        }
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- batch / poly / ext4 / qm31 kernels

const BATCH_LEN: usize = 64;
const EXT_DOT_LEN: usize = 256;
const EXT_POLY_LEN: usize = 64;

#[inline(never)]
fn ours_new(k: u8, n: u32, i: &In) -> bool {
    use solmath_fields::{BabyBear, BabyBearExt4, KoalaBear, KoalaBearExt4, Qm31, M31};
    macro_rules! dp {
        ($T:ty) => {{
            let a: Vec<$T> = (0..IP_LEN).map(|j| <$T>::reduce(i.s(j) as u64)).collect();
            let b: Vec<$T> = (0..IP_LEN).map(|j| <$T>::reduce(i.s(j + 7) as u64)).collect();
            let mut acc = <$T>::ZERO;
            for _ in 0..n {
                acc = acc.add(<$T>::dot_product(black_box(&a[..]), black_box(&b[..])));
            }
            let _ = black_box(acc);
        }};
    }
    macro_rules! base_eval_poly {
        ($T:ty) => {{
            let c: Vec<$T> = (0..IP_LEN).map(|j| <$T>::reduce(i.s(j) as u64)).collect();
            let mut x = <$T>::reduce(i.w(0) as u64);
            for _ in 0..n {
                x = <$T>::eval_poly(black_box(&c[..]), black_box(x));
            }
            let _ = black_box(x);
        }};
    }
    macro_rules! base_batch_inv {
        ($T:ty) => {{
            let mut vals: Vec<$T> = (0..BATCH_LEN)
                .map(|j| {
                    let v = i.s(j);
                    <$T>::reduce(if v == 0 { 1 } else { v as u64 })
                })
                .collect();
            let mut scratch = alloc::vec![<$T>::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !<$T>::batch_inv(black_box(&mut vals[..]), &mut scratch[..]) {
                    return false;
                }
            }
            let _ = black_box(&vals);
        }};
    }
    macro_rules! ext4_dot_base {
        ($B:ty, $E:ty) => {{
            let a: Vec<$E> = (0..EXT_DOT_LEN)
                .map(|j| {
                    <$E>::new(
                        <$B>::reduce(i.s(4 * j) as u64),
                        <$B>::reduce(i.s(4 * j + 1) as u64),
                        <$B>::reduce(i.s(4 * j + 2) as u64),
                        <$B>::reduce(i.s(4 * j + 3) as u64),
                    )
                })
                .collect();
            let b: Vec<$B> = (0..EXT_DOT_LEN).map(|j| <$B>::reduce(i.s(j + 13) as u64)).collect();
            let mut acc = <$E>::ZERO;
            for _ in 0..n {
                acc = acc.add(<$E>::dot_base(black_box(&a[..]), black_box(&b[..])));
            }
            let _ = black_box(acc);
        }};
    }
    macro_rules! ext4_dot_product {
        ($B:ty, $E:ty) => {{
            let a: Vec<$E> = (0..EXT_DOT_LEN)
                .map(|j| {
                    <$E>::new(
                        <$B>::reduce(i.s(4 * j) as u64),
                        <$B>::reduce(i.s(4 * j + 1) as u64),
                        <$B>::reduce(i.s(4 * j + 2) as u64),
                        <$B>::reduce(i.s(4 * j + 3) as u64),
                    )
                })
                .collect();
            let b: Vec<$E> = (0..EXT_DOT_LEN)
                .map(|j| {
                    <$E>::new(
                        <$B>::reduce(i.s(4 * j + 17) as u64),
                        <$B>::reduce(i.s(4 * j + 18) as u64),
                        <$B>::reduce(i.s(4 * j + 19) as u64),
                        <$B>::reduce(i.s(4 * j + 20) as u64),
                    )
                })
                .collect();
            let mut acc = <$E>::ZERO;
            for _ in 0..n {
                acc = acc.add(<$E>::dot_product(black_box(&a[..]), black_box(&b[..])));
            }
            let _ = black_box(acc);
        }};
    }
    macro_rules! ext4_batch_inv {
        ($B:ty, $E:ty) => {{
            let mut vals: Vec<$E> = (0..BATCH_LEN)
                .map(|j| {
                    let c0 = i.s(4 * j);
                    <$E>::new(
                        <$B>::reduce(if c0 == 0 { 1 } else { c0 as u64 }),
                        <$B>::reduce(i.s(4 * j + 1) as u64),
                        <$B>::reduce(i.s(4 * j + 2) as u64),
                        <$B>::reduce(i.s(4 * j + 3) as u64),
                    )
                })
                .collect();
            let mut scratch = alloc::vec![<$E>::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !<$E>::batch_inv(black_box(&mut vals[..]), &mut scratch[..]) {
                    return false;
                }
            }
            let _ = black_box(&vals);
        }};
    }
    macro_rules! ext4_eval_poly {
        ($B:ty, $E:ty) => {{
            let c: Vec<$E> = (0..EXT_POLY_LEN)
                .map(|j| {
                    <$E>::new(
                        <$B>::reduce(i.s(4 * j) as u64),
                        <$B>::reduce(i.s(4 * j + 1) as u64),
                        <$B>::reduce(i.s(4 * j + 2) as u64),
                        <$B>::reduce(i.s(4 * j + 3) as u64),
                    )
                })
                .collect();
            let mut x = <$E>::new(
                <$B>::reduce(i.w(0) as u64),
                <$B>::reduce(i.w(1) as u64),
                <$B>::reduce(i.w(2) as u64),
                <$B>::reduce(i.w(3) as u64),
            );
            for _ in 0..n {
                x = <$E>::eval_poly(black_box(&c[..]), black_box(x));
            }
            let _ = black_box(x);
        }};
    }
    match k {
        0 => dp!(M31),
        1 => dp!(BabyBear),
        2 => dp!(KoalaBear),
        3 => {
            let v = |m| M31::reduce(i.w(m) as u64);
            let mut a = Qm31::new(v(0), v(1), v(2), v(3));
            chain!(n, a, a.square());
        }
        4 => {
            let v = |m| M31::reduce(i.w(m) as u64);
            let mut a = Qm31::new(v(0), v(1), v(2), v(3));
            chain!(n, a, a.try_inv().unwrap_or(a));
        }
        5 => {
            let xs: Vec<M31> = (0..IP_LEN).map(|j| M31::reduce(i.s(j) as u64)).collect();
            let mut acc = M31::ZERO;
            for _ in 0..n {
                acc = acc.add(M31::sum(black_box(&xs[..])));
            }
            let _ = black_box(acc);
        }
        6 => base_eval_poly!(M31),
        7 => {
            let mut xs: Vec<M31> = (0..BATCH_LEN)
                .map(|j| {
                    let v = i.s(j);
                    M31::reduce(if v == 0 { 1 } else { v as u64 })
                })
                .collect();
            let mut out = alloc::vec![M31::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !M31::batch_inv_into(black_box(&xs[..]), &mut out[..]) {
                    return false;
                }
                xs[0] = out[0];
            }
            let _ = black_box(&out);
        }
        8 => {
            let mut xs: Vec<M31> = (0..BATCH_LEN)
                .map(|j| {
                    let v = i.s(j);
                    M31::reduce(if v == 0 { 1 } else { v as u64 })
                })
                .collect();
            let mut scratch = alloc::vec![M31::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !M31::batch_inv(black_box(&mut xs[..]), &mut scratch[..]) {
                    return false;
                }
            }
            let _ = black_box(&xs);
        }
        9 => base_batch_inv!(BabyBear),
        10 => base_eval_poly!(BabyBear),
        11 => ext4_dot_base!(BabyBear, BabyBearExt4),
        12 => ext4_dot_product!(BabyBear, BabyBearExt4),
        13 => ext4_batch_inv!(BabyBear, BabyBearExt4),
        14 => ext4_eval_poly!(BabyBear, BabyBearExt4),
        15 => base_batch_inv!(KoalaBear),
        16 => base_eval_poly!(KoalaBear),
        17 => ext4_dot_base!(KoalaBear, KoalaBearExt4),
        18 => ext4_dot_product!(KoalaBear, KoalaBearExt4),
        19 => ext4_batch_inv!(KoalaBear, KoalaBearExt4),
        20 => ext4_eval_poly!(KoalaBear, KoalaBearExt4),
        _ => return false,
    }
    true
}

#[inline(never)]
fn p3_qm31_extra(k: u8, n: u32, i: &In) -> bool {
    use p3_mersenne_31::{Mersenne31, QM31};
    match k {
        0 => p3_ext_ops::<Mersenne31, QM31>(3, n, i), // try_inverse
        1 => p3_ext_ops::<Mersenne31, QM31>(4, n, i), // sub
        _ => false,
    }
}

// ---------------------------------------------------------------- sbpf-stark-preview (8a8839bb)

#[inline(never)]
fn sbpf_preview(k: u8, n: u32, i: &In) -> bool {
    use sbpf_stark_preview::{m31_reduce64, BabyBear4, Qm31};
    let mut x = m31_reduce64(i.w(0) as u64);
    let mut qa = Qm31::new([i.w(0), i.w(1), i.w(2), i.w(3)]);
    let mut qb = Qm31::new([i.w(4), i.w(5), i.w(6), i.w(7)]);
    let mut ba = BabyBear4::new([i.w(0), i.w(1), i.w(2), i.w(3)]);
    let mut bb = BabyBear4::new([i.w(4), i.w(5), i.w(6), i.w(7)]);
    match k {
        0 => chain!(n, x, m31_reduce64((x as u64) ^ XK)),
        1 => fib!(n, qa, qb, qa.add(qb)),
        2 => fib!(n, qa, qb, qa.mul_rank7(qb)),
        3 => fib!(n, qa, qb, qa.mul_karatsuba9(qb)),
        4 => fib!(n, ba, bb, ba.add(bb)),
        5 => fib!(n, ba, bb, ba.mul_rank7(bb)),
        6 => fib!(n, ba, bb, ba.mul_schoolbook(bb)),
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- ed25519-pokos (7dfab6fd)

#[inline(never)]
fn ed25519_pokos(k: u8, n: u32, i: &In) -> bool {
    use solana_ed25519_pokos_verifier::{raw, raw_air::RawExt};
    let mut a: raw::Ext = [i.w(0) as u64, i.w(1) as u64, i.w(2) as u64, i.w(3) as u64];
    let mut b: raw::Ext = [i.w(4) as u64, i.w(5) as u64, i.w(6) as u64, i.w(7) as u64];
    let s = i.w(8) as u64;
    let mut ra = RawExt([i.w(0), i.w(1), i.w(2), i.w(3)]);
    let mut rb = RawExt([i.w(4), i.w(5), i.w(6), i.w(7)]);
    match k {
        0 => fib!(n, a, b, raw::add(a, b)),
        1 => fib!(n, a, b, raw::sub(a, b)),
        2 => fib!(n, a, b, raw::mul(a, b)),
        3 => chain!(n, a, raw::mul_base(a, s)),
        4 => fib!(n, ra, rb, ra + rb),
        5 => fib!(n, ra, rb, ra - rb),
        6 => chain!(n, ra, -black_box(ra)),
        7 => fib!(n, ra, rb, ra * rb),
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- aten-constraints (a9401253)

#[inline(never)]
fn aten(k: u8, n: u32, i: &In) -> bool {
    use aten_constraints::QM31;
    let mut a = QM31::from_u32s([i.w(0), i.w(1), i.w(2), i.w(3)]).unwrap();
    let mut b = QM31::from_u32s([i.w(4), i.w(5), i.w(6), i.w(7)]).unwrap();
    match k {
        0 => fib!(n, a, b, a + b),
        1 => fib!(n, a, b, a - b),
        2 => chain!(n, a, -black_box(a)),
        3 => fib!(n, a, b, a * b),
        4 => chain!(n, a, a * a),
        5 => chain!(n, a, a.inverse().unwrap_or(a)),
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- zqash-core (ad3ab6f2)

#[inline(never)]
fn zqash(k: u8, n: u32, i: &In) -> bool {
    use zqash_core::{
        field::{self, Ext as ZqExt, E5, E8},
        poseidon2,
    };
    let mut x = i.w(0) as u64;
    let y = i.w(1) as u64;
    let mut a5 = E5([i.w(0), i.w(1), i.w(2), i.w(3), i.w(4)]);
    let mut b5 = E5([i.w(5), i.w(6), i.w(7), i.w(8), i.w(9)]);
    let mut a8 = E8([i.w(0), i.w(1), i.w(2), i.w(3), i.w(4), i.w(5), i.w(6), i.w(7)]);
    let mut b8 = E8([i.w(8), i.w(9), i.w(10), i.w(11), i.w(12), i.w(13), i.w(14), i.w(15)]);
    let s = i.w(16) as u64;
    match k {
        0 => chain!(n, x, field::mul(x, y)),
        1 => chain!(n, x, field::inv(x)),
        2 => fib!(n, a5, b5, a5.add(&b5)),
        3 => fib!(n, a5, b5, a5.sub(&b5)),
        4 => fib!(n, a5, b5, a5.mul(&b5)),
        5 => chain!(n, a5, a5.scale(s)),
        6 => chain!(n, a5, a5.inverse()),
        7 => {
            let pow: Vec<E5> = (0..EXT_DOT_LEN)
                .map(|j| E5([i.s(5 * j), i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)]))
                .collect();
            let words: Vec<u32> = (0..EXT_DOT_LEN).map(|j| i.s(j + 13)).collect();
            let mut acc = E5::zero();
            for _ in 0..n {
                acc = acc.add(&E5::dot(black_box(&pow[..]), black_box(&words[..])).unwrap());
            }
            let _ = black_box(acc);
        }
        8 => {
            let c: Vec<E5> = (0..EXT_POLY_LEN)
                .map(|j| E5([i.s(5 * j), i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)]))
                .collect();
            let mut acc = E5::zero();
            for _ in 0..n {
                acc = acc.add(&E5::horner_base(black_box(&c[..]), black_box(s)));
            }
            let _ = black_box(acc);
        }
        9 => fib!(n, a8, b8, a8.add(&b8)),
        10 => fib!(n, a8, b8, a8.sub(&b8)),
        11 => fib!(n, a8, b8, a8.mul(&b8)),
        12 => chain!(n, a8, a8.scale(s)),
        13 => chain!(n, a8, a8.inverse()),
        14 => {
            let pow: Vec<E8> = (0..EXT_DOT_LEN)
                .map(|j| E8(core::array::from_fn(|m| i.s(8 * j + m))))
                .collect();
            let words: Vec<u32> = (0..EXT_DOT_LEN).map(|j| i.s(j + 13)).collect();
            let mut acc = E8::zero();
            for _ in 0..n {
                acc = acc.add(&E8::dot(black_box(&pow[..]), black_box(&words[..])).unwrap());
            }
            let _ = black_box(acc);
        }
        15 => {
            let c: Vec<E8> = (0..EXT_POLY_LEN)
                .map(|j| E8(core::array::from_fn(|m| i.s(8 * j + m))))
                .collect();
            let mut acc = E8::zero();
            for _ in 0..n {
                acc = acc.add(&E8::horner_base(black_box(&c[..]), black_box(s)));
            }
            let _ = black_box(acc);
        }
        16 => {
            let mut st: [u64; 16] = core::array::from_fn(|j| i.s(j) as u64);
            for _ in 0..n {
                poseidon2::permute(&mut st);
            }
            let _ = black_box(st);
        }
        17 => {
            let mut l: [u32; 8] = core::array::from_fn(|j| i.s(j));
            let r: [u32; 8] = core::array::from_fn(|j| i.s(j + 40));
            for _ in 0..n {
                l = poseidon2::compress(black_box(&l), &r);
            }
            let _ = black_box(l);
        }
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- audren-stark-core (9192e4a0)

#[inline(never)]
fn audren(k: u8, n: u32, i: &In) -> bool {
    use audren_stark_core::{
        field::{dot_kb4_base, dot_kb4_kb4, dot_kb_base, Kb, Kb4},
        poseidon2::{poseidon2_permute, poseidon2_permute_untweaked},
    };
    let mut x = Kb(i.w(0));
    let y = Kb(i.w(1));
    let mut a = Kb4([Kb(i.w(0)), Kb(i.w(1)), Kb(i.w(2)), Kb(i.w(3))]);
    let mut b = Kb4([Kb(i.w(4)), Kb(i.w(5)), Kb(i.w(6)), Kb(i.w(7))]);
    let s = Kb(i.w(8));
    match k {
        0 => chain!(n, x, x.add(y)),
        1 => chain!(n, x, x.sub(y)),
        2 => chain!(n, x, black_box(x).neg()),
        3 => chain!(n, x, x.mul(y)),
        4 => chain!(n, x, x.square()),
        5 => chain!(n, x, Kb::from_u64((x.as_u32() as u64) ^ XK)),
        6 => chain!(n, x, x.inv().unwrap_or(x)),
        7 => chain!(n, x, Kb::from_canonical(black_box(x.as_u32())).unwrap_or(x)),
        8 => fib!(n, a, b, a.add(b)),
        9 => fib!(n, a, b, a.sub(b)),
        10 => chain!(n, a, black_box(a).neg()),
        11 => fib!(n, a, b, a.mul(b)),
        12 => chain!(n, a, a.square()),
        13 => chain!(n, a, a.scale(s)),
        14 => chain!(n, a, a.inv().unwrap_or(a)),
        15 => {
            let va: Vec<Kb> = (0..IP_LEN).map(|j| Kb(i.s(j))).collect();
            let vb: Vec<Kb> = (0..IP_LEN).map(|j| Kb(i.s(j + 7))).collect();
            let mut acc = Kb::ZERO;
            for _ in 0..n {
                acc = acc.add(dot_kb_base(black_box(&va[..]), black_box(&vb[..])));
            }
            let _ = black_box(acc);
        }
        16 => {
            let va: Vec<Kb4> = (0..EXT_DOT_LEN)
                .map(|j| Kb4([Kb(i.s(4 * j)), Kb(i.s(4 * j + 1)), Kb(i.s(4 * j + 2)), Kb(i.s(4 * j + 3))]))
                .collect();
            let vb: Vec<Kb> = (0..EXT_DOT_LEN).map(|j| Kb(i.s(j + 13))).collect();
            let mut acc = Kb4::ZERO;
            for _ in 0..n {
                acc = acc.add(dot_kb4_base(black_box(&va[..]), black_box(&vb[..])));
            }
            let _ = black_box(acc);
        }
        17 => {
            const N128: usize = 128;
            let va: Vec<Kb4> = (0..N128)
                .map(|j| Kb4([Kb(i.s(4 * j)), Kb(i.s(4 * j + 1)), Kb(i.s(4 * j + 2)), Kb(i.s(4 * j + 3))]))
                .collect();
            let vb: Vec<Kb4> = (0..N128)
                .map(|j| Kb4([Kb(i.s(4 * j + 17)), Kb(i.s(4 * j + 18)), Kb(i.s(4 * j + 19)), Kb(i.s(4 * j + 20))]))
                .collect();
            let mut acc = Kb4::ZERO;
            for _ in 0..n {
                acc = acc.add(dot_kb4_kb4(black_box(&va[..]), black_box(&vb[..])));
            }
            let _ = black_box(acc);
        }
        18 => {
            let mut st: [Kb; 32] = core::array::from_fn(|j| Kb(i.s(j)));
            for _ in 0..n {
                st = poseidon2_permute_untweaked(st);
            }
            let _ = black_box(st);
        }
        19 => {
            let mut st: [Kb; 32] = core::array::from_fn(|j| Kb(i.s(j)));
            for _ in 0..n {
                st = poseidon2_permute(st, 0);
            }
            let _ = black_box(st);
        }
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- zk9-withdraw-arith (848c8bee)

#[inline(never)]
fn zk9(k: u8, n: u32, i: &In) -> bool {
    use zk9_field_third_party::field::{Ext, F};
    let mut x = F::new(i.w(0)).unwrap();
    let y = F::new(i.w(1)).unwrap();
    let mut ea = Ext::canonical([i.w(0), i.w(1), i.w(2), i.w(3), i.w(4), i.w(5), i.w(6), i.w(7)]).unwrap();
    let mut eb = Ext::canonical([i.w(8), i.w(9), i.w(10), i.w(11), i.w(12), i.w(13), i.w(14), i.w(15)]).unwrap();
    let s = F::new(i.w(16)).unwrap();
    match k {
        0 => chain!(n, x, x + y),
        1 => chain!(n, x, x - y),
        2 => chain!(n, x, -black_box(x)),
        3 => chain!(n, x, x * y),
        4 => chain!(n, x, x.inverse().unwrap_or(x)),
        5 => chain!(n, x, F::new(black_box(x.canonical())).unwrap_or(x)),
        6 => chain!(n, x, F::from_montgomery(black_box(x.montgomery())).unwrap_or(x)),
        7 => fib!(n, ea, eb, ea + eb),
        8 => fib!(n, ea, eb, ea - eb),
        9 => chain!(n, ea, -black_box(ea)),
        10 => fib!(n, ea, eb, ea * eb),
        11 => chain!(n, ea, ea.scale(s)),
        12 => chain!(n, ea, ea.inverse().unwrap_or(ea)),
        13 => chain!(n, ea, {
            let mut buf = [0u8; 32];
            let _ = ea.encode(&mut buf);
            Ext::decode(black_box(&buf), false).unwrap_or(ea)
        }),
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- Plonky3 0.8.0 width-32 Poseidon2

#[inline(never)]
fn p3_w32(k: u8, n: u32, i: &In) -> bool {
    match k {
        0 => p3_p2::<_, _, 32, 16, 8>(0, n, i, p3_koala_bear::default_koalabear_poseidon2_32()),
        1 => p3_p2::<_, _, 32, 16, 8>(0, n, i, p3_baby_bear::default_babybear_poseidon2_32()),
        _ => false,
    }
}

// ---------------------------------------------------------------- solmath-fields 0.2.0 wide / batch_inv_into / merkle

#[inline(never)]
fn ours_v020(k: u8, n: u32, i: &In) -> bool {
    use solmath_fields::{
        baby_bear::poseidon2 as bp, koala_bear::poseidon2 as kp, poseidon2 as mp,
        BabyBear, BabyBearExt4, BabyBearExt4Wide, KoalaBear, KoalaBearExt4, KoalaBearExt4Wide,
        M31,
    };
    macro_rules! ext4_wide_ops {
        ($op:expr, $B:ty, $E:ty, $W:ty) => {{
            let v = |m| <$B>::reduce(i.w(m) as u64);
            let mut a = <$W>::from_ext4(<$E>::new(v(0), v(1), v(2), v(3)));
            let mut b = <$W>::from_ext4(<$E>::new(v(4), v(5), v(6), v(7)));
            let s = v(8).get() as u64;
            match $op {
                0 => fib!(n, a, b, a.add(b)),
                1 => fib!(n, a, b, a.sub(b)),
                2 => fib!(n, a, b, a.mul(b)),
                3 => chain!(n, a, a.square()),
                4 => chain!(n, a, a.mul_base(s)),
                _ => return false,
            }
        }};
    }
    macro_rules! base_batch_inv_into {
        ($T:ty) => {{
            let mut xs: Vec<$T> = (0..BATCH_LEN)
                .map(|j| {
                    let v = i.s(j);
                    <$T>::reduce(if v == 0 { 1 } else { v as u64 })
                })
                .collect();
            let mut out = alloc::vec![<$T>::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !<$T>::batch_inv_into(black_box(&xs[..]), &mut out[..]) {
                    return false;
                }
                xs[0] = out[0];
            }
            let _ = black_box(&out);
        }};
    }
    macro_rules! ext4_batch_inv_into {
        ($B:ty, $E:ty) => {{
            let mut xs: Vec<$E> = (0..BATCH_LEN)
                .map(|j| {
                    let c0 = i.s(4 * j);
                    <$E>::new(
                        <$B>::reduce(if c0 == 0 { 1 } else { c0 as u64 }),
                        <$B>::reduce(i.s(4 * j + 1) as u64),
                        <$B>::reduce(i.s(4 * j + 2) as u64),
                        <$B>::reduce(i.s(4 * j + 3) as u64),
                    )
                })
                .collect();
            let mut out = alloc::vec![<$E>::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !<$E>::batch_inv_into(black_box(&xs[..]), &mut out[..]) {
                    return false;
                }
                xs[0] = out[0];
            }
            let _ = black_box(&out);
        }};
    }
    macro_rules! merkle20_verify {
        ($F:ty, $DG:expr, $m:path) => {{
            use $m as mk;
            let el = |j: usize| <$F>::reduce(i.s(j) as u64);
            let sib: Vec<[$F; $DG]> = (0..20)
                .map(|a| core::array::from_fn(|j| el(100 + 10 * a + j)))
                .collect();
            let leaf: [$F; $DG] = core::array::from_fn(el);
            let root = mk::root_from_path(&leaf, MERKLE_IDX as u64, &sib);
            let mut good = true;
            for _ in 0..n {
                good &= mk::verify_path(&root, black_box(&leaf), MERKLE_IDX as u64, &sib, 20);
            }
            if !black_box(good) {
                return false;
            }
        }};
    }
    match k {
        0 => {
            let mut x = M31::reduce(i.w(0) as u64).get() as u64;
            let y = M31::reduce(i.w(1) as u64).get() as u64;
            chain!(n, x, M31::mul_wide(x, y));
        }
        1 => {
            let mut x = BabyBear::reduce(i.w(0) as u64).get() as u64;
            let y = BabyBear::reduce(i.w(1) as u64).get() as u64;
            chain!(n, x, BabyBear::mul_wide(x, y));
        }
        2 => {
            let mut x = KoalaBear::reduce(i.w(0) as u64).get() as u64;
            let y = KoalaBear::reduce(i.w(1) as u64).get() as u64;
            chain!(n, x, KoalaBear::mul_wide(x, y));
        }
        3..=7 => ext4_wide_ops!(k - 3, BabyBear, BabyBearExt4, BabyBearExt4Wide),
        8..=12 => ext4_wide_ops!(k - 8, KoalaBear, KoalaBearExt4, KoalaBearExt4Wide),
        13 => base_batch_inv_into!(BabyBear),
        14 => ext4_batch_inv_into!(BabyBear, BabyBearExt4),
        15 => base_batch_inv_into!(KoalaBear),
        16 => ext4_batch_inv_into!(KoalaBear, KoalaBearExt4),
        17 => merkle20_verify!(M31, 10, mp::merkle),
        18 => merkle20_verify!(BabyBear, 8, bp::w16::merkle),
        19 => merkle20_verify!(BabyBear, 8, bp::w24::merkle),
        20 => merkle20_verify!(KoalaBear, 8, kp::w16::merkle),
        21 => merkle20_verify!(KoalaBear, 8, kp::w24::merkle),
        _ => return false,
    }
    true
}

// ---------------------------------------------------------------- BabyBear & KoalaBear Ext5 / Ext10

macro_rules! ours_ext5_bench {
    ($fname:ident, $B:ty, $E:path) => {
        #[inline(never)]
        fn $fname(k: u8, n: u32, i: &In) -> bool {
            type B = $B;
            use $E as E;
            let mk = |l: [u32; 5]| E::from_limbs(l).unwrap_or(E::ZERO);
            let q = |m: usize| mk([i.w(m), i.w(m + 1), i.w(m + 2), i.w(m + 3), i.w(m + 4)]);
            let mut a = q(0);
            let mut b = q(5);
            let c = q(10);
            let s = B::reduce(i.w(20) as u64);
            match k {
                0 => fib!(n, a, b, a.add(b)),
                1 => fib!(n, a, b, a.sub(b)),
                2 => chain!(n, a, black_box(a).neg()),
                3 => fib!(n, a, b, a.mul(b)),
                4 => chain!(n, a, a.square()),
                5 => chain!(n, a, a.mul_base(s)),
                6 => chain!(n, a, a.frobenius()),
                7 => chain!(n, a, a.try_inv().unwrap_or(a)),
                8 => chain!(n, a, E::from_le_bytes(&black_box(a.to_le_bytes())).unwrap_or(a)),
                9 => {
                    let xs: Vec<E> = (0..EXT_DOT_LEN)
                        .map(|j| mk([i.s(5 * j), i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)]))
                        .collect();
                    let bs: Vec<B> = (0..EXT_DOT_LEN).map(|j| B::reduce(i.s(j + 13) as u64)).collect();
                    let mut acc = E::ZERO;
                    for _ in 0..n {
                        acc = acc.add(E::dot_base(black_box(&xs[..]), black_box(&bs[..])));
                    }
                    let _ = black_box(acc);
                }
                10 => {
                    let xs: Vec<E> = (0..EXT_DOT_LEN)
                        .map(|j| mk([i.s(5 * j), i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)]))
                        .collect();
                    let ys: Vec<E> = (0..EXT_DOT_LEN)
                        .map(|j| mk([i.s(5 * j + 17), i.s(5 * j + 18), i.s(5 * j + 19), i.s(5 * j + 20), i.s(5 * j + 21)]))
                        .collect();
                    let mut acc = E::ZERO;
                    for _ in 0..n {
                        acc = acc.add(E::dot_product(black_box(&xs[..]), black_box(&ys[..])));
                    }
                    let _ = black_box(acc);
                }
                11 => {
                    let mut vals: Vec<E> = (0..BATCH_LEN)
                        .map(|j| {
                            let c0 = i.s(5 * j);
                            mk([if c0 == 0 { 1 } else { c0 }, i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)])
                        })
                        .collect();
                    let mut scratch = alloc::vec![E::ZERO; BATCH_LEN];
                    for _ in 0..n {
                        if !E::batch_inv(black_box(&mut vals[..]), &mut scratch[..]) {
                            return false;
                        }
                    }
                    let _ = black_box(&vals);
                }
                12 => {
                    let cs: Vec<E> = (0..EXT_POLY_LEN)
                        .map(|j| mk([i.s(5 * j), i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)]))
                        .collect();
                    let mut x = a;
                    for _ in 0..n {
                        x = E::eval_poly(black_box(&cs[..]), black_box(x));
                    }
                    let _ = black_box(x);
                }
                13 => fib!(n, a, b, a.mul_add(b, c)),
                14 => fib!(n, a, b, a.mul_double(b)),
                _ => return false,
            }
            true
        }
    };
}

ours_ext5_bench!(ours_bb5, solmath_fields::BabyBear, solmath_fields::BabyBearExt5);
ours_ext5_bench!(ours_kb5, solmath_fields::KoalaBear, solmath_fields::KoalaBearExt5);

macro_rules! ours_ext10_bench {
    ($fname:ident, $B:ty, $F:path, $G:ty) => {
        #[inline(never)]
        fn $fname(k: u8, n: u32, i: &In) -> bool {
            type B = $B;
            use $F as F;
            type G = $G;
            let mk = |l: [u32; 5]| F::from_limbs(l).unwrap_or(F::ZERO);
            let q = |m: usize| mk([i.w(m), i.w(m + 1), i.w(m + 2), i.w(m + 3), i.w(m + 4)]);
            let mut a = G::new(q(0), q(5));
            let mut b = G::new(q(10), q(15));
            let f = q(12);
            let s = B::reduce(i.w(20) as u64);
            match k {
                0 => fib!(n, a, b, a.add(b)),
                1 => fib!(n, a, b, a.sub(b)),
                2 => chain!(n, a, black_box(a).neg()),
                3 => fib!(n, a, b, a.mul(b)),
                4 => chain!(n, a, a.square()),
                5 => chain!(n, a, a.mul_base(s)),
                6 => chain!(n, a, a.mul_f(f)),
                7 => chain!(n, a, a.try_inv().unwrap_or(a)),
                8 => chain!(n, a, G::from_le_bytes(&black_box(a.to_le_bytes())).unwrap_or(a)),
                9 => {
                    let gs: Vec<G> = (0..EXT_POLY_LEN)
                        .map(|j| {
                            G::new(
                                mk([i.s(10 * j), i.s(10 * j + 1), i.s(10 * j + 2), i.s(10 * j + 3), i.s(10 * j + 4)]),
                                mk([i.s(10 * j + 5), i.s(10 * j + 6), i.s(10 * j + 7), i.s(10 * j + 8), i.s(10 * j + 9)]),
                            )
                        })
                        .collect();
                    let fs: Vec<F> = (0..EXT_POLY_LEN)
                        .map(|j| mk([i.s(5 * j + 11), i.s(5 * j + 12), i.s(5 * j + 13), i.s(5 * j + 14), i.s(5 * j + 15)]))
                        .collect();
                    let mut acc = G::ZERO;
                    for _ in 0..n {
                        acc = acc.add(G::dot_f(black_box(&gs[..]), black_box(&fs[..])));
                    }
                    let _ = black_box(acc);
                }
                10 => {
                    let gs: Vec<G> = (0..EXT_POLY_LEN)
                        .map(|j| {
                            G::new(
                                mk([i.s(10 * j), i.s(10 * j + 1), i.s(10 * j + 2), i.s(10 * j + 3), i.s(10 * j + 4)]),
                                mk([i.s(10 * j + 5), i.s(10 * j + 6), i.s(10 * j + 7), i.s(10 * j + 8), i.s(10 * j + 9)]),
                            )
                        })
                        .collect();
                    let hs: Vec<G> = (0..EXT_POLY_LEN)
                        .map(|j| {
                            G::new(
                                mk([i.s(10 * j + 23), i.s(10 * j + 24), i.s(10 * j + 25), i.s(10 * j + 26), i.s(10 * j + 27)]),
                                mk([i.s(10 * j + 28), i.s(10 * j + 29), i.s(10 * j + 30), i.s(10 * j + 31), i.s(10 * j + 32)]),
                            )
                        })
                        .collect();
                    let mut acc = G::ZERO;
                    for _ in 0..n {
                        acc = acc.add(G::dot_product(black_box(&gs[..]), black_box(&hs[..])));
                    }
                    let _ = black_box(acc);
                }
                11 => {
                    let mut vals: Vec<G> = (0..BATCH_LEN)
                        .map(|j| {
                            let c0 = i.s(10 * j);
                            G::new(
                                mk([if c0 == 0 { 1 } else { c0 }, i.s(10 * j + 1), i.s(10 * j + 2), i.s(10 * j + 3), i.s(10 * j + 4)]),
                                mk([i.s(10 * j + 5), i.s(10 * j + 6), i.s(10 * j + 7), i.s(10 * j + 8), i.s(10 * j + 9)]),
                            )
                        })
                        .collect();
                    let mut scratch = alloc::vec![G::ZERO; BATCH_LEN];
                    for _ in 0..n {
                        if !G::batch_inv(black_box(&mut vals[..]), &mut scratch[..]) {
                            return false;
                        }
                    }
                    let _ = black_box(&vals);
                }
                12 => {
                    let gs: Vec<G> = (0..EXT_POLY_LEN)
                        .map(|j| {
                            G::new(
                                mk([i.s(10 * j), i.s(10 * j + 1), i.s(10 * j + 2), i.s(10 * j + 3), i.s(10 * j + 4)]),
                                mk([i.s(10 * j + 5), i.s(10 * j + 6), i.s(10 * j + 7), i.s(10 * j + 8), i.s(10 * j + 9)]),
                            )
                        })
                        .collect();
                    let bs: Vec<B> = (0..EXT_POLY_LEN).map(|j| B::reduce(i.s(j + 13) as u64)).collect();
                    let mut acc = G::ZERO;
                    for _ in 0..n {
                        acc = acc.add(G::dot_base(black_box(&gs[..]), black_box(&bs[..])));
                    }
                    let _ = black_box(acc);
                }
                13 => fib!(n, a, b, a.mul_add(b, a)),
                _ => return false,
            }
            true
        }
    };
}

ours_ext10_bench!(ours_bb10, solmath_fields::BabyBear, solmath_fields::BabyBearExt5, solmath_fields::BabyBearExt10);
ours_ext10_bench!(ours_kb10, solmath_fields::KoalaBear, solmath_fields::KoalaBearExt5, solmath_fields::KoalaBearExt10);

#[inline(always)]
fn p3_ext5_ops<F, E>(k: u8, n: u32, i: &In) -> bool
where
    F: p3_field::PrimeField32,
    E: p3_field::ExtensionField<F> + p3_field::extension::HasFrobenius<F>,
{
    let mut x = E::from_basis_coefficients_fn(|j| F::from_u32(i.w(j)));
    let mut y = E::from_basis_coefficients_fn(|j| F::from_u32(i.w(j + 5)));
    match k {
        0 => fib!(n, x, y, x + y),
        1 => fib!(n, x, y, x - y),
        2 => fib!(n, x, y, x * y),
        3 => chain!(n, x, x.square()),
        4 => chain!(n, x, x.try_inverse().unwrap_or(x)),
        5 => chain!(n, x, x.frobenius()),
        _ => return false,
    }
    true
}

#[inline(never)]
fn p3_bb5(k: u8, n: u32, i: &In) -> bool {
    use p3_baby_bear::BabyBear as F;
    type E = p3_field::extension::BinomialExtensionField<F, 5>;
    p3_ext5_ops::<F, E>(k, n, i)
}

#[inline(never)]
fn p3_kb5(k: u8, n: u32, i: &In) -> bool {
    use p3_koala_bear::KoalaBear as F;
    type E = p3_field::extension::QuinticTrinomialExtensionField<F>;
    p3_ext5_ops::<F, E>(k, n, i)
}

// ---------------------------------------------------------------- Goldilocks (solmath-fields + Plonky3 0.8.0)

#[inline(never)]
fn ours_gl(k: u8, n: u32, i: &In) -> bool {
    use solmath_fields::Goldilocks;
    let mut x = Goldilocks::reduce(i.w64(0));
    let mut y = Goldilocks::reduce(i.w64(1));
    match k {
        0 => fib!(n, x, y, x.add(y)),
        1 => fib!(n, x, y, x.sub(y)),
        2 => chain!(n, x, black_box(x).neg()),
        3 => fib!(n, x, y, x.mul(y)),
        4 => chain!(n, x, x.square()),
        5 => chain!(n, x, Goldilocks::reduce(x.get() ^ XK)),
        6 => chain!(n, x, x.try_inv().unwrap_or(x)),
        7 => chain!(n, x, x.pow(XK)),
        8 => chain!(n, x, Goldilocks::from_le_bytes(black_box(x.to_le_bytes())).unwrap_or(x)),
        9 => chain!(n, x, Goldilocks::new(black_box(x.get())).unwrap_or(x)),
        _ => return false,
    }
    true
}

#[inline(never)]
fn ours_gl2(k: u8, n: u32, i: &In) -> bool {
    use solmath_fields::{Goldilocks, GoldilocksExt2};
    let v = |j| Goldilocks::reduce(i.w64(j));
    let mut x = GoldilocksExt2::new(v(0), v(1));
    let mut y = GoldilocksExt2::new(v(2), v(3));
    let s = v(4);
    match k {
        0 => fib!(n, x, y, x.add(y)),
        1 => fib!(n, x, y, x.sub(y)),
        2 => chain!(n, x, black_box(x).neg()),
        3 => fib!(n, x, y, x.mul(y)),
        4 => chain!(n, x, x.square()),
        5 => chain!(n, x, x.mul_base(s)),
        6 => chain!(n, x, x.try_inv().unwrap_or(x)),
        7 => chain!(n, x, GoldilocksExt2::from_le_bytes(&black_box(x.to_le_bytes())).unwrap_or(x)),
        _ => return false,
    }
    true
}

#[inline(never)]
fn ours_gl5(k: u8, n: u32, i: &In) -> bool {
    use solmath_fields::{Goldilocks, GoldilocksExt5};
    let v = |j| Goldilocks::reduce(i.w64(j));
    let mut x = GoldilocksExt5::new(v(0), v(1), v(2), v(3), v(4));
    let mut y = GoldilocksExt5::new(v(5), v(6), v(7), v(8), v(9));
    let s = v(10);
    match k {
        0 => fib!(n, x, y, x.add(y)),
        1 => fib!(n, x, y, x.sub(y)),
        2 => chain!(n, x, black_box(x).neg()),
        3 => fib!(n, x, y, x.mul(y)),
        4 => chain!(n, x, x.square()),
        5 => chain!(n, x, x.mul_base(s)),
        6 => chain!(n, x, x.try_inv().unwrap_or(x)),
        7 => chain!(n, x, GoldilocksExt5::from_le_bytes(&black_box(x.to_le_bytes())).unwrap_or(x)),
        _ => return false,
    }
    true
}

#[inline(never)]
fn ours_gl_batch(k: u8, n: u32, i: &In) -> bool {
    use solmath_fields::{Goldilocks, GoldilocksExt2, GoldilocksExt5};
    let gl = |j| Goldilocks::reduce(i.w64(j));
    let gl2 = |j| GoldilocksExt2::new(gl(2 * j), gl(2 * j + 1));
    let gl5 = |j| GoldilocksExt5::new(gl(5 * j), gl(5 * j + 1), gl(5 * j + 2), gl(5 * j + 3), gl(5 * j + 4));
    match k {
        0 => {
            let a: Vec<Goldilocks> = (0..IP_LEN).map(gl).collect();
            let b: Vec<Goldilocks> = (0..IP_LEN).map(|j| gl(j + 7)).collect();
            let mut acc = Goldilocks::ZERO;
            for _ in 0..n {
                let (a, b) = (black_box(&a[..]), black_box(&b[..]));
                let mut s = Goldilocks::ZERO;
                for (x, y) in a.iter().zip(b) {
                    s = s.add(x.mul(*y));
                }
                acc = acc.add(s);
            }
            let _ = black_box(acc);
        }
        1 => {
            let a: Vec<Goldilocks> = (0..IP_LEN).map(gl).collect();
            let b: Vec<Goldilocks> = (0..IP_LEN).map(|j| gl(j + 7)).collect();
            let mut acc = Goldilocks::ZERO;
            for _ in 0..n {
                acc = acc.add(Goldilocks::dot_product(black_box(&a[..]), black_box(&b[..])));
            }
            let _ = black_box(acc);
        }
        2 => {
            let xs: Vec<Goldilocks> = (0..IP_LEN).map(gl).collect();
            let mut acc = Goldilocks::ZERO;
            for _ in 0..n {
                acc = acc.add(Goldilocks::sum(black_box(&xs[..])));
            }
            let _ = black_box(acc);
        }
        3 => {
            let c: Vec<Goldilocks> = (0..IP_LEN).map(gl).collect();
            let mut x = gl(0);
            for _ in 0..n {
                x = Goldilocks::eval_poly(black_box(&c[..]), black_box(x));
            }
            let _ = black_box(x);
        }
        4 => {
            let mut vals: Vec<Goldilocks> = (0..BATCH_LEN)
                .map(|j| {
                    let v = i.w64(j);
                    Goldilocks::reduce(if v == 0 { 1 } else { v })
                })
                .collect();
            let mut scratch = alloc::vec![Goldilocks::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !Goldilocks::batch_inv(black_box(&mut vals[..]), &mut scratch[..]) {
                    return false;
                }
            }
            let _ = black_box(&vals);
        }
        5 => {
            let a: Vec<GoldilocksExt2> = (0..EXT_DOT_LEN).map(gl2).collect();
            let b: Vec<Goldilocks> = (0..EXT_DOT_LEN).map(|j| gl(j + 13)).collect();
            let mut acc = GoldilocksExt2::ZERO;
            for _ in 0..n {
                acc = acc.add(GoldilocksExt2::dot_base(black_box(&a[..]), black_box(&b[..])));
            }
            let _ = black_box(acc);
        }
        6 => {
            let a: Vec<GoldilocksExt2> = (0..EXT_DOT_LEN).map(gl2).collect();
            let b: Vec<GoldilocksExt2> = (0..EXT_DOT_LEN).map(|j| gl2(j + 17)).collect();
            let mut acc = GoldilocksExt2::ZERO;
            for _ in 0..n {
                acc = acc.add(GoldilocksExt2::dot_product(black_box(&a[..]), black_box(&b[..])));
            }
            let _ = black_box(acc);
        }
        7 => {
            let mut vals: Vec<GoldilocksExt2> = (0..BATCH_LEN)
                .map(|j| {
                    let c0 = i.w64(2 * j);
                    GoldilocksExt2::new(Goldilocks::reduce(if c0 == 0 { 1 } else { c0 }), gl(2 * j + 1))
                })
                .collect();
            let mut scratch = alloc::vec![GoldilocksExt2::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !GoldilocksExt2::batch_inv(black_box(&mut vals[..]), &mut scratch[..]) {
                    return false;
                }
            }
            let _ = black_box(&vals);
        }
        8 => {
            let c: Vec<GoldilocksExt2> = (0..EXT_POLY_LEN).map(gl2).collect();
            let mut x = gl2(0);
            for _ in 0..n {
                x = GoldilocksExt2::eval_poly(black_box(&c[..]), black_box(x));
            }
            let _ = black_box(x);
        }
        9 => {
            let a: Vec<GoldilocksExt5> = (0..EXT_DOT_LEN).map(gl5).collect();
            let b: Vec<Goldilocks> = (0..EXT_DOT_LEN).map(|j| gl(j + 13)).collect();
            let mut acc = GoldilocksExt5::ZERO;
            for _ in 0..n {
                acc = acc.add(GoldilocksExt5::dot_base(black_box(&a[..]), black_box(&b[..])));
            }
            let _ = black_box(acc);
        }
        10 => {
            let a: Vec<GoldilocksExt5> = (0..EXT_DOT_LEN).map(gl5).collect();
            let b: Vec<GoldilocksExt5> = (0..EXT_DOT_LEN).map(|j| gl5(j + 17)).collect();
            let mut acc = GoldilocksExt5::ZERO;
            for _ in 0..n {
                acc = acc.add(GoldilocksExt5::dot_product(black_box(&a[..]), black_box(&b[..])));
            }
            let _ = black_box(acc);
        }
        11 => {
            let mut vals: Vec<GoldilocksExt5> = (0..BATCH_LEN)
                .map(|j| {
                    let c0 = i.w64(5 * j);
                    GoldilocksExt5::new(
                        Goldilocks::reduce(if c0 == 0 { 1 } else { c0 }),
                        gl(5 * j + 1),
                        gl(5 * j + 2),
                        gl(5 * j + 3),
                        gl(5 * j + 4),
                    )
                })
                .collect();
            let mut scratch = alloc::vec![GoldilocksExt5::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !GoldilocksExt5::batch_inv(black_box(&mut vals[..]), &mut scratch[..]) {
                    return false;
                }
            }
            let _ = black_box(&vals);
        }
        12 => {
            let c: Vec<GoldilocksExt5> = (0..EXT_POLY_LEN).map(gl5).collect();
            let mut x = gl5(0);
            for _ in 0..n {
                x = GoldilocksExt5::eval_poly(black_box(&c[..]), black_box(x));
            }
            let _ = black_box(x);
        }
        _ => return false,
    }
    true
}

macro_rules! ours_gl_p2 {
    ($k:expr, $n:expr, $i:expr, $W:expr, $perm:path, $hash:path, $comp:expr) => {{
        use solmath_fields::Goldilocks as F;
        let (k, n, i) = ($k, $n, $i);
        let el = |j: usize| F::reduce(i.w64(j));
        let dom = F::reduce(7);
        match k {
            0 => {
                let mut s: [F; $W] = core::array::from_fn(el);
                for _ in 0..n {
                    $perm(&mut s);
                }
                let _ = black_box(s);
            }
            1 | 2 | 3 => {
                let len = [8usize, 16, 64][(k - 1) as usize];
                let mut buf: Vec<F> = (0..len).map(el).collect();
                for _ in 0..n {
                    let h = $hash(dom, black_box(&buf[..]));
                    buf[0] = h[0];
                }
                let _ = black_box(&buf);
            }
            4 => {
                let mut l: [F; 4] = core::array::from_fn(el);
                let r: [F; 4] = core::array::from_fn(|j| el(j + 40));
                for _ in 0..n {
                    l = $comp(dom, black_box(&l), &r);
                }
                let _ = black_box(l);
            }
            5 => {
                let sib: Vec<[F; 4]> = (0..20)
                    .map(|a| core::array::from_fn(|j| el(100 + 4 * a + j)))
                    .collect();
                let leaf: [F; 4] = core::array::from_fn(el);
                let c = |a: &[F; 4], b: &[F; 4]| $comp(dom, a, b);
                let root = merkle(leaf, &sib, MERKLE_IDX, &c);
                let mut good = true;
                for _ in 0..n {
                    good &= merkle(black_box(leaf), &sib, MERKLE_IDX, &c) == root;
                }
                if !black_box(good) {
                    return false;
                }
            }
            6 => {
                let bytes = i.bytes64();
                let mut acc = 0u64;
                for _ in 0..n {
                    let lb = limbs10(black_box(&bytes));
                    let e: [F; 10] = core::array::from_fn(|j| F::new(lb[j]).unwrap());
                    acc ^= $hash(dom, &e)[0].get();
                }
                let _ = black_box(acc);
            }
            _ => return false,
        }
        true
    }};
}

#[inline(never)]
fn ours_gl_hash(rel: u8, n: u32, i: &In) -> bool {
    use solmath_fields::goldilocks::poseidon2::{w12, w16, w8};
    let (fam, k) = (rel / 7, rel % 7);
    match fam {
        0 => ours_gl_p2!(k, n, i, 8, w8::permute, w8::hash, |_d, a, b| w8::compress(a, b)),
        1 => ours_gl_p2!(k, n, i, 12, w12::permute, w12::hash, w12::compress),
        2 => ours_gl_p2!(k, n, i, 16, w16::permute, w16::hash, w16::compress),
        _ => false,
    }
}

#[inline(never)]
fn p3_gl(k: u8, n: u32, i: &In) -> bool {
    use p3_field::{extension::BinomialExtensionField, BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64};
    use p3_goldilocks::Goldilocks as F;
    type E2 = BinomialExtensionField<F, 2>;
    type E5 = BinomialExtensionField<F, 5>;
    let mut x = F::from_u64(i.w64(0));
    let mut y = F::from_u64(i.w64(1));
    let mut a2 = E2::from_basis_coefficients_fn(|j| F::from_u64(i.w64(j)));
    let mut b2 = E2::from_basis_coefficients_fn(|j| F::from_u64(i.w64(j + 2)));
    let mut a5 = E5::from_basis_coefficients_fn(|j| F::from_u64(i.w64(j)));
    let mut b5 = E5::from_basis_coefficients_fn(|j| F::from_u64(i.w64(j + 5)));
    match k {
        0 => fib!(n, x, y, x + y),
        1 => fib!(n, x, y, x - y),
        2 => chain!(n, x, -black_box(x)),
        3 => fib!(n, x, y, x * y),
        4 => chain!(n, x, x.square()),
        5 => chain!(n, x, x.try_inverse().unwrap_or(x)),
        6 => chain!(n, x, F::from_u64(black_box(x.as_canonical_u64()))),
        7 => chain!(n, x, x.exp_u64(XK)),
        8 => fib!(n, a2, b2, a2 + b2),
        9 => fib!(n, a2, b2, a2 - b2),
        10 => chain!(n, a2, -black_box(a2)),
        11 => fib!(n, a2, b2, a2 * b2),
        12 => chain!(n, a2, a2.square()),
        13 => chain!(n, a2, a2.try_inverse().unwrap_or(a2)),
        14 => fib!(n, a5, b5, a5 + b5),
        15 => fib!(n, a5, b5, a5 - b5),
        16 => chain!(n, a5, -black_box(a5)),
        17 => fib!(n, a5, b5, a5 * b5),
        18 => chain!(n, a5, a5.square()),
        19 => chain!(n, a5, a5.try_inverse().unwrap_or(a5)),
        _ => return false,
    }
    true
}

#[inline(always)]
fn p3_p2_gl<P, const W: usize, const R: usize>(k: u8, n: u32, i: &In, perm: P) -> bool
where
    P: p3_symmetric::CryptographicPermutation<[p3_goldilocks::Goldilocks; W]>,
{
    use p3_field::{PrimeCharacteristicRing, PrimeField64};
    use p3_goldilocks::Goldilocks as F;
    use p3_symmetric::{CryptographicHasher, PaddingFreeSponge, PseudoCompressionFunction, TruncatedPermutation};
    let el = |j: usize| F::from_u64(i.w64(j));
    match k {
        0 => {
            let mut s: [F; W] = core::array::from_fn(el);
            for _ in 0..n {
                perm.permute_mut(&mut s);
            }
            let _ = black_box(s);
        }
        1 | 2 | 3 => {
            let h = PaddingFreeSponge::<P, W, R, 4>::new(perm);
            let len = [8usize, 16, 64][(k - 1) as usize];
            let mut buf: Vec<F> = (0..len).map(el).collect();
            for _ in 0..n {
                let o = h.hash_slice(black_box(&buf[..]));
                buf[0] = o[0];
            }
            let _ = black_box(&buf);
        }
        4 => {
            let c = TruncatedPermutation::<P, 2, 4, W>::new(perm);
            let mut l: [F; 4] = core::array::from_fn(el);
            let r: [F; 4] = core::array::from_fn(|j| el(j + 40));
            for _ in 0..n {
                l = c.compress([black_box(l), r]);
            }
            let _ = black_box(l);
        }
        5 => {
            let c = TruncatedPermutation::<P, 2, 4, W>::new(perm);
            let sib: Vec<[F; 4]> = (0..20)
                .map(|a| core::array::from_fn(|j| el(100 + 4 * a + j)))
                .collect();
            let leaf: [F; 4] = core::array::from_fn(el);
            let f = |a: &[F; 4], b: &[F; 4]| c.compress([*a, *b]);
            let root = merkle(leaf, &sib, MERKLE_IDX, &f);
            let mut good = true;
            for _ in 0..n {
                good &= merkle(black_box(leaf), &sib, MERKLE_IDX, &f) == root;
            }
            if !black_box(good) {
                return false;
            }
        }
        6 => {
            let h = PaddingFreeSponge::<P, W, R, 4>::new(perm);
            let bytes = i.bytes64();
            let mut acc = 0u64;
            for _ in 0..n {
                let lb = limbs10(black_box(&bytes));
                let e: [F; 10] = core::array::from_fn(|j| F::from_u64(lb[j]));
                acc ^= h.hash_slice(&e)[0].as_canonical_u64();
            }
            let _ = black_box(acc);
        }
        _ => return false,
    }
    true
}

#[inline(never)]
fn p3_gl_hash(rel: u8, n: u32, i: &In) -> bool {
    if rel == 21 {
        use p3_field::PrimeCharacteristicRing;
        use p3_goldilocks::Goldilocks as F;
        let a: Vec<F> = (0..IP_LEN).map(|j| F::from_u64(i.w64(j))).collect();
        let b: Vec<F> = (0..IP_LEN).map(|j| F::from_u64(i.w64(j + 7))).collect();
        let mut acc = F::ZERO;
        for _ in 0..n {
            let (a, b) = (black_box(&a[..]), black_box(&b[..]));
            let mut s = F::ZERO;
            for (x, y) in a.iter().zip(b) {
                s += *x * *y;
            }
            acc += s;
        }
        let _ = black_box(acc);
        return true;
    }
    let (fam, k) = (rel / 7, rel % 7);
    match fam {
        0 => p3_p2_gl::<_, 8, 4>(k, n, i, p3_goldilocks::default_goldilocks_poseidon2_8()),
        1 => p3_p2_gl::<_, 12, 8>(k, n, i, p3_goldilocks::default_goldilocks_poseidon2_12()),
        2 => p3_p2_gl::<_, 16, 12>(k, n, i, p3_goldilocks::default_goldilocks_poseidon2_16()),
        _ => false,
    }
}

/// The variable-time (Euclidean) Goldilocks inversions.
#[inline(never)]
fn ours_gl_vartime(k: u8, n: u32, i: &In) -> bool {
    use solmath_fields::{Goldilocks, GoldilocksExt2, GoldilocksExt5};
    let v = |j| Goldilocks::reduce(i.w64(j));
    let mut x = v(0);
    match k {
        // Same chain as `gl.inv` (alternates between a value and its inverse).
        0 => chain!(n, x, x.try_inv_vartime().unwrap_or(x)),
        // A fresh pseudo-random input each time; costs one `reduce(x ^ XK)` more.
        1 => chain!(n, x, Goldilocks::reduce(x.try_inv_vartime().unwrap_or(x).get() ^ XK)),
        2 => {
            let mut x = GoldilocksExt2::new(v(0), v(1));
            chain!(n, x, x.try_inv_vartime().unwrap_or(x))
        }
        3 => {
            let mut x = GoldilocksExt5::new(v(0), v(1), v(2), v(3), v(4));
            chain!(n, x, x.try_inv_vartime().unwrap_or(x))
        }
        4 => {
            let mut vals: Vec<Goldilocks> = (0..BATCH_LEN)
                .map(|j| {
                    let v = i.w64(j);
                    Goldilocks::reduce(if v == 0 { 1 } else { v })
                })
                .collect();
            let mut scratch = alloc::vec![Goldilocks::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !Goldilocks::batch_inv_vartime(black_box(&mut vals[..]), &mut scratch[..]) {
                    return false;
                }
            }
            let _ = black_box(&vals);
        }
        5 => {
            let mut vals: Vec<GoldilocksExt2> = (0..BATCH_LEN)
                .map(|j| {
                    let c0 = i.w64(2 * j);
                    GoldilocksExt2::new(Goldilocks::reduce(if c0 == 0 { 1 } else { c0 }), v(2 * j + 1))
                })
                .collect();
            let mut scratch = alloc::vec![GoldilocksExt2::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !GoldilocksExt2::batch_inv_vartime(black_box(&mut vals[..]), &mut scratch[..]) {
                    return false;
                }
            }
            let _ = black_box(&vals);
        }
        6 => {
            let mut vals: Vec<GoldilocksExt5> = (0..BATCH_LEN)
                .map(|j| {
                    let c0 = i.w64(5 * j);
                    GoldilocksExt5::new(
                        Goldilocks::reduce(if c0 == 0 { 1 } else { c0 }),
                        v(5 * j + 1),
                        v(5 * j + 2),
                        v(5 * j + 3),
                        v(5 * j + 4),
                    )
                })
                .collect();
            let mut scratch = alloc::vec![GoldilocksExt5::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !GoldilocksExt5::batch_inv_vartime(black_box(&mut vals[..]), &mut scratch[..]) {
                    return false;
                }
            }
            let _ = black_box(&vals);
        }
        // The fixed-chain inverse on the same fresh-input sequence as case 1.
        7 => chain!(n, x, Goldilocks::reduce(x.try_inv().unwrap_or(x).get() ^ XK)),
        _ => return false,
    }
    true
}

#[inline(never)]
fn gl_ref(k: u8, n: u32, i: &In) -> bool {
    match k {
        0 => {
            let mut x = i.w64(0);
            chain!(n, x, black_box(x));
        }
        1 => {
            let mut q = [i.w64(0), i.w64(1), i.w64(2), i.w64(3), i.w64(4)];
            chain!(n, q, black_box(q));
        }
        _ => return false,
    }
    true
}

#[inline(never)]
fn ours_v020_merged(k: u8, n: u32, i: &In) -> bool {
    use solmath_fields::goldilocks::poseidon2 as gp;
    use solmath_fields::{
        BabyBearExt10, BabyBearExt5, Goldilocks, GoldilocksExt2, GoldilocksExt5, KoalaBearExt10,
        KoalaBearExt5,
    };
    match k {
        0 => {
            let xs: Vec<BabyBearExt5> = (0..BATCH_LEN)
                .map(|j| {
                    let c0 = i.s(5 * j);
                    BabyBearExt5::from_limbs([if c0 == 0 { 1 } else { c0 }, i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)]).unwrap_or(BabyBearExt5::ONE)
                })
                .collect();
            let mut out = alloc::vec![BabyBearExt5::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !BabyBearExt5::batch_inv_into(black_box(&xs[..]), &mut out[..]) {
                    return false;
                }
            }
            let _ = black_box(&out);
        }
        1 => {
            let xs: Vec<BabyBearExt10> = (0..BATCH_LEN)
                .map(|j| {
                    let c0 = i.s(10 * j);
                    BabyBearExt10::new(
                        BabyBearExt5::from_limbs([if c0 == 0 { 1 } else { c0 }, i.s(10 * j + 1), i.s(10 * j + 2), i.s(10 * j + 3), i.s(10 * j + 4)]).unwrap_or(BabyBearExt5::ONE),
                        BabyBearExt5::from_limbs([i.s(10 * j + 5), i.s(10 * j + 6), i.s(10 * j + 7), i.s(10 * j + 8), i.s(10 * j + 9)]).unwrap_or(BabyBearExt5::ZERO),
                    )
                })
                .collect();
            let mut out = alloc::vec![BabyBearExt10::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !BabyBearExt10::batch_inv_into(black_box(&xs[..]), &mut out[..]) {
                    return false;
                }
            }
            let _ = black_box(&out);
        }
        2 => {
            let xs: Vec<KoalaBearExt5> = (0..BATCH_LEN)
                .map(|j| {
                    let c0 = i.s(5 * j);
                    KoalaBearExt5::from_limbs([if c0 == 0 { 1 } else { c0 }, i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)]).unwrap_or(KoalaBearExt5::ONE)
                })
                .collect();
            let mut out = alloc::vec![KoalaBearExt5::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !KoalaBearExt5::batch_inv_into(black_box(&xs[..]), &mut out[..]) {
                    return false;
                }
            }
            let _ = black_box(&out);
        }
        3 => {
            let xs: Vec<KoalaBearExt10> = (0..BATCH_LEN)
                .map(|j| {
                    let c0 = i.s(10 * j);
                    KoalaBearExt10::new(
                        KoalaBearExt5::from_limbs([if c0 == 0 { 1 } else { c0 }, i.s(10 * j + 1), i.s(10 * j + 2), i.s(10 * j + 3), i.s(10 * j + 4)]).unwrap_or(KoalaBearExt5::ONE),
                        KoalaBearExt5::from_limbs([i.s(10 * j + 5), i.s(10 * j + 6), i.s(10 * j + 7), i.s(10 * j + 8), i.s(10 * j + 9)]).unwrap_or(KoalaBearExt5::ZERO),
                    )
                })
                .collect();
            let mut out = alloc::vec![KoalaBearExt10::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !KoalaBearExt10::batch_inv_into(black_box(&xs[..]), &mut out[..]) {
                    return false;
                }
            }
            let _ = black_box(&out);
        }
        4 => {
            let xs: Vec<Goldilocks> = (0..BATCH_LEN)
                .map(|j| {
                    let v = i.w64(j);
                    Goldilocks::reduce(if v == 0 { 1 } else { v })
                })
                .collect();
            let mut out = alloc::vec![Goldilocks::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !Goldilocks::batch_inv_into(black_box(&xs[..]), &mut out[..]) {
                    return false;
                }
            }
            let _ = black_box(&out);
        }
        5 => {
            let xs: Vec<GoldilocksExt2> = (0..BATCH_LEN)
                .map(|j| {
                    let v0 = i.w64(2 * j);
                    GoldilocksExt2::new(
                        Goldilocks::reduce(if v0 == 0 { 1 } else { v0 }),
                        Goldilocks::reduce(i.w64(2 * j + 1)),
                    )
                })
                .collect();
            let mut out = alloc::vec![GoldilocksExt2::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !GoldilocksExt2::batch_inv_into(black_box(&xs[..]), &mut out[..]) {
                    return false;
                }
            }
            let _ = black_box(&out);
        }
        6 => {
            let xs: Vec<GoldilocksExt5> = (0..BATCH_LEN)
                .map(|j| {
                    let v0 = i.w64(5 * j);
                    GoldilocksExt5::new(
                        Goldilocks::reduce(if v0 == 0 { 1 } else { v0 }),
                        Goldilocks::reduce(i.w64(5 * j + 1)),
                        Goldilocks::reduce(i.w64(5 * j + 2)),
                        Goldilocks::reduce(i.w64(5 * j + 3)),
                        Goldilocks::reduce(i.w64(5 * j + 4)),
                    )
                })
                .collect();
            let mut out = alloc::vec![GoldilocksExt5::ZERO; BATCH_LEN];
            for _ in 0..n {
                if !GoldilocksExt5::batch_inv_into(black_box(&xs[..]), &mut out[..]) {
                    return false;
                }
            }
            let _ = black_box(&out);
        }
        7 => {
            let leaf: [Goldilocks; 4] = core::array::from_fn(|j| Goldilocks::reduce(i.w64(j)));
            let sib: [[Goldilocks; 4]; 20] =
                core::array::from_fn(|j| core::array::from_fn(|k| Goldilocks::reduce(i.w64(j + k + 4))));
            let root = gp::w8::merkle::root_from_path(&leaf, MERKLE_IDX as u64, &sib);
            let mut ok = true;
            for _ in 0..n {
                ok &= gp::w8::merkle::verify_path(
                    black_box(&root),
                    black_box(&leaf),
                    MERKLE_IDX as u64,
                    black_box(&sib[..]),
                    20,
                );
            }
            if !ok {
                return false;
            }
        }
        8 => {
            let leaf: [Goldilocks; 4] = core::array::from_fn(|j| Goldilocks::reduce(i.w64(j)));
            let sib: [[Goldilocks; 4]; 20] =
                core::array::from_fn(|j| core::array::from_fn(|k| Goldilocks::reduce(i.w64(j + k + 4))));
            let root = gp::w12::merkle::root_from_path(&leaf, MERKLE_IDX as u64, &sib);
            let mut ok = true;
            for _ in 0..n {
                ok &= gp::w12::merkle::verify_path(
                    black_box(&root),
                    black_box(&leaf),
                    MERKLE_IDX as u64,
                    black_box(&sib[..]),
                    20,
                );
            }
            if !ok {
                return false;
            }
        }
        9 => {
            let leaf: [Goldilocks; 4] = core::array::from_fn(|j| Goldilocks::reduce(i.w64(j)));
            let sib: [[Goldilocks; 4]; 20] =
                core::array::from_fn(|j| core::array::from_fn(|k| Goldilocks::reduce(i.w64(j + k + 4))));
            let root = gp::w16::merkle::root_from_path(&leaf, MERKLE_IDX as u64, &sib);
            let mut ok = true;
            for _ in 0..n {
                ok &= gp::w16::merkle::verify_path(
                    black_box(&root),
                    black_box(&leaf),
                    MERKLE_IDX as u64,
                    black_box(&sib[..]),
                    20,
                );
            }
            if !ok {
                return false;
            }
        }
        _ => return false,
    }
    true
}
