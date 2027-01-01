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
        30..=39 => ours_bb(op as u8 - 30, n, &i),
        40..=46 => ours_bb4(op as u8 - 40, n, &i),
        50..=59 => ours_kb(op as u8 - 50, n, &i),
        60..=66 => ours_kb4(op as u8 - 60, n, &i),
        70..=107 => ours_hash(op as u8, n, &i),
        110..=119 => p3_m31(op as u8 - 110, n, &i),
        120..=131 => p3_bb(op as u8 - 120, n, &i),
        132..=143 => p3_kb(op as u8 - 132, n, &i),
        145..=182 => p3_hash(op as u8, n, &i),
        185..=199 => starkraft(op as u8 - 185, n, &i),
        200..=205 => risc0(op as u8 - 200, n, &i),
        210..=212 => pool(op as u8 - 210, n, &i),
        215..=218 => monty_ref(op as u8 - 215, n, &i),
        220..=240 => ours_new(op as u8 - 220, n, &i),
        241..=242 => p3_qm31_extra(op as u8 - 241, n, &i),
        243..=249 => sbpf_preview(op as u8 - 243, n, &i),
        256..=270 => ours_bb5((op - 256) as u8, n, &i),
        272..=277 => p3_bb5((op - 272) as u8, n, &i),
        280..=293 => ours_bb10((op - 280) as u8, n, &i),
        300..=314 => ours_kb5((op - 300) as u8, n, &i),
        316..=321 => p3_kb5((op - 316) as u8, n, &i),
        324..=337 => ours_kb10((op - 324) as u8, n, &i),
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
    let q = |k: usize| Quintic([i.w(k), i.w(k + 1), i.w(k + 2), i.w(k + 3), i.w(k + 4)]);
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
                if !M31::batch_inv(black_box(&xs[..]), &mut out[..]) {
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
                if !M31::batch_inv_in_place(black_box(&mut xs[..]), &mut scratch[..]) {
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

// ---------------------------------------------------------------- BabyBear & KoalaBear Ext5 / Ext10

macro_rules! ours_ext5_bench {
    ($fname:ident, $B:ty, $E:path) => {
        #[inline(never)]
        fn $fname(k: u8, n: u32, i: &In) -> bool {
            type B = $B;
            use $E as E;
            let q = |m: usize| E([i.w(m), i.w(m + 1), i.w(m + 2), i.w(m + 3), i.w(m + 4)]);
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
                        .map(|j| E([i.s(5 * j), i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)]))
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
                        .map(|j| E([i.s(5 * j), i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)]))
                        .collect();
                    let ys: Vec<E> = (0..EXT_DOT_LEN)
                        .map(|j| E([i.s(5 * j + 17), i.s(5 * j + 18), i.s(5 * j + 19), i.s(5 * j + 20), i.s(5 * j + 21)]))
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
                            E([if c0 == 0 { 1 } else { c0 }, i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)])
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
                        .map(|j| E([i.s(5 * j), i.s(5 * j + 1), i.s(5 * j + 2), i.s(5 * j + 3), i.s(5 * j + 4)]))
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
            let q = |m: usize| F([i.w(m), i.w(m + 1), i.w(m + 2), i.w(m + 3), i.w(m + 4)]);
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
                                F([i.s(10 * j), i.s(10 * j + 1), i.s(10 * j + 2), i.s(10 * j + 3), i.s(10 * j + 4)]),
                                F([i.s(10 * j + 5), i.s(10 * j + 6), i.s(10 * j + 7), i.s(10 * j + 8), i.s(10 * j + 9)]),
                            )
                        })
                        .collect();
                    let fs: Vec<F> = (0..EXT_POLY_LEN)
                        .map(|j| F([i.s(5 * j + 11), i.s(5 * j + 12), i.s(5 * j + 13), i.s(5 * j + 14), i.s(5 * j + 15)]))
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
                                F([i.s(10 * j), i.s(10 * j + 1), i.s(10 * j + 2), i.s(10 * j + 3), i.s(10 * j + 4)]),
                                F([i.s(10 * j + 5), i.s(10 * j + 6), i.s(10 * j + 7), i.s(10 * j + 8), i.s(10 * j + 9)]),
                            )
                        })
                        .collect();
                    let hs: Vec<G> = (0..EXT_POLY_LEN)
                        .map(|j| {
                            G::new(
                                F([i.s(10 * j + 23), i.s(10 * j + 24), i.s(10 * j + 25), i.s(10 * j + 26), i.s(10 * j + 27)]),
                                F([i.s(10 * j + 28), i.s(10 * j + 29), i.s(10 * j + 30), i.s(10 * j + 31), i.s(10 * j + 32)]),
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
                                F([if c0 == 0 { 1 } else { c0 }, i.s(10 * j + 1), i.s(10 * j + 2), i.s(10 * j + 3), i.s(10 * j + 4)]),
                                F([i.s(10 * j + 5), i.s(10 * j + 6), i.s(10 * j + 7), i.s(10 * j + 8), i.s(10 * j + 9)]),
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
                                F([i.s(10 * j), i.s(10 * j + 1), i.s(10 * j + 2), i.s(10 * j + 3), i.s(10 * j + 4)]),
                                F([i.s(10 * j + 5), i.s(10 * j + 6), i.s(10 * j + 7), i.s(10 * j + 8), i.s(10 * j + 9)]),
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
