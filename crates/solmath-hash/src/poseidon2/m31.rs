//! Poseidon2 over M31 at width 24: 8 full rounds, 22 partial rounds, `x^5`.
//!
//! The constants and output match Plonky3's `default_mersenne31_poseidon2_24`.
//! [`compress`] and [`hash`] are plain constructions over the permutation with a
//! caller-supplied domain; Aspis's own note and tree hashes can be written with them.
use solmath_fields::m31::lanes::P64;
use solmath_fields::M31;

/// Permutation state width in `M31` elements.
pub const WIDTH: usize = 24;
/// Sponge rate in field elements.
pub const RATE: usize = 14;
/// Digest length in field elements (about 310 bits).
pub const DIGEST: usize = 10;
/// Ten-element `M31` Poseidon2 digest.
pub type Digest = [M31; DIGEST];

const INITIAL: [[u32; 24]; 4] = [
    [
        0x1feaba61, 0x53224454, 0x6bceb9e2, 0x5019f9b4, 0x48726592, 0x2b22d0a8, 0x6151bbf9,
        0x2f474b21, 0x2eb5f337, 0x3b645d87, 0x0942cef0, 0x65228c52, 0x78ffb30f, 0x4d2837c8,
        0x0e17ac4f, 0x05546686, 0x046c06cc, 0x0b51c3b6, 0x568db763, 0x38b334e4, 0x57f5acf0,
        0x19d32611, 0x77d02f4b, 0x6c82e9b8,
    ],
    [
        0x7148c1b6, 0x08067c75, 0x46d1e8c9, 0x30973b07, 0x20614f3b, 0x5c3ff851, 0x30503329,
        0x4972e7cc, 0x02d1d8bc, 0x09d5bfa6, 0x097104c0, 0x7ba49a34, 0x4a07c2fc, 0x24c1ee69,
        0x28a6ab41, 0x5d9108a0, 0x3a7851c7, 0x1dd495f9, 0x12b49ff4, 0x7bad5760, 0x5fed64c2,
        0x66f5c96c, 0x7eafbd02, 0x39b3593b,
    ],
    [
        0x4a653b49, 0x75091dc1, 0x56e488e0, 0x1704a355, 0x745e4ff3, 0x392ef16e, 0x31e33fdf,
        0x02c28c66, 0x36c3083a, 0x3104d1fa, 0x5b03cda3, 0x6641e1af, 0x37754b56, 0x396f5af9,
        0x1a1a461a, 0x688e26f2, 0x6f829784, 0x1bb91d69, 0x5b788016, 0x704aa5c5, 0x0181869c,
        0x41211e56, 0x0ce803a0, 0x23bff3a0,
    ],
    [
        0x17fb7064, 0x47317220, 0x76914b53, 0x219c1905, 0x16655528, 0x4df35544, 0x60808465,
        0x3350f833, 0x03bccdc7, 0x0a87180a, 0x017a99f5, 0x6e945726, 0x15445504, 0x780533b1,
        0x3b91bf38, 0x3fc77eb1, 0x4b4d960e, 0x3cd93d2e, 0x0ea4e976, 0x1d5306cc, 0x3a7ac284,
        0x0ec22934, 0x4d979713, 0x51a41c65,
    ],
];

const FINAL: [[u32; 24]; 4] = [
    [
        0x1c662299, 0x057c955a, 0x7ab6c0f2, 0x25a6ad0a, 0x75850b58, 0x48fd3793, 0x0b4366b1,
        0x0fdd0d49, 0x7db419f9, 0x49b9cc0f, 0x48949716, 0x29c35890, 0x76445485, 0x1c27d30c,
        0x10aa7a3b, 0x30f34fb6, 0x6fe06435, 0x02135ecd, 0x6caaba96, 0x3eb290d0, 0x22fd8d3b,
        0x768b1525, 0x5be95814, 0x523d7fe9,
    ],
    [
        0x55e94cec, 0x47c42e1f, 0x1aa53b5e, 0x2fd1fe7e, 0x59230e91, 0x7472da66, 0x6443f2df,
        0x2d9de19d, 0x6f7f6a84, 0x77800430, 0x0f014bc8, 0x7bf3d095, 0x26afd318, 0x582561f7,
        0x5ee3198c, 0x6acc0000, 0x2f315e26, 0x27cac040, 0x2595081e, 0x5963b7da, 0x7e073565,
        0x6cf3f5f1, 0x09f8a3a4, 0x0da8ccfe,
    ],
    [
        0x60be2365, 0x7ed742f5, 0x668b8031, 0x4bb03494, 0x59019333, 0x700e2878, 0x1cc45856,
        0x1d1617f7, 0x7b988da6, 0x4eb4936c, 0x78c9f87e, 0x63ce3e94, 0x7178341b, 0x45bc2f86,
        0x05b775bc, 0x704b0244, 0x29eed278, 0x47f43032, 0x2127b2e5, 0x1997903f, 0x24b3ce03,
        0x0c32298c, 0x7d2b6f3a, 0x17fcaa81,
    ],
    [
        0x72f37fef, 0x3028e7a9, 0x5edd4d96, 0x1f96583b, 0x4cd6918a, 0x14880f0e, 0x69170359,
        0x173cbd33, 0x0969e7f4, 0x6e7f23ab, 0x6182ea87, 0x4dcb1f5c, 0x585fa113, 0x729cb3b6,
        0x01b3a27a, 0x1ba173e7, 0x4b33bcea, 0x63d93bbb, 0x6b3fbf99, 0x6f17e9d1, 0x0c3dd8ba,
        0x0bc1f9a8, 0x64d3f370, 0x465a6a18,
    ],
];

const INTERNAL: [u32; 22] = [
    0x22776a11, 0x5fa34268, 0x1415528d, 0x563fbd14, 0x34f45244, 0x120ea1b6, 0x261368a5, 0x27665ec1,
    0x36be2805, 0x345c4784, 0x17efdcc1, 0x393e6530, 0x6da0b4b8, 0x31e5ded3, 0x675b27ac, 0x0ae88c30,
    0x577841cc, 0x5fe06dec, 0x56b0691a, 0x7242de1f, 0x3c377529, 0x339b7523,
];

// The kernels use wrapping arithmetic so that their cost is the same whether or
// not the program is built with `overflow-checks`. No operation wraps: the
// bounds are given on each function and proved in `proofs/lean`.

/// Apply the 4x4 MDS block `[2 3 1 1; 1 2 3 1; 1 1 2 3; 3 1 1 2]` to four
/// canonical lanes `< P`, returning four lanes `< 7 P`.
#[inline(always)]
fn block4(a: u64, b: u64, c: u64, d: u64) -> (u64, u64, u64, u64) {
    let t = a.wrapping_add(b).wrapping_add(c).wrapping_add(d);
    (
        t.wrapping_add(a).wrapping_add(b << 1u32),
        t.wrapping_add(b).wrapping_add(c << 1u32),
        t.wrapping_add(c).wrapping_add(d << 1u32),
        t.wrapping_add(d).wrapping_add(a << 1u32),
    )
}

/// S-box `x^5 mod P` for any `x < 2 P` (so `x^2 < 2^64` and `x4 * x < 2^63`).
#[inline(always)]
fn sbox_small(x: u64) -> u64 {
    let x2 = x.wrapping_mul(x) % P64;
    let x4 = x2.wrapping_mul(x2) % P64;
    x4.wrapping_mul(x) % P64
}

/// S-box `(x)^5 mod P` for `x < 50 P`.
#[inline(always)]
fn sbox(x: u64) -> u64 {
    sbox_small(x % P64)
}

/// Compute the four column sums of `s` (`< 7 P` per lane -> `< 42 P` per sum)
/// in a separate pass so `c0..c3` stay in registers without spilling.
#[inline(always)]
fn sum_cols(s: &[u64; WIDTH], col: &mut [u64; 4]) {
    let mut c0 = 0u64;
    let mut c1 = 0u64;
    let mut c2 = 0u64;
    let mut c3 = 0u64;
    let mut k = 0usize;
    while k < WIDTH {
        c0 = c0.wrapping_add(s[k]);
        c1 = c1.wrapping_add(s[k.wrapping_add(1)]);
        c2 = c2.wrapping_add(s[k.wrapping_add(2)]);
        c3 = c3.wrapping_add(s[k.wrapping_add(3)]);
        k = k.wrapping_add(4);
    }
    col[0] = c0;
    col[1] = c1;
    col[2] = c2;
    col[3] = c3;
}

/// Initial external linear layer reading directly from `state`, storing block
/// outputs (`< 7 P`) in `s` and writing the four column sums (`< 42 P`) to `col`.
#[inline(always)]
fn init_external(state: &[M31; WIDTH], s: &mut [u64; WIDTH], col: &mut [u64; 4]) {
    let mut k = 0usize;
    while k < WIDTH {
        let (y0, y1, y2, y3) = block4(
            state[k].get() as u64,
            state[k.wrapping_add(1)].get() as u64,
            state[k.wrapping_add(2)].get() as u64,
            state[k.wrapping_add(3)].get() as u64,
        );
        s[k] = y0;
        s[k.wrapping_add(1)] = y1;
        s[k.wrapping_add(2)] = y2;
        s[k.wrapping_add(3)] = y3;
        k = k.wrapping_add(4);
    }
    sum_cols(s, col);
}

/// One full round with the previous column sums `col` folded into the S-box
/// input and the new column sums written back to `col` in place.
#[inline(never)]
fn full_round_carry(s: &mut [u64; WIDTH], col: &mut [u64; 4], rc: &[u32; WIDTH]) {
    let p0 = col[0];
    let p1 = col[1];
    let p2 = col[2];
    let p3 = col[3];
    let mut k = 0usize;
    while k < WIDTH {
        let a = sbox(s[k].wrapping_add(p0).wrapping_add(rc[k] as u64));
        let b = sbox(
            s[k.wrapping_add(1)]
                .wrapping_add(p1)
                .wrapping_add(rc[k.wrapping_add(1)] as u64),
        );
        let c = sbox(
            s[k.wrapping_add(2)]
                .wrapping_add(p2)
                .wrapping_add(rc[k.wrapping_add(2)] as u64),
        );
        let d = sbox(
            s[k.wrapping_add(3)]
                .wrapping_add(p3)
                .wrapping_add(rc[k.wrapping_add(3)] as u64),
        );
        let (y0, y1, y2, y3) = block4(a, b, c, d);
        s[k] = y0;
        s[k.wrapping_add(1)] = y1;
        s[k.wrapping_add(2)] = y2;
        s[k.wrapping_add(3)] = y3;
        k = k.wrapping_add(4);
    }
    sum_cols(s, col);
}

/// First final full round from canonical lanes `< P`: `s[i] + rc[i] < 2 P`,
/// so the pre-S-box reduction is omitted.
#[inline(always)]
fn full_round_canon(s: &mut [u64; WIDTH], col: &mut [u64; 4], rc: &[u32; WIDTH]) {
    let mut k = 0usize;
    while k < WIDTH {
        let a = sbox_small(s[k].wrapping_add(rc[k] as u64));
        let b = sbox_small(s[k.wrapping_add(1)].wrapping_add(rc[k.wrapping_add(1)] as u64));
        let c = sbox_small(s[k.wrapping_add(2)].wrapping_add(rc[k.wrapping_add(2)] as u64));
        let d = sbox_small(s[k.wrapping_add(3)].wrapping_add(rc[k.wrapping_add(3)] as u64));
        let (y0, y1, y2, y3) = block4(a, b, c, d);
        s[k] = y0;
        s[k.wrapping_add(1)] = y1;
        s[k.wrapping_add(2)] = y2;
        s[k.wrapping_add(3)] = y3;
        k = k.wrapping_add(4);
    }
    sum_cols(s, col);
}

/// Add column sums and reduce all 24 lanes, returning `(rest, w)` where
/// `rest = sum(s[1..24])` and `w = sum_{i=1..23} (s[i] << (i - 1))`.
/// Processes four lanes per iteration from top to bottom so `w` accumulates via
/// Horner's method without pre-reduction stack spills.
#[inline(never)]
fn add_col_reduce_init_partial(s: &mut [u64; WIDTH], col: &[u64; 4]) -> (u64, u64) {
    let c0 = col[0];
    let c1 = col[1];
    let c2 = col[2];
    let c3 = col[3];
    let mut rest = 0u64;
    let mut w = 0u64;
    let mut k = 20usize;
    while k >= 4 {
        let v3 = s[k.wrapping_add(3)].wrapping_add(c3) % P64;
        let v2 = s[k.wrapping_add(2)].wrapping_add(c2) % P64;
        let v1 = s[k.wrapping_add(1)].wrapping_add(c1) % P64;
        let v0 = s[k].wrapping_add(c0) % P64;
        s[k.wrapping_add(3)] = v3;
        s[k.wrapping_add(2)] = v2;
        s[k.wrapping_add(1)] = v1;
        s[k] = v0;
        rest = rest
            .wrapping_add(v3)
            .wrapping_add(v2)
            .wrapping_add(v1)
            .wrapping_add(v0);
        w = (w << 4u32)
            .wrapping_add(v3 << 3u32)
            .wrapping_add(v2 << 2u32)
            .wrapping_add(v1 << 1u32)
            .wrapping_add(v0);
        k = k.wrapping_sub(4);
    }
    let v3 = s[3].wrapping_add(c3) % P64;
    let v2 = s[2].wrapping_add(c2) % P64;
    let v1 = s[1].wrapping_add(c1) % P64;
    s[3] = v3;
    s[2] = v2;
    s[1] = v1;
    s[0] = s[0].wrapping_add(c0) % P64;
    rest = rest.wrapping_add(v3).wrapping_add(v2).wrapping_add(v1);
    w = (w << 3u32)
        .wrapping_add(v3 << 2u32)
        .wrapping_add(v2 << 1u32)
        .wrapping_add(v1);
    (rest, w)
}

#[inline(always)]
fn add_col_store(s: &[u64; WIDTH], col: &[u64; 4], state: &mut [M31; WIDTH]) {
    let c0 = col[0];
    let c1 = col[1];
    let c2 = col[2];
    let c3 = col[3];
    let mut k = 0usize;
    while k < WIDTH {
        state[k] = M31::reduce(s[k].wrapping_add(c0));
        state[k.wrapping_add(1)] = M31::reduce(s[k.wrapping_add(1)].wrapping_add(c1));
        state[k.wrapping_add(2)] = M31::reduce(s[k.wrapping_add(2)].wrapping_add(c2));
        state[k.wrapping_add(3)] = M31::reduce(s[k.wrapping_add(3)].wrapping_add(c3));
        k = k.wrapping_add(4);
    }
}

macro_rules! def_k2_chunk5 {
    ($name:ident,
     $i4:expr, $s2_4:expr,
     $i3:expr, $s2_3:expr,
     $i2:expr, $s2_2:expr,
     $i1:expr, $s2_1:expr,
     $i0:expr, $s2_0:expr) => {
        #[inline(never)]
        fn $name(s: &mut [u64; WIDTH], mut s0: u64, sum1: u64) -> (u64, u64) {
            let v4 = (s[$i4] << $s2_4).wrapping_add(sum1).wrapping_add(s0) % P64;
            s[$i4] = v4;
            s0 >>= 1u32;
            let v3 = (s[$i3] << $s2_3).wrapping_add(sum1).wrapping_add(s0) % P64;
            s[$i3] = v3;
            s0 >>= 1u32;
            let v2 = (s[$i2] << $s2_2).wrapping_add(sum1).wrapping_add(s0) % P64;
            s[$i2] = v2;
            s0 >>= 1u32;
            let v1 = (s[$i1] << $s2_1).wrapping_add(sum1).wrapping_add(s0) % P64;
            s[$i1] = v1;
            s0 >>= 1u32;
            let v0 = (s[$i0] << $s2_0).wrapping_add(sum1).wrapping_add(s0) % P64;
            s[$i0] = v0;
            let r = v4
                .wrapping_add(v3)
                .wrapping_add(v2)
                .wrapping_add(v1)
                .wrapping_add(v0);
            let w = (v4 << 4u32)
                .wrapping_add(v3 << 3u32)
                .wrapping_add(v2 << 2u32)
                .wrapping_add(v1 << 1u32)
                .wrapping_add(v0);
            (r, w)
        }
    };
}

macro_rules! def_k2_chunk4 {
    ($name:ident,
     $i3:expr, $s2_3:expr,
     $i2:expr, $s2_2:expr,
     $i1:expr, $s2_1:expr,
     $i0:expr, $s2_0:expr) => {
        #[inline(never)]
        fn $name(s: &mut [u64; WIDTH], mut s0: u64, sum1: u64) -> (u64, u64) {
            let v3 = (s[$i3] << $s2_3).wrapping_add(sum1).wrapping_add(s0) % P64;
            s[$i3] = v3;
            s0 >>= 1u32;
            let v2 = (s[$i2] << $s2_2).wrapping_add(sum1).wrapping_add(s0) % P64;
            s[$i2] = v2;
            s0 >>= 1u32;
            let v1 = (s[$i1] << $s2_1).wrapping_add(sum1).wrapping_add(s0) % P64;
            s[$i1] = v1;
            s0 >>= 1u32;
            let v0 = (s[$i0] << $s2_0).wrapping_add(sum1).wrapping_add(s0) % P64;
            s[$i0] = v0;
            let r = v3.wrapping_add(v2).wrapping_add(v1).wrapping_add(v0);
            let w = (v3 << 3u32)
                .wrapping_add(v2 << 2u32)
                .wrapping_add(v1 << 1u32)
                .wrapping_add(v0);
            (r, w)
        }
    };
}

def_k2_chunk5!(k2_g4, 23, 13u32, 22, 11u32, 21, 9u32, 20, 7u32, 19, 5u32);
def_k2_chunk5!(k2_g3, 18, 3u32, 17, 1u32, 16, 30u32, 15, 28u32, 14, 26u32);
def_k2_chunk5!(k2_g2, 13, 24u32, 12, 22u32, 11, 20u32, 10, 18u32, 9, 16u32);
def_k2_chunk4!(k2_g1, 8, 14u32, 7, 12u32, 6, 10u32, 5, 8u32);
def_k2_chunk4!(k2_g0, 4, 6u32, 3, 4u32, 2, 2u32, 1, 0u32);

/// Update lanes `1..24` in place for two partial rounds at once, returning
/// `(next_rest, next_w)`. Five 4–5-lane out-of-line chunks shift `s0` down in
/// place, keeping every pre-reduction sum in registers with zero spills.
#[inline(always)]
fn partial_k2_lanes(s: &mut [u64; WIDTH], sum0: u64, sum1: u64) -> (u64, u64) {
    let (r4, w4) = k2_g4(s, sum0 << 22u32, sum1);
    let (r3, w3) = k2_g3(s, sum0 << 17u32, sum1);
    let (r2, w2) = k2_g2(s, sum0 << 12u32, sum1);
    let (r1, w1) = k2_g1(s, sum0 << 7u32, sum1);
    let (r0, w0) = k2_g0(s, sum0 << 3u32, sum1);
    let rest = r4
        .wrapping_add(r3)
        .wrapping_add(r2)
        .wrapping_add(r1)
        .wrapping_add(r0);
    let w = (((((((w4 << 5u32).wrapping_add(w3)) << 5u32).wrapping_add(w2)) << 4u32)
        .wrapping_add(w1))
        << 4u32)
        .wrapping_add(w0);
    (rest, w)
}

/// Update lanes `1..24` for the final partial pair (no `rest` or `w` needed).
#[inline(never)]
fn partial_k2_last(s: &mut [u64; WIDTH], sum0: u64, sum1: u64) {
    let mut s0_sh = sum0 << 22u32;
    let mut i = 23usize;
    let mut sh2 = 13u64;
    while i >= 17 {
        s[i] = s[i]
            .wrapping_shl(sh2 as u32)
            .wrapping_add(sum1)
            .wrapping_add(s0_sh)
            % P64;
        s0_sh >>= 1u32;
        sh2 = sh2.wrapping_sub(2u64);
        i = i.wrapping_sub(1);
    }
    let mut i = 16usize;
    let mut sh2 = 30u64;
    while i >= 1 {
        s[i] = s[i]
            .wrapping_shl(sh2 as u32)
            .wrapping_add(sum1)
            .wrapping_add(s0_sh)
            % P64;
        s0_sh >>= 1u32;
        sh2 = sh2.wrapping_sub(2u64);
        i = i.wrapping_sub(1);
    }
}

/// All 22 partial rounds, executed in 11 pairs using `2^31 ≡ 1 (mod P)` so
/// lanes `1..24` are read, reduced, and written once per two rounds.
#[inline(always)]
fn partial_rounds_k2(s: &mut [u64; WIDTH], mut rest0: u64, mut w0: u64) {
    let mut s0 = s[0];
    let mut r = 0usize;
    while r < 20 {
        let x0 = sbox_small(s0.wrapping_add(INTERNAL[r] as u64));
        let sum0 = rest0.wrapping_add(x0) % P64;
        let s0_mid = rest0.wrapping_add(P64).wrapping_sub(x0) % P64;

        let x1 = sbox_small(s0_mid.wrapping_add(INTERNAL[r.wrapping_add(1)] as u64));
        let rest1 = w0.wrapping_add(sum0.wrapping_mul(23u64));
        let sum1 = rest1.wrapping_add(x1) % P64;
        s0 = rest1.wrapping_add(P64).wrapping_sub(x1) % P64;

        let next = partial_k2_lanes(s, sum0, sum1);
        rest0 = next.0;
        w0 = next.1;
        r = r.wrapping_add(2);
    }
    let x0 = sbox_small(s0.wrapping_add(INTERNAL[20] as u64));
    let sum0 = rest0.wrapping_add(x0) % P64;
    let s0_mid = rest0.wrapping_add(P64).wrapping_sub(x0) % P64;

    let x1 = sbox_small(s0_mid.wrapping_add(INTERNAL[21] as u64));
    let rest1 = w0.wrapping_add(sum0.wrapping_mul(23u64));
    let sum1 = rest1.wrapping_add(x1) % P64;
    s[0] = rest1.wrapping_add(P64).wrapping_sub(x1) % P64;
    partial_k2_last(s, sum0, sum1);
}

/// The width-24 permutation.
#[inline(never)]
pub fn permute(state: &mut [M31; WIDTH]) {
    let mut s = [0u64; WIDTH];
    let mut col = [0u64; 4];
    init_external(state, &mut s, &mut col);
    let mut r = 0usize;
    while r < 4 {
        full_round_carry(&mut s, &mut col, &INITIAL[r]);
        r = r.wrapping_add(1);
    }
    let (rest, w) = add_col_reduce_init_partial(&mut s, &col);
    partial_rounds_k2(&mut s, rest, w);
    full_round_canon(&mut s, &mut col, &FINAL[0]);
    let mut r = 1usize;
    while r < 4 {
        full_round_carry(&mut s, &mut col, &FINAL[r]);
        r = r.wrapping_add(1);
    }
    add_col_store(&s, &col, state);
}

fn digest(st: &[M31; WIDTH]) -> Digest {
    [
        st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9],
    ]
}

/// Two-to-one compression: `permute(left || right || 0 || 0 || 0 || domain)[..10]`.
///
/// Equals Plonky3 0.8.0's `TruncatedPermutation::<_, 2, 10, 24>` when `domain`
/// is `M31::ZERO`, and differs for non-zero `domain` because `domain` is placed
/// in lane 23.
///
/// # Domain separation
///
/// `compress` places `left` in lanes `0..10`, `right` in lanes `10..20`, zeros
/// in lanes `20..23`, and `domain` in lane 23, whereas [`hash`] places the
/// first block in lanes `0..14`, `domain` in lane 14, `input.len() mod P` in
/// lane 15, and zeros in lanes `16..24`. Any single-block hash (`x.len() <= 14`,
/// with `p` equal to `x` zero-padded to 14 elements) therefore equals a
/// domain-zero compression:
/// `hash(d, x) == compress(M31::ZERO, &p[..10], &[p[10], p[11], p[12], p[13], d, M31::reduce(x.len() as u64), M31::ZERO, M31::ZERO, M31::ZERO, M31::ZERO])`.
/// Pass a non-zero `domain` for internal tree nodes so that lane 23 is non-zero
/// and cannot match any single-block [`hash`] layout, or use [`merkle`] which
/// fixes a non-zero node domain and checks path depth and index range.
#[must_use = "computed compression digest is unused"]
pub fn compress(domain: M31, left: &Digest, right: &Digest) -> Digest {
    let mut st = [M31::ZERO; WIDTH];
    let mut i = 0usize;
    while i < DIGEST {
        st[i] = left[i];
        st[i.wrapping_add(DIGEST)] = right[i];
        i = i.wrapping_add(1);
    }
    st[23] = domain;
    permute(&mut st);
    digest(&st)
}

/// Sponge hash. This sponge layout is this crate's own (placing `domain` and
/// `input.len() mod P` in the capacity) and is not Plonky3's
/// `PaddingFreeSponge`.
///
/// # Domain separation
///
/// Places `domain` in lane 14 (`RATE`), `input.len() mod P` in lane 15, and
/// zeros in lanes `16..24` before absorbing 14-element blocks into lanes
/// `0..14`. Single-block inputs (`input.len() <= 14`) leave lane 23 zero and
/// therefore overlap [`compress`] when `compress` is called with `M31::ZERO`;
/// use a non-zero domain in [`compress`] or use [`merkle`] for Merkle trees.
#[must_use = "computed hash digest is unused"]
pub fn hash(domain: M31, input: &[M31]) -> Digest {
    let mut st = [M31::ZERO; WIDTH];
    st[RATE] = domain;
    st[RATE + 1] = M31::reduce(input.len() as u64);
    if input.is_empty() {
        permute(&mut st);
    }
    let mut at = 0usize;
    while at < input.len() {
        let mut lane = 0usize;
        while lane < RATE && at < input.len() {
            st[lane] = st[lane].add(input[at]);
            lane = lane.wrapping_add(1);
            at = at.wrapping_add(1);
        }
        permute(&mut st);
    }
    digest(&st)
}

/// Domain-separated Merkle tree operations over width-24 `M31` Poseidon2.
///
/// [`merkle::node`] places [`merkle::NODE_DOMAIN`] (`2 != 0`) in lane 23, whereas every
/// single-block [`merkle::leaf`] hash leaves lane 23 equal to zero. [`merkle::verify_path`]
/// additionally enforces `path.len() == depth` and `index < 2^depth`.
pub mod merkle {
    use super::{compress, hash, Digest, DIGEST, M31};

    /// Standard non-zero leaf domain constant, distinct from [`NODE_DOMAIN`].
    pub const LEAF_DOMAIN: M31 = M31::ONE;
    /// Fixed non-zero internal-node domain placed in lane 23 by [`node`].
    pub const NODE_DOMAIN: M31 = M31::reduce(2);

    /// Hash a leaf slice with `domain` (for example [`LEAF_DOMAIN`]).
    ///
    /// This sponge layout is this crate's own (placing `domain` and
    /// `input.len() mod P` in the capacity) and is not Plonky3's
    /// `PaddingFreeSponge`.
    pub fn leaf(domain: M31, input: &[M31]) -> Digest {
        hash(domain, input)
    }

    /// Compress two child digests into a parent digest with [`NODE_DOMAIN`] in lane 23.
    pub fn node(left: &Digest, right: &Digest) -> Digest {
        compress(NODE_DOMAIN, left, right)
    }

    /// Fold `leaf_digest` upward along `path` using the low `path.len()` bits of `index`
    /// (`0` = left child, `1` = right child).
    #[must_use = "computed Merkle root is unused"]
    pub fn root_from_path(leaf_digest: &Digest, index: u64, path: &[Digest]) -> Digest {
        let mut cur = *leaf_digest;
        let mut idx = index;
        let mut i = 0usize;
        while i < path.len() {
            if (idx & 1u64) == 1u64 {
                cur = node(&path[i], &cur);
            } else {
                cur = node(&cur, &path[i]);
            }
            idx >>= 1u32;
            i = i.wrapping_add(1);
        }
        cur
    }

    /// Verify that `leaf_digest` at `index` hashes to `root` along a path of exact length `depth`.
    ///
    /// Returns `false` unless `path.len() == depth`, `index < 2^depth`, and the computed root
    /// equals `root`. Always pass a `depth` fixed by the program.
    #[must_use = "Merkle path verification result must be checked"]
    pub fn verify_path(
        root: &Digest,
        leaf_digest: &Digest,
        index: u64,
        path: &[Digest],
        depth: usize,
    ) -> bool {
        if path.len() != depth {
            return false;
        }
        if depth < 64 && (index >> (depth as u32)) != 0 {
            return false;
        }
        let computed = root_from_path(leaf_digest, index, path);
        let mut i = 0usize;
        while i < DIGEST {
            if computed[i].get() != root[i].get() {
                return false;
            }
            i = i.wrapping_add(1);
        }
        true
    }
}
