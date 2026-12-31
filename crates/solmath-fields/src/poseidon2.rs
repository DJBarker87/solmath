//! Poseidon2 over M31 at width 24: 8 full rounds, 22 partial rounds, `x^5`.
//!
//! The constants and output match Plonky3's `default_mersenne31_poseidon2_24`.
//! [`compress`] and [`hash`] are plain constructions over the permutation with a
//! caller-supplied domain; Aspis's own note and tree hashes can be written with them.
use crate::m31::{M31, P64};

pub const WIDTH: usize = 24;
/// Sponge rate in field elements.
pub const RATE: usize = 14;
/// Digest length in field elements (about 310 bits).
pub const DIGEST: usize = 10;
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

#[inline(always)]
fn sbox(x: u64) -> u64 {
    let x2 = x.wrapping_mul(x) % P64;
    let x4 = x2.wrapping_mul(x2) % P64;
    x4.wrapping_mul(x) % P64
}

/// Lanes below `P` in, lanes below `7 P` out. The four-lane block
/// `[2 3 1 1; 1 2 3 1; 1 1 2 3; 3 1 1 2]` on each group of four.
#[inline(always)]
fn mix_blocks(s: &mut [u64; WIDTH]) {
    let mut k = 0usize;
    while k < WIDTH {
        let a = s[k];
        let b = s[k.wrapping_add(1)];
        let c = s[k.wrapping_add(2)];
        let d = s[k.wrapping_add(3)];
        let t = a.wrapping_add(b).wrapping_add(c).wrapping_add(d);
        s[k] = t.wrapping_add(a).wrapping_add(b << 1u32);
        s[k.wrapping_add(1)] = t.wrapping_add(b).wrapping_add(c << 1u32);
        s[k.wrapping_add(2)] = t.wrapping_add(c).wrapping_add(d << 1u32);
        s[k.wrapping_add(3)] = t.wrapping_add(d).wrapping_add(a << 1u32);
        k = k.wrapping_add(4);
    }
}

/// Lanes below `7 P` in, lanes below `49 P < 2^37` out. Adds to every lane the
/// sum of its column.
#[inline(always)]
fn mix_columns(s: &mut [u64; WIDTH]) {
    let mut c = 0usize;
    while c < 4 {
        let sum = s[c]
            .wrapping_add(s[c.wrapping_add(4)])
            .wrapping_add(s[c.wrapping_add(8)])
            .wrapping_add(s[c.wrapping_add(12)])
            .wrapping_add(s[c.wrapping_add(16)])
            .wrapping_add(s[c.wrapping_add(20)]);
        s[c] = s[c].wrapping_add(sum);
        s[c.wrapping_add(4)] = s[c.wrapping_add(4)].wrapping_add(sum);
        s[c.wrapping_add(8)] = s[c.wrapping_add(8)].wrapping_add(sum);
        s[c.wrapping_add(12)] = s[c.wrapping_add(12)].wrapping_add(sum);
        s[c.wrapping_add(16)] = s[c.wrapping_add(16)].wrapping_add(sum);
        s[c.wrapping_add(20)] = s[c.wrapping_add(20)].wrapping_add(sum);
        c = c.wrapping_add(1);
    }
}

/// Lanes below `2^37` in, lanes below `P` out. Adding the constant before the
/// reduction lets one `mod64` serve both.
#[inline(always)]
fn full_sbox(s: &mut [u64; WIDTH], rc: &[u32; WIDTH]) {
    let mut i = 0usize;
    while i < WIDTH {
        s[i] = sbox(s[i].wrapping_add(rc[i] as u64) % P64);
        i = i.wrapping_add(1);
    }
}

#[inline(always)]
fn full_round(s: &mut [u64; WIDTH], rc: &[u32; WIDTH]) {
    full_sbox(s, rc);
    mix_blocks(s);
    mix_columns(s);
}

#[inline(always)]
fn lane_sum(s: &[u64; WIDTH]) -> u64 {
    let mut sum = 0u64;
    let mut i = 0usize;
    while i < WIDTH {
        sum = sum.wrapping_add(s[i]);
        i = i.wrapping_add(1);
    }
    sum
}

/// Lanes below `P` in and out. The diagonal is `[-2, 2^0, 2^1, .., 2^22]`.
#[inline(always)]
fn partial_round(s: &mut [u64; WIDTH], rc: u32) {
    s[0] = sbox(s[0].wrapping_add(rc as u64) % P64);
    let sum = lane_sum(s);
    // `2 P - 2 s[0]` is the negated double, kept non-negative.
    s[0] = sum.wrapping_add((P64.wrapping_sub(s[0])) << 1u32) % P64;
    let mut i = 1usize;
    while i < WIDTH {
        s[i] = sum.wrapping_add(s[i] << (i.wrapping_sub(1) as u32)) % P64;
        i = i.wrapping_add(1);
    }
}

#[inline(always)]
fn reduce_lanes(s: &mut [u64; WIDTH]) {
    let mut i = 0usize;
    while i < WIDTH {
        s[i] %= P64;
        i = i.wrapping_add(1);
    }
}

/// The permutation on raw lanes. Lanes below `P` in and out.
#[inline(always)]
fn permute_lanes(s: &mut [u64; WIDTH]) {
    mix_blocks(s);
    mix_columns(s);
    let mut r = 0usize;
    while r < 4 {
        full_round(s, &INITIAL[r]);
        r = r.wrapping_add(1);
    }
    reduce_lanes(s);
    let mut r = 0usize;
    while r < 22 {
        partial_round(s, INTERNAL[r]);
        r = r.wrapping_add(1);
    }
    let mut r = 0usize;
    while r < 4 {
        full_round(s, &FINAL[r]);
        r = r.wrapping_add(1);
    }
    reduce_lanes(s);
}

/// The width-24 permutation.
#[inline(never)]
pub fn permute(state: &mut [M31; WIDTH]) {
    let mut s = [0u64; WIDTH];
    let mut i = 0usize;
    while i < WIDTH {
        s[i] = state[i].0 as u64;
        i = i.wrapping_add(1);
    }
    permute_lanes(&mut s);
    let mut i = 0usize;
    while i < WIDTH {
        state[i] = M31(s[i] as u32);
        i = i.wrapping_add(1);
    }
}

fn digest(st: &[M31; WIDTH]) -> Digest {
    [
        st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9],
    ]
}

/// Two-to-one compression: `permute(left || right || 0 || 0 || 0 || domain)[..10]`.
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

/// Sponge hash. The domain and the input length are placed in the capacity.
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
