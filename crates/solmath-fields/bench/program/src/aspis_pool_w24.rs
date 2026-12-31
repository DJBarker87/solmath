//! Vendored for benchmarking only: the width-24 Poseidon2 permutation of the
//! Aspis Pool program, public Aspis repository, main at
//! 0313798f83b01c4b0bf468e8a402b617ec88c245.
//! Function bodies and constants are copied verbatim from
//!   crates/aspis-core/src/field.rs             (reduce_u64; M31::add, mul, reduce_u62,
//!                                               default-feature branches only)
//!   crates/aspis-statement/src/poseidon24.rs   (round constants)
//!   crates/aspis-statement/src/poseidon2.rs    (MERKLE_NODE_COMPRESSION_V3_TWEAK)
//!   programs/aspis-pool/src/pair_forest_w24.rs (sbox5_pool .. digest_from_state_24,
//!                                               merkle_node_compress_24_pool)
#![allow(dead_code, clippy::all)]

pub const P: u32 = 0x7fff_ffff;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct M31(pub u32);

#[inline(always)]
fn reduce_u64(x: u64) -> u32 {
    // reference_canonical: two mask/shift folds bring any u64 to at most
    // P+3, then one conditional subtract canonicalizes. Supporting the full
    // u64 range lets four maximal M31 products be accumulated before one
    // reduction: 4*(P-1)^2 < 2^64.
    let x = (x & P as u64) + (x >> 31u32);
    let x = (x & P as u64) + (x >> 31u32);
    let x = x as u32;
    if x >= P {
        x - P
    } else {
        x
    }
}

impl M31 {
    pub const ZERO: M31 = M31(0);

    #[inline(always)]
    pub fn add(self, rhs: M31) -> M31 {
        let s = self.0 + rhs.0;
        M31(if s >= P { s - P } else { s })
    }

    #[inline(always)]
    pub fn mul(self, rhs: M31) -> M31 {
        M31(reduce_u64(self.0 as u64 * rhs.0 as u64))
    }

    #[inline(always)]
    pub fn reduce_u62(value: u64) -> M31 {
        debug_assert!(value < (1u64 << 62));
        M31(reduce_u64(value))
    }
}

pub type Digest24 = [M31; 10];
pub const EXTERNAL_INITIAL_24: [[u32; 24]; 4] = [
    [0x1feaba61, 0x53224454, 0x6bceb9e2, 0x5019f9b4, 0x48726592, 0x2b22d0a8, 0x6151bbf9, 0x2f474b21, 0x2eb5f337, 0x3b645d87, 0x0942cef0, 0x65228c52, 0x78ffb30f, 0x4d2837c8, 0x0e17ac4f, 0x05546686, 0x046c06cc, 0x0b51c3b6, 0x568db763, 0x38b334e4, 0x57f5acf0, 0x19d32611, 0x77d02f4b, 0x6c82e9b8],
    [0x7148c1b6, 0x08067c75, 0x46d1e8c9, 0x30973b07, 0x20614f3b, 0x5c3ff851, 0x30503329, 0x4972e7cc, 0x02d1d8bc, 0x09d5bfa6, 0x097104c0, 0x7ba49a34, 0x4a07c2fc, 0x24c1ee69, 0x28a6ab41, 0x5d9108a0, 0x3a7851c7, 0x1dd495f9, 0x12b49ff4, 0x7bad5760, 0x5fed64c2, 0x66f5c96c, 0x7eafbd02, 0x39b3593b],
    [0x4a653b49, 0x75091dc1, 0x56e488e0, 0x1704a355, 0x745e4ff3, 0x392ef16e, 0x31e33fdf, 0x02c28c66, 0x36c3083a, 0x3104d1fa, 0x5b03cda3, 0x6641e1af, 0x37754b56, 0x396f5af9, 0x1a1a461a, 0x688e26f2, 0x6f829784, 0x1bb91d69, 0x5b788016, 0x704aa5c5, 0x0181869c, 0x41211e56, 0x0ce803a0, 0x23bff3a0],
    [0x17fb7064, 0x47317220, 0x76914b53, 0x219c1905, 0x16655528, 0x4df35544, 0x60808465, 0x3350f833, 0x03bccdc7, 0x0a87180a, 0x017a99f5, 0x6e945726, 0x15445504, 0x780533b1, 0x3b91bf38, 0x3fc77eb1, 0x4b4d960e, 0x3cd93d2e, 0x0ea4e976, 0x1d5306cc, 0x3a7ac284, 0x0ec22934, 0x4d979713, 0x51a41c65]
];

pub const EXTERNAL_FINAL_24: [[u32; 24]; 4] = [
    [0x1c662299, 0x057c955a, 0x7ab6c0f2, 0x25a6ad0a, 0x75850b58, 0x48fd3793, 0x0b4366b1, 0x0fdd0d49, 0x7db419f9, 0x49b9cc0f, 0x48949716, 0x29c35890, 0x76445485, 0x1c27d30c, 0x10aa7a3b, 0x30f34fb6, 0x6fe06435, 0x02135ecd, 0x6caaba96, 0x3eb290d0, 0x22fd8d3b, 0x768b1525, 0x5be95814, 0x523d7fe9],
    [0x55e94cec, 0x47c42e1f, 0x1aa53b5e, 0x2fd1fe7e, 0x59230e91, 0x7472da66, 0x6443f2df, 0x2d9de19d, 0x6f7f6a84, 0x77800430, 0x0f014bc8, 0x7bf3d095, 0x26afd318, 0x582561f7, 0x5ee3198c, 0x6acc0000, 0x2f315e26, 0x27cac040, 0x2595081e, 0x5963b7da, 0x7e073565, 0x6cf3f5f1, 0x09f8a3a4, 0x0da8ccfe],
    [0x60be2365, 0x7ed742f5, 0x668b8031, 0x4bb03494, 0x59019333, 0x700e2878, 0x1cc45856, 0x1d1617f7, 0x7b988da6, 0x4eb4936c, 0x78c9f87e, 0x63ce3e94, 0x7178341b, 0x45bc2f86, 0x05b775bc, 0x704b0244, 0x29eed278, 0x47f43032, 0x2127b2e5, 0x1997903f, 0x24b3ce03, 0x0c32298c, 0x7d2b6f3a, 0x17fcaa81],
    [0x72f37fef, 0x3028e7a9, 0x5edd4d96, 0x1f96583b, 0x4cd6918a, 0x14880f0e, 0x69170359, 0x173cbd33, 0x0969e7f4, 0x6e7f23ab, 0x6182ea87, 0x4dcb1f5c, 0x585fa113, 0x729cb3b6, 0x01b3a27a, 0x1ba173e7, 0x4b33bcea, 0x63d93bbb, 0x6b3fbf99, 0x6f17e9d1, 0x0c3dd8ba, 0x0bc1f9a8, 0x64d3f370, 0x465a6a18]
];

pub const INTERNAL_24: [u32; 22] = [0x22776a11, 0x5fa34268, 0x1415528d, 0x563fbd14, 0x34f45244, 0x120ea1b6, 0x261368a5, 0x27665ec1, 0x36be2805, 0x345c4784, 0x17efdcc1, 0x393e6530, 0x6da0b4b8, 0x31e5ded3, 0x675b27ac, 0x0ae88c30, 0x577841cc, 0x5fe06dec, 0x56b0691a, 0x7242de1f, 0x3c377529, 0x339b7523];

pub const INTERNAL_SHIFTS_24: [u8; 23] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
];

pub const MERKLE_NODE_COMPRESSION_V3_TWEAK: M31 = M31(0x4153_1005);

#[inline]
fn sbox5_pool(x: M31) -> M31 {
    let x2 = x.mul(x);
    let x4 = x2.mul(x2);
    x4.mul(x)
}

#[inline]
fn external_linear_24_pool(st: &mut [M31; 24]) {
    let mut g = 0usize;
    while g < 6 {
        let s = 4 * g;
        let a = st[s].0 as u64;
        let b = st[s + 1].0 as u64;
        let c = st[s + 2].0 as u64;
        let d = st[s + 3].0 as u64;
        st[s] = M31::reduce_u62(2 * a + 3 * b + c + d);
        st[s + 1] = M31::reduce_u62(a + 2 * b + 3 * c + d);
        st[s + 2] = M31::reduce_u62(a + b + 2 * c + 3 * d);
        st[s + 3] = M31::reduce_u62(3 * a + b + c + 2 * d);
        g += 1;
    }
    let mut col = 0usize;
    while col < 4 {
        let sum = st[col].0 as u64
            + st[4 + col].0 as u64
            + st[8 + col].0 as u64
            + st[12 + col].0 as u64
            + st[16 + col].0 as u64
            + st[20 + col].0 as u64;
        st[col] = M31::reduce_u62(st[col].0 as u64 + sum);
        st[4 + col] = M31::reduce_u62(st[4 + col].0 as u64 + sum);
        st[8 + col] = M31::reduce_u62(st[8 + col].0 as u64 + sum);
        st[12 + col] = M31::reduce_u62(st[12 + col].0 as u64 + sum);
        st[16 + col] = M31::reduce_u62(st[16 + col].0 as u64 + sum);
        st[20 + col] = M31::reduce_u62(st[20 + col].0 as u64 + sum);
        col += 1;
    }
}

#[inline]
fn internal_linear_24_pool(st: &mut [M31; 24]) {
    let mut sum = 0u64;
    let mut i = 0usize;
    while i < 24 {
        sum += st[i].0 as u64;
        i += 1;
    }
    let s0 = st[0].0 as u64;
    let p_u64 = P as u64;
    st[0] = M31::reduce_u62(sum + 2 * p_u64 - 2 * s0);
    let mut lane = 1usize;
    while lane < 24 {
        let sh = u32::from(INTERNAL_SHIFTS_24[lane - 1]);
        st[lane] = M31::reduce_u62(sum + ((st[lane].0 as u64) << sh));
        lane += 1;
    }
}

#[inline]
fn full_round_24_pool(st: &mut [M31; 24], rc: &[u32; 24]) {
    let mut i = 0usize;
    while i < 24 {
        st[i] = sbox5_pool(st[i].add(M31(rc[i])));
        i += 1;
    }
    external_linear_24_pool(st);
}

#[inline]
fn internal_round_24_pool(st: &mut [M31; 24], rc: u32) {
    st[0] = sbox5_pool(st[0].add(M31(rc)));
    internal_linear_24_pool(st);
}

#[inline(never)]
fn permute24_pool(st: &mut [M31; 24]) {
    external_linear_24_pool(st);
    let mut r = 0usize;
    while r < 4 {
        full_round_24_pool(st, &EXTERNAL_INITIAL_24[r]);
        r += 1;
    }
    let mut r = 0usize;
    while r < 22 {
        internal_round_24_pool(st, INTERNAL_24[r]);
        r += 1;
    }
    let mut r = 0usize;
    while r < 4 {
        full_round_24_pool(st, &EXTERNAL_FINAL_24[r]);
        r += 1;
    }
}

fn digest_from_state_24(st: &[M31; 24]) -> Digest24 {
    [
        st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9],
    ]
}


fn merkle_node_compress_24_pool(left: &Digest24, right: &Digest24) -> Digest24 {
    let mut st = [M31::ZERO; 24];
    st[..10].copy_from_slice(left);
    st[10..20].copy_from_slice(right);
    st[23] = MERKLE_NODE_COMPRESSION_V3_TWEAK;
    permute24_pool(&mut st);
    digest_from_state_24(&st)
}

pub fn permute(st: &mut [M31; 24]) {
    permute24_pool(st)
}

pub fn compress(left: &Digest24, right: &Digest24) -> Digest24 {
    merkle_node_compress_24_pool(left, right)
}
