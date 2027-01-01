//! Poseidon2 over Goldilocks at widths 8, 12, and 16 (`x^7`).
//!
//! Constants and matrices match Plonky3 0.8.0 (`default_goldilocks_poseidon2_8`,
//! `default_goldilocks_poseidon2_12`, and `default_goldilocks_poseidon2_16`).

use solmath_fields::goldilocks::P;

/// `2^64 - P = 2^32 - 1 = 0xFFFF_FFFF`.
const EPS: u64 = 0xFFFF_FFFF;

/// Canonical `(a + b) mod P` for `a, b < P`.
#[inline(always)]
const fn add_raw(a: u64, b: u64) -> u64 {
    let t = P.wrapping_sub(b);
    if a >= t {
        a.wrapping_sub(t)
    } else {
        a.wrapping_add(b)
    }
}

/// Canonical `(a - b) mod P` for `a, b < P` (also accepts `b = P`).
#[inline(always)]
const fn sub_raw(a: u64, b: u64) -> u64 {
    let d = a.wrapping_sub(b);
    if a < b {
        d.wrapping_add(P)
    } else {
        d
    }
}

/// The full product `a * b = lo + hi * 2^64`, for every `a` and `b`.
#[inline(always)]
const fn mul_wide(a: u64, b: u64) -> (u64, u64) {
    let lo = a.wrapping_mul(b);
    let a0 = a & EPS;
    let a1 = a >> 32u32;
    let b0 = b & EPS;
    let b1 = b >> 32u32;
    let p00 = a0.wrapping_mul(b0);
    let p01 = a0.wrapping_mul(b1);
    let p10 = a1.wrapping_mul(b0);
    let p11 = a1.wrapping_mul(b1);
    let t = p01.wrapping_add(p00 >> 32u32);
    let m = t.wrapping_add(p10);
    let mut hi = p11.wrapping_add(m >> 32u32);
    if m < p10 {
        hi = hi.wrapping_add(0x1_0000_0000);
    }
    (lo, hi)
}

/// The full square `a^2 = lo + hi * 2^64`, for every `a`.
#[inline(always)]
const fn square_wide(a: u64) -> (u64, u64) {
    let lo = a.wrapping_mul(a);
    let a0 = a & EPS;
    let a1 = a >> 32u32;
    let p00 = a0.wrapping_mul(a0);
    let p01 = a0.wrapping_mul(a1);
    let p11 = a1.wrapping_mul(a1);
    let hi = p11.wrapping_add(p01.wrapping_add(p00 >> 33u32) >> 31u32);
    (lo, hi)
}

/// Canonical `(lo + hi * 2^64) mod P`, for every `lo` and `hi`.
#[inline(always)]
const fn reduce_wide(lo: u64, hi: u64) -> u64 {
    let v = hi.wrapping_add(hi >> 32u32).wrapping_mul(EPS);
    let mut z = lo.wrapping_add(v);
    if v >= P {
        if z < v {
            if z >= P {
                z = z.wrapping_add(EPS);
            }
        } else {
            z = z.wrapping_sub(EPS);
        }
    } else {
        if z < v {
            z = z.wrapping_add(EPS);
        }
        if z >= P {
            z = z.wrapping_add(EPS);
        }
    }
    z
}

/// A representative of `(lo + hi * 2^64) mod P` in `[0, 2^64)`.
#[inline(always)]
const fn reduce_wide_lazy(lo: u64, hi: u64) -> u64 {
    let v = hi.wrapping_add(hi >> 32u32).wrapping_mul(EPS);
    let mut z = lo.wrapping_add(v);
    if v >= P {
        if z >= v {
            z = z.wrapping_sub(EPS);
        }
    } else if z < v {
        z = z.wrapping_add(EPS);
    }
    z
}

/// Canonical `(a * b) mod P`, for every `a` and `b`.
#[inline(always)]
const fn mul_raw(a: u64, b: u64) -> u64 {
    let (lo, hi) = mul_wide(a, b);
    reduce_wide(lo, hi)
}

/// `(a * b) mod P` up to a multiple of `P`: any `u64` in, any `u64` out.
#[inline(always)]
const fn mul_lazy(a: u64, b: u64) -> u64 {
    let (lo, hi) = mul_wide(a, b);
    reduce_wide_lazy(lo, hi)
}

/// `a^2 mod P` up to a multiple of `P`: any `u64` in, any `u64` out.
#[inline(always)]
const fn square_lazy(a: u64) -> u64 {
    let (lo, hi) = square_wide(a);
    reduce_wide_lazy(lo, hi)
}

pub use w12::permute as permute_12;
pub use w16::permute as permute_16;
pub use w8::permute as permute_8;

const HALF_P_PLUS_1: u64 = 0x7FFF_FFFF_8000_0001;
const PM1_SHR2: u64 = (P - 1) >> 2u32;
const PM1_SHR3: u64 = (P - 1) >> 3u32;
const PM1_SHR4: u64 = (P - 1) >> 4u32;
const PM1_SHR5: u64 = (P - 1) >> 5u32;

/// S-box: canonical `x^7 mod P` for every `x` (2 squarings + 2
/// multiplications). The three intermediate powers are left unreduced in
/// `[0, 2^64)`; only the last product takes the final conditional subtraction.
#[inline(always)]
pub(crate) const fn sbox(x: u64) -> u64 {
    let x2 = square_lazy(x);
    let x3 = mul_lazy(x2, x);
    let x6 = square_lazy(x3);
    mul_raw(x6, x)
}

/// Canonical `x / 2 mod P` for `x < P`.
#[inline(always)]
const fn div2(x: u64) -> u64 {
    let r = x & 1;
    (x >> 1u32).wrapping_add(r.wrapping_mul(HALF_P_PLUS_1))
}

/// Canonical `x / 4 mod P` for `x < P`.
#[inline(always)]
const fn div4(x: u64) -> u64 {
    let r = 0u64.wrapping_sub(x) & 3;
    (x.wrapping_add(r) >> 2u32).wrapping_add(r.wrapping_mul(PM1_SHR2))
}

/// Canonical `x / 8 mod P` for `x < P`.
#[inline(always)]
const fn div8(x: u64) -> u64 {
    let r = 0u64.wrapping_sub(x) & 7;
    (x.wrapping_add(r) >> 3u32).wrapping_add(r.wrapping_mul(PM1_SHR3))
}

/// Canonical `x / 16 mod P` for `x < P`.
#[inline(always)]
const fn div16(x: u64) -> u64 {
    let r = 0u64.wrapping_sub(x) & 15;
    (x.wrapping_add(r) >> 4u32).wrapping_add(r.wrapping_mul(PM1_SHR4))
}

/// Canonical `x / 32 mod P` for `x < P`.
#[inline(always)]
const fn div32(x: u64) -> u64 {
    let r = 0u64.wrapping_sub(x) & 31;
    (x.wrapping_add(r) >> 5u32).wrapping_add(r.wrapping_mul(PM1_SHR5))
}

/// Canonical `x / 2^32 mod P` for `x < P`.
#[inline(always)]
const fn div2_32(x: u64) -> u64 {
    let r = 0u64.wrapping_sub(x) & EPS;
    (x.wrapping_add(r) >> 32u32).wrapping_add(r.wrapping_mul(EPS))
}

/// `-x (mod P)` as a value in `[1, P]`, for `x < P`. The result is only used
/// as the subtrahend of `sub_raw`, which accepts `P` there.
#[inline(always)]
const fn neg_weak(x: u64) -> u64 {
    P.wrapping_sub(x)
}

/// Apply the 4x4 MDS block `[2 3 1 1; 1 2 3 1; 1 1 2 3; 3 1 1 2]` to four
/// canonical lanes.
///
/// Every addition `x + y` is written `x - (-y)`: `sub_raw(x, y)` is canonical
/// for `x < P` and `y <= P`, and stays in `[0, P]` for `x <= P`.
#[inline(never)]
pub(crate) fn block4(a: u64, b: u64, c: u64, d: u64) -> [u64; 4] {
    let nb = neg_weak(b);
    let nd = neg_weak(d);
    let t01 = sub_raw(a, nb);
    let t23 = sub_raw(c, nd);
    let n23 = neg_weak(t23);
    let t0123 = sub_raw(t01, n23);
    let t01123 = sub_raw(t0123, nb);
    let t01233 = sub_raw(t0123, nd);
    // n2c = -2c and n2a = -2a in [0, P].
    let n2c = sub_raw(neg_weak(c), c);
    let n2a = sub_raw(neg_weak(a), a);
    [
        sub_raw(t01123, neg_weak(t01)),
        sub_raw(t01123, n2c),
        sub_raw(t01233, n23),
        sub_raw(t01233, n2a),
    ]
}

/// Poseidon2 over Goldilocks at width 8: 8 full rounds, 22 partial rounds, `x^7`.
///
/// Matches Plonky3's `default_goldilocks_poseidon2_8`.
///
/// # Merkle trees
///
/// [`w8::compress`] evaluates `permute(left || right)[..4]` with no domain tag,
/// so [`w8::hash`] overlaps [`w8::compress`] for inputs of any length: running
/// the sponge up to the final permutation call produces a state `(left, right)`
/// such that `hash(d, input) == compress(&left, &right)` (and
/// `merkle::leaf(d, input) == merkle::node(&left, &right)`). Always fix the
/// depth in the program when calling [`w8::merkle::verify_path`], or use
/// [`w12::merkle`] for domain-separated internal nodes.
pub mod w8 {
    use super::{add_raw, sub_raw};
    use solmath_fields::Goldilocks;
    use super::{block4, div2, neg_weak, sbox};

    /// Permutation state width in `Goldilocks` elements.
    pub const WIDTH: usize = 8;
    /// Sponge rate in field elements.
    pub const RATE: usize = 4;
    /// Digest length in field elements.
    pub const DIGEST: usize = 4;
    /// Four-element `Goldilocks` width-8 Poseidon2 digest.
    pub type Digest = [Goldilocks; DIGEST];

    const INITIAL: [[u64; 8]; 4] = [
        [
            0xdd5743e7f2a5a5d9,
            0xcb3a864e58ada44b,
            0xffa2449ed32f8cdc,
            0x42025f65d6bd13ee,
            0x7889175e25506323,
            0x34b98bb03d24b737,
            0xbdcc535ecc4faa2a,
            0x5b20ad869fc0d033,
        ],
        [
            0xf1dda5b9259dfcb4,
            0x27515210be112d59,
            0x4227d1718c766c3f,
            0x26d333161a5bd794,
            0x49b938957bf4b026,
            0x4a56b5938b213669,
            0x1120426b48c8353d,
            0x6b323c3f10a56cad,
        ],
        [
            0xce57d6245ddca6b2,
            0xb1fc8d402bba1eb1,
            0xb5c5096ca959bd04,
            0x6db55cd306d31f7f,
            0xc49d293a81cb9641,
            0x1ce55a4fe979719f,
            0xa92e60a9d178a4d1,
            0x002cc64973bcfd8c,
        ],
        [
            0xcea721cce82fb11b,
            0xe5b55eb8098ece81,
            0x4e30525c6f1ddd66,
            0x43c6702827070987,
            0xaca68430a7b5762a,
            0x3674238634df9c93,
            0x88cee1c825e33433,
            0xde99ae8d74b57176,
        ],
    ];

    const FINAL: [[u64; 8]; 4] = [
        [
            0x014ef1197d341346,
            0x9725e20825d07394,
            0xfdb25aef2c5bae3b,
            0xbe5402dc598c971e,
            0x93a5711f04cdca3d,
            0xc45a9a5b2f8fb97b,
            0xfe8946a924933545,
            0x2af997a27369091c,
        ],
        [
            0xaa62c88e0b294011,
            0x058eb9d810ce9f74,
            0xb3cb23eced349ae4,
            0xa3648177a77b4a84,
            0x43153d905992d95d,
            0xf4e2a97cda44aa4b,
            0x5baa2702b908682f,
            0x082923bdf4f750d1,
        ],
        [
            0x98ae09a325893803,
            0xf8a6475077968838,
            0xceb0735bf00b2c5f,
            0x0a1a5d953888e072,
            0x2fcb190489f94475,
            0xb5be06270dec69fc,
            0x739cb934b09acf8b,
            0x537750b75ec7f25b,
        ],
        [
            0xe9dd318bae1f3961,
            0xf7462137299efe1a,
            0xb1f6b8eee9adb940,
            0xbdebcc8a809dfe6b,
            0x40fc1f791b178113,
            0x3ac1c3362d014864,
            0x9a016184bdb8aeba,
            0x95f2394459fbc25e,
        ],
    ];

    const INTERNAL: [u64; 22] = [
        0x488897d85ff51f56,
        0x1140737ccb162218,
        0xa7eeb9215866ed35,
        0x9bd2976fee49fcc9,
        0xc0c8f0de580a3fcc,
        0x4fb2dae6ee8fc793,
        0x343a89f35f37395b,
        0x223b525a77ca72c8,
        0x56ccb62574aaa918,
        0xc4d507d8027af9ed,
        0xa080673cf0b7e95c,
        0xf0184884eb70dcf8,
        0x044f10b0cb3d5c69,
        0xe9e3f7993938f186,
        0x1b761c80e772f459,
        0x606cec607a1b5fac,
        0x14a0c2e1d45f03cd,
        0x4eace8855398574f,
        0xf905ca7103eff3e6,
        0xf8c8f8d20862c059,
        0xb524fe8bdd678e5a,
        0xfbb7865901a1ec41,
    ];

    #[inline(never)]
    pub(crate) fn ext_linear(s: &mut [u64; WIDTH]) {
        let b0 = block4(s[0], s[1], s[2], s[3]);
        let b1 = block4(s[4], s[5], s[6], s[7]);
        let nsum0 = sub_raw(neg_weak(b0[0]), b1[0]);
        s[0] = sub_raw(b0[0], nsum0);
        s[4] = sub_raw(b1[0], nsum0);
        let nsum1 = sub_raw(neg_weak(b0[1]), b1[1]);
        s[1] = sub_raw(b0[1], nsum1);
        s[5] = sub_raw(b1[1], nsum1);
        let nsum2 = sub_raw(neg_weak(b0[2]), b1[2]);
        s[2] = sub_raw(b0[2], nsum2);
        s[6] = sub_raw(b1[2], nsum2);
        let nsum3 = sub_raw(neg_weak(b0[3]), b1[3]);
        s[3] = sub_raw(b0[3], nsum3);
        s[7] = sub_raw(b1[3], nsum3);
    }

    #[inline(never)]
    fn full_round(s: &mut [u64; WIDTH], rc: &[u64; WIDTH]) {
        let mut i = 0usize;
        while i < WIDTH {
            s[i] = sbox(add_raw(s[i], rc[i]));
            i = i.wrapping_add(1);
        }
        ext_linear(s);
    }

    /// One partial round for width 8.
    ///
    /// Diagonal `V = [-2, 1, 2, 1/2, 3, -1/2, -3, -4]`. `nrest` is the canonical negated
    /// sum of lanes `1..8`; the return value is the same quantity for the new
    /// state. Every lane is a chain of modular subtractions against
    /// `sum = x0 + rest` or `m = -sum`, because a subtract-and-borrow step
    /// compiles to fewer sBPF instructions than an add-and-compare step.
    #[inline(never)]
    pub(crate) fn partial_step(s: &mut [u64; WIDTH], nrest: u64, rc: u64) -> u64 {
        let x0 = sbox(add_raw(s[0], rc));
        // sum = x0 + rest and m = -sum, both canonical.
        let sum = sub_raw(x0, nrest);
        let m = sub_raw(nrest, x0);
        // s[0] = rest - x0 = sum - 2 * x0.
        s[0] = sub_raw(sub_raw(sum, x0), x0);

        let v1 = sub_raw(s[1], m);
        s[1] = v1;
        let mut nr = sub_raw(0, v1);

        let s2 = s[2];
        let v2 = sub_raw(s2, sub_raw(m, s2));
        s[2] = v2;
        nr = sub_raw(nr, v2);

        let v3 = sub_raw(div2(s[3]), m);
        s[3] = v3;
        nr = sub_raw(nr, v3);

        let s4 = s[4];
        let v4 = sub_raw(s4, sub_raw(sub_raw(m, s4), s4));
        s[4] = v4;
        nr = sub_raw(nr, v4);

        let v5 = sub_raw(sum, div2(s[5]));
        s[5] = v5;
        nr = sub_raw(nr, v5);

        let s6 = s[6];
        let v6 = sub_raw(sub_raw(sub_raw(sum, s6), s6), s6);
        s[6] = v6;
        nr = sub_raw(nr, v6);

        let s7 = s[7];
        let v7 = sub_raw(sub_raw(sub_raw(sub_raw(sum, s7), s7), s7), s7);
        s[7] = v7;
        sub_raw(nr, v7)
    }

    /// Canonical negated sum of lanes `1..8`.
    #[inline(never)]
    pub(crate) fn neg_sum_rest(s: &[u64; WIDTH]) -> u64 {
        let mut nr = 0u64;
        let mut i = 1usize;
        while i < WIDTH {
            nr = sub_raw(nr, s[i]);
            i = i.wrapping_add(1);
        }
        nr
    }

    /// The width-8 permutation.
    #[inline(never)]
    pub fn permute(state: &mut [Goldilocks; WIDTH]) {
        let mut s = [0u64; WIDTH];
        let mut i = 0usize;
        while i < WIDTH {
            s[i] = state[i].get();
            i = i.wrapping_add(1);
        }
        ext_linear(&mut s);
        full_round(&mut s, &INITIAL[0]);
        full_round(&mut s, &INITIAL[1]);
        full_round(&mut s, &INITIAL[2]);
        full_round(&mut s, &INITIAL[3]);
        let mut nrest = neg_sum_rest(&s);
        let mut r = 0usize;
        while r < 22 {
            nrest = partial_step(&mut s, nrest, INTERNAL[r]);
            r = r.wrapping_add(1);
        }
        full_round(&mut s, &FINAL[0]);
        full_round(&mut s, &FINAL[1]);
        full_round(&mut s, &FINAL[2]);
        full_round(&mut s, &FINAL[3]);
        let mut i = 0usize;
        while i < WIDTH {
            state[i] = Goldilocks::reduce(s[i]);
            i = i.wrapping_add(1);
        }
    }

    fn digest(st: &[Goldilocks; WIDTH]) -> Digest {
        [st[0], st[1], st[2], st[3]]
    }

    /// Two-to-one compression: `permute(left || right)[..4]`.
    ///
    /// Equals Plonky3 0.8.0's `TruncatedPermutation::<_, 2, 4, 8>`.
    ///
    /// # Merkle trees
    ///
    /// `compress` takes no domain tag, so [`hash`] overlaps `compress` for
    /// inputs of any length: running the sponge up to the final permutation
    /// call produces `(left, right)` with `hash(d, input) == compress(&left, &right)`
    /// (for a single-block input of length `n <= 4`, `left` is the input
    /// zero-padded to 4 elements and `right` is `[d, n, 0, 0]`). Always fix the
    /// depth in the program when calling [`merkle::verify_path`], or use
    /// [`super::w12::merkle`] for a separate node domain.
    #[must_use = "computed compression digest is unused"]
    pub fn compress(left: &Digest, right: &Digest) -> Digest {
        let mut st = [Goldilocks::ZERO; WIDTH];
        let mut i = 0usize;
        while i < DIGEST {
            st[i] = left[i];
            st[i.wrapping_add(DIGEST)] = right[i];
            i = i.wrapping_add(1);
        }
        permute(&mut st);
        digest(&st)
    }

    /// Sponge hash. This sponge layout is this crate's own (placing `domain`
    /// and `input.len() mod P` in the capacity) and is not Plonky3's
    /// `PaddingFreeSponge`.
    ///
    /// # Merkle trees
    ///
    /// [`compress`] evaluates `permute(left || right)[..4]` with no domain tag,
    /// so `hash` overlaps [`compress`] for inputs of any length: running the
    /// sponge up to the final permutation call produces `(left, right)` with
    /// `hash(d, input) == compress(&left, &right)`. Always fix the depth in the
    /// program when calling [`merkle::verify_path`], or use
    /// [`super::w12::merkle`] for a separate node domain.
    #[must_use = "computed hash digest is unused"]
    pub fn hash(domain: Goldilocks, input: &[Goldilocks]) -> Digest {
        let mut st = [Goldilocks::ZERO; WIDTH];
        st[RATE] = domain;
        st[RATE + 1] = Goldilocks::reduce(input.len() as u64);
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

    /// Merkle tree operations over width-8 `Goldilocks` Poseidon2, keeping
    /// Plonky3's exact width-8 compression (`permute(left || right)[..4]`).
    ///
    /// Width 8 has no capacity lane for an internal-node domain tag, so every
    /// [`merkle::leaf`] digest (for inputs of any length) equals
    /// [`merkle::node`] on the state halves right before the final permutation.
    /// The depth check (`path.len() == depth` and `index < 2^depth`) in
    /// [`merkle::verify_path`] is the separation between leaves and internal nodes:
    /// always verify with a depth fixed by the program.
    pub mod merkle {
        use super::{compress, hash, Digest, Goldilocks, DIGEST};

        /// Hash a leaf slice with `domain`.
        ///
        /// This sponge layout is this crate's own (placing `domain` and
        /// `input.len() mod P` in the capacity) and is not Plonky3's
        /// `PaddingFreeSponge`.
        pub fn leaf(domain: Goldilocks, input: &[Goldilocks]) -> Digest {
            hash(domain, input)
        }

        /// Compress two child digests into a parent digest (`permute(left || right)[..4]`).
        pub fn node(left: &Digest, right: &Digest) -> Digest {
            compress(left, right)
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
        /// equals `root`. Because width 8 has no lane for a node domain tag, always verify with a
        /// depth fixed by the program.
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
}

/// Poseidon2 over Goldilocks at width 12: 8 full rounds, 22 partial rounds, `x^7`.
///
/// Matches Plonky3's `default_goldilocks_poseidon2_12`.
pub mod w12 {
    use super::{add_raw, sub_raw};
    use solmath_fields::Goldilocks;
    use super::{block4, div2, div4, div8, neg_weak, sbox};

    /// Permutation state width in `Goldilocks` elements.
    pub const WIDTH: usize = 12;
    /// Sponge rate in field elements.
    pub const RATE: usize = 8;
    /// Digest length in field elements.
    pub const DIGEST: usize = 4;
    /// Four-element `Goldilocks` width-12 Poseidon2 digest.
    pub type Digest = [Goldilocks; DIGEST];

    const INITIAL: [[u64; 12]; 4] = [
        [
            0x13dcf33aba214f46,
            0x30b3b654a1da6d83,
            0x1fc634ada6159b56,
            0x937459964dc03466,
            0xedd2ef2ca7949924,
            0xede9affde0e22f68,
            0x8515b9d6bac9282d,
            0x6b5c07b4e9e900d8,
            0x1ec66368838c8a08,
            0x9042367d80d1fbab,
            0x400283564a3c3799,
            0x4a00be0466bca75e,
        ],
        [
            0x7913beee58e3817f,
            0xf545e88532237d90,
            0x22f8cb8736042005,
            0x6f04990e247a2623,
            0xfe22e87ba37c38cd,
            0xd20e32c85ffe2815,
            0x117227674048fe73,
            0x4e9fb7ea98a6b145,
            0xe0866c232b8af08b,
            0x00bbc77916884964,
            0x7031c0fb990d7116,
            0x240a9e87cf35108f,
        ],
        [
            0x2e6363a5a12244b3,
            0x5e1c3787d1b5011c,
            0x4132660e2a196e8b,
            0x3a013b648d3d4327,
            0xf79839f49888ea43,
            0xfe85658ebafe1439,
            0xb6889825a14240bd,
            0x578453605541382b,
            0x4508cda8f6b63ce9,
            0x9c3ef35848684c91,
            0x0812bde23c87178c,
            0xfe49638f7f722c14,
        ],
        [
            0x8e3f688ce885cbf5,
            0xb8e110acf746a87d,
            0xb4b2e8973a6dabef,
            0x9e714c5da3d462ec,
            0x6438f9033d3d0c15,
            0x24312f7cf1a27199,
            0x23f843bb47acbf71,
            0x9183f11a34be9f01,
            0x839062fbb9d45dbf,
            0x24b56e7e6c2e43fa,
            0xe1683da61c962a72,
            0xa95c63971a19bfa7,
        ],
    ];

    const FINAL: [[u64; 12]; 4] = [
        [
            0xc68be7c94882a24d,
            0xaf996d5d5cdaedd9,
            0x9717f025e7daf6a5,
            0x6436679e6e7216f4,
            0x8a223d99047af267,
            0xbb512e35a133ba9a,
            0xfbbf44097671aa03,
            0xf04058ebf6811e61,
            0x5cca84703fac7ffb,
            0x9b55c7945de6469f,
            0x8e05bf09808e934f,
            0x2ea900de876307d7,
        ],
        [
            0x7748fff2b38dfb89,
            0x6b99a676dd3b5d81,
            0xac4bb7c627cf7c13,
            0xadb6ebe5e9e2f5ba,
            0x2d33378cafa24ae3,
            0x1e5b73807543f8c2,
            0x09208814bfebb10f,
            0x782e64b6bb5b93dd,
            0xadd5a48eac90b50f,
            0xadd4c54c736ea4b1,
            0xd58dbb86ed817fd8,
            0x6d5ed1a533f34ddd,
        ],
        [
            0x28686aa3e36b7cb9,
            0x591abd3476689f36,
            0x047d766678f13875,
            0xa2a11112625f5b49,
            0x21fd10a3f8304958,
            0xf9b40711443b0280,
            0xd2697eb8b2bde88e,
            0x3493790b51731b3f,
            0x11caf9dd73764023,
            0x7acfb8f72878164e,
            0x744ec4db23cefc26,
            0x1e00e58f422c6340,
        ],
        [
            0x21dd28d906a62dda,
            0xf32a46ab5f465b5f,
            0xbfce13201f3f7e6b,
            0xf30d2e7adb5304e2,
            0xecdf4ee4abad48e9,
            0xf94e82182d395019,
            0x4ee52e3744d887c5,
            0xa1341c7cac0083b2,
            0x2302fb26c30c834a,
            0xaea3c587273bf7d3,
            0xf798e24961823ec7,
            0x962deba3e9a2cd94,
        ],
    ];

    const INTERNAL: [u64; 22] = [
        0x4adf842aa75d4316,
        0xf8fbb871aa4ab4eb,
        0x68e85b6eb2dd6aeb,
        0x07a0b06b2d270380,
        0xd94e0228bd282de4,
        0x8bdd91d3250c5278,
        0x209c68b88bba778f,
        0xb5e18cdab77f3877,
        0xb296a3e808da93fa,
        0x8370ecbda11a327e,
        0x3f9075283775dad8,
        0xb78095bb23c6aa84,
        0x3f36b9fe72ad4e5f,
        0x69bc96780b10b553,
        0x3f1d341f2eb7b881,
        0x4e939e9815838818,
        0xda366b3ae2a31604,
        0xbc89db1e7287d509,
        0x6102f411f9ef5659,
        0x58725c5e7ac1f0ab,
        0x0df5856c798883e7,
        0xf7bb62a8da4c961b,
    ];

    #[inline(never)]
    pub(crate) fn ext_linear(s: &mut [u64; WIDTH]) {
        let b0 = block4(s[0], s[1], s[2], s[3]);
        let b1 = block4(s[4], s[5], s[6], s[7]);
        let b2 = block4(s[8], s[9], s[10], s[11]);
        let nsum0 = sub_raw(sub_raw(neg_weak(b0[0]), b1[0]), b2[0]);
        s[0] = sub_raw(b0[0], nsum0);
        s[4] = sub_raw(b1[0], nsum0);
        s[8] = sub_raw(b2[0], nsum0);
        let nsum1 = sub_raw(sub_raw(neg_weak(b0[1]), b1[1]), b2[1]);
        s[1] = sub_raw(b0[1], nsum1);
        s[5] = sub_raw(b1[1], nsum1);
        s[9] = sub_raw(b2[1], nsum1);
        let nsum2 = sub_raw(sub_raw(neg_weak(b0[2]), b1[2]), b2[2]);
        s[2] = sub_raw(b0[2], nsum2);
        s[6] = sub_raw(b1[2], nsum2);
        s[10] = sub_raw(b2[2], nsum2);
        let nsum3 = sub_raw(sub_raw(neg_weak(b0[3]), b1[3]), b2[3]);
        s[3] = sub_raw(b0[3], nsum3);
        s[7] = sub_raw(b1[3], nsum3);
        s[11] = sub_raw(b2[3], nsum3);
    }

    #[inline(never)]
    fn full_round(s: &mut [u64; WIDTH], rc: &[u64; WIDTH]) {
        let mut i = 0usize;
        while i < WIDTH {
            s[i] = sbox(add_raw(s[i], rc[i]));
            i = i.wrapping_add(1);
        }
        ext_linear(s);
    }

    /// One partial round for width 12.
    ///
    /// Diagonal `V = [-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/4, -1/4, 1/8]`. `nrest` is the canonical negated
    /// sum of lanes `1..12`; the return value is the same quantity for the new
    /// state. Every lane is a chain of modular subtractions against
    /// `sum = x0 + rest` or `m = -sum`, because a subtract-and-borrow step
    /// compiles to fewer sBPF instructions than an add-and-compare step.
    #[inline(never)]
    pub(crate) fn partial_step(s: &mut [u64; WIDTH], nrest: u64, rc: u64) -> u64 {
        let x0 = sbox(add_raw(s[0], rc));
        // sum = x0 + rest and m = -sum, both canonical.
        let sum = sub_raw(x0, nrest);
        let m = sub_raw(nrest, x0);
        // s[0] = rest - x0 = sum - 2 * x0.
        s[0] = sub_raw(sub_raw(sum, x0), x0);

        let v1 = sub_raw(s[1], m);
        s[1] = v1;
        let mut nr = sub_raw(0, v1);

        let s2 = s[2];
        let v2 = sub_raw(s2, sub_raw(m, s2));
        s[2] = v2;
        nr = sub_raw(nr, v2);

        let v3 = sub_raw(div2(s[3]), m);
        s[3] = v3;
        nr = sub_raw(nr, v3);

        let s4 = s[4];
        let v4 = sub_raw(s4, sub_raw(sub_raw(m, s4), s4));
        s[4] = v4;
        nr = sub_raw(nr, v4);

        let s5 = s[5];
        let v5 = sub_raw(s5, sub_raw(sub_raw(sub_raw(m, s5), s5), s5));
        s[5] = v5;
        nr = sub_raw(nr, v5);

        let v6 = sub_raw(sum, div2(s[6]));
        s[6] = v6;
        nr = sub_raw(nr, v6);

        let s7 = s[7];
        let v7 = sub_raw(sub_raw(sub_raw(sum, s7), s7), s7);
        s[7] = v7;
        nr = sub_raw(nr, v7);

        let s8 = s[8];
        let v8 = sub_raw(sub_raw(sub_raw(sub_raw(sum, s8), s8), s8), s8);
        s[8] = v8;
        nr = sub_raw(nr, v8);

        let v9 = sub_raw(div4(s[9]), m);
        s[9] = v9;
        nr = sub_raw(nr, v9);

        let v10 = sub_raw(sum, div4(s[10]));
        s[10] = v10;
        nr = sub_raw(nr, v10);

        let v11 = sub_raw(div8(s[11]), m);
        s[11] = v11;
        sub_raw(nr, v11)
    }

    /// Canonical negated sum of lanes `1..12`.
    #[inline(never)]
    pub(crate) fn neg_sum_rest(s: &[u64; WIDTH]) -> u64 {
        let mut nr = 0u64;
        let mut i = 1usize;
        while i < WIDTH {
            nr = sub_raw(nr, s[i]);
            i = i.wrapping_add(1);
        }
        nr
    }

    /// The width-12 permutation.
    #[inline(never)]
    pub fn permute(state: &mut [Goldilocks; WIDTH]) {
        let mut s = [0u64; WIDTH];
        let mut i = 0usize;
        while i < WIDTH {
            s[i] = state[i].get();
            i = i.wrapping_add(1);
        }
        ext_linear(&mut s);
        full_round(&mut s, &INITIAL[0]);
        full_round(&mut s, &INITIAL[1]);
        full_round(&mut s, &INITIAL[2]);
        full_round(&mut s, &INITIAL[3]);
        let mut nrest = neg_sum_rest(&s);
        let mut r = 0usize;
        while r < 22 {
            nrest = partial_step(&mut s, nrest, INTERNAL[r]);
            r = r.wrapping_add(1);
        }
        full_round(&mut s, &FINAL[0]);
        full_round(&mut s, &FINAL[1]);
        full_round(&mut s, &FINAL[2]);
        full_round(&mut s, &FINAL[3]);
        let mut i = 0usize;
        while i < WIDTH {
            state[i] = Goldilocks::reduce(s[i]);
            i = i.wrapping_add(1);
        }
    }

    fn digest(st: &[Goldilocks; WIDTH]) -> Digest {
        [st[0], st[1], st[2], st[3]]
    }

    /// Two-to-one compression: `permute(left || right || 0 || .. || domain)[..4]`.
    ///
    /// Equals Plonky3 0.8.0's `TruncatedPermutation::<_, 2, 4, 12>` when
    /// `domain` is `Goldilocks::ZERO`, and differs for non-zero `domain`
    /// because `domain` is placed in lane 11.
    ///
    /// # Merkle trees
    ///
    /// For inputs of at most 8 elements, [`hash`] leaves lane 11 zero.
    /// A zero compression domain permits overlap with the leaf layout.
    /// For example, hashing an empty slice with domain zero gives the same
    /// digest as compressing two zero digests with domain zero.
    /// Use [`merkle::node`] to set lane 11 to [`merkle::NODE_DOMAIN`].
    #[must_use = "computed compression digest is unused"]
    pub fn compress(domain: Goldilocks, left: &Digest, right: &Digest) -> Digest {
        let mut st = [Goldilocks::ZERO; WIDTH];
        let mut i = 0usize;
        while i < DIGEST {
            st[i] = left[i];
            st[i.wrapping_add(DIGEST)] = right[i];
            i = i.wrapping_add(1);
        }
        st[11] = domain;
        permute(&mut st);
        digest(&st)
    }

    /// Sponge hash. This sponge layout is this crate's own (placing `domain`
    /// and `input.len() mod P` in the capacity) and is not Plonky3's
    /// `PaddingFreeSponge`.
    #[must_use = "computed hash digest is unused"]
    pub fn hash(domain: Goldilocks, input: &[Goldilocks]) -> Digest {
        let mut st = [Goldilocks::ZERO; WIDTH];
        st[RATE] = domain;
        st[RATE + 1] = Goldilocks::reduce(input.len() as u64);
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

    /// Domain-separated Merkle tree operations over width-12 `Goldilocks` Poseidon2.
    ///
    /// [`merkle::node`] places [`merkle::NODE_DOMAIN`] (`2 != 0`) in lane 11, whereas every
    /// single-block [`merkle::leaf`] hash (including empty inputs) leaves lane 11 equal
    /// to zero. [`merkle::verify_path`] additionally enforces `path.len() == depth` and
    /// `index < 2^depth`.
    pub mod merkle {
        use super::{compress, hash, Digest, Goldilocks, DIGEST};

        /// Standard non-zero leaf domain constant, distinct from [`NODE_DOMAIN`].
        pub const LEAF_DOMAIN: Goldilocks = Goldilocks::ONE;
        /// Fixed non-zero internal-node domain placed in lane 11 by [`node`].
        pub const NODE_DOMAIN: Goldilocks = Goldilocks::reduce(2);

        /// Hash a leaf slice with `domain` (for example [`LEAF_DOMAIN`]).
        ///
        /// This sponge layout is this crate's own (placing `domain` and
        /// `input.len() mod P` in the capacity) and is not Plonky3's
        /// `PaddingFreeSponge`.
        pub fn leaf(domain: Goldilocks, input: &[Goldilocks]) -> Digest {
            hash(domain, input)
        }

        /// Compress two child digests into a parent digest with [`NODE_DOMAIN`] in lane 11.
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
}

/// Poseidon2 over Goldilocks at width 16: 8 full rounds, 22 partial rounds, `x^7`.
///
/// Matches Plonky3's `default_goldilocks_poseidon2_16`.
pub mod w16 {
    use super::{add_raw, sub_raw};
    use solmath_fields::Goldilocks;
    use super::{block4, div16, div2, div2_32, div32, div8, neg_weak, sbox};

    /// Permutation state width in `Goldilocks` elements.
    pub const WIDTH: usize = 16;
    /// Sponge rate in field elements.
    pub const RATE: usize = 12;
    /// Digest length in field elements.
    pub const DIGEST: usize = 4;
    /// Four-element `Goldilocks` width-16 Poseidon2 digest.
    pub type Digest = [Goldilocks; DIGEST];

    const INITIAL: [[u64; 16]; 4] = [
        [
            0x15ebea3fc73397c3,
            0xd73cd9fbfe8e275c,
            0x8c096bfce77f6c26,
            0x4e128f68b53d8fea,
            0x29b779a36b2763f6,
            0xfe2adc6fb65acd08,
            0x8d2520e725ad0955,
            0x1c2392b214624d2a,
            0x37482118206dcc6e,
            0x2f829bed19be019a,
            0x2fe298cb6f8159b0,
            0x2bbad982deccdbbf,
            0xbad568b8cc60a81e,
            0xb86a814265baad10,
            0xbec2005513b3acb3,
            0x6bf89b59a07c2a94,
        ],
        [
            0xa25deeb835e230f5,
            0x3c5bad8512b8b12a,
            0x7230f73c3cb7a4f2,
            0xa70c87f095c74d0f,
            0x6b7606b830bb2e80,
            0x6cd467cfc4f24274,
            0xfeed794df42a9b0a,
            0x8cf7cf6163b7dbd3,
            0x9a6e9dda597175a0,
            0xaa52295a684faf7b,
            0x017b811cc3589d8d,
            0x55bfb699b6181648,
            0xc2ccaf71501c2421,
            0x1707950327596402,
            0xdd2fcdcd42a8229f,
            0x8b9d7d5b27778a21,
        ],
        [
            0xac9a05525f9cf512,
            0x2ba125c58627b5e8,
            0xc74e91250a8147a5,
            0xa3e64b640d5bb384,
            0xf53047d18d1f9292,
            0xbaaeddacae3a6374,
            0xf2d0914a808b3db1,
            0x18af1a3742bfa3b0,
            0x9a621ef50c55bdb8,
            0xc615f4d1cc5466f3,
            0xb7fbac19a35cf793,
            0xd2b1a15ba517e46d,
            0x4a290c4d7fd26f6f,
            0x4f0cf1bb1770c4c4,
            0x548345386cd377f5,
            0x33978d2789fddd42,
        ],
        [
            0xab78c59deb77e211,
            0xc485b2a933d2be7f,
            0xbde3792c00c03c53,
            0xab4cefe8f893d247,
            0xc5c0e752eab7f85f,
            0xdbf5a76f893bafea,
            0xa91f6003e3d984de,
            0x099539077f311e87,
            0x097ec52232f9559e,
            0x53641bdf8991e48c,
            0x2afe9711d5ed9d7c,
            0xa7b13d3661b5d117,
            0x5a0e243fe7af6556,
            0x1076fae8932d5f00,
            0x9b53a83d434934e3,
            0xed3fd595a3c0344a,
        ],
    ];

    const FINAL: [[u64; 16]; 4] = [
        [
            0xdacf46dc1c31a045,
            0x5d2e3c121eb387f2,
            0x51f8b0658b124499,
            0x1e7dbd1daa72167d,
            0x8275015a25c55b88,
            0xe8521c24ac7a70b3,
            0x6521d121c40b3f67,
            0xac12de797de135b0,
            0xafa28ead79f6ed6a,
            0x685174a7a8d26f0b,
            0xeff92a08d35d9874,
            0x3058734b76dd123a,
            0xfa55dcfba429f79c,
            0x559294d4324c7728,
            0x7a770f53012dc178,
            0xedd8f7c408f3883b,
        ],
        [
            0x39b533cf8d795fa5,
            0x160ef9de243a8c0a,
            0x431d52da6215fe3f,
            0x54c51a2a2ef6d528,
            0x9b13892b46ff9d16,
            0x263c46fcee210289,
            0xb738c96d25aabdc4,
            0x5c33a5203996d38f,
            0x2626496e7c98d8dd,
            0xc669e0a52785903a,
            0xaecde726c8ae1f47,
            0x039343ef3a81e999,
            0x2615ceaf044a54f9,
            0x7e41e834662b66e1,
            0x4ca5fd4895335783,
            0x64b334d02916f2b0,
        ],
        [
            0x87268837389a6981,
            0x034b75bcb20a6274,
            0x58e658296cc2cd6e,
            0xe2d0f759acc31df4,
            0x81a652e435093e20,
            0x0b72b6e0172eaf47,
            0x4aec43cec577d66d,
            0xde78365b028a84e6,
            0x444e19569adc0ee4,
            0x942b2451fa40d1da,
            0xe24506623ea5bd6c,
            0x082854bf2ef7c743,
            0x69dbbc566f59d62e,
            0x248c38d02a7b5cb2,
            0x4f4e8f8c09d15edb,
            0xd96682f188d310cf,
        ],
        [
            0x6f9a25d56818b54c,
            0xb6cefed606546cd9,
            0x5bc07523da38a67b,
            0x7df5a3c35b8111cf,
            0xaaa2cc5d4db34bb0,
            0x9e673ff22a4653f8,
            0xbd8b278d60739c62,
            0xe10d20f6925b8815,
            0xf6c87b91dd4da2bf,
            0xfed623e2f71b6f1a,
            0xa0f02fa52a94d0d3,
            0xbb5794711b39fa16,
            0xd3b94fba9d005c7f,
            0x15a26e89fad946c9,
            0xf3cb87db8a67cf49,
            0x400d2bf56aa2a577,
        ],
    ];

    const INTERNAL: [u64; 22] = [
        0x28eff4b01103d100,
        0x60400ca3e2685a45,
        0x1c8636beb3389b84,
        0xac1332b60e13eff0,
        0x2adafcc364e20f87,
        0x79ffc2b14054ea0b,
        0x3f98e4c0908f0a05,
        0xcdb230bc4e8a06c4,
        0x1bcaf7705b152a74,
        0xd9bca249a82a7470,
        0x91e24af19bf82551,
        0xa62b43ba5cb78858,
        0xb4898117472e797f,
        0xb3228bca606cdaa0,
        0x844461051bca39c9,
        0xf3411581f6617d68,
        0xf7fd50646782b533,
        0x6ca664253c18fb48,
        0x2d2fcdec0886a08f,
        0x29da00dd799b575e,
        0x47d966cc3b6e1e93,
        0xde884e9a17ced59e,
    ];

    #[inline(never)]
    pub(crate) fn ext_linear(s: &mut [u64; WIDTH]) {
        let b0 = block4(s[0], s[1], s[2], s[3]);
        let b1 = block4(s[4], s[5], s[6], s[7]);
        let b2 = block4(s[8], s[9], s[10], s[11]);
        let b3 = block4(s[12], s[13], s[14], s[15]);
        let nsum0 = sub_raw(sub_raw(sub_raw(neg_weak(b0[0]), b1[0]), b2[0]), b3[0]);
        s[0] = sub_raw(b0[0], nsum0);
        s[4] = sub_raw(b1[0], nsum0);
        s[8] = sub_raw(b2[0], nsum0);
        s[12] = sub_raw(b3[0], nsum0);
        let nsum1 = sub_raw(sub_raw(sub_raw(neg_weak(b0[1]), b1[1]), b2[1]), b3[1]);
        s[1] = sub_raw(b0[1], nsum1);
        s[5] = sub_raw(b1[1], nsum1);
        s[9] = sub_raw(b2[1], nsum1);
        s[13] = sub_raw(b3[1], nsum1);
        let nsum2 = sub_raw(sub_raw(sub_raw(neg_weak(b0[2]), b1[2]), b2[2]), b3[2]);
        s[2] = sub_raw(b0[2], nsum2);
        s[6] = sub_raw(b1[2], nsum2);
        s[10] = sub_raw(b2[2], nsum2);
        s[14] = sub_raw(b3[2], nsum2);
        let nsum3 = sub_raw(sub_raw(sub_raw(neg_weak(b0[3]), b1[3]), b2[3]), b3[3]);
        s[3] = sub_raw(b0[3], nsum3);
        s[7] = sub_raw(b1[3], nsum3);
        s[11] = sub_raw(b2[3], nsum3);
        s[15] = sub_raw(b3[3], nsum3);
    }

    #[inline(never)]
    fn full_round(s: &mut [u64; WIDTH], rc: &[u64; WIDTH]) {
        let mut i = 0usize;
        while i < WIDTH {
            s[i] = sbox(add_raw(s[i], rc[i]));
            i = i.wrapping_add(1);
        }
        ext_linear(s);
    }

    /// One partial round for width 16.
    ///
    /// Diagonal `V = [-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/8, 1/16, 1/32, -1/8, -1/16, -1/32, 1/2^32]`. `nrest` is the canonical negated
    /// sum of lanes `1..16`; the return value is the same quantity for the new
    /// state. Every lane is a chain of modular subtractions against
    /// `sum = x0 + rest` or `m = -sum`, because a subtract-and-borrow step
    /// compiles to fewer sBPF instructions than an add-and-compare step.
    #[inline(never)]
    pub(crate) fn partial_step(s: &mut [u64; WIDTH], nrest: u64, rc: u64) -> u64 {
        let x0 = sbox(add_raw(s[0], rc));
        // sum = x0 + rest and m = -sum, both canonical.
        let sum = sub_raw(x0, nrest);
        let m = sub_raw(nrest, x0);
        // s[0] = rest - x0 = sum - 2 * x0.
        s[0] = sub_raw(sub_raw(sum, x0), x0);

        let v1 = sub_raw(s[1], m);
        s[1] = v1;
        let mut nr = sub_raw(0, v1);

        let s2 = s[2];
        let v2 = sub_raw(s2, sub_raw(m, s2));
        s[2] = v2;
        nr = sub_raw(nr, v2);

        let v3 = sub_raw(div2(s[3]), m);
        s[3] = v3;
        nr = sub_raw(nr, v3);

        let s4 = s[4];
        let v4 = sub_raw(s4, sub_raw(sub_raw(m, s4), s4));
        s[4] = v4;
        nr = sub_raw(nr, v4);

        let s5 = s[5];
        let v5 = sub_raw(s5, sub_raw(sub_raw(sub_raw(m, s5), s5), s5));
        s[5] = v5;
        nr = sub_raw(nr, v5);

        let v6 = sub_raw(sum, div2(s[6]));
        s[6] = v6;
        nr = sub_raw(nr, v6);

        let s7 = s[7];
        let v7 = sub_raw(sub_raw(sub_raw(sum, s7), s7), s7);
        s[7] = v7;
        nr = sub_raw(nr, v7);

        let s8 = s[8];
        let v8 = sub_raw(sub_raw(sub_raw(sub_raw(sum, s8), s8), s8), s8);
        s[8] = v8;
        nr = sub_raw(nr, v8);

        let v9 = sub_raw(div8(s[9]), m);
        s[9] = v9;
        nr = sub_raw(nr, v9);

        let v10 = sub_raw(div16(s[10]), m);
        s[10] = v10;
        nr = sub_raw(nr, v10);

        let v11 = sub_raw(div32(s[11]), m);
        s[11] = v11;
        nr = sub_raw(nr, v11);

        let v12 = sub_raw(sum, div8(s[12]));
        s[12] = v12;
        nr = sub_raw(nr, v12);

        let v13 = sub_raw(sum, div16(s[13]));
        s[13] = v13;
        nr = sub_raw(nr, v13);

        let v14 = sub_raw(sum, div32(s[14]));
        s[14] = v14;
        nr = sub_raw(nr, v14);

        let v15 = sub_raw(div2_32(s[15]), m);
        s[15] = v15;
        sub_raw(nr, v15)
    }

    /// Canonical negated sum of lanes `1..16`.
    #[inline(never)]
    pub(crate) fn neg_sum_rest(s: &[u64; WIDTH]) -> u64 {
        let mut nr = 0u64;
        let mut i = 1usize;
        while i < WIDTH {
            nr = sub_raw(nr, s[i]);
            i = i.wrapping_add(1);
        }
        nr
    }

    /// The width-16 permutation.
    #[inline(never)]
    pub fn permute(state: &mut [Goldilocks; WIDTH]) {
        let mut s = [0u64; WIDTH];
        let mut i = 0usize;
        while i < WIDTH {
            s[i] = state[i].get();
            i = i.wrapping_add(1);
        }
        ext_linear(&mut s);
        full_round(&mut s, &INITIAL[0]);
        full_round(&mut s, &INITIAL[1]);
        full_round(&mut s, &INITIAL[2]);
        full_round(&mut s, &INITIAL[3]);
        let mut nrest = neg_sum_rest(&s);
        let mut r = 0usize;
        while r < 22 {
            nrest = partial_step(&mut s, nrest, INTERNAL[r]);
            r = r.wrapping_add(1);
        }
        full_round(&mut s, &FINAL[0]);
        full_round(&mut s, &FINAL[1]);
        full_round(&mut s, &FINAL[2]);
        full_round(&mut s, &FINAL[3]);
        let mut i = 0usize;
        while i < WIDTH {
            state[i] = Goldilocks::reduce(s[i]);
            i = i.wrapping_add(1);
        }
    }

    fn digest(st: &[Goldilocks; WIDTH]) -> Digest {
        [st[0], st[1], st[2], st[3]]
    }

    /// Two-to-one compression: `permute(left || right || 0 || .. || domain)[..4]`.
    ///
    /// Equals Plonky3 0.8.0's `TruncatedPermutation::<_, 2, 4, 16>` when
    /// `domain` is `Goldilocks::ZERO`, and differs for non-zero `domain`
    /// because `domain` is placed in lane 15.
    ///
    /// # Merkle trees
    ///
    /// For inputs of at most 12 elements, [`hash`] leaves lane 15 zero.
    /// A zero compression domain permits overlap with the leaf layout.
    /// For example, hashing an empty slice with domain zero gives the same
    /// digest as compressing two zero digests with domain zero.
    /// Use [`merkle::node`] to set lane 15 to [`merkle::NODE_DOMAIN`].
    #[must_use = "computed compression digest is unused"]
    pub fn compress(domain: Goldilocks, left: &Digest, right: &Digest) -> Digest {
        let mut st = [Goldilocks::ZERO; WIDTH];
        let mut i = 0usize;
        while i < DIGEST {
            st[i] = left[i];
            st[i.wrapping_add(DIGEST)] = right[i];
            i = i.wrapping_add(1);
        }
        st[15] = domain;
        permute(&mut st);
        digest(&st)
    }

    /// Sponge hash. This sponge layout is this crate's own (placing `domain`
    /// and `input.len() mod P` in the capacity) and is not Plonky3's
    /// `PaddingFreeSponge`.
    #[must_use = "computed hash digest is unused"]
    pub fn hash(domain: Goldilocks, input: &[Goldilocks]) -> Digest {
        let mut st = [Goldilocks::ZERO; WIDTH];
        st[RATE] = domain;
        st[RATE + 1] = Goldilocks::reduce(input.len() as u64);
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

    /// Domain-separated Merkle tree operations over width-16 `Goldilocks` Poseidon2.
    ///
    /// [`merkle::node`] places [`merkle::NODE_DOMAIN`] (`2 != 0`) in lane 15, whereas every
    /// single-block [`merkle::leaf`] hash (including empty inputs) leaves lane 15 equal
    /// to zero. [`merkle::verify_path`] additionally enforces `path.len() == depth` and
    /// `index < 2^depth`.
    pub mod merkle {
        use super::{compress, hash, Digest, Goldilocks, DIGEST};

        /// Standard non-zero leaf domain constant, distinct from [`NODE_DOMAIN`].
        pub const LEAF_DOMAIN: Goldilocks = Goldilocks::ONE;
        /// Fixed non-zero internal-node domain placed in lane 15 by [`node`].
        pub const NODE_DOMAIN: Goldilocks = Goldilocks::reduce(2);

        /// Hash a leaf slice with `domain` (for example [`LEAF_DOMAIN`]).
        ///
        /// This sponge layout is this crate's own (placing `domain` and
        /// `input.len() mod P` in the capacity) and is not Plonky3's
        /// `PaddingFreeSponge`.
        pub fn leaf(domain: Goldilocks, input: &[Goldilocks]) -> Digest {
            hash(domain, input)
        }

        /// Compress two child digests into a parent digest with [`NODE_DOMAIN`] in lane 15.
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
}
