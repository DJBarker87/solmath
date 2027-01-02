//! Poseidon2 over BabyBear at widths 16 and 24 (`x^7`).
//!
//! Constants and matrices match Plonky3 0.8.0 (`default_babybear_poseidon2_16`
//! and `default_babybear_poseidon2_24`).

pub use w16::permute as permute_16;
pub use w24::permute as permute_24;

/// Poseidon2 over BabyBear at width 16: 8 full rounds, 13 partial rounds, `x^7`.
///
/// Matches Plonky3's `default_babybear_poseidon2_16`.
///
/// # Merkle trees
///
/// [`w16::compress`] evaluates `permute(left || right)[..8]` with no domain
/// tag, so [`w16::hash`] overlaps [`w16::compress`] for inputs of any length:
/// running the sponge up to the final permutation call produces a state
/// `(left, right)` such that `hash(d, input) == compress(&left, &right)` (and
/// `merkle::leaf(d, input) == merkle::node(&left, &right)`). Use [`w16::merkle`]
/// and always call [`w16::merkle::verify_path`] with a depth fixed by the
/// program, since the depth check is the separation for width 16. Callers that
/// need domain-separated internal nodes can use [`w24::merkle`].
pub mod w16 {
    use solmath_fields::baby_bear::lanes::P64;
    use solmath_fields::baby_bear::BabyBear;

    /// Permutation state width in `BabyBear` elements.
    pub const WIDTH: usize = 16;
    /// Sponge rate in field elements.
    pub const RATE: usize = 8;
    /// Digest length in field elements.
    pub const DIGEST: usize = 8;
    /// Eight-element `BabyBear` width-16 Poseidon2 digest.
    pub type Digest = [BabyBear; DIGEST];

    const INITIAL: [[u32; 16]; 4] = [
        [
            0x69cbb6af, 0x46ad93f9, 0x60a00f4e, 0x6b1297cd, 0x23189afe, 0x732e7bef, 0x72c246de,
            0x2c941900, 0x0557eede, 0x1580496f, 0x3a3ea77b, 0x54f3f271, 0x0f49b029, 0x47872fe1,
            0x221e2e36, 0x1ab7202e,
        ],
        [
            0x487779a6, 0x3851c9d8, 0x38dc17c0, 0x209f8849, 0x268dcee8, 0x350c48da, 0x5b9ad32e,
            0x0523272b, 0x3f89055b, 0x01e894b2, 0x13ddedde, 0x1b2ef334, 0x7507d8b4, 0x6ceeb94e,
            0x52eb6ba2, 0x50642905,
        ],
        [
            0x05453f3f, 0x06349efc, 0x6922787c, 0x04bfff9c, 0x768c714a, 0x3e9ff21a, 0x15737c9c,
            0x2229c807, 0x0d47f88c, 0x097e0ecc, 0x27eadba0, 0x2d7d29e4, 0x3502aaa0, 0x0f475fd7,
            0x29fbda49, 0x018afffd,
        ],
        [
            0x0315b618, 0x6d4497d1, 0x1b171d9e, 0x52861abd, 0x2e5d0501, 0x3ec8646c, 0x6e5f250a,
            0x148ae8e6, 0x17f5fa4a, 0x3e66d284, 0x0051aa3b, 0x483f7913, 0x2cfe5f15, 0x023427ca,
            0x2cc78315, 0x1e36ea47,
        ],
    ];

    const FINAL: [[u32; 16]; 4] = [
        [
            0x7290a80d, 0x6f7e5329, 0x598ec8a8, 0x76a859a0, 0x6559e868, 0x657b83af, 0x13271d3f,
            0x1f876063, 0x0aeeae37, 0x706e9ca6, 0x46400cee, 0x72a05c26, 0x2c589c9e, 0x20bd37a7,
            0x6a2d3d10, 0x20523767,
        ],
        [
            0x5b8fe9c4, 0x2aa501d6, 0x1e01ac3e, 0x1448bc54, 0x5ce5ad1c, 0x4918a14d, 0x2c46a83f,
            0x4fcf6876, 0x61d8d5c8, 0x6ddf4ff9, 0x11fda4d3, 0x02933a8f, 0x170eaf81, 0x5a9c314f,
            0x49a12590, 0x35ec52a1,
        ],
        [
            0x58eb1611, 0x5e481e65, 0x367125c9, 0x0eba33ba, 0x1fc28ded, 0x066399ad, 0x0cbec0ea,
            0x75fd1af0, 0x50f5bf4e, 0x643d5f41, 0x6f4fe718, 0x5b3cbbde, 0x1e3afb3e, 0x296fb027,
            0x45e1547b, 0x4a8db2ab,
        ],
        [
            0x59986d19, 0x30bcdfa3, 0x1db63932, 0x1d7c2824, 0x53b33681, 0x0673b747, 0x038a98a3,
            0x2c5bce60, 0x351979cd, 0x5008fb73, 0x547bca78, 0x711af481, 0x3f93bf64, 0x644d987b,
            0x3c8bcd87, 0x608758b8,
        ],
    ];

    const INTERNAL: [u32; 13] = [
        0x5a8053c0, 0x693be639, 0x3858867d, 0x19334f6b, 0x128f0fd8, 0x4e2b1ccb, 0x61210ce0,
        0x3c318939, 0x0b5b2f22, 0x2edb11d5, 0x213effdf, 0x0cac4606, 0x241af16d,
    ];

    /// Canonical residues modulo `P` of Plonky3's internal diagonal `V`.
    const DIAG: [u32; 16] = [
        0x77ffffff, 0x00000001, 0x00000002, 0x3c000001, 0x00000003, 0x00000004, 0x3c000000,
        0x77fffffe, 0x77fffffd, 0x77880001, 0x5a000001, 0x69000001, 0x77fffff2, 0x00780000,
        0x07800000, 0x0000000f,
    ];

    #[inline(always)]
    fn sbox(x: u64) -> u64 {
        let x2 = x.wrapping_mul(x) % P64;
        let x3 = x2.wrapping_mul(x) % P64;
        let x6 = x3.wrapping_mul(x3) % P64;
        x6.wrapping_mul(x) % P64
    }

    /// Apply the 4x4 block `[2 3 1 1; 1 2 3 1; 1 1 2 3; 3 1 1 2]` to four
    /// lanes and store them at `s[k..k+4]`.
    #[inline(always)]
    fn block4_inline(s: &mut [u64; WIDTH], k: usize, a: u64, b: u64, c: u64, d: u64) {
        let t01 = a.wrapping_add(b);
        let t23 = c.wrapping_add(d);
        let t0123 = t01.wrapping_add(t23);
        let t01123 = t0123.wrapping_add(b);
        let t01233 = t0123.wrapping_add(d);
        s[k] = t01123.wrapping_add(t01);
        s[k.wrapping_add(1)] = t01123.wrapping_add(c << 1u32);
        s[k.wrapping_add(2)] = t01233.wrapping_add(t23);
        s[k.wrapping_add(3)] = t01233.wrapping_add(a << 1u32);
    }

    #[inline(never)]
    fn block4_0(s: &mut [u64; WIDTH], a: u64, b: u64, c: u64, d: u64) {
        block4_inline(s, 0, a, b, c, d);
    }

    #[inline(never)]
    fn block4_4(s: &mut [u64; WIDTH], a: u64, b: u64, c: u64, d: u64) {
        block4_inline(s, 4, a, b, c, d);
    }

    #[inline(never)]
    fn block4_8(s: &mut [u64; WIDTH], a: u64, b: u64, c: u64, d: u64) {
        block4_inline(s, 8, a, b, c, d);
    }

    #[inline(never)]
    fn block4_12(s: &mut [u64; WIDTH], a: u64, b: u64, c: u64, d: u64) {
        block4_inline(s, 12, a, b, c, d);
    }

    #[inline(always)]
    fn mix_col(s: &mut [u64; WIDTH], c: usize) {
        let x0 = s[c];
        let x1 = s[c.wrapping_add(4)];
        let x2 = s[c.wrapping_add(8)];
        let x3 = s[c.wrapping_add(12)];
        let sum = x0.wrapping_add(x1).wrapping_add(x2).wrapping_add(x3);
        s[c] = x0.wrapping_add(sum);
        s[c.wrapping_add(4)] = x1.wrapping_add(sum);
        s[c.wrapping_add(8)] = x2.wrapping_add(sum);
        s[c.wrapping_add(12)] = x3.wrapping_add(sum);
    }

    #[inline(never)]
    fn mix_all_cols(s: &mut [u64; WIDTH]) {
        mix_col(s, 0);
        mix_col(s, 1);
        mix_col(s, 2);
        mix_col(s, 3);
    }

    #[inline(always)]
    fn full_sbox_blocks(s: &mut [u64; WIDTH], rc: &[u32; WIDTH]) {
        let a = sbox(s[0].wrapping_add(rc[0] as u64) % P64);
        let b = sbox(s[1].wrapping_add(rc[1] as u64) % P64);
        let c = sbox(s[2].wrapping_add(rc[2] as u64) % P64);
        let d = sbox(s[3].wrapping_add(rc[3] as u64) % P64);
        block4_0(s, a, b, c, d);
        let a = sbox(s[4].wrapping_add(rc[4] as u64) % P64);
        let b = sbox(s[5].wrapping_add(rc[5] as u64) % P64);
        let c = sbox(s[6].wrapping_add(rc[6] as u64) % P64);
        let d = sbox(s[7].wrapping_add(rc[7] as u64) % P64);
        block4_4(s, a, b, c, d);
        let a = sbox(s[8].wrapping_add(rc[8] as u64) % P64);
        let b = sbox(s[9].wrapping_add(rc[9] as u64) % P64);
        let c = sbox(s[10].wrapping_add(rc[10] as u64) % P64);
        let d = sbox(s[11].wrapping_add(rc[11] as u64) % P64);
        block4_8(s, a, b, c, d);
        let a = sbox(s[12].wrapping_add(rc[12] as u64) % P64);
        let b = sbox(s[13].wrapping_add(rc[13] as u64) % P64);
        let c = sbox(s[14].wrapping_add(rc[14] as u64) % P64);
        let d = sbox(s[15].wrapping_add(rc[15] as u64) % P64);
        block4_12(s, a, b, c, d);
    }

    /// Initial 4x4 blocks reading directly from `state`.
    #[inline(never)]
    fn init_blocks(state: &[BabyBear; WIDTH], s: &mut [u64; WIDTH]) {
        block4_inline(
            s,
            0,
            state[0].get() as u64,
            state[1].get() as u64,
            state[2].get() as u64,
            state[3].get() as u64,
        );
        block4_inline(
            s,
            4,
            state[4].get() as u64,
            state[5].get() as u64,
            state[6].get() as u64,
            state[7].get() as u64,
        );
        block4_inline(
            s,
            8,
            state[8].get() as u64,
            state[9].get() as u64,
            state[10].get() as u64,
            state[11].get() as u64,
        );
        block4_inline(
            s,
            12,
            state[12].get() as u64,
            state[13].get() as u64,
            state[14].get() as u64,
            state[15].get() as u64,
        );
    }

    #[inline(never)]
    fn col_to_partial_1(s: &mut [u64; WIDTH]) -> u64 {
        let x0 = s[1];
        let x1 = s[5];
        let x2 = s[9];
        let x3 = s[13];
        let sum = x0.wrapping_add(x1).wrapping_add(x2).wrapping_add(x3);
        let v0 = x0.wrapping_add(sum) % P64;
        let v1 = x1.wrapping_add(sum) % P64;
        let v2 = x2.wrapping_add(sum) % P64;
        let v3 = x3.wrapping_add(sum) % P64;
        s[1] = v0;
        s[5] = v1;
        s[9] = v2;
        s[13] = v3;
        v0.wrapping_add(v1).wrapping_add(v2).wrapping_add(v3)
    }

    #[inline(never)]
    fn col_to_partial_2(s: &mut [u64; WIDTH]) -> u64 {
        let x0 = s[2];
        let x1 = s[6];
        let x2 = s[10];
        let x3 = s[14];
        let sum = x0.wrapping_add(x1).wrapping_add(x2).wrapping_add(x3);
        let v0 = x0.wrapping_add(sum) % P64;
        let v1 = x1.wrapping_add(sum) % P64;
        let v2 = x2.wrapping_add(sum) % P64;
        let v3 = x3.wrapping_add(sum) % P64;
        s[2] = v0;
        s[6] = v1;
        s[10] = v2;
        s[14] = v3;
        v0.wrapping_add(v1).wrapping_add(v2).wrapping_add(v3)
    }

    #[inline(never)]
    fn col_to_partial_3(s: &mut [u64; WIDTH]) -> u64 {
        let x0 = s[3];
        let x1 = s[7];
        let x2 = s[11];
        let x3 = s[15];
        let sum = x0.wrapping_add(x1).wrapping_add(x2).wrapping_add(x3);
        let v0 = x0.wrapping_add(sum) % P64;
        let v1 = x1.wrapping_add(sum) % P64;
        let v2 = x2.wrapping_add(sum) % P64;
        let v3 = x3.wrapping_add(sum) % P64;
        s[3] = v0;
        s[7] = v1;
        s[11] = v2;
        s[15] = v3;
        v0.wrapping_add(v1).wrapping_add(v2).wrapping_add(v3)
    }

    /// Mix columns after `INITIAL[3]`, reduce lanes `1..WIDTH` below `P`, and
    /// return `(s0_unreduced, sum(s[1..WIDTH]))`.
    #[inline(never)]
    fn cols_to_partial(s: &mut [u64; WIDTH]) -> (u64, u64) {
        let x0 = s[0];
        let x1 = s[4];
        let x2 = s[8];
        let x3 = s[12];
        let sum0 = x0.wrapping_add(x1).wrapping_add(x2).wrapping_add(x3);
        let s0 = x0.wrapping_add(sum0);
        let v1 = x1.wrapping_add(sum0) % P64;
        let v2 = x2.wrapping_add(sum0) % P64;
        let v3 = x3.wrapping_add(sum0) % P64;
        s[4] = v1;
        s[8] = v2;
        s[12] = v3;
        let rest0 = v1.wrapping_add(v2).wrapping_add(v3);
        let rest = rest0
            .wrapping_add(col_to_partial_1(s))
            .wrapping_add(col_to_partial_2(s))
            .wrapping_add(col_to_partial_3(s));
        (s0, rest)
    }

    #[inline(always)]
    fn partial_lane(s: &mut [u64; WIDTH], i: usize, sum: u64, rest: u64) -> u64 {
        let v = sum.wrapping_add(s[i].wrapping_mul(DIAG[i] as u64)) % P64;
        s[i] = v;
        rest.wrapping_add(v)
    }

    /// One partial round with fixed lane indices (zero spills on sBPF).
    #[inline(never)]
    fn partial_step(s: &mut [u64; WIDTH], s0: u64, rest: u64, rc: u32) -> (u64, u64) {
        let x0 = sbox(s0.wrapping_add(rc as u64) % P64);
        let sum = rest.wrapping_add(x0);
        let next_s0 = rest.wrapping_add(P64).wrapping_sub(x0);
        let mut next_rest = 0u64;
        next_rest = partial_lane(s, 1, sum, next_rest);
        next_rest = partial_lane(s, 2, sum, next_rest);
        next_rest = partial_lane(s, 3, sum, next_rest);
        next_rest = partial_lane(s, 4, sum, next_rest);
        next_rest = partial_lane(s, 5, sum, next_rest);
        next_rest = partial_lane(s, 6, sum, next_rest);
        next_rest = partial_lane(s, 7, sum, next_rest);
        next_rest = partial_lane(s, 8, sum, next_rest);
        next_rest = partial_lane(s, 9, sum, next_rest);
        next_rest = partial_lane(s, 10, sum, next_rest);
        next_rest = partial_lane(s, 11, sum, next_rest);
        next_rest = partial_lane(s, 12, sum, next_rest);
        next_rest = partial_lane(s, 13, sum, next_rest);
        next_rest = partial_lane(s, 14, sum, next_rest);
        next_rest = partial_lane(s, 15, sum, next_rest);
        (next_s0, next_rest)
    }

    #[inline(always)]
    fn last_partial_sbox(s: &[u64; WIDTH], i: usize, sum: u64) -> u64 {
        sbox(
            sum.wrapping_add(s[i].wrapping_mul(DIAG[i] as u64))
                .wrapping_add(FINAL[0][i] as u64)
                % P64,
        )
    }

    /// Last partial round fused directly into `FINAL[0]` S-box + 4x4 blocks.
    #[inline(never)]
    fn last_partial_and_final0_blocks(s: &mut [u64; WIDTH], s0: u64, rest: u64) {
        let x0 = sbox(s0.wrapping_add(INTERNAL[12] as u64) % P64);
        let sum = rest.wrapping_add(x0);
        let v0 = rest.wrapping_add(P64).wrapping_sub(x0);
        let a = sbox(v0.wrapping_add(FINAL[0][0] as u64) % P64);
        let b = last_partial_sbox(s, 1, sum);
        let c = last_partial_sbox(s, 2, sum);
        let d = last_partial_sbox(s, 3, sum);
        block4_0(s, a, b, c, d);
        let a = last_partial_sbox(s, 4, sum);
        let b = last_partial_sbox(s, 5, sum);
        let c = last_partial_sbox(s, 6, sum);
        let d = last_partial_sbox(s, 7, sum);
        block4_4(s, a, b, c, d);
        let a = last_partial_sbox(s, 8, sum);
        let b = last_partial_sbox(s, 9, sum);
        let c = last_partial_sbox(s, 10, sum);
        let d = last_partial_sbox(s, 11, sum);
        block4_8(s, a, b, c, d);
        let a = last_partial_sbox(s, 12, sum);
        let b = last_partial_sbox(s, 13, sum);
        let c = last_partial_sbox(s, 14, sum);
        let d = last_partial_sbox(s, 15, sum);
        block4_12(s, a, b, c, d);
    }

    /// Mix final columns and write canonical elements directly to `state`.
    #[inline(never)]
    fn cols_to_state(s: &[u64; WIDTH], state: &mut [BabyBear; WIDTH]) {
        let mut c = 0usize;
        while c < 4 {
            let x0 = s[c];
            let x1 = s[c.wrapping_add(4)];
            let x2 = s[c.wrapping_add(8)];
            let x3 = s[c.wrapping_add(12)];
            let sum = x0.wrapping_add(x1).wrapping_add(x2).wrapping_add(x3);
            state[c] = BabyBear::reduce(x0.wrapping_add(sum));
            state[c.wrapping_add(4)] = BabyBear::reduce(x1.wrapping_add(sum));
            state[c.wrapping_add(8)] = BabyBear::reduce(x2.wrapping_add(sum));
            state[c.wrapping_add(12)] = BabyBear::reduce(x3.wrapping_add(sum));
            c = c.wrapping_add(1);
        }
    }

    /// Core permutation on the 16 `u64` lanes.
    #[inline(never)]
    fn permute_lanes(s: &mut [u64; WIDTH]) {
        mix_all_cols(s);
        full_sbox_blocks(s, &INITIAL[0]);
        mix_all_cols(s);
        full_sbox_blocks(s, &INITIAL[1]);
        mix_all_cols(s);
        full_sbox_blocks(s, &INITIAL[2]);
        mix_all_cols(s);
        full_sbox_blocks(s, &INITIAL[3]);
        let (mut s0, mut rest) = cols_to_partial(s);
        let mut r = 0usize;
        while r < 12 {
            (s0, rest) = partial_step(s, s0, rest, INTERNAL[r]);
            r = r.wrapping_add(1);
        }
        last_partial_and_final0_blocks(s, s0, rest);
        mix_all_cols(s);
        full_sbox_blocks(s, &FINAL[1]);
        mix_all_cols(s);
        full_sbox_blocks(s, &FINAL[2]);
        mix_all_cols(s);
        full_sbox_blocks(s, &FINAL[3]);
    }

    /// The width-16 permutation.
    #[inline(never)]
    pub fn permute(state: &mut [BabyBear; WIDTH]) {
        let mut s = [0u64; WIDTH];
        init_blocks(state, &mut s);
        permute_lanes(&mut s);
        cols_to_state(&s, state);
    }

    fn digest(st: &[BabyBear; WIDTH]) -> Digest {
        [st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7]]
    }

    /// Two-to-one compression: `permute(left || right)[..8]`.
    ///
    /// Equals Plonky3 0.8.0's `TruncatedPermutation::<_, 2, 8, 16>`.
    ///
    /// # Merkle trees
    ///
    /// `compress` takes no domain tag, so [`hash`] overlaps `compress` for
    /// inputs of any length: running the sponge up to the final permutation
    /// call produces `(left, right)` with `hash(d, input) == compress(&left, &right)`
    /// (for a single-block input `x` of length `<= 8`, `left` is `x` zero-padded
    /// to 8 elements and `right` is `[d, x.len(), 0, 0, 0, 0, 0, 0]`). Use
    /// [`merkle`] and always verify with a depth fixed by the program via
    /// [`merkle::verify_path`], or use [`super::w24::merkle`] for
    /// domain-separated internal nodes.
    #[must_use = "computed compression digest is unused"]
    pub fn compress(left: &Digest, right: &Digest) -> Digest {
        let mut st = [BabyBear::ZERO; WIDTH];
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
    /// [`compress`] evaluates `permute(left || right)[..8]` with no domain tag,
    /// so `hash` overlaps [`compress`] for inputs of any length: running the
    /// sponge up to the final permutation call produces `(left, right)` with
    /// `hash(d, input) == compress(&left, &right)`. Use [`merkle`] and always
    /// verify with a depth fixed by the program via [`merkle::verify_path`], or
    /// use [`super::w24::merkle`] for domain-separated internal nodes.
    #[must_use = "computed hash digest is unused"]
    pub fn hash(domain: BabyBear, input: &[BabyBear]) -> Digest {
        let mut st = [BabyBear::ZERO; WIDTH];
        st[RATE] = domain;
        st[RATE + 1] = BabyBear::reduce(input.len() as u64);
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

    /// Merkle tree operations over width-16 `BabyBear` Poseidon2, keeping
    /// Plonky3's exact width-16 compression (`permute(left || right)[..8]`).
    ///
    /// Width 16 has no capacity lane for an internal-node domain tag, so every
    /// [`merkle::leaf`] digest (for inputs of any length) equals
    /// [`merkle::node`] on the state halves right before the final permutation.
    /// The depth check (`path.len() == depth` and `index < 2^depth`) in
    /// [`merkle::verify_path`] is the separation between leaves and internal nodes:
    /// always verify with a depth fixed by the program.
    pub mod merkle {
        use super::{compress, hash, BabyBear, Digest, DIGEST};

        /// Hash a leaf slice with `domain`.
        ///
        /// This sponge layout is this crate's own (placing `domain` and
        /// `input.len() mod P` in the capacity) and is not Plonky3's
        /// `PaddingFreeSponge`.
        pub fn leaf(domain: BabyBear, input: &[BabyBear]) -> Digest {
            hash(domain, input)
        }

        /// Compress two child digests into a parent digest (`permute(left || right)[..8]`).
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
        /// equals `root`. Because width 16 has no lane for a node domain tag, always verify with a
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

/// Poseidon2 over BabyBear at width 24: 8 full rounds, 21 partial rounds, `x^7`.
///
/// Matches Plonky3's `default_babybear_poseidon2_24`.
pub mod w24 {
    use solmath_fields::baby_bear::lanes::P64;
    use solmath_fields::baby_bear::BabyBear;

    /// Permutation state width in `BabyBear` elements.
    pub const WIDTH: usize = 24;
    /// Sponge rate in field elements.
    pub const RATE: usize = 16;
    /// Digest length in field elements.
    pub const DIGEST: usize = 8;
    /// Eight-element `BabyBear` width-24 Poseidon2 digest.
    pub type Digest = [BabyBear; DIGEST];

    const INITIAL: [[u32; 24]; 4] = [
        [
            0x0fa20c37, 0x0795bb97, 0x12c60b9c, 0x0eabd88e, 0x096485ca, 0x07093527, 0x1b1d4e50,
            0x30a01ace, 0x3bd86f5a, 0x69af7c28, 0x3f94775f, 0x731560e8, 0x465a0ecd, 0x574ef807,
            0x62fd4870, 0x52ccfe44, 0x14772b14, 0x4dedf371, 0x260acd7c, 0x1f51dc58, 0x75125532,
            0x686a4d7b, 0x54bac179, 0x31947706,
        ],
        [
            0x29799d3b, 0x6e01ae90, 0x203a7a64, 0x4f7e25be, 0x72503f77, 0x45bd3b69, 0x769bd6b4,
            0x5a867f08, 0x4fdba082, 0x251c4318, 0x28f06201, 0x6788c43a, 0x4c6d6a99, 0x357784a8,
            0x2abaf051, 0x770f7de6, 0x1794b784, 0x4796c57a, 0x724b7a10, 0x449989a7, 0x64935cf1,
            0x59e14aac, 0x0e620bb8, 0x3af5a33b,
        ],
        [
            0x4465cc0e, 0x019df68f, 0x4af8d068, 0x08784f82, 0x0cefdeae, 0x6337a467, 0x32fa7a16,
            0x486f62d6, 0x386a7480, 0x20f17c4a, 0x54e50da8, 0x2012cf03, 0x5fe52950, 0x09afb6cd,
            0x2523044e, 0x5c54d0ef, 0x71c01f3c, 0x60b2c4fb, 0x4050b379, 0x5e6a70a5, 0x418543f5,
            0x71debe56, 0x1aad2994, 0x3368a483,
        ],
        [
            0x07a86f3a, 0x5ea43ff1, 0x2443780e, 0x4ce444f7, 0x146f9882, 0x3132b089, 0x197ea856,
            0x667030c3, 0x2317d5dc, 0x0c2c48a7, 0x56b2df66, 0x67bd81e9, 0x4fcdfb19, 0x4baaef32,
            0x0328d30a, 0x6235760d, 0x12432912, 0x0a49e258, 0x030e1b70, 0x48caeb03, 0x49e4d9e9,
            0x1051b5c6, 0x6a36dbbe, 0x4cff27a5,
        ],
    ];

    const FINAL: [[u32; 24]; 4] = [
        [
            0x032959ad, 0x2b18af6a, 0x55d3dc8c, 0x43bd26c8, 0x0c41595f, 0x7048d2e2, 0x00db8983,
            0x2af563d7, 0x6e84758f, 0x611d64e1, 0x1f9977e2, 0x64163a0a, 0x5c5fc27b, 0x02e22561,
            0x3a2d75db, 0x1ba7b71a, 0x34343f64, 0x7406b35d, 0x19df8299, 0x6ff4480a, 0x514a81c8,
            0x57ab52ce, 0x6ad69f52, 0x3e0c0e0d,
        ],
        [
            0x48126114, 0x2a9d62cc, 0x17441f23, 0x485762bb, 0x2f218674, 0x06fdc64a, 0x0861b7f2,
            0x3b36eee6, 0x70a11040, 0x04b31737, 0x3722a872, 0x2a351c63, 0x623560dc, 0x62584ab2,
            0x382c7c04, 0x3bf9edc7, 0x0e38fe51, 0x376f3b10, 0x5381e178, 0x3afc61c7, 0x5c1bcb4d,
            0x6643ce1f, 0x2d0af1c1, 0x08f583cc,
        ],
        [
            0x5d6ff60f, 0x6324c1e5, 0x74412fb7, 0x70c0192e, 0x0b72f141, 0x4067a111, 0x57388c4f,
            0x351009ec, 0x0974c159, 0x539a58b3, 0x038c0cff, 0x476c0392, 0x3f7bc15f, 0x4491dd2c,
            0x4d1fef55, 0x04936ae3, 0x58214dd4, 0x683c6aad, 0x1b42f16b, 0x6dc79135, 0x2d4e71ec,
            0x3e2946ea, 0x59dce8db, 0x6cee892a,
        ],
        [
            0x47f07350, 0x7106ce93, 0x3bd4a7a9, 0x2bfe636a, 0x430011e9, 0x001cd66a, 0x307faf5b,
            0x0d9ef3fe, 0x6d40043a, 0x2e8f470c, 0x1b6865e8, 0x0c0e6c01, 0x4d41981f, 0x423b9d3d,
            0x410408cc, 0x263f0884, 0x5311bbd0, 0x4dae58d8, 0x30401cea, 0x09afa575, 0x4b3d5b42,
            0x63ac0b37, 0x5fe5bb14, 0x5244e9d4,
        ],
    ];

    const INTERNAL: [u32; 21] = [
        0x1da78ec2, 0x730b0924, 0x3eb56cf3, 0x5bd93073, 0x37204c97, 0x51642d89, 0x66e943e8,
        0x1a3e72de, 0x70beb1e9, 0x30ff3b3f, 0x4240d1c4, 0x12647b8d, 0x65d86965, 0x49ef4d7c,
        0x47785697, 0x46b3969f, 0x5c7b7a0e, 0x7078fc60, 0x4f22d482, 0x482a9aee, 0x6beb839d,
    ];

    /// Canonical residues modulo `P` of Plonky3's internal diagonal `V`.
    const DIAG: [u32; 24] = [
        0x77ffffff, 0x00000001, 0x00000002, 0x3c000001, 0x00000003, 0x00000004, 0x3c000000,
        0x77fffffe, 0x77fffffd, 0x77880001, 0x5a000001, 0x69000001, 0x70800001, 0x77100001,
        0x77c40001, 0x77fffff2, 0x00780000, 0x1e000000, 0x0f000000, 0x07800000, 0x03c00000,
        0x01e00000, 0x00f00000, 0x0000000f,
    ];

    #[inline(always)]
    fn sbox(x: u64) -> u64 {
        let x2 = x.wrapping_mul(x) % P64;
        let x3 = x2.wrapping_mul(x) % P64;
        let x6 = x3.wrapping_mul(x3) % P64;
        x6.wrapping_mul(x) % P64
    }

    /// Apply the 4x4 block `[2 3 1 1; 1 2 3 1; 1 1 2 3; 3 1 1 2]` to four
    /// lanes and store them at `s[k..k+4]`.
    #[inline(always)]
    fn block4_inline(s: &mut [u64; WIDTH], k: usize, a: u64, b: u64, c: u64, d: u64) {
        let t01 = a.wrapping_add(b);
        let t23 = c.wrapping_add(d);
        let t0123 = t01.wrapping_add(t23);
        let t01123 = t0123.wrapping_add(b);
        let t01233 = t0123.wrapping_add(d);
        s[k] = t01123.wrapping_add(t01);
        s[k.wrapping_add(1)] = t01123.wrapping_add(c << 1u32);
        s[k.wrapping_add(2)] = t01233.wrapping_add(t23);
        s[k.wrapping_add(3)] = t01233.wrapping_add(a << 1u32);
    }

    #[inline(never)]
    fn block4_0(s: &mut [u64; WIDTH], a: u64, b: u64, c: u64, d: u64) {
        block4_inline(s, 0, a, b, c, d);
    }

    #[inline(never)]
    fn block4_4(s: &mut [u64; WIDTH], a: u64, b: u64, c: u64, d: u64) {
        block4_inline(s, 4, a, b, c, d);
    }

    #[inline(never)]
    fn block4_8(s: &mut [u64; WIDTH], a: u64, b: u64, c: u64, d: u64) {
        block4_inline(s, 8, a, b, c, d);
    }

    #[inline(never)]
    fn block4_12(s: &mut [u64; WIDTH], a: u64, b: u64, c: u64, d: u64) {
        block4_inline(s, 12, a, b, c, d);
    }

    #[inline(never)]
    fn block4_16(s: &mut [u64; WIDTH], a: u64, b: u64, c: u64, d: u64) {
        block4_inline(s, 16, a, b, c, d);
    }

    #[inline(never)]
    fn block4_20(s: &mut [u64; WIDTH], a: u64, b: u64, c: u64, d: u64) {
        block4_inline(s, 20, a, b, c, d);
    }

    #[inline(always)]
    fn mix_col(s: &mut [u64; WIDTH], c: usize) {
        let x0 = s[c];
        let x1 = s[c.wrapping_add(4)];
        let x2 = s[c.wrapping_add(8)];
        let x3 = s[c.wrapping_add(12)];
        let x4 = s[c.wrapping_add(16)];
        let x5 = s[c.wrapping_add(20)];
        let sum = x0
            .wrapping_add(x1)
            .wrapping_add(x2)
            .wrapping_add(x3)
            .wrapping_add(x4)
            .wrapping_add(x5);
        s[c] = x0.wrapping_add(sum);
        s[c.wrapping_add(4)] = x1.wrapping_add(sum);
        s[c.wrapping_add(8)] = x2.wrapping_add(sum);
        s[c.wrapping_add(12)] = x3.wrapping_add(sum);
        s[c.wrapping_add(16)] = x4.wrapping_add(sum);
        s[c.wrapping_add(20)] = x5.wrapping_add(sum);
    }

    #[inline(never)]
    fn mix_all_cols(s: &mut [u64; WIDTH]) {
        mix_col(s, 0);
        mix_col(s, 1);
        mix_col(s, 2);
        mix_col(s, 3);
    }

    #[inline(always)]
    fn full_sbox_blocks(s: &mut [u64; WIDTH], rc: &[u32; WIDTH]) {
        let a = sbox(s[0].wrapping_add(rc[0] as u64) % P64);
        let b = sbox(s[1].wrapping_add(rc[1] as u64) % P64);
        let c = sbox(s[2].wrapping_add(rc[2] as u64) % P64);
        let d = sbox(s[3].wrapping_add(rc[3] as u64) % P64);
        block4_0(s, a, b, c, d);
        let a = sbox(s[4].wrapping_add(rc[4] as u64) % P64);
        let b = sbox(s[5].wrapping_add(rc[5] as u64) % P64);
        let c = sbox(s[6].wrapping_add(rc[6] as u64) % P64);
        let d = sbox(s[7].wrapping_add(rc[7] as u64) % P64);
        block4_4(s, a, b, c, d);
        let a = sbox(s[8].wrapping_add(rc[8] as u64) % P64);
        let b = sbox(s[9].wrapping_add(rc[9] as u64) % P64);
        let c = sbox(s[10].wrapping_add(rc[10] as u64) % P64);
        let d = sbox(s[11].wrapping_add(rc[11] as u64) % P64);
        block4_8(s, a, b, c, d);
        let a = sbox(s[12].wrapping_add(rc[12] as u64) % P64);
        let b = sbox(s[13].wrapping_add(rc[13] as u64) % P64);
        let c = sbox(s[14].wrapping_add(rc[14] as u64) % P64);
        let d = sbox(s[15].wrapping_add(rc[15] as u64) % P64);
        block4_12(s, a, b, c, d);
        let a = sbox(s[16].wrapping_add(rc[16] as u64) % P64);
        let b = sbox(s[17].wrapping_add(rc[17] as u64) % P64);
        let c = sbox(s[18].wrapping_add(rc[18] as u64) % P64);
        let d = sbox(s[19].wrapping_add(rc[19] as u64) % P64);
        block4_16(s, a, b, c, d);
        let a = sbox(s[20].wrapping_add(rc[20] as u64) % P64);
        let b = sbox(s[21].wrapping_add(rc[21] as u64) % P64);
        let c = sbox(s[22].wrapping_add(rc[22] as u64) % P64);
        let d = sbox(s[23].wrapping_add(rc[23] as u64) % P64);
        block4_20(s, a, b, c, d);
    }

    /// Initial 4x4 blocks reading directly from `state`.
    #[inline(never)]
    fn init_blocks(state: &[BabyBear; WIDTH], s: &mut [u64; WIDTH]) {
        block4_inline(
            s,
            0,
            state[0].get() as u64,
            state[1].get() as u64,
            state[2].get() as u64,
            state[3].get() as u64,
        );
        block4_inline(
            s,
            4,
            state[4].get() as u64,
            state[5].get() as u64,
            state[6].get() as u64,
            state[7].get() as u64,
        );
        block4_inline(
            s,
            8,
            state[8].get() as u64,
            state[9].get() as u64,
            state[10].get() as u64,
            state[11].get() as u64,
        );
        block4_inline(
            s,
            12,
            state[12].get() as u64,
            state[13].get() as u64,
            state[14].get() as u64,
            state[15].get() as u64,
        );
        block4_inline(
            s,
            16,
            state[16].get() as u64,
            state[17].get() as u64,
            state[18].get() as u64,
            state[19].get() as u64,
        );
        block4_inline(
            s,
            20,
            state[20].get() as u64,
            state[21].get() as u64,
            state[22].get() as u64,
            state[23].get() as u64,
        );
    }

    #[inline(never)]
    fn col_to_partial_1(s: &mut [u64; WIDTH]) -> u64 {
        let x0 = s[1];
        let x1 = s[5];
        let x2 = s[9];
        let x3 = s[13];
        let x4 = s[17];
        let x5 = s[21];
        let sum = x0
            .wrapping_add(x1)
            .wrapping_add(x2)
            .wrapping_add(x3)
            .wrapping_add(x4)
            .wrapping_add(x5);
        let v0 = x0.wrapping_add(sum) % P64;
        let v1 = x1.wrapping_add(sum) % P64;
        let v2 = x2.wrapping_add(sum) % P64;
        let v3 = x3.wrapping_add(sum) % P64;
        let v4 = x4.wrapping_add(sum) % P64;
        let v5 = x5.wrapping_add(sum) % P64;
        s[1] = v0;
        s[5] = v1;
        s[9] = v2;
        s[13] = v3;
        s[17] = v4;
        s[21] = v5;
        v0.wrapping_add(v1)
            .wrapping_add(v2)
            .wrapping_add(v3)
            .wrapping_add(v4)
            .wrapping_add(v5)
    }

    #[inline(never)]
    fn col_to_partial_2(s: &mut [u64; WIDTH]) -> u64 {
        let x0 = s[2];
        let x1 = s[6];
        let x2 = s[10];
        let x3 = s[14];
        let x4 = s[18];
        let x5 = s[22];
        let sum = x0
            .wrapping_add(x1)
            .wrapping_add(x2)
            .wrapping_add(x3)
            .wrapping_add(x4)
            .wrapping_add(x5);
        let v0 = x0.wrapping_add(sum) % P64;
        let v1 = x1.wrapping_add(sum) % P64;
        let v2 = x2.wrapping_add(sum) % P64;
        let v3 = x3.wrapping_add(sum) % P64;
        let v4 = x4.wrapping_add(sum) % P64;
        let v5 = x5.wrapping_add(sum) % P64;
        s[2] = v0;
        s[6] = v1;
        s[10] = v2;
        s[14] = v3;
        s[18] = v4;
        s[22] = v5;
        v0.wrapping_add(v1)
            .wrapping_add(v2)
            .wrapping_add(v3)
            .wrapping_add(v4)
            .wrapping_add(v5)
    }

    #[inline(never)]
    fn col_to_partial_3(s: &mut [u64; WIDTH]) -> u64 {
        let x0 = s[3];
        let x1 = s[7];
        let x2 = s[11];
        let x3 = s[15];
        let x4 = s[19];
        let x5 = s[23];
        let sum = x0
            .wrapping_add(x1)
            .wrapping_add(x2)
            .wrapping_add(x3)
            .wrapping_add(x4)
            .wrapping_add(x5);
        let v0 = x0.wrapping_add(sum) % P64;
        let v1 = x1.wrapping_add(sum) % P64;
        let v2 = x2.wrapping_add(sum) % P64;
        let v3 = x3.wrapping_add(sum) % P64;
        let v4 = x4.wrapping_add(sum) % P64;
        let v5 = x5.wrapping_add(sum) % P64;
        s[3] = v0;
        s[7] = v1;
        s[11] = v2;
        s[15] = v3;
        s[19] = v4;
        s[23] = v5;
        v0.wrapping_add(v1)
            .wrapping_add(v2)
            .wrapping_add(v3)
            .wrapping_add(v4)
            .wrapping_add(v5)
    }

    /// Mix columns after `INITIAL[3]`, reduce lanes `1..WIDTH` below `P`, and
    /// return `(s0_unreduced, sum(s[1..WIDTH]))`.
    #[inline(never)]
    fn cols_to_partial(s: &mut [u64; WIDTH]) -> (u64, u64) {
        let x0 = s[0];
        let x1 = s[4];
        let x2 = s[8];
        let x3 = s[12];
        let x4 = s[16];
        let x5 = s[20];
        let sum0 = x0
            .wrapping_add(x1)
            .wrapping_add(x2)
            .wrapping_add(x3)
            .wrapping_add(x4)
            .wrapping_add(x5);
        let s0 = x0.wrapping_add(sum0);
        let v1 = x1.wrapping_add(sum0) % P64;
        let v2 = x2.wrapping_add(sum0) % P64;
        let v3 = x3.wrapping_add(sum0) % P64;
        let v4 = x4.wrapping_add(sum0) % P64;
        let v5 = x5.wrapping_add(sum0) % P64;
        s[4] = v1;
        s[8] = v2;
        s[12] = v3;
        s[16] = v4;
        s[20] = v5;
        let rest0 = v1
            .wrapping_add(v2)
            .wrapping_add(v3)
            .wrapping_add(v4)
            .wrapping_add(v5);
        let rest = rest0
            .wrapping_add(col_to_partial_1(s))
            .wrapping_add(col_to_partial_2(s))
            .wrapping_add(col_to_partial_3(s));
        (s0, rest)
    }

    #[inline(always)]
    fn partial_lane(s: &mut [u64; WIDTH], i: usize, sum: u64, rest: u64) -> u64 {
        let v = sum.wrapping_add(s[i].wrapping_mul(DIAG[i] as u64)) % P64;
        s[i] = v;
        rest.wrapping_add(v)
    }

    #[inline(never)]
    fn partial_lanes_lo(s: &mut [u64; WIDTH], sum: u64) -> u64 {
        let mut acc = 0u64;
        acc = partial_lane(s, 1, sum, acc);
        acc = partial_lane(s, 2, sum, acc);
        acc = partial_lane(s, 3, sum, acc);
        acc = partial_lane(s, 4, sum, acc);
        acc = partial_lane(s, 5, sum, acc);
        acc = partial_lane(s, 6, sum, acc);
        acc = partial_lane(s, 7, sum, acc);
        acc = partial_lane(s, 8, sum, acc);
        acc
    }

    #[inline(never)]
    fn partial_lanes_mid(s: &mut [u64; WIDTH], sum: u64) -> u64 {
        let mut acc = 0u64;
        acc = partial_lane(s, 9, sum, acc);
        acc = partial_lane(s, 10, sum, acc);
        acc = partial_lane(s, 11, sum, acc);
        acc = partial_lane(s, 12, sum, acc);
        acc = partial_lane(s, 13, sum, acc);
        acc = partial_lane(s, 14, sum, acc);
        acc = partial_lane(s, 15, sum, acc);
        acc = partial_lane(s, 16, sum, acc);
        acc
    }

    #[inline(never)]
    fn partial_lanes_hi(s: &mut [u64; WIDTH], sum: u64) -> u64 {
        let mut acc = 0u64;
        acc = partial_lane(s, 17, sum, acc);
        acc = partial_lane(s, 18, sum, acc);
        acc = partial_lane(s, 19, sum, acc);
        acc = partial_lane(s, 20, sum, acc);
        acc = partial_lane(s, 21, sum, acc);
        acc = partial_lane(s, 22, sum, acc);
        acc = partial_lane(s, 23, sum, acc);
        acc
    }

    /// One partial round delegating the 23 lanes to three zero-spill leaf helpers.
    #[inline(always)]
    fn partial_step(s: &mut [u64; WIDTH], s0: u64, rest: u64, rc: u32) -> (u64, u64) {
        let x0 = sbox(s0.wrapping_add(rc as u64) % P64);
        let sum = rest.wrapping_add(x0);
        let next_s0 = rest.wrapping_add(P64).wrapping_sub(x0);
        let next_rest = partial_lanes_lo(s, sum)
            .wrapping_add(partial_lanes_mid(s, sum))
            .wrapping_add(partial_lanes_hi(s, sum));
        (next_s0, next_rest)
    }

    #[inline(always)]
    fn last_partial_sbox(s: &[u64; WIDTH], i: usize, sum: u64) -> u64 {
        sbox(
            sum.wrapping_add(s[i].wrapping_mul(DIAG[i] as u64))
                .wrapping_add(FINAL[0][i] as u64)
                % P64,
        )
    }

    /// Last partial round fused directly into `FINAL[0]` S-box + 4x4 blocks.
    #[inline(never)]
    fn last_partial_and_final0_blocks(s: &mut [u64; WIDTH], s0: u64, rest: u64) {
        let x0 = sbox(s0.wrapping_add(INTERNAL[20] as u64) % P64);
        let sum = rest.wrapping_add(x0);
        let v0 = rest.wrapping_add(P64).wrapping_sub(x0);
        let a = sbox(v0.wrapping_add(FINAL[0][0] as u64) % P64);
        let b = last_partial_sbox(s, 1, sum);
        let c = last_partial_sbox(s, 2, sum);
        let d = last_partial_sbox(s, 3, sum);
        block4_0(s, a, b, c, d);
        let a = last_partial_sbox(s, 4, sum);
        let b = last_partial_sbox(s, 5, sum);
        let c = last_partial_sbox(s, 6, sum);
        let d = last_partial_sbox(s, 7, sum);
        block4_4(s, a, b, c, d);
        let a = last_partial_sbox(s, 8, sum);
        let b = last_partial_sbox(s, 9, sum);
        let c = last_partial_sbox(s, 10, sum);
        let d = last_partial_sbox(s, 11, sum);
        block4_8(s, a, b, c, d);
        let a = last_partial_sbox(s, 12, sum);
        let b = last_partial_sbox(s, 13, sum);
        let c = last_partial_sbox(s, 14, sum);
        let d = last_partial_sbox(s, 15, sum);
        block4_12(s, a, b, c, d);
        let a = last_partial_sbox(s, 16, sum);
        let b = last_partial_sbox(s, 17, sum);
        let c = last_partial_sbox(s, 18, sum);
        let d = last_partial_sbox(s, 19, sum);
        block4_16(s, a, b, c, d);
        let a = last_partial_sbox(s, 20, sum);
        let b = last_partial_sbox(s, 21, sum);
        let c = last_partial_sbox(s, 22, sum);
        let d = last_partial_sbox(s, 23, sum);
        block4_20(s, a, b, c, d);
    }

    /// Mix final columns and write canonical elements directly to `state`.
    #[inline(never)]
    fn cols_to_state(s: &[u64; WIDTH], state: &mut [BabyBear; WIDTH]) {
        let mut c = 0usize;
        while c < 4 {
            let x0 = s[c];
            let x1 = s[c.wrapping_add(4)];
            let x2 = s[c.wrapping_add(8)];
            let x3 = s[c.wrapping_add(12)];
            let x4 = s[c.wrapping_add(16)];
            let x5 = s[c.wrapping_add(20)];
            let sum = x0
                .wrapping_add(x1)
                .wrapping_add(x2)
                .wrapping_add(x3)
                .wrapping_add(x4)
                .wrapping_add(x5);
            state[c] = BabyBear::reduce(x0.wrapping_add(sum));
            state[c.wrapping_add(4)] = BabyBear::reduce(x1.wrapping_add(sum));
            state[c.wrapping_add(8)] = BabyBear::reduce(x2.wrapping_add(sum));
            state[c.wrapping_add(12)] = BabyBear::reduce(x3.wrapping_add(sum));
            state[c.wrapping_add(16)] = BabyBear::reduce(x4.wrapping_add(sum));
            state[c.wrapping_add(20)] = BabyBear::reduce(x5.wrapping_add(sum));
            c = c.wrapping_add(1);
        }
    }

    /// Core permutation on the 24 `u64` lanes.
    #[inline(never)]
    fn permute_lanes(s: &mut [u64; WIDTH]) {
        mix_all_cols(s);
        full_sbox_blocks(s, &INITIAL[0]);
        mix_all_cols(s);
        full_sbox_blocks(s, &INITIAL[1]);
        mix_all_cols(s);
        full_sbox_blocks(s, &INITIAL[2]);
        mix_all_cols(s);
        full_sbox_blocks(s, &INITIAL[3]);
        let (mut s0, mut rest) = cols_to_partial(s);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[0]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[1]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[2]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[3]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[4]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[5]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[6]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[7]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[8]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[9]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[10]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[11]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[12]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[13]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[14]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[15]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[16]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[17]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[18]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[19]);
        last_partial_and_final0_blocks(s, s0, rest);
        mix_all_cols(s);
        full_sbox_blocks(s, &FINAL[1]);
        mix_all_cols(s);
        full_sbox_blocks(s, &FINAL[2]);
        mix_all_cols(s);
        full_sbox_blocks(s, &FINAL[3]);
    }

    /// The width-24 permutation.
    #[inline(never)]
    pub fn permute(state: &mut [BabyBear; WIDTH]) {
        let mut s = [0u64; WIDTH];
        init_blocks(state, &mut s);
        permute_lanes(&mut s);
        cols_to_state(&s, state);
    }

    fn digest(st: &[BabyBear; WIDTH]) -> Digest {
        [st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7]]
    }

    /// Two-to-one compression: `permute(left || right || 0 || .. || domain)[..8]`.
    ///
    /// Equals Plonky3 0.8.0's `TruncatedPermutation::<_, 2, 8, 24>` when
    /// `domain` is `BabyBear::ZERO`, and differs for non-zero `domain` because
    /// `domain` is placed in lane 23.
    ///
    /// # Domain separation
    ///
    /// `compress` places `left` in lanes `0..8`, `right` in lanes `8..16`,
    /// zeros in lanes `16..23`, and `domain` in lane 23, whereas [`hash`]
    /// places the first block in lanes `0..16`, its domain in lane 16,
    /// `input.len() mod P` in lane 17, and zeros in lanes `18..24`. For any
    /// non-empty single-block input (`1 <= input.len() <= 16`), lane 17 is
    /// non-zero in [`hash`] and zero in `compress`, so their layouts never
    /// overlap. The only single-block overlap is the all-zero state where
    /// `hash(BabyBear::ZERO, &[])` equals
    /// `compress(BabyBear::ZERO, &[BabyBear::ZERO; 8], &[BabyBear::ZERO; 8])`;
    /// passing a non-zero `domain` to either function eliminates that overlap,
    /// or use [`merkle`] which fixes a non-zero node domain in lane 23.
    #[must_use = "computed compression digest is unused"]
    pub fn compress(domain: BabyBear, left: &Digest, right: &Digest) -> Digest {
        let mut st = [BabyBear::ZERO; WIDTH];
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

    /// Sponge hash. This sponge layout is this crate's own (placing `domain`
    /// and `input.len() mod P` in the capacity) and is not Plonky3's
    /// `PaddingFreeSponge`.
    ///
    /// # Domain separation
    ///
    /// Places `domain` in lane 16 (`RATE`), `input.len() mod P` in lane 17,
    /// and zeros in lanes `18..24` before absorbing 16-element blocks into
    /// lanes `0..16`. Non-empty single-block inputs (`1 <= input.len() <= 16`)
    /// never overlap [`compress`] because lane 17 is non-zero; the only
    /// single-block overlap is `hash(BabyBear::ZERO, &[])` matching
    /// `compress(BabyBear::ZERO, &[BabyBear::ZERO; 8], &[BabyBear::ZERO; 8])`,
    /// and passing a non-zero domain to either function (or using [`merkle`])
    /// eliminates that overlap.
    #[must_use = "computed hash digest is unused"]
    pub fn hash(domain: BabyBear, input: &[BabyBear]) -> Digest {
        let mut st = [BabyBear::ZERO; WIDTH];
        st[RATE] = domain;
        st[RATE + 1] = BabyBear::reduce(input.len() as u64);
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

    /// Domain-separated Merkle tree operations over width-24 `BabyBear` Poseidon2.
    ///
    /// [`merkle::node`] places [`merkle::NODE_DOMAIN`] (`2 != 0`) in lane 23, whereas every
    /// single-block [`merkle::leaf`] hash (including empty inputs) leaves lane 23 equal
    /// to zero. [`merkle::verify_path`] additionally enforces `path.len() == depth` and
    /// `index < 2^depth`.
    pub mod merkle {
        use super::{compress, hash, BabyBear, Digest, DIGEST};

        /// Standard non-zero leaf domain constant, distinct from [`NODE_DOMAIN`].
        pub const LEAF_DOMAIN: BabyBear = BabyBear::ONE;
        /// Fixed non-zero internal-node domain placed in lane 23 by [`node`].
        pub const NODE_DOMAIN: BabyBear = BabyBear::reduce(2);

        /// Hash a leaf slice with `domain` (for example [`LEAF_DOMAIN`]).
        ///
        /// This sponge layout is this crate's own (placing `domain` and
        /// `input.len() mod P` in the capacity) and is not Plonky3's
        /// `PaddingFreeSponge`.
        pub fn leaf(domain: BabyBear, input: &[BabyBear]) -> Digest {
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
}
