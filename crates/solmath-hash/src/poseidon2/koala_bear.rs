//! Poseidon2 over KoalaBear at widths 16 and 24 (`x^3`).
//!
//! Constants and matrices match Plonky3 0.8.0 (`default_koalabear_poseidon2_16`
//! and `default_koalabear_poseidon2_24`).

pub use w16::permute as permute_16;
pub use w24::permute as permute_24;

/// Poseidon2 over KoalaBear at width 16: 8 full rounds, 20 partial rounds, `x^3`.
///
/// Matches Plonky3's `default_koalabear_poseidon2_16`.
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
    use solmath_fields::koala_bear::lanes::P64;
    use solmath_fields::koala_bear::KoalaBear;

    /// Permutation state width in `KoalaBear` elements.
    pub const WIDTH: usize = 16;
    /// Sponge rate in field elements.
    pub const RATE: usize = 8;
    /// Digest length in field elements.
    pub const DIGEST: usize = 8;
    /// Eight-element `KoalaBear` width-16 Poseidon2 digest.
    pub type Digest = [KoalaBear; DIGEST];

    const INITIAL: [[u32; 16]; 4] = [
        [
            0x7ee56a48, 0x11367045, 0x12e41941, 0x7ebbc12b, 0x1970b7d5, 0x662b60e8, 0x3e4990c6,
            0x679f91f5, 0x350813bb, 0x00874ad4, 0x28a0081a, 0x18fa5872, 0x5f25b071, 0x5e5d5998,
            0x5e6fd3e7, 0x5b2e2660,
        ],
        [
            0x6f1837bf, 0x3fe6182b, 0x1edd7ac5, 0x57470d00, 0x43d486d5, 0x1982c70f, 0x0ea53af9,
            0x61d6165b, 0x51639c00, 0x2dec352c, 0x2950e531, 0x2d2cb947, 0x08256cef, 0x1a0109f6,
            0x1f51faf3, 0x5cef1c62,
        ],
        [
            0x3d65e50e, 0x33d91626, 0x133d5a1e, 0x0ff49b0d, 0x38900cd1, 0x2c22cc3f, 0x28852bb2,
            0x06c65a02, 0x7b2cf7bc, 0x68016e1a, 0x15e16bc0, 0x5248149a, 0x6dd212a0, 0x18d6830a,
            0x5001be82, 0x64dac34e,
        ],
        [
            0x5902b287, 0x426583a0, 0x0c921632, 0x3fe028a5, 0x245f8e49, 0x43bb297e, 0x7873dbd9,
            0x3cc987df, 0x286bb4ce, 0x640a8dcd, 0x512a8e36, 0x03a4cf55, 0x481837a2, 0x03d6da84,
            0x73726ac7, 0x760e7fdf,
        ],
    ];

    const FINAL: [[u32; 16]; 4] = [
        [
            0x43e7dc24, 0x259a5d61, 0x27e85a3b, 0x1b9133fa, 0x343e5628, 0x485cd4c2, 0x16e269f5,
            0x165b60c6, 0x25f683d9, 0x124f81f9, 0x174331f9, 0x77344dc5, 0x5a821dba, 0x5fc4177f,
            0x54153bf5, 0x5e3f1194,
        ],
        [
            0x3bdbf191, 0x088c84a3, 0x68256c9b, 0x3c90bbc6, 0x6846166a, 0x03f4238d, 0x463335fb,
            0x5e3d3551, 0x6e59ae6f, 0x32d06cc0, 0x596293f3, 0x6c87edb2, 0x08fc60b5, 0x34bcca80,
            0x24f007f3, 0x62731c6f,
        ],
        [
            0x1e1db6c6, 0x0ca409bb, 0x585c1e78, 0x56e94edc, 0x16d22734, 0x18e11467, 0x7b2c3730,
            0x770075e4, 0x35d1b18c, 0x22be3db5, 0x4fb1fbb7, 0x477cb3ed, 0x7d5311c6, 0x5b62ae7d,
            0x559c5fa8, 0x77f15048,
        ],
        [
            0x3211570b, 0x490fef6a, 0x77ec311f, 0x2247171b, 0x4e0ac711, 0x2edf69c9, 0x3b5a8850,
            0x65809421, 0x5619b4aa, 0x362019a7, 0x6bf9d4ed, 0x5b413dff, 0x617e181e, 0x5e7ab57b,
            0x33ad7833, 0x3466c7ca,
        ],
    ];

    const INTERNAL: [u32; 20] = [
        0x54dfeb5d, 0x7d40afd6, 0x722cb316, 0x106a4573, 0x45a7ccdb, 0x44061375, 0x154077a5,
        0x45744faa, 0x4eb5e5ee, 0x3794e83f, 0x47c7093c, 0x5694903c, 0x69cb6299, 0x373df84c,
        0x46a0df58, 0x46b8758a, 0x3241ebcb, 0x0b09d233, 0x1af42357, 0x1e66cec2,
    ];

    /// Canonical residues modulo `P` of Plonky3's internal diagonal `V`.
    const DIAG: [u32; 16] = [
        0x7effffff, 0x00000001, 0x00000002, 0x3f800001, 0x00000003, 0x00000004, 0x3f800000,
        0x7efffffe, 0x7efffffd, 0x7e810001, 0x6f200001, 0x7effff82, 0x007f0000, 0x0fe00000,
        0x07f00000, 0x0000007f,
    ];

    #[inline(always)]
    fn sbox(x: u64) -> u64 {
        let x2 = x.wrapping_mul(x) % P64;
        x2.wrapping_mul(x) % P64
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
    fn init_blocks(state: &[KoalaBear; WIDTH], s: &mut [u64; WIDTH]) {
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
        let x0 = sbox(s0.wrapping_add(INTERNAL[19] as u64) % P64);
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
    fn cols_to_state(s: &[u64; WIDTH], state: &mut [KoalaBear; WIDTH]) {
        let mut c = 0usize;
        while c < 4 {
            let x0 = s[c];
            let x1 = s[c.wrapping_add(4)];
            let x2 = s[c.wrapping_add(8)];
            let x3 = s[c.wrapping_add(12)];
            let sum = x0.wrapping_add(x1).wrapping_add(x2).wrapping_add(x3);
            state[c] = KoalaBear::reduce(x0.wrapping_add(sum));
            state[c.wrapping_add(4)] = KoalaBear::reduce(x1.wrapping_add(sum));
            state[c.wrapping_add(8)] = KoalaBear::reduce(x2.wrapping_add(sum));
            state[c.wrapping_add(12)] = KoalaBear::reduce(x3.wrapping_add(sum));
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
        while r < 19 {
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
    pub fn permute(state: &mut [KoalaBear; WIDTH]) {
        let mut s = [0u64; WIDTH];
        init_blocks(state, &mut s);
        permute_lanes(&mut s);
        cols_to_state(&s, state);
    }

    fn digest(st: &[KoalaBear; WIDTH]) -> Digest {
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
        let mut st = [KoalaBear::ZERO; WIDTH];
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
    pub fn hash(domain: KoalaBear, input: &[KoalaBear]) -> Digest {
        let mut st = [KoalaBear::ZERO; WIDTH];
        st[RATE] = domain;
        st[RATE + 1] = KoalaBear::reduce(input.len() as u64);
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

    /// Merkle tree operations over width-16 `KoalaBear` Poseidon2, keeping
    /// Plonky3's exact width-16 compression (`permute(left || right)[..8]`).
    ///
    /// Width 16 has no capacity lane for an internal-node domain tag, so every
    /// [`merkle::leaf`] digest (for inputs of any length) equals
    /// [`merkle::node`] on the state halves right before the final permutation.
    /// The depth check (`path.len() == depth` and `index < 2^depth`) in
    /// [`merkle::verify_path`] is the separation between leaves and internal nodes:
    /// always verify with a depth fixed by the program.
    pub mod merkle {
        use super::{compress, hash, Digest, KoalaBear, DIGEST};

        /// Hash a leaf slice with `domain`.
        ///
        /// This sponge layout is this crate's own (placing `domain` and
        /// `input.len() mod P` in the capacity) and is not Plonky3's
        /// `PaddingFreeSponge`.
        pub fn leaf(domain: KoalaBear, input: &[KoalaBear]) -> Digest {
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

/// Poseidon2 over KoalaBear at width 24: 8 full rounds, 23 partial rounds, `x^3`.
///
/// Matches Plonky3's `default_koalabear_poseidon2_24`.
pub mod w24 {
    use solmath_fields::koala_bear::lanes::P64;
    use solmath_fields::koala_bear::KoalaBear;

    /// Permutation state width in `KoalaBear` elements.
    pub const WIDTH: usize = 24;
    /// Sponge rate in field elements.
    pub const RATE: usize = 16;
    /// Digest length in field elements.
    pub const DIGEST: usize = 8;
    /// Eight-element `KoalaBear` width-24 Poseidon2 digest.
    pub type Digest = [KoalaBear; DIGEST];

    const INITIAL: [[u32; 24]; 4] = [
        [
            0x1d0939dc, 0x6d050f8d, 0x628058ad, 0x2681385d, 0x3e3c62be, 0x032cfad8, 0x5a91ba3c,
            0x015a56e6, 0x696b889c, 0x0dbcd780, 0x5881b5c9, 0x2a076f2e, 0x55393055, 0x6513a085,
            0x547ac78f, 0x4281c5b8, 0x3e7a3f6c, 0x34562c19, 0x2c04e679, 0x0ed78234, 0x5f7a1aa9,
            0x0177640e, 0x0ea4f8d1, 0x15be7692,
        ],
        [
            0x6eafdd62, 0x71a572c6, 0x72416f0a, 0x31ce1ad3, 0x2136a0cf, 0x1507c0eb, 0x1eb6e07a,
            0x3a0ccf7b, 0x38e4bf31, 0x44128286, 0x6b05e976, 0x244a9b92, 0x6e4b32a8, 0x78ee2496,
            0x4761115b, 0x3d3a7077, 0x75d3c670, 0x396a2475, 0x26dd00b4, 0x7df50f59, 0x0cb922df,
            0x0568b190, 0x5bd3fcd6, 0x1351f58e,
        ],
        [
            0x52191b5f, 0x119171b8, 0x1e8bb727, 0x27d21f26, 0x36146613, 0x1ee817a2, 0x71abe84e,
            0x44b88070, 0x5dc04410, 0x2aeaa2f6, 0x2b7bb311, 0x6906884d, 0x0522e053, 0x0c45a214,
            0x1b016998, 0x479b1052, 0x3acc89be, 0x0776021a, 0x7a34a1f5, 0x70f87911, 0x2caf9d9e,
            0x026aff1b, 0x2c42468e, 0x67726b45,
        ],
        [
            0x09b6f53c, 0x73d76589, 0x5793eeb0, 0x29e720f3, 0x75fc8bdf, 0x4c2fae0e, 0x20b41db3,
            0x7e491510, 0x2cadef18, 0x57fc24d6, 0x4d1ade4a, 0x36bf8e3c, 0x3511b63c, 0x64d8476f,
            0x732ba706, 0x46634978, 0x0521c17c, 0x5ee69212, 0x3559cba9, 0x2b33df89, 0x653538d6,
            0x5fde8344, 0x4091605d, 0x2933bdde,
        ],
    ];

    const FINAL: [[u32; 24]; 4] = [
        [
            0x7d232359, 0x389d82f9, 0x259b2e6c, 0x45a94def, 0x0d497380, 0x5b049135, 0x3c268399,
            0x78feb2f9, 0x300a3eec, 0x505165bb, 0x20300973, 0x2327c081, 0x1a45a2f4, 0x5b32ea2e,
            0x2d5d1a70, 0x053e613e, 0x5433e39f, 0x495529f0, 0x1eaa1aa9, 0x578f572a, 0x698ede71,
            0x5a0f9dba, 0x398a2e96, 0x0c7b2925,
        ],
        [
            0x2e6b9564, 0x026b00de, 0x7644c1e9, 0x5c23d0bd, 0x3470b5ef, 0x6013cf3a, 0x48747288,
            0x13b7a543, 0x3eaebd44, 0x0004e60c, 0x1e8363a2, 0x2343259a, 0x69da0c2a, 0x06e3e4c4,
            0x1095018e, 0x0deea348, 0x1f4c5513, 0x4f9a3a98, 0x3179112b, 0x524abb1f, 0x21615ba2,
            0x23ab4065, 0x1202a1d1, 0x21d25b83,
        ],
        [
            0x6ed17c2f, 0x391e6b09, 0x5e4ed894, 0x6a2f58f2, 0x5d980d70, 0x3fa48c5e, 0x1f6366f7,
            0x63540f5f, 0x6a8235ed, 0x14c12a78, 0x6edde1c9, 0x58ce1c22, 0x718588bb, 0x334313ad,
            0x7478dbc7, 0x647ad52f, 0x39e82049, 0x6fee146a, 0x082c2f24, 0x1f093015, 0x30173c18,
            0x53f70c0d, 0x6028ab0c, 0x2f47a1ee,
        ],
        [
            0x26a6780e, 0x3540bc83, 0x1812b49f, 0x5149c827, 0x631dd925, 0x001f2dea, 0x7dc05194,
            0x3789672e, 0x7cabf72e, 0x242dbe2f, 0x0b07a51d, 0x38653650, 0x50785c4e, 0x60e8a7e0,
            0x07464338, 0x3482d6e1, 0x08a69f1e, 0x3f2aff24, 0x5814c30d, 0x13fecab2, 0x61cb291a,
            0x68c8226f, 0x5c757eea, 0x289b4e1e,
        ],
    ];

    const INTERNAL: [u32; 23] = [
        0x1395d4ca, 0x5dbac049, 0x51fc2727, 0x13407399, 0x39ac6953, 0x45e8726c, 0x75a7311c,
        0x599f82c9, 0x702cf13b, 0x026b8955, 0x44e09bbc, 0x2211207f, 0x5128b4e3, 0x591c41af,
        0x674f5c68, 0x3981d0d3, 0x2d82f898, 0x707cd267, 0x3b4cca45, 0x2ad0dc3c, 0x0cb79b37,
        0x23f2f4e8, 0x3de4e739,
    ];

    /// Canonical residues modulo `P` of Plonky3's internal diagonal `V`.
    const DIAG: [u32; 24] = [
        0x7effffff, 0x00000001, 0x00000002, 0x3f800001, 0x00000003, 0x00000004, 0x3f800000,
        0x7efffffe, 0x7efffffd, 0x7e810001, 0x5f400001, 0x6f200001, 0x77100001, 0x7b080001,
        0x7d040001, 0x7effff82, 0x007f0000, 0x0fe00000, 0x07f00000, 0x03f80000, 0x01fc0000,
        0x00fe0000, 0x003f8000, 0x0000007f,
    ];

    #[inline(always)]
    fn sbox(x: u64) -> u64 {
        let x2 = x.wrapping_mul(x) % P64;
        x2.wrapping_mul(x) % P64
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
    fn init_blocks(state: &[KoalaBear; WIDTH], s: &mut [u64; WIDTH]) {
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
        let x0 = sbox(s0.wrapping_add(INTERNAL[22] as u64) % P64);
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
    fn cols_to_state(s: &[u64; WIDTH], state: &mut [KoalaBear; WIDTH]) {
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
            state[c] = KoalaBear::reduce(x0.wrapping_add(sum));
            state[c.wrapping_add(4)] = KoalaBear::reduce(x1.wrapping_add(sum));
            state[c.wrapping_add(8)] = KoalaBear::reduce(x2.wrapping_add(sum));
            state[c.wrapping_add(12)] = KoalaBear::reduce(x3.wrapping_add(sum));
            state[c.wrapping_add(16)] = KoalaBear::reduce(x4.wrapping_add(sum));
            state[c.wrapping_add(20)] = KoalaBear::reduce(x5.wrapping_add(sum));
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
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[20]);
        (s0, rest) = partial_step(s, s0, rest, INTERNAL[21]);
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
    pub fn permute(state: &mut [KoalaBear; WIDTH]) {
        let mut s = [0u64; WIDTH];
        init_blocks(state, &mut s);
        permute_lanes(&mut s);
        cols_to_state(&s, state);
    }

    fn digest(st: &[KoalaBear; WIDTH]) -> Digest {
        [st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7]]
    }

    /// Two-to-one compression: `permute(left || right || 0 || .. || domain)[..8]`.
    ///
    /// Equals Plonky3 0.8.0's `TruncatedPermutation::<_, 2, 8, 24>` when
    /// `domain` is `KoalaBear::ZERO`, and differs for non-zero `domain` because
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
    /// `hash(KoalaBear::ZERO, &[])` equals
    /// `compress(KoalaBear::ZERO, &[KoalaBear::ZERO; 8], &[KoalaBear::ZERO; 8])`;
    /// passing a non-zero `domain` to either function eliminates that overlap,
    /// or use [`merkle`] which fixes a non-zero node domain in lane 23.
    #[must_use = "computed compression digest is unused"]
    pub fn compress(domain: KoalaBear, left: &Digest, right: &Digest) -> Digest {
        let mut st = [KoalaBear::ZERO; WIDTH];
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
    /// single-block overlap is `hash(KoalaBear::ZERO, &[])` matching
    /// `compress(KoalaBear::ZERO, &[KoalaBear::ZERO; 8], &[KoalaBear::ZERO; 8])`,
    /// and passing a non-zero domain to either function (or using [`merkle`])
    /// eliminates that overlap.
    #[must_use = "computed hash digest is unused"]
    pub fn hash(domain: KoalaBear, input: &[KoalaBear]) -> Digest {
        let mut st = [KoalaBear::ZERO; WIDTH];
        st[RATE] = domain;
        st[RATE + 1] = KoalaBear::reduce(input.len() as u64);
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

    /// Domain-separated Merkle tree operations over width-24 `KoalaBear` Poseidon2.
    ///
    /// [`merkle::node`] places [`merkle::NODE_DOMAIN`] (`2 != 0`) in lane 23, whereas every
    /// single-block [`merkle::leaf`] hash (including empty inputs) leaves lane 23 equal
    /// to zero. [`merkle::verify_path`] additionally enforces `path.len() == depth` and
    /// `index < 2^depth`.
    pub mod merkle {
        use super::{compress, hash, Digest, KoalaBear, DIGEST};

        /// Standard non-zero leaf domain constant, distinct from [`NODE_DOMAIN`].
        pub const LEAF_DOMAIN: KoalaBear = KoalaBear::ONE;
        /// Fixed non-zero internal-node domain placed in lane 23 by [`node`].
        pub const NODE_DOMAIN: KoalaBear = KoalaBear::reduce(2);

        /// Hash a leaf slice with `domain` (for example [`LEAF_DOMAIN`]).
        ///
        /// This sponge layout is this crate's own (placing `domain` and
        /// `input.len() mod P` in the capacity) and is not Plonky3's
        /// `PaddingFreeSponge`.
        pub fn leaf(domain: KoalaBear, input: &[KoalaBear]) -> Digest {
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
