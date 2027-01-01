//! Every Poseidon2 kernel against Plonky3 0.8.0.
#![cfg(all(
    feature = "m31",
    feature = "baby-bear",
    feature = "koala-bear",
    feature = "goldilocks"
))]
use p3_baby_bear::{
    default_babybear_poseidon2_16, default_babybear_poseidon2_24, BabyBear as P3BabyBear,
};
use p3_field::{PrimeCharacteristicRing, PrimeField32, PrimeField64};
use p3_goldilocks::{
    default_goldilocks_poseidon2_12, default_goldilocks_poseidon2_16,
    default_goldilocks_poseidon2_8, Goldilocks as P3Goldilocks,
};
use p3_koala_bear::{
    default_koalabear_poseidon2_16, default_koalabear_poseidon2_24, KoalaBear as P3KoalaBear,
};
use p3_mersenne_31::{default_mersenne31_poseidon2_24, Mersenne31};
use p3_symmetric::{Permutation, PseudoCompressionFunction, TruncatedPermutation};
use solmath_fields::{baby_bear, goldilocks, koala_bear, BabyBear, Goldilocks, KoalaBear, M31, P};
use solmath_hash::poseidon2 as hash_p2;

fn m(x: u32) -> M31 {
    M31::new(x).unwrap()
}
fn bb(x: u32) -> BabyBear {
    BabyBear::new(x).unwrap()
}
fn kb(x: u32) -> KoalaBear {
    KoalaBear::new(x).unwrap()
}
fn gl(x: u64) -> Goldilocks {
    Goldilocks::new(x).unwrap()
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn limb_mod(&mut self, p: u32) -> u32 {
        match self.next() % 8 {
            0 => 0,
            1 => 1,
            2 => p - 1,
            3 => p - 2,
            _ => (self.next() % p as u64) as u32,
        }
    }
    fn limbs_mod<const K: usize>(&mut self, p: u32) -> [u32; K] {
        core::array::from_fn(|_| self.limb_mod(p))
    }
    fn limbs<const K: usize>(&mut self) -> [u32; K] {
        self.limbs_mod(P)
    }
    fn limb_gl(&mut self) -> u64 {
        let p = goldilocks::P;
        match self.next() % 8 {
            0 => 0,
            1 => 1,
            2 => p - 1,
            3 => p - 2,
            _ => self.next() % p,
        }
    }
    fn limbs_gl<const K: usize>(&mut self) -> [u64; K] {
        core::array::from_fn(|_| self.limb_gl())
    }
}

#[test]
fn poseidon2_matches_plonky3() {
    let reference = default_mersenne31_poseidon2_24();
    let mut r = Rng(5);
    for k in 0..20_000 {
        let a: [u32; 24] = match k {
            0 => [0; 24],
            1 => [P - 1; 24],
            _ => r.limbs(),
        };
        let mut got = a.map(m);
        hash_p2::m31::permute(&mut got);
        let want = reference.permute(a.map(Mersenne31::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }
}


#[test]
fn baby_bear_poseidon2_matches_plonky3() {
    let p = baby_bear::P;
    let ref16 = default_babybear_poseidon2_16();
    let mut r = Rng(13);
    for k in 0..20_000 {
        let a: [u32; 16] = match k {
            0 => [0; 16],
            1 => [p - 1; 16],
            _ => r.limbs_mod(p),
        };
        let mut got = a.map(bb);
        hash_p2::baby_bear::permute_16(&mut got);
        let want = ref16.permute(a.map(P3BabyBear::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }

    let ref24 = default_babybear_poseidon2_24();
    for k in 0..20_000 {
        let a: [u32; 24] = match k {
            0 => [0; 24],
            1 => [p - 1; 24],
            _ => r.limbs_mod(p),
        };
        let mut got = a.map(bb);
        hash_p2::baby_bear::permute_24(&mut got);
        let want = ref24.permute(a.map(P3BabyBear::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }
}


#[test]
fn koala_bear_poseidon2_matches_plonky3() {
    let p = koala_bear::P;
    let ref16 = default_koalabear_poseidon2_16();
    let mut r = Rng(23);
    for k in 0..20_000 {
        let a: [u32; 16] = match k {
            0 => [0; 16],
            1 => [p - 1; 16],
            _ => r.limbs_mod(p),
        };
        let mut got = a.map(kb);
        hash_p2::koala_bear::permute_16(&mut got);
        let want = ref16.permute(a.map(P3KoalaBear::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }

    let ref24 = default_koalabear_poseidon2_24();
    for k in 0..20_000 {
        let a: [u32; 24] = match k {
            0 => [0; 24],
            1 => [p - 1; 24],
            _ => r.limbs_mod(p),
        };
        let mut got = a.map(kb);
        hash_p2::koala_bear::permute_24(&mut got);
        let want = ref24.permute(a.map(P3KoalaBear::from_u32));
        assert_eq!(got.map(|x| x.get()), want.map(|x| x.as_canonical_u32()));
    }
}


#[test]
fn sponge_and_compress_smoke() {
    let d1 = BabyBear::reduce(1);
    let d2 = BabyBear::reduce(2);
    let h0 = hash_p2::baby_bear::w16::hash(d1, &[]);
    let h1 = hash_p2::baby_bear::w16::hash(d1, &[d1, d2]);
    assert_ne!(h0, h1);
    let c16 = hash_p2::baby_bear::w16::compress(&h0, &h1);
    assert_ne!(c16, h0);
    let h24 = hash_p2::baby_bear::w24::hash(d1, &[d1; 20]);
    let c24 = hash_p2::baby_bear::w24::compress(d2, &h24, &h0);
    assert_ne!(c24, h24);

    let kd1 = KoalaBear::reduce(1);
    let kd2 = KoalaBear::reduce(2);
    let kh0 = hash_p2::koala_bear::w16::hash(kd1, &[]);
    let kh1 = hash_p2::koala_bear::w16::hash(kd1, &[kd1, kd2]);
    assert_ne!(kh0, kh1);
    let kc16 = hash_p2::koala_bear::w16::compress(&kh0, &kh1);
    assert_ne!(kc16, kh0);
    let kh24 = hash_p2::koala_bear::w24::hash(kd1, &[kd1; 20]);
    let kc24 = hash_p2::koala_bear::w24::compress(kd2, &kh24, &kh0);
    assert_ne!(kc24, kh24);
}


#[test]
fn goldilocks_poseidon2_matches_plonky3() {
    let p = goldilocks::P;
    let p8 = default_goldilocks_poseidon2_8();
    let p12 = default_goldilocks_poseidon2_12();
    let p16 = default_goldilocks_poseidon2_16();
    let mut r = Rng(104);

    for k in 0..20_000 {
        let a: [u64; 8] = match k {
            0 => [0; 8],
            1 => [p - 1; 8],
            2 => [0, 1, 2, 3, 4, 5, 6, 7],
            _ => r.limbs_gl(),
        };
        let mut got = a.map(gl);
        hash_p2::goldilocks::permute_8(&mut got);
        let want = p8.permute(a.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|x| x.as_canonical_u64()));
    }
    for k in 0..20_000 {
        let a: [u64; 12] = match k {
            0 => [0; 12],
            1 => [p - 1; 12],
            2 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            _ => r.limbs_gl(),
        };
        let mut got = a.map(gl);
        hash_p2::goldilocks::permute_12(&mut got);
        let want = p12.permute(a.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|x| x.as_canonical_u64()));
    }
    for k in 0..20_000 {
        let a: [u64; 16] = match k {
            0 => [0; 16],
            1 => [p - 1; 16],
            2 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
            _ => r.limbs_gl(),
        };
        let mut got = a.map(gl);
        hash_p2::goldilocks::permute_16(&mut got);
        let want = p16.permute(a.map(P3Goldilocks::new));
        assert_eq!(got.map(Goldilocks::get), want.map(|x| x.as_canonical_u64()));
    }

    // Verify compress against Plonky3 TruncatedPermutation (w8) and direct permute definitions (w8/w12/w16)
    let l: [Goldilocks; 4] = r.limbs_gl::<4>().map(gl);
    let ri: [Goldilocks; 4] = r.limbs_gl::<4>().map(gl);
    let dom = gl(r.limb_gl());
    {
        let p3_comp8 = TruncatedPermutation::<_, 2, 4, 8>::new(p8.clone());
        let want_p3 = p3_comp8.compress([
            l.map(|v| P3Goldilocks::new(v.get())),
            ri.map(|v| P3Goldilocks::new(v.get())),
        ]);
        assert_eq!(
            hash_p2::goldilocks::w8::compress(&l, &ri).map(Goldilocks::get),
            want_p3.map(|x| x.as_canonical_u64())
        );
        let mut st = [l[0], l[1], l[2], l[3], ri[0], ri[1], ri[2], ri[3]];
        hash_p2::goldilocks::w8::permute(&mut st);
        assert_eq!(
            hash_p2::goldilocks::w8::compress(&l, &ri),
            [st[0], st[1], st[2], st[3]]
        );
    }
    {
        let mut st_p3 = [P3Goldilocks::ZERO; 12];
        for j in 0..4 {
            st_p3[j] = P3Goldilocks::new(l[j].get());
            st_p3[4 + j] = P3Goldilocks::new(ri[j].get());
        }
        st_p3[11] = P3Goldilocks::new(dom.get());
        let want_p3 = p12.permute(st_p3);
        assert_eq!(
            hash_p2::goldilocks::w12::compress(dom, &l, &ri).map(Goldilocks::get),
            [
                want_p3[0].as_canonical_u64(),
                want_p3[1].as_canonical_u64(),
                want_p3[2].as_canonical_u64(),
                want_p3[3].as_canonical_u64(),
            ]
        );
    }
    {
        let mut st_p3 = [P3Goldilocks::ZERO; 16];
        for j in 0..4 {
            st_p3[j] = P3Goldilocks::new(l[j].get());
            st_p3[4 + j] = P3Goldilocks::new(ri[j].get());
        }
        st_p3[15] = P3Goldilocks::new(dom.get());
        let want_p3 = p16.permute(st_p3);
        assert_eq!(
            hash_p2::goldilocks::w16::compress(dom, &l, &ri).map(Goldilocks::get),
            [
                want_p3[0].as_canonical_u64(),
                want_p3[1].as_canonical_u64(),
                want_p3[2].as_canonical_u64(),
                want_p3[3].as_canonical_u64(),
            ]
        );
    }
    for len in [0usize, 1, 3, 4, 5, 8, 9, 12, 13, 25] {
        let inp: Vec<Goldilocks> = (0..len).map(|_| gl(r.limb_gl())).collect();
        // w8
        let mut st8 = [Goldilocks::ZERO; 8];
        st8[4] = dom;
        st8[5] = Goldilocks::reduce(len as u64);
        if inp.is_empty() {
            hash_p2::goldilocks::w8::permute(&mut st8);
        } else {
            for ch in inp.chunks(4) {
                for (j, &v) in ch.iter().enumerate() {
                    st8[j] = st8[j].add(v);
                }
                hash_p2::goldilocks::w8::permute(&mut st8);
            }
        }
        assert_eq!(
            hash_p2::goldilocks::w8::hash(dom, &inp),
            [st8[0], st8[1], st8[2], st8[3]]
        );
        // w12
        let mut st12 = [Goldilocks::ZERO; 12];
        st12[8] = dom;
        st12[9] = Goldilocks::reduce(len as u64);
        if inp.is_empty() {
            hash_p2::goldilocks::w12::permute(&mut st12);
        } else {
            for ch in inp.chunks(8) {
                for (j, &v) in ch.iter().enumerate() {
                    st12[j] = st12[j].add(v);
                }
                hash_p2::goldilocks::w12::permute(&mut st12);
            }
        }
        assert_eq!(
            hash_p2::goldilocks::w12::hash(dom, &inp),
            [st12[0], st12[1], st12[2], st12[3]]
        );
        // w16
        let mut st16 = [Goldilocks::ZERO; 16];
        st16[12] = dom;
        st16[13] = Goldilocks::reduce(len as u64);
        if inp.is_empty() {
            hash_p2::goldilocks::w16::permute(&mut st16);
        } else {
            for ch in inp.chunks(12) {
                for (j, &v) in ch.iter().enumerate() {
                    st16[j] = st16[j].add(v);
                }
                hash_p2::goldilocks::w16::permute(&mut st16);
            }
        }
        assert_eq!(
            hash_p2::goldilocks::w16::hash(dom, &inp),
            [st16[0], st16[1], st16[2], st16[3]]
        );
    }
}


#[test]
fn poseidon2_compress_matches_plonky3_all_widths() {
    let mut r = Rng(0xc0de_0800);
    // Widths whose `compress` equals Plonky3 0.8.0 `TruncatedPermutation` directly.
    {
        let p3_bb16 = TruncatedPermutation::<_, 2, 8, 16>::new(default_babybear_poseidon2_16());
        for _ in 0..256 {
            let l: [u32; 8] = r.limbs_mod(baby_bear::P);
            let ri: [u32; 8] = r.limbs_mod(baby_bear::P);
            let want = p3_bb16
                .compress([l.map(P3BabyBear::from_u32), ri.map(P3BabyBear::from_u32)])
                .map(|x| x.as_canonical_u32());
            let got = hash_p2::baby_bear::w16::compress(&l.map(bb), &ri.map(bb))
                .map(BabyBear::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_kb16 = TruncatedPermutation::<_, 2, 8, 16>::new(default_koalabear_poseidon2_16());
        for _ in 0..256 {
            let l: [u32; 8] = r.limbs_mod(koala_bear::P);
            let ri: [u32; 8] = r.limbs_mod(koala_bear::P);
            let want = p3_kb16
                .compress([l.map(P3KoalaBear::from_u32), ri.map(P3KoalaBear::from_u32)])
                .map(|x| x.as_canonical_u32());
            let got = hash_p2::koala_bear::w16::compress(&l.map(kb), &ri.map(kb))
                .map(KoalaBear::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_gl8 = TruncatedPermutation::<_, 2, 4, 8>::new(default_goldilocks_poseidon2_8());
        for _ in 0..256 {
            let l: [u64; 4] = r.limbs_gl();
            let ri: [u64; 4] = r.limbs_gl();
            let want = p3_gl8
                .compress([l.map(P3Goldilocks::new), ri.map(P3Goldilocks::new)])
                .map(|x| x.as_canonical_u64());
            let got = hash_p2::goldilocks::w8::compress(&l.map(gl), &ri.map(gl))
                .map(Goldilocks::get);
            assert_eq!(got, want);
        }
    }
    // Domain-separated widths equal Plonky3 `TruncatedPermutation` when `domain == ZERO`.
    {
        let p3_m24 = TruncatedPermutation::<_, 2, 10, 24>::new(default_mersenne31_poseidon2_24());
        for _ in 0..128 {
            let l: [u32; 10] = r.limbs();
            let ri: [u32; 10] = r.limbs();
            let want = p3_m24
                .compress([l.map(Mersenne31::from_u32), ri.map(Mersenne31::from_u32)])
                .map(|x| x.as_canonical_u32());
            let got = hash_p2::m31::compress(M31::ZERO, &l.map(m), &ri.map(m)).map(M31::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_bb24 = TruncatedPermutation::<_, 2, 8, 24>::new(default_babybear_poseidon2_24());
        for _ in 0..128 {
            let l: [u32; 8] = r.limbs_mod(baby_bear::P);
            let ri: [u32; 8] = r.limbs_mod(baby_bear::P);
            let want = p3_bb24
                .compress([l.map(P3BabyBear::from_u32), ri.map(P3BabyBear::from_u32)])
                .map(|x| x.as_canonical_u32());
            let got = hash_p2::baby_bear::w24::compress(BabyBear::ZERO, &l.map(bb), &ri.map(bb))
                .map(BabyBear::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_kb24 = TruncatedPermutation::<_, 2, 8, 24>::new(default_koalabear_poseidon2_24());
        for _ in 0..128 {
            let l: [u32; 8] = r.limbs_mod(koala_bear::P);
            let ri: [u32; 8] = r.limbs_mod(koala_bear::P);
            let want = p3_kb24
                .compress([l.map(P3KoalaBear::from_u32), ri.map(P3KoalaBear::from_u32)])
                .map(|x| x.as_canonical_u32());
            let got =
                hash_p2::koala_bear::w24::compress(KoalaBear::ZERO, &l.map(kb), &ri.map(kb))
                    .map(KoalaBear::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_gl12 = TruncatedPermutation::<_, 2, 4, 12>::new(default_goldilocks_poseidon2_12());
        for _ in 0..128 {
            let l: [u64; 4] = r.limbs_gl();
            let ri: [u64; 4] = r.limbs_gl();
            let want = p3_gl12
                .compress([l.map(P3Goldilocks::new), ri.map(P3Goldilocks::new)])
                .map(|x| x.as_canonical_u64());
            let got =
                hash_p2::goldilocks::w12::compress(Goldilocks::ZERO, &l.map(gl), &ri.map(gl))
                    .map(Goldilocks::get);
            assert_eq!(got, want);
        }
    }
    {
        let p3_gl16 = TruncatedPermutation::<_, 2, 4, 16>::new(default_goldilocks_poseidon2_16());
        for _ in 0..128 {
            let l: [u64; 4] = r.limbs_gl();
            let ri: [u64; 4] = r.limbs_gl();
            let want = p3_gl16
                .compress([l.map(P3Goldilocks::new), ri.map(P3Goldilocks::new)])
                .map(|x| x.as_canonical_u64());
            let got =
                hash_p2::goldilocks::w16::compress(Goldilocks::ZERO, &l.map(gl), &ri.map(gl))
                    .map(Goldilocks::get);
            assert_eq!(got, want);
        }
    }
}
