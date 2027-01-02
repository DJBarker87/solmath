//! Differential tests comparing every benchmarked comparator against
//! `solmath-fields` (and Plonky3 0.8.0 where a comparator implements a degree
//! or Poseidon2 width not present in `solmath-fields`).

use p3_baby_bear::BabyBear as P3Bb;
use p3_field::{
    extension::BinomialExtensionField, BasedVectorSpace, Field, PrimeCharacteristicRing,
    PrimeField32,
};
use p3_koala_bear::KoalaBear as P3Kb;
use p3_symmetric::Permutation;

use solmath_fields::{
    baby_bear::{BabyBear, BabyBearExt4, P as BB_P},
    koala_bear::{KoalaBear, KoalaBearExt4, P as KB_P},
    Qm31, M31, P as M31_P,
};
use solmath_hash::poseidon2::koala_bear::w16 as kb_p2_w16;

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn rand_mod(seed: &mut u64, p: u32) -> u32 {
    (splitmix64(seed) % (p as u64)) as u32
}

fn edges4(p: u32) -> [[u32; 4]; 12] {
    let m = p - 1;
    [
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [m, m, m, m],
        [0, 0, m, m],
        [m, m, 0, 0],
        [m, 0, m, 0],
        [0, m, 0, m],
        [1, m, 1, m],
        [m - 1, 1, m - 1, 1],
    ]
}

fn base_edges(p: u32) -> [u32; 8] {
    [0, 1, 2, 3, (p - 1) / 2, p / 2, p - 2, p - 1]
}

pub fn run_sbpf_diff() {
    use sbpf_stark_preview::{
        m31_reduce64, BabyBear4, Qm31 as SbpfQm31, BABYBEAR_P as SBPF_BB_P, M31_P as SBPF_M31_P,
    };

    assert_eq!(SBPF_M31_P, M31_P, "M31 modulus mismatch");
    assert_eq!(SBPF_BB_P, BB_P, "BabyBear modulus mismatch");

    const N_RANDOM: usize = 100_000;
    let mut seed = 0x501a_cafe_babe_0388u64;

    let m31_p64 = M31_P as u64;
    let m31_edges = [
        0u64,
        1,
        2,
        m31_p64 - 1,
        m31_p64,
        m31_p64 + 1,
        2 * m31_p64 - 1,
        2 * m31_p64,
        2 * m31_p64 + 1,
        (m31_p64 - 1) * (m31_p64 - 1),
        1u64 << 31,
        1u64 << 32,
        1u64 << 62,
        1u64 << 63,
        u64::MAX - 1,
        u64::MAX,
    ];
    for &x in &m31_edges {
        let ours = M31::reduce(x).get();
        let theirs = m31_reduce64(x);
        assert!(theirs < M31_P, "m31_reduce64 non-canonical for {x}: {theirs}");
        assert_eq!(ours, theirs, "m31_reduce64 mismatch for edge {x}");
    }
    for _ in 0..N_RANDOM {
        let x = splitmix64(&mut seed);
        let ours = M31::reduce(x).get();
        let theirs = m31_reduce64(x);
        assert!(theirs < M31_P, "m31_reduce64 non-canonical for {x}: {theirs}");
        assert_eq!(ours, theirs, "m31_reduce64 mismatch for {x}");
    }

    let qm31_edges = edges4(M31_P);
    let check_qm31 = |a: [u32; 4], b: [u32; 4]| {
        let oa = Qm31::new(
            M31::new(a[0]).unwrap(),
            M31::new(a[1]).unwrap(),
            M31::new(a[2]).unwrap(),
            M31::new(a[3]).unwrap(),
        );
        let ob = Qm31::new(
            M31::new(b[0]).unwrap(),
            M31::new(b[1]).unwrap(),
            M31::new(b[2]).unwrap(),
            M31::new(b[3]).unwrap(),
        );
        let sa = SbpfQm31::from_canonical(a).unwrap();
        let sb = SbpfQm31::from_canonical(b).unwrap();

        let o_add = oa.add(ob).coords().map(M31::get);
        let s_add = sa.add(sb).to_array();
        assert!(s_add.iter().all(|&c| c < M31_P));
        assert_eq!(o_add, s_add, "Qm31 add mismatch for {a:?}, {b:?}");

        let o_mul = oa.mul(ob).coords().map(M31::get);
        let s_r7 = sa.mul_rank7(sb).to_array();
        let s_k9 = sa.mul_karatsuba9(sb).to_array();
        assert!(s_r7.iter().all(|&c| c < M31_P));
        assert!(s_k9.iter().all(|&c| c < M31_P));
        assert_eq!(o_mul, s_r7, "Qm31 mul_rank7 mismatch for {a:?}, {b:?}");
        assert_eq!(o_mul, s_k9, "Qm31 mul_karatsuba9 mismatch for {a:?}, {b:?}");
    };
    for &a in &qm31_edges {
        for &b in &qm31_edges {
            check_qm31(a, b);
        }
    }
    for _ in 0..N_RANDOM {
        let a = core::array::from_fn(|_| rand_mod(&mut seed, M31_P));
        let b = core::array::from_fn(|_| rand_mod(&mut seed, M31_P));
        check_qm31(a, b);
    }

    let bb4_edges = edges4(BB_P);
    let check_bb4 = |a: [u32; 4], b: [u32; 4]| {
        let oa = BabyBearExt4::new(
            BabyBear::new(a[0]).unwrap(),
            BabyBear::new(a[1]).unwrap(),
            BabyBear::new(a[2]).unwrap(),
            BabyBear::new(a[3]).unwrap(),
        );
        let ob = BabyBearExt4::new(
            BabyBear::new(b[0]).unwrap(),
            BabyBear::new(b[1]).unwrap(),
            BabyBear::new(b[2]).unwrap(),
            BabyBear::new(b[3]).unwrap(),
        );
        let sa = BabyBear4::from_canonical(a).unwrap();
        let sb = BabyBear4::from_canonical(b).unwrap();

        let o_add = oa.add(ob).coords().map(BabyBear::get);
        let s_add = sa.add(sb).to_array();
        assert!(s_add.iter().all(|&c| c < BB_P));
        assert_eq!(o_add, s_add, "BabyBear4 add mismatch for {a:?}, {b:?}");

        let o_mul = oa.mul(ob).coords().map(BabyBear::get);
        let s_r7 = sa.mul_rank7(sb).to_array();
        let s_sb = sa.mul_schoolbook(sb).to_array();
        assert!(s_r7.iter().all(|&c| c < BB_P));
        assert!(s_sb.iter().all(|&c| c < BB_P));
        assert_eq!(o_mul, s_r7, "BabyBear4 mul_rank7 mismatch for {a:?}, {b:?}");
        assert_eq!(o_mul, s_sb, "BabyBear4 mul_schoolbook mismatch for {a:?}, {b:?}");
    };
    for &a in &bb4_edges {
        for &b in &bb4_edges {
            check_bb4(a, b);
        }
    }
    for _ in 0..N_RANDOM {
        let a = core::array::from_fn(|_| rand_mod(&mut seed, BB_P));
        let b = core::array::from_fn(|_| rand_mod(&mut seed, BB_P));
        check_bb4(a, b);
    }

    println!("diff OK [sbpf-stark-preview]: m31_reduce64, Qm31, BabyBear4 (edges + {N_RANDOM} random)");
}

pub fn run_ed25519_pokos_diff() {
    use solana_ed25519_pokos_verifier::{raw, raw_air::RawExt};

    assert_eq!(raw::P, KB_P as u64, "ed25519-pokos KoalaBear modulus mismatch");
    const N_RANDOM: usize = 100_000;
    let mut seed = 0x2551_9000_0000_0001u64;

    let check = |a: [u32; 4], b: [u32; 4], s: u32| {
        let oa = KoalaBearExt4::new(
            KoalaBear::new(a[0]).unwrap(),
            KoalaBear::new(a[1]).unwrap(),
            KoalaBear::new(a[2]).unwrap(),
            KoalaBear::new(a[3]).unwrap(),
        );
        let ob = KoalaBearExt4::new(
            KoalaBear::new(b[0]).unwrap(),
            KoalaBear::new(b[1]).unwrap(),
            KoalaBear::new(b[2]).unwrap(),
            KoalaBear::new(b[3]).unwrap(),
        );
        let os = KoalaBear::new(s).unwrap();
        let ra: raw::Ext = a.map(u64::from);
        let rb: raw::Ext = b.map(u64::from);

        let r_add = raw::add(ra, rb);
        let r_sub = raw::sub(ra, rb);
        let r_mul = raw::mul(ra, rb);
        let r_mb = raw::mul_base(ra, s as u64);
        assert!(r_add.iter().all(|&c| c < KB_P as u64));
        assert!(r_sub.iter().all(|&c| c < KB_P as u64));
        assert!(r_mul.iter().all(|&c| c < KB_P as u64));
        assert!(r_mb.iter().all(|&c| c < KB_P as u64));

        assert_eq!(oa.add(ob).coords().map(|x| x.get() as u64), r_add);
        assert_eq!(oa.sub(ob).coords().map(|x| x.get() as u64), r_sub);
        assert_eq!(oa.mul(ob).coords().map(|x| x.get() as u64), r_mul);
        assert_eq!(oa.mul_base(os).coords().map(|x| x.get() as u64), r_mb);

        let wa = RawExt(a);
        let wb = RawExt(b);
        assert_eq!(oa.add(ob).coords().map(KoalaBear::get), (wa + wb).0);
        assert_eq!(oa.sub(ob).coords().map(KoalaBear::get), (wa - wb).0);
        assert_eq!(oa.neg().coords().map(KoalaBear::get), (-wa).0);
        assert_eq!(oa.mul(ob).coords().map(KoalaBear::get), (wa * wb).0);
    };

    let kb4_edges = edges4(KB_P);
    for &a in &kb4_edges {
        for &b in &kb4_edges {
            check(a, b, b[0]);
        }
    }
    for _ in 0..N_RANDOM {
        let a = core::array::from_fn(|_| rand_mod(&mut seed, KB_P));
        let b = core::array::from_fn(|_| rand_mod(&mut seed, KB_P));
        let s = rand_mod(&mut seed, KB_P);
        check(a, b, s);
    }
    println!("diff OK [ed25519-pokos]: raw::Ext & RawExt add/sub/neg/mul/mul_base (edges + {N_RANDOM} random)");
}

pub fn run_aten_diff() {
    use aten_constraints::{P as ATEN_P, QM31 as AtenQm31};

    assert_eq!(ATEN_P, M31_P, "aten M31 modulus mismatch");
    const N_RANDOM: usize = 100_000;
    let mut seed = 0xa7e4_0000_0000_0002u64;

    let check = |a: [u32; 4], b: [u32; 4]| {
        let oa = Qm31::new(
            M31::new(a[0]).unwrap(),
            M31::new(a[1]).unwrap(),
            M31::new(a[2]).unwrap(),
            M31::new(a[3]).unwrap(),
        );
        let ob = Qm31::new(
            M31::new(b[0]).unwrap(),
            M31::new(b[1]).unwrap(),
            M31::new(b[2]).unwrap(),
            M31::new(b[3]).unwrap(),
        );
        let aa = AtenQm31::from_u32s(a).unwrap();
        let ab = AtenQm31::from_u32s(b).unwrap();

        assert_eq!(oa.add(ob).coords().map(M31::get), (aa + ab).to_u32s());
        assert_eq!(oa.sub(ob).coords().map(M31::get), (aa - ab).to_u32s());
        assert_eq!(oa.neg().coords().map(M31::get), (-aa).to_u32s());
        assert_eq!(oa.mul(ob).coords().map(M31::get), (aa * ab).to_u32s());
        assert_eq!(oa.square().coords().map(M31::get), (aa * aa).to_u32s());
        assert_eq!(
            oa.try_inv().map(|x| x.coords().map(M31::get)),
            aa.inverse().map(AtenQm31::to_u32s)
        );
    };

    let qm31_edges = edges4(M31_P);
    for &a in &qm31_edges {
        for &b in &qm31_edges {
            check(a, b);
        }
    }
    for _ in 0..N_RANDOM {
        let a = core::array::from_fn(|_| rand_mod(&mut seed, M31_P));
        let b = core::array::from_fn(|_| rand_mod(&mut seed, M31_P));
        check(a, b);
    }
    println!("diff OK [aten-constraints]: QM31 add/sub/neg/mul/square/inverse (edges + {N_RANDOM} random)");
}

pub fn run_zqash_diff() {
    use zqash_core::{
        field::{self, Ext as ZqExt, E5, E8, P as ZQ_P},
        poseidon2 as zq_p2,
    };

    assert_eq!(ZQ_P, KB_P as u64, "zqash KoalaBear modulus mismatch");
    const N_RANDOM: usize = 100_000;
    const N_P2: usize = 20_000;
    let mut seed = 0x20a5_4000_0000_0003u64;

    // 1. KoalaBear base mul and inv: edges + 100,000 random.
    for &a in &base_edges(KB_P) {
        let oa = KoalaBear::new(a).unwrap();
        if a != 0 {
            assert_eq!(oa.try_inv().unwrap().get() as u64, field::inv(a as u64));
        }
        for &b in &base_edges(KB_P) {
            let ob = KoalaBear::new(b).unwrap();
            assert_eq!(oa.mul(ob).get() as u64, field::mul(a as u64, b as u64));
        }
    }
    for _ in 0..N_RANDOM {
        let a = rand_mod(&mut seed, KB_P);
        let b = rand_mod(&mut seed, KB_P);
        let oa = KoalaBear::new(a).unwrap();
        let ob = KoalaBear::new(b).unwrap();
        assert_eq!(oa.mul(ob).get() as u64, field::mul(a as u64, b as u64));
        if a != 0 {
            assert_eq!(oa.try_inv().unwrap().get() as u64, field::inv(a as u64));
        }
    }

    // 2. KoalaBear width-16 Poseidon2 permutation: edge states + 20,000 random states.
    let check_p2 = |raw: [u32; 16]| {
        let mut ours = raw.map(|x| KoalaBear::new(x).unwrap());
        kb_p2_w16::permute(&mut ours);
        let mut theirs = raw.map(u64::from);
        zq_p2::permute(&mut theirs);
        assert_eq!(ours.map(|x| x.get() as u64), theirs, "zqash poseidon2 w16 mismatch");
    };
    check_p2([0u32; 16]);
    check_p2(core::array::from_fn(|i| i as u32));
    check_p2([KB_P - 1; 16]);
    for _ in 0..N_P2 {
        let raw = core::array::from_fn(|_| rand_mod(&mut seed, KB_P));
        check_p2(raw);
    }

    // 3. E8 (F_p[X]/(X^8 - 3)) vs Plonky3 0.8.0 BinomialExtensionField<KoalaBear, 8>
    // (solmath-fields has no degree-8 KoalaBear extension).
    type P3Kb8 = BinomialExtensionField<P3Kb, 8>;
    for i in 0..N_RANDOM {
        let a: [u32; 8] = core::array::from_fn(|_| rand_mod(&mut seed, KB_P));
        let b: [u32; 8] = core::array::from_fn(|_| rand_mod(&mut seed, KB_P));
        let za = E8(a);
        let zb = E8(b);
        let pa = P3Kb8::from_basis_coefficients_fn(|j| P3Kb::from_u32(a[j]));
        let pb = P3Kb8::from_basis_coefficients_fn(|j| P3Kb::from_u32(b[j]));
        let to_u32 = |x: P3Kb8| -> [u32; 8] {
            let s: &[P3Kb] = x.as_basis_coefficients_slice();
            core::array::from_fn(|j| s[j].as_canonical_u32())
        };
        assert_eq!(za.add(&zb).0, to_u32(pa + pb));
        assert_eq!(za.sub(&zb).0, to_u32(pa - pb));
        assert_eq!(za.mul(&zb).0, to_u32(pa * pb));
        if i < 5_000 {
            let zi = za.inverse();
            let pi = pa.try_inverse().map(to_u32).unwrap_or([0; 8]);
            assert_eq!(zi.0, pi);
        }
    }

    // 4. E5 (F_p[X]/(X^5 + X^2 - 1)): solmath-fields has no degree-5 KoalaBear extension;
    // verify polynomial relation X^5 + X^2 - 1 = 0 and field axioms on 100,000 random inputs.
    let x = E5([0, 1, 0, 0, 0]);
    let x2 = x.mul(&x);
    let x5 = x2.mul(&x2).mul(&x);
    assert_eq!(x5.add(&x2).sub(&E5::one()), E5::zero());
    for i in 0..N_RANDOM {
        let a = E5(core::array::from_fn(|_| rand_mod(&mut seed, KB_P)));
        let b = E5(core::array::from_fn(|_| rand_mod(&mut seed, KB_P)));
        let c = E5(core::array::from_fn(|_| rand_mod(&mut seed, KB_P)));
        assert_eq!(a.mul(&b), b.mul(&a));
        assert_eq!(a.mul(&b.add(&c)), a.mul(&b).add(&a.mul(&c)));
        if i < 5_000 && !a.is_zero() {
            assert_eq!(a.mul(&a.inverse()), E5::one());
        }
    }

    println!(
        "diff OK [zqash-core]: KoalaBear mul/inv ({N_RANDOM}), Poseidon2 w16 ({N_P2} random + 3 edges), E8 vs Plonky3 ({N_RANDOM}), E5 axioms ({N_RANDOM})"
    );
}

pub fn run_audren_diff() {
    use audren_stark_core::{
        field::{dot_kb4_base, dot_kb4_kb4, dot_kb_base, Kb, Kb4, KB_P as AUD_P},
        poseidon2::poseidon2_permute_untweaked,
    };

    assert_eq!(AUD_P, KB_P, "audren KoalaBear modulus mismatch");
    const N_RANDOM: usize = 100_000;
    const N_P2: usize = 20_000;
    let mut seed = 0xa0d8_e400_0000_0004u64;

    // 1. KoalaBear base ops: edges + 100,000 random.
    let check_base = |a: u32, b: u32| {
        let oa = KoalaBear::new(a).unwrap();
        let ob = KoalaBear::new(b).unwrap();
        let aa = Kb::from_canonical(a).unwrap();
        let ab = Kb::from_canonical(b).unwrap();
        assert_eq!(oa.add(ob).get(), aa.add(ab).as_u32());
        assert_eq!(oa.sub(ob).get(), aa.sub(ab).as_u32());
        assert_eq!(oa.neg().get(), aa.neg().as_u32());
        assert_eq!(oa.mul(ob).get(), aa.mul(ab).as_u32());
        assert_eq!(oa.square().get(), aa.square().as_u32());
        assert_eq!(oa.try_inv().map(KoalaBear::get), aa.inv().map(Kb::as_u32));
    };
    for &a in &base_edges(KB_P) {
        for &b in &base_edges(KB_P) {
            check_base(a, b);
        }
    }
    for _ in 0..N_RANDOM {
        let a = rand_mod(&mut seed, KB_P);
        let b = rand_mod(&mut seed, KB_P);
        check_base(a, b);
        let x = splitmix64(&mut seed);
        assert_eq!(KoalaBear::reduce(x).get(), Kb::from_u64(x).as_u32());
    }

    // 2. KoalaBear Ext4 ops (F_p[u]/(u^4 - 3)): edges + 100,000 random.
    let check_ext4 = |a: [u32; 4], b: [u32; 4], s: u32| {
        let oa = KoalaBearExt4::new(
            KoalaBear::new(a[0]).unwrap(),
            KoalaBear::new(a[1]).unwrap(),
            KoalaBear::new(a[2]).unwrap(),
            KoalaBear::new(a[3]).unwrap(),
        );
        let ob = KoalaBearExt4::new(
            KoalaBear::new(b[0]).unwrap(),
            KoalaBear::new(b[1]).unwrap(),
            KoalaBear::new(b[2]).unwrap(),
            KoalaBear::new(b[3]).unwrap(),
        );
        let os = KoalaBear::new(s).unwrap();
        let aa = Kb4(a.map(Kb));
        let ab = Kb4(b.map(Kb));
        let a_s = Kb(s);

        assert_eq!(oa.add(ob).coords().map(KoalaBear::get), aa.add(ab).0.map(Kb::as_u32));
        assert_eq!(oa.sub(ob).coords().map(KoalaBear::get), aa.sub(ab).0.map(Kb::as_u32));
        assert_eq!(oa.neg().coords().map(KoalaBear::get), aa.neg().0.map(Kb::as_u32));
        assert_eq!(oa.mul(ob).coords().map(KoalaBear::get), aa.mul(ab).0.map(Kb::as_u32));
        assert_eq!(oa.square().coords().map(KoalaBear::get), aa.square().0.map(Kb::as_u32));
        assert_eq!(oa.mul_base(os).coords().map(KoalaBear::get), aa.scale(a_s).0.map(Kb::as_u32));
        assert_eq!(
            oa.try_inv().map(|x| x.coords().map(KoalaBear::get)),
            aa.inv().map(|x| x.0.map(Kb::as_u32))
        );
    };
    let kb4_edges = edges4(KB_P);
    for &a in &kb4_edges {
        for &b in &kb4_edges {
            check_ext4(a, b, b[0]);
        }
    }
    for _ in 0..N_RANDOM {
        let a = core::array::from_fn(|_| rand_mod(&mut seed, KB_P));
        let b = core::array::from_fn(|_| rand_mod(&mut seed, KB_P));
        let s = rand_mod(&mut seed, KB_P);
        check_ext4(a, b, s);
    }

    // 3. Dot products: dot_kb_base (lengths 1, 7, 508, 509, 1000), dot_kb4_base (256), dot_kb4_kb4 (128).
    for len in [1usize, 7, 508, 509, 1000] {
        let ra: Vec<u32> = (0..len).map(|_| rand_mod(&mut seed, KB_P)).collect();
        let rb: Vec<u32> = (0..len).map(|_| rand_mod(&mut seed, KB_P)).collect();
        let oa: Vec<KoalaBear> = ra.iter().map(|&x| KoalaBear::new(x).unwrap()).collect();
        let ob: Vec<KoalaBear> = rb.iter().map(|&x| KoalaBear::new(x).unwrap()).collect();
        let aa: Vec<Kb> = ra.iter().map(|&x| Kb(x)).collect();
        let ab: Vec<Kb> = rb.iter().map(|&x| Kb(x)).collect();
        assert_eq!(KoalaBear::dot_product(&oa, &ob).get(), dot_kb_base(&aa, &ab).as_u32());
    }
    {
        let len = 256usize;
        let ra: Vec<[u32; 4]> = (0..len).map(|_| core::array::from_fn(|_| rand_mod(&mut seed, KB_P))).collect();
        let rb: Vec<u32> = (0..len).map(|_| rand_mod(&mut seed, KB_P)).collect();
        let oa: Vec<KoalaBearExt4> = ra.iter().map(|x| KoalaBearExt4::new(KoalaBear::new(x[0]).unwrap(), KoalaBear::new(x[1]).unwrap(), KoalaBear::new(x[2]).unwrap(), KoalaBear::new(x[3]).unwrap())).collect();
        let ob: Vec<KoalaBear> = rb.iter().map(|&x| KoalaBear::new(x).unwrap()).collect();
        let aa: Vec<Kb4> = ra.iter().map(|x| Kb4(x.map(Kb))).collect();
        let ab: Vec<Kb> = rb.iter().map(|&x| Kb(x)).collect();
        assert_eq!(
            KoalaBearExt4::dot_base(&oa, &ob).coords().map(KoalaBear::get),
            dot_kb4_base(&aa, &ab).0.map(Kb::as_u32)
        );
    }
    {
        let len = 128usize;
        let ra: Vec<[u32; 4]> = (0..len).map(|_| core::array::from_fn(|_| rand_mod(&mut seed, KB_P))).collect();
        let rb: Vec<[u32; 4]> = (0..len).map(|_| core::array::from_fn(|_| rand_mod(&mut seed, KB_P))).collect();
        let oa: Vec<KoalaBearExt4> = ra.iter().map(|x| KoalaBearExt4::new(KoalaBear::new(x[0]).unwrap(), KoalaBear::new(x[1]).unwrap(), KoalaBear::new(x[2]).unwrap(), KoalaBear::new(x[3]).unwrap())).collect();
        let ob: Vec<KoalaBearExt4> = rb.iter().map(|x| KoalaBearExt4::new(KoalaBear::new(x[0]).unwrap(), KoalaBear::new(x[1]).unwrap(), KoalaBear::new(x[2]).unwrap(), KoalaBear::new(x[3]).unwrap())).collect();
        let aa: Vec<Kb4> = ra.iter().map(|x| Kb4(x.map(Kb))).collect();
        let ab: Vec<Kb4> = rb.iter().map(|x| Kb4(x.map(Kb))).collect();
        assert_eq!(
            KoalaBearExt4::dot_product(&oa, &ob).coords().map(KoalaBear::get),
            dot_kb4_kb4(&aa, &ab).0.map(Kb::as_u32)
        );
    }

    // 4. Width-32 Poseidon2 vs Plonky3 0.8.0 default_koalabear_poseidon2_32().
    let p3_w32 = p3_koala_bear::default_koalabear_poseidon2_32();
    for _ in 0..N_P2 {
        let raw: [u32; 32] = core::array::from_fn(|_| rand_mod(&mut seed, KB_P));
        let mut p3_s = raw.map(P3Kb::from_u32);
        p3_w32.permute_mut(&mut p3_s);
        let aud_s = poseidon2_permute_untweaked(raw.map(Kb));
        assert_eq!(
            p3_s.map(|x| x.as_canonical_u32()),
            aud_s.map(Kb::as_u32),
            "audren poseidon2_permute_untweaked vs Plonky3 w32 mismatch"
        );
    }

    println!(
        "diff OK [audren-stark-core]: Kb & Kb4 ({N_RANDOM}), dots, Poseidon2 w32 vs Plonky3 ({N_P2})"
    );
}

pub fn run_zk9_diff() {
    use zk9_field_third_party::field::{Ext as Zk9Ext, F as Zk9F, P as ZK9_P};

    assert_eq!(ZK9_P, BB_P, "zk9 BabyBear modulus mismatch");
    const N_RANDOM: usize = 100_000;
    let mut seed = 0x2900_0000_0000_0005u64;

    // 1. BabyBear base: edges + 100,000 random.
    let check_base = |a: u32, b: u32| {
        let oa = BabyBear::new(a).unwrap();
        let ob = BabyBear::new(b).unwrap();
        let za = Zk9F::new(a).unwrap();
        let zb = Zk9F::new(b).unwrap();

        assert_eq!(oa.add(ob).get(), (za + zb).canonical());
        assert_eq!(oa.sub(ob).get(), (za - zb).canonical());
        assert_eq!(oa.neg().get(), (-za).canonical());
        assert_eq!(oa.mul(ob).get(), (za * zb).canonical());
        assert_eq!(oa.try_inv().map(BabyBear::get), za.inverse().map(Zk9F::canonical));
        assert_eq!(oa.to_monty(), za.montgomery());
        assert_eq!(
            BabyBear::from_monty(a).unwrap().get(),
            Zk9F::from_montgomery(a).unwrap().canonical()
        );
    };
    for &a in &base_edges(BB_P) {
        for &b in &base_edges(BB_P) {
            check_base(a, b);
        }
    }
    for _ in 0..N_RANDOM {
        check_base(rand_mod(&mut seed, BB_P), rand_mod(&mut seed, BB_P));
    }

    // 2. BabyBear degree-8 (F_p[X]/(X^8 - 11)) vs Plonky3 0.8.0 BinomialExtensionField<BabyBear, 8>
    // (solmath-fields has no degree-8 BabyBear extension).
    type P3Bb8 = BinomialExtensionField<P3Bb, 8>;
    for i in 0..N_RANDOM {
        let a: [u32; 8] = core::array::from_fn(|_| rand_mod(&mut seed, BB_P));
        let b: [u32; 8] = core::array::from_fn(|_| rand_mod(&mut seed, BB_P));
        let s = rand_mod(&mut seed, BB_P);
        let za = Zk9Ext::canonical(a).unwrap();
        let zb = Zk9Ext::canonical(b).unwrap();
        let zs = Zk9F::new(s).unwrap();
        let pa = P3Bb8::from_basis_coefficients_fn(|j| P3Bb::from_u32(a[j]));
        let pb = P3Bb8::from_basis_coefficients_fn(|j| P3Bb::from_u32(b[j]));
        let ps = P3Bb::from_u32(s);
        let to_u32 = |x: P3Bb8| -> [u32; 8] {
            let sl: &[P3Bb] = x.as_basis_coefficients_slice();
            core::array::from_fn(|j| sl[j].as_canonical_u32())
        };
        assert_eq!((za + zb).words(), to_u32(pa + pb));
        assert_eq!((za - zb).words(), to_u32(pa - pb));
        assert_eq!((-za).words(), to_u32(-pa));
        assert_eq!((za * zb).words(), to_u32(pa * pb));
        assert_eq!(za.scale(zs).words(), to_u32(pa * P3Bb8::from(ps)));
        if i < 5_000 {
            assert_eq!(za.inverse().map(Zk9Ext::words), pa.try_inverse().map(to_u32));
        }
    }

    println!(
        "diff OK [zk9-solana-withdraw-arithmetic]: BabyBear ({N_RANDOM}), BabyBear Ext8 vs Plonky3 ({N_RANDOM})"
    );
}

pub fn run_all_diffs() {
    run_sbpf_diff();
    run_ed25519_pokos_diff();
    run_aten_diff();
    run_zqash_diff();
    run_audren_diff();
    run_zk9_diff();
}
