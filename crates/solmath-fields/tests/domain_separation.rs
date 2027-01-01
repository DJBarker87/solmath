//! Tests pinning documented Poseidon2 hash/compress layout identities and
//! single-block domain separation.
use solmath_fields::{baby_bear, koala_bear, poseidon2, BabyBear, KoalaBear, M31, P};

#[test]
fn hash8_equals_compress_w16_baby_bear() {
    // Pins documented behaviour: width-16 BabyBear `compress` takes no domain
    // tag, so any 8-element `hash(d, &x)` equals
    // `compress(&x, &[d, 8, 0, 0, 0, 0, 0, 0])`.
    use baby_bear::poseidon2::w16;

    let p = baby_bear::P;
    let domains = [
        BabyBear::ZERO,
        BabyBear::ONE,
        BabyBear::reduce(42),
        BabyBear::new(p - 1).unwrap(),
    ];
    let inputs: [[BabyBear; 8]; 3] = [
        [BabyBear::ZERO; 8],
        core::array::from_fn(|i| BabyBear::reduce((i as u64) + 1)),
        core::array::from_fn(|i| BabyBear::new(p - 1 - (i as u32)).unwrap()),
    ];

    for d in domains {
        for x in inputs {
            let right = [
                d,
                BabyBear::reduce(8),
                BabyBear::ZERO,
                BabyBear::ZERO,
                BabyBear::ZERO,
                BabyBear::ZERO,
                BabyBear::ZERO,
                BabyBear::ZERO,
            ];
            assert_eq!(w16::hash(d, &x), w16::compress(&x, &right));
        }

        // Shorter single-block inputs match with `x` zero-padded to 8 elements.
        for len in 0..8usize {
            let mut left = [BabyBear::ZERO; 8];
            for (i, slot) in left.iter_mut().enumerate().take(len) {
                *slot = BabyBear::reduce((i as u64) * 17 + 3);
            }
            let right = [
                d,
                BabyBear::reduce(len as u64),
                BabyBear::ZERO,
                BabyBear::ZERO,
                BabyBear::ZERO,
                BabyBear::ZERO,
                BabyBear::ZERO,
                BabyBear::ZERO,
            ];
            assert_eq!(w16::hash(d, &left[..len]), w16::compress(&left, &right));
        }
    }
}

#[test]
fn hash8_equals_compress_w16_koala_bear() {
    // Pins documented behaviour: width-16 KoalaBear `compress` takes no domain
    // tag, so any 8-element `hash(d, &x)` equals
    // `compress(&x, &[d, 8, 0, 0, 0, 0, 0, 0])`.
    use koala_bear::poseidon2::w16;

    let p = koala_bear::P;
    let domains = [
        KoalaBear::ZERO,
        KoalaBear::ONE,
        KoalaBear::reduce(42),
        KoalaBear::new(p - 1).unwrap(),
    ];
    let inputs: [[KoalaBear; 8]; 3] = [
        [KoalaBear::ZERO; 8],
        core::array::from_fn(|i| KoalaBear::reduce((i as u64) + 1)),
        core::array::from_fn(|i| KoalaBear::new(p - 1 - (i as u32)).unwrap()),
    ];

    for d in domains {
        for x in inputs {
            let right = [
                d,
                KoalaBear::reduce(8),
                KoalaBear::ZERO,
                KoalaBear::ZERO,
                KoalaBear::ZERO,
                KoalaBear::ZERO,
                KoalaBear::ZERO,
                KoalaBear::ZERO,
            ];
            assert_eq!(w16::hash(d, &x), w16::compress(&x, &right));
        }

        // Shorter single-block inputs match with `x` zero-padded to 8 elements.
        for len in 0..8usize {
            let mut left = [KoalaBear::ZERO; 8];
            for (i, slot) in left.iter_mut().enumerate().take(len) {
                *slot = KoalaBear::reduce((i as u64) * 19 + 5);
            }
            let right = [
                d,
                KoalaBear::reduce(len as u64),
                KoalaBear::ZERO,
                KoalaBear::ZERO,
                KoalaBear::ZERO,
                KoalaBear::ZERO,
                KoalaBear::ZERO,
                KoalaBear::ZERO,
            ];
            assert_eq!(w16::hash(d, &left[..len]), w16::compress(&left, &right));
        }
    }
}

#[test]
fn m31_hash14_equals_compress_domain0() {
    // Pins documented behaviour: M31 width-24 `compress(0, ..)` leaves lane 23
    // zero, so a 14-element `hash(d, &x)` equals
    // `compress(0, &x[..10], &[x[10], x[11], x[12], x[13], d, 14, 0, 0, 0, 0])`.
    let domains = [
        M31::ZERO,
        M31::ONE,
        M31::reduce(99),
        M31::new(P - 1).unwrap(),
    ];
    let inputs: [[M31; 14]; 3] = [
        [M31::ZERO; 14],
        core::array::from_fn(|i| M31::reduce((i as u64) + 1)),
        core::array::from_fn(|i| M31::new(P - 1 - (i as u32)).unwrap()),
    ];

    for d in domains {
        for x in inputs {
            let left: poseidon2::Digest = core::array::from_fn(|i| x[i]);
            let right: poseidon2::Digest = [
                x[10],
                x[11],
                x[12],
                x[13],
                d,
                M31::reduce(14),
                M31::ZERO,
                M31::ZERO,
                M31::ZERO,
                M31::ZERO,
            ];
            assert_eq!(
                poseidon2::hash(d, &x),
                poseidon2::compress(M31::ZERO, &left, &right)
            );
        }

        // Shorter single-block inputs match with `x` zero-padded to 14 elements.
        for len in 0..14usize {
            let mut padded = [M31::ZERO; 14];
            for (i, slot) in padded.iter_mut().enumerate().take(len) {
                *slot = M31::reduce((i as u64) * 23 + 7);
            }
            let left: poseidon2::Digest = core::array::from_fn(|i| padded[i]);
            let right: poseidon2::Digest = [
                padded[10],
                padded[11],
                padded[12],
                padded[13],
                d,
                M31::reduce(len as u64),
                M31::ZERO,
                M31::ZERO,
                M31::ZERO,
                M31::ZERO,
            ];
            assert_eq!(
                poseidon2::hash(d, &padded[..len]),
                poseidon2::compress(M31::ZERO, &left, &right)
            );
        }
    }
}

#[test]
fn m31_compress_nonzero_domain_separates_single_block_hash() {
    // Verifies by construction that every single-block M31 `hash` (length
    // `0..=14`) enters `permute` with lane 23 equal to `M31::ZERO`, while
    // `compress` with any non-zero `domain` enters `permute` with lane 23
    // equal to `domain != M31::ZERO`.
    let hash_domains = [
        M31::ZERO,
        M31::ONE,
        M31::reduce(7),
        M31::new(P - 1).unwrap(),
    ];
    let node_domains = [
        M31::ONE,
        M31::reduce(2),
        M31::reduce(123),
        M31::new(P - 1).unwrap(),
    ];

    for len in 0..=poseidon2::RATE {
        let input: Vec<M31> = (0..len)
            .map(|i| M31::reduce((i as u64) * 31 + 11))
            .collect();
        for hd in hash_domains {
            let mut hash_state = [M31::ZERO; poseidon2::WIDTH];
            hash_state[..len].copy_from_slice(&input);
            hash_state[poseidon2::RATE] = hd;
            hash_state[poseidon2::RATE + 1] = M31::reduce(len as u64);
            assert_eq!(hash_state[23], M31::ZERO);

            let mut hash_perm = hash_state;
            poseidon2::permute(&mut hash_perm);
            let hash_digest: poseidon2::Digest = core::array::from_fn(|i| hash_perm[i]);
            assert_eq!(poseidon2::hash(hd, &input), hash_digest);

            let left: poseidon2::Digest = core::array::from_fn(|i| hash_state[i]);
            let right: poseidon2::Digest = core::array::from_fn(|i| hash_state[10 + i]);

            for nd in node_domains {
                let mut comp_state = [M31::ZERO; poseidon2::WIDTH];
                comp_state[..10].copy_from_slice(&left);
                comp_state[10..20].copy_from_slice(&right);
                comp_state[23] = nd;
                assert_ne!(comp_state[23], hash_state[23]);

                let mut comp_perm = comp_state;
                poseidon2::permute(&mut comp_perm);
                let comp_digest: poseidon2::Digest = core::array::from_fn(|i| comp_perm[i]);
                assert_eq!(poseidon2::compress(nd, &left, &right), comp_digest);
                assert_ne!(poseidon2::compress(nd, &left, &right), hash_digest);
            }
        }
    }
}

#[test]
fn w24_baby_bear_and_koala_bear_overlap_only_all_zero_empty() {
    // Pins documented behaviour: BabyBear and KoalaBear width-24 `hash` and
    // `compress` overlap on a single block only on the all-zero empty state;
    // any non-empty single-block input differs at lane 17, and any non-zero
    // domain separates the empty input at lane 16 (`hash`) or lane 23 (`compress`).
    {
        use baby_bear::poseidon2::w24;
        let zeros = [BabyBear::ZERO; w24::DIGEST];
        assert_eq!(
            w24::hash(BabyBear::ZERO, &[]),
            w24::compress(BabyBear::ZERO, &zeros, &zeros)
        );
        assert_ne!(
            w24::hash(BabyBear::ONE, &[]),
            w24::compress(BabyBear::ZERO, &zeros, &zeros)
        );
        assert_ne!(
            w24::hash(BabyBear::ZERO, &[]),
            w24::compress(BabyBear::ONE, &zeros, &zeros)
        );

        for len in 1..=w24::RATE {
            let input: Vec<BabyBear> = (0..len).map(|i| BabyBear::reduce((i as u64) + 1)).collect();
            let mut hash_state = [BabyBear::ZERO; w24::WIDTH];
            hash_state[..len].copy_from_slice(&input);
            hash_state[w24::RATE] = BabyBear::ZERO;
            hash_state[w24::RATE + 1] = BabyBear::reduce(len as u64);
            assert_ne!(hash_state[17], BabyBear::ZERO);

            let mut perm = hash_state;
            w24::permute(&mut perm);
            let hash_digest: w24::Digest = core::array::from_fn(|i| perm[i]);
            assert_eq!(w24::hash(BabyBear::ZERO, &input), hash_digest);

            let left: w24::Digest = core::array::from_fn(|i| hash_state[i]);
            let right: w24::Digest = core::array::from_fn(|i| hash_state[8 + i]);
            assert_ne!(w24::compress(BabyBear::ZERO, &left, &right), hash_digest);
        }
    }

    {
        use koala_bear::poseidon2::w24;
        let zeros = [KoalaBear::ZERO; w24::DIGEST];
        assert_eq!(
            w24::hash(KoalaBear::ZERO, &[]),
            w24::compress(KoalaBear::ZERO, &zeros, &zeros)
        );
        assert_ne!(
            w24::hash(KoalaBear::ONE, &[]),
            w24::compress(KoalaBear::ZERO, &zeros, &zeros)
        );
        assert_ne!(
            w24::hash(KoalaBear::ZERO, &[]),
            w24::compress(KoalaBear::ONE, &zeros, &zeros)
        );

        for len in 1..=w24::RATE {
            let input: Vec<KoalaBear> = (0..len)
                .map(|i| KoalaBear::reduce((i as u64) + 1))
                .collect();
            let mut hash_state = [KoalaBear::ZERO; w24::WIDTH];
            hash_state[..len].copy_from_slice(&input);
            hash_state[w24::RATE] = KoalaBear::ZERO;
            hash_state[w24::RATE + 1] = KoalaBear::reduce(len as u64);
            assert_ne!(hash_state[17], KoalaBear::ZERO);

            let mut perm = hash_state;
            w24::permute(&mut perm);
            let hash_digest: w24::Digest = core::array::from_fn(|i| perm[i]);
            assert_eq!(w24::hash(KoalaBear::ZERO, &input), hash_digest);

            let left: w24::Digest = core::array::from_fn(|i| hash_state[i]);
            let right: w24::Digest = core::array::from_fn(|i| hash_state[8 + i]);
            assert_ne!(w24::compress(KoalaBear::ZERO, &left, &right), hash_digest);
        }
    }
}
