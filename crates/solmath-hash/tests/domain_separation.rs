//! Tests pinning documented Poseidon2 hash/compress layout identities and
//! single-block domain separation.
#![cfg(all(
    feature = "m31",
    feature = "baby-bear",
    feature = "koala-bear",
    feature = "goldilocks"
))]
use solmath_fields::{baby_bear, koala_bear, BabyBear, Goldilocks, KoalaBear, M31, P};
use solmath_hash::poseidon2 as hash_p2;

#[test]
fn hash8_equals_compress_w16_baby_bear() {
    // Pins documented behaviour: width-16 BabyBear `compress` takes no domain
    // tag, so any 8-element `hash(d, &x)` equals
    // `compress(&x, &[d, 8, 0, 0, 0, 0, 0, 0])`.
    use hash_p2::baby_bear::w16;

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
    use hash_p2::koala_bear::w16;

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
            let left: hash_p2::m31::Digest = core::array::from_fn(|i| x[i]);
            let right: hash_p2::m31::Digest = [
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
                hash_p2::m31::hash(d, &x),
                hash_p2::m31::compress(M31::ZERO, &left, &right)
            );
        }

        // Shorter single-block inputs match with `x` zero-padded to 14 elements.
        for len in 0..14usize {
            let mut padded = [M31::ZERO; 14];
            for (i, slot) in padded.iter_mut().enumerate().take(len) {
                *slot = M31::reduce((i as u64) * 23 + 7);
            }
            let left: hash_p2::m31::Digest = core::array::from_fn(|i| padded[i]);
            let right: hash_p2::m31::Digest = [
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
                hash_p2::m31::hash(d, &padded[..len]),
                hash_p2::m31::compress(M31::ZERO, &left, &right)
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

    for len in 0..=hash_p2::m31::RATE {
        let input: Vec<M31> = (0..len)
            .map(|i| M31::reduce((i as u64) * 31 + 11))
            .collect();
        for hd in hash_domains {
            let mut hash_state = [M31::ZERO; hash_p2::m31::WIDTH];
            hash_state[..len].copy_from_slice(&input);
            hash_state[hash_p2::m31::RATE] = hd;
            hash_state[hash_p2::m31::RATE + 1] = M31::reduce(len as u64);
            assert_eq!(hash_state[23], M31::ZERO);

            let mut hash_perm = hash_state;
            hash_p2::m31::permute(&mut hash_perm);
            let hash_digest: hash_p2::m31::Digest = core::array::from_fn(|i| hash_perm[i]);
            assert_eq!(hash_p2::m31::hash(hd, &input), hash_digest);

            let left: hash_p2::m31::Digest = core::array::from_fn(|i| hash_state[i]);
            let right: hash_p2::m31::Digest = core::array::from_fn(|i| hash_state[10 + i]);

            for nd in node_domains {
                let mut comp_state = [M31::ZERO; hash_p2::m31::WIDTH];
                comp_state[..10].copy_from_slice(&left);
                comp_state[10..20].copy_from_slice(&right);
                comp_state[23] = nd;
                assert_ne!(comp_state[23], hash_state[23]);

                let mut comp_perm = comp_state;
                hash_p2::m31::permute(&mut comp_perm);
                let comp_digest: hash_p2::m31::Digest = core::array::from_fn(|i| comp_perm[i]);
                assert_eq!(hash_p2::m31::compress(nd, &left, &right), comp_digest);
                assert_ne!(hash_p2::m31::compress(nd, &left, &right), hash_digest);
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
        use hash_p2::baby_bear::w24;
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
        use hash_p2::koala_bear::w24;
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

macro_rules! check_merkle_tree_roundtrip_and_rejections {
    ($mod_path:path, $F:ty, $DG:expr, $dom:expr) => {{
        use $mod_path as m;

        let make_digest = |seed: u64| -> [$F; $DG] {
            core::array::from_fn(|i| <$F>::reduce(seed * 31 + (i as u64) + 1))
        };

        // Depth 0: single leaf
        let leaf0 = m::leaf($dom, &[make_digest(1)[0]]);
        assert_eq!(m::root_from_path(&leaf0, 0, &[]), leaf0);
        assert!(m::verify_path(&leaf0, &leaf0, 0, &[], 0));
        assert!(!m::verify_path(&leaf0, &leaf0, 1, &[], 0));
        assert!(!m::verify_path(&leaf0, &leaf0, 0, &[leaf0], 0));
        assert!(!m::verify_path(&leaf0, &leaf0, 0, &[], 1));

        // Depth 3: full 8-leaf tree
        let leaves: [[$F; $DG]; 8] = core::array::from_fn(|i| {
            let data = [
                <$F>::reduce((i as u64) * 17 + 3),
                <$F>::reduce((i as u64) * 29 + 5),
            ];
            m::leaf($dom, &data)
        });
        let l1: [[$F; $DG]; 4] =
            core::array::from_fn(|i| m::node(&leaves[2 * i], &leaves[2 * i + 1]));
        let l2: [[$F; $DG]; 2] = core::array::from_fn(|i| m::node(&l1[2 * i], &l1[2 * i + 1]));
        let root = m::node(&l2[0], &l2[1]);

        for idx in 0..8usize {
            let path = [leaves[idx ^ 1], l1[(idx >> 1) ^ 1], l2[(idx >> 2) ^ 1]];
            assert_eq!(m::root_from_path(&leaves[idx], idx as u64, &path), root);
            assert!(m::verify_path(&root, &leaves[idx], idx as u64, &path, 3));

            // Aliased index idx + 2^3 produces the same root_from_path but verify_path rejects it.
            let aliased = (idx as u64) + (1u64 << 3);
            assert_eq!(m::root_from_path(&leaves[idx], aliased, &path), root);
            assert!(!m::verify_path(&root, &leaves[idx], aliased, &path, 3));

            // Wrong depth rejected even with valid shorter internal-node proof (depth 2).
            let internal_path = [l1[(idx >> 1) ^ 1], l2[(idx >> 2) ^ 1]];
            assert_eq!(
                m::root_from_path(&l1[idx >> 1], (idx >> 1) as u64, &internal_path),
                root
            );
            assert!(!m::verify_path(
                &root,
                &l1[idx >> 1],
                (idx >> 1) as u64,
                &internal_path,
                3
            ));

            // Wrong leaf, wrong sibling, wrong index, wrong root all rejected.
            let mut bad_leaf = leaves[idx];
            bad_leaf[0] = bad_leaf[0].add(<$F>::ONE);
            assert!(!m::verify_path(&root, &bad_leaf, idx as u64, &path, 3));

            let mut bad_path = path;
            bad_path[1][0] = bad_path[1][0].add(<$F>::ONE);
            assert!(!m::verify_path(
                &root,
                &leaves[idx],
                idx as u64,
                &bad_path,
                3
            ));

            assert!(!m::verify_path(
                &root,
                &leaves[idx],
                (idx ^ 1) as u64,
                &path,
                3
            ));

            let mut bad_root = root;
            bad_root[0] = bad_root[0].add(<$F>::ONE);
            assert!(!m::verify_path(
                &bad_root,
                &leaves[idx],
                idx as u64,
                &path,
                3
            ));
        }

        // Depth 64 boundary: index = u64::MAX is < 2^64 and must not shift-overflow.
        let path64: Vec<[$F; $DG]> = (0..64).map(|i| make_digest(100 + i)).collect();
        let root64 = m::root_from_path(&leaf0, u64::MAX, &path64);
        assert!(m::verify_path(&root64, &leaf0, u64::MAX, &path64, 64));
        assert!(!m::verify_path(
            &root64,
            &leaf0,
            u64::MAX,
            &path64[..63],
            63
        ));
        assert!(!m::verify_path(
            &root64,
            &leaf0,
            1u64 << 63,
            &path64[..63],
            63
        ));
    }};
}

#[test]
fn merkle_all_five_layouts_valid_and_rejections() {
    assert_ne!(hash_p2::m31::merkle::LEAF_DOMAIN, M31::ZERO);
    assert_ne!(hash_p2::m31::merkle::NODE_DOMAIN, M31::ZERO);
    assert_ne!(
        hash_p2::m31::merkle::LEAF_DOMAIN,
        hash_p2::m31::merkle::NODE_DOMAIN
    );
    check_merkle_tree_roundtrip_and_rejections!(
        hash_p2::m31::merkle,
        M31,
        10,
        hash_p2::m31::merkle::LEAF_DOMAIN
    );

    check_merkle_tree_roundtrip_and_rejections!(
        hash_p2::baby_bear::w16::merkle,
        BabyBear,
        8,
        BabyBear::ONE
    );

    assert_ne!(
        hash_p2::baby_bear::w24::merkle::LEAF_DOMAIN,
        BabyBear::ZERO
    );
    assert_ne!(
        hash_p2::baby_bear::w24::merkle::NODE_DOMAIN,
        BabyBear::ZERO
    );
    assert_ne!(
        hash_p2::baby_bear::w24::merkle::LEAF_DOMAIN,
        hash_p2::baby_bear::w24::merkle::NODE_DOMAIN
    );
    check_merkle_tree_roundtrip_and_rejections!(
        hash_p2::baby_bear::w24::merkle,
        BabyBear,
        8,
        hash_p2::baby_bear::w24::merkle::LEAF_DOMAIN
    );

    check_merkle_tree_roundtrip_and_rejections!(
        hash_p2::koala_bear::w16::merkle,
        KoalaBear,
        8,
        KoalaBear::ONE
    );

    assert_ne!(
        hash_p2::koala_bear::w24::merkle::LEAF_DOMAIN,
        KoalaBear::ZERO
    );
    assert_ne!(
        hash_p2::koala_bear::w24::merkle::NODE_DOMAIN,
        KoalaBear::ZERO
    );
    assert_ne!(
        hash_p2::koala_bear::w24::merkle::LEAF_DOMAIN,
        hash_p2::koala_bear::w24::merkle::NODE_DOMAIN
    );
    check_merkle_tree_roundtrip_and_rejections!(
        hash_p2::koala_bear::w24::merkle,
        KoalaBear,
        8,
        hash_p2::koala_bear::w24::merkle::LEAF_DOMAIN
    );
}

#[test]
fn merkle_w16_forgeries_from_doc_patch_rejected_by_verify_path() {
    // Reproduces the exact 8-element width-16 leaf/node collision documented in
    // the 0.1.0 patch (`hash(d, &x) == compress(&x, &[d, 8, 0, 0, 0, 0, 0, 0])`)
    // and confirms that `merkle::verify_path` rejects both the extended-depth
    // forgery and the truncated internal-node forgery when given the program's
    // fixed depth.
    {
        use hash_p2::baby_bear::w16::merkle;
        let d = BabyBear::reduce(42);
        let x: [BabyBear; 8] = core::array::from_fn(|i| BabyBear::reduce((i as u64) + 1));
        let leaf0 = merkle::leaf(d, &x);
        let leaf1 = merkle::leaf(d, &[BabyBear::reduce(99)]);
        let leaf2 = merkle::leaf(d, &[BabyBear::reduce(100)]);
        let leaf3 = merkle::leaf(d, &[BabyBear::reduce(101)]);
        let n01 = merkle::node(&leaf0, &leaf1);
        let n23 = merkle::node(&leaf2, &leaf3);
        let root = merkle::node(&n01, &n23);
        let depth = 2usize;

        // Honest depth-2 proof succeeds.
        assert!(merkle::verify_path(&root, &leaf0, 0, &[leaf1, n23], depth));

        // Forgery 1: expand leaf0 = hash(d, &x) into compress(&x, &[d, 8, 0..0]),
        // yielding a depth-3 path with leaf `x` that reaches the exact same root!
        let forged_sib = [
            d,
            BabyBear::reduce(8),
            BabyBear::ZERO,
            BabyBear::ZERO,
            BabyBear::ZERO,
            BabyBear::ZERO,
            BabyBear::ZERO,
            BabyBear::ZERO,
        ];
        let forged_path = [forged_sib, leaf1, n23];
        assert_eq!(merkle::root_from_path(&x, 0, &forged_path), root);
        assert!(!merkle::verify_path(&root, &x, 0, &forged_path, depth));

        // Forgery 2: submit internal node `n01` as a leaf at depth 1.
        assert_eq!(merkle::root_from_path(&n01, 0, &[n23]), root);
        assert!(!merkle::verify_path(&root, &n01, 0, &[n23], depth));
    }

    {
        use hash_p2::koala_bear::w16::merkle;
        let d = KoalaBear::reduce(42);
        let x: [KoalaBear; 8] = core::array::from_fn(|i| KoalaBear::reduce((i as u64) + 1));
        let leaf0 = merkle::leaf(d, &x);
        let leaf1 = merkle::leaf(d, &[KoalaBear::reduce(99)]);
        let leaf2 = merkle::leaf(d, &[KoalaBear::reduce(100)]);
        let leaf3 = merkle::leaf(d, &[KoalaBear::reduce(101)]);
        let n01 = merkle::node(&leaf0, &leaf1);
        let n23 = merkle::node(&leaf2, &leaf3);
        let root = merkle::node(&n01, &n23);
        let depth = 2usize;

        assert!(merkle::verify_path(&root, &leaf0, 0, &[leaf1, n23], depth));

        let forged_sib = [
            d,
            KoalaBear::reduce(8),
            KoalaBear::ZERO,
            KoalaBear::ZERO,
            KoalaBear::ZERO,
            KoalaBear::ZERO,
            KoalaBear::ZERO,
            KoalaBear::ZERO,
        ];
        let forged_path = [forged_sib, leaf1, n23];
        assert_eq!(merkle::root_from_path(&x, 0, &forged_path), root);
        assert!(!merkle::verify_path(&root, &x, 0, &forged_path, depth));

        assert_eq!(merkle::root_from_path(&n01, 0, &[n23]), root);
        assert!(!merkle::verify_path(&root, &n01, 0, &[n23], depth));
    }
}

#[test]
fn merkle_w24_node_domain_blocks_single_block_leaf_forgery() {
    // On all three width-24 layouts, `merkle::node` puts non-zero `NODE_DOMAIN`
    // in lane 23, so the single-block `hash(d, &x) == compress(0, ..)` identity
    // does not match `merkle::node` even without a depth check.
    {
        use hash_p2::m31::merkle;
        let x: [M31; 14] = core::array::from_fn(|i| M31::reduce((i as u64) + 1));
        for d in [M31::ZERO, merkle::LEAF_DOMAIN, merkle::NODE_DOMAIN] {
            let left: hash_p2::m31::Digest = core::array::from_fn(|i| x[i]);
            let right: hash_p2::m31::Digest = [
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
            assert_ne!(merkle::leaf(d, &x), merkle::node(&left, &right));
        }
    }
    {
        use hash_p2::baby_bear::w24::merkle;
        let zeros = [BabyBear::ZERO; 8];
        assert_ne!(
            merkle::leaf(BabyBear::ZERO, &[]),
            merkle::node(&zeros, &zeros)
        );
        assert_ne!(
            merkle::leaf(merkle::LEAF_DOMAIN, &[]),
            merkle::node(&zeros, &zeros)
        );
    }
    {
        use hash_p2::koala_bear::w24::merkle;
        let zeros = [KoalaBear::ZERO; 8];
        assert_ne!(
            merkle::leaf(KoalaBear::ZERO, &[]),
            merkle::node(&zeros, &zeros)
        );
        assert_ne!(
            merkle::leaf(merkle::LEAF_DOMAIN, &[]),
            merkle::node(&zeros, &zeros)
        );
    }
}

#[test]
fn merkle_goldilocks_all_three_widths_and_forgeries() {
    let g = |v: u64| Goldilocks::reduce(v);

    // Width 8: valid depth-4 tree, wrong depth / wrong index / wrong root rejected,
    // plus 4-element leaf length-extension forgery rejected by fixed-depth verify_path.
    {
        use hash_p2::goldilocks::w8::merkle;
        let d = g(42);
        let x: [Goldilocks; 4] = core::array::from_fn(|i| g((i as u64) + 1));
        let leaf0 = merkle::leaf(d, &x);
        let leaf1 = merkle::leaf(d, &[g(99)]);
        let leaf2 = merkle::leaf(d, &[g(100)]);
        let leaf3 = merkle::leaf(d, &[g(101)]);
        let n01 = merkle::node(&leaf0, &leaf1);
        let n23 = merkle::node(&leaf2, &leaf3);
        let root = merkle::node(&n01, &n23);
        let depth = 2usize;

        assert!(merkle::verify_path(&root, &leaf0, 0, &[leaf1, n23], depth));
        assert!(merkle::verify_path(&root, &leaf1, 1, &[leaf0, n23], depth));
        assert!(merkle::verify_path(&root, &leaf2, 2, &[leaf3, n01], depth));
        assert!(merkle::verify_path(&root, &leaf3, 3, &[leaf2, n01], depth));
        // Non-canonical index (>= 2^depth) rejected.
        assert!(!merkle::verify_path(&root, &leaf0, 4, &[leaf1, n23], depth));
        // Wrong depth rejected.
        assert!(!merkle::verify_path(&root, &leaf0, 0, &[leaf1, n23], 3));
        // Tampered root rejected.
        let mut bad_root = root;
        bad_root[0] = bad_root[0].add(Goldilocks::ONE);
        assert!(!merkle::verify_path(
            &bad_root,
            &leaf0,
            0,
            &[leaf1, n23],
            depth
        ));

        // Width-8 4-element forgery: hash(d, &x) == compress(&x, &[d, 4, 0, 0]).
        let forged_sib = [d, g(4), Goldilocks::ZERO, Goldilocks::ZERO];
        let forged_path = [forged_sib, leaf1, n23];
        assert_eq!(merkle::root_from_path(&x, 0, &forged_path), root);
        assert!(!merkle::verify_path(&root, &x, 0, &forged_path, depth));
        // Truncated internal node as leaf rejected by depth check.
        assert_eq!(merkle::root_from_path(&n01, 0, &[n23]), root);
        assert!(!merkle::verify_path(&root, &n01, 0, &[n23], depth));
    }

    // Width 12: NODE_DOMAIN in lane 11 separates nodes from single-block leaves, plus verify_path checks.
    {
        use hash_p2::goldilocks::w12::merkle;
        assert_ne!(merkle::LEAF_DOMAIN, merkle::NODE_DOMAIN);
        assert_ne!(merkle::LEAF_DOMAIN, Goldilocks::ZERO);
        assert_ne!(merkle::NODE_DOMAIN, Goldilocks::ZERO);

        let l0 = merkle::leaf(merkle::LEAF_DOMAIN, &[g(1), g(2)]);
        let l1 = merkle::leaf(merkle::LEAF_DOMAIN, &[g(3), g(4)]);
        let l2 = merkle::leaf(merkle::LEAF_DOMAIN, &[g(5), g(6)]);
        let l3 = merkle::leaf(merkle::LEAF_DOMAIN, &[g(7), g(8)]);
        let n01 = merkle::node(&l0, &l1);
        let n23 = merkle::node(&l2, &l3);
        let root = merkle::node(&n01, &n23);
        assert!(merkle::verify_path(&root, &l0, 0, &[l1, n23], 2));
        assert!(merkle::verify_path(&root, &l2, 2, &[l3, n01], 2));
        assert!(!merkle::verify_path(&root, &l0, 4, &[l1, n23], 2));
        assert!(!merkle::verify_path(&root, &n01, 0, &[n23], 2));
        let zeros = [Goldilocks::ZERO; 4];
        assert_ne!(
            merkle::leaf(Goldilocks::ZERO, &[]),
            merkle::node(&zeros, &zeros)
        );
        assert_ne!(
            merkle::leaf(merkle::LEAF_DOMAIN, &[]),
            merkle::node(&zeros, &zeros)
        );
    }

    // Width 16: NODE_DOMAIN in lane 15 separates nodes from single-block leaves, plus verify_path checks.
    {
        use hash_p2::goldilocks::w16::merkle;
        assert_ne!(merkle::LEAF_DOMAIN, merkle::NODE_DOMAIN);
        assert_ne!(merkle::LEAF_DOMAIN, Goldilocks::ZERO);
        assert_ne!(merkle::NODE_DOMAIN, Goldilocks::ZERO);

        let l0 = merkle::leaf(merkle::LEAF_DOMAIN, &[g(1), g(2)]);
        let l1 = merkle::leaf(merkle::LEAF_DOMAIN, &[g(3), g(4)]);
        let l2 = merkle::leaf(merkle::LEAF_DOMAIN, &[g(5), g(6)]);
        let l3 = merkle::leaf(merkle::LEAF_DOMAIN, &[g(7), g(8)]);
        let n01 = merkle::node(&l0, &l1);
        let n23 = merkle::node(&l2, &l3);
        let root = merkle::node(&n01, &n23);
        assert!(merkle::verify_path(&root, &l0, 0, &[l1, n23], 2));
        assert!(merkle::verify_path(&root, &l3, 3, &[l2, n01], 2));
        assert!(!merkle::verify_path(&root, &l0, 4, &[l1, n23], 2));
        assert!(!merkle::verify_path(&root, &n01, 0, &[n23], 2));
        let zeros = [Goldilocks::ZERO; 4];
        assert_ne!(
            merkle::leaf(Goldilocks::ZERO, &[]),
            merkle::node(&zeros, &zeros)
        );
        assert_ne!(
            merkle::leaf(merkle::LEAF_DOMAIN, &[]),
            merkle::node(&zeros, &zeros)
        );
    }
}
