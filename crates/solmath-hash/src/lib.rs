//! Plonky3-compatible Poseidon2 permutations, sponge hashes and Merkle path
//! helpers over Mersenne-31, BabyBear, KoalaBear and Goldilocks, tuned for
//! Solana sBPF.
//!
//! # Quick start
//!
//! ```rust
//! # #[cfg(feature = "m31")] {
//! use solmath_fields::M31;
//! use solmath_hash::poseidon2::m31::merkle;
//!
//! let left = merkle::leaf(merkle::LEAF_DOMAIN, &[M31::reduce(10), M31::reduce(20)]);
//! let right = merkle::leaf(merkle::LEAF_DOMAIN, &[M31::reduce(30)]);
//! let root = merkle::node(&left, &right);
//! assert!(merkle::verify_path(&root, &left, 0, &[right], 1));
//! # }
//! ```
//!
//! ```rust
//! # #[cfg(feature = "baby-bear")] {
//! use solmath_fields::BabyBear;
//! use solmath_hash::poseidon2::baby_bear::w24::merkle;
//!
//! let left = merkle::leaf(merkle::LEAF_DOMAIN, &[BabyBear::reduce(1), BabyBear::reduce(2)]);
//! let right = merkle::leaf(merkle::LEAF_DOMAIN, &[BabyBear::reduce(3)]);
//! let root = merkle::node(&left, &right);
//! assert!(merkle::verify_path(&root, &left, 0, &[right], 1));
//! # }
//! ```
//!
//! ```rust
//! # #[cfg(feature = "koala-bear")] {
//! use solmath_fields::KoalaBear;
//! use solmath_hash::poseidon2::koala_bear::w24::merkle;
//!
//! let left = merkle::leaf(merkle::LEAF_DOMAIN, &[KoalaBear::reduce(1), KoalaBear::reduce(2)]);
//! let right = merkle::leaf(merkle::LEAF_DOMAIN, &[KoalaBear::reduce(3)]);
//! let root = merkle::node(&left, &right);
//! assert!(merkle::verify_path(&root, &left, 0, &[right], 1));
//! # }
//! ```
//!
//! ```rust
//! # #[cfg(feature = "goldilocks")] {
//! use solmath_fields::Goldilocks;
//! use solmath_hash::poseidon2::goldilocks::w12::merkle;
//!
//! let left = merkle::leaf(merkle::LEAF_DOMAIN, &[Goldilocks::reduce(1), Goldilocks::reduce(2)]);
//! let right = merkle::leaf(merkle::LEAF_DOMAIN, &[Goldilocks::reduce(3)]);
//! let root = merkle::node(&left, &right);
//! assert!(merkle::verify_path(&root, &left, 0, &[right], 1));
//! # }
//! ```

#![no_std]
#![forbid(unsafe_code)]

pub mod poseidon2;
