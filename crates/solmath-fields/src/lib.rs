//! Small-field arithmetic for Solana programs over Mersenne-31, BabyBear,
//! KoalaBear and Goldilocks, compatible with Plonky3's fields; see
//! [`solmath-hash`](https://docs.rs/solmath-hash) for Poseidon2 hashing.
//!
#![no_std]
#![doc = include_str!("../README.md")]
#![forbid(unsafe_code)]

#[cfg(feature = "m31")]
pub mod m31;
#[cfg(feature = "m31")]
mod qm31;

// These two files are derived from the Aspis verifier, with additional public
// helpers and documentation. The only `unwrap`s convert fixed-size slices of a
// `[u8; 32]` and cannot fail.
#[cfg(feature = "m31")]
#[allow(clippy::all, clippy::unwrap_used, rustdoc::broken_intra_doc_links)]
#[rustfmt::skip]
pub mod decic;
#[cfg(feature = "m31")]
#[allow(clippy::all, clippy::unwrap_used, rustdoc::broken_intra_doc_links)]
#[rustfmt::skip]
pub mod quintic;

#[cfg(feature = "baby-bear")]
pub mod baby_bear;
#[cfg(feature = "goldilocks")]
pub mod goldilocks;
#[cfg(feature = "koala-bear")]
pub mod koala_bear;

#[cfg(feature = "baby-bear")]
pub use baby_bear::{BabyBear, BabyBearExt10, BabyBearExt4, BabyBearExt4Wide, BabyBearExt5};
#[cfg(feature = "m31")]
pub use decic::Decic;
#[cfg(feature = "goldilocks")]
pub use goldilocks::{Goldilocks, GoldilocksExt2, GoldilocksExt5};
#[cfg(feature = "koala-bear")]
pub use koala_bear::{KoalaBear, KoalaBearExt10, KoalaBearExt4, KoalaBearExt4Wide, KoalaBearExt5};
#[cfg(feature = "m31")]
pub use m31::{M31, P};
#[cfg(feature = "m31")]
pub use qm31::Qm31;
#[cfg(feature = "m31")]
pub use quintic::Quintic;
