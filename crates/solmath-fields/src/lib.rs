#![no_std]
#![doc = include_str!("../README.md")]
#![forbid(unsafe_code)]

mod m31;
pub mod poseidon2;
mod qm31;

// These two files are byte-identical to the ones in the Aspis verifier, whose
// Lean proofs refer to them. The only `unwrap`s convert fixed-size slices of a
// `[u8; 32]` and cannot fail.
#[allow(clippy::all, clippy::unwrap_used, rustdoc::broken_intra_doc_links)]
#[rustfmt::skip]
pub mod decic;
#[allow(clippy::all, clippy::unwrap_used, rustdoc::broken_intra_doc_links)]
#[rustfmt::skip]
pub mod quintic;

pub use decic::Decic;
pub use m31::{M31, P};
pub use qm31::Qm31;
pub use quintic::Quintic;
