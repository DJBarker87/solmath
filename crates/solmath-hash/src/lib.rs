//! Poseidon2 permutations matching Plonky3 0.8.0, plus two-to-one compression,
//! sponge hashing and Merkle paths for Solana programs over four small fields,
//! built on [`solmath-fields`](https://docs.rs/solmath-fields).
//!
#![no_std]
#![doc = include_str!("../README.md")]
#![forbid(unsafe_code)]

pub mod poseidon2;
