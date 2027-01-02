# solmath-hash

`solmath-hash` implements Poseidon2 hashing and Merkle paths engineered for low compute-unit cost on Solana. A Poseidon2 permutation costs about a quarter of [Plonky3](https://github.com/Plonky3/Plonky3) 0.8.0's compute units on 31-bit fields and under half on Goldilocks. The library matches Plonky3's field values and Poseidon2 permutations exactly over Mersenne-31, BabyBear, KoalaBear and Goldilocks. Every one of the 56 public functions is proved correct in Lean 4 against the compiled Rust, with overflow checks off and with overflow checks on. The crate compiles under `#![no_std]` with no unsafe code or heap allocation and depends only on [`solmath-fields`](https://github.com/DJBarker87/solmath/tree/main/crates/solmath-fields).

| Operation | solmath-hash | Plonky3 0.8.0 |
|:--|--:|--:|
| BabyBear Poseidon2, width 16 | 4,624 | 19,292 |
| BabyBear Poseidon2, width 24 | 8,224 | 36,607 |
| KoalaBear Poseidon2, width 16 | 4,823 | 18,115 |
| KoalaBear Poseidon2, width 24 | 7,680 | 31,747 |
| M31 Poseidon2, width 24 | 8,575 | 35,281 |
| Goldilocks Poseidon2, width 8 | 15,838 | 33,768 |
| Goldilocks Poseidon2, width 12 | 22,677 | 48,148 |
| Goldilocks Poseidon2, width 16 | 29,047 | 63,225 |

Cells report sBPF v3 compute units with `overflow-checks` off; all eight `solmath-hash` permutation figures above are identical with `overflow-checks` on, and the [full benchmark table](#full-benchmark-table) covers both settings.

## Quick start

Add both crates to `Cargo.toml`.

```toml
[dependencies]
solmath-fields = "0.2"
solmath-hash = "0.1"
```

```rust
# #[cfg(feature = "m31")] {
use solmath_fields::M31;
use solmath_hash::poseidon2::m31::merkle;

let left = merkle::leaf(merkle::LEAF_DOMAIN, &[M31::reduce(10), M31::reduce(20)]);
let right = merkle::leaf(merkle::LEAF_DOMAIN, &[M31::reduce(30)]);
let root = merkle::node(&left, &right);
assert!(merkle::verify_path(&root, &left, 0, &[right], 1));
# }
```

BabyBear, KoalaBear and Goldilocks follow the same module structure under `solmath_hash::poseidon2`, grouped by permutation width where a field offers multiple widths.

```rust
# #[cfg(feature = "baby-bear")] {
use solmath_fields::BabyBear;
use solmath_hash::poseidon2::baby_bear::w24::merkle;

let left = merkle::leaf(merkle::LEAF_DOMAIN, &[BabyBear::reduce(1), BabyBear::reduce(2)]);
let right = merkle::leaf(merkle::LEAF_DOMAIN, &[BabyBear::reduce(3)]);
let root = merkle::node(&left, &right);
assert!(merkle::verify_path(&root, &left, 0, &[right], 1));
# }
```

```rust
# #[cfg(feature = "koala-bear")] {
use solmath_fields::KoalaBear;
use solmath_hash::poseidon2::koala_bear::w24::{hash, merkle};

let digest = hash(KoalaBear::reduce(3), &[KoalaBear::reduce(7), KoalaBear::reduce(9)]);
let sibling = merkle::leaf(merkle::LEAF_DOMAIN, &[KoalaBear::reduce(11)]);
let root = merkle::node(&digest, &sibling);
assert!(merkle::verify_path(&root, &digest, 0, &[sibling], 1));
# }
```

```rust
# #[cfg(feature = "goldilocks")] {
use solmath_fields::Goldilocks;
use solmath_hash::poseidon2::goldilocks::w12::{merkle, permute, WIDTH};

let mut state = [Goldilocks::ZERO; WIDTH];
permute(&mut state);
let left = merkle::leaf(merkle::LEAF_DOMAIN, &state[..4]);
let right = merkle::leaf(merkle::LEAF_DOMAIN, &state[4..8]);
let root = merkle::node(&left, &right);
assert!(merkle::verify_path(&root, &left, 0, &[right], 1));
# }
```

## Feature selection

Cargo enables all four field features by default. A single-field build sets `default-features = false` and selects one feature so the linked binary includes round constants for that field only.

| Feature | Modules enabled in `solmath_hash` | Pulls in |
|:--|:--|:--|
| `m31` | `poseidon2::m31` (width 24) and `merkle` | `solmath-fields/m31` |
| `baby-bear` | `poseidon2::baby_bear::{w16, w24}` and `merkle` | `solmath-fields/baby-bear` |
| `koala-bear` | `poseidon2::koala_bear::{w16, w24}` and `merkle` | `solmath-fields/koala-bear` |
| `goldilocks` | `poseidon2::goldilocks::{w8, w12, w16}` and `merkle` | `solmath-fields/goldilocks` |

Protocols calling `hash` or `compress` directly pass a distinct non-zero domain per role, separate from Merkle domains 1 and 2.

## Poseidon2 and Merkle trees

Each of the eight width modules provides `permute` and `compress`, plus sponge and Merkle helpers. Sponge `hash` and the Merkle helpers use a capacity-tagged sponge rather than Plonky3's `PaddingFreeSponge`.

- Every sponge places the domain tag in lane `RATE` and the reduced input length in `RATE + 1`.
- On 31-bit width 24 and Goldilocks widths 12 and 16, `compress` places `domain` in the final lane. Domain zero matches `TruncatedPermutation` in Plonky3 0.8.0, and `merkle` uses domains 1 and 2 for leaves and nodes.
- On 31-bit width 16 and Goldilocks width 8, two digests fill the state, so untagged `compress` always matches `TruncatedPermutation`. Because untagged compression overlaps `hash`, callers fix tree depth in `merkle::verify_path` or use a wider layout.

## Why solmath-hash is fast

On Solana sBPF every ordinary instruction costs one compute unit, including a 64-bit remainder, with no vector registers. Each Poseidon2 kernel fuses consecutive round steps, so the permutation state moves to and from stack memory less often.

- The kernels import 64-bit constants and Goldilocks helpers directly from the `lanes` modules in `solmath-fields`.
- On the 31-bit fields, final column sums reduce with a single `mod64` remainder instruction.
- On Goldilocks, `Goldilocks::from_canonical` wraps already-reduced final lanes below `P` with no release-build range branches.

The largest Poseidon2 stack frame is 648 bytes in `p2_goldilocks_w16_hash64`. Instruction counts, ELF sizes and stack frames are in [`bench/RESULTS.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/RESULTS.md).

## Program size

Linked binaries include only called functions, in all 7 measured profiles and both overflow-check settings. Linking `solmath-hash` and `solmath-fields` with all features adds 0 stripped ELF bytes when unused. Calling one Mersenne-31 multiply adds 56 bytes. The hash functions are larger because each kernel writes out every round to save compute units on each call. Cells report Anchor-profile added stripped ELF bytes for `compress` and Merkle verification, plus sBPF v3 `permute` CU.

| Field and width | `compress` bytes | Merkle path bytes | `permute` CU |
|:--|--:|--:|--:|
| M31 width 24 | 13,440 | 14,096 | 8,575 |
| BabyBear width 16 | 19,256 | 20,400 | 4,624 |
| BabyBear width 24 | 32,640 | 33,968 | 8,224 |
| KoalaBear width 16 | 15,376 | 16,520 | 4,823 |
| KoalaBear width 24 | 26,120 | 27,448 | 7,680 |
| Goldilocks width 8 | 9,008 | 9,648 | 15,838 |
| Goldilocks width 12 | 11,064 | 11,800 | 22,677 |
| Goldilocks width 16 | 12,856 | 13,688 | 29,047 |

Full tables are in `solmath-fields`'s [`bench/RESULTS.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/RESULTS.md#program-size).

## Aspis privacy pool

The [Aspis](https://github.com/DJBarker87/aspisZK) privacy pool on Solana runs this width-24 Mersenne-31 Poseidon2 code on chain. The deployed pool builds against `solmath-fields` 0.1.0, where the permutation lived before moving into `solmath-hash`. In [`bench/out/cu-overflow-off.tsv`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/out/cu-overflow-off.tsv), the permutation costs 8,575 CU against 29,826 CU for the earlier vendored Aspis permutation with checks off. On-chain runs on 1 January 2027 are recorded for [devnet](https://github.com/DJBarker87/aspisZK/blob/main/proofs/v2/DEVNET10.md) and [Edgenet](https://github.com/DJBarker87/aspisZK/blob/main/proofs/v2/EDGENET10.md).

| Operation | Network | Compute units | Transaction |
|:--|:--|--:|:--|
| Browser SOL deposit | Solana devnet | 240,980 | [`2Mzczemi…`](https://explorer.solana.com/tx/2MzczemiygXHvbDrbtWJweMwxMKfquuowzoCSd4P4nDrbBJ9wcHfkwaUKTFCsQT3Jkk1asYnVHpDTAn88heqQFkX?cluster=devnet) |
| Browser SOL deposit | Solana Edgenet | 242,285 | [`7fcd05c7…`](https://explorer.solana.com/tx/7fcd05c7b40652c307f54baed44ada68578d2ade199049a6716c2768a633be39?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| Keeper checkpoint | Solana devnet | 115,270 | [`55CHWmKV…`](https://explorer.solana.com/tx/55CHWmKVJaoyDZScnBuPxpnH4DsWYYwJkCj3uxCci9XjM7Tn9s29mLs6SxrT1FpWu5xmF1CkHKm26jLiboUh58RS?cluster=devnet) |
| Keeper checkpoint | Solana Edgenet | 114,691 | [`9d575ba1…`](https://explorer.solana.com/tx/9d575ba157f8d081396d512e06fd7e67529faa5a15c1360bcb3b11a0cf4ed323?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

## What is proved

[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate `solmath-hash` with `solmath-fields` twice, with overflow checks off and on, producing zero opaque external declarations. Lean 4 proves 46 cross-crate equalities in `DepBridge.lean` and proves all 56 public functions in both builds; see [`proofs/CHECKS-ON.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/proofs/CHECKS-ON.md). On all eight widths, Lean proves `permute` matches the Lean Poseidon2 specification and proves `compress`, sponge hashing and Merkle helpers.

- The Lean specifications read round constants from the translated Rust, with explicit internal diagonals on Mersenne-31 and Goldilocks. BabyBear and KoalaBear read `DIAG` from the translated Rust, and differential tests verify permutations and compression against Plonky3 0.8.0. Each permutation is tested against Plonky3 0.8.0 on 20,000 states per width.
- [`proofs/coverage.tsv`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/proofs/coverage.tsv) maps all 56 public functions and the 435 in `solmath-fields`. The 46 Lean modules check 491 functions and 515 theorem references per build.
- [`proofs/AXIOMS.txt`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/proofs/AXIOMS.txt) records 2,512 `#print axioms` checks. Every theorem depends only on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.
- The proofs trust the Rust compiler, the Lean 4.36.0-rc2 kernel, and the Charon and Aeneas translation and core model. The proof chain also trusts two hand-written definitions for `?` on Option in `FunsExternal.lean`.

| Module | Proved operations | Lean files |
|:--|:--|:--|
| `poseidon2::m31` | Width-24 `M31` Poseidon2 `permute`, `compress`, sponge `hash` and `merkle` helpers | `Poseidon.lean`, `Sponge.lean` |
| `poseidon2::baby_bear` | Width-16 and width-24 `BabyBear` Poseidon2 `permute`, `compress`, `hash` and `merkle` helpers | `BabyBearPoseidon2.lean` |
| `poseidon2::koala_bear` | Width-16 and width-24 `KoalaBear` Poseidon2 `permute`, `compress`, `hash` and `merkle` helpers | `KoalaBearPoseidon.lean` |
| `poseidon2::goldilocks` | Width-8, width-12 and width-16 `Goldilocks` Poseidon2 `permute`, `compress`, `hash` and `merkle` helpers | `GoldilocksPoseidon2.lean` |

From `crates/solmath-fields` in a repository checkout, run the scripts below with platform-tools v1.57, Aeneas `nightly-2026.11.10-0d21a9e` and Lean 4.36.0-rc2.

```sh
bench/run.sh PLATFORM_TOOLS_DIR
proofs/check.sh AENEAS_LEAN_DIR TOOLS_DIR
proofs/coverage.sh
```

## Compatibility

`solmath-hash` matches Plonky3 0.8.0 on all eight Poseidon2 permutations. Two-to-one `compress` matches `TruncatedPermutation` unconditionally on the three untagged widths, and at domain zero on the five tagged widths. Sponge `hash` and the `merkle` submodules use this crate's capacity-tagged sponge layout. The published crate passes 4 doctests, and 32 repository integration tests are recorded in [`bench/out/facts-0.2.0.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/out/facts-0.2.0.md).

## Full benchmark table

`crates/solmath-fields/bench/run.sh` measures `solmath-hash` and Plonky3 0.8.0 in the same sBPF v3 binary under Mollusk 0.17.1 and platform-tools v1.57. Traces and raw step counts are in [`bench/RESULTS.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/RESULTS.md) and [`bench/results.json`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/results.json). Cells show `off / on` where `overflow-checks` differs by over 0.5%.

| Operation | solmath-hash | Plonky3 0.8.0 |
|:--|--:|--:|
| BabyBear Poseidon2, width 16 | 4,624 | 19,292 / 20,960 |
| BabyBear width-16 2-to-1 compress | 4,654 | 19,346 / 21,011 |
| BabyBear width-16 hash of 8 elements | 4,785 | 19,354 / 21,021 |
| BabyBear width-16 hash of 16 elements | 9,539 | 38,689 / 42,023 |
| BabyBear width-16 hash of 64 elements | 38,063 | 154,638 / 167,968 |
| BabyBear width-16 hash of two 32-byte values | 14,395 | 58,277 / 63,273 |
| BabyBear width-16 depth-20 Merkle path | 93,246 | 386,698 / 420,001 |
| BabyBear width-16 `merkle::verify_path`, depth 20 | 93,192 | |
| BabyBear Poseidon2, width 24 | 8,224 | 36,607 / 40,316 |
| BabyBear width-24 2-to-1 compress | 8,259 | 36,692 / 40,398 |
| BabyBear width-24 hash of 8 elements | 8,398 | 36,700 / 40,411 |
| BabyBear width-24 hash of 16 elements | 8,533 | 36,747 / 40,456 |
| BabyBear width-24 hash of 64 elements | 34,003 | 146,869 / 161,713 |
| BabyBear width-24 hash of two 32-byte values | 16,990 | 73,622 / 81,048 |
| BabyBear width-24 depth-20 Merkle path | 165,363 | 734,321 / 808,514 |
| BabyBear width-24 `merkle::verify_path`, depth 20 | 165,339 | |
| KoalaBear Poseidon2, width 16 | 4,823 | 18,115 / 20,750 |
| KoalaBear width-16 2-to-1 compress | 4,853 | 18,172 / 20,809 |
| KoalaBear width-16 hash of 8 elements | 4,984 | 18,213 / 20,842 |
| KoalaBear width-16 hash of 16 elements | 9,937 | 36,377 / 41,644 |
| KoalaBear width-16 hash of 64 elements | 39,655 | 145,408 / 166,456 |
| KoalaBear width-16 hash of two 32-byte values | 14,992 | 54,885 / 62,779 |
| KoalaBear width-16 depth-20 Merkle path | 97,253 | 363,410 / 416,065 |
| KoalaBear width-16 `merkle::verify_path`, depth 20 | 97,172 | |
| KoalaBear Poseidon2, width 24 | 7,680 | 31,747 / 35,772 |
| KoalaBear width-24 2-to-1 compress | 7,715 | 31,844 / 35,876 |
| KoalaBear width-24 hash of 8 elements | 7,854 | 31,832 / 35,866 |
| KoalaBear width-24 hash of 16 elements | 7,989 | 31,902 / 35,931 |
| KoalaBear width-24 hash of 64 elements | 31,827 | 127,458 / 143,584 |
| KoalaBear width-24 hash of two 32-byte values | 15,902 | 63,997 / 72,062 |
| KoalaBear width-24 depth-20 Merkle path | 154,486 | 637,492 / 718,157 |
| KoalaBear width-24 `merkle::verify_path`, depth 20 | 154,459 | |
| M31 Poseidon2, width 24 | 8,575 | 35,281 / 37,811 |
| M31 width-24 2-to-1 compress | 8,614 | 35,379 / 37,909 |
| M31 width-24 hash of 8 elements | 8,749 | 35,333 / 37,863 |
| M31 width-24 hash of 16 elements | 17,454 | 70,674 / 75,734 |
| M31 width-24 hash of 64 elements | 43,977 | 176,690 / 189,340 |
| M31 width-24 hash of two 32-byte values | 17,692 | 71,153 / 76,213 |
| M31 width-24 depth-20 Merkle path | 172,592 | 707,592 / 758,232 |
| M31 width-24 `merkle::verify_path`, depth 20 | 172,541 | |
| Goldilocks Poseidon2, width 8 | 15,838 | 33,768 / 36,257 |
| Goldilocks width-8 2-to-1 compress | 15,866 | 33,783 / 36,279 |
| Goldilocks width-8 hash of 8 elements | 31,831 | 67,615 / 72,596 |
| Goldilocks width-8 hash of 16 elements | 63,630 | 135,185 / 145,160 |
| Goldilocks width-8 hash of 64 elements | 254,484 | 540,547 / 580,434 |
| Goldilocks width-8 hash of two 32-byte values | 47,783 | 101,609 / 109,074 |
| Goldilocks width-8 depth-20 Merkle path | 317,062 | 676,198 / 726,081 |
| Goldilocks width-8 `merkle::verify_path`, depth 20 | 317,067 | |
| Goldilocks Poseidon2, width 12 | 22,677 | 48,148 / 51,481 |
| Goldilocks width-12 2-to-1 compress | 22,715 | 48,197 / 51,527 |
| Goldilocks width-12 hash of 8 elements | 22,865 | 48,246 / 51,581 |
| Goldilocks width-12 hash of 16 elements | 45,696 | 96,438 / 103,104 |
| Goldilocks width-12 hash of 64 elements | 182,619 | 385,508 / 412,179 |
| Goldilocks width-12 hash of two 32-byte values | 45,677 | 96,578 / 103,252 |
| Goldilocks width-12 depth-20 Merkle path | 454,143 | 964,586 / 1,031,273 |
| Goldilocks width-12 `merkle::verify_path`, depth 20 | 454,407 | |
| Goldilocks Poseidon2, width 16 | 29,047 | 63,225 / 67,753 |
| Goldilocks width-16 2-to-1 compress | 29,108 | 63,242 / 67,774 |
| Goldilocks width-16 hash of 8 elements | 29,235 | 63,331 / 67,859 |
| Goldilocks width-16 hash of 16 elements | 58,415 | 126,564 / 135,610 |
| Goldilocks width-16 hash of 64 elements | 175,555 | 379,614 / 406,776 |
| Goldilocks width-16 hash of two 32-byte values | 29,393 | 63,510 / 68,050 |
| Goldilocks width-16 depth-20 Merkle path | 581,878 | 1,266,266 / 1,356,828 |
| Goldilocks width-16 `merkle::verify_path`, depth 20 | 581,785 | |

## Licence

`solmath-hash` is a companion crate in [SolMath](https://github.com/DJBarker87/solmath), licensed under [MIT](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-hash/LICENSE-MIT) or [Apache-2.0](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-hash/LICENSE-APACHE), with [Plonky3](https://github.com/Plonky3/Plonky3) Poseidon2 constants.
