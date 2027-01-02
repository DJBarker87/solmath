# `solmath-fields` 0.2.0 and `solmath-hash` 0.1.0 split fact sheet

This document is the single fact sheet for releasing `solmath-fields` 0.2.0 and
`solmath-hash` 0.1.0 together on branch `solmath-hash-split`, after merging the
one-crate prose commit `79bbbee`, promoting a public unreduced-lane tier and
canonical constructors in `solmath-fields`, deleting all duplicated constants
and Goldilocks helpers from `solmath-hash`, and re-running translation, Lean 4
proofs, CI gates, benchmarks, and size and stack checks.

## 1. Crate layout

| Property | `solmath-fields` | `solmath-hash` |
|---|---|---|
| Path | `crates/solmath-fields` | `crates/solmath-hash` |
| Version | `0.2.0` | `0.1.0` |
| Edition / MSRV | `2021` / `1.79` | `2021` / `1.79` |
| Crate attributes | `#![no_std]`, `#![forbid(unsafe_code)]`, no heap | `#![no_std]`, `#![forbid(unsafe_code)]`, no heap |
| Runtime dependencies | none | `solmath-fields = { path = "../solmath-fields", version = "0.2.0", default-features = false }` |
| Features | `default = ["m31", "baby-bear", "koala-bear", "goldilocks"]`; `m31`, `baby-bear`, `koala-bear`, `goldilocks` | `default = ["m31", "baby-bear", "koala-bear", "goldilocks"]`; `m31 = ["solmath-fields/m31"]`, `baby-bear = ["solmath-fields/baby-bear"]`, `koala-bear = ["solmath-fields/koala-bear"]`, `goldilocks = ["solmath-fields/goldilocks"]` |
| Removed from `solmath-fields` | `poseidon2` feature, `src/poseidon2.rs`, `src/{baby_bear,koala_bear,goldilocks}/poseidon2.rs` | moved into `src/poseidon2/{mod,m31,baby_bear,koala_bear,goldilocks}.rs` |
| Public functions (proved in both overflow settings) | `435` | `56` |

## 2. Public item map for both crates

### `solmath-fields` 0.2.0 public item counts (14 `pub mod`, 30 `pub struct`, 10 `pub type`, 70 `pub const`, 15 `pub use`, 435 `pub fn`)

| Module | `pub fn` | `pub struct` | `pub type` | `pub const` | `pub use` |
|---|---:|---:|---:|---:|---:|
| `(root)` (`src/lib.rs`) | 0 | 0 | 0 | 0 | 7 |
| `m31` | 21 | 1 | 0 | 3 | 0 |
| `m31::lanes` | 0 | 0 | 0 | 1 | 1 |
| `qm31` | 12 | 1 | 0 | 2 | 0 |
| `quintic` | 49 | 5 | 0 | 7 | 0 |
| `decic` | 25 | 2 | 0 | 3 | 0 |
| `baby_bear` | 49 | 3 | 4 | 9 | 2 |
| `baby_bear::lanes` | 0 | 0 | 0 | 1 | 1 |
| `baby_bear::quintic` | 51 | 4 | 0 | 9 | 0 |
| `baby_bear::decic` | 30 | 2 | 0 | 4 | 0 |
| `koala_bear` | 49 | 3 | 4 | 9 | 2 |
| `koala_bear::lanes` | 0 | 0 | 0 | 1 | 1 |
| `koala_bear::quintic` | 51 | 4 | 0 | 7 | 0 |
| `koala_bear::decic` | 30 | 2 | 0 | 4 | 0 |
| `goldilocks` | 58 | 3 | 2 | 9 | 0 |
| `goldilocks::lanes` | 10 | 0 | 0 | 1 | 1 |
| **Total** | **435** | **30** | **10** | **70** | **15** |

Root `pub use` re-exports in `solmath_fields`: `M31`, `P`, `Qm31`, `Quintic`,
`Decic`, `BabyBear`, `BabyBearExt4`, `BabyBearExt4Wide`, `BabyBearExt5`,
`BabyBearExt10`, `KoalaBear`, `KoalaBearExt4`, `KoalaBearExt4Wide`,
`KoalaBearExt5`, `KoalaBearExt10`, `Goldilocks`, `GoldilocksExt2`,
`GoldilocksExt5` (grouped across 7 `pub use` items in `src/lib.rs`). The `m31`
module is now `pub mod m31` so `solmath_fields::m31::lanes` matches
`baby_bear::lanes`, `koala_bear::lanes`, and `goldilocks::lanes`, while
`solmath_fields::{M31, P}` remain re-exported at the crate root.

### `solmath-hash` 0.1.0 public item counts (20 `pub mod`, 0 `pub struct`, 8 `pub type`, 34 `pub const`, 7 `pub use`, 56 `pub fn`)

| Module | `pub fn` | `pub type` | `pub const` | `pub use` |
|---|---:|---:|---:|---:|
| `poseidon2::m31` | 3 | 1 | 3 | 0 |
| `poseidon2::m31::merkle` | 4 | 0 | 2 | 0 |
| `poseidon2::baby_bear` | 0 | 0 | 0 | 2 |
| `poseidon2::baby_bear::w16` | 3 | 1 | 3 | 0 |
| `poseidon2::baby_bear::w16::merkle` | 4 | 0 | 0 | 0 |
| `poseidon2::baby_bear::w24` | 3 | 1 | 3 | 0 |
| `poseidon2::baby_bear::w24::merkle` | 4 | 0 | 2 | 0 |
| `poseidon2::koala_bear` | 0 | 0 | 0 | 2 |
| `poseidon2::koala_bear::w16` | 3 | 1 | 3 | 0 |
| `poseidon2::koala_bear::w16::merkle` | 4 | 0 | 0 | 0 |
| `poseidon2::koala_bear::w24` | 3 | 1 | 3 | 0 |
| `poseidon2::koala_bear::w24::merkle` | 4 | 0 | 2 | 0 |
| `poseidon2::goldilocks` | 0 | 0 | 0 | 3 |
| `poseidon2::goldilocks::w8` | 3 | 1 | 3 | 0 |
| `poseidon2::goldilocks::w8::merkle` | 4 | 0 | 0 | 0 |
| `poseidon2::goldilocks::w12` | 3 | 1 | 3 | 0 |
| `poseidon2::goldilocks::w12::merkle` | 4 | 0 | 2 | 0 |
| `poseidon2::goldilocks::w16` | 3 | 1 | 3 | 0 |
| `poseidon2::goldilocks::w16::merkle` | 4 | 0 | 2 | 0 |
| **Total** | **56** | **8** | **34** | **7** |

### Moved Poseidon2 path map (105 moved items: 56 functions, 34 constants, 8 type aliases, 7 `pub use`)

| Field / widths | Old prefix (`solmath_fields`) | New prefix (`solmath_hash`) | Items |
|---|---|---|---|
| M31 (width 24) | `solmath_fields::poseidon2` | `solmath_hash::poseidon2::m31` | `WIDTH`, `RATE`, `DIGEST`, `Digest`, `permute`, `compress`, `hash`, `merkle::{LEAF_DOMAIN, NODE_DOMAIN, leaf, node, root_from_path, verify_path}` (13 items) |
| BabyBear (widths 16, 24) | `solmath_fields::baby_bear::poseidon2` | `solmath_hash::poseidon2::baby_bear` | `permute_16`, `permute_24`, `w16::{WIDTH, RATE, DIGEST, Digest, permute, compress, hash, merkle::{leaf, node, root_from_path, verify_path}}`, `w24::{WIDTH, RATE, DIGEST, Digest, permute, compress, hash, merkle::{LEAF_DOMAIN, NODE_DOMAIN, leaf, node, root_from_path, verify_path}}` (26 items) |
| KoalaBear (widths 16, 24) | `solmath_fields::koala_bear::poseidon2` | `solmath_hash::poseidon2::koala_bear` | `permute_16`, `permute_24`, `w16::{WIDTH, RATE, DIGEST, Digest, permute, compress, hash, merkle::{leaf, node, root_from_path, verify_path}}`, `w24::{WIDTH, RATE, DIGEST, Digest, permute, compress, hash, merkle::{LEAF_DOMAIN, NODE_DOMAIN, leaf, node, root_from_path, verify_path}}` (26 items) |
| Goldilocks (widths 8, 12, 16) | `solmath_fields::goldilocks::poseidon2` | `solmath_hash::poseidon2::goldilocks` | `permute_8`, `permute_12`, `permute_16`, `w8::{WIDTH, RATE, DIGEST, Digest, permute, compress, hash, merkle::{leaf, node, root_from_path, verify_path}}`, `w12::{WIDTH, RATE, DIGEST, Digest, permute, compress, hash, merkle::{LEAF_DOMAIN, NODE_DOMAIN, leaf, node, root_from_path, verify_path}}`, `w16::{WIDTH, RATE, DIGEST, Digest, permute, compress, hash, merkle::{LEAF_DOMAIN, NODE_DOMAIN, leaf, node, root_from_path, verify_path}}` (40 items) |

## 3. Public lane tier and canonical constructors in `solmath-fields`

Every duplicated helper and restated constant was deleted from `solmath-hash`
(about 120 lines in `goldilocks.rs` and five restated `P64` definitions across
`m31.rs`, `baby_bear.rs`, and `koala_bear.rs`). `solmath-hash` now imports all
lane primitives from `solmath-fields`'s public `lanes` modules and builds final
Goldilocks outputs with `Goldilocks::from_canonical`. No `#[doc(hidden)]` items
exist in either crate.

### Constants in `<field>::lanes`

| Path | Type | Value |
|---|---|---|
| `solmath_fields::m31::lanes::P` | `u32` (re-export) | `0x7fff_ffff` (`2^31 - 1`) |
| `solmath_fields::m31::lanes::P64` | `u64` | `0x7fff_ffff` (`P as u64`) |
| `solmath_fields::baby_bear::lanes::P` | `u32` (re-export) | `0x7800_0001` (`15 * 2^27 + 1`) |
| `solmath_fields::baby_bear::lanes::P64` | `u64` | `0x7800_0001` (`P as u64`) |
| `solmath_fields::koala_bear::lanes::P` | `u32` (re-export) | `0x7f00_0001` (`2^31 - 2^24 + 1`) |
| `solmath_fields::koala_bear::lanes::P64` | `u64` | `0x7f00_0001` (`P as u64`) |
| `solmath_fields::goldilocks::lanes::P` | `u64` (re-export) | `0xFFFF_FFFF_0000_0001` (`2^64 - 2^32 + 1`) |
| `solmath_fields::goldilocks::lanes::EPS` | `u64` | `0xFFFF_FFFF` (`2^64 - P = 2^32 - 1`) |

### New public functions and their exact proved input and output ranges (+14 functions)

Every function below has a doctest, a `coverage.tsv` row, a Lean 4 theorem in
both `overflow-checks=off` and `overflow-checks=on`, and a `#print axioms`
entry in `proofs/AXIOMS.txt`.

| Public function | Input range | Output range and congruence | Lean theorem (`SolmathFields.Correct.*`) |
|---|---|---|---|
| `M31::from_canonical(x: u32) -> M31` | `x < P` (`[0, 2^31 - 1)`) | canonical `M31` in `[0, P)` with `r.get() == x` (`debug_assert!(x < P)`) | `from_canonical_correct` |
| `BabyBear::from_canonical(x: u32) -> BabyBear` | `x < P` (`[0, 15 * 2^27 + 1)`) | canonical `BabyBear` in `[0, P)` with `r.get() == x` (`debug_assert!(x < P)`) | `BabyBear.from_canonical_correct` |
| `KoalaBear::from_canonical(x: u32) -> KoalaBear` | `x < P` (`[0, 2^31 - 2^24 + 1)`) | canonical `KoalaBear` in `[0, P)` with `r.get() == x` (`debug_assert!(x < P)`) | `KoalaBear.from_canonical_correct` |
| `Goldilocks::from_canonical(x: u64) -> Goldilocks` | `x < P` (`[0, 2^64 - 2^32 + 1)`) | canonical `Goldilocks` in `[0, P)` with `r.get() == x` (`debug_assert!(x < P)`) | `Goldilocks.from_canonical_correct` |
| `goldilocks::lanes::add_raw(a: u64, b: u64) -> u64` | `a < P`, `b < P` | canonical residue in `[0, P)`, `r ≡ a + b (mod P)` | `Goldilocks.add_raw_correct` |
| `goldilocks::lanes::sub_raw(a: u64, b: u64) -> u64` | `a <= P`, `b <= P` | in `[0, P]` (strictly `< P` whenever `a < P`), `r ≡ a - b (mod P)` | `Goldilocks.sub_raw_bounded` |
| `goldilocks::lanes::mul_wide(a: u64, b: u64) -> (u64, u64)` | any `a, b` in `[0, 2^64)` | `(lo, hi)` in `[0, 2^64)^2` with `lo + hi * 2^64 = a * b` | `Goldilocks.mul_wide_correct` |
| `goldilocks::lanes::square_wide(a: u64) -> (u64, u64)` | any `a` in `[0, 2^64)` | `(lo, hi)` in `[0, 2^64)^2` with `lo + hi * 2^64 = a^2` | `Goldilocks.square_wide_correct` |
| `goldilocks::lanes::reduce_wide(lo: u64, hi: u64) -> u64` | any `lo, hi` in `[0, 2^64)` | canonical residue in `[0, P)`, `r ≡ lo + hi * 2^64 (mod P)` | `Goldilocks.reduce_wide_correct` |
| `goldilocks::lanes::reduce_wide_lazy(lo: u64, hi: u64) -> u64` | any `lo, hi` in `[0, 2^64)` | representative in `[0, 2^64)`, `r ≡ lo + hi * 2^64 (mod P)` | `Goldilocks.reduce_wide_lazy_correct` |
| `goldilocks::lanes::mul_raw(a: u64, b: u64) -> u64` | any `a, b` in `[0, 2^64)` | canonical residue in `[0, P)`, `r ≡ a * b (mod P)` | `Goldilocks.mul_raw_correct` |
| `goldilocks::lanes::square_raw(a: u64) -> u64` | any `a` in `[0, 2^64)` | canonical residue in `[0, P)`, `r ≡ a^2 (mod P)` | `Goldilocks.square_raw_correct` |
| `goldilocks::lanes::mul_lazy(a: u64, b: u64) -> u64` | any `a, b` in `[0, 2^64)` | representative in `[0, 2^64)`, `r ≡ a * b (mod P)` | `Goldilocks.mul_lazy_correct` |
| `goldilocks::lanes::square_lazy(a: u64) -> u64` | any `a` in `[0, 2^64)` | representative in `[0, 2^64)`, `r ≡ a^2 (mod P)` | `Goldilocks.square_lazy_correct` |

### Why `from_canonical` was chosen

On M31, BabyBear, and KoalaBear, the final store of every Poseidon2 permutation
reduces an unreduced 64-bit column sum with `T::reduce(x)` (`x % P64`), which
already compiles to the same single `mod64` instruction across the crate
boundary. On Goldilocks, the final `s[i]` lanes are already canonical (`< P`)
from `sub_raw`, so calling `Goldilocks::reduce(s[i])` inserted an untaken
`jge r3, P` branch per lane and prevented LLVM from lowering the final `w12`
and `w16` stores to `sol_memcpy_`. Adding `from_canonical` on all four prime
fields (`M31`, `BabyBear`, `KoalaBear`, `Goldilocks`) provides a uniform,
safe-Rust constructor (`debug_assert!(x < P); Self(x)`) that documents the
caller canonicality contract (stating explicitly that violating `x < P` in
release builds can produce wrong field results, never memory unsafety), panics
in debug builds (verified by four `#[should_panic]` tests in
`crates/solmath-fields/tests/contracts.rs`), and compiles to zero instructions
in release builds and in Charon's release MIR (`ok x`).

## 4. Formal verification, translation, and coverage (proved)

One Lean 4 project (`crates/solmath-fields/proofs/`) covers both crates with
zero opaque externals for `solmath-hash` and zero non-standard axioms.

### Coverage old vs new

| Metric | Previous (`c275ffb`) | Current | Delta |
|---|---:|---:|---:|
| `solmath-fields` public functions | `421 / 421` | `435 / 435` | `+14` |
| `solmath-hash` public functions | `56 / 56` | `56 / 56` | `0` |
| Total public functions (both overflow settings) | `477 / 477` | `491 / 491` | `+14` |
| Checked theorems (`Checked*.lean`) | `501` | `515` | `+14` |
| `SolmathFields` translated defs (`changed` off vs on) | `1,210` (`107`) | `1,214` (`107`) | `+4` (`0`) |
| `SolmathHash` translated defs (`changed` off vs on) | `470` (`50`) | `465` (`50`) | `-5` (`0`) |
| `DepBridge.lean` total theorems | `51` (`36` shared + `15` duplicate) | `46` (`46` shared + `0` duplicate) | `-5` (`-15` duplicates) |
| `Refine*.lean` generated equalities (+ `CheckedQm31`) | `1,422` (`+1`) | `1,422` (`+1`) | `0` |
| `proofs/AXIOMS.txt` `#print axioms` lines | `2,485` | `2,512` | `+27` |
| `SolmathHash` opaque externals | `0` | `0` | `0` |
| Lean proof files checked by `coverage.sh` (free of `sorry`/`axiom`/`native_decide`/`admit`) | `46` | `46` | `0` |

`proofs/AXIOMS.txt` SHA-256:
`700b6da8fc0c44390f945fbc71ae3373dbf916aff15bd3960817f0cb1a547864` (every entry
uses only subsets of `{propext, Classical.choice, Quot.sound}`).

### Full Lean proof replay receipt (`BUILD_HOST`, capped scope)

- Scope: `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`
- Command: `crates/solmath-fields/proofs/check.sh AENEAS_LEAN_DIR TOOLS_DIR --update-axioms`
- Toolchain: Aeneas `nightly-2026.11.10-0d21a9e`, Rust `nightly-2026-09-17`, Lean `4.36.0-rc2`
- Result: exit `0` (`all proofs checked`; all `46` Lean modules checked at `-j1` with `timeout 900`, all `46` passed on attempt `1`)
- Elapsed wall time: `38:09.47` (`2,289.47 s`; user `2,207.48 s`, sys `65.28 s`)
  - Translation phase: `381.48 s` (`SolmathFields` off) + `420.92 s` (`SolmathFields` on) + `35.95 s` (`SolmathHash` off) + `23.97 s` (`SolmathHash` on) = `862.32 s`
- Peak RSS: `5,636,204 KiB` (`5.38 GiB`)
- Swaps: `0`

## 5. Benchmarks, size, stack, and differential gates (measured)

All sBPF measurements ran on `BUILD_HOST` in capped scopes (`MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`) with Anza `platform-tools` v1.57 (`sbpfv3-solana-solana`) and Mollusk 0.17.1 against the committed baseline tables in `crates/solmath-fields/bench/out/`.

### 517-row benchmark diff (both overflow settings)

| Setting | Baseline file | Rows compared | Exact `0.00` CU delta | Differing rows | Wall time / Peak RSS |
|---|---|---:|---:|---:|---|
| `overflow-checks=false` | `crates/solmath-fields/bench/out/cu-overflow-off.tsv` | `517` | `517` | `0` | `74.22 s` / `380,732 KiB` |
| `overflow-checks=true` | `crates/solmath-fields/bench/out/cu-overflow-on.tsv` | `517` | `517` | `0` | `56.84 s` / `381,988 KiB` |

Every Goldilocks Poseidon2 row (`p2.glw8.*`, `p2.glw12.*`, `p2.glw16.*`, 24
rows per setting) returned to `0.00` CU delta (`p2.glw8.perm = 15,838.00`,
`p2.glw12.perm = 22,676.75`, `p2.glw16.perm = 29,046.62`).

### Binary size comparison (`bench/size.sh` vs `bench/out/size.tsv`, bytes)

| Feature set | File (base -> split) | `.text` (base -> split) | `.rodata` (base -> split) |
|---|---:|---:|---:|
| `none` | `800 -> 800 (0)` | `16 -> 16 (0)` | `8 -> 8 (0)` |
| `m31` | `2,944 -> 2,944 (0)` | `2,072 -> 2,072 (0)` | `8 -> 8 (0)` |
| `m31 poseidon2` | `17,560 -> 17,600 (+40)` | `14,800 -> 14,800 (0)` | `864 -> 864 (0)` |
| `baby-bear` | `3,560 -> 3,560 (0)` | `2,776 -> 2,776 (0)` | `8 -> 8 (0)` |
| `baby-bear poseidon2` | `59,408 -> 59,304 (-104)` | `55,000 -> 55,000 (0)` | `8 -> 8 (0)` |
| `koala-bear` | `3,072 -> 3,072 (0)` | `2,192 -> 2,192 (0)` | `8 -> 8 (0)` |
| `koala-bear poseidon2` | `48,632 -> 48,560 (-72)` | `44,056 -> 44,056 (0)` | `8 -> 8 (0)` |
| `goldilocks` | `42,088 -> 42,088 (0)` | `41,120 -> 41,120 (0)` | `8 -> 8 (0)` |
| `goldilocks poseidon2` | `77,200 -> 77,168 (-32)` | `71,768 -> 71,768 (0)` | `2,312 -> 2,312 (0)` |

All nine feature sets match baseline `.text` and `.rodata` to the exact byte
(`goldilocks poseidon2` `.text` is `71,768` B; total ELF is `32` bytes smaller
than baseline).

### Differential and stack checks

- `runner diff` on `bench_program.so` (`overflow-checks=false`): exit `0`, all
  six differential suites passed (`sbpf-stark-preview`, `ed25519-pokos`,
  `aten-constraints`, `zqash-core`, `audren-stark-core`,
  `zk9-solana-withdraw-arithmetic`).
- `bench/stack` (`sbpfv3-solana-solana`, `-Z emit-stack-sizes`): exit `0`
  (`4.03 s`, `202,868 KiB` RSS), `251` rows in `stack.tsv`, maximum stack frame
  unchanged at `800` B in `bb5_batch_inv_into` (`648` B in
  `p2_goldilocks_w16_hash64`, `616` B in `p2_goldilocks_w12_hash64`). Note that
  `bench/stack.py` filters `(own frame)` rows on `solmath_fields::`, so
  `solmath_hash::` internal helpers do not appear as separate `(own frame)` rows
  while all `probe_*` Poseidon2 symbols remain measured.

### Comparison table source files

All numbers quoted in the README and CHANGELOG comparison tables come from these
repository files:

- `crates/solmath-fields/bench/out/cu-overflow-off.tsv` (517 rows, `overflow-checks=false`)
- `crates/solmath-fields/bench/out/cu-overflow-on.tsv` (517 rows, `overflow-checks=true`)
- `crates/solmath-fields/bench/out/size.tsv` (9 feature combinations)
- `crates/solmath-fields/bench/out/stack.tsv` (stack-frame probe)
- `crates/solmath-fields/bench/out/profile.txt` (opcode instruction profiles)
- `crates/solmath-fields/bench/out/facts-0.2.0.md` and `crates/solmath-fields/bench/out/TABLES.md` (derived comparison summaries)
- `crates/solmath-fields/bench/results.json` and `crates/solmath-fields/bench/RESULTS.md` (combined report)
- `crates/solmath-fields/bench/standings.py` and `crates/solmath-fields/bench/make_results.py` (table generators)

## 6. Rust CI gates (both crates)

| Gate | `solmath-fields` | `solmath-hash` |
|---|---|---|
| Release tests + doctests (`-C overflow-checks=off`) | exit `0` (`70` integration tests + `1` ignored, `68` doctests) | exit `0` (`32` integration tests, `4` doctests) |
| Release tests + doctests (`-C overflow-checks=on`) | exit `0` (`70` integration tests + `1` ignored, `68` doctests) | exit `0` (`32` integration tests, `4` doctests) |
| Debug `from_canonical` `debug_assert!` contract tests | exit `0` (`5/5` passed, including `4` `#[should_panic]` checks on `x == P`) | n/a |
| Feature matrix (`scripts/feature-matrix.sh`, 7 sets) | exit `0` (`7/7`) | exit `0` (`7/7`) |
| Clippy (`--lib --all-features`, CI `-D` flags) | exit `0` | exit `0` |
| `RUSTDOCFLAGS="-D warnings" cargo doc --all-features --no-deps` | exit `0` | exit `0` |
| `no_std` target (`--lib --all-features --target thumbv7em-none-eabihf`) | exit `0` | exit `0` |
| MSRV `cargo +1.79.0 check --lib --all-features` (`BUILD_HOST`) | exit `0` (`0.43 s`, `132,704 KiB` RSS) | exit `0` (`0.52 s`, `132,176 KiB` RSS) |
| `cargo package` | exit `0` (`24` files, `744.8 KiB` / `129.9 KiB` compressed, verified) | `--no-verify --list` exit `0` (`17` files; verification waits on `solmath-fields = "0.2.0"` on crates.io) |

### Package file lists

`crates/solmath-fields` (`24` files, verified): `.cargo_vcs_info.json`,
`Cargo.lock`, `Cargo.toml`, `Cargo.toml.orig`, `LICENSE-APACHE`, `LICENSE-MIT`,
`README.md`, `src/baby_bear/decic.rs`, `src/baby_bear/mod.rs`,
`src/baby_bear/quintic.rs`, `src/decic.rs`, `src/goldilocks/mod.rs`,
`src/koala_bear/decic.rs`, `src/koala_bear/mod.rs`, `src/koala_bear/quintic.rs`,
`src/lib.rs`, `src/m31.rs`, `src/qm31.rs`, `src/quintic.rs`,
`tests/contracts.rs`, `tests/differential.rs`, `tests/ext5_ext10.rs`,
`tests/m31_opt.rs`, `tests/review2.rs`.

`crates/solmath-hash` (`17` files, `--no-verify --list`; add `README.md` to
`Cargo.toml` `readme` and `include` once written): `.cargo_vcs_info.json`,
`Cargo.lock`, `Cargo.toml`, `Cargo.toml.orig`, `LICENSE-APACHE`, `LICENSE-MIT`,
`src/lib.rs`, `src/poseidon2/baby_bear.rs`, `src/poseidon2/goldilocks.rs`,
`src/poseidon2/koala_bear.rs`, `src/poseidon2/m31.rs`, `src/poseidon2/mod.rs`,
`tests/contracts.rs`, `tests/differential.rs`, `tests/domain_separation.rs`,
`tests/m31_opt.rs`, `tests/review2.rs`.

## 7. Prose to move

Commit `79bbbee` was merged intact into this branch; none of `README.md`,
`crates/solmath-fields/README.md`, or `CHANGELOG.md` has been rewritten yet.
The tables below list every paragraph, bullet, table, table row, and code
example that describes Poseidon2, sponge hashing, or Merkle trees (and therefore
moves to `crates/solmath-hash/README.md` or splits across the two crates),
together with every code-example import path and numeric count that changes.

### `README.md` (repository root)

| Lines | Current content | Action for prose writer |
|---|---|---|
| `32-46` | Section `## Companion crate` describes `solmath-fields` alone as containing both small-field arithmetic and eight Poseidon2 permutations, sponge hashing, and Merkle helpers; cites `129 / 9 / 142` standings and `477` public functions; notes `solmath` links no field code or Poseidon2 round constants. | Update to name both companion crates (`solmath-fields` 0.2.0 and `solmath-hash` 0.1.0), split the function count (`435` in `solmath-fields`, `56` in `solmath-hash`, `491` combined), and note that `solmath` depends on neither crate. |

### `crates/solmath-fields/README.md`

| Lines | Current content | Action for prose writer |
|---|---|---|
| `3` | Opening paragraph: combines field arithmetic and Poseidon2 ("small-field arithmetic and Poseidon2", "Multiplication and Poseidon2 on Mersenne-31, BabyBear and KoalaBear...", "Goldilocks Poseidon2 runs in about half", `129/9/142`, `477` public functions). | Keep field arithmetic claims in `crates/solmath-fields/README.md` (updating to `435` public functions and pointing to `solmath-hash` for Poseidon2); move the Poseidon2 opening sentences to `crates/solmath-hash/README.md` (`56` public functions). |
| `16-20` | Headline benchmark table rows: `M31 Poseidon2, width 24` (`8,575` vs `35,281`), `BabyBear Poseidon2, width 16` (`4,624` vs `19,292`), `BabyBear Poseidon2, width 24` (`8,224` vs `36,607`), `KoalaBear Poseidon2, width 16` (`4,823` vs `18,115`), `KoalaBear Poseidon2, width 24` (`7,680` vs `31,747`). | Move these 5 rows to `crates/solmath-hash/README.md`. |
| `26-36` | Quick-start code example (currently gated on `#[cfg(all(feature = "m31", feature = "poseidon2"))]`, calling `merkle::leaf`, `merkle::node`, `merkle::verify_path`). | Move this Merkle quick-start example to `crates/solmath-hash/README.md` (with updated import paths below), and replace `crates/solmath-fields/README.md` lines `26-36` with a field-arithmetic quick-start example. |
| `38` | Feature-selection paragraph: mentions `poseidon2` enabled by default, adding `poseidon2` when hashing, and domain values for `hash` / `compress` / `merkle`. | Remove `poseidon2` and domain-tag guidance from `crates/solmath-fields/README.md` (default features are now the four field features only); move the feature and domain-separation guidance to `crates/solmath-hash/README.md`. |
| `42` | Goldilocks intro paragraph: first sentence lists "and width-8, width-12 and width-16 Poseidon2 permutations matching Plonky3 0.8.0". | Trim Poseidon2 from this sentence in `crates/solmath-fields/README.md`; move the Goldilocks Poseidon2 summary to `crates/solmath-hash/README.md`. |
| `57-59` | Goldilocks benchmark table rows: `p2.glw8.perm` (`15,838`), `p2.glw12.perm` (`22,676.75`), `p2.glw16.perm` (`29,046.62`). | Move these 3 rows to `crates/solmath-hash/README.md`. |
| `75` | Speed bullet: "Poseidon2 fuses consecutive round steps so the permutation state moves to and from stack memory less often." | Move this bullet to `crates/solmath-hash/README.md`. |
| `98-100` | Entire section `## Poseidon2 and Merkle trees` (paragraph covering all eight widths, `permute`, `compress`, capacity-tagged `hash`, `merkle::LEAF_DOMAIN` / `NODE_DOMAIN`, Plonky3 `TruncatedPermutation`, and untagged overlap on BabyBear w16, KoalaBear w16, Goldilocks w8). | Move entire section to `crates/solmath-hash/README.md`. |
| `102-104` | Section `## Aspis privacy pool`: first sentence is about `solmath-fields` (`quintic`, `decic`); sentences 2-4 describe the Aspis pool built on `solmath_fields::poseidon2` (8,575 CU vs 29,826 CU; devnet and Edgenet deposit and checkpoint CU transactions). | Keep the provenance sentence in `crates/solmath-fields/README.md` and move (or cross-reference) the Poseidon2 permutation and Aspis pool CU sentences in `crates/solmath-hash/README.md`, updating the module path from `solmath_fields::poseidon2` to `solmath_hash::poseidon2::m31`. |
| `108` | Paragraph under `## What is proved`: combines field and Poseidon2 counts (`477` public functions, `501` theorem references, `2,442` `#print axioms` checks), describes all eight Poseidon2 widths, round constants, and internal diagonals, and states the 20,000-state permutation and `compress` Plonky3 tests. | Split across the two READMEs: `solmath-fields` has `435` public functions (`459` theorem references per setting, including the `lanes` tier and `from_canonical`) and `solmath-hash` has `56` public functions (`56` theorem references per setting, zero opaque externals via `--include solmath_fields` and `DepBridge.lean`), with `491` public functions, `515` checked theorems, and `2,512` `#print axioms` checks across the combined proof suite. Move the Poseidon2 specification, round-constant, diagonal, and differential-test sentences to `crates/solmath-hash/README.md`. |
| `115, 118, 121, 123` | Four Poseidon2 rows of the proof-module table (`poseidon2`, `baby_bear::poseidon2`, `koala_bear::poseidon2`, `goldilocks::poseidon2`). | Move these 4 rows to `crates/solmath-hash/README.md` (with updated module paths `poseidon2::m31`, `poseidon2::baby_bear`, `poseidon2::koala_bear`, `poseidon2::goldilocks`); update the `m31`, `baby_bear`, `koala_bear`, `goldilocks` rows in `crates/solmath-fields/README.md` to mention `from_canonical` and `lanes`. |
| `135` | `## Compatibility` paragraph: mixes field and Poseidon2 Plonky3 compatibility, combined test counts (`100` integration tests, `54` doctests, `12` feature combinations), and single-crate package size (`28` files, `972.2 KiB` / `173.5 KiB`, `89` packaged tests). | Split into field compatibility/counts in `crates/solmath-fields/README.md` (`70` integration tests + `1` ignored, `68` doctests, `7` feature combinations, `24` packaged files, `744.8 KiB` / `129.9 KiB`) and Poseidon2/sponge/Merkle compatibility/counts in `crates/solmath-hash/README.md` (`32` integration tests, `4` doctests, `7` feature combinations, `17` packaged files before README). |
| `172-175` | Full benchmark table rows: `BabyBear Poseidon2, width 16`, `BabyBear Poseidon2, width 24`, `BabyBear width-16 depth-20 Merkle path`, `BabyBear width-24 depth-20 Merkle path`. | Move these 4 rows to `crates/solmath-hash/README.md`. |
| `195-198` | Full benchmark table rows: `KoalaBear Poseidon2, width 16`, `KoalaBear Poseidon2, width 24`, `KoalaBear width-16 depth-20 Merkle path`, `KoalaBear width-24 depth-20 Merkle path`. | Move these 4 rows to `crates/solmath-hash/README.md`. |
| `211-213` | Full benchmark table rows: `M31 Poseidon2, width 24`, `M31 width-24 hash of two 32-byte values`, `M31 width-24 depth-20 Merkle path`. | Move these 3 rows to `crates/solmath-hash/README.md`. |
| `233` | Licence line mentions "field parameters and Poseidon2 constants". | Keep "field parameters" in `crates/solmath-fields/README.md`; put "Poseidon2 constants" in `crates/solmath-hash/README.md`. |

### `CHANGELOG.md`

| Lines | Current content | Action for prose writer |
|---|---|---|
| `3-5` | Heading `## solmath-fields 0.2.0 - 2027-01-01` and summary paragraph listing three Goldilocks Poseidon2 widths, fixed-depth `merkle` modules across all eight layouts, and `477` public functions. | Split or co-head with `solmath-hash 0.1.0`; note removal of the `poseidon2` feature and modules from `solmath-fields` 0.2.0 (breaking change from 0.1.0, moved to `solmath-hash` 0.1.0), addition of the public `<field>::lanes` modules and `from_canonical` constructors, and updated counts (`435` + `56` = `491` public functions). |
| `7-20` | `### Breaking changes` paragraph and migration table for `solmath-fields` 0.2.0. | Add rows noting that `poseidon2`, `baby_bear::poseidon2`, `koala_bear::poseidon2`, and the `poseidon2` feature moved to `solmath-hash` 0.1.0 under `solmath_hash::poseidon2::{m31, baby_bear, koala_bear}` (and Goldilocks Poseidon2 ships in `solmath_hash::poseidon2::goldilocks`). |
| `23` | Goldilocks bullet: mentions "and width-8, width-12 and width-16 Poseidon2 permutations match Plonky3 0.8.0 alongside this crate's own compression, sponge and Merkle helpers" and `15,838 / 22,676.75 / 29,046.62` CU. | Move the Goldilocks Poseidon2 sentences to the `solmath-hash 0.1.0` entry. |
| `28` | Entire `merkle` and Poseidon2 bullet (`93,192` through `581,785` CU depth-20 verification, `LEAF_DOMAIN`/`NODE_DOMAIN`, `verify_path`, sponge layout, `TruncatedPermutation`, domain-overlap regression tests in `tests/domain_separation.rs`). | Move entire bullet to `solmath-hash 0.1.0` (keep only the closing clause about base-field negation and extension module doc comments in `solmath-fields 0.2.0`). |
| `29` | Proof, test, package, and benchmark summary bullet (`477` functions, `501` theorem references, `41` Lean modules, Poseidon2 Lean specs, `2,442` `#print axioms`, `1,381` refinement equalities, `100` tests, `54` doctests, `12` feature combinations, `28` packaged files / `972.2 KiB` / `173.5 KiB`). | Update counts to reflect the split (`435` + `56` = `491` public functions, `515` checked theorems, `46` Lean modules in `check.sh`, `2,512` `#print axioms` entries, `1,423` refinement equalities, `46` `DepBridge` equalities with zero opaque externals; `70`+`1` tests / `68` doctests / `7` feature sets / `24` packaged files (`744.8 KiB` / `129.9 KiB`) in `solmath-fields`, and `32` tests / `4` doctests / `7` feature sets / `17` files in `solmath-hash`). |
| `31-70` | Historical `## solmath-fields 0.1.0 - 2027-01-01` entry. | Keep untouched (historical record of 0.1.0 before the split). |

### Code-example and prose import paths that change

| Location | Old path / attribute | New path / attribute |
|---|---|---|
| `crates/solmath-fields/README.md:27` | `#[cfg(all(feature = "m31", feature = "poseidon2"))]` | `#[cfg(feature = "m31")]` (in `crates/solmath-hash/README.md`) |
| `crates/solmath-fields/README.md:28` | `use solmath_fields::poseidon2::merkle;` | `use solmath_hash::poseidon2::m31::merkle;` |
| `crates/solmath-fields/README.md:29` | `use solmath_fields::M31;` | unchanged (`use solmath_fields::M31;`) |
| `crates/solmath-fields/README.md:104` | `` `solmath_fields::poseidon2` `` | `` `solmath_hash::poseidon2::m31` `` |
| `crates/solmath-fields/README.md:115` | `` `poseidon2` `` | `` `poseidon2::m31` `` (in `solmath-hash`) |
| `crates/solmath-fields/README.md:118` | `` `baby_bear::poseidon2` `` | `` `poseidon2::baby_bear` `` (in `solmath-hash`) |
| `crates/solmath-fields/README.md:121` | `` `koala_bear::poseidon2` `` | `` `poseidon2::koala_bear` `` (in `solmath-hash`) |
| `crates/solmath-fields/README.md:123` | `` `goldilocks::poseidon2` `` | `` `poseidon2::goldilocks` `` (in `solmath-hash`) |
| General (any user code) | `solmath_fields::poseidon2::*` | `solmath_hash::poseidon2::m31::*` |
| General (any user code) | `solmath_fields::baby_bear::poseidon2::*` | `solmath_hash::poseidon2::baby_bear::*` |
| General (any user code) | `solmath_fields::koala_bear::poseidon2::*` | `solmath_hash::poseidon2::koala_bear::*` |
| General (any user code) | `solmath_fields::goldilocks::poseidon2::*` | `solmath_hash::poseidon2::goldilocks::*` |
