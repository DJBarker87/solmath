# `solmath-hash` split facts (vs `solmath-fields` 0.2.0 at `194b86c`)

This document records the measured and proved facts for splitting the Poseidon2
modules out of `crates/solmath-fields` into a separate crate,
`crates/solmath-hash`, on branch `solmath-hash-split`.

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
| Public functions | 421 | 56 |

The `solmath-hash` crate exposes one top-level module, `solmath_hash::poseidon2`,
with one feature-gated submodule per prime field:

- `solmath_hash::poseidon2::m31` (feature `m31`, width 24)
- `solmath_hash::poseidon2::baby_bear` (feature `baby-bear`, widths 16 and 24)
- `solmath_hash::poseidon2::koala_bear` (feature `koala-bear`, widths 16 and 24)
- `solmath_hash::poseidon2::goldilocks` (feature `goldilocks`, widths 8, 12, and 16)

## 2. Public path map (every moved item)

Every moved public item (105 items total: 56 functions, 34 constants, 8 type
aliases, and 7 `pub use` re-exports) maps from its `solmath_fields` 0.2.0 path
to its `solmath_hash` 0.1.0 path as listed below.

### M31 (width 24, 13 items)

| Old path (`solmath_fields`) | New path (`solmath_hash`) | Kind |
|---|---|---|
| `solmath_fields::poseidon2::WIDTH` | `solmath_hash::poseidon2::m31::WIDTH` | `const` |
| `solmath_fields::poseidon2::RATE` | `solmath_hash::poseidon2::m31::RATE` | `const` |
| `solmath_fields::poseidon2::DIGEST` | `solmath_hash::poseidon2::m31::DIGEST` | `const` |
| `solmath_fields::poseidon2::Digest` | `solmath_hash::poseidon2::m31::Digest` | `type` |
| `solmath_fields::poseidon2::permute` | `solmath_hash::poseidon2::m31::permute` | `fn` |
| `solmath_fields::poseidon2::compress` | `solmath_hash::poseidon2::m31::compress` | `fn` |
| `solmath_fields::poseidon2::hash` | `solmath_hash::poseidon2::m31::hash` | `fn` |
| `solmath_fields::poseidon2::merkle::LEAF_DOMAIN` | `solmath_hash::poseidon2::m31::merkle::LEAF_DOMAIN` | `const` |
| `solmath_fields::poseidon2::merkle::NODE_DOMAIN` | `solmath_hash::poseidon2::m31::merkle::NODE_DOMAIN` | `const` |
| `solmath_fields::poseidon2::merkle::leaf` | `solmath_hash::poseidon2::m31::merkle::leaf` | `fn` |
| `solmath_fields::poseidon2::merkle::node` | `solmath_hash::poseidon2::m31::merkle::node` | `fn` |
| `solmath_fields::poseidon2::merkle::root_from_path` | `solmath_hash::poseidon2::m31::merkle::root_from_path` | `fn` |
| `solmath_fields::poseidon2::merkle::verify_path` | `solmath_hash::poseidon2::m31::merkle::verify_path` | `fn` |

### BabyBear (widths 16 and 24, 26 items)

| Old path (`solmath_fields`) | New path (`solmath_hash`) | Kind |
|---|---|---|
| `solmath_fields::baby_bear::poseidon2::permute_16` | `solmath_hash::poseidon2::baby_bear::permute_16` | `pub use` |
| `solmath_fields::baby_bear::poseidon2::permute_24` | `solmath_hash::poseidon2::baby_bear::permute_24` | `pub use` |
| `solmath_fields::baby_bear::poseidon2::w16::WIDTH` | `solmath_hash::poseidon2::baby_bear::w16::WIDTH` | `const` |
| `solmath_fields::baby_bear::poseidon2::w16::RATE` | `solmath_hash::poseidon2::baby_bear::w16::RATE` | `const` |
| `solmath_fields::baby_bear::poseidon2::w16::DIGEST` | `solmath_hash::poseidon2::baby_bear::w16::DIGEST` | `const` |
| `solmath_fields::baby_bear::poseidon2::w16::Digest` | `solmath_hash::poseidon2::baby_bear::w16::Digest` | `type` |
| `solmath_fields::baby_bear::poseidon2::w16::permute` | `solmath_hash::poseidon2::baby_bear::w16::permute` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w16::compress` | `solmath_hash::poseidon2::baby_bear::w16::compress` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w16::hash` | `solmath_hash::poseidon2::baby_bear::w16::hash` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w16::merkle::leaf` | `solmath_hash::poseidon2::baby_bear::w16::merkle::leaf` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w16::merkle::node` | `solmath_hash::poseidon2::baby_bear::w16::merkle::node` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w16::merkle::root_from_path` | `solmath_hash::poseidon2::baby_bear::w16::merkle::root_from_path` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w16::merkle::verify_path` | `solmath_hash::poseidon2::baby_bear::w16::merkle::verify_path` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w24::WIDTH` | `solmath_hash::poseidon2::baby_bear::w24::WIDTH` | `const` |
| `solmath_fields::baby_bear::poseidon2::w24::RATE` | `solmath_hash::poseidon2::baby_bear::w24::RATE` | `const` |
| `solmath_fields::baby_bear::poseidon2::w24::DIGEST` | `solmath_hash::poseidon2::baby_bear::w24::DIGEST` | `const` |
| `solmath_fields::baby_bear::poseidon2::w24::Digest` | `solmath_hash::poseidon2::baby_bear::w24::Digest` | `type` |
| `solmath_fields::baby_bear::poseidon2::w24::permute` | `solmath_hash::poseidon2::baby_bear::w24::permute` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w24::compress` | `solmath_hash::poseidon2::baby_bear::w24::compress` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w24::hash` | `solmath_hash::poseidon2::baby_bear::w24::hash` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w24::merkle::LEAF_DOMAIN` | `solmath_hash::poseidon2::baby_bear::w24::merkle::LEAF_DOMAIN` | `const` |
| `solmath_fields::baby_bear::poseidon2::w24::merkle::NODE_DOMAIN` | `solmath_hash::poseidon2::baby_bear::w24::merkle::NODE_DOMAIN` | `const` |
| `solmath_fields::baby_bear::poseidon2::w24::merkle::leaf` | `solmath_hash::poseidon2::baby_bear::w24::merkle::leaf` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w24::merkle::node` | `solmath_hash::poseidon2::baby_bear::w24::merkle::node` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w24::merkle::root_from_path` | `solmath_hash::poseidon2::baby_bear::w24::merkle::root_from_path` | `fn` |
| `solmath_fields::baby_bear::poseidon2::w24::merkle::verify_path` | `solmath_hash::poseidon2::baby_bear::w24::merkle::verify_path` | `fn` |

### KoalaBear (widths 16 and 24, 26 items)

| Old path (`solmath_fields`) | New path (`solmath_hash`) | Kind |
|---|---|---|
| `solmath_fields::koala_bear::poseidon2::permute_16` | `solmath_hash::poseidon2::koala_bear::permute_16` | `pub use` |
| `solmath_fields::koala_bear::poseidon2::permute_24` | `solmath_hash::poseidon2::koala_bear::permute_24` | `pub use` |
| `solmath_fields::koala_bear::poseidon2::w16::WIDTH` | `solmath_hash::poseidon2::koala_bear::w16::WIDTH` | `const` |
| `solmath_fields::koala_bear::poseidon2::w16::RATE` | `solmath_hash::poseidon2::koala_bear::w16::RATE` | `const` |
| `solmath_fields::koala_bear::poseidon2::w16::DIGEST` | `solmath_hash::poseidon2::koala_bear::w16::DIGEST` | `const` |
| `solmath_fields::koala_bear::poseidon2::w16::Digest` | `solmath_hash::poseidon2::koala_bear::w16::Digest` | `type` |
| `solmath_fields::koala_bear::poseidon2::w16::permute` | `solmath_hash::poseidon2::koala_bear::w16::permute` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w16::compress` | `solmath_hash::poseidon2::koala_bear::w16::compress` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w16::hash` | `solmath_hash::poseidon2::koala_bear::w16::hash` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w16::merkle::leaf` | `solmath_hash::poseidon2::koala_bear::w16::merkle::leaf` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w16::merkle::node` | `solmath_hash::poseidon2::koala_bear::w16::merkle::node` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w16::merkle::root_from_path` | `solmath_hash::poseidon2::koala_bear::w16::merkle::root_from_path` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w16::merkle::verify_path` | `solmath_hash::poseidon2::koala_bear::w16::merkle::verify_path` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w24::WIDTH` | `solmath_hash::poseidon2::koala_bear::w24::WIDTH` | `const` |
| `solmath_fields::koala_bear::poseidon2::w24::RATE` | `solmath_hash::poseidon2::koala_bear::w24::RATE` | `const` |
| `solmath_fields::koala_bear::poseidon2::w24::DIGEST` | `solmath_hash::poseidon2::koala_bear::w24::DIGEST` | `const` |
| `solmath_fields::koala_bear::poseidon2::w24::Digest` | `solmath_hash::poseidon2::koala_bear::w24::Digest` | `type` |
| `solmath_fields::koala_bear::poseidon2::w24::permute` | `solmath_hash::poseidon2::koala_bear::w24::permute` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w24::compress` | `solmath_hash::poseidon2::koala_bear::w24::compress` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w24::hash` | `solmath_hash::poseidon2::koala_bear::w24::hash` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w24::merkle::LEAF_DOMAIN` | `solmath_hash::poseidon2::koala_bear::w24::merkle::LEAF_DOMAIN` | `const` |
| `solmath_fields::koala_bear::poseidon2::w24::merkle::NODE_DOMAIN` | `solmath_hash::poseidon2::koala_bear::w24::merkle::NODE_DOMAIN` | `const` |
| `solmath_fields::koala_bear::poseidon2::w24::merkle::leaf` | `solmath_hash::poseidon2::koala_bear::w24::merkle::leaf` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w24::merkle::node` | `solmath_hash::poseidon2::koala_bear::w24::merkle::node` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w24::merkle::root_from_path` | `solmath_hash::poseidon2::koala_bear::w24::merkle::root_from_path` | `fn` |
| `solmath_fields::koala_bear::poseidon2::w24::merkle::verify_path` | `solmath_hash::poseidon2::koala_bear::w24::merkle::verify_path` | `fn` |

### Goldilocks (widths 8, 12, and 16, 40 items)

| Old path (`solmath_fields`) | New path (`solmath_hash`) | Kind |
|---|---|---|
| `solmath_fields::goldilocks::poseidon2::permute_8` | `solmath_hash::poseidon2::goldilocks::permute_8` | `pub use` |
| `solmath_fields::goldilocks::poseidon2::permute_12` | `solmath_hash::poseidon2::goldilocks::permute_12` | `pub use` |
| `solmath_fields::goldilocks::poseidon2::permute_16` | `solmath_hash::poseidon2::goldilocks::permute_16` | `pub use` |
| `solmath_fields::goldilocks::poseidon2::w8::WIDTH` | `solmath_hash::poseidon2::goldilocks::w8::WIDTH` | `const` |
| `solmath_fields::goldilocks::poseidon2::w8::RATE` | `solmath_hash::poseidon2::goldilocks::w8::RATE` | `const` |
| `solmath_fields::goldilocks::poseidon2::w8::DIGEST` | `solmath_hash::poseidon2::goldilocks::w8::DIGEST` | `const` |
| `solmath_fields::goldilocks::poseidon2::w8::Digest` | `solmath_hash::poseidon2::goldilocks::w8::Digest` | `type` |
| `solmath_fields::goldilocks::poseidon2::w8::permute` | `solmath_hash::poseidon2::goldilocks::w8::permute` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w8::compress` | `solmath_hash::poseidon2::goldilocks::w8::compress` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w8::hash` | `solmath_hash::poseidon2::goldilocks::w8::hash` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w8::merkle::leaf` | `solmath_hash::poseidon2::goldilocks::w8::merkle::leaf` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w8::merkle::node` | `solmath_hash::poseidon2::goldilocks::w8::merkle::node` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w8::merkle::root_from_path` | `solmath_hash::poseidon2::goldilocks::w8::merkle::root_from_path` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w8::merkle::verify_path` | `solmath_hash::poseidon2::goldilocks::w8::merkle::verify_path` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w12::WIDTH` | `solmath_hash::poseidon2::goldilocks::w12::WIDTH` | `const` |
| `solmath_fields::goldilocks::poseidon2::w12::RATE` | `solmath_hash::poseidon2::goldilocks::w12::RATE` | `const` |
| `solmath_fields::goldilocks::poseidon2::w12::DIGEST` | `solmath_hash::poseidon2::goldilocks::w12::DIGEST` | `const` |
| `solmath_fields::goldilocks::poseidon2::w12::Digest` | `solmath_hash::poseidon2::goldilocks::w12::Digest` | `type` |
| `solmath_fields::goldilocks::poseidon2::w12::permute` | `solmath_hash::poseidon2::goldilocks::w12::permute` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w12::compress` | `solmath_hash::poseidon2::goldilocks::w12::compress` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w12::hash` | `solmath_hash::poseidon2::goldilocks::w12::hash` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w12::merkle::LEAF_DOMAIN` | `solmath_hash::poseidon2::goldilocks::w12::merkle::LEAF_DOMAIN` | `const` |
| `solmath_fields::goldilocks::poseidon2::w12::merkle::NODE_DOMAIN` | `solmath_hash::poseidon2::goldilocks::w12::merkle::NODE_DOMAIN` | `const` |
| `solmath_fields::goldilocks::poseidon2::w12::merkle::leaf` | `solmath_hash::poseidon2::goldilocks::w12::merkle::leaf` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w12::merkle::node` | `solmath_hash::poseidon2::goldilocks::w12::merkle::node` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w12::merkle::root_from_path` | `solmath_hash::poseidon2::goldilocks::w12::merkle::root_from_path` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w12::merkle::verify_path` | `solmath_hash::poseidon2::goldilocks::w12::merkle::verify_path` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w16::WIDTH` | `solmath_hash::poseidon2::goldilocks::w16::WIDTH` | `const` |
| `solmath_fields::goldilocks::poseidon2::w16::RATE` | `solmath_hash::poseidon2::goldilocks::w16::RATE` | `const` |
| `solmath_fields::goldilocks::poseidon2::w16::DIGEST` | `solmath_hash::poseidon2::goldilocks::w16::DIGEST` | `const` |
| `solmath_fields::goldilocks::poseidon2::w16::Digest` | `solmath_hash::poseidon2::goldilocks::w16::Digest` | `type` |
| `solmath_fields::goldilocks::poseidon2::w16::permute` | `solmath_hash::poseidon2::goldilocks::w16::permute` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w16::compress` | `solmath_hash::poseidon2::goldilocks::w16::compress` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w16::hash` | `solmath_hash::poseidon2::goldilocks::w16::hash` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w16::merkle::LEAF_DOMAIN` | `solmath_hash::poseidon2::goldilocks::w16::merkle::LEAF_DOMAIN` | `const` |
| `solmath_fields::goldilocks::poseidon2::w16::merkle::NODE_DOMAIN` | `solmath_hash::poseidon2::goldilocks::w16::merkle::NODE_DOMAIN` | `const` |
| `solmath_fields::goldilocks::poseidon2::w16::merkle::leaf` | `solmath_hash::poseidon2::goldilocks::w16::merkle::leaf` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w16::merkle::node` | `solmath_hash::poseidon2::goldilocks::w16::merkle::node` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w16::merkle::root_from_path` | `solmath_hash::poseidon2::goldilocks::w16::merkle::root_from_path` | `fn` |
| `solmath_fields::goldilocks::poseidon2::w16::merkle::verify_path` | `solmath_hash::poseidon2::goldilocks::w16::merkle::verify_path` | `fn` |

## 3. Handling of `solmath-fields` internals

Zero new public items were exported from `solmath-fields`, and zero
`#[doc(hidden)]` items were added. Every internal previously shared across
modules inside `solmath-fields` was either replaced by an existing public
method or restated privately in `solmath-hash` and translated and proved there.

| Previous internal (`solmath-fields`) | Disposition in `solmath-hash` | Reason |
|---|---|---|
| `M31.0`, `BabyBear.0`, `KoalaBear.0`, `Goldilocks.0` reads | Replaced by public `.get()` | Already `#[inline(always)] pub const fn get(self)`; zero CU overhead. |
| `M31((x % P64) as u32)` etc. in M31/BabyBear/KoalaBear final stores | Replaced by public `T::reduce(x)` | Identical `x % P64` body; zero CU delta on all 40 M31/BabyBear/KoalaBear rows. |
| `M31(1)`, `M31(2)` etc. in `LEAF_DOMAIN` / `NODE_DOMAIN` | Replaced by `T::ONE` / `T::reduce(2)` | Both evaluate at compile time (`const`). |
| `m31::P64`, `baby_bear::P64`, `koala_bear::P64` | Restated locally as `const P64: u64 = P as u64` in each module | One-line constant derived from public `P`; avoids widening `solmath-fields` API. |
| `goldilocks::{EPS, add_raw, sub_raw, mul_wide, square_wide, reduce_wide, reduce_wide_lazy, mul_raw, mul_lazy, square_lazy}` | Restated privately as `const fn` in `crates/solmath-hash/src/poseidon2/goldilocks.rs` (~117 lines) | These operate on raw unreduced `u64` words with preconditions (`a, b < P` or lazy `[0, 2^64)`) and do not belong in the public `solmath-fields` API. In Lean, `DepBridge.lean` proves each restated function definitionally equal to the `SolmathFields` copy, reusing the existing field proofs. |
| `Goldilocks(s[i])` unchecked store at the end of `w8`/`w12`/`w16::permute` | Replaced by public `Goldilocks::reduce(s[i])` | `Goldilocks(pub(crate) u64)` keeps its constructor private so callers under `#![forbid(unsafe_code)]` cannot build non-canonical values `>= P`. Exporting an unchecked constructor would break that invariant. Paying `Goldilocks::reduce` across the crate boundary causes the measured `+8/+20/+32` CU/perm Goldilocks delta below. |

## 4. Formal verification and coverage

One Lean 4 project (`crates/solmath-fields/proofs/`) covers both crates without
opaque externals or axioms.

- **Translation (`proofs/translate.sh`)**: runs Charon and Aeneas
  (`nightly-2026.11.10-0d21a9e`, Rust `nightly-2026-09-17`, Lean `4.36.0-rc2`)
  on `crates/solmath-fields` (`SolmathFields`, `SolmathFieldsChecked`) and on
  `crates/solmath-hash` with `--include solmath_fields` and
  `--rustc-arg="--remap-path-prefix=..."` (`SolmathHash`,
  `SolmathHashChecked`).
- **No opaque externals for `solmath-hash`**: Aeneas emits no
  `FunsExternal_Template.lean` for `SolmathHash`, and both `translate.sh` and
  `check.sh` fail if one appears. Every `solmath-fields` function called by
  `solmath-hash` (35 definitions across the four fields: `P`, `P64`, `Clone`,
  `ZERO`, `ONE`, `reduce`, `get`, `add`, and `goldilocks::add_raw`) appears in
  `SolmathHash/Funs.lean` with a body identical to `SolmathFields/Funs.lean`.
- **Cross-crate bridge (`DepBridge.lean`)**: proves exact Lean equalities
  (`SolmathHash.solmath_fields.<f> = SolmathFields.<f>` for all 35 shared
  symbols, plus 15 equalities for the restated `P64` and Goldilocks raw
  helpers), so the `SolmathHash` proofs directly invoke the existing
  `SolmathFields` correctness theorems.
- **Prelude extraction (`Arith.lean`)**: moves the 207-line machine-arithmetic
  prelude out of `Poseidon.lean` so `solmath-fields` proofs (`Field.lean`,
  `RefineTower.lean`) do not import `Poseidon.lean` or `SolmathHash`.

### Coverage counts (proved)

| Crate | Public functions | Overflow-checks off | Overflow-checks on | Translated defs | Changed defs (off vs on) |
|---|---:|---:|---:|---:|---:|
| `solmath-fields` | 421 | 421 / 421 | 421 / 421 | 1,210 | 107 |
| `solmath-hash` | 56 | 56 / 56 | 56 / 56 | 470 | 50 |
| **Total** | **477** | **477 / 477** | **477 / 477** | **1,680** | **157** |

- Checked theorems generated in `Checked*.lean`: 501 (100% covered by `#covers`
  and `#print axioms`).
- Lean proof files checked by `coverage.sh`: 46 files free of `sorry`, `axiom`,
  `native_decide`, `admit`, and `FunsExternal_Template`.
- `#print axioms` lines in `proofs/AXIOMS.txt`: 2,485 (SHA-256
  `3b6cb4056b1c33e9813897f2b943b23d72145a424761029dceb099364f7f229d`), every
  declaration using only subsets of `{propext, Classical.choice, Quot.sound}`.

## 5. Benchmark equality evidence (measured)

All measurements ran on BUILD_HOST using Anza `platform-tools` v1.57
(`sbpfv3-solana-solana`) and the Mollusk 0.17.1 runner in
`crates/solmath-fields/bench/`, comparing against the committed baseline tables
`crates/solmath-fields/bench/out/cu-overflow-off.tsv` and `cu-overflow-on.tsv`
(517 rows per table: 64 Poseidon2 rows for our code, 453 other rows).

### Summary (both `overflow-checks=false` and `overflow-checks=true`)

| Slice of benchmark table | Rows | Exact `0.00` CU delta | Moved |
|---|---:|---:|---:|
| Non-Poseidon2 rows (`solmath-fields` + third-party baselines) | 453 | 453 | 0 |
| M31 w24 Poseidon2 (`p2.m31.*`) | 8 | 8 | 0 |
| BabyBear w16 & w24 Poseidon2 (`p2.bbw16.*`, `p2.bbw24.*`) | 16 | 16 | 0 |
| KoalaBear w16 & w24 Poseidon2 (`p2.kbw16.*`, `p2.kbw24.*`) | 16 | 16 | 0 |
| Goldilocks w8, w12 & w16 Poseidon2 (`p2.glw8.*`, `p2.glw12.*`, `p2.glw16.*`) | 24 | 0 | 24 |

### Exact Goldilocks deltas (identical in `overflow-checks=false` and `overflow-checks=true`)

| Benchmark ID | Baseline CU | Split CU | Delta CU | Relative delta |
|---|---:|---:|---:|---:|
| `p2.glw8.perm` | 15,838.00 | 15,846.00 | +8.00 | +0.0505% |
| `p2.glw8.compress` | 15,866.25 | 15,874.25 | +8.00 | +0.0504% |
| `p2.glw8.hash8` | 31,831.25 | 31,847.25 | +16.00 | +0.0503% |
| `p2.glw8.pair32` | 47,783.00 | 47,807.00 | +24.00 | +0.0502% |
| `p2.glw8.hash16` | 63,629.88 | 63,661.88 | +32.00 | +0.0503% |
| `p2.glw8.hash64` | 254,483.75 | 254,611.75 | +128.00 | +0.0503% |
| `p2.glw8.merkle20` | 317,062.00 | 317,222.00 | +160.00 | +0.0505% |
| `p2.glw8.merkle20_verify` | 317,067.00 | 317,227.00 | +160.00 | +0.0505% |
| `p2.glw12.perm` | 22,676.75 | 22,696.75 | +20.00 | +0.0882% |
| `p2.glw12.compress` | 22,714.75 | 22,734.75 | +20.00 | +0.0880% |
| `p2.glw12.hash8` | 22,864.75 | 22,884.75 | +20.00 | +0.0875% |
| `p2.glw12.pair32` | 45,677.00 | 45,717.00 | +40.00 | +0.0876% |
| `p2.glw12.hash16` | 45,696.50 | 45,736.50 | +40.00 | +0.0875% |
| `p2.glw12.hash64` | 182,618.75 | 182,778.75 | +160.00 | +0.0876% |
| `p2.glw12.merkle20` | 454,143.00 | 454,543.00 | +400.00 | +0.0881% |
| `p2.glw12.merkle20_verify` | 454,407.00 | 454,807.00 | +400.00 | +0.0880% |
| `p2.glw16.perm` | 29,046.62 | 29,078.62 | +32.00 | +0.1102% |
| `p2.glw16.compress` | 29,108.12 | 29,140.12 | +32.00 | +0.1099% |
| `p2.glw16.hash8` | 29,234.62 | 29,266.62 | +32.00 | +0.1095% |
| `p2.glw16.pair32` | 29,393.00 | 29,425.00 | +32.00 | +0.1089% |
| `p2.glw16.hash16` | 58,414.75 | 58,478.75 | +64.00 | +0.1096% |
| `p2.glw16.hash64` | 175,555.25 | 175,747.25 | +192.00 | +0.1094% |
| `p2.glw16.merkle20` | 581,878.00 | 582,518.00 | +640.00 | +0.1100% |
| `p2.glw16.merkle20_verify` | 581,785.00 | 582,425.00 | +640.00 | +0.1100% |

**Cause of the Goldilocks delta (measured via `llvm-objdump`):** inside
`solmath-fields`, `state[i] = Goldilocks(s[i])` copied 8 words via 8
`ldxdw`/`stxdw` pairs on `w8` and via a single `sol_memcpy_` syscall on `w12`
and `w16`. Across the crate boundary, `Goldilocks::reduce(s[i])` emits one
untaken `jge r3, P` branch per lane on the fast path (`+8` CU on `w8`) and
prevents LLVM from lowering the final copy to `sol_memcpy_` on `w12` (`+20` CU)
and `w16` (`+32` CU).

**Orthogonal experiment (not adopted):** fusing the entry copy `state -> s`
into a `#[inline(never)] fn init_ext_linear` saved exactly 17 CU per
permutation on all three widths (giving `-9.00` CU on `w8.perm`, `+3.00` CU on
`w12.perm`, `+15.00` CU on `w16.perm` against unsplit 0.2.0). That optimisation
applies equally to the unsplit crate and was left out so the split branch
measures the true crate-boundary cost directly.

### Binary size comparison (`bench/size.sh` vs `bench/out/size.tsv`, bytes)

| Feature set | File (base -> split) | `.text` (base -> split) | `.rodata` (base -> split) |
|---|---:|---:|---:|
| `none` | 800 -> 800 (0) | 16 -> 16 (0) | 8 -> 8 (0) |
| `m31` | 2,944 -> 2,944 (0) | 2,072 -> 2,072 (0) | 8 -> 8 (0) |
| `m31 poseidon2` | 17,560 -> 17,600 (+40) | 14,800 -> 14,800 (0) | 864 -> 864 (0) |
| `baby-bear` | 3,560 -> 3,560 (0) | 2,776 -> 2,776 (0) | 8 -> 8 (0) |
| `baby-bear poseidon2` | 59,408 -> 59,344 (-64) | 55,000 -> 55,000 (0) | 8 -> 8 (0) |
| `koala-bear` | 3,072 -> 3,072 (0) | 2,192 -> 2,192 (0) | 8 -> 8 (0) |
| `koala-bear poseidon2` | 48,632 -> 48,560 (-72) | 44,056 -> 44,056 (0) | 8 -> 8 (0) |
| `goldilocks` | 42,088 -> 42,088 (0) | 41,120 -> 41,120 (0) | 8 -> 8 (0) |
| `goldilocks poseidon2` | 77,200 -> 79,136 (+1,936) | 71,768 -> 73,736 (+1,968) | 2,312 -> 2,312 (0) |

The `+1,968` bytes of `.text` in `goldilocks poseidon2` come from the unrolled
cold reduction branches emitted for `Goldilocks::reduce(s[i])` across `w8`,
`w12`, and `w16`.

`runner diff` on `bench_program.so` (`overflow-checks=false`) passed all six
differential suites (`sbpf-stark-preview`, `ed25519-pokos`, `aten-constraints`,
`zqash-core`, `audren-stark-core`, `zk9-solana-withdraw-arithmetic`), and
`bench/stack` built cleanly for `sbpfv3-solana-solana`.

## 6. Replay and gate record

### Full Lean proof replay (BUILD_HOST, capped scope)

- Scope: `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`
- Target: `crates/solmath-fields/proofs/check.sh` (fresh translation of both
  crates in both overflow settings + all 48 Lean modules at `-j1` with
  `timeout 900` per module + axiom audit)
- Exit status: `0` (`all proofs checked`, all 48 modules on attempt 1)
- Elapsed wall time: `32:15.35` (user `1830.08 s`, system `67.31 s`)
  - Translation phase: `300.43 s` (`SolmathFields` off) + `288.57 s`
    (`SolmathFields` on) + `36.39 s` (`SolmathHash` off) + `34.50 s`
    (`SolmathHash` on) = `659.89 s`
- Peak RSS: `6,987,708 KiB` (`6.66 GiB`)
- Swaps: `0`

### Rust CI gates (both crates)

| Gate | `solmath-fields` | `solmath-hash` |
|---|---|---|
| Release tests + doctests (`-C overflow-checks=off`) | exit 0 | exit 0 (32 integration tests + 4 doctests) |
| Release tests + doctests (`-C overflow-checks=on`) | exit 0 | exit 0 (32 integration tests + 4 doctests) |
| Feature matrix (`scripts/feature-matrix.sh`, 7 sets) | exit 0 (7/7) | exit 0 (7/7) |
| `RUSTDOCFLAGS="-D warnings" cargo doc --all-features --no-deps` | exit 0 | exit 0 |
| MSRV `cargo +1.79.0 check --lib --all-features` (BUILD_HOST) | exit 0 (2.01 s) | exit 0 (0.58 s) |
| Clippy CI flags (`--lib --all-features`) | exit 0 | exit 0 |
| `no_std` target (`--lib --all-features --target thumbv7em-none-eabihf`) | exit 0 | exit 0 |
| `cargo package` | exit 0 (24 files, 729.1 KiB / 125.6 KiB compressed, verified) | `--no-verify --list` exit 0 (17 files; verification blocked until `solmath-fields = "0.2.0"` is on crates.io) |

## 7. Package lists

### `crates/solmath-fields` (`cargo package --allow-dirty --list`, verified)

```text
.cargo_vcs_info.json
Cargo.lock
Cargo.toml
Cargo.toml.orig
LICENSE-APACHE
LICENSE-MIT
README.md
src/baby_bear/decic.rs
src/baby_bear/mod.rs
src/baby_bear/quintic.rs
src/decic.rs
src/goldilocks/mod.rs
src/koala_bear/decic.rs
src/koala_bear/mod.rs
src/koala_bear/quintic.rs
src/lib.rs
src/m31.rs
src/qm31.rs
src/quintic.rs
tests/contracts.rs
tests/differential.rs
tests/ext5_ext10.rs
tests/m31_opt.rs
tests/review2.rs
```

### `crates/solmath-hash` (`cargo package --allow-dirty --no-verify --list`)

Verification (`cargo package` without `--no-verify`) cannot run before
`solmath-fields 0.2.0` is published on crates.io because `solmath-hash`
declares `solmath-fields = { path = "../solmath-fields", version = "0.2.0", default-features = false }`.

```text
.cargo_vcs_info.json
Cargo.lock
Cargo.toml
Cargo.toml.orig
LICENSE-APACHE
LICENSE-MIT
src/lib.rs
src/poseidon2/baby_bear.rs
src/poseidon2/goldilocks.rs
src/poseidon2/koala_bear.rs
src/poseidon2/m31.rs
src/poseidon2/mod.rs
tests/contracts.rs
tests/differential.rs
tests/domain_separation.rs
tests/m31_opt.rs
tests/review2.rs
```

## 8. What got worse or more complicated

1. **Goldilocks Poseidon2 speed and code size:** without exporting an unchecked
   `Goldilocks` constructor across the crate boundary, every Goldilocks
   Poseidon2 permutation pays `+8` CU (`w8`, `+0.05%`), `+20` CU (`w12`,
   `+0.09%`), or `+32` CU (`w16`, `+0.11%`) in both overflow settings, and the
   `goldilocks poseidon2` SBF `.text` section grows by `1,968` bytes.
2. **Duplicated private arithmetic:** `crates/solmath-hash/src/poseidon2/goldilocks.rs`
   duplicates 10 private raw helpers (`EPS`, `add_raw`, `sub_raw`, `mul_wide`,
   `square_wide`, `reduce_wide`, `reduce_wide_lazy`, `mul_raw`, `mul_lazy`,
   `square_lazy`, ~117 lines) from `crates/solmath-fields/src/goldilocks/mod.rs`,
   and the M31, BabyBear, and KoalaBear modules each restate
   `const P64: u64 = P as u64`. Future changes to Goldilocks raw multiplication
   or reduction must be kept in sync in both files (enforced by `DepBridge.lean`).
3. **Two-stage publishing and version coupling:** `solmath-fields 0.2.0` must
   be published to crates.io and indexed before `solmath-hash 0.1.0` can be
   packaged with verification or published.
4. **Caller ergonomics:** callers that want both field arithmetic and Poseidon2
   must now add two dependencies (`solmath-fields` and `solmath-hash`), enable
   matching field features, and import hashing under `solmath_hash::poseidon2::*`.
5. **Proof pipeline overhead:** `proofs/translate.sh` now runs Charon and
   Aeneas four times instead of two (adding ~71 s to translation), requires
   `--include solmath_fields` and `--remap-path-prefix` so dependency paths stay
   relative, adds `DepBridge.lean` and `Arith.lean` (251 + 207 lines), and tracks
   two namespaces (`SolmathFields`/`SolmathFieldsChecked` and
   `SolmathHash`/`SolmathHashChecked`) across `coverage.tsv`, `coverage.sh`,
   `generate_checked.py`, `Transfer.lean`, and `check.sh`.
6. **Stale `solmath-fields/README.md` doctest (not edited here):**
   `crates/solmath-fields/README.md` line 27 still gates a Poseidon2 example on
   `#[cfg(all(feature = "m31", feature = "poseidon2"))]`. It currently compiles
   as an empty doctest body; the README writer must update `solmath-fields`'s
   `README.md` and add a `README.md` for `crates/solmath-hash` (adding
   `readme = "README.md"` and `"README.md"` to `crates/solmath-hash/Cargo.toml`
   when written).
7. **Benchmark harness wiring:** `bench/program`, `bench/runner`, `bench/size`,
   and `bench/stack` all depend on both crates now, and `bench/program/Cargo.lock`
   had to be regenerated.
