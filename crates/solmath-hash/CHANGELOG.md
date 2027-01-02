# Changelog

## 0.1.0 - 2027-01-01

`solmath-hash` 0.1.0 is the initial release of the Poseidon2 hashing crate split out from `solmath-fields`. The crate originated in [Aspis](https://github.com/DJBarker87/aspisZK) and shipped inside `solmath-fields` 0.1.0 before moving to its own package so field-only programs link no Poseidon2 round constants. It depends solely on `solmath-fields` 0.2.0 (`#![no_std]`, `#![forbid(unsafe_code)]`, no heap allocation) and ships machine-checked Lean 4 theorems for all 56 public functions across both overflow-check settings.

### Migration from `solmath-fields`

| Old path (`solmath-fields`) | New path (`solmath-hash` 0.1.0) |
|:--|:--|
| `solmath_fields::poseidon2::*` | `solmath_hash::poseidon2::m31::*` |
| `solmath_fields::baby_bear::poseidon2::*` | `solmath_hash::poseidon2::baby_bear::*` |
| `solmath_fields::koala_bear::poseidon2::*` | `solmath_hash::poseidon2::koala_bear::*` |
| `solmath_fields::goldilocks::poseidon2::*` | `solmath_hash::poseidon2::goldilocks::*` |

### Contents

- Eight Poseidon2 permutation layouts matching Plonky3 0.8.0: Mersenne-31 width 24 (8,575 CU), BabyBear widths 16 and 24 (4,624 and 8,224 CU), KoalaBear widths 16 and 24 (4,823 and 7,680 CU), and Goldilocks widths 8, 12 and 16 (15,838, 22,676.75 and 29,046.62 CU) measured on sBPF v3 in Mollusk 0.17.1. All kernels import 64-bit lane constants and Goldilocks raw and lazy reduction helpers directly from `solmath-fields`'s public `lanes` submodules and wrap canonical Goldilocks outputs with `Goldilocks::from_canonical`, with zero duplicated field constants or reduction helpers.
- Two-to-one `compress`, capacity-tagged `hash` and fixed-depth `merkle` submodules across all eight layouts. In every sponge layout, the domain tag occupies lane `RATE` and reduced input length occupies `RATE + 1`. Each Merkle submodule exposes leaf, node, root computation and `verify_path`, measuring 93,192 CU on BabyBear width 16, 97,172 CU on KoalaBear width 16, 154,459 CU on KoalaBear width 24, 165,339 CU on BabyBear width 24, 172,541 CU on Mersenne-31 width 24, and 317,067, 454,407 and 581,785 CU on Goldilocks widths 8, 12 and 16 for depth-20 verification. The five wider layouts export `LEAF_DOMAIN` (1) and `NODE_DOMAIN` (2), while `verify_path` enforces exact path depth and index bounds on every layout. Documented the Plonky3 0.8.0 `TruncatedPermutation` relation on `compress` across all eight widths and the sponge-and-compression domain overlap (for inputs of any length on BabyBear width 16, KoalaBear width 16 and Goldilocks width 8, and for single-block inputs at domain zero on the five wider layouts) with regression tests in `tests/domain_separation.rs`.
- Transparent cross-crate Charon and Aeneas (`nightly-2026.11.10-0d21a9e`) translation (`--include solmath_fields`, zero opaque externals, 46 `DepBridge.lean` equalities) both with overflow checks off and with overflow checks on. Lean 4.36.0-rc2 proves the same specification theorem for all 56 public functions in both settings using only Lean's three standard axioms (`propext`, `Classical.choice` and `Quot.sound`). Across all eight widths, Lean proves `permute` equal to its Lean Poseidon2 specification, reading round constants from the translated crate on all eight widths, with explicit field-element internal diagonals on Mersenne-31 and Goldilocks and the translated `DIAG` array on BabyBear and KoalaBear. Lean also proves `compress`, `hash` and the `merkle` helpers against that specification. Both overflow-check settings pass 32 integration tests (including 20,000 permutation states per width, comprising all-zero, all-`P - 1` and 19,998 PRNG states, and `TruncatedPermutation` compression checks across all eight widths against Plonky3 0.8.0) and 4 doctests across all 7 feature combinations under `scripts/feature-matrix.sh`.
