# Goldilocks facts for solmath-fields 0.2.0

All compute-unit, ELF-size, and stack-frame figures below are measured on branch `solmath-fields-goldilocks` against `sbpfv3-solana-solana` (Anza platform-tools v1.57, `mollusk-svm` 0.17.1, loader v3, `opt-level = 3`, fat LTO, `codegen-units = 1`, `panic = "abort"`). Neither Starkraft `stark-field` nor `sbpf-stark-preview` (`8a8839bb`) provides Goldilocks, so Plonky3 0.8.0 (`p3-goldilocks = "=0.8.0"`) is the comparator in the same benchmark binary.

## Scope and Plonky3 0.8.0 conventions

The `goldilocks` feature is enabled by default under `no_std`, zero crate dependencies, no heap allocation, and `#![forbid(unsafe_code)]`. Every algebraic constant, extension polynomial, byte order, and Poseidon2 parameter matches Plonky3 0.8.0.

- **Base field**: `Goldilocks`, prime `P = 2^64 - 2^32 + 1 = 0xFFFF_FFFF_0000_0001 = 18446744069414584321`, stored canonically in `[0, P)` as a transparent `u64`, with 8-byte little-endian serialisation matching `p3_field::RawDataSerializable` and Plonky3 0.8.0's fixed 8-byte little-endian binary `serde` encoding.
- **Extensions**:
  - `GoldilocksExt2` (alias `Ext2`): `Goldilocks[X] / (X^2 - 7)` (`W2 = 7`), matching `BinomialExtensionField<Goldilocks, 2>`.
  - `GoldilocksExt5` (alias `Ext5`): `Goldilocks[X] / (X^5 - 3)` (`W5 = 3`, Frobenius 5th root `ZETA = 3^((P - 1) / 5) mod P = 1041288259238279555`), matching `BinomialExtensionField<Goldilocks, 5>`.
- **Poseidon2 (`goldilocks::poseidon2`)**: widths 8 (`RATE = 4, DIGEST = 4`), 12 (`RATE = 8, DIGEST = 4`), and 16 (`RATE = 12, DIGEST = 4`), each with `R_F = 8` full rounds, `R_P = 22` partial rounds, S-box `x^7`, and the exact round constants and internal diagonals of Plonky3 0.8.0 (`default_goldilocks_poseidon2_8`, `default_goldilocks_poseidon2_12`, `default_goldilocks_poseidon2_16`). `w8::compress` matches Plonky3 `TruncatedPermutation<_, 2, 4, 8>`; `w12::compress` and `w16::compress` place the domain tag in the last capacity lane (`st[11]` and `st[15]`); `hash(domain, input)` places `domain` in `st[RATE]` and `input.len() mod P` in `st[RATE + 1]`.
- **Inversion and batch inversion**: `Goldilocks::try_inv` evaluates `P - 2 = ((2^31 - 1) * (2^32 + 1)) * 2 + 1` in a fixed 72-operation addition chain (63 squarings and 9 multiplications) with no data-dependent branches on nonzero inputs. `GoldilocksExt2::try_inv` conjugates to a base norm, and `GoldilocksExt5::try_inv` evaluates the Frobenius conjugate product in two `GoldilocksExt5` multiplications and one base inversion. All three types expose in-place `batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool`.

Upstream `p3-goldilocks` changed no algebraic parameters between 0.6.1 and 0.8.0 (the prime, `W2 = 7`, `W5 = 3`, `ZETA`, Poseidon2 widths 8, 12, and 16, round counts, round constants, and internal diagonals are unchanged). On the scalar sBPF target, Plonky3 0.8.0 replaced chained `.halve()` calls and the width-16 lane-15 multiplication in Poseidon2 internal layers with a new `div_2exp_u64(2..=32)` fast path (saving 22 `__multi3` calls per width-16 permutation), routed `BinomialExtensionField<Goldilocks, 2>::square` through `ExtensionAlgebra::ext_square` (`quadratic_extension_square`), and kept `u128` multiplication (`__multi3`) on non-wasm32 targets.

## ISA study and multiply selection

In `solana-sbpf` 0.24.0, `SBPFVersion::V3` sets `enable_pqr() = false`, so the SIMD-0174 PQR instructions (`lmul64`, `uhmul64`, `urem64`) are absent on `sbpfv3-solana-solana`. Every sBPF v3 instruction costs 1 CU, including `mul64`, `div64`, `mod64`, `lddw`, and zero-extending 32-bit `ldxw`, with no carry flag and no conditional move. Rust `u128` multiplication lowers to `call __multi3` (~42.7 CU on the executed path, 6 `mul64` instructions and 2 stack spills), and `((a as u128 * b as u128) % P as u128) as u64` calls `__multi3` and `__umodti3` (`u128_div_rem`) at 579.12 CU. Four-limb branchless schoolbook multiplication is pattern-matched back to `call __multi3` by LLVM `InstCombine` (64.77 CU). Computing `lo = a.wrapping_mul(b)` alongside the four 32-bit products and explicit carry checks (`lo < p00`, `mid < p01`), followed by the single-branch reduction `reduce_parts` using `2^64 = 2^32 - 1` and `2^96 = -1 mod P`, remains inline with zero calls and zero spills at 41.29 CU (`fib!`). Full candidate measurements (Pass 1 and Pass 2, both overflow-check settings, accepted and rejected) are recorded in `bench/experiments/measured.tsv`.

## Measured CU comparison (sBPF v3, Mollusk, platform-tools v1.57)

`a / b` is `overflow-checks = false / true`; a single figure means both settings agree within 0.5%.

| operation | solmath-fields | Plonky3 0.8.0 |
|:--|--:|--:|
| Goldilocks add | 6.68 | 15.5 / 13.6 |
| Goldilocks sub | 4.24 | 7.12 |
| Goldilocks neg (net of `black_box`) | 3.00 | 3.00 |
| Goldilocks mul | 41.3 | 64.9 / 69.5 |
| Goldilocks square | 33.4 | 63.6 / 68.5 |
| Goldilocks reduce (`u64`, incl. xor) | 3 | — |
| Goldilocks inverse (fixed 72-op chain) | 2,567 | 1,632 / 3,018 |
| Goldilocks pow (64-bit exp) | 3,936 | 6,379 / 6,910 |
| Goldilocks `to/from_le_bytes` round trip | 5.62 | — |
| Goldilocks `get/new` round trip | 5.62 | 5.62 |
| Goldilocks 1,000-term `zip` inner product | 64,198 / 67,130 | 82,726 / 86,725 |
| Goldilocks 1,000-term `dot_product` | 35,655 | — |
| Goldilocks 1,000-term `sum` | 5,070 | — |
| Goldilocks 1,000-term `eval_poly` | 40,031 | — |
| Goldilocks 64-element `batch_inv` | 12,274 | — |
| Goldilocks Ext2 add | 13.1 | 29.0 / 27.6 |
| Goldilocks Ext2 sub | 7.74 | 13.8 / 14.5 |
| Goldilocks Ext2 neg (net of `black_box`) | 5.50 | 5.50 |
| Goldilocks Ext2 mul | 169 | 332 / 355 |
| Goldilocks Ext2 square | 132 | 276 / 289 |
| Goldilocks Ext2 `mul_base` | 79.8 | — |
| Goldilocks Ext2 inverse | 2,758 | 1,957 / 3,374 |
| Goldilocks Ext2 `to/from_le_bytes` round trip | 13.6 | — |
| Goldilocks Ext2 `dot_base` (256 terms) | 20,531 | — |
| Goldilocks Ext2 `dot_product` (256 terms) | 41,743 | — |
| Goldilocks Ext2 `batch_inv` (64 elements) | 23,922 | — |
| Goldilocks Ext2 `eval_poly` (64 terms) | 10,760 | — |
| Goldilocks Ext5 add | 42.4 | 79.3 / 73.3 |
| Goldilocks Ext5 sub | 26.5 | 40.9 / 42.5 |
| Goldilocks Ext5 neg (net of `black_box`) | 15.13 | 20.63 |
| Goldilocks Ext5 mul | 970 | 1,910 / 1,961 |
| Goldilocks Ext5 square | 645 | 1,186 / 1,225 |
| Goldilocks Ext5 `mul_base` | 226 | — |
| Goldilocks Ext5 inverse | 5,563 | 7,024 / 8,525 |
| Goldilocks Ext5 `to/from_le_bytes` round trip | 26.6 | — |
| Goldilocks Ext5 `dot_base` (256 terms) | 51,273 | — |
| Goldilocks Ext5 `dot_product` (256 terms) | 260,641 | — |
| Goldilocks Ext5 `batch_inv` (64 elements) | 200,810 | — |
| Goldilocks Ext5 `eval_poly` (64 terms) | 62,350 | — |
| Goldilocks Poseidon2 width 8 permute | 19,606 | 33,768 / 36,257 |
| Goldilocks Poseidon2 width 8 hash of 8 elements | 39,356 | 67,615 / 72,596 |
| Goldilocks Poseidon2 width 8 hash of 16 elements | 78,707 | 135,185 / 145,160 |
| Goldilocks Poseidon2 width 8 hash of 64 elements | 314,684 | 540,547 / 580,434 |
| Goldilocks Poseidon2 width 8 2-to-1 compress | 19,632 | 33,813 / 36,309 |
| Goldilocks Poseidon2 width 8 depth-20 Merkle path | 392,442 | 676,200 / 726,124 |
| Goldilocks Poseidon2 width 8 hash of two 32-byte values | 59,081 | 101,609 / 109,074 |
| Goldilocks Poseidon2 width 12 permute | 27,768 | 48,148 / 51,481 |
| Goldilocks Poseidon2 width 12 hash of 8 elements | 27,940 | 48,246 / 51,581 |
| Goldilocks Poseidon2 width 12 hash of 16 elements | 55,863 | 96,438 / 103,104 |
| Goldilocks Poseidon2 width 12 hash of 64 elements | 223,323 | 385,508 / 412,179 |
| Goldilocks Poseidon2 width 12 2-to-1 compress | 27,795 | 48,227 / 51,557 |
| Goldilocks Poseidon2 width 12 depth-20 Merkle path | 555,765 | 964,595 / 1,031,322 |
| Goldilocks Poseidon2 width 12 hash of two 32-byte values | 55,773 | 96,578 / 103,252 |
| Goldilocks Poseidon2 width 16 permute | 36,336 | 63,225 / 67,753 |
| Goldilocks Poseidon2 width 16 hash of 8 elements | 36,517 | 63,331 / 67,859 |
| Goldilocks Poseidon2 width 16 hash of 16 elements | 73,016 | 126,564 / 135,610 |
| Goldilocks Poseidon2 width 16 hash of 64 elements | 219,330 | 379,614 / 406,776 |
| Goldilocks Poseidon2 width 16 2-to-1 compress | 36,366 | 63,272 / 67,804 |
| Goldilocks Poseidon2 width 16 depth-20 Merkle path | 727,549 | 1,266,275 / 1,356,877 |
| Goldilocks Poseidon2 width 16 hash of two 32-byte values | 36,639 | 63,510 / 68,050 |

Plonky3 0.8.0 uses variable-time binary GCD for base inversion, which measures 1,632 CU with overflow checks off and 3,018 CU with overflow checks on, while `solmath-fields` uses a fixed 72-operation addition chain with no data-dependent branches at 2,567 CU in both settings. On `GoldilocksExt5::try_inv`, `solmath-fields` measures 5,563 CU against Plonky3 0.8.0's 7,024 / 8,525 CU.

## Stack frames, ELF size, and tests

- **Stack frames**: deepest Goldilocks caller probe is 728 bytes (`goldilocksext5_batch_inv`), and deepest Goldilocks own frame is 344 bytes (`GoldilocksExt5::try_inv`), well below the 4,096-byte sBPF stack frame limit.
- **Minimal ELF size**: `goldilocks` feature 39,312 B (`.text` 38,344 B, `.rodata` 8 B); `goldilocks + poseidon2` (widths 8, 12, and 16) 70,904 B (`.text` 65,400 B, `.rodata` 2,312 B).
- **Differential tests**: 100,000 random plus boundary inputs per field and extension function (including constants `P`, `W2`, `W5`, `from_base`, and `RawDataSerializable::into_bytes` byte order), and 20,000 random plus boundary states per Poseidon2 width (8, 12, and 16) plus `TruncatedPermutation` / sponge checks, verified against `p3-goldilocks = "=0.8.0"` in both `overflow-checks = false` and `overflow-checks = true` release builds.

## Formal verification

- **Translation**: `proofs/translate.sh` (`charon` + Aeneas `0d21a9e`, Rust `nightly-2026-09-17`, Lean `4.36.0-rc2`) produced `SolmathFields/Types.lean` (sha256 `67a665cb...`), `SolmathFields/FunsExternal.lean` (`df057687...`, byte-identical to `0.1.0`), and `SolmathFields/Funs.lean` (`18cbf8e4...`) in 165.47 s wall time, 1,446,060 KiB peak RSS, 0 swap. `src/goldilocks` required no source changes for Plonky3 0.8.0, so the translation and proofs remain byte-identical to commit `ed968ae`.
- **Proof modules**: `proofs/lean/Goldilocks.lean` (18 headline theorems, including `prime_pGL` via Pratt/Pocklington primality certificate for `P = 2^64 - 2^32 + 1`), `proofs/lean/GoldilocksExt.lean` (40 headline theorems, including `glExt2_irreducible` for `X^2 - 7` and `glExt5_irreducible` for `X^5 - 3`), and `proofs/lean/GoldilocksPoseidon2.lean` (9 headline theorems across widths 8, 12, and 16).
- **Coverage**: `proofs/coverage.sh` passes at `224/224` public functions covered (`167` existing plus `57` Goldilocks), `237` theorem references verified, `17` Lean proof files free of `sorry`, `axiom`, `native_decide`, and `admit`.
- **Full proof check**: `proofs/check.sh` on the unchanged translation and proof files (`ed968ae`) exited `0` (`all proofs checked`) in 7 m 24.94 s wall time, 7,045,228 KiB peak RSS, 0 swap, inside a memory-capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`). All 265 `#print axioms` lines in `proofs/AXIOMS.txt` (67 Goldilocks) lie within `[propext, Classical.choice, Quot.sound]`.
