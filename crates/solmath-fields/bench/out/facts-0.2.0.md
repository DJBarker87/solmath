# solmath-fields 0.2.0 and solmath-hash 0.1.0 facts

The crate versions in `Cargo.toml` are `solmath-fields` `0.2.0` and `solmath-hash` `0.1.0`. The sBPF v3 measurements used Anza platform-tools v1.57, sBPF v3, release optimisation level 3, fat LTO and one code generation unit, run in Mollusk 0.17.1. Re-measuring the split crates at revision `528cf3a` reproduced all 517 rows in `cu-overflow-off.tsv` and `cu-overflow-on.tsv` with `0.00` CU delta and reproduced `.text` and `.rodata` byte for byte across all nine feature sets in `size.tsv`. The [measurement method and comparator versions](../RESULTS.md) and [raw CU totals](../results.json) accompany the tables.

## Translation and proof coverage

Charon and Aeneas `nightly-2026.11.10-0d21a9e` translated both crates' release builds twice under `nightly-2026-09-17`, once with `overflow-checks = false` (`SolmathFields/Funs.lean`, `SolmathHash/Funs.lean`) and once with `overflow-checks = true` (`SolmathFieldsChecked/Funs.lean`, `SolmathHashChecked/Funs.lean`). For `solmath-fields`, the two translations agree byte for byte on `SolmathFields/Types.lean` and `SolmathFields/FunsExternal_Template.lean`, and differ in 107 of 1,214 function definitions. For `solmath-hash`, Charon translates the crate together with its `solmath-fields` dependency (`--include solmath_fields`), producing zero opaque external declarations, agreeing byte for byte on `SolmathHash/Types.lean`, and differing in 50 of 465 function definitions (`157` of `1,679` combined; see `proofs/CHECKS-ON.md`). `DepBridge.lean` proves 46 definitional equalities linking the shared `solmath-fields` symbols inside `SolmathHash` back to `SolmathFields`. Lean 4.36.0-rc2 checked all 46 modules (3 generated checks-off files for `solmath-fields`, 2 generated checks-off files for `solmath-hash`, 1 cross-crate bridge module, 22 original proof files, 2 generated checks-on files, 3 helper modules, 6 refinement modules and 7 checked-statement modules). The coverage index (`proofs/coverage.tsv`) contains 491 public functions (435 in `solmath-fields` and 56 in `solmath-hash`) and 515 theorem references per overflow-check setting (459 in `solmath-fields` and 56 in `solmath-hash`). The axiom check covers every reference across both settings and all 1,423 refinement equalities (966 under `Refinement` and 457 under `RefinementHash`). Among 2,512 printed results in `proofs/AXIOMS.txt`, the only dependencies are `propext`, `Classical.choice` and `Quot.sound`. The proof chain relies on the Charon and Aeneas translation and core model, the Lean 4.36.0-rc2 kernel, the Rust compiler, and the two hand-written definitions for `?` on `Option` in `FunsExternal.lean`.

| Source | Functions |
| :-- | --: |
| `solmath_fields::baby_bear` | 49 |
| `solmath_fields::baby_bear::decic` | 30 |
| `solmath_fields::baby_bear::quintic` | 51 |
| `solmath_fields::decic` | 25 |
| `solmath_fields::goldilocks` | 58 |
| `solmath_fields::goldilocks::lanes` | 10 |
| `solmath_fields::koala_bear` | 49 |
| `solmath_fields::koala_bear::decic` | 30 |
| `solmath_fields::koala_bear::quintic` | 51 |
| `solmath_fields::m31` | 21 |
| `solmath_fields::qm31` | 12 |
| `solmath_fields::quintic` | 49 |
| `solmath_hash::poseidon2::baby_bear::w16` | 3 |
| `solmath_hash::poseidon2::baby_bear::w16::merkle` | 4 |
| `solmath_hash::poseidon2::baby_bear::w24` | 3 |
| `solmath_hash::poseidon2::baby_bear::w24::merkle` | 4 |
| `solmath_hash::poseidon2::goldilocks::w12` | 3 |
| `solmath_hash::poseidon2::goldilocks::w12::merkle` | 4 |
| `solmath_hash::poseidon2::goldilocks::w16` | 3 |
| `solmath_hash::poseidon2::goldilocks::w16::merkle` | 4 |
| `solmath_hash::poseidon2::goldilocks::w8` | 3 |
| `solmath_hash::poseidon2::goldilocks::w8::merkle` | 4 |
| `solmath_hash::poseidon2::koala_bear::w16` | 3 |
| `solmath_hash::poseidon2::koala_bear::w16::merkle` | 4 |
| `solmath_hash::poseidon2::koala_bear::w24` | 3 |
| `solmath_hash::poseidon2::koala_bear::w24::merkle` | 4 |
| `solmath_hash::poseidon2::m31` | 3 |
| `solmath_hash::poseidon2::m31::merkle` | 4 |
| `solmath_fields` subtotal | 435 |
| `solmath_hash` subtotal | 56 |
| Total | 491 |

| Proof file | Theorems and lemmas | Non-private | All declarations |
| :-- | --: | --: | --: |
| `Arith.lean` | 29 | 29 | 36 |
| `BabyBear.lean` | 108 | 79 | 122 |
| `BabyBearDecic.lean` | 77 | 42 | 90 |
| `BabyBearPoseidon2.lean` | 191 | 177 | 252 |
| `BabyBearQuintic.lean` | 198 | 133 | 233 |
| `Bytes.lean` | 21 | 21 | 25 |
| `Common.lean` | 23 | 23 | 25 |
| `Decic.lean` | 50 | 34 | 57 |
| `DepBridge.lean` | 46 | 46 | 46 |
| `Field.lean` | 33 | 18 | 35 |
| `Goldilocks.lean` | 150 | 136 | 162 |
| `GoldilocksExt.lean` | 120 | 78 | 141 |
| `GoldilocksPoseidon2.lean` | 101 | 48 | 133 |
| `Inv.lean` | 24 | 8 | 27 |
| `KoalaBear.lean` | 74 | 60 | 85 |
| `KoalaBearDecic.lean` | 65 | 41 | 75 |
| `KoalaBearExt.lean` | 61 | 41 | 74 |
| `KoalaBearPoseidon.lean` | 188 | 165 | 255 |
| `KoalaBearQuintic.lean` | 190 | 116 | 225 |
| `Poseidon.lean` | 51 | 32 | 71 |
| `Qm31.lean` | 22 | 22 | 29 |
| `Quintic.lean` | 209 | 128 | 263 |
| `Sponge.lean` | 36 | 31 | 44 |
| `CheckedBabyBear.lean` | 137 | 137 | 137 |
| `CheckedBounds.lean` | 3 | 3 | 4 |
| `CheckedGoldilocks.lean` | 71 | 71 | 71 |
| `CheckedKoalaBear.lean` | 137 | 137 | 137 |
| `CheckedM31.lean` | 35 | 35 | 35 |
| `CheckedOps.lean` | 9 | 9 | 9 |
| `CheckedPoseidon.lean` | 56 | 56 | 56 |
| `CheckedQm31.lean` | 3 | 1 | 3 |
| `CheckedTower.lean` | 79 | 79 | 79 |
| `RefineBabyBear.lean` | 268 | 268 | 268 |
| `RefineGoldilocks.lean` | 258 | 258 | 258 |
| `RefineKoalaBear.lean` | 256 | 256 | 256 |
| `RefineM31.lean` | 73 | 73 | 73 |
| `RefinePoseidon.lean` | 457 | 457 | 457 |
| `RefineTower.lean` | 110 | 110 | 110 |
| `Transfer.lean` | 0 | 0 | 1 |
| Total (39 files) | 4019 | 3458 | 4459 |

## Reproduction records

Release tests, the 7-set feature matrix per crate, rustdoc, Clippy, `no_std` target check (`thumbv7em-none-eabihf`), `cargo package` and `cargo fmt --check` ran under Rust `1.93.0`. The MSRV check ran under Rust `1.79.0` for `solmath`, `solmath-fields` and `solmath-hash`. Build-host Lean and sBPF runs executed in a systemd scope capped at `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`, with Lean single-threaded (`-j1`, 900-second timeout per module) and Rust builds at `-j2`. Peak RSS is the maximum reported by GNU time in KiB. In both overflow-check settings, `solmath-fields` passes 70 integration tests (plus 1 `#[ignore]` accumulator-capacity stress test) across 6 test files and 68 doctests in the repository (62 integration tests plus 1 ignored and 68 doctests in the published `.crate`, which excludes `tests/goldilocks_opt.rs` and `tests/oracle_ed968ae/`), alongside 5 debug `from_canonical` contract tests. In both overflow-check settings, `solmath-hash` passes 32 integration tests across 6 test files and 4 doctests in the repository (29 integration tests and 4 doctests in the published `.crate`, which excludes `tests/goldilocks_opt.rs`). The benchmark runner passed all six comparator differential suites.

| Run | Revision | Exit | Wall time (s) | Peak RSS (KiB) | Swap events |
|:--|:--|--:|--:|--:|--:|
| `proofs/check.sh` (all four translations, 46 modules `-j1`, coverage, 2,512 axioms) | `528cf3a` | 0 | 2,289.47 | 5,636,204 | 0 |
| `bench/cu.sh` (`overflow-checks=false`, 517 rows, 0.00 CU delta vs baseline) | `528cf3a` | 0 | 74.22 | 380,732 | 0 |
| `bench/cu.sh` (`overflow-checks=true`, 517 rows, 0.00 CU delta vs baseline) | `528cf3a` | 0 | 56.84 | 381,988 | 0 |
| `bench/stack` (`sbpfv3-solana-solana`, `-Z emit-stack-sizes`, 800 B max frame) | `528cf3a` | 0 | 4.03 | 202,868 | 0 |
| Benchmark runner comparator tests (`runner diff`, 6 suites) | `528cf3a` | 0 | 0.29 | 3,168 | 0 |
| `bench/size-cases.sh` (7 profiles, 686 programs, clean export) | `bf874e4` | 0 | 158.58 | 204,476 | 0 |
| `PROBE=size-compare bench/size-cases.sh` (profile `anchor`, 177 programs, clean export) | `bf874e4` | 0 | 54.39 | 374,728 | 0 |

| File | SHA-256 |
| :-- | --: |
| `proofs/lean/SolmathFields/Types.lean` | `aea6e33bc29c6c5d8d690fe4f49390ef5e277c1b50e59144cd4610e56f6cd04d` |
| `proofs/lean/SolmathFields/Funs.lean` | `ebe17d1c9c1a29274e2bafcb9f9561cc34f07d39ffbf373796066378e4d39822` |
| `proofs/lean/SolmathFields/FunsExternal.lean` | `df057687415ebcab088479eb4fb4e51ae348ffb6d4e8f5ac268910e811604889` |
| `proofs/lean/SolmathFieldsChecked/Funs.lean` | `aea73d78d90813e78d888f855f6f31256c294db94becd72682de557a5a9d8e72` |
| `proofs/lean/SolmathHash/Types.lean` | `399a5295991b87a065b0a93f0b798152ceb9c8ba5503582ae6dea1db22b5f66c` |
| `proofs/lean/SolmathHash/Funs.lean` | `5231bb38e165852f011266beda8c7aee8a29599691f68c11ee059e4477d80471` |
| `proofs/lean/SolmathHashChecked/Funs.lean` | `27428436411c4880be463cf54aaccb8c31d2864ef23fded044222f9ae79d5bf7` |
| `proofs/AXIOMS.txt` | `700b6da8fc0c44390f945fbc71ae3373dbf916aff15bd3960817f0cb1a547864` |
| `bench/results.json` | `d2df3f90183258e7bf8cba7c24872ddf3be04a40110fbc8f6dd8ab450e3fd0af` |
| `bench/out/cu-overflow-off.tsv` | `26e5e1ba157e03081b9358748448074495d45c164f83948a211d25829b920b08` |
| `bench/out/cu-overflow-on.tsv` | `2c10fd82a72c9dffcb2fc54c5c2efa2af354fcdd4ee2e0497cf4cf09c1b490d9` |
| `bench/out/size.tsv` | `c72e32fa6c51c1096cca90817b0f5f34d207030d0f044738b34673b2486b2e70` |
| `bench/out/size-cases.tsv` | `8893b32beea31efc39ded2253efadbcad3010029dcc8d6e2c4f8d3be5a1eb1c5` |
| `bench/out/size-compare.tsv` | `01a280f8898a5281b7f0b2bb70bc14053e70636dde9126cf77bfd8b4277d1bda` |
| `bench/out/stack.tsv` | `141b3cd94d43e5a2d38b9500816c3556893b1406b9353b0b96e5c6db541f1dd1` |
| `bench/out/TABLES.md` | `55b5643f986feb7a9a06d2b34fe93a5c439c6d268c500c1a12bf4aaef4d580a0` |

## Standings against the fastest comparator

For each of the 142 operation keys shared with an external library, I compared the measured CU per operation at the precision of the runner (two decimal places). The packed column refers to the ordinary public types. Where a wide implementation exists, the second comparison takes the lower of the two SolMath costs. Reference kernels measure overhead and do not enter the comparison. The fixed-chain Goldilocks inverses (`gl.inv`, `gl2.inv`, `gl5.inv`) and public-input variable-time Goldilocks inverses (`gl.inv_vartime`, `gl2.inv_vartime`, `gl5.inv_vartime`) each sit alongside Plonky3 0.8.0's variable-time `try_inverse` on separate keys. For `dot.bb` and `dot.kb`, Plonky3 0.8.0 is measured with `p3-monty-31`'s fixed-array `dot_product::<1000>`. Run `python3 bench/standings.py` to reproduce the counts.

| SolMath representation | Overflow checks | Ahead | Tied | Behind |
|:--|:--|--:|--:|--:|
| Packed | off | 127 | 8 | 7 |
| Packed | on | 130 | 9 | 3 |
| Best of packed and wide | off | 129 | 9 | 4 |
| Best of packed and wide | on | 132 | 10 | 0 |

### Operations with a faster comparator

| Operation | Checks | Packed CU | Best including wide CU | Comparator CU | Fastest comparator |
|:--|:--|--:|--:|--:|:--|
| `gl.inv` | off | 1,878.75 | 1,878.75 | 1,632.12 | Plonky3 0.8.0 |
| `gl2.inv` | off | 2,041.25 | 2,041.25 | 1,957.25 | Plonky3 0.8.0 |
| `kb.mul` | off | 2.88 | 2.62 | 2.62 | zqash-core (ad3ab6f2) |
| `kb4.mul` | off | 68.50 | 67.50 | 67.50 | ed25519-pokos (7dfab6fd) |
| `kb4.mul_base` | off | 9.62 | 8.62 | 8.88 | ed25519-pokos (7dfab6fd) |
| `kb5.mul_base` | off | 12.12 | 12.12 | 11.88 | zqash-core (ad3ab6f2) |
| `m31.neg` | off | 6.62 | 6.62 | 5.62 | Plonky3 0.8.0 |
| `kb.mul` | on | 2.88 | 2.62 | 2.62 | zqash-core (ad3ab6f2) |
| `kb4.mul_base` | on | 9.62 | 8.62 | 8.62 | ed25519-pokos (7dfab6fd) |
| `kb4.sub` | on | 15.00 | 13.00 | 14.88 | ed25519-pokos (7dfab6fd) |

### Counts by comparator

Each entry lists ahead / tied / behind for the keys shared with the named comparator.

| Comparator | Packed off | Packed on | Including wide off | Including wide on |
| :-- | --: | --: | --: | --: |
| Aspis Pool (vendored) | 3 / 0 / 0 | 3 / 0 / 0 | 3 / 0 / 0 | 3 / 0 / 0 |
| Plonky3 0.8.0 | 127 / 3 / 3 | 130 / 3 / 0 | 127 / 3 / 3 | 130 / 3 / 0 |
| Starkraft stark-field | 12 / 3 / 0 | 13 / 2 / 0 | 13 / 2 / 0 | 13 / 2 / 0 |
| aten-constraints (a9401253) | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 |
| audren-stark-core (9192e4a0) | 14 / 2 / 0 | 14 / 2 / 0 | 14 / 2 / 0 | 14 / 2 / 0 |
| ed25519-pokos (7dfab6fd) | 2 / 0 / 2 | 2 / 0 / 2 | 3 / 1 / 0 | 3 / 1 / 0 |
| risc0-core 3.0.2 | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 |
| sbpf-stark-preview (8a8839bb) | 5 / 0 / 0 | 5 / 0 / 0 | 5 / 0 / 0 | 5 / 0 / 0 |
| zk9-withdraw-arith (848c8bee) | 5 / 2 / 0 | 5 / 2 / 0 | 6 / 1 / 0 | 6 / 1 / 0 |
| zqash-core (ad3ab6f2) | 7 / 0 / 2 | 7 / 1 / 1 | 7 / 1 / 1 | 7 / 2 / 0 |

### All shared operations

The benchmark contains 517 measured rows per overflow setting and 142 operation keys with an external comparison. Each pair gives CU with checks off and on. A single figure applies to both settings.

| Operation | Packed CU | Wide CU | Best external CU off | Best external CU on |
| :-- | --: | --: | --: | --: |
| `bb.add` | 3.12 |  | 5.88 · Starkraft stark-field, zk9-withdraw-arith (848c8bee) | 5.88 · zk9-withdraw-arith (848c8bee) |
| `bb.inv` | 88.62 |  | 462.75 · Starkraft stark-field | 462.62 · Starkraft stark-field |
| `bb.monty` | 11.75 |  | 12.00 · Starkraft stark-field | 12.00 · Starkraft stark-field |
| `bb.mul` | 2.88 | 2.62 | 2.88 · Starkraft stark-field, zk9-withdraw-arith (848c8bee) | 2.88 · zk9-withdraw-arith (848c8bee) |
| `bb.neg` | 7.62 |  | 8.75 · Plonky3 0.8.0, Starkraft stark-field, zk9-withdraw-arith (848c8bee) | 8.75 · Plonky3 0.8.0, Starkraft stark-field |
| `bb.square` | 2.88 |  | 2.88 · Starkraft stark-field | 2.88 · Starkraft stark-field |
| `bb.sub` | 3.88 |  | 5.88 · zk9-withdraw-arith (848c8bee) | 5.88 · zk9-withdraw-arith (848c8bee) |
| `bb.u32` | 5.62 |  | 5.62 · Starkraft stark-field, zk9-withdraw-arith (848c8bee) | 5.62 · Starkraft stark-field, zk9-withdraw-arith (848c8bee) |
| `bb4.add` | 16 | 14.12 | 23.68 · risc0-core 3.0.2 | 24.05 · sbpf-stark-preview (8a8839bb) |
| `bb4.bytes` | 23 |  | 121.62 · Starkraft stark-field | 121.50 · Starkraft stark-field |
| `bb4.inv` | 171.38 |  | 649.12 · Starkraft stark-field | 788.38 · Starkraft stark-field |
| `bb4.mul` | 68.5 | 67.5 / 68.5 | 71.75 · Starkraft stark-field | 71.50 · Starkraft stark-field |
| `bb4.square` | 38.75 | 37.75 | 46.91 · Starkraft stark-field | 47.41 · Starkraft stark-field |
| `bb4.sub` | 15 | 13 | 26.89 · Starkraft stark-field | 28.29 · Starkraft stark-field |
| `bb5.add` | 20.38 |  | 36.50 · Plonky3 0.8.0 | 61.34 · Plonky3 0.8.0 |
| `bb5.frobenius` | 9.62 |  | 85.75 · Plonky3 0.8.0 | 85.97 · Plonky3 0.8.0 |
| `bb5.inv` | 373.75 |  | 1,976.00 · Plonky3 0.8.0 | 2,573.00 · Plonky3 0.8.0 |
| `bb5.mul` | 119.12 |  | 295.02 · Plonky3 0.8.0 | 375.52 · Plonky3 0.8.0 |
| `bb5.square` | 62.38 |  | 216.18 · Plonky3 0.8.0 | 241.84 · Plonky3 0.8.0 |
| `bb5.sub` | 23.5 |  | 59.41 · Plonky3 0.8.0 | 59.62 · Plonky3 0.8.0 |
| `dot.bb` | 4,905 |  | 6,964.00 · Plonky3 0.8.0 | 23,860.00 · Plonky3 0.8.0 |
| `dot.kb` | 4,905 |  | 5,771.75 · audren-stark-core (9192e4a0) | 5,771.75 · audren-stark-core (9192e4a0) |
| `gl.add` | 6.68 |  | 15.50 · Plonky3 0.8.0 | 13.63 · Plonky3 0.8.0 |
| `gl.inv` | 1,878.75 |  | 1,632.12 · Plonky3 0.8.0 | 3,017.62 · Plonky3 0.8.0 |
| `gl.inv_vartime` | 245 |  | 1,632.12 · Plonky3 0.8.0 | 3,017.62 · Plonky3 0.8.0 |
| `gl.mul` | 35.87 |  | 64.88 · Plonky3 0.8.0 | 69.45 · Plonky3 0.8.0 |
| `gl.neg` | 7.62 |  | 7.62 · Plonky3 0.8.0 | 7.62 · Plonky3 0.8.0 |
| `gl.pow` | 2,963.19 |  | 6,379.00 · Plonky3 0.8.0 | 6,910.38 · Plonky3 0.8.0 |
| `gl.square` | 24.09 |  | 63.56 · Plonky3 0.8.0 | 68.50 · Plonky3 0.8.0 |
| `gl.sub` | 4.24 |  | 7.12 · Plonky3 0.8.0 | 7.12 · Plonky3 0.8.0 |
| `gl.u64` | 5.62 |  | 5.62 · Plonky3 0.8.0 | 5.62 · Plonky3 0.8.0 |
| `gl2.add` | 12.81 |  | 29.00 · Plonky3 0.8.0 | 27.63 · Plonky3 0.8.0 |
| `gl2.inv` | 2,041.25 |  | 1,957.25 · Plonky3 0.8.0 | 3,373.75 · Plonky3 0.8.0 |
| `gl2.inv_vartime` | 489.25 |  | 1,957.25 · Plonky3 0.8.0 | 3,373.75 · Plonky3 0.8.0 |
| `gl2.mul` | 156.86 |  | 331.81 · Plonky3 0.8.0 | 354.82 · Plonky3 0.8.0 |
| `gl2.neg` | 12.62 |  | 12.62 · Plonky3 0.8.0 | 12.62 · Plonky3 0.8.0 |
| `gl2.square` | 109.98 |  | 275.83 · Plonky3 0.8.0 | 289.42 · Plonky3 0.8.0 |
| `gl2.sub` | 7.99 |  | 13.85 · Plonky3 0.8.0 | 14.47 · Plonky3 0.8.0 |
| `gl5.add` | 43.82 |  | 79.56 · Plonky3 0.8.0 | 73.56 · Plonky3 0.8.0 |
| `gl5.inv` | 4,553.62 |  | 7,024.50 · Plonky3 0.8.0 | 8,525.00 · Plonky3 0.8.0 |
| `gl5.inv_vartime` | 2,911.12 |  | 7,024.50 · Plonky3 0.8.0 | 8,525.00 · Plonky3 0.8.0 |
| `gl5.mul` | 898.98 |  | 1,909.73 · Plonky3 0.8.0 | 1,960.71 · Plonky3 0.8.0 |
| `gl5.neg` | 27.88 |  | 33.25 · Plonky3 0.8.0 | 33.25 · Plonky3 0.8.0 |
| `gl5.square` | 631.65 |  | 1,186.44 · Plonky3 0.8.0 | 1,225.32 · Plonky3 0.8.0 |
| `gl5.sub` | 26.31 |  | 41.55 · Plonky3 0.8.0 | 42.74 · Plonky3 0.8.0 |
| `ip.bb` | 11,030 |  | 14,019.25 · Starkraft stark-field | 14,019.25 · Starkraft stark-field |
| `ip.gl` | 53,664 / 53,665 |  | 82,726.00 · Plonky3 0.8.0 | 86,725.00 · Plonky3 0.8.0 |
| `ip.kb` | 11,030 |  | 24,173.00 · Plonky3 0.8.0 | 27,178.00 · Plonky3 0.8.0 |
| `ip.m31` | 11,030 |  | 26,249.75 · Plonky3 0.8.0 | 26,249.75 · Plonky3 0.8.0 |
| `kb.add` | 3.12 |  | 4.89 · audren-stark-core (9192e4a0) | 4.89 · audren-stark-core (9192e4a0) |
| `kb.inv` | 88.62 |  | 370.62 · zqash-core (ad3ab6f2) | 310.62 · zqash-core (ad3ab6f2) |
| `kb.mul` | 2.88 | 2.62 | 2.62 · zqash-core (ad3ab6f2) | 2.62 · zqash-core (ad3ab6f2) |
| `kb.neg` | 7.62 |  | 8.75 · Plonky3 0.8.0, audren-stark-core (9192e4a0) | 8.75 · Plonky3 0.8.0, audren-stark-core (9192e4a0) |
| `kb.reduce` | 2.88 |  | 2.88 · audren-stark-core (9192e4a0) | 2.88 · audren-stark-core (9192e4a0) |
| `kb.square` | 2.88 |  | 11.11 · audren-stark-core (9192e4a0) | 11.11 · audren-stark-core (9192e4a0) |
| `kb.sub` | 3.88 |  | 5.87 · audren-stark-core (9192e4a0) | 5.87 · audren-stark-core (9192e4a0) |
| `kb.u32` | 5.62 |  | 5.62 · audren-stark-core (9192e4a0) | 5.62 · audren-stark-core (9192e4a0) |
| `kb4.add` | 16 | 14.12 | 18.04 · ed25519-pokos (7dfab6fd) | 26.98 · audren-stark-core (9192e4a0) |
| `kb4.dot_base` | 4,860 |  | 7,952.50 · audren-stark-core (9192e4a0) | 8,083.50 · audren-stark-core (9192e4a0) |
| `kb4.inv` | 170 |  | 753.75 · audren-stark-core (9192e4a0) | 753.75 · audren-stark-core (9192e4a0) |
| `kb4.mul` | 68.5 | 67.5 / 68 | 67.50 · ed25519-pokos (7dfab6fd) | 79.75 · ed25519-pokos (7dfab6fd) |
| `kb4.mul_base` | 9.62 | 8.62 | 8.88 · ed25519-pokos (7dfab6fd) | 8.62 · ed25519-pokos (7dfab6fd) |
| `kb4.square` | 38.75 | 37.75 | 102.81 · audren-stark-core (9192e4a0) | 102.81 · audren-stark-core (9192e4a0) |
| `kb4.sub` | 15 | 13 | 17.07 · ed25519-pokos (7dfab6fd) | 14.88 · ed25519-pokos (7dfab6fd) |
| `kb5.add` | 20.38 |  | 34.50 · zqash-core (ad3ab6f2) | 34.50 · zqash-core (ad3ab6f2) |
| `kb5.dot_base` | 6,141 / 6,142 |  | 7,853.00 · zqash-core (ad3ab6f2) | 13,423.00 · zqash-core (ad3ab6f2) |
| `kb5.frobenius` | 67.25 / 66.75 |  | 142.57 · Plonky3 0.8.0 | 155.88 · Plonky3 0.8.0 |
| `kb5.inv` | 604.75 |  | 2,444.50 · Plonky3 0.8.0 | 3,127.50 · Plonky3 0.8.0 |
| `kb5.mul` | 133.88 / 132.88 |  | 144.50 · zqash-core (ad3ab6f2) | 248.50 · zqash-core (ad3ab6f2) |
| `kb5.mul_base` | 12.12 / 11.88 |  | 11.88 · zqash-core (ad3ab6f2) | 11.88 · zqash-core (ad3ab6f2) |
| `kb5.square` | 72.25 / 71.88 |  | 272.24 · Plonky3 0.8.0 | 338.17 · Plonky3 0.8.0 |
| `kb5.sub` | 24.62 / 23.75 |  | 39.50 · zqash-core (ad3ab6f2) | 47.50 · zqash-core (ad3ab6f2) |
| `m31.add` | 3.12 |  | 7.86 · Plonky3 0.8.0 | 7.86 · Plonky3 0.8.0 |
| `m31.inv` | 89.62 |  | 1,026.75 · Plonky3 0.8.0 | 1,452.38 · Plonky3 0.8.0 |
| `m31.mul` | 2.88 | 2.62 | 12.75 · Plonky3 0.8.0 | 12.75 · Plonky3 0.8.0 |
| `m31.neg` | 6.62 |  | 5.62 · Plonky3 0.8.0 | 8.62 · Plonky3 0.8.0 |
| `m31.reduce` | 2.88 |  | 11.25 · sbpf-stark-preview (8a8839bb) | 12.25 · sbpf-stark-preview (8a8839bb) |
| `m31.square` | 2.88 |  | 13.07 · Plonky3 0.8.0 | 13.07 · Plonky3 0.8.0 |
| `m31.sub` | 3.88 |  | 7.76 · Plonky3 0.8.0 | 10.79 · Plonky3 0.8.0 |
| `m31.u32` | 5.62 |  | 18.62 · Plonky3 0.8.0 | 18.62 · Plonky3 0.8.0 |
| `p2.bbw16.compress` | 4,654 |  | 19,345.88 · Plonky3 0.8.0 | 21,010.62 · Plonky3 0.8.0 |
| `p2.bbw16.hash16` | 9,539 |  | 38,688.88 · Plonky3 0.8.0 | 42,023.00 · Plonky3 0.8.0 |
| `p2.bbw16.hash64` | 38,063 |  | 154,638.00 · Plonky3 0.8.0 | 167,968.50 · Plonky3 0.8.0 |
| `p2.bbw16.hash8` | 4,785 |  | 19,353.88 · Plonky3 0.8.0 | 21,020.75 · Plonky3 0.8.0 |
| `p2.bbw16.merkle20` | 93,246 / 93,287 |  | 386,698.00 · Plonky3 0.8.0 | 420,001.00 · Plonky3 0.8.0 |
| `p2.bbw16.pair32` | 14,395 |  | 58,277.00 · Plonky3 0.8.0 | 63,273.00 · Plonky3 0.8.0 |
| `p2.bbw16.perm` | 4,624 |  | 19,292.38 · Plonky3 0.8.0 | 20,959.62 · Plonky3 0.8.0 |
| `p2.bbw24.compress` | 8,259 |  | 36,691.88 · Plonky3 0.8.0 | 40,398.25 · Plonky3 0.8.0 |
| `p2.bbw24.hash16` | 8,533 |  | 36,746.75 · Plonky3 0.8.0 | 40,456.25 · Plonky3 0.8.0 |
| `p2.bbw24.hash64` | 34,003 |  | 146,869.25 · Plonky3 0.8.0 | 161,713.00 · Plonky3 0.8.0 |
| `p2.bbw24.hash8` | 8,398 |  | 36,699.50 · Plonky3 0.8.0 | 40,410.88 · Plonky3 0.8.0 |
| `p2.bbw24.merkle20` | 165,363 / 165,395 |  | 734,321.00 · Plonky3 0.8.0 | 808,514.00 · Plonky3 0.8.0 |
| `p2.bbw24.pair32` | 16,990 |  | 73,622.00 · Plonky3 0.8.0 | 81,048.00 · Plonky3 0.8.0 |
| `p2.bbw24.perm` | 8,224 |  | 36,607.12 · Plonky3 0.8.0 | 40,316.50 · Plonky3 0.8.0 |
| `p2.glw12.compress` | 22,714.75 |  | 48,197.25 · Plonky3 0.8.0 | 51,527.00 · Plonky3 0.8.0 |
| `p2.glw12.hash16` | 45,696.5 |  | 96,437.50 · Plonky3 0.8.0 | 103,103.50 · Plonky3 0.8.0 |
| `p2.glw12.hash64` | 182,618.75 |  | 385,508.00 · Plonky3 0.8.0 | 412,179.25 · Plonky3 0.8.0 |
| `p2.glw12.hash8` | 22,864.75 |  | 48,246.25 · Plonky3 0.8.0 | 51,581.38 · Plonky3 0.8.0 |
| `p2.glw12.merkle20` | 454,143 |  | 964,586.00 · Plonky3 0.8.0 | 1,031,273.00 · Plonky3 0.8.0 |
| `p2.glw12.pair32` | 45,677 |  | 96,578.00 · Plonky3 0.8.0 | 103,252.00 · Plonky3 0.8.0 |
| `p2.glw12.perm` | 22,676.75 |  | 48,147.88 · Plonky3 0.8.0 | 51,480.62 · Plonky3 0.8.0 |
| `p2.glw16.compress` | 29,108.12 |  | 63,241.88 · Plonky3 0.8.0 | 67,773.88 · Plonky3 0.8.0 |
| `p2.glw16.hash16` | 58,414.75 |  | 126,563.50 · Plonky3 0.8.0 | 135,609.75 · Plonky3 0.8.0 |
| `p2.glw16.hash64` | 175,555.25 |  | 379,613.50 · Plonky3 0.8.0 | 406,776.50 · Plonky3 0.8.0 |
| `p2.glw16.hash8` | 29,234.62 |  | 63,330.62 · Plonky3 0.8.0 | 67,859.12 · Plonky3 0.8.0 |
| `p2.glw16.merkle20` | 581,878 |  | 1,266,266.00 · Plonky3 0.8.0 | 1,356,828.00 · Plonky3 0.8.0 |
| `p2.glw16.pair32` | 29,393 |  | 63,510.00 · Plonky3 0.8.0 | 68,050.00 · Plonky3 0.8.0 |
| `p2.glw16.perm` | 29,046.62 |  | 63,225.12 · Plonky3 0.8.0 | 67,752.62 · Plonky3 0.8.0 |
| `p2.glw8.compress` | 15,866.25 |  | 33,782.62 · Plonky3 0.8.0 | 36,278.88 · Plonky3 0.8.0 |
| `p2.glw8.hash16` | 63,629.88 |  | 135,185.38 · Plonky3 0.8.0 | 145,160.12 · Plonky3 0.8.0 |
| `p2.glw8.hash64` | 254,483.75 |  | 540,547.25 · Plonky3 0.8.0 | 580,434.00 · Plonky3 0.8.0 |
| `p2.glw8.hash8` | 31,831.25 |  | 67,614.62 · Plonky3 0.8.0 | 72,596.25 · Plonky3 0.8.0 |
| `p2.glw8.merkle20` | 317,062 |  | 676,198.00 · Plonky3 0.8.0 | 726,081.00 · Plonky3 0.8.0 |
| `p2.glw8.pair32` | 47,783 |  | 101,609.00 · Plonky3 0.8.0 | 109,074.00 · Plonky3 0.8.0 |
| `p2.glw8.perm` | 15,838 |  | 33,767.88 · Plonky3 0.8.0 | 36,256.75 · Plonky3 0.8.0 |
| `p2.kbw16.compress` | 4,853 |  | 18,172.50 · Plonky3 0.8.0 | 20,809.00 · Plonky3 0.8.0 |
| `p2.kbw16.hash16` | 9,937 |  | 36,377.38 · Plonky3 0.8.0 | 41,643.50 · Plonky3 0.8.0 |
| `p2.kbw16.hash64` | 39,655 |  | 145,408.25 · Plonky3 0.8.0 | 166,456.50 · Plonky3 0.8.0 |
| `p2.kbw16.hash8` | 4,984 |  | 18,213.00 · Plonky3 0.8.0 | 20,841.50 · Plonky3 0.8.0 |
| `p2.kbw16.merkle20` | 97,253 / 97,268 |  | 363,410.00 · Plonky3 0.8.0 | 416,065.00 · Plonky3 0.8.0 |
| `p2.kbw16.pair32` | 14,992 |  | 54,885.00 · Plonky3 0.8.0 | 62,779.00 · Plonky3 0.8.0 |
| `p2.kbw16.perm` | 4,823 |  | 6,854.00 · zqash-core (ad3ab6f2) | 10,756.00 · zqash-core (ad3ab6f2) |
| `p2.kbw24.compress` | 7,715 |  | 31,843.88 · Plonky3 0.8.0 | 35,876.00 · Plonky3 0.8.0 |
| `p2.kbw24.hash16` | 7,989 |  | 31,901.62 · Plonky3 0.8.0 | 35,930.88 · Plonky3 0.8.0 |
| `p2.kbw24.hash64` | 31,827 |  | 127,458.25 · Plonky3 0.8.0 | 143,584.50 · Plonky3 0.8.0 |
| `p2.kbw24.hash8` | 7,854 |  | 31,832.00 · Plonky3 0.8.0 | 35,866.50 · Plonky3 0.8.0 |
| `p2.kbw24.merkle20` | 154,486 / 154,505 |  | 637,492.00 · Plonky3 0.8.0 | 718,157.00 · Plonky3 0.8.0 |
| `p2.kbw24.pair32` | 15,902 |  | 63,997.00 · Plonky3 0.8.0 | 72,062.00 · Plonky3 0.8.0 |
| `p2.kbw24.perm` | 7,680 |  | 31,747.25 · Plonky3 0.8.0 | 35,772.25 · Plonky3 0.8.0 |
| `p2.m31w24.compress` | 8,614 |  | 29,876.12 · Aspis Pool (vendored) | 33,234.12 · Aspis Pool (vendored) |
| `p2.m31w24.hash16` | 17,454 |  | 70,674.38 · Plonky3 0.8.0 | 75,734.38 · Plonky3 0.8.0 |
| `p2.m31w24.hash64` | 43,977 |  | 176,690.25 · Plonky3 0.8.0 | 189,340.25 · Plonky3 0.8.0 |
| `p2.m31w24.hash8` | 8,749 |  | 35,333.25 · Plonky3 0.8.0 | 37,863.25 · Plonky3 0.8.0 |
| `p2.m31w24.merkle20` | 172,592 / 172,634 |  | 597,611.00 · Aspis Pool (vendored) | 664,771.00 · Aspis Pool (vendored) |
| `p2.m31w24.pair32` | 17,692 |  | 71,153.00 · Plonky3 0.8.0 | 76,213.00 · Plonky3 0.8.0 |
| `p2.m31w24.perm` | 8,575 |  | 29,826.00 · Aspis Pool (vendored) | 33,184.00 · Aspis Pool (vendored) |
| `qm31.add` | 16.12 |  | 29.15 · aten-constraints (a9401253) | 37.16 · Plonky3 0.8.0 |
| `qm31.inv` | 190.12 |  | 1,294.38 · aten-constraints (a9401253) | 1,376.12 · aten-constraints (a9401253) |
| `qm31.mul` | 78.5 / 78 |  | 280.88 · aten-constraints (a9401253) | 378.12 · Plonky3 0.8.0 |
| `qm31.neg` | 18.62 |  | 27.00 · aten-constraints (a9401253) | 38.50 · aten-constraints (a9401253) |
| `qm31.square` | 44 |  | 241.11 · Plonky3 0.8.0 | 272.73 · Plonky3 0.8.0 |
| `qm31.sub` | 15 |  | 26.17 · aten-constraints (a9401253) | 51.00 · aten-constraints (a9401253) |

## Goldilocks

The fixed-chain inverse computes 63 squares and nine products for each nonzero input. The Euclidean inverse (`try_inv_vartime`) takes a variable number of divisions and is for public inputs only. Plonky3 0.8.0's `Goldilocks::try_inverse` (and its degree-2 and degree-5 extension inverses) uses binary GCD and is also variable-time, so `gl.inv_vartime`, `gl2.inv_vartime` and `gl5.inv_vartime` place both variable-time inverses side by side on the same inputs while keeping `gl.inv`, `gl2.inv` and `gl5.inv` unchanged. In the dependent chain, inversion alternates between a value and its inverse. Both fresh-input rows include an XOR and reduction between inversions. The slice rows give the total for 1,000 elements. Each pair gives CU with overflow checks off and on, in order. A single number means the two measurements agree.

| Key | Operation | SolMath CU | Plonky3 0.8.0 CU |
| :-- | :-- | --: | --: |
| `gl.mul` | Goldilocks mul | 35.87 | 64.88 / 69.45 |
| `gl.square` | Goldilocks square | 24.09 | 63.56 / 68.5 |
| `gl.inv` | Goldilocks inverse (fixed chain; Plonky3 is variable-time) | 1,878.75 | 1,632.12 / 3,017.62 |
| `gl.inv_vartime` | Goldilocks variable-time inverse (same inputs as gl.inv) | 245 | 1,632.12 / 3,017.62 |
| `gl.inv_fresh` | Goldilocks fixed-chain inverse, fresh input each time, incl. one reduce(x ^ k) | 1,881.5 |  |
| `gl.inv_vartime_fresh` | Goldilocks variable-time inverse, fresh input each time, incl. one reduce(x ^ k) | 260.81 |  |
| `gl2.inv` | Goldilocks Ext2 inverse (fixed chain; Plonky3 is variable-time) | 2,041.25 | 1,957.25 / 3,373.75 |
| `gl2.inv_vartime` | Goldilocks Ext2 variable-time inverse | 489.25 | 1,957.25 / 3,373.75 |
| `gl5.inv` | Goldilocks Ext5 inverse (fixed chain; Plonky3 is variable-time) | 4,553.62 | 7,024.5 / 8,525 |
| `gl5.inv_vartime` | Goldilocks Ext5 variable-time inverse | 2,911.12 | 7,024.5 / 8,525 |
| `gl5.mul` | Goldilocks Ext5 mul | 898.98 | 1,909.73 / 1,960.71 |
| `gl5.square` | Goldilocks Ext5 square | 631.65 | 1,186.44 / 1,225.32 |
| `dot.gl` | Goldilocks dot_product, 1,000 terms | 29,101 / 29,102 |  |
| `gl.sum` | Goldilocks sum, 1,000 terms | 4,024 / 4,025 |  |
| `gl.eval_poly` | Goldilocks eval_poly, 1,000 terms | 36,205.25 |  |
| `p2.glw8.perm` | Goldilocks width 8 Poseidon2 permutation | 15,838 | 33,767.88 / 36,256.75 |
| `p2.glw12.perm` | Goldilocks width 12 Poseidon2 permutation | 22,676.75 | 48,147.88 / 51,480.62 |
| `p2.glw16.perm` | Goldilocks width 16 Poseidon2 permutation | 29,046.62 | 63,225.12 / 67,752.62 |

In a separate comparison I changed only the Poseidon2 implementation, keeping the optimised field kernels and the 0.2.0 Merkle helpers in both builds. I measured lower CU on all 24 rows with each overflow setting. The [experiment log](../experiments/goldilocks-opt.tsv) records both measurements for every row.

## Batches of 64 elements and Merkle paths of depth 20

In-place `batch_inv(vals, scratch)` overwrites the input on success. Out-of-place `batch_inv_into(xs, out)` preserves the input and requires equal slice lengths. In 0.1.0 the M31 names for these operations were `batch_inv_in_place` and `batch_inv`, respectively. `BabyBear` and `KoalaBear` `batch_inv` and `batch_inv_into` use four-wide unrolled loops, while `BabyBearExt5` and `BabyBearExt10` compute element adjoints and base-field norms and run Montgomery's trick on the base-field norms with one base-field inversion.

| Operation | CU off / on |
| :-- | --: |
| `m31.batch_inv_into` | 1,079 |
| `m31.batch_inv` | 1,073 |
| `bb.batch_inv` | 1,072 |
| `bb4.batch_inv` | 7,352 |
| `kb.batch_inv` | 1,072 |
| `kb4.batch_inv` | 7,289 |
| `bb.batch_inv_into` | 1,078 |
| `bb4.batch_inv_into` | 7,409 |
| `kb.batch_inv_into` | 1,078 |
| `kb4.batch_inv_into` | 7,345 |
| `p2.m31w24.merkle20_verify` | 172,541 |
| `p2.bbw16.merkle20_verify` | 93,192 |
| `p2.bbw24.merkle20_verify` | 165,339 |
| `p2.kbw16.merkle20_verify` | 97,172 |
| `p2.kbw24.merkle20_verify` | 154,459 |
| `bb5.batch_inv` | 20,930 |
| `bb10.batch_inv` | 49,210 |
| `kb5.batch_inv` | 30,217 |
| `kb10.batch_inv` | 62,917 |
| `gl.batch_inv` | 10,373 |
| `gl2.batch_inv` | 19,556 |
| `gl5.batch_inv` | 187,162 |
| `gl.batch_inv_vartime` | 8,688 |
| `gl2.batch_inv_vartime` | 18,317 |
| `gl5.batch_inv_vartime` | 185,187 |
| `bb5.batch_inv_into` | 20,248 |
| `bb10.batch_inv_into` | 49,455 |
| `kb5.batch_inv_into` | 28,028 / 27,644 |
| `kb10.batch_inv_into` | 59,577 |
| `gl.batch_inv_into` | 9,816 |
| `gl2.batch_inv_into` | 19,489 |
| `gl5.batch_inv_into` | 184,745 |
| `p2.glw8.merkle20_verify` | 317,067 |
| `p2.glw12.merkle20_verify` | 454,407 |
| `p2.glw16.merkle20_verify` | 581,785 |

## ELF sizes and largest stack frames

| Features | ELF bytes | Text bytes | Read-only data bytes |
| :-- | --: | --: | --: |
| none | 800 | 16 | 8 |
| m31 | 2944 | 2072 | 8 |
| m31 poseidon2 | 17560 | 14800 | 864 |
| baby-bear | 3560 | 2776 | 8 |
| baby-bear poseidon2 | 59408 | 55000 | 8 |
| koala-bear | 3072 | 2192 | 8 |
| koala-bear poseidon2 | 48632 | 44056 | 8 |
| goldilocks | 42088 | 41120 | 8 |
| goldilocks poseidon2 | 77200 | 71768 | 2312 |

The largest measured frame among 341 symbols occupied 800 bytes in `bb5_batch_inv_into`. The crate has no heap allocator.

| Function | Frame bytes |
| :-- | --: |
| `bb5_batch_inv_into` | 800 |
| `goldilocksext5_batch_inv` | 672 |
| `goldilocksext5_batch_inv_vartime` | 672 |
| `p2_goldilocks_w16_hash64` | 648 |
| `goldilocksext5_batch_inv_into` | 616 |
| `p2_goldilocks_w12_hash64` | 616 |
| `kb10_batch_inv` | 608 |
| `kb10_batch_inv_into` | 584 |
| `bb10_batch_inv` | 504 |
| `bb10_batch_inv_into` | 496 |
| `(own frame) goldilocks::dot_chunk` | 488 |
| `goldilocksext5_dot_product` | 368 |

## Program size

`bench/size-cases.sh PLATFORM_TOOLS_DIR` builds one sBPF program per case of `bench/size-cases` (98 programs) with platform-tools v1.57 and measures the file after `llvm-objcopy --strip-all`. The entrypoint of each program calls only the named public functions on inputs read from instruction data. Added bytes are the stripped ELF bytes of the program minus those of the bare program in the same profile. The figures below are for profile `anchor` (sBPF v3, `lto = "fat"`, `codegen-units = 1`, `overflow-checks = true`, opt-level 3); [size-cases.md](size-cases.md) has every case and [size-cases.tsv](size-cases.tsv) every profile.

| Program | Stripped ELF bytes | Added bytes |
| :-- | --: | --: |
| `bare`: entrypoint only, no dependency | 544 | |
| `linked_no_call`: depends on solmath-fields and solmath-hash with default features, calls nothing | 544 | 0 |
| `m31_mul`: one M31 multiply | 600 | 56 |

Added bytes for one multiply or one inverse:

| Type | `mul` | `try_inv` | `try_inv_vartime` |
| :-- | --: | --: | --: |
| `M31` | 56 | 672 |  |
| `BabyBear` | 56 | 664 |  |
| `KoalaBear` | 56 | 664 |  |
| `Goldilocks` | 504 | 5,432 | 656 |
| `Qm31` | 488 | 1,184 |  |
| `BabyBearExt4` | 344 | 1,160 |  |
| `KoalaBearExt4` | 344 | 1,152 |  |
| `Quintic` (M31) | 456 | 4,784 |  |
| `Decic` (M31) | 1,720 | 8,392 |  |
| `BabyBearExt5` | 400 | 3,072 |  |
| `BabyBearExt10` | 1,656 | 6,840 |  |
| `KoalaBearExt5` | 608 | 4,760 |  |
| `KoalaBearExt10` | 2,112 | 8,896 |  |
| `GoldilocksExt2` | 2,008 | 7,304 | 2,480 |
| `GoldilocksExt5` | 5,048 | 31,832 | 27,064 |

Added bytes for one Poseidon2 function of solmath-hash (`hash64`: hash of 64 field elements; `merkle_verify`: `merkle::root_from_path` and `merkle::verify_path`):

| Field and width | `permute` | `compress` | `hash64` | `merkle_verify` |
| :-- | --: | --: | --: | --: |
| M31 width 24 | 13,568 | 13,440 | 13,144 | 14,096 |
| BabyBear width 16 | 19,256 | 19,256 | 19,128 | 20,400 |
| BabyBear width 24 | 32,912 | 32,640 | 32,488 | 33,968 |
| KoalaBear width 16 | 15,376 | 15,376 | 15,248 | 16,520 |
| KoalaBear width 24 | 26,392 | 26,120 | 25,968 | 27,448 |
| Goldilocks width 8 | 9,008 | 9,008 | 9,032 | 9,648 |
| Goldilocks width 12 | 11,320 | 11,064 | 11,088 | 11,800 |
| Goldilocks width 16 | 13,384 | 12,856 | 12,848 | 13,688 |

Added bytes for programs that call several functions:

| Case | Functions called | Added bytes |
| :-- | --: | --: |
| `v_m31_qm31_core`: M31 and `Qm31`: base add, sub, mul, inverse; extension add, sub, mul, square, inverse, mul by base | 10 | 2,848 |
| `v_m31_qm31_all`: every probed function of M31 and `Qm31` | 24 | 6,080 |
| `v_m31_stark`: `v_m31_qm31_all` with Poseidon2 M31 width 24 `hash64` and `merkle_verify` | 26 | 20,688 |
| `v_bb_ext4_core`: BabyBear and `BabyBearExt4`, the same ten operations | 10 | 2,976 |
| `v_kb_ext4_core`: KoalaBear and `KoalaBearExt4`, the same ten operations | 10 | 2,592 |
| `v_gl_ext2_core`: Goldilocks and `GoldilocksExt2`, the same ten operations | 10 | 13,168 |
| `all_fields`: every probed function of solmath-fields | 204 | 406,880 |
| `all_p2`: every probed function of solmath-hash | 32 | 153,680 |
| `all`: every probed function of both crates | 236 | 564,512 |

The other profiles of `bench/size-cases.sh`, against `anchor` (difference in added bytes over the 97 programs other than `bare`):

| Profile | Settings | `linked_no_call` added | `m31_mul` added | Programs identical to `anchor` | Programs differing | Smallest difference | Largest difference | `all` added |
| :-- | :-- | --: | --: | --: | --: | --: | --: | --: |
| `anchor` | sBPF v3, fat LTO, 1 codegen unit, overflow checks on, opt-level 3 | 0 | 56 | 97 | 0 | 0 | 0 | 564,512 |
| `lto-unchecked` | `anchor` with overflow checks off | 0 | 56 | 97 | 0 | 0 | 0 | 564,512 |
| `cargo-default` | cargo release defaults (no LTO, 16 codegen units, checks off) | 0 | 56 | 29 | 68 | -11,240 | +13,192 | 564,856 |
| `cargo-default-checked` | `cargo-default` with overflow checks on | 0 | 56 | 29 | 68 | -11,240 | +13,192 | 564,856 |
| `opt-s` | `anchor` with opt-level "s" | 0 | 56 | 14 | 83 | -129,760 | +1,520 | 434,752 |
| `opt-z` | `anchor` with opt-level "z" | 0 | 56 | 12 | 85 | -71,224 | +18,256 | 493,288 |
| `v0` | `anchor` on sBPF v0 (`sbpf-solana-solana`) | 0 | 56 | 70 | 27 | +176 | +848 | 565,360 |

The programs are built and measured, not run. In profiles `opt-s` and `opt-z` the entrypoints of `all_p2` and `all` exceed the 4,096-byte sBPF stack frame; no other program of any profile does. Three builds of revision `bf874e4` (a Linux host in two directories, one of them a clean export, and a macOS host) gave the same stripped ELF, text and read-only data bytes in all 686 rows; between two builds the ELF bytes before stripping differed in at most 79 rows, by at most 120 bytes.

### Program size against other field libraries

`PROBE=size-compare bench/size-cases.sh PLATFORM_TOOLS_DIR anchor` builds the same kind of program for solmath-fields with solmath-hash, Starkraft `stark-field`, `sbpf-stark-preview` and Plonky3 0.8.0 at the revisions of the CU bench (177 programs, probe `bench/size-compare`). Each program builds its operands with the library's own constructor from integers and writes coordinates of the result back. Bytes are added stripped ELF bytes in profile `anchor`; CU is the figure of the CU bench with overflow checks on for the same operation and library. A dash marks an operation the library does not have. `stark-field` has BabyBear and its quartic extension only; `sbpf-stark-preview` has `m31_reduce64` and add and multiply of QM31 and of the BabyBear quartic extension only; neither has Poseidon2. [size-compare.md](size-compare.md) lists the functions each case calls.

| Operation | solmath bytes | CU | Starkraft bytes | CU | sbpf-stark-preview bytes | CU | Plonky3 0.8.0 bytes | CU |
| :-- | --: | --: | --: | --: | --: | --: | --: | --: |
| `m31.reduce` | 24 | 2.88 | – | – | 128 | 12.25 | – | – |
| `m31.add` | 64 | 3.12 | – | – | – | – | 312 | 7.86 |
| `m31.sub` | 80 | 3.88 | – | – | – | – | 344 | 10.79 |
| `m31.mul` | 56 | 2.88 | – | – | – | – | 352 | 12.75 |
| `m31.square` | 40 | 2.88 | – | – | – | – | 256 | 13.07 |
| `m31.inv` | 672 | 89.62 | – | – | – | – | 808 | 1,452.38 |
| `qm31.add` | 128 | 16.12 | – | – | 672 | 54.50 | 608 | 37.16 |
| `qm31.sub` | 144 | 15 | – | – | – | – | 664 | 52.94 |
| `qm31.mul` | 488 | 78 | – | – | 5,904 | 605 | 2,632 | 378.12 |
| `qm31.square` | 296 | 44 | – | – | – | – | 1,888 | 272.73 |
| `qm31.inv` | 1,184 | 190.12 | – | – | – | – | 3,920 | 1,856.25 |
| `bb.add` | 64 | 3.12 | 80 | 6.88 | – | – | 216 | 9.36 |
| `bb.sub` | 80 | 3.88 | 88 | 7 | – | – | 232 | 8.02 |
| `bb.mul` | 56 | 2.88 | 56 | 3 | – | – | 288 | 13.91 |
| `bb.square` | 40 | 2.88 | 40 | 2.88 | – | – | 264 | 13.75 |
| `bb.inv` | 664 | 88.62 | 224 | 462.62 | – | – | 976 | 1,321.62 |
| `bb4.add` | 128 | 16 | 144 | 42.61 | 192 | 24.05 | 400 | 46.62 |
| `bb4.sub` | 144 | 15 | 160 | 28.29 | – | – | 432 | 44.62 |
| `bb4.mul` | 344 | 68.50 | 376 | 71.50 | 2,552 | 983.16 | 1,240 | 244.21 |
| `bb4.square` | 232 | 38.75 | 1,040 | 47.41 | – | – | 1,232 | 172.89 |
| `bb4.inv` | 1,160 | 171.38 | 1,832 | 788.38 | – | – | 3,360 | 1,847.75 |
| `kb.add` | 64 | 3.12 | – | – | – | – | 216 | 9.20 |
| `kb.sub` | 80 | 3.88 | – | – | – | – | 232 | 8.18 |
| `kb.mul` | 56 | 2.88 | – | – | – | – | 288 | 13.90 |
| `kb.square` | 40 | 2.88 | – | – | – | – | 264 | 13.75 |
| `kb.inv` | 664 | 88.62 | – | – | – | – | 976 | 1,468.12 |
| `kb4.add` | 128 | 16 | – | – | – | – | 400 | 46.65 |
| `kb4.sub` | 144 | 15 | – | – | – | – | 432 | 44.63 |
| `kb4.mul` | 344 | 68.50 | – | – | – | – | 1,240 | 244.08 |
| `kb4.square` | 232 | 38.75 | – | – | – | – | 1,232 | 172.81 |
| `kb4.inv` | 1,152 | 170 | – | – | – | – | 3,360 | 1,852.75 |
| `gl.mul` | 504 | 35.87 | – | – | – | – | 744 | 69.45 |
| `gl.inv` | 5,432 | 1,878.75 | – | – | – | – | 2,976 | 3,017.62 |
| `gl.inv_vartime` | 656 | 245 | – | – | – | – | 2,976 | 3,017.62 |
| `gl5.mul` | 5,048 | 898.98 | – | – | – | – | 7,496 | 1,960.71 |
| `gl5.inv` | 31,832 | 4,553.62 | – | – | – | – | 17,128 | 8,525 |
| `gl5.inv_vartime` | 27,064 | 2,911.12 | – | – | – | – | 17,128 | 8,525 |
| `p2.m31w24.perm` | 13,568 | 8,575 | – | – | – | – | 7,640 | 37,811 |
| `p2.m31w24.compress` | 13,440 | 8,614 | – | – | – | – | 9,440 | 37,909.12 |
| `p2.m31w24.hash64` | 13,144 | 43,977 | – | – | – | – | 9,424 | 189,340.25 |
| `p2.m31w24.merkle` | 14,096 | 172,541 | – | – | – | – | 11,128 | 758,232 |
| `p2.bbw16.perm` | 19,256 | 4,624 | – | – | – | – | 13,632 | 20,959.62 |
| `p2.bbw16.compress` | 19,256 | 4,654 | – | – | – | – | 13,632 | 21,010.62 |
| `p2.bbw16.hash64` | 19,128 | 38,063 | – | – | – | – | 14,224 | 167,968.50 |
| `p2.bbw16.merkle` | 20,400 | 93,192 | – | – | – | – | 14,768 | 420,001 |
| `p2.bbw24.perm` | 32,912 | 8,224 | – | – | – | – | 15,048 | 40,316.50 |
| `p2.bbw24.compress` | 32,640 | 8,259 | – | – | – | – | 14,624 | 40,398.25 |
| `p2.bbw24.hash64` | 32,488 | 34,003 | – | – | – | – | 15,824 | 161,713 |
| `p2.bbw24.merkle` | 33,968 | 165,339 | – | – | – | – | 15,688 | 808,514 |
| `p2.kbw16.perm` | 15,376 | 4,823 | – | – | – | – | 13,384 | 20,750 |
| `p2.kbw16.compress` | 15,376 | 4,853 | – | – | – | – | 13,432 | 20,809 |
| `p2.kbw16.hash64` | 15,248 | 39,655 | – | – | – | – | 13,984 | 166,456.50 |
| `p2.kbw16.merkle` | 16,520 | 97,172 | – | – | – | – | 14,464 | 416,065 |
| `p2.kbw24.perm` | 26,392 | 7,680 | – | – | – | – | 14,512 | 35,772.25 |
| `p2.kbw24.compress` | 26,120 | 7,715 | – | – | – | – | 14,160 | 35,876 |
| `p2.kbw24.hash64` | 25,968 | 31,827 | – | – | – | – | 15,360 | 143,584.50 |
| `p2.kbw24.merkle` | 27,448 | 154,459 | – | – | – | – | 15,248 | 718,157 |
| `p2.glw8.perm` | 9,008 | 15,838 | – | – | – | – | 26,536 | 36,256.75 |
| `p2.glw8.compress` | 9,008 | 15,866.25 | – | – | – | – | 26,752 | 36,278.88 |
| `p2.glw8.hash64` | 9,032 | 254,483.75 | – | – | – | – | 27,536 | 580,434 |
| `p2.glw8.merkle` | 9,648 | 317,067 | – | – | – | – | 27,936 | 726,081 |
| `p2.glw12.perm` | 11,320 | 22,676.75 | – | – | – | – | 26,712 | 51,480.62 |
| `p2.glw12.compress` | 11,064 | 22,714.75 | – | – | – | – | 27,024 | 51,527 |
| `p2.glw12.hash64` | 11,088 | 182,618.75 | – | – | – | – | 27,808 | 412,179.25 |
| `p2.glw12.merkle` | 11,800 | 454,407 | – | – | – | – | 28,192 | 1,031,273 |
| `p2.glw16.perm` | 13,384 | 29,046.62 | – | – | – | – | 21,088 | 67,752.62 |
| `p2.glw16.compress` | 12,856 | 29,108.12 | – | – | – | – | 21,344 | 67,773.88 |
| `p2.glw16.hash64` | 12,848 | 175,555.25 | – | – | – | – | 21,040 | 406,776.50 |
| `p2.glw16.merkle` | 13,688 | 581,785 | – | – | – | – | 22,536 | 1,356,828 |
| `qm31.mul_karatsuba9` | – | – | – | – | 4,824 | 461 | – | – |
| `bb4.mul_schoolbook` | – | – | – | – | 6,808 | 1,567.86 | – | – |

`qm31.mul_karatsuba9` and `bb4.mul_schoolbook` are the second multiply functions of `sbpf-stark-preview`; its `mul_rank7` is in the `qm31.mul` and `bb4.mul` rows. `gl.inv` and `gl5.inv` call the fixed-chain `try_inv` of solmath-fields and `gl.inv_vartime` and `gl5.inv_vartime` its `try_inv_vartime`; the Plonky3 figure in all four rows is its one `try_inverse`. The `hash64` rows hash 64 field elements. The `merkle` CU figures are for a path of depth 20 (`merkle20_verify` for solmath-hash, `merkle20` for Plonky3, whose path loop is the one of the CU bench).

The Linux clean export and the macOS build of revision `bf874e4` gave the same stripped ELF, text and read-only data bytes in all 177 rows (before stripping: at most 8 rows differed, by 8 bytes), and no program exceeds the stack frame.

| Program | solmath bytes | Starkraft bytes | sbpf-stark-preview bytes | Plonky3 0.8.0 bytes |
| :-- | --: | --: | --: | --: |
| `set.bb_core`: BabyBear and its quartic extension: base add, sub, mul, inverse; extension add, sub, mul, square, inverse, mul by base | 2,976 | 4,120 | – | 8,096 |
| `set.m31_core`: M31 and QM31: base add, sub, mul, inverse; extension add, sub, mul, square, inverse, mul by base | 2,848 | – | – | 10,888 |
| `set.qm31_add_mul`: QM31 add and mul | 640 | – | 6,456 | 3,280 |
| `set.bb4_add_mul`: BabyBear quartic extension add and mul | 496 | 544 | 2,760 | 1,640 |
| `set.m31w24_hash_merkle`: Poseidon2 M31 width 24: hash of 64 elements and Merkle path check | 14,576 | – | – | 13,576 |
| `set.bbw24_hash_merkle`: Poseidon2 BabyBear width 24: hash of 64 elements and Merkle path check | 34,384 | – | – | 17,232 |
| `set.m31_core_hash_merkle`: set.m31_core with set.m31w24_hash_merkle | 17,424 | – | – | 23,728 |
| depends on the library, calls nothing | 0 | 0 | 0 | 0 |

## Operations without a shared key

| Operation | Implementation | CU off / on |
| :-- | --: | --: |
| `m31.bytes` | solmath-fields | 5.62 |
| `qm31.mul_base` | solmath-fields | 9.62 |
| `qm31.bytes` | solmath-fields | 137.25 / 137 |
| `qm31.mul_karatsuba9` | sbpf-stark-preview (8a8839bb) | 460.88 / 461 |
| `quintic.add` | solmath-fields | 18.75 / 18.88 |
| `quintic.sub` | solmath-fields | 23.75 |
| `quintic.mul` | solmath-fields | 125.62 / 126.25 |
| `quintic.square` | solmath-fields | 66.12 / 66.62 |
| `quintic.mul_base` | solmath-fields | 11.88 |
| `quintic.inv` | solmath-fields | 586.62 |
| `quintic.bytes` | solmath-fields | 29.38 / 30 |
| `decic.add` | solmath-fields | 40 |
| `decic.sub` | solmath-fields | 49.88 |
| `decic.mul` | solmath-fields | 510.5 / 510.12 |
| `decic.square` | solmath-fields | 325.94 / 340.69 |
| `decic.inv` | solmath-fields | 1,044.38 / 1,044.75 |
| `decic.bytes` | solmath-fields | 64.25 |
| `bb.reduce` | solmath-fields | 2.88 |
| `bb.bytes` | solmath-fields | 5.62 |
| `bb4.mul_base` | solmath-fields | 9.62 |
| `bb4.mul_schoolbook` | sbpf-stark-preview (8a8839bb) | 1,563.48 / 1,567.86 |
| `kb.bytes` | solmath-fields | 5.62 |
| `kb.monty` | solmath-fields | 11.75 |
| `kb4.bytes` | solmath-fields | 23 |
| `dot.m31` | solmath-fields | 4,905 |
| `m31.sum` | solmath-fields | 2,281 |
| `m31.eval_poly` | solmath-fields | 4,788 |
| `m31.batch_inv_into` | solmath-fields | 1,079 |
| `m31.batch_inv` | solmath-fields | 1,073 |
| `bb.batch_inv` | solmath-fields | 1,072 |
| `bb.eval_poly` | solmath-fields | 4,787 |
| `bb4.dot_base` | solmath-fields | 4,860 |
| `bb4.dot_product` | solmath-fields | 21,981 |
| `bb4.batch_inv` | solmath-fields | 7,352 |
| `bb4.eval_poly` | solmath-fields | 4,536 |
| `kb.batch_inv` | solmath-fields | 1,072 |
| `kb.eval_poly` | solmath-fields | 4,787 |
| `kb4.dot_product` | solmath-fields | 21,981 |
| `kb4.batch_inv` | solmath-fields | 7,289 |
| `kb4.eval_poly` | solmath-fields | 4,536 |
| `kb4.rawext_add` | ed25519-pokos (7dfab6fd) | 28.5 / 47.77 |
| `kb4.rawext_sub` | ed25519-pokos (7dfab6fd) | 28.26 / 45.2 |
| `kb4.rawext_neg` | ed25519-pokos (7dfab6fd) | 27.12 / 33.62 |
| `kb4.rawext_mul` | ed25519-pokos (7dfab6fd) | 70.25 / 77.25 |
| `kb5.horner_base` | zqash-core (ad3ab6f2) | 1,612 / 20,942 |
| `kb8.add` | zqash-core (ad3ab6f2) | 53 |
| `kb8.sub` | zqash-core (ad3ab6f2) | 62 / 83.25 |
| `kb8.mul` | zqash-core (ad3ab6f2) | 968.25 / 4,985.25 |
| `kb8.mul_base` | zqash-core (ad3ab6f2) | 19 |
| `kb8.inv` | zqash-core (ad3ab6f2) | 18,469.88 / 96,666.88 |
| `kb8.dot_base` | zqash-core (ad3ab6f2) | 13,847 / 21,133 |
| `kb8.eval_poly` | zqash-core (ad3ab6f2) | 3,178 / 33,320 |
| `p2.kbw16.compress_dm` | zqash-core (ad3ab6f2) | 6,935 / 10,884 |
| `kb4.neg` | audren-stark-core (9192e4a0) | 30.75 |
| `kb4.dot_product_128` | audren-stark-core (9192e4a0) | 15,113 |
| `p2.kbw32.perm` | audren-stark-core (9192e4a0) | 29,341 / 52,591.88 |
| `p2.kbw32.perm_tweaked` | audren-stark-core (9192e4a0) | 29,317.62 / 52,568.38 |
| `bb8.add` | zk9-withdraw-arith (848c8bee) | 76.91 / 117.78 |
| `bb8.sub` | zk9-withdraw-arith (848c8bee) | 79.02 / 104.64 |
| `bb8.neg` | zk9-withdraw-arith (848c8bee) | 58.88 / 92.62 |
| `bb8.mul` | zk9-withdraw-arith (848c8bee) | 1,301.97 / 1,365.97 |
| `bb8.mul_base` | zk9-withdraw-arith (848c8bee) | 19.12 / 18.88 |
| `bb8.inv` | zk9-withdraw-arith (848c8bee) | 3,389.75 / 3,483.75 |
| `bb8.bytes` | zk9-withdraw-arith (848c8bee) | 42.62 |
| `p2.kbw32.perm` | Plonky3 0.8.0 | 51,817.62 / 56,998.75 |
| `p2.bbw32.perm` | Plonky3 0.8.0 | 60,037.62 / 65,051.25 |
| `bb4.mul_base` | solmath-fields (wide) | 8.62 |
| `bb.batch_inv_into` | solmath-fields | 1,078 |
| `bb4.batch_inv_into` | solmath-fields | 7,409 |
| `kb.batch_inv_into` | solmath-fields | 1,078 |
| `kb4.batch_inv_into` | solmath-fields | 7,345 |
| `p2.m31w24.merkle20_verify` | solmath-fields | 172,541 |
| `p2.bbw16.merkle20_verify` | solmath-fields | 93,192 |
| `p2.bbw24.merkle20_verify` | solmath-fields | 165,339 |
| `p2.kbw16.merkle20_verify` | solmath-fields | 97,172 |
| `p2.kbw24.merkle20_verify` | solmath-fields | 154,459 |
| `bb5.neg` | solmath-fields | 32.75 |
| `bb5.mul_base` | solmath-fields | 11.88 |
| `bb5.bytes` | solmath-fields | 27.75 |
| `bb5.dot_base` | solmath-fields | 6,141 |
| `bb5.dot_product` | solmath-fields | 35,305 |
| `bb5.batch_inv` | solmath-fields | 20,930 |
| `bb5.eval_poly` | solmath-fields | 8,646 |
| `bb5.mul_add` | solmath-fields | 127.75 |
| `bb5.mul_double` | solmath-fields | 128.62 |
| `bb10.add` | solmath-fields | 43.38 |
| `bb10.sub` | solmath-fields | 72.12 |
| `bb10.neg` | solmath-fields | 53.88 |
| `bb10.mul` | solmath-fields | 514.62 |
| `bb10.square` | solmath-fields | 342.21 |
| `bb10.mul_base` | solmath-fields | 26.62 |
| `bb10.mul_f` | solmath-fields | 271.38 |
| `bb10.inv` | solmath-fields | 859.62 |
| `bb10.bytes` | solmath-fields | 52.62 |
| `bb10.dot_f` | solmath-fields | 18,742 |
| `bb10.dot_product` | solmath-fields | 31,044 |
| `bb10.batch_inv` | solmath-fields | 49,210 |
| `bb10.dot_base` | solmath-fields | 4,995 |
| `bb10.mul_add` | solmath-fields | 533.5 |
| `kb5.neg` | solmath-fields | 32.75 |
| `kb5.bytes` | solmath-fields | 27.75 |
| `kb5.dot_product` | solmath-fields | 35,318 |
| `kb5.batch_inv` | solmath-fields | 30,217 |
| `kb5.eval_poly` | solmath-fields | 8,461 |
| `kb5.mul_add` | solmath-fields | 133.88 / 135.25 |
| `kb5.mul_double` | solmath-fields | 136.62 / 135.88 |
| `kb10.add` | solmath-fields | 43.38 |
| `kb10.sub` | solmath-fields | 72.12 |
| `kb10.neg` | solmath-fields | 53.62 |
| `kb10.mul` | solmath-fields | 535.62 |
| `kb10.square` | solmath-fields | 378.75 |
| `kb10.mul_base` | solmath-fields | 26.88 |
| `kb10.mul_f` | solmath-fields | 295.62 |
| `kb10.inv` | solmath-fields | 1,135.62 |
| `kb10.bytes` | solmath-fields | 51.5 |
| `kb10.dot_f` | solmath-fields | 20,529 |
| `kb10.dot_product` | solmath-fields | 32,591 |
| `kb10.batch_inv` | solmath-fields | 62,917 |
| `kb10.dot_base` | solmath-fields | 4,989 |
| `kb10.mul_add` | solmath-fields | 579 |
| `gl.reduce` | solmath-fields | 3 |
| `gl.bytes` | solmath-fields | 5.62 |
| `gl2.mul_base` | solmath-fields | 68.86 |
| `gl2.bytes` | solmath-fields | 13.75 |
| `gl5.mul_base` | solmath-fields | 184.89 |
| `gl5.bytes` | solmath-fields | 27.5 |
| `dot.gl` | solmath-fields | 29,101 / 29,102 |
| `gl.sum` | solmath-fields | 4,024 / 4,025 |
| `gl.eval_poly` | solmath-fields | 36,205.25 |
| `gl.batch_inv` | solmath-fields | 10,373 |
| `gl2.dot_base` | solmath-fields | 17,471.38 |
| `gl2.dot_product` | solmath-fields | 36,364.25 |
| `gl2.batch_inv` | solmath-fields | 19,556 |
| `gl2.eval_poly` | solmath-fields | 9,794.12 |
| `gl5.dot_base` | solmath-fields | 43,615.25 / 43,624 |
| `gl5.dot_product` | solmath-fields | 227,573.75 / 227,575.5 |
| `gl5.batch_inv` | solmath-fields | 187,162 |
| `gl5.eval_poly` | solmath-fields | 55,052.5 |
| `gl.inv_vartime_fresh` | solmath-fields | 260.81 |
| `gl.inv_fresh` | solmath-fields | 1,881.5 |
| `gl.batch_inv_vartime` | solmath-fields | 8,688 |
| `gl2.batch_inv_vartime` | solmath-fields | 18,317 |
| `gl5.batch_inv_vartime` | solmath-fields | 185,187 |
| `bb5.batch_inv_into` | solmath-fields | 20,248 |
| `bb10.batch_inv_into` | solmath-fields | 49,455 |
| `kb5.batch_inv_into` | solmath-fields | 28,028 / 27,644 |
| `kb10.batch_inv_into` | solmath-fields | 59,577 |
| `gl.batch_inv_into` | solmath-fields | 9,816 |
| `gl2.batch_inv_into` | solmath-fields | 19,489 |
| `gl5.batch_inv_into` | solmath-fields | 184,745 |
| `p2.glw8.merkle20_verify` | solmath-fields | 317,067 |
| `p2.glw12.merkle20_verify` | solmath-fields | 454,407 |
| `p2.glw16.merkle20_verify` | solmath-fields | 581,785 |
