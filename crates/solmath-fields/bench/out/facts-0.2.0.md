# solmath-fields 0.2.0 facts

The crate version in `Cargo.toml` is `0.2.0`. I measured source revision `464781d906e0bcf6cc6d63fa3459b8907ce9a823` (with `src/` and `proofs/` unchanged from the Lean replay revision `d54d38e`) using Anza platform-tools v1.57, sBPF v3, release optimisation level 3, fat LTO and one code generation unit. Mollusk 0.17.1 ran the two builds. The [measurement method and comparator versions](../RESULTS.md) and [raw CU totals](../results.json) accompany the tables.

## Translation and proof coverage

Charon and Aeneas `nightly-2026.11.10-0d21a9e` translated the Rust release build twice under `nightly-2026-09-17`, once with `overflow-checks = false` (`SolmathFields/Funs.lean`) and once with `overflow-checks = true` (`SolmathFieldsChecked/Funs.lean`). The two translations agree byte for byte on `Types.lean` and `FunsExternal_Template.lean`, and differ in 153 of 1,629 function definitions (`proofs/CHECKS-ON.md`). Lean 4.36.0-rc2 checked all 41 modules (3 generated files for checks off, 21 original proof files, 1 generated file for checks on, 3 helper modules, 6 refinement modules and 7 checked-statement modules). The coverage index contains 477 public functions and 501 theorem references per overflow-check setting. The axiom audit covers every reference across both settings and all 1,381 refinement equalities. Among 2,442 printed results in `proofs/AXIOMS.txt`, the only dependencies are `propext`, `Classical.choice` and `Quot.sound`. The proof chain relies on the Charon and Aeneas translation and core model, the Lean 4.36.0-rc2 kernel, the Rust compiler, and the two hand-written definitions for `?` on `Option` in `FunsExternal.lean`.

| Source | Functions |
| :-- | --: |
| `baby_bear` | 48 |
| `baby_bear::decic` | 30 |
| `baby_bear::poseidon2::w16` | 3 |
| `baby_bear::poseidon2::w16::merkle` | 4 |
| `baby_bear::poseidon2::w24` | 3 |
| `baby_bear::poseidon2::w24::merkle` | 4 |
| `baby_bear::quintic` | 51 |
| `decic` | 25 |
| `goldilocks` | 57 |
| `goldilocks::poseidon2::w12` | 3 |
| `goldilocks::poseidon2::w12::merkle` | 4 |
| `goldilocks::poseidon2::w16` | 3 |
| `goldilocks::poseidon2::w16::merkle` | 4 |
| `goldilocks::poseidon2::w8` | 3 |
| `goldilocks::poseidon2::w8::merkle` | 4 |
| `koala_bear` | 48 |
| `koala_bear::decic` | 30 |
| `koala_bear::poseidon2::w16` | 3 |
| `koala_bear::poseidon2::w16::merkle` | 4 |
| `koala_bear::poseidon2::w24` | 3 |
| `koala_bear::poseidon2::w24::merkle` | 4 |
| `koala_bear::quintic` | 51 |
| `m31` | 20 |
| `poseidon2` | 3 |
| `poseidon2::merkle` | 4 |
| `qm31` | 12 |
| `quintic` | 49 |
| Total | 477 |

| Proof file | Theorems and lemmas | Non-private | All declarations |
| :-- | --: | --: | --: |
| `BabyBear.lean` | 107 | 78 | 121 |
| `BabyBearDecic.lean` | 77 | 42 | 90 |
| `BabyBearPoseidon2.lean` | 191 | 177 | 252 |
| `BabyBearQuintic.lean` | 198 | 133 | 233 |
| `Bytes.lean` | 21 | 21 | 25 |
| `Common.lean` | 23 | 23 | 25 |
| `Decic.lean` | 50 | 34 | 57 |
| `Field.lean` | 32 | 17 | 34 |
| `Goldilocks.lean` | 149 | 135 | 161 |
| `GoldilocksExt.lean` | 120 | 78 | 141 |
| `GoldilocksPoseidon2.lean` | 100 | 48 | 132 |
| `Inv.lean` | 24 | 8 | 27 |
| `KoalaBear.lean` | 73 | 59 | 84 |
| `KoalaBearDecic.lean` | 65 | 41 | 75 |
| `KoalaBearExt.lean` | 61 | 41 | 74 |
| `KoalaBearPoseidon.lean` | 188 | 165 | 255 |
| `KoalaBearQuintic.lean` | 190 | 116 | 225 |
| `Poseidon.lean` | 79 | 61 | 106 |
| `Qm31.lean` | 22 | 22 | 29 |
| `Quintic.lean` | 209 | 128 | 263 |
| `Sponge.lean` | 36 | 31 | 44 |
| `CheckedBabyBear.lean` | 136 | 136 | 136 |
| `CheckedBounds.lean` | 3 | 3 | 4 |
| `CheckedGoldilocks.lean` | 60 | 60 | 60 |
| `CheckedKoalaBear.lean` | 136 | 136 | 136 |
| `CheckedM31.lean` | 34 | 34 | 34 |
| `CheckedOps.lean` | 9 | 9 | 9 |
| `CheckedPoseidon.lean` | 56 | 56 | 56 |
| `CheckedQm31.lean` | 3 | 1 | 3 |
| `CheckedTower.lean` | 79 | 79 | 79 |
| `RefineBabyBear.lean` | 267 | 267 | 267 |
| `RefineGoldilocks.lean` | 257 | 257 | 257 |
| `RefineKoalaBear.lean` | 255 | 255 | 255 |
| `RefineM31.lean` | 72 | 72 | 72 |
| `RefinePoseidon.lean` | 419 | 419 | 419 |
| `RefineTower.lean` | 110 | 110 | 110 |
| `Transfer.lean` | 0 | 0 | 1 |
| Total (37 files) | 3911 | 3352 | 4351 |

## Reproduction records

Release tests, the 12-set feature matrix, rustdoc, Clippy, `cargo package` and `cargo fmt --check` ran under Rust `1.94.1`. The MSRV check ran under Rust `1.79.0`. The benchmark runner used `rustc 1.102.0-nightly (137d1d494 2026-11-22)`. Every build-host run executed in a systemd scope capped at `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`, with Lean single-threaded (`-j1`, 900-second timeout per module) and Rust builds at `-j2`. Peak RSS is the maximum reported by GNU time in KiB. Each release test run passed 100 integration tests (plus 1 `#[ignore]` capacity-boundary stress test) across 7 test files and 54 doctests (including 100,000 random inputs per field, 20,000 permutation comparisons per width against Plonky3 0.8.0 and `TruncatedPermutation` `compress` comparisons across all eight widths). The benchmark runner passed all six comparator differential suites. `cargo package --allow-dirty --list` listed 28 files (`972.2 KiB` / 995,483 bytes uncompressed, `173.5 KiB` / 177,686 bytes compressed `.crate`).

| Run | Exit | Wall time (s) | Peak RSS (KiB) | Swap events |
|:--|--:|--:|--:|--:|
| `proofs/translate.sh` (both overflow settings) | 0 | 546.76 | 2,119,856 | 0 |
| `proofs/check.sh` (translation check, 41 modules `-j1`, coverage, axioms) | 0 | 1,644.44 | 6,999,440 | 0 |
| `cargo test --release --all-features`, checks off | 0 | 47.47 | 363,436 | 0 |
| `cargo test --release --all-features`, checks on | 0 | 47.41 | 373,520 | 0 |
| `scripts/feature-matrix.sh` (12 feature sets, check + release doctests) | 0 | 36.42 | 340,528 | 0 |
| Benchmark runner comparator tests (`runner diff`) | 0 | 0.29 | 3,168 | 0 |
| `cargo clippy --lib --all-features` (CI lint flags) | 0 | 1.15 | 177,900 | 0 |
| `cargo clippy --release --all-targets --all-features -- -D warnings` | 0 | 5.53 | 221,716 | 0 |
| `cargo doc --release --all-features --no-deps` with `-D warnings` | 0 | 0.34 | 191,800 | 0 |
| `cargo +1.79.0 check --release --lib --all-features` | 0 | 3.03 | 146,432 | 0 |
| `proofs/coverage.sh` | 0 | 0.79 | 23,092 | 0 |
| `cargo package --allow-dirty --list` | 0 | 0.04 | 26,908 | 0 |
| `cargo package --allow-dirty --no-verify` | 0 | 0.15 | 29,872 | 0 |
| `bench/run.sh`, both settings, sizes, stack and traces | 0 | 163.46 | 383,168 | 0 |

| File | SHA-256 |
| :-- | --: |
| `proofs/lean/SolmathFields/Types.lean` | `1f2cb8df982b2a377715691486c8ead6b583e61590e27481be5cdcdf8ff1910d` |
| `proofs/lean/SolmathFields/Funs.lean` | `6b2d7a2c1067b72a757ff39cd75b99ee1bfec9783c20459620f14bbbc06b9a4b` |
| `proofs/lean/SolmathFields/FunsExternal.lean` | `df057687415ebcab088479eb4fb4e51ae348ffb6d4e8f5ac268910e811604889` |
| `proofs/lean/SolmathFieldsChecked/Funs.lean` | `2f37939db5cb36ec38ec5423ae4410406c3d32727653980c8777992d7c9f78ba` |
| `proofs/AXIOMS.txt` | `658ea8f725e5bd74c227704e285e28db472fc1f4211870a2f862ac586c9d754f` |
| `bench/results.json` | `d2df3f90183258e7bf8cba7c24872ddf3be04a40110fbc8f6dd8ab450e3fd0af` |
| `bench/out/cu-overflow-off.tsv` | `26e5e1ba157e03081b9358748448074495d45c164f83948a211d25829b920b08` |
| `bench/out/cu-overflow-on.tsv` | `2c10fd82a72c9dffcb2fc54c5c2efa2af354fcdd4ee2e0497cf4cf09c1b490d9` |
| `bench/out/size.tsv` | `c72e32fa6c51c1096cca90817b0f5f34d207030d0f044738b34673b2486b2e70` |
| `bench/out/stack.tsv` | `141b3cd94d43e5a2d38b9500816c3556893b1406b9353b0b96e5c6db541f1dd1` |
| `bench/out/TABLES.md` | `55b5643f986feb7a9a06d2b34fe93a5c439c6d268c500c1a12bf4aaef4d580a0` |
| Benchmark ELF, overflow checks off | `5d9dcdb3e6c52a729e6ba100d303bc1a94cbd715bf2cb8c9b07a8cc8ff3082e9` |
| Benchmark ELF, overflow checks on | `aa31168bbe8f22e445e11a89c8be848dfd29ab8731730b673675f5620f1f622e` |

### Lean replay by module

Each module compiled with one thread and a 900-second timeout in a fresh build directory during the `proofs/check.sh` replay at revision `d54d38e`.

| Module | Exit | Wall time (s) | Peak RSS (KiB) | Swap events |
|:--|--:|--:|--:|--:|
| `SolmathFields/Types.lean` | 0 | 0.96 | 1,542,056 | 0 |
| `SolmathFields/FunsExternal.lean` | 0 | 0.79 | 1,514,328 | 0 |
| `SolmathFields/Funs.lean` | 0 | 38.38 | 3,000,120 | 0 |
| `Poseidon.lean` | 0 | 46.93 | 4,474,704 | 0 |
| `Field.lean` | 0 | 15.20 | 3,301,084 | 0 |
| `Common.lean` | 0 | 1.21 | 2,786,164 | 0 |
| `Qm31.lean` | 0 | 5.92 | 3,267,884 | 0 |
| `Sponge.lean` | 0 | 4.92 | 2,905,700 | 0 |
| `Inv.lean` | 0 | 31.38 | 5,521,016 | 0 |
| `Bytes.lean` | 0 | 3.46 | 3,131,776 | 0 |
| `Quintic.lean` | 0 | 42.73 | 4,791,272 | 0 |
| `Decic.lean` | 0 | 7.88 | 3,943,372 | 0 |
| `BabyBear.lean` | 0 | 84.59 | 5,657,644 | 0 |
| `BabyBearQuintic.lean` | 0 | 68.46 | 4,544,848 | 0 |
| `BabyBearDecic.lean` | 0 | 20.11 | 4,086,860 | 0 |
| `BabyBearPoseidon2.lean` | 0 | 108.94 | 6,999,440 | 0 |
| `KoalaBear.lean` | 0 | 35.29 | 4,084,728 | 0 |
| `KoalaBearExt.lean` | 0 | 57.74 | 4,336,452 | 0 |
| `KoalaBearQuintic.lean` | 0 | 64.92 | 3,894,016 | 0 |
| `KoalaBearDecic.lean` | 0 | 19.40 | 3,424,888 | 0 |
| `KoalaBearPoseidon.lean` | 0 | 116.00 | 6,277,184 | 0 |
| `Goldilocks.lean` | 0 | 31.13 | 3,849,748 | 0 |
| `GoldilocksExt.lean` | 0 | 38.47 | 3,969,836 | 0 |
| `GoldilocksPoseidon2.lean` | 0 | 97.72 | 3,795,504 | 0 |
| `SolmathFieldsChecked/Funs.lean` | 0 | 48.94 | 3,012,584 | 0 |
| `CheckedOps.lean` | 0 | 1.57 | 2,751,528 | 0 |
| `CheckedBounds.lean` | 0 | 1.31 | 2,756,804 | 0 |
| `Transfer.lean` | 0 | 0.62 | 1,626,780 | 0 |
| `RefineM31.lean` | 0 | 3.25 | 2,816,768 | 0 |
| `CheckedQm31.lean` | 0 | 2.74 | 3,143,056 | 0 |
| `CheckedM31.lean` | 0 | 2.18 | 3,819,960 | 0 |
| `RefineGoldilocks.lean` | 0 | 8.23 | 2,894,036 | 0 |
| `CheckedGoldilocks.lean` | 0 | 1.90 | 3,204,880 | 0 |
| `RefineBabyBear.lean` | 0 | 10.87 | 2,951,348 | 0 |
| `CheckedBabyBear.lean` | 0 | 3.83 | 3,899,188 | 0 |
| `RefineKoalaBear.lean` | 0 | 10.84 | 2,945,708 | 0 |
| `CheckedKoalaBear.lean` | 0 | 3.20 | 3,238,868 | 0 |
| `RefinePoseidon.lean` | 0 | 10.47 | 3,036,832 | 0 |
| `CheckedPoseidon.lean` | 0 | 3.20 | 3,941,672 | 0 |
| `RefineTower.lean` | 0 | 9.81 | 2,873,016 | 0 |
| `CheckedTower.lean` | 0 | 2.08 | 3,857,888 | 0 |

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
