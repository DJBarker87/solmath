# solmath-fields 0.2.0 facts

The crate version in `Cargo.toml` is 0.1.0. I measured source revision `9c8cebff9fa6a0483de21381196315335c5881f4` with Anza platform-tools v1.57, sBPF v3, release optimisation level 3, fat LTO and one code generation unit. Mollusk 0.17.1 ran the two builds. The [measurement method and comparator versions](../RESULTS.md) and [raw CU totals](../results.json) accompany the tables.

## Translation and proof coverage

Charon and Aeneas `nightly-2026.11.10-0d21a9e` translated the Rust under `nightly-2026-09-17`. Lean 4.36.0-rc2 checked 21 proof files. The coverage index contains 465 public functions and 489 theorem references. The axiom audit covers every reference. Among 535 printed results, the only dependencies are `propext`, `Classical.choice` and `Quot.sound`. The translation relies on the Aeneas core model and the two hand-written definitions for `?` on `Option` in `FunsExternal.lean`.

For the 78 Goldilocks functions, the Lean statements relate the translated Rust to the prime field, its quadratic and quintic extensions and the three Poseidon2 specifications. For canonical field inputs, `try_inv_vartime_correct`, `ext2_try_inv_vartime_correct` and `ext5_try_inv_vartime_correct` give `None` for zero and a canonical multiplicative inverse otherwise. The three corresponding `batch_inv_vartime_correct` theorems cover empty batches, short scratch slices and zero entries. On failure the input slice remains unchanged. On success each output is canonical and its product with the corresponding input equals one.

| Source | Functions |
| :-- | --: |
| `baby_bear` | 48 |
| `baby_bear::decic` | 28 |
| `baby_bear::poseidon2::w16` | 3 |
| `baby_bear::poseidon2::w16::merkle` | 4 |
| `baby_bear::poseidon2::w24` | 3 |
| `baby_bear::poseidon2::w24::merkle` | 4 |
| `baby_bear::quintic` | 50 |
| `decic` | 23 |
| `goldilocks` | 57 |
| `goldilocks::poseidon2::w12` | 3 |
| `goldilocks::poseidon2::w12::merkle` | 4 |
| `goldilocks::poseidon2::w16` | 3 |
| `goldilocks::poseidon2::w16::merkle` | 4 |
| `goldilocks::poseidon2::w8` | 3 |
| `goldilocks::poseidon2::w8::merkle` | 4 |
| `koala_bear` | 48 |
| `koala_bear::decic` | 28 |
| `koala_bear::poseidon2::w16` | 3 |
| `koala_bear::poseidon2::w16::merkle` | 4 |
| `koala_bear::poseidon2::w24` | 3 |
| `koala_bear::poseidon2::w24::merkle` | 4 |
| `koala_bear::quintic` | 50 |
| `m31` | 20 |
| `poseidon2` | 3 |
| `poseidon2::merkle` | 4 |
| `qm31` | 12 |
| `quintic` | 45 |

| Proof file | Theorems and lemmas | Non-private | All declarations |
| :-- | --: | --: | --: |
| `BabyBear.lean` | 93 | 78 | 104 |
| `BabyBearDecic.lean` | 66 | 40 | 76 |
| `BabyBearPoseidon2.lean` | 191 | 177 | 254 |
| `BabyBearQuintic.lean` | 178 | 124 | 208 |
| `Bytes.lean` | 21 | 21 | 25 |
| `Common.lean` | 23 | 23 | 25 |
| `Decic.lean` | 48 | 32 | 55 |
| `Field.lean` | 32 | 17 | 34 |
| `Goldilocks.lean` | 149 | 135 | 161 |
| `GoldilocksExt.lean` | 120 | 78 | 141 |
| `GoldilocksPoseidon2.lean` | 100 | 48 | 132 |
| `Inv.lean` | 24 | 8 | 27 |
| `KoalaBear.lean` | 59 | 59 | 65 |
| `KoalaBearDecic.lean` | 63 | 39 | 73 |
| `KoalaBearExt.lean` | 61 | 41 | 74 |
| `KoalaBearPoseidon.lean` | 188 | 165 | 257 |
| `KoalaBearQuintic.lean` | 189 | 115 | 224 |
| `Poseidon.lean` | 79 | 61 | 106 |
| `Qm31.lean` | 22 | 22 | 29 |
| `Quintic.lean` | 204 | 123 | 258 |
| `Sponge.lean` | 36 | 31 | 44 |
| Total | 1946 | 1437 | 2372 |

## Reproduction records

The release tests ran under Rust nightly-2026-09-17. Formatting, Clippy and rustdoc ran under Rust 1.94.1. The benchmark runner used rustc 1.102.0-nightly (137d1d494). Each run used a single build job with `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`. Peak RSS is the maximum reported by GNU time in KiB. Each release test run passed 52 integration tests and 54 doctests, including 20,000 permutation comparisons per width with Plonky3 0.8.0. The benchmark runner passed six comparator tests.

| Run | Exit | Wall time (s) | Peak RSS (KiB) | Swap events |
|:--|--:|--:|--:|--:|
| Paired Poseidon2 comparison, both settings | 0 | 288.67 | 766,864 | 0 |
| `proofs/translate.sh` | 0 | 299.94 | 1,740,492 | 0 |
| `proofs/check.sh` with coverage and axiom audit | 0 | 1,310.19 | 6,992,048 | 0 |
| `cargo test --release`, checks off | 0 | 11.95 | 198,752 | 0 |
| `cargo test --release`, checks on | 0 | 10.92 | 199,816 | 0 |
| `cargo fmt --all -- --check` | 0 | 0.25 | 54,948 | 0 |
| `cargo clippy --release --all-targets --all-features -- -D warnings` | 0 | 1.93 | 186,128 | 0 |
| `cargo doc --release --all-features --no-deps` with `-D warnings` | 0 | 0.32 | 190,636 | 0 |
| `cargo +1.79.0 check --release --lib --all-features` | 0 | 3.55 | 143,792 | 0 |
| Benchmark runner comparator tests | 0 | 5.41 | 257,836 | 0 |
| `bench/run.sh`, both settings, sizes, stack and traces | 0 | 143.11 | 363,592 | 0 |

| File | SHA-256 |
| :-- | --: |
| `proofs/lean/SolmathFields/Types.lean` | `9bc037fd77eceeb3342fa065afece60693cc0f2831dafa64660557c40aa686ba` |
| `proofs/lean/SolmathFields/Funs.lean` | `8fd6c4ad7dcc967e505e2d90befa4c9cc36c3863372a75dc0936da28d4a5e372` |
| `proofs/lean/SolmathFields/FunsExternal.lean` | `df057687415ebcab088479eb4fb4e51ae348ffb6d4e8f5ac268910e811604889` |
| `proofs/AXIOMS.txt` | `7dac066c413935f8787f3353c6e1dd204f69a38daebc66400ba9e090e6d6e4b3` |
| `bench/results.json` | `d49221a06b62950790e2c6aa848b8944bd48a1171ea0bdeaa1e8578416f1ebd8` |
| `bench/out/cu-overflow-off.tsv` | `4312f43b8f1d5361c63e661830a2fd9e128d5b0528b6c3b9f2e6b5385186b5ee` |
| `bench/out/cu-overflow-on.tsv` | `8d32730b2df0764d4dff0b94ba838774b310b4bb3e19dc7849a8c3144e09c036` |
| Benchmark ELF, overflow checks off | `45122ee77df3e0651477210e9cb9e220348830b39df47a48e0f20927f215e0f5` |
| Benchmark ELF, overflow checks on | `927e34c21f78f71254aebaac48f55b6a897c488b772ed0a8f50736d6b91c94e3` |

### Lean replay by module

Each module compiled with one thread and a 900-second timeout in a fresh build directory for the replay.

| Module | Exit | Wall time (s) | Peak RSS (KiB) | Swap events |
|:--|--:|--:|--:|--:|
| `SolmathFields/Types.lean` | 0 | 1.08 | 1,541,872 | 0 |
| `SolmathFields/FunsExternal.lean` | 0 | 0.89 | 1,514,204 | 0 |
| `SolmathFields/Funs.lean` | 0 | 56.54 | 2,918,200 | 0 |
| `Poseidon.lean` | 0 | 67.31 | 4,472,728 | 0 |
| `Field.lean` | 0 | 24.51 | 3,287,928 | 0 |
| `Common.lean` | 0 | 2.62 | 2,781,652 | 0 |
| `Qm31.lean` | 0 | 8.53 | 3,253,928 | 0 |
| `Sponge.lean` | 0 | 9.58 | 2,890,204 | 0 |
| `Inv.lean` | 0 | 77.64 | 5,506,604 | 0 |
| `Bytes.lean` | 0 | 11.65 | 3,117,396 | 0 |
| `Quintic.lean` | 0 | 95.50 | 4,792,156 | 0 |
| `Decic.lean` | 0 | 9.33 | 3,945,312 | 0 |
| `BabyBear.lean` | 0 | 125.18 | 5,187,464 | 0 |
| `BabyBearQuintic.lean` | 0 | 76.39 | 4,497,948 | 0 |
| `BabyBearDecic.lean` | 0 | 43.37 | 4,104,840 | 0 |
| `BabyBearPoseidon2.lean` | 0 | 147.98 | 6,992,048 | 0 |
| `KoalaBear.lean` | 0 | 38.60 | 4,035,200 | 0 |
| `KoalaBearExt.lean` | 0 | 77.36 | 4,331,716 | 0 |
| `KoalaBearQuintic.lean` | 0 | 110.89 | 3,885,980 | 0 |
| `KoalaBearDecic.lean` | 0 | 26.62 | 3,422,076 | 0 |
| `KoalaBearPoseidon.lean` | 0 | 129.53 | 6,277,200 | 0 |
| `Goldilocks.lean` | 0 | 35.98 | 3,847,376 | 0 |
| `GoldilocksExt.lean` | 0 | 36.44 | 3,966,448 | 0 |
| `GoldilocksPoseidon2.lean` | 0 | 96.05 | 3,791,900 | 0 |

## Standings against the fastest comparator

For each of the 138 operation keys shared with an external library, I compared the measured CU per operation at the precision of the runner (two decimal places). The packed column refers to the ordinary public types. Where a wide implementation exists, the second comparison takes the lower of the two SolMath costs. Reference kernels measure overhead and do not enter the comparison. The fixed-chain and public-input variable-time inverses have separate keys. Run `python3 bench/standings.py` to reproduce the counts.

| SolMath representation | Overflow checks | Ahead | Tied | Behind |
|:--|:--|--:|--:|--:|
| Packed | off | 123 | 9 | 6 |
| Packed | on | 126 | 9 | 3 |
| Best of packed and wide | off | 125 | 10 | 3 |
| Best of packed and wide | on | 128 | 10 | 0 |

### Operations with a faster comparator

| Operation | Checks | Packed CU | Best including wide CU | Comparator CU | Fastest comparator |
|:--|:--|--:|--:|--:|:--|
| `gl.inv` | off | 1,878.75 | 1,878.75 | 1,632.12 | Plonky3 0.8.0 |
| `gl2.inv` | off | 2,041.25 | 2,041.25 | 1,957.25 | Plonky3 0.8.0 |
| `kb.mul` | off | 2.88 | 2.62 | 2.62 | zqash-core (ad3ab6f2) |
| `kb4.mul` | off | 68.50 | 67.50 | 67.50 | ed25519-pokos (7dfab6fd) |
| `kb4.mul_base` | off | 9.62 | 8.62 | 8.88 | ed25519-pokos (7dfab6fd) |
| `m31.neg` | off | 6.62 | 6.62 | 5.62 | Plonky3 0.8.0 |
| `kb.mul` | on | 2.88 | 2.62 | 2.62 | zqash-core (ad3ab6f2) |
| `kb4.mul_base` | on | 9.62 | 8.62 | 8.62 | ed25519-pokos (7dfab6fd) |
| `kb4.sub` | on | 15.00 | 13.00 | 14.88 | ed25519-pokos (7dfab6fd) |

### Counts by comparator

Each entry lists ahead / tied / behind for the keys shared with the named comparator.

| Comparator | Packed off | Packed on | Including wide off | Including wide on |
| :-- | --: | --: | --: | --: |
| Aspis Pool (vendored) | 3 / 0 / 0 | 3 / 0 / 0 | 3 / 0 / 0 | 3 / 0 / 0 |
| Plonky3 0.8.0 | 122 / 3 / 3 | 125 / 3 / 0 | 122 / 3 / 3 | 125 / 3 / 0 |
| Starkraft stark-field | 12 / 3 / 0 | 13 / 2 / 0 | 13 / 2 / 0 | 13 / 2 / 0 |
| aten-constraints (a9401253) | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 |
| audren-stark-core (9192e4a0) | 14 / 2 / 0 | 14 / 2 / 0 | 14 / 2 / 0 | 14 / 2 / 0 |
| ed25519-pokos (7dfab6fd) | 2 / 0 / 2 | 2 / 0 / 2 | 3 / 1 / 0 | 3 / 1 / 0 |
| risc0-core 3.0.2 | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 |
| sbpf-stark-preview (8a8839bb) | 5 / 0 / 0 | 5 / 0 / 0 | 5 / 0 / 0 | 5 / 0 / 0 |
| zk9-withdraw-arith (848c8bee) | 5 / 2 / 0 | 5 / 2 / 0 | 6 / 1 / 0 | 6 / 1 / 0 |
| zqash-core (ad3ab6f2) | 7 / 1 / 1 | 7 / 1 / 1 | 7 / 2 / 0 | 7 / 2 / 0 |

### All shared operations

The benchmark contains 512 measured rows per overflow setting and 138 operation keys with an external comparison. Each pair gives CU with checks off and on. A single figure applies to both settings.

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
| `bb5.mul` | 118.5 |  | 295.02 · Plonky3 0.8.0 | 375.52 · Plonky3 0.8.0 |
| `bb5.square` | 61.22 |  | 216.18 · Plonky3 0.8.0 | 241.84 · Plonky3 0.8.0 |
| `bb5.sub` | 22.12 |  | 59.41 · Plonky3 0.8.0 | 59.62 · Plonky3 0.8.0 |
| `dot.kb` | 4,905 |  | 5,771.75 · audren-stark-core (9192e4a0) | 5,771.75 · audren-stark-core (9192e4a0) |
| `gl.add` | 6.68 |  | 15.50 · Plonky3 0.8.0 | 13.63 · Plonky3 0.8.0 |
| `gl.inv` | 1,878.75 |  | 1,632.12 · Plonky3 0.8.0 | 3,017.62 · Plonky3 0.8.0 |
| `gl.mul` | 35.87 |  | 64.88 · Plonky3 0.8.0 | 69.45 · Plonky3 0.8.0 |
| `gl.neg` | 7.62 |  | 7.62 · Plonky3 0.8.0 | 7.62 · Plonky3 0.8.0 |
| `gl.pow` | 2,963.19 |  | 6,379.00 · Plonky3 0.8.0 | 6,910.38 · Plonky3 0.8.0 |
| `gl.square` | 24.09 |  | 63.56 · Plonky3 0.8.0 | 68.50 · Plonky3 0.8.0 |
| `gl.sub` | 4.24 |  | 7.12 · Plonky3 0.8.0 | 7.12 · Plonky3 0.8.0 |
| `gl.u64` | 5.62 |  | 5.62 · Plonky3 0.8.0 | 5.62 · Plonky3 0.8.0 |
| `gl2.add` | 12.81 |  | 29.00 · Plonky3 0.8.0 | 27.63 · Plonky3 0.8.0 |
| `gl2.inv` | 2,041.25 |  | 1,957.25 · Plonky3 0.8.0 | 3,373.75 · Plonky3 0.8.0 |
| `gl2.mul` | 156.86 |  | 331.81 · Plonky3 0.8.0 | 354.82 · Plonky3 0.8.0 |
| `gl2.neg` | 12.62 |  | 12.62 · Plonky3 0.8.0 | 12.62 · Plonky3 0.8.0 |
| `gl2.square` | 109.98 |  | 275.83 · Plonky3 0.8.0 | 289.42 · Plonky3 0.8.0 |
| `gl2.sub` | 7.99 |  | 13.85 · Plonky3 0.8.0 | 14.47 · Plonky3 0.8.0 |
| `gl5.add` | 43.82 |  | 79.56 · Plonky3 0.8.0 | 73.56 · Plonky3 0.8.0 |
| `gl5.inv` | 4,553.62 |  | 7,024.50 · Plonky3 0.8.0 | 8,525.00 · Plonky3 0.8.0 |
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
| `kb5.dot_base` | 6,141 |  | 7,853.00 · zqash-core (ad3ab6f2) | 13,423.00 · zqash-core (ad3ab6f2) |
| `kb5.frobenius` | 65.12 |  | 142.57 · Plonky3 0.8.0 | 155.88 · Plonky3 0.8.0 |
| `kb5.inv` | 604.75 |  | 2,444.50 · Plonky3 0.8.0 | 3,127.50 · Plonky3 0.8.0 |
| `kb5.mul` | 128.38 |  | 144.50 · zqash-core (ad3ab6f2) | 248.50 · zqash-core (ad3ab6f2) |
| `kb5.mul_base` | 11.88 |  | 11.88 · zqash-core (ad3ab6f2) | 11.88 · zqash-core (ad3ab6f2) |
| `kb5.square` | 71.25 |  | 272.24 · Plonky3 0.8.0 | 338.17 · Plonky3 0.8.0 |
| `kb5.sub` | 24.12 |  | 39.50 · zqash-core (ad3ab6f2) | 47.50 · zqash-core (ad3ab6f2) |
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
| `qm31.mul` | 79.38 / 78.88 |  | 280.88 · aten-constraints (a9401253) | 378.12 · Plonky3 0.8.0 |
| `qm31.neg` | 18.62 / 18.88 |  | 27.00 · aten-constraints (a9401253) | 38.50 · aten-constraints (a9401253) |
| `qm31.square` | 44 |  | 241.11 · Plonky3 0.8.0 | 272.73 · Plonky3 0.8.0 |
| `qm31.sub` | 14.88 / 15 |  | 26.17 · aten-constraints (a9401253) | 51.00 · aten-constraints (a9401253) |

## Goldilocks

The fixed-chain inverse computes 63 squares and nine products for each nonzero input. The Euclidean inverse takes a variable number of divisions and is for public inputs only. In the dependent chain, inversion alternates between a value and its inverse. Both fresh-input rows include an XOR and reduction between inversions. The slice rows give the total for 1,000 elements. Each pair gives CU with overflow checks off and on, in order. A single number means the two measurements agree.

| Key | SolMath CU | Plonky3 0.8.0 CU |
| :-- | --: | --: |
| `gl.mul` | 35.87 | 64.88 / 69.45 |
| `gl.square` | 24.09 | 63.56 / 68.5 |
| `gl.inv` | 1,878.75 | 1,632.12 / 3,017.62 |
| `gl.inv_vartime` | 245 |  |
| `gl.inv_fresh` | 1,881.5 |  |
| `gl.inv_vartime_fresh` | 260.81 |  |
| `gl2.inv` | 2,041.25 | 1,957.25 / 3,373.75 |
| `gl2.inv_vartime` | 489.25 |  |
| `gl5.inv` | 4,553.62 | 7,024.5 / 8,525 |
| `gl5.inv_vartime` | 2,911.12 |  |
| `gl5.mul` | 898.98 | 1,909.73 / 1,960.71 |
| `gl5.square` | 631.65 | 1,186.44 / 1,225.32 |
| `dot.gl` | 29,101 / 29,102 |  |
| `gl.sum` | 4,024 / 4,025 |  |
| `gl.eval_poly` | 36,205.25 |  |
| `p2.glw8.perm` | 15,838 | 33,767.88 / 36,256.75 |
| `p2.glw12.perm` | 22,676.75 | 48,147.88 / 51,480.62 |
| `p2.glw16.perm` | 29,046.62 | 63,225.12 / 67,752.62 |

In a separate comparison I changed only the Poseidon2 implementation, keeping the optimised field kernels and the 0.2.0 Merkle helpers in both builds. I measured lower CU on all 24 rows with each overflow setting. The [experiment log](../experiments/goldilocks-opt.tsv) records both measurements for every row.

## Batches of 64 elements and Merkle paths of depth 20

In-place `batch_inv(vals, scratch)` overwrites the input on success. Out-of-place `batch_inv_into(xs, out)` preserves the input and requires equal slice lengths. In 0.1.0 the M31 names for these operations were `batch_inv_in_place` and `batch_inv`, respectively.

| Operation | CU off / on |
| :-- | --: |
| `m31.batch_inv_into` | 1,079 |
| `m31.batch_inv` | 1,073 |
| `bb.batch_inv` | 1,394 |
| `bb4.batch_inv` | 7,352 |
| `kb.batch_inv` | 1,394 |
| `kb4.batch_inv` | 7,289 |
| `bb.batch_inv_into` | 1,644 |
| `bb4.batch_inv_into` | 7,409 |
| `kb.batch_inv_into` | 1,644 |
| `kb4.batch_inv_into` | 7,345 |
| `p2.m31w24.merkle20_verify` | 172,541 |
| `p2.bbw16.merkle20_verify` | 93,192 |
| `p2.bbw24.merkle20_verify` | 165,339 |
| `p2.kbw16.merkle20_verify` | 97,172 |
| `p2.kbw24.merkle20_verify` | 154,459 |
| `bb5.batch_inv` | 27,103 |
| `bb10.batch_inv` | 57,246 |
| `kb5.batch_inv` | 30,217 |
| `kb10.batch_inv` | 62,917 |
| `gl.batch_inv` | 10,373 |
| `gl2.batch_inv` | 19,556 |
| `gl5.batch_inv` | 187,162 |
| `gl.batch_inv_vartime` | 8,688 |
| `gl2.batch_inv_vartime` | 18,317 |
| `gl5.batch_inv_vartime` | 185,187 |
| `bb5.batch_inv_into` | 24,722 / 24,850 |
| `bb10.batch_inv_into` | 55,058 |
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

| Function | Frame bytes |
| :-- | --: |
| `goldilocksext5_batch_inv` | 672 |
| `goldilocksext5_batch_inv_vartime` | 672 |
| `p2_goldilocks_w16_hash64` | 648 |
| `goldilocksext5_batch_inv_into` | 616 |
| `p2_goldilocks_w12_hash64` | 616 |
| `kb10_batch_inv` | 608 |
| `bb10_batch_inv` | 584 |
| `kb10_batch_inv_into` | 584 |
| `bb10_batch_inv_into` | 576 |
| `(own frame) goldilocks::dot_chunk` | 488 |
| `goldilocksext5_dot_product` | 368 |
| `bb5_batch_inv_into` | 360 |

## Operations without a shared key

| Operation | Implementation | CU off / on |
| :-- | --: | --: |
| `m31.bytes` | solmath-fields | 5.62 |
| `qm31.mul_base` | solmath-fields | 9.62 |
| `qm31.bytes` | solmath-fields | 138.75 / 140.5 |
| `qm31.mul_karatsuba9` | sbpf-stark-preview (8a8839bb) | 460.88 / 461 |
| `quintic.add` | solmath-fields | 18.75 |
| `quintic.sub` | solmath-fields | 23.75 |
| `quintic.mul` | solmath-fields | 124.25 / 126 |
| `quintic.square` | solmath-fields | 66.62 / 68.12 |
| `quintic.mul_base` | solmath-fields | 11.88 |
| `quintic.inv` | solmath-fields | 589 / 588.38 |
| `quintic.bytes` | solmath-fields | 30.88 / 30.62 |
| `decic.add` | solmath-fields | 40 / 40.25 |
| `decic.sub` | solmath-fields | 49.75 |
| `decic.mul` | solmath-fields | 507.88 / 505.75 |
| `decic.square` | solmath-fields | 328.72 / 324.61 |
| `decic.inv` | solmath-fields | 1,046.25 / 1,047.12 |
| `decic.bytes` | solmath-fields | 65.25 / 65.12 |
| `bb.reduce` | solmath-fields | 2.88 |
| `bb.bytes` | solmath-fields | 5.62 |
| `bb4.mul_base` | solmath-fields | 9.62 |
| `bb4.mul_schoolbook` | sbpf-stark-preview (8a8839bb) | 1,563.48 / 1,567.86 |
| `kb.bytes` | solmath-fields | 5.62 |
| `kb.monty` | solmath-fields | 11.75 |
| `kb4.bytes` | solmath-fields | 23 |
| `dot.m31` | solmath-fields | 4,905 |
| `dot.bb` | solmath-fields | 4,905 |
| `m31.sum` | solmath-fields | 2,281 |
| `m31.eval_poly` | solmath-fields | 4,788 |
| `m31.batch_inv_into` | solmath-fields | 1,079 |
| `m31.batch_inv` | solmath-fields | 1,073 |
| `bb.batch_inv` | solmath-fields | 1,394 |
| `bb.eval_poly` | solmath-fields | 4,787 |
| `bb4.dot_base` | solmath-fields | 4,860 |
| `bb4.dot_product` | solmath-fields | 21,981 |
| `bb4.batch_inv` | solmath-fields | 7,352 |
| `bb4.eval_poly` | solmath-fields | 4,536 |
| `kb.batch_inv` | solmath-fields | 1,394 |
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
| `bb.batch_inv_into` | solmath-fields | 1,644 |
| `bb4.batch_inv_into` | solmath-fields | 7,409 |
| `kb.batch_inv_into` | solmath-fields | 1,644 |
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
| `bb5.batch_inv` | solmath-fields | 27,103 |
| `bb5.eval_poly` | solmath-fields | 8,646 |
| `bb5.mul_add` | solmath-fields | 130.38 / 129.12 |
| `bb5.mul_double` | solmath-fields | 125.38 |
| `bb10.add` | solmath-fields | 43.75 |
| `bb10.sub` | solmath-fields | 71.38 |
| `bb10.neg` | solmath-fields | 53.88 |
| `bb10.mul` | solmath-fields | 506.88 |
| `bb10.square` | solmath-fields | 350.71 |
| `bb10.mul_base` | solmath-fields | 27.12 |
| `bb10.mul_f` | solmath-fields | 269.88 |
| `bb10.inv` | solmath-fields | 858.38 |
| `bb10.bytes` | solmath-fields | 51.62 |
| `bb10.dot_f` | solmath-fields | 18,742 |
| `bb10.dot_product` | solmath-fields | 31,044 |
| `bb10.batch_inv` | solmath-fields | 57,246 |
| `bb10.dot_base` | solmath-fields | 4,995 |
| `bb10.mul_add` | solmath-fields | 531.88 |
| `kb5.neg` | solmath-fields | 32.75 |
| `kb5.bytes` | solmath-fields | 27.75 |
| `kb5.dot_product` | solmath-fields | 35,318 |
| `kb5.batch_inv` | solmath-fields | 30,217 |
| `kb5.eval_poly` | solmath-fields | 8,461 |
| `kb5.mul_add` | solmath-fields | 134.38 / 134.12 |
| `kb5.mul_double` | solmath-fields | 135.75 |
| `kb10.add` | solmath-fields | 43.38 |
| `kb10.sub` | solmath-fields | 71.62 |
| `kb10.neg` | solmath-fields | 53.88 |
| `kb10.mul` | solmath-fields | 543.25 |
| `kb10.square` | solmath-fields | 380.12 |
| `kb10.mul_base` | solmath-fields | 27.25 |
| `kb10.mul_f` | solmath-fields | 293.75 |
| `kb10.inv` | solmath-fields | 1,136.25 |
| `kb10.bytes` | solmath-fields | 51.5 |
| `kb10.dot_f` | solmath-fields | 20,529 |
| `kb10.dot_product` | solmath-fields | 32,591 |
| `kb10.batch_inv` | solmath-fields | 62,917 |
| `kb10.dot_base` | solmath-fields | 4,989 |
| `kb10.mul_add` | solmath-fields | 578.75 |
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
| `gl.inv_vartime` | solmath-fields | 245 |
| `gl.inv_vartime_fresh` | solmath-fields | 260.81 |
| `gl.inv_fresh` | solmath-fields | 1,881.5 |
| `gl2.inv_vartime` | solmath-fields | 489.25 |
| `gl5.inv_vartime` | solmath-fields | 2,911.12 |
| `gl.batch_inv_vartime` | solmath-fields | 8,688 |
| `gl2.batch_inv_vartime` | solmath-fields | 18,317 |
| `gl5.batch_inv_vartime` | solmath-fields | 185,187 |
| `bb5.batch_inv_into` | solmath-fields | 24,722 / 24,850 |
| `bb10.batch_inv_into` | solmath-fields | 55,058 |
| `kb5.batch_inv_into` | solmath-fields | 28,028 / 27,644 |
| `kb10.batch_inv_into` | solmath-fields | 59,577 |
| `gl.batch_inv_into` | solmath-fields | 9,816 |
| `gl2.batch_inv_into` | solmath-fields | 19,489 |
| `gl5.batch_inv_into` | solmath-fields | 184,745 |
| `p2.glw8.merkle20_verify` | solmath-fields | 317,067 |
| `p2.glw12.merkle20_verify` | solmath-fields | 454,407 |
| `p2.glw16.merkle20_verify` | solmath-fields | 581,785 |
