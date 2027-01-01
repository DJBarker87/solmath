# solmath-fields 0.2.0 facts

The crate version in `Cargo.toml` is 0.1.0. I measured source revision `7070474230a15e6bf975a71fa85084f597c13346` with Anza platform-tools v1.57, sBPF v3, release optimisation level 3, fat LTO and one code generation unit. Mollusk 0.17.1 ran the two builds. The [measurement method and comparator versions](../RESULTS.md) and [raw CU totals](../results.json) accompany the tables.

## Translation and proof coverage

Charon and Aeneas `nightly-2026.11.10-0d21a9e` translated the Rust under `nightly-2026-09-17`. Lean 4.36.0-rc2 checked 21 proof files. The coverage index contains 465 public functions and 489 theorem references. The axiom audit covers every reference. Among 536 printed results, the only dependencies are `propext`, `Classical.choice` and `Quot.sound`. The translation relies on the Aeneas core model and the two hand-written definitions for `?` on `Option` in `FunsExternal.lean`.

For the 78 Goldilocks functions, the Lean statements relate the translated Rust to the prime field, its quadratic and quintic extensions and the three Poseidon2 specifications. For canonical field inputs, `try_inv_vartime_correct`, `ext2_try_inv_vartime_correct` and `ext5_try_inv_vartime_correct` give `None` for zero and a canonical multiplicative inverse otherwise. The three corresponding `batch_inv_vartime_correct` theorems cover empty batches, short scratch slices and zero entries. On failure the input slice remains unchanged. On success each output is canonical and its product with the corresponding input equals one. For the merged batch-inversion kernels, `BabyBear` and `KoalaBear` `batch_inv_correct` and `batch_inv_into_correct` cover the four-wide unrolled loops, while `BabyBearQuintic` (`adj_norm_correct`, `inv_f_correct`, `batch_inv_correct`, `batch_inv_into_correct`) and `BabyBearDecic` (`batch_inv_correct`, `batch_inv_into_correct`) cover the adjoint-and-norm base-field batch inversions.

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
| `BabyBear.lean` | 107 | 78 | 121 |
| `BabyBearDecic.lean` | 75 | 40 | 88 |
| `BabyBearPoseidon2.lean` | 191 | 177 | 254 |
| `BabyBearQuintic.lean` | 197 | 132 | 232 |
| `Bytes.lean` | 21 | 21 | 25 |
| `Common.lean` | 23 | 23 | 25 |
| `Decic.lean` | 48 | 32 | 55 |
| `Field.lean` | 32 | 17 | 34 |
| `Goldilocks.lean` | 149 | 135 | 161 |
| `GoldilocksExt.lean` | 120 | 78 | 141 |
| `GoldilocksPoseidon2.lean` | 100 | 48 | 132 |
| `Inv.lean` | 24 | 8 | 27 |
| `KoalaBear.lean` | 73 | 59 | 84 |
| `KoalaBearDecic.lean` | 63 | 39 | 73 |
| `KoalaBearExt.lean` | 61 | 41 | 74 |
| `KoalaBearPoseidon.lean` | 188 | 165 | 257 |
| `KoalaBearQuintic.lean` | 189 | 115 | 224 |
| `Poseidon.lean` | 79 | 61 | 106 |
| `Qm31.lean` | 22 | 22 | 29 |
| `Quintic.lean` | 204 | 123 | 258 |
| `Sponge.lean` | 36 | 31 | 44 |
| Total | 2002 | 1445 | 2444 |

## Reproduction records

The release tests ran under Rust `nightly-2026-09-17`. Formatting, Clippy, rustdoc and `cargo package --allow-dirty --list` ran under Rust 1.94.1. The MSRV check ran under Rust 1.79.0. The benchmark runner used `rustc 1.102.0-nightly (137d1d494 2026-11-22)`. Every build-host run executed in a systemd scope capped at `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`, with Lean single-threaded (`-j1`, 900-second timeout per module) and Rust builds at `-j2`. Peak RSS is the maximum reported by GNU time in KiB. Each release test run passed 52 integration tests and 54 doctests (including 100,000 random inputs per field and 20,000 permutation comparisons per width against Plonky3 0.8.0). The benchmark runner passed six comparator differential tests. `cargo package --allow-dirty --list` listed 30 files.

| Run | Exit | Wall time (s) | Peak RSS (KiB) | Swap events |
|:--|--:|--:|--:|--:|
| `proofs/translate.sh` | 0 | 346.28 | 1,915,732 | 0 |
| Lean replay (24 modules, `-j1`), coverage and axiom audit | 0 | 1,276.54 | 7,002,268 | 0 |
| `cargo test --release --all-features`, checks off | 0 | 31.02 | 369,668 | 0 |
| `cargo test --release --all-features`, checks on | 0 | 35.14 | 369,528 | 0 |
| Benchmark runner comparator tests | 0 | 126.54 | 766,280 | 0 |
| `cargo fmt --all -- --check` | 0 | 0.23 | 55,336 | 0 |
| `cargo clippy --release --all-targets --all-features -- -D warnings` | 0 | 8.85 | 339,380 | 0 |
| `cargo doc --release --all-features --no-deps` with `-D warnings` | 0 | 0.48 | 191,716 | 0 |
| `cargo +1.79.0 check --release --lib --all-features` | 0 | 0.84 | 145,552 | 0 |
| `cargo package --allow-dirty --list` | 0 | 0.03 | 27,104 | 0 |
| `bench/run.sh`, both settings, sizes, stack and traces | 0 | 421.53 | 767,392 | 0 |

| File | SHA-256 |
| :-- | --: |
| `proofs/lean/SolmathFields/Types.lean` | `e383162864d036ed3e6bff1205c675da00a6af36d01016e140493d72ec42acbc` |
| `proofs/lean/SolmathFields/Funs.lean` | `1af7d5c9fdd2fc636c000b3f64269073a45d6e357995f0628772f37846f9633b` |
| `proofs/lean/SolmathFields/FunsExternal.lean` | `df057687415ebcab088479eb4fb4e51ae348ffb6d4e8f5ac268910e811604889` |
| `proofs/AXIOMS.txt` | `72623ef10a42b8a10c496784270e9914a706d876d2d2661eb8363075b23d809e` |
| `bench/results.json` | `d306547981cac1fe5e4150f7446a13f0777be07a5cc302a6583a7197b1435a6c` |
| `bench/out/cu-overflow-off.tsv` | `f680490dbaf6ec5ea4a3e00a1e589dd5c1bc2d7ff54572667661e0486eeb1763` |
| `bench/out/cu-overflow-on.tsv` | `88d527583820995b17bba1ff5ab6f06f5cc0f2fc7e37b589c78877ed7497bc98` |
| `bench/out/size.tsv` | `208142a3cdcb0006496a77105ecefa6c83a323882e1e1aedb67c7bb51a61acea` |
| `bench/out/stack.tsv` | `5db912b24d319ed345ff85c0851eb102f56c62b74817399fc062b7bb4493093f` |
| `bench/out/TABLES.md` | `ae27d83dad230566b2b57644c654328db5e5626f2c546ffcdf0e337f49b759fb` |
| Benchmark ELF, overflow checks off | `386c5a82f3a6b22e37f0efefa9ca0c8e8e911c26c23000e233086b9e2c52d92d` |
| Benchmark ELF, overflow checks on | `27e19668f009129e7765d53db4f0576ff0d364b9dee747d66bb34772a3635df4` |

### Lean replay by module

Each module compiled with one thread and a 900-second timeout in a fresh build directory for the replay.

| Module | Exit | Wall time (s) | Peak RSS (KiB) | Swap events |
|:--|--:|--:|--:|--:|
| `SolmathFields/Types.lean` | 0 | 1.05 | 1,541,764 | 0 |
| `SolmathFields/FunsExternal.lean` | 0 | 0.86 | 1,514,348 | 0 |
| `SolmathFields/Funs.lean` | 0 | 44.56 | 2,997,360 | 0 |
| `Poseidon.lean` | 0 | 55.54 | 4,490,368 | 0 |
| `Field.lean` | 0 | 17.82 | 3,289,980 | 0 |
| `Common.lean` | 0 | 2.09 | 2,786,376 | 0 |
| `Qm31.lean` | 0 | 10.17 | 3,260,996 | 0 |
| `Sponge.lean` | 0 | 5.88 | 2,905,320 | 0 |
| `Inv.lean` | 0 | 38.14 | 5,519,504 | 0 |
| `Bytes.lean` | 0 | 3.99 | 3,131,904 | 0 |
| `Quintic.lean` | 0 | 54.44 | 4,788,780 | 0 |
| `Decic.lean` | 0 | 9.18 | 3,941,884 | 0 |
| `BabyBear.lean` | 0 | 118.79 | 5,661,936 | 0 |
| `BabyBearQuintic.lean` | 0 | 80.23 | 4,538,816 | 0 |
| `BabyBearDecic.lean` | 0 | 31.09 | 4,084,436 | 0 |
| `BabyBearPoseidon2.lean` | 0 | 145.50 | 7,002,268 | 0 |
| `KoalaBear.lean` | 0 | 41.13 | 4,083,880 | 0 |
| `KoalaBearExt.lean` | 0 | 78.47 | 4,335,180 | 0 |
| `KoalaBearQuintic.lean` | 0 | 77.64 | 3,897,128 | 0 |
| `KoalaBearDecic.lean` | 0 | 58.64 | 3,424,060 | 0 |
| `KoalaBearPoseidon.lean` | 0 | 157.32 | 6,273,324 | 0 |
| `Goldilocks.lean` | 0 | 45.21 | 3,846,456 | 0 |
| `GoldilocksExt.lean` | 0 | 56.93 | 3,955,124 | 0 |
| `GoldilocksPoseidon2.lean` | 0 | 140.35 | 3,793,360 | 0 |

## Standings against the fastest comparator

For each of the 141 operation keys shared with an external library, I compared the measured CU per operation at the precision of the runner (two decimal places). The packed column refers to the ordinary public types. Where a wide implementation exists, the second comparison takes the lower of the two SolMath costs. Reference kernels measure overhead and do not enter the comparison. The fixed-chain Goldilocks inverses (`gl.inv`, `gl2.inv`, `gl5.inv`) and public-input variable-time Goldilocks inverses (`gl.inv_vartime`, `gl2.inv_vartime`, `gl5.inv_vartime`) each sit alongside Plonky3 0.8.0's variable-time `try_inverse` on separate keys. Run `python3 bench/standings.py` to reproduce the counts.

| SolMath representation | Overflow checks | Ahead | Tied | Behind |
|:--|:--|--:|--:|--:|
| Packed | off | 126 | 9 | 6 |
| Packed | on | 129 | 9 | 3 |
| Best of packed and wide | off | 128 | 10 | 3 |
| Best of packed and wide | on | 131 | 10 | 0 |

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
| Plonky3 0.8.0 | 125 / 3 / 3 | 128 / 3 / 0 | 125 / 3 / 3 | 128 / 3 / 0 |
| Starkraft stark-field | 12 / 3 / 0 | 13 / 2 / 0 | 13 / 2 / 0 | 13 / 2 / 0 |
| aten-constraints (a9401253) | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 |
| audren-stark-core (9192e4a0) | 14 / 2 / 0 | 14 / 2 / 0 | 14 / 2 / 0 | 14 / 2 / 0 |
| ed25519-pokos (7dfab6fd) | 2 / 0 / 2 | 2 / 0 / 2 | 3 / 1 / 0 | 3 / 1 / 0 |
| risc0-core 3.0.2 | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 | 6 / 0 / 0 |
| sbpf-stark-preview (8a8839bb) | 5 / 0 / 0 | 5 / 0 / 0 | 5 / 0 / 0 | 5 / 0 / 0 |
| zk9-withdraw-arith (848c8bee) | 5 / 2 / 0 | 5 / 2 / 0 | 6 / 1 / 0 | 6 / 1 / 0 |
| zqash-core (ad3ab6f2) | 7 / 1 / 1 | 7 / 1 / 1 | 7 / 2 / 0 | 7 / 2 / 0 |

### All shared operations

The benchmark contains 515 measured rows per overflow setting and 141 operation keys with an external comparison. Each pair gives CU with checks off and on. A single figure applies to both settings.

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
| m31 | 2936 | 2072 | 8 |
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

## Outside review of 0.1.0: status in this tree

Three items raised in an outside review of 0.1.0 are addressed in this tree:

- **(a) Poseidon2 hash/compress domain overlap**:
  - *BabyBear width 16*: `compress` (`src/baby_bear/poseidon2.rs:424-432`) and `hash` (`src/baby_bear/poseidon2.rs:446-455`) both document that `hash(d, &x) == compress(&x, &[d, 8, 0, 0, 0, 0, 0, 0])` for any 8-element `x` (and shorter inputs zero-padded to 8 elements) because width 16 has no capacity lane for a node domain tag. `tests/domain_separation.rs:8-61` (`hash8_equals_compress_w16_baby_bear`) pins this identity. Callers that need fixed-depth width-16 trees use `baby_bear::poseidon2::w16::merkle` (`src/baby_bear/poseidon2.rs:482`); callers that need a domain-separated compression function use `baby_bear::poseidon2::w24::compress` (`src/baby_bear/poseidon2.rs:1138`) and `w24::merkle` (`src/baby_bear/poseidon2.rs:1189`, `LEAF_DOMAIN = 1`, `NODE_DOMAIN = 2`), proved by `SolmathFields.Correct.BabyBear.W24.compress_correct` and the `W24.merkle_*_correct` theorems in `proofs/lean/BabyBearPoseidon2.lean`.
  - *KoalaBear width 16*: `compress` (`src/koala_bear/poseidon2.rs:423-431`) and `hash` (`src/koala_bear/poseidon2.rs:445-454`) carry the same warning. `tests/domain_separation.rs:64-117` (`hash8_equals_compress_w16_koala_bear`) pins the identity. Fixed-depth `koala_bear::poseidon2::w16::merkle` (`src/koala_bear/poseidon2.rs:481`) and domain-separated `koala_bear::poseidon2::w24::compress` (`src/koala_bear/poseidon2.rs:1138`) and `w24::merkle` (`src/koala_bear/poseidon2.rs:1189`) are proved by `SolmathFields.Correct.KoalaBearPoseidon.W24.compress_correct` and the `W24.merkle_*_correct` theorems in `proofs/lean/KoalaBearPoseidon.lean`.
  - *M31 width 24 with domain 0*: `compress` (`src/poseidon2.rs:459-471`) and `hash` (`src/poseidon2.rs:486-493`) document that calling `compress` with `M31::ZERO` leaves lane 23 zero and matches single-block `hash` (up to 14 elements). `tests/domain_separation.rs:120-182` (`m31_hash14_equals_compress_domain0`) pins the overlap and `tests/domain_separation.rs:185-237` (`m31_compress_nonzero_domain_separates_single_block_hash`) verifies separation for non-zero node domains. `poseidon2::merkle` (`src/poseidon2.rs:518`, `LEAF_DOMAIN = 1`, `NODE_DOMAIN = 2`) fixes a non-zero lane 23 and is proved by `SolmathFields.Correct.compress_correct` and `SolmathFields.Correct.merkle_*_correct` in `proofs/lean/Sponge.lean`.
- **(b) `batch_inv` argument order across fields**: Fixed in 0.2.0. All 12 field and extension types expose the same signatures: in-place `batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool` and out-of-place `batch_inv_into(xs: &[Self], out: &mut [Self]) -> bool` (`src/m31.rs:248,310`, `src/baby_bear/mod.rs:198,232,812,896`, `src/baby_bear/quintic.rs:792,857`, `src/baby_bear/decic.rs:424,479`, `src/koala_bear/mod.rs:197,231,811,895`, `src/koala_bear/quintic.rs:786,832`, `src/koala_bear/decic.rs:421,472`, `src/goldilocks/mod.rs:806,900,1194,1332,1974,2123`, plus in-place `batch_inv_vartime` at `src/goldilocks/mod.rs:838,1233,2006`). The breaking rename (`M31::batch_inv` to `M31::batch_inv_into`, `M31::batch_inv_in_place` to `M31::batch_inv`) is recorded in `CHANGELOG.md:5-10`, and every function is proved in Lean (`proofs/coverage.tsv`).
- **(c) Stale doc lines**: Fixed. `src/lib.rs:12-14` states that `decic` and `quintic` are derived from the Aspis verifier with additional public helpers and documentation rather than claiming they are byte-identical. Base-field `neg` doc comments in `src/baby_bear/mod.rs:80-82`, `src/koala_bear/mod.rs:80-82`, `src/m31.rs:55-61` and `src/goldilocks/mod.rs:552-554` document additive inverses in the base field rather than extension-field inverses.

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
| `bb10.batch_inv` | solmath-fields | 49,210 |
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
