# solmath-fields

`solmath-fields` implements [Plonky3](https://github.com/Plonky3/Plonky3)-compatible small-field arithmetic and Poseidon2, tuned for Solana, for checking zero-knowledge proofs on-chain. Multiplication and Poseidon2 on Mersenne-31, BabyBear and KoalaBear run in about a quarter of Plonky3 0.8.0's compute units, and Goldilocks Poseidon2 runs in about half. Counting the wide forms, `solmath-fields` is ahead or level on all 141 shared operations measured with overflow checks on (131 ahead and 10 level). Each of the 477 public functions has a machine-checked Lean 4 theorem proved against the Rust itself, translated by Charon and Aeneas. The crate compiles under `#![no_std]` and `#![forbid(unsafe_code)]` with zero dependencies and no heap allocation.

| Operation | solmath-fields | Plonky3 0.8.0 | Starkraft | sbpf-stark-preview |
|:--|--:|--:|--:|--:|
| BabyBear mul | 2.88 | 13.9 | 2.88 | |
| BabyBear add | 3.12 | 6.36 | 5.88 | |
| BabyBear sub | 3.88 | 8.02 | 6 | |
| BabyBear inverse | 88.6 | 970 | 463 | |
| BabyBear Ext4 mul | 68.5 | 182 | 71.8 | 983 |
| BabyBear Ext4 inverse | 171 | 1,358 | 649 | |
| QM31 mul | 79.4 | 314 | | 461 |
| BabyBear 1,000-term `dot_product` | 4,905 | | | |
| BabyBear 1,000-term inner product (`zip` loop) | 11,030 | 24,139 | 14,019 | |
| M31 Poseidon2, width 24 | 8,575 | 35,281 | | |
| BabyBear Poseidon2, width 16 | 4,624 | 19,292 | | |
| BabyBear Poseidon2, width 24 | 8,224 | 37,605 | | |
| KoalaBear Poseidon2, width 16 | 4,823 | 18,950 | | |
| KoalaBear Poseidon2, width 24 | 7,680 | 31,747 | | |

Cells report sBPF v3 compute units with `overflow-checks` off; the `solmath-fields` figures above do not increase with `overflow-checks` on, and the [full benchmark table](#full-benchmark-table) covers both settings.

## Quick start

```rust
# #[cfg(all(feature = "m31", feature = "poseidon2"))] {
use solmath_fields::poseidon2::merkle;
use solmath_fields::M31;

let left = merkle::leaf(merkle::LEAF_DOMAIN, &[M31::reduce(10), M31::reduce(20)]);
let right = merkle::leaf(merkle::LEAF_DOMAIN, &[M31::reduce(30)]);
let root = merkle::node(&left, &right);
assert!(merkle::verify_path(&root, &left, 0, &[right], 1));
# }
```

Cargo enables Mersenne-31 (`m31`), BabyBear (`baby-bear`) and KoalaBear (`koala-bear`), together with Goldilocks and Poseidon2, by default. A single-field build sets `default-features = false` and selects one field feature (for example `goldilocks`), adding `poseidon2` when hashing. Protocols that call `hash` or `compress` directly pass a distinct non-zero domain value for each hash role, separate from the Merkle leaf and node domains 1 and 2.

## Goldilocks

The crate includes the 64-bit Goldilocks prime field (`p = 2^64 - 2^32 + 1`), the quadratic (`X^2 - 7`) and quintic (`X^5 - 3`) extensions, and width-8, width-12 and width-16 Poseidon2 permutations matching Plonky3 0.8.0. All three Goldilocks types provide Euclidean variable-time inverses (`try_inv_vartime` and `batch_inv_vartime`, 245 CU in the base field against 1,632.12 CU for Plonky3 0.8.0's variable-time inverse) for public data, while the fixed-chain inverses (`try_inv`) remain for secret data.

Cells below report sBPF v3 compute units with overflow checks off / on, or a single figure where both builds agree.

| Operation | SolMath | Plonky3 0.8.0 |
| :-- | --: | --: |
| `gl.mul` | 35.87 | 64.88 / 69.45 |
| `gl.square` | 24.09 | 63.56 / 68.5 |
| `gl.inv` (fixed chain; Plonky3 is variable-time) | 1,878.75 | 1,632.12 / 3,017.62 |
| `gl.inv_vartime` (both variable-time) | 245 | 1,632.12 / 3,017.62 |
| `gl2.mul` | 156.86 | 331.81 / 354.82 |
| `gl2.inv` (fixed chain; Plonky3 is variable-time) | 2,041.25 | 1,957.25 / 3,373.75 |
| `gl2.inv_vartime` (both variable-time) | 489.25 | 1,957.25 / 3,373.75 |
| `gl5.mul` | 898.98 | 1,909.73 / 1,960.71 |
| `gl5.inv_vartime` (both variable-time) | 2,911.12 | 7,024.5 / 8,525 |
| `p2.glw8.perm` | 15,838 | 33,767.88 / 36,256.75 |
| `p2.glw12.perm` | 22,676.75 | 48,147.88 / 51,480.62 |
| `p2.glw16.perm` | 29,046.62 | 63,225.12 / 67,752.62 |

## Why Solana needs its own field code

Plonky3 is built to make proving fast on desktop and server processors, where a division remainder costs far more than an addition and arithmetic runs across vector registers. Proving libraries store 31-bit field elements in Montgomery form to avoid remainders and pack lanes for vector instructions. Solana charges one compute unit per instruction and has no vector instructions, so a 64-bit remainder costs the same as an addition, while Montgomery conversion and vector packing only add instructions. `solmath-fields` keeps Plonky3's exact field values and computes directly in 64-bit sBPF registers, using hardware remainders on the 31-bit fields and 64-bit modular folding on Goldilocks.

## Why solmath-fields is fast

On Solana sBPF every ordinary instruction costs one compute unit, including a 64-bit remainder, so each kernel is written to execute as few instructions as possible.

- On Mersenne-31, BabyBear and KoalaBear, multiplication reduces each product with a single 64-bit remainder instruction in 2.88 CU, or 2.62 CU in the wide 64-bit helpers (`add_wide`, `sub_wide` and `mul_wide`).
- Addition and subtraction on the 31-bit fields offset the intermediate sum or difference before taking a single 64-bit remainder in 3.12 and 3.88 CU.
- On Goldilocks, `2^64` leaves remainder `2^32 - 1` modulo the prime, so multiplication and squaring fold 128-bit products in 64-bit arithmetic in 35.87 and 24.09 CU.
- Fixed-chain base-field inversion runs 37 multiplications on the 31-bit fields (88.62 to 89.62 CU) and 63 squarings with nine multiplications on Goldilocks (1,878.75 CU), with no data-dependent branches apart from the zero test.
- Slice inner products and polynomial evaluation accumulate multiple products before each reduction, computing a 1,000-term 31-bit inner product in 4,905 CU and a 1,000-term Goldilocks inner product in 29,101 CU with overflow checks off.
- Batch inversion unrolls four-wide loops on `BabyBear` and `KoalaBear` (1,072 CU for 64 elements) and reduces degree-5 and degree-10 BabyBear batches to base-field inversions via element adjoints and norms.
- Poseidon2 fuses consecutive round steps so the permutation state moves to and from stack memory less often.

Instruction counts, ELF sizes and stack frames (800 bytes maximum across 341 measured symbols, in `bb5_batch_inv_into`) are in [`bench/RESULTS.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/RESULTS.md).

## Batch and slice routines

All four prime fields and their extensions implement allocation-free inner products, polynomial evaluation and Montgomery batch inversion on caller slices. Mersenne-31, BabyBear and KoalaBear include degree-5 and degree-10 extension modules (`quintic` and `decic`) with streaming dot accumulators, prepared multipliers and delayed-reduction helpers. For chained quartic arithmetic, `BabyBearExt4Wide` and `KoalaBearExt4Wide` keep limbs in 64-bit lanes between reductions. Across all 12 field and extension types with batch inversion, in-place `batch_inv(vals, scratch)` overwrites `vals` on success and leaves `vals` unchanged on a zero entry or a short scratch buffer, while out-of-place `batch_inv_into(xs, out)` writes the inverses into an equal-length output slice and leaves `xs` unchanged on failure.

| Routine | Length | Total CU | CU / element |
|:--|--:|--:|--:|
| `M31::sum` | 1,000 | 2,281 | 2.28 |
| `M31`, `BabyBear`, `KoalaBear` `dot_product` | 1,000 | 4,905 | 4.91 |
| `M31::eval_poly` | 1,000 | 4,788 | 4.79 |
| `BabyBear::eval_poly`, `KoalaBear::eval_poly` | 1,000 | 4,787 | 4.79 |
| `M31::batch_inv_into` | 64 | 1,079 | 16.9 |
| `M31::batch_inv` | 64 | 1,073 | 16.8 |
| `BabyBear::batch_inv`, `KoalaBear::batch_inv` | 64 | 1,072 | 16.8 |
| `BabyBearExt4::dot_base`, `KoalaBearExt4::dot_base` | 256 | 4,860 | 19.0 |
| `BabyBearExt4::dot_product`, `KoalaBearExt4::dot_product` | 256 | 21,981 | 85.9 |
| `BabyBearExt4::eval_poly`, `KoalaBearExt4::eval_poly` | 64 | 4,536 | 70.9 |
| `BabyBearExt4::batch_inv` | 64 | 7,352 | 115 |
| `KoalaBearExt4::batch_inv` | 64 | 7,289 | 114 |

## Poseidon2 and Merkle trees

All eight Poseidon2 modules (Mersenne-31 width 24, BabyBear and KoalaBear widths 16 and 24, and Goldilocks widths 8, 12 and 16) pair `permute` with two-to-one `compress` and this crate's own sponge `hash` and `merkle` layouts (placing `domain` and `input.len() mod P` in the capacity rather than Plonky3's `PaddingFreeSponge`). On the five wider layouts (width 24 on Mersenne-31, BabyBear and KoalaBear, and widths 12 and 16 on Goldilocks), `compress` places `domain` in the final lane, matching Plonky3 0.8.0's `TruncatedPermutation` when `domain` is zero and separating internal nodes from single-block sponge hashes when `domain` is non-zero (as in `merkle::NODE_DOMAIN = 2`, distinct from `LEAF_DOMAIN = 1`). On BabyBear width 16, KoalaBear width 16 and Goldilocks width 8, two digests fill the entire state so `compress` matches Plonky3 0.8.0's `TruncatedPermutation` unconditionally, takes no domain tag, and overlaps `hash` for inputs of any length; programs separate leaves from internal nodes by fixing the tree depth in `merkle::verify_path`, or select a wider layout for domain-separated nodes.

## Aspis privacy pool

`solmath-fields` was extracted from [Aspis](https://github.com/DJBarker87/aspisZK), a Circle STARK privacy pool on Solana, and the `quintic` and `decic` modules are derived from the Aspis verifier. The Aspis pool built on `solmath_fields::poseidon2` computes each width-24 Mersenne-31 permutation in 8,575 CU against 29,826 CU in the earlier pool, and measures 242,694 CU for a worst-case native SOL deposit, down from 749,429 CU. Measured worst-case SPL token deposits fall from 761,302 CU to 257,102 CU, and checkpoints fall from 272,237 CU to 122,863 CU.

## What is proved

[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate `src/` into Lean 4 definitions under `proofs/lean/SolmathFields/`. Across all 477 public functions in 21 Lean proof files, each theorem relates the translated Rust function to the prime field, proved-irreducible extension field, byte codec, sponge or Merkle specification. Each permutation is proved equal to a Lean definition of Poseidon2 with this crate's round constants; agreement with Plonky3 0.8.0 is tested on 20,000 random states per width, and `compress` is tested against Plonky3 0.8.0's `TruncatedPermutation` across all eight widths (directly on the three untagged widths and at domain zero on the five domain-tagged widths). The proofs describe the build with overflow checks off. Both settings pass the full test suite. [`proofs/coverage.tsv`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/proofs/coverage.tsv) maps all 477 public functions to their Lean theorem references, and `proofs/coverage.sh` checks every reference alongside the `#print axioms` reports in [`proofs/AXIOMS.txt`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/proofs/AXIOMS.txt). Every theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice` and `Quot.sound`). The proof chain trusts the Charon and Aeneas translation and core model, the Lean 4.36.0-rc2 kernel, the Rust compiler, and two hand-written definitions for `?` on `Option` in `FunsExternal.lean`.

| Module | Proved operations | Lean files |
|:--|:--|:--|
| `m31` | `M31` (`p = 2^31 - 1`) constructors, canonical reduction, wide helpers, arithmetic, inversion, `dot_product`, `sum`, `eval_poly`, `batch_inv`, `batch_inv_into` and byte codecs | `Field.lean`, `Common.lean`, `Bytes.lean`, `Inv.lean` |
| `qm31` | Quartic tower `M31[i][u]` (`i^2 = -1`, `u^2 = 2 + i`) arithmetic, squaring, inversion, `M31` scaling and byte codecs | `Qm31.lean`, `Field.lean`, `Inv.lean`, `Bytes.lean` |
| `quintic`, `decic` | `M31[X] / (X^5 - X - 6)` and `Quintic[Y] / (Y^2 + 1)` irreducibility, arithmetic, delayed-reduction helpers, `Prepared` multipliers, dot accumulators, Frobenius inversion, circle map, byte codecs and samplers | `Quintic.lean`, `Decic.lean` |
| `poseidon2` | Width-24 `M31` Poseidon2 `permute`, `compress`, sponge `hash` and `merkle` helpers | `Poseidon.lean`, `Sponge.lean` |
| `baby_bear` | `BabyBear` (`p = 2^31 - 2^27 + 1`), `BabyBearExt4` (`X^4 - 11`) and `BabyBearExt4Wide` arithmetic, wide helpers, inversion, slice inner products, `eval_poly`, `batch_inv`, `batch_inv_into`, Montgomery conversion and byte codecs | `BabyBear.lean` |
| `baby_bear::quintic`, `baby_bear::decic` | `BabyBear[X] / (X^5 - 2)` and `BabyBearExt5[Y] / (Y^2 - 11)` irreducibility, arithmetic, delayed-reduction helpers, dot accumulators, Frobenius and adjoint-norm batch inversion, byte codecs and samplers | `BabyBearQuintic.lean`, `BabyBearDecic.lean` |
| `baby_bear::poseidon2` | Width-16 and width-24 `BabyBear` Poseidon2 `permute`, `compress`, `hash` and `merkle` helpers | `BabyBearPoseidon2.lean` |
| `koala_bear` | `KoalaBear` (`p = 2^31 - 2^24 + 1`), `KoalaBearExt4` (`X^4 - 3`) and `KoalaBearExt4Wide` arithmetic, wide helpers, inversion, slice inner products, `eval_poly`, `batch_inv`, `batch_inv_into`, Montgomery conversion and byte codecs | `KoalaBear.lean`, `KoalaBearExt.lean` |
| `koala_bear::quintic`, `koala_bear::decic` | `KoalaBear[X] / (X^5 + X^2 - 1)` and `KoalaBearExt5[Y] / (Y^2 - 3)` irreducibility, arithmetic, delayed-reduction helpers, dot accumulators, Frobenius and batch inversion, byte codecs and samplers | `KoalaBearQuintic.lean`, `KoalaBearDecic.lean` |
| `koala_bear::poseidon2` | Width-16 and width-24 `KoalaBear` Poseidon2 `permute`, `compress`, `hash` and `merkle` helpers | `KoalaBearPoseidon.lean` |
| `goldilocks` | `Goldilocks` (`p = 2^64 - 2^32 + 1`), `GoldilocksExt2` (`X^2 - 7`) and `GoldilocksExt5` (`X^5 - 3`) irreducibility, arithmetic, fixed-chain and public-input variable-time inversions, slice inner products, `sum`, `eval_poly`, batch inversions and byte codecs | `Goldilocks.lean`, `GoldilocksExt.lean` |
| `goldilocks::poseidon2` | Width-8, width-12 and width-16 `Goldilocks` Poseidon2 `permute`, `compress`, `hash` and `merkle` helpers | `GoldilocksPoseidon2.lean` |

Reproduce benchmarks (platform-tools v1.57), Lean proofs (Aeneas `nightly-2026.11.10-0d21a9e`, Lean `4.36.0-rc2`) and coverage from a repository checkout with the scripts below.

```sh
bench/run.sh PLATFORM_TOOLS_DIR
proofs/check.sh AENEAS_LEAN_DIR
proofs/coverage.sh
```

## Compatibility

The crate matches Plonky3 0.8.0 across all four prime fields, their quadratic, quartic and quintic Plonky3 extensions, `R = 2^32` Montgomery conversions on BabyBear and KoalaBear, all eight Poseidon2 permutations, and `TruncatedPermutation` two-to-one compression (directly on the three untagged widths and at domain zero on the five domain-tagged widths), while `hash` and `merkle` use this crate's own capacity-tagged layouts. `cargo test --release` passes the integration and doctest suite under both overflow-check settings, checking 100,000 random inputs per field, 20,000 random states per Poseidon2 width, and `compress` on every width against Plonky3 0.8.0 alongside schoolbook polynomial checks for `Quintic`, `Decic` and the degree-10 BabyBear and KoalaBear extensions.

## Full benchmark table

`bench/run.sh` measures compute units on sBPF v3 in Mollusk 0.17.1 with platform-tools v1.57 across 141 operations shared with external libraries; full standings, comparator versions and traces are in [`bench/RESULTS.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/RESULTS.md), [`bench/out/facts-0.2.0.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/out/facts-0.2.0.md) and [`bench/results.json`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/results.json). Counting the wide forms, `solmath-fields` is ahead on 131 operations, level on 10 and behind on 0 with overflow checks on, and 128 ahead, 10 level and 3 behind with overflow checks off. The three operations behind with overflow checks off are `m31.neg` (6.62 CU against 5.62 CU in Plonky3 0.8.0), fixed-chain `gl.inv` (1,878.75 CU against Plonky3 0.8.0's variable-time 1,632.12 CU) and fixed-chain `gl2.inv` (2,041.25 CU against Plonky3 0.8.0's variable-time 1,957.25 CU).

| SolMath representation | Overflow checks | Ahead | Tied | Behind |
|:--|:--|--:|--:|--:|
| Packed | off | 126 | 9 | 6 |
| Packed | on | 129 | 9 | 3 |
| Best of packed and wide | off | 128 | 10 | 3 |
| Best of packed and wide | on | 131 | 10 | 0 |

The per-function table below measures dependent chains including loads, stores and loop overhead, with Plonky3 0.8.0, [Starkraft](https://github.com/blueshift-gg/starkraft) `stark-field` (`447769e3`) and [sbpf-stark-preview](https://github.com/Impius-Lab/sbpf-zk-bilinear) (`8a8839bb`) compiled into the same binary. Cells show `off / on` where `overflow-checks` differs by over 0.5%.

| Operation | solmath-fields | Plonky3 0.8.0 | Starkraft (`447769e3`) | sbpf-stark-preview (`8a8839bb`) |
|:--|--:|--:|--:|--:|
| BabyBear add | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 | |
| BabyBear sub | 3.88 | 8.02 | 6 / 7 | |
| BabyBear mul | 2.88 | 13.9 | 2.88 / 3 | |
| BabyBear square | 2.88 | 13.8 | 2.88 | |
| BabyBear inverse | 88.6 | 970 / 1,322 | 463 | |
| BabyBear 1,000-term `dot_product` | 4,905 | | | |
| BabyBear 1,000-term inner product (`zip` loop) | 11,030 | 24,139 / 27,144 | 14,019 | |
| BabyBear 1,000-term `eval_poly` | 4,787 | | | |
| BabyBear 64-element `batch_inv` | 1,072 | | | |
| BabyBear Ext4 add | 16.0 | 28.0 / 46.5 | 28.2 / 42.6 | 24.1 |
| BabyBear Ext4 sub | 15.0 | 44.7 | 26.9 / 28.3 | |
| BabyBear Ext4 mul | 68.5 | 182 / 244 | 71.8 | 983 |
| BabyBear Ext4 mul (`mul_schoolbook`) | | | | 1,563 |
| BabyBear Ext4 square | 38.8 | 144 / 173 | 46.9 / 47.4 | |
| BabyBear Ext4 inverse | 171 | 1,358 / 1,848 | 649 / 788 | |
| BabyBear Ext4 bytes round trip | 23.0 | | 122 | |
| BabyBear Ext4 256-term `dot_base` | 4,860 | | | |
| BabyBear Ext4 256-term `dot_product` | 21,981 | | | |
| BabyBear Ext4 64-term `eval_poly` | 4,536 | | | |
| BabyBear Ext4 64-element `batch_inv` | 7,352 | | | |
| BabyBear Poseidon2, width 16 | 4,624 | 19,292 / 20,960 | | |
| BabyBear Poseidon2, width 24 | 8,224 | 37,605 / 41,874 | | |
| BabyBear width-16 depth-20 Merkle path | 93,246 | 386,698 / 420,001 | | |
| BabyBear width-24 depth-20 Merkle path | 165,363 | 754,343 / 839,736 | | |
| KoalaBear add | 3.12 | 6.2 / 9.2 | | |
| KoalaBear sub | 3.88 | 8.18 | | |
| KoalaBear mul | 2.88 | 13.9 | | |
| KoalaBear square | 2.88 | 13.8 | | |
| KoalaBear inverse | 88.6 | 1,038 / 1,468 | | |
| KoalaBear 1,000-term `dot_product` | 4,905 | | | |
| KoalaBear 1,000-term inner product (`zip` loop) | 11,030 | 24,173 / 27,178 | | |
| KoalaBear 1,000-term `eval_poly` | 4,787 | | | |
| KoalaBear 64-element `batch_inv` | 1,072 | | | |
| KoalaBear Ext4 add | 16.0 | 28.0 / 46.6 | | |
| KoalaBear Ext4 sub | 15.0 | 44.7 | | |
| KoalaBear Ext4 mul | 68.5 | 182 / 244 | | |
| KoalaBear Ext4 square | 38.8 | 144 / 173 | | |
| KoalaBear Ext4 inverse | 170 | 1,359 / 1,853 | | |
| KoalaBear Ext4 bytes round trip | 23.0 | | | |
| KoalaBear Ext4 256-term `dot_base` | 4,860 | | | |
| KoalaBear Ext4 256-term `dot_product` | 21,981 | | | |
| KoalaBear Ext4 64-term `eval_poly` | 4,536 | | | |
| KoalaBear Ext4 64-element `batch_inv` | 7,289 | | | |
| KoalaBear Poseidon2, width 16 | 4,823 | 18,950 / 21,673 | | |
| KoalaBear Poseidon2, width 24 | 7,680 | 31,747 / 35,772 | | |
| KoalaBear width-16 depth-20 Merkle path | 97,253 | 380,060 / 434,475 | | |
| KoalaBear width-24 depth-20 Merkle path | 154,486 | 637,492 / 718,157 | | |
| M31 add | 3.12 | 7.86 | | |
| M31 sub | 3.88 | 7.76 / 10.8 | | |
| M31 mul | 2.88 | 12.8 | | |
| M31 square | 2.88 | 13.1 | | |
| M31 reduce (`u64`, incl. xor) | 2.88 | | | 11.2 / 12.2 |
| M31 inverse | 89.6 | 1,027 / 1,452 | | |
| M31 1,000-term `sum` | 2,281 | | | |
| M31 1,000-term `dot_product` | 4,905 | | | |
| M31 1,000-term inner product (`zip` loop) | 11,030 | 26,250 | | |
| M31 1,000-term `eval_poly` | 4,788 | | | |
| M31 64-element `batch_inv_into` | 1,079 | | | |
| M31 64-element `batch_inv` | 1,073 | | | |
| M31 Poseidon2, width 24 | 8,575 | 35,281 / 37,811 | | |
| M31 width-24 hash of two 32-byte values | 17,692 | 71,153 / 76,213 | | |
| M31 width-24 depth-20 Merkle path | 172,592 | 707,592 / 758,232 | | |
| QM31 add | 16.1 | 33.8 / 37.2 | | 55.0 / 54.5 |
| QM31 sub | 14.9 / 15.0 | 44.7 / 52.9 | | |
| QM31 mul | 79.4 / 78.9 | 314 / 378 | | 605 |
| QM31 mul (`mul_karatsuba9`) | | | | 461 |
| QM31 square | 44.0 | 241 / 273 | | |
| QM31 inverse | 190 | 1,386 / 1,856 | | |
| Quintic add | 18.8 | | | |
| Quintic sub | 23.8 | | | |
| Quintic mul | 124 / 126 | | | |
| Quintic square | 66.6 / 68.1 | | | |
| Quintic inverse | 589 | | | |
| Decic add | 40.0 / 40.2 | | | |
| Decic sub | 49.8 | | | |
| Decic mul | 508 | | | |
| Decic square | 329 / 325 | | | |
| Decic inverse | 1,046 | | | |

## Licence

`solmath-fields` is a companion crate in [SolMath](https://github.com/DJBarker87/solmath), licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), with [Plonky3](https://github.com/Plonky3/Plonky3) field parameters and Poseidon2 constants.
