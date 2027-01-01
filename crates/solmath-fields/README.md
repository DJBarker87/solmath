# solmath-fields

`solmath-fields` implements [Plonky3](https://github.com/Plonky3/Plonky3)-compatible small-field arithmetic and Poseidon2, tuned for Solana, for checking zero-knowledge proofs on-chain. Multiplication and Poseidon2 on Mersenne-31, BabyBear and KoalaBear run in about a quarter of Plonky3 0.8.0's compute units, and Goldilocks Poseidon2 runs in about half. Counting the wide forms, `solmath-fields` is ahead on 129 and level on 9 of the 142 shared operations measured with overflow checks off. Charon and Aeneas translate the release build both with overflow checks off and with overflow checks on, and Lean 4 proves the same specification theorem for all 477 public functions in both settings. The crate compiles under `#![no_std]` and `#![forbid(unsafe_code)]` with zero dependencies and no heap allocation.

| Operation | solmath-fields | Plonky3 0.8.0 | Starkraft | sbpf-stark-preview |
|:--|--:|--:|--:|--:|
| BabyBear mul | 2.88 | 13.9 | 2.88 | |
| BabyBear add | 3.12 | 6.36 | 5.88 | |
| BabyBear sub | 3.88 | 8.02 | 6 | |
| BabyBear inverse (fixed chain; Plonky3 is variable-time) | 88.6 | 970 | 463 | |
| BabyBear Ext4 mul (`sbpf-stark-preview`: `mul_rank7`) | 68.5 | 182 | 71.8 | 983 |
| BabyBear Ext4 inverse (fixed chain; Plonky3 is variable-time) | 171 | 1,358 | 649 | |
| QM31 mul (`sbpf-stark-preview`: `mul_rank7`) | 78.5 | 314 | | 605 |
| BabyBear 1,000-term `dot_product` | 4,905 | 6,964 | | |
| BabyBear 1,000-term inner product (`zip` loop) | 11,030 | 24,139 | 14,019 | |
| M31 Poseidon2, width 24 | 8,575 | 35,281 | | |
| BabyBear Poseidon2, width 16 | 4,624 | 19,292 | | |
| BabyBear Poseidon2, width 24 | 8,224 | 36,607 | | |
| KoalaBear Poseidon2, width 16 | 4,823 | 18,115 | | |
| KoalaBear Poseidon2, width 24 | 7,680 | 31,747 | | |

Cells report sBPF v3 compute units with `overflow-checks` off; none of the `solmath-fields` figures above increase with `overflow-checks` on, and the [full benchmark table](#full-benchmark-table) covers both settings.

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

The crate includes the 64-bit Goldilocks prime field (`p = 2^64 - 2^32 + 1`), the quadratic (`X^2 - 7`) and quintic (`X^5 - 3`) extensions, and width-8, width-12 and width-16 Poseidon2 permutations matching Plonky3 0.8.0. All three Goldilocks types provide fixed-chain inverses (`try_inv`) alongside Euclidean variable-time inverses for public inputs (`try_inv_vartime` and `batch_inv_vartime`), measuring 245 CU in the base field against 1,632.12 CU for Plonky3 0.8.0's variable-time inverse with overflow checks off. The fixed-chain Goldilocks inverses still execute a zero test and data-dependent modular corrections, and the crate makes no constant-time guarantee.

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
- Fixed-chain base-field inversion runs 37 multiplications on the 31-bit fields (88.62 to 89.62 CU, where the zero test is the only data-dependent branch) and 63 squarings with nine multiplications on Goldilocks (1,878.75 CU, with data-dependent modular corrections).
- Slice inner products and polynomial evaluation accumulate multiple products before each reduction, computing a 1,000-term 31-bit inner product in 4,905 CU and a 1,000-term Goldilocks inner product in 29,101 CU with overflow checks off.
- Batch inversion unrolls four-wide loops on `BabyBear` and `KoalaBear` (1,072 CU for 64 elements) and reduces degree-5 and degree-10 BabyBear batches to base-field inversions via element adjoints and norms.
- Poseidon2 fuses consecutive round steps so the permutation state moves to and from stack memory less often.

Instruction counts, ELF sizes and stack frames (800 bytes maximum across 341 measured symbols, in `bb5_batch_inv_into`) are in [`bench/RESULTS.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/RESULTS.md).

## Batch and slice routines

All four prime fields and their extensions implement allocation-free inner products, polynomial evaluation and Montgomery batch inversion on caller slices. Mersenne-31, BabyBear and KoalaBear include degree-5 and degree-10 extension modules (`quintic` and `decic`) with streaming dot accumulators, prepared multipliers and delayed-reduction helpers. For chained quartic arithmetic, `BabyBearExt4Wide` and `KoalaBearExt4Wide` keep limbs in 64-bit lanes between reductions. Across the 12 field and extension types supporting batch inversion, in-place `batch_inv(vals, scratch)` overwrites `vals` when every entry is nonzero and the scratch slice is at least as long. On a zero entry or a short scratch slice, `batch_inv` returns `false` with `vals` unchanged and the scratch slice unspecified. Out-of-place `batch_inv_into(xs, out)` requires equal slice lengths and writes the inverses into `out` when every entry is nonzero. If the lengths differ or any input entry is zero, `batch_inv_into` returns `false` with `xs` unchanged and the contents of the output slice unspecified.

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

All eight Poseidon2 modules (Mersenne-31 width 24, BabyBear and KoalaBear widths 16 and 24, and Goldilocks widths 8, 12 and 16) pair `permute` with two-to-one `compress` and capacity-tagged sponge helpers. The `hash` and `merkle` functions use this crate's own sponge layout, placing the domain tag and reduced input length in the capacity lanes rather than matching Plonky3's `PaddingFreeSponge`. On the five wider layouts (width 24 on the 31-bit fields and widths 12 and 16 on Goldilocks), `compress` places `domain` in the final lane, matching Plonky3 0.8.0's `TruncatedPermutation` when the domain is zero. Passing a non-zero domain separates internal tree nodes from single-block sponge hashes, as with `merkle::NODE_DOMAIN = 2` and `LEAF_DOMAIN = 1`. On BabyBear width 16, KoalaBear width 16 and Goldilocks width 8, two digests fill the entire state, so `compress` matches Plonky3 0.8.0's `TruncatedPermutation` unconditionally and takes no domain tag. Because untagged compression overlaps `hash` for inputs of any length on those three layouts, callers separate leaves from internal nodes by fixing the tree depth in `merkle::verify_path` or by choosing a wider layout.

## Aspis privacy pool

`solmath-fields` was extracted from [Aspis](https://github.com/DJBarker87/aspisZK), a Circle STARK privacy pool on Solana, and the `quintic` and `decic` modules are derived from the Aspis verifier. The Aspis pool built on `solmath_fields::poseidon2` computes each width-24 Mersenne-31 permutation in 8,575 CU against 29,826 CU in the earlier pool with overflow checks off. On 1 January 2027, a browser SOL deposit into the upgraded pool measured 240,980 CU on Solana devnet ([`2Mzczemi…`](https://explorer.solana.com/tx/2MzczemiygXHvbDrbtWJweMwxMKfquuowzoCSd4P4nDrbBJ9wcHfkwaUKTFCsQT3Jkk1asYnVHpDTAn88heqQFkX?cluster=devnet)) and 242,285 CU on Solana Edgenet ([`7fcd05c7…`](https://explorer.solana.com/tx/7fcd05c7b40652c307f54baed44ada68578d2ade199049a6716c2768a633be39?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)). In the same runs on 1 January 2027, a keeper checkpoint measured 115,270 CU on devnet ([`55CHWmKV…`](https://explorer.solana.com/tx/55CHWmKVJaoyDZScnBuPxpnH4DsWYYwJkCj3uxCci9XjM7Tn9s29mLs6SxrT1FpWu5xmF1CkHKm26jLiboUh58RS?cluster=devnet)) and 114,691 CU on Edgenet ([`9d575ba1…`](https://explorer.solana.com/tx/9d575ba157f8d081396d512e06fd7e67529faa5a15c1360bcb3b11a0cf4ed323?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)).

## What is proved

[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate the release build twice, once with overflow checks off and once with overflow checks on, and Lean 4 proves the same specification theorem for all 477 public functions (501 theorem references per setting) in both builds; see [`proofs/CHECKS-ON.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/proofs/CHECKS-ON.md). Each theorem relates the translated Rust function to its prime field, extension, byte codec, sponge or Merkle specification. Eight of the 11 extension fields (the quadratic, quintic and decic extensions) have a Lean polynomial irreducibility theorem, while for the three quartic extensions (`Qm31`, `BabyBearExt4` and `KoalaBearExt4`) Lean proves that every nonzero canonical element has a canonical multiplicative inverse. Across all eight Poseidon2 widths, Lean proves `permute` equal to its Lean Poseidon2 specification and proves `compress`, `hash` and the Merkle path helpers against that specification. For all eight widths, the Lean specification reads the initial, internal and final round-constant arrays directly from the translated Rust crate rather than deriving them in Lean from Plonky3 or the Grain LFSR. The internal-layer diagonal is defined explicitly as field elements in Lean for Mersenne-31 width 24 and Goldilocks widths 8, 12 and 16, and is read from the translated Rust `DIAG` array for BabyBear and KoalaBear widths 16 and 24. Agreement with Plonky3 0.8.0 is tested differentially on `permute` (20,000 states per width, comprising all-zero, all-`P - 1` and 19,998 PRNG states) and on `compress` against Plonky3 0.8.0's truncated permutation across all eight widths (256 random pairs per untagged width and 128 random pairs at domain zero per domain-tagged width), with no Plonky3 comparison for sponge hashing or Merkle paths. [`proofs/coverage.tsv`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/proofs/coverage.tsv) maps all 477 public functions to their Lean theorems, and `proofs/coverage.sh` checks every reference across both overflow-check settings. [`proofs/AXIOMS.txt`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/proofs/AXIOMS.txt) records 2,442 `#print axioms` checks across the proof suite. Every theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice` and `Quot.sound`). The proof chain trusts the Charon and Aeneas translation and core model, the Lean 4.36.0-rc2 kernel, the Rust compiler, and two hand-written definitions for `?` on `Option` in `FunsExternal.lean`.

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
proofs/check.sh AENEAS_LEAN_DIR TOOLS_DIR
proofs/coverage.sh
```

## Compatibility

The crate matches Plonky3 0.8.0 across all four prime fields, their quadratic, quartic and quintic Plonky3 extensions, `R = 2^32` Montgomery conversions on BabyBear and KoalaBear, all eight Poseidon2 permutations, and `TruncatedPermutation` two-to-one compression (unconditionally on the three untagged widths and at domain zero on the five domain-tagged widths), while `hash` and the Merkle helpers use this crate's capacity-tagged sponge layout. Under both overflow-check settings, `cargo test --release --all-features` passes 100 integration tests (plus 1 ignored accumulator-capacity stress test) across seven test files and 54 doctests, and `scripts/feature-matrix.sh` passes check and release doctests across all 12 feature combinations. The test suite checks 100,000 random inputs per field alongside the Poseidon2 permutation and compression comparisons against Plonky3 0.8.0 and schoolbook polynomial checks for `Quintic`, `Decic` and the degree-10 BabyBear and KoalaBear extensions. The published crate packages 28 source, licence, manifest and test files (972.2 KiB uncompressed, 173.5 KiB compressed `.crate`), excluding repository-only Goldilocks experiment files so the packaged archive runs 89 integration tests (plus 1 ignored) and 54 doctests.

## Full benchmark table

`bench/run.sh` measures compute units on sBPF v3 in Mollusk 0.17.1 with platform-tools v1.57 across 142 operations shared with external libraries. Comparator versions, per-operation standings and traces are in [`bench/RESULTS.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/RESULTS.md), [`bench/out/facts-0.2.0.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/out/facts-0.2.0.md) and [`bench/results.json`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/results.json).

| SolMath representation | Overflow checks | Ahead | Tied | Behind |
|:--|:--|--:|--:|--:|
| Packed | off | 127 | 8 | 7 |
| Packed | on | 130 | 9 | 3 |
| Best of packed and wide | off | 129 | 9 | 4 |
| Best of packed and wide | on | 132 | 10 | 0 |

The per-function table below measures dependent chains including loads, stores and loop overhead, with Plonky3 0.8.0, [Starkraft](https://github.com/blueshift-gg/starkraft) `stark-field` (`447769e3`) and [sbpf-stark-preview](https://github.com/Impius-Lab/sbpf-zk-bilinear) (`8a8839bb`) compiled into the same binary. Cells show `off / on` where `overflow-checks` differs by over 0.5%.

| Operation | solmath-fields | Plonky3 0.8.0 | Starkraft (`447769e3`) | sbpf-stark-preview (`8a8839bb`) |
|:--|--:|--:|--:|--:|
| BabyBear add | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 | |
| BabyBear sub | 3.88 | 8.02 | 6 / 7 | |
| BabyBear mul | 2.88 | 13.9 | 2.88 / 3 | |
| BabyBear square | 2.88 | 13.8 | 2.88 | |
| BabyBear inverse (fixed chain; Plonky3 is variable-time) | 88.6 | 970 / 1,322 | 463 | |
| BabyBear 1,000-term `dot_product` | 4,905 | 6,964 / 23,860 | | |
| BabyBear 1,000-term inner product (`zip` loop) | 11,030 | 24,139 / 27,144 | 14,019 | |
| BabyBear 1,000-term `eval_poly` | 4,787 | | | |
| BabyBear 64-element `batch_inv` | 1,072 | | | |
| BabyBear Ext4 add | 16.0 | 28.0 / 46.6 | 28.2 / 42.6 | 24.1 |
| BabyBear Ext4 sub | 15.0 | 44.7 | 26.9 / 28.3 | |
| BabyBear Ext4 mul (`sbpf-stark-preview`: `mul_rank7`) | 68.5 | 182 / 244 | 71.8 | 983 |
| BabyBear Ext4 mul (`mul_schoolbook`) | | | | 1,563 |
| BabyBear Ext4 square | 38.8 | 144 / 173 | 46.9 / 47.4 | |
| BabyBear Ext4 inverse (fixed chain; Plonky3 is variable-time) | 171 | 1,358 / 1,848 | 649 / 788 | |
| BabyBear Ext4 bytes round trip | 23.0 | | 122 | |
| BabyBear Ext4 256-term `dot_base` | 4,860 | | | |
| BabyBear Ext4 256-term `dot_product` | 21,981 | | | |
| BabyBear Ext4 64-term `eval_poly` | 4,536 | | | |
| BabyBear Ext4 64-element `batch_inv` | 7,352 | | | |
| BabyBear Poseidon2, width 16 | 4,624 | 19,292 / 20,960 | | |
| BabyBear Poseidon2, width 24 | 8,224 | 36,607 / 40,316 | | |
| BabyBear width-16 depth-20 Merkle path | 93,246 | 386,698 / 420,001 | | |
| BabyBear width-24 depth-20 Merkle path | 165,363 | 734,321 / 808,514 | | |
| KoalaBear add | 3.12 | 6.2 / 9.2 | | |
| KoalaBear sub | 3.88 | 8.18 | | |
| KoalaBear mul | 2.88 | 13.9 | | |
| KoalaBear square | 2.88 | 13.8 | | |
| KoalaBear inverse (fixed chain; Plonky3 is variable-time) | 88.6 | 1,038 / 1,468 | | |
| KoalaBear 1,000-term `dot_product` | 4,905 | 6,922 / 23,884 | | |
| KoalaBear 1,000-term inner product (`zip` loop) | 11,030 | 24,173 / 27,178 | | |
| KoalaBear 1,000-term `eval_poly` | 4,787 | | | |
| KoalaBear 64-element `batch_inv` | 1,072 | | | |
| KoalaBear Ext4 add | 16.0 | 28.0 / 46.6 | | |
| KoalaBear Ext4 sub | 15.0 | 44.7 | | |
| KoalaBear Ext4 mul | 68.5 | 182 / 244 | | |
| KoalaBear Ext4 square | 38.8 | 144 / 173 | | |
| KoalaBear Ext4 inverse (fixed chain; Plonky3 is variable-time) | 170 | 1,359 / 1,853 | | |
| KoalaBear Ext4 bytes round trip | 23.0 | | | |
| KoalaBear Ext4 256-term `dot_base` | 4,860 | | | |
| KoalaBear Ext4 256-term `dot_product` | 21,981 | | | |
| KoalaBear Ext4 64-term `eval_poly` | 4,536 | | | |
| KoalaBear Ext4 64-element `batch_inv` | 7,289 | | | |
| KoalaBear Poseidon2, width 16 | 4,823 | 18,115 / 20,750 | | |
| KoalaBear Poseidon2, width 24 | 7,680 | 31,747 / 35,772 | | |
| KoalaBear width-16 depth-20 Merkle path | 97,253 | 363,410 / 416,065 | | |
| KoalaBear width-24 depth-20 Merkle path | 154,486 | 637,492 / 718,157 | | |
| M31 add | 3.12 | 7.86 | | |
| M31 sub | 3.88 | 7.76 / 10.8 | | |
| M31 mul | 2.88 | 12.8 | | |
| M31 square | 2.88 | 13.1 | | |
| M31 reduce (`u64`, incl. xor) | 2.88 | | | 11.2 / 12.2 |
| M31 inverse (fixed chain; Plonky3 is variable-time) | 89.6 | 1,027 / 1,452 | | |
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
| QM31 sub | 15.0 | 44.7 / 52.9 | | |
| QM31 mul (`sbpf-stark-preview`: `mul_rank7`) | 78.5 / 78.0 | 314 / 378 | | 605 |
| QM31 mul (`mul_karatsuba9`) | | | | 461 |
| QM31 square | 44.0 | 241 / 273 | | |
| QM31 inverse (fixed chain; Plonky3 is variable-time) | 190 | 1,386 / 1,856 | | |
| Quintic add | 18.8 / 18.9 | | | |
| Quintic sub | 23.8 | | | |
| Quintic mul | 126 / 126 | | | |
| Quintic square | 66.1 / 66.6 | | | |
| Quintic inverse | 587 | | | |
| Decic add | 40.0 | | | |
| Decic sub | 49.9 | | | |
| Decic mul | 510 | | | |
| Decic square | 326 / 341 | | | |
| Decic inverse | 1,044 | | | |

## Licence

`solmath-fields` is a companion crate in [SolMath](https://github.com/DJBarker87/solmath), licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), with [Plonky3](https://github.com/Plonky3/Plonky3) field parameters and Poseidon2 constants.
