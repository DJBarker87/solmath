# solmath-fields

`solmath-fields` is the fastest small-field arithmetic and Poseidon2 library measured on Solana, about four times cheaper than [Plonky3](https://github.com/Plonky3/Plonky3) 0.8.0, with all 176 public functions machine-proved in Lean 4 against the actual Rust. The crate is built for zero-knowledge proof systems on Solana, including STARK and other proof verifiers, Merkle trees and Poseidon2 hashing on-chain. The Mersenne-31, BabyBear and KoalaBear fields, extensions and Poseidon2 permutations are `no_std` with `#![forbid(unsafe_code)]`, zero dependencies, no heap and a 288-byte maximum stack frame.

| Operation | solmath-fields | Plonky3 0.8.0 | Starkraft | sbpf-stark-preview |
|:--|--:|--:|--:|--:|
| BabyBear mul | 2.88 | 13.9 | 2.88 | |
| BabyBear add | 3.12 | 6.36 | 5.88 | |
| BabyBear sub | 3.88 | 8.02 | 6 | |
| BabyBear inverse | 88.6 | 970 | 463 | |
| BabyBear Ext4 mul | 68.5 | 182 | 71.8 | 983 |
| BabyBear Ext4 inverse | 171 | 1,358 | 649 | |
| QM31 mul | 79.4 | 314 | | 461 |
| BabyBear 1,000-term inner product (`dot_product`) | 4,905 | 24,139 | 14,019 | |
| M31 Poseidon2, width 24 | 8,575 | 35,281 | | |
| BabyBear Poseidon2, width 16 | 4,624 | 19,292 | | |
| BabyBear Poseidon2, width 24 | 8,224 | 37,605 | | |
| KoalaBear Poseidon2, width 16 | 4,823 | 18,950 | | |
| KoalaBear Poseidon2, width 24 | 7,680 | 31,747 | | |

Cells report sBPF v3 compute units with `overflow-checks` off; the `solmath-fields` figures above do not increase with `overflow-checks` on, and the [full benchmark table](#full-benchmark-table) covers both settings.

## Quick start

```rust
use solmath_fields::{poseidon2, M31};
let domain = M31::reduce(1);
let left = poseidon2::hash(domain, &[M31::reduce(10), M31::reduce(20)]);
let right = poseidon2::hash(domain, &[M31::reduce(30)]);
let parent = poseidon2::compress(M31::reduce(2), &left, &right);
```

Cargo enables the `m31`, `baby-bear` and `koala-bear` field features alongside Poseidon2 by default. Single-field builds set `default-features = false` and add `poseidon2` when hashing. Callers pass a distinct `domain` element for each hash role in a protocol.

## Batch and slice routines

All three prime fields implement inner products, polynomial evaluation and allocation-free Montgomery batch inversion on caller slices. The BabyBear and KoalaBear quartic extensions add the same slice operations together with mixed base-by-extension inner products. On Mersenne-31, `quintic` and `decic` supply streaming accumulators for extension inner products. The `quintic` module also exposes delayed-reduction building blocks for hot loops, documenting the exact input bound on each function. Each `batch_inv` calls a single base-field `try_inv` and returns `false` on zero or a short buffer.

| Routine | Length | Total CU | CU / element |
|:--|--:|--:|--:|
| `M31::sum` | 1,000 | 2,281 | 2.28 |
| `M31`, `BabyBear`, `KoalaBear` `dot_product` | 1,000 | 4,905 | 4.91 |
| `M31::eval_poly` | 1,000 | 4,788 | 4.79 |
| `BabyBear::eval_poly`, `KoalaBear::eval_poly` | 1,000 | 4,787 | 4.79 |
| `M31::batch_inv` | 64 | 1,079 | 16.9 |
| `M31::batch_inv_in_place` | 64 | 1,073 | 16.8 |
| `BabyBear::batch_inv`, `KoalaBear::batch_inv` | 64 | 1,395 | 21.8 |
| `BabyBearExt4::dot_base`, `KoalaBearExt4::dot_base` | 256 | 4,860 | 19.0 |
| `BabyBearExt4::dot_product`, `KoalaBearExt4::dot_product` | 256 | 21,981 | 85.9 |
| `BabyBearExt4::eval_poly`, `KoalaBearExt4::eval_poly` | 64 | 4,536 | 70.9 |
| `BabyBearExt4::batch_inv` | 64 | 7,352 | 115 |
| `KoalaBearExt4::batch_inv` | 64 | 7,289 | 114 |

## Why it is fast

On Solana every instruction costs one compute unit, including a 64-bit remainder, so the crate is written to execute as few instructions as possible.

- Multiplication reduces every product directly with a single remainder instruction.
- Addition and subtraction offset the intermediate result so the compiler keeps that single remainder instruction.
- Base-field inversion runs a fixed chain of 37 multiplications with no branches.
- Inner products and polynomial evaluation accumulate four products before each remainder instruction.
- Poseidon2 fuses consecutive round steps so the hash state moves in and out of memory less often.

Instruction profiles, stack frames and per-kernel breakdowns are in [`bench/RESULTS.md`](bench/RESULTS.md).

## Where solmath-fields pays off

`solmath-fields` pays off most in programs built on Plonky3's field types or heavy on Poseidon2. Against Blueshift's [Starkraft](https://github.com/blueshift-gg/starkraft) `stark-field`, `solmath-fields` is level on `BabyBear` multiplication (2.88 CU) and ahead on addition, subtraction, inversion, quartic extension arithmetic and inner products. For hot loops, the slice routines amortise reductions and inversions across inner products, sums, polynomial evaluation and batch inversion, computing a 1,000-term inner product in 4,905 CU.

## What is proved

[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate `src/` into Lean 4 under `proofs/lean/SolmathFields/`. Across all 176 public functions (986 declarations in 14 Lean files), each translated function is proved free of panics and overflow on canonical inputs and equal to the mathematical field or Poseidon2 specification, with `X^5 - X - 6` and `Y^2 + 1` proved irreducible. [`proofs/coverage.tsv`](proofs/coverage.tsv) maps every public function to the corresponding theorem, and `proofs/coverage.sh` checks all 189 theorem references and rejects `sorry`, `axiom`, `native_decide` and `admit`.

| Module | Public functions | Proved operations | Lean files |
|:--|--:|:--|:--|
| `m31` | 17 | `M31` (`p = 2^31 - 1`) constructors, reduction, arithmetic, inversion, `dot_product`, `sum`, `eval_poly`, `batch_inv`, `batch_inv_in_place` and byte codecs | `Field.lean`, `Bytes.lean`, `Inv.lean` |
| `qm31` | 12 | Quartic tower `M31[i][u]` (`i^2 = -1`, `u^2 = 2 + i`) arithmetic, squaring, inversion, `M31` scaling and byte codecs | `Qm31.lean`, `Inv.lean`, `Bytes.lean` |
| `poseidon2` | 3 | Width-24 `M31` Poseidon2 `permute`, `compress` and sponge `hash` | `Poseidon.lean`, `Sponge.lean` |
| `quintic` | 45 | `M31[X] / (X^5 - X - 6)` irreducibility, arithmetic, delayed-reduction helpers (`P_U64`, `fold_m31`, `red1`, `red_u64`, `mul_raw`, `mul_lazy`, `mul_double`), `Prepared` multipliers, dot accumulators, Frobenius maps and `inv_f` inversion, circle map, byte codecs and 32-byte samplers | `Quintic.lean` |
| `decic` | 23 | `Quintic[Y] / (Y^2 + 1)` irreducibility, arithmetic, inversion, `DenseDotGF`, byte codecs and 64-byte samplers | `Decic.lean` |
| `baby_bear` | 32 | `BabyBear` (`p = 2^31 - 2^27 + 1`) and `BabyBearExt4` (`X^4 - 11`) arithmetic, inversion, `dot_product`, `dot_base`, `eval_poly`, `batch_inv`, Montgomery conversion and byte codecs | `BabyBear.lean` |
| `baby_bear::poseidon2` | 6 | Width-16 and width-24 `BabyBear` Poseidon2 `permute`, `compress` and `hash` | `BabyBearPoseidon2.lean` |
| `koala_bear` | 32 | `KoalaBear` (`p = 2^31 - 2^24 + 1`) and `KoalaBearExt4` (`X^4 - 3`) arithmetic, inversion, `dot_product`, `dot_base`, `eval_poly`, `batch_inv`, Montgomery conversion and byte codecs | `KoalaBear.lean`, `KoalaBearExt.lean` |
| `koala_bear::poseidon2` | 6 | Width-16 and width-24 `KoalaBear` Poseidon2 `permute`, `compress` and `hash` | `KoalaBearPoseidon.lean` |

Reproduce benchmarks (platform-tools v1.57), Lean proofs (Aeneas `nightly-2026.11.10-0d21a9e`, Lean `4.36.0-rc2`) and coverage with the scripts below.

```sh
bench/run.sh PLATFORM_TOOLS_DIR
proofs/check.sh AENEAS_LEAN_DIR
proofs/coverage.sh
```

## Aspis privacy pool

`solmath-fields` was extracted from [Aspis](https://github.com/DJBarker87/aspisZK), a Circle STARK privacy pool on Solana, and the `quintic` and `decic` modules came from the Aspis verifier. The Aspis pool built on `solmath_fields::poseidon2` computes each width-24 Mersenne-31 permutation in 8,575 CU against 29,826 CU in the current pool, and measures 242,694 CU for a worst-case native SOL deposit, down from 749,429 CU. Measured worst-case SPL token deposits fall from 761,302 CU to 257,102 CU, and checkpoints fall from 272,237 CU to 122,863 CU.

## Compatibility

The crate matches Plonky3 0.8.0 exactly on fields, quartic extensions, `R = 2^32` Montgomery conversions and all five Poseidon2 permutations; KoalaBear uses Plonky3's Poseidon2 constants rather than SP1's. `cargo test --release` checks 100,000 random inputs per field and 20,000 random states per Poseidon2 width against Plonky3 0.8.0, alongside schoolbook polynomial checks for `Qm31`, `Quintic` and `Decic`. The same tests pass against Plonky3 0.9.0-rc.2.

## Proof foundations

All 201 `#print axioms` checks in [`proofs/AXIOMS.txt`](proofs/AXIOMS.txt) use only Lean's standard axioms (`propext`, `Classical.choice` and `Quot.sound`). Verification trusts the Charon and Aeneas translation, the Lean `4.36.0-rc2` kernel, `rustc` and two `Option` `?` definitions in `proofs/lean/SolmathFields/FunsExternal.lean`.

## Licence

`solmath-fields` is a companion crate in [SolMath](https://github.com/DJBarker87/solmath), licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), with [Plonky3](https://github.com/Plonky3/Plonky3) field parameters and Poseidon2 constants.

## Full benchmark table

Compute units on sBPF v3 in Mollusk 0.17.1 with platform-tools v1.57 (`opt-level = 3`, fat LTO) over dependent chains including loads, stores and loop overhead; Plonky3 0.8.0, [Starkraft](https://github.com/blueshift-gg/starkraft) `stark-field` (`447769e3`) and [sbpf-stark-preview](https://github.com/Impius-Lab/sbpf-zk-bilinear) (`8a8839bb`) run in the same binary. Cells show `off / on` where `overflow-checks` differs by over 0.5%; full traces are in [`bench/RESULTS.md`](bench/RESULTS.md) and [`bench/results.json`](bench/results.json).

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
| BabyBear 64-element `batch_inv` | 1,395 | | | |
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
| KoalaBear 64-element `batch_inv` | 1,395 | | | |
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
| M31 64-element `batch_inv` | 1,079 | | | |
| M31 64-element `batch_inv_in_place` | 1,073 | | | |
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

## Unreleased (0.2.0)

Added degree-5 (`quintic`) and degree-10 (`decic`) extension modules under `baby_bear` and `koala_bear`, re-exported as `BabyBearExt5`, `BabyBearExt10`, `KoalaBearExt5`, and `KoalaBearExt10`.

- Moduli: `BabyBearExt5` uses `BabyBear[X] / (X^5 - 2)` (matching Plonky3 0.8.0 `BinomialExtensionField<BabyBear, 5>`); `KoalaBearExt5` uses `KoalaBear[X] / (X^5 + X^2 - 1)` (matching Plonky3 0.8.0 `QuinticTrinomialExtensionField<KoalaBear>`, because 5 does not divide `p - 1` for KoalaBear); `BabyBearExt10` uses `BabyBearExt5[Y] / (Y^2 - 11)` (11 is the smallest positive quadratic non-residue in `BabyBear`, and remains a non-square in the odd-degree extension `BabyBearExt5`); `KoalaBearExt10` uses `KoalaBearExt5[Y] / (Y^2 - 3)` (3 is the smallest positive quadratic non-residue in `KoalaBear`, and remains a non-square in `KoalaBearExt5`).
- API surface: parity with `quintic` and `decic`, including `add`, `sub`, `neg`, `double`, `mul_base`, `add_base`, `mul`, `mul_add`, `square`, `pow5`, `pow`, `frobenius`, `frobenius2`, `frob_apply`, `inv_f`, `try_inv`, `dot_base`, `base_dot`, `dot_product`, `batch_inv`, `eval_poly`, `from_le_bytes`, `write_le_bytes`, `to_le_bytes`, `ordinary_sample_f`, `gamma_sample_f`, delayed-reduction helpers (`fold_u64`, `red1`, `red_u64`, `mul_raw`, `mul_lazy`, `mul_double`, `Prepared`, `DenseDot`, `ScalarDot`, `pack_base4`, `sum_products2`, `sum_products3`, `sum_products4`, `sum_products3_prepared`), and degree-10 `add_f`, `sub_f`, `mul_f`, `mul_f_add`, `dot_f`, `DenseDotGF`, `ordinary_sample_g`, and `gamma_sample_g`.
- Differential tests (`tests/ext5_ext10.rs`): 100,000 random inputs per operation against Plonky3 0.8.0 for `BabyBearExt5` and `KoalaBearExt5`, against an independent `u128` schoolbook reference for `BabyBearExt10` and `KoalaBearExt10`, and field-axiom checks (inversion, Frobenius order, norm in base field) under both `overflow-checks = false` and `overflow-checks = true`.
- Measured sBPF v3 CU (overflow checks off / on; single figure when both settings agree within 0.5%): `BabyBearExt5` mul 118 (Plonky3 295 / 375), square 61.2 (216 / 242), frobenius 9.62 (85.8), inverse 374 (1,976 / 2,573), 256-term `dot_base` 6,141, 256-term `dot_product` 35,305, 64-element `batch_inv` 27,103, 64-term `eval_poly` 8,646; `BabyBearExt10` mul 507, square 351, inverse 858, 64-term `dot_f` 18,742, 64-term `dot_product` 31,044, 64-element `batch_inv` 57,246; `KoalaBearExt5` mul 128 (Plonky3 324 / 444), square 71.2 (272 / 338), frobenius 65.1 (143 / 156), inverse 605 (2,444 / 3,128), 256-term `dot_base` 6,141, 256-term `dot_product` 35,318, 64-element `batch_inv` 30,217, 64-term `eval_poly` 8,461; `KoalaBearExt10` mul 543, square 380, inverse 1,136, 64-term `dot_f` 20,529, 64-term `dot_product` 32,591, 64-element `batch_inv` 62,917. Maximum measured stack frame across 165 probes is 320 bytes (`kb5_batch_inv`).
- Lean 4 proofs (`BabyBearQuintic.lean`, `BabyBearDecic.lean`, `KoalaBearQuintic.lean`, `KoalaBearDecic.lean`): irreducibility proofs for all four defining polynomials and overflow-free exactness theorems for all 152 new public functions (328/328 total public functions covered by `proofs/coverage.tsv` and `proofs/coverage.sh`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only, no `sorry`, `native_decide`, or `admit`).
