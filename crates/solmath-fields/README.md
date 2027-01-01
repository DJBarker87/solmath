# solmath-fields

`solmath-fields` implements [Plonky3](https://github.com/Plonky3/Plonky3)-compatible small-field arithmetic and Poseidon2 tuned for Solana, so programs can verify zero-knowledge proofs on-chain. The crate matches Plonky3 0.8.0 exactly at about a quarter of the compute, is the fastest measured on Solana and has all 176 public functions machine-proved in Lean 4 against the actual Rust. The Mersenne-31, BabyBear and KoalaBear fields, extensions and Poseidon2 permutations are `no_std` with `#![forbid(unsafe_code)]`, zero dependencies and no heap.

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

## Why Solana needs its own field code

Plonky3 is built to make proving fast on ordinary processors, where a remainder is many times slower than an addition. Proving libraries store numbers in Montgomery form to avoid remainders and batch arithmetic across vector instructions. Solana charges one compute unit per instruction and has no vector instructions, so a remainder is as cheap as an addition and the Montgomery and vector machinery is overhead. `solmath-fields` keeps Plonky3's exact values and computes directly with plain remainders.

## Why it is fast

On Solana every instruction costs one compute unit, including a 64-bit remainder, so the crate is written to execute as few instructions as possible.

- Multiplication reduces every product directly with a single remainder instruction.
- Addition and subtraction offset the intermediate result so the compiler keeps that single remainder instruction.
- Base-field inversion runs a fixed chain of 37 multiplications with no branches.
- Inner products and polynomial evaluation accumulate four products before each remainder instruction.
- Poseidon2 fuses consecutive round steps so the hash state moves in and out of memory less often.

Instruction profiles, stack frames and per-kernel breakdowns are in [`bench/RESULTS.md`](bench/RESULTS.md).

## Where solmath-fields pays off

`solmath-fields` pays off most in programs that verify proofs from Plonky3-based provers directly on Solana, and anything heavy on Poseidon2. Against Blueshift's [Starkraft](https://github.com/blueshift-gg/starkraft) `stark-field`, `solmath-fields` is level on `BabyBear` multiplication (2.88 CU) and ahead on addition, subtraction, inversion, quartic extension arithmetic and inner products. For hot loops, the slice routines amortise reductions and inversions across inner products, sums, polynomial evaluation and batch inversion, computing a 1,000-term inner product in 4,905 CU.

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

## Unreleased (0.2.0)

Authoritative measured and verified facts for `0.2.0` are in [`bench/out/facts-0.2.0.md`](bench/out/facts-0.2.0.md).

### Breaking migration table

| 0.1.0 name | 0.2.0 name | Notes |
|:--|:--|:--|
| `M31::batch_inv(xs, out)` | `M31::batch_inv_into(xs, out)` | Out-of-place batch inversion; body unchanged |
| `M31::batch_inv_in_place(vals, scratch)` | `M31::batch_inv(vals, scratch)` | In-place batch inversion; matches all other field and extension types |

### Summary of 0.2.0 additions and measured sBPF v3 CU (`overflow-checks` off / on)

- **Batch inversion across all 12 field and extension types (64 elements)**: every base and extension type with batch inversion exposes both in-place `batch_inv(vals, scratch)` and out-of-place `batch_inv_into(xs, out)`. Measured CU (`batch_inv` / `batch_inv_into`, off / on): `M31` 1,073 / 1,079, `BabyBear` 1,394 / 1,644, `BabyBearExt4` 7,352 / 7,409, `BabyBearExt5` 27,103 / 24,722 (on: 24,850), `BabyBearExt10` 57,246 / 55,058, `KoalaBear` 1,394 / 1,644, `KoalaBearExt4` 7,289 / 7,345, `KoalaBearExt5` 30,217 / 28,028 (on: 27,644), `KoalaBearExt10` 62,917 / 59,577, `Goldilocks` 12,274.5 / 11,836, `GoldilocksExt2` 23,922 / 23,720, `GoldilocksExt5` 201,705.5 / 202,652.
- **Fixed-depth Merkle helpers across all 8 Poseidon2 layouts**: `merkle::{leaf, node, root_from_path, verify_path}` under `poseidon2`, `baby_bear::poseidon2::{w16,w24}`, `koala_bear::poseidon2::{w16,w24}`, and `goldilocks::poseidon2::{w8,w12,w16}` (`LEAF_DOMAIN = 1`, `NODE_DOMAIN = 2` on the five layouts with a domain lane; fixed-depth rule documented on `bb/kb w16` and `goldilocks w8`). Depth-20 `verify_path` CU: `M31` w24 172,541, `BabyBear` w16 93,192, `BabyBear` w24 165,339, `KoalaBear` w16 97,172, `KoalaBear` w24 154,459, `Goldilocks` w8 392,525, `Goldilocks` w12 556,020, `Goldilocks` w16 727,524 (unchanged with `overflow-checks = true`).
- **Wide hot-loop operations**: `add_wide`, `sub_wide`, `mul_wide` on `M31`, `BabyBear`, `KoalaBear` (`mul_wide` 2.62 / 2.62 CU on all three fields); `BabyBearExt4Wide` and `KoalaBearExt4Wide` (`[u64; 4]`): `add` 14.12, `sub` 13.00, `mul` 67.50 / 68.50 (BabyBear) and 67.50 / 68.00 (KoalaBear), `square` 37.75, `mul_base` 8.62.
- **Packed negation**: `M31::neg` 6.62 / 6.62 CU (net 2.00); `Qm31::neg` 18.62 / 18.88 CU.
- **BabyBear and KoalaBear degree-5 and degree-10 extensions**: `baby_bear::{quintic,decic}` (`X^5 - 2`, `Y^2 - 11`) and `koala_bear::{quintic,decic}` (`X^5 + X^2 - 1`, `Y^2 - 3`), re-exported as `BabyBearExt5`, `BabyBearExt10`, `KoalaBearExt5`, and `KoalaBearExt10`. Measured CU: `BabyBearExt5` mul 118.5 (Plonky3 295.02 / 375.52), square 61.22 (216.18 / 241.84), frobenius 9.62 (85.75 / 85.97), inverse 373.75 (1,976 / 2,573); `BabyBearExt10` mul 506.88, square 350.71, inverse 858.38; `KoalaBearExt5` mul 128.38 (Plonky3 323.95 / 443.37, `zqash-core` 144.5 / 248.5), square 71.25 (272.24 / 338.17), frobenius 65.12 (142.57 / 155.88), inverse 604.75 (Plonky3 2,444.5 / 3,127.5); `KoalaBearExt10` mul 543.25, square 380.12, inverse 1,136.25.
- **Goldilocks field, extensions, and Poseidon2** (feature `goldilocks`, enabled by default): `Goldilocks` (`p = 2^64 - 2^32 + 1`), `GoldilocksExt2` (`X^2 - 7`), `GoldilocksExt5` (`X^5 - 3`), and `goldilocks::poseidon2::{w8,w12,w16}`, matching Plonky3 0.8.0. Measured CU: `Goldilocks` add 6.68 (Plonky3 15.50 / 13.63), sub 4.24 (7.12), mul 41.29 (64.88 / 69.45), square 33.41 (63.56 / 68.50), inverse 2,566.62 (1,632.12 / 3,017.62); `GoldilocksExt2` mul 171.16 (331.81 / 354.82), square 132.88 (275.83 / 289.42), inverse 2,758.25 (1,957.25 / 3,373.75); `GoldilocksExt5` mul 969.28 (1,909.73 / 1,960.71), square 645.33 (1,186.44 / 1,225.32), inverse 5,563.75 (7,024.5 / 8,525); Poseidon2 permutations w8 19,606.12 (33,767.88 / 36,256.75), w12 27,767.62 (48,147.88 / 51,480.62), w16 36,336 (63,225.12 / 67,752.62).
- **Standings and stack**: across 138 overlapping operations against 10 comparators (Plonky3 0.8.0 and 9 Solana implementations/baselines), `solmath-fields` including wide forms is 125 ahead / 10 tied / 3 behind with `overflow-checks = false` (`m31.neg`, `gl.inv`, `gl2.inv` vs Plonky3) and 128 ahead / 10 tied / 0 behind with `overflow-checks = true`. Maximum stack frame across 334 probes is 728 bytes (`goldilocksext5_batch_inv`).
- **Lean 4 proofs and tests**: 459/459 public functions covered in `proofs/coverage.tsv` (483 theorem references, 21 Lean proof files, 1,905 theorems/lemmas, 2,328 total declarations, 8 irreducibility theorems, 522 `#print axioms` checks in `proofs/AXIOMS.txt` using standard axioms only); 94 crate tests (41 integration + 53 doctests) pass in both overflow-check settings, plus 6 comparator differential tests in `bench/runner`.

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
