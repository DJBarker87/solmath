# solmath-fields

`solmath-fields` is the fastest small-field arithmetic and Poseidon2 library measured on Solana, about three times cheaper than [Plonky3](https://github.com/Plonky3/Plonky3) 0.6.1, with all 155 public functions machine-proved in Lean 4 against the actual Rust. The crate implements Mersenne-31 with quartic, quintic and decic extensions and width-24 Poseidon2, alongside BabyBear and KoalaBear with quartic extensions and Poseidon2 at widths 16 and 24. All code is `no_std` with `#![forbid(unsafe_code)]`, zero dependencies, no heap and a 392-byte maximum stack frame.

| Operation | solmath-fields | Plonky3 0.6.1 | Starkraft |
|:--|--:|--:|--:|
| BabyBear mul | 2.88 | 13.9 | 2.88 |
| BabyBear add | 3.12 | 6.36 | 5.88 |
| BabyBear sub | 3.88 | 8.02 | 6.00 |
| BabyBear inverse | 95.6 | 970 | 463 |
| BabyBear Ext4 mul | 68.0 | 182 | 71.8 |
| BabyBear Ext4 inverse | 237 | 1,358 | 649 |
| BabyBear 1,000-term inner product (`dot_product`) | 6,699 | 24,139 | 14,019 |
| M31 Poseidon2, width 24 | 11,743 | 35,281 | |
| BabyBear Poseidon2, width 16 | 6,680 | 19,292 | |
| BabyBear Poseidon2, width 24 | 12,179 | 37,605 | |
| KoalaBear Poseidon2, width 16 | 6,859 | 18,950 | |
| KoalaBear Poseidon2, width 24 | 11,441 | 31,747 | |
| BabyBear width-16 depth-20 Merkle path | 134,366 | 386,698 | |

Cells report sBPF v3 compute units with `overflow-checks` off; the `solmath-fields` figures above do not change with `overflow-checks` on, and the [full benchmark table](#full-benchmark-table) covers both settings.

## Quick start

```rust
use solmath_fields::{poseidon2, M31};
let domain = M31::reduce(1);
let left = poseidon2::hash(domain, &[M31::reduce(10), M31::reduce(20)]);
let right = poseidon2::hash(domain, &[M31::reduce(30)]);
let parent = poseidon2::compress(M31::reduce(2), &left, &right);
```

Features `m31`, `baby-bear`, `koala-bear` and `poseidon2` are enabled by default; disable defaults to select individual fields, and pass a distinct `domain` per hash role.

## Why it is fast

Unsigned 64-bit remainder (`mod64`) is a 1-CU instruction on Solana's sBPF rather than a multi-cycle division, so `solmath-fields` keeps residues in `[0, p)` and reduces products directly with `x % p`. LLVM replaces `x % p` with a slower compare, branch and subtract whenever an unreduced sum stays below `2p`, so `BabyBear` and `KoalaBear` offset sums by `p` and differences by `2p` to raise the bound to `3p` and keep `mod64`. Field inversion on `BabyBear` and `KoalaBear` runs a fixed 39-multiplication addition chain with no data-dependent branches, whereas Starkraft's `BabyBear` inverse executes 61 multiplications and 62 branches.

`BabyBear::dot_product` and `KoalaBear::dot_product` accumulate three `u64` products per `mod64` because `3(p - 1)^2 + p < 2^64`, so a 1,000-term inner product drops from 11,028 CU in a plain loop to 6,699 CU. Each Poseidon2 permutation holds the 16 or 24 state lanes in `u64` words across linear mixing without intermediate reductions, and full rounds add each round constant before the S-box `mod64` so one remainder covers both.

## What is proved

[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate `src/` into Lean 4 definitions under `proofs/lean/SolmathFields/`. Across all 155 public functions, Lean theorems prove that the translated Rust never panics or overflows on canonical inputs and equals the field operation or specification, with `X^5 - X - 6` and `Y^2 + 1` proved irreducible. [`proofs/coverage.tsv`](proofs/coverage.tsv) maps every public function to its theorem, and `proofs/coverage.sh` fails on any missing theorem or any `sorry`, `axiom`, `native_decide` or `admit`.

| Module | Public functions | Proved operations | Lean files |
|:--|--:|:--|:--|
| `m31` | 11 | `M31` (`p = 2^31 - 1`) constructors, reduction, arithmetic, inversion and byte codecs | `Field.lean`, `Bytes.lean`, `Inv.lean` |
| `qm31` | 10 | Quartic tower `M31[i][u]` (`i^2 = -1`, `u^2 = 2 + i`) arithmetic, `M31` scaling and byte codecs | `Qm31.lean`, `Bytes.lean` |
| `poseidon2` | 3 | Width-24 `M31` Poseidon2 `permute`, `compress` and sponge `hash` | `Poseidon.lean`, `Sponge.lean` |
| `quintic` | 44 | `M31[X] / (X^5 - X - 6)` irreducibility, arithmetic, `Prepared` multipliers, dot accumulators, Frobenius inversion, circle map, byte codecs and 32-byte samplers | `Quintic.lean` |
| `decic` | 23 | `Quintic[Y] / (Y^2 + 1)` irreducibility, arithmetic, inversion, `DenseDotGF`, byte codecs and 64-byte samplers | `Decic.lean` |
| `baby_bear` | 26 | `BabyBear` (`p = 2^31 - 2^27 + 1`) and `BabyBearExt4` (`X^4 - 11`) arithmetic, inversion, `dot_product`, Montgomery conversion and byte codecs | `BabyBear.lean` |
| `baby_bear::poseidon2` | 6 | Width-16 and width-24 `BabyBear` Poseidon2 `permute`, `compress` and `hash` | `BabyBearPoseidon2.lean` |
| `koala_bear` | 26 | `KoalaBear` (`p = 2^31 - 2^24 + 1`) and `KoalaBearExt4` (`X^4 - 3`) arithmetic, inversion, `dot_product`, Montgomery conversion and byte codecs | `KoalaBear.lean`, `KoalaBearExt.lean` |
| `koala_bear::poseidon2` | 6 | Width-16 and width-24 `KoalaBear` Poseidon2 `permute`, `compress` and `hash` | `KoalaBearPoseidon.lean` |

The commands below rerun the benchmarks with Anza platform-tools v1.57, replay every Lean proof against `backends/lean` of Aeneas `nightly-2026.11.10-0d21a9e` on Lean `4.36.0-rc2`, and verify the coverage manifest.

```sh
bench/run.sh PLATFORM_TOOLS_DIR
proofs/check.sh AENEAS_LEAN_DIR
proofs/coverage.sh
```

## Aspis privacy pool

`solmath-fields` was extracted from [Aspis](https://github.com/DJBarker87/aspisZK), a Circle STARK privacy pool on Solana whose verifier uses `quintic` and `decic` unchanged. The Aspis pool previously ran shift-and-fold width-24 Mersenne-31 Poseidon2 at 29,826 CU; with `solmath_fields::poseidon2`, a deposit drops from 750,392 to 322,281 CU and a checkpoint drops from 266,944 to 142,076 CU on the Aspis test harness, and the change ships in the next Aspis release.

## Compatibility

Moduli, quartic extensions, `R = 2^32` Montgomery conversions and all five Poseidon2 permutations follow Plonky3 0.6.1; KoalaBear uses Plonky3's Poseidon2 constants, not SP1's. `cargo test --release` checks 100,000 random inputs per field and 20,000 random states per Poseidon2 width against Plonky3 0.6.1, plus schoolbook polynomial checks for `Qm31`, `Quintic` and `Decic`.

## Proof foundations

Every theorem in [`proofs/AXIOMS.txt`](proofs/AXIOMS.txt) depends only on Lean's three standard axioms (`propext`, `Classical.choice` and `Quot.sound`). Verification trusts the Charon and Aeneas Rust-to-Lean translation, the Lean `4.36.0-rc2` kernel, the Rust compiler and two small hand-written definitions in `proofs/lean/SolmathFields/FunsExternal.lean` for `?` on `Option`.

## Licence

`solmath-fields` is a companion crate in [SolMath](https://github.com/DJBarker87/solmath), licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE). [Plonky3](https://github.com/Plonky3/Plonky3) defines the field parameters and Poseidon2 round constants, and [Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust source into Lean 4.

## Full benchmark table

Figures are compute units measured on sBPF v3 in Mollusk 0.17.1 with platform-tools v1.57 (`opt-level = 3`, fat LTO), averaged over dependent chains where both operands vary with loads, stores and loop overhead included. Plonky3 0.6.1 and Blueshift's [Starkraft](https://github.com/blueshift-gg/starkraft) `stark-field` (`447769e3`, BabyBear and Ext4) compile into the same binary. Cells show `off / on` where `overflow-checks` settings differ by over 0.5%; full traces are in [`bench/RESULTS.md`](bench/RESULTS.md) and [`bench/results.json`](bench/results.json).

| Operation | solmath-fields | Plonky3 0.6.1 | Starkraft (`447769e3`) |
|:--|--:|--:|--:|
| BabyBear add | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 |
| BabyBear sub | 3.88 | 8.02 | 6 / 7 |
| BabyBear mul | 2.88 | 13.9 | 2.88 / 3 |
| BabyBear inverse | 95.6 | 970 / 1,322 | 463 |
| BabyBear 1,000-term `dot_product` | 6,699 | | |
| BabyBear 1,000-term inner product (`zip` loop) | 11,028 | 24,139 / 27,144 | 14,019 |
| BabyBear Ext4 add | 16.1 | 28.0 / 46.5 | 28.2 / 42.6 |
| BabyBear Ext4 sub | 14.9 | 44.7 | 26.9 / 28.3 |
| BabyBear Ext4 mul | 68.0 | 182 / 244 | 71.8 |
| BabyBear Ext4 square | 38.9 | 144 / 173 | 46.9 / 47.4 |
| BabyBear Ext4 inverse | 237 | 1,358 / 1,848 | 649 / 788 |
| BabyBear Poseidon2, width 16 | 6,680 | 19,292 / 20,960 | |
| BabyBear Poseidon2, width 24 | 12,179 | 37,605 / 41,874 | |
| BabyBear width-16 depth-20 Merkle path | 134,366 | 386,698 / 420,001 | |
| KoalaBear add | 3.12 | 6.2 / 9.2 | |
| KoalaBear sub | 3.88 | 8.18 | |
| KoalaBear mul | 2.88 | 13.9 | |
| KoalaBear inverse | 96.6 | 1,038 / 1,468 | |
| KoalaBear 1,000-term `dot_product` | 6,699 | | |
| KoalaBear 1,000-term inner product (`zip` loop) | 11,028 | 24,173 / 27,178 | |
| KoalaBear Ext4 add | 16.1 | 28.0 / 46.6 | |
| KoalaBear Ext4 sub | 14.9 | 44.7 | |
| KoalaBear Ext4 mul | 68.0 | 182 / 244 | |
| KoalaBear Ext4 square | 38.9 | 144 / 173 | |
| KoalaBear Ext4 inverse | 238 | 1,359 / 1,853 | |
| KoalaBear Poseidon2, width 16 | 6,859 | 18,950 / 21,673 | |
| KoalaBear Poseidon2, width 24 | 11,441 | 31,747 / 35,772 | |
| M31 add | 5.34 | 7.86 | |
| M31 sub | 6.11 | 7.76 / 10.8 | |
| M31 mul | 2.88 | 12.8 | |
| M31 inverse | 93.6 | 1,027 / 1,452 | |
| M31 1,000-term inner product | 11,030 | 26,250 | |
| M31 Poseidon2, width 24 | 11,743 | 35,281 / 37,811 | |
| M31 width-24 depth-20 Merkle path | 235,952 | 706,311 / 756,951 | |
| QM31 add | 20.9 / 20.6 | 33.8 / 37.2 | |
| QM31 sub | 22.7 / 24.2 | | |
| QM31 mul | 80.0 | 314 / 374 | |
| Quintic add | 37.1 / 56.1 | | |
| Quintic sub | 33.2 / 65.6 | | |
| Quintic mul | 163 / 182 | | |
| Quintic square | 111 / 112 | | |
| Quintic inverse | 769 / 782 | | |
| Decic add | 84.4 / 125 | | |
| Decic sub | 67.6 / 145 | | |
| Decic mul | 713 / 753 | | |
| Decic square | 426 / 505 | | |
| Decic inverse | 1,515 / 1,737 | | |
