# solmath-fields

`solmath-fields` implements Mersenne-31 (with quartic, quintic and decic extensions and width-24 Poseidon2) alongside BabyBear and KoalaBear (each with a degree-4 extension and Poseidon2 at widths 16 and 24) for Solana programs. On Solana's sBPF runtime, Poseidon2 and field arithmetic run about three times faster than [Plonky3](https://github.com/Plonky3/Plonky3) 0.6.1 (11,743 compute units against 35,281 for width-24 Mersenne-31 Poseidon2), match Blueshift's [Starkraft](https://github.com/blueshift-gg/starkraft) on BabyBear multiplication, and beat Starkraft on addition, subtraction, inversion, quartic extensions and inner products. Lean 4 theorems on the Rust code translated by [Charon and Aeneas](https://github.com/AeneasVerif/aeneas) verify all 155 public functions against panics, overflow and their exact field or sponge definitions, in a `no_std`, zero-dependency crate with `#![forbid(unsafe_code)]`, no heap allocation and a 392-byte maximum stack frame.

## Compute units

Figures are measured compute units on sBPF v3 in Mollusk 0.17.1 (platform-tools v1.57, `opt-level = 3`, fat LTO), averaged over dependent chains where both operands vary, with loads, stores and loop overhead included. Plonky3 0.6.1 and Starkraft `stark-field` (`447769e3`, BabyBear and Ext4) are compiled into the same binary. Cells show `off / on` where `overflow-checks = false` and `true` differ by more than 0.5%; full tables and traces are in [`bench/RESULTS.md`](bench/RESULTS.md) and [`bench/results.json`](bench/results.json).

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

## Quick start

```rust
use solmath_fields::{poseidon2, M31};
let domain = M31::reduce(1);
let left = poseidon2::hash(domain, &[M31::reduce(10), M31::reduce(20)]);
let right = poseidon2::hash(domain, &[M31::reduce(30)]);
let parent = poseidon2::compress(M31::reduce(2), &left, &right);
```

Features `m31`, `baby-bear`, `koala-bear` and `poseidon2` are all on by default; disable defaults to select individual fields. Pass a distinct `domain` element to `hash` and `compress` for each hash role.

## Why it is fast

On x86 and ARM, 64-bit remainder takes tens of cycles, so field libraries use Montgomery form or shift-and-fold reduction. On Solana's sBPF, unsigned 64-bit remainder (`mod64`) is a single 1-CU instruction. `solmath-fields` keeps base-field elements in `[0, p)` and reduces `u64` products with `x % p`, taking 2.88 CU per multiplication on `M31`, `BabyBear` and `KoalaBear` against 12.8 to 13.9 CU in Plonky3.

In chained `BabyBear` and `KoalaBear` additions, LLVM sees `a + b < 2p` and replaces `x % p` with a comparison, branch and subtraction; adding `p` first raises the bound to `3p`, keeps the 1-CU `mod64`, and cuts addition to 3.12 CU and subtraction to 3.88 CU. `BabyBear::dot_product` and `KoalaBear::dot_product` sum three products per `mod64` because `3(p - 1)^2 + p < 2^64`, cutting a 1,000-term inner product from 11,028 to 6,699 CU, and wrapping arithmetic gives `M31`, `BabyBear` and `KoalaBear` the same cost with `overflow-checks` on or off.

## What is proved

Charon and Aeneas translate every module in `src/` into Lean 4 definitions under `proofs/lean/SolmathFields/`. Across all 155 public functions (`pub fn` and `pub const fn`), theorems in `proofs/lean/` prove that the translated Rust never panics or overflows on canonical inputs and equals the field operation (with `X^5 - X - 6` and `Y^2 + 1` proved irreducible), Poseidon2 permutation or sponge output, byte or Montgomery round trip, slice inner product, or modular sample. [`proofs/coverage.tsv`](proofs/coverage.tsv) maps every public function to its theorem, and `proofs/coverage.sh` fails if any function lacks a theorem or if any proof uses `sorry`, `axiom`, `native_decide` or `admit`.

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

Reproduce the benchmarks (platform-tools v1.57 at `PLATFORM_TOOLS_DIR`), replay every Lean proof (`backends/lean` of Aeneas `nightly-2026.11.10-0d21a9e` under Lean `4.36.0-rc2` at `AENEAS_LEAN_DIR`), and check the 155-function coverage manifest with these scripts.

```sh
bench/run.sh PLATFORM_TOOLS_DIR
proofs/check.sh AENEAS_LEAN_DIR
proofs/coverage.sh
```

## Aspis privacy pool result

`solmath-fields` was extracted from [Aspis](https://github.com/DJBarker87/aspisZK), a Circle STARK privacy pool on Solana whose verifier uses `quintic` and `decic` unchanged. The Aspis pool previously ran width-24 Mersenne-31 Poseidon2 with shift-and-fold reduction at 29,826 CU per permutation and 597,611 CU per depth-20 Merkle path, against 11,743 and 235,952 CU here. With `solmath_fields::poseidon2` in place of the shift-and-fold permutation, an Aspis deposit drops from 750,392 to 322,281 CU and a checkpoint drops from 266,944 to 142,076 CU on the Aspis test harness; the change ships in the next Aspis release.

## Compatibility

Field moduli, quartic extensions (`X^4 - 11` for `BabyBearExt4`, `X^4 - 3` for `KoalaBearExt4`), `R = 2^32` Montgomery conversions (`to_monty`, `from_monty`) and the round counts, internal diagonals and round constants of all five Poseidon2 permutations follow Plonky3 0.6.1. `cargo test --release` checks 100,000 random inputs per field and 20,000 random states per Poseidon2 width against Plonky3 0.6.1, plus schoolbook polynomial checks for `Qm31`, `Quintic` and `Decic`. KoalaBear's Poseidon2 parameters are Plonky3's, not SP1's.

## Proof foundations

Every theorem in [`proofs/AXIOMS.txt`](proofs/AXIOMS.txt) depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The verification trusts the Charon and Aeneas Rust-to-Lean translation, the Lean `4.36.0-rc2` kernel and Rust compiler, and two small hand-written definitions in `proofs/lean/SolmathFields/FunsExternal.lean` that model Rust's `?` operator on `Option` (`Try::branch` and `FromResidual::from_residual`).

## Licence

`solmath-fields` is a companion crate in the [SolMath](https://github.com/DJBarker87/solmath) repository, licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE). [Plonky3](https://github.com/Plonky3/Plonky3) defines the field parameters and Poseidon2 round constants matched here, and [Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust source into Lean 4.
