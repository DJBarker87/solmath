# solmath-fields

Mersenne-31, BabyBear and KoalaBear field arithmetic and Poseidon2 for Solana programs. Companion crate to [SolMath](https://github.com/DJBarker87/solmath). `no_std`, no runtime dependencies, `#![forbid(unsafe_code)]`, no allocation.

On sBPF every ordinary instruction costs 1 compute unit, including `mod64`. Reducing a product with `x % P` costs 1 CU; shift-and-fold reduction costs about 10 CU. `BabyBear`, `KoalaBear` and `M31` arithmetic uses `wrapping_*` operations so `overflow-checks = false` and `overflow-checks = true` give the same CU counts on those types.

## Compute units

Measured on sBPF v3 with Mollusk 0.17.1, platform-tools v1.57, `opt-level = 3`, fat LTO. Reproduce with `bench/run.sh`; full machine-readable results are in `bench/results.json` and `bench/RESULTS.md`. Baselines compiled into the same program: Plonky3 0.6.1, Blueshift Starkraft `stark-field` at revision `447769e3bcf8faa72374bd6f17f6032a1df48454`, and `risc0-core` 3.0.2. Where `overflow-checks = false` and `overflow-checks = true` differ by more than 0.5%, cells show `off / on`; otherwise one number is shown.

| Operation | solmath-fields | Plonky3 0.6.1 | Starkraft | risc0-core 3.0.2 |
|:--|--:|--:|--:|--:|
| BabyBear add | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 | 6.36 |
| BabyBear sub | 3.88 | 8.02 | 6 / 7 | |
| BabyBear mul | 2.88 | 13.9 | 2.88 / 3 | 11.3 / 16.4 |
| BabyBear inverse | 95.6 | 970 / 1,322 | 463 | 933 / 1,238 |
| BabyBear 1,000-term inner product | 6,699 (`dot_product`) / 11,028 (loop) | 24,139 / 27,144 | 14,019 | |
| BabyBear Ext4 add | 16.1 | 28.0 / 46.5 | 28.2 / 42.6 | 23.7 / 27.8 |
| BabyBear Ext4 sub | 14.9 | 44.7 | 26.9 / 28.3 | |
| BabyBear Ext4 mul | 68.0 | 182 / 244 | 71.8 | 332 / 403 |
| BabyBear Ext4 square | 38.9 | 144 / 173 | 46.9 / 47.4 | |
| BabyBear Ext4 inverse | 237 | 1,358 / 1,848 | 649 / 788 | 1,326 / 1,712 |
| BabyBear Poseidon2, width 16 | 6,680 | 19,292 / 20,960 | | |
| BabyBear Poseidon2, width 24 | 12,179 | 37,605 / 41,874 | | |
| KoalaBear add | 3.12 | 6.2 / 9.2 | | |
| KoalaBear sub | 3.88 | 8.18 | | |
| KoalaBear mul | 2.88 | 13.9 | | |
| KoalaBear inverse | 96.6 | 1,038 / 1,468 | | |
| KoalaBear 1,000-term inner product | 6,699 (`dot_product`) / 11,028 (loop) | 24,173 / 27,178 | | |
| KoalaBear Ext4 add | 16.1 | 28.0 / 46.6 | | |
| KoalaBear Ext4 sub | 14.9 | 44.7 | | |
| KoalaBear Ext4 mul | 68.0 | 182 / 244 | | |
| KoalaBear Ext4 square | 38.9 | 144 / 173 | | |
| KoalaBear Ext4 inverse | 238 | 1,359 / 1,853 | | |
| KoalaBear Poseidon2, width 16 | 6,859 | 18,950 / 21,673 | | |
| KoalaBear Poseidon2, width 24 | 11,441 | 31,747 / 35,772 | | |
| M31 add | 5.34 | 7.86 | | |
| M31 sub | 6.11 | 7.76 / 10.8 | | |
| M31 mul | 2.88 | 12.8 | | |
| M31 inverse | 93.6 | 1,027 / 1,452 | | |
| M31 1,000-term inner product | 11,030 | 26,250 | | |
| M31 Poseidon2, width 24 | 11,743 | 35,281 / 37,811 | | |
| QM31 add | 20.9 / 20.6 | 33.8 / 37.2 | | |
| QM31 sub | 22.7 / 24.2 | | | |
| QM31 mul | 80.0 | 314 / 374 | | |
| Quintic add | 37.1 / 56.1 | | | |
| Quintic sub | 33.2 / 65.6 | | | |
| Quintic mul | 163 / 182 | | | |
| Quintic square | 111 / 112 | | | |
| Quintic inverse | 769 / 782 | | | |
| Decic add | 84.4 / 125 | | | |
| Decic sub | 67.6 / 145 | | | |
| Decic mul | 713 / 753 | | | |
| Decic square | 426 / 505 | | | |
| Decic inverse | 1,515 / 1,737 | | | |

Field figures are averages over a dependent chain in which both operands change, including loads, stores and loop overhead. Starkraft implements BabyBear and its quartic extension only.

## Use

```rust
use solmath_fields::{poseidon2, M31};

let domain = M31::reduce(1);
let left = poseidon2::hash(domain, &[M31::reduce(10), M31::reduce(20)]);
let right = poseidon2::hash(domain, &[M31::reduce(30)]);
let parent = poseidon2::compress(M31::reduce(2), &left, &right);
```

Give each use of `hash` and `compress` its own domain value.

## Contents

- `M31`: prime field `p = 2^31 - 1`. Values are canonical; `new` and `from_le_bytes` reject values `>= p`.
- `Qm31`: degree-4 tower over `M31` with `i^2 = -1`, `u^2 = 2 + i`.
- `Quintic`: `M31[X] / (X^5 - X - 6)` (~155 bits), with prepared multipliers, dot-product accumulators, inversion, byte codecs and deterministic 32-byte samplers. Limbs are public and must be `< 2^31 - 1`; use `from_limbs` or `from_le_bytes` on untrusted data.
- `Decic`: `Quintic[Y] / (Y^2 + 1)` (~310 bits), with `DenseDotGF`, inversion, byte codecs and 64-byte samplers.
- `poseidon2`: width-24 M31 Poseidon2 matching Plonky3 0.6.1 `default_mersenne31_poseidon2_24`.
- `BabyBear`: `p = 2^31 - 2^27 + 1` in canonical form, `BabyBearExt4 = F[X] / (X^4 - 11)`, `dot_product`, Montgomery conversion (`to_monty`, `from_monty` for `R = 2^32`), and `baby_bear::poseidon2::{w16, w24}` matching Plonky3 0.6.1.
- `KoalaBear`: `p = 2^31 - 2^24 + 1` in canonical form, `KoalaBearExt4 = F[X] / (X^4 - 3)`, `dot_product`, Montgomery conversion (`to_monty`, `from_monty` for `R = 2^32`), and `koala_bear::poseidon2::{w16, w24}` matching Plonky3 0.6.1.

## What is proved

`proofs/lean` holds a Lean 4 translation of every module in `src/` generated by Charon and Aeneas (`proofs/translate.sh`) and proofs about the translated Rust functions. Every public function (`155/155` `pub fn` and `pub const fn` items) is mapped in `proofs/coverage.tsv` and checked by `proofs/coverage.sh` (invoked from `proofs/check.sh`). Each theorem establishes that the translated Rust function returns without panicking or overflowing on its stated inputs and produces the specified mathematical value. All `#print axioms` output is recorded in `proofs/AXIOMS.txt`; every theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Module | Functions | Theorems | File |
|:--|:--|:--|:--|
| `m31` | `M31::{reduce, add, sub, neg, mul}` | `reduce_correct`, `add_correct`, `sub_correct`, `neg_correct`, `mul_correct` | `Field.lean` |
| `m31` | `M31::{new, get, square, from_le_bytes, to_le_bytes, ZERO, ONE}` | `m31_new_correct`, `m31_get_correct`, `m31_square_correct`, `m31_from_le_bytes_correct`, `m31_to_le_bytes_correct`, `m31_bytes_roundtrip`, `m31_zero_val`, `m31_one_val` | `Bytes.lean` |
| `m31` | `M31::try_inv` | `try_inv_correct` (uses primality `prime_p` and `m31_inv_pow`) | `Inv.lean` |
| `qm31` | `Qm31::{new, coords, from_m31, add, sub, neg, mul, mul_m31, ZERO, ONE}` | `qm31_new_correct`, `qm31_coords_correct`, `qm31_from_m31_correct`, `qm31_add_correct`, `qm31_sub_correct`, `qm31_neg_correct`, `qm31_mul_field`, `qm31_mul_m31_correct`, `qm31_zero_correct`, `qm31_one_correct` (`qm31_mul_correct` in `Field.lean`) | `Qm31.lean` |
| `qm31` | `Qm31::{from_le_bytes, to_le_bytes}` | `qm31_from_le_bytes_correct`, `qm31_to_le_bytes_correct`, `qm31_bytes_roundtrip` | `Bytes.lean` |
| `poseidon2` | `permute` (M31, width 24) | `permute_correct` | `Poseidon.lean` |
| `poseidon2` | `compress`, `hash` (M31, width 24) | `compress_correct`, `hash_correct` | `Sponge.lean` |
| `quintic` | Field tower `F5 = M31[X] / (X^5 - X - 6)` | `quintic_irreducible`, `card_f5` | `Quintic.lean` |
| `quintic` | `fold_m31`, `red1`, `red_u64` | `fold_m31_correct`, `red1_correct`, `red_u64_correct` | `Quintic.lean` |
| `quintic` | `Quintic::{ZERO, ONE, X, from_m31, from_limbs, to_limbs}` | `quintic_zero_correct`, `quintic_one_correct`, `quintic_x_correct`, `quintic_from_m31_correct`, `quintic_from_limbs_correct`, `quintic_to_limbs_correct` | `Quintic.lean` |
| `quintic` | `Quintic::{add, sub, neg, double, add_m31, mul_m31, mul_raw, mul, mul_add, square, pow5, pow}` | `quintic_add_correct`, `quintic_sub_correct`, `quintic_neg_correct`, `quintic_double_correct`, `quintic_add_m31_correct`, `quintic_mul_m31_correct`, `quintic_mul_raw_correct`, `quintic_mul_correct`, `quintic_mul_add_correct`, `quintic_square_correct`, `quintic_pow5_correct`, `quintic_pow_correct` | `Quintic.lean` |
| `quintic` | `Prepared::{new, mul, mul_add}`, `pack_base4`, `DenseDot::{new, push, finish}`, `ScalarDot::{new, push, finish}`, `m31_dot`, `sum_products{2,3,4}`, `sum_products3_prepared` | `prepared_new_correct`, `prepared_mul_correct`, `prepared_mul_add_correct`, `pack_base4_correct`, `dense_dot_{new,push,finish}_correct`, `scalar_dot_{new,push,finish}_correct`, `m31_dot_correct`, `sum_products{2,3,4}_correct`, `sum_products3_prepared_correct` | `Quintic.lean` |
| `quintic` | `m31_inv`, `frob_apply`, `inv_f`, `Quintic::try_inv`, `double_x_f`, `circle_point_from_param_f` | `m31_inv_correct`, `frob1_correct`, `frob2_correct`, `inv_f_correct`, `quintic_try_inv_correct`, `double_x_f_correct`, `circle_point_from_param_f_correct` | `Quintic.lean` |
| `quintic` | `Quintic::{from_le_bytes, to_le_bytes, write_le_bytes}`, `ordinary_sample_f`, `gamma_sample_f` | `quintic_from_le_bytes_correct`, `quintic_to_le_bytes_correct`, `quintic_write_le_bytes_correct`, `quintic_bytes_roundtrip`, `ordinary_sample_f_correct`, `gamma_sample_f_correct` | `Quintic.lean` |
| `decic` | Field tower `G10 = F5[Y] / (Y^2 + 1)` | `decic_irreducible`, `card_g10` | `Decic.lean` |
| `decic` | `Decic::{ZERO, ONE, Y, new, from_f, from_m31, add, add_f, sub, sub_f, neg, double, mul_m31, mul_f, mul_f_add, mul, mul_add, square, try_inv}` | `decic_{zero,one,y,new,from_f,from_m31,add,add_f,sub,sub_f,neg,double,mul_m31,mul_f,mul_f_add,mul,mul_add,square,try_inv}_correct` | `Decic.lean` |
| `decic` | `DenseDotGF::{new, push, finish}`, `Decic::{from_le_bytes, to_le_bytes}`, `ordinary_sample_g`, `gamma_sample_g` | `dense_dot_gf_{new,push,finish}_correct`, `decic_from_le_bytes_correct`, `decic_to_le_bytes_correct`, `decic_bytes_roundtrip`, `ordinary_sample_g_correct`, `gamma_sample_g_correct` | `Decic.lean` |
| `baby_bear` | `BabyBear::{new, get, reduce, add, sub, neg, mul, square, dot_product, try_inv, to_monty, from_monty, from_le_bytes, to_le_bytes}` | `new_eq`, `get_eq`, `reduce_correct`, `add_correct`, `sub_correct`, `neg_correct`, `mul_correct`, `square_correct`, `dot_product_correct`, `try_inv_correct`, `to_monty_correct`, `from_monty_correct`, `monty_roundtrip`, `from_le_bytes_eq`, `to_le_bytes_eq`, `bytes_roundtrip` | `BabyBear.lean` |
| `baby_bear` | `BabyBearExt4::{new, coords, from_base, add, sub, neg, mul, square, mul_base, try_inv, from_le_bytes, to_le_bytes}` | `ext_new_eq`, `ext_coords_eq`, `ext_from_base_eq`, `ext_add_correct`, `ext_sub_correct`, `ext_neg_correct`, `ext_mul_correct`, `ext_square_correct`, `ext_mul_base_correct`, `ext_try_inv_correct`, `ext_from_le_bytes_eq`, `ext_to_le_bytes_eq`, `ext_bytes_roundtrip` | `BabyBear.lean` |
| `baby_bear::poseidon2` | `w16::{permute, compress, hash}`, `w24::{permute, compress, hash}` | `W16.{permute,compress,hash}_correct`, `W24.{permute,compress,hash}_correct` | `BabyBearPoseidon2.lean` |
| `koala_bear` | `KoalaBear::{new, get, reduce, add, sub, neg, mul, square, dot_product, try_inv, to_monty, from_monty, from_le_bytes, to_le_bytes}` | `new_correct`, `get_correct`, `reduce_correct`, `add_correct`, `sub_correct`, `neg_correct`, `mul_correct`, `square_correct`, `dot_product_correct`, `try_inv_correct`, `to_monty_correct`, `from_monty_correct`, `monty_roundtrip`, `from_le_bytes_correct`, `to_le_bytes_correct`, `bytes_roundtrip` | `KoalaBear.lean` |
| `koala_bear` | `KoalaBearExt4::{new, coords, from_base, add, sub, neg, mul, square, mul_base, try_inv, from_le_bytes, to_le_bytes}` | `new_correct`, `coords_correct`, `from_base_correct`, `add_correct`, `sub_correct`, `neg_correct`, `mul_correct`, `square_correct`, `mul_base_correct`, `try_inv_correct`, `from_le_bytes_correct`, `bytes_roundtrip` | `KoalaBearExt.lean` |
| `koala_bear::poseidon2` | `w16::{permute, compress, hash}`, `w24::{permute, compress, hash}` | `W16.{permute,compress,hash}_correct`, `W24.{permute,compress,hash}_correct` | `KoalaBearPoseidon.lean` |

`BabyBear::dot_product` and `KoalaBear::dot_product` accept slices of any length without panicking or overflowing and compute the field inner product over the first `min(a.len(), b.len())` elements, ignoring any trailing elements of the longer slice. `ordinary_sample_f` reduces a 32-byte little-endian integer modulo `p^5`; `gamma_sample_f` reduces modulo `p^5 - 1` and adds `1` (hence nonzero); `ordinary_sample_g` and `gamma_sample_g` apply those to `(block0, block1)` for `(lo, hi)`. No distributional claim is proved in Lean.

## Trusted

- The Charon/Aeneas Rust-to-Lean translation (`aeneas` commit `0d21a9e`), the Lean `4.36.0-rc2` kernel, and the Rust compiler.
- The two hand-written definitions in `proofs/lean/SolmathFields/FunsExternal.lean` implementing `?` on `Option` (`core::ops::try_trait::Try::branch` and `core::ops::try_trait::FromResidual::from_residual`, used by `quintic.rs` and `decic.rs`); these are definitions, not axioms.
- The Poseidon2 round constants and internal diagonals are the tables in the crate source, tested against Plonky3 0.6.1 by `tests/differential.rs`. KoalaBear's Poseidon2 constants and round counts are Plonky3's, not SP1's (sp1-primitives 6.10.0 uses width 16 with 30 rounds and different constants).

## Testing

`cargo test --release` compares M31, BabyBear, KoalaBear, their quartic extensions (including inverses, `dot_product`, and Montgomery conversion) and every Poseidon2 instance against Plonky3 0.6.1, and QM31, Quintic and Decic against schoolbook polynomial arithmetic (100,000 random cases per field test, 20,000 random states per Poseidon2 instance).

The crate has not had an external audit.

## Origin

Extracted from [Aspis](https://github.com/DJBarker87/aspisZK), whose on-chain verifier uses `quintic.rs` and `decic.rs` unchanged. Licensed under MIT or Apache-2.0.
