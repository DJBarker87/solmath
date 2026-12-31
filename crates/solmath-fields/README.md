# solmath-fields

Mersenne-31, BabyBear and KoalaBear field arithmetic and Poseidon2 for Solana programs. A companion to [SolMath](https://github.com/DJBarker87/solmath). `no_std`, no dependencies, no `unsafe`, no allocation.

On sBPF every ordinary instruction costs one compute unit, including `mod64`. Reducing a product with `x % P` costs 1 CU. The shift-and-fold reduction used on normal CPUs costs about ten. The BabyBear, KoalaBear and M31 code uses `wrapping_*` arithmetic, so `overflow-checks` on or off gives the same compute units for it.

## Compute units

sBPF v3, Mollusk 0.17.1, platform-tools v1.57, `opt-level = 3`, fat LTO, `overflow-checks = false`. Reproduce with `bench/run.sh`. Baselines: Plonky3 0.6.1, Blueshift Starkraft `stark-field` at revision `447769e3bcf8faa72374bd6f17f6032a1df48454`, risc0-core 3.0.2, each compiled into the same program.

| Operation | solmath-fields | Plonky3 | Starkraft | risc0-core |
|:--|--:|--:|--:|--:|
| BabyBear add | 5.4 | 6.4 | 5.9 | |
| BabyBear multiply | 2.9 | 14.0 | 2.9 | 11.6 |
| BabyBear inverse | 95.8 | 969.4 | 462.8 | |
| BabyBear Ext4 multiply | 69.6 | 180.9 | 70.1 | 328.3 |
| BabyBear Ext4 square | 38.8 | 142.3 | 46.1 | |
| BabyBear Ext4 inverse | 238.6 | 1,353.4 | 648.0 | |
| BabyBear Poseidon2, width 16 | 6,681 | 19,353 | | |
| BabyBear Poseidon2, width 24 | 12,180 | 37,692 | | |
| KoalaBear add | 5.3 | 6.2 | | |
| KoalaBear multiply | 2.9 | 14.0 | | |
| KoalaBear inverse | 96.8 | 1,037.4 | | |
| KoalaBear Ext4 multiply | 69.6 | 180.7 | | |
| KoalaBear Ext4 square | 38.8 | 142.2 | | |
| KoalaBear Ext4 inverse | 238.1 | 1,353.9 | | |
| KoalaBear Poseidon2, width 16 | 6,860 | 18,131 | | |
| KoalaBear Poseidon2, width 24 | 11,442 | 32,678 | | |
| M31 multiply | 2.9 | 12.7 | | |
| M31 Poseidon2, width 24 | 11,744 | 35,733 | | |
| QM31 multiply | 72.1 | | | |
| Quintic multiply | 157.6 | | | |
| Decic multiply | 690.4 | | | |

Field figures are averages over a dependent chain in which both operands change, including loads, stores and loop overhead. Starkraft has BabyBear and its quartic extension only.

With `overflow-checks = true` every solmath-fields figure above is unchanged except QM31 (68.2), Quintic (196.0) and Decic (731.7). The Plonky3 figures rise (BabyBear add 9.4, Ext4 multiply 257.3, inverse 1,321.8, Poseidon2 width 16 20,823 and width 24 41,578; KoalaBear Poseidon2 width 16 20,729 and width 24 36,555); Starkraft's Ext4 multiply is 70.4, square 46.4 and inverse 787.0.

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

- `M31`: the base field. A value is always canonical; `new` and `from_le_bytes` reject anything else.
- `Qm31`: the degree-4 tower with `i^2 = -1`, `u^2 = 2 + i`, the parameters Stwo uses.
- `Quintic`: `M31[X] / (X^5 - X - 6)`, about 155 bits, with prepared multipliers, dot products and inversion.
- `Decic`: `Quintic[Y] / (Y^2 + 1)`, about 310 bits.
- `poseidon2`: width 24, matching Plonky3's `default_mersenne31_poseidon2_24`.
- `BabyBear`: `p = 2^31 - 2^27 + 1`, canonical form, reduced with `x % p`. `BabyBearExt4` is `F[X] / (X^4 - 11)`. `baby_bear::poseidon2::{w16, w24}` match Plonky3's `default_babybear_poseidon2_16` and `_24` (S-box `x^7`, 8 full rounds, 13 and 21 partial rounds).
- `KoalaBear`: `p = 2^31 - 2^24 + 1`, canonical form. `KoalaBearExt4` is `F[X] / (X^4 - 3)`. `koala_bear::poseidon2::{w16, w24}` match Plonky3's `default_koalabear_poseidon2_16` and `_24` (S-box `x^3`, 8 full rounds, 20 and 23 partial rounds).

BabyBear and KoalaBear values are stored canonically, not in Montgomery form. `to_monty` and `from_monty` convert to and from Plonky3's internal Montgomery representation (`R = 2^32`); `from_monty` rejects values at or above `p`.

The BabyBear and KoalaBear Poseidon2 constants and round counts are Plonky3's. They differ from SP1's Poseidon2 (sp1-primitives 6.10.0 uses KoalaBear at width 16 with 30 rounds and different constants), so the output does not match SP1.

`Quintic` has public limbs and expects each to be below `2^31 - 1`. Use its `from_limbs` or `from_le_bytes` on untrusted data.

## What is proved

`proofs/lean` holds a Lean 4 translation of this crate's Rust, made by Charon and Aeneas from one run over every module, and proofs about it. Each theorem below is about the translated Rust function: it returns without panicking on the stated inputs (canonical field elements), never overflows, and its result is the stated value in `ZMod p`.

| Function | Theorem | File |
|:--|:--|:--|
| `M31::{reduce, add, sub, neg, mul}` | `reduce_correct`, `add_correct`, `sub_correct`, `neg_correct`, `mul_correct` | `Field.lean` |
| `M31::{square, new, get, ZERO, ONE}` | `m31_square_correct`, `m31_new_correct`, `m31_get_correct`, `m31_zero_val`, `m31_one_val` | `Bytes.lean` |
| `M31::try_inv`, `quintic::m31_inv` | `try_inv_correct`, `m31_inv_pow` | `Inv.lean` |
| `M31::{from_le_bytes, to_le_bytes}` | `m31_from_le_bytes_correct`, `m31_to_le_bytes_correct`, `m31_bytes_roundtrip` | `Bytes.lean` |
| `Qm31::mul` | `qm31_mul_correct` (`Field.lean`), `qm31_mul_field` | `Qm31.lean` |
| `Qm31::{add, sub, neg, mul_m31}` | `qm31_add_correct`, `qm31_sub_correct`, `qm31_neg_correct`, `qm31_mul_m31_correct` | `Qm31.lean` |
| `Qm31::{new, coords, from_m31, ZERO, ONE}` | `qm31_new_correct`, `qm31_coords_correct`, `qm31_from_m31_correct`, `qm31_zero_correct`, `qm31_one_correct` | `Qm31.lean` |
| `Qm31::{from_le_bytes, to_le_bytes}` | `qm31_from_le_bytes_correct`, `qm31_to_le_bytes_correct`, `qm31_bytes_roundtrip` | `Bytes.lean` |
| `poseidon2::permute` (M31, width 24) | `permute_correct` | `Poseidon.lean` |
| `poseidon2::{compress, hash}` (M31, width 24) | `compress_correct`, `hash_correct` | `Sponge.lean` |
| `BabyBear::new`, `get` | `new_eq`, `get_eq` | `BabyBear.lean` |
| `BabyBear::reduce` (any `u64`) | `reduce_correct` | `BabyBear.lean` |
| `BabyBear::{add, sub, neg, mul, square}` | `add_correct`, `sub_correct`, `neg_correct`, `mul_correct`, `square_correct` | `BabyBear.lean` |
| `BabyBear::try_inv` | `try_inv_correct`: `None` exactly for zero, otherwise `r * a = 1` | `BabyBear.lean` |
| `BabyBear::{to_monty, from_monty}` | `to_monty_correct`, `from_monty_correct`, `monty_roundtrip` | `BabyBear.lean` |
| `BabyBear::{to_le_bytes, from_le_bytes}` | `to_le_bytes_eq`, `from_le_bytes_eq` (rejects values `>= p`), `bytes_roundtrip` | `BabyBear.lean` |
| `BabyBearExt4::{new, from_base, coords}` | `ext_new_eq`, `ext_from_base_eq`, `ext_coords_eq` | `BabyBear.lean` |
| `BabyBearExt4::{add, sub, neg, mul_base}` | `ext_add_correct`, `ext_sub_correct`, `ext_neg_correct`, `ext_mul_base_correct` | `BabyBear.lean` |
| `BabyBearExt4::{mul, square}` | `ext_mul_correct`, `ext_square_correct`: multiplication modulo `X^4 - 11` | `BabyBear.lean` |
| `BabyBearExt4::try_inv` | `ext_try_inv_correct`: `None` exactly for zero, otherwise the product with the input is one | `BabyBear.lean` |
| `BabyBearExt4::{to_le_bytes, from_le_bytes}` | `ext_to_le_bytes_eq`, `ext_from_le_bytes_eq` | `BabyBear.lean` |
| `baby_bear::poseidon2::w16::{permute, compress, hash}` | `W16.permute_correct`, `W16.compress_correct`, `W16.hash_correct` | `BabyBearPoseidon2.lean` |
| `baby_bear::poseidon2::w24::{permute, compress, hash}` | `W24.permute_correct`, `W24.compress_correct`, `W24.hash_correct` | `BabyBearPoseidon2.lean` |

`ext_try_inv_correct` uses that `11` and `-11` are not squares modulo `p` (`W_nonsq`, `negW_nonsq`, proved from quadratic reciprocity), so the norm to `F` vanishes only at zero (`norm_zero`). The Poseidon2 specification (`permutation`, and `hashState` for the sponge) is written over `ZMod p` without reference to the Rust; it reads the round constants and the internal diagonal from the crate's tables, and the test suite checks those against Plonky3. `BabyBearPoseidon2.lean` is generated by `proofs/poseidon2/gen.py` from one template for every width.

The theorems use Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no others. `SolmathFields/FunsExternal.lean` defines, by hand, the two core-library functions behind `?` on `Option` (used by `quintic.rs` and `decic.rs`); they are definitions, not axioms. The proofs trust Charon, Aeneas and the Rust compiler.

`proofs/translate.sh` regenerates the translation and `proofs/check.sh` checks the proofs.

## Testing

`cargo test --release` compares M31, BabyBear and KoalaBear, their quartic extensions (including inverses and Montgomery conversion) and every Poseidon2 instance with Plonky3 0.6.1, and QM31, Quintic and Decic with schoolbook polynomial arithmetic, with boundary values over-represented: 100,000 random cases per field test and 20,000 random states per Poseidon2 instance.

The crate has not had an external audit.

## Origin

Extracted from [Aspis](https://github.com/DJBarker87/aspisZK), whose on-chain verifier uses `quintic.rs` and `decic.rs` unchanged. Licensed under MIT or Apache-2.0.
