# solmath-fields

Mersenne-31 field arithmetic and Poseidon2 for Solana programs. A companion to [SolMath](https://github.com/DJBarker87/solmath). `no_std`, no dependencies, no `unsafe`, no allocation.

On sBPF every ordinary instruction costs one compute unit, including `mod64`. Reducing a product with `x % P` costs 1 CU. The shift-and-fold reduction used on normal CPUs costs about ten.

## Compute units

sBPF v3, Mollusk 0.17.1, platform-tools v1.57, `opt-level = 3`, fat LTO. Reproduce with `bench/run.sh`.

| Operation | solmath-fields | Plonky3 0.6.1 on sBPF |
|:--|--:|--:|
| M31 multiply | 2.9 | 12.7 |
| Poseidon2, width 24 | 11,744 | 35,743 |
| QM31 multiply | 72 | |
| Quintic multiply | 156 | |
| Decic multiply | 690 | |

Field figures are averages over a dependent chain, including loads, stores and loop overhead. With `overflow-checks = true`, which SolMath recommends, M31, QM31 and Poseidon2 cost the same to within 6%; the quintic rises to 195 and the decic to 731.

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

`Quintic` has public limbs and expects each to be below `2^31 - 1`. Use its `from_limbs` or `from_le_bytes` on untrusted data.

## Proofs

`proofs/lean` holds a Lean 4 translation of this crate's Rust, made by Charon and Aeneas, and proofs about it:

| Theorem | Statement |
|:--|:--|
| `permute_correct` | `poseidon2::permute` returns on every state, never overflows, gives canonical output, and equals Poseidon2 as defined over `ZMod (2^31 - 1)` |
| `reduce_correct`, `add_correct`, `sub_correct`, `neg_correct`, `mul_correct` | each `M31` operation is the field operation |
| `qm31_mul_correct` | `Qm31::mul` is multiplication in the tower and never overflows |

They use Lean's three standard axioms and no others. The specification reads its round constants from the crate's tables; the test suite checks those against Plonky3. The proofs trust Charon, Aeneas and the Rust compiler. `Quintic` and `Decic` are tested but not covered here.

### What is proved

| Function | Theorem (file) |
|:--|:--|
| `M31::reduce`, `add`, `sub`, `neg`, `mul` | `reduce_correct`, `add_correct`, `sub_correct`, `neg_correct`, `mul_correct` (Field.lean) |
| `M31::square` | `m31_square_correct` (Bytes.lean) |
| `M31::new` | `m31_new_correct` (Bytes.lean) |
| `M31::get` | `m31_get_correct` (Bytes.lean) |
| `M31::ZERO`, `M31::ONE` | `m31_zero_val`, `m31_one_val` (Bytes.lean) |
| `M31::try_inv` | `try_inv_correct` (Inv.lean) |
| `M31::from_le_bytes` | `m31_from_le_bytes_correct` (Bytes.lean) |
| `M31::to_le_bytes` | `m31_to_le_bytes_correct`, `m31_bytes_roundtrip` (Bytes.lean) |
| `quintic::m31_inv` | `m31_inv_pow` (Inv.lean) |
| `Qm31::mul` | `qm31_mul_correct` (Field.lean), `qm31_mul_field` (Qm31.lean) |
| `Qm31::add`, `sub`, `neg`, `mul_m31` | `qm31_add_correct`, `qm31_sub_correct`, `qm31_neg_correct`, `qm31_mul_m31_correct` (Qm31.lean) |
| `Qm31::new`, `coords`, `from_m31` | `qm31_new_correct`, `qm31_coords_correct`, `qm31_from_m31_correct` (Qm31.lean) |
| `Qm31::ZERO`, `Qm31::ONE` | `qm31_zero_correct`, `qm31_one_correct` (Qm31.lean) |
| `Qm31::from_le_bytes` | `qm31_from_le_bytes_correct` (Bytes.lean) |
| `Qm31::to_le_bytes` | `qm31_to_le_bytes_correct`, `qm31_bytes_roundtrip` (Bytes.lean) |
| `poseidon2::permute` | `permute_correct` (Poseidon.lean) |
| `poseidon2::compress` | `compress_correct` (Sponge.lean) |
| `poseidon2::hash` | `hash_correct` (Sponge.lean) |

`proofs/translate.sh` regenerates the translation and `proofs/check.sh` checks the proofs.

## Testing

`cargo test --release` compares the base field and Poseidon2 with Plonky3, and the extension fields with schoolbook polynomial arithmetic, with boundary values over-represented.

The crate has not had an external audit.

## Origin

Extracted from [Aspis](https://github.com/DJBarker87/aspisZK), whose on-chain verifier uses `quintic.rs` and `decic.rs` unchanged. Licensed under MIT or Apache-2.0.
