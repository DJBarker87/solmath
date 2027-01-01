# solmath-fields 0.2.0 comparator benchmark report

All compute-unit (CU) figures below are **measured** in `mollusk-svm` 0.17.1 on `sbpfv3-solana-solana` (Anza platform-tools v1.57, `rustc 1.95.0-dev` `ae660768`, `opt-level = 3`, fat LTO, `codegen-units = 1`, `panic = "abort"`) from a single run of `bench/run.sh`. Each cell is `overflow-checks = false / overflow-checks = true`. `solmath-fields` `src/` and `proofs/` are unchanged from published `0.1.0` (`a32d0b9`).

## Movement relative to published 0.1.0 (`a32d0b9`)

- All 106 `solmath-fields` rows (both overflow-check settings): **0.00 CU change**.
- All Starkraft (15), `sbpf-stark-preview` (7), `risc0-core` (6), Aspis Pool (3), and reference-kernel (4) rows: **0.00 CU change**.
- 14 Plonky3 0.8.0 rows (`p2.bbw24.*` and `p2.kbw16.*`) moved downward by 2.6%–4.4% in both settings (`p2.bbw24.perm` 37,605 / 41,874 -> 36,607 / 40,316; `p2.kbw16.perm` 18,950 / 21,673 -> 18,115 / 20,750) due to LLVM code-layout and inlining shifts after adding the two Plonky3 width-32 Poseidon2 kernels to `bench_program.so`.

## Comparator inventory, revisions, licences and scope notes

| comparator | repository | revision | licence | integration | scope / representation notes |
|:--|:--|:--|:--|:--|:--|
| Plonky3 0.8.0 | crates.io (`p3-*`) | `=0.8.0` | MIT OR Apache-2.0 | crates.io dependency in `bench/` | Montgomery `[0, p)` for BabyBear/KoalaBear; bitwise M31; includes width-32 Poseidon2 (`default_koalabear_poseidon2_32`, `default_babybear_poseidon2_32`) |
| Starkraft `stark-field` | `github.com/blueshift-gg/starkraft` | `447769e3bcf8faa72374bd6f17f6032a1df48454` | MIT | git dependency in `bench/program` | Canonical BabyBear and `X^4 - 11` |
| `sbpf-stark-preview` | `github.com/Impius-Lab/sbpf-zk-bilinear` | `8a8839bb91c61b7afa2a813e6a27468b867ce688` | MIT OR Apache-2.0 | git dependency in `bench/` | Canonical `m31_reduce64`, `Qm31`, `BabyBear4` |
| `risc0-core` 3.0.2 | crates.io | `=3.0.2` | Apache-2.0 | crates.io dependency in `bench/program` | Montgomery BabyBear and `X^4 - 11` |
| Aspis Pool (vendored) | Aspis `main` | `0313798f83b01c4b0bf468e8a402b617ec88c245` | MIT OR Apache-2.0 | vendored in `bench/program/src/aspis_pool_w24.rs` | M31 width-24 Poseidon2 |
| `ed25519-pokos` | `github.com/solana-program/ed25519-pokos-program` | `7dfab6fd35a6d69329cfbbc234346fb974274001` | Apache-2.0 (`LICENSE` present) | git dependency (`solana-ed25519-pokos-verifier`) in `bench/` | `verifier/src/raw.rs` exports `Ext = [u64; 4]` (`add`, `sub`, `mul`, `mul_base`) over `F_p[X]/(X^4 - 3)`; `raw_air.rs` exports `RawExt([u32; 4])` (`Add`, `Sub`, `Neg`, `Mul`). No standalone base-field ops, dedicated `square`, `inverse` (delegates to Plonky3 `0.9.0-rc.2`), or standalone dot routine |
| `aten-constraints` | `github.com/kaylum54/aten` | `a9401253150da7bccd3df85391e709e55ee5ed75` | Apache-2.0 (`LICENSE` + `NOTICE` present) | git dependency (`aten-constraints`) in `bench/` | Exports canonical `QM31([u32; 4])` (`Add`, `Sub`, `Neg`, `Mul`, `inverse`; no dedicated `square`, measured as `x * x`). Base M31 helpers (`add`, `sub`, `neg`, `mul`, `inverse`) in `crates/aten-constraints/src/field.rs` are module-private (`fn`, not `pub`) and `mod field` is private, so they cannot be called externally without modifying upstream code |
| `zqash-core` | `github.com/Zqashxyz/zqash` | `ad3ab6f2f71e1062d3efe91244be647eeeed9cbd` | MIT (`LICENSE` present) | git dependency (`zqash-core`, `features = ["bench-sets"]`) in `bench/` | Canonical `u64` KoalaBear (`mul`, `inv`; no standalone base `add`/`sub`), `E5` (`X^5 + X^2 - 1`), `E8` (`X^8 - 3`), width-16 Poseidon2 `permute` (same Plonky3 constants as `solmath-fields`) and Davies–Meyer `compress` |
| `audren-stark-core` | `github.com/audren-xyz/audren` | `9192e4a0a5a5117593654e7ddfefcceb3f618810` | Apache-2.0 (`LICENSE` present) | git dependency (`audren-stark-core`, `default-features = false`) in `bench/` | Canonical `Kb(u32)` and `Kb4([Kb; 4])` (`u^4 - 3`) using pure-`u64` Barrett reduction, Solinas-split dot products (`dot_kb_base`, `dot_kb4_base`, `dot_kb4_kb4` for `n <= 128`), width-32 KoalaBear Poseidon2 (`poseidon2_permute_untweaked` matching Plonky3 0.8.0) |
| `zk9-withdraw-arith` | `github.com/cryptoghost1ng/zk9-solana-pq-reference` | `848c8bee50fada04f5ac68be93565cf81c4356a3` | Apache-2.0 (`LICENSE` + `NOTICE` present) | `work/solana-beta-withdraw-v1/crates/arithmetic/src/field.rs` copied unmodified under `bench/third_party/zk9/` with `LICENSE` and `NOTICE` | Upstream arithmetic crate depends on untracked `generated/seed.bin` via `include_bytes!`; vendored `field.rs` unmodified with minimal `Error` enum wrapper. Implements canonical BabyBear `F(u32)` (`+`, `-`, `-x`, `*`, `inverse`, `from_montgomery`/`montgomery`; no dedicated `square`) and degree-8 `Ext([F; 8])` (`X^8 - 11`) |
| `murkl` | `github.com/exidz/murkl` | `e13c5f97a57b0ddf28829ea50ff7cd5264c469f8` | **missing `LICENSE` file** | **skipped; nothing copied or depended on** | `programs/stark-verifier` is an Anchor `0.30` program in a separate workspace (`programs/Cargo.toml`); neither `programs/stark-verifier/Cargo.toml` nor `programs/Cargo.toml` has a `license` field, and no `LICENSE` file exists anywhere in the repository (only root `Cargo.toml` and `README.md` contain the bare string `MIT` without a licence text or copyright notice) |

## Plonky3 0.8.0 width-32 Poseidon2

Plonky3 `0.8.0` defines width-32 Poseidon2 for both KoalaBear and BabyBear (and neither for M31):

- **KoalaBear width 32** (`p3_koala_bear::default_koalabear_poseidon2_32()`): `R_F = 8` (4 initial + 4 final full rounds), `R_P = 31` partial rounds, S-box degree `alpha = 3`, internal diagonal `V` of 32 small / inverse-power-of-2 entries. Measured in our harness: **51,818 / 56,999 CU** (`p2.kbw32.perm`). `audren-stark-core::poseidon2::poseidon2_permute_untweaked` implements the exact same permutation (verified on 20,000 random states against Plonky3 0.8.0) and measures **29,341 / 52,592 CU**.
- **BabyBear width 32** (`p3_baby_bear::default_babybear_poseidon2_32()`): `R_F = 8` (4 initial + 4 final full rounds), `R_P = 30` partial rounds, S-box degree `alpha = 7`. Measured in our harness: **60,038 / 65,051 CU** (`p2.bbw32.perm`).

## Field-by-field comparison tables

All cells are measured CU (`overflow-checks = false / overflow-checks = true`).

### M31 and QM31 (`p = 2^31 - 1`)

| key | operation | solmath-fields | Plonky3 0.8.0 | sbpf-stark-preview (8a8839bb) | aten-constraints (a9401253) |
|:--|:--|--:|--:|--:|--:|
| `m31.add` | M31 add | 3.12 / 3.12 | 7.86 / 7.86 |  |  |
| `m31.sub` | M31 sub | 3.88 / 3.88 | 7.76 / 10.8 |  |  |
| `m31.neg` | M31 neg incl. black_box | 7.62 / 7.62 | 5.62 / 8.62 |  |  |
| `m31.mul` | M31 mul | 2.88 / 2.88 | 12.8 / 12.8 |  |  |
| `m31.square` | M31 square | 2.88 / 2.88 | 13.1 / 13.1 |  |  |
| `m31.reduce` | M31 reduce(u64) incl. one xor | 2.88 / 2.88 |  | 11.2 / 12.2 |  |
| `m31.inv` | M31 inverse | 89.6 / 89.6 | 1,027 / 1,452 |  |  |
| `m31.bytes` | M31 to/from_le_bytes round trip | 5.62 / 5.62 |  |  |  |
| `m31.u32` | M31 get/new round trip | 5.62 / 5.62 | 18.6 / 18.6 |  |  |
| `ip.m31` | M31 1,000-term inner product | 11,030 / 11,030 | 26,250 / 26,250 |  |  |
| `dot.m31` | M31 dot_product, 1,000 terms | 4,905 / 4,905 |  |  |  |
| `m31.sum` | M31 sum, 1,000 terms | 2,281 / 2,281 |  |  |  |
| `m31.eval_poly` | M31 eval_poly, 1,000 terms | 4,788 / 4,788 |  |  |  |
| `m31.batch_inv` | M31 batch_inv, 64 elements | 1,079 / 1,079 |  |  |  |
| `m31.batch_inv_in_place` | M31 batch_inv_in_place, 64 elements | 1,073 / 1,073 |  |  |  |
| `qm31.add` | QM31 add | 16.1 / 16.1 | 33.8 / 37.2 | 55.0 / 54.5 | 29.1 / 41.9 |
| `qm31.sub` | QM31 sub | 14.9 / 15.0 | 44.7 / 52.9 |  | 26.2 / 51.0 |
| `qm31.neg` | QM31 neg incl. black_box | 22.6 / 23.1 |  |  | 27.0 / 38.5 |
| `qm31.mul` | QM31 mul | 79.4 / 78.9 | 314 / 378 | 605 / 605 | 281 / 379 |
| `qm31.mul_karatsuba9` | QM31 mul (mul_karatsuba9) |  |  | 461 / 461 |  |
| `qm31.square` | QM31 square | 44.0 / 44.0 | 241 / 273 |  | 244 / 347 |
| `qm31.mul_base` | QM31 mul by M31 | 9.62 / 9.62 |  |  |  |
| `qm31.inv` | QM31 inverse | 190 / 190 | 1,386 / 1,856 |  | 1,294 / 1,376 |
| `qm31.bytes` | QM31 to/from_le_bytes round trip | 139 / 140 |  |  |  |

### BabyBear, BabyBear Ext4, and BabyBear Ext8 (`p = 2^31 - 2^27 + 1`)

| key | operation | solmath-fields | Plonky3 0.8.0 | Starkraft stark-field | sbpf-stark-preview (8a8839bb) | risc0-core 3.0.2 | zk9-withdraw-arith (848c8bee) |
|:--|:--|--:|--:|--:|--:|--:|--:|
| `bb.add` | BabyBear add | 3.12 / 3.12 | 6.36 / 9.36 | 5.88 / 6.88 |  | 6.36 / 6.36 | 5.88 / 5.88 |
| `bb.sub` | BabyBear sub | 3.88 / 3.88 | 8.02 / 8.02 | 6 / 7 |  |  | 5.88 / 5.88 |
| `bb.neg` | BabyBear neg incl. black_box | 7.62 / 7.62 | 8.75 / 8.75 | 8.75 / 8.75 |  |  | 8.75 / 9.5 |
| `bb.mul` | BabyBear mul | 2.88 / 2.88 | 13.9 / 13.9 | 2.88 / 3 |  | 11.3 / 16.4 | 2.88 / 2.88 |
| `bb.square` | BabyBear square | 2.88 / 2.88 | 13.8 / 13.8 | 2.88 / 2.88 |  |  |  |
| `bb.reduce` | BabyBear reduce(u64) incl. one xor | 2.88 / 2.88 |  |  |  |  |  |
| `bb.inv` | BabyBear inverse | 88.6 / 88.6 | 970 / 1,322 | 463 / 463 |  | 933 / 1,238 | 529 / 529 |
| `bb.bytes` | BabyBear to/from_le_bytes round trip | 5.62 / 5.62 |  |  |  |  |  |
| `bb.u32` | BabyBear get/new round trip | 5.62 / 5.62 | 16.6 / 16.6 | 5.62 / 5.62 |  |  | 5.62 / 5.62 |
| `bb.monty` | BabyBear to/from_monty round trip | 11.8 / 11.8 |  | 12.0 / 12.0 |  |  | 20.8 / 20.8 |
| `ip.bb` | BabyBear 1,000-term inner product | 11,030 / 11,030 | 24,139 / 27,144 | 14,019 / 14,019 |  |  |  |
| `dot.bb` | BabyBear dot_product, 1,000 terms | 4,905 / 4,905 |  |  |  |  |  |
| `bb.batch_inv` | BabyBear batch_inv, 64 elements | 1,395 / 1,395 |  |  |  |  |  |
| `bb.eval_poly` | BabyBear eval_poly, 1,000 terms | 4,787 / 4,787 |  |  |  |  |  |
| `bb4.add` | BabyBear Ext4 add | 16.0 / 16.0 | 28.0 / 46.5 | 28.2 / 42.6 | 24.1 / 24.1 | 23.7 / 27.8 |  |
| `bb4.sub` | BabyBear Ext4 sub | 15.0 / 15.0 | 44.7 / 44.8 | 26.9 / 28.3 |  |  |  |
| `bb4.mul` | BabyBear Ext4 mul | 68.5 / 68.5 | 182 / 244 | 71.8 / 71.5 | 983 / 983 | 332 / 403 |  |
| `bb4.mul_schoolbook` | BabyBear Ext4 mul (mul_schoolbook) |  |  |  | 1,563 / 1,568 |  |  |
| `bb4.square` | BabyBear Ext4 square | 38.8 / 38.8 | 144 / 173 | 46.9 / 47.4 |  |  |  |
| `bb4.mul_base` | BabyBear Ext4 mul by base | 9.62 / 9.62 |  |  |  |  |  |
| `bb4.inv` | BabyBear Ext4 inverse | 171 / 171 | 1,358 / 1,848 | 649 / 788 |  | 1,326 / 1,712 |  |
| `bb4.bytes` | BabyBear Ext4 to/from_le_bytes round trip | 23.0 / 23.0 |  | 122 / 122 |  |  |  |
| `bb4.dot_base` | BabyBear Ext4 dot_base, 256 terms | 4,860 / 4,860 |  |  |  |  |  |
| `bb4.dot_product` | BabyBear Ext4 dot_product, 256 terms | 21,981 / 21,981 |  |  |  |  |  |
| `bb4.batch_inv` | BabyBear Ext4 batch_inv, 64 elements | 7,352 / 7,352 |  |  |  |  |  |
| `bb4.eval_poly` | BabyBear Ext4 eval_poly, 64 terms | 4,536 / 4,536 |  |  |  |  |  |
| `bb8.add` | BabyBear Ext8 add |  |  |  |  |  | 76.9 / 118 |
| `bb8.sub` | BabyBear Ext8 sub |  |  |  |  |  | 79.0 / 105 |
| `bb8.neg` | BabyBear Ext8 neg incl. black_box |  |  |  |  |  | 58.9 / 92.6 |
| `bb8.mul` | BabyBear Ext8 mul |  |  |  |  |  | 1,302 / 1,366 |
| `bb8.mul_base` | BabyBear Ext8 mul by base |  |  |  |  |  | 19.1 / 18.9 |
| `bb8.inv` | BabyBear Ext8 inverse |  |  |  |  |  | 3,390 / 3,484 |
| `bb8.bytes` | BabyBear Ext8 encode/decode round trip |  |  |  |  |  | 42.6 / 42.6 |

### KoalaBear, KoalaBear Ext4, Ext5, and Ext8 (`p = 2^31 - 2^24 + 1`)

| key | operation | solmath-fields | Plonky3 0.8.0 | ed25519-pokos (7dfab6fd) | zqash-core (ad3ab6f2) | audren-stark-core (9192e4a0) |
|:--|:--|--:|--:|--:|--:|--:|
| `kb.add` | KoalaBear add | 3.12 / 3.12 | 6.2 / 9.2 |  |  | 4.89 / 4.89 |
| `kb.sub` | KoalaBear sub | 3.88 / 3.88 | 8.18 / 8.18 |  |  | 5.87 / 5.87 |
| `kb.neg` | KoalaBear neg incl. black_box | 7.62 / 7.62 | 8.75 / 8.75 |  |  | 8.75 / 8.75 |
| `kb.mul` | KoalaBear mul | 2.88 / 2.88 | 13.9 / 13.9 |  | 2.62 / 2.62 | 10.9 / 10.9 |
| `kb.square` | KoalaBear square | 2.88 / 2.88 | 13.8 / 13.8 |  |  | 11.1 / 11.1 |
| `kb.reduce` | KoalaBear reduce(u64) incl. one xor | 2.88 / 2.88 |  |  |  | 2.88 / 2.88 |
| `kb.inv` | KoalaBear inverse | 88.6 / 88.6 | 1,038 / 1,468 |  | 371 / 311 | 385 / 385 |
| `kb.bytes` | KoalaBear to/from_le_bytes round trip | 5.62 / 5.62 |  |  |  |  |
| `kb.u32` | KoalaBear get/new round trip | 5.62 / 5.62 | 16.6 / 16.6 |  |  | 5.62 / 5.62 |
| `kb.monty` | KoalaBear to/from_monty round trip | 11.8 / 11.8 |  |  |  |  |
| `ip.kb` | KoalaBear 1,000-term inner product | 11,030 / 11,030 | 24,173 / 27,178 |  |  |  |
| `dot.kb` | KoalaBear dot_product, 1,000 terms | 4,905 / 4,905 |  |  |  | 5,772 / 5,772 |
| `kb.batch_inv` | KoalaBear batch_inv, 64 elements | 1,395 / 1,395 |  |  |  |  |
| `kb.eval_poly` | KoalaBear eval_poly, 1,000 terms | 4,787 / 4,787 |  |  |  |  |
| `kb4.add` | KoalaBear Ext4 add | 16.0 / 16.0 | 28.0 / 46.6 | 18.0 / 37.0 |  | 27.0 / 27.0 |
| `kb4.sub` | KoalaBear Ext4 sub | 15.0 / 15.0 | 44.7 / 44.8 | 17.1 / 14.9 |  | 26.5 / 26.5 |
| `kb4.neg` | KoalaBear Ext4 neg incl. black_box |  |  |  |  | 30.8 / 30.8 |
| `kb4.mul` | KoalaBear Ext4 mul | 68.5 / 68.5 | 182 / 244 | 67.5 / 79.8 |  | 145 / 145 |
| `kb4.square` | KoalaBear Ext4 square | 38.8 / 38.8 | 144 / 173 |  |  | 103 / 103 |
| `kb4.mul_base` | KoalaBear Ext4 mul by base | 9.62 / 9.62 |  | 8.88 / 8.62 |  | 42.6 / 42.6 |
| `kb4.inv` | KoalaBear Ext4 inverse | 170 / 170 | 1,359 / 1,853 |  |  | 754 / 754 |
| `kb4.bytes` | KoalaBear Ext4 to/from_le_bytes round trip | 23.0 / 23.0 |  |  |  |  |
| `kb4.rawext_add` | KoalaBear Ext4 add (RawExt [u32; 4]) |  |  | 28.5 / 47.8 |  |  |
| `kb4.rawext_sub` | KoalaBear Ext4 sub (RawExt [u32; 4]) |  |  | 28.3 / 45.2 |  |  |
| `kb4.rawext_neg` | KoalaBear Ext4 neg incl. black_box (RawExt) |  |  | 27.1 / 33.6 |  |  |
| `kb4.rawext_mul` | KoalaBear Ext4 mul (RawExt [u32; 4]) |  |  | 70.2 / 77.2 |  |  |
| `kb4.dot_base` | KoalaBear Ext4 dot_base, 256 terms | 4,860 / 4,860 |  |  |  | 7,952 / 8,084 |
| `kb4.dot_product` | KoalaBear Ext4 dot_product, 256 terms | 21,981 / 21,981 |  |  |  |  |
| `kb4.dot_product_128` | KoalaBear Ext4 dot_kb4_kb4, 128 terms |  |  |  |  | 15,113 / 15,113 |
| `kb4.batch_inv` | KoalaBear Ext4 batch_inv, 64 elements | 7,289 / 7,289 |  |  |  |  |
| `kb4.eval_poly` | KoalaBear Ext4 eval_poly, 64 terms | 4,536 / 4,536 |  |  |  |  |
| `kb5.add` | KoalaBear Ext5 add |  |  |  | 34.5 / 34.5 |  |
| `kb5.sub` | KoalaBear Ext5 sub |  |  |  | 39.5 / 47.5 |  |
| `kb5.mul` | KoalaBear Ext5 mul |  |  |  | 144 / 248 |  |
| `kb5.mul_base` | KoalaBear Ext5 mul by base |  |  |  | 11.9 / 11.9 |  |
| `kb5.inv` | KoalaBear Ext5 inverse |  |  |  | 4,955 / 27,109 |  |
| `kb5.dot_base` | KoalaBear Ext5 dot, 256 terms |  |  |  | 7,853 / 13,423 |  |
| `kb5.eval_poly` | KoalaBear Ext5 horner_base, 64 terms |  |  |  | 1,612 / 20,942 |  |
| `kb8.add` | KoalaBear Ext8 add |  |  |  | 53.0 / 53.0 |  |
| `kb8.sub` | KoalaBear Ext8 sub |  |  |  | 62.0 / 83.2 |  |
| `kb8.mul` | KoalaBear Ext8 mul |  |  |  | 968 / 4,985 |  |
| `kb8.mul_base` | KoalaBear Ext8 mul by base |  |  |  | 19.0 / 19.0 |  |
| `kb8.inv` | KoalaBear Ext8 inverse |  |  |  | 18,470 / 96,667 |  |
| `kb8.dot_base` | KoalaBear Ext8 dot, 256 terms |  |  |  | 13,847 / 21,133 |  |
| `kb8.eval_poly` | KoalaBear Ext8 horner_base, 64 terms |  |  |  | 3,178 / 33,320 |  |

Note on `kb4.dot_product_128`: `audren_stark_core::field::dot_kb4_kb4` asserts `n <= 128` and measures 15,113 / 15,113 CU for 128 terms (118.07 CU/term). `solmath-fields` `KoalaBearExt4::dot_product` measures 21,981 / 21,981 CU for 256 terms (85.86 CU/term).

### Poseidon2 (M31, BabyBear, KoalaBear; widths 16, 24, 32)

| key | operation | solmath-fields | Plonky3 0.8.0 | Aspis Pool (vendored) | zqash-core (ad3ab6f2) | audren-stark-core (9192e4a0) |
|:--|:--|--:|--:|--:|--:|--:|
| `p2.m31w24.perm` | M31 width 24 Poseidon2 permutation | 8,575 / 8,575 | 35,281 / 37,811 | 29,826 / 33,184 |  |  |
| `p2.m31w24.hash8` | M31 width 24 hash of 8 elements | 8,749 / 8,749 | 35,333 / 37,863 |  |  |  |
| `p2.m31w24.hash16` | M31 width 24 hash of 16 elements | 17,454 / 17,454 | 70,674 / 75,734 |  |  |  |
| `p2.m31w24.hash64` | M31 width 24 hash of 64 elements | 43,977 / 43,977 | 176,690 / 189,340 |  |  |  |
| `p2.m31w24.compress` | M31 width 24 2-to-1 compress | 8,614 / 8,614 | 35,379 / 37,909 | 29,876 / 33,234 |  |  |
| `p2.m31w24.merkle20` | M31 width 24 depth-20 Merkle path | 172,592 / 172,634 | 707,592 / 758,232 | 597,611 / 664,771 |  |  |
| `p2.m31w24.pair32` | M31 width 24 hash of two 32-byte values | 17,692 / 17,692 | 71,153 / 76,213 |  |  |  |
| `p2.bbw16.perm` | BabyBear width 16 Poseidon2 permutation | 4,624 / 4,624 | 19,292 / 20,960 |  |  |  |
| `p2.bbw16.compress` | BabyBear width 16 2-to-1 compress | 4,654 / 4,654 | 19,346 / 21,011 |  |  |  |
| `p2.bbw16.merkle20` | BabyBear width 16 depth-20 Merkle path | 93,246 / 93,287 | 386,698 / 420,001 |  |  |  |
| `p2.bbw24.perm` | BabyBear width 24 Poseidon2 permutation | 8,224 / 8,224 | 36,607 / 40,316 |  |  |  |
| `p2.bbw24.compress` | BabyBear width 24 2-to-1 compress | 8,259 / 8,259 | 36,692 / 40,398 |  |  |  |
| `p2.bbw24.merkle20` | BabyBear width 24 depth-20 Merkle path | 165,363 / 165,395 | 734,321 / 808,514 |  |  |  |
| `p2.bbw32.perm` | BabyBear width 32 Poseidon2 permutation |  | 60,038 / 65,051 |  |  |  |
| `p2.kbw16.perm` | KoalaBear width 16 Poseidon2 permutation | 4,823 / 4,823 | 18,115 / 20,750 |  | 6,854 / 10,756 |  |
| `p2.kbw16.compress` | KoalaBear width 16 2-to-1 compress | 4,853 / 4,853 | 18,172 / 20,809 |  |  |  |
| `p2.kbw16.compress_dm` | KoalaBear width 16 Davies-Meyer compress |  |  |  | 6,935 / 10,884 |  |
| `p2.kbw16.merkle20` | KoalaBear width 16 depth-20 Merkle path | 97,253 / 97,268 | 363,410 / 416,065 |  |  |  |
| `p2.kbw24.perm` | KoalaBear width 24 Poseidon2 permutation | 7,680 / 7,680 | 31,747 / 35,772 |  |  |  |
| `p2.kbw24.compress` | KoalaBear width 24 2-to-1 compress | 7,715 / 7,715 | 31,844 / 35,876 |  |  |  |
| `p2.kbw24.merkle20` | KoalaBear width 24 depth-20 Merkle path | 154,486 / 154,505 | 637,492 / 718,157 |  |  |  |
| `p2.kbw32.perm` | KoalaBear width 32 Poseidon2 permutation (untweaked) |  | 51,818 / 56,999 |  |  | 29,341 / 52,592 |
| `p2.kbw32.perm_tweaked` | KoalaBear width 32 Poseidon2 permutation (tweaked) |  |  |  |  | 29,318 / 52,568 |

## Outcome summary across overlapping operations

There are **82** benchmark keys where both `solmath-fields` and at least one comparator have a measured row.

### 1. Operations where `solmath-fields` is strictly fastest

- **`overflow-checks = false` (73 of 82)**: `bb.add`, `bb.inv`, `bb.monty`, `bb.neg`, `bb.sub`, `bb4.add`, `bb4.bytes`, `bb4.inv`, `bb4.mul`, `bb4.square`, `bb4.sub`, `dot.kb`, `ip.bb`, `ip.kb`, `ip.m31`, `kb.add`, `kb.inv`, `kb.neg`, `kb.square`, `kb.sub`, `kb4.add`, `kb4.dot_base`, `kb4.inv`, `kb4.square`, `kb4.sub`, `m31.add`, `m31.inv`, `m31.mul`, `m31.reduce`, `m31.square`, `m31.sub`, `m31.u32`, `p2.bbw16.compress`, `p2.bbw16.hash16`, `p2.bbw16.hash64`, `p2.bbw16.hash8`, `p2.bbw16.merkle20`, `p2.bbw16.pair32`, `p2.bbw16.perm`, `p2.bbw24.compress`, `p2.bbw24.hash16`, `p2.bbw24.hash64`, `p2.bbw24.hash8`, `p2.bbw24.merkle20`, `p2.bbw24.pair32`, `p2.bbw24.perm`, `p2.kbw16.compress`, `p2.kbw16.hash16`, `p2.kbw16.hash64`, `p2.kbw16.hash8`, `p2.kbw16.merkle20`, `p2.kbw16.pair32`, `p2.kbw16.perm`, `p2.kbw24.compress`, `p2.kbw24.hash16`, `p2.kbw24.hash64`, `p2.kbw24.hash8`, `p2.kbw24.merkle20`, `p2.kbw24.pair32`, `p2.kbw24.perm`, `p2.m31w24.compress`, `p2.m31w24.hash16`, `p2.m31w24.hash64`, `p2.m31w24.hash8`, `p2.m31w24.merkle20`, `p2.m31w24.pair32`, `p2.m31w24.perm`, `qm31.add`, `qm31.inv`, `qm31.mul`, `qm31.neg`, `qm31.square`, `qm31.sub`.
- **`overflow-checks = true` (74 of 82)**: `bb.add`, `bb.inv`, `bb.monty`, `bb.neg`, `bb.sub`, `bb4.add`, `bb4.bytes`, `bb4.inv`, `bb4.mul`, `bb4.square`, `bb4.sub`, `dot.kb`, `ip.bb`, `ip.kb`, `ip.m31`, `kb.add`, `kb.inv`, `kb.neg`, `kb.square`, `kb.sub`, `kb4.add`, `kb4.dot_base`, `kb4.inv`, `kb4.mul`, `kb4.square`, `m31.add`, `m31.inv`, `m31.mul`, `m31.neg`, `m31.reduce`, `m31.square`, `m31.sub`, `m31.u32`, `p2.bbw16.compress`, `p2.bbw16.hash16`, `p2.bbw16.hash64`, `p2.bbw16.hash8`, `p2.bbw16.merkle20`, `p2.bbw16.pair32`, `p2.bbw16.perm`, `p2.bbw24.compress`, `p2.bbw24.hash16`, `p2.bbw24.hash64`, `p2.bbw24.hash8`, `p2.bbw24.merkle20`, `p2.bbw24.pair32`, `p2.bbw24.perm`, `p2.kbw16.compress`, `p2.kbw16.hash16`, `p2.kbw16.hash64`, `p2.kbw16.hash8`, `p2.kbw16.merkle20`, `p2.kbw16.pair32`, `p2.kbw16.perm`, `p2.kbw24.compress`, `p2.kbw24.hash16`, `p2.kbw24.hash64`, `p2.kbw24.hash8`, `p2.kbw24.merkle20`, `p2.kbw24.pair32`, `p2.kbw24.perm`, `p2.m31w24.compress`, `p2.m31w24.hash16`, `p2.m31w24.hash64`, `p2.m31w24.hash8`, `p2.m31w24.merkle20`, `p2.m31w24.pair32`, `p2.m31w24.perm`, `qm31.add`, `qm31.inv`, `qm31.mul`, `qm31.neg`, `qm31.square`, `qm31.sub`.
  (Relative to checks-off, `solmath-fields` additionally becomes strictly fastest on `m31.neg` and `kb4.mul`, while `ed25519-pokos` `raw::sub` moves ahead of `kb4.sub` by 0.12 CU.)

### 2. Operations where `solmath-fields` ties

| key | setting | `solmath-fields` CU | tied with | same or different technique |
|:--|:--|--:|:--|:--|
| `bb.mul` | off / on | 2.88 / 2.88 | `zk9-withdraw-arith` (both), `Starkraft` (off only; Starkraft is 3.00 on) | Same technique: single `mul64` + `mod64` (`(a as u64 * b as u64) % P`), identical profile (`mul 1.00, mod 1.00, alu 0.62, mov 0.12, branch 0.12`) |
| `bb.square` | off / on | 2.88 / 2.88 | `Starkraft` (both) | Same technique: single `mul64` + `mod64` |
| `bb.u32` | off / on | 5.62 / 5.62 | `Starkraft` (both), `zk9-withdraw-arith` (both) | Same technique: `x < P` check around `black_box` |
| `kb.reduce` | off / on | 2.88 / 2.88 | `audren-stark-core` (`Kb::from_u64`, both) | Same technique: `v % KB_P_U64`, identical profile (`alu 1.62, mod 1.00, mov 0.12, branch 0.12`) |
| `kb.u32` | off / on | 5.62 / 5.62 | `audren-stark-core` (`Kb::from_canonical`, both) | Same technique: `v < KB_P` check around `black_box` |

None of the five ties uses a different technique.

### 3. Operations where a comparator is faster (disassembly reasons and adoptable techniques)

- **`kb.mul` (`zqash-core`: 2.62 / 2.62 CU vs `solmath-fields`: 2.88 / 2.88 CU; faster by 0.26 CU in both settings)**
  - **Disassembly reason**: Both loops execute 8×(`mul64` + `mod64 0x7f000001`) plus 5 loop-control instructions (21 instructions = 2.625 CU/op). Because `solmath-fields::KoalaBear` stores `u32`, LLVM emits `lsh64 r7, 0x20; rsh64 r7, 0x20` (+2 instructions per 8-op loop header = +0.25 CU/op) to zero-extend the loop-carried `u32` back to `u64`, whereas `zqash-core::field::mul` keeps elements in `u64` across iterations.
  - **Technique (2 lines)**: Expose a `u64`-backed wide/unpacked KoalaBear (and BabyBear/M31) accumulator type for hot loops so LLVM keeps canonical `< P` values in 64-bit registers without re-emitting `lsh64; rsh64` zero-extensions at loop headers. Convert back to packed `u32` only at memory boundaries.

- **`kb4.mul` (`ed25519-pokos` `raw::mul`: 67.50 / 79.75 CU vs `solmath-fields`: 68.50 / 68.50 CU; faster by 1.00 CU with overflow checks off only; slower by 11.25 CU with overflow checks on)**
  - **Disassembly reason**: Both execute the same 7-reduction schoolbook formula with 19 `mul64` and 7 `mod64 0x7f000001` per operation. `solmath-fields` stores `[u32; 4]`, causing LLVM to emit 8 `lsh64; rsh64` pairs at the loop header (+16 ALU instructions / 8 ops = +2.00 ALU/op, measured `alu 14.38` vs `12.38`), whereas `raw::Ext = [u64; 4]` avoids those shifts and pays +1.00 CU/op of extra `mov`/`load`/`store` from 8-byte spills; `ed25519-pokos`'s own `[u32; 4]` `RawExt::mul` measures 70.25 / 77.25 CU, and with checks on `raw::mul`'s checked `+`/`*` adds 4.12 branches + 5.74 movs + 1.50 loads (79.75 CU).
  - **Technique (2 lines)**: Provide a wide `[u64; 4]` extension type (`KoalaBearExt4Wide` / `BabyBearExt4Wide`) with `wrapping_add`/`wrapping_mul` for chained extension arithmetic (FRI folding, Horner evaluation, dot accumulators) to eliminate the 2.00 CU/op `u32 -> u64` zero-extensions without giving up overflow-check immunity. Narrow to `[u32; 4]` only when storing to slices or wire buffers.

- **`kb4.mul_base` (`ed25519-pokos` `raw::mul_base`: 8.88 / 8.62 CU vs `solmath-fields`: 9.62 / 9.62 CU; faster by 0.74 CU off / 1.00 CU on)**
  - **Disassembly reason**: Both execute 4 `mul64` + 4 `mod64 0x7f000001` per operation plus 5 loop-control instructions per 8-op step (69 instructions = 8.625 CU/op). `solmath-fields` pays 4 `lsh64; rsh64` pairs at the loop header (+8 instructions / 8 ops = +1.00 CU/op, total 77 instructions = 9.625 CU/op) to widen its four `u32` limbs to `u64`; `raw::Ext = [u64; 4]` needs zero limb widenings (69 insns checks-on; 71 insns checks-off due to one spilled `ldxdw`/`stxdw` pair).
  - **Technique (2 lines)**: Same wide `[u64; 4]` extension representation as `kb4.mul`: multiplying `[u64; 4]` limbs directly by a `u64` scalar avoids the 4 loop-header `lsh64; rsh64` pairs and reaches the 8.625 CU/op floor in both overflow-check settings.

- **`kb4.sub` (`ed25519-pokos` `raw::sub`: 17.07 / 14.88 CU vs `solmath-fields`: 15.00 / 15.00 CU; faster by 0.12 CU with overflow checks on only; slower by 2.07 CU with overflow checks off)**
  - **Disassembly reason**: `solmath-fields` runs branchless `(a + 2P - b) % P` (3 insns/limb = 12 insns/op) plus 2.00 CU/op of `lsh64; rsh64` loop-header zero-extensions on `[u32; 4]` plus 1.00 CU/op of constant/spill/loop overhead = 15.00 CU/op in both settings. In `oc-true`, LLVM keeps `raw::Ext`'s eight `u64` limbs in registers and emits `jge a, b, +3; jgt ...; add64 a, P; jlt ...; sub64 a, b` (2 insns when `a >= b`, 5 insns when `a < b`), averaging 3.5 insns/limb = 14.00 insns/op + 0.88 loop/spill = 14.88 CU/op on the ~50%-taken Fibonacci sequence (data-dependent; up to 20+ CU/op when `a < b` on all 4 limbs, and 28.26 / 45.20 CU on `[u32; 4]` `RawExt`).
  - **Technique (2 lines)**: Keeping `[u64; 4]` limbs removes the 2.00 CU/op loop-header zero-extension overhead from `solmath-fields`'s branchless `(a + 2P - b) % P` subtraction, dropping it to ~13.0 CU/op (constant-time and independent of operand ordering) without adopting `raw::sub`'s data-dependent branches.

- **`m31.neg` (`Plonky3 0.8.0`: 5.62 / 8.62 CU, net 1.00 / 4.00 CU vs `solmath-fields`: 7.62 / 7.62 CU, net 3.00 / 3.00 CU; faster by 2.00 CU with overflow checks off only; slower by 1.00 CU with overflow checks on)**
  - **Disassembly reason**: With overflow checks off, Plonky3 negates M31 via `P ^ x` (1 XOR instruction), whereas `solmath-fields` checks `x == 0` so `-0 == 0` stays canonical in `[0, P)`.
  - **Technique (2 lines)**: `P ^ x` is 1 CU on sBPF but maps `0` to non-canonical `P = 2^31 - 1`, violating `solmath-fields`'s `[0, P)` canonicality invariant. Only adoptable inside internal non-canonical helper paths where `P` is accepted as an alias for `0` before final reduction.

## Differential tests

All six differential test suites live in `bench/runner/src/diff.rs` and passed on both macOS (`aarch64-apple-darwin`, 0.10 s) and Linux `BUILD_HOST` (`x86_64-unknown-linux-gnu`, 1.77 s wall, 265,064 KiB peak RSS, 0 swap):

- `sbpf_stark_preview_differential`: `m31_reduce64`, `Qm31`, `BabyBear4` vs `solmath-fields` (edges + 100,000 random).
- `ed25519_pokos_differential`: `raw::Ext` (`add`, `sub`, `mul`, `mul_base`) and `RawExt` (`+`, `-`, `-x`, `*`) vs `solmath-fields::KoalaBearExt4` (edges + 100,000 random).
- `aten_constraints_differential`: `QM31` (`+`, `-`, `-x`, `*`, `x * x`, `inverse`) vs `solmath-fields::Qm31` (edges + 100,000 random).
- `zqash_core_differential`: KoalaBear base `mul`/`inv` vs `solmath-fields::KoalaBear` (edges + 100,000 random); width-16 Poseidon2 `permute` vs `solmath-fields::koala_bear::poseidon2::w16::permute` (**20,000 random states + 3 edge states**, exact bit-for-bit equality); `E8` (`X^8 - 3`) vs Plonky3 0.8.0 `BinomialExtensionField<KoalaBear, 8>` (100,000 random; `solmath-fields` has no degree-8 KoalaBear extension); `E5` (`X^5 + X^2 - 1`) polynomial relation and field axioms (100,000 random; `solmath-fields` has no degree-5 KoalaBear extension).
- `audren_stark_core_differential`: `Kb` and `Kb4` vs `solmath-fields::KoalaBear` and `KoalaBearExt4` (edges + 100,000 random), `dot_kb_base` / `dot_kb4_base` / `dot_kb4_kb4` vs `solmath-fields`, and `poseidon2_permute_untweaked` vs Plonky3 0.8.0 `default_koalabear_poseidon2_32()` (20,000 random states).
- `zk9_withdraw_arithmetic_differential`: BabyBear `F` (`+`, `-`, `-x`, `*`, `inverse`, `montgomery`/`from_montgomery`) vs `solmath-fields::BabyBear` (edges + 100,000 random); degree-8 `Ext` (`X^8 - 11`) vs Plonky3 0.8.0 `BinomialExtensionField<BabyBear, 8>` (100,000 random; `solmath-fields` has no degree-8 BabyBear extension).

## Build and measurement commands

```bash
# Full sBPF v3 benchmark suite (ran on BUILD_HOST in systemd-run --user --scope
# -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0; exit 0, 364.54 s wall,
# 515,200 KiB peak RSS, 0 swap):
SOURCE_REVISION=a32d0b9 RUNNER_TOOLCHAIN=nightly-2026-06-01   RUNNER_FLAGS=--ignore-rust-version ./bench/run.sh PLATFORM_TOOLS_DIR

# Differential tests (exit 0 on macOS and BUILD_HOST; 1.77 s wall, 265,064 KiB peak RSS):
(cd bench/runner && cargo +nightly-2026-06-01 test --release --locked -j2 --ignore-rust-version -- --nocapture)

# Package contents check (unchanged relative to published 0.1.0):
cargo package --list --allow-dirty
```

## Post-fix measurements (`solmath-fields` 0.2.0 API and wide additions)

Measured in `mollusk-svm` 0.17.1 on `sbpfv3-solana-solana` (Anza platform-tools v1.57, `opt-level = 3`, fat LTO) with `bench/run.sh` in a capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`; exit 0, 40.46 s wall, 245,300 KiB peak RSS, 0 swap). Zero regressions on any of the 106 existing `solmath-fields` rows in either `overflow-checks` setting.

### Four target operations and packed negation (before / after, `overflow-checks` off / on)

| key | 0.1.0 packed | 0.2.0 packed | 0.2.0 wide | best comparator | delta (best ours vs comparator) |
|:--|:--:|--:|--:|--:|--:|
| `kb.mul` | 2.88 / 2.88 | 2.88 / 2.88 | **2.62 / 2.62** | 2.62 / 2.62 (`zqash-core`) | 0.00 / 0.00 (tied at hardware floor) |
| `kb4.mul` | 68.50 / 68.50 | 68.50 / 68.50 | **67.50 / 68.00** | 67.50 / 79.75 (`ed25519-pokos`) | 0.00 / -11.75 |
| `kb4.mul_base` | 9.62 / 9.62 | 9.62 / 9.62 | **8.62 / 8.62** | 8.88 / 8.62 (`ed25519-pokos`) | -0.26 / 0.00 |
| `kb4.sub` | 15.00 / 15.00 | 15.00 / 15.00 | **13.00 / 13.00** | 17.07 / 14.88 (`ed25519-pokos`) | -4.07 / -1.88 |
| `bb.mul` | 2.88 / 2.88 | 2.88 / 2.88 | **2.62 / 2.62** | 2.88 / 2.88 (`Starkraft` / `zk9`) | -0.26 / -0.26 |
| `m31.neg` | 7.62 / 7.62 | **6.62 / 6.62** | — | 5.62 / 8.62 (`Plonky3 0.8.0`) | +1.00 / -2.00 |
| `qm31.neg` | 22.62 / 23.12 | **18.62 / 18.88** | — | 27.00 / 38.50 (`aten-constraints`) | -8.38 / -19.62 |

Wide variants applied across all three prime fields (`M31`, `BabyBear`, `KoalaBear`) and both quartic extensions (`BabyBearExt4Wide`, `KoalaBearExt4Wide`): `m31.mul` 2.62 / 2.62; `bb4.{add,sub,mul,square,mul_base}` 14.12, 13.00, 67.50 / 68.50, 37.75, 8.62; `kb4.{add,square}` 14.12, 37.75.

### Standings recount over the 82 overlapping operations

- **`overflow-checks = true`**: **82 / 82** strictly fastest or tied (76 strictly fastest, 6 tied: `bb.square`, `bb.u32`, `kb.mul`, `kb.reduce`, `kb.u32`, `kb4.mul_base`; **0 slower**).
- **`overflow-checks = false`**: **81 / 82** strictly fastest or tied (75 strictly fastest, 6 tied: `bb.square`, `bb.u32`, `kb.mul`, `kb.reduce`, `kb.u32`, `kb4.mul`; **1 slower**: `m31.neg` 6.62 vs Plonky3 5.62, where Plonky3 uses one non-canonical XOR `P ^ x` mapping `0 -> P`, whereas canonical `[0, P)` requires at least two sBPF instructions `xor64; mod64`).
