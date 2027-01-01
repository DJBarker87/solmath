# solmath-fields 0.1.0 final facts (for README and CHANGELOG)

All numbers below are measured or checked on branch `solmath-fields-final` from the unified translation, proof check, and benchmark run.

## Counts and formal verification figures

- **Public functions**: 167 `pub fn` / `pub const fn` items (up from 155 at `ff2d420`: 19 added, 6 made private or `pub(crate)` in `quintic`, and 1 dead helper `quintic::m31_inv` removed).
- **Proof coverage (`proofs/coverage.sh`)**: `167/167` public functions covered, `177` theorem references verified, `14` Lean proof files free of `sorry`, `axiom`, `native_decide`, and `admit`.
- **Lean theorem and lemma declarations**: `983` total across the 14 proof files (up from `679` at `ff2d420`: `9` internal helper statements changed, `77` removed, `381` added). Every theorem listed in `proofs/coverage.tsv` at `ff2d420` for functions that remain in the crate (including M31 width-24 `SolmathFields.Correct.permute_correct`, `SolmathFields.Correct.compress_correct`, and `SolmathFields.Correct.hash_correct`) is byte-identical in statement; `m31_inv_correct` and `m31_inv_pow` were removed with the deleted dead helper `quintic::m31_inv` (see `proofs/STATEMENTS-DIFF.md`).
- **Axioms (`proofs/AXIOMS.txt`)**: `198` `#print axioms` lines; every line is within `[propext, Classical.choice, Quot.sound]`.
- **Translation toolchain**: Charon `0.1.315`, Aeneas `0d21a9ec7bbbb110110cacc14464a47fd71c8705` (`nightly-2026.11.10-0d21a9e`), Rust `nightly-2026-09-17`, Lean `4.36.0-rc2`.
- **Translation SHA-256 hashes** (`proofs/translate.sh`, exit 0, wall 99.32 s, peak RSS 1,276,660 KiB, swap 0):
  - `proofs/lean/SolmathFields/Types.lean`: `d019585798e766f5952499f44ee7c1fb6f33e4a4ace4cb35d1d4cbdb591d42e6`
  - `proofs/lean/SolmathFields/Funs.lean`: `04156584c50ac6b1d60d10aa3d887cfb143051d3aa2a433bc2a6017e1aed8506`
  - `proofs/lean/SolmathFields/FunsExternal.lean`: `df057687415ebcab088479eb4fb4e51ae348ffb6d4e8f5ac268910e811604889`
- **Empty-object proof replay (`proofs/check.sh`)**: exit `0`, wall `357.52 s`, peak RSS `7,058,512 KiB` (~6.73 GiB), swap `0`, `all proofs checked`.
- **Stack and ELF size (sBPF v3, platform-tools v1.57)**:
  - Deepest stack frame: `288` bytes (`poseidon2::permute`), down from `392` bytes at `ff2d420`; all 109 public-function probes are well below the 4,096-byte sBPF frame limit.
  - Minimal program ELF sizes: bare `800` B; `m31` `2,944` B; `m31 + poseidon2` `17,560` B; `baby-bear` `3,560` B; `baby-bear + poseidon2` `59,408` B (`.text` `55,000` B, `.rodata` `8` B); `koala-bear` `3,072` B; `koala-bear + poseidon2` `48,632` B.
- **Tests and Plonky3 compatibility**: `16` differential tests (`tests/differential.rs`, including direct `qm31_matches_plonky3`) + `3` optimisation/stress tests (`tests/m31_opt.rs`) + `20` doctests, all passing against Plonky3 `0.8.0` in both `overflow-checks=off` and `overflow-checks=on` release builds. Every modulus, quartic extension (`QM31`, `BabyBearExt4`, `KoalaBearExt4`), `R = 2^32` Montgomery conversion, and all five Poseidon2 permutations (`M31` width 24; `BabyBear` widths 16 and 24; `KoalaBear` widths 16 and 24) match Plonky3 `0.8.0` identically. A compatibility check of the same test suite against pre-release Plonky3 `0.9.0-rc.2` passed with zero discrepancies. In `bench/runner`, `runner diff` verified exact canonical coordinate agreement against `sbpf-stark-preview` (`8a8839bb`) across 16 edge + 100,000 random inputs for `m31_reduce64`, 144 edge pairs + 100,000 random pairs for `Qm31` (`add`, `mul_rank7`, `mul_karatsuba9`), and 144 edge pairs + 100,000 random pairs for `BabyBear4` (`add`, `mul_rank7`, `mul_schoolbook`).
- **Package**: `19` files, `309.5 KiB` uncompressed (`60.1 KiB` compressed `.crate`; exact byte count and SHA-256 recorded in `bench/out/release-record.md`); `bench/` is excluded from the published crate.
- **CU stability and Plonky3 0.6.1 -> 0.8.0 diff**: zero CU movement across all 156 non-Plonky3 rows (`solmath-fields`, Starkraft `447769e3`, `sbpf-stark-preview` `8a8839bb`, `risc0-core` `3.0.2`, vendored Aspis Pool, and reference kernels) in both overflow-check settings (230 rows per setting). Across all 74 Plonky3 rows, 71 rows are unchanged in both settings, `qm31.mul` moves `374.12 -> 378.12` (+1.07%) and `qm31.inv` moves `1,854.25 -> 1,856.25` (+0.11%) with overflow checks on only, and `qm31.square` is the only Plonky3 figure moving by more than 2% (`255.07 -> 241.11`, -5.47% off; `301.70 -> 272.73`, -9.60% on, due to `ExtensionAlgebra::ext_square` via `binomial_square` on `Complex<F>` in `p3-field 0.8.0`).
- **Headline speedup vs Plonky3 0.8.0 (README opening)**: across the 5 Poseidon2 permutations, geometric mean `4.18x` (`overflow-checks=off`, range `3.93x`–`4.57x`) and `4.63x` (`overflow-checks=on`, range `4.41x`–`5.09x`); across the 13 operations in the README opening table (using `BabyBear::dot_product` for the 1,000-term inner product), geometric mean `4.19x` / `4.89x` and median `4.15x` / `4.53x`; across all 74 overlapping operations, geometric mean `3.62x` / `4.14x` and median `4.02x` / `4.41x` (at `ff2d420` against Plonky3 0.6.1 these were `2.90x` on the 5 Poseidon2 permutations, `3.35x` geomean / `2.89x` median on the opening table, and `2.91x` geomean / `2.88x` median across all 71 overlapping operations, yielding "about three times cheaper"; against Plonky3 0.8.0 the crate is **about four times cheaper**).

## Copy-ready function comparison table (sBPF v3, Mollusk, platform-tools v1.57)

CU per operation; `a / b` is `overflow-checks = false / true`, a single figure means both settings agree within 0.5%, and `-` means the library does not provide that operation. `sbpf-stark-preview` (`github.com/Impius-Lab/sbpf-zk-bilinear`, rev `8a8839bb91c61b7afa2a813e6a27468b867ce688`) shares identical moduli, extension polynomials, basis orders, and canonical `u32` limbs with `solmath-fields`; its documented primary multiplication functions are `mul_rank7`, and its reference variants (`mul_karatsuba9`, `mul_schoolbook`) are listed below them.

| operation | solmath-fields | Plonky3 0.8.0 | Starkraft | sbpf-stark-preview (`8a8839bb`) |
|:--|--:|--:|--:|--:|
| M31 add | 3.12 | 7.86 | - | - |
| M31 sub | 3.88 | 7.76 / 10.8 | - | - |
| M31 mul | 2.88 | 12.8 | - | - |
| M31 reduce (`u64`, incl. xor) | 2.88 | - | - | 11.2 / 12.2 |
| M31 inverse | 89.6 | 1,027 / 1,452 | - | - |
| BabyBear add | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 | - |
| BabyBear sub | 3.88 | 8.02 | 6 / 7 | - |
| BabyBear mul | 2.88 | 13.9 | 2.88 / 3 | - |
| BabyBear inverse | 88.6 | 970 / 1,322 | 463 | - |
| KoalaBear add | 3.12 | 6.2 / 9.2 | - | - |
| KoalaBear sub | 3.88 | 8.18 | - | - |
| KoalaBear mul | 2.88 | 13.9 | - | - |
| KoalaBear inverse | 88.6 | 1,038 / 1,468 | - | - |
| QM31 add | 16.1 | 33.8 / 37.2 | - | 55.0 / 54.5 |
| QM31 sub | 14.9 / 15.0 | 44.7 / 52.9 | - | - |
| QM31 mul (`mul_rank7`) | 79.4 / 78.9 | 314 / 378 | - | 605 |
| QM31 mul (`mul_karatsuba9`) | - | - | - | 461 |
| QM31 square | 44.0 | 241 / 273 | - | - |
| QM31 inverse | 190 | 1,386 / 1,856 | - | - |
| BabyBear Ext4 add | 16.0 | 28.0 / 46.5 | 28.2 / 42.6 | 24.1 |
| BabyBear Ext4 sub | 15.0 | 44.7 | 26.9 / 28.3 | - |
| BabyBear Ext4 mul (`mul_rank7`) | 68.5 | 182 / 244 | 71.8 | 983 |
| BabyBear Ext4 mul (`mul_schoolbook`) | - | - | - | 1,563 |
| BabyBear Ext4 square | 38.8 | 144 / 173 | 46.9 / 47.4 | - |
| BabyBear Ext4 inverse | 171 | 1,358 / 1,848 | 649 / 788 | - |
| BabyBear Ext4 bytes round trip | 23.0 | - | 122 | - |
| KoalaBear Ext4 add | 16.0 | 28.0 / 46.6 | - | - |
| KoalaBear Ext4 sub | 15.0 | 44.7 | - | - |
| KoalaBear Ext4 mul | 68.5 | 182 / 244 | - | - |
| KoalaBear Ext4 square | 38.8 | 144 / 173 | - | - |
| KoalaBear Ext4 inverse | 170 | 1,359 / 1,853 | - | - |
| M31 Poseidon2 width 24 | 8,575 | 35,281 / 37,811 | - | - |
| BabyBear Poseidon2 width 16 | 4,624 | 19,292 / 20,960 | - | - |
| BabyBear Poseidon2 width 24 | 8,224 | 37,605 / 41,874 | - | - |
| KoalaBear Poseidon2 width 16 | 4,823 | 18,950 / 21,673 | - | - |
| KoalaBear Poseidon2 width 24 | 7,680 | 31,747 / 35,772 | - | - |
| M31 w24 depth-20 Merkle path | 172,592 | 707,592 / 758,232 | - | - |
| BabyBear w16 depth-20 Merkle path | 93,246 | 386,698 / 420,001 | - | - |
| BabyBear 1,000-term `zip` inner product | 11,030 | 24,139 / 27,144 | 14,019 | - |

## Headline CU table (measured in Mollusk, sBPF v3, platform-tools v1.57)

`a / b` is `overflow-checks = false / true`; a single number means both settings agree within 0.5%.

| operation | `ff2d420` | final | Plonky3 0.8.0 | Starkraft | sbpf-stark-preview (`8a8839bb`) | Aspis Pool (vendored) |
|:--|--:|--:|--:|--:|--:|--:|
| M31 add | 5.34 | 3.12 | 7.86 | — | — | — |
| M31 sub | 6.11 | 3.88 | 7.76 / 10.8 | — | — | — |
| M31 mul | 2.88 | 2.88 | 12.8 | — | — | — |
| M31 reduce(u64) incl. one xor | 2.88 | 2.88 | — | — | 11.2 / 12.2 | — |
| M31 inverse | 93.6 | 89.6 | 1,027 / 1,452 | — | — | — |
| BabyBear add | 3.12 | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 | — | — |
| BabyBear sub | 3.88 | 3.88 | 8.02 | 6 / 7 | — | — |
| BabyBear mul | 2.88 | 2.88 | 13.9 | 2.88 / 3 | — | — |
| BabyBear inverse | 95.6 | 88.6 | 970 / 1,322 | 463 | — | — |
| KoalaBear add | 3.12 | 3.12 | 6.2 / 9.2 | — | — | — |
| KoalaBear sub | 3.88 | 3.88 | 8.18 | — | — | — |
| KoalaBear mul | 2.88 | 2.88 | 13.9 | — | — | — |
| KoalaBear inverse | 96.6 | 88.6 | 1,038 / 1,468 | — | — | — |
| QM31 add | 20.9 / 20.6 | 16.1 | 33.8 / 37.2 | — | 55.0 / 54.5 | — |
| QM31 sub | 22.7 / 24.2 | 14.9 / 15.0 | 44.7 / 52.9 | — | — | — |
| QM31 mul | 80.0 | 79.4 / 78.9 | 314 / 378 | — | 605 | — |
| QM31 mul (`mul_karatsuba9`) | — | — | — | — | 461 | — |
| QM31 square | — | 44.0 | 241 / 273 | — | — | — |
| QM31 inverse | — | 190 | 1,386 / 1,856 | — | — | — |
| BabyBear Ext4 add | 16.1 | 16.0 | 28.0 / 46.5 | 28.2 / 42.6 | 24.1 | — |
| BabyBear Ext4 sub | 14.9 | 15.0 | 44.7 | 26.9 / 28.3 | — | — |
| BabyBear Ext4 mul | 68.0 | 68.5 | 182 / 244 | 71.8 | 983 | — |
| BabyBear Ext4 mul (`mul_schoolbook`) | — | — | — | — | 1,563 | — |
| BabyBear Ext4 square | 38.9 | 38.8 | 144 / 173 | 46.9 / 47.4 | — | — |
| BabyBear Ext4 inverse | 237 | 171 | 1,358 / 1,848 | 649 / 788 | — | — |
| BabyBear Ext4 bytes round trip | 136 | 23.0 | — | 122 | — | — |
| KoalaBear Ext4 mul | 68.0 | 68.5 | 182 / 244 | — | — | — |
| KoalaBear Ext4 square | 38.9 | 38.8 | 144 / 173 | — | — | — |
| KoalaBear Ext4 inverse | 238 | 170 | 1,359 / 1,853 | — | — | — |
| KoalaBear Ext4 bytes round trip | 136 | 23.0 | — | — | — | — |
| Quintic add | 37.1 / 56.1 | 18.8 | — | — | — | — |
| Quintic sub | 33.2 / 65.6 | 23.8 | — | — | — | — |
| Quintic mul | 163 / 182 | 124 / 126 | — | — | — | — |
| Quintic square | 111 / 112 | 66.6 / 68.1 | — | — | — | — |
| Quintic inverse | 769 / 782 | 589 | — | — | — | — |
| Decic add | 84.4 / 125 | 40.0 / 40.2 | — | — | — | — |
| Decic sub | 67.6 / 145 | 49.8 | — | — | — | — |
| Decic mul | 713 / 753 | 508 | — | — | — | — |
| Decic square | 426 / 505 | 329 / 325 | — | — | — | — |
| Decic inverse | 1,515 / 1,737 | 1,046 | — | — | — | — |
| M31 Poseidon2 width 24 | 11,743 | 8,575 | 35,281 / 37,811 | — | — | 29,826 / 33,184 |
| M31 w24 depth-20 Merkle path | 235,952 | 172,592 | 707,592 / 758,232 | — | — | 597,611 / 664,771 |
| M31 w24 hash of two 32-byte values | 24,006 | 17,692 | 71,153 / 76,213 | — | — | — |
| BabyBear Poseidon2 width 16 | 6,680 | 4,624 | 19,292 / 20,960 | — | — | — |
| BabyBear w16 depth-20 Merkle path | 134,366 | 93,246 | 386,698 / 420,001 | — | — | — |
| BabyBear Poseidon2 width 24 | 12,179 | 8,224 | 37,605 / 41,874 | — | — | — |
| KoalaBear Poseidon2 width 16 | 6,859 | 4,823 | 18,950 / 21,673 | — | — | — |
| KoalaBear Poseidon2 width 24 | 11,441 | 7,680 | 31,747 / 35,772 | — | — | — |
| BabyBear 1,000-term `zip` inner product | 11,028 | 11,030 | 24,139 / 27,144 | 14,019 | — | — |
| M31 `dot_product` (1,000 terms) | — | 4,905 | — | — | — | — |
| BabyBear `dot_product` (1,000 terms) | 6,699 | 4,905 | — | — | — | — |
| KoalaBear `dot_product` (1,000 terms) | 6,699 | 4,905 | — | — | — | — |
| M31 `sum` (1,000 terms) | — | 2,281 | — | — | — | — |
| M31 `eval_poly` (1,000 terms) | — | 4,788 | — | — | — | — |
| M31 `batch_inv` (64 elements) | — | 1,079 | — | — | — | — |
| M31 `batch_inv_in_place` (64 elements) | — | 1,073 | — | — | — | — |
| BabyBear `batch_inv` (64 elements) | — | 1,395 | — | — | — | — |
| BabyBear `eval_poly` (1,000 terms) | — | 4,787 | — | — | — | — |
| BabyBear Ext4 `dot_base` (256 terms) | — | 4,860 | — | — | — | — |
| BabyBear Ext4 `dot_product` (256 terms) | — | 21,981 | — | — | — | — |
| BabyBear Ext4 `batch_inv` (64 elements) | — | 7,352 | — | — | — | — |
| BabyBear Ext4 `eval_poly` (64 terms) | — | 4,536 | — | — | — | — |
| KoalaBear `batch_inv` (64 elements) | — | 1,395 | — | — | — | — |
| KoalaBear `eval_poly` (1,000 terms) | — | 4,787 | — | — | — | — |
| KoalaBear Ext4 `dot_base` (256 terms) | — | 4,860 | — | — | — | — |
| KoalaBear Ext4 `dot_product` (256 terms) | — | 21,981 | — | — | — | — |
| KoalaBear Ext4 `batch_inv` (64 elements) | — | 7,289 | — | — | — | — |
| KoalaBear Ext4 `eval_poly` (64 terms) | — | 4,536 | — | — | — | — |

### Where solmath-fields is not ahead

- `m31.neg` vs Plonky3 0.8.0: `7.62 / 7.62` (net `3.00 / 3.00`) vs Plonky3 `5.62 / 8.62` (net `1.00 / 4.00`; Plonky3 wins with checks off using a single `xor` with non-canonical zero; solmath-fields wins with checks on).
- Ties with Starkraft `stark-field`: `bb.mul` (`2.88 / 2.88` vs `2.88 / 3`), `bb.square` (`2.88` vs `2.88`), `bb.u32` (`5.62` vs `5.62`).
- `sbpf-stark-preview` (`8a8839bb`): `solmath-fields` is ahead on all seven exported operations in both overflow-check settings (`m31.reduce` 2.88 vs 11.2 / 12.2, `qm31.add` 16.1 vs 55.0 / 54.5, `qm31.mul` 79.4 / 78.9 vs 605 `mul_rank7` and 461 `mul_karatsuba9`, `bb4.add` 16.0 vs 24.1, `bb4.mul` 68.5 vs 983 `mul_rank7` and 1,563 `mul_schoolbook`).
- Slight code-layout increases vs `ff2d420` (+0.12 to +3.50 CU): `qm31.neg` (`22.62 / 22.62` -> `22.62 / 23.12`), `qm31.bytes` (`136.38 / 137.00` -> `138.75 / 140.50`), `quintic.bytes` (`30.00 / 29.88` -> `30.88 / 30.62`), `decic.bytes` (`64.38 / 64.50` -> `65.25 / 65.12`), `bb4.sub` and `kb4.sub` (`14.88` -> `15.00`), `bb4.mul` and `kb4.mul` (`68.00` -> `68.50`), `ip.bb` and `ip.kb` (`11,028` -> `11,030`, +0.02%).
- `bb4.bytes` moved from behind Starkraft (`136` vs `122`) to ahead (`23.0` vs `122`).

## New public functions (19 added since `ff2d420`)

| function | description |
|:--|:--|
| `M31::dot_product(a: &[Self], b: &[Self]) -> Self` | Inner product over the common slice length, reducing once per four products (8-wide loop). |
| `M31::sum(xs: &[Self]) -> Self` | Slice sum with one modular reduction per 1,048,576 terms (16-wide loop). |
| `M31::eval_poly(coeffs: &[Self], x: Self) -> Self` | Degree-4 blocked Horner polynomial evaluation over `M31` (`ZERO` on empty slice). |
| `M31::batch_inv(xs: &[Self], out: &mut [Self]) -> bool` | Out-of-place Montgomery batch inversion using `out` as scratch (no heap; `false` on length mismatch or zero). |
| `M31::batch_inv_in_place(xs: &mut [Self], scratch: &mut [Self]) -> bool` | In-place Montgomery batch inversion using caller scratch (no heap; `false` on short scratch or zero). |
| `Qm31::square(self) -> Self` | Dedicated `Qm31` squaring in eight multiplications and six reductions. |
| `Qm31::try_inv(self) -> Option<Self>` | Multiplicative inverse in `Qm31` via `M31[i]` norm and one `M31::try_inv` (`None` on zero). |
| `BabyBear::batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool` | In-place Montgomery batch inversion over `BabyBear` using caller scratch. |
| `BabyBear::eval_poly(coeffs: &[Self], x: Self) -> Self` | 4-step Horner polynomial evaluation over `BabyBear`. |
| `BabyBearExt4::dot_base(a: &[Self], b: &[BabyBear]) -> Self` | Inner product of a `BabyBearExt4` slice with a `BabyBear` slice, reducing per four products. |
| `BabyBearExt4::dot_product(a: &[Self], b: &[Self]) -> Self` | Inner product of two `BabyBearExt4` slices with deferred degree-7 reduction mod `X^4 - 11`. |
| `BabyBearExt4::batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool` | In-place batch inversion over `BabyBearExt4` using one base-field `BabyBear::try_inv`. |
| `BabyBearExt4::eval_poly(coeffs: &[Self], x: Self) -> Self` | Horner polynomial evaluation over `BabyBearExt4` with pre-scaled `W * x` coordinates. |
| `KoalaBear::batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool` | In-place Montgomery batch inversion over `KoalaBear` using caller scratch. |
| `KoalaBear::eval_poly(coeffs: &[Self], x: Self) -> Self` | 4-step Horner polynomial evaluation over `KoalaBear`. |
| `KoalaBearExt4::dot_base(a: &[Self], b: &[KoalaBear]) -> Self` | Inner product of a `KoalaBearExt4` slice with a `KoalaBear` slice, reducing per four products. |
| `KoalaBearExt4::dot_product(a: &[Self], b: &[Self]) -> Self` | Inner product of two `KoalaBearExt4` slices with deferred degree-7 reduction mod `X^4 - 3`. |
| `KoalaBearExt4::batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool` | In-place batch inversion over `KoalaBearExt4` using one base-field `KoalaBear::try_inv`. |
| `KoalaBearExt4::eval_poly(coeffs: &[Self], x: Self) -> Self` | Horner polynomial evaluation over `KoalaBearExt4` with pre-scaled `W * x` coordinates. |

## API changes since `ff2d420`

### Made private, `pub(crate)`, or removed (7 items in `quintic`)

- `quintic::Quintic::mul_raw` (internal helper; no longer `pub`)
- `quintic::fold_m31` (internal helper; no longer `pub`)
- `quintic::frob_apply` (internal helper; no longer `pub`)
- `quintic::inv_f` (made `pub(crate)`; public entry point is `Quintic::try_inv`)
- `quintic::m31_inv` (removed; unused after `M31::try_inv` and `quintic::inv_f` switched to dedicated chains)
- `quintic::red1` (internal helper; no longer `pub`)
- `quintic::red_u64` (internal helper; no longer `pub`)

### No longer `const fn` (2 items)

- `BabyBearExt4::to_le_bytes(self) -> [u8; 16]` (was `pub const fn`, now `pub fn` to allow fast slice-copy lowering on sBPF)
- `KoalaBearExt4::to_le_bytes(self) -> [u8; 16]` (was `pub const fn`, now `pub fn` to allow fast slice-copy lowering on sBPF)

### Binding mutability only (no caller-visible signature change)

- `BabyBear::dot_product`, `KoalaBear::dot_product`, `quintic::m31_dot` (parameter binding `mut` moved inside/outside parameter list; call signature unchanged).

## RECONCILIATION NOTE (lead, merged tree): counts and API list after the verifier-export merge

The Plonky3 0.8.0 tables above are current. These lines from the export record supersede any earlier count in this file: public functions 176; coverage 176/176 with 189 theorem references; 986 Lean declarations in 14 files; 201 `#print axioms` lines, all standard; tests 16 differential + 3 optimisation + 29 doctests.

- **Public functions**: 176 `pub fn` / `pub const fn` items (up from 167 at `203f1cf` and 155 at `ff2d420`: 20 added since `ff2d420`, 2 previously private `quintic` helpers made public, 6 previously internalised `quintic` helpers restored to `pub`, and 1 dead helper `quintic::m31_inv` removed; 4 `quintic` constants were also made public: `P_U64`, `P_U32`, `FROB1`, `FROB2`).
- **Proof coverage (`proofs/coverage.sh`)**: `176/176` public functions covered, `189` theorem references verified, `14` Lean proof files free of `sorry`, `axiom`, `native_decide`, and `admit`.
- **Lean theorem and lemma declarations**: `986` total across the 14 proof files (`983` audited against `ff2d420` in `proofs/STATEMENTS-DIFF.md`, plus `3` added in `b30728d`: `m31_double_correct`, `fold_m31_canonical`, and `frob_apply_correct`). Every theorem listed in `proofs/coverage.tsv` at `ff2d420` for functions that remain in the crate (including M31 width-24 `SolmathFields.Correct.permute_correct`, `SolmathFields.Correct.compress_correct`, and `SolmathFields.Correct.hash_correct`) is byte-identical in statement; `m31_inv_correct` and `m31_inv_pow` were removed with the deleted dead helper `quintic::m31_inv` (see `proofs/STATEMENTS-DIFF.md`).
- **Axioms (`proofs/AXIOMS.txt`)**: `201` `#print axioms` lines; every line is within `[propext, Classical.choice, Quot.sound]`.

## New public functions (28 added or made public since `ff2d420`)

### Added in earlier `solmath-fields-final` work (19 functions)

| function | description |
|:--|:--|
| `M31::dot_product(a: &[Self], b: &[Self]) -> Self` | Inner product over the common slice length, reducing once per four products (8-wide loop). |
| `M31::sum(xs: &[Self]) -> Self` | Slice sum with one modular reduction per 1,048,576 terms (16-wide loop). |
| `M31::eval_poly(coeffs: &[Self], x: Self) -> Self` | Degree-4 blocked Horner polynomial evaluation over `M31` (`ZERO` on empty slice). |
| `M31::batch_inv(xs: &[Self], out: &mut [Self]) -> bool` | Out-of-place Montgomery batch inversion using `out` as scratch (no heap; `false` on length mismatch or zero). |
| `M31::batch_inv_in_place(xs: &mut [Self], scratch: &mut [Self]) -> bool` | In-place Montgomery batch inversion using caller scratch (no heap; `false` on short scratch or zero). |
| `Qm31::square(self) -> Self` | Dedicated `Qm31` squaring in eight multiplications and six reductions. |
| `Qm31::try_inv(self) -> Option<Self>` | Multiplicative inverse in `Qm31` via `M31[i]` norm and one `M31::try_inv` (`None` on zero). |
| `BabyBear::batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool` | In-place Montgomery batch inversion over `BabyBear` using caller scratch. |
| `BabyBear::eval_poly(coeffs: &[Self], x: Self) -> Self` | 4-step Horner polynomial evaluation over `BabyBear`. |
| `BabyBearExt4::dot_base(a: &[Self], b: &[BabyBear]) -> Self` | Inner product of a `BabyBearExt4` slice with a `BabyBear` slice, reducing per four products. |
| `BabyBearExt4::dot_product(a: &[Self], b: &[Self]) -> Self` | Inner product of two `BabyBearExt4` slices with deferred degree-7 reduction mod `X^4 - 11`. |
| `BabyBearExt4::batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool` | In-place batch inversion over `BabyBearExt4` using one base-field `BabyBear::try_inv`. |
| `BabyBearExt4::eval_poly(coeffs: &[Self], x: Self) -> Self` | Horner polynomial evaluation over `BabyBearExt4` with pre-scaled `W * x` coordinates. |
| `KoalaBear::batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool` | In-place Montgomery batch inversion over `KoalaBear` using caller scratch. |
| `KoalaBear::eval_poly(coeffs: &[Self], x: Self) -> Self` | 4-step Horner polynomial evaluation over `KoalaBear`. |
| `KoalaBearExt4::dot_base(a: &[Self], b: &[KoalaBear]) -> Self` | Inner product of a `KoalaBearExt4` slice with a `KoalaBear` slice, reducing per four products. |
| `KoalaBearExt4::dot_product(a: &[Self], b: &[Self]) -> Self` | Inner product of two `KoalaBearExt4` slices with deferred degree-7 reduction mod `X^4 - 3`. |
| `KoalaBearExt4::batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool` | In-place batch inversion over `KoalaBearExt4` using one base-field `KoalaBear::try_inv`. |
| `KoalaBearExt4::eval_poly(coeffs: &[Self], x: Self) -> Self` | Horner polynomial evaluation over `KoalaBearExt4` with pre-scaled `W * x` coordinates. |

### Verifier API expansion in `b30728d` (9 functions and 4 constants)

See `bench/out/verifier-api.md` for the full 117-item mapping against the Aspis V2 verifier.

| item | description |
|:--|:--|
| `M31::double(self) -> Self` | Thin composition `self.add(self)` returning canonical `2 * self mod p`. |
| `quintic::P_U64` | Modulus `2^31 - 1` as `u64` for delayed-reduction arithmetic. |
| `quintic::P_U32` | Modulus `2^31 - 1` as `u32` for canonical limb checks and masking. |
| `quintic::FROB1` | Linear Frobenius map `x -> x^p` on the power basis of `F_{p^5}` (`[[u64; 5]; 4]`). |
| `quintic::FROB2` | Squared Frobenius map `x -> x^{p^2}` on the power basis of `F_{p^5}` (`[[u64; 5]; 4]`). |
| `quintic::fold_m31(x: u64) -> u64` | Two-step Mersenne fold of any `u64` to a canonical value `< p` returned as `u64`. |
| `quintic::red1(x: u64) -> u32` | Single-step Mersenne reduction for `x < 2^31 * p`; returns canonical `u32 < p`. |
| `quintic::red_u64(x: u64) -> u32` | Full Mersenne reduction of any `u64` to canonical `u32 < p`. |
| `quintic::Quintic::mul_raw(self, rhs: Self) -> [u64; 5]` | Unreduced product of two canonical `Quintic` values (`limbs < 2^64`, reduced by `red_u64`). |
| `quintic::Quintic::mul_lazy(self, rhs: Self) -> [u64; 5]` | Unreduced product folded once per limb (`limbs <= 28 * p`) for deferred accumulation. |
| `quintic::Quintic::mul_double(self, rhs: Self) -> [u64; 5]` | Unreduced `2 * self * rhs` with limbs `< 2^64`, reduced by `red_u64`. |
| `quintic::frob_apply(x: Quintic, m: &[[u64; 5]; 4]) -> Quintic` | Applies a Frobenius matrix with entries `< p` to canonical `x`, returning canonical `Quintic`. |
| `quintic::inv_f(x: Quintic) -> Quintic` | Multiplicative inverse in `F_{p^5}` via Frobenius norm (`Quintic::ZERO` on zero). |

- `quintic::m31_inv` (removed; unused after `M31::try_inv` and `quintic::inv_f` switched to dedicated chains). The six `quintic` helpers internalised in `e11a767` (`Quintic::mul_raw`, `fold_m31`, `frob_apply`, `inv_f`, `red1`, `red_u64`) were restored to `pub` in `b30728d` with preconditions, bounds, doctests, and explicit Lean theorems.

### No longer `const fn` (2 items)

