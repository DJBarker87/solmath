# solmath-fields: sBPF performance results

Every compute-unit (CU) figure in this file is **measured** in Mollusk from one unified run of `bench/run.sh`; none is estimated. Figures labelled *derived* are differences of two measured rows. The same figures appear in `results.json` (with the raw low and high step counts and CU totals behind each row), and `out/` holds the tab-separated outputs and instruction profiles of the run.

## How the figures were obtained

- Target `sbpfv3-solana-solana` (sBPF v3), Anza platform-tools v1.57 (`rustc 1.95.0-dev`, anza-xyz/rust `ae660768`), `opt-level = 3`, fat LTO, `codegen-units = 1`, `panic = "abort"`. Each table is built twice, once with `overflow-checks = false` and once with `overflow-checks = true`.
- Runner: `mollusk-svm` 0.17.1, loader v3. Each kernel runs an operation `n` times, and the reported figure is `(CU(n_hi) - CU(n_lo)) / ((n_hi - n_lo) * ops per step)` so program entry and setup cancel. The compute-unit limit is raised to 40,000,000 so that multiple Merkle paths fit in one run; per-operation differences are unaffected.
- Base-field and extension figures average a dependent chain of eight operations per loop step and include loads, stores and the amortised loop branch. Binary extension operations use `(x, y) <- (y, f(x, y))` so LLVM cannot hoist work on either operand. Every `neg` kernel passes its operand through `core::hint::black_box` to prevent folding; the derived negation table subtracts a measured `black_box` baseline.
- Round trips through bytes, `u32` or Montgomery form pass the encoded value through `black_box`, measuring encode, memory round trip and decode together.
- Inner products (`ip.*`) iterate with `zip` and add each product using the library's own field addition. Dedicated `dot_product`, `sum`, `eval_poly` and `batch_inv` kernels call the crate's slice APIs directly (1,000 elements for base-field `dot_product`, `sum` and `eval_poly`; 256 elements for Ext4 `dot_base` and `dot_product`; 64 elements for all `batch_inv` kernels and Ext4 `eval_poly`).
- "Hash of two 32-byte values" splits 64 bytes into 21 three-byte limbs and one one-byte limb (each below `2^24`, injective) for 31-bit fields, and into 9 seven-byte limbs and one one-byte limb (each below `2^56 < P`, injective) for Goldilocks, then hashes them with the library's sponge (`hash(domain, &[F; N])` for solmath-fields, `PaddingFreeSponge` for Plonky3). Byte splitting is included.
- Depth-20 Merkle path recomputes the root from a leaf, 20 siblings and an index, then compares with the stored root. solmath-fields calls `compress`, Plonky3 calls `TruncatedPermutation<_, 2, DIGEST, WIDTH>` (DIGEST 10 for M31 width 24, 4 for Goldilocks, 8 otherwise), and the Aspis Pool row calls `merkle_node_compress_24_pool`.
- Instruction profiles come from Mollusk register traces (`runner` feature `trace`, `profile.py`): executed instructions of a high-`n` trace minus a low-`n` trace, classified by mnemonic from `llvm-objdump` and attributed to ELF symbols. Output: `out/profile.txt`.
- CU counts are deterministic for a given ELF. Adding or removing unrelated kernels changes code layout and moves individual rows by up to about 4 CU; every table below comes from one build.

### Revisions

| item | revision |
|:--|:--|
| solmath-fields `src/` | branch `solmath-fields-goldilocks` (translation `Funs.lean` sha256 `18cbf8e4...`, `Types.lean` `67a665cb...`) |
| Plonky3 | `p3-baby-bear`, `p3-goldilocks`, `p3-koala-bear`, `p3-mersenne-31`, `p3-field`, `p3-poseidon2`, `p3-symmetric` 0.6.1 (crates.io; `bench/program/Cargo.lock`) |
| Starkraft | `stark-field` from github.com/blueshift-gg/starkraft rev `447769e3bcf8faa72374bd6f17f6032a1df48454`, MIT licence; dependency of the bench program only, nothing copied into the crate |
| sbpf-stark-preview | `sbpf-stark-preview` from github.com/Impius-Lab/sbpf-zk-bilinear rev `8a8839bb91c61b7afa2a813e6a27468b867ce688`, MIT OR Apache-2.0 licence; dependency of the bench program and runner only, nothing copied into the crate |
| risc0-core | 3.0.2 (crates.io) |
| Aspis Pool permutation | `permute24_pool`, helpers and `merkle_node_compress_24_pool`, vendored verbatim in `bench/program/src/aspis_pool_w24.rs` from public Aspis main `0313798f83b01c4b0bf468e8a402b617ec88c245` |
| host runner toolchain | `nightly-2026-06-01` with `--ignore-rust-version`; the host runner toolchain does not affect sBPF CU counts |

### Commands

```
RUNNER_TOOLCHAIN=nightly-2026-06-01 RUNNER_FLAGS=--ignore-rust-version bench/run.sh PLATFORM_TOOLS_DIR
bench/cu.sh PLATFORM_TOOLS_DIR false|true
(cd bench/runner && cargo +nightly-2026-06-01 test --release --locked -j2 --ignore-rust-version)
```

The full `bench/run.sh` invocation for this file ran on `BUILD_HOST` in a memory-capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j2`), finishing in 152.09 s wall time with 506,560 KiB peak RSS and 0 swap. Every one of the 223 prior CU rows matches commit `e911618` and commit `fd16e4f` with zero differences in both overflow-check settings, and the seven new `sbpf-stark-preview` rows bring the total to 230 measured rows per overflow-check setting. The differential test in `bench/runner` (`runner diff`, exit 0, 0.54 s wall time, 204,720 KiB peak RSS) verified exact canonical coordinate agreement between `sbpf-stark-preview` and `solmath-fields` for `m31_reduce64` (16 boundary inputs plus 100,000 random `u64` inputs), `Qm31` `add`/`mul_rank7`/`mul_karatsuba9` (144 edge pairs plus 100,000 random pairs), and `BabyBear4` `add`/`mul_rank7`/`mul_schoolbook` (144 edge pairs plus 100,000 random pairs).

## Headline comparison

CU per operation; `a / b` is overflow-checks off / on, and a single figure means both settings agree within 0.5%.

| operation | solmath-fields (`ff2d420`) | solmath-fields (final) | Plonky3 0.6.1 | Starkraft | sbpf-stark-preview (`8a8839bb`) | risc0-core |
|:--|--:|--:|--:|--:|--:|--:|
| M31 add | 5.34 | 3.12 | 7.86 |  |  |  |
| M31 sub | 6.11 | 3.88 | 7.76 / 10.8 |  |  |  |
| M31 mul | 2.88 | 2.88 | 12.8 |  |  |  |
| M31 reduce(u64) incl. one xor | 2.88 | 2.88 |  |  | 11.2 / 12.2 |  |
| M31 inverse | 93.6 | 89.6 | 1,027 / 1,452 |  |  |  |
| BabyBear add | 3.12 | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 |  | 6.36 |
| BabyBear sub | 3.88 | 3.88 | 8.02 | 6 / 7 |  |  |
| BabyBear mul | 2.88 | 2.88 | 13.9 | 2.88 / 3 |  | 11.3 / 16.4 |
| BabyBear inverse | 95.6 | 88.6 | 970 / 1,322 | 463 |  | 933 / 1,238 |
| KoalaBear mul | 2.88 | 2.88 | 13.9 |  |  |  |
| KoalaBear inverse | 96.6 | 88.6 | 1,038 / 1,468 |  |  |  |
| QM31 add | 20.9 / 20.6 | 16.1 | 33.8 / 37.2 |  | 55.0 / 54.5 |  |
| QM31 sub | 22.7 / 24.2 | 14.9 / 15.0 | 44.7 / 52.9 |  |  |  |
| QM31 mul | 80.0 | 79.4 / 78.9 | 314 / 374 |  | 605 |  |
| QM31 mul (`mul_karatsuba9`) |  |  |  |  | 461 |  |
| QM31 square | — | 44.0 | 255 / 302 |  |  |  |
| QM31 inverse | — | 190 | 1,386 / 1,854 |  |  |  |
| BabyBear Ext4 add | 16.1 | 16.0 | 28.0 / 46.5 | 28.2 / 42.6 | 24.1 | 23.7 / 27.8 |
| BabyBear Ext4 sub | 14.9 | 15.0 | 44.7 | 26.9 / 28.3 |  |  |
| BabyBear Ext4 mul | 68.0 | 68.5 | 182 / 244 | 71.8 | 983 | 332 / 403 |
| BabyBear Ext4 mul (`mul_schoolbook`) |  |  |  |  | 1,563 |  |
| BabyBear Ext4 square | 38.9 | 38.8 | 144 / 173 | 46.9 / 47.4 |  |  |
| BabyBear Ext4 inverse | 237 | 171 | 1,358 / 1,848 | 649 / 788 |  | 1,326 / 1,712 |
| BabyBear Ext4 bytes round trip | 136 | 23.0 |  | 122 |  |  |
| KoalaBear Ext4 mul | 68.0 | 68.5 | 182 / 244 |  |  |  |
| KoalaBear Ext4 inverse | 238 | 170 | 1,359 / 1,853 |  |  |  |
| Quintic mul | 163 / 182 | 124 / 126 |  |  |  |  |
| Quintic inverse | 769 / 782 | 589 |  |  |  |  |
| Decic mul | 713 / 753 | 508 |  |  |  |  |
| Decic inverse | 1,515 / 1,737 | 1,046 |  |  |  |  |
| M31 Poseidon2 width 24 | 11,743 | 8,575 | 35,281 / 37,811 |  |  |  |
| BabyBear Poseidon2 width 16 | 6,680 | 4,624 | 19,292 / 20,960 |  |  |  |
| BabyBear Poseidon2 width 24 | 12,179 | 8,224 | 37,605 / 41,874 |  |  |  |
| KoalaBear Poseidon2 width 16 | 6,859 | 4,823 | 18,950 / 21,673 |  |  |  |
| KoalaBear Poseidon2 width 24 | 11,441 | 7,680 | 31,747 / 35,772 |  |  |  |
| M31 depth-20 Merkle path | 235,952 | 172,592 | 707,592 / 758,232 |  |  |  |
| BabyBear w16 depth-20 Merkle path | 134,366 | 93,246 | 386,698 / 420,001 |  |  |  |
| M31 hash of two 32-byte values | 24,006 | 17,692 | 71,153 / 76,213 |  |  |  |
| BabyBear 1,000-term inner product (`zip` loop) | 11,028 | 11,030 | 24,139 / 27,144 | 14,019 |  |  |
| M31 1,000-term `dot_product` | — | 4,905 |  |  |  |  |
| BabyBear 1,000-term `dot_product` | 6,699 | 4,905 |  |  |  |  |
| KoalaBear 1,000-term `dot_product` | 6,699 | 4,905 |  |  |  |  |
| Goldilocks add | — | 6.68 | 15.5 / 13.6 |  |  |  |
| Goldilocks sub | — | 4.24 | 7.12 |  |  |  |
| Goldilocks mul | — | 41.3 | 64.9 / 69.5 |  |  |  |
| Goldilocks square | — | 33.4 | 63.6 / 68.5 |  |  |  |
| Goldilocks inverse | — | 2,567 | 1,632 / 3,018 |  |  |  |
| Goldilocks pow (64-bit exp) | — | 3,936 | 6,379 / 6,910 |  |  |  |
| Goldilocks Ext2 mul | — | 169 | 332 / 355 |  |  |  |
| Goldilocks Ext2 square | — | 132 | 269 / 288 |  |  |  |
| Goldilocks Ext2 inverse | — | 2,758 | 1,957 / 3,374 |  |  |  |
| Goldilocks Ext5 mul | — | 970 | 1,910 / 1,961 |  |  |  |
| Goldilocks Ext5 square | — | 645 | 1,186 / 1,225 |  |  |  |
| Goldilocks Ext5 inverse | — | 5,563 | 7,024 / 8,525 |  |  |  |
| Goldilocks Poseidon2 width 8 | — | 19,606 | 33,768 / 36,257 |  |  |  |
| Goldilocks Poseidon2 width 12 | — | 27,768 | 48,341 / 51,753 |  |  |  |
| Goldilocks Poseidon2 width 16 | — | 36,336 | 66,138 / 71,002 |  |  |  |
| Goldilocks w16 depth-20 Merkle path | — | 727,549 | 1,324,531 / 1,421,861 |  |  |  |
| Goldilocks 1,000-term inner product (`zip` loop) | — | 64,198 / 67,130 | 82,726 / 86,725 |  |  |  |
| Goldilocks 1,000-term `dot_product` | — | 35,655 |  |  |  |  |
| Goldilocks 1,000-term `sum` | — | 5,070 |  |  |  |  |
| Goldilocks 1,000-term `eval_poly` | — | 40,031 |  |  |  |  |

The `sbpf-stark-preview` crate uses the same prime moduli, extension polynomials, tower basis order (`1, i, u, i*u` with `i^2 = -1` and `u^2 = 2 + i` for `Qm31`, and `1, X, X^2, X^3` modulo `X^4 - 11` for `BabyBear4`), and canonical `[0, p)` `u32` limb layout as `solmath-fields`. Its documented primary multiplication paths are `Qm31::mul_rank7` and `BabyBear4::mul_rank7`, shown on the `QM31 mul` and `BabyBear Ext4 mul` rows; its two reference multiplication routines (`mul_karatsuba9` and `mul_schoolbook`) appear immediately beneath them, and on sBPF `Qm31::mul_karatsuba9` (461 CU) executes faster than `Qm31::mul_rank7` (605 CU).

The vendored Aspis Pool width-24 permutation measures 29,826 / 33,184 CU and its depth-20 Merkle path measures 597,611 / 664,771 CU, against 8,575 and 172,592 CU for this crate.

None of the base-field, Ext4, QM31, Poseidon2, or batch/polynomial kernels in solmath-fields increases appreciably when overflow checks are enabled, because the hot arithmetic uses wrapping operations. Quintic and Decic also now use wrapping arithmetic and stay within ~2% across both overflow-check settings (for example, `quintic.mul` is 124 / 126 CU, `decic.mul` is 508 / 506 CU, `decic.inv` is 1,046 / 1,047 CU).

## Where we are not ahead

Every kernel that is slower than commit `ff2d420`, slower than Plonky3 0.6.1, Starkraft, or `sbpf-stark-preview` (`8a8839bb`), or tied with any of those comparators in either overflow-check setting is listed below. `solmath-fields` is ahead of `sbpf-stark-preview` on all seven of its exported operations in both overflow-check settings.

| key | comparison | solmath-fields (off / on) | reference (off / on) | note |
|:--|:--|--:|--:|:--|
| `m31.neg` | Plonky3 0.6.1 | 7.62 / 7.62 (net 3.00 / 3.00) | 5.62 / 8.62 (net 1.00 / 4.00) | Plonky3 uses one xor when checks are off (non-canonical zero); ahead when checks are on |
| `bb.mul` | Starkraft stark-field | 2.88 / 2.88 | 2.88 / 3.00 | tie with checks off; ahead with checks on |
| `bb.square` | Starkraft stark-field | 2.88 / 2.88 | 2.88 / 2.88 | tie in both settings (both use one mul64 + mod64) |
| `bb.u32` | Starkraft stark-field | 5.62 / 5.62 | 5.62 / 5.62 | tie in both settings |
| `qm31.neg` | ff2d420 | 22.62 / 23.12 | 22.62 / 22.62 | +0.00 / +0.50 CU (code layout) |
| `qm31.bytes` | ff2d420 | 138.75 / 140.50 | 136.38 / 137.00 | +2.37 / +3.50 CU (byte-wise u32 decode; code layout) |
| `quintic.bytes` | ff2d420 | 30.88 / 30.62 | 30.00 / 29.88 | +0.88 / +0.74 CU (code layout) |
| `decic.bytes` | ff2d420 | 65.25 / 65.12 | 64.38 / 64.50 | +0.87 / +0.62 CU (code layout) |
| `bb4.sub` | ff2d420 | 15.00 / 15.00 | 14.88 / 14.88 | +0.12 / +0.12 CU (code layout) |
| `bb4.mul` | ff2d420 | 68.50 / 68.50 | 68.00 / 68.00 | +0.50 / +0.50 CU (code layout; still ahead of Starkraft 71.8) |
| `kb4.sub` | ff2d420 | 15.00 / 15.00 | 14.88 / 14.88 | +0.12 / +0.12 CU (code layout) |
| `kb4.mul` | ff2d420 | 68.50 / 68.50 | 68.00 / 68.00 | +0.50 / +0.50 CU (code layout) |
| `ip.bb` | ff2d420 | 11,030 / 11,030 | 11,028 / 11,028 | +2 CU (+0.02%) on 1,000-term zip loop; `dot_product` dropped 6,699 -> 4,905 |
| `ip.kb` | ff2d420 | 11,030 / 11,030 | 11,028 / 11,028 | +2 CU (+0.02%) on 1,000-term zip loop; `dot_product` dropped 6,699 -> 4,905 |
| `gl.neg` | Plonky3 0.6.1 | 7.62 / 7.62 (net 3.00 / 3.00) | 7.62 / 7.62 (net 3.00 / 3.00) | tie in both settings |
| `gl.u64` | Plonky3 0.6.1 | 5.62 / 5.62 | 5.62 / 5.62 | tie in both settings |
| `gl2.neg` | Plonky3 0.6.1 | 12.6 / 12.6 (net 5.50 / 5.50) | 12.6 / 12.6 (net 5.50 / 5.50) | tie in both settings |
| `gl.inv` | Plonky3 0.6.1 | 2,567 / 2,567 | 1,632 / 3,018 | fixed 72-op addition chain (no data-dependent branches) vs Plonky3 variable-time binary GCD; ahead with checks on, behind with checks off |
| `gl2.inv` | Plonky3 0.6.1 | 2,758 / 2,758 | 1,957 / 3,374 | inherits `gl.inv`; ahead with checks on, behind with checks off |

BabyBear Ext4 byte round trip (`bb4.bytes`), where Starkraft previously led (122 against 136 CU), now measures 23.0 CU for solmath-fields against Starkraft's 122 CU.

## Instruction profile of the hot paths

From `out/profile.txt` (executed instructions per operation, overflow checks off):

| kernel | CU | mod64 | mul64 | load | store | other ALU, mov, branch, call |
|:--|--:|--:|--:|--:|--:|--:|
| M31 Poseidon2 w24 (ours) | 8,575 | 1,155 | 653 | 1,354 | 737 | 4,676 |
| BabyBear Poseidon2 w16 (ours) | 4,624 | 916 | 720 | 474 | 474 | 2,040 |
| BabyBear Poseidon2 w24 (ours) | 8,224 | 1,572 | 1,272 | 934 | 917 | 3,529 |
| KoalaBear Poseidon2 w16 (ours) | 4,823 | 760 | 536 | 579 | 579 | 2,369 |
| KoalaBear Poseidon2 w24 (ours) | 7,680 | 1,198 | 890 | 1,003 | 960 | 3,629 |
| M31 Poseidon2 w24, Aspis Pool | 29,829 | 0 | 858 | 2,456 | 1,149 | 25,366 (2,627 branches) |
| M31 Poseidon2 w24, Plonky3 | 35,320 | 0 | 644 | 2,913 | 1,211 | 30,552 (3,232 branches) |
| BabyBear Poseidon2 w16, Plonky3 | 19,289 | 49.0 | 1,783 | 1,606 | 1,174 | 14,677 (1,761 branches) |
| BabyBear Ext4 mul (ours) | 68.5 | 7 | 19.0 | 7.88 | 3.75 | 30.9 |
| BabyBear Ext4 square (ours) | 38.8 | 6 | 12.0 | 0.38 | 0.25 | 20.1 |
| BabyBear Ext4 inverse (ours) | 171 | 49.0 | 59.0 | 7.12 | 6.62 | 49.6 |
| BabyBear Ext4 `to/from_le_bytes` (ours) | 23.0 | 0 | 0 | 5.12 | 5.12 | 12.8 |
| QM31 mul (ours) | 79.4 | 6 | 16.0 | 10.9 | 4.88 | 41.6 |
| QM31 square (ours) | 44.0 | 6 | 8 | 0.38 | 0.25 | 29.4 |
| QM31 inverse (ours) | 190 | 48.0 | 53.0 | 12.2 | 12.1 | 64.8 |
| Quintic mul (ours) | 124 | 10.0 | 29.0 | 24.4 | 8.62 | 52.2 |
| Decic mul (ours) | 508 | 35.6 | 87.0 | 125 | 65.9 | 194 |
| BabyBear inverse (ours) | 88.6 | 37.0 | 37.0 | 0 | 0 | 14.6 |
| BabyBear inverse, Starkraft | 463 | 61.0 | 61.0 | 0 | 0 | 341 (62.1 branches) |
| BabyBear 1,000-term `zip` inner product, per term (ours) | 11.0 | 2 | 1 | 2.01 | 0 | 6.02 |
| M31 1,000-term `dot_product`, per term (ours) | 4.91 | 0.25 | 1 | 2.01 | 0 | 1.65 |
| M31 `reduce(u64)` incl. xor (ours) | 2.88 | 1 | 0 | 0 | 0 | 1.88 |
| M31 `m31_reduce64` incl. xor, sbpf-stark-preview | 11.2 | 0 | 0 | 0 | 0 | 11.2 (1.12 branches; bitwise fold) |
| QM31 add (ours) | 16.1 | 4 | 0 | 0.75 | 0.75 | 10.6 |
| QM31 add, sbpf-stark-preview | 55.0 | 0 | 0 | 0.50 | 0.38 | 54.1 (4.12 branches) |
| QM31 mul, sbpf-stark-preview (`mul_rank7`) | 605 | 0 | 34.0 | 95.2 | 80.0 | 396 (27.1 branches, 1 call) |
| QM31 mul, sbpf-stark-preview (`mul_karatsuba9`) | 461 | 0 | 11.0 | 74.2 | 63.0 | 313 (23.1 branches, 1 call) |
| BabyBear Ext4 add (ours) | 16.0 | 4 | 0 | 0.62 | 0.75 | 10.6 |
| BabyBear Ext4 add, sbpf-stark-preview | 24.0 | 1 | 0 | 1.00 | 0.88 | 21.1 (3.12 branches) |
| BabyBear Ext4 mul, sbpf-stark-preview (`mul_rank7`) | 967 | 14.4 | 37.2 | 26.5 | 18.1 | 871 (100 branches, 6.25 calls; 799 CU in `__moddi3`) |
| BabyBear Ext4 mul, sbpf-stark-preview (`mul_schoolbook`) | 1,558 | 0.12 | 128 | 113 | 83.5 | 1,233 (70.2 branches, 26.6 calls; `__multi3` + `u128_div_rem`) |
| Goldilocks mul (ours) | 41.4 | 0 | 6 | 0.12 | 0 | 35.2 (4.12 branches, 2 lddw; 0 calls) |
| Goldilocks mul, Plonky3 | 64.8 | 0 | 7 | 2.25 | 2.12 | 53.4 (42.7 CU in `__multi3`) |
| Goldilocks square (ours) | 33.4 | 0 | 5 | 0 | 0 | 28.4 (2.12 branches, 1 lddw) |
| Goldilocks Ext2 mul (ours) | 169 | 0 | 20 | 18.0 | 8.50 | 123 (18.2 branches, 0 calls) |
| Goldilocks Ext2 mul, Plonky3 | 332 | 0 | 33 | 15.2 | 13.0 | 271 (5 calls to `__multi3`, 214 CU) |
| Goldilocks Ext5 mul (ours) | 970 | 0 | 113 | 181 | 41.4 | 634 (18.1 branches, 0 calls) |
| Goldilocks Ext5 mul, Plonky3 | 1,910 | 0 | 183 | 150 | 115 | 1,462 (29 calls to `__multi3`, 1,239 CU) |
| Goldilocks `dot_product`, per term (ours) | 35.7 | 0 | 4 | 8.28 | 0.27 | 23.1 (4-pass `ldxw`) |
| Goldilocks `sum`, per term (ours) | 5.07 | 0 | 0 | 2.01 | 0.01 | 3.05 (2-pass `ldxw`) |
| Goldilocks `eval_poly`, per term (ours) | 40.0 | 0 | 4.27 | 6.26 | 2.01 | 27.5 (degree-4 Horner `ldxw`) |
| Goldilocks Poseidon2 w8 (ours) | 19,586 | 0 | 1,915 | 788 | 662 | 16,221 (12,687 in `sbox`, 0 `__multi3`) |
| Goldilocks Poseidon2 w8, Plonky3 | 33,788 | 0 | 2,430 | 1,660 | 1,291 | 28,407 (344 calls to `__multi3`, 14,680 CU) |
| Goldilocks Poseidon2 w12 (ours) | 27,749 | 0 | 2,685 | 1,235 | 1,036 | 22,793 (17,381 in `sbox`, 0 `__multi3`) |
| Goldilocks Poseidon2 w12, Plonky3 | 48,342 | 0 | 3,364 | 2,665 | 1,908 | 40,405 (472 calls to `__multi3`, 20,127 CU) |
| Goldilocks Poseidon2 w16 (ours) | 36,320 | 0 | 3,477 | 2,090 | 1,645 | 29,108 (22,095 in `sbox`, 0 `__multi3`) |
| Goldilocks Poseidon2 w16, Plonky3 | 66,143 | 0 | 4,412 | 3,867 | 2,853 | 55,011 (622 calls to `__multi3`, 26,507 CU) |

## Goldilocks ISA study and instruction floors

In `solana-sbpf` 0.24.0 (`SBPFVersion::V3`), `enable_pqr()` is `false`: the SIMD-0174 PQR instructions (`lmul64`, `uhmul64`, `urem64`) are enabled only under `SBPFVersion::V2`, not on `sbpfv3-solana-solana`. sBPF v3 provides 64-bit `mul64`, `div64` and `mod64` at 1 CU each, 64-bit `lddw` at 1 CU, and zero-extending 32-bit loads (`ldxw`) at 1 CU, with no carry flag and no conditional move. Rust `u128` multiplication lowers to `call __multi3` (~42.7 CU on the executed path, including 6 `mul64` instructions and 2 stack spills); `((a as u128 * b as u128) % P as u128) as u64` lowers to `__multi3` plus `__umodti3` (`u128_div_rem`) at 579.12 CU. Four-limb branchless schoolbook multiplication in Rust is pattern-matched back to `call __multi3` by LLVM `InstCombine` (64.77 CU). Computing `lo = a.wrapping_mul(b)` alongside the four 32-bit products and explicit carry checks (`lo < p00`, `mid < p01`), followed by the single-branch Goldilocks reduction `reduce_parts` (using `2^64 = 2^32 - 1` and `2^96 = -1 mod P`), stays inline with zero calls and zero spills at 41.29 CU (`fib!`).

| kernel | measured CU (off / on) | estimated ISA floor | gap and reason |
|:--|:--|--:|:--|
| `gl.reduce` (incl. xor) | 3.00 / 3.00 | 3 | 0 CU (`xor` + `lddw P` + `mod64`) |
| `gl.sub` | 4.24 / 4.24 | 4 | 0.24 CU (`sub`, `jge`, `add P`, loop) |
| `gl.add` | 6.68 / 6.68 | 6 | 0.68 CU (`lddw P`, `sub`, `jge`, `add`/`sub`, loop) |
| `gl.neg` (net of `black_box`) | 3.00 / 3.00 | 3 | 0 CU (`lddw P`, `sub`, `mod64`) |
| `gl.square` | 33.41 / 33.41 | 31 | ~2.4 CU (4 `mul64` product + `reduce_parts` + 2-CU 32-bit masks) |
| `gl.mul` | 41.29 / 41.29 | 38 | ~3.3 CU (5 `mul64` product + 2 carry checks + `reduce_parts`) |
| `gl.inv` (72-op chain) | 2,566.62 / 2,566.62 | 2,477 | ~89 CU (3.6% above `63 * gl.square + 9 * gl.mul`) |
| `gl.sum` (per term, 1,000) | 5.07 / 5.07 | 4.0 | ~1.07 CU (2 `ldxw` + 2 `add64` + 8-wide loop overhead) |
| `dot.gl` (per term, 1,000) | 35.66 / 35.66 | 32.0 | ~3.66 CU (4-pass `ldxw`: 8 loads, 4 `mul64`, 8 adds, 4 shifts) |
| `gl.eval_poly` (per term, 1,000) | 40.03 / 40.03 | 36.0 | ~4.03 CU (degree-4 Horner `ldxw` + 1 reduction per 4 terms) |
| `gl2.mul` | 169.42 / 169.42 | 150 | ~19 CU (3 `gl.mul` + `mul7` + 4 add/sub + register spills) |
| `gl5.mul` | 970.16 / 970.16 | 850 | ~120 CU (25 4-limb products + 5 reductions + stack spills) |
| `p2.glw8.perm` | 19,606 / 19,606 | 17,900 | 12,687 in `sbox` (`86 * 147.5`), 3,956 in 22 `partial_step`, 2,739 in `ext_linear`+`full_round` |
| `p2.glw12.perm` | 27,768 / 27,768 | 25,200 | 17,381 in `sbox` (`118 * 147.3`), 5,956 in 22 `partial_step`, 4,188 in `ext_linear`+`full_round` |
| `p2.glw16.perm` | 36,336 / 36,336 | 32,800 | 22,095 in `sbox` (`150 * 147.3`), 8,248 in 22 `partial_step`, 5,733 in `ext_linear`+`full_round` |

## Stack frames and heap

sBPF v3 gives each call a fixed 4,096-byte stack frame. `stack/` builds one non-inlined probe per public function (166 probes, generated by `stack/gen.py`); `stack.py` reads the lowest `[r10 - offset]` touched in each function's disassembly. The deepest frame across the crate is **728 bytes** (`goldilocksext5_batch_inv` caller probe; deepest own frame is 344 bytes in `GoldilocksExt5::try_inv`, and 288 bytes in M31 `poseidon2::permute`); no function approaches the 2 KiB warning threshold. Full list in `out/stack.tsv` and below.

The crate is `no_std` with no `alloc` dependency: no function allocates, and every size probe links without a global allocator.

## Code size

`size/` is a minimal program whose entrypoint exercises every arithmetic operation of one field and its extension (and, with `poseidon2`, the permutations, `hash` and `compress`) on instruction data, under the same release profile.

| features | ELF bytes | delta over empty program | .text bytes | .rodata bytes |
|:--|--:|--:|--:|--:|
| none (bare entrypoint) | 800 | 0 | 16 | 8 |
| m31 (M31 + QM31) | 2,944 | 2,144 | 2,072 | 8 |
| m31 + poseidon2 (width 24) | 17,560 | 16,760 | 14,800 | 864 |
| baby-bear (BabyBear + Ext4) | 3,560 | 2,760 | 2,776 | 8 |
| baby-bear + poseidon2 (widths 16 and 24) | 59,408 | 58,608 | 55,000 | 8 |
| koala-bear (KoalaBear + Ext4) | 3,072 | 2,272 | 2,192 | 8 |
| koala-bear + poseidon2 (widths 16 and 24) | 48,632 | 47,832 | 44,056 | 8 |
| goldilocks (Goldilocks + Ext2 + Ext5) | 39,312 | 38,512 | 38,344 | 8 |
| goldilocks + poseidon2 (widths 8, 12 and 16) | 70,904 | 70,104 | 65,400 | 2,312 |

The `baby-bear + poseidon2` and `koala-bear + poseidon2` ELFs grow relative to `ff2d420` (59,376 and 48,632 bytes against 26,264 and 25,848 bytes) because the fused round functions inline round constants as immediates in `.text` (`.rodata` drops from ~1.4 KiB to 8 bytes). The `m31` feature also compiles `Quintic` and `Decic`; they add nothing unless called.

## Full tables

Generated by `make_results.py` from `out/` (`out/TABLES.md`). `a / b` is overflow-checks off / on.

| key | operation | solmath-fields | Plonky3 0.6.1 | Starkraft stark-field | sbpf-stark-preview (8a8839bb) | risc0-core 3.0.2 | Aspis Pool (vendored) |
|:--|:--|--:|--:|--:|--:|--:|--:|
| `m31.add` | M31 add | 3.12 | 7.86 |  |  |  |  |
| `m31.sub` | M31 sub | 3.88 | 7.76 / 10.8 |  |  |  |  |
| `m31.neg` | M31 neg incl. black_box | 7.62 | 5.62 / 8.62 |  |  |  |  |
| `m31.mul` | M31 mul | 2.88 | 12.8 |  |  |  |  |
| `m31.square` | M31 square | 2.88 | 13.1 |  |  |  |  |
| `m31.reduce` | M31 reduce(u64) incl. one xor | 2.88 |  |  | 11.2 / 12.2 |  |  |
| `m31.inv` | M31 inverse | 89.6 | 1,027 / 1,452 |  |  |  |  |
| `m31.bytes` | M31 to/from_le_bytes round trip | 5.62 |  |  |  |  |  |
| `m31.u32` | M31 get/new round trip | 5.62 | 18.6 |  |  |  |  |
| `qm31.add` | QM31 add | 16.1 | 33.8 / 37.2 |  | 55.0 / 54.5 |  |  |
| `qm31.sub` | QM31 sub | 14.9 / 15.0 | 44.7 / 52.9 |  |  |  |  |
| `qm31.neg` | QM31 neg incl. black_box | 22.6 / 23.1 |  |  |  |  |  |
| `qm31.mul` | QM31 mul | 79.4 / 78.9 | 314 / 374 |  | 605 |  |  |
| `qm31.square` | QM31 square | 44.0 | 255 / 302 |  |  |  |  |
| `qm31.mul_base` | QM31 mul by M31 | 9.62 |  |  |  |  |  |
| `qm31.inv` | QM31 inverse | 190 | 1,386 / 1,854 |  |  |  |  |
| `qm31.bytes` | QM31 to/from_le_bytes round trip | 139 / 140 |  |  |  |  |  |
| `qm31.mul_karatsuba9` | QM31 mul (mul_karatsuba9) |  |  |  | 461 |  |  |
| `quintic.add` | Quintic add | 18.8 |  |  |  |  |  |
| `quintic.sub` | Quintic sub | 23.8 |  |  |  |  |  |
| `quintic.mul` | Quintic mul | 124 / 126 |  |  |  |  |  |
| `quintic.square` | Quintic square | 66.6 / 68.1 |  |  |  |  |  |
| `quintic.mul_base` | Quintic mul by M31 | 11.9 |  |  |  |  |  |
| `quintic.inv` | Quintic inverse | 589 |  |  |  |  |  |
| `quintic.bytes` | Quintic to/from_le_bytes round trip | 30.9 / 30.6 |  |  |  |  |  |
| `decic.add` | Decic add | 40.0 / 40.2 |  |  |  |  |  |
| `decic.sub` | Decic sub | 49.8 |  |  |  |  |  |
| `decic.mul` | Decic mul | 508 |  |  |  |  |  |
| `decic.square` | Decic square | 329 / 325 |  |  |  |  |  |
| `decic.inv` | Decic inverse | 1,046 |  |  |  |  |  |
| `decic.bytes` | Decic to/from_le_bytes round trip | 65.2 |  |  |  |  |  |
| `bb.add` | BabyBear add | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 |  | 6.36 |  |
| `bb.sub` | BabyBear sub | 3.88 | 8.02 | 6 / 7 |  |  |  |
| `bb.neg` | BabyBear neg incl. black_box | 7.62 | 8.75 | 8.75 |  |  |  |
| `bb.mul` | BabyBear mul | 2.88 | 13.9 | 2.88 / 3 |  | 11.3 / 16.4 |  |
| `bb.square` | BabyBear square | 2.88 | 13.8 | 2.88 |  |  |  |
| `bb.reduce` | BabyBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |  |
| `bb.inv` | BabyBear inverse | 88.6 | 970 / 1,322 | 463 |  | 933 / 1,238 |  |
| `bb.bytes` | BabyBear to/from_le_bytes round trip | 5.62 |  |  |  |  |  |
| `bb.u32` | BabyBear get/new round trip | 5.62 | 16.6 | 5.62 |  |  |  |
| `bb.monty` | BabyBear to/from_monty round trip | 11.8 |  | 12.0 |  |  |  |
| `bb4.add` | BabyBear Ext4 add | 16.0 | 28.0 / 46.5 | 28.2 / 42.6 | 24.1 | 23.7 / 27.8 |  |
| `bb4.sub` | BabyBear Ext4 sub | 15.0 | 44.7 | 26.9 / 28.3 |  |  |  |
| `bb4.mul` | BabyBear Ext4 mul | 68.5 | 182 / 244 | 71.8 | 983 | 332 / 403 |  |
| `bb4.square` | BabyBear Ext4 square | 38.8 | 144 / 173 | 46.9 / 47.4 |  |  |  |
| `bb4.mul_base` | BabyBear Ext4 mul by base | 9.62 |  |  |  |  |  |
| `bb4.inv` | BabyBear Ext4 inverse | 171 | 1,358 / 1,848 | 649 / 788 |  | 1,326 / 1,712 |  |
| `bb4.bytes` | BabyBear Ext4 to/from_le_bytes round trip | 23.0 |  | 122 |  |  |  |
| `bb4.mul_schoolbook` | BabyBear Ext4 mul (mul_schoolbook) |  |  |  | 1,563 |  |  |
| `kb.add` | KoalaBear add | 3.12 | 6.2 / 9.2 |  |  |  |  |
| `kb.sub` | KoalaBear sub | 3.88 | 8.18 |  |  |  |  |
| `kb.neg` | KoalaBear neg incl. black_box | 7.62 | 8.75 |  |  |  |  |
| `kb.mul` | KoalaBear mul | 2.88 | 13.9 |  |  |  |  |
| `kb.square` | KoalaBear square | 2.88 | 13.8 |  |  |  |  |
| `kb.reduce` | KoalaBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |  |
| `kb.inv` | KoalaBear inverse | 88.6 | 1,038 / 1,468 |  |  |  |  |
| `kb.bytes` | KoalaBear to/from_le_bytes round trip | 5.62 |  |  |  |  |  |
| `kb.u32` | KoalaBear get/new round trip | 5.62 | 16.6 |  |  |  |  |
| `kb.monty` | KoalaBear to/from_monty round trip | 11.8 |  |  |  |  |  |
| `kb4.add` | KoalaBear Ext4 add | 16.0 | 28.0 / 46.6 |  |  |  |  |
| `kb4.sub` | KoalaBear Ext4 sub | 15.0 | 44.7 |  |  |  |  |
| `kb4.mul` | KoalaBear Ext4 mul | 68.5 | 182 / 244 |  |  |  |  |
| `kb4.square` | KoalaBear Ext4 square | 38.8 | 144 / 173 |  |  |  |  |
| `kb4.mul_base` | KoalaBear Ext4 mul by base | 9.62 |  |  |  |  |  |
| `kb4.inv` | KoalaBear Ext4 inverse | 170 | 1,359 / 1,853 |  |  |  |  |
| `kb4.bytes` | KoalaBear Ext4 to/from_le_bytes round trip | 23.0 |  |  |  |  |  |
| `p2.m31w24.perm` | M31 width 24 Poseidon2 permutation | 8,575 | 35,281 / 37,811 |  |  |  | 29,826 / 33,184 |
| `p2.m31w24.hash8` | M31 width 24 hash of 8 elements | 8,749 | 35,333 / 37,863 |  |  |  |  |
| `p2.m31w24.hash16` | M31 width 24 hash of 16 elements | 17,454 | 70,674 / 75,734 |  |  |  |  |
| `p2.m31w24.hash64` | M31 width 24 hash of 64 elements | 43,977 | 176,690 / 189,340 |  |  |  |  |
| `p2.m31w24.compress` | M31 width 24 2-to-1 compress | 8,614 | 35,379 / 37,909 |  |  |  | 29,876 / 33,234 |
| `p2.m31w24.merkle20` | M31 width 24 depth-20 Merkle path | 172,592 | 707,592 / 758,232 |  |  |  | 597,611 / 664,771 |
| `p2.m31w24.pair32` | M31 width 24 hash of two 32-byte values | 17,692 | 71,153 / 76,213 |  |  |  |  |
| `p2.bbw16.perm` | BabyBear width 16 Poseidon2 permutation | 4,624 | 19,292 / 20,960 |  |  |  |  |
| `p2.bbw16.hash8` | BabyBear width 16 hash of 8 elements | 4,785 | 19,354 / 21,021 |  |  |  |  |
| `p2.bbw16.hash16` | BabyBear width 16 hash of 16 elements | 9,539 | 38,689 / 42,023 |  |  |  |  |
| `p2.bbw16.hash64` | BabyBear width 16 hash of 64 elements | 38,063 | 154,638 / 167,968 |  |  |  |  |
| `p2.bbw16.compress` | BabyBear width 16 2-to-1 compress | 4,654 | 19,346 / 21,011 |  |  |  |  |
| `p2.bbw16.merkle20` | BabyBear width 16 depth-20 Merkle path | 93,246 | 386,698 / 420,001 |  |  |  |  |
| `p2.bbw16.pair32` | BabyBear width 16 hash of two 32-byte values | 14,395 | 58,277 / 63,273 |  |  |  |  |
| `p2.bbw24.perm` | BabyBear width 24 Poseidon2 permutation | 8,224 | 37,605 / 41,874 |  |  |  |  |
| `p2.bbw24.hash8` | BabyBear width 24 hash of 8 elements | 8,398 | 37,698 / 41,969 |  |  |  |  |
| `p2.bbw24.hash16` | BabyBear width 24 hash of 16 elements | 8,533 | 37,747 / 42,016 |  |  |  |  |
| `p2.bbw24.hash64` | BabyBear width 24 hash of 64 elements | 34,003 | 150,872 / 167,955 |  |  |  |  |
| `p2.bbw24.compress` | BabyBear width 24 2-to-1 compress | 8,259 | 37,694 / 41,960 |  |  |  |  |
| `p2.bbw24.merkle20` | BabyBear width 24 depth-20 Merkle path | 165,363 | 754,343 / 839,736 |  |  |  |  |
| `p2.bbw24.pair32` | BabyBear width 24 hash of two 32-byte values | 16,990 | 75,619 / 84,165 |  |  |  |  |
| `p2.kbw16.perm` | KoalaBear width 16 Poseidon2 permutation | 4,823 | 18,950 / 21,673 |  |  |  |  |
| `p2.kbw16.hash8` | KoalaBear width 16 hash of 8 elements | 4,984 | 19,047 / 21,764 |  |  |  |  |
| `p2.kbw16.hash16` | KoalaBear width 16 hash of 16 elements | 9,937 | 38,046 / 43,488 |  |  |  |  |
| `p2.kbw16.hash64` | KoalaBear width 16 hash of 64 elements | 39,655 | 152,082 / 173,836 |  |  |  |  |
| `p2.kbw16.compress` | KoalaBear width 16 2-to-1 compress | 4,853 | 19,008 / 21,732 |  |  |  |  |
| `p2.kbw16.merkle20` | KoalaBear width 16 depth-20 Merkle path | 97,253 | 380,060 / 434,475 |  |  |  |  |
| `p2.kbw16.pair32` | KoalaBear width 16 hash of two 32-byte values | 14,992 | 57,388 / 65,543 |  |  |  |  |
| `p2.kbw24.perm` | KoalaBear width 24 Poseidon2 permutation | 7,680 | 31,747 / 35,772 |  |  |  |  |
| `p2.kbw24.hash8` | KoalaBear width 24 hash of 8 elements | 7,854 | 31,832 / 35,866 |  |  |  |  |
| `p2.kbw24.hash16` | KoalaBear width 24 hash of 16 elements | 7,989 | 31,902 / 35,931 |  |  |  |  |
| `p2.kbw24.hash64` | KoalaBear width 24 hash of 64 elements | 31,827 | 127,458 / 143,584 |  |  |  |  |
| `p2.kbw24.compress` | KoalaBear width 24 2-to-1 compress | 7,715 | 31,844 / 35,876 |  |  |  |  |
| `p2.kbw24.merkle20` | KoalaBear width 24 depth-20 Merkle path | 154,486 | 637,492 / 718,157 |  |  |  |  |
| `p2.kbw24.pair32` | KoalaBear width 24 hash of two 32-byte values | 15,902 | 63,997 / 72,062 |  |  |  |  |
| `ip.m31` | M31 1,000-term inner product | 11,030 | 26,250 |  |  |  |  |
| `ip.bb` | BabyBear 1,000-term inner product | 11,030 | 24,139 / 27,144 | 14,019 |  |  |  |
| `ip.kb` | KoalaBear 1,000-term inner product | 11,030 | 24,173 / 27,178 |  |  |  |  |
| `dot.m31` | M31 dot_product, 1,000 terms | 4,905 |  |  |  |  |  |
| `dot.bb` | BabyBear dot_product, 1,000 terms | 4,905 |  |  |  |  |  |
| `dot.kb` | KoalaBear dot_product, 1,000 terms | 4,905 |  |  |  |  |  |
| `m31.sum` | M31 sum, 1,000 terms | 2,281 |  |  |  |  |  |
| `m31.eval_poly` | M31 eval_poly, 1,000 terms | 4,788 |  |  |  |  |  |
| `m31.batch_inv` | M31 batch_inv, 64 elements | 1,079 |  |  |  |  |  |
| `m31.batch_inv_in_place` | M31 batch_inv_in_place, 64 elements | 1,073 |  |  |  |  |  |
| `bb.batch_inv` | BabyBear batch_inv, 64 elements | 1,394 |  |  |  |  |  |
| `bb.eval_poly` | BabyBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |
| `bb4.dot_base` | BabyBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |
| `bb4.dot_product` | BabyBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |
| `bb4.batch_inv` | BabyBear Ext4 batch_inv, 64 elements | 7,352 |  |  |  |  |  |
| `bb4.eval_poly` | BabyBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |
| `kb.batch_inv` | KoalaBear batch_inv, 64 elements | 1,394 |  |  |  |  |  |
| `kb.eval_poly` | KoalaBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |
| `kb4.dot_base` | KoalaBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |
| `kb4.dot_product` | KoalaBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |
| `kb4.batch_inv` | KoalaBear Ext4 batch_inv, 64 elements | 7,289 |  |  |  |  |  |
| `kb4.eval_poly` | KoalaBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |
| `gl.add` | Goldilocks add | 6.68 | 15.5 / 13.6 |  |  |  |  |
| `gl.sub` | Goldilocks sub | 4.24 | 7.12 |  |  |  |  |
| `gl.neg` | Goldilocks neg incl. black_box | 7.62 | 7.62 |  |  |  |  |
| `gl.mul` | Goldilocks mul | 41.3 | 64.9 / 69.5 |  |  |  |  |
| `gl.square` | Goldilocks square | 33.4 | 63.6 / 68.5 |  |  |  |  |
| `gl.reduce` | Goldilocks reduce(u64) incl. one xor | 3 |  |  |  |  |  |
| `gl.inv` | Goldilocks inverse | 2,567 | 1,632 / 3,018 |  |  |  |  |
| `gl.pow` | Goldilocks pow(64-bit exp) | 3,936 | 6,379 / 6,910 |  |  |  |  |
| `gl.bytes` | Goldilocks to/from_le_bytes round trip | 5.62 |  |  |  |  |  |
| `gl.u64` | Goldilocks get/new round trip | 5.62 | 5.62 |  |  |  |  |
| `gl2.add` | Goldilocks Ext2 add | 13.1 | 29.0 / 27.6 |  |  |  |  |
| `gl2.sub` | Goldilocks Ext2 sub | 7.74 | 13.8 / 14.5 |  |  |  |  |
| `gl2.neg` | Goldilocks Ext2 neg incl. black_box | 12.6 | 12.6 |  |  |  |  |
| `gl2.mul` | Goldilocks Ext2 mul | 169 | 332 / 355 |  |  |  |  |
| `gl2.square` | Goldilocks Ext2 square | 132 | 269 / 288 |  |  |  |  |
| `gl2.mul_base` | Goldilocks Ext2 mul by base | 79.8 |  |  |  |  |  |
| `gl2.inv` | Goldilocks Ext2 inverse | 2,758 | 1,957 / 3,374 |  |  |  |  |
| `gl2.bytes` | Goldilocks Ext2 to/from_le_bytes round trip | 13.6 |  |  |  |  |  |
| `gl5.add` | Goldilocks Ext5 add | 42.4 | 79.3 / 73.3 |  |  |  |  |
| `gl5.sub` | Goldilocks Ext5 sub | 26.5 | 40.9 / 42.5 |  |  |  |  |
| `gl5.neg` | Goldilocks Ext5 neg incl. black_box | 27.8 | 33.2 |  |  |  |  |
| `gl5.mul` | Goldilocks Ext5 mul | 970 | 1,910 / 1,961 |  |  |  |  |
| `gl5.square` | Goldilocks Ext5 square | 645 | 1,186 / 1,225 |  |  |  |  |
| `gl5.mul_base` | Goldilocks Ext5 mul by base | 226 |  |  |  |  |  |
| `gl5.inv` | Goldilocks Ext5 inverse | 5,563 | 7,024 / 8,525 |  |  |  |  |
| `gl5.bytes` | Goldilocks Ext5 to/from_le_bytes round trip | 26.6 |  |  |  |  |  |
| `ip.gl` | Goldilocks 1,000-term inner product | 64,198 / 67,130 | 82,726 / 86,725 |  |  |  |  |
| `dot.gl` | Goldilocks dot_product, 1,000 terms | 35,655 |  |  |  |  |  |
| `gl.sum` | Goldilocks sum, 1,000 terms | 5,070 |  |  |  |  |  |
| `gl.eval_poly` | Goldilocks eval_poly, 1,000 terms | 40,031 |  |  |  |  |  |
| `gl.batch_inv` | Goldilocks batch_inv, 64 elements | 12,274 |  |  |  |  |  |
| `gl2.dot_base` | Goldilocks Ext2 dot_base, 256 terms | 20,531 |  |  |  |  |  |
| `gl2.dot_product` | Goldilocks Ext2 dot_product, 256 terms | 41,743 |  |  |  |  |  |
| `gl2.batch_inv` | Goldilocks Ext2 batch_inv, 64 elements | 23,922 |  |  |  |  |  |
| `gl2.eval_poly` | Goldilocks Ext2 eval_poly, 64 terms | 10,760 |  |  |  |  |  |
| `gl5.dot_base` | Goldilocks Ext5 dot_base, 256 terms | 51,273 |  |  |  |  |  |
| `gl5.dot_product` | Goldilocks Ext5 dot_product, 256 terms | 260,641 |  |  |  |  |  |
| `gl5.batch_inv` | Goldilocks Ext5 batch_inv, 64 elements | 200,810 |  |  |  |  |  |
| `gl5.eval_poly` | Goldilocks Ext5 eval_poly, 64 terms | 62,350 |  |  |  |  |  |
| `p2.glw8.perm` | Goldilocks width 8 Poseidon2 permutation | 19,606 | 33,768 / 36,257 |  |  |  |  |
| `p2.glw8.hash8` | Goldilocks width 8 hash of 8 elements | 39,356 | 67,615 / 72,596 |  |  |  |  |
| `p2.glw8.hash16` | Goldilocks width 8 hash of 16 elements | 78,707 | 135,185 / 145,160 |  |  |  |  |
| `p2.glw8.hash64` | Goldilocks width 8 hash of 64 elements | 314,684 | 540,547 / 580,434 |  |  |  |  |
| `p2.glw8.compress` | Goldilocks width 8 2-to-1 compress | 19,632 | 33,813 / 36,309 |  |  |  |  |
| `p2.glw8.merkle20` | Goldilocks width 8 depth-20 Merkle path | 392,442 | 676,200 / 726,124 |  |  |  |  |
| `p2.glw8.pair32` | Goldilocks width 8 hash of two 32-byte values | 59,081 | 101,609 / 109,074 |  |  |  |  |
| `p2.glw12.perm` | Goldilocks width 12 Poseidon2 permutation | 27,768 | 48,341 / 51,753 |  |  |  |  |
| `p2.glw12.hash8` | Goldilocks width 12 hash of 8 elements | 27,940 | 48,440 / 51,853 |  |  |  |  |
| `p2.glw12.hash16` | Goldilocks width 12 hash of 16 elements | 55,863 | 96,824 / 103,647 |  |  |  |  |
| `p2.glw12.hash64` | Goldilocks width 12 hash of 64 elements | 223,323 | 387,059 / 414,356 |  |  |  |  |
| `p2.glw12.compress` | Goldilocks width 12 2-to-1 compress | 27,795 | 48,421 / 51,828 |  |  |  |  |
| `p2.glw12.merkle20` | Goldilocks width 12 depth-20 Merkle path | 555,765 | 968,472 / 1,036,760 |  |  |  |  |
| `p2.glw12.pair32` | Goldilocks width 12 hash of two 32-byte values | 55,773 | 96,964 / 103,798 |  |  |  |  |
| `p2.glw16.perm` | Goldilocks width 16 Poseidon2 permutation | 36,336 | 66,138 / 71,002 |  |  |  |  |
| `p2.glw16.hash8` | Goldilocks width 16 hash of 8 elements | 36,517 | 66,241 / 71,104 |  |  |  |  |
| `p2.glw16.hash16` | Goldilocks width 16 hash of 16 elements | 73,016 | 132,392 / 142,111 |  |  |  |  |
| `p2.glw16.hash64` | Goldilocks width 16 hash of 64 elements | 219,330 | 397,086 / 426,268 |  |  |  |  |
| `p2.glw16.compress` | Goldilocks width 16 2-to-1 compress | 36,366 | 66,185 / 71,052 |  |  |  |  |
| `p2.glw16.merkle20` | Goldilocks width 16 depth-20 Merkle path | 727,549 | 1,324,531 / 1,421,861 |  |  |  |  |
| `p2.glw16.pair32` | Goldilocks width 16 hash of two 32-byte values | 36,639 | 66,419 / 71,296 |  |  |  |  |

Reference kernels (not library code):

| key | kernel | CU (checks off / on) |
|:--|:--|--:|
| `bb.mul_monty_inline` | BabyBear inline Montgomery mul | 11.0 / 11.0 |
| `kb.mul_monty_inline` | KoalaBear inline Montgomery mul | 11.0 / 11.0 |
| `baseline.black_box` | black_box of a 4-byte value (neg baseline) | 4.62 / 4.62 |
| `baseline.black_box16` | black_box of a 16-byte value (QM31 neg baseline) | 7.12 / 7.12 |
| `baseline.black_box8` | black_box of an 8-byte value (Goldilocks neg baseline) | 4.62 / 4.62 |
| `baseline.black_box40` | black_box of a 40-byte value (Goldilocks Ext5 neg baseline) | 12.6 / 12.6 |

Negation net of the `black_box` that keeps the chain from folding (derived: measured row minus measured baseline row):

| key | library | net CU (checks off / on) |
|:--|:--|--:|
| `m31.neg` | solmath-fields | 3.00 / 3.00 |
| `m31.neg` | Plonky3 0.6.1 | 1.00 / 4.00 |
| `qm31.neg` | solmath-fields | 15.50 / 16.00 |
| `bb.neg` | solmath-fields | 3.00 / 3.00 |
| `bb.neg` | Plonky3 0.6.1 | 4.13 / 4.13 |
| `bb.neg` | Starkraft stark-field | 4.13 / 4.13 |
| `kb.neg` | solmath-fields | 3.00 / 3.00 |
| `kb.neg` | Plonky3 0.6.1 | 4.13 / 4.13 |
| `gl.neg` | solmath-fields | 3.00 / 3.00 |
| `gl.neg` | Plonky3 0.6.1 | 3.00 / 3.00 |
| `gl2.neg` | solmath-fields | 5.50 / 5.50 |
| `gl2.neg` | Plonky3 0.6.1 | 5.50 / 5.50 |
| `gl5.neg` | solmath-fields | 15.13 / 15.13 |
| `gl5.neg` | Plonky3 0.6.1 | 20.63 / 20.63 |

| features | ELF bytes | .text bytes | .rodata bytes |
|:--|--:|--:|--:|
| none | 800 | 16 | 8 |
| m31 | 2,944 | 2,072 | 8 |
| m31 poseidon2 | 17,560 | 14,800 | 864 |
| baby-bear | 3,560 | 2,776 | 8 |
| baby-bear poseidon2 | 59,408 | 55,000 | 8 |
| koala-bear | 3,072 | 2,192 | 8 |
| koala-bear poseidon2 | 48,632 | 44,056 | 8 |
| goldilocks | 39,312 | 38,344 | 8 |
| goldilocks poseidon2 | 70,904 | 65,400 | 2,312 |

| function | frame bytes |
|:--|--:|
| goldilocksext5_batch_inv | 728 |
| p2_goldilocks_w16_hash64 | 648 |
| p2_goldilocks_w12_hash64 | 616 |
| goldilocksext5_dot_product | 368 |
| (own frame) goldilocks::14Gol::try_inv | 344 |
| (own frame) goldilocks::14Gol::eval_poly | 320 |
| (own frame) poseidon2::permute | 288 |
| (own frame) goldilocks::dot_chunk | 280 |
| goldilocksext5_eval_poly | 248 |
| goldilocks_batch_inv | 232 |
| p2_babybear_w24_permute | 216 |
| p2_koalabear_w24_permute | 216 |
| p2_m31_w24_permute | 216 |
| goldilocksext5_dot_base | 200 |
| p2_goldilocks_w16_permute | 200 |
| (own frame) decic::5D::try_inv | 184 |
| goldilocksext2_batch_inv | 184 |
| p2_m31_w24_compress | 184 |
| goldilocksext5_mul | 176 |
| (own frame) poseidon2::add_col_reduce_init_partial | 160 |
| p2_babybear_w24_compress | 152 |
| p2_koalabear_w24_compress | 152 |
| (own frame) goldilocks::poseidon2::w16::ext_linear | 144 |
| decic_mul | 136 |
| goldilocks_dot_product | 136 |
| p2_goldilocks_w12_permute | 136 |
| p2_goldilocks_w16_compress | 136 |
| (own frame) goldilocks::ext5_dot_chunk | 128 |
| (own frame) goldilocks::poseidon2::w16::partial_step | 128 |
| goldilocksext2_dot_product | 128 |
| quintic_pow | 128 |
| (own frame) quintic::inv_f | 120 |
| p2_babybear_w16_compress | 120 |
| p2_babybear_w16_permute | 120 |
| p2_koalabear_w16_compress | 120 |
| p2_koalabear_w16_permute | 120 |
| (own frame) goldilocks::ext2_dot_coord_base | 112 |
| (own frame) goldilocks::ext2_dot_pair | 112 |
| (own frame) goldilocks::ext5_dot_coord_base | 112 |
| (own frame) goldilocks::ext5_dot_pair | 112 |
| babybearext4_batch_inv | 112 |
| koalabearext4_batch_inv | 112 |
| (own frame) goldilocks::10::eval_poly | 104 |
| p2_goldilocks_w12_compress | 104 |
| (own frame) baby_bear::12Ba::eval_poly | 96 |
| (own frame) goldilocks::14Go::eval_poly | 96 |
| (own frame) goldilocks::poseidon2::w12::ext_linear | 96 |
| (own frame) koala_bear::13Ko::eval_poly | 96 |
| babybearext4_eval_poly | 96 |
| decic_try_inv | 96 |
| goldilocksext2_dot_base | 96 |
| koalabearext4_eval_poly | 96 |
| babybearext4_dot_product | 88 |
| goldilocksext5_try_inv | 88 |
| koalabearext4_dot_product | 88 |
| (own frame) goldilocks::poseidon2::w12::partial_step | 80 |
| goldilocksext2_eval_poly | 80 |
| goldilocksext5_square | 80 |
| goldilocks_eval_poly | 72 |
| p2_babybear_w24_hash64 | 72 |
| p2_goldilocks_w8_compress | 72 |
| p2_goldilocks_w8_permute | 72 |
| p2_koalabear_w24_hash64 | 72 |
| (own frame) goldilocks::poseidon2::w8::ext_linear | 64 |
| (own frame) goldilocks::poseidon2::w8::partial_step | 64 |
| p2_babybear_w16_hash64 | 64 |
| p2_goldilocks_w8_hash64 | 64 |
| p2_koalabear_w16_hash64 | 64 |
| p2_m31_w24_hash64 | 64 |
| (own frame) poseidon2::full_round_carry | 48 |
| (own frame) poseidon2::partial_k2_last | 48 |
| goldilocks_sum | 48 |
| quintic_try_inv | 44 |
| babybear_batch_inv | 40 |
| decic_square | 40 |
| goldilocksext2_mul | 40 |
| koalabear_batch_inv | 40 |
| m31_batch_inv_in_place | 40 |
| (own frame) goldilocks::10::try_inv | 32 |
| (own frame) goldilocks::poseidon2::block4 | 32 |
| goldilocksext2_square | 32 |
| goldilocksext2_try_inv | 32 |
| m31_batch_inv | 32 |
| (own frame) baby_bear::poseidon2::w24::permute_lanes | 24 |
| babybearext4_try_inv | 24 |
| goldilocks_pow | 24 |
| koalabearext4_try_inv | 24 |
| qm31_mul | 24 |
| qm31_try_inv | 24 |
| (own frame) goldilocks::ext2_dot_chunk | 16 |
| (own frame) koala_bear::poseidon2::w24::permute_lanes | 16 |
| goldilocksext2_mul_base | 16 |
| goldilocksext5_mul_base | 16 |
| (own frame) koala_bear::poseidon2::w16::mix_all_cols | 8 |
| babybearext4_mul | 8 |
| goldilocksext5_from_le_bytes | 8 |
| koalabearext4_mul | 8 |
| quintic_mul | 8 |
