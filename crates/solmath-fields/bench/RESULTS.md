# solmath-fields: sBPF performance results

Every compute-unit (CU) figure in this file is **measured** in Mollusk from one unified run of `bench/run.sh`; none is estimated. Figures labelled *derived* are differences of two measured rows. The same figures appear in `results.json` (with the raw low and high step counts and CU totals behind each row), and `out/` holds the tab-separated outputs and instruction profiles of the run.

## How the figures were obtained

- Target `sbpfv3-solana-solana` (sBPF v3), Anza platform-tools v1.57 (`rustc 1.95.0-dev`, anza-xyz/rust `ae660768`), `opt-level = 3`, fat LTO, `codegen-units = 1`, `panic = "abort"`. Each table is built twice, once with `overflow-checks = false` and once with `overflow-checks = true`.
- Runner: `mollusk-svm` 0.17.1, loader v3. Each kernel runs an operation `n` times, and the reported figure is `(CU(n_hi) - CU(n_lo)) / ((n_hi - n_lo) * ops per step)` so program entry and setup cancel. The compute-unit limit is raised to 40,000,000 so that multiple Merkle paths fit in one run; per-operation differences are unaffected.
- Base-field and extension figures average a dependent chain of eight operations per loop step and include loads, stores and the amortised loop branch. Binary extension operations use `(x, y) <- (y, f(x, y))` so LLVM cannot hoist work on either operand. Every `neg` kernel passes its operand through `core::hint::black_box` to prevent folding; the derived negation table subtracts a measured `black_box` baseline.
- Round trips through bytes, `u32` or Montgomery form pass the encoded value through `black_box`, measuring encode, memory round trip and decode together.
- Inner products (`ip.*`) iterate with `zip` and add each product using the library's own field addition. Dedicated `dot_product`, `sum`, `eval_poly` and `batch_inv` kernels call the crate's slice APIs directly (1,000 elements for base-field `dot_product`, `sum` and `eval_poly`; 256 elements for Ext4 `dot_base` and `dot_product`; 64 elements for all `batch_inv` kernels and Ext4 `eval_poly`).
- "Hash of two 32-byte values" splits 64 bytes into 21 three-byte limbs and one one-byte limb (each below `2^24`, injective), then hashes them with the library's sponge (`hash(domain, &[F; 22])` for solmath-fields, `PaddingFreeSponge` for Plonky3). Byte splitting is included.
- Depth-20 Merkle path recomputes the root from a leaf, 20 siblings and an index, then compares with the stored root. solmath-fields calls `compress`, Plonky3 calls `TruncatedPermutation<_, 2, DIGEST, WIDTH>` (DIGEST 10 for M31 width 24, 8 otherwise), and the Aspis Pool row calls `merkle_node_compress_24_pool`.
- Instruction profiles come from Mollusk register traces (`runner` feature `trace`, `profile.py`): executed instructions of a high-`n` trace minus a low-`n` trace, classified by mnemonic from `llvm-objdump` and attributed to ELF symbols. Output: `out/profile.txt`.
- CU counts are deterministic for a given ELF. Adding or removing unrelated kernels changes code layout and moves individual rows by up to about 4 CU; every table below comes from one build.

### Revisions

| item | revision |
|:--|:--|
| solmath-fields `src/` | branch `solmath-fields-p3` at `f4c2508` (identical `src/` to `solmath-fields-final`; translation `Funs.lean` sha256 `04156584...`, `Types.lean` `d0195857...`) |
| Plonky3 | `p3-baby-bear`, `p3-koala-bear`, `p3-mersenne-31`, `p3-field`, `p3-poseidon2`, `p3-symmetric` 0.8.0 (crates.io; `bench/program/Cargo.lock`) |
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

The full `bench/run.sh` invocation for this file ran on `BUILD_HOST` in a memory-capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j2`), finishing in 162.56 s wall time with 519,756 KiB peak RSS and 0 swap. Every one of the 156 non-Plonky3 CU rows (all `solmath-fields`, Starkraft `447769e3`, `sbpf-stark-preview` `8a8839bb`, `risc0-core` 3.0.2, vendored Aspis Pool, and reference-kernel rows) matches commit `203f1cf` with zero CU differences in both overflow-check settings, leaving 230 measured rows per overflow-check setting. Across the 74 Plonky3 rows between 0.6.1 and 0.8.0, 71 rows are unchanged in both settings, `qm31.mul` moves from 374.12 to 378.12 CU (+1.07%) and `qm31.inv` moves from 1,854.25 to 1,856.25 CU (+0.11%) with overflow checks on only, and `qm31.square` is the only row that moves by more than 2%, dropping from 255.07 to 241.11 CU (-5.47%) with overflow checks off and from 301.70 to 272.73 CU (-9.60%) with overflow checks on after Plonky3 0.8.0 added `ext_square` via `binomial_square` on `Complex<F>`.

## Headline comparison

CU per operation; `a / b` is overflow-checks off / on, and a single figure means both settings agree within 0.5%.

| operation | solmath-fields (`ff2d420`) | solmath-fields (final) | Plonky3 0.8.0 | Starkraft | sbpf-stark-preview (`8a8839bb`) | risc0-core |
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
| QM31 mul | 80.0 | 79.4 / 78.9 | 314 / 378 |  | 605 |  |
| QM31 mul (`mul_karatsuba9`) |  |  |  |  | 461 |  |
| QM31 square | — | 44.0 | 241 / 273 |  |  |  |
| QM31 inverse | — | 190 | 1,386 / 1,856 |  |  |  |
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

The `sbpf-stark-preview` crate uses the same prime moduli, extension polynomials, tower basis order (`1, i, u, i*u` with `i^2 = -1` and `u^2 = 2 + i` for `Qm31`, and `1, X, X^2, X^3` modulo `X^4 - 11` for `BabyBear4`), and canonical `[0, p)` `u32` limb layout as `solmath-fields`. Its documented primary multiplication paths are `Qm31::mul_rank7` and `BabyBear4::mul_rank7`, shown on the `QM31 mul` and `BabyBear Ext4 mul` rows; its two reference multiplication routines (`mul_karatsuba9` and `mul_schoolbook`) appear immediately beneath them, and on sBPF `Qm31::mul_karatsuba9` (461 CU) executes faster than `Qm31::mul_rank7` (605 CU).

The vendored Aspis Pool width-24 permutation measures 29,826 / 33,184 CU and its depth-20 Merkle path measures 597,611 / 664,771 CU, against 8,575 and 172,592 CU for this crate.

None of the base-field, Ext4, QM31, Poseidon2, or batch/polynomial kernels in solmath-fields increases appreciably when overflow checks are enabled, because the hot arithmetic uses wrapping operations. Quintic and Decic also now use wrapping arithmetic and stay within ~2% across both overflow-check settings (for example, `quintic.mul` is 124 / 126 CU, `decic.mul` is 508 / 506 CU, `decic.inv` is 1,046 / 1,047 CU).

## Where we are not ahead

Every kernel that is slower than commit `ff2d420`, slower than Plonky3 0.8.0, Starkraft, or `sbpf-stark-preview` (`8a8839bb`), or tied with any of those comparators in either overflow-check setting is listed below. `solmath-fields` is ahead of `sbpf-stark-preview` on all seven of its exported operations in both overflow-check settings, and ahead of Plonky3 0.8.0 on 73 of 74 overlapping operations with overflow checks off and all 74 with overflow checks on.

| key | comparison | solmath-fields (off / on) | reference (off / on) | note |
|:--|:--|--:|--:|:--|
| `m31.neg` | Plonky3 0.8.0 | 7.62 / 7.62 (net 3.00 / 3.00) | 5.62 / 8.62 (net 1.00 / 4.00) | Plonky3 uses one xor when checks are off (non-canonical zero); ahead when checks are on |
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
| BabyBear Ext5 mul (ours) | 118 | 10.0 | 25.0 | 22.8 | 9.50 | 51.2 |
| BabyBear Ext5 square (ours) | 61.2 | 7.25 | 15.0 | 3.75 | 2.88 | 32.2 |
| BabyBear Ext5 frobenius (ours) | 9.62 | 4.00 | 4.00 | 0 | 0 | 1.62 |
| BabyBear Ext5 inverse (ours) | 374 | 76.0 | 103 | 43.0 | 26.0 | 126 |
| BabyBear Ext10 mul (ours) | 507 | 35.6 | 85.0 | 132 | 69.5 | 184 |
| BabyBear Ext10 square (ours) | 351 | 31.5 | 60.0 | 78.0 | 56.0 | 125 |
| BabyBear Ext10 inverse (ours) | 858 | 119 | 188 | 149 | 84.2 | 318 |
| KoalaBear Ext5 mul (ours) | 128 | 10.0 | 25.0 | 24.6 | 10.4 | 58.4 |
| KoalaBear Ext5 square (ours) | 71.2 | 10.0 | 15.0 | 3.88 | 3.38 | 39.0 |
| KoalaBear Ext5 frobenius (ours) | 65.1 | 5.00 | 20.0 | 3.50 | 2.50 | 34.1 |
| KoalaBear Ext5 inverse (ours) | 605 | 80.0 | 158 | 68.0 | 42.0 | 257 |
| KoalaBear Ext10 mul (ours) | 543 | 35.6 | 80.0 | 142 | 78.5 | 207 |
| KoalaBear Ext10 square (ours) | 380 | 37.0 | 60.0 | 72.2 | 56.6 | 154 |
| KoalaBear Ext10 inverse (ours) | 1,136 | 125 | 243 | 186 | 112 | 470 |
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

## Stack frames and heap

sBPF v3 gives each call a fixed 4,096-byte stack frame. `stack/` builds one non-inlined probe per public function (165 probes after adding the BabyBear and KoalaBear degree-5 and degree-10 extensions, generated by `stack/gen.py`); `stack.py` reads the lowest `[r10 - offset]` touched in each function's disassembly. The deepest frame across the 0.1.0 modules is **288 bytes** (`(own frame) poseidon2::permute`), and the deepest frame including the 0.2.0 extensions is **320 bytes** (`kb5_batch_inv`, followed by `bb5_batch_inv` at 304 bytes); no function approaches the 2 KiB warning threshold. A caller invoking a width-24 permutation through `compress` or `hash` uses at most 216 bytes of its own frame. Full list in `out/stack.tsv` and below.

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

The `baby-bear + poseidon2` and `koala-bear + poseidon2` ELFs grow relative to `ff2d420` (59,408 and 48,632 bytes against 26,264 and 25,848 bytes) because the fused round functions inline round constants as immediates in `.text` (`.rodata` drops from ~1.4 KiB to 8 bytes). The `m31` feature also compiles `Quintic` and `Decic`; they add nothing unless called.

## Full tables

Generated by `make_results.py` from `out/` (`out/TABLES.md`). `a / b` is overflow-checks off / on.

| key | operation | solmath-fields | Plonky3 0.8.0 | Starkraft stark-field | sbpf-stark-preview (8a8839bb) | risc0-core 3.0.2 | Aspis Pool (vendored) |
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
| `qm31.mul` | QM31 mul | 79.4 / 78.9 | 314 / 378 |  | 605 |  |  |
| `qm31.square` | QM31 square | 44.0 | 241 / 273 |  |  |  |  |
| `qm31.mul_base` | QM31 mul by M31 | 9.62 |  |  |  |  |  |
| `qm31.inv` | QM31 inverse | 190 | 1,386 / 1,856 |  |  |  |  |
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
| `bb.batch_inv` | BabyBear batch_inv, 64 elements | 1,395 |  |  |  |  |  |
| `bb.eval_poly` | BabyBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |
| `bb4.dot_base` | BabyBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |
| `bb4.dot_product` | BabyBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |
| `bb4.batch_inv` | BabyBear Ext4 batch_inv, 64 elements | 7,352 |  |  |  |  |  |
| `bb4.eval_poly` | BabyBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |
| `kb.batch_inv` | KoalaBear batch_inv, 64 elements | 1,395 |  |  |  |  |  |
| `kb.eval_poly` | KoalaBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |
| `kb4.dot_base` | KoalaBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |
| `kb4.dot_product` | KoalaBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |
| `kb4.batch_inv` | KoalaBear Ext4 batch_inv, 64 elements | 7,289 |  |  |  |  |  |
| `kb4.eval_poly` | KoalaBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |
| `bb5.add` | BabyBear Ext5 add | 20.4 | 36.5 / 62.3 |  |  |  |  |
| `bb5.sub` | BabyBear Ext5 sub | 22.1 | 59.4 |  |  |  |  |
| `bb5.neg` | BabyBear Ext5 neg incl. black_box | 32.8 |  |  |  |  |  |
| `bb5.mul` | BabyBear Ext5 mul | 118 | 295 / 375 |  |  |  |  |
| `bb5.square` | BabyBear Ext5 square | 61.2 | 216 / 242 |  |  |  |  |
| `bb5.mul_base` | BabyBear Ext5 mul by base | 11.9 |  |  |  |  |  |
| `bb5.frobenius` | BabyBear Ext5 frobenius | 9.62 | 85.8 |  |  |  |  |
| `bb5.inv` | BabyBear Ext5 inverse | 374 | 1,976 / 2,573 |  |  |  |  |
| `bb5.bytes` | BabyBear Ext5 to/from_le_bytes round trip | 27.8 |  |  |  |  |  |
| `bb5.dot_base` | BabyBear Ext5 dot_base, 256 terms | 6,141 |  |  |  |  |  |
| `bb5.dot_product` | BabyBear Ext5 dot_product, 256 terms | 35,305 |  |  |  |  |  |
| `bb5.batch_inv` | BabyBear Ext5 batch_inv, 64 elements | 27,103 |  |  |  |  |  |
| `bb5.eval_poly` | BabyBear Ext5 eval_poly, 64 terms | 8,646 |  |  |  |  |  |
| `bb5.mul_add` | BabyBear Ext5 mul_add | 130 / 129 |  |  |  |  |  |
| `bb5.mul_double` | BabyBear Ext5 mul_double | 125 |  |  |  |  |  |
| `bb10.add` | BabyBear Ext10 add | 43.8 |  |  |  |  |  |
| `bb10.sub` | BabyBear Ext10 sub | 71.4 |  |  |  |  |  |
| `bb10.neg` | BabyBear Ext10 neg incl. black_box | 53.9 |  |  |  |  |  |
| `bb10.mul` | BabyBear Ext10 mul | 507 |  |  |  |  |  |
| `bb10.square` | BabyBear Ext10 square | 351 |  |  |  |  |  |
| `bb10.mul_base` | BabyBear Ext10 mul by base | 27.1 |  |  |  |  |  |
| `bb10.mul_f` | BabyBear Ext10 mul by Ext5 | 270 |  |  |  |  |  |
| `bb10.inv` | BabyBear Ext10 inverse | 858 |  |  |  |  |  |
| `bb10.bytes` | BabyBear Ext10 to/from_le_bytes round trip | 51.6 |  |  |  |  |  |
| `bb10.dot_f` | BabyBear Ext10 dot_f, 64 terms | 18,742 |  |  |  |  |  |
| `bb10.dot_product` | BabyBear Ext10 dot_product, 64 terms | 31,044 |  |  |  |  |  |
| `bb10.batch_inv` | BabyBear Ext10 batch_inv, 64 elements | 57,246 |  |  |  |  |  |
| `bb10.dot_base` | BabyBear Ext10 dot_base, 64 terms | 4,995 |  |  |  |  |  |
| `bb10.mul_add` | BabyBear Ext10 mul_add | 532 |  |  |  |  |  |
| `kb5.add` | KoalaBear Ext5 add | 20.4 | 37.2 / 62.6 |  |  |  |  |
| `kb5.sub` | KoalaBear Ext5 sub | 24.1 | 58.9 / 60.0 |  |  |  |  |
| `kb5.neg` | KoalaBear Ext5 neg incl. black_box | 32.8 |  |  |  |  |  |
| `kb5.mul` | KoalaBear Ext5 mul | 128 | 324 / 444 |  |  |  |  |
| `kb5.square` | KoalaBear Ext5 square | 71.2 | 272 / 338 |  |  |  |  |
| `kb5.mul_base` | KoalaBear Ext5 mul by base | 11.9 |  |  |  |  |  |
| `kb5.frobenius` | KoalaBear Ext5 frobenius | 65.1 | 143 / 156 |  |  |  |  |
| `kb5.inv` | KoalaBear Ext5 inverse | 605 | 2,444 / 3,128 |  |  |  |  |
| `kb5.bytes` | KoalaBear Ext5 to/from_le_bytes round trip | 27.8 |  |  |  |  |  |
| `kb5.dot_base` | KoalaBear Ext5 dot_base, 256 terms | 6,141 |  |  |  |  |  |
| `kb5.dot_product` | KoalaBear Ext5 dot_product, 256 terms | 35,318 |  |  |  |  |  |
| `kb5.batch_inv` | KoalaBear Ext5 batch_inv, 64 elements | 30,217 |  |  |  |  |  |
| `kb5.eval_poly` | KoalaBear Ext5 eval_poly, 64 terms | 8,461 |  |  |  |  |  |
| `kb5.mul_add` | KoalaBear Ext5 mul_add | 134 |  |  |  |  |  |
| `kb5.mul_double` | KoalaBear Ext5 mul_double | 136 |  |  |  |  |  |
| `kb10.add` | KoalaBear Ext10 add | 43.4 |  |  |  |  |  |
| `kb10.sub` | KoalaBear Ext10 sub | 71.6 |  |  |  |  |  |
| `kb10.neg` | KoalaBear Ext10 neg incl. black_box | 53.9 |  |  |  |  |  |
| `kb10.mul` | KoalaBear Ext10 mul | 543 |  |  |  |  |  |
| `kb10.square` | KoalaBear Ext10 square | 380 |  |  |  |  |  |
| `kb10.mul_base` | KoalaBear Ext10 mul by base | 27.2 |  |  |  |  |  |
| `kb10.mul_f` | KoalaBear Ext10 mul by Ext5 | 294 |  |  |  |  |  |
| `kb10.inv` | KoalaBear Ext10 inverse | 1,136 |  |  |  |  |  |
| `kb10.bytes` | KoalaBear Ext10 to/from_le_bytes round trip | 51.5 |  |  |  |  |  |
| `kb10.dot_f` | KoalaBear Ext10 dot_f, 64 terms | 20,529 |  |  |  |  |  |
| `kb10.dot_product` | KoalaBear Ext10 dot_product, 64 terms | 32,591 |  |  |  |  |  |
| `kb10.batch_inv` | KoalaBear Ext10 batch_inv, 64 elements | 62,917 |  |  |  |  |  |
| `kb10.dot_base` | KoalaBear Ext10 dot_base, 64 terms | 4,989 |  |  |  |  |  |
| `kb10.mul_add` | KoalaBear Ext10 mul_add | 579 |  |  |  |  |  |

Reference kernels (not library code):

| key | kernel | CU (checks off / on) |
|:--|:--|--:|
| `bb.mul_monty_inline` | BabyBear inline Montgomery mul | 11.0 / 11.0 |
| `kb.mul_monty_inline` | KoalaBear inline Montgomery mul | 11.0 / 11.0 |
| `baseline.black_box` | black_box of a 4-byte value (neg baseline) | 4.62 / 4.62 |
| `baseline.black_box16` | black_box of a 16-byte value (QM31 neg baseline) | 7.12 / 7.12 |

Negation net of the `black_box` that keeps the chain from folding (derived: measured row minus measured baseline row):

| key | library | net CU (checks off / on) |
|:--|:--|--:|
| `m31.neg` | solmath-fields | 3.00 / 3.00 |
| `m31.neg` | Plonky3 0.8.0 | 1.00 / 4.00 |
| `qm31.neg` | solmath-fields | 15.50 / 16.00 |
| `bb.neg` | solmath-fields | 3.00 / 3.00 |
| `bb.neg` | Plonky3 0.8.0 | 4.13 / 4.13 |
| `bb.neg` | Starkraft stark-field | 4.13 / 4.13 |
| `kb.neg` | solmath-fields | 3.00 / 3.00 |
| `kb.neg` | Plonky3 0.8.0 | 4.13 / 4.13 |
| `bb5.neg` | solmath-fields | 28.13 / 28.13 |
| `bb10.neg` | solmath-fields | 49.26 / 49.26 |
| `kb5.neg` | solmath-fields | 28.13 / 28.13 |
| `kb10.neg` | solmath-fields | 49.26 / 49.26 |

| features | ELF bytes | .text bytes | .rodata bytes |
|:--|--:|--:|--:|
| none | 800 | 16 | 8 |
| m31 | 2,944 | 2,072 | 8 |
| m31 poseidon2 | 17,560 | 14,800 | 864 |
| baby-bear | 3,560 | 2,776 | 8 |
| baby-bear poseidon2 | 59,408 | 55,000 | 8 |
| koala-bear | 3,072 | 2,192 | 8 |
| koala-bear poseidon2 | 48,632 | 44,056 | 8 |

| function | frame bytes |
|:--|--:|
| kb5_batch_inv | 320 |
| bb5_batch_inv | 304 |
| (own frame) poseidon2::permute | 288 |
| (own frame) koala_bear::decic::5D::try_inv | 216 |
| p2_babybear_w24_permute | 216 |
| p2_koalabear_w24_permute | 216 |
| p2_m31_w24_permute | 216 |
| (own frame) decic::5D::try_inv | 184 |
| p2_m31_w24_compress | 184 |
| (own frame) baby_bear::decic::5D::try_inv | 176 |
| kb10_mul | 168 |
| (own frame) poseidon2::add_col_reduce_init_partial | 160 |
| p2_babybear_w24_compress | 152 |
| p2_koalabear_w24_compress | 152 |
| (own frame) koala_bear::quintic::7Q::eval_poly | 144 |
| kb5_pow | 144 |
| (own frame) baby_bear::quintic::7Q::eval_poly | 136 |
| (own frame) koala_bear::quintic::inv_f | 136 |
| decic_mul | 136 |
| bb10_mul | 128 |
| bb5_pow | 128 |
| quintic_pow | 128 |
| (own frame) quintic::inv_f | 120 |
| bb5_eval_poly | 120 |
| kb5_dot_product | 120 |
| kb5_eval_poly | 120 |
| p2_babybear_w16_compress | 120 |
| p2_babybear_w16_permute | 120 |
| p2_koalabear_w16_compress | 120 |
| p2_koalabear_w16_permute | 120 |
| babybearext4_batch_inv | 112 |
| koalabearext4_batch_inv | 112 |
| (own frame) baby_bear::12Ba::eval_poly | 96 |
| (own frame) koala_bear::13Ko::eval_poly | 96 |
| babybearext4_eval_poly | 96 |
| decic_try_inv | 96 |
| koalabearext4_eval_poly | 96 |
| babybearext4_dot_product | 88 |
| koalabearext4_dot_product | 88 |
| p2_babybear_w24_hash64 | 72 |
| p2_koalabear_w24_hash64 | 72 |
| p2_babybear_w16_hash64 | 64 |
| p2_koalabear_w16_hash64 | 64 |
| p2_m31_w24_hash64 | 64 |
| (own frame) poseidon2::full_round_carry | 48 |
| (own frame) poseidon2::partial_k2_last | 48 |
| quintic_try_inv | 44 |
| babybear_batch_inv | 40 |
| decic_square | 40 |
| koalabear_batch_inv | 40 |
| m31_batch_inv_in_place | 40 |
| m31_batch_inv | 32 |
| (own frame) baby_bear::poseidon2::w24::permute_lanes | 24 |
| babybearext4_try_inv | 24 |
| koalabearext4_try_inv | 24 |
| qm31_mul | 24 |
| qm31_try_inv | 24 |
| (own frame) koala_bear::poseidon2::w24::permute_lanes | 16 |
| (own frame) koala_bear::poseidon2::w16::mix_all_cols | 8 |
| babybearext4_mul | 8 |
| koalabearext4_mul | 8 |
| quintic_mul | 8 |
