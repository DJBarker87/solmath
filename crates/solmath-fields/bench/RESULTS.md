# solmath-fields: sBPF performance results

Every compute-unit (CU) figure in this file is **measured** in Mollusk from one unified run of `bench/run.sh`; none is estimated. Figures labelled *derived* are differences of two measured rows. The same figures appear in `results.json` (with the raw low and high step counts and CU totals behind each row), and `out/` holds the tab-separated outputs, instruction profiles, and the `0.2.0` facts sheet (`out/facts-0.2.0.md`).

## How the figures were obtained

- Target `sbpfv3-solana-solana (sBPF v3)`, ae660768afd467d131776918a1627e18920b230c (Anza platform-tools v1.57; anza-xyz/rust commit) (`rustc 1.95.0-dev (ae660768a 2026-08-17)`), `opt-level 3, lto fat, codegen-units 1, panic abort`. Each table is built twice, once with `overflow-checks = false` and once with `overflow-checks = true`.
- Runner: `mollusk-svm` 0.17.1, loader v3. Each kernel runs an operation `n` times, and the reported figure is `(CU(n_hi) - CU(n_lo)) / ((n_hi - n_lo) * ops per step)` so program entry and setup cancel. The compute-unit limit is raised to 40,000,000 so that multiple Merkle paths fit in one run; per-operation differences are unaffected.
- Base-field and extension figures average a dependent chain of eight operations per loop step and include loads, stores and the amortised loop branch. Binary extension operations use `(x, y) <- (y, f(x, y))` so LLVM cannot hoist work on either operand. Every `neg` kernel passes its operand through `core::hint::black_box` to prevent folding; the derived negation table subtracts a measured `black_box` baseline.
- Round trips through bytes, `u32`, `u64` or Montgomery form pass the encoded value through `black_box`, measuring encode, memory round trip and decode together.
- Inner products (`ip.*`) iterate with `zip` and add each product using the library's own field addition. Dedicated `dot_product`, `sum`, `eval_poly`, `batch_inv` and `batch_inv_into` kernels call the crate's slice APIs directly (1,000 elements for base-field `dot_product`, `sum` and `eval_poly`; 256 elements for Ext4, Ext5 and Goldilocks Ext2/Ext5 `dot_base` and `dot_product`; 64 elements for all `batch_inv` / `batch_inv_into`, degree-10 dots, and extension `eval_poly`).
- "Hash of two 32-byte values" splits 64 bytes into 21 three-byte limbs and one one-byte limb (31-bit fields) or 9 seven-byte limbs and one one-byte limb (Goldilocks), each injective, then hashes them with the library's sponge (`hash(domain, &limbs)` for `solmath-fields`, `PaddingFreeSponge` for Plonky3). Byte splitting is included.
- Depth-20 Merkle path recomputes the root from a leaf, 20 siblings and an index, then compares with the stored root. Raw `merkle20` rows call `compress` (or Plonky3 `TruncatedPermutation`); `merkle20_verify` rows call each layout's `merkle::verify_path` including the depth and index-bounds checks.
- Instruction profiles come from Mollusk register traces (`runner` feature `trace`, `profile.py`): executed instructions of a high-`n` trace minus a low-`n` trace, classified by mnemonic from `llvm-objdump` and attributed to ELF symbols. Output: `out/profile.txt`.
- CU counts are deterministic for a given ELF. Adding or removing unrelated kernels changes code layout and moves individual rows by up to a few percent; every table below comes from one build.

### Revisions

| item | revision |
|:--|:--|
| solmath-fields `src/` | unreleased `0.2.0` at `154e3f7` (translation `Funs.lean` sha256 `bca92599...`, `Types.lean` `ac34a8f1...`) |
| Plonky3 | `p3-baby-bear`, `p3-goldilocks`, `p3-koala-bear`, `p3-mersenne-31`, `p3-field`, `p3-poseidon2`, `p3-symmetric` 0.8.0 (crates.io; `bench/program/Cargo.lock`) |
| Starkraft | `stark-field` from github.com/blueshift-gg/starkraft rev `447769e3bcf8faa72374bd6f17f6032a1df48454`, MIT licence; dependency of the bench program only, nothing copied into the crate |
| sbpf-stark-preview | `sbpf-stark-preview` from github.com/Impius-Lab/sbpf-zk-bilinear rev `8a8839bb91c61b7afa2a813e6a27468b867ce688`, MIT OR Apache-2.0 licence; dependency of the bench program and runner only, nothing copied into the crate |
| risc0-core | 3.0.2 (crates.io) |
| Aspis Pool permutation | `permute24_pool`, helpers and `merkle_node_compress_24_pool`, vendored verbatim in `bench/program/src/aspis_pool_w24.rs` from public Aspis main `0313798f83b01c4b0bf468e8a402b617ec88c245` |
| ed25519-pokos | `solana-ed25519-pokos-verifier` from github.com/solana-program/ed25519-pokos-program rev `7dfab6fd35a6d69329cfbbc234346fb974274001`, Apache-2.0 licence; dependency of the bench program and runner only, nothing copied |
| aten-constraints | `aten-constraints` from github.com/kaylum54/aten rev `a9401253150da7bccd3df85391e709e55ee5ed75`, Apache-2.0 licence; dependency of the bench program and runner only, nothing copied |
| zqash-core | `zqash-core` (`features = ["bench-sets"]`) from github.com/Zqashxyz/zqash rev `ad3ab6f2f71e1062d3efe91244be647eeeed9cbd`, MIT licence; dependency of the bench program and runner only, nothing copied |
| audren-stark-core | `audren-stark-core` (`default-features = false`) from github.com/audren-xyz/audren rev `9192e4a0a5a5117593654e7ddfefcceb3f618810`, Apache-2.0 licence; dependency of the bench program and runner only, nothing copied |
| zk9-withdraw-arith | `work/solana-beta-withdraw-v1/crates/arithmetic/src/field.rs` from github.com/cryptoghost1ng/zk9-solana-pq-reference rev `848c8bee50fada04f5ac68be93565cf81c4356a3`, Apache-2.0 licence; copied unmodified under `bench/third_party/zk9/` with `LICENSE` and `NOTICE` |
| murkl | github.com/exidz/murkl rev `e13c5f97a57b0ddf28829ea50ff7cd5264c469f8`: skipped (`programs/stark-verifier` is an Anchor 0.30 program with no `license` field in its `Cargo.toml` and no `LICENSE` file in the repository) |
| host runner toolchain | `nightly-2026-06-01` with `--ignore-rust-version`; the host runner toolchain does not affect sBPF CU counts |

### Commands

```
SOURCE_REVISION=154e3f79dbc8327473e605f25d68fc1e9b32102b RUNNER_TOOLCHAIN=nightly-2026-06-01 RUNNER_FLAGS=--ignore-rust-version bench/run.sh PLATFORM_TOOLS_DIR
bench/cu.sh PLATFORM_TOOLS_DIR false|true
(cd bench/runner && cargo +nightly-2026-06-01 test --release --locked -j2 --ignore-rust-version)
```

The full `bench/run.sh` run for this file executed on `BUILD_HOST` in a memory-capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j2`), finishing in 125.61 s wall time with 329,504 KiB peak RSS with the two runner binaries already built (their build: 284.68 s, 516,540 KiB; 504 measured CU rows per overflow-check setting, 9 ELF size builds, 334 stack probes, 80 instruction profiles). All 6 comparator differential tests in `bench/runner` passed (4.44 s wall time, 267,824 KiB peak RSS).

## Headline comparison

CU per operation; `a / b` is overflow-checks off / on, and a single figure means both settings agree within 0.5%.

| operation | solmath-fields | wide | Plonky3 0.8.0 | Starkraft | sbpf-stark-preview | risc0-core | ed25519-pokos | aten-constraints | zqash-core | audren-stark-core | zk9-withdraw-arith |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| M31 add | 3.12 |  | 7.86 |  |  |  |  |  |  |  |  |
| M31 sub | 3.88 |  | 7.76 / 10.8 |  |  |  |  |  |  |  |  |
| M31 neg incl. black_box | 6.62 |  | 5.62 / 8.62 |  |  |  |  |  |  |  |  |
| M31 mul | 2.88 | 2.62 | 12.8 |  |  |  |  |  |  |  |  |
| M31 reduce(u64) incl. one xor | 2.88 |  |  |  | 11.2 / 12.2 |  |  |  |  |  |  |
| M31 inverse | 89.6 |  | 1,027 / 1,452 |  |  |  |  |  |  |  |  |
| QM31 add | 16.1 |  | 33.8 / 37.2 |  | 55.0 / 54.5 |  |  | 29.1 / 41.9 |  |  |  |
| QM31 sub | 14.9 / 15.0 |  | 44.7 / 52.9 |  |  |  |  | 26.2 / 51.0 |  |  |  |
| QM31 neg incl. black_box | 18.6 / 18.9 |  |  |  |  |  |  | 27.0 / 38.5 |  |  |  |
| QM31 mul | 79.4 / 78.9 |  | 314 / 378 |  | 605 |  |  | 281 / 379 |  |  |  |
| QM31 mul (`mul_karatsuba9`) |  |  |  |  | 461 |  |  |  |  |  |  |
| QM31 square | 44.0 |  | 241 / 273 |  |  |  |  | 244 / 347 |  |  |  |
| QM31 inverse | 190 |  | 1,386 / 1,856 |  |  |  |  | 1,294 / 1,376 |  |  |  |
| BabyBear add | 3.12 |  | 6.36 / 9.36 | 5.88 / 6.88 |  | 6.36 |  |  |  |  | 5.88 |
| BabyBear sub | 3.88 |  | 8.02 | 6 / 7 |  |  |  |  |  |  | 5.88 |
| BabyBear mul | 2.88 | 2.62 | 13.9 | 2.88 / 3 |  | 11.3 / 16.4 |  |  |  |  | 2.88 |
| BabyBear inverse | 88.6 |  | 970 / 1,322 | 463 |  | 933 / 1,238 |  |  |  |  | 529 |
| BabyBear Ext4 add | 16.0 | 14.1 | 28.0 / 46.6 | 28.2 / 42.6 | 24.1 | 23.7 / 27.8 |  |  |  |  |  |
| BabyBear Ext4 sub | 15.0 | 13.0 | 44.7 | 26.9 / 28.3 |  |  |  |  |  |  |  |
| BabyBear Ext4 mul | 68.5 | 67.5 / 68.5 | 182 / 244 | 71.8 | 983 | 332 / 403 |  |  |  |  |  |
| BabyBear Ext4 square | 38.8 | 37.8 | 144 / 173 | 46.9 / 47.4 |  |  |  |  |  |  |  |
| BabyBear Ext4 inverse | 171 |  | 1,358 / 1,848 | 649 / 788 |  | 1,326 / 1,712 |  |  |  |  |  |
| BabyBear Ext5 mul | 118 |  | 295 / 376 |  |  |  |  |  |  |  |  |
| BabyBear Ext5 square | 61.2 |  | 216 / 242 |  |  |  |  |  |  |  |  |
| BabyBear Ext5 inverse | 374 |  | 1,976 / 2,573 |  |  |  |  |  |  |  |  |
| BabyBear Ext10 mul | 507 |  |  |  |  |  |  |  |  |  |  |
| BabyBear Ext10 inverse | 858 |  |  |  |  |  |  |  |  |  |  |
| BabyBear Ext8 mul |  |  |  |  |  |  |  |  |  |  | 1,302 / 1,366 |
| KoalaBear add | 3.12 |  | 6.2 / 9.2 |  |  |  |  |  |  | 4.89 |  |
| KoalaBear sub | 3.88 |  | 8.18 |  |  |  |  |  |  | 5.87 |  |
| KoalaBear mul | 2.88 | 2.62 | 13.9 |  |  |  |  |  | 2.62 | 10.9 |  |
| KoalaBear inverse | 88.6 |  | 1,038 / 1,468 |  |  |  |  |  | 371 / 311 | 385 |  |
| KoalaBear Ext4 add | 16.0 | 14.1 | 28.0 / 46.6 |  |  |  | 18.0 / 37.0 |  |  | 27.0 |  |
| KoalaBear Ext4 sub | 15.0 | 13.0 | 44.7 |  |  |  | 17.1 / 14.9 |  |  | 26.5 |  |
| KoalaBear Ext4 mul | 68.5 | 67.5 / 68.0 | 182 / 244 |  |  |  | 67.5 / 79.8 |  |  | 145 |  |
| KoalaBear Ext4 mul by base | 9.62 | 8.62 |  |  |  |  | 8.88 / 8.62 |  |  | 42.6 |  |
| KoalaBear Ext4 square | 38.8 | 37.8 | 144 / 173 |  |  |  |  |  |  | 103 |  |
| KoalaBear Ext4 inverse | 170 |  | 1,359 / 1,853 |  |  |  |  |  |  | 754 |  |
| KoalaBear Ext5 add | 20.4 |  | 37.2 / 61.6 |  |  |  |  |  | 34.5 |  |  |
| KoalaBear Ext5 sub | 24.1 |  | 58.9 / 59.4 |  |  |  |  |  | 39.5 / 47.5 |  |  |
| KoalaBear Ext5 mul | 128 |  | 324 / 443 |  |  |  |  |  | 144 / 248 |  |  |
| KoalaBear Ext5 mul by base | 11.9 |  |  |  |  |  |  |  | 11.9 |  |  |
| KoalaBear Ext5 square | 71.2 |  | 272 / 338 |  |  |  |  |  |  |  |  |
| KoalaBear Ext5 inverse | 605 |  | 2,444 / 3,128 |  |  |  |  |  | 4,955 / 27,109 |  |  |
| KoalaBear Ext5 dot_base (256 terms) | 6,141 |  |  |  |  |  |  |  | 7,853 / 13,423 |  |  |
| KoalaBear Ext10 mul | 543 |  |  |  |  |  |  |  |  |  |  |
| KoalaBear Ext10 inverse | 1,136 |  |  |  |  |  |  |  |  |  |  |
| KoalaBear Ext8 mul |  |  |  |  |  |  |  |  | 968 / 4,985 |  |  |
| KoalaBear 1,000-term `dot_product` | 4,905 |  |  |  |  |  |  |  |  | 5,772 |  |
| KoalaBear Ext4 `dot_base` (256 terms) | 4,860 |  |  |  |  |  |  |  |  | 7,952 / 8,084 |  |
| Goldilocks add | 6.68 |  | 15.5 / 13.6 |  |  |  |  |  |  |  |  |
| Goldilocks sub | 4.24 |  | 7.12 |  |  |  |  |  |  |  |  |
| Goldilocks mul | 41.3 |  | 64.9 / 69.5 |  |  |  |  |  |  |  |  |
| Goldilocks square | 33.4 |  | 63.6 / 68.5 |  |  |  |  |  |  |  |  |
| Goldilocks inverse | 2,567 |  | 1,632 / 3,018 |  |  |  |  |  |  |  |  |
| Goldilocks Ext2 mul | 171 |  | 332 / 355 |  |  |  |  |  |  |  |  |
| Goldilocks Ext2 square | 133 |  | 276 / 289 |  |  |  |  |  |  |  |  |
| Goldilocks Ext2 inverse | 2,758 |  | 1,957 / 3,374 |  |  |  |  |  |  |  |  |
| Goldilocks Ext5 mul | 969 |  | 1,910 / 1,961 |  |  |  |  |  |  |  |  |
| Goldilocks Ext5 square | 645 |  | 1,186 / 1,225 |  |  |  |  |  |  |  |  |
| Goldilocks Ext5 inverse | 5,564 |  | 7,024 / 8,525 |  |  |  |  |  |  |  |  |
| M31 Poseidon2 width 24 | 8,575 |  | 35,281 / 37,811 |  |  |  |  |  |  |  |  |
| BabyBear Poseidon2 width 16 | 4,624 |  | 19,292 / 20,960 |  |  |  |  |  |  |  |  |
| BabyBear Poseidon2 width 24 | 8,224 |  | 36,607 / 40,316 |  |  |  |  |  |  |  |  |
| BabyBear Poseidon2 width 32 |  |  | 60,038 / 65,051 |  |  |  |  |  |  |  |  |
| KoalaBear Poseidon2 width 16 | 4,823 |  | 18,115 / 20,750 |  |  |  |  |  | 6,854 / 10,756 |  |  |
| KoalaBear Poseidon2 width 24 | 7,680 |  | 31,747 / 35,772 |  |  |  |  |  |  |  |  |
| KoalaBear Poseidon2 width 32 |  |  | 51,818 / 56,999 |  |  |  |  |  |  | 29,341 / 52,592 |  |
| Goldilocks Poseidon2 width 8 | 19,606 |  | 33,768 / 36,257 |  |  |  |  |  |  |  |  |
| Goldilocks Poseidon2 width 12 | 27,768 |  | 48,148 / 51,481 |  |  |  |  |  |  |  |  |
| Goldilocks Poseidon2 width 16 | 36,336 |  | 63,225 / 67,753 |  |  |  |  |  |  |  |  |

The vendored Aspis Pool width-24 permutation measures 29,826 / 33,184 CU and its depth-20 Merkle path measures 597,611 / 664,771 CU, against 8,575 and 172,592 CU for `solmath-fields` (172,541 CU via `poseidon2::merkle::verify_path`).

## Where a comparator is ahead or tied

Across 138 overlapping operations against the fastest comparator on each key (see `out/facts-0.2.0.md` for full standings and measured instruction profiles):

- Including `solmath-fields (wide)`: `overflow-checks = false` has **125 ahead, 10 tied, 3 behind**; `overflow-checks = true` has **128 ahead, 10 tied, 0 behind**.
- Packed `solmath-fields` only: `overflow-checks = false` has **123 ahead, 9 tied, 6 behind**; `overflow-checks = true` has **126 ahead, 9 tied, 3 behind**.

Every operation where any comparator is ahead in either setting:

| key | comparator | packed (off / on) | wide (off / on) | comparator (off / on) | instruction-level reason |
|:--|:--|--:|--:|--:|:--|
| `m31.neg` | Plonky3 0.8.0 | 6.62 / 6.62 (net 2.00 / 2.00) | — | 5.62 / 8.62 (net 1.00 / 4.00) | Plonky3 computes `P ^ x` with checks off, omitting `mod64` (-1.00 CU) by returning non-canonical `P` on zero; `solmath-fields` keeps canonical zero and leads by 2.00 CU with checks on |
| `gl.inv` | Plonky3 0.8.0 | 2,566.62 / 2,566.62 | — | 1,632.12 / 3,017.62 | Fixed Fermat chain `a^(p-2)` (369 `mul`) vs Plonky3 binary GCD (21 `mul`, 317 branches); with checks on, Plonky3 adds 1,385.50 CU of overflow branches and trails by 451.00 CU |
| `gl2.inv` | Plonky3 0.8.0 | 2,758.25 / 2,758.25 | — | 1,957.25 / 3,373.75 | Extension wrapper is faster than Plonky3 (189.00 vs 474.50 CU), so checks-off gap comes solely from base `gl.inv`; with checks on, `solmath-fields` leads by 615.50 CU |
| `kb.mul` | `zqash-core` | 2.88 / 2.88 | 2.62 / 2.62 | 2.62 / 2.62 | `u32` packing adds 2 `lsh64; rsh64` header shifts per 8-op step (+0.25 CU); `KoalaBear::mul_wide` ties at 2.62 / 2.62 |
| `kb4.mul` | `ed25519-pokos` | 68.50 / 68.50 | 67.50 / 68.00 | 67.50 / 79.75 | `[u64; 4]` avoids 16 `lsh64; rsh64` header shifts (-1.00 CU off; +12.25 CU slower on); `KoalaBearExt4Wide::mul` ties off and leads by 11.75 CU on |
| `kb4.mul_base` | `ed25519-pokos` | 9.62 / 9.62 | 8.62 / 8.62 | 8.88 / 8.62 | `[u64; 4]` avoids 8 `lsh64; rsh64` header shifts; `KoalaBearExt4Wide::mul_base` leads off and ties on |
| `kb4.sub` | `ed25519-pokos` | 15.00 / 15.00 | 13.00 / 13.00 | 17.07 / 14.88 | Conditional subtract on `[u64; 4]` averages 3.5 insns/limb in `oc-true` (-0.12 CU vs packed on, +2.07 CU slower off); `KoalaBearExt4Wide::sub` leads in both settings |

## Instruction profile of the hot paths

From `out/profile.txt` (executed instructions per operation, `overflow-checks = false`):

| kernel | CU | mod64 | mul64 | load | store | other ALU, mov, branch, call |
|:--|--:|--:|--:|--:|--:|--:|
| M31 Poseidon2 w24 (ours) | 8,575 | 1,155 | 653 | 1,354 | 737 | 4,676 |
| BabyBear Poseidon2 w16 (ours) | 4,624 | 916 | 720 | 474 | 474 | 2,040 |
| BabyBear Poseidon2 w24 (ours) | 8,224 | 1,572 | 1,272 | 934 | 917 | 3,529 |
| KoalaBear Poseidon2 w16 (ours) | 4,823 | 760 | 536 | 579 | 579 | 2,369 |
| KoalaBear Poseidon2 w24 (ours) | 7,680 | 1,198 | 890 | 1,003 | 960 | 3,629 |
| Goldilocks Poseidon2 w8 (ours) | 19,586 | 0 | 1,915 | 788 | 662 | 16,221 |
| Goldilocks Poseidon2 w8 (Plonky3 0.8.0) | 33,788 | 0 | 2,430 | 1,660 | 1,291 | 28,407 |
| Goldilocks Poseidon2 w12 (ours) | 27,749 | 0 | 2,685 | 1,235 | 1,036 | 22,793 |
| Goldilocks Poseidon2 w12 (Plonky3 0.8.0) | 48,154 | 0 | 3,364 | 2,664 | 1,907 | 40,219 |
| Goldilocks Poseidon2 w16 (ours) | 36,320 | 0 | 3,477 | 2,090 | 1,645 | 29,108 |
| Goldilocks Poseidon2 w16 (Plonky3 0.8.0) | 63,236 | 0 | 4,258 | 3,801 | 2,830 | 52,347 |
| BabyBear Ext4 mul (ours) | 68.5 | 7 | 19.0 | 7.88 | 3.75 | 30.9 |
| BabyBear Ext4 square (ours) | 38.8 | 6 | 12.0 | 0.38 | 0.25 | 20.1 |
| BabyBear Ext4 inverse (ours) | 171 | 49.0 | 59.0 | 7.12 | 6.62 | 49.6 |
| BabyBear Ext5 mul (ours) | 118 | 10.0 | 25.0 | 22.8 | 9.5 | 51.2 |
| BabyBear Ext10 mul (ours) | 507 | 35.6 | 85.0 | 132 | 69.5 | 184 |
| KoalaBear Ext5 mul (ours) | 128 | 10.0 | 25.0 | 24.6 | 10.4 | 58.4 |
| KoalaBear Ext10 mul (ours) | 543 | 35.6 | 80.0 | 142 | 78.5 | 207 |
| Goldilocks mul (ours) | 41.4 | 0 | 6 | 0.12 | 0 | 35.2 |
| Goldilocks mul (Plonky3 0.8.0) | 64.8 | 0 | 7 | 2.25 | 2.12 | 53.4 |
| Goldilocks inverse (ours) | 2,567 | 0 | 369 | 9 | 4 | 2,185 |
| Goldilocks Ext2 mul (ours) | 171 | 0 | 20.0 | 17.4 | 8.25 | 125 |
| Goldilocks Ext2 mul (Plonky3 0.8.0) | 332 | 0 | 33.0 | 15.2 | 12.9 | 271 |
| Goldilocks Ext5 mul (ours) | 969 | 0 | 113 | 180 | 41.0 | 635 |
| Goldilocks Ext5 mul (Plonky3 0.8.0) | 1,910 | 0 | 183 | 150 | 115 | 1,462 |
| Goldilocks Ext5 inverse (ours) | 5,564 | 0 | 724 | 451 | 192 | 4,196 |

## Stack frames and heap

sBPF v3 gives each call a fixed 4,096-byte stack frame. `stack/` builds one non-inlined probe per public function (230 generated probes plus non-inlined crate symbols: 334 symbols measured in `out/stack.tsv`); `stack.py` reads the lowest `[r10 - offset]` touched in each function's disassembly. The deepest frame across the merged crate is **800 bytes** (`bb5_batch_inv_into`, which holds the prefix products and norms of one 64-element chunk in two `[u32; 64]` arrays, followed by `goldilocksext5_batch_inv` at 728 bytes and `goldilocksext5_batch_inv_into` at 688 bytes); no function approaches the 2 KiB warning threshold or the 4,096-byte sBPF limit.

The crate is `no_std` with no `alloc` dependency: no function allocates, and every size probe links without a global allocator.

## Code size

`size/` is a minimal program whose entrypoint exercises every arithmetic operation of one field and its extensions (and, with `poseidon2`, the permutations, `hash` and `compress`) on instruction data, under the same release profile.

| features | ELF bytes | delta over empty program | .text bytes | .rodata bytes |
|:--|--:|--:|--:|--:|
| `none` | 800 | 0 | 16 | 8 |
| `m31` | 2,944 | 2,144 | 2,072 | 8 |
| `m31 poseidon2` | 17,560 | 16,760 | 14,800 | 864 |
| `baby-bear` | 3,560 | 2,760 | 2,776 | 8 |
| `baby-bear poseidon2` | 59,408 | 58,608 | 55,000 | 8 |
| `koala-bear` | 3,072 | 2,272 | 2,192 | 8 |
| `koala-bear poseidon2` | 48,592 | 47,792 | 44,056 | 8 |
| `goldilocks` | 39,312 | 38,512 | 38,344 | 8 |
| `goldilocks poseidon2` | 70,904 | 70,104 | 65,400 | 2,312 |

## Full tables

Generated by `make_results.py` from `out/` (`out/TABLES.md`). `a / b` is overflow-checks off / on.

| key | operation | solmath-fields | solmath-fields (wide) | Plonky3 0.8.0 | Starkraft stark-field | sbpf-stark-preview (8a8839bb) | risc0-core 3.0.2 | Aspis Pool (vendored) | ed25519-pokos (7dfab6fd) | aten-constraints (a9401253) | zqash-core (ad3ab6f2) | audren-stark-core (9192e4a0) | zk9-withdraw-arith (848c8bee) |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `m31.add` | M31 add | 3.12 |  | 7.86 |  |  |  |  |  |  |  |  |  |
| `m31.sub` | M31 sub | 3.88 |  | 7.76 / 10.8 |  |  |  |  |  |  |  |  |  |
| `m31.neg` | M31 neg incl. black_box | 6.62 |  | 5.62 / 8.62 |  |  |  |  |  |  |  |  |  |
| `m31.mul` | M31 mul | 2.88 | 2.62 | 12.8 |  |  |  |  |  |  |  |  |  |
| `m31.square` | M31 square | 2.88 |  | 13.1 |  |  |  |  |  |  |  |  |  |
| `m31.reduce` | M31 reduce(u64) incl. one xor | 2.88 |  |  |  | 11.2 / 12.2 |  |  |  |  |  |  |  |
| `m31.inv` | M31 inverse | 89.6 |  | 1,027 / 1,452 |  |  |  |  |  |  |  |  |  |
| `m31.bytes` | M31 to/from_le_bytes round trip | 5.62 |  |  |  |  |  |  |  |  |  |  |  |
| `m31.u32` | M31 get/new round trip | 5.62 |  | 18.6 |  |  |  |  |  |  |  |  |  |
| `qm31.add` | QM31 add | 16.1 |  | 33.8 / 37.2 |  | 55.0 / 54.5 |  |  |  | 29.1 / 41.9 |  |  |  |
| `qm31.sub` | QM31 sub | 14.9 / 15.0 |  | 44.7 / 52.9 |  |  |  |  |  | 26.2 / 51.0 |  |  |  |
| `qm31.neg` | QM31 neg incl. black_box | 18.6 / 18.9 |  |  |  |  |  |  |  | 27.0 / 38.5 |  |  |  |
| `qm31.mul` | QM31 mul | 79.4 / 78.9 |  | 314 / 378 |  | 605 |  |  |  | 281 / 379 |  |  |  |
| `qm31.square` | QM31 square | 44.0 |  | 241 / 273 |  |  |  |  |  | 244 / 347 |  |  |  |
| `qm31.mul_base` | QM31 mul by M31 | 9.62 |  |  |  |  |  |  |  |  |  |  |  |
| `qm31.inv` | QM31 inverse | 190 |  | 1,386 / 1,856 |  |  |  |  |  | 1,294 / 1,376 |  |  |  |
| `qm31.bytes` | QM31 to/from_le_bytes round trip | 139 / 140 |  |  |  |  |  |  |  |  |  |  |  |
| `qm31.mul_karatsuba9` | QM31 mul (mul_karatsuba9) |  |  |  |  | 461 |  |  |  |  |  |  |  |
| `quintic.add` | Quintic add | 18.8 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.sub` | Quintic sub | 23.8 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.mul` | Quintic mul | 124 / 126 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.square` | Quintic square | 66.6 / 68.1 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.mul_base` | Quintic mul by M31 | 11.9 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.inv` | Quintic inverse | 589 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.bytes` | Quintic to/from_le_bytes round trip | 30.9 / 30.6 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.add` | Decic add | 40.0 / 40.2 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.sub` | Decic sub | 49.8 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.mul` | Decic mul | 508 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.square` | Decic square | 329 / 325 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.inv` | Decic inverse | 1,046 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.bytes` | Decic to/from_le_bytes round trip | 65.2 |  |  |  |  |  |  |  |  |  |  |  |
| `bb.add` | BabyBear add | 3.12 |  | 6.36 / 9.36 | 5.88 / 6.88 |  | 6.36 |  |  |  |  |  | 5.88 |
| `bb.sub` | BabyBear sub | 3.88 |  | 8.02 | 6 / 7 |  |  |  |  |  |  |  | 5.88 |
| `bb.neg` | BabyBear neg incl. black_box | 7.62 |  | 8.75 | 8.75 |  |  |  |  |  |  |  | 8.75 / 9.5 |
| `bb.mul` | BabyBear mul | 2.88 | 2.62 | 13.9 | 2.88 / 3 |  | 11.3 / 16.4 |  |  |  |  |  | 2.88 |
| `bb.square` | BabyBear square | 2.88 |  | 13.8 | 2.88 |  |  |  |  |  |  |  |  |
| `bb.reduce` | BabyBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |  |  |  |  |  |  |  |
| `bb.inv` | BabyBear inverse | 88.6 |  | 970 / 1,322 | 463 |  | 933 / 1,238 |  |  |  |  |  | 529 |
| `bb.bytes` | BabyBear to/from_le_bytes round trip | 5.62 |  |  |  |  |  |  |  |  |  |  |  |
| `bb.u32` | BabyBear get/new round trip | 5.62 |  | 16.6 | 5.62 |  |  |  |  |  |  |  | 5.62 |
| `bb.monty` | BabyBear to/from_monty round trip | 11.8 |  |  | 12.0 |  |  |  |  |  |  |  | 20.8 |
| `bb4.add` | BabyBear Ext4 add | 16.0 | 14.1 | 28.0 / 46.6 | 28.2 / 42.6 | 24.1 | 23.7 / 27.8 |  |  |  |  |  |  |
| `bb4.sub` | BabyBear Ext4 sub | 15.0 | 13.0 | 44.7 | 26.9 / 28.3 |  |  |  |  |  |  |  |  |
| `bb4.mul` | BabyBear Ext4 mul | 68.5 | 67.5 / 68.5 | 182 / 244 | 71.8 | 983 | 332 / 403 |  |  |  |  |  |  |
| `bb4.square` | BabyBear Ext4 square | 38.8 | 37.8 | 144 / 173 | 46.9 / 47.4 |  |  |  |  |  |  |  |  |
| `bb4.mul_base` | BabyBear Ext4 mul by base | 9.62 | 8.62 |  |  |  |  |  |  |  |  |  |  |
| `bb4.inv` | BabyBear Ext4 inverse | 171 |  | 1,358 / 1,848 | 649 / 788 |  | 1,326 / 1,712 |  |  |  |  |  |  |
| `bb4.bytes` | BabyBear Ext4 to/from_le_bytes round trip | 23.0 |  |  | 122 |  |  |  |  |  |  |  |  |
| `bb4.mul_schoolbook` | BabyBear Ext4 mul (mul_schoolbook) |  |  |  |  | 1,563 |  |  |  |  |  |  |  |
| `kb.add` | KoalaBear add | 3.12 |  | 6.2 / 9.2 |  |  |  |  |  |  |  | 4.89 |  |
| `kb.sub` | KoalaBear sub | 3.88 |  | 8.18 |  |  |  |  |  |  |  | 5.87 |  |
| `kb.neg` | KoalaBear neg incl. black_box | 7.62 |  | 8.75 |  |  |  |  |  |  |  | 8.75 |  |
| `kb.mul` | KoalaBear mul | 2.88 | 2.62 | 13.9 |  |  |  |  |  |  | 2.62 | 10.9 |  |
| `kb.square` | KoalaBear square | 2.88 |  | 13.8 |  |  |  |  |  |  |  | 11.1 |  |
| `kb.reduce` | KoalaBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |  |  |  |  |  | 2.88 |  |
| `kb.inv` | KoalaBear inverse | 88.6 |  | 1,038 / 1,468 |  |  |  |  |  |  | 371 / 311 | 385 |  |
| `kb.bytes` | KoalaBear to/from_le_bytes round trip | 5.62 |  |  |  |  |  |  |  |  |  |  |  |
| `kb.u32` | KoalaBear get/new round trip | 5.62 |  | 16.6 |  |  |  |  |  |  |  | 5.62 |  |
| `kb.monty` | KoalaBear to/from_monty round trip | 11.8 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.add` | KoalaBear Ext4 add | 16.0 | 14.1 | 28.0 / 46.6 |  |  |  |  | 18.0 / 37.0 |  |  | 27.0 |  |
| `kb4.sub` | KoalaBear Ext4 sub | 15.0 | 13.0 | 44.7 |  |  |  |  | 17.1 / 14.9 |  |  | 26.5 |  |
| `kb4.mul` | KoalaBear Ext4 mul | 68.5 | 67.5 / 68.0 | 182 / 244 |  |  |  |  | 67.5 / 79.8 |  |  | 145 |  |
| `kb4.square` | KoalaBear Ext4 square | 38.8 | 37.8 | 144 / 173 |  |  |  |  |  |  |  | 103 |  |
| `kb4.mul_base` | KoalaBear Ext4 mul by base | 9.62 | 8.62 |  |  |  |  |  | 8.88 / 8.62 |  |  | 42.6 |  |
| `kb4.inv` | KoalaBear Ext4 inverse | 170 |  | 1,359 / 1,853 |  |  |  |  |  |  |  | 754 |  |
| `kb4.bytes` | KoalaBear Ext4 to/from_le_bytes round trip | 23.0 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.m31w24.perm` | M31 width 24 Poseidon2 permutation | 8,575 |  | 35,281 / 37,811 |  |  |  | 29,826 / 33,184 |  |  |  |  |  |
| `p2.m31w24.hash8` | M31 width 24 hash of 8 elements | 8,749 |  | 35,333 / 37,863 |  |  |  |  |  |  |  |  |  |
| `p2.m31w24.hash16` | M31 width 24 hash of 16 elements | 17,454 |  | 70,674 / 75,734 |  |  |  |  |  |  |  |  |  |
| `p2.m31w24.hash64` | M31 width 24 hash of 64 elements | 43,977 |  | 176,690 / 189,340 |  |  |  |  |  |  |  |  |  |
| `p2.m31w24.compress` | M31 width 24 2-to-1 compress | 8,614 |  | 35,379 / 37,909 |  |  |  | 29,876 / 33,234 |  |  |  |  |  |
| `p2.m31w24.merkle20` | M31 width 24 depth-20 Merkle path | 172,592 |  | 707,592 / 758,232 |  |  |  | 597,611 / 664,771 |  |  |  |  |  |
| `p2.m31w24.pair32` | M31 width 24 hash of two 32-byte values | 17,692 |  | 71,153 / 76,213 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.perm` | BabyBear width 16 Poseidon2 permutation | 4,624 |  | 19,292 / 20,960 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.hash8` | BabyBear width 16 hash of 8 elements | 4,785 |  | 19,354 / 21,021 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.hash16` | BabyBear width 16 hash of 16 elements | 9,539 |  | 38,689 / 42,023 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.hash64` | BabyBear width 16 hash of 64 elements | 38,063 |  | 154,638 / 167,968 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.compress` | BabyBear width 16 2-to-1 compress | 4,654 |  | 19,346 / 21,011 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.merkle20` | BabyBear width 16 depth-20 Merkle path | 93,246 |  | 386,698 / 420,001 |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.pair32` | BabyBear width 16 hash of two 32-byte values | 14,395 |  | 58,277 / 63,273 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.perm` | BabyBear width 24 Poseidon2 permutation | 8,224 |  | 36,607 / 40,316 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.hash8` | BabyBear width 24 hash of 8 elements | 8,398 |  | 36,700 / 40,411 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.hash16` | BabyBear width 24 hash of 16 elements | 8,533 |  | 36,747 / 40,456 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.hash64` | BabyBear width 24 hash of 64 elements | 34,003 |  | 146,869 / 161,713 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.compress` | BabyBear width 24 2-to-1 compress | 8,259 |  | 36,692 / 40,398 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.merkle20` | BabyBear width 24 depth-20 Merkle path | 165,363 |  | 734,321 / 808,514 |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.pair32` | BabyBear width 24 hash of two 32-byte values | 16,990 |  | 73,622 / 81,048 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.perm` | KoalaBear width 16 Poseidon2 permutation | 4,823 |  | 18,115 / 20,750 |  |  |  |  |  |  | 6,854 / 10,756 |  |  |
| `p2.kbw16.hash8` | KoalaBear width 16 hash of 8 elements | 4,984 |  | 18,213 / 20,842 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.hash16` | KoalaBear width 16 hash of 16 elements | 9,937 |  | 36,377 / 41,644 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.hash64` | KoalaBear width 16 hash of 64 elements | 39,655 |  | 145,408 / 166,456 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.compress` | KoalaBear width 16 2-to-1 compress | 4,853 |  | 18,172 / 20,809 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.merkle20` | KoalaBear width 16 depth-20 Merkle path | 97,253 |  | 363,410 / 416,065 |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.pair32` | KoalaBear width 16 hash of two 32-byte values | 14,992 |  | 54,885 / 62,779 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.perm` | KoalaBear width 24 Poseidon2 permutation | 7,680 |  | 31,747 / 35,772 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.hash8` | KoalaBear width 24 hash of 8 elements | 7,854 |  | 31,832 / 35,866 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.hash16` | KoalaBear width 24 hash of 16 elements | 7,989 |  | 31,902 / 35,931 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.hash64` | KoalaBear width 24 hash of 64 elements | 31,827 |  | 127,458 / 143,584 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.compress` | KoalaBear width 24 2-to-1 compress | 7,715 |  | 31,844 / 35,876 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.merkle20` | KoalaBear width 24 depth-20 Merkle path | 154,486 |  | 637,492 / 718,157 |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.pair32` | KoalaBear width 24 hash of two 32-byte values | 15,902 |  | 63,997 / 72,062 |  |  |  |  |  |  |  |  |  |
| `ip.m31` | M31 1,000-term inner product | 11,030 |  | 26,250 |  |  |  |  |  |  |  |  |  |
| `ip.bb` | BabyBear 1,000-term inner product | 11,030 |  | 24,139 / 27,144 | 14,019 |  |  |  |  |  |  |  |  |
| `ip.kb` | KoalaBear 1,000-term inner product | 11,030 |  | 24,173 / 27,178 |  |  |  |  |  |  |  |  |  |
| `dot.m31` | M31 dot_product, 1,000 terms | 4,905 |  |  |  |  |  |  |  |  |  |  |  |
| `dot.bb` | BabyBear dot_product, 1,000 terms | 4,905 |  |  |  |  |  |  |  |  |  |  |  |
| `dot.kb` | KoalaBear dot_product, 1,000 terms | 4,905 |  |  |  |  |  |  |  |  |  | 5,772 |  |
| `m31.sum` | M31 sum, 1,000 terms | 2,281 |  |  |  |  |  |  |  |  |  |  |  |
| `m31.eval_poly` | M31 eval_poly, 1,000 terms | 4,788 |  |  |  |  |  |  |  |  |  |  |  |
| `m31.batch_inv_into` | M31 batch_inv_into, 64 elements | 1,079 |  |  |  |  |  |  |  |  |  |  |  |
| `m31.batch_inv` | M31 batch_inv, 64 elements | 1,073 |  |  |  |  |  |  |  |  |  |  |  |
| `bb.batch_inv` | BabyBear batch_inv, 64 elements | 1,072 |  |  |  |  |  |  |  |  |  |  |  |
| `bb.eval_poly` | BabyBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |  |  |  |  |  |  |
| `bb4.dot_base` | BabyBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |  |  |  |  |  |  |
| `bb4.dot_product` | BabyBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |  |  |  |  |  |  |
| `bb4.batch_inv` | BabyBear Ext4 batch_inv, 64 elements | 7,352 |  |  |  |  |  |  |  |  |  |  |  |
| `bb4.eval_poly` | BabyBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |  |  |  |  |  |  |
| `kb.batch_inv` | KoalaBear batch_inv, 64 elements | 1,072 |  |  |  |  |  |  |  |  |  |  |  |
| `kb.eval_poly` | KoalaBear eval_poly, 1,000 terms | 4,787 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.dot_base` | KoalaBear Ext4 dot_base, 256 terms | 4,860 |  |  |  |  |  |  |  |  |  | 7,952 / 8,084 |  |
| `kb4.dot_product` | KoalaBear Ext4 dot_product, 256 terms | 21,981 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.batch_inv` | KoalaBear Ext4 batch_inv, 64 elements | 7,289 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.eval_poly` | KoalaBear Ext4 eval_poly, 64 terms | 4,536 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.rawext_add` | KoalaBear Ext4 add (RawExt [u32; 4]) |  |  |  |  |  |  |  | 28.5 / 47.8 |  |  |  |  |
| `kb4.rawext_sub` | KoalaBear Ext4 sub (RawExt [u32; 4]) |  |  |  |  |  |  |  | 28.3 / 45.2 |  |  |  |  |
| `kb4.rawext_neg` | KoalaBear Ext4 neg incl. black_box (RawExt) |  |  |  |  |  |  |  | 27.1 / 33.6 |  |  |  |  |
| `kb4.rawext_mul` | KoalaBear Ext4 mul (RawExt [u32; 4]) |  |  |  |  |  |  |  | 70.2 / 77.2 |  |  |  |  |
| `kb5.add` | KoalaBear Ext5 add | 20.4 |  | 37.2 / 61.6 |  |  |  |  |  |  | 34.5 |  |  |
| `kb5.sub` | KoalaBear Ext5 sub | 24.1 |  | 58.9 / 59.4 |  |  |  |  |  |  | 39.5 / 47.5 |  |  |
| `kb5.mul` | KoalaBear Ext5 mul | 128 |  | 324 / 443 |  |  |  |  |  |  | 144 / 248 |  |  |
| `kb5.mul_base` | KoalaBear Ext5 mul by base | 11.9 |  |  |  |  |  |  |  |  | 11.9 |  |  |
| `kb5.inv` | KoalaBear Ext5 inverse | 605 |  | 2,444 / 3,128 |  |  |  |  |  |  | 4,955 / 27,109 |  |  |
| `kb5.dot_base` | KoalaBear Ext5 dot_base, 256 terms | 6,141 |  |  |  |  |  |  |  |  | 7,853 / 13,423 |  |  |
| `kb5.horner_base` | KoalaBear Ext5 horner_base, 64 terms |  |  |  |  |  |  |  |  |  | 1,612 / 20,942 |  |  |
| `kb8.add` | KoalaBear Ext8 add |  |  |  |  |  |  |  |  |  | 53.0 |  |  |
| `kb8.sub` | KoalaBear Ext8 sub |  |  |  |  |  |  |  |  |  | 62.0 / 83.2 |  |  |
| `kb8.mul` | KoalaBear Ext8 mul |  |  |  |  |  |  |  |  |  | 968 / 4,985 |  |  |
| `kb8.mul_base` | KoalaBear Ext8 mul by base |  |  |  |  |  |  |  |  |  | 19.0 |  |  |
| `kb8.inv` | KoalaBear Ext8 inverse |  |  |  |  |  |  |  |  |  | 18,470 / 96,667 |  |  |
| `kb8.dot_base` | KoalaBear Ext8 dot, 256 terms |  |  |  |  |  |  |  |  |  | 13,847 / 21,133 |  |  |
| `kb8.eval_poly` | KoalaBear Ext8 horner_base, 64 terms |  |  |  |  |  |  |  |  |  | 3,178 / 33,320 |  |  |
| `p2.kbw16.compress_dm` | KoalaBear width 16 Davies-Meyer compress |  |  |  |  |  |  |  |  |  | 6,935 / 10,884 |  |  |
| `kb4.neg` | KoalaBear Ext4 neg incl. black_box |  |  |  |  |  |  |  |  |  |  | 30.8 |  |
| `kb4.dot_product_128` | KoalaBear Ext4 dot_kb4_kb4, 128 terms |  |  |  |  |  |  |  |  |  |  | 15,113 |  |
| `p2.kbw32.perm` | KoalaBear width 32 Poseidon2 permutation (untweaked) |  |  | 51,818 / 56,999 |  |  |  |  |  |  |  | 29,341 / 52,592 |  |
| `p2.kbw32.perm_tweaked` | KoalaBear width 32 Poseidon2 permutation (tweaked) |  |  |  |  |  |  |  |  |  |  | 29,318 / 52,568 |  |
| `bb8.add` | BabyBear Ext8 add |  |  |  |  |  |  |  |  |  |  |  | 76.9 / 118 |
| `bb8.sub` | BabyBear Ext8 sub |  |  |  |  |  |  |  |  |  |  |  | 79.0 / 105 |
| `bb8.neg` | BabyBear Ext8 neg incl. black_box |  |  |  |  |  |  |  |  |  |  |  | 58.9 / 92.6 |
| `bb8.mul` | BabyBear Ext8 mul |  |  |  |  |  |  |  |  |  |  |  | 1,302 / 1,366 |
| `bb8.mul_base` | BabyBear Ext8 mul by base |  |  |  |  |  |  |  |  |  |  |  | 19.1 / 18.9 |
| `bb8.inv` | BabyBear Ext8 inverse |  |  |  |  |  |  |  |  |  |  |  | 3,390 / 3,484 |
| `bb8.bytes` | BabyBear Ext8 encode/decode round trip |  |  |  |  |  |  |  |  |  |  |  | 42.6 |
| `p2.bbw32.perm` | BabyBear width 32 Poseidon2 permutation |  |  | 60,038 / 65,051 |  |  |  |  |  |  |  |  |  |
| `bb.batch_inv_into` | BabyBear batch_inv_into, 64 elements | 1,078 |  |  |  |  |  |  |  |  |  |  |  |
| `bb4.batch_inv_into` | BabyBear Ext4 batch_inv_into, 64 elements | 7,409 |  |  |  |  |  |  |  |  |  |  |  |
| `kb.batch_inv_into` | KoalaBear batch_inv_into, 64 elements | 1,078 |  |  |  |  |  |  |  |  |  |  |  |
| `kb4.batch_inv_into` | KoalaBear Ext4 batch_inv_into, 64 elements | 7,345 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.m31w24.merkle20_verify` | M31 width 24 merkle::verify_path depth 20 | 172,541 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.bbw16.merkle20_verify` | BabyBear width 16 merkle::verify_path depth 20 | 93,192 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.bbw24.merkle20_verify` | BabyBear width 24 merkle::verify_path depth 20 | 165,339 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.kbw16.merkle20_verify` | KoalaBear width 16 merkle::verify_path depth 20 | 97,172 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.kbw24.merkle20_verify` | KoalaBear width 24 merkle::verify_path depth 20 | 154,459 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.add` | BabyBear Ext5 add | 20.4 |  | 36.5 / 61.3 |  |  |  |  |  |  |  |  |  |
| `bb5.sub` | BabyBear Ext5 sub | 22.1 |  | 59.4 |  |  |  |  |  |  |  |  |  |
| `bb5.neg` | BabyBear Ext5 neg incl. black_box | 32.8 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.mul` | BabyBear Ext5 mul | 118 |  | 295 / 376 |  |  |  |  |  |  |  |  |  |
| `bb5.square` | BabyBear Ext5 square | 61.2 |  | 216 / 242 |  |  |  |  |  |  |  |  |  |
| `bb5.mul_base` | BabyBear Ext5 mul by base | 11.9 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.frobenius` | BabyBear Ext5 frobenius | 9.62 |  | 85.8 |  |  |  |  |  |  |  |  |  |
| `bb5.inv` | BabyBear Ext5 inverse | 374 |  | 1,976 / 2,573 |  |  |  |  |  |  |  |  |  |
| `bb5.bytes` | BabyBear Ext5 to/from_le_bytes round trip | 27.8 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.dot_base` | BabyBear Ext5 dot_base, 256 terms | 6,141 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.dot_product` | BabyBear Ext5 dot_product, 256 terms | 35,305 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.batch_inv` | BabyBear Ext5 batch_inv, 64 elements | 20,930 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.eval_poly` | BabyBear Ext5 eval_poly, 64 terms | 8,646 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.mul_add` | BabyBear Ext5 mul_add | 130 / 129 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.mul_double` | BabyBear Ext5 mul_double | 125 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.add` | BabyBear Ext10 add | 43.8 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.sub` | BabyBear Ext10 sub | 71.4 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.neg` | BabyBear Ext10 neg incl. black_box | 53.9 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.mul` | BabyBear Ext10 mul | 507 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.square` | BabyBear Ext10 square | 351 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.mul_base` | BabyBear Ext10 mul by base | 27.1 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.mul_f` | BabyBear Ext10 mul by Ext5 | 270 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.inv` | BabyBear Ext10 inverse | 858 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.bytes` | BabyBear Ext10 to/from_le_bytes round trip | 51.6 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.dot_f` | BabyBear Ext10 dot_f, 64 terms | 18,742 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.dot_product` | BabyBear Ext10 dot_product, 64 terms | 31,044 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.batch_inv` | BabyBear Ext10 batch_inv, 64 elements | 49,210 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.dot_base` | BabyBear Ext10 dot_base, 64 terms | 4,995 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.mul_add` | BabyBear Ext10 mul_add | 532 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.neg` | KoalaBear Ext5 neg incl. black_box | 32.8 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.square` | KoalaBear Ext5 square | 71.2 |  | 272 / 338 |  |  |  |  |  |  |  |  |  |
| `kb5.frobenius` | KoalaBear Ext5 frobenius | 65.1 |  | 143 / 156 |  |  |  |  |  |  |  |  |  |
| `kb5.bytes` | KoalaBear Ext5 to/from_le_bytes round trip | 27.8 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.dot_product` | KoalaBear Ext5 dot_product, 256 terms | 35,318 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.batch_inv` | KoalaBear Ext5 batch_inv, 64 elements | 30,217 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.eval_poly` | KoalaBear Ext5 eval_poly, 64 terms | 8,461 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.mul_add` | KoalaBear Ext5 mul_add | 134 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.mul_double` | KoalaBear Ext5 mul_double | 136 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.add` | KoalaBear Ext10 add | 43.4 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.sub` | KoalaBear Ext10 sub | 71.6 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.neg` | KoalaBear Ext10 neg incl. black_box | 53.9 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.mul` | KoalaBear Ext10 mul | 543 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.square` | KoalaBear Ext10 square | 380 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.mul_base` | KoalaBear Ext10 mul by base | 27.2 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.mul_f` | KoalaBear Ext10 mul by Ext5 | 294 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.inv` | KoalaBear Ext10 inverse | 1,136 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.bytes` | KoalaBear Ext10 to/from_le_bytes round trip | 51.5 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.dot_f` | KoalaBear Ext10 dot_f, 64 terms | 20,529 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.dot_product` | KoalaBear Ext10 dot_product, 64 terms | 32,591 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.batch_inv` | KoalaBear Ext10 batch_inv, 64 elements | 62,917 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.dot_base` | KoalaBear Ext10 dot_base, 64 terms | 4,989 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.mul_add` | KoalaBear Ext10 mul_add | 579 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.add` | Goldilocks add | 6.68 |  | 15.5 / 13.6 |  |  |  |  |  |  |  |  |  |
| `gl.sub` | Goldilocks sub | 4.24 |  | 7.12 |  |  |  |  |  |  |  |  |  |
| `gl.neg` | Goldilocks neg incl. black_box | 7.62 |  | 7.62 |  |  |  |  |  |  |  |  |  |
| `gl.mul` | Goldilocks mul | 41.3 |  | 64.9 / 69.5 |  |  |  |  |  |  |  |  |  |
| `gl.square` | Goldilocks square | 33.4 |  | 63.6 / 68.5 |  |  |  |  |  |  |  |  |  |
| `gl.reduce` | Goldilocks reduce(u64) incl. one xor | 3 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.inv` | Goldilocks inverse | 2,567 |  | 1,632 / 3,018 |  |  |  |  |  |  |  |  |  |
| `gl.pow` | Goldilocks pow(64-bit exp) | 3,936 |  | 6,379 / 6,910 |  |  |  |  |  |  |  |  |  |
| `gl.bytes` | Goldilocks to/from_le_bytes round trip | 5.62 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.u64` | Goldilocks get/new round trip | 5.62 |  | 5.62 |  |  |  |  |  |  |  |  |  |
| `gl2.add` | Goldilocks Ext2 add | 12.8 |  | 29.0 / 27.6 |  |  |  |  |  |  |  |  |  |
| `gl2.sub` | Goldilocks Ext2 sub | 7.99 |  | 13.8 / 14.5 |  |  |  |  |  |  |  |  |  |
| `gl2.neg` | Goldilocks Ext2 neg incl. black_box | 12.6 |  | 12.6 |  |  |  |  |  |  |  |  |  |
| `gl2.mul` | Goldilocks Ext2 mul | 171 |  | 332 / 355 |  |  |  |  |  |  |  |  |  |
| `gl2.square` | Goldilocks Ext2 square | 133 |  | 276 / 289 |  |  |  |  |  |  |  |  |  |
| `gl2.mul_base` | Goldilocks Ext2 mul by base | 79.8 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.inv` | Goldilocks Ext2 inverse | 2,758 |  | 1,957 / 3,374 |  |  |  |  |  |  |  |  |  |
| `gl2.bytes` | Goldilocks Ext2 to/from_le_bytes round trip | 13.6 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.add` | Goldilocks Ext5 add | 42.4 |  | 79.6 / 73.6 |  |  |  |  |  |  |  |  |  |
| `gl5.sub` | Goldilocks Ext5 sub | 26.2 |  | 41.5 / 42.7 |  |  |  |  |  |  |  |  |  |
| `gl5.neg` | Goldilocks Ext5 neg incl. black_box | 27.9 |  | 33.2 |  |  |  |  |  |  |  |  |  |
| `gl5.mul` | Goldilocks Ext5 mul | 969 |  | 1,910 / 1,961 |  |  |  |  |  |  |  |  |  |
| `gl5.square` | Goldilocks Ext5 square | 645 |  | 1,186 / 1,225 |  |  |  |  |  |  |  |  |  |
| `gl5.mul_base` | Goldilocks Ext5 mul by base | 227 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.inv` | Goldilocks Ext5 inverse | 5,564 |  | 7,024 / 8,525 |  |  |  |  |  |  |  |  |  |
| `gl5.bytes` | Goldilocks Ext5 to/from_le_bytes round trip | 26.6 |  |  |  |  |  |  |  |  |  |  |  |
| `ip.gl` | Goldilocks 1,000-term inner product | 64,198 / 67,130 |  | 82,726 / 86,725 |  |  |  |  |  |  |  |  |  |
| `dot.gl` | Goldilocks dot_product, 1,000 terms | 35,655 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.sum` | Goldilocks sum, 1,000 terms | 5,070 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.eval_poly` | Goldilocks eval_poly, 1,000 terms | 40,031 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.batch_inv` | Goldilocks batch_inv, 64 elements | 12,274 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.dot_base` | Goldilocks Ext2 dot_base, 256 terms | 20,531 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.dot_product` | Goldilocks Ext2 dot_product, 256 terms | 41,743 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.batch_inv` | Goldilocks Ext2 batch_inv, 64 elements | 23,922 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.eval_poly` | Goldilocks Ext2 eval_poly, 64 terms | 10,760 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.dot_base` | Goldilocks Ext5 dot_base, 256 terms | 51,273 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.dot_product` | Goldilocks Ext5 dot_product, 256 terms | 260,641 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.batch_inv` | Goldilocks Ext5 batch_inv, 64 elements | 201,706 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.eval_poly` | Goldilocks Ext5 eval_poly, 64 terms | 62,350 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.glw8.perm` | Goldilocks width 8 Poseidon2 permutation | 19,606 |  | 33,768 / 36,257 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.hash8` | Goldilocks width 8 hash of 8 elements | 39,356 |  | 67,615 / 72,596 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.hash16` | Goldilocks width 8 hash of 16 elements | 78,707 |  | 135,185 / 145,160 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.hash64` | Goldilocks width 8 hash of 64 elements | 314,684 |  | 540,547 / 580,434 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.compress` | Goldilocks width 8 2-to-1 compress | 19,632 |  | 33,783 / 36,279 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.merkle20` | Goldilocks width 8 depth-20 Merkle path | 392,442 |  | 676,198 / 726,081 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.pair32` | Goldilocks width 8 hash of two 32-byte values | 59,081 |  | 101,609 / 109,074 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.perm` | Goldilocks width 12 Poseidon2 permutation | 27,768 |  | 48,148 / 51,481 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.hash8` | Goldilocks width 12 hash of 8 elements | 27,940 |  | 48,246 / 51,581 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.hash16` | Goldilocks width 12 hash of 16 elements | 55,863 |  | 96,438 / 103,104 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.hash64` | Goldilocks width 12 hash of 64 elements | 223,323 |  | 385,508 / 412,179 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.compress` | Goldilocks width 12 2-to-1 compress | 27,795 |  | 48,197 / 51,527 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.merkle20` | Goldilocks width 12 depth-20 Merkle path | 555,765 |  | 964,586 / 1,031,273 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.pair32` | Goldilocks width 12 hash of two 32-byte values | 55,773 |  | 96,578 / 103,252 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.perm` | Goldilocks width 16 Poseidon2 permutation | 36,336 |  | 63,225 / 67,753 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.hash8` | Goldilocks width 16 hash of 8 elements | 36,517 |  | 63,331 / 67,859 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.hash16` | Goldilocks width 16 hash of 16 elements | 73,016 |  | 126,564 / 135,610 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.hash64` | Goldilocks width 16 hash of 64 elements | 219,330 |  | 379,614 / 406,776 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.compress` | Goldilocks width 16 2-to-1 compress | 36,366 |  | 63,242 / 67,774 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.merkle20` | Goldilocks width 16 depth-20 Merkle path | 727,549 |  | 1,266,266 / 1,356,828 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.pair32` | Goldilocks width 16 hash of two 32-byte values | 36,639 |  | 63,510 / 68,050 |  |  |  |  |  |  |  |  |  |
| `bb5.batch_inv_into` | BabyBear Ext5 batch_inv_into, 64 elements | 20,248 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.batch_inv_into` | BabyBear Ext10 batch_inv_into, 64 elements | 49,455 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.batch_inv_into` | KoalaBear Ext5 batch_inv_into, 64 elements | 28,028 / 27,644 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.batch_inv_into` | KoalaBear Ext10 batch_inv_into, 64 elements | 59,577 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.batch_inv_into` | Goldilocks batch_inv_into, 64 elements | 11,836 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.batch_inv_into` | Goldilocks Ext2 batch_inv_into, 64 elements | 23,720 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.batch_inv_into` | Goldilocks Ext5 batch_inv_into, 64 elements | 202,652 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.glw8.merkle20_verify` | Goldilocks width 8 merkle::verify_path depth 20 | 392,525 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.glw12.merkle20_verify` | Goldilocks width 12 merkle::verify_path depth 20 | 556,020 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.glw16.merkle20_verify` | Goldilocks width 16 merkle::verify_path depth 20 | 727,524 |  |  |  |  |  |  |  |  |  |  |  |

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
| `m31.neg` | solmath-fields | 2.00 / 2.00 |
| `m31.neg` | Plonky3 0.8.0 | 1.00 / 4.00 |
| `qm31.neg` | solmath-fields | 11.50 / 11.76 |
| `qm31.neg` | aten-constraints (a9401253) | 19.88 / 31.38 |
| `bb.neg` | solmath-fields | 3.00 / 3.00 |
| `bb.neg` | Plonky3 0.8.0 | 4.13 / 4.13 |
| `bb.neg` | Starkraft stark-field | 4.13 / 4.13 |
| `bb.neg` | zk9-withdraw-arith (848c8bee) | 4.13 / 4.88 |
| `kb.neg` | solmath-fields | 3.00 / 3.00 |
| `kb.neg` | Plonky3 0.8.0 | 4.13 / 4.13 |
| `kb.neg` | audren-stark-core (9192e4a0) | 4.13 / 4.13 |
| `kb4.rawext_neg` | ed25519-pokos (7dfab6fd) | 20.00 / 26.50 |
| `kb4.neg` | audren-stark-core (9192e4a0) | 23.63 / 23.63 |
| `bb10.neg` | solmath-fields | 41.26 / 41.26 |
| `kb10.neg` | solmath-fields | 41.26 / 41.26 |
| `gl.neg` | solmath-fields | 3.00 / 3.00 |
| `gl.neg` | Plonky3 0.8.0 | 3.00 / 3.00 |
| `gl2.neg` | solmath-fields | 5.50 / 5.50 |
| `gl2.neg` | Plonky3 0.8.0 | 5.50 / 5.50 |
| `gl5.neg` | solmath-fields | 15.26 / 15.26 |
| `gl5.neg` | Plonky3 0.8.0 | 20.63 / 20.63 |

| features | ELF bytes | .text bytes | .rodata bytes |
|:--|--:|--:|--:|
| none | 800 | 16 | 8 |
| m31 | 2,944 | 2,072 | 8 |
| m31 poseidon2 | 17,560 | 14,800 | 864 |
| baby-bear | 3,560 | 2,776 | 8 |
| baby-bear poseidon2 | 59,408 | 55,000 | 8 |
| koala-bear | 3,072 | 2,192 | 8 |
| koala-bear poseidon2 | 48,592 | 44,056 | 8 |
| goldilocks | 39,312 | 38,344 | 8 |
| goldilocks poseidon2 | 70,904 | 65,400 | 2,312 |

| function | frame bytes |
|:--|--:|
| bb5_batch_inv_into | 800 |
| goldilocksext5_batch_inv | 728 |
| goldilocksext5_batch_inv_into | 688 |
| p2_goldilocks_w16_hash64 | 648 |
| p2_goldilocks_w12_hash64 | 616 |
| kb10_batch_inv | 608 |
| kb10_batch_inv_into | 584 |
| bb10_batch_inv | 504 |
| bb10_batch_inv_into | 496 |
| goldilocksext5_dot_product | 368 |
| (own frame) goldilocks::14Gol::try_inv | 344 |
| kb5_batch_inv_into | 344 |
| (own frame) goldilocks::14Gol::eval_poly | 320 |
| kb5_batch_inv | 320 |
| (own frame) poseidon2::permute | 288 |
| (own frame) goldilocks::dot_chunk | 280 |
| bb5_batch_inv | 280 |
| goldilocksext5_eval_poly | 248 |
| goldilocks_batch_inv_into | 240 |
| goldilocks_batch_inv | 232 |
| p2_babybear_w24_merkle_verify | 224 |
| p2_koalabear_w24_merkle_verify | 224 |
| (own frame) koala_bear::decic::5D::try_inv | 216 |
| p2_babybear_w24_permute | 216 |
| p2_koalabear_w24_permute | 216 |
| p2_m31_w24_merkle_verify | 216 |
| p2_m31_w24_permute | 216 |
| goldilocksext5_dot_base | 200 |
| p2_goldilocks_w16_permute | 200 |
| (own frame) decic::5D::try_inv | 184 |
| goldilocksext2_batch_inv | 184 |
| goldilocksext2_batch_inv_into | 184 |
| p2_babybear_w16_merkle_verify | 184 |
| p2_goldilocks_w16_merkle_verify | 184 |
| p2_koalabear_w16_merkle_verify | 184 |
| p2_m31_w24_compress | 184 |
| (own frame) baby_bear::decic::5D::try_inv | 176 |
| goldilocksext5_mul | 176 |
| kb10_mul | 168 |
| (own frame) poseidon2::add_col_reduce_init_partial | 160 |
| p2_babybear_w24_compress | 152 |
| p2_goldilocks_w12_merkle_verify | 152 |
| p2_koalabear_w24_compress | 152 |
| (own frame) goldilocks::poseidon2::w16::ext_linear | 144 |
| (own frame) koala_bear::quintic::7Q::eval_poly | 144 |
| kb5_pow | 144 |
| (own frame) baby_bear::quintic::7Q::eval_poly | 136 |
| (own frame) koala_bear::quintic::inv_f | 136 |
| decic_mul | 136 |
| goldilocks_dot_product | 136 |
| p2_goldilocks_w12_permute | 136 |
| p2_goldilocks_w16_compress | 136 |
| (own frame) goldilocks::ext5_dot_chunk | 128 |
| (own frame) goldilocks::poseidon2::w16::partial_step | 128 |
| bb10_mul | 128 |
| bb5_pow | 128 |
| goldilocksext2_dot_product | 128 |
| p2_goldilocks_w8_merkle_verify | 128 |
| quintic_pow | 128 |
| (own frame) quintic::inv_f | 120 |
| bb5_eval_poly | 120 |
| kb5_dot_product | 120 |
| kb5_eval_poly | 120 |
| p2_babybear_w16_compress | 120 |
| p2_babybear_w16_permute | 120 |
| p2_koalabear_w16_compress | 120 |
| p2_koalabear_w16_permute | 120 |
| (own frame) goldilocks::ext2_dot_coord_base | 112 |
| (own frame) goldilocks::ext2_dot_pair | 112 |
| (own frame) goldilocks::ext5_dot_coord_base | 112 |
| (own frame) goldilocks::ext5_dot_pair | 112 |
| babybearext4_batch_inv | 112 |
| babybearext4_batch_inv_into | 112 |
| koalabearext4_batch_inv | 112 |
| koalabearext4_batch_inv_into | 112 |
| (own frame) goldilocks::10::eval_poly | 104 |
| p2_goldilocks_w12_compress | 104 |
| (own frame) baby_bear::12Ba::eval_poly | 96 |
| (own frame) baby_bear::quintic::inv_f | 96 |
| (own frame) goldilocks::14Go::eval_poly | 96 |
| (own frame) goldilocks::poseidon2::w12::ext_linear | 96 |
| (own frame) koala_bear::13Ko::eval_poly | 96 |
| (own frame) poseidon2::merkle::root_from_path | 96 |
| babybearext4_eval_poly | 96 |
| bb10_try_inv | 96 |
| decic_try_inv | 96 |
| goldilocksext2_dot_base | 96 |
| kb10_try_inv | 96 |
| koalabearext4_eval_poly | 96 |
| babybearext4_dot_product | 88 |
| goldilocksext5_try_inv | 88 |
| koalabearext4_dot_product | 88 |
| (own frame) goldilocks::poseidon2::w12::partial_step | 80 |
| bb5_dot_product | 80 |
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
| bb5_try_inv | 44 |
| kb5_try_inv | 44 |
| quintic_try_inv | 44 |
| babybear_batch_inv | 40 |
| decic_square | 40 |
| goldilocksext2_mul | 40 |
| kb10_mul_f | 40 |
| kb10_square | 40 |
| kb5_mul | 40 |
| koalabear_batch_inv | 40 |
| m31_batch_inv | 40 |
| (own frame) goldilocks::10::try_inv | 32 |
| (own frame) goldilocks::poseidon2::block4 | 32 |
| babybear_batch_inv_into | 32 |
| goldilocksext2_square | 32 |
| goldilocksext2_try_inv | 32 |
| koalabear_batch_inv_into | 32 |
| m31_batch_inv_into | 32 |
| (own frame) baby_bear::poseidon2::w24::permute_lanes | 24 |
| babybearext4_try_inv | 24 |
| goldilocks_pow | 24 |
| koalabearext4_try_inv | 24 |
| qm31_mul | 24 |
| qm31_try_inv | 24 |
| (own frame) goldilocks::ext2_dot_chunk | 16 |
| (own frame) koala_bear::poseidon2::w24::permute_lanes | 16 |
| bb10_square | 16 |
| bb5_mul | 16 |
| goldilocksext2_mul_base | 16 |
| goldilocksext5_mul_base | 16 |
| (own frame) koala_bear::poseidon2::w16::mix_all_cols | 8 |
| babybearext4wide_mul | 8 |
| goldilocksext5_from_le_bytes | 8 |
| koalabearext4wide_mul | 8 |
| quintic_mul | 8 |
