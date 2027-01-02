# solmath-fields sBPF performance

I measured compute units (CU) in Mollusk 0.17.1 on sBPF v3 with Anza platform-tools v1.57. [results.json](results.json) includes both raw CU totals, step counts and operations per step. Tables below give CU per operation. The net negation figures subtract the measured `black_box` overhead.

## Standings against the fastest comparator

For each of the 142 operation keys shared with an external library, I compared the measured CU per operation at the precision of the runner (two decimal places). The packed column refers to the ordinary public types. Where a wide implementation exists, the second comparison takes the lower of the two SolMath costs. Reference kernels measure overhead and do not enter the comparison. The fixed-chain Goldilocks inverses (`gl.inv`, `gl2.inv`, `gl5.inv`) and public-input variable-time Goldilocks inverses (`gl.inv_vartime`, `gl2.inv_vartime`, `gl5.inv_vartime`) each sit alongside Plonky3 0.8.0's variable-time `try_inverse` on separate keys. For `dot.bb` and `dot.kb`, Plonky3 0.8.0 is measured with `p3-monty-31`'s fixed-array delayed-reduction `dot_product::<1000>` at the same 1,000-term length as `BabyBear::dot_product` and `KoalaBear::dot_product`. Run `python3 bench/standings.py` to reproduce the counts.

| SolMath representation | Overflow checks | Ahead | Tied | Behind |
|:--|:--|--:|--:|--:|
| Packed | off | 127 | 8 | 7 |
| Packed | on | 130 | 9 | 3 |
| Best of packed and wide | off | 129 | 9 | 4 |
| Best of packed and wide | on | 132 | 10 | 0 |

### Operations with a faster comparator

| Operation | Checks | Packed CU | Best including wide CU | Comparator CU | Fastest comparator |
|:--|:--|--:|--:|--:|:--|
| `gl.inv` | off | 1,878.75 | 1,878.75 | 1,632.12 | Plonky3 0.8.0 |
| `gl2.inv` | off | 2,041.25 | 2,041.25 | 1,957.25 | Plonky3 0.8.0 |
| `kb.mul` | off | 2.88 | 2.62 | 2.62 | zqash-core (ad3ab6f2) |
| `kb4.mul` | off | 68.50 | 67.50 | 67.50 | ed25519-pokos (7dfab6fd) |
| `kb4.mul_base` | off | 9.62 | 8.62 | 8.88 | ed25519-pokos (7dfab6fd) |
| `kb5.mul_base` | off | 12.12 | 12.12 | 11.88 | zqash-core (ad3ab6f2) |
| `m31.neg` | off | 6.62 | 6.62 | 5.62 | Plonky3 0.8.0 |
| `kb.mul` | on | 2.88 | 2.62 | 2.62 | zqash-core (ad3ab6f2) |
| `kb4.mul_base` | on | 9.62 | 8.62 | 8.62 | ed25519-pokos (7dfab6fd) |
| `kb4.sub` | on | 15.00 | 13.00 | 14.88 | ed25519-pokos (7dfab6fd) |

## Goldilocks

The fixed-chain inverse computes 63 squares and nine products for each nonzero input. The Euclidean inverse (`try_inv_vartime`) takes a variable number of divisions and is for public inputs only. Plonky3 0.8.0's `Goldilocks::try_inverse` (and its degree-2 and degree-5 extension inverses) uses binary GCD and is also variable-time, so the `gl.inv_vartime`, `gl2.inv_vartime` and `gl5.inv_vartime` rows compare both variable-time inverses on the same inputs while keeping the fixed-chain comparison rows intact. In the dependent chain, inversion alternates between a value and its inverse. Both fresh-input rows include an XOR and reduction between inversions. The slice rows give the total for 1,000 elements. Each pair gives CU with overflow checks off and on, in order. A single number means the two measurements agree.

| Key | Operation | SolMath CU | Plonky3 0.8.0 CU |
| :-- | :-- | --: | --: |
| `gl.mul` | Goldilocks mul | 35.87 | 64.88 / 69.45 |
| `gl.square` | Goldilocks square | 24.09 | 63.56 / 68.5 |
| `gl.inv` | Goldilocks inverse (fixed chain; Plonky3 is variable-time) | 1,878.75 | 1,632.12 / 3,017.62 |
| `gl.inv_vartime` | Goldilocks variable-time inverse (same inputs as gl.inv) | 245 | 1,632.12 / 3,017.62 |
| `gl.inv_fresh` | Goldilocks fixed-chain inverse, fresh input each time, incl. one reduce(x ^ k) | 1,881.5 |  |
| `gl.inv_vartime_fresh` | Goldilocks variable-time inverse, fresh input each time, incl. one reduce(x ^ k) | 260.81 |  |
| `gl2.inv` | Goldilocks Ext2 inverse (fixed chain; Plonky3 is variable-time) | 2,041.25 | 1,957.25 / 3,373.75 |
| `gl2.inv_vartime` | Goldilocks Ext2 variable-time inverse | 489.25 | 1,957.25 / 3,373.75 |
| `gl5.inv` | Goldilocks Ext5 inverse (fixed chain; Plonky3 is variable-time) | 4,553.62 | 7,024.5 / 8,525 |
| `gl5.inv_vartime` | Goldilocks Ext5 variable-time inverse | 2,911.12 | 7,024.5 / 8,525 |
| `gl5.mul` | Goldilocks Ext5 mul | 898.98 | 1,909.73 / 1,960.71 |
| `gl5.square` | Goldilocks Ext5 square | 631.65 | 1,186.44 / 1,225.32 |
| `dot.gl` | Goldilocks dot_product, 1,000 terms | 29,101 / 29,102 |  |
| `gl.sum` | Goldilocks sum, 1,000 terms | 4,024 / 4,025 |  |
| `gl.eval_poly` | Goldilocks eval_poly, 1,000 terms | 36,205.25 |  |
| `p2.glw8.perm` | Goldilocks width 8 Poseidon2 permutation | 15,838 | 33,767.88 / 36,256.75 |
| `p2.glw12.perm` | Goldilocks width 12 Poseidon2 permutation | 22,676.75 | 48,147.88 / 51,480.62 |
| `p2.glw16.perm` | Goldilocks width 16 Poseidon2 permutation | 29,046.62 | 63,225.12 / 67,752.62 |

In a separate comparison I changed only the Poseidon2 implementation, keeping the optimised field kernels and the 0.2.0 Merkle helpers in both builds. I measured lower CU on all 24 rows with each overflow setting. The [experiment log](experiments/goldilocks-opt.tsv) records both measurements for every row.

## Measurement method

Each program runs the kernel at two step counts. The CU difference divided by the step difference and operations per step gives the reported average. Setup cancels. Arithmetic chains run eight dependent operations per step including loads, stores and loop overhead. Negation passes its operand through `black_box` to prevent constant folding. Scalar and extension inverse chains (`*.inv` and `*.inv_vartime`) feed each output back into the next call, so they alternate between a value `x` and `1/x`; for Goldilocks, `gl.inv_fresh` and `gl.inv_vartime_fresh` additionally mix the output with `reduce(x ^ k)` to supply a fresh input on every call. The VM compute limit was 40,000,000 CU.

An inner product (`ip.*`) iterates over pairs of inputs and adds their products. The dedicated slice rows (`dot.*`, `*.sum`, `*.eval_poly`, `*.batch_inv*`) call the corresponding public functions; for `dot.bb` and `dot.kb`, Plonky3 0.8.0 calls its fixed-array `dot_product::<1000>` (`p3-monty-31/src/monty_31.rs`). A hash of two 32-byte values includes the cost of splitting 64 bytes into field elements. The raw Merkle rows recompute a depth-20 root with compression. The `merkle20_verify` rows include the depth and index checks. The two builds differ in the release overflow setting. Changes to program layout can alter CU counts.

### Revisions

| item | revision |
|:--|:--|
| solmath-fields `src/` | `0.2.0` at `464781d` (translation `Funs.lean` sha256 `6b2d7a2c1067`, `SolmathFieldsChecked/Funs.lean` `2f37939db5cb`, `Types.lean` `1f2cb8df982b`) |
| re-measurement | both crates after the split, at `528cf3a`: all 517 rows per overflow setting, 0.00 CU difference from the run above ([out/facts-0.2.0.md](out/facts-0.2.0.md)) |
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
| host runner toolchain | `rustc 1.102.0-nightly (137d1d494 2026-11-22)` with `--ignore-rust-version` |

### Reproduction

```sh
SOURCE_REVISION=464781d906e0bcf6cc6d63fa3459b8907ce9a823 RUNNER_TOOLCHAIN=nightly RUNNER_FLAGS=--ignore-rust-version bench/run.sh PLATFORM_TOOLS_DIR
python3 bench/standings.py
```

## Instruction profiles

I counted instructions by class in [Mollusk traces](out/profile.txt) with overflow checks off. The trace covers a shorter interval than the CU benchmark. The table lists selected instruction classes.

| Key | Instructions | Multiply | Remainder | Load | Store | Branch |
| :-- | --: | --: | --: | --: | --: | --: |
| `p2.m31w24.perm` | 8,575 | 653 | 1,155 | 1,354 | 737 | 59 |
| `p2.bbw16.perm` | 4,624 | 720 | 916 | 474 | 474 | 1 |
| `p2.bbw24.perm` | 8,224 | 1,272 | 1,572 | 934 | 917 | 1 |
| `p2.kbw16.perm` | 4,823 | 536 | 760 | 579 | 579 | 1 |
| `p2.kbw24.perm` | 7,680 | 890 | 1,198 | 1,003 | 960 | 1 |
| `gl.mul` | 35.85 | 6 | 0 | 0.25 | 0.12 | 4.12 |
| `gl.square` | 24.09 | 5 | 0 | 0 | 0 | 3.12 |
| `gl.inv` | 1,878.75 | 369 | 0 | 5.12 | 4 | 190.12 |
| `gl2.inv` | 2,041.25 | 393 | 0 | 11 | 9 | 210.12 |
| `gl5.mul` | 898.12 | 118 | 0 | 184.75 | 22.12 | 138.12 |
| `gl5.square` | 631.94 | 71 | 0 | 81.12 | 22.75 | 98.12 |
| `gl5.inv` | 4,553.62 | 735 | 0 | 416.25 | 95.12 | 560.12 |
| `dot.gl` | 29.1 | 4 | 0 | 8.29 | 0.02 | 6.02 |
| `gl.sum` | 4.02 | 0 | 0 | 1.01 | 0 | 1.14 |
| `gl.eval_poly` | 35.97 | 4.52 | 0 | 4.76 | 0.01 | 5.76 |
| `p2.glw8.perm` | 15,824 | 1,892 | 0 | 853 | 574 | 2,026 |
| `p2.glw12.perm` | 22,625 | 2,662 | 0 | 1,309 | 886 | 2,859 |
| `p2.glw16.perm` | 29,029 | 3,454 | 0 | 1,545 | 1,088 | 3,626 |

## Code size and stack frames

| Features | ELF bytes | Text bytes | Read-only data bytes |
| :-- | --: | --: | --: |
| none | 800 | 16 | 8 |
| m31 | 2944 | 2072 | 8 |
| m31 poseidon2 | 17560 | 14800 | 864 |
| baby-bear | 3560 | 2776 | 8 |
| baby-bear poseidon2 | 59408 | 55000 | 8 |
| koala-bear | 3072 | 2192 | 8 |
| koala-bear poseidon2 | 48632 | 44056 | 8 |
| goldilocks | 42088 | 41120 | 8 |
| goldilocks poseidon2 | 77200 | 71768 | 2312 |

The largest measured frame among 341 symbols occupied 800 bytes in `bb5_batch_inv_into`. The crate has no heap allocator.

| Function | Frame bytes |
| :-- | --: |
| `bb5_batch_inv_into` | 800 |
| `goldilocksext5_batch_inv` | 672 |
| `goldilocksext5_batch_inv_vartime` | 672 |
| `p2_goldilocks_w16_hash64` | 648 |
| `goldilocksext5_batch_inv_into` | 616 |
| `p2_goldilocks_w12_hash64` | 616 |
| `kb10_batch_inv` | 608 |
| `kb10_batch_inv_into` | 584 |
| `bb10_batch_inv` | 504 |
| `bb10_batch_inv_into` | 496 |
| `(own frame) goldilocks::dot_chunk` | 488 |
| `goldilocksext5_dot_product` | 368 |

## Program size

`bench/size-cases.sh PLATFORM_TOOLS_DIR` builds one sBPF program per case of `bench/size-cases` (98 programs) with platform-tools v1.57 and measures the file after `llvm-objcopy --strip-all`. The entrypoint of each program calls only the named public functions on inputs read from instruction data. Added bytes are the stripped ELF bytes of the program minus those of the bare program in the same profile. The figures below are for profile `anchor` (sBPF v3, `lto = "fat"`, `codegen-units = 1`, `overflow-checks = true`, opt-level 3); [out/size-cases.md](out/size-cases.md) has every case and [out/size-cases.tsv](out/size-cases.tsv) every profile.

| Program | Stripped ELF bytes | Added bytes |
| :-- | --: | --: |
| `bare`: entrypoint only, no dependency | 544 | |
| `linked_no_call`: depends on solmath-fields and solmath-hash with default features, calls nothing | 544 | 0 |
| `m31_mul`: one M31 multiply | 600 | 56 |

Added bytes for one multiply or one inverse:

| Type | `mul` | `try_inv` | `try_inv_vartime` |
| :-- | --: | --: | --: |
| `M31` | 56 | 672 |  |
| `BabyBear` | 56 | 664 |  |
| `KoalaBear` | 56 | 664 |  |
| `Goldilocks` | 504 | 5,432 | 656 |
| `Qm31` | 488 | 1,184 |  |
| `BabyBearExt4` | 344 | 1,160 |  |
| `KoalaBearExt4` | 344 | 1,152 |  |
| `Quintic` (M31) | 456 | 4,784 |  |
| `Decic` (M31) | 1,720 | 8,392 |  |
| `BabyBearExt5` | 400 | 3,072 |  |
| `BabyBearExt10` | 1,656 | 6,840 |  |
| `KoalaBearExt5` | 608 | 4,760 |  |
| `KoalaBearExt10` | 2,112 | 8,896 |  |
| `GoldilocksExt2` | 2,008 | 7,304 | 2,480 |
| `GoldilocksExt5` | 5,048 | 31,832 | 27,064 |

Added bytes for one Poseidon2 function of solmath-hash (`hash64`: hash of 64 field elements; `merkle_verify`: `merkle::root_from_path` and `merkle::verify_path`):

| Field and width | `permute` | `compress` | `hash64` | `merkle_verify` |
| :-- | --: | --: | --: | --: |
| M31 width 24 | 13,568 | 13,440 | 13,144 | 14,096 |
| BabyBear width 16 | 19,256 | 19,256 | 19,128 | 20,400 |
| BabyBear width 24 | 32,912 | 32,640 | 32,488 | 33,968 |
| KoalaBear width 16 | 15,376 | 15,376 | 15,248 | 16,520 |
| KoalaBear width 24 | 26,392 | 26,120 | 25,968 | 27,448 |
| Goldilocks width 8 | 9,008 | 9,008 | 9,032 | 9,648 |
| Goldilocks width 12 | 11,320 | 11,064 | 11,088 | 11,800 |
| Goldilocks width 16 | 13,384 | 12,856 | 12,848 | 13,688 |

Added bytes for programs that call several functions:

| Case | Functions called | Added bytes |
| :-- | --: | --: |
| `v_m31_qm31_core`: M31 and `Qm31`: base add, sub, mul, inverse; extension add, sub, mul, square, inverse, mul by base | 10 | 2,848 |
| `v_m31_qm31_all`: every probed function of M31 and `Qm31` | 24 | 6,080 |
| `v_m31_stark`: `v_m31_qm31_all` with Poseidon2 M31 width 24 `hash64` and `merkle_verify` | 26 | 20,688 |
| `v_bb_ext4_core`: BabyBear and `BabyBearExt4`, the same ten operations | 10 | 2,976 |
| `v_kb_ext4_core`: KoalaBear and `KoalaBearExt4`, the same ten operations | 10 | 2,592 |
| `v_gl_ext2_core`: Goldilocks and `GoldilocksExt2`, the same ten operations | 10 | 13,168 |
| `all_fields`: every probed function of solmath-fields | 204 | 406,880 |
| `all_p2`: every probed function of solmath-hash | 32 | 153,680 |
| `all`: every probed function of both crates | 236 | 564,512 |

The other profiles of `bench/size-cases.sh`, against `anchor` (difference in added bytes over the 97 programs other than `bare`):

| Profile | Settings | `linked_no_call` added | `m31_mul` added | Programs identical to `anchor` | Programs differing | Smallest difference | Largest difference | `all` added |
| :-- | :-- | --: | --: | --: | --: | --: | --: | --: |
| `anchor` | sBPF v3, fat LTO, 1 codegen unit, overflow checks on, opt-level 3 | 0 | 56 | 97 | 0 | 0 | 0 | 564,512 |
| `lto-unchecked` | `anchor` with overflow checks off | 0 | 56 | 97 | 0 | 0 | 0 | 564,512 |
| `cargo-default` | cargo release defaults (no LTO, 16 codegen units, checks off) | 0 | 56 | 29 | 68 | -11,240 | +13,192 | 564,856 |
| `cargo-default-checked` | `cargo-default` with overflow checks on | 0 | 56 | 29 | 68 | -11,240 | +13,192 | 564,856 |
| `opt-s` | `anchor` with opt-level "s" | 0 | 56 | 14 | 83 | -129,760 | +1,520 | 434,752 |
| `opt-z` | `anchor` with opt-level "z" | 0 | 56 | 12 | 85 | -71,224 | +18,256 | 493,288 |
| `v0` | `anchor` on sBPF v0 (`sbpf-solana-solana`) | 0 | 56 | 70 | 27 | +176 | +848 | 565,360 |

The programs are built and measured, not run. In profiles `opt-s` and `opt-z` the entrypoints of `all_p2` and `all` exceed the 4,096-byte sBPF stack frame; no other program of any profile does. Three builds of revision `bf874e4` (a Linux host in two directories, one of them a clean export, and a macOS host) gave the same stripped ELF, text and read-only data bytes in all 686 rows; between two builds the ELF bytes before stripping differed in at most 79 rows, by at most 120 bytes.

### Program size against other field libraries

`PROBE=size-compare bench/size-cases.sh PLATFORM_TOOLS_DIR anchor` builds the same kind of program for solmath-fields with solmath-hash, Starkraft `stark-field`, `sbpf-stark-preview` and Plonky3 0.8.0 at the revisions of the CU bench (177 programs, probe `bench/size-compare`). Each program builds its operands with the library's own constructor from integers and writes coordinates of the result back. Bytes are added stripped ELF bytes in profile `anchor`; CU is the figure of the CU bench with overflow checks on for the same operation and library. A dash marks an operation the library does not have. `stark-field` has BabyBear and its quartic extension only; `sbpf-stark-preview` has `m31_reduce64` and add and multiply of QM31 and of the BabyBear quartic extension only; neither has Poseidon2. [out/size-compare.md](out/size-compare.md) lists the functions each case calls.

| Operation | solmath bytes | CU | Starkraft bytes | CU | sbpf-stark-preview bytes | CU | Plonky3 0.8.0 bytes | CU |
| :-- | --: | --: | --: | --: | --: | --: | --: | --: |
| `m31.reduce` | 24 | 2.88 | – | – | 128 | 12.25 | – | – |
| `m31.add` | 64 | 3.12 | – | – | – | – | 312 | 7.86 |
| `m31.sub` | 80 | 3.88 | – | – | – | – | 344 | 10.79 |
| `m31.mul` | 56 | 2.88 | – | – | – | – | 352 | 12.75 |
| `m31.square` | 40 | 2.88 | – | – | – | – | 256 | 13.07 |
| `m31.inv` | 672 | 89.62 | – | – | – | – | 808 | 1,452.38 |
| `qm31.add` | 128 | 16.12 | – | – | 672 | 54.50 | 608 | 37.16 |
| `qm31.sub` | 144 | 15 | – | – | – | – | 664 | 52.94 |
| `qm31.mul` | 488 | 78 | – | – | 5,904 | 605 | 2,632 | 378.12 |
| `qm31.square` | 296 | 44 | – | – | – | – | 1,888 | 272.73 |
| `qm31.inv` | 1,184 | 190.12 | – | – | – | – | 3,920 | 1,856.25 |
| `bb.add` | 64 | 3.12 | 80 | 6.88 | – | – | 216 | 9.36 |
| `bb.sub` | 80 | 3.88 | 88 | 7 | – | – | 232 | 8.02 |
| `bb.mul` | 56 | 2.88 | 56 | 3 | – | – | 288 | 13.91 |
| `bb.square` | 40 | 2.88 | 40 | 2.88 | – | – | 264 | 13.75 |
| `bb.inv` | 664 | 88.62 | 224 | 462.62 | – | – | 976 | 1,321.62 |
| `bb4.add` | 128 | 16 | 144 | 42.61 | 192 | 24.05 | 400 | 46.62 |
| `bb4.sub` | 144 | 15 | 160 | 28.29 | – | – | 432 | 44.62 |
| `bb4.mul` | 344 | 68.50 | 376 | 71.50 | 2,552 | 983.16 | 1,240 | 244.21 |
| `bb4.square` | 232 | 38.75 | 1,040 | 47.41 | – | – | 1,232 | 172.89 |
| `bb4.inv` | 1,160 | 171.38 | 1,832 | 788.38 | – | – | 3,360 | 1,847.75 |
| `kb.add` | 64 | 3.12 | – | – | – | – | 216 | 9.20 |
| `kb.sub` | 80 | 3.88 | – | – | – | – | 232 | 8.18 |
| `kb.mul` | 56 | 2.88 | – | – | – | – | 288 | 13.90 |
| `kb.square` | 40 | 2.88 | – | – | – | – | 264 | 13.75 |
| `kb.inv` | 664 | 88.62 | – | – | – | – | 976 | 1,468.12 |
| `kb4.add` | 128 | 16 | – | – | – | – | 400 | 46.65 |
| `kb4.sub` | 144 | 15 | – | – | – | – | 432 | 44.63 |
| `kb4.mul` | 344 | 68.50 | – | – | – | – | 1,240 | 244.08 |
| `kb4.square` | 232 | 38.75 | – | – | – | – | 1,232 | 172.81 |
| `kb4.inv` | 1,152 | 170 | – | – | – | – | 3,360 | 1,852.75 |
| `gl.mul` | 504 | 35.87 | – | – | – | – | 744 | 69.45 |
| `gl.inv` | 5,432 | 1,878.75 | – | – | – | – | 2,976 | 3,017.62 |
| `gl.inv_vartime` | 656 | 245 | – | – | – | – | 2,976 | 3,017.62 |
| `gl5.mul` | 5,048 | 898.98 | – | – | – | – | 7,496 | 1,960.71 |
| `gl5.inv` | 31,832 | 4,553.62 | – | – | – | – | 17,128 | 8,525 |
| `gl5.inv_vartime` | 27,064 | 2,911.12 | – | – | – | – | 17,128 | 8,525 |
| `p2.m31w24.perm` | 13,568 | 8,575 | – | – | – | – | 7,640 | 37,811 |
| `p2.m31w24.compress` | 13,440 | 8,614 | – | – | – | – | 9,440 | 37,909.12 |
| `p2.m31w24.hash64` | 13,144 | 43,977 | – | – | – | – | 9,424 | 189,340.25 |
| `p2.m31w24.merkle` | 14,096 | 172,541 | – | – | – | – | 11,128 | 758,232 |
| `p2.bbw16.perm` | 19,256 | 4,624 | – | – | – | – | 13,632 | 20,959.62 |
| `p2.bbw16.compress` | 19,256 | 4,654 | – | – | – | – | 13,632 | 21,010.62 |
| `p2.bbw16.hash64` | 19,128 | 38,063 | – | – | – | – | 14,224 | 167,968.50 |
| `p2.bbw16.merkle` | 20,400 | 93,192 | – | – | – | – | 14,768 | 420,001 |
| `p2.bbw24.perm` | 32,912 | 8,224 | – | – | – | – | 15,048 | 40,316.50 |
| `p2.bbw24.compress` | 32,640 | 8,259 | – | – | – | – | 14,624 | 40,398.25 |
| `p2.bbw24.hash64` | 32,488 | 34,003 | – | – | – | – | 15,824 | 161,713 |
| `p2.bbw24.merkle` | 33,968 | 165,339 | – | – | – | – | 15,688 | 808,514 |
| `p2.kbw16.perm` | 15,376 | 4,823 | – | – | – | – | 13,384 | 20,750 |
| `p2.kbw16.compress` | 15,376 | 4,853 | – | – | – | – | 13,432 | 20,809 |
| `p2.kbw16.hash64` | 15,248 | 39,655 | – | – | – | – | 13,984 | 166,456.50 |
| `p2.kbw16.merkle` | 16,520 | 97,172 | – | – | – | – | 14,464 | 416,065 |
| `p2.kbw24.perm` | 26,392 | 7,680 | – | – | – | – | 14,512 | 35,772.25 |
| `p2.kbw24.compress` | 26,120 | 7,715 | – | – | – | – | 14,160 | 35,876 |
| `p2.kbw24.hash64` | 25,968 | 31,827 | – | – | – | – | 15,360 | 143,584.50 |
| `p2.kbw24.merkle` | 27,448 | 154,459 | – | – | – | – | 15,248 | 718,157 |
| `p2.glw8.perm` | 9,008 | 15,838 | – | – | – | – | 26,536 | 36,256.75 |
| `p2.glw8.compress` | 9,008 | 15,866.25 | – | – | – | – | 26,752 | 36,278.88 |
| `p2.glw8.hash64` | 9,032 | 254,483.75 | – | – | – | – | 27,536 | 580,434 |
| `p2.glw8.merkle` | 9,648 | 317,067 | – | – | – | – | 27,936 | 726,081 |
| `p2.glw12.perm` | 11,320 | 22,676.75 | – | – | – | – | 26,712 | 51,480.62 |
| `p2.glw12.compress` | 11,064 | 22,714.75 | – | – | – | – | 27,024 | 51,527 |
| `p2.glw12.hash64` | 11,088 | 182,618.75 | – | – | – | – | 27,808 | 412,179.25 |
| `p2.glw12.merkle` | 11,800 | 454,407 | – | – | – | – | 28,192 | 1,031,273 |
| `p2.glw16.perm` | 13,384 | 29,046.62 | – | – | – | – | 21,088 | 67,752.62 |
| `p2.glw16.compress` | 12,856 | 29,108.12 | – | – | – | – | 21,344 | 67,773.88 |
| `p2.glw16.hash64` | 12,848 | 175,555.25 | – | – | – | – | 21,040 | 406,776.50 |
| `p2.glw16.merkle` | 13,688 | 581,785 | – | – | – | – | 22,536 | 1,356,828 |
| `qm31.mul_karatsuba9` | – | – | – | – | 4,824 | 461 | – | – |
| `bb4.mul_schoolbook` | – | – | – | – | 6,808 | 1,567.86 | – | – |

`qm31.mul_karatsuba9` and `bb4.mul_schoolbook` are the second multiply functions of `sbpf-stark-preview`; its `mul_rank7` is in the `qm31.mul` and `bb4.mul` rows. `gl.inv` and `gl5.inv` call the fixed-chain `try_inv` of solmath-fields and `gl.inv_vartime` and `gl5.inv_vartime` its `try_inv_vartime`; the Plonky3 figure in all four rows is its one `try_inverse`. The `hash64` rows hash 64 field elements. The `merkle` CU figures are for a path of depth 20 (`merkle20_verify` for solmath-hash, `merkle20` for Plonky3, whose path loop is the one of the CU bench).

The Linux clean export and the macOS build of revision `bf874e4` gave the same stripped ELF, text and read-only data bytes in all 177 rows (before stripping: at most 8 rows differed, by 8 bytes), and no program exceeds the stack frame.

| Program | solmath bytes | Starkraft bytes | sbpf-stark-preview bytes | Plonky3 0.8.0 bytes |
| :-- | --: | --: | --: | --: |
| `set.bb_core`: BabyBear and its quartic extension: base add, sub, mul, inverse; extension add, sub, mul, square, inverse, mul by base | 2,976 | 4,120 | – | 8,096 |
| `set.m31_core`: M31 and QM31: base add, sub, mul, inverse; extension add, sub, mul, square, inverse, mul by base | 2,848 | – | – | 10,888 |
| `set.qm31_add_mul`: QM31 add and mul | 640 | – | 6,456 | 3,280 |
| `set.bb4_add_mul`: BabyBear quartic extension add and mul | 496 | 544 | 2,760 | 1,640 |
| `set.m31w24_hash_merkle`: Poseidon2 M31 width 24: hash of 64 elements and Merkle path check | 14,576 | – | – | 13,576 |
| `set.bbw24_hash_merkle`: Poseidon2 BabyBear width 24: hash of 64 elements and Merkle path check | 34,384 | – | – | 17,232 |
| `set.m31_core_hash_merkle`: set.m31_core with set.m31w24_hash_merkle | 17,424 | – | – | 23,728 |
| depends on the library, calls nothing | 0 | 0 | 0 | 0 |

```sh
bench/size-cases.sh PLATFORM_TOOLS_DIR > bench/out/size-cases.tsv
python3 bench/size-cases/report.py > bench/out/size-cases.md
PROBE=size-compare bench/size-cases.sh PLATFORM_TOOLS_DIR anchor > bench/out/size-compare.tsv
python3 bench/size-compare/report.py > bench/out/size-compare.md
```

## Full tables

The [generated tables](out/TABLES.md) below use rounded figures. Each pair lists overflow checks off and on. For differences within 0.5% or 0.05 CU the table gives the first measurement.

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
| `qm31.sub` | QM31 sub | 15.0 |  | 44.7 / 52.9 |  |  |  |  |  | 26.2 / 51.0 |  |  |  |
| `qm31.neg` | QM31 neg incl. black_box | 18.6 |  |  |  |  |  |  |  | 27.0 / 38.5 |  |  |  |
| `qm31.mul` | QM31 mul | 78.5 / 78.0 |  | 314 / 378 |  | 605 |  |  |  | 281 / 379 |  |  |  |
| `qm31.square` | QM31 square | 44.0 |  | 241 / 273 |  |  |  |  |  | 244 / 347 |  |  |  |
| `qm31.mul_base` | QM31 mul by M31 | 9.62 |  |  |  |  |  |  |  |  |  |  |  |
| `qm31.inv` | QM31 inverse | 190 |  | 1,386 / 1,856 |  |  |  |  |  | 1,294 / 1,376 |  |  |  |
| `qm31.bytes` | QM31 to/from_le_bytes round trip | 137 |  |  |  |  |  |  |  |  |  |  |  |
| `qm31.mul_karatsuba9` | QM31 mul (mul_karatsuba9) |  |  |  |  | 461 |  |  |  |  |  |  |  |
| `quintic.add` | Quintic add | 18.8 / 18.9 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.sub` | Quintic sub | 23.8 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.mul` | Quintic mul | 126 / 126 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.square` | Quintic square | 66.1 / 66.6 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.mul_base` | Quintic mul by M31 | 11.9 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.inv` | Quintic inverse | 587 |  |  |  |  |  |  |  |  |  |  |  |
| `quintic.bytes` | Quintic to/from_le_bytes round trip | 29.4 / 30.0 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.add` | Decic add | 40.0 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.sub` | Decic sub | 49.9 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.mul` | Decic mul | 510 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.square` | Decic square | 326 / 341 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.inv` | Decic inverse | 1,044 |  |  |  |  |  |  |  |  |  |  |  |
| `decic.bytes` | Decic to/from_le_bytes round trip | 64.2 |  |  |  |  |  |  |  |  |  |  |  |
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
| `dot.bb` | BabyBear dot_product, 1,000 terms | 4,905 |  | 6,964 / 23,860 |  |  |  |  |  |  |  |  |  |
| `dot.kb` | KoalaBear dot_product, 1,000 terms | 4,905 |  | 6,922 / 23,884 |  |  |  |  |  |  |  | 5,772 |  |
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
| `kb5.sub` | KoalaBear Ext5 sub | 24.6 / 23.8 |  | 58.9 / 59.4 |  |  |  |  |  |  | 39.5 / 47.5 |  |  |
| `kb5.mul` | KoalaBear Ext5 mul | 134 / 133 |  | 324 / 443 |  |  |  |  |  |  | 144 / 248 |  |  |
| `kb5.mul_base` | KoalaBear Ext5 mul by base | 12.1 / 11.9 |  |  |  |  |  |  |  |  | 11.9 |  |  |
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
| `bb5.sub` | BabyBear Ext5 sub | 23.5 |  | 59.4 |  |  |  |  |  |  |  |  |  |
| `bb5.neg` | BabyBear Ext5 neg incl. black_box | 32.8 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.mul` | BabyBear Ext5 mul | 119 |  | 295 / 376 |  |  |  |  |  |  |  |  |  |
| `bb5.square` | BabyBear Ext5 square | 62.4 |  | 216 / 242 |  |  |  |  |  |  |  |  |  |
| `bb5.mul_base` | BabyBear Ext5 mul by base | 11.9 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.frobenius` | BabyBear Ext5 frobenius | 9.62 |  | 85.8 |  |  |  |  |  |  |  |  |  |
| `bb5.inv` | BabyBear Ext5 inverse | 374 |  | 1,976 / 2,573 |  |  |  |  |  |  |  |  |  |
| `bb5.bytes` | BabyBear Ext5 to/from_le_bytes round trip | 27.8 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.dot_base` | BabyBear Ext5 dot_base, 256 terms | 6,141 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.dot_product` | BabyBear Ext5 dot_product, 256 terms | 35,305 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.batch_inv` | BabyBear Ext5 batch_inv, 64 elements | 20,930 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.eval_poly` | BabyBear Ext5 eval_poly, 64 terms | 8,646 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.mul_add` | BabyBear Ext5 mul_add | 128 |  |  |  |  |  |  |  |  |  |  |  |
| `bb5.mul_double` | BabyBear Ext5 mul_double | 129 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.add` | BabyBear Ext10 add | 43.4 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.sub` | BabyBear Ext10 sub | 72.1 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.neg` | BabyBear Ext10 neg incl. black_box | 53.9 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.mul` | BabyBear Ext10 mul | 515 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.square` | BabyBear Ext10 square | 342 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.mul_base` | BabyBear Ext10 mul by base | 26.6 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.mul_f` | BabyBear Ext10 mul by Ext5 | 271 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.inv` | BabyBear Ext10 inverse | 860 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.bytes` | BabyBear Ext10 to/from_le_bytes round trip | 52.6 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.dot_f` | BabyBear Ext10 dot_f, 64 terms | 18,742 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.dot_product` | BabyBear Ext10 dot_product, 64 terms | 31,044 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.batch_inv` | BabyBear Ext10 batch_inv, 64 elements | 49,210 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.dot_base` | BabyBear Ext10 dot_base, 64 terms | 4,995 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.mul_add` | BabyBear Ext10 mul_add | 534 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.neg` | KoalaBear Ext5 neg incl. black_box | 32.8 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.square` | KoalaBear Ext5 square | 72.2 / 71.9 |  | 272 / 338 |  |  |  |  |  |  |  |  |  |
| `kb5.frobenius` | KoalaBear Ext5 frobenius | 67.2 / 66.8 |  | 143 / 156 |  |  |  |  |  |  |  |  |  |
| `kb5.bytes` | KoalaBear Ext5 to/from_le_bytes round trip | 27.8 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.dot_product` | KoalaBear Ext5 dot_product, 256 terms | 35,318 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.batch_inv` | KoalaBear Ext5 batch_inv, 64 elements | 30,217 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.eval_poly` | KoalaBear Ext5 eval_poly, 64 terms | 8,461 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.mul_add` | KoalaBear Ext5 mul_add | 134 / 135 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.mul_double` | KoalaBear Ext5 mul_double | 137 / 136 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.add` | KoalaBear Ext10 add | 43.4 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.sub` | KoalaBear Ext10 sub | 72.1 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.neg` | KoalaBear Ext10 neg incl. black_box | 53.6 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.mul` | KoalaBear Ext10 mul | 536 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.square` | KoalaBear Ext10 square | 379 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.mul_base` | KoalaBear Ext10 mul by base | 26.9 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.mul_f` | KoalaBear Ext10 mul by Ext5 | 296 |  |  |  |  |  |  |  |  |  |  |  |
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
| `gl.mul` | Goldilocks mul | 35.9 |  | 64.9 / 69.5 |  |  |  |  |  |  |  |  |  |
| `gl.square` | Goldilocks square | 24.1 |  | 63.6 / 68.5 |  |  |  |  |  |  |  |  |  |
| `gl.reduce` | Goldilocks reduce(u64) incl. one xor | 3 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.inv` | Goldilocks inverse (fixed chain; Plonky3 is variable-time) | 1,879 |  | 1,632 / 3,018 |  |  |  |  |  |  |  |  |  |
| `gl.pow` | Goldilocks pow(64-bit exp) | 2,963 |  | 6,379 / 6,910 |  |  |  |  |  |  |  |  |  |
| `gl.bytes` | Goldilocks to/from_le_bytes round trip | 5.62 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.u64` | Goldilocks get/new round trip | 5.62 |  | 5.62 |  |  |  |  |  |  |  |  |  |
| `gl2.add` | Goldilocks Ext2 add | 12.8 |  | 29.0 / 27.6 |  |  |  |  |  |  |  |  |  |
| `gl2.sub` | Goldilocks Ext2 sub | 7.99 |  | 13.8 / 14.5 |  |  |  |  |  |  |  |  |  |
| `gl2.neg` | Goldilocks Ext2 neg incl. black_box | 12.6 |  | 12.6 |  |  |  |  |  |  |  |  |  |
| `gl2.mul` | Goldilocks Ext2 mul | 157 |  | 332 / 355 |  |  |  |  |  |  |  |  |  |
| `gl2.square` | Goldilocks Ext2 square | 110 |  | 276 / 289 |  |  |  |  |  |  |  |  |  |
| `gl2.mul_base` | Goldilocks Ext2 mul by base | 68.9 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.inv` | Goldilocks Ext2 inverse (fixed chain; Plonky3 is variable-time) | 2,041 |  | 1,957 / 3,374 |  |  |  |  |  |  |  |  |  |
| `gl2.bytes` | Goldilocks Ext2 to/from_le_bytes round trip | 13.8 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.add` | Goldilocks Ext5 add | 43.8 |  | 79.6 / 73.6 |  |  |  |  |  |  |  |  |  |
| `gl5.sub` | Goldilocks Ext5 sub | 26.3 |  | 41.5 / 42.7 |  |  |  |  |  |  |  |  |  |
| `gl5.neg` | Goldilocks Ext5 neg incl. black_box | 27.9 |  | 33.2 |  |  |  |  |  |  |  |  |  |
| `gl5.mul` | Goldilocks Ext5 mul | 899 |  | 1,910 / 1,961 |  |  |  |  |  |  |  |  |  |
| `gl5.square` | Goldilocks Ext5 square | 632 |  | 1,186 / 1,225 |  |  |  |  |  |  |  |  |  |
| `gl5.mul_base` | Goldilocks Ext5 mul by base | 185 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.inv` | Goldilocks Ext5 inverse (fixed chain; Plonky3 is variable-time) | 4,554 |  | 7,024 / 8,525 |  |  |  |  |  |  |  |  |  |
| `gl5.bytes` | Goldilocks Ext5 to/from_le_bytes round trip | 27.5 |  |  |  |  |  |  |  |  |  |  |  |
| `ip.gl` | Goldilocks 1,000-term inner product | 53,664 |  | 82,726 / 86,725 |  |  |  |  |  |  |  |  |  |
| `dot.gl` | Goldilocks dot_product, 1,000 terms | 29,101 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.sum` | Goldilocks sum, 1,000 terms | 4,024 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.eval_poly` | Goldilocks eval_poly, 1,000 terms | 36,205 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.batch_inv` | Goldilocks batch_inv, 64 elements | 10,373 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.dot_base` | Goldilocks Ext2 dot_base, 256 terms | 17,471 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.dot_product` | Goldilocks Ext2 dot_product, 256 terms | 36,364 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.batch_inv` | Goldilocks Ext2 batch_inv, 64 elements | 19,556 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.eval_poly` | Goldilocks Ext2 eval_poly, 64 terms | 9,794 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.dot_base` | Goldilocks Ext5 dot_base, 256 terms | 43,615 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.dot_product` | Goldilocks Ext5 dot_product, 256 terms | 227,574 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.batch_inv` | Goldilocks Ext5 batch_inv, 64 elements | 187,162 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.eval_poly` | Goldilocks Ext5 eval_poly, 64 terms | 55,052 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.inv_vartime` | Goldilocks variable-time inverse (same inputs as gl.inv) | 245 |  | 1,632 / 3,018 |  |  |  |  |  |  |  |  |  |
| `gl.inv_vartime_fresh` | Goldilocks variable-time inverse, fresh input each time, incl. one reduce(x ^ k) | 261 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.inv_fresh` | Goldilocks fixed-chain inverse, fresh input each time, incl. one reduce(x ^ k) | 1,882 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.inv_vartime` | Goldilocks Ext2 variable-time inverse | 489 |  | 1,957 / 3,374 |  |  |  |  |  |  |  |  |  |
| `gl5.inv_vartime` | Goldilocks Ext5 variable-time inverse | 2,911 |  | 7,024 / 8,525 |  |  |  |  |  |  |  |  |  |
| `gl.batch_inv_vartime` | Goldilocks batch_inv_vartime, 64 elements | 8,688 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.batch_inv_vartime` | Goldilocks Ext2 batch_inv_vartime, 64 elements | 18,317 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.batch_inv_vartime` | Goldilocks Ext5 batch_inv_vartime, 64 elements | 185,187 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.glw8.perm` | Goldilocks width 8 Poseidon2 permutation | 15,838 |  | 33,768 / 36,257 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.hash8` | Goldilocks width 8 hash of 8 elements | 31,831 |  | 67,615 / 72,596 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.hash16` | Goldilocks width 8 hash of 16 elements | 63,630 |  | 135,185 / 145,160 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.hash64` | Goldilocks width 8 hash of 64 elements | 254,484 |  | 540,547 / 580,434 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.compress` | Goldilocks width 8 2-to-1 compress | 15,866 |  | 33,783 / 36,279 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.merkle20` | Goldilocks width 8 depth-20 Merkle path | 317,062 |  | 676,198 / 726,081 |  |  |  |  |  |  |  |  |  |
| `p2.glw8.pair32` | Goldilocks width 8 hash of two 32-byte values | 47,783 |  | 101,609 / 109,074 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.perm` | Goldilocks width 12 Poseidon2 permutation | 22,677 |  | 48,148 / 51,481 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.hash8` | Goldilocks width 12 hash of 8 elements | 22,865 |  | 48,246 / 51,581 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.hash16` | Goldilocks width 12 hash of 16 elements | 45,696 |  | 96,438 / 103,104 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.hash64` | Goldilocks width 12 hash of 64 elements | 182,619 |  | 385,508 / 412,179 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.compress` | Goldilocks width 12 2-to-1 compress | 22,715 |  | 48,197 / 51,527 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.merkle20` | Goldilocks width 12 depth-20 Merkle path | 454,143 |  | 964,586 / 1,031,273 |  |  |  |  |  |  |  |  |  |
| `p2.glw12.pair32` | Goldilocks width 12 hash of two 32-byte values | 45,677 |  | 96,578 / 103,252 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.perm` | Goldilocks width 16 Poseidon2 permutation | 29,047 |  | 63,225 / 67,753 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.hash8` | Goldilocks width 16 hash of 8 elements | 29,235 |  | 63,331 / 67,859 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.hash16` | Goldilocks width 16 hash of 16 elements | 58,415 |  | 126,564 / 135,610 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.hash64` | Goldilocks width 16 hash of 64 elements | 175,555 |  | 379,614 / 406,776 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.compress` | Goldilocks width 16 2-to-1 compress | 29,108 |  | 63,242 / 67,774 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.merkle20` | Goldilocks width 16 depth-20 Merkle path | 581,878 |  | 1,266,266 / 1,356,828 |  |  |  |  |  |  |  |  |  |
| `p2.glw16.pair32` | Goldilocks width 16 hash of two 32-byte values | 29,393 |  | 63,510 / 68,050 |  |  |  |  |  |  |  |  |  |
| `bb5.batch_inv_into` | BabyBear Ext5 batch_inv_into, 64 elements | 20,248 |  |  |  |  |  |  |  |  |  |  |  |
| `bb10.batch_inv_into` | BabyBear Ext10 batch_inv_into, 64 elements | 49,455 |  |  |  |  |  |  |  |  |  |  |  |
| `kb5.batch_inv_into` | KoalaBear Ext5 batch_inv_into, 64 elements | 28,028 / 27,644 |  |  |  |  |  |  |  |  |  |  |  |
| `kb10.batch_inv_into` | KoalaBear Ext10 batch_inv_into, 64 elements | 59,577 |  |  |  |  |  |  |  |  |  |  |  |
| `gl.batch_inv_into` | Goldilocks batch_inv_into, 64 elements | 9,816 |  |  |  |  |  |  |  |  |  |  |  |
| `gl2.batch_inv_into` | Goldilocks Ext2 batch_inv_into, 64 elements | 19,489 |  |  |  |  |  |  |  |  |  |  |  |
| `gl5.batch_inv_into` | Goldilocks Ext5 batch_inv_into, 64 elements | 184,745 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.glw8.merkle20_verify` | Goldilocks width 8 merkle::verify_path depth 20 | 317,067 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.glw12.merkle20_verify` | Goldilocks width 12 merkle::verify_path depth 20 | 454,407 |  |  |  |  |  |  |  |  |  |  |  |
| `p2.glw16.merkle20_verify` | Goldilocks width 16 merkle::verify_path depth 20 | 581,785 |  |  |  |  |  |  |  |  |  |  |  |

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
| `qm31.neg` | solmath-fields | 11.50 / 11.50 |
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
| `kb10.neg` | solmath-fields | 41.00 / 41.00 |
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
| koala-bear poseidon2 | 48,632 | 44,056 | 8 |
| goldilocks | 42,088 | 41,120 | 8 |
| goldilocks poseidon2 | 77,200 | 71,768 | 2,312 |

| function | frame bytes |
|:--|--:|
| bb5_batch_inv_into | 800 |
| goldilocksext5_batch_inv | 672 |
| goldilocksext5_batch_inv_vartime | 672 |
| p2_goldilocks_w16_hash64 | 648 |
| goldilocksext5_batch_inv_into | 616 |
| p2_goldilocks_w12_hash64 | 616 |
| kb10_batch_inv | 608 |
| kb10_batch_inv_into | 584 |
| bb10_batch_inv | 504 |
| bb10_batch_inv_into | 496 |
| (own frame) goldilocks::dot_chunk | 488 |
| goldilocksext5_dot_product | 368 |
| kb5_batch_inv_into | 344 |
| kb5_batch_inv | 320 |
| (own frame) goldilocks::14Gol::eval_poly | 304 |
| (own frame) poseidon2::permute | 288 |
| bb5_batch_inv | 280 |
| goldilocksext5_eval_poly | 248 |
| p2_babybear_w24_merkle_verify | 224 |
| p2_koalabear_w24_merkle_verify | 224 |
| (own frame) goldilocks::ext2_dot_pair | 216 |
| (own frame) goldilocks::ext5_dot_pair | 216 |
| (own frame) koala_bear::decic::5D::try_inv | 216 |
| goldilocksext5_mul | 216 |
| p2_babybear_w24_permute | 216 |
| p2_koalabear_w24_permute | 216 |
| p2_m31_w24_merkle_verify | 216 |
| p2_m31_w24_permute | 216 |
| (own frame) goldilocks::ext2_dot_coord_base | 200 |
| (own frame) goldilocks::ext5_dot_coord_base | 200 |
| goldilocksext5_dot_base | 200 |
| p2_goldilocks_w16_permute | 200 |
| (own frame) decic::5D::try_inv | 184 |
| (own frame) goldilocks::14Gol::try_inv | 184 |
| (own frame) goldilocks::14Gol::try_inv_vartime | 184 |
| p2_babybear_w16_merkle_verify | 184 |
| p2_goldilocks_w16_merkle_verify | 184 |
| p2_koalabear_w16_merkle_verify | 184 |
| p2_m31_w24_compress | 184 |
| (own frame) baby_bear::decic::5D::try_inv | 176 |
| goldilocksext2_batch_inv | 168 |
| goldilocksext2_batch_inv_into | 168 |
| goldilocksext2_batch_inv_vartime | 168 |
| kb10_mul | 168 |
| (own frame) poseidon2::add_col_reduce_init_partial | 160 |
| goldilocks_batch_inv | 152 |
| goldilocks_batch_inv_into | 152 |
| goldilocks_batch_inv_vartime | 152 |
| p2_babybear_w24_compress | 152 |
| p2_goldilocks_w12_merkle_verify | 152 |
| p2_koalabear_w24_compress | 152 |
| (own frame) koala_bear::quintic::7Q::eval_poly | 144 |
| (own frame) baby_bear::quintic::7Q::eval_poly | 136 |
| (own frame) koala_bear::quintic::inv_f | 136 |
| decic_mul | 136 |
| goldilocks_dot_product | 136 |
| kb5_pow | 136 |
| p2_goldilocks_w12_permute | 136 |
| p2_goldilocks_w16_compress | 136 |
| (own frame) goldilocks::ext5_dot_chunk | 128 |
| (own frame) goldilocks::poseidon2::w16::ext_linear | 128 |
| bb10_mul | 128 |
| bb5_pow | 128 |
| goldilocksext2_dot_product | 128 |
| p2_goldilocks_w8_merkle_verify | 128 |
| quintic_pow | 128 |
| (own frame) quintic::inv_f | 120 |
| bb5_eval_poly | 120 |
| goldilocksext5_square | 120 |
| kb5_dot_product | 120 |
| kb5_eval_poly | 120 |
| p2_babybear_w16_compress | 120 |
| p2_babybear_w16_permute | 120 |
| p2_koalabear_w16_compress | 120 |
| p2_koalabear_w16_permute | 120 |
| babybearext4_batch_inv | 112 |
| babybearext4_batch_inv_into | 112 |
| koalabearext4_batch_inv | 112 |
| koalabearext4_batch_inv_into | 112 |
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
| goldilocksext5_try_inv_vartime | 88 |
| koalabearext4_dot_product | 88 |
| bb5_dot_product | 80 |
| goldilocksext2_eval_poly | 80 |
| (own frame) goldilocks::10::eval_poly | 72 |
| goldilocks_eval_poly | 72 |
| p2_babybear_w24_hash64 | 72 |
| p2_goldilocks_w8_compress | 72 |
| p2_goldilocks_w8_permute | 72 |
| p2_koalabear_w24_hash64 | 72 |
| (own frame) goldilocks::poseidon2::w12::partial_step | 64 |
| (own frame) goldilocks::poseidon2::w8::ext_linear | 64 |
| p2_babybear_w16_hash64 | 64 |
| p2_goldilocks_w8_hash64 | 64 |
| p2_koalabear_w16_hash64 | 64 |
| p2_m31_w24_hash64 | 64 |
| (own frame) goldilocks::poseidon2::w16::partial_step | 56 |
| (own frame) poseidon2::full_round_carry | 48 |
| (own frame) poseidon2::partial_k2_last | 48 |
| kb5_mul | 48 |
| bb5_try_inv | 44 |
| kb5_try_inv | 44 |
| quintic_try_inv | 44 |
| (own frame) goldilocks::poseidon2::w8::partial_step | 40 |
| babybear_batch_inv | 40 |
| decic_square | 40 |
| kb10_square | 40 |
| koalabear_batch_inv | 40 |
| m31_batch_inv | 40 |
| (own frame) goldilocks::10::try_inv | 32 |
| babybear_batch_inv_into | 32 |
| kb10_mul_f | 32 |
| koalabear_batch_inv_into | 32 |
| m31_batch_inv_into | 32 |
| (own frame) baby_bear::poseidon2::w24::permute_lanes | 24 |
| (own frame) goldilocks::poseidon2::w12::full_round | 24 |
| (own frame) goldilocks::poseidon2::w16::full_round | 24 |
| (own frame) goldilocks::poseidon2::w8::full_round | 24 |
| babybearext4_try_inv | 24 |
| koalabearext4_try_inv | 24 |
| qm31_mul | 24 |
| qm31_try_inv | 24 |
| (own frame) goldilocks::ext2_dot_chunk | 16 |
| (own frame) koala_bear::poseidon2::w24::permute_lanes | 16 |
| bb10_square | 16 |
| goldilocks_pow | 16 |
| goldilocksext2_mul | 16 |
| goldilocksext2_square | 16 |
| goldilocksext2_try_inv | 16 |
| (own frame) koala_bear::poseidon2::w16::mix_all_cols | 8 |
| babybearext4wide_mul | 8 |
| bb5_mul | 8 |
| goldilocksext2_mul_base | 8 |
| goldilocksext2_try_inv_vartime | 8 |
| goldilocksext5_from_le_bytes | 8 |
| goldilocksext5_mul_base | 8 |
| koalabearext4wide_mul | 8 |
| quintic_mul | 8 |
