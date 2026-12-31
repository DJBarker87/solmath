# solmath-fields: sBPF performance results

Every compute-unit (CU) figure in this file is **measured** in Mollusk; none is estimated. Figures labelled *derived* are differences of two measured rows. The numbers are also in `results.json` (with the raw low/high step counts and CU totals behind each figure); `out/` holds the tab-separated outputs of the run.

## How the figures were obtained

- Target `sbpfv3-solana-solana` (sBPF v3), Anza platform-tools v1.57 (rustc 1.95.0-dev, anza-xyz/rust `ae660768`), `opt-level = 3`, fat LTO, `codegen-units = 1`, `panic = "abort"`. Each table is built twice, with `overflow-checks = false` and `= true`.
- Runner: mollusk-svm 0.17.1, loader v3. Each kernel runs an operation `n` times; the figure is `(CU(n_hi) - CU(n_lo)) / ((n_hi - n_lo) x ops per step)`, so program entry and setup cancel. The compute-unit limit is raised to 40,000,000 so that several Merkle paths fit in one run; per-operation figures are unaffected.
- Base-field and extension figures are averages over a dependent chain of eight operations per loop step and include loads, stores and the amortised loop branch. Binary extension operations use `(x, y) <- (y, f(x, y))` so that no work on either operand can be hoisted. A plain chain of `neg` folds to the identity under LLVM (Plonky3's M31 `neg` measured 0.00), so every `neg` kernel passes its operand through `core::hint::black_box`; the table of net figures subtracts a measured `black_box` baseline.
- Round trips through bytes or `u32` pass the encoded value through `black_box`, so they measure encode, memory round trip and decode together.
- The inner products iterate with `zip` (no bounds checks) and add each product with the library's own field addition.
- "Hash of two 32-byte values": the 64 bytes are split into 21 three-byte limbs and one one-byte limb (each below 2^24, injective), then hashed with the library's sponge. For solmath-fields this is `hash(domain, &[F; 22])`; for Plonky3 it is `PaddingFreeSponge` over the same permutation. The byte splitting is included.
- Depth-20 Merkle path: recompute the root from a leaf, 20 siblings and an index, compare with the stored root. solmath-fields uses its `compress`; Plonky3 uses `TruncatedPermutation<_, 2, DIGEST, WIDTH>` (DIGEST 10 for M31 width 24, 8 otherwise); the Aspis Pool row uses `merkle_node_compress_24_pool`.
- Plonky3's hashing constructions differ from ours (`PaddingFreeSponge` overwrites the rate and has no domain or length in the capacity). The cost of both is dominated by the number of permutations, which is the same for every row here.
- Instruction profiles come from Mollusk register traces (`runner` feature `trace`, `profile.py`): the executed instructions of a high-`n` trace minus a low-`n` trace, classified by mnemonic from `llvm-objdump` and attributed to ELF symbols. Since every executed sBPF instruction costs 1 CU here, the profile totals equal the CU figures. Output: `out/profile.txt`.
- CU counts are deterministic for a given ELF. Adding or removing unrelated kernels changes code layout and moves individual rows by up to about 4 CU (observed across the experiment builds); the main tables come from one build.

### Revisions

| item | revision |
|:--|:--|
| solmath-fields `src/` | translation base 2 `4496ed923bf7ee89a15ec28292c20ea5135b0a7b` (candidates 01 and 03 applied to BabyBear and KoalaBear; M31, QM31, Poseidon2, Quintic, Decic unchanged from `3034810c7492b24204860453ce6bc039d0973e0b`) |
| bench | branch `solmath-fields-release` |
| Plonky3 | `p3-baby-bear`, `p3-koala-bear`, `p3-mersenne-31`, `p3-field`, `p3-poseidon2`, `p3-symmetric` 0.6.1 (crates.io; `bench/program/Cargo.lock`) |
| Starkraft | `stark-field` from github.com/blueshift-gg/starkraft rev `447769e3bcf8faa72374bd6f17f6032a1df48454`, MIT licence; used as a dependency of the bench program only, nothing copied into the crate. It provides BabyBear and its quartic extension, no Poseidon2. |
| risc0-core | 3.0.2 (crates.io) |
| Aspis Pool permutation | `permute24_pool` and helpers, `merkle_node_compress_24_pool`, copied verbatim into `bench/program/src/aspis_pool_w24.rs` from public Aspis main `0313798f83b01c4b0bf468e8a402b617ec88c245` (sha256: `pair_forest_w24.rs` a9a6af28..., `aspis-core/src/field.rs` e5b23a8d..., `aspis-statement/src/poseidon24.rs` 35169fc7...). On 2,000 random states its output equals `solmath_fields::poseidon2::permute` bit for bit (host check). |
| host runner toolchain | rustc 1.98.0-nightly (2026-05-31) with `--ignore-rust-version`; the runner's toolchain does not affect CU counts |

### Commands

```
bench/run.sh PLATFORM_TOOLS_DIR                # all tables, results.json, out/
bench/run.sh PLATFORM_TOOLS_DIR --experiments  # also re-measure every patch in bench/experiments
bench/cu.sh PLATFORM_TOOLS_DIR false|true      # one CU table
bench/experiments/try.sh PLATFORM_TOOLS_DIR PATCH false|true   # one candidate, with differential tests
```

`RUNNER_TOOLCHAIN` and `RUNNER_FLAGS` select the host toolchain for the runner (Mollusk 0.17.1 declares rustc 1.98.1). The run used for this file: `RUNNER_TOOLCHAIN=nightly-2026-06-01 RUNNER_FLAGS=--ignore-rust-version bench/run.sh PLATFORM_TOOLS_DIR` (the platform-tools v1.57 directory installed by `cargo-build-sbf --tools-version v1.57`), on an Apple-silicon development machine; with the dependencies already compiled, that run peaked at 207 MB resident.

## Headline comparison

CU per operation; "a / b" is overflow-checks off / on, a single figure means both settings agree within 0.5%.

| operation | solmath-fields | Plonky3 0.6.1 | Starkraft | risc0-core |
|:--|--:|--:|--:|--:|
| M31 mul | 2.88 | 12.8 | | |
| BabyBear mul | 2.88 | 13.9 | 2.88 / 3.00 | 11.3 / 16.4 |
| KoalaBear mul | 2.88 | 13.9 | | |
| BabyBear add | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 | 6.36 |
| BabyBear sub | 3.88 | 8.02 | 6.00 / 7.00 | |
| BabyBear inverse | 95.6 | 970 / 1,322 | 463 | 933 / 1,238 |
| QM31 mul | 80.0 | 314 / 374 | | |
| BabyBear Ext4 add | 16.1 | 28.0 / 46.5 | 28.2 / 42.6 | 23.7 / 27.8 |
| BabyBear Ext4 sub | 14.9 | 44.7 | 26.9 / 28.3 | |
| BabyBear Ext4 mul | 68.0 | 182 / 244 | 71.8 | 332 / 403 |
| BabyBear Ext4 square | 38.9 | 144 / 173 | 46.9 / 47.4 | |
| BabyBear Ext4 inverse | 237 | 1,358 / 1,848 | 649 / 788 | 1,326 / 1,712 |
| KoalaBear Ext4 mul | 68.0 | 182 / 244 | | |
| M31 Poseidon2 width 24 | 11,743 | 35,281 / 37,811 | | |
| BabyBear Poseidon2 width 16 | 6,680 | 19,292 / 20,960 | | |
| BabyBear Poseidon2 width 24 | 12,179 | 37,605 / 41,874 | | |
| KoalaBear Poseidon2 width 16 | 6,859 | 18,950 / 21,673 | | |
| KoalaBear Poseidon2 width 24 | 11,441 | 31,747 / 35,772 | | |
| M31 depth-20 Merkle path | 235,952 | 706,311 / 756,951 | | |
| BabyBear w16 depth-20 Merkle path | 134,366 | 386,698 / 420,001 | | |
| M31 hash of two 32-byte values | 24,006 | 71,153 / 76,213 | | |
| BabyBear 1,000-term inner product (`zip` loop) | 11,028 | 24,139 / 27,144 | 14,019 | |
| BabyBear 1,000-term `dot_product` | 6,699 | | | |
| KoalaBear 1,000-term `dot_product` | 6,699 | | | |

The Aspis Pool's own width-24 permutation (same function, Mersenne reduction by shift-and-fold) measures 29,826 / 33,184 CU, its depth-20 Merkle path 597,611 / 664,771 CU, against 11,743 and 235,952 for this crate.

None of the solmath-fields base-field, Ext4, QM31, dot_product or Poseidon2 figures changes with overflow checks (they use wrapping arithmetic). `Quintic` and `Decic`, kept byte-identical to the Aspis verifier, do: quintic add 37.1 / 56.1, sub 33.2 / 65.6, mul 163 / 182; decic add 84.4 / 125, sub 67.6 / 145, mul 713 / 753, square 426 / 505, inverse 1,515 / 1,737.

### Where solmath-fields ties or loses (measured)

- **Starkraft ties** on BabyBear mul, square and `u32` round trip (2.88, 2.88, 5.62 CU): both libraries keep canonical residues and reduce with one `mod64`. Starkraft's `to/from_monty` round trip is 12.00 against our 11.75.
- **Starkraft's Ext4 byte round trip is cheaper**: 122 CU (`to/from_monty_bytes`) against 136 for our `to/from_le_bytes`; the two encodings differ (Montgomery form against canonical form).
- **Plonky3 wins M31 neg with overflow checks off**: net 1.00 CU (one `xor`) against our 3.00 (derived figures; with checks on Plonky3 is 4.00).
- Everywhere else in the table solmath-fields is cheaper, including BabyBear add (3.12 against 5.88/6.88), BabyBear sub (3.88 against 6.00/7.00), Ext4 mul (68.0 against 71.8), and 1,000-term inner product (6,699 via `dot_product` and 11,028 via a `zip` loop against 14,019).

### Changes relative to the figures in README.md

The README was measured with the earlier harness (`x <- x * y` with `y` fixed). With the both-operands-change harness used here, QM31 mul is 80.0 (README 72), quintic mul 163 (156), decic mul 713 (690); with overflow checks on, quintic mul is 182 (README 195) and decic mul 753 (731). M31 mul (2.88) and the M31 permutation (11,743) are unchanged.

## Instruction profile of the hot paths

From `out/profile.txt` (executed instructions per operation, overflow checks off):

| kernel | CU | mod64 | mul64 | load | store | other ALU, mov, branch |
|:--|--:|--:|--:|--:|--:|--:|
| M31 Poseidon2 w24 (ours) | 11,743 | 1,432 | 642 | 2,564 | 2,064 | 5,041 |
| BabyBear Poseidon2 w16 (ours) | 6,680 | 945 | 733 | 1,161 | 912 | 2,929 |
| BabyBear Poseidon2 w24 (ours) | 12,179 | 1,617 | 1,293 | 2,451 | 2,021 | 4,797 |
| KoalaBear Poseidon2 w16 (ours) | 6,859 | 796 | 556 | 1,379 | 1,044 | 3,084 |
| KoalaBear Poseidon2 w24 (ours) | 11,441 | 1,245 | 913 | 2,595 | 2,090 | 4,598 |
| M31 Poseidon2 w24, Aspis Pool | 29,829 | 0 | 858 | 2,456 | 1,149 | 25,366 (2,627 branches) |
| M31 Poseidon2 w24, Plonky3 | 35,320 | 0 | 644 | 2,913 | 1,211 | 30,552 (3,232 branches) |
| BabyBear Ext4 mul (ours) | 68.4 | 7 | 19 | 8 | 3.6 | 30.8 |
| BabyBear Ext4 square (ours) | 38.6 | 6 | 12 | 0.4 | 0.3 | 20 |
| QM31 mul (ours) | 80.0 | 6 | 16 | 10.9 | 5 | 42.1 |
| BabyBear Ext4 `to/from_le_bytes` (ours) | 138 | 0 | 0 | 40 | 46.6 | 51 |
| BabyBear inverse (ours) | 95.6 | 39 | 39 | 0 | 0 | 17.6 (one call) |
| BabyBear 1,000-term inner product, per term (ours) | 11.03 | 2 | 1 | 2 | 0 | 6 |

Observations:

1. **Field addition and subtraction in a dependent chain cost 5.3 and 6.1 CU, not 2.** When LLVM can prove the sum is below `2 P` (both operands canonical and already in registers) it replaces `x % P` by a compare, a conditional branch and a subtraction. On sBPF the `mod64` costs 1 CU, so the replacement costs more. When an operand comes straight from memory (inner product) the `mod64` stays and the addition costs 2 CU. Offsetting the sum by `P` (bound `3 P`) keeps the `mod64`: candidate 01.
2. **Memory traffic dominates Poseidon2**: loads and stores are 39% of the M31 permutation and 31-41% of the other four. The 24 (or 16) `u64` lanes live on the stack, and each full round makes three passes over them (S-box, 4x4 blocks, column sums), each loading and storing every lane. Fusing the passes: candidate 02.
3. **The Aspis Pool permutation** spends its extra 18,083 CU per call on shift-and-fold reduction with conditional subtraction (2,627 branches, 17,397 other ALU instructions, no `mod64`). Replacing it with this crate's `poseidon2::permute`, which produces identical output, would save 18,083 CU per permutation in the Pool. That is an Aspis change, outside this crate.
4. **Byte decoding is byte-wise.** The SBF backend lowers `u32::from_le_bytes` on a byte array of alignment 1 into four one-byte loads and shifts, and `to_le_bytes` into four one-byte stores. The Ext4 and QM31 byte round trips (136-138 CU) are 87 loads and stores. No safe-Rust change in the crate removes this; it is recorded, with no candidate.
5. **Inner products through the public API** cost 11.03 CU per term (two `mod64` per term). A dedicated `dot_product` reducing once per three terms costs 7.39: candidate 03.
6. Base-field inversion is a fixed addition chain: 39 `mul64` + `mod64` pairs and one call, 95.6 CU. Starkraft's inverse executes 61 such pairs with 62 branches and 184 other ALU instructions (463 CU); Plonky3 and risc0-core take 933-1,038 CU.

## Stack frames and heap

sBPF v3 gives each call a fixed 4,096-byte frame. `stack/` builds one non-inlined probe per public function (90 probes, generated by `stack/gen.py`); `stack.py` reads the lowest `[r10 - offset]` touched in each function's disassembly. The deepest frame in the crate is **392 bytes** (`poseidon2::permute`, M31 width 24, its own `#[inline(never)]` frame); no function comes near the ~2 KiB flag. A caller that invokes a permutation through `compress` or `hash` uses at most 216 bytes of its own frame. Full list in `out/stack.tsv` and in the tables below.

The crate is `no_std` with no `alloc` dependency: no function allocates, and the size probes below link without a global allocator.

## Code size

`size/` is a minimal program whose entrypoint uses every arithmetic operation of one field and its extension (and, with `poseidon2`, both permutation widths, `hash` and `compress`) on instruction data. Same profile as above.

| features | ELF bytes | delta over empty program | .text bytes | .rodata bytes |
|:--|--:|--:|--:|--:|
| none (bare entrypoint) | 800 | 0 | 16 | 8 |
| m31 (M31 + QM31) | 2,536 | 1,736 | 1,752 | 8 |
| m31 + poseidon2 (width 24) | 16,224 | 15,424 | 14,208 | 864 |
| baby-bear (BabyBear + Ext4) | 3,312 | 2,512 | 2,432 | 8 |
| baby-bear + poseidon2 (widths 16 and 24) | 26,264 | 25,464 | 23,280 | 1,432 |
| koala-bear (KoalaBear + Ext4) | 3,320 | 2,520 | 2,440 | 8 |
| koala-bear + poseidon2 (widths 16 and 24) | 25,848 | 25,048 | 22,816 | 1,464 |

The `m31` feature also compiles `Quintic` and `Decic`; they add nothing unless called (not exercised by the probe).

## Optimisation candidates

Candidates 01 and 03 were adopted at translation base 2 (`4496ed923bf7ee89a15ec28292c20ea5135b0a7b`); the `dot_product` implementation uses slice advancement (`a = &a[3..]`, `b = &b[3..]`) so Charon/Aeneas translates it directly without `chunks_exact` slice patterns, measuring 6,699 CU per 1,000 terms in both overflow-check settings (versus 7,391 CU for the `chunks_exact` experiment). Candidates 02, 04Q, and all `*.FROZEN.patch` patches remain unapplied (`src/m31.rs`, `src/qm31.rs`, `src/poseidon2.rs`, `src/quintic.rs`, and `src/decic.rs` stay byte-identical to `3034810c7492b24204860453ce6bc039d0973e0b`).

Each candidate patch under `bench/experiments/` was measured against the pre-patch baseline by `experiments/try.sh` (copy of the crate, patch applied, `cargo test --release` differential tests, full CU table). All six passed the 13 differential tests (bit-identical outputs against Plonky3 and the schoolbook references). Measured deltas, per row, are in `experiments/measured.tsv`. Ranked by CU saved per function body changed:

| rank | patch | functions whose bodies change (or are added) | measured gain | proof cost |
|--:|:--|:--|:--|:--|
| 1 | `03-bb-kb-dot-product.patch` | adds `BabyBear::dot_product`, `KoalaBear::dot_product`; no existing body changes | 1,000-term inner product 11,030 -> 7,391 CU (-33%), both settings | two new functions to verify; nothing existing invalidated |
| 2 | `02-bb-kb-poseidon2-fused-rounds.patch` | `permute_lanes` in the four BabyBear/KoalaBear modules; adds `full_round_fused` (4 modules) and `partial_rounds_fused` (used at width 16) | per permutation: BabyBear w16 6,680 -> 5,456 (-1,224), w24 12,179 -> 10,783 (-1,396); KoalaBear w16 6,859 -> 5,496 (-1,363), w24 11,441 -> 10,402 (-1,039); Merkle-20 paths -20,780 to -27,920; both settings | the BabyBear and KoalaBear `permute` correctness proofs (round structure changes; the arithmetic per lane is the same) |
| 3 | `02F-m31-poseidon2-fused-full-rounds.FROZEN.patch` | M31 `permute_lanes`, adds `full_round_fused` | 11,743 -> 10,438 (-1,305, -11%) per permutation; Merkle-20 -26,100 | **frozen: Aspis Pool depends on src/poseidon2.rs**; would invalidate `permute_correct` |
| 4 | `04Q-quintic-add-sub-mod64.ASPIS-IDENTICAL.patch` | `Quintic::add`, `Quintic::sub` | checks off: add 37.1 -> 18.8, sub 33.2 -> 23.6, decic add 84.4 -> 40.0, decic mul 713 -> 673, but decic square 426 -> 450; checks on: add 56.1 -> 18.8, sub 65.6 -> 23.6, decic mul 753 -> 681, decic square 505 -> 446 | quintic.rs is byte-identical to the Aspis verifier, whose Lean proofs refer to it; the patch breaks that identity |
| 5 | `01-bb-kb-add-sub-keep-mod64.patch` | `BabyBear::add`, `BabyBear::sub`, `KoalaBear::add`, `KoalaBear::sub` | dependent chain: add 5.35 -> 3.12, sub 6.31 -> 3.88; Ext4 add 20.9 -> 16.1, Ext4 sub 22.4 -> 14.9; both settings. In the inner product, where one operand comes from memory and the `mod64` was already kept, the patch changes nothing measurable (11,030 -> 11,028) | four base lemmas (`add_correct`, `sub_correct` per field) and any proof that unfolds `add`/`sub` |
| 6 | `01F-m31-add-sub-keep-mod64.FROZEN.patch` | `M31::add`, `M31::sub` | add 5.34 -> 3.12, sub 6.11 -> 3.88, QM31 add 20.9 -> 16.1, QM31 sub 22.7 -> 14.9 | **frozen: Aspis Pool depends on src/m31.rs**; `add_correct`, `sub_correct` and everything above them |

`03F-m31-dot-product.FROZEN.patch` adds `M31::dot_product` (1,000 terms: 11,030 -> 7,390 CU); it touches src/m31.rs only by addition, but the file is frozen. Rows unrelated to a patch moved by up to about 4 CU in each experiment build (code layout).

Two further observations without a patch: fusing the partial rounds as well helps width 16 (included in patch 02) but makes width 24 slower (BabyBear 14,529, KoalaBear 14,152 against 12,179 and 11,441), because LLVM then stops unrolling the 23-lane inner loop; and the byte codecs (observation 4) have no safe-Rust fix.

## Full tables

Generated by `make_results.py` from `out/` (`out/TABLES.md`). "a / b" is overflow-checks off / on.

| key | operation | solmath-fields | Plonky3 0.6.1 | Starkraft stark-field | risc0-core 3.0.2 | Aspis Pool (vendored) |
|:--|:--|--:|--:|--:|--:|--:|
| `m31.add` | M31 add | 5.34 | 7.86 |  |  |  |
| `m31.sub` | M31 sub | 6.11 | 7.76 / 10.8 |  |  |  |
| `m31.neg` | M31 neg incl. black_box | 7.62 | 5.62 / 8.62 |  |  |  |
| `m31.mul` | M31 mul | 2.88 | 12.8 |  |  |  |
| `m31.square` | M31 square | 2.88 | 13.1 |  |  |  |
| `m31.reduce` | M31 reduce(u64) incl. one xor | 2.88 |  |  |  |  |
| `m31.inv` | M31 inverse | 93.6 | 1,027 / 1,452 |  |  |  |
| `m31.bytes` | M31 to/from_le_bytes round trip | 5.62 |  |  |  |  |
| `m31.u32` | M31 get/new round trip | 5.62 | 18.6 |  |  |  |
| `qm31.add` | QM31 add | 20.9 / 20.6 | 33.8 / 37.2 |  |  |  |
| `qm31.sub` | QM31 sub | 22.7 / 24.2 |  |  |  |  |
| `qm31.neg` | QM31 neg incl. black_box | 22.6 |  |  |  |  |
| `qm31.mul` | QM31 mul | 80.0 | 314 / 374 |  |  |  |
| `qm31.mul_base` | QM31 mul by M31 | 9.62 |  |  |  |  |
| `qm31.bytes` | QM31 to/from_le_bytes round trip | 136 |  |  |  |  |
| `qm31.square` | QM31 square |  | 255 / 302 |  |  |  |
| `quintic.add` | Quintic add | 37.1 / 56.1 |  |  |  |  |
| `quintic.sub` | Quintic sub | 33.2 / 65.6 |  |  |  |  |
| `quintic.mul` | Quintic mul | 163 / 182 |  |  |  |  |
| `quintic.square` | Quintic square | 111 / 112 |  |  |  |  |
| `quintic.mul_base` | Quintic mul by M31 | 11.9 / 12.1 |  |  |  |  |
| `quintic.inv` | Quintic inverse | 769 / 782 |  |  |  |  |
| `quintic.bytes` | Quintic to/from_le_bytes round trip | 30.0 |  |  |  |  |
| `decic.add` | Decic add | 84.4 / 125 |  |  |  |  |
| `decic.sub` | Decic sub | 67.6 / 145 |  |  |  |  |
| `decic.mul` | Decic mul | 713 / 753 |  |  |  |  |
| `decic.square` | Decic square | 426 / 505 |  |  |  |  |
| `decic.inv` | Decic inverse | 1,515 / 1,737 |  |  |  |  |
| `decic.bytes` | Decic to/from_le_bytes round trip | 64.4 |  |  |  |  |
| `bb.add` | BabyBear add | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 | 6.36 |  |
| `bb.sub` | BabyBear sub | 3.88 | 8.02 | 6 / 7 |  |  |
| `bb.neg` | BabyBear neg incl. black_box | 7.62 | 8.75 | 8.75 |  |  |
| `bb.mul` | BabyBear mul | 2.88 | 13.9 | 2.88 / 3 | 11.3 / 16.4 |  |
| `bb.square` | BabyBear square | 2.88 | 13.8 | 2.88 |  |  |
| `bb.reduce` | BabyBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |
| `bb.inv` | BabyBear inverse | 95.6 | 970 / 1,322 | 463 | 933 / 1,238 |  |
| `bb.bytes` | BabyBear to/from_le_bytes round trip | 5.62 |  |  |  |  |
| `bb.u32` | BabyBear get/new round trip | 5.62 | 16.6 | 5.62 |  |  |
| `bb.monty` | BabyBear to/from_monty round trip | 11.8 |  | 12.0 |  |  |
| `bb4.add` | BabyBear Ext4 add | 16.1 | 28.0 / 46.5 | 28.2 / 42.6 | 23.7 / 27.8 |  |
| `bb4.sub` | BabyBear Ext4 sub | 14.9 | 44.7 | 26.9 / 28.3 |  |  |
| `bb4.mul` | BabyBear Ext4 mul | 68.0 | 182 / 244 | 71.8 | 332 / 403 |  |
| `bb4.square` | BabyBear Ext4 square | 38.9 | 144 / 173 | 46.9 / 47.4 |  |  |
| `bb4.mul_base` | BabyBear Ext4 mul by base | 9.62 |  |  |  |  |
| `bb4.inv` | BabyBear Ext4 inverse | 237 | 1,358 / 1,848 | 649 / 788 | 1,326 / 1,712 |  |
| `bb4.bytes` | BabyBear Ext4 to/from_le_bytes round trip | 136 |  | 122 |  |  |
| `kb.add` | KoalaBear add | 3.12 | 6.2 / 9.2 |  |  |  |
| `kb.sub` | KoalaBear sub | 3.88 | 8.18 |  |  |  |
| `kb.neg` | KoalaBear neg incl. black_box | 7.62 | 8.75 |  |  |  |
| `kb.mul` | KoalaBear mul | 2.88 | 13.9 |  |  |  |
| `kb.square` | KoalaBear square | 2.88 | 13.8 |  |  |  |
| `kb.reduce` | KoalaBear reduce(u64) incl. one xor | 2.88 |  |  |  |  |
| `kb.inv` | KoalaBear inverse | 96.6 | 1,038 / 1,468 |  |  |  |
| `kb.bytes` | KoalaBear to/from_le_bytes round trip | 5.62 |  |  |  |  |
| `kb.u32` | KoalaBear get/new round trip | 5.62 | 16.6 |  |  |  |
| `kb.monty` | KoalaBear to/from_monty round trip | 11.8 |  |  |  |  |
| `kb4.add` | KoalaBear Ext4 add | 16.1 | 28.0 / 46.6 |  |  |  |
| `kb4.sub` | KoalaBear Ext4 sub | 14.9 | 44.7 |  |  |  |
| `kb4.mul` | KoalaBear Ext4 mul | 68.0 | 182 / 244 |  |  |  |
| `kb4.square` | KoalaBear Ext4 square | 38.9 | 144 / 173 |  |  |  |
| `kb4.mul_base` | KoalaBear Ext4 mul by base | 9.62 |  |  |  |  |
| `kb4.inv` | KoalaBear Ext4 inverse | 238 | 1,359 / 1,853 |  |  |  |
| `kb4.bytes` | KoalaBear Ext4 to/from_le_bytes round trip | 136 |  |  |  |  |
| `p2.m31w24.perm` | M31 width 24 Poseidon2 permutation | 11,743 | 35,281 / 37,811 |  |  | 29,826 / 33,184 |
| `p2.m31w24.hash8` | M31 width 24 hash of 8 elements | 11,909 | 35,333 / 37,863 |  |  |  |
| `p2.m31w24.hash16` | M31 width 24 hash of 16 elements | 23,774 | 70,674 / 75,734 |  |  |  |
| `p2.m31w24.hash64` | M31 width 24 hash of 64 elements | 59,753 | 176,690 / 189,340 |  |  |  |
| `p2.m31w24.compress` | M31 width 24 2-to-1 compress | 11,782 | 35,379 / 37,909 |  |  | 29,876 / 33,234 |
| `p2.m31w24.merkle20` | M31 width 24 depth-20 Merkle path | 235,952 | 706,311 / 756,951 |  |  | 597,611 / 664,771 |
| `p2.m31w24.pair32` | M31 width 24 hash of two 32-byte values | 24,006 | 71,153 / 76,213 |  |  |  |
| `p2.bbw16.perm` | BabyBear width 16 Poseidon2 permutation | 6,680 | 19,292 / 20,960 |  |  |  |
| `p2.bbw16.hash8` | BabyBear width 16 hash of 8 elements | 6,841 | 19,354 / 21,021 |  |  |  |
| `p2.bbw16.hash16` | BabyBear width 16 hash of 16 elements | 13,651 | 38,689 / 42,023 |  |  |  |
| `p2.bbw16.hash64` | BabyBear width 16 hash of 64 elements | 54,511 | 154,638 / 167,968 |  |  |  |
| `p2.bbw16.compress` | BabyBear width 16 2-to-1 compress | 6,710 | 19,346 / 21,011 |  |  |  |
| `p2.bbw16.merkle20` | BabyBear width 16 depth-20 Merkle path | 134,366 | 386,698 / 420,001 |  |  |  |
| `p2.bbw16.pair32` | BabyBear width 16 hash of two 32-byte values | 20,563 | 58,277 / 63,273 |  |  |  |
| `p2.bbw24.perm` | BabyBear width 24 Poseidon2 permutation | 12,179 | 37,605 / 41,874 |  |  |  |
| `p2.bbw24.hash8` | BabyBear width 24 hash of 8 elements | 12,353 | 37,698 / 41,969 |  |  |  |
| `p2.bbw24.hash16` | BabyBear width 24 hash of 16 elements | 12,488 | 37,747 / 42,016 |  |  |  |
| `p2.bbw24.hash64` | BabyBear width 24 hash of 64 elements | 49,823 | 150,872 / 167,955 |  |  |  |
| `p2.bbw24.compress` | BabyBear width 24 2-to-1 compress | 12,214 | 37,694 / 41,960 |  |  |  |
| `p2.bbw24.merkle20` | BabyBear width 24 depth-20 Merkle path | 244,463 | 754,343 / 839,736 |  |  |  |
| `p2.bbw24.pair32` | BabyBear width 24 hash of two 32-byte values | 24,900 | 75,619 / 84,165 |  |  |  |
| `p2.kbw16.perm` | KoalaBear width 16 Poseidon2 permutation | 6,859 | 18,950 / 21,673 |  |  |  |
| `p2.kbw16.hash8` | KoalaBear width 16 hash of 8 elements | 7,020 | 19,047 / 21,764 |  |  |  |
| `p2.kbw16.hash16` | KoalaBear width 16 hash of 16 elements | 14,009 | 38,046 / 43,488 |  |  |  |
| `p2.kbw16.hash64` | KoalaBear width 16 hash of 64 elements | 55,943 | 152,082 / 173,836 |  |  |  |
| `p2.kbw16.compress` | KoalaBear width 16 2-to-1 compress | 6,889 | 19,008 / 21,732 |  |  |  |
| `p2.kbw16.merkle20` | KoalaBear width 16 depth-20 Merkle path | 137,973 | 380,060 / 434,475 |  |  |  |
| `p2.kbw16.pair32` | KoalaBear width 16 hash of two 32-byte values | 21,100 | 57,388 / 65,543 |  |  |  |
| `p2.kbw24.perm` | KoalaBear width 24 Poseidon2 permutation | 11,441 | 31,747 / 35,772 |  |  |  |
| `p2.kbw24.hash8` | KoalaBear width 24 hash of 8 elements | 11,615 | 31,832 / 35,866 |  |  |  |
| `p2.kbw24.hash16` | KoalaBear width 24 hash of 16 elements | 11,750 | 31,902 / 35,931 |  |  |  |
| `p2.kbw24.hash64` | KoalaBear width 24 hash of 64 elements | 46,871 | 127,458 / 143,584 |  |  |  |
| `p2.kbw24.compress` | KoalaBear width 24 2-to-1 compress | 11,476 | 31,844 / 35,876 |  |  |  |
| `p2.kbw24.merkle20` | KoalaBear width 24 depth-20 Merkle path | 229,706 | 637,492 / 718,157 |  |  |  |
| `p2.kbw24.pair32` | KoalaBear width 24 hash of two 32-byte values | 23,424 | 63,997 / 72,062 |  |  |  |
| `ip.m31` | M31 1,000-term inner product | 11,030 | 26,250 |  |  |  |
| `ip.bb` | BabyBear 1,000-term inner product | 11,028 | 24,139 / 27,144 | 14,019 |  |  |
| `ip.kb` | KoalaBear 1,000-term inner product | 11,028 | 24,173 / 27,178 |  |  |  |
| `dot.bb` | BabyBear dot_product, 1,000 terms | 6,699 |  |  |  |  |
| `dot.kb` | KoalaBear dot_product, 1,000 terms | 6,699 |  |  |  |  |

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
| `m31.neg` | Plonky3 0.6.1 | 1.00 / 4.00 |
| `qm31.neg` | solmath-fields | 15.50 / 15.50 |
| `bb.neg` | solmath-fields | 3.00 / 3.00 |
| `bb.neg` | Plonky3 0.6.1 | 4.13 / 4.13 |
| `bb.neg` | Starkraft stark-field | 4.13 / 4.13 |
| `kb.neg` | solmath-fields | 3.00 / 3.00 |
| `kb.neg` | Plonky3 0.6.1 | 4.13 / 4.13 |

| features | ELF bytes | .text bytes | .rodata bytes |
|:--|--:|--:|--:|
| none | 800 | 16 | 8 |
| m31 | 2,536 | 1,752 | 8 |
| m31 poseidon2 | 16,224 | 14,208 | 864 |
| baby-bear | 3,312 | 2,432 | 8 |
| baby-bear poseidon2 | 26,264 | 23,280 | 1,432 |
| koala-bear | 3,320 | 2,440 | 8 |
| koala-bear poseidon2 | 25,848 | 22,816 | 1,464 |

| function | frame bytes |
|:--|--:|
| (own frame) poseidon2::permute | 392 |
| (own frame) baby_bear::poseidon2::w24::permute | 384 |
| (own frame) koala_bear::poseidon2::w24::permute | 376 |
| (own frame) baby_bear::poseidon2::w16::permute | 264 |
| (own frame) koala_bear::poseidon2::w16::permute | 264 |
| (own frame) decic::5D::try_inv | 248 |
| p2_babybear_w24_permute | 216 |
| p2_koalabear_w24_permute | 216 |
| p2_m31_w24_permute | 216 |
| p2_m31_w24_compress | 184 |
| p2_babybear_w24_compress | 152 |
| p2_koalabear_w24_compress | 152 |
| (own frame) quintic::inv_f | 144 |
| quintic_pow | 144 |
| p2_babybear_w16_compress | 120 |
| p2_babybear_w16_permute | 120 |
| p2_koalabear_w16_compress | 120 |
| p2_koalabear_w16_permute | 120 |
| decic_try_inv | 96 |
| decic_mul | 88 |
| p2_babybear_w24_hash64 | 72 |
| p2_koalabear_w24_hash64 | 72 |
| p2_babybear_w16_hash64 | 64 |
| p2_koalabear_w16_hash64 | 64 |
| p2_m31_w24_hash64 | 64 |
| decic_square | 56 |
| quintic_try_inv | 44 |
| quintic_mul | 32 |
| babybearext4_try_inv | 24 |
| koalabearext4_try_inv | 24 |
| qm31_mul | 24 |
| babybearext4_mul | 8 |
| koalabearext4_mul | 8 |
