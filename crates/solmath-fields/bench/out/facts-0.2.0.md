# solmath-fields 0.2.0 facts sheet

Authoritative measured and verified facts for `solmath-fields` unreleased `0.2.0` (crate `Cargo.toml` version remains `0.1.0` until release). Every compute-unit (CU) figure below is measured in `mollusk-svm` 0.17.1 on `sbpfv3-solana-solana` from a single run of `bench/run.sh` against source commit `154e3f79dbc8327473e605f25d68fc1e9b32102b`; none is estimated.

## Provenance and toolchain

| item | value |
|:--|:--|
| crate version in `Cargo.toml` | `0.1.0` (changes recorded under `Unreleased (0.2.0)`) |
| source revision | `154e3f79dbc8327473e605f25d68fc1e9b32102b` (`src_dirty = false`) |
| `SolmathFields/Funs.lean` | 34,686 lines, sha256 `bca92599f1cf228e8893c8386af7acfe4790138ffbae2babe054d85a6916f563` |
| `SolmathFields/Types.lean` | 229 lines, sha256 `ac34a8f1d4d1593f0c9513eb3cce1d78cb224a2f2d0888d8b523f2f33136f44e` |
| `SolmathFields/FunsExternal.lean` | 48 lines (2 `Option` `?` definitions) |
| sBPF target | `sbpfv3-solana-solana (sBPF v3)` |
| platform-tools | ae660768afd467d131776918a1627e18920b230c (Anza platform-tools v1.57; anza-xyz/rust commit) (`rustc 1.95.0-dev (ae660768a 2026-08-17)`) |
| build profile | opt-level 3, lto fat, codegen-units 1, panic abort |
| VM runner | mollusk-svm 0.17.1, loader v3, compute_unit_limit 40,000,000 (per-op figures are differences) (host runner toolchain `nightly-2026-06-01` with `--ignore-rust-version`) |
| Charon / Aeneas / Lean | Aeneas `nightly-2026.11.10-0d21a9e`, Lean `4.36.0-rc2`, Rust `nightly-2026-09-17` |
| crate MSRV | Rust `1.79.0` (`cargo +1.79.0 check --lib` verified) |

## Counts

| metric | count | notes |
|:--|--:|:--|
| Public functions | 459 | 100% covered in `proofs/coverage.tsv` (459/459) |
| Coverage theorem references | 483 | verified by `proofs/coverage.sh` |
| Lean proof files | 21 | excluding 3 generated files under `proofs/lean/SolmathFields/` |
| Lean `theorem` / `lemma` declarations | 1,961 | 1,406 non-private, 555 private |
| Total Lean declarations | 2,400 | `theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `instance` |
| Irreducibility theorems | 8 | M31 deg 5/10, BabyBear deg 5/10, KoalaBear deg 5/10, Goldilocks deg 2/5 |
| `#print axioms` lines (`proofs/AXIOMS.txt`) | 523 | standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only; 0 `sorryAx`, 0 custom axioms |
| Crate tests (per overflow setting) | 94 | 0 unit + 41 integration (`differential` 23, `domain_separation` 9, `ext5_ext10` 5, `m31_opt` 4) + 53 doctests; pass under both `overflow-checks = false` and `true` |
| Bench runner comparator tests | 6 | differential checks against `ed25519-pokos`, `sbpf-stark-preview`, `aten-constraints`, `zk9-withdraw-arith`, `zqash-core`, `audren-stark-core` |
| Combined tests (crate + runner) | 100 | 94 crate + 6 runner |
| Measured benchmark CU rows | 504 | per overflow-check setting (1,008 measurements total) |
| Overlapping benchmark operations | 138 | keys where both `solmath-fields` and at least one comparator have a measured row |
| ELF size feature builds | 9 | `bench/out/size.tsv` |
| Stack frame probes | 334 | max frame **800 bytes** (`bb5_batch_inv_into`), well below Solana's 4,096-byte sBPF limit |

### Public functions by module

| module | public functions |
|:--|--:|
| `m31` | 20 |
| `qm31` | 12 |
| `poseidon2` | 7 |
| `quintic` | 45 |
| `decic` | 23 |
| `baby_bear` | 48 |
| `baby_bear::quintic` | 50 |
| `baby_bear::decic` | 28 |
| `baby_bear::poseidon2` | 14 |
| `koala_bear` | 48 |
| `koala_bear::quintic` | 50 |
| `koala_bear::decic` | 28 |
| `koala_bear::poseidon2` | 14 |
| `goldilocks` | 51 |
| `goldilocks::poseidon2` | 21 |
| **Total** | **459** |

### Lean declarations by proof file

| file | `theorem`/`lemma` | non-private `theorem`/`lemma` | all declarations |
|:--|--:|--:|--:|
| `BabyBear.lean` | 107 | 78 | 121 |
| `BabyBearDecic.lean` | 75 | 40 | 88 |
| `BabyBearPoseidon2.lean` | 191 | 177 | 254 |
| `BabyBearQuintic.lean` | 197 | 132 | 232 |
| `Bytes.lean` | 21 | 21 | 25 |
| `Common.lean` | 23 | 23 | 25 |
| `Decic.lean` | 48 | 32 | 55 |
| `Field.lean` | 32 | 17 | 34 |
| `Goldilocks.lean` | 114 | 97 | 122 |
| `GoldilocksExt.lean` | 112 | 74 | 133 |
| `GoldilocksPoseidon2.lean` | 102 | 51 | 135 |
| `Inv.lean` | 24 | 8 | 27 |
| `KoalaBear.lean` | 73 | 59 | 84 |
| `KoalaBearDecic.lean` | 63 | 39 | 73 |
| `KoalaBearExt.lean` | 61 | 41 | 74 |
| `KoalaBearPoseidon.lean` | 188 | 165 | 257 |
| `KoalaBearQuintic.lean` | 189 | 115 | 224 |
| `Poseidon.lean` | 79 | 61 | 106 |
| `Qm31.lean` | 22 | 22 | 29 |
| `Quintic.lean` | 204 | 123 | 258 |
| `Sponge.lean` | 36 | 31 | 44 |
| **Total (21 files)** | **1,961** | **1,406** | **2,400** |

### Verification runs (build host, capped memory scope `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`)

| command | exit | wall time | peak RSS |
|:--|--:|--:|--:|
| `proofs/translate.sh` | 0 | 280.95 s | 1,789,116 KiB |
| `proofs/coverage.sh`, then the 24 modules of `proofs/check.sh` compiled one at a time (`lean -j1`, one thread, `timeout 900` each) | 0 | 1,267.40 s (sum) | 6,997,296 KiB (largest module, `BabyBearPoseidon2`) |
| `bench/run.sh` (both overflow settings, sizes, stack, profiles; runner binaries already built) | 0 | 125.61 s | 329,504 KiB |
| `bench/runner` differential tests (`cargo test --release --locked`) | 0 | 4.44 s | 267,824 KiB |

## Standings against every comparator

Comparison compares `solmath-fields` against each comparator on every key where both libraries implement the same operation (`EPS = 1e-6` CU). Both tables are shown: **packed only** compares only the canonical packed `[u32]`/`u64` types (`solmath-fields`), while **packed + wide** uses the faster of `solmath-fields` and `solmath-fields (wide)` (`add_wide`/`sub_wide`/`mul_wide`, `BabyBearExt4Wide`, `KoalaBearExt4Wide`) when both exist.

Overall across all **138** overlapping operations against the fastest comparator on each key:
- **Packed only**: `overflow-checks = false`: **123 ahead, 9 tied, 6 behind**; `overflow-checks = true`: **126 ahead, 9 tied, 3 behind**.
- **Packed + wide**: `overflow-checks = false`: **125 ahead, 10 tied, 3 behind**; `overflow-checks = true`: **128 ahead, 10 tied, 0 behind**.

### Per-comparator summary (packed only)

| comparator | overlapping ops | checks off (ahead / tied / behind) | checks on (ahead / tied / behind) |
|:--|--:|:--|:--|
| `Plonky3 0.8.0` | 128 | 122 / 3 / 3 | 125 / 3 / 0 |
| `Starkraft stark-field` | 15 | 12 / 3 / 0 | 13 / 2 / 0 |
| `sbpf-stark-preview (8a8839bb)` | 5 | 5 / 0 / 0 | 5 / 0 / 0 |
| `risc0-core 3.0.2` | 6 | 6 / 0 / 0 | 6 / 0 / 0 |
| `Aspis Pool (vendored)` | 3 | 3 / 0 / 0 | 3 / 0 / 0 |
| `ed25519-pokos (7dfab6fd)` | 4 | 2 / 0 / 2 | 2 / 0 / 2 |
| `aten-constraints (a9401253)` | 6 | 6 / 0 / 0 | 6 / 0 / 0 |
| `zqash-core (ad3ab6f2)` | 9 | 7 / 1 / 1 | 7 / 1 / 1 |
| `audren-stark-core (9192e4a0)` | 16 | 14 / 2 / 0 | 14 / 2 / 0 |
| `zk9-withdraw-arith (848c8bee)` | 7 | 5 / 2 / 0 | 5 / 2 / 0 |

### Per-comparator summary (packed + wide)

| comparator | overlapping ops | checks off (ahead / tied / behind) | checks on (ahead / tied / behind) |
|:--|--:|:--|:--|
| `Plonky3 0.8.0` | 128 | 122 / 3 / 3 | 125 / 3 / 0 |
| `Starkraft stark-field` | 15 | 13 / 2 / 0 | 13 / 2 / 0 |
| `sbpf-stark-preview (8a8839bb)` | 5 | 5 / 0 / 0 | 5 / 0 / 0 |
| `risc0-core 3.0.2` | 6 | 6 / 0 / 0 | 6 / 0 / 0 |
| `Aspis Pool (vendored)` | 3 | 3 / 0 / 0 | 3 / 0 / 0 |
| `ed25519-pokos (7dfab6fd)` | 4 | 3 / 1 / 0 | 3 / 1 / 0 |
| `aten-constraints (a9401253)` | 6 | 6 / 0 / 0 | 6 / 0 / 0 |
| `zqash-core (ad3ab6f2)` | 9 | 7 / 2 / 0 | 7 / 2 / 0 |
| `audren-stark-core (9192e4a0)` | 16 | 14 / 2 / 0 | 14 / 2 / 0 |
| `zk9-withdraw-arith (848c8bee)` | 7 | 6 / 1 / 0 | 6 / 1 / 0 |

## Every operation where any comparator is ahead in either setting

### Behind even including `solmath-fields (wide)` (3 operations, all `overflow-checks = false` only; 0 operations behind with `overflow-checks = true`)

| key | comparator | solmath-fields (off / on) | comparator (off / on) | instruction-level reason (measured from `profile.py` on `oc-false` ELF) |
|:--|:--|--:|--:|:--|
| `m31.neg` | `Plonky3 0.8.0` | 6.62 / 6.62 (net 2.00 / 2.00) | 5.62 / 8.62 (net 1.00 / 4.00) | `solmath-fields` executes `alu 2.38, mov 1.12, mod 1.00, load 1.00, store 1.00, branch 0.12` (computing `(x ^ P64) % P64` so `neg(0) = 0` stays canonical). Plonky3 executes `alu 2.38, mov 1.12, load 1.00, store 1.00, branch 0.12`, omitting the `mod64` (-1.00 CU off) because `P ^ 0 = P` is accepted as a non-canonical zero; with `overflow-checks = true`, Plonky3 adds 3.00 CU of checked subtraction and trails by 2.00 CU. |
| `gl.inv` | `Plonky3 0.8.0` | 2,566.62 / 2,566.62 | 1,632.12 / 3,017.62 | `solmath-fields` uses a fixed Fermat addition chain `a^(p-2)` (`pow2_raw` 2,026.50 CU + `try_inv` 534.50 CU; total `alu 1,339.88, mov 509.62, mul 369.00, branch 198.12, lddw 104.00, jump 21.00, load 9.00, call 6.00, exit 6.00, store 4.00`) because sBPF lacks a 128-bit multiply instruction and emulates `u64 * u64 -> u128` via 32-bit partial products. Plonky3 uses binary GCD (`try_inverse` 1,498.00 CU + 3 `__multi3` calls 128.50 CU; total `alu 746.88, mov 451.12, branch 324.12, load 23.50, store 23.50, jump 23.00, mul 21.00, lddw 11.00`), saving 934.50 CU with checks off; with `overflow-checks = true`, Plonky3 adds 1,385.50 CU of overflow branches and trails `solmath-fields` by 451.00 CU. Existing Goldilocks function bodies are kept verbatim here for the separate `solmath-fields-goldopt` optimisation branch. |
| `gl2.inv` | `Plonky3 0.8.0` | 2,758.25 / 2,758.25 | 1,957.25 / 3,373.75 | `solmath-fields` spends 189.00 CU in `GoldilocksExt2::try_inv` (norm + conjugate scaling) versus Plonky3's 474.50 CU wrapper (`try_inverse` 132.50 + 342.00 `__multi3`, of which 213.50 is above base inverse), so `solmath-fields` is faster in the extension wrapper and trails with checks off solely because it delegates to base `Goldilocks::try_inv` (2,558.50 CU vs Plonky3's 1,472.00 + 128.50 CU). With `overflow-checks = true`, `solmath-fields` leads by 615.50 CU. |

### Behind on packed `[u32]` only, closed by `solmath-fields (wide)` (4 operations)

| key | comparator | packed (off / on) | wide (off / on) | comparator (off / on) | instruction-level reason |
|:--|:--|--:|--:|--:|:--|
| `kb.mul` | `zqash-core (ad3ab6f2)` | 2.88 / 2.88 | 2.62 / 2.62 (`mul_wide`) | 2.62 / 2.62 | Packed `KoalaBear(u32)` requires 2 `lsh64; rsh64` loop-header zero-extension shifts per 8-op chain (+0.25 CU/op). `zqash-core` holds values in `u64`; `KoalaBear::mul_wide` ties at 2.62 / 2.62 CU. |
| `kb4.mul` | `ed25519-pokos (7dfab6fd)` | 68.50 / 68.50 | 67.50 / 68.00 (`KoalaBearExt4Wide::mul`) | 67.50 / 79.75 | `ed25519-pokos` `raw::Ext = [u64; 4]` omits 16 `lsh64; rsh64` shifts per 8-op step (-1.00 CU off) but uses non-wrapping arithmetic (+12.25 CU on); its `[u32; 4]` `RawExt` measures 70.25 / 77.25. `KoalaBearExt4Wide::mul` ties at 67.50 off and leads by 11.75 CU on. |
| `kb4.mul_base` | `ed25519-pokos (7dfab6fd)` | 9.62 / 9.62 | 8.62 / 8.62 (`KoalaBearExt4Wide::mul_base`) | 8.88 / 8.62 | `ed25519-pokos` `raw::Ext = [u64; 4]` avoids 8 `lsh64; rsh64` loop-header shifts (-0.75 / -1.00 CU vs packed `[u32; 4]`). `KoalaBearExt4Wide::mul_base` leads off (8.62 vs 8.88) and ties on (8.62 vs 8.62). |
| `kb4.sub` | `ed25519-pokos (7dfab6fd)` | 15.00 / 15.00 | 13.00 / 13.00 (`KoalaBearExt4Wide::sub`) | 17.07 / 14.88 | `ed25519-pokos` conditional subtract on `[u64; 4]` averages 3.5 instructions/limb in `oc-true` (-0.12 CU vs packed `[u32; 4]` on, +2.07 CU slower off; `[u32; 4]` `RawExt` is 28.26 / 45.20). `KoalaBearExt4Wide::sub` leads in both settings (13.00 vs 17.07 / 14.88). |

### Tied operations (against fastest comparator on the key)

| key | comparator | packed (off / on) | wide (off / on) | comparator (off / on) | reason |
|:--|:--|--:|--:|--:|:--|
| `gl.neg` | `Plonky3 0.8.0` | 7.62 / 7.62 | — | 7.62 / 7.62 | Identical `if x == 0 { 0 } else { P - x }` conditional subtract sequence (`black_box` included). |
| `gl.u64` | `Plonky3 0.8.0` | 5.62 / 5.62 | — | 5.62 / 5.62 | Identical canonical `x < P` check + `black_box` round trip. |
| `gl2.neg` | `Plonky3 0.8.0` | 12.62 / 12.62 | — | 12.62 / 12.62 | Two base `Goldilocks::neg` operations + `black_box` round trip. |
| `bb.mul` | `Starkraft`, `zk9-withdraw-arith` | 2.88 / 2.88 | 2.62 / 2.62 | 2.88 / 3.00 (Starkraft), 2.88 / 2.88 (`zk9`) | Identical `mul64; mod64` sequence on `u32`; `BabyBear::mul_wide` leads at 2.62 / 2.62. |
| `bb.square` | `Starkraft stark-field` | 2.88 / 2.88 | — | 2.88 / 2.88 | Identical `mul64; mod64` sequence on `u32`. |
| `bb.u32` | `Starkraft`, `zk9-withdraw-arith` | 5.62 / 5.62 | — | 5.62 / 5.62 | Identical canonical `x < P` check + `black_box` round trip. |
| `kb.reduce` | `audren-stark-core (9192e4a0)` | 2.88 / 2.88 | — | 2.88 / 2.88 | Identical single `mod64` instruction. |
| `kb.u32` | `audren-stark-core (9192e4a0)` | 5.62 / 5.62 | — | 5.62 / 5.62 | Identical canonical `x < P` check + `black_box` round trip. |
| `kb5.mul_base` | `zqash-core (ad3ab6f2)` | 11.88 / 11.88 | — | 11.88 / 11.88 | Five `mul64; mod64` limb scales + loop overhead (both emit 5 products and 5 remainders). |

## Complete per-operation standings (all overlapping operations)

Every key where both `solmath-fields` and at least one comparator have a measured row (`off / on` CU). Status columns give `packed_off / packed_on` (and `wide_off / wide_on` where `solmath-fields (wide)` exists) against the fastest comparator on that key.

| key | operation | `solmath-fields` (off / on) | `wide` (off / on) | fastest comparator (off / on) | status packed (off / on) | status best (off / on) |
|:--|:--|--:|--:|:--|:--|:--|
| `m31.add` | M31 add | 3.12 / 3.12 | — | `Plonky3 0.8.0`: 7.86 / 7.86 | ahead / ahead | ahead / ahead |
| `m31.sub` | M31 sub | 3.88 / 3.88 | — | `Plonky3 0.8.0`: 7.76 / 10.79 | ahead / ahead | ahead / ahead |
| `m31.neg` | M31 neg incl. black_box | 6.62 / 6.62 | — | `Plonky3 0.8.0`: 5.62 / 8.62 | behind / ahead | behind / ahead |
| `m31.mul` | M31 mul | 2.88 / 2.88 | 2.62 / 2.62 | `Plonky3 0.8.0`: 12.75 / 12.75 | ahead / ahead | ahead / ahead |
| `m31.square` | M31 square | 2.88 / 2.88 | — | `Plonky3 0.8.0`: 13.07 / 13.07 | ahead / ahead | ahead / ahead |
| `m31.reduce` | M31 reduce(u64) incl. one xor | 2.88 / 2.88 | — | `sbpf-stark-preview (8a8839bb)`: 11.25 / 12.25 | ahead / ahead | ahead / ahead |
| `m31.inv` | M31 inverse | 89.62 / 89.62 | — | `Plonky3 0.8.0`: 1,026.75 / 1,452.38 | ahead / ahead | ahead / ahead |
| `m31.u32` | M31 get/new round trip | 5.62 / 5.62 | — | `Plonky3 0.8.0`: 18.62 / 18.62 | ahead / ahead | ahead / ahead |
| `qm31.add` | QM31 add | 16.12 / 16.12 | — | `aten-constraints (a9401253)` 29.15 / `Plonky3 0.8.0` 37.16 | ahead / ahead | ahead / ahead |
| `qm31.sub` | QM31 sub | 14.88 / 15.00 | — | `aten-constraints (a9401253)`: 26.17 / 51.00 | ahead / ahead | ahead / ahead |
| `qm31.neg` | QM31 neg incl. black_box | 18.62 / 18.88 | — | `aten-constraints (a9401253)`: 27.00 / 38.50 | ahead / ahead | ahead / ahead |
| `qm31.mul` | QM31 mul | 79.38 / 78.88 | — | `aten-constraints (a9401253)` 280.88 / `Plonky3 0.8.0` 378.12 | ahead / ahead | ahead / ahead |
| `qm31.square` | QM31 square | 44.00 / 44.00 | — | `Plonky3 0.8.0`: 241.11 / 272.73 | ahead / ahead | ahead / ahead |
| `qm31.inv` | QM31 inverse | 190.12 / 190.12 | — | `aten-constraints (a9401253)`: 1,294.38 / 1,376.12 | ahead / ahead | ahead / ahead |
| `bb.add` | BabyBear add | 3.12 / 3.12 | — | `Starkraft stark-field` 5.88 / `zk9-withdraw-arith (848c8bee)` 5.88 | ahead / ahead | ahead / ahead |
| `bb.sub` | BabyBear sub | 3.88 / 3.88 | — | `zk9-withdraw-arith (848c8bee)`: 5.88 / 5.88 | ahead / ahead | ahead / ahead |
| `bb.neg` | BabyBear neg incl. black_box | 7.62 / 7.62 | — | `Plonky3 0.8.0`: 8.75 / 8.75 | ahead / ahead | ahead / ahead |
| `bb.mul` | BabyBear mul | 2.88 / 2.88 | 2.62 / 2.62 | `Starkraft stark-field` 2.88 / `zk9-withdraw-arith (848c8bee)` 2.88 | tied / tied | ahead / ahead |
| `bb.square` | BabyBear square | 2.88 / 2.88 | — | `Starkraft stark-field`: 2.88 / 2.88 | tied / tied | tied / tied |
| `bb.inv` | BabyBear inverse | 88.62 / 88.62 | — | `Starkraft stark-field`: 462.75 / 462.62 | ahead / ahead | ahead / ahead |
| `bb.u32` | BabyBear get/new round trip | 5.62 / 5.62 | — | `Starkraft stark-field`: 5.62 / 5.62 | tied / tied | tied / tied |
| `bb.monty` | BabyBear to/from_monty round trip | 11.75 / 11.75 | — | `Starkraft stark-field`: 12.00 / 12.00 | ahead / ahead | ahead / ahead |
| `bb4.add` | BabyBear Ext4 add | 16.00 / 16.00 | 14.12 / 14.12 | `risc0-core 3.0.2` 23.68 / `sbpf-stark-preview (8a8839bb)` 24.05 | ahead / ahead | ahead / ahead |
| `bb4.sub` | BabyBear Ext4 sub | 15.00 / 15.00 | 13.00 / 13.00 | `Starkraft stark-field`: 26.89 / 28.29 | ahead / ahead | ahead / ahead |
| `bb4.mul` | BabyBear Ext4 mul | 68.50 / 68.50 | 67.50 / 68.50 | `Starkraft stark-field`: 71.75 / 71.50 | ahead / ahead | ahead / ahead |
| `bb4.square` | BabyBear Ext4 square | 38.75 / 38.75 | 37.75 / 37.75 | `Starkraft stark-field`: 46.91 / 47.41 | ahead / ahead | ahead / ahead |
| `bb4.inv` | BabyBear Ext4 inverse | 171.38 / 171.38 | — | `Starkraft stark-field`: 649.12 / 788.38 | ahead / ahead | ahead / ahead |
| `bb4.bytes` | BabyBear Ext4 to/from_le_bytes round trip | 23.00 / 23.00 | — | `Starkraft stark-field`: 121.62 / 121.5 | ahead / ahead | ahead / ahead |
| `kb.add` | KoalaBear add | 3.12 / 3.12 | — | `audren-stark-core (9192e4a0)`: 4.89 / 4.89 | ahead / ahead | ahead / ahead |
| `kb.sub` | KoalaBear sub | 3.88 / 3.88 | — | `audren-stark-core (9192e4a0)`: 5.87 / 5.87 | ahead / ahead | ahead / ahead |
| `kb.neg` | KoalaBear neg incl. black_box | 7.62 / 7.62 | — | `Plonky3 0.8.0`: 8.75 / 8.75 | ahead / ahead | ahead / ahead |
| `kb.mul` | KoalaBear mul | 2.88 / 2.88 | 2.62 / 2.62 | `zqash-core (ad3ab6f2)`: 2.62 / 2.62 | behind / behind | tied / tied |
| `kb.square` | KoalaBear square | 2.88 / 2.88 | — | `audren-stark-core (9192e4a0)`: 11.11 / 11.11 | ahead / ahead | ahead / ahead |
| `kb.reduce` | KoalaBear reduce(u64) incl. one xor | 2.88 / 2.88 | — | `audren-stark-core (9192e4a0)`: 2.88 / 2.88 | tied / tied | tied / tied |
| `kb.inv` | KoalaBear inverse | 88.62 / 88.62 | — | `zqash-core (ad3ab6f2)`: 370.62 / 310.62 | ahead / ahead | ahead / ahead |
| `kb.u32` | KoalaBear get/new round trip | 5.62 / 5.62 | — | `audren-stark-core (9192e4a0)`: 5.62 / 5.62 | tied / tied | tied / tied |
| `kb4.add` | KoalaBear Ext4 add | 16.00 / 16.00 | 14.12 / 14.12 | `ed25519-pokos (7dfab6fd)` 18.04 / `audren-stark-core (9192e4a0)` 26.98 | ahead / ahead | ahead / ahead |
| `kb4.sub` | KoalaBear Ext4 sub | 15.00 / 15.00 | 13.00 / 13.00 | `ed25519-pokos (7dfab6fd)`: 17.07 / 14.88 | ahead / behind | ahead / ahead |
| `kb4.mul` | KoalaBear Ext4 mul | 68.50 / 68.50 | 67.50 / 68.00 | `ed25519-pokos (7dfab6fd)`: 67.50 / 79.75 | behind / ahead | tied / ahead |
| `kb4.square` | KoalaBear Ext4 square | 38.75 / 38.75 | 37.75 / 37.75 | `audren-stark-core (9192e4a0)`: 102.81 / 102.81 | ahead / ahead | ahead / ahead |
| `kb4.mul_base` | KoalaBear Ext4 mul by base | 9.62 / 9.62 | 8.62 / 8.62 | `ed25519-pokos (7dfab6fd)`: 8.88 / 8.62 | behind / behind | ahead / tied |
| `kb4.inv` | KoalaBear Ext4 inverse | 170 / 170 | — | `audren-stark-core (9192e4a0)`: 753.75 / 753.75 | ahead / ahead | ahead / ahead |
| `p2.m31w24.perm` | M31 width 24 Poseidon2 permutation | 8,575 / 8,575 | — | `Aspis Pool (vendored)`: 29,826 / 33,184 | ahead / ahead | ahead / ahead |
| `p2.m31w24.hash8` | M31 width 24 hash of 8 elements | 8,749 / 8,749 | — | `Plonky3 0.8.0`: 35,333.25 / 37,863.25 | ahead / ahead | ahead / ahead |
| `p2.m31w24.hash16` | M31 width 24 hash of 16 elements | 17,454 / 17,454 | — | `Plonky3 0.8.0`: 70,674.38 / 75,734.38 | ahead / ahead | ahead / ahead |
| `p2.m31w24.hash64` | M31 width 24 hash of 64 elements | 43,977 / 43,977 | — | `Plonky3 0.8.0`: 176,690.25 / 189,340.25 | ahead / ahead | ahead / ahead |
| `p2.m31w24.compress` | M31 width 24 2-to-1 compress | 8,614 / 8,614 | — | `Aspis Pool (vendored)`: 29,876.12 / 33,234.12 | ahead / ahead | ahead / ahead |
| `p2.m31w24.merkle20` | M31 width 24 depth-20 Merkle path | 172,592 / 172,634 | — | `Aspis Pool (vendored)`: 597,611 / 664,771 | ahead / ahead | ahead / ahead |
| `p2.m31w24.pair32` | M31 width 24 hash of two 32-byte values | 17,692 / 17,692 | — | `Plonky3 0.8.0`: 71,153 / 76,213 | ahead / ahead | ahead / ahead |
| `p2.bbw16.perm` | BabyBear width 16 Poseidon2 permutation | 4,624 / 4,624 | — | `Plonky3 0.8.0`: 19,292.38 / 20,959.62 | ahead / ahead | ahead / ahead |
| `p2.bbw16.hash8` | BabyBear width 16 hash of 8 elements | 4,785 / 4,785 | — | `Plonky3 0.8.0`: 19,353.88 / 21,020.75 | ahead / ahead | ahead / ahead |
| `p2.bbw16.hash16` | BabyBear width 16 hash of 16 elements | 9,539 / 9,539 | — | `Plonky3 0.8.0`: 38,688.88 / 42,023 | ahead / ahead | ahead / ahead |
| `p2.bbw16.hash64` | BabyBear width 16 hash of 64 elements | 38,063 / 38,063 | — | `Plonky3 0.8.0`: 154,638 / 167,968.5 | ahead / ahead | ahead / ahead |
| `p2.bbw16.compress` | BabyBear width 16 2-to-1 compress | 4,654 / 4,654 | — | `Plonky3 0.8.0`: 19,345.88 / 21,010.62 | ahead / ahead | ahead / ahead |
| `p2.bbw16.merkle20` | BabyBear width 16 depth-20 Merkle path | 93,246 / 93,287 | — | `Plonky3 0.8.0`: 386,698 / 420,001 | ahead / ahead | ahead / ahead |
| `p2.bbw16.pair32` | BabyBear width 16 hash of two 32-byte values | 14,395 / 14,395 | — | `Plonky3 0.8.0`: 58,277 / 63,273 | ahead / ahead | ahead / ahead |
| `p2.bbw24.perm` | BabyBear width 24 Poseidon2 permutation | 8,224 / 8,224 | — | `Plonky3 0.8.0`: 36,607.12 / 40,316.5 | ahead / ahead | ahead / ahead |
| `p2.bbw24.hash8` | BabyBear width 24 hash of 8 elements | 8,398 / 8,398 | — | `Plonky3 0.8.0`: 36,699.5 / 40,410.88 | ahead / ahead | ahead / ahead |
| `p2.bbw24.hash16` | BabyBear width 24 hash of 16 elements | 8,533 / 8,533 | — | `Plonky3 0.8.0`: 36,746.75 / 40,456.25 | ahead / ahead | ahead / ahead |
| `p2.bbw24.hash64` | BabyBear width 24 hash of 64 elements | 34,003 / 34,003 | — | `Plonky3 0.8.0`: 146,869.25 / 161,713 | ahead / ahead | ahead / ahead |
| `p2.bbw24.compress` | BabyBear width 24 2-to-1 compress | 8,259 / 8,259 | — | `Plonky3 0.8.0`: 36,691.88 / 40,398.25 | ahead / ahead | ahead / ahead |
| `p2.bbw24.merkle20` | BabyBear width 24 depth-20 Merkle path | 165,363 / 165,395 | — | `Plonky3 0.8.0`: 734,321 / 808,514 | ahead / ahead | ahead / ahead |
| `p2.bbw24.pair32` | BabyBear width 24 hash of two 32-byte values | 16,990 / 16,990 | — | `Plonky3 0.8.0`: 73,622 / 81,048 | ahead / ahead | ahead / ahead |
| `p2.kbw16.perm` | KoalaBear width 16 Poseidon2 permutation | 4,823 / 4,823 | — | `zqash-core (ad3ab6f2)`: 6,854 / 10,756 | ahead / ahead | ahead / ahead |
| `p2.kbw16.hash8` | KoalaBear width 16 hash of 8 elements | 4,984 / 4,984 | — | `Plonky3 0.8.0`: 18,213 / 20,841.5 | ahead / ahead | ahead / ahead |
| `p2.kbw16.hash16` | KoalaBear width 16 hash of 16 elements | 9,937 / 9,937 | — | `Plonky3 0.8.0`: 36,377.38 / 41,643.5 | ahead / ahead | ahead / ahead |
| `p2.kbw16.hash64` | KoalaBear width 16 hash of 64 elements | 39,655 / 39,655 | — | `Plonky3 0.8.0`: 145,408.25 / 166,456.5 | ahead / ahead | ahead / ahead |
| `p2.kbw16.compress` | KoalaBear width 16 2-to-1 compress | 4,853 / 4,853 | — | `Plonky3 0.8.0`: 18,172.5 / 20,809 | ahead / ahead | ahead / ahead |
| `p2.kbw16.merkle20` | KoalaBear width 16 depth-20 Merkle path | 97,253 / 97,268 | — | `Plonky3 0.8.0`: 363,410 / 416,065 | ahead / ahead | ahead / ahead |
| `p2.kbw16.pair32` | KoalaBear width 16 hash of two 32-byte values | 14,992 / 14,992 | — | `Plonky3 0.8.0`: 54,885 / 62,779 | ahead / ahead | ahead / ahead |
| `p2.kbw24.perm` | KoalaBear width 24 Poseidon2 permutation | 7,680 / 7,680 | — | `Plonky3 0.8.0`: 31,747.25 / 35,772.25 | ahead / ahead | ahead / ahead |
| `p2.kbw24.hash8` | KoalaBear width 24 hash of 8 elements | 7,854 / 7,854 | — | `Plonky3 0.8.0`: 31,832 / 35,866.5 | ahead / ahead | ahead / ahead |
| `p2.kbw24.hash16` | KoalaBear width 24 hash of 16 elements | 7,989 / 7,989 | — | `Plonky3 0.8.0`: 31,901.62 / 35,930.88 | ahead / ahead | ahead / ahead |
| `p2.kbw24.hash64` | KoalaBear width 24 hash of 64 elements | 31,827 / 31,827 | — | `Plonky3 0.8.0`: 127,458.25 / 143,584.5 | ahead / ahead | ahead / ahead |
| `p2.kbw24.compress` | KoalaBear width 24 2-to-1 compress | 7,715 / 7,715 | — | `Plonky3 0.8.0`: 31,843.88 / 35,876 | ahead / ahead | ahead / ahead |
| `p2.kbw24.merkle20` | KoalaBear width 24 depth-20 Merkle path | 154,486 / 154,505 | — | `Plonky3 0.8.0`: 637,492 / 718,157 | ahead / ahead | ahead / ahead |
| `p2.kbw24.pair32` | KoalaBear width 24 hash of two 32-byte values | 15,902 / 15,902 | — | `Plonky3 0.8.0`: 63,997 / 72,062 | ahead / ahead | ahead / ahead |
| `ip.m31` | M31 1,000-term inner product | 11,030 / 11,030 | — | `Plonky3 0.8.0`: 26,249.75 / 26,249.75 | ahead / ahead | ahead / ahead |
| `ip.bb` | BabyBear 1,000-term inner product | 11,030 / 11,030 | — | `Starkraft stark-field`: 14,019.25 / 14,019.25 | ahead / ahead | ahead / ahead |
| `ip.kb` | KoalaBear 1,000-term inner product | 11,030 / 11,030 | — | `Plonky3 0.8.0`: 24,173 / 27,178 | ahead / ahead | ahead / ahead |
| `dot.kb` | KoalaBear dot_product, 1,000 terms | 4,905 / 4,905 | — | `audren-stark-core (9192e4a0)`: 5,771.75 / 5,771.75 | ahead / ahead | ahead / ahead |
| `kb4.dot_base` | KoalaBear Ext4 dot_base, 256 terms | 4,860 / 4,860 | — | `audren-stark-core (9192e4a0)`: 7,952.5 / 8,083.5 | ahead / ahead | ahead / ahead |
| `kb5.add` | KoalaBear Ext5 add | 20.38 / 20.38 | — | `zqash-core (ad3ab6f2)`: 34.50 / 34.50 | ahead / ahead | ahead / ahead |
| `kb5.sub` | KoalaBear Ext5 sub | 24.12 / 24.12 | — | `zqash-core (ad3ab6f2)`: 39.50 / 47.50 | ahead / ahead | ahead / ahead |
| `kb5.mul` | KoalaBear Ext5 mul | 128.38 / 128.38 | — | `zqash-core (ad3ab6f2)`: 144.5 / 248.5 | ahead / ahead | ahead / ahead |
| `kb5.mul_base` | KoalaBear Ext5 mul by base | 11.88 / 11.88 | — | `zqash-core (ad3ab6f2)`: 11.88 / 11.88 | tied / tied | tied / tied |
| `kb5.inv` | KoalaBear Ext5 inverse | 604.75 / 604.75 | — | `Plonky3 0.8.0`: 2,444.5 / 3,127.5 | ahead / ahead | ahead / ahead |
| `kb5.dot_base` | KoalaBear Ext5 dot_base, 256 terms | 6,141 / 6,141 | — | `zqash-core (ad3ab6f2)`: 7,853 / 13,423 | ahead / ahead | ahead / ahead |
| `bb5.add` | BabyBear Ext5 add | 20.38 / 20.38 | — | `Plonky3 0.8.0`: 36.50 / 61.34 | ahead / ahead | ahead / ahead |
| `bb5.sub` | BabyBear Ext5 sub | 22.12 / 22.12 | — | `Plonky3 0.8.0`: 59.41 / 59.62 | ahead / ahead | ahead / ahead |
| `bb5.mul` | BabyBear Ext5 mul | 118.5 / 118.5 | — | `Plonky3 0.8.0`: 295.02 / 375.52 | ahead / ahead | ahead / ahead |
| `bb5.square` | BabyBear Ext5 square | 61.22 / 61.22 | — | `Plonky3 0.8.0`: 216.18 / 241.84 | ahead / ahead | ahead / ahead |
| `bb5.frobenius` | BabyBear Ext5 frobenius | 9.62 / 9.62 | — | `Plonky3 0.8.0`: 85.75 / 85.97 | ahead / ahead | ahead / ahead |
| `bb5.inv` | BabyBear Ext5 inverse | 373.75 / 373.75 | — | `Plonky3 0.8.0`: 1,976 / 2,573 | ahead / ahead | ahead / ahead |
| `kb5.square` | KoalaBear Ext5 square | 71.25 / 71.25 | — | `Plonky3 0.8.0`: 272.24 / 338.17 | ahead / ahead | ahead / ahead |
| `kb5.frobenius` | KoalaBear Ext5 frobenius | 65.12 / 65.12 | — | `Plonky3 0.8.0`: 142.57 / 155.88 | ahead / ahead | ahead / ahead |
| `gl.add` | Goldilocks add | 6.68 / 6.68 | — | `Plonky3 0.8.0`: 15.50 / 13.63 | ahead / ahead | ahead / ahead |
| `gl.sub` | Goldilocks sub | 4.24 / 4.24 | — | `Plonky3 0.8.0`: 7.12 / 7.12 | ahead / ahead | ahead / ahead |
| `gl.neg` | Goldilocks neg incl. black_box | 7.62 / 7.62 | — | `Plonky3 0.8.0`: 7.62 / 7.62 | tied / tied | tied / tied |
| `gl.mul` | Goldilocks mul | 41.29 / 41.29 | — | `Plonky3 0.8.0`: 64.88 / 69.45 | ahead / ahead | ahead / ahead |
| `gl.square` | Goldilocks square | 33.41 / 33.41 | — | `Plonky3 0.8.0`: 63.56 / 68.50 | ahead / ahead | ahead / ahead |
| `gl.inv` | Goldilocks inverse | 2,566.62 / 2,566.62 | — | `Plonky3 0.8.0`: 1,632.12 / 3,017.62 | behind / ahead | behind / ahead |
| `gl.pow` | Goldilocks pow(64-bit exp) | 3,935.62 / 3,935.62 | — | `Plonky3 0.8.0`: 6,379 / 6,910.38 | ahead / ahead | ahead / ahead |
| `gl.u64` | Goldilocks get/new round trip | 5.62 / 5.62 | — | `Plonky3 0.8.0`: 5.62 / 5.62 | tied / tied | tied / tied |
| `gl2.add` | Goldilocks Ext2 add | 12.81 / 12.81 | — | `Plonky3 0.8.0`: 29.00 / 27.63 | ahead / ahead | ahead / ahead |
| `gl2.sub` | Goldilocks Ext2 sub | 7.99 / 7.99 | — | `Plonky3 0.8.0`: 13.85 / 14.47 | ahead / ahead | ahead / ahead |
| `gl2.neg` | Goldilocks Ext2 neg incl. black_box | 12.62 / 12.62 | — | `Plonky3 0.8.0`: 12.62 / 12.62 | tied / tied | tied / tied |
| `gl2.mul` | Goldilocks Ext2 mul | 171.16 / 171.16 | — | `Plonky3 0.8.0`: 331.81 / 354.82 | ahead / ahead | ahead / ahead |
| `gl2.square` | Goldilocks Ext2 square | 132.88 / 132.88 | — | `Plonky3 0.8.0`: 275.83 / 289.42 | ahead / ahead | ahead / ahead |
| `gl2.inv` | Goldilocks Ext2 inverse | 2,758.25 / 2,758.25 | — | `Plonky3 0.8.0`: 1,957.25 / 3,373.75 | behind / ahead | behind / ahead |
| `gl5.add` | Goldilocks Ext5 add | 42.44 / 42.44 | — | `Plonky3 0.8.0`: 79.56 / 73.56 | ahead / ahead | ahead / ahead |
| `gl5.sub` | Goldilocks Ext5 sub | 26.23 / 26.23 | — | `Plonky3 0.8.0`: 41.55 / 42.74 | ahead / ahead | ahead / ahead |
| `gl5.neg` | Goldilocks Ext5 neg incl. black_box | 27.88 / 27.88 | — | `Plonky3 0.8.0`: 33.25 / 33.25 | ahead / ahead | ahead / ahead |
| `gl5.mul` | Goldilocks Ext5 mul | 969.28 / 969.28 | — | `Plonky3 0.8.0`: 1,909.73 / 1,960.71 | ahead / ahead | ahead / ahead |
| `gl5.square` | Goldilocks Ext5 square | 645.33 / 645.33 | — | `Plonky3 0.8.0`: 1,186.44 / 1,225.32 | ahead / ahead | ahead / ahead |
| `gl5.inv` | Goldilocks Ext5 inverse | 5,563.75 / 5,563.75 | — | `Plonky3 0.8.0`: 7,024.5 / 8,525 | ahead / ahead | ahead / ahead |
| `ip.gl` | Goldilocks 1,000-term inner product | 64,198 / 67,130 | — | `Plonky3 0.8.0`: 82,726 / 86,725 | ahead / ahead | ahead / ahead |
| `p2.glw8.perm` | Goldilocks width 8 Poseidon2 permutation | 19,606.12 / 19,606.12 | — | `Plonky3 0.8.0`: 33,767.88 / 36,256.75 | ahead / ahead | ahead / ahead |
| `p2.glw8.hash8` | Goldilocks width 8 hash of 8 elements | 39,356.38 / 39,356.38 | — | `Plonky3 0.8.0`: 67,614.62 / 72,596.25 | ahead / ahead | ahead / ahead |
| `p2.glw8.hash16` | Goldilocks width 8 hash of 16 elements | 78,706.75 / 78,706.75 | — | `Plonky3 0.8.0`: 135,185.38 / 145,160.12 | ahead / ahead | ahead / ahead |
| `p2.glw8.hash64` | Goldilocks width 8 hash of 64 elements | 314,683.75 / 314,683.75 | — | `Plonky3 0.8.0`: 540,547.25 / 580,434 | ahead / ahead | ahead / ahead |
| `p2.glw8.compress` | Goldilocks width 8 2-to-1 compress | 19,632.5 / 19,632.5 | — | `Plonky3 0.8.0`: 33,782.62 / 36,278.88 | ahead / ahead | ahead / ahead |
| `p2.glw8.merkle20` | Goldilocks width 8 depth-20 Merkle path | 392,442 / 392,442 | — | `Plonky3 0.8.0`: 676,198 / 726,081 | ahead / ahead | ahead / ahead |
| `p2.glw8.pair32` | Goldilocks width 8 hash of two 32-byte values | 59,081 / 59,081 | — | `Plonky3 0.8.0`: 101,609 / 109,074 | ahead / ahead | ahead / ahead |
| `p2.glw12.perm` | Goldilocks width 12 Poseidon2 permutation | 27,767.62 / 27,767.62 | — | `Plonky3 0.8.0`: 48,147.88 / 51,480.62 | ahead / ahead | ahead / ahead |
| `p2.glw12.hash8` | Goldilocks width 12 hash of 8 elements | 27,940.5 / 27,940.5 | — | `Plonky3 0.8.0`: 48,246.25 / 51,581.38 | ahead / ahead | ahead / ahead |
| `p2.glw12.hash16` | Goldilocks width 12 hash of 16 elements | 55,862.62 / 55,862.62 | — | `Plonky3 0.8.0`: 96,437.5 / 103,103.5 | ahead / ahead | ahead / ahead |
| `p2.glw12.hash64` | Goldilocks width 12 hash of 64 elements | 223,322.75 / 223,322.75 | — | `Plonky3 0.8.0`: 385,508 / 412,179.25 | ahead / ahead | ahead / ahead |
| `p2.glw12.compress` | Goldilocks width 12 2-to-1 compress | 27,794.75 / 27,794.75 | — | `Plonky3 0.8.0`: 48,197.25 / 51,527 | ahead / ahead | ahead / ahead |
| `p2.glw12.merkle20` | Goldilocks width 12 depth-20 Merkle path | 555,765 / 555,765 | — | `Plonky3 0.8.0`: 964,586 / 1,031,273 | ahead / ahead | ahead / ahead |
| `p2.glw12.pair32` | Goldilocks width 12 hash of two 32-byte values | 55,773 / 55,773 | — | `Plonky3 0.8.0`: 96,578 / 103,252 | ahead / ahead | ahead / ahead |
| `p2.glw16.perm` | Goldilocks width 16 Poseidon2 permutation | 36,336 / 36,336 | — | `Plonky3 0.8.0`: 63,225.12 / 67,752.62 | ahead / ahead | ahead / ahead |
| `p2.glw16.hash8` | Goldilocks width 16 hash of 8 elements | 36,516.88 / 36,516.88 | — | `Plonky3 0.8.0`: 63,330.62 / 67,859.12 | ahead / ahead | ahead / ahead |
| `p2.glw16.hash16` | Goldilocks width 16 hash of 16 elements | 73,016.25 / 73,016.25 | — | `Plonky3 0.8.0`: 126,563.5 / 135,609.75 | ahead / ahead | ahead / ahead |
| `p2.glw16.hash64` | Goldilocks width 16 hash of 64 elements | 219,329.75 / 219,329.75 | — | `Plonky3 0.8.0`: 379,613.5 / 406,776.5 | ahead / ahead | ahead / ahead |
| `p2.glw16.compress` | Goldilocks width 16 2-to-1 compress | 36,366 / 36,366 | — | `Plonky3 0.8.0`: 63,241.88 / 67,773.88 | ahead / ahead | ahead / ahead |
| `p2.glw16.merkle20` | Goldilocks width 16 depth-20 Merkle path | 727,549 / 727,549 | — | `Plonky3 0.8.0`: 1,266,266 / 1,356,828 | ahead / ahead | ahead / ahead |
| `p2.glw16.pair32` | Goldilocks width 16 hash of two 32-byte values | 36,639 / 36,639 | — | `Plonky3 0.8.0`: 63,510 / 68,050 | ahead / ahead | ahead / ahead |

## 0.2.0 API additions and breaking changes (measured CU, off / on)

### Breaking API migration

| 0.1.0 name | 0.2.0 name | notes |
|:--|:--|:--|
| `M31::batch_inv(xs, out)` | `M31::batch_inv_into(xs, out)` | Out-of-place batch inversion; body unchanged |
| `M31::batch_inv_in_place(vals, scratch)` | `M31::batch_inv(vals, scratch)` | In-place batch inversion; matches all other field and extension types |

### Batch inversion across all 12 field and extension types (64 elements)

| type | `batch_inv` (in-place, off / on) | `batch_inv_into` (out-of-place, off / on) |
|:--|--:|--:|
| `M31` | 1,073 / 1,073 | 1,079 / 1,079 |
| `BabyBear` | 1,072 / 1,072 | 1,078 / 1,078 |
| `BabyBearExt4` | 7,352 / 7,352 | 7,409 / 7,409 |
| `BabyBearExt5` | 20,930 / 20,930 | 20,248 / 20,248 |
| `BabyBearExt10` | 49,210 / 49,210 | 49,455 / 49,455 |
| `KoalaBear` | 1,072 / 1,072 | 1,078 / 1,078 |
| `KoalaBearExt4` | 7,289 / 7,289 | 7,345 / 7,345 |
| `KoalaBearExt5` | 30,217 / 30,217 | 28,028 / 27,644 |
| `KoalaBearExt10` | 62,917 / 62,917 | 59,577 / 59,577 |
| `Goldilocks` | 12,274.5 / 12,274.5 | 11,836 / 11,836 |
| `GoldilocksExt2` | 23,922 / 23,922 | 23,720 / 23,720 |
| `GoldilocksExt5` | 201,705.5 / 201,705.5 | 202,652 / 202,652 |

### Fixed-depth `merkle::verify_path` (depth 20, all 8 Poseidon2 layouts)

| layout | domain separation | `merkle::verify_path` depth 20 (off / on) | raw `merkle20` (off / on) | Plonky3 0.8.0 `merkle20` (off / on) |
|:--|:--|--:|--:|--:|
| `poseidon2::merkle` (M31 w24) | `LEAF_DOMAIN = 1`, `NODE_DOMAIN = 2` | 172,541 / 172,541 | 172,592 / 172,634 | 707,592 / 758,232 |
| `baby_bear::poseidon2::w16::merkle` | fixed-depth rule (no node domain lane) | 93,192 / 93,192 | 93,246 / 93,287 | 386,698 / 420,001 |
| `baby_bear::poseidon2::w24::merkle` | `LEAF_DOMAIN = 1`, `NODE_DOMAIN = 2` | 165,339 / 165,339 | 165,363 / 165,395 | 734,321 / 808,514 |
| `koala_bear::poseidon2::w16::merkle` | fixed-depth rule (no node domain lane) | 97,172 / 97,172 | 97,253 / 97,268 | 363,410 / 416,065 |
| `koala_bear::poseidon2::w24::merkle` | `LEAF_DOMAIN = 1`, `NODE_DOMAIN = 2` | 154,459 / 154,459 | 154,486 / 154,505 | 637,492 / 718,157 |
| `goldilocks::poseidon2::w8::merkle` | fixed-depth rule (no node domain lane) | 392,525 / 392,525 | 392,442 / 392,442 | 676,198 / 726,081 |
| `goldilocks::poseidon2::w12::merkle` | `LEAF_DOMAIN = 1`, `NODE_DOMAIN = 2` | 556,020 / 556,020 | 555,765 / 555,765 | 964,586 / 1,031,273 |
| `goldilocks::poseidon2::w16::merkle` | `LEAF_DOMAIN = 1`, `NODE_DOMAIN = 2` | 727,524 / 727,524 | 727,549 / 727,549 | 1,266,266 / 1,356,828 |

### Wide hot-loop operations (`u64` / `[u64; 4]`)

| key | operation | packed (off / on) | wide (off / on) |
|:--|:--|--:|--:|
| `m31.mul` | M31 mul_wide (u64) | 2.88 / 2.88 | 2.62 / 2.62 |
| `bb.mul` | BabyBear mul_wide (u64) | 2.88 / 2.88 | 2.62 / 2.62 |
| `bb4.add` | BabyBear Ext4Wide add ([u64; 4]) | 16.00 / 16.00 | 14.12 / 14.12 |
| `bb4.sub` | BabyBear Ext4Wide sub ([u64; 4]) | 15.00 / 15.00 | 13.00 / 13.00 |
| `bb4.mul` | BabyBear Ext4Wide mul ([u64; 4]) | 68.50 / 68.50 | 67.50 / 68.50 |
| `bb4.square` | BabyBear Ext4Wide square ([u64; 4]) | 38.75 / 38.75 | 37.75 / 37.75 |
| `bb4.mul_base` | BabyBear Ext4Wide mul_base ([u64; 4]) | 9.62 / 9.62 | 8.62 / 8.62 |
| `kb.mul` | KoalaBear mul_wide (u64) | 2.88 / 2.88 | 2.62 / 2.62 |
| `kb4.add` | KoalaBear Ext4Wide add ([u64; 4]) | 16.00 / 16.00 | 14.12 / 14.12 |
| `kb4.sub` | KoalaBear Ext4Wide sub ([u64; 4]) | 15.00 / 15.00 | 13.00 / 13.00 |
| `kb4.mul` | KoalaBear Ext4Wide mul ([u64; 4]) | 68.50 / 68.50 | 67.50 / 68.00 |
| `kb4.square` | KoalaBear Ext4Wide square ([u64; 4]) | 38.75 / 38.75 | 37.75 / 37.75 |
| `kb4.mul_base` | KoalaBear Ext4Wide mul_base ([u64; 4]) | 9.62 / 9.62 | 8.62 / 8.62 |

### ELF sizes by feature set (`bench/out/size.tsv`)

| features | ELF bytes | `.text` bytes | `.rodata` bytes |
|:--|--:|--:|--:|
| `none` | 800 | 16 | 8 |
| `m31` | 2,944 | 2,072 | 8 |
| `m31 poseidon2` | 17,560 | 14,800 | 864 |
| `baby-bear` | 3,560 | 2,776 | 8 |
| `baby-bear poseidon2` | 59,408 | 55,000 | 8 |
| `koala-bear` | 3,072 | 2,192 | 8 |
| `koala-bear poseidon2` | 48,592 | 44,056 | 8 |
| `goldilocks` | 39,312 | 38,344 | 8 |
| `goldilocks poseidon2` | 70,904 | 65,400 | 2,312 |

### Largest stack frames (`bench/out/stack.tsv`, 334 probes, sBPF limit 4,096 bytes)

| function | frame bytes |
|:--|--:|
| `bb5_batch_inv_into` | 800 |
| `goldilocksext5_batch_inv` | 728 |
| `goldilocksext5_batch_inv_into` | 688 |
| `p2_goldilocks_w16_hash64` | 648 |
| `p2_goldilocks_w12_hash64` | 616 |
| `kb10_batch_inv` | 608 |
| `kb10_batch_inv_into` | 584 |
| `bb10_batch_inv` | 504 |
| `bb10_batch_inv_into` | 496 |
| `goldilocksext5_dot_product` | 368 |
| `(own frame) goldilocks::14Gol::try_inv` | 344 |
| `kb5_batch_inv_into` | 344 |
| `(own frame) goldilocks::14Gol::eval_poly` | 320 |
| `kb5_batch_inv` | 320 |
| `(own frame) poseidon2::permute` | 288 |
## Non-overlapping `solmath-fields` measured rows (no comparator on the same key)

| key | operation | `solmath-fields` (off / on) | `wide` (off / on) |
|:--|:--|--:|--:|
| `m31.bytes` | M31 to/from_le_bytes round trip | 5.62 / 5.62 | — |
| `qm31.mul_base` | QM31 mul by M31 | 9.62 / 9.62 | — |
| `qm31.bytes` | QM31 to/from_le_bytes round trip | 138.75 / 140.5 | — |
| `quintic.add` | Quintic add | 18.75 / 18.75 | — |
| `quintic.sub` | Quintic sub | 23.75 / 23.75 | — |
| `quintic.mul` | Quintic mul | 124.25 / 126 | — |
| `quintic.square` | Quintic square | 66.62 / 68.12 | — |
| `quintic.mul_base` | Quintic mul by M31 | 11.88 / 11.88 | — |
| `quintic.inv` | Quintic inverse | 589 / 588.38 | — |
| `quintic.bytes` | Quintic to/from_le_bytes round trip | 30.88 / 30.62 | — |
| `decic.add` | Decic add | 40.00 / 40.25 | — |
| `decic.sub` | Decic sub | 49.75 / 49.75 | — |
| `decic.mul` | Decic mul | 507.88 / 505.75 | — |
| `decic.square` | Decic square | 328.72 / 324.61 | — |
| `decic.inv` | Decic inverse | 1,046.25 / 1,047.12 | — |
| `decic.bytes` | Decic to/from_le_bytes round trip | 65.25 / 65.12 | — |
| `bb.reduce` | BabyBear reduce(u64) incl. one xor | 2.88 / 2.88 | — |
| `bb.bytes` | BabyBear to/from_le_bytes round trip | 5.62 / 5.62 | — |
| `bb4.mul_base` | BabyBear Ext4 mul by base | 9.62 / 9.62 | 8.62 / 8.62 |
| `kb.bytes` | KoalaBear to/from_le_bytes round trip | 5.62 / 5.62 | — |
| `kb.monty` | KoalaBear to/from_monty round trip | 11.75 / 11.75 | — |
| `kb4.bytes` | KoalaBear Ext4 to/from_le_bytes round trip | 23.00 / 23.00 | — |
| `dot.m31` | M31 dot_product, 1,000 terms | 4,905 / 4,905 | — |
| `dot.bb` | BabyBear dot_product, 1,000 terms | 4,905 / 4,905 | — |
| `m31.sum` | M31 sum, 1,000 terms | 2,281 / 2,281 | — |
| `m31.eval_poly` | M31 eval_poly, 1,000 terms | 4,788 / 4,788 | — |
| `m31.batch_inv_into` | M31 batch_inv_into, 64 elements | 1,079 / 1,079 | — |
| `m31.batch_inv` | M31 batch_inv, 64 elements | 1,073 / 1,073 | — |
| `bb.batch_inv` | BabyBear batch_inv, 64 elements | 1,072 / 1,072 | — |
| `bb.eval_poly` | BabyBear eval_poly, 1,000 terms | 4,787 / 4,787 | — |
| `bb4.dot_base` | BabyBear Ext4 dot_base, 256 terms | 4,860 / 4,860 | — |
| `bb4.dot_product` | BabyBear Ext4 dot_product, 256 terms | 21,981 / 21,981 | — |
| `bb4.batch_inv` | BabyBear Ext4 batch_inv, 64 elements | 7,352 / 7,352 | — |
| `bb4.eval_poly` | BabyBear Ext4 eval_poly, 64 terms | 4,536 / 4,536 | — |
| `kb.batch_inv` | KoalaBear batch_inv, 64 elements | 1,072 / 1,072 | — |
| `kb.eval_poly` | KoalaBear eval_poly, 1,000 terms | 4,787 / 4,787 | — |
| `kb4.dot_product` | KoalaBear Ext4 dot_product, 256 terms | 21,981 / 21,981 | — |
| `kb4.batch_inv` | KoalaBear Ext4 batch_inv, 64 elements | 7,289 / 7,289 | — |
| `kb4.eval_poly` | KoalaBear Ext4 eval_poly, 64 terms | 4,536 / 4,536 | — |
| `bb.batch_inv_into` | BabyBear batch_inv_into, 64 elements | 1,078 / 1,078 | — |
| `bb4.batch_inv_into` | BabyBear Ext4 batch_inv_into, 64 elements | 7,409 / 7,409 | — |
| `kb.batch_inv_into` | KoalaBear batch_inv_into, 64 elements | 1,078 / 1,078 | — |
| `kb4.batch_inv_into` | KoalaBear Ext4 batch_inv_into, 64 elements | 7,345 / 7,345 | — |
| `p2.m31w24.merkle20_verify` | M31 width 24 merkle::verify_path depth 20 | 172,541 / 172,541 | — |
| `p2.bbw16.merkle20_verify` | BabyBear width 16 merkle::verify_path depth 20 | 93,192 / 93,192 | — |
| `p2.bbw24.merkle20_verify` | BabyBear width 24 merkle::verify_path depth 20 | 165,339 / 165,339 | — |
| `p2.kbw16.merkle20_verify` | KoalaBear width 16 merkle::verify_path depth 20 | 97,172 / 97,172 | — |
| `p2.kbw24.merkle20_verify` | KoalaBear width 24 merkle::verify_path depth 20 | 154,459 / 154,459 | — |
| `bb5.neg` | BabyBear Ext5 neg incl. black_box | 32.75 / 32.75 | — |
| `bb5.mul_base` | BabyBear Ext5 mul by base | 11.88 / 11.88 | — |
| `bb5.bytes` | BabyBear Ext5 to/from_le_bytes round trip | 27.75 / 27.75 | — |
| `bb5.dot_base` | BabyBear Ext5 dot_base, 256 terms | 6,141 / 6,141 | — |
| `bb5.dot_product` | BabyBear Ext5 dot_product, 256 terms | 35,305 / 35,305 | — |
| `bb5.batch_inv` | BabyBear Ext5 batch_inv, 64 elements | 20,930 / 20,930 | — |
| `bb5.eval_poly` | BabyBear Ext5 eval_poly, 64 terms | 8,646 / 8,646 | — |
| `bb5.mul_add` | BabyBear Ext5 mul_add | 130.38 / 129.12 | — |
| `bb5.mul_double` | BabyBear Ext5 mul_double | 125.38 / 125.38 | — |
| `bb10.add` | BabyBear Ext10 add | 43.75 / 43.75 | — |
| `bb10.sub` | BabyBear Ext10 sub | 71.38 / 71.38 | — |
| `bb10.neg` | BabyBear Ext10 neg incl. black_box | 53.88 / 53.88 | — |
| `bb10.mul` | BabyBear Ext10 mul | 506.88 / 506.88 | — |
| `bb10.square` | BabyBear Ext10 square | 350.71 / 350.71 | — |
| `bb10.mul_base` | BabyBear Ext10 mul by base | 27.12 / 27.12 | — |
| `bb10.mul_f` | BabyBear Ext10 mul by Ext5 | 269.88 / 269.88 | — |
| `bb10.inv` | BabyBear Ext10 inverse | 858.38 / 858.38 | — |
| `bb10.bytes` | BabyBear Ext10 to/from_le_bytes round trip | 51.62 / 51.62 | — |
| `bb10.dot_f` | BabyBear Ext10 dot_f, 64 terms | 18,742 / 18,742 | — |
| `bb10.dot_product` | BabyBear Ext10 dot_product, 64 terms | 31,044 / 31,044 | — |
| `bb10.batch_inv` | BabyBear Ext10 batch_inv, 64 elements | 49,210 / 49,210 | — |
| `bb10.dot_base` | BabyBear Ext10 dot_base, 64 terms | 4,995 / 4,995 | — |
| `bb10.mul_add` | BabyBear Ext10 mul_add | 531.88 / 531.88 | — |
| `kb5.neg` | KoalaBear Ext5 neg incl. black_box | 32.75 / 32.75 | — |
| `kb5.bytes` | KoalaBear Ext5 to/from_le_bytes round trip | 27.75 / 27.75 | — |
| `kb5.dot_product` | KoalaBear Ext5 dot_product, 256 terms | 35,318 / 35,318 | — |
| `kb5.batch_inv` | KoalaBear Ext5 batch_inv, 64 elements | 30,217 / 30,217 | — |
| `kb5.eval_poly` | KoalaBear Ext5 eval_poly, 64 terms | 8,461 / 8,461 | — |
| `kb5.mul_add` | KoalaBear Ext5 mul_add | 134.38 / 134.12 | — |
| `kb5.mul_double` | KoalaBear Ext5 mul_double | 135.75 / 135.75 | — |
| `kb10.add` | KoalaBear Ext10 add | 43.38 / 43.38 | — |
| `kb10.sub` | KoalaBear Ext10 sub | 71.62 / 71.62 | — |
| `kb10.neg` | KoalaBear Ext10 neg incl. black_box | 53.88 / 53.88 | — |
| `kb10.mul` | KoalaBear Ext10 mul | 543.25 / 543.25 | — |
| `kb10.square` | KoalaBear Ext10 square | 380.12 / 380.12 | — |
| `kb10.mul_base` | KoalaBear Ext10 mul by base | 27.25 / 27.25 | — |
| `kb10.mul_f` | KoalaBear Ext10 mul by Ext5 | 293.75 / 293.75 | — |
| `kb10.inv` | KoalaBear Ext10 inverse | 1,136.25 / 1,136.25 | — |
| `kb10.bytes` | KoalaBear Ext10 to/from_le_bytes round trip | 51.50 / 51.50 | — |
| `kb10.dot_f` | KoalaBear Ext10 dot_f, 64 terms | 20,529 / 20,529 | — |
| `kb10.dot_product` | KoalaBear Ext10 dot_product, 64 terms | 32,591 / 32,591 | — |
| `kb10.batch_inv` | KoalaBear Ext10 batch_inv, 64 elements | 62,917 / 62,917 | — |
| `kb10.dot_base` | KoalaBear Ext10 dot_base, 64 terms | 4,989 / 4,989 | — |
| `kb10.mul_add` | KoalaBear Ext10 mul_add | 578.75 / 578.75 | — |
| `gl.reduce` | Goldilocks reduce(u64) incl. one xor | 3.00 / 3.00 | — |
| `gl.bytes` | Goldilocks to/from_le_bytes round trip | 5.62 / 5.62 | — |
| `gl2.mul_base` | Goldilocks Ext2 mul by base | 79.80 / 79.80 | — |
| `gl2.bytes` | Goldilocks Ext2 to/from_le_bytes round trip | 13.62 / 13.62 | — |
| `gl5.mul_base` | Goldilocks Ext5 mul by base | 226.78 / 226.78 | — |
| `gl5.bytes` | Goldilocks Ext5 to/from_le_bytes round trip | 26.62 / 26.62 | — |
| `dot.gl` | Goldilocks dot_product, 1,000 terms | 35,655 / 35,656 | — |
| `gl.sum` | Goldilocks sum, 1,000 terms | 5,070 / 5,071 | — |
| `gl.eval_poly` | Goldilocks eval_poly, 1,000 terms | 40,031.25 / 40,031.25 | — |
| `gl.batch_inv` | Goldilocks batch_inv, 64 elements | 12,274.5 / 12,274.5 | — |
| `gl2.dot_base` | Goldilocks Ext2 dot_base, 256 terms | 20,531.38 / 20,531.38 | — |
| `gl2.dot_product` | Goldilocks Ext2 dot_product, 256 terms | 41,743.25 / 41,743.25 | — |
| `gl2.batch_inv` | Goldilocks Ext2 batch_inv, 64 elements | 23,922 / 23,922 | — |
| `gl2.eval_poly` | Goldilocks Ext2 eval_poly, 64 terms | 10,759.88 / 10,759.88 | — |
| `gl5.dot_base` | Goldilocks Ext5 dot_base, 256 terms | 51,273.25 / 51,282 | — |
| `gl5.dot_product` | Goldilocks Ext5 dot_product, 256 terms | 260,640.75 / 260,642.5 | — |
| `gl5.batch_inv` | Goldilocks Ext5 batch_inv, 64 elements | 201,705.5 / 201,705.5 | — |
| `gl5.eval_poly` | Goldilocks Ext5 eval_poly, 64 terms | 62,349.75 / 62,349.75 | — |
| `bb5.batch_inv_into` | BabyBear Ext5 batch_inv_into, 64 elements | 20,248 / 20,248 | — |
| `bb10.batch_inv_into` | BabyBear Ext10 batch_inv_into, 64 elements | 49,455 / 49,455 | — |
| `kb5.batch_inv_into` | KoalaBear Ext5 batch_inv_into, 64 elements | 28,028 / 27,644 | — |
| `kb10.batch_inv_into` | KoalaBear Ext10 batch_inv_into, 64 elements | 59,577 / 59,577 | — |
| `gl.batch_inv_into` | Goldilocks batch_inv_into, 64 elements | 11,836 / 11,836 | — |
| `gl2.batch_inv_into` | Goldilocks Ext2 batch_inv_into, 64 elements | 23,720 / 23,720 | — |
| `gl5.batch_inv_into` | Goldilocks Ext5 batch_inv_into, 64 elements | 202,652 / 202,652 | — |
| `p2.glw8.merkle20_verify` | Goldilocks width 8 merkle::verify_path depth 20 | 392,525 / 392,525 | — |
| `p2.glw12.merkle20_verify` | Goldilocks width 12 merkle::verify_path depth 20 | 556,020 / 556,020 | — |
| `p2.glw16.merkle20_verify` | Goldilocks width 16 merkle::verify_path depth 20 | 727,524 / 727,524 | — |

## Comparator-only measured rows (no `solmath-fields` equivalent)

| key | operation | library | CU (off / on) |
|:--|:--|:--|--:|
| `qm31.mul_karatsuba9` | QM31 mul (mul_karatsuba9) | `sbpf-stark-preview (8a8839bb)` | 460.88 / 461 |
| `bb4.mul_schoolbook` | BabyBear Ext4 mul (mul_schoolbook) | `sbpf-stark-preview (8a8839bb)` | 1,563.48 / 1,567.86 |
| `kb4.rawext_add` | KoalaBear Ext4 add (RawExt [u32; 4]) | `ed25519-pokos (7dfab6fd)` | 28.50 / 47.77 |
| `kb4.rawext_sub` | KoalaBear Ext4 sub (RawExt [u32; 4]) | `ed25519-pokos (7dfab6fd)` | 28.26 / 45.20 |
| `kb4.rawext_neg` | KoalaBear Ext4 neg incl. black_box (RawExt) | `ed25519-pokos (7dfab6fd)` | 27.12 / 33.62 |
| `kb4.rawext_mul` | KoalaBear Ext4 mul (RawExt [u32; 4]) | `ed25519-pokos (7dfab6fd)` | 70.25 / 77.25 |
| `kb5.horner_base` | KoalaBear Ext5 horner_base, 64 terms | `zqash-core (ad3ab6f2)` | 1,612 / 20,942 |
| `kb8.add` | KoalaBear Ext8 add | `zqash-core (ad3ab6f2)` | 53.00 / 53.00 |
| `kb8.sub` | KoalaBear Ext8 sub | `zqash-core (ad3ab6f2)` | 62.00 / 83.25 |
| `kb8.mul` | KoalaBear Ext8 mul | `zqash-core (ad3ab6f2)` | 968.25 / 4,985.25 |
| `kb8.mul_base` | KoalaBear Ext8 mul by base | `zqash-core (ad3ab6f2)` | 19.00 / 19.00 |
| `kb8.inv` | KoalaBear Ext8 inverse | `zqash-core (ad3ab6f2)` | 18,469.88 / 96,666.88 |
| `kb8.dot_base` | KoalaBear Ext8 dot, 256 terms | `zqash-core (ad3ab6f2)` | 13,847 / 21,133 |
| `kb8.eval_poly` | KoalaBear Ext8 horner_base, 64 terms | `zqash-core (ad3ab6f2)` | 3,178 / 33,320 |
| `p2.kbw16.compress_dm` | KoalaBear width 16 Davies-Meyer compress | `zqash-core (ad3ab6f2)` | 6,935 / 10,884 |
| `kb4.neg` | KoalaBear Ext4 neg incl. black_box | `audren-stark-core (9192e4a0)` | 30.75 / 30.75 |
| `kb4.dot_product_128` | KoalaBear Ext4 dot_kb4_kb4, 128 terms | `audren-stark-core (9192e4a0)` | 15,113 / 15,113 |
| `p2.kbw32.perm` | KoalaBear width 32 Poseidon2 permutation (untweaked) | `audren-stark-core (9192e4a0)` | 29,341 / 52,591.88 |
| `p2.kbw32.perm` | KoalaBear width 32 Poseidon2 permutation | `Plonky3 0.8.0` | 51,817.62 / 56,998.75 |
| `p2.kbw32.perm_tweaked` | KoalaBear width 32 Poseidon2 permutation (tweaked) | `audren-stark-core (9192e4a0)` | 29,317.62 / 52,568.38 |
| `bb8.add` | BabyBear Ext8 add | `zk9-withdraw-arith (848c8bee)` | 76.91 / 117.78 |
| `bb8.sub` | BabyBear Ext8 sub | `zk9-withdraw-arith (848c8bee)` | 79.02 / 104.64 |
| `bb8.neg` | BabyBear Ext8 neg incl. black_box | `zk9-withdraw-arith (848c8bee)` | 58.88 / 92.62 |
| `bb8.mul` | BabyBear Ext8 mul | `zk9-withdraw-arith (848c8bee)` | 1,301.97 / 1,365.97 |
| `bb8.mul_base` | BabyBear Ext8 mul by base | `zk9-withdraw-arith (848c8bee)` | 19.12 / 18.88 |
| `bb8.inv` | BabyBear Ext8 inverse | `zk9-withdraw-arith (848c8bee)` | 3,389.75 / 3,483.75 |
| `bb8.bytes` | BabyBear Ext8 encode/decode round trip | `zk9-withdraw-arith (848c8bee)` | 42.62 / 42.62 |
| `p2.bbw32.perm` | BabyBear width 32 Poseidon2 permutation | `Plonky3 0.8.0` | 60,037.62 / 65,051.25 |
