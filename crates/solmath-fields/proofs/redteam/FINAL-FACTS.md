# Final release facts for README and CHANGELOG writer (`solmath-fields` 0.2.0)

Facts only. Every claim below cites its source file and line in `crates/solmath-fields` (or in the pinned `p3-*-0.8.0` crates in `Cargo.lock`). Source revision for the benchmark re-run: `464781d` (`src/` and `proofs/` unchanged from the full Lean replay at `d54d38e`).

## (a) Proof sentence for both overflow-check settings

- **Plain sentence for README / CHANGELOG**: Charon and Aeneas translate the release build twice (once with overflow checks off and once with overflow checks on), and Lean 4 proves the same specification theorem for all 477 public functions (501 theorem references) in both settings, using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Sources**:
  - `proofs/CHECKS-ON.md:3` (same hypotheses and conclusion in both settings, with translated checks-off calls replaced by their checks-on counterparts).
  - `proofs/CHECKS-ON.md:7-15` (two release translations sharing `Types.lean` and `FunsExternal.lean`; 153 of 1,629 definitions differ; 1,381 `Refinement` equalities; `checked_statement%` substitution in `proofs/lean/Transfer.lean:1-43`).
  - `proofs/coverage.tsv:1-478` (477 public functions, 501 theorem references per setting; verified by `proofs/coverage.sh`).
  - `proofs/AXIOMS.txt:1-2442` (2,442 `#print axioms` entries across both settings, 1,381 refinement equalities, and 12 arithmetic lemmas; only `propext`, `Classical.choice`, `Quot.sound`).
  - Full 41-module `proofs/check.sh` replay at `d54d38e`: exit 0, 1,644.44 s wall, 6,999,440 KiB peak RSS, 0 swaps (`bench/out/facts-0.2.0.md`).
  - **Note on `README.md:108`**: currently says "The proofs describe the build with overflow checks off." That sentence is superseded by the merged checks-on proofs (`proofs/CHECKS-ON.md:3,30`).

## (b) `README.md` cells that disagree with the raw tables

Every cell in `README.md` was checked by script against the freshly re-run `bench/results.json` and `bench/out/TABLES.md` (sBPF v3, Mollusk 0.17.1, Anza platform-tools v1.57, revision `464781d`). In `bench/out/TABLES.md`, cells show `off / on` when `|on - off| > max(0.05, 0.005 * off)`, and a single `off` figure otherwise.

### Six stale comparator cells found in review (eight occurrences across headline and full tables)

| `README.md` location | Row & column | Currently in `README.md` | Raw `off / on` CU (`results.json`) | Correct cell (`TABLES.md` format) | Raw source (`cu-overflow-off.tsv` / `cu-overflow-on.tsv`) |
|:--|:--|:--|:--|:--|:--|
| `README.md:13` | Headline: `QM31 mul`, `sbpf-stark-preview` | `461` (shows `qm31.mul_karatsuba9` instead of plain `qm31.mul`) | `604.88 / 605.00` (karatsuba9: `460.88 / 461.00`) | `605` (checks off; full table line 216 already shows `605` for `QM31 mul` and `461` on line 217 for `mul_karatsuba9`) | `bench/out/cu-overflow-off.tsv:32` (`qm31.mul`), `:33` (`qm31.mul_karatsuba9`) |
| `README.md:18` | Headline: `BabyBear Poseidon2, width 24`, `Plonky3 0.8.0` | `37,605` | `36,607.12 / 40,316.50` | `36,607` (checks off) | `bench/out/cu-overflow-off.tsv:161`, `cu-overflow-on.tsv:161` |
| `README.md:173` | Full table: `BabyBear Poseidon2, width 24`, `Plonky3 0.8.0` | `37,605 / 41,874` | `36,607.12 / 40,316.50` | `36,607 / 40,316` | `bench/out/cu-overflow-off.tsv:161`, `cu-overflow-on.tsv:161` |
| `README.md:175` | Full table: `BabyBear width-24 depth-20 Merkle path`, `Plonky3 0.8.0` | `754,343 / 839,736` | `734,321.00 / 808,514.00` | `734,321 / 808,514` | `bench/out/cu-overflow-off.tsv:171`, `cu-overflow-on.tsv:171` |
| `README.md:19` | Headline: `KoalaBear Poseidon2, width 16`, `Plonky3 0.8.0` | `18,950` | `18,114.88 / 20,750.00` | `18,115` (checks off) | `bench/out/cu-overflow-off.tsv:175`, `cu-overflow-on.tsv:175` |
| `README.md:195` | Full table: `KoalaBear Poseidon2, width 16`, `Plonky3 0.8.0` | `18,950 / 21,673` | `18,114.88 / 20,750.00` | `18,115 / 20,750` | `bench/out/cu-overflow-off.tsv:175`, `cu-overflow-on.tsv:175` |
| `README.md:197` | Full table: `KoalaBear width-16 depth-20 Merkle path`, `Plonky3 0.8.0` | `380,060 / 434,475` | `363,410.00 / 416,065.00` | `363,410 / 416,065` | `bench/out/cu-overflow-off.tsv:185`, `cu-overflow-on.tsv:185` |
| `README.md:161` | Full table: `BabyBear Ext4 add`, `Plonky3 0.8.0` | `28.0 / 46.5` | `28.04 / 46.62` | `28.0 / 46.6` | `bench/out/cu-overflow-off.tsv:71`, `cu-overflow-on.tsv:71` |

### Newly populated Plonky3 0.8.0 `dot_product::<1000>` cells (three occurrences)

| `README.md` location | Row & column | Currently in `README.md` | Raw `off / on` CU (`results.json`) | Correct cell (`TABLES.md` format) | Raw source |
|:--|:--|:--|:--|:--|:--|
| `README.md:14` | Headline: `BabyBear 1,000-term dot_product`, `Plonky3 0.8.0` | *(blank)* | `6,964.00 / 23,860.00` | `6,964` (checks off) | `bench/out/cu-overflow-off.tsv:214`, `cu-overflow-on.tsv:214` |
| `README.md:157` | Full table: `BabyBear 1,000-term dot_product`, `Plonky3 0.8.0` | *(blank)* | `6,964.00 / 23,860.00` | `6,964 / 23,860` | `bench/out/cu-overflow-off.tsv:214`, `cu-overflow-on.tsv:214` |
| `README.md:181` | Full table: `KoalaBear 1,000-term dot_product`, `Plonky3 0.8.0` | *(blank)* | `6,922.00 / 23,884.00` | `6,922 / 23,884` | `bench/out/cu-overflow-off.tsv:216`, `cu-overflow-on.tsv:216` |

### `solmath-fields` cells that moved on the final-tree re-run (twelve occurrences)

| `README.md` location | Row (`solmath-fields` column) | Currently in `README.md` | Raw `off / on` CU (`results.json`) | Correct cell (`TABLES.md` format) |
|:--|:--|:--|:--|:--|
| `README.md:13` | Headline: `QM31 mul` | `79.4` | `78.50 / 78.00` | `78.5` (checks off) |
| `README.md:215` | Full: `QM31 sub` | `14.9 / 15.0` | `15.00 / 15.00` | `15.0` |
| `README.md:216` | Full: `QM31 mul` | `79.4 / 78.9` | `78.50 / 78.00` | `78.5 / 78.0` |
| `README.md:220` | Full: `Quintic add` | `18.8` | `18.75 / 18.88` | `18.8 / 18.9` |
| `README.md:222` | Full: `Quintic mul` | `124 / 126` | `125.62 / 126.25` | `126 / 126` (diff `0.63 > 0.5%`, both round to `126`) |
| `README.md:223` | Full: `Quintic square` | `66.6 / 68.1` | `66.12 / 66.62` | `66.1 / 66.6` |
| `README.md:224` | Full: `Quintic inverse` | `589` | `586.62 / 586.62` | `587` |
| `README.md:225` | Full: `Decic add` | `40.0 / 40.2` | `40.00 / 40.00` | `40.0` |
| `README.md:226` | Full: `Decic sub` | `49.8` | `49.88 / 49.88` | `49.9` |
| `README.md:227` | Full: `Decic mul` | `508` | `510.50 / 510.12` | `510` |
| `README.md:228` | Full: `Decic square` | `329 / 325` | `325.94 / 340.69` | `326 / 341` |
| `README.md:229` | Full: `Decic inverse` | `1,046` | `1,044.38 / 1,044.75` | `1,044` |

Note: All 12 rows of the Goldilocks table (`README.md:48-59`) and all 12 rows of the batch/slice table (`README.md:85-96`) match `bench/results.json` exactly.

## (c) Headline table overflow-check setting and standings per setting

- **Headline table (`README.md:7-20`)**: **all 14 rows** report compute units with **`overflow-checks = false`** (`README.md:22`). For `solmath-fields`, 13 of those 14 rows are identical with `overflow-checks = true`, and 1 (`QM31 mul`) decreases from `78.50` to `78.00` CU; none increase. By contrast, `Plonky3 0.8.0` and `Starkraft` increase substantially with `overflow-checks = true` on several rows (for example `BabyBear inverse`: `970 -> 1,322`; `BabyBear 1,000-term dot_product`: `6,964 -> 23,860`; `BabyBear Poseidon2 width 24`: `36,607 -> 40,316`).
- **Standings mismatch in current `README.md:3`**: line 3 quotes the **`overflow-checks = true`** best-of standings (`141` shared operations, `131` ahead, `10` level), immediately above a headline table of **`overflow-checks = false`** numbers.
- **Recomputed standings across all 142 shared operation keys** (`python3 bench/standings.py` on `bench/results.json`, `bench/RESULTS.md:9-29`):

| SolMath representation | Overflow checks | Shared keys | Ahead | Tied | Behind | Operations behind (SolMath CU vs fastest comparator CU) |
|:--|:--|--:|--:|--:|--:|:--|
| Packed | off | 142 | 127 | 8 | 7 | `gl.inv` (1,878.75 vs Plonky3 1,632.12), `gl2.inv` (2,041.25 vs Plonky3 1,957.25), `kb.mul` (2.88 vs zqash-core 2.62), `kb4.mul` (68.50 vs ed25519-pokos 67.50), `kb4.mul_base` (9.62 vs ed25519-pokos 8.88), `kb5.mul_base` (12.12 vs zqash-core 11.88), `m31.neg` (6.62 vs Plonky3 5.62) |
| Packed | on | 142 | 130 | 9 | 3 | `kb.mul` (2.88 vs zqash-core 2.62), `kb4.mul_base` (9.62 vs ed25519-pokos 8.62), `kb4.sub` (15.00 vs ed25519-pokos 14.88) |
| Best of packed and wide | off | 142 | 129 | 9 | 4 | `gl.inv` (1,878.75 vs Plonky3 1,632.12), `gl2.inv` (2,041.25 vs Plonky3 1,957.25), `kb5.mul_base` (12.12 vs zqash-core 11.88), `m31.neg` (6.62 vs Plonky3 5.62) |
| Best of packed and wide | on | 142 | 132 | 10 | 0 | *(none)* |

- Note on `README.md:139-146`: update `141` to `142`, update the four standings rows to the table above, and add `kb5.mul_base` (`12.12` CU against `11.88` CU in `zqash-core`) to the checks-off list of operations behind (now 4, not 3).

## (d) Figures in the `README.md` Aspis paragraph (`README.md:104`)

| Figure in `README.md:104` | In-repo evidence |
|:--|:--|
| `8,575 CU` (`solmath_fields::poseidon2` width-24 M31 permutation) | **Measured in repo**: `bench/out/cu-overflow-off.tsv:132` (`p2.m31w24.perm`, `solmath-fields`, `8575.00` CU; identical in `cu-overflow-on.tsv:132`). |
| `29,826 CU` (earlier Aspis pool width-24 M31 permutation) | **Measured in repo**: `bench/out/cu-overflow-off.tsv:202` (`p2.m31w24.perm`, `Aspis Pool (vendored)` from `bench/program/src/aspis_pool_w24.rs`, `29826.00` CU checks off; `33184.00` CU checks on in `cu-overflow-on.tsv:202`). |
| `242,694 CU` down from `749,429 CU` (worst-case native SOL deposit) | **No evidence in this repository.** |
| `257,102 CU` down from `761,302 CU` (worst-case SPL token deposit) | **No evidence in this repository.** |
| `122,863 CU` down from `272,237 CU` (checkpoints) | **No evidence in this repository.** |

## (e) Irreducibility proofs across the 11 extension fields

Confirmed from `proofs/lean/*.lean`: **8 of 11** extension fields have an explicit Lean `Polynomial.Irreducible` theorem (and `Fact (Irreducible ...)` instance yielding Mathlib's `Field (AdjoinRoot ...)`), and **3 of 11** do not.

- **Proved irreducible (8)**:
  1. `quintic::Quintic` (`X^5 - X - 6` over `M31`): `quintic_irreducible`, `proofs/lean/Quintic.lean:215`.
  2. `decic::Decic` (`Y^2 + 1` over `Quintic`): `decic_irreducible`, `proofs/lean/Decic.lean:26`.
  3. `baby_bear::quintic::Quintic` (`X^5 - 2` over `BabyBear`): `bb_quintic_irreducible`, `proofs/lean/BabyBearQuintic.lean:59`.
  4. `baby_bear::decic::Decic` (`Y^2 - 11` over `BabyBearExt5`): `bb_decic_irreducible`, `proofs/lean/BabyBearDecic.lean:67`.
  5. `koala_bear::quintic::Quintic` (`X^5 + X^2 - 1` over `KoalaBear`): `kb_quintic_irreducible`, `proofs/lean/KoalaBearQuintic.lean:285`.
  6. `koala_bear::decic::Decic` (`Y^2 - 3` over `KoalaBearExt5`): `kb_decic_irreducible`, `proofs/lean/KoalaBearDecic.lean:57`.
  7. `GoldilocksExt2` (`X^2 - 7` over `Goldilocks`): `glExt2_irreducible`, `proofs/lean/GoldilocksExt.lean:323`.
  8. `GoldilocksExt5` (`X^5 - 3` over `Goldilocks`): `glExt5_irreducible`, `proofs/lean/GoldilocksExt.lean:1912`.
- **Not proved `Irreducible` in Lean (3)**:
  9. `Qm31` (`M31[u] / (u^4 - 4 u^2 + 5)`, `proofs/lean/Qm31.lean:18-20`): no `Irreducible` theorem; `qm31_try_inv_correct` (`proofs/lean/Inv.lean:960-963`) proves every nonzero canonical element has a canonical multiplicative inverse in `AdjoinRoot qm31Poly`.
  10. `BabyBearExt4` (`X^4 - 11` over `BabyBear`, `proofs/lean/BabyBear.lean:2149`): specified by explicit 4-tuple formulas over `ZMod p` with no `Irreducible` theorem; `ext_try_inv_correct` (`proofs/lean/BabyBear.lean:821-829`) proves every nonzero canonical 4-tuple has a canonical multiplicative inverse.
  11. `KoalaBearExt4` (`KoalaBear[X] / (X^4 - 3)`, `proofs/lean/KoalaBearExt.lean:21-23`): no `Irreducible` theorem; `try_inv_correct` (`proofs/lean/KoalaBearExt.lean:645-648`) proves every nonzero canonical element has a canonical multiplicative inverse in `AdjoinRoot kbExt4Poly`.
- **Note on `README.md:108`**: currently says "the prime field, proved-irreducible extension field, byte codec, sponge or Merkle specification" without distinguishing the 8 explicitly proved-irreducible extensions from the 3 quartic extensions where `try_inv_correct` establishes invertibility of nonzero elements without a `Polynomial.Irreducible` theorem.

## (f) Poseidon2: what is proved, where constants come from, and what is tested against Plonky3 0.8.0

- **What Lean proves against which Lean specification**:
  - `M31` w24: `permute` proved equal to `permutation` (`proofs/lean/Poseidon.lean:263-266`: external layer, 4 full rounds, 22 partial rounds, 4 full rounds, S-box `x^5`); `compress`, `hash`, and `merkle::*` proved in `proofs/lean/Sponge.lean:18-25` against `permutation`.
  - `BabyBear` w16 and w24: `permute` proved equal to `BabyBear.W16.permutation` (4+13+4 rounds, `x^7`, `proofs/lean/BabyBearPoseidon2.lean:1180-1183`) and `BabyBear.W24.permutation` (4+21+4 rounds, `x^7`, `proofs/lean/BabyBearPoseidon2.lean:3680-3683`); `compress`, `hash`, and `merkle::*` proved against those specs in the same file.
  - `KoalaBear` w16 and w24: `permute` proved equal to `permutationW` with 4+20+4 (w16) and 4+23+4 (w24) rounds, S-box `x^3` (`proofs/lean/KoalaBearPoseidon.lean:150`); `compress`, `hash`, and `merkle::*` proved against those specs in the same file.
  - `Goldilocks` w8, w12, and w16: `permute` proved equal to `perm8Spec`, `perm12Spec`, `perm16Spec` (4+22+4 rounds, S-box `x^7`, `proofs/lean/GoldilocksPoseidon2.lean:174,1085-1086,1493-1494,1955-1956`); `compress`, `hash`, and `merkle::*` proved against those specs in the same file.
- **Where round constants and internal-layer diagonals come from in the Lean specs**:
  - **Round constants (`INITIAL`, `INTERNAL`, `FINAL`)**: for **all 8 widths**, the Lean specification reads the round-constant arrays directly from the translated Rust crate (`proofs/lean/Poseidon.lean:258-260`, `BabyBearPoseidon2.lean:1175-1177,3675-3677`, `KoalaBearPoseidon.lean:2398-2400,4546-4548`, `GoldilocksPoseidon2.lean:1080-1082,1488-1490,1950-1952`). Lean does not independently derive round constants from Plonky3 or Grain LFSR.
  - **Internal diagonals (`M_I = J + Diag(V)`)**:
    - Explicitly defined as mathematical field elements in Lean for **M31 w24** (`Poseidon.lean:245-246`: `-2, 2^0, 2^1, ..., 2^22`) and **Goldilocks w8, w12, w16** (`GoldilocksPoseidon2.lean:1068-1078, 1472-1486, 1930-1948`).
    - Read from the translated Rust `DIAG` array for **BabyBear w16 & w24** (`BabyBearPoseidon2.lean:166,1162-1163,2313,3662-3663`) and **KoalaBear w16 & w24** (`KoalaBearPoseidon.lean:1073,2401,2803,4549`).
- **What is tested against Plonky3 0.8.0** (`tests/differential.rs`):
  - **`permute`**: **20,000 states per width** across all 8 widths (all-zero, all-`P - 1`, and 19,998 PRNG states): M31 w24 (`tests/differential.rs:267-281`), BabyBear w16 & w24 (`tests/differential.rs:394-422`), KoalaBear w16 & w24 (`tests/differential.rs:538-566`), Goldilocks w8, w12, w16 (`tests/differential.rs:2149-2218`).
  - **`compress`**: tested against Plonky3 0.8.0 `TruncatedPermutation` across **all 8 widths** in `poseidon2_compress_matches_plonky3_all_widths` (`tests/differential.rs:2407-2517`): 256 random pairs each for the 3 untagged widths (BabyBear w16, KoalaBear w16, Goldilocks w8) unconditionally, and 128 random pairs each for the 5 domain-tagged widths (M31 w24, BabyBear w24, KoalaBear w24, Goldilocks w12, Goldilocks w16) at `domain == ZERO`.
  - **`hash` and `merkle` (`leaf`, `node`, `root_from_path`, `verify_path`)**: **no Plonky3 comparison**; the crate uses its own capacity-tagged sponge layout (`domain` in lane `RATE`, `input.len() mod P` in lane `RATE + 1`), not Plonky3's `PaddingFreeSponge` (`src/poseidon2.rs:490`, `src/baby_bear/poseidon2.rs:450,1172`, `src/koala_bear/poseidon2.rs:449,1172`, `src/goldilocks/poseidon2.rs:392,834`).

## (g) Which Plonky3 0.8.0 inverses are variable-time

**All four Plonky3 0.8.0 prime fields** (and therefore all of their extensions, which reduce to base-field `try_inverse`) use binary GCD with data-dependent branches inside a fixed-count loop (not only Goldilocks):

- **Mersenne-31**: `p3-mersenne-31-0.8.0/src/mersenne_31.rs:393-404` calls `p3_util::gcd_inversion_prime_field_32::<31>` (`p3-util-0.8.0/src/lib.rs:807-865`), which executes 60 iterations with data-dependent `if a & 1 != 0` and `if a < b` branches.
- **BabyBear and KoalaBear**: `p3-monty-31-0.8.0/src/monty_31.rs:458-485` (`MontyField31::try_inverse`) likewise calls `p3_util::gcd_inversion_prime_field_32::<31>` (`p3-util-0.8.0/src/lib.rs:807-865`).
- **Goldilocks**: `p3-goldilocks-0.8.0/src/goldilocks.rs:494-500,897-922` calls `p3_util::gcd_inner::<63>` twice (`p3-util-0.8.0/src/lib.rs:758-788`), which executes 126 iterations with data-dependent `if *a & 1 == 0` and `if *a < *b` branches.

## (h) Current test counts and package file count / size

- **Integration tests in the repository** (Rust `1.94.1`, `cargo test --release --all-features`, passed with both `overflow-checks=off` and `overflow-checks=on`): **100 passed, 1 ignored** across 7 integration test files (`contracts`: 24, `differential`: 24, `domain_separation`: 9, `ext5_ext10`: 5, `goldilocks_opt`: 11, `m31_opt`: 4, `review2`: 23 passed + 1 `#[ignore]` capacity stress test `sound_dense_dot_accumulators_at_documented_capacity_and_one_past`), plus 0 unit tests in `src/lib.rs`.
- **Doctests**: **54 passed** under default / `--all-features`, and all 12 feature combinations pass check + release doctests under `scripts/feature-matrix.sh` (`none`: 1, `m31`: 17, `baby-bear`: 11, `koala-bear`: 11, `goldilocks`: 18, `poseidon2`: 1, `m31,poseidon2`: 17, `baby-bear,poseidon2`: 11, `koala-bear,poseidon2`: 11, `goldilocks,poseidon2`: 18, `default`: 54, `all-features`: 54).
- **Published package (`cargo package --allow-dirty --list` / `--no-verify`)**:
  - **28 files**: `Cargo.toml`, `Cargo.toml.orig`, `Cargo.lock`, `LICENSE-APACHE`, `LICENSE-MIT`, `README.md`, 16 files under `src/`, and 6 files under `tests/` (`tests/goldilocks_opt.rs` and `tests/oracle_ed968ae/` are excluded by `Cargo.toml:16-17`, so the packaged crate runs 89 integration tests + 1 ignored + 54 doctests).
  - **Size**: `972.2 KiB` (`995,483` bytes) uncompressed across the 28 files; `173.5 KiB` (`177,686` bytes) compressed `.crate`.
- **Formatting note**: `src/` passes `cargo fmt --check`; three integration test files (`tests/contracts.rs`, `tests/differential.rs`, `tests/review2.rs`) currently have `rustfmt` diffs.

## (i) `batch_inv_into` failure contract: documented vs proved

All 12 types that implement `batch_inv` also implement `batch_inv_into(xs: &[Self], out: &mut [Self]) -> bool` (`M31`, `BabyBear`, `BabyBearExt4`, `BabyBearExt5`, `BabyBearExt10`, `KoalaBear`, `KoalaBearExt4`, `KoalaBearExt5`, `KoalaBearExt10`, `Goldilocks`, `GoldilocksExt2`, `GoldilocksExt5`; `Qm31`, `quintic::Quintic`, and `decic::Decic` do not provide batch inversion).

- **As documented in `src/`** (identical wording across all 12 methods: `src/m31.rs:235-239`, `src/baby_bear/mod.rs:225-229,895-899`, `src/baby_bear/quintic.rs:850-854`, `src/baby_bear/decic.rs:484-488`, `src/koala_bear/mod.rs:224-228,894-898`, `src/koala_bear/quintic.rs:825-829`, `src/koala_bear/decic.rs:476-480`, `src/goldilocks/mod.rs:898-902,1346-1350,2150-2154`):
  - Requires `out.len() == xs.len()`.
  - Returns `false` if `out.len() != xs.len()` or if any entry of `xs` is zero.
  - On `false`, **`xs` is unchanged** (enforced by `&[Self]`) and **the contents of `out` are unspecified** (because the forward prefix-product pass writes into `out` before encountering a zero).
- **As proved in Lean** (both overflow-check settings via `Checked*.lean`):
  - Every one of the 12 theorems (`Inv.lean:430-437`, `BabyBear.lean:1930-1938,3322-3330`, `BabyBearQuintic.lean:3447-3460`, `BabyBearDecic.lean:1499-1507`, `KoalaBear.lean:1560-1568`, `KoalaBearExt.lean:2193-2201`, `KoalaBearQuintic.lean:3210-3223`, `KoalaBearDecic.lean:1294-1302`, `Goldilocks.lean:2962-2971`, `GoldilocksExt.lean:1453-1461,3468-3475`) proves:
    1. No panic or arithmetic overflow for canonical inputs (returning `.ok (okb, out')`).
    2. `okb = true ↔ out.val.length = xs.val.length ∧ ∀ i < xs.val.length, xs[i] ≠ 0`.
    3. When `okb = true`, every entry of `out'` is canonical and satisfies `out'[i] * xs[i] = 1`.
    4. `xs` is an immutable slice argument and is not mutated in the Aeneas model.
    5. When `okb = false`, `out'` is existentially quantified with no content postcondition (matching "contents of `out` are unspecified"); `BabyBearQuintic.lean:3449-3450` and `KoalaBearQuintic.lean:3212-3213` additionally prove `out' = out` specifically in the length-mismatch branch `out.val.length ≠ xs.val.length`.
- **Note on `README.md:81`**: currently says "while out-of-place `batch_inv_into(xs, out)` writes the inverses into an equal-length output slice and leaves `xs` unchanged on failure." Adding "leaving `out` unspecified on failure" aligns the README sentence with the docstrings and Lean theorems (since `xs` is an immutable slice `&[Self]`).
