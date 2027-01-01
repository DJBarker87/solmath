# solmath-fields 0.1.0 release record

All checks and builds below ran on `BUILD_HOST` in memory-capped scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j2`).

## Revisions

- Branch: `solmath-fields-final`
- Frozen crate source (`src/`, `tests/`): `e11a7678fdc35089ca9c0eac5a056f4d89a207f3`
- Regenerated Lean translation and proof records: `1088f1d92f77db9fc19d03b6c4544f14dd45b139`
- Packaged release commit (frozen crate, proofs, and regenerated benchmarks): `fd16e4f5096e882be644c9e3b1aadcb3e6ef013d` (this record file is committed immediately on top of `fd16e4f` and is excluded from the `.crate` archive by `Cargo.toml`)

## Toolchains

- Rust (CI gates and packaging): `rustc 1.94.1 (e408947bf 2026-03-25)`, `cargo 1.94.1 (29ea6fb6a 2026-03-24)`, `rustfmt 1.8.0-stable (e408947bfd 2026-03-25)`, `clippy 0.1.94 (e408947bfd 2026-03-25)`, embedded `no_std` target `thumbv7em-none-eabihf`
- Rust (Charon extraction): `rustc 1.100.0-nightly (923c95cdf 2026-09-16)` (`nightly-2026-09-17`)
- Charon: `0.1.315` (`charon` sha256 `57aa2359bb3e9a84480f7e4802dcdc700ef05709de30ec0eb97581b3f9c5f851`, `charon-driver` sha256 `6a6552bce70d59e041fb96a67c08294377ef16d3f77a7876fea7f1250ee37845`)
- Aeneas: `0d21a9ec7bbbb110110cacc14464a47fd71c8705` (`nightly-2026.11.10-0d21a9e`, `aeneas` sha256 `230ee9f0c4902ea3415a01960f6887e2d4c71bc82e8b4e78dfac398da657df91`)
- Lean: `Lean (version 4.36.0-rc2, x86_64-unknown-linux-gnu, commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, Release)`
- Solana sBPF benchmarks: Anza platform-tools v1.57 (`rustc 1.95.0-dev`, `anza-xyz/rust` `ae660768`), target `sbpfv3-solana-solana`, `mollusk-svm 0.17.1` (host runner built with `nightly-2026-06-01 --ignore-rust-version`)

## Rust CI gates

| gate | command | exit | wall | peak RSS | swap |
|:--|:--|--:|--:|--:|--:|
| format | `cargo fmt --check` | 0 | 0.12 s | 46,464 KiB | 0 |
| clippy (all targets) | `cargo clippy --all-targets -j2 -- -D warnings` | 0 | 7.11 s | 341,792 KiB | 0 |
| clippy (CI lint set) | `cargo clippy --lib -j2 -- -A warnings -D clippy::correctness -D clippy::suspicious -D clippy::perf -D clippy::unwrap_used -D clippy::expect_used -D clippy::panic -D clippy::unreachable` | 0 | 0.48 s | 140,020 KiB | 0 |
| tests (`overflow-checks=on`) | `RUSTFLAGS="-C overflow-checks=on" cargo test --release -j2` | 0 | 13.51 s | 339,888 KiB | 0 |
| tests (`overflow-checks=off`) | `RUSTFLAGS="-C overflow-checks=off" cargo test --release -j2` | 0 | 13.76 s | 338,220 KiB | 0 |
| `no_std` check | `cargo check --lib --target thumbv7em-none-eabihf -j2` | 0 | 0.36 s | 122,780 KiB | 0 |
| docs | `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps -j2` | 0 | 0.27 s | 179,144 KiB | 0 |
| package (clean git checkout `fd16e4f`) | `cargo package -j2` | 0 | 0.83 s | 167,124 KiB | 0 |

Both release test runs passed 15 differential tests (`tests/differential.rs`), 3 optimisation/stress tests (`tests/m31_opt.rs`), and 20 doctests.

## Lean translation and proof verification

- Translation (`proofs/translate.sh`): exit `0`, wall `99.32 s`, peak RSS `1,276,660 KiB`, swap `0`.
  - `proofs/lean/SolmathFields/Types.lean` sha256: `d019585798e766f5952499f44ee7c1fb6f33e4a4ace4cb35d1d4cbdb591d42e6`
  - `proofs/lean/SolmathFields/Funs.lean` sha256: `04156584c50ac6b1d60d10aa3d887cfb143051d3aa2a433bc2a6017e1aed8506`
  - `proofs/lean/SolmathFields/FunsExternal.lean` sha256: `df057687415ebcab088479eb4fb4e51ae348ffb6d4e8f5ac268910e811604889`
  - Diff against `e911618`: `Types.lean` differs only in 9 `Source:` line comments; `Funs.lean` differs only in `Source:` line comments and the removal of `quintic.m31_inv` (19 non-comment lines); `FunsExternal.lean` and `FunsExternal_Template.lean` are unchanged.
- Empty-object replay (`proofs/check.sh`): exit `0`, wall `357.52 s`, peak RSS `7,058,512 KiB`, swap `0`, output ending `all proofs checked`.
- Coverage (`proofs/coverage.sh`):
  `coverage OK: 167/167 public functions covered, 177 theorem references verified, 14 Lean proof files free of sorry/axiom/native_decide/admit`
- Axioms (`proofs/AXIOMS.txt`): `198` `#print axioms` lines (down from `200` after removing `m31_inv_pow` and `m31_inv_correct`); every line is within `[propext, Classical.choice, Quot.sound]` with zero `sorryAx` and zero custom axioms.
- Theorem statement diff (`proofs/STATEMENTS-DIFF.md`): `983` declarations across 14 proof files (against `679` at `ff2d420`: `9` internal helper statements changed, `77` removed, `381` added).

## Benchmarks

- Full run (`bench/run.sh`, both `overflow-checks=false` and `overflow-checks=true`): exit `0`, wall `217.48 s`, peak RSS `516,956 KiB`, swap `0`.
- Comparison against `e911618`: zero CU movement across all 223 measured rows in both overflow-check settings, identical ELF sizes across all 7 feature sets, and identical stack frames across all 109 probes.

## Crate package

- Packaged from clean git checkout of `fd16e4f5096e882be644c9e3b1aadcb3e6ef013d` (no publish).
- Archive: `solmath-fields-0.1.0.crate`
- Size: `19` files, `309.5 KiB` (`316,940` bytes) unpacked, `60.1 KiB` (`61,522` bytes) compressed.
- SHA-256 (git checkout at `fd16e4f`): `e5c72446599da0889a177f31514d1ec624fa8617949b7224e461c2d5bcf6be7b`
- SHA-256 (non-VCS tree, 18 files, `61,413` bytes): `858fa2fee2a167b5804b8752bea48380ac57a7ff67dba7673f3edcfa6ad91258`
- Unpacked path/privacy audit: 0 matches for host login, IP address, home or scratch paths, or personal email strings.
- Packaged files (`cargo package --list`):
  - `.cargo_vcs_info.json`
  - `Cargo.lock`
  - `Cargo.toml`
  - `Cargo.toml.orig`
  - `LICENSE-APACHE`
  - `LICENSE-MIT`
  - `README.md`
  - `src/baby_bear/mod.rs`
  - `src/baby_bear/poseidon2.rs`
  - `src/decic.rs`
  - `src/koala_bear/mod.rs`
  - `src/koala_bear/poseidon2.rs`
  - `src/lib.rs`
  - `src/m31.rs`
  - `src/poseidon2.rs`
  - `src/qm31.rs`
  - `src/quintic.rs`
  - `tests/differential.rs`
  - `tests/m31_opt.rs`
