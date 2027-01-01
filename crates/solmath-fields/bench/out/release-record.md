# solmath-fields 0.1.0 release record

All checks and builds below ran on `BUILD_HOST` in memory-capped scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j2`).

## Revisions

- Branch: `solmath-fields-final`
- Previous comparator baseline: `203f1cf5a25b78bc85b4c470b1a9cf3a47760542`
- Packaged release commit (frozen crate, regenerated Lean translation, proofs, axioms, coverage, and verifier API inventory): `b30728d66811d7ac65cdd8e78da6c7b79857bce0` (this record file and the updated `bench/out/final-facts.md` are committed immediately on top of `b30728d` and are excluded from the `.crate` archive by `Cargo.toml`)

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
| format | `cargo fmt --check` | 0 | 0.09 s | 46,816 KiB | 0 |
| clippy (all targets) | `cargo clippy --all-targets -j2 -- -D warnings` | 0 | 6.05 s | 341,924 KiB | 0 |
| clippy (CI lint set) | `cargo clippy --lib -j2 -- -A warnings -D clippy::correctness -D clippy::suspicious -D clippy::perf -D clippy::unwrap_used -D clippy::expect_used -D clippy::panic -D clippy::unreachable` | 0 | 0.42 s | 139,812 KiB | 0 |
| tests (`overflow-checks=on`) | `RUSTFLAGS="-C overflow-checks=on" cargo test --release -j2` | 0 | 11.32 s | 338,488 KiB | 0 |
| tests (`overflow-checks=off`) | `RUSTFLAGS="-C overflow-checks=off" cargo test --release -j2` | 0 | 11.28 s | 339,104 KiB | 0 |
| `no_std` check | `cargo check --lib --target thumbv7em-none-eabihf -j2` | 0 | 0.27 s | 121,484 KiB | 0 |
| docs | `RUSTDOCFLAGS="-D warnings -D missing-docs" cargo doc --no-deps -j2` | 0 | 0.17 s | 178,528 KiB | 0 |
| package (clean git checkout `b30728d`) | `cargo package -j2 --offline` | 0 | 0.45 s | 166,552 KiB | 0 |

Both release test runs passed 15 differential tests (`tests/differential.rs`), 3 optimisation/stress tests (`tests/m31_opt.rs`), and 29 doctests.

## Lean translation and proof verification

- Translation (`proofs/translate.sh`): exit `0`, wall `91.49 s`, peak RSS `1,491,964 KiB`, swap `0`.
  - `proofs/lean/SolmathFields/Types.lean` sha256: `d5abb45ee01cab6423f8dcf787f49e27bae00e6f44f7ee99f7cc2c7078505490`
  - `proofs/lean/SolmathFields/Funs.lean` sha256: `ee236ff4b1458355fbd677b5298f6c95f88af08ada7dc20b11f14153a1c5c77f`
  - `proofs/lean/SolmathFields/FunsExternal.lean` sha256: `df057687415ebcab088479eb4fb4e51ae348ffb6d4e8f5ac268910e811604889`
  - `proofs/lean/SolmathFields/FunsExternal_Template.lean` sha256: `7215998d120153b805768334b343ed06cef7c847314ad7c5ced8eaadda61990e`
  - Diff against `203f1cf`: `Types.lean` differs only in 5 `Source:` line comments; `Funs.lean` differs only in `Source:` line comments, 12 added `Visibility: public` doc comments (for the 4 constants and 8 functions made public in `quintic`), and the 2-line definition `m31.M31.double`; `FunsExternal.lean` and `FunsExternal_Template.lean` are byte-identical. No existing function body changed.
- Empty-object replay (`proofs/check.sh`): exit `0`, wall `285.39 s`, peak RSS `7,053,792 KiB`, swap `0`, output ending `all proofs checked`.
- Coverage (`proofs/coverage.sh`):
  `coverage OK: 176/176 public functions covered, 189 theorem references verified, 14 Lean proof files free of sorry/axiom/native_decide/admit`
- Axioms (`proofs/AXIOMS.txt`): `201` `#print axioms` lines (up from `198` at `203f1cf` after adding `m31_double_correct`, `fold_m31_canonical`, and `frob_apply_correct`); every line is within `[propext, Classical.choice, Quot.sound]` with zero `sorryAx` and zero custom axioms.
- Theorem declarations across the 14 proof files: `986` (`983` audited against `ff2d420` in `proofs/STATEMENTS-DIFF.md`, plus `3` added in `b30728d`).

## Benchmarks

- Full run (`bench/run.sh`, both `overflow-checks=false` and `overflow-checks=true`): exit `0`, wall `179.28 s`, peak RSS `514,008 KiB`, swap `0`.
- Comparison against `203f1cf`: zero CU movement across all 230 measured rows in `cu-overflow-off.tsv` and all 230 rows in `cu-overflow-on.tsv`, identical stack frames across all 109 probes (`stack.tsv` byte-identical, deepest frame 288 B), and identical `.text` and `.rodata` sizes across all 7 feature sets in `size.tsv`.

## Crate package

- Packaged from clean git checkout of `b30728d66811d7ac65cdd8e78da6c7b79857bce0` (no publish).
- Archive: `solmath-fields-0.1.0.crate`
- Size: `19` files, `315.3 KiB` (`322,858` bytes) unpacked, `61.5 KiB` (`62,983` bytes) compressed.
- SHA-256 (git checkout at `b30728d`): `54701a435cfd92304465e25195c01d2a0e0cc53cfc1bfae5d30afcd0b713066f`
- SHA-256 (non-VCS tree, 18 files, `62,868` bytes): `54c0e702c55485b32f6595af960e08823c57d176ab2ea01f627ec0984ed1c702`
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
