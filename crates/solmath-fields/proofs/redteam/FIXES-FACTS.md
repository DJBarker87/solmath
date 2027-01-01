# Pre-publication review fixes — facts for changelog and README

Facts only, for the changelog and README writer.

## Breaking API changes in 0.2.0

- Public limb and coordinate fields made crate-private (`pub(crate)`):
  - `quintic::Quintic`, `baby_bear::quintic::Quintic` (`BabyBearExt5`), `koala_bear::quintic::Quintic` (`KoalaBearExt5`): tuple field `[u32; 5]` is now `pub(crate)`; use `from_limbs` (returns `Option<Self>`, rejects limbs `>= P`) and `to_limbs`.
  - `decic::Decic`, `baby_bear::decic::Decic` (`BabyBearExt10`), `koala_bear::decic::Decic` (`KoalaBearExt10`): `lo` and `hi` fields are now `pub(crate)`; use `Decic::new(lo, hi)` and the new accessors `lo(self)` and `hi(self)`.
  - `quintic::Prepared`, `baby_bear::quintic::Prepared`, `koala_bear::quintic::Prepared`: `value` field is now `pub(crate)` so precomputed tables cannot be detached from the multiplier; use `Prepared::new(value)` and the new accessor `value(&self)`.
  - `quintic::QuinticCirclePoint`: `x` and `y` fields are now `pub(crate)`; added checked constructor `QuinticCirclePoint::new(x, y) -> Option<Self>` (returns `None` unless `x^2 + y^2 == 1`) and accessors `x(self)` and `y(self)`. `QuinticCirclePoint::default()` now returns `(Quintic::ONE, Quintic::ZERO)` (which satisfies `x^2 + y^2 == 1`) instead of `(0, 0)`.
- `pack_base4` signature changed from `&[Quintic]` to `&[Quintic; 4]` in `quintic`, `baby_bear::quintic`, and `koala_bear::quintic` (compile-time arity check; removes the short-slice panic). Documented exact injectivity domain: injective on base-field inputs (`from_m31` / `from_base`), not injective on arbitrary `Quintic` elements.

## Behaviour and contract fixes

- `quintic::m31_dot` now truncates to `min(x.len(), w.len())` when `w` is shorter than `x`, matching `baby_bear::quintic::base_dot` and `koala_bear::quintic::base_dot` instead of panicking.
- Capacity preconditions documented on streaming accumulators:
  - `quintic::DenseDot::push` and `decic::DenseDotGF::push`: up to `134_217_728` (`2^27`) calls to `push` stay strictly below `2^64`.
  - `baby_bear::quintic::DenseDot::push` and `baby_bear::decic::DenseDotGF::push`: up to `3_054_198_966` calls to `push` stay strictly below `2^64`.
  - `koala_bear::quintic::DenseDot::push` and `koala_bear::decic::DenseDotGF::push`: up to `2_164_392_967` calls to `push` stay strictly below `2^64`.
  - `ScalarDot::push` (M31, BabyBear, KoalaBear): total calls to `push` must stay below `usize::MAX`.
- Uniform batch inversion failure and length contract documented identically across all 12 types (and the 3 Goldilocks `batch_inv_vartime` functions):
  - `batch_inv` / `batch_inv_vartime`: requires `scratch.len() >= vals.len()`; on `false`, `vals` is unchanged and `scratch` is unspecified. With `BabyBearExt5`'s limb field crate-private, non-canonical zeros cannot be constructed by safe callers, so `BabyBearExt5::batch_inv` leaves `vals` unchanged on every `false` return.
  - `batch_inv_into`: requires `out.len() == xs.len()`; on `false`, `xs` is unchanged and `out` is unspecified.
- Poseidon2 hash and compression documentation updated:
  - `baby_bear::poseidon2::w16`, `koala_bear::poseidon2::w16`, and `goldilocks::poseidon2::w8` warnings now state that the leaf/node overlap holds for inputs of any length, keeping the fixed-depth `merkle::verify_path` remedy.
  - Every `hash` and `merkle::leaf` across all 8 layouts states that the sponge layout is this crate's own (placing `domain` and `input.len() mod P` in the capacity) and is not Plonky3's `PaddingFreeSponge`.
  - Every `compress` states its Plonky3 0.8.0 relation (`TruncatedPermutation::<_, 2, DIGEST, WIDTH>` unconditionally for BabyBear w16, KoalaBear w16, and Goldilocks w8; equal to `TruncatedPermutation` only when `domain == ZERO` for M31 w24, BabyBear w24, KoalaBear w24, Goldilocks w12, and Goldilocks w16).
- Stale source docs corrected: `"Plonky3 0.6.1"` -> `"Plonky3 0.8.0"` in `baby_bear/poseidon2.rs` and `koala_bear/poseidon2.rs`; `"no data-dependent branches"` on `inv_f` and `try_inv` corrected to state that the zero test is the only data-dependent branch for the 31-bit fixed addition chains.

## Notes for README.md / CHANGELOG.md writer

- README quick-start domains `1` and `2` coincide with `poseidon2::merkle::LEAF_DOMAIN` and `poseidon2::merkle::NODE_DOMAIN`.
- README still mentions `batch_inv_in_place` in three places (lines 46, 80, 224) outside the 0.1->0.2 rename table; the public method name in 0.2.0 is `batch_inv`.
- README quick-start doctest now carries two hidden `# #[cfg(all(feature = "m31", feature = "poseidon2"))] {` / `# }` lines so `cargo test --doc` passes for every single-field feature combination.
- Public function count increased from 465 to 477 (+12: `Prepared::value` x3, `Decic::lo` x3, `Decic::hi` x3, `QuinticCirclePoint::{new, x, y}`).
- Package version in `Cargo.toml` set to `"0.2.0"`.
- Added Plonky3 0.8.0 `TruncatedPermutation` differential tests for `compress` across all 8 Poseidon2 layouts in `tests/differential.rs`, and regression/contract tests in `tests/contracts.rs`.
- `bench/RESULTS.md` now documents in `Measurement method` that scalar and extension inverse benchmark chains alternate between `x` and `1/x` (with `gl.inv_fresh` and `gl.inv_vartime_fresh` supplying fresh inputs via `reduce(x ^ k)`).
- Lean checked all 477 public functions with release overflow checks both off and on, with the same hypotheses in each setting.
- The two translations differ in 153 definitions. The 501 checked theorem references and the refinement proofs use only standard Lean axioms (`proofs/CHECKS-ON.md`).

## Second review

- **Goldilocks fixed-chain inversion wording (README line 42 and CHANGELOG line 24)**: both currently say the fixed-chain inverses (`try_inv`) "remain for secret data" (and CHANGELOG adds "with no data-dependent branches apart from the zero test"), which overstates the guarantee on Goldilocks. The exact sentence from `src/goldilocks/mod.rs` (repeated on `try_inv`, `batch_inv`, and `batch_inv_into` for `Goldilocks`, `GoldilocksExt2`, and `GoldilocksExt5`) is:
  > The base-field inversion follows a fixed addition chain for nonzero inputs. The zero test and modular corrections depend on the data, so this function has no constant-time guarantee.
- **Test counts**: 100 integration tests run by default across 7 test files, plus 1 `#[ignore]` stress test (`tests/review2.rs::sound_dense_dot_accumulators_at_documented_capacity_and_one_past`, ~95 s in release), for 101 integration tests total in the repository (`contracts`: 24, `differential`: 24, `domain_separation`: 9, `ext5_ext10`: 5, `goldilocks_opt`: 11, `m31_opt`: 4, `review2`: 23 + 1 ignored; the packaged `.crate` excludes `tests/goldilocks_opt.rs` and `tests/oracle_ed968ae/`, so it runs 89 integration tests + 1 ignored). Doctests: 54 under default / `--all-features` (and verified across all 12 feature combinations by `scripts/feature-matrix.sh`).
- **One-line changelog fact for `#[must_use]`**: Added `#[must_use]` attributes with messages to all 108 public failure-reporting and digest functions (`batch_inv`, `batch_inv_into`, `batch_inv_vartime`, all eight `merkle::verify_path`, every `try_inv`, `try_inv_vartime`, `inv_f`, checked `new`/`from_limbs`/`from_monty`/`from_le_bytes`, `circle_point_from_param_f`, and all eight `hash`, `compress`, and `root_from_path`).

### API shape notes for a later release

- `from_le_bytes` parameter types differ by type: by-value `[u8; 4]` / `[u8; 8]` on base fields (`M31`, `BabyBear`, `KoalaBear`, `Goldilocks`); by-reference `&[u8; N]` on `Qm31`, `BabyBearExt4`, `KoalaBearExt4`, `GoldilocksExt2`, and `GoldilocksExt5`; and by slice `&[u8]` (runtime length check) on the 31-bit degree-5 and degree-10 types (`quintic::Quintic`, `decic::Decic`, `BabyBearExt5`, `BabyBearExt10`, `KoalaBearExt5`, `KoalaBearExt10`).
- Degree-5 constructors and base-field helper names differ across fields: `GoldilocksExt5::new(Goldilocks, ..)` takes field elements while the 31-bit quintic types use `from_limbs([u32; 5]) -> Option<Self>`; M31 extensions use `from_m31`, `mul_m31`, `add_m31`, `fold_m31`, and `m31_dot` whereas BabyBear and KoalaBear extensions use `from_base`, `mul_base`, `add_base`, `fold_u64`, and `base_dot` (`add_m31` / `add_base` take raw `u32` where `mul_m31` / `mul_base` take a field element).
- Several base-field helpers exist on a subset of fields only: `sum` on `M31` and `Goldilocks` only (not `BabyBear` or `KoalaBear`); `double` on `M31` only among base fields; `pow` on `Goldilocks` only among base fields.
- Derives are uneven across helper and field structs: `DenseDotGF` (in `decic`, `baby_bear::decic`, `koala_bear::decic`) derives no traits (`Default` is implemented manually, without `Clone`, `Copy`, or `Debug`); `Prepared`, `DenseDot`, and `ScalarDot` (in `quintic`, `baby_bear::quintic`, `koala_bear::quintic`) derive `Clone, Copy` only (no `Debug`; `Prepared` also lacks `PartialEq, Eq`); no field or extension type derives `Hash`.
