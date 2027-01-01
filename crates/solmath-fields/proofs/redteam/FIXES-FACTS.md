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
