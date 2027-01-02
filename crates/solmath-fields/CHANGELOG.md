# Changelog

## 0.2.0 - 2027-01-02

`solmath-fields` 0.2.0 moves Poseidon2 hashing into the new `solmath-hash` 0.1.0 crate and adds the 64-bit Goldilocks prime field with quadratic and quintic extensions, degree-5 and degree-10 extensions on BabyBear and KoalaBear, wide 64-bit arithmetic helpers, and unified batch inversion across the 12 field and extension types supporting batch inversion. The release also exposes public `lanes` submodules and `from_canonical` constructors across all four prime fields, with machine-checked Lean 4 theorems for all 435 public functions across both overflow-check settings.

### Breaking changes

#### Poseidon2 moved to solmath-hash

The `poseidon2` Cargo feature and all Poseidon2, sponge and Merkle modules moved to `solmath-hash` 0.1.0 so programs that need only field arithmetic compile no Poseidon2 round constants.

| Old path (`solmath-fields` 0.1.0) | New path (`solmath-hash` 0.1.0) |
|:--|:--|
| `solmath_fields::poseidon2::*` | `solmath_hash::poseidon2::m31::*` |
| `solmath_fields::baby_bear::poseidon2::*` | `solmath_hash::poseidon2::baby_bear::*` |
| `solmath_fields::koala_bear::poseidon2::*` | `solmath_hash::poseidon2::koala_bear::*` |

`M31` batch inversion now uses the same function names and argument order as the other 11 field and extension types supporting batch inversion. An old call `M31::batch_inv(xs, out)` with a mutable first slice still compiles in 0.2.0, but now runs in place. In 0.2.0, `M31::batch_inv` overwrites `xs` with the inverses and uses the second slice as scratch. Code that read the inverses from the second slice must switch to `M31::batch_inv_into`.

In `quintic` and `decic`, the public limb, coordinate and multiplier fields of `Quintic`, `Decic`, `Prepared` and `QuinticCirclePoint` are now crate-private with checked constructors and accessors (matching the new BabyBear and KoalaBear degree-5 and degree-10 modules), and `quintic::pack_base4` now takes a four-element array `&[Quintic; 4]`. Direct writes through the old public fields could place limbs outside the field's canonical range, coordinates off the circle `x^2 + y^2 = 1`, or `Prepared.value` out of step with its precomputed tables.

| 0.1.0 item or field | 0.2.0 replacement | Notes |
|:--|:--|:--|
| `M31::batch_inv(xs, out)` | `M31::batch_inv_into(xs, out)` | Out-of-place batch inversion; body unchanged |
| `M31::batch_inv_in_place(xs, scratch)` | `M31::batch_inv(vals, scratch)` | In-place batch inversion; matches all other field and extension types |
| `Quintic([u32; 5])` (`quintic::Quintic`) | `Quintic::from_limbs([u32; 5]) -> Option<Self>`, `to_limbs(self) -> [u32; 5]` | `from_limbs` rejects limbs `>= P`; `BabyBearExt5` and `KoalaBearExt5` use the same API |
| `Decic { lo, hi }` (`decic::Decic`) | `Decic::new(lo, hi)`, `lo(self)`, `hi(self)` | Coordinates remain canonical `Quintic` values; `BabyBearExt10` and `KoalaBearExt10` use the same API |
| `quintic::Prepared.value` | `Prepared::new(value)`, `value(&self)` | Keeps precomputed multiples paired with `value` |
| `QuinticCirclePoint { x, y }` (`quintic::QuinticCirclePoint`) | `QuinticCirclePoint::new(x, y) -> Option<Self>`, `x(self)`, `y(self)` | Rejects points with `x^2 + y^2 != 1`; `default()` is `(ONE, ZERO)` |
| `quintic::pack_base4(&[Quintic])` | `quintic::pack_base4(&[Quintic; 4])` | Compile-time length check; injective on base-field inputs |

### Additions and changes

- Added the `goldilocks` feature (enabled by default) for the 64-bit Goldilocks prime field (`p = 2^64 - 2^32 + 1`) matching Plonky3 0.8.0. The module includes the quadratic extension `GoldilocksExt2` (`X^2 - 7`) alongside the quintic extension `GoldilocksExt5` over non-residue 3. On sBPF v3, Goldilocks multiplication measures 35.87 CU and squaring measures 24.09 CU.
- Added Euclidean variable-time inverses (`try_inv_vartime` and `batch_inv_vartime`) for public inputs on all three Goldilocks types alongside the fixed-chain inverses (`try_inv`). On Goldilocks, the fixed-chain inverses execute a zero test and data-dependent modular corrections, and the crate makes no constant-time guarantee. Base-field variable-time inversion measures 245 CU (489.25 CU in degree 2 and 2,911.12 CU in degree 5) against Plonky3 0.8.0's variable-time `try_inverse` at 1,632.12 / 3,017.62 CU (1,957.25 / 3,373.75 CU in degree 2 and 7,024.50 / 8,525.00 CU in degree 5), while fixed-chain Goldilocks inversion measures 1,878.75 CU (2,041.25 CU in degree 2 and 4,553.62 CU in degree 5).
- Added public `lanes` submodules across all four prime fields. Made `m31` a public module while keeping `M31` and `P` re-exported at the crate root. On the 31-bit fields, each `lanes` submodule exports `P` and `P64`. On Goldilocks, `goldilocks::lanes` exports `P`, `EPS` and ten raw and lazy 64-bit lane operations. Added zero-cost release constructors `from_canonical` across all four prime-field types (`debug_assert!(x < P)` in debug builds; passing `x >= P` is a contract violation, so results computed from the returned value can be wrong, some functions can panic when overflow checks are on, and other functions' documented guarantees no longer hold, while `from_canonical` can never cause memory unsafety).
- Added BabyBear extensions `BabyBearExt5` and `BabyBearExt10`, built over `X^5 - 2` and quadratic non-residue 11. Added KoalaBear extensions `KoalaBearExt5` and `KoalaBearExt10`, built over `X^5 + X^2 - 1` and quadratic non-residue 3, with delayed-reduction helpers, prepared multipliers, streaming dot accumulators, slice inner products, polynomial evaluation, Frobenius maps, Itoh-Tsujii inversion, byte codecs and samplers across all four types. `quintic::m31_dot` now truncates to the shorter input length to match `baby_bear::quintic::base_dot` and `koala_bear::quintic::base_dot`. The `DenseDot`, `DenseDotGF` and `ScalarDot` accumulators document their exact push capacity bounds.
- Added wide 64-bit base-field helpers (`add_wide`, `sub_wide` and `mul_wide`) on Mersenne-31, BabyBear and KoalaBear, measuring 2.62 CU for wide multiplication on all three fields. Added 64-bit-lane quartic extension types `BabyBearExt4Wide` and `KoalaBearExt4Wide`, measuring 14.12 CU for addition, 13.00 CU for subtraction, 67.50 CU for multiplication with overflow checks off, 37.75 CU for squaring and 8.62 CU for base-field scaling. Simplified `M31::neg` via bitwise XOR with the prime, measuring 6.62 CU (2.00 CU net of benchmark `black_box` overhead) and 18.62 CU for `qm31.neg` while preserving canonical outputs.
- Unified batch inversion across the 12 field and extension types supporting batch inversion with in-place `batch_inv` and out-of-place `batch_inv_into`, and corrected stale base-field negation and extension module doc comments. On a zero entry or a short scratch slice, `batch_inv` returns `false` with `vals` unchanged and the scratch slice unspecified; on a zero entry or mismatched slice lengths, out-of-place inversion returns false with the input slice unchanged and the output slice unspecified. `BabyBear` and `KoalaBear` batch inversion now run four-wide unrolled prefix and back-substitution loops, measuring 1,072 CU in place and 1,078 CU out of place for 64 elements alongside `M31` at 1,073 and 1,079 CU. `BabyBearExt5` and `BabyBearExt10` batch inversion compute element adjoints and base-field norms and run Montgomery's trick on the base-field norms (20,930 CU in place and 20,248 CU out of place for 64 elements in degree 5, and 49,210 and 49,455 CU in degree 10), with an 800-byte stack frame in `bb5_batch_inv_into` as the largest measured frame across 341 symbols. On 64 elements with overflow checks off, in-place and out-of-place batch inversion measure 7,352 and 7,409 CU on `BabyBearExt4`, 7,289 and 7,345 CU on `KoalaBearExt4`, and 30,217 and 28,028 CU on `KoalaBearExt5`, alongside 62,917 and 59,577 CU in KoalaBear degree 10 and 10,373 and 9,816, 19,556 and 19,489, and 187,162 and 184,745 CU across the three Goldilocks types.
- Translated the release build with Charon and Aeneas (`nightly-2026.11.10-0d21a9e`) both with overflow checks off and with overflow checks on, and proved the same specification theorem in Lean 4.36.0-rc2 for all 435 public functions in `solmath-fields` (459 theorem references per setting; `proofs/CHECKS-ON.md`). Across both crates, `proofs/check.sh` verifies 491 public functions and 515 checked theorems across 46 Lean modules. Eight of the 11 extension fields have a Lean polynomial irreducibility theorem, while for the three quartic extensions (`Qm31`, `BabyBearExt4` and `KoalaBearExt4`) Lean proves that every nonzero canonical element has a canonical multiplicative inverse. Checked every theorem reference in `proofs/coverage.tsv` with `proofs/coverage.sh` across both overflow-check settings. `proofs/AXIOMS.txt` records 2,512 `#print axioms` entries across both crates, both overflow-check settings and 1,423 refinement equalities (966 in `solmath-fields` and 457 in `solmath-hash`). Every entry depends only on Lean's three standard axioms (`propext`, `Classical.choice` and `Quot.sound`). Under both overflow-check settings, the published crate passes 68 doctests, while 70 integration tests (plus 1 ignored accumulator-capacity stress test) run in the repository and in CI to keep the download small. In the repository, `scripts/feature-matrix.sh` passes check and release doctests across all 7 feature combinations, alongside five debug `from_canonical` contract tests and six comparator differential suites in the benchmark runner. The published crate packages 20 files. Added Plonky3 0.8.0 fixed-array `dot_product::<1000>` benchmarks on BabyBear (6,964 / 23,860 CU) and KoalaBear (6,922 / 23,884 CU) against 4,905 CU in `solmath-fields`. Across 517 sBPF v3 benchmark rows per overflow setting in Mollusk 0.17.1 (platform-tools v1.57) and 142 operations shared with external libraries by `solmath-fields` and `solmath-hash`, the two crates are ahead on 129, level on 9 and behind on 4 with overflow checks off (127 / 8 / 7 packed only), and ahead on 132, level on 10 and behind on 0 with overflow checks on (130 / 9 / 3 packed only), counting the wide forms.

## 0.1.0 - 2027-01-01

- Added `crates/solmath-fields`, a Plonky3-compatible small-field arithmetic and
  Poseidon2 crate tuned for Solana so programs can verify zero-knowledge proofs
  on-chain. The crate provides `no_std`, zero-dependency,
  `#![forbid(unsafe_code)]`, allocation-free prime fields, extension fields, and
  Poseidon2 for Solana sBPF (`M31` with `Qm31`, `Quintic`, `Decic`, and width-24
  Poseidon2; `BabyBear` with `BabyBearExt4` and width-16/24 Poseidon2;
  `KoalaBear` with `KoalaBearExt4` and width-16/24 Poseidon2), matching Plonky3
  0.8.0 parameters and differential tests (100,000 inputs per field and
  20,000 states per Poseidon2 width, comprising all-zero, all-`P - 1` and 19,998
  pseudo-random states, also verified against Plonky3 0.9.0-rc.2).
- Included allocation-free slice and batch routines across base and extension
  fields (`M31::{double, dot_product, sum, eval_poly, batch_inv, batch_inv_in_place}`,
  `Qm31::{square, try_inv}`, `BabyBear::{dot_product, eval_poly, batch_inv}`,
  `BabyBearExt4::{dot_base, dot_product, eval_poly, batch_inv}`,
  `KoalaBear::{dot_product, eval_poly, batch_inv}`,
  `KoalaBearExt4::{dot_base, dot_product, eval_poly, batch_inv}`, streaming
  `quintic` / `decic` dot accumulators, and `quintic` delayed-reduction and
  Frobenius helpers).
- Tuned arithmetic around sBPF's 1-CU `mod64` instruction to 2.88 CU
  base-field multiplication, 3.12 CU addition, 3.88 CU subtraction, and 88.6 to
  89.6 CU 37-multiplication fixed-chain inversion across `M31`, `BabyBear`, and
  `KoalaBear`; 170 to 190 CU quartic extension inversion; 4,905 CU per
  1,000-term `dot_product`, 4,787 to 4,788 CU per 1,000-term `eval_poly`, 2,281
  CU per 1,000-term `M31::sum`, and 1,073 to 1,395 CU per 64-element base-field
  `batch_inv`; 4,624 to 8,575 CU Poseidon2 permutations across all five
  instances; and a 288-byte maximum stack frame.
- Added Charon and Aeneas Lean 4 proofs (`proofs/lean/`, `proofs/translate.sh`,
  `proofs/check.sh`) for all 176 public functions (986 theorems and lemmas
  across 14 Lean proof files), enforced by `proofs/coverage.tsv` (189 theorem
  references) and `proofs/coverage.sh` with 201 `#print axioms` checks recorded
  in `proofs/AXIOMS.txt` (`propext`, `Classical.choice`, and `Quot.sound` only;
  no `sorry`, custom axioms, `native_decide`, or `admit`).
- Added an sBPF v3 Mollusk 0.17.1 benchmark harness (`bench/run.sh`,
  `bench/RESULTS.md`, `bench/results.json`) for compute units, ELF sizes,
  instruction profiles, and stack frames against Plonky3 0.8.0, Starkraft
  `stark-field` (`447769e3`), `sbpf-stark-preview` (`8a8839bb`), `risc0-core`
  3.0.2, and the vendored Aspis Pool width-24 baseline under both
  `overflow-checks` settings.
