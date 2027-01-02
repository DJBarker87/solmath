# Changelog

## solmath-hash 0.1.0 - 2027-01-01

`solmath-hash` 0.1.0 is the initial release of the Poseidon2 hashing crate split out from `solmath-fields`. It provides eight Poseidon2 permutations matching Plonky3 0.8.0 across Mersenne-31, BabyBear, KoalaBear and Goldilocks alongside two-to-one compression, capacity-tagged sponge hashing and fixed-depth Merkle path helpers. The crate depends only on `solmath-fields` 0.2.0 (`#![no_std]`, `#![forbid(unsafe_code)]`, no heap allocation) and ships machine-checked Lean 4 theorems for all 56 public functions across both overflow-check settings.

- Split Poseidon2 permutations, compression, sponge hashing and Merkle path helpers out of `solmath-fields` into `solmath_hash::poseidon2`. All kernels import 64-bit lane constants and Goldilocks reduction helpers from `solmath-fields`'s public `lanes` submodules and `Goldilocks::from_canonical`, with zero duplicated constants or field kernels.
- Included Mersenne-31 width 24 (8,575 CU), BabyBear widths 16 and 24 (4,624 and 8,224 CU), KoalaBear widths 16 and 24 (4,823 and 7,680 CU), and Goldilocks widths 8, 12 and 16 (15,838, 22,676.75 and 29,046.62 CU) on sBPF v3.
- Added fixed-depth `merkle` submodules exposing leaf, node, root computation and `verify_path` across all eight Poseidon2 layouts, measuring 93,192 CU on BabyBear width 16, 97,172 CU on KoalaBear width 16, 154,459 CU on KoalaBear width 24, 165,339 CU on BabyBear width 24, 172,541 CU on Mersenne-31 width 24, and 317,067, 454,407 and 581,785 CU on Goldilocks widths 8, 12 and 16 for depth-20 verification. The five layouts with a dedicated domain lane export `LEAF_DOMAIN` (1) and `NODE_DOMAIN` (2), while `verify_path` enforces exact path depth and index bounds on every layout. Documented this crate's capacity-tagged sponge layout on `hash` (placing the domain tag in lane `RATE` and reduced input length in `RATE + 1`). Documented the Plonky3 0.8.0 `TruncatedPermutation` relation on `compress` across all eight widths and the sponge-and-compression domain overlap (for inputs of any length on BabyBear width 16, KoalaBear width 16 and Goldilocks width 8, and for single-block inputs at domain zero on the five wider layouts) with regression tests in `tests/domain_separation.rs`.
- Translated the crate transparently with its field dependency (`--include solmath_fields`, zero opaque externals, 46 `DepBridge.lean` equalities) under Charon and Aeneas (`nightly-2026.11.10-0d21a9e`) both with overflow checks off and with overflow checks on. Lean 4.36.0-rc2 proves the same specification theorem for all 56 public functions in both settings using only Lean's three standard axioms (`propext`, `Classical.choice` and `Quot.sound`). Across all eight widths, Lean proves `permute` equal to its Lean Poseidon2 specification, reading round constants from the translated crate on all eight widths, with explicit field-element internal diagonals on Mersenne-31 and Goldilocks and the translated `DIAG` array on BabyBear and KoalaBear. Lean also proves `compress`, `hash` and the `merkle` helpers against that specification. Both overflow-check settings pass 32 integration tests (checking 20,000 states per width, comprising all-zero, all-`P - 1` and 19,998 PRNG states, and `TruncatedPermutation` compression across all eight widths against Plonky3 0.8.0) and 4 doctests across all 7 feature combinations under `scripts/feature-matrix.sh`.

## solmath-fields 0.2.0 - 2027-01-01

`solmath-fields` 0.2.0 moves Poseidon2 hashing into the new `solmath-hash` 0.1.0 crate and adds the 64-bit Goldilocks prime field with quadratic and quintic extensions, degree-5 and degree-10 extensions on BabyBear and KoalaBear, wide 64-bit arithmetic helpers, and unified batch inversion across the 12 field and extension types supporting batch inversion. The release also exposes public `lanes` submodules and `from_canonical` constructors across all four prime fields, with machine-checked Lean 4 theorems for all 435 public functions across both overflow-check settings.

### Breaking changes

#### Poseidon2 moved to the new `solmath-hash` crate

The `poseidon2` Cargo feature and all Poseidon2, sponge and Merkle modules moved to `solmath-hash` 0.1.0 so programs that need only field arithmetic compile no Poseidon2 round constants.

| Old path (`solmath-fields`) | New path (`solmath-hash` 0.1.0) |
|:--|:--|
| `solmath_fields::poseidon2::*` | `solmath_hash::poseidon2::m31::*` |
| `solmath_fields::baby_bear::poseidon2::*` | `solmath_hash::poseidon2::baby_bear::*` |
| `solmath_fields::koala_bear::poseidon2::*` | `solmath_hash::poseidon2::koala_bear::*` |
| `solmath_fields::goldilocks::poseidon2::*` | `solmath_hash::poseidon2::goldilocks::*` |

`M31` batch inversion now uses the same function names and argument order as the other 11 field and extension types supporting batch inversion. The limb and coordinate fields of the degree-5 and degree-10 extension and helper types are now crate-private with checked constructors and accessors, and `pack_base4` now takes a four-element array `&[Quintic; 4]`. A struct literal built through the old public fields could hold limbs outside the field's canonical range, coordinates off the circle `x^2 + y^2 = 1`, or a `Prepared` multiplier out of step with the precomputed tables.

| 0.1.0 item or field | 0.2.0 replacement | Notes |
|:--|:--|:--|
| `M31::batch_inv(xs, out)` | `M31::batch_inv_into(xs, out)` | Out-of-place batch inversion; body unchanged |
| `M31::batch_inv_in_place(vals, scratch)` | `M31::batch_inv(vals, scratch)` | In-place batch inversion; matches all other field and extension types |
| `Quintic([u32; 5])` (`quintic::Quintic`, `BabyBearExt5`, `KoalaBearExt5`) | `from_limbs([u32; 5]) -> Option<Self>`, `to_limbs(self) -> [u32; 5]` | `from_limbs` rejects limbs `>= P` |
| `Decic { lo, hi }` (`decic::Decic`, `BabyBearExt10`, `KoalaBearExt10`) | `new(lo, hi)`, `lo(self)`, `hi(self)` | Coordinates remain canonical `Quintic` values |
| `Prepared { value, .. }` (`quintic`, `baby_bear::quintic`, `koala_bear::quintic`) | `Prepared::new(value)`, `value(&self)` | Keeps precomputed multiples paired with `value` |
| `QuinticCirclePoint { x, y }` (`quintic::QuinticCirclePoint`) | `QuinticCirclePoint::new(x, y) -> Option<Self>`, `x(self)`, `y(self)` | Rejects points with `x^2 + y^2 != 1`; `default()` is `(ONE, ZERO)` |
| `pack_base4(&[Quintic])` (`quintic`, `baby_bear::quintic`, `koala_bear::quintic`) | `pack_base4(&[Quintic; 4])` | Compile-time length check; injective on base-field inputs |

### Additions and changes

- Added the `goldilocks` feature (enabled by default) for the 64-bit Goldilocks prime field (`p = 2^64 - 2^32 + 1`) matching Plonky3 0.8.0. The module includes the quadratic extension `GoldilocksExt2` (`X^2 - 7`) alongside the quintic extension `GoldilocksExt5` over non-residue 3. On sBPF v3, Goldilocks multiplication measures 35.87 CU and squaring measures 24.09 CU.
- Added Euclidean variable-time inverses (`try_inv_vartime` and `batch_inv_vartime`) for public inputs on all three Goldilocks types alongside the fixed-chain inverses (`try_inv`). On Goldilocks, the fixed-chain inverses execute a zero test and data-dependent modular corrections, and the crate makes no constant-time guarantee. Base-field variable-time inversion measures 245 CU (489.25 CU in degree 2 and 2,911.12 CU in degree 5) against Plonky3 0.8.0's variable-time `try_inverse` at 1,632.12 / 3,017.62 CU (1,957.25 / 3,373.75 CU in degree 2 and 7,024.50 / 8,525.00 CU in degree 5), while fixed-chain Goldilocks inversion measures 1,878.75 CU (2,041.25 CU in degree 2 and 4,553.62 CU in degree 5).
- Added public `lanes` submodules across all four prime fields. Made `m31` a public module while keeping `M31` and `P` re-exported at the crate root. On the 31-bit fields, each `lanes` submodule exports `P` and `P64`. On Goldilocks, `goldilocks::lanes` exports `P`, `EPS` and ten raw and lazy 64-bit lane operations. Added safe zero-cost release constructors `from_canonical` across all four prime-field types (`debug_assert!(x < P)` in debug builds).
- Added BabyBear extensions `BabyBearExt5` and `BabyBearExt10`, built over `X^5 - 2` and quadratic non-residue 11. Added KoalaBear extensions `KoalaBearExt5` and `KoalaBearExt10`, built over `X^5 + X^2 - 1` and quadratic non-residue 3, with delayed-reduction helpers, prepared multipliers, streaming dot accumulators, slice inner products, polynomial evaluation, Frobenius maps, Itoh-Tsujii inversion, byte codecs and samplers across all four types. `quintic::m31_dot` now truncates to the shorter input length to match `baby_bear::quintic::base_dot` and `koala_bear::quintic::base_dot`. The `DenseDot`, `DenseDotGF` and `ScalarDot` accumulators document their exact push capacity bounds.
- Added wide 64-bit base-field helpers (`add_wide`, `sub_wide` and `mul_wide`) on Mersenne-31, BabyBear and KoalaBear, measuring 2.62 CU for wide multiplication on all three fields. Added 64-bit-lane quartic extension types `BabyBearExt4Wide` and `KoalaBearExt4Wide`, measuring 14.12 CU for addition, 13.00 CU for subtraction, 67.50 CU for multiplication with overflow checks off, 37.75 CU for squaring and 8.62 CU for base-field scaling. Simplified `M31::neg` via bitwise XOR with the prime, measuring 6.62 CU (2.00 CU net of benchmark `black_box` overhead) and 18.62 CU for `qm31.neg` while preserving canonical outputs.
- Unified batch inversion across the 12 field and extension types supporting batch inversion with in-place `batch_inv` and out-of-place `batch_inv_into`, and corrected stale base-field negation and extension module doc comments. On a zero entry or a short scratch slice, `batch_inv` returns `false` with `vals` unchanged and the scratch slice unspecified; on a zero entry or mismatched slice lengths, out-of-place inversion returns false with the input slice unchanged and the output slice unspecified. `BabyBear` and `KoalaBear` batch inversion now run four-wide unrolled prefix and back-substitution loops, measuring 1,072 CU in place and 1,078 CU out of place for 64 elements alongside `M31` at 1,073 and 1,079 CU. `BabyBearExt5` and `BabyBearExt10` batch inversion compute element adjoints and base-field norms and run Montgomery's trick on the base-field norms (20,930 CU in place and 20,248 CU out of place for 64 elements in degree 5, and 49,210 and 49,455 CU in degree 10), with an 800-byte stack frame in `bb5_batch_inv_into` as the largest measured frame across 341 symbols. On 64 elements with overflow checks off, in-place and out-of-place batch inversion measure 7,352 and 7,409 CU on `BabyBearExt4`, 7,289 and 7,345 CU on `KoalaBearExt4`, and 30,217 and 28,028 CU on `KoalaBearExt5`, alongside 62,917 and 59,577 CU in KoalaBear degree 10 and 10,373 and 9,816, 19,556 and 19,489, and 187,162 and 184,745 CU across the three Goldilocks types.
- Translated the release build with Charon and Aeneas (`nightly-2026.11.10-0d21a9e`) both with overflow checks off and with overflow checks on, and proved the same specification theorem in Lean 4.36.0-rc2 for all 435 public functions in `solmath-fields` (459 theorem references per setting; `proofs/CHECKS-ON.md`). Across both crates, `proofs/check.sh` verifies 491 public functions and 515 checked theorems across 46 Lean modules. Eight of the 11 extension fields have a Lean polynomial irreducibility theorem, while for the three quartic extensions (`Qm31`, `BabyBearExt4` and `KoalaBearExt4`) Lean proves that every nonzero canonical element has a canonical multiplicative inverse. Checked every theorem reference in `proofs/coverage.tsv` with `proofs/coverage.sh` across both overflow-check settings. `proofs/AXIOMS.txt` records 2,512 `#print axioms` entries across both crates, both overflow-check settings and 1,422 generated refinement equalities (plus `CheckedQm31`). Every entry depends only on Lean's three standard axioms (`propext`, `Classical.choice` and `Quot.sound`). Both overflow-check settings pass 70 integration tests (plus 1 ignored accumulator-capacity stress test) and 68 doctests across all 7 feature combinations under `scripts/feature-matrix.sh`, alongside five debug `from_canonical` contract tests and six comparator differential suites in the benchmark runner. The published crate packages 24 files (744.8 KiB uncompressed, 129.9 KiB compressed `.crate`). Added Plonky3 0.8.0 fixed-array `dot_product::<1000>` benchmarks on BabyBear (6,964 / 23,860 CU) and KoalaBear (6,922 / 23,884 CU) against 4,905 CU in `solmath-fields`. Across 517 sBPF v3 benchmark rows per overflow setting in Mollusk 0.17.1 (platform-tools v1.57) and 142 operations shared with external libraries by `solmath-fields` and `solmath-hash`, the two crates are ahead on 129, level on 9 and behind on 4 with overflow checks off (127 / 8 / 7 packed only), and ahead on 132, level on 10 and behind on 0 with overflow checks on (130 / 9 / 3 packed only), counting the wide forms.

## solmath-fields 0.1.0 - 2027-01-01

- Added `crates/solmath-fields`, a Plonky3-compatible small-field arithmetic and
  Poseidon2 crate tuned for Solana so programs can verify zero-knowledge proofs
  on-chain. The crate provides `no_std`, zero-dependency,
  `#![forbid(unsafe_code)]`, allocation-free prime fields, extension fields, and
  Poseidon2 for Solana sBPF (`M31` with `Qm31`, `Quintic`, `Decic`, and width-24
  Poseidon2; `BabyBear` with `BabyBearExt4` and width-16/24 Poseidon2;
  `KoalaBear` with `KoalaBearExt4` and width-16/24 Poseidon2), matching Plonky3
  0.8.0 parameters and differential tests (100,000 random inputs per field,
  20,000 random states per Poseidon2 width, also verified against Plonky3
  0.9.0-rc.2).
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

## 0.2.0 - 2026-07-14

- Made the feature graph an explicit release contract. The default surface is
  now core arithmetic plus `transcendental`; complex arithmetic and every
  pricing model are opt-in, while `full` includes stable runtime capabilities
  but deliberately excludes offline `table-gen` and experimental `pade-iv`.
  Removed the inert root `idl-build` flag. These feature/API changes are
  intentionally released as `0.2.0`, rather than a semver-invalid `0.1.6`.
- Kept generated validation reports in the tagged repository instead of the
  crates.io source archive. The published crate contains the implementation,
  user documentation, examples, and measured summaries without spending its
  package-size budget on machine-readable release evidence.
- Expanded bit-precise formal verification from 2 to 13 Kani harnesses and from
  90 to 545 successful checks. In addition to complete-domain ULP rounding and
  double-word invariants, production-linked proofs now cover exact U256 product
  carry assembly, u64 quotient-digit fit, Knuth-D3's two-correction bound, and
  exact square-root Newton and bracket transitions. Fixed-step square-root
  results now use a one-square release certificate and restart through the
  exact monotonically convergent integer-Newton kernel if it rejects.

- Replaced the temporary fail-closed NIG stubs with a fully on-chain,
  domain-gated exponential-NIG call/put engine. It prices the OTM leg through a
  15/7 direct-density rule, derives the other leg by parity, uses a capped
  Chernoff tail certificate, and exposes signed rates/dividends plus a
  quote-local error allowance. A generated piecewise scaled-Bessel kernel cut
  the initial 31-node prototype from roughly 1.03M CU to a 381,385-CU deployed
  maximum. The final 100K/10K campaign has zero allowance/request violations
  and `$0.000565/$0.001397` per `$100` normalized maxima; independent 50-digit
  density and Lewis oracles agree to `1.8e-16` dollars. Isolated linked size is
  311,464 bytes, a 126,616-byte delta over the Anchor baseline. Repository-only
  generators and toolchain reports stay out of the published source archive,
  which remains below 259 KiB against a 260 KiB CI ceiling.

- Completed a release red-team pass: removed the unpublished Volterra
  compatibility feature/API/example, removed the BS1993/BS2002/CRR American
  feature, API, validation harnesses, and 96 KiB bivariate table, removed the
  public KBI profiling hook, reduced the old NIG implementations to temporary
  fail-closed stubs before the replacement above, and stopped deterministic Heston from pulling
  the complex/stochastic research engine into production builds. KBI is now
  the crate's only American-option implementation. Rebuilding the full-feature
  SBF composite reduced it from 1,040,392 to 1,012,056 bytes; at that
  intermediate fail-closed point the isolated KBI artifact was 291,544 bytes. A
  clean package rebuild was roughly 33 KiB smaller.
- Fixed the published-source test boundary by moving the generated SABR corpus
  to a repository-only integration test. The unpacked crate now passes its own
  all-feature test suite without shipping the large generated corpus.
- Bumped the release candidate from the already-published `0.1.5` to `0.2.0`,
  added docs.rs metadata, and tightened the CI package/feature checks.

- Removed the experimental `american-rom` runtime, feature, generated payload,
  example, and benchmark instructions. KBI is now the sole reduced-cost
  accuracy-first American integration path. The published package excludes
  repository-only validation corpora and is guarded by a 260 KiB CI ceiling.

- Added `american-kbi`, an accuracy-first, fully on-chain American call/put
  pricer using nonlinear smooth-pasting boundary reconstruction and Kim's
  early-exercise-premium integration. A singularity-cancelling six-node
  Gaussian history rule and nine positive QdFp-regularized cubature weights
  retain all six-input-dependent work in-program. Against QuantLib 1.41 QdFp,
  unseen maxima are $0.002502/$0.002698 per $100 strike for calls/puts. A full,
  unsampled 100K production plus 10K adversarial campaign accepted every
  in-domain quote and measured production maxima of $0.002744/$0.003264.
  Deployed full-instruction maxima are 390,628/390,786 CU, with a 108,512-byte
  isolated linked delta.

- Added constant-time continuous arithmetic-Asian / TWAP option pricing with
  future-starting windows and partially fixed averages. The implementation
  evaluates the first two GBM average moments at HP precision, uses a
  cancellation-safe short-window series, exposes exact discounted put-call
  parity, and labels the final lognormal moment match as an approximation.
  Added `TwapInputs`, exactly 100,000 stratified production and 10,000
  adversarial 60-digit mpmath vectors, 10,000 separately generated QuantLib
  1.41 vectors, examples, documentation, and an Anchor/SBF composite path. The
  full corpus exposed catastrophic cancellation at raw carry seams; a stable
  second-order small-carry expansion fixed it. Production then exposed a gap in
  the adversarial design: near-ATM, heavily fixed contracts with very little
  residual variance. That regime is now retained explicitly. All 110K compiled
  accuracy calls succeed, with production/adversarial price maxima of
  22,580/19,587,949 raw.
  Reusing the certified SCALE log/CDF kernels reduced deployed compute: the 2K
  practical sweep measured 137,997 average / 180,029 P99 / 182,458 max math
  CU, while the 10K adversarial sweep maxed at 185,590 math / 186,610 complete-
  instruction CU, both below 200K.

- Replaced the standard `ln_fixed_i` 16-anchor/Remez path with the shared
  1,024-segment Q42 midpoint kernel. The full 100K production and 10K
  full-width adversarial corpora now measure 2 ULP max, 1 ULP P99, and zero
  median error. Narrowing the exact LUT index from `u128` to `u64` removed a
  wide-division helper. The final exp-linked composite measured 705 average /
  808 maximum CU; the earlier isolated ln harness measured 712 / 813.
- Refit `norm_cdf_poly` as ten half-sigma guarded body polynomials and four
  direct tail polynomials with a balanced dispatch tree. Standalone CDF now
  performs no exponential or division, has no answer lookup table, measures
  2 ULP max on both 100K/10K corpora, and measured 960 average / 993 maximum
  CU on the final deployed composite artifact.
- Replaced `exp_fixed_i`'s division-heavy full-ln(2) rational with a
  calculation-first, division-free ln(2)/32 kernel: five Q22 minimax Horner
  products, a split-i64 Q63 residual, and 32 rounded Q62 fractional power-of-two
  reconstruction constants (304 bytes, no sampled-answer table). Direct SBF
  compute fell from 6,027 average / 6,365 max to 961 / 992 CU, while the
  isolated linked path became 21,272 bytes smaller. Production max/P99/median
  improved from 449,129,270 / 121,816,490 / 1 raw units to
  33,622 / 7,881 / 0; a regenerated 10K corpus brackets every new reduction
  seam and retains the amplified positive-tail worst zone, measuring
  15,727,361,334,177 max / 6,704,999,717,817 P99 / zero median raw error.
- Reran every retained exp-dependent reference campaign. PDF exactness rose
  from 23.778% to 42.560%; deterministic-Heston call/put maxima improved from
  245/486 to 200/372; BVN, Phi2, SABR, and fail-closed contracts held. A few
  composed power/BS maxima increased because the former exp error had
  accidentally cancelled upstream approximation error. Production IV accepts
  64 fewer rows due fixed-iteration verification-threshold sensitivity even
  though the new discount is correctly rounded on every investigated lost row;
  this is disclosed in the exp downstream report.
- Added reproducible, source-bound Arb/exact-integer release certificates for
  the new logarithm, exponential, and normal-CDF kernels. The logarithm
  certificate proves less than 2.925564 raw real error and at most 3 integer
  ULP for every valid `u128` input. The exponential certificate proves relative
  error below 1.55×10^-16, raw error below 41,159 over `|x| < 20`, and
  monotonicity across every raw input; its full `(-40,40)` raw bound is
  2.21×10^13 because absolute error scales with the result. The CDF certificate
  proves less than 2.393619 raw real error, at most 2 integer ULP, exact
  symmetry, and nondecreasing output for every `i128`.
  Its exact discrete analysis found two real one-ULP inversions missed by dense
  sweeps; Q23 body coefficients and a payload-free Q39 tail evaluation guard
  remove both while retaining the 936-byte coefficient/cutoff payload.
- Reran 2,719,550 downstream output checks across power, inverse CDF, fused
  CDF/PDF, standard Black-Scholes/Greeks, IV, and SABR ratio paths. Added an
  explicit near-one/large-exponent HP fallback after the improved log exposed
  a composition-sensitive power regression.
- Closed the remaining reference gaps with fresh 22,500-case BVN, 20,000-case
  Phi2 off-grid, 100,000-case full SABR, 200,704-case deterministic-Heston,
  100,000-case stochastic-Heston rejection, and public NIG rejection
  campaigns. GL20 BVN slightly improved; SABR price's maximum tail error moved
  from 879 to 1,130 raw units while P99 and median stayed at 126 and zero.
- Added a locked composite SBF harness and remeasured every `ln`/CDF-affected
  executable path in a 55,400-call, zero-harness-error deployed campaign,
  including power, inverse
  CDF, fused CDF/PDF, Black-Scholes and every Greek, IV, SABR, BVN, Heston,
  NIG rejection, and Phi2 lookup. Average CU fell 51.9% for standard BS price,
  36.8% for `bs_full`, 35.5% for IV, and 27.3% for guarded SABR price.

- Added `ln_1p_fixed` for signed, cancellation-safe `ln(1+x)`: a dedicated
  division-free Q42/table kernel measured at 2 raw-unit production maximum,
  zero median error, and 542 average / 811 production-maximum CU over the
  retained native and deployed-SBF campaigns.
- Replaced `expm1_fixed`'s degree-11 Taylor/general-exp paths with a
  division-free raw-Q22/Q43 midpoint kernel: ordinary-domain error improved
  from 11 to 3 raw units, while deployed SBF compute fell to 783 average /
  1,041 production maximum CU.
- Shared the rounded `k·ln(2)` reduction table between `ln_1p_fixed` and
  `expm1_fixed`, reducing their combined raw LUT payload from 29,800 to 27,944
  bytes. Added compile-time table caps and a locked SBF footprint harness that
  guards the linked binary deltas against regression.
- Fixed signed/unsigned half rounding, maximum-input square root, DoubleWord
  tie/overflow behavior, power exponent conversion, large-angle reduction,
  complex wide arithmetic, BS parity/bounds, IV preflight, and token/pool
  rounding/domain defects.
- Added persisted-breach barrier pricing and protocol-favouring weighted-pool
  execution inside a certified ratio/weight domain.
- Made positive-expiry stochastic Heston and NIG public pricing fail closed;
  added a cancellation-safe exact deterministic-Heston reduction.
- Added SABR executable-domain/arbitrage guards and near-singular BVN
  fail-closed behavior; replaced overshooting Phi2 cubic interpolation with
  monotone bilinear interpolation and disclosed its measured precision.
- Hardened reference scripts, dependencies, CI permissions/action pins,
  overflow-profile testing, and release guidance.
- Reran final native accuracy corpora and deployed-SBF CU distributions for
  every changed executable path; evidence is under `.superstack/`.

## 0.1.5 - 2026-04-24

- Added `VALIDATION.md` with release commands, package checks, reference asset
  policy, and production-readiness guidance.
- Documented the CI-ready release check sequence for MSRV library checking, full
  feature tests, examples, and package verification.
- Added `fp` and `fp_i` decimal parsing helpers for tests, examples, clients, and
  off-chain configuration.
- Added examples for options pricing, weighted pool swaps, safe token conversion,
  and an Anchor options-pricing template.
- Added `INTEGRATION.md` with copy-paste Solana instruction patterns for options
  quotes, weighted pool quotes, token conversion, compute budgets, and error
  handling.
- Removed all dev-dependencies by replacing `proptest`/`serde_json`-based tests
  with deterministic in-crate sweeps and compact edge-vector tests.
- Slimmed the crate package by excluding repository-only validation scripts and
  the large generated mul-div vector corpus from crates.io.

## 0.1.3 - 2026-04-24

- Published the bivariate normal CDF release to crates.io.
- Included required docs and generated reference-test assets in the package.
- Corrected README signatures for fallible APIs.
- Removed unsupported audit-history claims and stale architecture references.
