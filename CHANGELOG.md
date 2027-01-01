# Changelog

## solmath-fields 0.2.0 - 2027-01-01

`solmath-fields` 0.2.0 adds the 64-bit Goldilocks field with quadratic and quintic extensions and three Poseidon2 widths, degree-5 and degree-10 extensions on BabyBear and KoalaBear, wide 64-bit arithmetic helpers, fixed-depth `merkle` modules across all eight Poseidon2 layouts, unified batch inversion across all 12 field and extension types, and machine-checked Lean 4 theorems for all 477 public functions.

### Breaking changes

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

- Added the `goldilocks` feature (enabled by default) for the 64-bit Goldilocks prime field (`p = 2^64 - 2^32 + 1`), with quadratic (`X^2 - 7`) and quintic extensions. The quintic extension `GoldilocksExt5` (`X^5 - 3`) accompanies `GoldilocksExt2`, and width-8, width-12 and width-16 Poseidon2 permutations match Plonky3 0.8.0 alongside this crate's own compression, sponge and Merkle helpers. On sBPF v3, Goldilocks multiplication measures 35.87 CU, squaring measures 24.09 CU, and the width-8, width-12 and width-16 Poseidon2 permutations measure 15,838, 22,676.75 and 29,046.62 CU.
- Added Euclidean variable-time inverses (`try_inv_vartime` and `batch_inv_vartime`) for public data on all three Goldilocks types, while the fixed-chain inverses (`try_inv`, with no data-dependent branches apart from the zero test) remain for secret data. Base-field variable-time inversion measures 245 CU (489.25 CU in degree 2 and 2,911.12 CU in degree 5) against Plonky3 0.8.0's variable-time `try_inverse` at 1,632.12 / 3,017.62 CU (1,957.25 / 3,373.75 CU in degree 2 and 7,024.50 / 8,525.00 CU in degree 5), while fixed-chain Goldilocks inversion measures 1,878.75 CU (2,041.25 CU in degree 2 and 4,553.62 CU in degree 5).
- Added BabyBear extensions `BabyBearExt5` and `BabyBearExt10`, built over `X^5 - 2` and quadratic non-residue 11. Added KoalaBear extensions `KoalaBearExt5` and `KoalaBearExt10`, built over `X^5 + X^2 - 1` and quadratic non-residue 3, with delayed-reduction helpers, prepared multipliers, streaming dot accumulators, slice inner products, polynomial evaluation, Frobenius maps, Itoh-Tsujii inversion, byte codecs and samplers across all four types. `quintic::m31_dot` now truncates to `min(x.len(), w.len())` to match `baby_bear::quintic::base_dot` and `koala_bear::quintic::base_dot`, and the `DenseDot`, `DenseDotGF` and `ScalarDot` accumulators document their exact `push` capacity bounds.
- Added wide 64-bit base-field helpers (`add_wide`, `sub_wide` and `mul_wide`) on Mersenne-31, BabyBear and KoalaBear, measuring 2.62 CU for wide multiplication on all three fields. Added 64-bit-lane quartic extension types `BabyBearExt4Wide` and `KoalaBearExt4Wide`, measuring 14.12 CU for addition, 13.00 CU for subtraction, 67.50 CU for multiplication with overflow checks off, 37.75 CU for squaring and 8.62 CU for base-field scaling. Simplified `M31::neg` via bitwise XOR with the prime, measuring 6.62 CU (2.00 CU net of benchmark `black_box` overhead) and 18.62 / 18.88 CU for `qm31.neg` while preserving canonical outputs.
- Unified batch inversion across all 12 field and extension types with in-place `batch_inv` (leaving `vals` unchanged on a zero entry or `scratch.len() < vals.len()`) and out-of-place `batch_inv_into` (leaving `xs` unchanged on a zero entry or `out.len() != xs.len()`). `BabyBear` and `KoalaBear` batch inversion now run four-wide unrolled prefix and back-substitution loops, measuring 1,072 CU in place and 1,078 CU out of place for 64 elements alongside `M31` at 1,073 and 1,079 CU. `BabyBearExt5` and `BabyBearExt10` batch inversion compute element adjoints and base-field norms and run Montgomery's trick on the base-field norms (20,930 / 20,248 CU for 64 elements in degree 5 and 49,210 / 49,455 CU in degree 10), with an 800-byte stack frame in `bb5_batch_inv_into` as the largest measured frame across 341 symbols. On 64 elements with overflow checks off, the remaining types measure 7,352 / 7,409 CU (`BabyBearExt4`), 7,289 / 7,345 CU (`KoalaBearExt4`) and 30,217 / 28,028 CU (`KoalaBearExt5`), plus 62,917 / 59,577 CU in KoalaBear degree 10 and 10,373 / 9,816, 19,556 / 19,489 and 187,162 / 184,745 CU across the three Goldilocks types.
- Added fixed-depth `merkle` submodules (`leaf`, `node` and fixed-depth path verification) alongside all eight Poseidon2 permutations, measuring 93,192 CU on BabyBear width 16, 97,172 CU on KoalaBear width 16, 154,459 CU on KoalaBear width 24, 165,339 CU on BabyBear width 24, 172,541 CU on Mersenne-31 width 24, and 317,067, 454,407 and 581,785 CU on Goldilocks widths 8, 12 and 16 for depth-20 verification. The five layouts with a dedicated domain lane export `LEAF_DOMAIN` (1) and `NODE_DOMAIN` (2), while `verify_path` enforces exact path depth and index bounds on every layout. Documented this crate's capacity-tagged sponge layout on `hash` and `merkle::leaf`, the Plonky3 0.8.0 `TruncatedPermutation` relation on `compress` across all eight widths, and the `hash`/`compress` domain overlap (for inputs of any length on BabyBear width 16, KoalaBear width 16 and Goldilocks width 8, and for single-block inputs at domain zero on the five wider layouts) with regression tests in `tests/domain_separation.rs`, and corrected stale base-field negation and extension module doc comments.
- Proved all 477 public functions in Lean 4.36.0-rc2 against the Charon and Aeneas translation across 21 Lean proof files, checked by `proofs/coverage.tsv`, `proofs/coverage.sh` and the `#print axioms` reports in `proofs/AXIOMS.txt`. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, and each permutation is proved equal to a Lean definition of Poseidon2 with this crate's round constants; agreement with Plonky3 0.8.0 is tested on 20,000 random states per width, and `compress` is tested against Plonky3 0.8.0's `TruncatedPermutation` across all eight widths. The proofs describe the build with overflow checks off. Both settings pass the full integration and doctest suite, alongside six comparator differential tests in the benchmark runner. Across 515 sBPF v3 benchmark rows per overflow setting in Mollusk 0.17.1 (platform-tools v1.57) and 141 operations shared with external libraries, `solmath-fields` is ahead on 131, level on 10 and behind on 0 with overflow checks on (129 / 9 / 3 packed only), and ahead on 128, level on 10 and behind on 3 with overflow checks off (126 / 9 / 6 packed only), counting the wide forms.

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
