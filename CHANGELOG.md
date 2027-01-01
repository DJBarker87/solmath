# Changelog

## Unreleased (0.2.0)

### Breaking API changes (migration)

| 0.1.0 name | 0.2.0 name | Notes |
|:--|:--|:--|
| `M31::batch_inv(xs, out)` | `M31::batch_inv_into(xs, out)` | Out-of-place batch inversion; body unchanged |
| `M31::batch_inv_in_place(vals, scratch)` | `M31::batch_inv(vals, scratch)` | In-place batch inversion; matches all other field and extension types |

### Additions and changes

- Unified batch inversion across all 12 field and extension types (`M31`, `BabyBear`, `BabyBearExt4`, `BabyBearExt5`, `BabyBearExt10`, `KoalaBear`, `KoalaBearExt4`, `KoalaBearExt5`, `KoalaBearExt10`, `Goldilocks`, `GoldilocksExt2`, `GoldilocksExt5`): every type exposes `batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool` (in-place) and `batch_inv_into(xs: &[Self], out: &mut [Self]) -> bool` (out-of-place, using `out` as scratch). Measured 64-element `batch_inv` / `batch_inv_into` CU (`overflow-checks` off): `M31` 1,073 / 1,079, `BabyBear` 1,072 / 1,078, `BabyBearExt4` 7,352 / 7,409, `BabyBearExt5` 20,930 / 20,248, `BabyBearExt10` 49,210 / 49,455, `KoalaBear` 1,072 / 1,078, `KoalaBearExt4` 7,289 / 7,345, `KoalaBearExt5` 30,217 / 28,028, `KoalaBearExt10` 62,917 / 59,577, `Goldilocks` 10,373 / 9,816, `GoldilocksExt2` 19,556 / 19,489, `GoldilocksExt5` 187,162 / 184,745.
- `BabyBear` and `KoalaBear` batch inversion use four-wide unrolled prefix and back-substitution loops (64 elements: 1,394 to 1,072 CU in place, 1,644 to 1,078 CU out of place). `BabyBearExt5` and `BabyBearExt10` batch inversion compute element adjoints and base-field norms and run Montgomery's trick on the base-field norms with one base-field inversion (64 elements: `BabyBearExt5` 27,103 to 20,930 CU in place and 24,722 to 20,248 CU out of place; `BabyBearExt10` 57,246 to 49,210 CU and 55,058 to 49,455 CU). `BabyBearExt5::batch_inv_into` processes 64 elements per base-field inversion with an 800-byte stack frame, which is now the largest measured stack frame across 341 probes.
- Added fixed-depth `merkle` modules next to all 8 Poseidon2 permutations (`poseidon2::merkle`, `baby_bear::poseidon2::{w16,w24}::merkle`, `koala_bear::poseidon2::{w16,w24}::merkle`, `goldilocks::poseidon2::{w8,w12,w16}::merkle`), each exposing `leaf`, `node`, `root_from_path`, and `verify_path` (returning `false` unless `path.len() == depth`, `index < 2^depth`, and the computed root matches `root`). The five layouts with a domain lane (`m31 w24`, `baby_bear w24`, `koala_bear w24`, `goldilocks w12`, `goldilocks w16`) export `LEAF_DOMAIN = 1` and `NODE_DOMAIN = 2`; `baby_bear w16`, `koala_bear w16`, and `goldilocks w8` keep Plonky3's exact `compress` and enforce separation via the documented fixed-depth rule. Depth-20 `verify_path` CU (off / on): `M31` w24 172,541, `BabyBear` w16 93,192, `BabyBear` w24 165,339, `KoalaBear` w16 97,172, `KoalaBear` w24 154,459, `Goldilocks` w8 317,067, `Goldilocks` w12 454,407, `Goldilocks` w16 581,785.
- Added wide `u64` base-field operations (`add_wide`, `sub_wide`, `mul_wide`) on `M31`, `BabyBear`, and `KoalaBear` (`mul_wide` 2.62 / 2.62 CU on all three fields), plus `[u64; 4]` quartic extension types `BabyBearExt4Wide` and `KoalaBearExt4Wide` (`add` 14.12, `sub` 13.00, `mul` 67.50 / 68.50 BabyBear and 67.50 / 68.00 KoalaBear, `square` 37.75, `mul_base` 8.62).
- Simplified `M31::neg` to `M31::reduce((self.0 as u64) ^ P64)`, reducing `m31.neg` from 7.62 to 6.62 CU (net 2.00) and `qm31.neg` from 22.62 / 23.12 to 18.62 / 18.88 CU in both overflow-check settings while keeping canonical `[0, P)` outputs.
- Added degree-5 and degree-10 extension field modules for BabyBear and KoalaBear (`baby_bear::{quintic,decic}` over `X^5 - 2` and `Y^2 - 11`; `koala_bear::{quintic,decic}` over `X^5 + X^2 - 1` and `Y^2 - 3`), re-exported as `BabyBearExt5`, `BabyBearExt10`, `KoalaBearExt5`, and `KoalaBearExt10`, with parity to `quintic` and `decic` including delayed-reduction helpers, `Prepared`, `DenseDot`, `ScalarDot`, `DenseDotGF`, `dot_base`, `dot_f`, `dot_product`, `batch_inv`, `batch_inv_into`, `eval_poly`, Frobenius maps, fixed-chain Itoh–Tsujii inversion, byte codecs, and samplers.
- Added Goldilocks (`goldilocks` feature, enabled by default): `Goldilocks` (`p = 2^64 - 2^32 + 1`), `GoldilocksExt2` (`X^2 - 7`), `GoldilocksExt5` (`X^5 - 3`), and `goldilocks::poseidon2::{w8,w12,w16}` (with `permute`, `compress`, `hash`, and `merkle`), matching Plonky3 0.8.0.
- Documented Poseidon2 Merkle-tree domain separation across all layouts (including regression tests in `tests/domain_separation.rs` for BabyBear/KoalaBear width-16 and M31 width-24 domain-0 overlaps), fixed `BabyBear::neg` and `KoalaBear::neg` doc comments, and updated `src/lib.rs` comments on `quintic` and `decic`.
- Added `try_inv_vartime` and `batch_inv_vartime` for public inputs in Goldilocks and its two extensions. The fixed addition chain remains the default. Goldilocks multiplication measured 35.87 CU, squaring 24.09 CU, fixed-chain inversion 1,878.75 CU (`gl2.inv` 2,041.25 CU, `gl5.inv` 4,553.62 CU), and Euclidean variable-time inversion 245.00 CU (`gl2.inv_vartime` 489.25 CU, `gl5.inv_vartime` 2,911.12 CU) alongside Plonky3 0.8.0's variable-time `try_inverse` at 1,632.12 / 3,017.62 CU (`gl`), 1,957.25 / 3,373.75 CU (`gl2`) and 7,024.50 / 8,525.00 CU (`gl5`).
- Measured Goldilocks Poseidon2 permutations at 15,838, 22,676.75 and 29,046.62 CU for widths 8, 12 and 16 respectively.
- Ran 52 integration tests and 54 doctests in both release overflow settings, including 20,000 Plonky3 0.8.0 permutation comparisons per Goldilocks width. Six benchmark comparator tests passed.
- Recorded 515 benchmark rows per overflow setting. Across 141 shared operations the counts ahead / tied / behind were 126 / 9 / 6 packed off, 129 / 9 / 3 packed on, 128 / 10 / 3 including wide off, and 131 / 10 / 0 including wide on.
- Checked 489 Lean theorem references covering 465 public functions (2,002 theorems and lemmas across 21 Lean proof files; 536 `#print axioms` entries in `proofs/AXIOMS.txt`). The axiom audit requires an entry for every referenced theorem and permits only `propext`, `Classical.choice` and `Quot.sound`.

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
