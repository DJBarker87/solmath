# solmath-fields

`solmath-fields` provides small-field arithmetic for Solana programs, compatible with [Plonky3](https://github.com/Plonky3/Plonky3)'s Mersenne-31, BabyBear, KoalaBear and Goldilocks prime and extension fields. On sBPF v3, base-field multiplication on the 31-bit fields costs 2.88 compute units against 12.8 to 13.9 in Plonky3 0.8.0. Every one of the 435 public functions is proved correct in Lean 4 against the compiled Rust, with overflow checks off and with overflow checks on. The crate compiles under `#![no_std]` and `#![forbid(unsafe_code)]` with zero runtime dependencies and no heap allocation, and [`solmath-hash`](https://github.com/DJBarker87/solmath/tree/main/crates/solmath-hash) implements Poseidon2 hashing over the same four fields.

| Operation | solmath-fields | Plonky3 0.8.0 | Starkraft | sbpf-stark-preview |
|:--|--:|--:|--:|--:|
| BabyBear mul | 2.88 | 13.9 | 2.88 | |
| BabyBear add | 3.12 | 6.36 | 5.88 | |
| BabyBear sub | 3.88 | 8.02 | 6 | |
| BabyBear inverse (fixed chain; Plonky3 is variable-time) | 88.6 | 970 | 463 | |
| BabyBear Ext4 mul (`sbpf-stark-preview`: `mul_rank7`) | 68.5 | 182 | 71.8 | 983 |
| BabyBear Ext4 inverse (fixed chain; Plonky3 is variable-time) | 171 | 1,358 | 649 | |
| QM31 mul (`sbpf-stark-preview`: `mul_rank7`) | 78.5 | 314 | | 605 |
| BabyBear 1,000-term `dot_product` | 4,905 | 6,964 | | |
| BabyBear 1,000-term inner product (`zip` loop) | 11,030 | 24,139 | 14,019 | |

Cells report sBPF v3 compute units with `overflow-checks` off; none of the `solmath-fields` figures above increase with `overflow-checks` on, and the [full benchmark table](#full-benchmark-table) covers both settings.

## Quick start

```rust
# #[cfg(feature = "m31")] {
use solmath_fields::{Qm31, M31};

let a = [M31::reduce(3), M31::reduce(5), M31::reduce(7)];
let b = [M31::reduce(11), M31::reduce(13), M31::reduce(17)];
assert_eq!(M31::dot_product(&a, &b).get(), 217);

let z = Qm31::new(a[0], a[1], a[2], b[0]);
let inv = z.try_inv().expect("nonzero extension element");
assert_eq!(z.mul(inv), Qm31::ONE);
# }
```

Cargo enables Mersenne-31 (`m31`), BabyBear (`baby-bear`) and KoalaBear (`koala-bear`) by default. The default feature set also includes `goldilocks`, and a single-field build sets `default-features = false` to compile only the selected field. The Poseidon2 code that `solmath-fields` 0.1.0 exposed as `solmath_fields::poseidon2` (alongside `baby_bear::poseidon2` and `koala_bear::poseidon2`) now lives in [`solmath-hash`](https://github.com/DJBarker87/solmath/tree/main/crates/solmath-hash), with import-path replacements in the [0.2.0 migration table](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/CHANGELOG.md#poseidon2-moved-to-solmath-hash).

## Goldilocks

The Goldilocks module implements the 64-bit Goldilocks prime field (`p = 2^64 - 2^32 + 1`) alongside its quadratic (`X^2 - 7`) and quintic (`X^5 - 3`) extensions. All three Goldilocks types provide fixed-chain inverses (`try_inv`) alongside Euclidean variable-time inverses for public inputs (`try_inv_vartime` and `batch_inv_vartime`), measuring 245 CU in the base field against 1,632.12 CU for Plonky3 0.8.0's variable-time inverse with overflow checks off. The fixed-chain Goldilocks inverses still execute a zero test and data-dependent modular corrections, and the crate makes no constant-time guarantee.

Cells below report sBPF v3 compute units with overflow checks off / on, or a single figure where both builds agree.

| Operation | SolMath | Plonky3 0.8.0 |
| :-- | --: | --: |
| `gl.mul` | 35.87 | 64.88 / 69.45 |
| `gl.square` | 24.09 | 63.56 / 68.5 |
| `gl.inv` (fixed chain; Plonky3 is variable-time) | 1,878.75 | 1,632.12 / 3,017.62 |
| `gl.inv_vartime` (both variable-time) | 245 | 1,632.12 / 3,017.62 |
| `gl2.mul` | 156.86 | 331.81 / 354.82 |
| `gl2.inv` (fixed chain; Plonky3 is variable-time) | 2,041.25 | 1,957.25 / 3,373.75 |
| `gl2.inv_vartime` (both variable-time) | 489.25 | 1,957.25 / 3,373.75 |
| `gl5.mul` | 898.98 | 1,909.73 / 1,960.71 |
| `gl5.inv_vartime` (both variable-time) | 2,911.12 | 7,024.5 / 8,525 |

## Lane primitives and canonical constructors

Hash functions and verifiers built on top of `solmath-fields` can keep intermediate state in 64-bit sBPF registers using each field's `lanes` submodule and wrap already-reduced outputs with `from_canonical` without re-implementing field constants or Goldilocks reduction internals. On Mersenne-31, BabyBear and KoalaBear, the `lanes` submodule exports the prime `P` and its 64-bit widening `P64` for use alongside the base-field wide helpers. On Goldilocks, the lane module exports `P` and `EPS` (`2^64 - P = 2^32 - 1`) alongside ten raw and lazy 64-bit arithmetic primitives. On all four prime fields, `from_canonical(x)` wraps an integer `x < P` at zero runtime cost in release builds and panics in debug builds when `x >= P`. Passing a value that is not below `P` is a contract violation; results computed from the returned value can be wrong, some functions can panic when overflow checks are on, and other functions' documented guarantees no longer hold. Passing `x >= P` can never cause memory unsafety.

| Public function | Input range | Output range and congruence |
|:--|:--|:--|
| `M31::from_canonical(x: u32) -> M31` | `x < P` (`[0, 2^31 - 1)`) | canonical `M31` in `[0, P)` with `r.get() == x` |
| `BabyBear::from_canonical(x: u32) -> BabyBear` | `x < P` (`[0, 15 * 2^27 + 1)`) | canonical `BabyBear` in `[0, P)` with `r.get() == x` |
| `KoalaBear::from_canonical(x: u32) -> KoalaBear` | `x < P` (`[0, 2^31 - 2^24 + 1)`) | canonical `KoalaBear` in `[0, P)` with `r.get() == x` |
| `Goldilocks::from_canonical(x: u64) -> Goldilocks` | `x < P` (`[0, 2^64 - 2^32 + 1)`) | canonical `Goldilocks` in `[0, P)` with `r.get() == x` |
| `goldilocks::lanes::add_raw(a: u64, b: u64) -> u64` | `a < P`, `b < P` | canonical residue in `[0, P)`, `r ≡ a + b (mod P)` |
| `goldilocks::lanes::sub_raw(a: u64, b: u64) -> u64` | `a <= P`, `b <= P` | in `[0, P]` (strictly `< P` whenever `a < P`), `r ≡ a - b (mod P)` |
| `goldilocks::lanes::mul_wide(a: u64, b: u64) -> (u64, u64)` | any `a, b` in `[0, 2^64)` | `(lo, hi)` in `[0, 2^64)^2` with `lo + hi * 2^64 = a * b` |
| `goldilocks::lanes::square_wide(a: u64) -> (u64, u64)` | any `a` in `[0, 2^64)` | `(lo, hi)` in `[0, 2^64)^2` with `lo + hi * 2^64 = a^2` |
| `goldilocks::lanes::reduce_wide(lo: u64, hi: u64) -> u64` | any `lo, hi` in `[0, 2^64)` | canonical residue in `[0, P)`, `r ≡ lo + hi * 2^64 (mod P)` |
| `goldilocks::lanes::reduce_wide_lazy(lo: u64, hi: u64) -> u64` | any `lo, hi` in `[0, 2^64)` | representative in `[0, 2^64)`, `r ≡ lo + hi * 2^64 (mod P)` |
| `goldilocks::lanes::mul_raw(a: u64, b: u64) -> u64` | any `a, b` in `[0, 2^64)` | canonical residue in `[0, P)`, `r ≡ a * b (mod P)` |
| `goldilocks::lanes::square_raw(a: u64) -> u64` | any `a` in `[0, 2^64)` | canonical residue in `[0, P)`, `r ≡ a^2 (mod P)` |
| `goldilocks::lanes::mul_lazy(a: u64, b: u64) -> u64` | any `a, b` in `[0, 2^64)` | representative in `[0, 2^64)`, `r ≡ a * b (mod P)` |
| `goldilocks::lanes::square_lazy(a: u64) -> u64` | any `a` in `[0, 2^64)` | representative in `[0, 2^64)`, `r ≡ a^2 (mod P)` |

## Why Solana needs its own field code

Plonky3 is built to make proving fast on desktop and server processors, where a division remainder costs far more than an addition and arithmetic runs across vector registers. Proving libraries store 31-bit field elements in Montgomery form to avoid remainders and pack lanes for vector instructions. Solana charges one compute unit per instruction and has no vector instructions, so a 64-bit remainder costs the same as an addition, while Montgomery conversion and vector packing only add instructions. `solmath-fields` keeps Plonky3's exact field values and computes directly in 64-bit sBPF registers, using hardware remainders on the 31-bit fields and 64-bit modular folding on Goldilocks.

## Why solmath-fields is fast

On Solana sBPF every ordinary instruction costs one compute unit, including a 64-bit remainder, so each kernel is written to execute as few instructions as possible.

- On Mersenne-31, BabyBear and KoalaBear, multiplication reduces each product with a single 64-bit remainder instruction in 2.88 CU, or 2.62 CU in the wide 64-bit helpers (`add_wide`, `sub_wide` and `mul_wide`).
- Addition and subtraction on the 31-bit fields offset the intermediate sum or difference before taking a single 64-bit remainder in 3.12 and 3.88 CU.
- On Goldilocks, `2^64` leaves remainder `2^32 - 1` modulo the prime, so multiplication and squaring fold 128-bit products in 64-bit arithmetic in 35.87 and 24.09 CU.
- Fixed-chain base-field inversion runs 37 multiplications on the 31-bit fields (88.62 to 89.62 CU, where the zero test is the only data-dependent branch) and 63 squarings with nine multiplications on Goldilocks (1,878.75 CU, with data-dependent modular corrections).
- Slice inner products and polynomial evaluation accumulate multiple products before each reduction, computing a 1,000-term 31-bit inner product in 4,905 CU and a 1,000-term Goldilocks inner product in 29,101 CU with overflow checks off.
- Batch inversion unrolls four-wide loops on `BabyBear` and `KoalaBear` (1,072 CU for 64 elements) and reduces degree-5 and degree-10 BabyBear batches to base-field inversions via element adjoints and norms.

Instruction counts, ELF sizes and stack frames (800 bytes maximum across 341 measured symbols, in `bb5_batch_inv_into`) are in [`bench/RESULTS.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/RESULTS.md).

## Program size

Depending on `solmath-fields` and `solmath-hash` with all features adds 0 stripped ELF bytes when a program calls nothing and 56 bytes for one Mersenne-31 multiply. Programs pay only for called functions across all 7 measured profiles, with overflow checks on or off. Cells give Anchor-profile added stripped ELF bytes and sBPF v3 compute units (`bytes / CU`, overflow checks on) beside Starkraft `stark-field` and Plonky3 0.8.0.

| Operation | solmath-fields | Starkraft | Plonky3 0.8.0 |
|:--|--:|--:|--:|
| BabyBear mul | 56 / 2.88 | 56 / 3 | 288 / 13.91 |
| BabyBear inverse | 664 / 88.62 | 224 / 462.62 | 976 / 1,321.62 |
| BabyBear Ext4 mul | 344 / 68.50 | 376 / 71.50 | 1,240 / 244.21 |
| BabyBear Ext4 square | 232 / 38.75 | 1,040 / 47.41 | 1,232 / 172.89 |
| BabyBear Ext4 inverse | 1,160 / 171.38 | 1,832 / 788.38 | 3,360 / 1,847.75 |
| Goldilocks mul | 504 / 35.87 | – | 744 / 69.45 |
| BabyBear/Ext4 10-op set | 2,976 / – | 4,120 / – | 8,096 / – |
| M31/QM31 10-op set | 2,848 / – | – | 10,888 / – |

[`bench/RESULTS.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/RESULTS.md#program-size) lists all 71 rows, and [`bench/size-cases.sh`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/size-cases.sh) rebuilds every program.

## Batch and slice routines

All four prime fields and their extensions implement allocation-free inner products, polynomial evaluation and Montgomery batch inversion on caller slices. Mersenne-31, BabyBear and KoalaBear include degree-5 and degree-10 extension modules (`quintic` and `decic`) with streaming dot accumulators, prepared multipliers and delayed-reduction helpers. For chained quartic arithmetic, `BabyBearExt4Wide` and `KoalaBearExt4Wide` keep limbs in 64-bit lanes between reductions. Across the 12 field and extension types supporting batch inversion, in-place `batch_inv(vals, scratch)` overwrites `vals` when every entry is nonzero and the scratch slice is at least as long. On a zero entry or a short scratch slice, `batch_inv` returns `false` with `vals` unchanged and the scratch slice unspecified. Out-of-place `batch_inv_into(xs, out)` requires equal slice lengths and writes the inverses into `out` when every entry is nonzero. If the lengths differ or any input entry is zero, `batch_inv_into` returns `false` with `xs` unchanged and the contents of the output slice unspecified.

| Routine | Length | Total CU | CU / element |
|:--|--:|--:|--:|
| `M31::sum` | 1,000 | 2,281 | 2.28 |
| `M31`, `BabyBear`, `KoalaBear` `dot_product` | 1,000 | 4,905 | 4.91 |
| `M31::eval_poly` | 1,000 | 4,788 | 4.79 |
| `BabyBear::eval_poly`, `KoalaBear::eval_poly` | 1,000 | 4,787 | 4.79 |
| `M31::batch_inv_into` | 64 | 1,079 | 16.9 |
| `M31::batch_inv` | 64 | 1,073 | 16.8 |
| `BabyBear::batch_inv`, `KoalaBear::batch_inv` | 64 | 1,072 | 16.8 |
| `BabyBearExt4::dot_base`, `KoalaBearExt4::dot_base` | 256 | 4,860 | 19.0 |
| `BabyBearExt4::dot_product`, `KoalaBearExt4::dot_product` | 256 | 21,981 | 85.9 |
| `BabyBearExt4::eval_poly`, `KoalaBearExt4::eval_poly` | 64 | 4,536 | 70.9 |
| `BabyBearExt4::batch_inv` | 64 | 7,352 | 115 |
| `KoalaBearExt4::batch_inv` | 64 | 7,289 | 114 |

## Aspis privacy pool

`solmath-fields` was extracted from [Aspis](https://github.com/DJBarker87/aspisZK), a Circle STARK privacy pool on Solana, and the `quintic` and `decic` modules are derived from the Aspis verifier.

## What is proved

[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate the release build twice, once with overflow checks off and once with overflow checks on, and Lean 4 proves the same specification theorem for all 435 public functions in `solmath-fields` (459 theorem references per setting) in both builds; see [`proofs/CHECKS-ON.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/proofs/CHECKS-ON.md). Each theorem relates the translated Rust function to its prime field, extension, `lanes` range contract, canonical constructor or byte codec specification. Eight of the 11 extension fields (the quadratic, quintic and decic extensions) have a Lean polynomial irreducibility theorem, while for the three quartic extensions (`Qm31`, `BabyBearExt4` and `KoalaBearExt4`) Lean proves that every nonzero canonical element has a canonical multiplicative inverse. The shared proof project checks both `solmath-fields` and `solmath-hash` across 46 Lean modules (491 public functions and 515 checked theorem references per setting). [`proofs/coverage.tsv`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/proofs/coverage.tsv) maps every public function to its Lean theorem under `proofs/coverage.sh`. [`proofs/AXIOMS.txt`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/proofs/AXIOMS.txt) records 2,512 `#print axioms` checks across both crates and both overflow-check settings. Every theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice` and `Quot.sound`). The proof chain trusts the Charon and Aeneas translation and core model, the Lean 4.36.0-rc2 kernel, the Rust compiler, and two hand-written definitions for `?` on `Option` in `FunsExternal.lean`.

| Module | Proved operations | Lean files |
|:--|:--|:--|
| `m31`, `m31::lanes` | `M31` (`p = 2^31 - 1`) constructors, `from_canonical`, canonical reduction, wide helpers, arithmetic, inversion, `dot_product`, `sum`, `eval_poly`, `batch_inv`, `batch_inv_into` and byte codecs | `Field.lean`, `Common.lean`, `Bytes.lean`, `Inv.lean` |
| `qm31` | Quartic tower `M31[i][u]` (`i^2 = -1`, `u^2 = 2 + i`) arithmetic, squaring, inversion, `M31` scaling and byte codecs | `Qm31.lean`, `Field.lean`, `Inv.lean`, `Bytes.lean` |
| `quintic`, `decic` | `M31[X] / (X^5 - X - 6)` and `Quintic[Y] / (Y^2 + 1)` irreducibility, arithmetic, delayed-reduction helpers, `Prepared` multipliers, dot accumulators, Frobenius inversion, circle map, byte codecs and samplers | `Quintic.lean`, `Decic.lean` |
| `baby_bear`, `baby_bear::lanes` | `BabyBear` (`p = 2^31 - 2^27 + 1`), `from_canonical`, `BabyBearExt4` (`X^4 - 11`) and `BabyBearExt4Wide` arithmetic, wide helpers, inversion, slice inner products, `eval_poly`, `batch_inv`, `batch_inv_into`, Montgomery conversion and byte codecs | `BabyBear.lean` |
| `baby_bear::quintic`, `baby_bear::decic` | `BabyBear[X] / (X^5 - 2)` and `BabyBearExt5[Y] / (Y^2 - 11)` irreducibility, arithmetic, delayed-reduction helpers, dot accumulators, Frobenius and adjoint-norm batch inversion, byte codecs and samplers | `BabyBearQuintic.lean`, `BabyBearDecic.lean` |
| `koala_bear`, `koala_bear::lanes` | `KoalaBear` (`p = 2^31 - 2^24 + 1`), `from_canonical`, `KoalaBearExt4` (`X^4 - 3`) and `KoalaBearExt4Wide` arithmetic, wide helpers, inversion, slice inner products, `eval_poly`, `batch_inv`, `batch_inv_into`, Montgomery conversion and byte codecs | `KoalaBear.lean`, `KoalaBearExt.lean` |
| `koala_bear::quintic`, `koala_bear::decic` | `KoalaBear[X] / (X^5 + X^2 - 1)` and `KoalaBearExt5[Y] / (Y^2 - 3)` irreducibility, arithmetic, delayed-reduction helpers, dot accumulators, Frobenius and batch inversion, byte codecs and samplers | `KoalaBearQuintic.lean`, `KoalaBearDecic.lean` |
| `goldilocks`, `goldilocks::lanes` | `Goldilocks` (`p = 2^64 - 2^32 + 1`), `from_canonical`, raw and lazy 64-bit `lanes` helpers, `GoldilocksExt2` (`X^2 - 7`) and `GoldilocksExt5` (`X^5 - 3`) irreducibility, arithmetic, fixed-chain and public-input variable-time inversions, slice inner products, `sum`, `eval_poly`, batch inversions and byte codecs | `Goldilocks.lean`, `GoldilocksExt.lean` |

Reproduce benchmarks (platform-tools v1.57), Lean proofs (Aeneas `nightly-2026.11.10-0d21a9e`, Lean `4.36.0-rc2`) and coverage from a repository checkout with the scripts below.

```sh
bench/run.sh PLATFORM_TOOLS_DIR
proofs/check.sh AENEAS_LEAN_DIR TOOLS_DIR
proofs/coverage.sh
```

## Compatibility

The crate matches Plonky3 0.8.0 across all four prime fields, their quadratic, quartic and quintic Plonky3 extensions, and `R = 2^32` Montgomery conversions on BabyBear and KoalaBear. Under both overflow-check settings, `cargo test --release --all-features` passes 68 doctests on the published crate and adds 70 integration tests (plus 1 ignored accumulator-capacity stress test) in a repository checkout and in CI. The integration tests live in the repository so the download stays small, and `scripts/feature-matrix.sh` passes check and release doctests across all 7 feature combinations. In debug builds, five contract tests (including four `#[should_panic]` checks at `x == P`) verify the `from_canonical` canonicality precondition. The test suite checks 100,000 inputs per field against Plonky3 0.8.0 alongside schoolbook polynomial checks for `Quintic`, `Decic` and the degree-10 BabyBear and KoalaBear extensions. The published crate packages 20 files (483.5 KiB uncompressed, 88.4 KiB compressed `.crate`).

## Full benchmark table

`bench/run.sh` measures `solmath-fields` and `solmath-hash` together on sBPF v3 in Mollusk 0.17.1 with platform-tools v1.57 across 142 operations shared with external libraries. Comparator versions, per-operation standings and traces are in [`bench/RESULTS.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/RESULTS.md), [`bench/out/facts-0.2.0.md`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/out/facts-0.2.0.md) and [`bench/results.json`](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/bench/results.json).

| SolMath representation | Overflow checks | Ahead | Tied | Behind |
|:--|:--|--:|--:|--:|
| Packed | off | 127 | 8 | 7 |
| Packed | on | 130 | 9 | 3 |
| Best of packed and wide | off | 129 | 9 | 4 |
| Best of packed and wide | on | 132 | 10 | 0 |

The per-function field table below measures dependent chains including loads, stores and loop overhead, with Plonky3 0.8.0, [Starkraft](https://github.com/blueshift-gg/starkraft) `stark-field` (`447769e3`) and [sbpf-stark-preview](https://github.com/Impius-Lab/sbpf-zk-bilinear) (`8a8839bb`) compiled into the same binary. Cells show `off / on` where `overflow-checks` differs by over 0.5%.

| Operation | solmath-fields | Plonky3 0.8.0 | Starkraft (`447769e3`) | sbpf-stark-preview (`8a8839bb`) |
|:--|--:|--:|--:|--:|
| BabyBear add | 3.12 | 6.36 / 9.36 | 5.88 / 6.88 | |
| BabyBear sub | 3.88 | 8.02 | 6 / 7 | |
| BabyBear mul | 2.88 | 13.9 | 2.88 / 3 | |
| BabyBear square | 2.88 | 13.8 | 2.88 | |
| BabyBear inverse (fixed chain; Plonky3 is variable-time) | 88.6 | 970 / 1,322 | 463 | |
| BabyBear 1,000-term `dot_product` | 4,905 | 6,964 / 23,860 | | |
| BabyBear 1,000-term inner product (`zip` loop) | 11,030 | 24,139 / 27,144 | 14,019 | |
| BabyBear 1,000-term `eval_poly` | 4,787 | | | |
| BabyBear 64-element `batch_inv` | 1,072 | | | |
| BabyBear Ext4 add | 16.0 | 28.0 / 46.6 | 28.2 / 42.6 | 24.1 |
| BabyBear Ext4 sub | 15.0 | 44.7 | 26.9 / 28.3 | |
| BabyBear Ext4 mul (`sbpf-stark-preview`: `mul_rank7`) | 68.5 | 182 / 244 | 71.8 | 983 |
| BabyBear Ext4 mul (`mul_schoolbook`) | | | | 1,563 |
| BabyBear Ext4 square | 38.8 | 144 / 173 | 46.9 / 47.4 | |
| BabyBear Ext4 inverse (fixed chain; Plonky3 is variable-time) | 171 | 1,358 / 1,848 | 649 / 788 | |
| BabyBear Ext4 bytes round trip | 23.0 | | 122 | |
| BabyBear Ext4 256-term `dot_base` | 4,860 | | | |
| BabyBear Ext4 256-term `dot_product` | 21,981 | | | |
| BabyBear Ext4 64-term `eval_poly` | 4,536 | | | |
| BabyBear Ext4 64-element `batch_inv` | 7,352 | | | |
| KoalaBear add | 3.12 | 6.2 / 9.2 | | |
| KoalaBear sub | 3.88 | 8.18 | | |
| KoalaBear mul | 2.88 | 13.9 | | |
| KoalaBear square | 2.88 | 13.8 | | |
| KoalaBear inverse (fixed chain; Plonky3 is variable-time) | 88.6 | 1,038 / 1,468 | | |
| KoalaBear 1,000-term `dot_product` | 4,905 | 6,922 / 23,884 | | |
| KoalaBear 1,000-term inner product (`zip` loop) | 11,030 | 24,173 / 27,178 | | |
| KoalaBear 1,000-term `eval_poly` | 4,787 | | | |
| KoalaBear 64-element `batch_inv` | 1,072 | | | |
| KoalaBear Ext4 add | 16.0 | 28.0 / 46.6 | | |
| KoalaBear Ext4 sub | 15.0 | 44.7 | | |
| KoalaBear Ext4 mul | 68.5 | 182 / 244 | | |
| KoalaBear Ext4 square | 38.8 | 144 / 173 | | |
| KoalaBear Ext4 inverse (fixed chain; Plonky3 is variable-time) | 170 | 1,359 / 1,853 | | |
| KoalaBear Ext4 bytes round trip | 23.0 | | | |
| KoalaBear Ext4 256-term `dot_base` | 4,860 | | | |
| KoalaBear Ext4 256-term `dot_product` | 21,981 | | | |
| KoalaBear Ext4 64-term `eval_poly` | 4,536 | | | |
| KoalaBear Ext4 64-element `batch_inv` | 7,289 | | | |
| M31 add | 3.12 | 7.86 | | |
| M31 sub | 3.88 | 7.76 / 10.8 | | |
| M31 mul | 2.88 | 12.8 | | |
| M31 square | 2.88 | 13.1 | | |
| M31 reduce (`u64`, incl. xor) | 2.88 | | | 11.2 / 12.2 |
| M31 inverse (fixed chain; Plonky3 is variable-time) | 89.6 | 1,027 / 1,452 | | |
| M31 1,000-term `sum` | 2,281 | | | |
| M31 1,000-term `dot_product` | 4,905 | | | |
| M31 1,000-term inner product (`zip` loop) | 11,030 | 26,250 | | |
| M31 1,000-term `eval_poly` | 4,788 | | | |
| M31 64-element `batch_inv_into` | 1,079 | | | |
| M31 64-element `batch_inv` | 1,073 | | | |
| QM31 add | 16.1 | 33.8 / 37.2 | | 55.0 / 54.5 |
| QM31 sub | 15.0 | 44.7 / 52.9 | | |
| QM31 mul (`sbpf-stark-preview`: `mul_rank7`) | 78.5 / 78.0 | 314 / 378 | | 605 |
| QM31 mul (`mul_karatsuba9`) | | | | 461 |
| QM31 square | 44.0 | 241 / 273 | | |
| QM31 inverse (fixed chain; Plonky3 is variable-time) | 190 | 1,386 / 1,856 | | |
| Quintic add | 18.8 / 18.9 | | | |
| Quintic sub | 23.8 | | | |
| Quintic mul | 126 / 126 | | | |
| Quintic square | 66.1 / 66.6 | | | |
| Quintic inverse | 587 | | | |
| Decic add | 40.0 | | | |
| Decic sub | 49.9 | | | |
| Decic mul | 510 | | | |
| Decic square | 326 / 341 | | | |
| Decic inverse | 1,044 | | | |

## Licence

`solmath-fields` is a companion crate in [SolMath](https://github.com/DJBarker87/solmath), licensed under [MIT](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/LICENSE-MIT) or [Apache-2.0](https://github.com/DJBarker87/solmath/blob/main/crates/solmath-fields/LICENSE-APACHE), with [Plonky3](https://github.com/Plonky3/Plonky3) field parameters.
