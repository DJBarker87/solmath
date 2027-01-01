# Overflow checks in solmath-fields 0.2.0

For each public function, the checked theorem has the original hypotheses and conclusion with the calls to translated Rust functions replaced by calls to their checks-on counterparts.

## Translation and refinement

Charon and Aeneas translate the release build twice with the default features. The translations agree byte for byte on the types and the external function template, so both import the same types and the same two definitions of the core library operations on `Option`. In the second function file, `translate.sh` opens the shared type namespace and renames the enclosing namespace to `SolmathFieldsChecked`. The file imports no checks-off function definitions.

Of the 1,629 definitions in each function file, 153 differ. In the changed bodies the checks-on translation contains 195 right shifts, 145 left shifts, 40 additions, 38 subtractions and 34 multiplications with overflow checks. Calls to explicit Rust wrapping methods retain their wrapping semantics.

`CheckedOps.lean` proves equality with the wrapping operations under bounds on the operands. A shift of a 64-bit word requires a distance below 64. For the variable shift in each Merkle verifier, the branch condition gives this bound before the cast to `u32`. For the four-element prefix loop in batch inversion, the caller computes the limit as the slice length minus three. Each iteration starts below this limit, so advancing by four gives an index at most the slice length.

For `Qm31::mul`, each canonical coordinate is at most `p − 1`, where `p = 2^31 − 1`. The bias `p²` bounds a single product, and `2p²` bounds the two products subtracted in the third coordinate. The largest upper bounds on the sums are `2(p − 1)² + 2p²` and `4(p − 1)²`, both below `2^64`. In `CheckedQm31.lean` we apply the interval lemmas from `CheckedBounds.lean` to all 37 checked operations in the product.

The 1,381 equality theorems under `Refinement` cover all 153 changed definitions and 1,228 further definitions, including callers. Each equality compares the complete Aeneas result, so whenever the original theorem gives a successful return, the checked call returns the same value. In `Transfer.lean`, `checked_statement%` substitutes the checked functions in the elaborated type of the original theorem. Lean checks the resulting proof by rewriting with the equalities. For example, the checked counterpart of `SolmathFields.Correct.qm31_mul_field` is `SolmathFieldsChecked.Correct.qm31_mul_field`. For every row of `coverage.tsv`, `#covers` checks that at least one listed checked theorem mentions the translated public function.

## Reproduction

Use Rust nightly-2026-09-17 with the components listed in `translate.sh`, Aeneas nightly-2026.11.10-0d21a9e and Lean 4.36.0-rc2. From the crate directory, run the following commands in a capped Linux build scope with the pinned Lean toolchain on the path. `AENEAS_LEAN` denotes the built Aeneas `backends/lean` directory and `TOOLS_DIR` contains Charon, its driver and Aeneas.

```sh
proofs/coverage.sh
proofs/check.sh "$AENEAS_LEAN" "$TOOLS_DIR"
```

The second command regenerates both translations in a temporary directory, compares the files, compiles each module with one Lean worker and compares the audited output of `#print axioms` with `proofs/AXIOMS.txt`. To regenerate the committed sources after changing Rust, run `proofs/translate.sh "$TOOLS_DIR" proofs/lean` followed by `python3 proofs/generate_checked.py`. The coverage check compares the generated sources with the output of the generator and scans all imported Lean files for proof placeholders and additional assumptions.

## Replay measurements

We checked all 477 public functions in both settings, with 501 theorem references per setting. The 548 original entries in `AXIOMS.txt` match revision `2249116` byte for byte. The 1,894 additional entries comprise 501 checked statements, 1,381 refinement theorems and 12 arithmetic lemmas. The only axioms in the report are `propext`, `Classical.choice` and `Quot.sound`.

We ran `proofs/check.sh` with `--update-axioms` at `8ff318d`. Both translations matched. After 34 successful modules, Lean reached the elaboration limit while simplifying the ten-coordinate byte decoder in `CheckedBabyBear`. At `2473261` we replaced that simplification in the three decic decoders with a rewrite of the function alone. We resumed the compile and audit steps at `CheckedBabyBear` with the completed modules unchanged. The run used a 6 GiB memory high threshold, an 8 GiB maximum and no swap.

| Target | Revision | Exit | Wall seconds | Peak RSS (KiB) | Swaps |
|---|---|---:|---:|---:|---:|
| Both translations and replay through the first attempt at `CheckedBabyBear` | `8ff318d` | 1 | 1549.82 | 7000072 | 0 |
| Focused `CheckedBabyBear.lean` | `2473261` | 0 | 2.41 | 3899448 | 0 |
| Remaining seven modules and axioms check | `2473261` | 0 | 29.47 | 3941632 | 0 |
| Independent statement and axioms comparison | `2473261` | 0 | 3.02 | 4046896 | 0 |

In the independent comparison we imported the six checked theorem modules together and replaced the `SolmathFieldsChecked` prefix by `SolmathFields` in each of the 501 elaborated types. All 501 expressions equalled the original types. We also repeated `#print axioms` for all 2,442 entries and obtained the same file.

<details>
<summary>Lean module timings</summary>

Each row records the successful invocation of `timeout 900 lean -j1 -R . -o OBJECT FILE` under `proofs/lean`. The first attempt at `CheckedBabyBear.lean` exited 1 after 11.93 seconds with peak RSS 3,885,636 KiB and zero swaps.

| File | Exit | Wall seconds | Peak RSS (KiB) | Swaps |
|---|---:|---:|---:|---:|
| `SolmathFields/Types.lean` | 0 | 1.01 | 1543484 | 0 |
| `SolmathFields/FunsExternal.lean` | 0 | 0.81 | 1514144 | 0 |
| `SolmathFields/Funs.lean` | 0 | 39.76 | 2999788 | 0 |
| `Poseidon.lean` | 0 | 49.82 | 4474172 | 0 |
| `Field.lean` | 0 | 17.74 | 3294188 | 0 |
| `Common.lean` | 0 | 1.34 | 2786256 | 0 |
| `Qm31.lean` | 0 | 6.56 | 3260640 | 0 |
| `Sponge.lean` | 0 | 5.46 | 2906076 | 0 |
| `Inv.lean` | 0 | 32.44 | 5522588 | 0 |
| `Bytes.lean` | 0 | 3.41 | 3131908 | 0 |
| `Quintic.lean` | 0 | 59.68 | 4809120 | 0 |
| `Decic.lean` | 0 | 8.79 | 3943436 | 0 |
| `BabyBear.lean` | 0 | 88.48 | 5658940 | 0 |
| `BabyBearQuintic.lean` | 0 | 65.46 | 4544956 | 0 |
| `BabyBearDecic.lean` | 0 | 20.39 | 4086728 | 0 |
| `BabyBearPoseidon2.lean` | 0 | 109.50 | 7000072 | 0 |
| `KoalaBear.lean` | 0 | 34.13 | 4084260 | 0 |
| `KoalaBearExt.lean` | 0 | 53.24 | 4336156 | 0 |
| `KoalaBearQuintic.lean` | 0 | 60.13 | 3890512 | 0 |
| `KoalaBearDecic.lean` | 0 | 19.00 | 3423504 | 0 |
| `KoalaBearPoseidon.lean` | 0 | 109.85 | 6277180 | 0 |
| `Goldilocks.lean` | 0 | 25.41 | 3849216 | 0 |
| `GoldilocksExt.lean` | 0 | 29.90 | 3973316 | 0 |
| `GoldilocksPoseidon2.lean` | 0 | 73.96 | 3796288 | 0 |
| `SolmathFieldsChecked/Funs.lean` | 0 | 38.89 | 3012392 | 0 |
| `CheckedOps.lean` | 0 | 1.20 | 2751508 | 0 |
| `CheckedBounds.lean` | 0 | 1.13 | 2756184 | 0 |
| `Transfer.lean` | 0 | 0.61 | 1626472 | 0 |
| `RefineM31.lean` | 0 | 2.53 | 2820156 | 0 |
| `CheckedQm31.lean` | 0 | 2.18 | 3139256 | 0 |
| `CheckedM31.lean` | 0 | 1.60 | 3820812 | 0 |
| `RefineGoldilocks.lean` | 0 | 5.77 | 2895244 | 0 |
| `CheckedGoldilocks.lean` | 0 | 1.58 | 3207752 | 0 |
| `RefineBabyBear.lean` | 0 | 7.63 | 2952388 | 0 |
| `CheckedBabyBear.lean` | 0 | 2.34 | 3899608 | 0 |
| `RefineKoalaBear.lean` | 0 | 7.31 | 2949784 | 0 |
| `CheckedKoalaBear.lean` | 0 | 2.09 | 3241828 | 0 |
| `RefinePoseidon.lean` | 0 | 6.58 | 3038160 | 0 |
| `CheckedPoseidon.lean` | 0 | 1.82 | 3941632 | 0 |
| `RefineTower.lean` | 0 | 7.25 | 2873952 | 0 |
| `CheckedTower.lean` | 0 | 1.95 | 3856012 | 0 |

</details>
