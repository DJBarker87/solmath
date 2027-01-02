# solmath-fields 0.2.0 API proposals

This note records breaking API proposals for `solmath-fields` 0.2.0 addressing three hazards documented in the 0.1.0 patch. Measured compute-unit (CU) figures come from `bench/out/cu-overflow-off.tsv` and `bench/out/cu-overflow-on.tsv` (sBPF v3, Mollusk 0.17.1, platform-tools v1.57); figures for unimplemented variants are explicitly labelled as estimated.

## (a) One `batch_inv` shape across all fields

In 0.1.0, `M31::batch_inv(xs: &[Self], out: &mut [Self]) -> bool` writes the inverses into `out` and leaves `xs` unchanged, whereas `M31::batch_inv_in_place`, `BabyBear::batch_inv`, `BabyBearExt4::batch_inv`, `KoalaBear::batch_inv`, and `KoalaBearExt4::batch_inv` all take `(vals: &mut [Self], scratch: &mut [Self]) -> bool`, overwrite `vals`, and use `scratch` as temporary storage. Measured 64-element costs in 0.1.0 (identical under both `overflow-checks` settings) are 1,079 CU for `M31::batch_inv`, 1,073 CU for `M31::batch_inv_in_place`, 1,395 CU for `BabyBear::batch_inv` and `KoalaBear::batch_inv`, 7,352 CU for `BabyBearExt4::batch_inv`, and 7,289 CU for `KoalaBearExt4::batch_inv`.

### Option A1: Unify `batch_inv` as in-place everywhere, with optional `batch_inv_into`

Rename `M31::batch_inv` to `M31::batch_inv_into` (or drop the out-of-place helper) and rename `M31::batch_inv_in_place` to `M31::batch_inv(vals: &mut [Self], scratch: &mut [Self]) -> bool`.

- **Pros**: Matches four of the five types in 0.1.0 (`BabyBear`, `BabyBearExt4`, `KoalaBear`, `KoalaBearExt4`), keeps the lower measured `M31` cost (1,073 CU against 1,079 CU for 64 elements), and gives callers switching between fields one uniform argument order. Existing `M31::batch_inv(&xs, &mut out)` callers receive a compile-time type error because `&[M31]` does not coerce to `&mut [M31]`.
- **Cons**: Breaks existing `M31::batch_inv` callers. Callers that want to keep an input slice intact must copy the slice first or call `batch_inv_into` if retained.

### Option A2: Unify `batch_inv` as out-of-place `(xs: &[Self], out: &mut [Self]) -> bool` everywhere, with `batch_inv_in_place` on all five types

Keep `M31::batch_inv` and `M31::batch_inv_in_place`, and change `BabyBear`, `BabyBearExt4`, `KoalaBear`, and `KoalaBearExt4` to expose both out-of-place `batch_inv(xs, out)` and `batch_inv_in_place(vals, scratch)`.

- **Pros**: Preserves immutable input slices by default, which suits verifiers reading directly from proof buffers. On base fields, `out` acts directly as the prefix buffer without a separate scratch slice. On `BabyBearExt4` and `KoalaBearExt4`, `out` can hold the intermediate `(n0, n1, prefix, norm)` quadruple during the forward pass and receive the final inverse during the backward pass at an estimated cost within 1% of the measured 7,352 CU and 7,289 CU in-place routines.
- **Cons**: Breaks callers of four types in 0.1.0 (`BabyBear`, `BabyBearExt4`, `KoalaBear`, `KoalaBearExt4`), although `&mut [T]` versus `&[T]` catches mismatches at compile time unless callers already pass `&mut`. Adds four new public functions that require new Lean proofs and benchmark entries.

### Option A3: Remove `batch_inv` and expose `batch_inv_in_place` and `batch_inv_into` on every type

Replace `batch_inv` everywhere with explicit names stating the destination slice.

- **Pros**: Eliminates argument-role ambiguity at every call site even for readers unfamiliar with the crate. Provides both in-place and out-of-place patterns uniformly.
- **Cons**: Breaks every 0.1.0 `batch_inv` call site across all five types and doubles the batch-inversion surface (ten public functions and ten Lean proof obligations instead of five or six).

## (b) Domain-separated two-to-one compression for width 16

In `baby_bear::poseidon2::w16` and `koala_bear::poseidon2::w16`, `WIDTH = 16` and `DIGEST = 8`, so concatenating `left || right` fills all 16 lanes and leaves zero capacity lanes for a domain tag. Because `w16::hash` places `domain` in lane 8 and `input.len() mod P` in lane 9, any 8-element input `x` satisfies `w16::hash(d, &x) == w16::compress(&x, &[d, 8, 0, 0, 0, 0, 0, 0])`.

| Option | BabyBear compress CU | BabyBear depth-20 path CU | KoalaBear compress CU | KoalaBear depth-20 path CU | Cryptographic separation at permutation input | Plonky3 w16 compatibility |
|:--|:--|:--|:--|:--|:--|:--|
| Baseline 0.1.0 `w16::compress` (measured) | 4,654 | 93,246 / 93,287 | 4,853 | 97,253 / 97,268 | No (must fix depth) | Exact |
| B1: Width-24 trees only (measured) | 8,259 (+3,605, +77.5%) | 165,363 / 165,395 (+72,117 / +72,108) | 7,715 (+2,862, +59.0%) | 154,486 / 154,505 (+57,233 / +57,237) | Yes, with non-zero domain in lane 23 | Incompatible with w16 provers |
| B2: Fixed node constant added to one lane (estimated) | ~4,657 (+3 to +4) | ~93,310 (+60 to +80) | ~4,856 (+3 to +4) | ~97,320 (+60 to +80) | No (sibling lane absorbs the constant) | Broken |
| B3: Typed `LeafDigest` / `NodeDigest` wrappers (estimated) | 4,654 (+0) | 93,246 / 93,287 (+0) | 4,853 (+0) | 97,253 / 97,268 (+0) | No (compile-time Rust barrier only) | Exact |

Depth-20 path pairs list `overflow-checks=false / overflow-checks=true`. Single figures agree identically across both overflow settings.

### Option B1: Width-24 trees only

Deprecate or remove `w16::compress` and restrict two-to-one Merkle compression to `w24::compress` (retaining `w16::permute` and `w16::hash` for non-tree uses). In `w24`, lanes `0..8` hold `left`, lanes `8..16` hold `right`, lanes `16..23` are zero, and lane `23` holds `domain`; `w24::hash` places its domain in lane `16` and `input.len() mod P` in lane `17`, leaving lanes `18..24` zero. With a non-zero domain enforced on `w24::compress`, no single-block `w24::hash` input (empty or non-empty) can match `w24::compress`.

- **Pros**: Genuine cryptographic separation in the permutation state, removing the leaf/node collision even if a verifier accepts variable-depth paths. Uses existing proved `w24` kernels.
- **Cons**: Measured CU increases by 77.5% per compression on BabyBear (4,654 to 8,259 CU, +72,117 CU per depth-20 path with overflow checks off) and 59.0% on KoalaBear (4,853 to 7,715 CU, +57,233 CU per depth-20 path). Incompatible with Plonky3 provers configured with width-16 `MerkleTreeMmcs`, which require `permute(left || right)[..8]`.

### Option B2: Add a fixed non-zero node constant to one lane before `w16::permute`

Modify `w16::compress` to add a fixed constant `C != 0` modulo `P` to one lane (for example `st[15] = right[7].add(C)`) before calling `permute`. The extra work is one base-field addition (measured at 3.12 CU in isolation), giving an estimated +3 to +4 CU per compression (+60 to +80 CU per depth-20 path).

- **Pros**: Small CU overhead and keeps width-16 state size.
- **Cons**: Does not achieve cryptographic domain separation against an adversary who can choose a sibling digest or leaf. Because `right[7]` ranges over the entire field `[0, P)`, setting `right = [d, 8, 0, 0, 0, 0, 0, P - C]` yields `st[15] = (P - C + C) mod P = 0`, so `compress_const(&x, &right) == hash(d, &x)` still holds for every 8-element `x` and every domain `d`. The change merely shifts the colliding right-hand digest from `0` to `P - C` in lane 15 while breaking Plonky3 width-16 Merkle compatibility and requiring Lean proof updates.

### Option B3: Typed `LeafDigest` and `NodeDigest` newtypes over width 16

Wrap `[BabyBear; 8]` and `[KoalaBear; 8]` in `#[repr(transparent)]` newtypes so `w16::compress` accepts only `NodeDigest` (or an enum `TreeDigest`) and `w16::hash` returns `LeafDigest`, with an explicit conversion when starting a fixed-depth Merkle path. Because `#[repr(transparent)]` compiles to the same layout and instructions, the estimated CU overhead is 0 CU (retaining the measured 4,654 CU and 4,853 CU compression costs).

- **Pros**: Zero CU overhead, exact Plonky3 width-16 compatibility, and compile-time prevention of accidental Rust API mixing between untagged hashes and internal tree nodes.
- **Cons**: Separation exists only in Rust's type system and does not alter the permutation inputs. Once digests are deserialised from an untrusted proof buffer, the verifier still has to enforce a fixed tree depth (check the authentication path length) to reject forged variable-depth paths.

## (c) Making M31 `compress` safe by construction

In `poseidon2`, `WIDTH = 24`, `RATE = 14`, and `DIGEST = 10`. `compress(domain, left, right)` places `left` in lanes `0..10`, `right` in lanes `10..20`, zeros in lanes `20..23`, and `domain` in lane `23`. `hash(domain, input)` places the first block in lanes `0..14`, `domain` in lane `14`, `input.len() mod P` in lane `15`, and zeros in lanes `16..24`. Any single-block `hash` leaves lane `23` equal to zero, so calling `compress` with `domain = M31::ZERO` overlaps every single-block `hash` (lengths `0..=14`). Adding a modular offset such as `st[23] = domain.add(M31::ONE)` does not remove the hazard because `domain = P - 1` wraps back to `0`.

### Option C1: Take a `NonZeroM31` domain parameter in `compress`

Introduce a `#[repr(transparent)]` wrapper `NonZeroM31(M31)` with `pub const fn new(x: M31) -> Option<Self>` rejecting `M31::ZERO`, and change the signature to `pub fn compress(domain: NonZeroM31, left: &Digest, right: &Digest) -> Digest` (with the same pattern available for `baby_bear::poseidon2::w24::compress` and `koala_bear::poseidon2::w24::compress` to eliminate their single all-zero empty-input overlap).

- **Pros**: Guarantees at compile time that lane `23` is non-zero, separating `compress` from every single-block `hash` by construction. Preserves identical digest outputs for all non-zero domains (including Aspis's existing node tweaks) and incurs zero runtime CU overhead inside `compress` (measured `compress` remains 8,614 CU and depth-20 Merkle path remains 172,592 / 172,634 CU) when callers pass `const` domains.
- **Cons**: Breaking signature change. Adds a new public type (`NonZeroM31`, and optionally `NonZeroBabyBear` / `NonZeroKoalaBear`) with constructors and Lean proof coverage.

### Option C2: Return `Option<Digest>` from `compress`, returning `None` when `domain == M31::ZERO`

Keep `domain: M31` as the argument type and check `if domain.0 == 0 { return None; }` at the start of `compress`.

- **Pros**: Adds no new public type, rejects `domain == 0` even for dynamically computed domains, and keeps outputs identical to 0.1.0 for every non-zero domain.
- **Cons**: Breaking return-type change that forces every caller to handle `Option` on every Merkle step, adding a runtime branch (estimated +2 to +4 CU per compression, or +40 to +80 CU per depth-20 path) for an invariant that is normally a compile-time protocol constant.

### Option C3: Write a fixed non-zero tag into a spare capacity lane inside `compress`

Keep `pub fn compress(domain: M31, left: &Digest, right: &Digest) -> Digest`, store a fixed non-zero constant in one of the three unused zero lanes `20..22` (for example `st[22] = M31::ONE`), and keep `st[23] = domain`.

- **Pros**: Preserves the exact 0.1.0 function signature, makes every `domain` including `M31::ZERO` disjoint from single-block `hash` inputs at lane `22`, and adds only one immediate store (estimated +1 to +2 CU per compression, or +20 to +40 CU per depth-20 path).
- **Cons**: Changes the digest output of `compress` for every domain, breaking wire compatibility with 0.1.0 and with Aspis's existing width-24 node hashes (which expect zeros in lanes `20..22`). Requires updating `proofs/lean/Sponge.lean` and all downstream provers and verifiers.
