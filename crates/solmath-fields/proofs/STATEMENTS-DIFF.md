# Lean theorem statement comparison (`0.1.0` / `4a47fbe` to `0.2.0`)

This section compares every `theorem` and `lemma` statement across the 14 proof files in `proofs/lean/` (excluding generated files under `SolmathFields/`) between `0.1.0` (`4a47fbe`, 986 declarations) and `0.2.0` (1,081 declarations). Every theorem listed in `proofs/coverage.tsv` at `0.1.0` for unchanged functions retains a byte-identical statement, including `SolmathFields.Correct.neg_correct` (`M31::neg`) and all five Poseidon2 `permute`/`compress`/`hash` theorems.

## Changed and renamed statements (1 changed, 1 removed, 1 renamed addition)

Under the 0.2.0 `batch_inv` unification (`M31::batch_inv(xs, out)` renamed to `M31::batch_inv_into(xs, out)`; `M31::batch_inv_in_place(vals, scratch)` renamed to `M31::batch_inv(vals, scratch)`), the two M31 batch-inversion theorems in `Inv.lean` moved to match their Rust names, with unchanged mathematical content:

| File | Declaration | Old statement (`4a47fbe`) | New statement (`0.2.0`) |
|:--|:--|:--|:--|
| `Inv.lean` | `SolmathFields.Correct.m31_batch_inv_correct` | Out-of-place `m31.M31.batch_inv xs out = .ok (ok_b, out')` (`out.len = xs.len`, all nonzero) | In-place `m31.M31.batch_inv xs scratch = .ok (ok_b, xs', scratch')` (`xs.len ≤ scratch.len`, all nonzero, unchanged on `false`) — previously `m31_batch_inv_in_place_correct` |
| `Inv.lean` | `SolmathFields.Correct.m31_batch_inv_in_place_correct` | In-place `m31.M31.batch_inv_in_place xs scratch` | Removed (renamed to `m31_batch_inv_correct`) |
| `Inv.lean` | `SolmathFields.Correct.m31_batch_inv_into_correct` | — | Added (previously `m31_batch_inv_correct`, proving `m31.M31.batch_inv_into xs out`) |

## Added declarations in `0.2.0` (96 total; 55 public-function theorems + 1 renamed + 40 private/helper lemmas)

- `Field.lean` (4): `add_wide_correct`, `sub_wide_correct`, `mul_wide_correct`, `xor_p_val`.
- `Inv.lean` (1): `m31_batch_inv_into_correct`.
- `Sponge.lean` (9): `merkle_leaf_correct`, `merkle_node_correct`, `merkle_root_from_path_correct`, `merkle_verify_path_correct`, plus 5 private helpers.
- `BabyBear.lean` (22): `add_wide_correct`, `sub_wide_correct`, `mul_wide_correct`, `batch_inv_into_correct`, `ext_batch_inv_into_correct`, `wide_{new_eq,coords_eq,from_ext4_correct,to_ext4_correct,from_base_correct,add_correct,sub_correct,neg_correct,mul_correct,square_correct,mul_base_correct}`, plus 6 private helpers.
- `BabyBearPoseidon2.lean` (22): `W16.merkle_{leaf,node,root_from_path,verify_path}_correct`, `W24.merkle_{leaf,node,root_from_path,verify_path}_correct`, plus 14 private helpers.
- `KoalaBear.lean` (4): `add_wide_correct`, `sub_wide_correct`, `mul_wide_correct`, `batch_inv_into_correct`.
- `KoalaBearExt.lean` (18): `batch_inv_into_correct`, `wide_{new,coords,from_ext4,to_ext4,from_base,add,sub,neg,mul,square,mul_base}_correct`, plus 6 private helpers.
- `KoalaBearPoseidon.lean` (16): `W16.merkle_{leaf,node,root_from_path,verify_path}_correct`, `W24.merkle_{leaf,node,root_from_path,verify_path}_correct`, `merkle_root_from_path_generic`, `merkle_verify_path_generic`, plus 6 private helpers.

---

# Lean theorem statement comparison (`ff2d420` to `solmath-fields-final`)

This file compares every `theorem` and `lemma` statement across the 14 proof files in `proofs/lean/` (excluding generated files under `SolmathFields/`) between commit `ff2d420` (679 declarations) and the merged release tree (983 declarations). Across the common declarations, 9 internal helper statements changed, 77 declarations were removed, and 381 declarations were added. Every theorem listed in `proofs/coverage.tsv` at `ff2d420` for functions that remain in the crate remains present with a byte-identical statement; `SolmathFields.Correct.m31_inv_correct` (together with `SolmathFields.Correct.m31_inv_pow`) was removed with the dead `quintic::m31_inv` helper, which `quintic::m31_inv_chain` (`SolmathFields.Correct.m31_inv_chain_correct`) replaced.

## M31 width-24 Poseidon2 headline statements

All three M31 width-24 Poseidon2 theorems are byte-identical in statement to commit `ff2d420`:

- `Poseidon.lean` :: `SolmathFields.Correct.permute_correct` — byte-identical
- `Sponge.lean` :: `SolmathFields.Correct.compress_correct` — byte-identical
- `Sponge.lean` :: `SolmathFields.Correct.hash_correct` — byte-identical

## Changed statements (9)

Every changed statement is an internal helper lemma whose wording shifted because of fused Poseidon2 rounds, the relaxed `sbox` domain, or the revised quintic/decic reduction path.

| File | Declaration | Old statement (`ff2d420`) | New statement |
|:--|:--|:--|:--|
| `BabyBearPoseidon2.lean` | `SolmathFields.Correct.BabyBear.W16.permute_lanes_rep` | <code>theorem permute_lanes_rep {s : Lanes} {z : ℕ → F} (hB : ∀ k &lt; 16, lane s k &lt; p) (h : Rep s z) :<br>    ∃ t, baby_bear.poseidon2.w16.permute_lanes s = .ok t ∧ Rep t (permutation z) ∧ ∀ k &lt; 16, lane t k &lt; p</code> | <code>theorem permute_lanes_rep {s : Lanes} {z : ℕ → F}<br>    (hB : ∀ k &lt; 16, lane s k &lt; 7 * p) (h : Rep s (blockN z)) :<br>    let z_f2 := rounds (fun r =&gt; fullRound (finalC r)) 3<br>      (rounds (fun r =&gt; partialRound (internalC r)) 13<br>        (rounds (fun r =&gt; fullRound (initialC r)) 4 (externalLayer z)))<br>    ∃ t, baby_bear.poseidon2.w16.permute_lanes s = .ok t ∧<br>      Rep t (blockN (fun k =&gt; (z_f2 k + finalC 3 k) ^ 7)) ∧<br>      ∀ k &lt; 16, lane t k &lt; 7 * p</code> |
| `BabyBearPoseidon2.lean` | `SolmathFields.Correct.BabyBear.W24.permute_lanes_rep` | <code>theorem permute_lanes_rep {s : Lanes} {z : ℕ → F} (hB : ∀ k &lt; 24, lane s k &lt; p) (h : Rep s z) :<br>    ∃ t, baby_bear.poseidon2.w24.permute_lanes s = .ok t ∧ Rep t (permutation z) ∧ ∀ k &lt; 24, lane t k &lt; p</code> | <code>theorem permute_lanes_rep {s : Lanes} {z : ℕ → F}<br>    (hB : ∀ k &lt; 24, lane s k &lt; 7 * p) (h : Rep s (blockN z)) :<br>    let z_f2 := rounds (fun r =&gt; fullRound (finalC r)) 3<br>      (rounds (fun r =&gt; partialRound (internalC r)) 21<br>        (rounds (fun r =&gt; fullRound (initialC r)) 4 (externalLayer z)))<br>    ∃ t, baby_bear.poseidon2.w24.permute_lanes s = .ok t ∧<br>      Rep t (blockN (fun k =&gt; (z_f2 k + finalC 3 k) ^ 7)) ∧<br>      ∀ k &lt; 24, lane t k &lt; 7 * p</code> |
| `Decic.lean` | `SolmathFields.Correct.karatsuba_identity` | <code>private theorem karatsuba_identity (a b c d : F5) :<br>    let j := algebraMap F5 G10<br>    j (a * c - b * d) + yG10 * j ((a + b) * (c + d) - a * c - b * d) =<br>      (j a + yG10 * j b) * (j c + yG10 * j d)</code> | <code>private theorem karatsuba_identity (a b c d : F5) :<br>    let j := algebraMap F5 G10<br>    j (a * c - b * d) + yG10 * j ((a + b) * (c + d) - (a * c - b * d) - (b * d + b * d)) =<br>      (j a + yG10 * j b) * (j c + yG10 * j d)</code> |
| `Poseidon.lean` | `SolmathFields.Correct.sbox_ok` | <code>theorem sbox_ok (x : U64) (h : x.val &lt; 2 ^ 31) :<br>    ∃ y, poseidon2.sbox x = .ok y ∧ y.val = x.val ^ 5 % p</code> | <code>theorem sbox_ok (x : U64) :<br>    ∃ y, poseidon2.sbox x = .ok y ∧ y.val = x.val ^ 5 % p</code> |
| `Quintic.lean` | `SolmathFields.Correct.dot_fit` | <code>private theorem dot_fit {x : quintic.Quintic} (hx : Canon5 x) {a b c d e : U32}<br>    (ha : CanonM31 a) (hb : CanonM31 b) (hc : CanonM31 c) (hd : CanonM31 d) (he : CanonM31 e) :<br>    Fits5 (dotRaw x a b c d e) cap5<br>      (dotValue x (absM31 a) (absM31 b) (absM31 c) (absM31 d) (absM31 e))</code> | <code>private theorem dot_fit {x : quintic.Quintic} (hx : Canon5 x) {a b c d e : U32}<br>    (ha : CanonM31 a) (hb : CanonM31 b) (hc : CanonM31 c) (hd : CanonM31 d) (he : CanonM31 e) :<br>    Fits5 (dotRaw x a b c d e) dotCap5<br>      (dotValue x (absM31 a) (absM31 b) (absM31 c) (absM31 d) (absM31 e))</code> |
| `Quintic.lean` | `SolmathFields.Correct.eval5_square` | <code>private theorem eval5_square (a b c d e : F) :<br>    let s := 2 * (b * e + c * d)<br>    let t := 2 * (c * e) + d * d<br>    let u := 2 * (d * e)<br>    let v := e * e<br>    eval5 (a * a + 6 * s) (2 * (a * b) + s + 6 * t) (2 * (a * c) + b * b + t + 6 * u)<br>      (2 * (a * d + b * c) + u + 6 * v) (2 * (a * e + b * d) + c * c + v) = eval5 a b c d e ^ 2</code> | <code>theorem eval5_square (a b c d e : F) :<br>    let s := 2 * (b * e + c * d)<br>    let t := 2 * (c * e) + d * d<br>    let u := 2 * (d * e)<br>    let v := e * e<br>    eval5 (a * a + 6 * s) (2 * (a * b) + s + 6 * t) (2 * (a * c) + b * b + t + 6 * u)<br>      (2 * (a * d + b * c) + u + 6 * v) (2 * (a * e + b * d) + c * c + v) = eval5 a b c d e ^ 2</code> |
| `Quintic.lean` | `SolmathFields.Correct.fold_val` | <code>theorem fold_val (x : U64) : (fold64 x).val = mersenneFold x.val</code> | <code>theorem fold_val (x : U64) : (fold64 x).val = x.val % p</code> |
| `Quintic.lean` | `SolmathFields.Correct.limb_fit` | <code>theorem limb_fit {x : U32} (h : CanonM31 x) :<br>    Fits5 (UScalar.cast .U64 x) 2147483647 (absM31 x)</code> | <code>theorem limb_fit {x : U32} (h : CanonM31 x) :<br>    Fits5 (UScalar.cast .U64 x) 2147483646 (absM31 x)</code> |
| `Quintic.lean` | `SolmathFields.Correct.norm_limb5` | <code>private theorem norm_limb5 (x y : quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y)<br>    (h : absF5 y = adjoint5 (absF5 x)) :<br>    let w := fun i j =&gt; wide5 (q5Limb x i) (q5Limb y j)<br>    let add := U64.wrapping_add<br>    let v := fold64 (add (add (add (w 1 4) (w 2 3)) (w 3 2)) (w 4 1))<br>    ∃ z, quintic.red1 (add (fold64 (w 0 0)) (U64.wrapping_mul 6#u64 v)) = Result.ok z ∧<br>      CanonM31 z ∧ algebraMap F F5 (absM31 z) = absF5 x * adjoint5 (absF5 x)</code> | <code>private theorem norm_limb5 (x y : quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y)<br>    (h : absF5 y = adjoint5 (absF5 x)) :<br>    let w := fun i j =&gt; wide5 (q5Limb x i) (q5Limb y j)<br>    let add := U64.wrapping_add<br>    let v := fold64 (add (add (add (w 1 4) (w 2 3)) (w 3 2)) (w 4 1))<br>    ∃ z, quintic.red1 (add (w 0 0) (U64.wrapping_mul 6#u64 v)) = Result.ok z ∧<br>      CanonM31 z ∧ algebraMap F F5 (absM31 z) = absF5 x * adjoint5 (absF5 x)</code> |

## Removed declarations (77)

The removed declarations comprise 75 internal helper lemmas replaced when Poseidon2 rounds were fused and when quintic/decic arithmetic switched from wide-offset staging to direct modular reduction, plus the two theorems (`m31_inv_pow` and `m31_inv_correct`) for the deleted dead helper `quintic::m31_inv`.

### `BabyBearPoseidon2.lean` (28)

- `SolmathFields.Correct.BabyBear.W16.external_rep`
- `SolmathFields.Correct.BabyBear.W16.full_round_rep`
- `SolmathFields.Correct.BabyBear.W16.full_sbox_ok`
- `SolmathFields.Correct.BabyBear.W16.lane_sum_ok`
- `SolmathFields.Correct.BabyBear.W16.lt_width`
- `SolmathFields.Correct.BabyBear.W16.map_loop`
- `SolmathFields.Correct.BabyBear.W16.mix_blocks_ok`
- `SolmathFields.Correct.BabyBear.W16.mix_columns_ok`
- `SolmathFields.Correct.BabyBear.W16.next`
- `SolmathFields.Correct.BabyBear.W16.not_lt_width`
- `SolmathFields.Correct.BabyBear.W16.partial_round_ok`
- `SolmathFields.Correct.BabyBear.W16.partial_round_rep`
- `SolmathFields.Correct.BabyBear.W16.reduce_lanes_ok`
- `SolmathFields.Correct.BabyBear.W16.rounds_loop`
- `SolmathFields.Correct.BabyBear.W24.external_rep`
- `SolmathFields.Correct.BabyBear.W24.full_round_rep`
- `SolmathFields.Correct.BabyBear.W24.full_sbox_ok`
- `SolmathFields.Correct.BabyBear.W24.lane_sum_ok`
- `SolmathFields.Correct.BabyBear.W24.lt_width`
- `SolmathFields.Correct.BabyBear.W24.map_loop`
- `SolmathFields.Correct.BabyBear.W24.mix_blocks_ok`
- `SolmathFields.Correct.BabyBear.W24.mix_columns_ok`
- `SolmathFields.Correct.BabyBear.W24.next`
- `SolmathFields.Correct.BabyBear.W24.not_lt_width`
- `SolmathFields.Correct.BabyBear.W24.partial_round_ok`
- `SolmathFields.Correct.BabyBear.W24.partial_round_rep`
- `SolmathFields.Correct.BabyBear.W24.reduce_lanes_ok`
- `SolmathFields.Correct.BabyBear.W24.rounds_loop`

### `Decic.lean` (6)

- `SolmathFields.Correct.high_fit`
- `SolmathFields.Correct.low_fit`
- `SolmathFields.Correct.off128_mul`
- `SolmathFields.Correct.off128_mul_add`
- `SolmathFields.Correct.off64_mul`
- `SolmathFields.Correct.off64_mul_add`

### `Inv.lean` (1)

- `SolmathFields.Correct.m31_inv_pow`

### `KoalaBearPoseidon.lean` (28)

- `SolmathFields.Correct.KoalaBearPoseidon.W16.full_sbox_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.lane_sum_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.mix_blocks_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.mix_columns_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.partial_round_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.permute_lanes_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.reduce_lanes_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.sbox_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.full_sbox_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.lane_sum_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.mix_blocks_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.mix_columns_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.partial_round_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.permute_lanes_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.reduce_lanes_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.sbox_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.external_repW`
- `SolmathFields.Correct.KoalaBearPoseidon.full_round_repW`
- `SolmathFields.Correct.KoalaBearPoseidon.full_sbox_generic`
- `SolmathFields.Correct.KoalaBearPoseidon.lane_sum_generic`
- `SolmathFields.Correct.KoalaBearPoseidon.mix_blocks_generic`
- `SolmathFields.Correct.KoalaBearPoseidon.partial_round_generic`
- `SolmathFields.Correct.KoalaBearPoseidon.partial_round_repW`
- `SolmathFields.Correct.KoalaBearPoseidon.permute_generic`
- `SolmathFields.Correct.KoalaBearPoseidon.permute_lanes_generic`
- `SolmathFields.Correct.KoalaBearPoseidon.reduce_lanes_generic`
- `SolmathFields.Correct.KoalaBearPoseidon.rounds_loopW`
- `SolmathFields.Correct.KoalaBearPoseidon.sbox_kernel_ok`

### `Poseidon.lean` (12)

- `SolmathFields.Correct.external_rep`
- `SolmathFields.Correct.full_round_rep`
- `SolmathFields.Correct.full_sbox_ok`
- `SolmathFields.Correct.lane_sum_ok`
- `SolmathFields.Correct.map_loop`
- `SolmathFields.Correct.mix_blocks_ok`
- `SolmathFields.Correct.mix_columns_ok`
- `SolmathFields.Correct.partial_round_ok`
- `SolmathFields.Correct.partial_round_rep`
- `SolmathFields.Correct.permute_lanes_rep`
- `SolmathFields.Correct.reduce_lanes_ok`
- `SolmathFields.Correct.rounds_loop`

### `Quintic.lean` (2)

- `SolmathFields.Correct.m31_dot_loop_correct`
- `SolmathFields.Correct.m31_inv_correct`

## Added declarations (381)

### `BabyBear.lean` (15)

- `SolmathFields.Correct.BabyBear.array_index_mut_copy_range`
- `SolmathFields.Correct.BabyBear.batch_inv_correct`
- `SolmathFields.Correct.BabyBear.eval_poly_correct`
- `SolmathFields.Correct.BabyBear.ext_batch_inv_correct`
- `SolmathFields.Correct.BabyBear.ext_dot_base_correct`
- `SolmathFields.Correct.BabyBear.ext_dot_product_correct`
- `SolmathFields.Correct.BabyBear.ext_eval_poly_correct`
- `SolmathFields.Correct.BabyBear.prod_eq_zero_iff`
- `SolmathFields.Correct.BabyBear.setSlice_bytes16`
- `SolmathFields.Correct.BabyBear.slice_index_mut_take_ok`
- `SolmathFields.Correct.BabyBear.slice_is_empty_eq`
- `SolmathFields.Correct.BabyBear.slice_list_len`
- `SolmathFields.Correct.BabyBear.slice_take_ok`
- `SolmathFields.Correct.BabyBear.slice_update_ok`
- `SolmathFields.Correct.BabyBear.sub_usize_val`

### `BabyBearPoseidon2.lean` (87)

- `SolmathFields.Correct.BabyBear.W16.bind_ok_pair`
- `SolmathFields.Correct.BabyBear.W16.bind_ok_pair2`
- `SolmathFields.Correct.BabyBear.W16.bind_ok_triple`
- `SolmathFields.Correct.BabyBear.W16.block4_inline_ok`
- `SolmathFields.Correct.BabyBear.W16.block4_inline_okK`
- `SolmathFields.Correct.BabyBear.W16.blockN_bound`
- `SolmathFields.Correct.BabyBear.W16.blockN_cast`
- `SolmathFields.Correct.BabyBear.W16.col_to_partial_1_ok`
- `SolmathFields.Correct.BabyBear.W16.col_to_partial_2_ok`
- `SolmathFields.Correct.BabyBear.W16.col_to_partial_3_ok`
- `SolmathFields.Correct.BabyBear.W16.cols_to_partial_ok`
- `SolmathFields.Correct.BabyBear.W16.cols_to_partial_rep`
- `SolmathFields.Correct.BabyBear.W16.cols_to_partial_rounds`
- `SolmathFields.Correct.BabyBear.W16.cols_to_state_ok`
- `SolmathFields.Correct.BabyBear.W16.columnsN_bound`
- `SolmathFields.Correct.BabyBear.W16.columnsN_cast`
- `SolmathFields.Correct.BabyBear.W16.dg0`
- `SolmathFields.Correct.BabyBear.W16.full_sbox_blocks_ok`
- `SolmathFields.Correct.BabyBear.W16.full_step_rep`
- `SolmathFields.Correct.BabyBear.W16.full_step_rounds`
- `SolmathFields.Correct.BabyBear.W16.idxK`
- `SolmathFields.Correct.BabyBear.W16.init_blocks_ok`
- `SolmathFields.Correct.BabyBear.W16.last_partial_and_final0_blocks_ok`
- `SolmathFields.Correct.BabyBear.W16.last_partial_and_final0_blocks_rep`
- `SolmathFields.Correct.BabyBear.W16.last_partial_sbox_ok`
- `SolmathFields.Correct.BabyBear.W16.last_partial_sbox_okK`
- `SolmathFields.Correct.BabyBear.W16.mix_all_cols_ok`
- `SolmathFields.Correct.BabyBear.W16.mix_col_ok`
- `SolmathFields.Correct.BabyBear.W16.mix_col_okK`
- `SolmathFields.Correct.BabyBear.W16.partial_lane_ok`
- `SolmathFields.Correct.BabyBear.W16.partial_lane_okK`
- `SolmathFields.Correct.BabyBear.W16.partial_step_ok`
- `SolmathFields.Correct.BabyBear.W16.partial_step_rep`
- `SolmathFields.Correct.BabyBear.W16.rc_idx`
- `SolmathFields.Correct.BabyBear.W16.rc_idxK`
- `SolmathFields.Correct.BabyBear.W16.sbox_umod_ok`
- `SolmathFields.Correct.BabyBear.W16.state_idx`
- `SolmathFields.Correct.BabyBear.W16.state_idxK`
- `SolmathFields.Correct.BabyBear.W16.state_upd`
- `SolmathFields.Correct.BabyBear.W16.sum_ico_expand`
- `SolmathFields.Correct.BabyBear.W16.table_idxK`
- `SolmathFields.Correct.BabyBear.W16.updK`
- `SolmathFields.Correct.BabyBear.W24.bind_ok_pair`
- `SolmathFields.Correct.BabyBear.W24.bind_ok_pair2`
- `SolmathFields.Correct.BabyBear.W24.bind_ok_triple`
- `SolmathFields.Correct.BabyBear.W24.block4_inline_ok`
- `SolmathFields.Correct.BabyBear.W24.block4_inline_okK`
- `SolmathFields.Correct.BabyBear.W24.blockN_bound`
- `SolmathFields.Correct.BabyBear.W24.blockN_cast`
- `SolmathFields.Correct.BabyBear.W24.col_to_partial_1_ok`
- `SolmathFields.Correct.BabyBear.W24.col_to_partial_2_ok`
- `SolmathFields.Correct.BabyBear.W24.col_to_partial_3_ok`
- `SolmathFields.Correct.BabyBear.W24.cols_to_partial_ok`
- `SolmathFields.Correct.BabyBear.W24.cols_to_partial_rep`
- `SolmathFields.Correct.BabyBear.W24.cols_to_partial_rounds`
- `SolmathFields.Correct.BabyBear.W24.cols_to_state_ok`
- `SolmathFields.Correct.BabyBear.W24.columnsN_bound`
- `SolmathFields.Correct.BabyBear.W24.columnsN_cast`
- `SolmathFields.Correct.BabyBear.W24.dg0`
- `SolmathFields.Correct.BabyBear.W24.full_sbox_blocks_ok`
- `SolmathFields.Correct.BabyBear.W24.full_step_rep`
- `SolmathFields.Correct.BabyBear.W24.full_step_rounds`
- `SolmathFields.Correct.BabyBear.W24.idxK`
- `SolmathFields.Correct.BabyBear.W24.init_blocks_ok`
- `SolmathFields.Correct.BabyBear.W24.last_partial_and_final0_blocks_ok`
- `SolmathFields.Correct.BabyBear.W24.last_partial_and_final0_blocks_rep`
- `SolmathFields.Correct.BabyBear.W24.last_partial_sbox_ok`
- `SolmathFields.Correct.BabyBear.W24.last_partial_sbox_okK`
- `SolmathFields.Correct.BabyBear.W24.mix_all_cols_ok`
- `SolmathFields.Correct.BabyBear.W24.mix_col_ok`
- `SolmathFields.Correct.BabyBear.W24.mix_col_okK`
- `SolmathFields.Correct.BabyBear.W24.partial_lane_ok`
- `SolmathFields.Correct.BabyBear.W24.partial_lane_okK`
- `SolmathFields.Correct.BabyBear.W24.partial_lanes_hi_ok`
- `SolmathFields.Correct.BabyBear.W24.partial_lanes_lo_ok`
- `SolmathFields.Correct.BabyBear.W24.partial_lanes_mid_ok`
- `SolmathFields.Correct.BabyBear.W24.partial_step_ok`
- `SolmathFields.Correct.BabyBear.W24.partial_step_rep`
- `SolmathFields.Correct.BabyBear.W24.rc_idx`
- `SolmathFields.Correct.BabyBear.W24.rc_idxK`
- `SolmathFields.Correct.BabyBear.W24.sbox_umod_ok`
- `SolmathFields.Correct.BabyBear.W24.state_idx`
- `SolmathFields.Correct.BabyBear.W24.state_idxK`
- `SolmathFields.Correct.BabyBear.W24.state_upd`
- `SolmathFields.Correct.BabyBear.W24.sum_ico_expand`
- `SolmathFields.Correct.BabyBear.W24.table_idxK`
- `SolmathFields.Correct.BabyBear.W24.updK`

### `Decic.lean` (14)

- `SolmathFields.Correct.decic_diff_fit`
- `SolmathFields.Correct.decic_hi_fit`
- `SolmathFields.Correct.decic_lo_fit`
- `SolmathFields.Correct.decic_s_fit`
- `SolmathFields.Correct.off3_mul`
- `SolmathFields.Correct.p_cast_zero`
- `SolmathFields.Correct.q5_make0`
- `SolmathFields.Correct.q5_make1`
- `SolmathFields.Correct.q5_make2`
- `SolmathFields.Correct.q5_make3`
- `SolmathFields.Correct.q5_make4`
- `SolmathFields.Correct.shl1_u32_val`
- `SolmathFields.Correct.six_fit_2p`
- `SolmathFields.Correct.sum_of_squares_correct`

### `Field.lean` (17)

- `SolmathFields.Correct.dot4_step`
- `SolmathFields.Correct.f_usize_add`
- `SolmathFields.Correct.f_usize_sub`
- `SolmathFields.Correct.horner_step`
- `SolmathFields.Correct.m31_dot_product_correct`
- `SolmathFields.Correct.m31_eval_poly_correct`
- `SolmathFields.Correct.m31_getD_drop`
- `SolmathFields.Correct.m31_getD_take`
- `SolmathFields.Correct.m31_slice_drop`
- `SolmathFields.Correct.m31_slice_drop_val`
- `SolmathFields.Correct.m31_slice_idx`
- `SolmathFields.Correct.m31_slice_idx_k`
- `SolmathFields.Correct.m31_slice_take`
- `SolmathFields.Correct.m31_sum_correct`
- `SolmathFields.Correct.sum16_ok`
- `SolmathFields.Correct.sum_range_add`
- `SolmathFields.Correct.sum_range_lt`

### `Inv.lean` (19)

- `SolmathFields.Correct.batch_inv_prefixes_correct`
- `SolmathFields.Correct.inv_slice_idx`
- `SolmathFields.Correct.inv_slice_imu`
- `SolmathFields.Correct.inv_slice_upd`
- `SolmathFields.Correct.m31_batch_inv_correct`
- `SolmathFields.Correct.m31_batch_inv_in_place_correct`
- `SolmathFields.Correct.m31_five_non_sq`
- `SolmathFields.Correct.m31_neg1_non_sq`
- `SolmathFields.Correct.m31_pow2_correct`
- `SolmathFields.Correct.m31_square_correct`
- `SolmathFields.Correct.m31_sum_sq_eq_zero`
- `SolmathFields.Correct.mul_mod_step`
- `SolmathFields.Correct.prefProd_eq_zero_iff`
- `SolmathFields.Correct.pref_mul_suff`
- `SolmathFields.Correct.qm31_norm_eq_zero`
- `SolmathFields.Correct.qm31_try_inv_correct`
- `SolmathFields.Correct.suff_cons`
- `SolmathFields.Correct.usize_add_eq`
- `SolmathFields.Correct.usize_sub_eq`

### `KoalaBear.lean` (14)

- `SolmathFields.Correct.KoalaBear.P64_ok`
- `SolmathFields.Correct.KoalaBear.P64_val`
- `SolmathFields.Correct.KoalaBear.batch_inv_correct`
- `SolmathFields.Correct.KoalaBear.eval_poly_correct`
- `SolmathFields.Correct.KoalaBear.pbKB`
- `SolmathFields.Correct.KoalaBear.prod_eq_zero_iffKB`
- `SolmathFields.Correct.KoalaBear.remP`
- `SolmathFields.Correct.KoalaBear.slice_index_mut_take_ok`
- `SolmathFields.Correct.KoalaBear.slice_is_empty_eq`
- `SolmathFields.Correct.KoalaBear.slice_take_ok`
- `SolmathFields.Correct.KoalaBear.slice_update_ok`
- `SolmathFields.Correct.KoalaBear.sub_usize_val`
- `SolmathFields.Correct.KoalaBear.umodP_val`
- `SolmathFields.Correct.KoalaBear.val_zeroKB`

### `KoalaBearExt.lean` (13)

- `SolmathFields.Correct.KoalaBearExt.array_index_mut_copy_rangeKB`
- `SolmathFields.Correct.KoalaBearExt.batch_inv_correct`
- `SolmathFields.Correct.KoalaBearExt.canon_ltKB`
- `SolmathFields.Correct.KoalaBearExt.canon_makeKB`
- `SolmathFields.Correct.KoalaBearExt.dot_base_correct`
- `SolmathFields.Correct.KoalaBearExt.dot_product_correct`
- `SolmathFields.Correct.KoalaBearExt.embed_extHornerCoordsKB`
- `SolmathFields.Correct.KoalaBearExt.eval_poly_correct`
- `SolmathFields.Correct.KoalaBearExt.nat_to_fieldKB`
- `SolmathFields.Correct.KoalaBearExt.setSlice_bytes16KB`
- `SolmathFields.Correct.KoalaBearExt.slice_list_lenKB`
- `SolmathFields.Correct.KoalaBearExt.to_le_bytes_eq`
- `SolmathFields.Correct.KoalaBearExt.u32_to_fieldKB`

### `KoalaBearPoseidon.lean` (131)

- `SolmathFields.Correct.KoalaBearPoseidon.W16.impl_block_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.impl_columns_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.impl_ext_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.impl_full_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.impl_partial_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.impl_perm_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W16.impl_rounds_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.bind_ok_pair`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.bind_ok_pair2`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.bind_ok_triple`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.block4_inline_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.block4_inline_okK`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.blockN_impl_bound`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.blockN_impl_cast`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.cast_mod`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.col_to_partial_1_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.col_to_partial_2_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.col_to_partial_3_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.cols_to_partial_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.cols_to_partial_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.cols_to_partial_rounds`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.cols_to_state_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.columnsN_bound`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.columnsN_cast`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.con_lt`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.dg0`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.full_sbox_blocks_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.full_step_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.full_step_rounds`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.idx`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.idxK`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.index_ok_impl`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.init_blocks_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.last_partial_and_final0_blocks_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.last_partial_and_final0_blocks_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.last_partial_sbox_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.last_partial_sbox_okK`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.len`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.loop_spec_impl`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.mix_all_cols_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.mix_col_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.mix_col_okK`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.modp`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.p64_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.p64_val`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.partial_lane_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.partial_lane_okK`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.partial_step_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.partial_step_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.permute_correct`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.permute_lanes_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.rc_idx`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.rc_idxK`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.sbox_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.sbox_umod_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.state_idx`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.state_idxK`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.state_upd`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.sum_ico_expand`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.table_idxK`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.upd`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.updK`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.update_ok_impl`
- `SolmathFields.Correct.KoalaBearPoseidon.W16Impl.width`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.impl_block_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.impl_columns_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.impl_ext_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.impl_full_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.impl_partial_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.impl_perm_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W24.impl_rounds_eq`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.bind_ok_pair`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.bind_ok_pair2`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.bind_ok_triple`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.block4_inline_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.block4_inline_okK`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.blockN_impl_bound`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.blockN_impl_cast`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.cast_mod`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.col_to_partial_1_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.col_to_partial_2_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.col_to_partial_3_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.cols_to_partial_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.cols_to_partial_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.cols_to_partial_rounds`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.cols_to_state_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.columnsN_bound`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.columnsN_cast`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.con_lt`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.dg0`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.full_sbox_blocks_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.full_step_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.full_step_rounds`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.idx`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.idxK`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.index_ok_impl`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.init_blocks_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.last_partial_and_final0_blocks_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.last_partial_and_final0_blocks_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.last_partial_sbox_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.last_partial_sbox_okK`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.len`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.loop_spec_impl`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.mix_all_cols_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.mix_col_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.mix_col_okK`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.modp`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.p64_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.p64_val`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.partial_lane_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.partial_lane_okK`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.partial_lanes_hi_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.partial_lanes_lo_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.partial_lanes_mid_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.partial_step_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.partial_step_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.permute_correct`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.permute_lanes_rep`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.rc_idx`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.rc_idxK`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.sbox_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.sbox_umod_ok`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.state_idx`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.state_idxK`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.state_upd`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.sum_ico_expand`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.table_idxK`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.upd`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.updK`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.update_ok_impl`
- `SolmathFields.Correct.KoalaBearPoseidon.W24Impl.width`

### `Poseidon.lean` (49)

- `SolmathFields.Correct.add_col_reduce_init_partial_rep`
- `SolmathFields.Correct.add_col_store_rep`
- `SolmathFields.Correct.arr_idx_getD`
- `SolmathFields.Correct.block4_ok`
- `SolmathFields.Correct.carry_col_lt`
- `SolmathFields.Correct.carry_of_blockN`
- `SolmathFields.Correct.colLen`
- `SolmathFields.Correct.col_idx`
- `SolmathFields.Correct.col_upd`
- `SolmathFields.Correct.con_idx`
- `SolmathFields.Correct.final0_lt`
- `SolmathFields.Correct.full_round_canon_rep`
- `SolmathFields.Correct.full_round_carry_rep`
- `SolmathFields.Correct.init_external_rep`
- `SolmathFields.Correct.internal_lt`
- `SolmathFields.Correct.k2Val_lt`
- `SolmathFields.Correct.k2_g0_ok`
- `SolmathFields.Correct.k2_g1_ok`
- `SolmathFields.Correct.k2_g2_ok`
- `SolmathFields.Correct.k2_g3_ok`
- `SolmathFields.Correct.k2_g4_ok`
- `SolmathFields.Correct.k2_lane_step`
- `SolmathFields.Correct.k2_pair_scalars`
- `SolmathFields.Correct.partialRound_two`
- `SolmathFields.Correct.partial_k2_lanes_ok`
- `SolmathFields.Correct.partial_k2_last_ok`
- `SolmathFields.Correct.partial_rounds_k2_rep`
- `SolmathFields.Correct.pow2_31`
- `SolmathFields.Correct.pow2_mod31`
- `SolmathFields.Correct.restN_4`
- `SolmathFields.Correct.restN_5`
- `SolmathFields.Correct.restN_lt`
- `SolmathFields.Correct.restN_split`
- `SolmathFields.Correct.restN_step4`
- `SolmathFields.Correct.rounds_one`
- `SolmathFields.Correct.rounds_succ`
- `SolmathFields.Correct.rw4_ok`
- `SolmathFields.Correct.rw5_ok`
- `SolmathFields.Correct.sbox_small_ok`
- `SolmathFields.Correct.shl64_core`
- `SolmathFields.Correct.shr64_1`
- `SolmathFields.Correct.shr_pow2`
- `SolmathFields.Correct.sum_cols_ok`
- `SolmathFields.Correct.uncurry_pair`
- `SolmathFields.Correct.weightN_4`
- `SolmathFields.Correct.weightN_5`
- `SolmathFields.Correct.weightN_lt`
- `SolmathFields.Correct.weightN_split`
- `SolmathFields.Correct.weightN_step4`

### `Qm31.lean` (1)

- `SolmathFields.Correct.qm31_square_correct`

### `Quintic.lean` (21)

- `SolmathFields.Correct.cn_add64`
- `SolmathFields.Correct.cn_add_usize`
- `SolmathFields.Correct.cn_mul64`
- `SolmathFields.Correct.cn_sub64`
- `SolmathFields.Correct.eval5_m31_dot_step1`
- `SolmathFields.Correct.eval5_m31_dot_step4`
- `SolmathFields.Correct.fold_fit_p`
- `SolmathFields.Correct.fold_lt_p`
- `SolmathFields.Correct.fold_residue`
- `SolmathFields.Correct.lazy5_intro`
- `SolmathFields.Correct.m31_dot_limb_block`
- `SolmathFields.Correct.m31_dot_loop0_correct`
- `SolmathFields.Correct.m31_dot_loop1_correct`
- `SolmathFields.Correct.m31_inv_chain_correct`
- `SolmathFields.Correct.quintic_mul_double_correct`
- `SolmathFields.Correct.quintic_mul_lazy_correct`
- `SolmathFields.Correct.rem_p_eq`
- `SolmathFields.Correct.self_add_fit`
- `SolmathFields.Correct.shl31_u32_val`
- `SolmathFields.Correct.six_fit_p`
- `SolmathFields.Correct.widen_lazy`
