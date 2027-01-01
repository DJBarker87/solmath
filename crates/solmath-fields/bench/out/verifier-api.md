# Aspis verifier field API mapping (`aspis-core` to `solmath-fields` 0.1.0)

This inventory records every item in `crates/aspis-core/src/field.rs`, `crates/aspis-core/src/field/quintic.rs`, `crates/aspis-core/src/field/decic.rs`, and `crates/aspis-core/src/field/wide_exact.rs` (after `proofs/v2/foldpin/overlay_foldpin.py`) that verifier code outside those field modules uses.

The V2 on-chain verifier (`programs/r1-cost-probe` route `ASQ2` -> `r1_pool_adapter_w24` -> `f5w24_one_tx` -> `f5w24_verify` -> `f5w24_weights` -> `f5w24_terminal` -> `f5w24_poseidon` -> `f5w24_copy` -> `f5w24_types`, plus `fast_domain`, `r0/domain`, `poseidon24`, `spend`, and `f5_field`) operates over `M31`, `Quintic`, and `Decic`, with one `CM31` complex multiplication in `fast_domain::fibre_point`. Legacy V1 code compiled alongside the V2 route in the same workspace uses `CM31`, `QM31`, and `WideExact`.

## Summary

| category | items | public already | made public by this job | added by this job | no equivalent (stays in Aspis) |
|:--|--:|--:|--:|--:|--:|
| `M31` and base prime (`field.rs`) | 20 | 13 | 0 | 1 | 6 |
| `Quintic` (`field/quintic.rs`) | 58 | 46 | 12 | 0 | 0 |
| `Decic` (`field/decic.rs`) | 28 | 28 | 0 | 0 | 0 |
| Legacy V1 / domain helpers (`CM31`, `QM31`, `WideExact`, batch inverse, `CodeField`) | 11 | 1 | 0 | 0 | 10 |
| **Total** | **117** | **88** | **12** | **1** | **16** |

Of the 12 items made public in `solmath_fields::quintic`, 8 are functions (`fold_m31`, `red1`, `red_u64`, `Quintic::mul_raw`, `Quintic::mul_lazy`, `Quintic::mul_double`, `frob_apply`, `inv_f`) and 4 are constants (`P_U64`, `P_U32`, `FROB1`, `FROB2`). The 1 item added is `M31::double`, a one-line composition `self.add(self)` of the already proved `M31::add`.

## `M31` and base prime (`crates/aspis-core/src/field.rs`)

| `aspis-core` item | `solmath-fields` item | status |
|:--|:--|:--|
| `field::P` (`u32 = 0x7fff_ffff`) | `solmath_fields::P` | public already |
| `field::M31` (`Clone, Copy, PartialEq, Eq, Debug, Default`) | `solmath_fields::M31` | public already (tuple field `.0` stays `pub(crate)` to enforce `< P`; construct via `M31::new` / `M31::reduce` and read via `M31::get`) |
| `M31::ZERO` | `M31::ZERO` | public already |
| `M31::ONE` | `M31::ONE` | public already |
| `M31::add` | `M31::add` | public already |
| `M31::sub` | `M31::sub` | public already |
| `M31::neg` | `M31::neg` | public already |
| `M31::mul` | `M31::mul` | public already |
| `M31::double` | `M31::double` | added by this job (`pub const fn double(self) -> Self { self.add(self) }`; used in `f5w24_one_tx` and `fast_domain`) |
| `M31::reduce_u62` | `M31::reduce` | public already (`M31::reduce` reduces any `u64` in one `mod64`, strictly covering `< 2^62`) |
| `M31::reduce_u64` | `M31::reduce` | public already |
| `M31::inv` (panics on zero) | `M31::try_inv` | public already (panic-free equivalent returning `Option<M31>`) |
| `M31::from_le_bytes` | `M31::from_le_bytes` | public already |
| `M31::to_le_bytes` | `M31::to_le_bytes` | public already |
| `M31_HALF`, `M31_QUARTER` | — | no equivalent (stays in Aspis; unused by V2 `f5w24` and expressible in `const` via `M31::reduce`) |
| `M31::half` | — | no equivalent (stays in Aspis; legacy V1 only, unused by V2 `f5w24`) |
| `M31::mul_pow2` | — | no equivalent (stays in Aspis; legacy V1 only, unused by V2 `f5w24`) |
| `M31::pow` | — | no equivalent (stays in Aspis; legacy V1 / `r0::scalar` only, unused on-chain by V2 `f5w24`) |
| `M31::is_zero` | — | no equivalent (stays in Aspis; V2 checks `x == M31::ZERO`) |
| `M31::reduce_u128` | — | no equivalent (stays in Aspis; legacy V1 only, unused by V2 `f5w24`) |

## `Quintic` (`crates/aspis-core/src/field/quintic.rs` after `overlay_foldpin.py`)

| `aspis-core` item | `solmath-fields` item | status |
|:--|:--|:--|
| `quintic::P_U64` | `quintic::P_U64` | made public by this job |
| `quintic::P_U32` | `quintic::P_U32` | made public by this job |
| `quintic::fold_m31` | `quintic::fold_m31` | made public by this job |
| `quintic::red1` | `quintic::red1` | made public by this job |
| `quintic::red_u64` | `quintic::red_u64` | made public by this job |
| `quintic::Quintic` (`pub [u32; 5]`, `Clone, Copy, Debug, Default, PartialEq, Eq`) | `quintic::Quintic` (re-exported as `solmath_fields::Quintic`) | public already |
| `Quintic::ZERO` | `Quintic::ZERO` | public already |
| `Quintic::ONE` | `Quintic::ONE` | public already |
| `Quintic::X` | `Quintic::X` | public already |
| `Quintic::from_m31` | `Quintic::from_m31` | public already |
| `Quintic::from_limbs` | `Quintic::from_limbs` | public already |
| `Quintic::to_limbs` | `Quintic::to_limbs` | public already |
| `Quintic::from_le_bytes` | `Quintic::from_le_bytes` | public already |
| `Quintic::to_le_bytes` | `Quintic::to_le_bytes` | public already |
| `Quintic::write_le_bytes` | `Quintic::write_le_bytes` | public already |
| `Quintic::add` | `Quintic::add` | public already |
| `Quintic::sub` | `Quintic::sub` | public already |
| `Quintic::neg` | `Quintic::neg` | public already |
| `Quintic::double` | `Quintic::double` | public already |
| `Quintic::mul_m31` | `Quintic::mul_m31` | public already |
| `Quintic::mul_raw` | `Quintic::mul_raw` | made public by this job |
| `Quintic::mul_lazy` (from `overlay_foldpin.py`) | `Quintic::mul_lazy` | made public by this job |
| `Quintic::mul_double` | `Quintic::mul_double` | made public by this job |
| `Quintic::mul` | `Quintic::mul` | public already |
| `Quintic::mul_add` | `Quintic::mul_add` | public already |
| `Quintic::square` | `Quintic::square` | public already |
| `Quintic::pow5` | `Quintic::pow5` | public already |
| `Quintic::pow` | `Quintic::pow` | public already |
| `Quintic::add_m31` | `Quintic::add_m31` | public already |
| `Quintic::try_inv` | `Quintic::try_inv` | public already |
| `quintic::Prepared` (`pub value: Quintic`, `Clone, Copy`) | `quintic::Prepared` | public already |
| `Prepared::new` | `Prepared::new` | public already |
| `Prepared::mul` | `Prepared::mul` | public already |
| `Prepared::mul_add` | `Prepared::mul_add` | public already |
| `quintic::pack_base4` | `quintic::pack_base4` | public already |
| `quintic::DenseDot` (`Clone, Copy`) | `quintic::DenseDot` | public already |
| `DenseDot::new` | `DenseDot::new` | public already |
| `DenseDot::push` | `DenseDot::push` | public already |
| `DenseDot::finish` | `DenseDot::finish` | public already |
| `quintic::ScalarDot` (`Clone, Copy`) | `quintic::ScalarDot` | public already |
| `ScalarDot::new` | `ScalarDot::new` | public already |
| `ScalarDot::push` | `ScalarDot::push` | public already |
| `ScalarDot::finish` | `ScalarDot::finish` | public already |
| `quintic::m31_dot` | `quintic::m31_dot` | public already |
| `quintic::sum_products3_prepared` | `quintic::sum_products3_prepared` | public already |
| `quintic::sum_products2` | `quintic::sum_products2` | public already |
| `quintic::sum_products3` | `quintic::sum_products3` | public already |
| `quintic::sum_products4` | `quintic::sum_products4` | public already |
| `quintic::FROB1` | `quintic::FROB1` | made public by this job |
| `quintic::FROB2` | `quintic::FROB2` | made public by this job |
| `quintic::frob_apply` | `quintic::frob_apply` | made public by this job |
| `quintic::inv_f` | `quintic::inv_f` | made public by this job |
| `quintic::m31_inv` (unused outside `quintic.rs`) | `M31::try_inv` | public already (`quintic::m31_inv` was removed as dead code in `e11a767`; callers use `M31::try_inv`) |
| `quintic::QuinticCirclePoint` (`pub x`, `pub y`, `Clone, Copy, Debug, Default, PartialEq, Eq`) | `quintic::QuinticCirclePoint` | public already |
| `quintic::double_x_f` | `quintic::double_x_f` | public already |
| `quintic::circle_point_from_param_f` | `quintic::circle_point_from_param_f` | public already |
| `quintic::ordinary_sample_f` | `quintic::ordinary_sample_f` | public already |
| `quintic::gamma_sample_f` | `quintic::gamma_sample_f` | public already |

## `Decic` (`crates/aspis-core/src/field/decic.rs`)

| `aspis-core` item | `solmath-fields` item | status |
|:--|:--|:--|
| `decic::Decic` (`pub lo`, `pub hi`, `Clone, Copy, Debug, Default, PartialEq, Eq`) | `decic::Decic` (re-exported as `solmath_fields::Decic`) | public already |
| `Decic::ZERO` | `Decic::ZERO` | public already |
| `Decic::ONE` | `Decic::ONE` | public already |
| `Decic::Y` | `Decic::Y` | public already |
| `Decic::new` | `Decic::new` | public already |
| `Decic::from_f` | `Decic::from_f` | public already |
| `Decic::from_m31` | `Decic::from_m31` | public already |
| `Decic::from_le_bytes` | `Decic::from_le_bytes` | public already |
| `Decic::to_le_bytes` | `Decic::to_le_bytes` | public already |
| `Decic::add` | `Decic::add` | public already |
| `Decic::add_f` | `Decic::add_f` | public already |
| `Decic::sub` | `Decic::sub` | public already |
| `Decic::sub_f` | `Decic::sub_f` | public already |
| `Decic::neg` | `Decic::neg` | public already |
| `Decic::double` | `Decic::double` | public already |
| `Decic::mul_m31` | `Decic::mul_m31` | public already |
| `Decic::mul_f` | `Decic::mul_f` | public already |
| `Decic::mul_f_add` | `Decic::mul_f_add` | public already |
| `Decic::mul` | `Decic::mul` | public already |
| `Decic::mul_add` | `Decic::mul_add` | public already |
| `Decic::square` | `Decic::square` | public already |
| `Decic::try_inv` | `Decic::try_inv` | public already |
| `decic::DenseDotGF` (`impl Default`) | `decic::DenseDotGF` (`impl Default`) | public already |
| `DenseDotGF::new` | `DenseDotGF::new` | public already |
| `DenseDotGF::push` | `DenseDotGF::push` | public already |
| `DenseDotGF::finish` | `DenseDotGF::finish` | public already |
| `decic::ordinary_sample_g` | `decic::ordinary_sample_g` | public already |
| `decic::gamma_sample_g` | `decic::gamma_sample_g` | public already |

## Legacy V1 and Aspis-local items (stay in Aspis)

None of the `QM31` or `WideExact` items below are called by the V2 `f5w24` verifier (`f5_field.rs` aliases `QM31 = Quintic`). `CM31` is called in V2 only by `fast_domain::fibre_point` (one complex multiplication of two circle-domain table entries) and `r0::domain::fibre_point` (used on host/prover).

| `aspis-core` item | `solmath-fields` item | status |
|:--|:--|:--|
| `field::CM31` (`new, mul, pow, ...`) | — | no equivalent (stays in Aspis; `solmath-fields` 0.1.0 has no standalone `CM31` type; `fast_domain` can keep a local two-`M31` circle multiplication built on `solmath_fields::M31`) |
| `field::QM31` (`c0/c1` nested `CM31` fields, `from_cm31`, `mul_cm31`, `mul_add`, `half`, `pow`, `inv`, `is_zero`, `from_le_bytes(&[u8])`, `write_le_bytes(&mut [u8])`) | `solmath_fields::Qm31` (core arithmetic and `[u8; 16]` codecs only) | no equivalent for the `CM31`-structured layout and V1 helpers (stays in Aspis; legacy V1 only) |
| `field::PreparedQm31Multiplier` (`new`, `mul`) | — | no equivalent (stays in Aspis; legacy V1 only) |
| `field::PreparedQm31Cm31Weights` (`new`, `geometric`) | — | no equivalent (stays in Aspis; legacy V1 only) |
| `field::qm31_sum_products*`, `qm31_add_sum_products3_prepared`, `qm31_dot6_prepared`, `qm31_m31_sum_products3` | — | no equivalent (stays in Aspis; legacy V1 only) |
| `field::qm31_pack_base4`, `qm31_power_table`, `qm31_evaluate_degree72_*` | — | no equivalent (stays in Aspis; legacy V1 only) |
| `field::qm31_cm31_dot*`, `qm31_m31_dot*`, `qm31_dot`, `qm31_dot3`, `qm31_circle_to_line_fold4` | — | no equivalent (stays in Aspis; legacy V1 only) |
| `field::m31_batch_inverse` | `M31::batch_inv` / `M31::batch_inv_in_place` | public already (panic-free equivalent returning `bool`; legacy V1 only) |
| `field::m31_batch_inverse_with`, `cm31_batch_inverse`, `cm31_batch_inverse_with` | — | no equivalent (stays in Aspis; legacy V1 only) |
| `field::WideExact` (`wide_exact.rs`, degree-8 extension `QM31[v]/(v^2 - u)`) | — | no equivalent (stays in Aspis; legacy V1 only) |
| `r0::scalar::CodeField` impls for `M31` and `Quintic` | — | no equivalent (stays in Aspis; Aspis-local trait in `r0/scalar.rs`, implementable directly for `solmath_fields::{M31, Quintic}`) |
