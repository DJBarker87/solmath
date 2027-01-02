import SolmathFields.Funs
import SolmathHash.Funs

/-! # Definitional bridge from `SolmathHash.solmath_fields.*` to `SolmathFields.*`

`solmath-hash` is translated transparently with `--include solmath_fields`, so
every `solmath-fields` constant and function it calls appears in
`SolmathHash/Funs.lean` with the exact same Lean body as in
`SolmathFields/Funs.lean`. This module proves exact equality for every shared
dependency symbol (46 declarations, zero duplicated helpers) so the proved
`SolmathFields` theorems apply directly to `solmath-hash` without opaque
externals or axioms.
-/

set_option autoImplicit false

namespace SolmathHash.DepBridge

theorem m31_P : SolmathHash.solmath_fields.m31.P = SolmathFields.m31.P := by
  unfold SolmathHash.solmath_fields.m31.P SolmathFields.m31.P; rfl

theorem m31_P64 : SolmathHash.solmath_fields.m31.lanes.P64 = SolmathFields.m31.lanes.P64 := by
  unfold SolmathHash.solmath_fields.m31.lanes.P64 SolmathFields.m31.lanes.P64
  rw [m31_P]

theorem m31_clone :
    SolmathHash.solmath_fields.m31.M31.Insts.CoreCloneClone.clone =
      SolmathFields.m31.M31.Insts.CoreCloneClone.clone := rfl

theorem m31_Clone :
    SolmathHash.solmath_fields.m31.M31.Insts.CoreCloneClone =
      SolmathFields.m31.M31.Insts.CoreCloneClone := rfl

theorem m31_ZERO : SolmathHash.solmath_fields.m31.M31.ZERO = SolmathFields.m31.M31.ZERO := by
  unfold SolmathHash.solmath_fields.m31.M31.ZERO SolmathFields.m31.M31.ZERO; rfl

theorem m31_ONE : SolmathHash.solmath_fields.m31.M31.ONE = SolmathFields.m31.M31.ONE := by
  unfold SolmathHash.solmath_fields.m31.M31.ONE SolmathFields.m31.M31.ONE; rfl

theorem m31_reduce :
    SolmathHash.solmath_fields.m31.M31.reduce = SolmathFields.m31.M31.reduce := by
  funext x
  unfold SolmathHash.solmath_fields.m31.M31.reduce SolmathFields.m31.M31.reduce
  rw [m31_P64]

theorem m31_get :
    SolmathHash.solmath_fields.m31.M31.get = SolmathFields.m31.M31.get := rfl

theorem m31_add :
    SolmathHash.solmath_fields.m31.M31.add = SolmathFields.m31.M31.add := by
  funext a b
  unfold SolmathHash.solmath_fields.m31.M31.add SolmathFields.m31.M31.add
  rw [m31_P64, m31_reduce]

theorem baby_bear_P :
    SolmathHash.solmath_fields.baby_bear.P = SolmathFields.baby_bear.P := by
  unfold SolmathHash.solmath_fields.baby_bear.P SolmathFields.baby_bear.P; rfl

theorem baby_bear_P64 :
    SolmathHash.solmath_fields.baby_bear.lanes.P64 = SolmathFields.baby_bear.lanes.P64 := by
  unfold SolmathHash.solmath_fields.baby_bear.lanes.P64 SolmathFields.baby_bear.lanes.P64
  rw [baby_bear_P]

theorem baby_bear_clone :
    SolmathHash.solmath_fields.baby_bear.BabyBear.Insts.CoreCloneClone.clone =
      SolmathFields.baby_bear.BabyBear.Insts.CoreCloneClone.clone := rfl

theorem baby_bear_Clone :
    SolmathHash.solmath_fields.baby_bear.BabyBear.Insts.CoreCloneClone =
      SolmathFields.baby_bear.BabyBear.Insts.CoreCloneClone := rfl

theorem baby_bear_ZERO :
    SolmathHash.solmath_fields.baby_bear.BabyBear.ZERO = SolmathFields.baby_bear.BabyBear.ZERO := by
  unfold SolmathHash.solmath_fields.baby_bear.BabyBear.ZERO SolmathFields.baby_bear.BabyBear.ZERO; rfl

theorem baby_bear_ONE :
    SolmathHash.solmath_fields.baby_bear.BabyBear.ONE = SolmathFields.baby_bear.BabyBear.ONE := by
  unfold SolmathHash.solmath_fields.baby_bear.BabyBear.ONE SolmathFields.baby_bear.BabyBear.ONE; rfl

theorem baby_bear_reduce :
    SolmathHash.solmath_fields.baby_bear.BabyBear.reduce = SolmathFields.baby_bear.BabyBear.reduce := by
  funext x
  unfold SolmathHash.solmath_fields.baby_bear.BabyBear.reduce SolmathFields.baby_bear.BabyBear.reduce
  rw [baby_bear_P64]

theorem baby_bear_get :
    SolmathHash.solmath_fields.baby_bear.BabyBear.get = SolmathFields.baby_bear.BabyBear.get := rfl

theorem baby_bear_add :
    SolmathHash.solmath_fields.baby_bear.BabyBear.add = SolmathFields.baby_bear.BabyBear.add := by
  funext a b
  unfold SolmathHash.solmath_fields.baby_bear.BabyBear.add SolmathFields.baby_bear.BabyBear.add
  rw [baby_bear_P64, baby_bear_reduce]

theorem koala_bear_P :
    SolmathHash.solmath_fields.koala_bear.P = SolmathFields.koala_bear.P := by
  unfold SolmathHash.solmath_fields.koala_bear.P SolmathFields.koala_bear.P; rfl

theorem koala_bear_P64 :
    SolmathHash.solmath_fields.koala_bear.lanes.P64 = SolmathFields.koala_bear.lanes.P64 := by
  unfold SolmathHash.solmath_fields.koala_bear.lanes.P64 SolmathFields.koala_bear.lanes.P64
  rw [koala_bear_P]

theorem koala_bear_clone :
    SolmathHash.solmath_fields.koala_bear.KoalaBear.Insts.CoreCloneClone.clone =
      SolmathFields.koala_bear.KoalaBear.Insts.CoreCloneClone.clone := rfl

theorem koala_bear_Clone :
    SolmathHash.solmath_fields.koala_bear.KoalaBear.Insts.CoreCloneClone =
      SolmathFields.koala_bear.KoalaBear.Insts.CoreCloneClone := rfl

theorem koala_bear_ZERO :
    SolmathHash.solmath_fields.koala_bear.KoalaBear.ZERO = SolmathFields.koala_bear.KoalaBear.ZERO := by
  unfold SolmathHash.solmath_fields.koala_bear.KoalaBear.ZERO SolmathFields.koala_bear.KoalaBear.ZERO; rfl

theorem koala_bear_ONE :
    SolmathHash.solmath_fields.koala_bear.KoalaBear.ONE = SolmathFields.koala_bear.KoalaBear.ONE := by
  unfold SolmathHash.solmath_fields.koala_bear.KoalaBear.ONE SolmathFields.koala_bear.KoalaBear.ONE; rfl

theorem koala_bear_reduce :
    SolmathHash.solmath_fields.koala_bear.KoalaBear.reduce = SolmathFields.koala_bear.KoalaBear.reduce := by
  funext x
  unfold SolmathHash.solmath_fields.koala_bear.KoalaBear.reduce SolmathFields.koala_bear.KoalaBear.reduce
  rw [koala_bear_P64]

theorem koala_bear_get :
    SolmathHash.solmath_fields.koala_bear.KoalaBear.get = SolmathFields.koala_bear.KoalaBear.get := rfl

theorem koala_bear_add :
    SolmathHash.solmath_fields.koala_bear.KoalaBear.add = SolmathFields.koala_bear.KoalaBear.add := by
  funext a b
  unfold SolmathHash.solmath_fields.koala_bear.KoalaBear.add SolmathFields.koala_bear.KoalaBear.add
  rw [koala_bear_P64, koala_bear_reduce]

theorem goldilocks_P :
    SolmathHash.solmath_fields.goldilocks.P = SolmathFields.goldilocks.P := by
  unfold SolmathHash.solmath_fields.goldilocks.P SolmathFields.goldilocks.P; rfl

theorem goldilocks_EPS :
    SolmathHash.solmath_fields.goldilocks.lanes.EPS = SolmathFields.goldilocks.lanes.EPS := by
  unfold SolmathHash.solmath_fields.goldilocks.lanes.EPS SolmathFields.goldilocks.lanes.EPS; rfl

theorem goldilocks_add_raw :
    SolmathHash.solmath_fields.goldilocks.lanes.add_raw = SolmathFields.goldilocks.lanes.add_raw := by
  funext a b
  unfold SolmathHash.solmath_fields.goldilocks.lanes.add_raw SolmathFields.goldilocks.lanes.add_raw
  rw [goldilocks_P]

theorem goldilocks_sub_raw :
    SolmathHash.solmath_fields.goldilocks.lanes.sub_raw = SolmathFields.goldilocks.lanes.sub_raw := by
  funext a b
  unfold SolmathHash.solmath_fields.goldilocks.lanes.sub_raw SolmathFields.goldilocks.lanes.sub_raw
  rw [goldilocks_P]

theorem goldilocks_mul_wide :
    SolmathHash.solmath_fields.goldilocks.lanes.mul_wide = SolmathFields.goldilocks.lanes.mul_wide := by
  funext a b
  unfold SolmathHash.solmath_fields.goldilocks.lanes.mul_wide SolmathFields.goldilocks.lanes.mul_wide
  rw [goldilocks_EPS]

theorem goldilocks_square_wide :
    SolmathHash.solmath_fields.goldilocks.lanes.square_wide = SolmathFields.goldilocks.lanes.square_wide := by
  funext a
  unfold SolmathHash.solmath_fields.goldilocks.lanes.square_wide SolmathFields.goldilocks.lanes.square_wide
  rw [goldilocks_EPS]

theorem goldilocks_reduce_wide :
    SolmathHash.solmath_fields.goldilocks.lanes.reduce_wide = SolmathFields.goldilocks.lanes.reduce_wide := by
  funext lo hi
  unfold SolmathHash.solmath_fields.goldilocks.lanes.reduce_wide SolmathFields.goldilocks.lanes.reduce_wide
  rw [goldilocks_EPS, goldilocks_P]

theorem goldilocks_reduce_wide_lazy :
    SolmathHash.solmath_fields.goldilocks.lanes.reduce_wide_lazy = SolmathFields.goldilocks.lanes.reduce_wide_lazy := by
  funext lo hi
  unfold SolmathHash.solmath_fields.goldilocks.lanes.reduce_wide_lazy SolmathFields.goldilocks.lanes.reduce_wide_lazy
  rw [goldilocks_EPS, goldilocks_P]

theorem goldilocks_mul_raw :
    SolmathHash.solmath_fields.goldilocks.lanes.mul_raw = SolmathFields.goldilocks.lanes.mul_raw := by
  funext a b
  unfold SolmathHash.solmath_fields.goldilocks.lanes.mul_raw SolmathFields.goldilocks.lanes.mul_raw
  rw [goldilocks_mul_wide, goldilocks_reduce_wide]

theorem goldilocks_mul_lazy :
    SolmathHash.solmath_fields.goldilocks.lanes.mul_lazy = SolmathFields.goldilocks.lanes.mul_lazy := by
  funext a b
  unfold SolmathHash.solmath_fields.goldilocks.lanes.mul_lazy SolmathFields.goldilocks.lanes.mul_lazy
  rw [goldilocks_mul_wide, goldilocks_reduce_wide_lazy]

theorem goldilocks_square_lazy :
    SolmathHash.solmath_fields.goldilocks.lanes.square_lazy = SolmathFields.goldilocks.lanes.square_lazy := by
  funext a
  unfold SolmathHash.solmath_fields.goldilocks.lanes.square_lazy SolmathFields.goldilocks.lanes.square_lazy
  rw [goldilocks_square_wide, goldilocks_reduce_wide_lazy]

theorem goldilocks_clone :
    SolmathHash.solmath_fields.goldilocks.Goldilocks.Insts.CoreCloneClone.clone =
      SolmathFields.goldilocks.Goldilocks.Insts.CoreCloneClone.clone := rfl

theorem goldilocks_Clone :
    SolmathHash.solmath_fields.goldilocks.Goldilocks.Insts.CoreCloneClone =
      SolmathFields.goldilocks.Goldilocks.Insts.CoreCloneClone := rfl

theorem goldilocks_ZERO :
    SolmathHash.solmath_fields.goldilocks.Goldilocks.ZERO = SolmathFields.goldilocks.Goldilocks.ZERO := by
  unfold SolmathHash.solmath_fields.goldilocks.Goldilocks.ZERO SolmathFields.goldilocks.Goldilocks.ZERO; rfl

theorem goldilocks_ONE :
    SolmathHash.solmath_fields.goldilocks.Goldilocks.ONE = SolmathFields.goldilocks.Goldilocks.ONE := by
  unfold SolmathHash.solmath_fields.goldilocks.Goldilocks.ONE SolmathFields.goldilocks.Goldilocks.ONE; rfl

theorem goldilocks_from_canonical :
    SolmathHash.solmath_fields.goldilocks.Goldilocks.from_canonical =
      SolmathFields.goldilocks.Goldilocks.from_canonical := rfl

theorem goldilocks_reduce :
    SolmathHash.solmath_fields.goldilocks.Goldilocks.reduce = SolmathFields.goldilocks.Goldilocks.reduce := by
  funext x
  unfold SolmathHash.solmath_fields.goldilocks.Goldilocks.reduce SolmathFields.goldilocks.Goldilocks.reduce
  rw [goldilocks_P]

theorem goldilocks_get :
    SolmathHash.solmath_fields.goldilocks.Goldilocks.get = SolmathFields.goldilocks.Goldilocks.get := rfl

theorem goldilocks_add :
    SolmathHash.solmath_fields.goldilocks.Goldilocks.add = SolmathFields.goldilocks.Goldilocks.add := by
  funext a b
  unfold SolmathHash.solmath_fields.goldilocks.Goldilocks.add SolmathFields.goldilocks.Goldilocks.add
  rw [goldilocks_add_raw]

end SolmathHash.DepBridge
