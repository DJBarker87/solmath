import SolmathFields.Funs
import SolmathHash.Funs

/-! # Definitional bridge from `SolmathHash.solmath_fields.*` to `SolmathFields.*`

`solmath-hash` is translated transparently with `--include solmath_fields`, so
every `solmath-fields` constant and function it calls appears in
`SolmathHash/Funs.lean` with the exact same Lean body as in
`SolmathFields/Funs.lean`. This module proves exact equality for every shared
dependency symbol so the proved `SolmathFields` theorems apply directly to
`solmath-hash` without opaque externals or axioms.
-/

set_option autoImplicit false

namespace SolmathHash.DepBridge

theorem m31_P : SolmathHash.solmath_fields.m31.P = SolmathFields.m31.P := by
  unfold SolmathHash.solmath_fields.m31.P SolmathFields.m31.P; rfl

theorem m31_P64 : SolmathHash.solmath_fields.m31.P64 = SolmathFields.m31.P64 := by
  unfold SolmathHash.solmath_fields.m31.P64 SolmathFields.m31.P64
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
    SolmathHash.solmath_fields.baby_bear.P64 = SolmathFields.baby_bear.P64 := by
  unfold SolmathHash.solmath_fields.baby_bear.P64 SolmathFields.baby_bear.P64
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
    SolmathHash.solmath_fields.koala_bear.P64 = SolmathFields.koala_bear.P64 := by
  unfold SolmathHash.solmath_fields.koala_bear.P64 SolmathFields.koala_bear.P64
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

theorem goldilocks_add_raw :
    SolmathHash.solmath_fields.goldilocks.add_raw = SolmathFields.goldilocks.add_raw := by
  funext a b
  unfold SolmathHash.solmath_fields.goldilocks.add_raw SolmathFields.goldilocks.add_raw
  rw [goldilocks_P]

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

theorem p2_m31_P64 :
    SolmathHash.poseidon2.m31.P64 = SolmathFields.m31.P64 := by
  unfold SolmathHash.poseidon2.m31.P64 SolmathFields.m31.P64
  rw [m31_P]

theorem p2_bb16_P64 :
    SolmathHash.poseidon2.baby_bear.w16.P64 = SolmathFields.baby_bear.P64 := by
  unfold SolmathHash.poseidon2.baby_bear.w16.P64 SolmathFields.baby_bear.P64
  rw [baby_bear_P]

theorem p2_bb24_P64 :
    SolmathHash.poseidon2.baby_bear.w24.P64 = SolmathFields.baby_bear.P64 := by
  unfold SolmathHash.poseidon2.baby_bear.w24.P64 SolmathFields.baby_bear.P64
  rw [baby_bear_P]

theorem p2_kb16_P64 :
    SolmathHash.poseidon2.koala_bear.w16.P64 = SolmathFields.koala_bear.P64 := by
  unfold SolmathHash.poseidon2.koala_bear.w16.P64 SolmathFields.koala_bear.P64
  rw [koala_bear_P]

theorem p2_kb24_P64 :
    SolmathHash.poseidon2.koala_bear.w24.P64 = SolmathFields.koala_bear.P64 := by
  unfold SolmathHash.poseidon2.koala_bear.w24.P64 SolmathFields.koala_bear.P64
  rw [koala_bear_P]

theorem p2_gl_EPS :
    SolmathHash.poseidon2.goldilocks.EPS = SolmathFields.goldilocks.EPS := by
  unfold SolmathHash.poseidon2.goldilocks.EPS SolmathFields.goldilocks.EPS; rfl

theorem p2_gl_add_raw :
    SolmathHash.poseidon2.goldilocks.add_raw = SolmathFields.goldilocks.add_raw := by
  funext a b
  unfold SolmathHash.poseidon2.goldilocks.add_raw SolmathFields.goldilocks.add_raw
  rw [goldilocks_P]

theorem p2_gl_sub_raw :
    SolmathHash.poseidon2.goldilocks.sub_raw = SolmathFields.goldilocks.sub_raw := by
  funext a b
  unfold SolmathHash.poseidon2.goldilocks.sub_raw SolmathFields.goldilocks.sub_raw
  rw [goldilocks_P]

theorem p2_gl_mul_wide :
    SolmathHash.poseidon2.goldilocks.mul_wide = SolmathFields.goldilocks.mul_wide := by
  funext a b
  unfold SolmathHash.poseidon2.goldilocks.mul_wide SolmathFields.goldilocks.mul_wide
  rw [p2_gl_EPS]

theorem p2_gl_square_wide :
    SolmathHash.poseidon2.goldilocks.square_wide = SolmathFields.goldilocks.square_wide := by
  funext a
  unfold SolmathHash.poseidon2.goldilocks.square_wide SolmathFields.goldilocks.square_wide
  rw [p2_gl_EPS]

theorem p2_gl_reduce_wide :
    SolmathHash.poseidon2.goldilocks.reduce_wide = SolmathFields.goldilocks.reduce_wide := by
  funext lo hi
  unfold SolmathHash.poseidon2.goldilocks.reduce_wide SolmathFields.goldilocks.reduce_wide
  rw [p2_gl_EPS, goldilocks_P]

theorem p2_gl_reduce_wide_lazy :
    SolmathHash.poseidon2.goldilocks.reduce_wide_lazy = SolmathFields.goldilocks.reduce_wide_lazy := by
  funext lo hi
  unfold SolmathHash.poseidon2.goldilocks.reduce_wide_lazy SolmathFields.goldilocks.reduce_wide_lazy
  rw [p2_gl_EPS, goldilocks_P]

theorem p2_gl_mul_raw :
    SolmathHash.poseidon2.goldilocks.mul_raw = SolmathFields.goldilocks.mul_raw := by
  funext a b
  unfold SolmathHash.poseidon2.goldilocks.mul_raw SolmathFields.goldilocks.mul_raw
  rw [p2_gl_mul_wide, p2_gl_reduce_wide]

theorem p2_gl_mul_lazy :
    SolmathHash.poseidon2.goldilocks.mul_lazy = SolmathFields.goldilocks.mul_lazy := by
  funext a b
  unfold SolmathHash.poseidon2.goldilocks.mul_lazy SolmathFields.goldilocks.mul_lazy
  rw [p2_gl_mul_wide, p2_gl_reduce_wide_lazy]

theorem p2_gl_square_lazy :
    SolmathHash.poseidon2.goldilocks.square_lazy = SolmathFields.goldilocks.square_lazy := by
  funext a
  unfold SolmathHash.poseidon2.goldilocks.square_lazy SolmathFields.goldilocks.square_lazy
  rw [p2_gl_square_wide, p2_gl_reduce_wide_lazy]

end SolmathHash.DepBridge
