import Field

/-! # Lemmas shared by the BabyBear, KoalaBear and further Mersenne-31 proofs -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace SolmathFields.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result

/-! ## Evaluation lemmas -/

/-- The remainder by a nonzero divisor, as a pure function. -/
def umod (x y : U64) : U64 := ⟨BitVec.umod x.bv y.bv⟩

theorem umod_val (x y : U64) : (umod x y).val = x.val % y.val := by
  change (x.bv % y.bv).toNat = x.bv.toNat % y.bv.toNat
  exact BitVec.toNat_umod

theorem rem_eq (x y : U64) (h : y.val ≠ 0) : (x % y : Result U64) = Result.ok (umod x y) := by
  change UScalar.rem x y = _
  unfold UScalar.rem
  simp [h, umod]

theorem idxD {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize a i = .ok (a.val.getD i.val default) := by
  rw [index_ok a i h, List.getD_eq_getElem]

theorem ix0 {α : Type} [Inhabited α] (a : Array α 4#usize) : Array.index_usize a 0#usize = .ok (a.val.getD 0 default) :=
  idxD a _ (by decide)
theorem ix1 {α : Type} [Inhabited α] (a : Array α 4#usize) : Array.index_usize a 1#usize = .ok (a.val.getD 1 default) :=
  idxD a _ (by decide)
theorem ix2 {α : Type} [Inhabited α] (a : Array α 4#usize) : Array.index_usize a 2#usize = .ok (a.val.getD 2 default) :=
  idxD a _ (by decide)
theorem ix3 {α : Type} [Inhabited α] (a : Array α 4#usize) : Array.index_usize a 3#usize = .ok (a.val.getD 3 default) :=
  idxD a _ (by decide)

theorem u32v (x : U32) : x.val < 2 ^ 32 := u32_lt x
theorem u64v (x : U64) : x.val < 2 ^ 64 := by have h := x.hBounds; rwa [UScalarTy.U64_numBits_eq] at h

theorem cast32v (x : U64) : (UScalar.cast .U32 x).val = x.val % 2 ^ 32 := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]

/-- The simp set that turns a straight-line kernel into a natural-number expression. -/
theorem wadd (x y : U64) : (core.num.U64.wrapping_add x y).val = (x.val + y.val) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_add_val_eq, size64]
theorem wmul (x y : U64) : (core.num.U64.wrapping_mul x y).val = (x.val * y.val) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_mul_val_eq, size64]
theorem wsub (x y : U64) : (core.num.U64.wrapping_sub x y).val = (x.val + (2 ^ 64 - y.val)) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_sub_val_eq, size64]

/-- Limb `k` of a four-limb array (zero past the end). -/
def lb (a : Array U32 4#usize) (k : ℕ) : ℕ := (a.val.getD k default).val

theorem lb0 (a b c d : U32) : lb (Array.make 4#usize [a, b, c, d]) 0 = a.val := rfl
theorem lb1 (a b c d : U32) : lb (Array.make 4#usize [a, b, c, d]) 1 = b.val := rfl
theorem lb2 (a b c d : U32) : lb (Array.make 4#usize [a, b, c, d]) 2 = c.val := rfl
theorem lb3 (a b c d : U32) : lb (Array.make 4#usize [a, b, c, d]) 3 = d.val := rfl

theorem getD_lb (a : Array U32 4#usize) (k : ℕ) : (a.val.getD k default).val = lb a k := rfl

/-- `u32::from_le_bytes` inverts `u32::to_le_bytes`. -/
theorem u32_bytes_roundtrip (x : U32) : core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val, core.num.U32.from_le_bytes, BitVec.toNat_cast]
  have e : List.map U8.bv (core.num.U32.to_le_bytes x).val = x.bv.toLEBytes := by
    simp only [core.num.U32.to_le_bytes, Array.from_val, List.map_map]
    exact List.map_id _
  rw [congrArg (fun l => (BitVec.fromLEBytes l).toNat) e]
  simp only [BitVec.fromLEBytes_toLEBytes (show UScalarTy.U32.numBits % 8 = 0 by decide), BitVec.toNat_cast]

theorem slice_idx_ok {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok (s.val.getD i.val default) := by
  unfold Slice.index_usize
  have h1 : s[i]? = some (s.val.getD i.val default) := by
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rw [h1]

theorem slice_idx_k {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (k : ℕ) (hk : i.val = k)
    (h : k < s.val.length) : Slice.index_usize s i = .ok (s.val.getD k default) := by
  rw [← hk]; exact slice_idx_ok s i (by omega)

theorem slice_drop_ok {α : Type} (s : Slice α) (k : Usize) (h : k.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s { start := k } =
      .ok (s.drop k) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Slice.length, h, ↓reduceIte]

theorem slice_drop_val {α : Type} (s : Slice α) (k : Usize) : (s.drop k).val = s.val.drop k.val := by
  simp [Slice.drop]

end SolmathFields.Correct
