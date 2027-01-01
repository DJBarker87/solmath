import Aeneas

/-! A checked operation agrees with the wrapping operation when the operand
bounds below hold. A left shift checks the distance, even when high bits of
the operand are discarded. -/
namespace CheckedOps
open Aeneas Aeneas.Std Aeneas.Std.Result

theorem checkedAdd {ty} (x y : UScalar ty) (h : x.val + y.val < 2 ^ ty.numBits) :
    x + y = ok (UScalar.wrapping_add x y) := by
  change UScalar.tryMk ty (x.val + y.val) = _
  simp only [UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, decide_eq_true h,
    ↓reduceDIte, ofOption]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq, UScalar.wrapping_add_val_eq, UScalar.size_def, Nat.mod_eq_of_lt h]

theorem checkedMul (x y : U64) (h : x.val * y.val < 2 ^ 64) :
    x * y = ok (U64.wrapping_mul x y) := by
  change UScalar.tryMk .U64 (x.val * y.val) = _
  change x.val * y.val < 2 ^ UScalarTy.U64.numBits at h
  simp only [UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, decide_eq_true h,
    ↓reduceDIte, ofOption]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq, U64.wrapping_mul_val_eq, UScalar.size_def, Nat.mod_eq_of_lt h]

theorem checkedSub {ty} (x y : UScalar ty) (h : y.val ≤ x.val) :
    x - y = ok (UScalar.wrapping_sub x y) := by
  change UScalar.sub x y = _
  rw [UScalar.sub, ite_eq_right (Nat.not_lt.mpr h)]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  have hx := x.hBounds
  rw [UScalar.wrapping_sub_val_eq, UScalar.size_def,
    show x.val + (2 ^ ty.numBits - y.val) = x.val - y.val + 2 ^ ty.numBits by omega,
    Nat.add_mod_right]
  exact BitVec.toNat_ofNat _ _

theorem shiftL (x : U64) (n : U32) (h : n.val < 64) :
    x <<< n = lift (U64.wrapping_shl x n) := by
  change UScalar.shiftLeft x n.val = _
  simp only [lift, UScalar.shiftLeft, U64.wrapping_shl, UScalar.wrapping_shl,
    UScalarTy.U64_numBits_eq, ite_eq_left h, Nat.mod_eq_of_lt h]

theorem shiftR (x : U64) (n : U32) (h : n.val < 64) :
    x >>> n = lift (U64.wrapping_shr x n) := by
  change UScalar.shiftRight x n.val = _
  simp only [lift, UScalar.shiftRight, U64.wrapping_shr, UScalar.wrapping_shr,
    UScalarTy.U64_numBits_eq, ite_eq_left h, Nat.mod_eq_of_lt h]

end CheckedOps

namespace CheckedOps
open Aeneas Aeneas.Std Aeneas.Std.Result

theorem indexAdd (i k : Usize) (h : i.val + k.val < UScalar.size .Usize) :
    i + k = ok (Usize.wrapping_add i k) :=
  checkedAdd i k (by rwa [UScalar.size_def] at h)

theorem indexSub (i k : Usize) (h : k.val ≤ i.val) :
    i - k = ok (Usize.wrapping_sub i k) :=
  checkedSub i k h

theorem indexLt (i : Usize) : i.val < UScalar.size .Usize := by
  rw [UScalar.size_def]
  exact i.hBounds

theorem limitBound (n : Usize) (h : 4 ≤ n.val) :
    (Usize.wrapping_sub n 3#usize).val + 3 < UScalar.size .Usize := by
  have hn := indexLt n
  rw [Usize.wrapping_sub_val_eq]
  change (n.val + (UScalar.size .Usize - 3)) % UScalar.size .Usize + 3 < _
  rw [show n.val + (UScalar.size .Usize - 3) = n.val - 3 + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

end CheckedOps

#print axioms CheckedOps.checkedAdd
#print axioms CheckedOps.checkedMul
#print axioms CheckedOps.checkedSub
#print axioms CheckedOps.shiftL
#print axioms CheckedOps.shiftR
#print axioms CheckedOps.indexAdd
#print axioms CheckedOps.indexSub
#print axioms CheckedOps.indexLt
#print axioms CheckedOps.limitBound
