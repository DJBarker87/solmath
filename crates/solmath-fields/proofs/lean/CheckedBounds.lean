import CheckedOps

/-! Inclusive intervals for the intermediate values of the four-coordinate
product. Each operation yields a rewrite rule and the interval for the next
operation. -/
namespace CheckedOps
open Aeneas Aeneas.Std Aeneas.Std.Result

def Between (x : U64) (l u : Nat) : Prop := l ≤ x.val ∧ x.val ≤ u

variable {x y : U64} {a b c d : Nat}

theorem plus (hx : Between x a b) (hy : Between y c d) (h : b + d < 2^64) :
    x + y = ok (U64.wrapping_add x y) ∧ Between (U64.wrapping_add x y) (a+c) (b+d) := by
  have hv := lt_of_le_of_lt (Nat.add_le_add hx.2 hy.2) h
  refine ⟨checkedAdd x y hv, ?_⟩
  unfold Between
  rw [U64.wrapping_add_val_eq, UScalar.size_def, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hv]
  exact ⟨Nat.add_le_add hx.1 hy.1, Nat.add_le_add hx.2 hy.2⟩

theorem times (hx : Between x a b) (hy : Between y c d) (h : b * d < 2^64) :
    x * y = ok (U64.wrapping_mul x y) ∧ Between (U64.wrapping_mul x y) (a*c) (b*d) := by
  have hv := lt_of_le_of_lt (Nat.mul_le_mul hx.2 hy.2) h
  refine ⟨checkedMul x y hv, ?_⟩
  unfold Between
  rw [U64.wrapping_mul_val_eq, UScalar.size_def, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hv]
  exact ⟨Nat.mul_le_mul hx.1 hy.1, Nat.mul_le_mul hx.2 hy.2⟩

theorem minus (hx : Between x a b) (hy : Between y c d) (h : d ≤ a) :
    x - y = ok (U64.wrapping_sub x y) ∧ Between (U64.wrapping_sub x y) (a-d) (b-c) := by
  have hv := hy.2.trans (h.trans hx.1)
  refine ⟨checkedSub x y hv, ?_⟩
  have hb := x.hBounds
  unfold Between at *
  rw [U64.wrapping_sub_val_eq, UScalar.size_def,
    show x.val + (2 ^ UScalarTy.U64.numBits - y.val) =
      x.val - y.val + 2 ^ UScalarTy.U64.numBits by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

end CheckedOps

#print axioms CheckedOps.plus
#print axioms CheckedOps.times
#print axioms CheckedOps.minus
