import SolmathFields.Funs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result

/-! ## Machine arithmetic -/

abbrev p : ℕ := 2147483647

abbrev pU : U64 := 2147483647#u64

theorem p64_ok : m31.lanes.P64 = .ok pU := by
  unfold m31.lanes.P64 m31.P; rfl

theorem p64_val : pU.val = p := rfl

theorem uncurry_pair {α β γ : Type} (f : α → β → γ) (a : α) (b : β) :
    Aeneas.Std.uncurry f (a, b) = f a b := rfl

theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def, UScalarTy.U64_numBits_eq]

theorem sizeU : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq with
  | inl h => rw [h]
  | inr h => rw [h]; decide

theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by
  have h := x.hBounds; rwa [UScalarTy.U32_numBits_eq] at h

theorem cast64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_trans x.bv.isLt (by decide))

theorem cast32 {x : U64} (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

theorem castU32 {x : Usize} (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

theorem add64 {a b : U64} (h : a.val + b.val < 2 ^ 64) :
    (core.num.U64.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.U64.wrapping_add_val_eq, size64]; exact Nat.mod_eq_of_lt h

theorem mul64 {a b : U64} (h : a.val * b.val < 2 ^ 64) :
    (core.num.U64.wrapping_mul a b).val = a.val * b.val := by
  rw [core.num.U64.wrapping_mul_val_eq, size64]; exact Nat.mod_eq_of_lt h

theorem sub64 {a b : U64} (h : b.val ≤ a.val) :
    (core.num.U64.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.U64.wrapping_sub_val_eq, size64]
  have ha : a.val < 2 ^ 64 := by have h1 := a.hBounds; rwa [UScalarTy.U64_numBits_eq] at h1
  rw [show a.val + (2 ^ 64 - b.val) = (a.val - b.val) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem shl64 {a : U64} {n : U32} (hn : n.val < 64) (h : a.val * 2 ^ n.val < 2 ^ 64) :
    (U64.wrapping_shl a n).val = a.val * 2 ^ n.val := by
  simp only [U64.wrapping_shl, UScalar.wrapping_shl, UScalar.val, UScalarTy.U64_numBits_eq]
  change (a.bv <<< (n.val % 64)).toNat = a.val * 2 ^ n.val
  rw [Nat.mod_eq_of_lt hn, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt h

theorem shl64_core {a : U64} {n : U32} (hn : n.val < 64) (h : a.val * 2 ^ n.val < 2 ^ 64) :
    (core.num.U64.wrapping_shl a n).val = a.val * 2 ^ n.val :=
  shl64 hn h

theorem shr64_1 (a : U64) : (U64.wrapping_shr a 1#u32).val = a.val / 2 := by
  simp only [U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, UScalarTy.U64_numBits_eq]
  change (a.bv >>> (1 % 64)).toNat = a.bv.toNat / 2
  rw [show (1 : ℕ) % 64 = 1 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]

theorem dbl64 {a : U64} (h : 2 * a.val < 2 ^ 64) : (U64.wrapping_shl a 1#u32).val = 2 * a.val := by
  have := shl64 (a := a) (n := 1#u32) (by decide) (by change a.val * 2 ^ 1 < _; omega)
  rw [this]; change a.val * 2 ^ 1 = _; omega

theorem addU {a b : Usize} (h : a.val + b.val < 2 ^ 32) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le h sizeU)

theorem subU {a b : Usize} (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.Usize.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact a.hBounds
  rw [show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `x % P` never fails and is the remainder. -/
theorem modp (x : U64) : ∃ r : U64, (x % pU) = Result.ok r ∧ r.val = x.val % p := by
  have hspec := @UScalar.rem_spec .U64 x pU (by rw [p64_val]; decide)
  obtain ⟨r, hr, hv⟩ : ∃ r : U64, (x % pU) = Result.ok r ∧ r.val = x.val % pU.val := by
    cases h : (x % pU) with
    | ret r => rw [h] at hspec; exact ⟨r, rfl, by simpa [Aeneas.Std.WP.spec_ok] using hspec⟩
    | vis e k => rw [h] at hspec; cases e; simp at hspec
    | div => rw [h] at hspec; simp [Aeneas.Std.WP.spec_div] at hspec
  exact ⟨r, hr, by rw [hv, p64_val]⟩

/-! ## Lanes, columns and loops -/

abbrev Lanes := Array U64 24#usize
abbrev Cols := Array U64 4#usize

/-- The integer in lane `k` (zero past the end). -/
def lane (s : Lanes) (k : ℕ) : ℕ := (s.val.getD k 0#u64).val

/-- The integer in column accumulator `c` (zero past the end). -/
def colVal (col : Cols) (c : ℕ) : ℕ := (col.val.getD c 0#u64).val

theorem len (s : Lanes) : s.val.length = 24 := by have h := s.property; simp

theorem colLen (col : Cols) : col.val.length = 4 := by have h := col.property; simp

theorem index_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; omega)) := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (a.val[i.val]'hlt)
  rw [List.getElem?_eq_getElem hlt]

theorem update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (hi : i.val < n.val) :
    ∃ a' : Array α n, Array.update a i x = .ok a' ∧ a'.val = a.val.set i.val x := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.update
  have hget : a[i]? = some (a.val[i.val]'hlt) := by
    change a.val[i.val]? = some (a.val[i.val]'hlt)
    exact List.getElem?_eq_getElem hlt
  rw [hget]
  exact ⟨_, rfl, Array.from_val _ _⟩

theorem idx (s : Lanes) (i : Usize) (h : i.val < 24) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = lane s i.val := by
  refine ⟨_, index_ok s i h, ?_⟩
  unfold lane
  rw [List.getD_eq_getElem _ _ (by rw [len]; exact h)]

theorem upd (s : Lanes) (i : Usize) (v : U64) (h : i.val < 24) :
    ∃ s' : Lanes, Array.update s i v = .ok s' ∧
      ∀ k, lane s' k = if k = i.val then v.val else lane s k := by
  obtain ⟨s', h1, h2⟩ := update_ok s i v h
  refine ⟨s', h1, fun k => ?_⟩
  unfold lane
  rw [h2]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, len]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem col_idx (col : Cols) (i : Usize) (h : i.val < 4) :
    ∃ x, Array.index_usize col i = .ok x ∧ x.val = colVal col i.val := by
  refine ⟨_, index_ok col i h, ?_⟩
  unfold colVal
  rw [List.getD_eq_getElem _ _ (by rw [colLen]; exact h)]

theorem col_upd (col : Cols) (i : Usize) (v : U64) (h : i.val < 4) :
    ∃ col' : Cols, Array.update col i v = .ok col' ∧
      ∀ c, colVal col' c = if c = i.val then v.val else colVal col c := by
  obtain ⟨col', h1, h2⟩ := update_ok col i v h
  refine ⟨col', h1, fun c => ?_⟩
  unfold colVal
  rw [h2]
  by_cases hc : c = i.val
  · subst hc
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, colLen]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hc]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hc)]

/-- A loop whose counter reaches its end in `n` steps. -/
theorem loop_spec {α β : Type} (body : α → Result (ControlFlow α β))
    (I : ℕ → α → Prop) (Q : β → Prop)
    (step : ∀ n x, I (n + 1) x → ∃ x', body x = .ok (.cont x') ∧ I n x')
    (last : ∀ x, I 0 x → ∃ y, body x = .ok (.done y) ∧ Q y) :
    ∀ n x, I n x → ∃ y, loop body x = .ok y ∧ Q y := by
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain ⟨y, hb, hq⟩ := last x hx
    exact ⟨y, by rw [loop.eq_1, hb, bind_ok], hq⟩
  | succ n ih =>
    intro x hx
    obtain ⟨x', hb, hx'⟩ := step n x hx
    obtain ⟨y, hl, hq⟩ := ih x' hx'
    exact ⟨y, by rw [loop.eq_1, hb, bind_ok]; exact hl, hq⟩


abbrev F := ZMod p

theorem cast_mod (n : ℕ) : ((n % p : ℕ) : F) = n := ZMod.natCast_mod n p

end SolmathFields.Correct
