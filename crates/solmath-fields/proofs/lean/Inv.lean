import Field
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.FieldTheory.Finite.Basic

/-! # `M31::try_inv` and `quintic::m31_inv` compute the inverse in `ZMod (2^31 - 1)` -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result

/-- `2^31 - 1` is prime (Lucas–Lehmer at exponent 31). -/
theorem prime_p : Nat.Prime p := by
  rw [show p = mersenne 31 by norm_num [mersenne]]
  exact lucas_lehmer_sufficiency 31 (by norm_num) (by norm_num)

instance : Fact (Nat.Prime p) := ⟨prime_p⟩

theorem pu64 : quintic.P_U64 = pU := by unfold quintic.P_U64; rfl

/-- `quintic::m31_mul_fast` is multiplication modulo `p` on canonical inputs. -/
theorem mul_fast_correct (a b : m31.M31) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : m31.M31, quintic.m31_mul_fast a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val * b.val := by
  unfold quintic.m31_mul_fast quintic.red1
  rw [pu64]
  obtain ⟨y, hy, vy⟩ := modp (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  have B : a.val * b.val < 2 ^ 64 := lt_trans (Nat.mul_lt_mul'' ha hb) (by decide)
  have wm : (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val * b.val := by
    rw [U64.wrapping_mul_val_eq, size64, cast64, cast64]; exact Nat.mod_eq_of_lt B
  have By : y.val < p := by rw [vy]; exact Nat.mod_lt _ (by decide)
  simp only [lift, bind_ok, hy]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [cast32 (lt_trans By (by decide))]; exact By
  · rw [cast32 (lt_trans By (by decide)), vy, wm, cast_mod, Nat.cast_mul]

/-- `quintic::m31_sqn a n` squares `n` times. -/
theorem sqn_correct (a : m31.M31) (n : Usize) (ha : a.val < p) :
    ∃ r : m31.M31, quintic.m31_sqn a n = .ok r ∧ r.val < p ∧ (r.val : F) = (a.val : F) ^ (2 ^ n.val) := by
  unfold quintic.m31_sqn quintic.m31_sqn_loop
  let I := fun k (x : m31.M31 × Usize) => x.2.val ≤ n.val ∧ k = n.val - x.2.val ∧ x.1.val < p ∧
      (x.1.val : F) = (a.val : F) ^ (2 ^ x.2.val)
  have step : ∀ k x, I (k + 1) x → ∃ x', quintic.m31_sqn_loop.body n x.1 x.2 = .ok (.cont x') ∧ I k x' := by
    rintro k ⟨x, i⟩ ⟨hle, hk, hx, vx⟩
    dsimp only at hle hk hx vx ⊢
    have hi : i < n := by change i.val < n.val; omega
    obtain ⟨r, er, Br, Vr⟩ := mul_fast_correct x x hx hx
    have hs : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def]
      have hb := n.hBounds
      exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
    refine ⟨(r, Usize.wrapping_add i 1#usize), ?_, ?_⟩
    · unfold quintic.m31_sqn_loop.body
      simp only [hi, ↓reduceIte, er, lift, bind_ok]
    · refine ⟨by dsimp only; omega, by dsimp only; omega, Br, ?_⟩
      dsimp only
      rw [Vr, vx, hs, pow_succ, pow_mul, sq]
  have last : ∀ x, I 0 x → ∃ y, quintic.m31_sqn_loop.body n x.1 x.2 = .ok (.done y) ∧
      (y.val < p ∧ (y.val : F) = (a.val : F) ^ (2 ^ n.val)) := by
    rintro ⟨x, i⟩ ⟨hle, hk, hx, vx⟩
    dsimp only at hle hk hx vx ⊢
    have hi : ¬ i < n := by change ¬ i.val < n.val; omega
    have e : i.val = n.val := by omega
    refine ⟨x, ?_, hx, by rw [vx, e]⟩
    unfold quintic.m31_sqn_loop.body
    simp only [hi, ↓reduceIte]
  obtain ⟨y, h, B, V⟩ := loop_spec (fun x => quintic.m31_sqn_loop.body n x.1 x.2) I
    (fun (r : m31.M31) => r.val < p ∧ (r.val : F) = (a.val : F) ^ (2 ^ n.val)) step last n.val (a, 0#usize)
    ⟨Nat.zero_le _, by simp, ha, by simp⟩
  exact ⟨y, h, B, V⟩

/-- `quintic::m31_inv x` is `x ^ (p - 2)`. -/
theorem m31_inv_pow (x : m31.M31) (hx : x.val < p) :
    ∃ r : m31.M31, quintic.m31_inv x = .ok r ∧ r.val < p ∧ (r.val : F) = (x.val : F) ^ (p - 2) := by
  have c3 : (3#usize : Usize).val = 3 := rfl
  have c6 : (6#usize : Usize).val = 6 := rfl
  have c14 : (14#usize : Usize).val = 14 := rfl
  have c2 : (2#usize : Usize).val = 2 := rfl
  obtain ⟨m, e1, B1, V1⟩ := mul_fast_correct x x hx hx
  obtain ⟨x2, e2, B2, V2⟩ := mul_fast_correct m x B1 hx
  obtain ⟨m1, e3, B3, V3⟩ := mul_fast_correct x2 x2 B2 B2
  obtain ⟨x3, e4, B4, V4⟩ := mul_fast_correct m1 x B3 hx
  obtain ⟨m2, e5, B5, V5⟩ := sqn_correct x3 3#usize B4
  obtain ⟨x6, e6, B6, V6⟩ := mul_fast_correct m2 x3 B5 B4
  obtain ⟨m3, e7, B7, V7⟩ := sqn_correct x6 6#usize B6
  obtain ⟨x12, e8, B8, V8⟩ := mul_fast_correct m3 x6 B7 B6
  obtain ⟨m4, e9, B9, V9⟩ := sqn_correct x12 3#usize B8
  obtain ⟨x15, e10, B10, V10⟩ := mul_fast_correct m4 x3 B9 B4
  obtain ⟨m5, e11, B11, V11⟩ := sqn_correct x15 14#usize B10
  obtain ⟨m6, e12, B12, V12⟩ := sqn_correct x12 2#usize B8
  obtain ⟨m7, e13, B13, V13⟩ := mul_fast_correct m6 x2 B12 B2
  obtain ⟨x29, e14, B14, V14⟩ := mul_fast_correct m5 m7 B11 B13
  obtain ⟨m8, e15, B15, V15⟩ := sqn_correct x29 2#usize B14
  obtain ⟨r, e16, B16, V16⟩ := mul_fast_correct m8 x B15 hx
  refine ⟨r, ?_, B16, ?_⟩
  · unfold quintic.m31_inv
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, bind_ok]
  · rw [c3] at V5 V9; rw [c6] at V7; rw [c14] at V11; rw [c2] at V12 V15
    rw [V16, V15, V14, V11, V13, V12, V10, V9, V8, V7, V6, V5, V4, V3, V2, V1]
    ring

/-- **`M31::try_inv`**: `None` on zero; otherwise `Some r` with `r * x = 1` in `ZMod p`. -/
theorem try_inv_correct (x : m31.M31) (hx : x.val < p) :
    (x.val = 0 → m31.M31.try_inv x = .ok none) ∧
    (x.val ≠ 0 → ∃ r : m31.M31, m31.M31.try_inv x = .ok (some r) ∧ r.val < p ∧
      (r.val : F) * x.val = 1) := by
  constructor
  · intro h
    have : x = 0#u32 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    unfold m31.M31.try_inv; simp only [this, ↓reduceIte]
  · intro h
    have hne : x ≠ 0#u32 := fun e => h (by rw [e]; rfl)
    obtain ⟨r, er, Br, Vr⟩ := m31_inv_pow x hx
    refine ⟨r, ?_, Br, ?_⟩
    · unfold m31.M31.try_inv; simp only [hne, ↓reduceIte, er, bind_ok]
    · have nz : (x.val : F) ≠ 0 := by
        intro e; rw [ZMod.natCast_eq_zero_iff] at e
        exact h (Nat.eq_zero_of_dvd_of_lt e hx)
      rw [Vr, ← pow_succ, show p - 2 + 1 = p - 1 from rfl]
      exact ZMod.pow_card_sub_one_eq_one nz

#print axioms prime_p
#print axioms m31_inv_pow
#print axioms try_inv_correct

end SolmathFields.Correct
