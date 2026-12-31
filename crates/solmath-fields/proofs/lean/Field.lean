import Poseidon
import Mathlib.Tactic.LinearCombination

/-! # The field operations of `solmath-fields` compute in `ZMod (2^31 - 1)` -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result

/-- `M31::reduce` is the canonical remainder of any `u64`. -/
theorem reduce_correct (x : U64) :
    ∃ r : m31.M31, m31.M31.reduce x = .ok r ∧ r.val < p ∧ (r.val : F) = x.val := by
  unfold m31.M31.reduce
  obtain ⟨y, hy, vy⟩ := modp x
  have B : y.val < p := by rw [vy]; exact Nat.mod_lt _ (by decide)
  simp only [p64_ok, lift, hy, bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [cast32 (lt_trans B (by decide))]; exact B
  · rw [cast32 (lt_trans B (by decide)), vy, cast_mod]

theorem add_correct (a b : m31.M31) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : m31.M31, m31.M31.add a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val + b.val := by
  have hp : p = 2147483647 := rfl
  unfold m31.M31.add
  simp only [lift, bind_ok]
  obtain ⟨r, h, hr, v⟩ := reduce_correct (core.num.U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  refine ⟨r, h, hr, ?_⟩
  rw [v, add64 (by rw [cast64, cast64]; omega), cast64, cast64, Nat.cast_add]

theorem mul_correct (a b : m31.M31) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : m31.M31, m31.M31.mul a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val * b.val := by
  unfold m31.M31.mul
  simp only [lift, bind_ok]
  obtain ⟨r, h, hr, v⟩ := reduce_correct (core.num.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  refine ⟨r, h, hr, ?_⟩
  have B : a.val * b.val < 2 ^ 64 := lt_trans (Nat.mul_lt_mul'' ha hb) (by decide)
  rw [v, mul64 (by rw [cast64, cast64]; exact B), cast64, cast64, Nat.cast_mul]

theorem sub_correct (a b : m31.M31) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : m31.M31, m31.M31.sub a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val - b.val := by
  have hp : p = 2147483647 := rfl
  unfold m31.M31.sub
  simp only [p64_ok, lift, bind_ok]
  have e : (core.num.U64.wrapping_add (UScalar.cast .U64 a) pU).val = a.val + p := by
    rw [add64 (by rw [cast64, p64_val]; omega), cast64, p64_val]
  obtain ⟨r, h, hr, v⟩ := reduce_correct
    (core.num.U64.wrapping_sub (core.num.U64.wrapping_add (UScalar.cast .U64 a) pU) (UScalar.cast .U64 b))
  refine ⟨r, h, hr, ?_⟩
  rw [v, sub64 (by rw [e, cast64]; omega), e, cast64, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    add_zero]

theorem neg_correct (a : m31.M31) (ha : a.val < p) :
    ∃ r : m31.M31, m31.M31.neg a = .ok r ∧ r.val < p ∧ (r.val : F) = -a.val := by
  unfold m31.M31.neg
  simp only [p64_ok, lift, bind_ok]
  obtain ⟨r, h, hr, v⟩ := reduce_correct (core.num.U64.wrapping_sub pU (UScalar.cast .U64 a))
  refine ⟨r, h, hr, ?_⟩
  rw [v, sub64 (by rw [cast64, p64_val]; exact ha.le), cast64, p64_val, Nat.cast_sub ha.le, ZMod.natCast_self,
    zero_sub]

/-! ## The degree-4 tower -/

theorem add64s {a b : U64} (h : a.val + b.val < 2 ^ 64) : (U64.wrapping_add a b).val = a.val + b.val := by
  rw [U64.wrapping_add_val_eq, size64]; exact Nat.mod_eq_of_lt h

theorem mul64s {a b : U64} (h : a.val * b.val < 2 ^ 64) : (U64.wrapping_mul a b).val = a.val * b.val := by
  rw [U64.wrapping_mul_val_eq, size64]; exact Nat.mod_eq_of_lt h

theorem sub64s {a b : U64} (h : b.val ≤ a.val) : (U64.wrapping_sub a b).val = a.val - b.val :=
  sub64 h

/-- Limb `k` of a `Qm31`. -/
def limb (a : qm31.Qm31) (k : ℕ) : ℕ := (a.val.getD k 0#u32).val

theorem limb_idx (a : qm31.Qm31) (i : Usize) (h : i.val < 4) :
    ∃ x, Array.index_usize a i = .ok x ∧ x.val = limb a i.val := by
  refine ⟨_, index_ok a i h, ?_⟩
  unfold limb
  rw [List.getD_eq_getElem]

abbrev biasU : U64 := 4611686014132420609#u64

theorem bias_ok : qm31.BIAS = .ok biasU := by
  unfold qm31.BIAS; simp only [p64_ok, lift, bind_ok]; congr 1

/-- **`Qm31::mul`** multiplies in `F[i, u] / (i^2 + 1, u^2 - 2 - i)`. For canonical inputs no intermediate
overflows, the result is canonical, and its coordinates on `1, i, u, i u` are the product's. -/
theorem qm31_mul_correct (a b : qm31.Qm31) (ha : ∀ k < 4, limb a k < p) (hb : ∀ k < 4, limb b k < p) :
    ∃ r : qm31.Qm31, qm31.Qm31.mul a b = .ok r ∧ (∀ k < 4, limb r k < p) ∧
      let x := fun k => (limb a k : F)
      let y := fun k => (limb b k : F)
      -- (x2 + x3 i)(y2 + y3 i) = re + im i, and (re + im i)(2 + i) = (2 re - im) + (re + 2 im) i
      let re := x 2 * y 2 - x 3 * y 3
      let im := x 2 * y 3 + x 3 * y 2
      (limb r 0 : F) = x 0 * y 0 - x 1 * y 1 + (2 * re - im) ∧
      (limb r 1 : F) = x 0 * y 1 + x 1 * y 0 + (re + 2 * im) ∧
      (limb r 2 : F) = x 0 * y 2 - x 1 * y 3 + x 2 * y 0 - x 3 * y 1 ∧
      (limb r 3 : F) = x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 := by
  obtain ⟨a0, ea0, va0⟩ := limb_idx a 0#usize (by decide)
  obtain ⟨a1, ea1, va1⟩ := limb_idx a 1#usize (by decide)
  obtain ⟨a2, ea2, va2⟩ := limb_idx a 2#usize (by decide)
  obtain ⟨a3, ea3, va3⟩ := limb_idx a 3#usize (by decide)
  obtain ⟨b0, eb0, vb0⟩ := limb_idx b 0#usize (by decide)
  obtain ⟨b1, eb1, vb1⟩ := limb_idx b 1#usize (by decide)
  obtain ⟨b2, eb2, vb2⟩ := limb_idx b 2#usize (by decide)
  obtain ⟨b3, eb3, vb3⟩ := limb_idx b 3#usize (by decide)
  change a0.val = limb a 0 at va0; change a1.val = limb a 1 at va1
  change a2.val = limb a 2 at va2; change a3.val = limb a 3 at va3
  change b0.val = limb b 0 at vb0; change b1.val = limb b 1 at vb1
  change b2.val = limb b 2 at vb2; change b3.val = limb b 3 at vb3
  dsimp only
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have B0 := hb 0 (by omega); have B1 := hb 1 (by omega); have B2 := hb 2 (by omega); have B3 := hb 3 (by omega)
  rw [← va0] at A0 ⊢; rw [← va1] at A1 ⊢; rw [← va2] at A2 ⊢; rw [← va3] at A3 ⊢
  rw [← vb0] at B0 ⊢; rw [← vb1] at B1 ⊢; rw [← vb2] at B2 ⊢; rw [← vb3] at B3 ⊢
  have hP : biasU.val = p * p := rfl
  have hp : p = 2147483647 := rfl
  have mb : ∀ x y : U32, x.val < p → y.val < p →
      (U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y)).val = x.val * y.val ∧
        x.val * y.val ≤ (p - 1) * (p - 1) := by
    intro x y hx hy
    have h : x.val * y.val ≤ (p - 1) * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
    refine ⟨?_, h⟩
    rw [mul64s (by rw [cast64, cast64]; exact lt_of_le_of_lt h (by decide)), cast64, cast64]
  have two : ∀ x : U64, 2 * x.val < 2 ^ 64 → (U64.wrapping_mul 2#u64 x).val = 2 * x.val := fun x h => mul64s h
  unfold qm31.Qm31.mul
  simp only [ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3, p64_ok, bias_ok, lift, bind_ok]
  obtain ⟨m22, l22⟩ := mb a2 b2 A2 B2
  obtain ⟨m33, l33⟩ := mb a3 b3 A3 B3
  obtain ⟨m23, l23⟩ := mb a2 b3 A2 B3
  obtain ⟨m32, l32⟩ := mb a3 b2 A3 B2
  obtain ⟨m00, l00⟩ := mb a0 b0 A0 B0
  obtain ⟨m11, l11⟩ := mb a1 b1 A1 B1
  obtain ⟨m01, l01⟩ := mb a0 b1 A0 B1
  obtain ⟨m10, l10⟩ := mb a1 b0 A1 B0
  obtain ⟨m02, l02⟩ := mb a0 b2 A0 B2
  obtain ⟨m20, l20⟩ := mb a2 b0 A2 B0
  obtain ⟨m13, l13⟩ := mb a1 b3 A1 B3
  obtain ⟨m31', l31⟩ := mb a3 b1 A3 B1
  obtain ⟨m03, l03⟩ := mb a0 b3 A0 B3
  obtain ⟨m12, l12⟩ := mb a1 b2 A1 B2
  obtain ⟨m21, l21⟩ := mb a2 b1 A2 B1
  obtain ⟨m30, l30⟩ := mb a3 b0 A3 B0
  generalize U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 b2) = q22 at m22 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b3) = q33 at m33 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 b3) = q23 at m23 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b2) = q32 at m32 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b0) = q00 at m00 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b1) = q11 at m11 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b1) = q01 at m01 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b0) = q10 at m10 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b2) = q02 at m02 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 b0) = q20 at m20 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b3) = q13 at m13 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b1) = q31 at m31' ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b3) = q03 at m03 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b2) = q12 at m12 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 b1) = q21 at m21 ⊢
  generalize U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b0) = q30 at m30 ⊢
  rw [← m22] at l22; rw [← m33] at l33; rw [← m23] at l23; rw [← m32] at l32
  rw [← m00] at l00; rw [← m11] at l11; rw [← m01] at l01; rw [← m10] at l10
  rw [← m02] at l02; rw [← m20] at l20; rw [← m13] at l13; rw [← m31'] at l31
  rw [← m03] at l03; rw [← m12] at l12; rw [← m21] at l21; rw [← m30] at l30
  have hPn : biasU.val = 4611686014132420609 := rfl
  have hQ : (p - 1) * (p - 1) = 4611686009837453316 := rfl
  rw [hQ] at l22 l33 l23 l32 l00 l11 l01 l10 l02 l20 l13 l31 l03 l12 l21 l30
  -- re
  have s1 := add64s (a := q22) (b := biasU) (by omega)
  generalize U64.wrapping_add q22 biasU = c1 at s1 ⊢
  have s2 := sub64s (a := c1) (b := q33) (by omega)
  generalize U64.wrapping_sub c1 q33 = c2 at s2 ⊢
  obtain ⟨re, hre, vre⟩ := modp c2
  have Bre : re.val < p := by rw [vre]; exact Nat.mod_lt _ (by decide)
  -- im
  have s3 := add64s (a := q23) (b := q32) (by omega)
  generalize U64.wrapping_add q23 q32 = c3 at s3 ⊢
  obtain ⟨im, him, vim⟩ := modp c3
  have Bim : im.val < p := by rw [vim]; exact Nat.mod_lt _ (by decide)
  simp only [hre, him, bind_ok]
  -- limb 0
  have s4 := add64s (a := q00) (b := biasU) (by omega)
  generalize U64.wrapping_add q00 biasU = c4 at s4 ⊢
  have s5 := sub64s (a := c4) (b := q11) (by omega)
  generalize U64.wrapping_sub c4 q11 = c5 at s5 ⊢
  have s6 := two re (by omega)
  generalize U64.wrapping_mul 2#u64 re = c6 at s6 ⊢
  have s7 := add64s (a := c5) (b := c6) (by omega)
  generalize U64.wrapping_add c5 c6 = c7 at s7 ⊢
  have s8 := add64s (a := c7) (b := pU) (by rw [p64_val]; omega)
  rw [p64_val] at s8
  generalize U64.wrapping_add c7 pU = c8 at s8 ⊢
  have s9 := sub64s (a := c8) (b := im) (by omega)
  generalize U64.wrapping_sub c8 im = c9 at s9 ⊢
  obtain ⟨r0, h0, v0⟩ := modp c9
  -- limb 1
  have t1 := add64s (a := q01) (b := q10) (by omega)
  generalize U64.wrapping_add q01 q10 = d1 at t1 ⊢
  have t2 := add64s (a := d1) (b := re) (by omega)
  generalize U64.wrapping_add d1 re = d2 at t2 ⊢
  have t3 := two im (by omega)
  generalize U64.wrapping_mul 2#u64 im = d3 at t3 ⊢
  have t4 := add64s (a := d2) (b := d3) (by omega)
  generalize U64.wrapping_add d2 d3 = d4 at t4 ⊢
  obtain ⟨r1, h1, v1⟩ := modp d4
  -- limb 2
  have u1 := add64s (a := q02) (b := q20) (by omega)
  generalize U64.wrapping_add q02 q20 = e1 at u1 ⊢
  have u2 := two biasU (by omega)
  generalize U64.wrapping_mul 2#u64 biasU = e2 at u2 ⊢
  have u3 := add64s (a := e1) (b := e2) (by omega)
  generalize U64.wrapping_add e1 e2 = e3 at u3 ⊢
  have u4 := sub64s (a := e3) (b := q13) (by omega)
  generalize U64.wrapping_sub e3 q13 = e4 at u4 ⊢
  have u5 := sub64s (a := e4) (b := q31) (by omega)
  generalize U64.wrapping_sub e4 q31 = e5 at u5 ⊢
  obtain ⟨r2, h2, v2⟩ := modp e5
  -- limb 3
  have w1 := add64s (a := q03) (b := q12) (by omega)
  generalize U64.wrapping_add q03 q12 = f1 at w1 ⊢
  have w2 := add64s (a := f1) (b := q21) (by omega)
  generalize U64.wrapping_add f1 q21 = f2 at w2 ⊢
  have w3 := add64s (a := f2) (b := q30) (by omega)
  generalize U64.wrapping_add f2 q30 = f3 at w3 ⊢
  obtain ⟨r3, h3, v3⟩ := modp f3
  simp only [h0, h1, h2, h3, bind_ok]
  have K : ∀ (r c : U64), r.val = c.val % p → (UScalar.cast .U32 r).val < p ∧ ((UScalar.cast .U32 r).val : F) = c.val := by
    intro r c h
    have B : r.val < p := by rw [h]; exact Nat.mod_lt _ (by decide)
    rw [cast32 (lt_trans B (by decide))]
    exact ⟨B, by rw [h, cast_mod]⟩
  obtain ⟨L0, V0⟩ := K r0 _ v0
  obtain ⟨L1, V1⟩ := K r1 _ v1
  obtain ⟨L2, V2⟩ := K r2 _ v2
  obtain ⟨L3, V3⟩ := K r3 _ v3
  have p0 : (p : F) = 0 := ZMod.natCast_self p
  have P0 : ((4611686014132420609 : ℕ) : F) = 0 := by
    rw [show (4611686014132420609 : ℕ) = p * p from rfl, Nat.cast_mul, p0, mul_zero]
  have Re : (re.val : F) = a2.val * b2.val - a3.val * b3.val := by
    have h : c2.val + q33.val = q22.val + 4611686014132420609 := by omega
    have h' := congrArg (Nat.cast : ℕ → F) h
    rw [Nat.cast_add, Nat.cast_add, P0, m33, m22, Nat.cast_mul, Nat.cast_mul] at h'
    rw [vre, cast_mod]; linear_combination h'
  have Im : (im.val : F) = a2.val * b3.val + a3.val * b2.val := by
    rw [vim, cast_mod, s3, m23, m32]; push_cast; ring
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    interval_cases k
    · exact L0
    · exact L1
    · exact L2
    · exact L3
  · change ((UScalar.cast .U32 r0).val : F) = _
    have h : c9.val + im.val + q11.val = q00.val + 4611686014132420609 + 2 * re.val + p := by omega
    have h' := congrArg (Nat.cast : ℕ → F) h
    simp only [Nat.cast_add, Nat.cast_mul, P0, p0, m11, m00] at h'
    rw [V0]; push_cast at h' ⊢; rw [Re, Im] at h'; linear_combination h'
  · change ((UScalar.cast .U32 r1).val : F) = _
    have h : d4.val = q01.val + q10.val + re.val + 2 * im.val := by omega
    rw [V1, h, m01, m10]; push_cast; rw [Re, Im]; ring
  · change ((UScalar.cast .U32 r2).val : F) = _
    have h : e5.val + q31.val + q13.val = q02.val + q20.val + 2 * 4611686014132420609 := by omega
    have h' := congrArg (Nat.cast : ℕ → F) h
    simp only [Nat.cast_add, Nat.cast_mul, P0, m31', m13, m02, m20] at h'
    rw [V2]; push_cast at h' ⊢; linear_combination h'
  · change ((UScalar.cast .U32 r3).val : F) = _
    have h : f3.val = q03.val + q12.val + q21.val + q30.val := by omega
    rw [V3, h, m03, m12, m21, m30]; push_cast; ring

#print axioms qm31_mul_correct
#print axioms sub_correct
#print axioms reduce_correct
#print axioms add_correct
#print axioms neg_correct
#print axioms mul_correct

end SolmathFields.Correct
