import Arith
import Mathlib.Tactic.LinearCombination

/-! # The field operations of `solmath-fields` compute in `ZMod (2^31 - 1)` -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result

/-- `M31::from_canonical` wraps a caller-guaranteed canonical `x < p` at zero cost. -/
theorem from_canonical_correct (x : U32) (hx : x.val < p) :
    ∃ r : m31.M31, m31.M31.from_canonical x = .ok r ∧ r.val < p ∧ r.val = x.val :=
  ⟨x, rfl, hx, rfl⟩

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
  simp only [p64_ok, lift, bind_ok]
  have e1 : (core.num.U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val + b.val := by
    rw [add64 (by rw [cast64, cast64]; omega), cast64, cast64]
  obtain ⟨r, h, hr, v⟩ := reduce_correct
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b)) pU)
  refine ⟨r, h, hr, ?_⟩
  rw [v, add64 (by rw [e1, p64_val]; omega), e1, p64_val, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]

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
  have e0 : (U64.wrapping_mul 2#u64 pU).val = 2 * p := by
    rw [U64.wrapping_mul_val_eq, size64, p64_val]; decide
  have e1 : (core.num.U64.wrapping_add (UScalar.cast .U64 a) (U64.wrapping_mul 2#u64 pU)).val = a.val + 2 * p := by
    rw [add64 (by rw [cast64, e0]; omega), cast64, e0]
  obtain ⟨r, h, hr, v⟩ := reduce_correct
    (core.num.U64.wrapping_sub
      (core.num.U64.wrapping_add (UScalar.cast .U64 a) (U64.wrapping_mul 2#u64 pU))
      (UScalar.cast .U64 b))
  refine ⟨r, h, hr, ?_⟩
  rw [v, sub64 (by rw [e1, cast64]; omega), e1, cast64, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, mul_zero, add_zero]

private theorem xor_p_val (a : m31.M31) (ha : a.val < p) :
    (UScalar.cast .U64 a ^^^ pU).val = p - a.val := by
  have h1 : (UScalar.cast .U64 a ^^^ pU).val = (UScalar.cast .U64 a).val ^^^ pU.val := by
    change (BitVec.xor (UScalar.cast .U64 a).bv pU.bv).toNat = _
    exact BitVec.toNat_xor _ _
  rw [h1, cast64, p64_val]
  have hle : a.val < 2 ^ 31 := by unfold p at ha; omega
  have hbv : (BitVec.ofNat 31 a.val ^^^ BitVec.allOnes 31).toNat = 2 ^ 31 - 1 - a.val := by
    rw [BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle]
  have hbv2 : (BitVec.ofNat 31 a.val ^^^ BitVec.allOnes 31).toNat = a.val ^^^ (2 ^ 31 - 1) := by
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle, BitVec.toNat_allOnes]
  rw [hbv2] at hbv
  exact hbv

theorem neg_correct (a : m31.M31) (ha : a.val < p) :
    ∃ r : m31.M31, m31.M31.neg a = .ok r ∧ r.val < p ∧ (r.val : F) = -a.val := by
  unfold m31.M31.neg
  simp only [p64_ok, lift, bind_ok]
  obtain ⟨r, h, hr, v⟩ := reduce_correct (UScalar.cast .U64 a ^^^ pU)
  refine ⟨r, h, hr, ?_⟩
  rw [v, xor_p_val a ha, Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]

/-- **`M31::add_wide`** computes `(a + b) mod p` on canonical `u64` inputs. -/
theorem add_wide_correct (a b : U64) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : U64, m31.M31.add_wide a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val + b.val := by
  have hp : p = 2147483647 := rfl
  unfold m31.M31.add_wide
  simp only [p64_ok, lift, bind_ok]
  have e1 : (core.num.U64.wrapping_add a b).val = a.val + b.val := add64 (by omega)
  have e2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) pU).val = a.val + b.val + p := by
    rw [add64 (by rw [e1, p64_val]; omega), e1, p64_val]
  obtain ⟨y, hy, vy⟩ := modp (core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) pU)
  refine ⟨y, hy, by rw [vy]; exact Nat.mod_lt _ (by decide), ?_⟩
  rw [vy, cast_mod, e2, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- **`M31::sub_wide`** computes `(a - b) mod p` on canonical `u64` inputs. -/
theorem sub_wide_correct (a b : U64) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : U64, m31.M31.sub_wide a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val - b.val := by
  have hp : p = 2147483647 := rfl
  unfold m31.M31.sub_wide
  simp only [p64_ok, lift, bind_ok]
  have e0 : (U64.wrapping_mul 2#u64 pU).val = 2 * p := by
    rw [U64.wrapping_mul_val_eq, size64, p64_val]; decide
  have e1 : (core.num.U64.wrapping_add a (U64.wrapping_mul 2#u64 pU)).val = a.val + 2 * p := by
    rw [add64 (by rw [e0]; omega), e0]
  have e2 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a (U64.wrapping_mul 2#u64 pU)) b).val =
      a.val + 2 * p - b.val := by
    rw [sub64 (by rw [e1]; omega), e1]
  obtain ⟨y, hy, vy⟩ := modp (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a (U64.wrapping_mul 2#u64 pU)) b)
  refine ⟨y, hy, by rw [vy]; exact Nat.mod_lt _ (by decide), ?_⟩
  rw [vy, cast_mod, e2, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

/-- **`M31::mul_wide`** computes `(a * b) mod p` on canonical `u64` inputs. -/
theorem mul_wide_correct (a b : U64) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : U64, m31.M31.mul_wide a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val * b.val := by
  unfold m31.M31.mul_wide
  simp only [p64_ok, lift, bind_ok]
  have B : a.val * b.val < 2 ^ 64 := lt_trans (Nat.mul_lt_mul'' ha hb) (by decide)
  obtain ⟨y, hy, vy⟩ := modp (core.num.U64.wrapping_mul a b)
  refine ⟨y, hy, by rw [vy]; exact Nat.mod_lt _ (by decide), ?_⟩
  rw [vy, cast_mod, mul64 B, Nat.cast_mul]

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

/-! ## Slice reductions: `dot_product`, `sum`, `eval_poly` -/

private theorem m31_slice_idx (s : Slice m31.M31) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok (s.val.getD i.val 0#u32) := by
  unfold Slice.index_usize
  have h1 : s[i]? = some (s.val.getD i.val 0#u32) := by
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rw [h1]

private theorem m31_slice_idx_k (s : Slice m31.M31) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < s.val.length) :
    Slice.index_usize s i = .ok (s.val.getD k 0#u32) := by
  rw [← hk]; exact m31_slice_idx s i (by omega)

private theorem f_usize_add (a b : Usize) (h : a.val + b.val < UScalar.size .Usize) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt h

private theorem f_usize_sub (a b : Usize) (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.Usize.wrapping_sub_val_eq]
  have ha := a.hBounds; rw [← UScalar.size_def] at ha
  rw [show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem m31_slice_drop (s : Slice m31.M31) (k : Usize) (h : k.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice m31.M31) s { start := k } =
      .ok (s.drop k) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Slice.length, h, ↓reduceIte]

private theorem m31_slice_drop_val (s : Slice m31.M31) (k : Usize) : (s.drop k).val = s.val.drop k.val := by
  simp [Slice.drop]

private theorem m31_slice_take (s : Slice m31.M31) (k : Usize) (h : k.val ≤ s.val.length) :
    ∃ s' : Slice m31.M31,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice m31.M31) s { «end» := k } = .ok s' ∧
      s'.val = s.val.take k.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Slice.length, h, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  simp only [Slice.from_val, List.slice, Nat.sub_zero, List.drop_zero]

private theorem m31_getD_drop (l : List m31.M31) (k j : ℕ) :
    (l.drop k).getD j 0#u32 = l.getD (k + j) 0#u32 := by
  by_cases h : k + j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h, List.getElem_drop]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem m31_getD_take (l : List m31.M31) (k j : ℕ) (hj : j < k) :
    (l.take k).getD j 0#u32 = l.getD j 0#u32 := by
  by_cases h : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h, List.getElem_take]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem dot4_step (acc : U64) (a0 b0 a1 b1 a2 b2 a3 b3 : m31.M31)
    (hacc : acc.val < p)
    (ha0 : a0.val < p) (hb0 : b0.val < p) (ha1 : a1.val < p) (hb1 : b1.val < p)
    (ha2 : a2.val < p) (hb2 : b2.val < p) (ha3 : a3.val < p) (hb3 : b3.val < p) :
    ∃ r : U64,
      ((core.num.U64.wrapping_add
        (core.num.U64.wrapping_add
          (core.num.U64.wrapping_add
            (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b0)))
            (core.num.U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b1)))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 b2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b3))) % pU : Result U64) = .ok r ∧
      r.val < p ∧
      (r.val : F) = (acc.val : F) +
        (a0.val : F) * b0.val + (a1.val : F) * b1.val + (a2.val : F) * b2.val + (a3.val : F) * b3.val := by
  have hp : p = 2147483647 := rfl
  have hp2 : p * p = 4611686014132420609 := rfl
  have pm : ∀ x y : m31.M31, x.val < p → y.val < p →
      (core.num.U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y)).val = x.val * y.val ∧
      x.val * y.val ≤ (p - 1) * (p - 1) := by
    intro x y hx hy
    have B : x.val * y.val ≤ (p - 1) * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
    refine ⟨?_, B⟩
    rw [mul64 (by rw [cast64, cast64]; exact lt_of_le_of_lt B (by decide)), cast64, cast64]
  have hQ : (p - 1) * (p - 1) = 4611686009837453316 := rfl
  obtain ⟨m0, B0⟩ := pm a0 b0 ha0 hb0; rw [hQ] at B0
  obtain ⟨m1, B1⟩ := pm a1 b1 ha1 hb1; rw [hQ] at B1
  obtain ⟨m2, B2⟩ := pm a2 b2 ha2 hb2; rw [hQ] at B2
  obtain ⟨m3, B3⟩ := pm a3 b3 ha3 hb3; rw [hQ] at B3
  set q0 := core.num.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b0)
  set q1 := core.num.U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b1)
  set q2 := core.num.U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 b2)
  set q3 := core.num.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b3)
  have s0 : (core.num.U64.wrapping_add acc q0).val = acc.val + a0.val * b0.val := by
    rw [add64 (by omega), m0]
  have s1 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add acc q0) q1).val =
      acc.val + a0.val * b0.val + a1.val * b1.val := by
    rw [add64 (by rw [s0]; omega), s0, m1]
  have s2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add acc q0) q1) q2).val =
      acc.val + a0.val * b0.val + a1.val * b1.val + a2.val * b2.val := by
    rw [add64 (by rw [s1]; omega), s1, m2]
  have s3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add acc q0) q1) q2) q3).val =
      acc.val + a0.val * b0.val + a1.val * b1.val + a2.val * b2.val + a3.val * b3.val := by
    rw [add64 (by rw [s2]; omega), s2, m3]
  obtain ⟨r, hr, vr⟩ := modp (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add acc q0) q1) q2) q3)
  refine ⟨r, hr, by rw [vr]; exact Nat.mod_lt _ (by decide), ?_⟩
  rw [vr, cast_mod, s3]; push_cast; ring

/-- **`M31::dot_product`** computes `∑ j < min a.len b.len, a[j] * b[j]` in `ZMod p`. -/
theorem m31_dot_product_correct (a b : Slice m31.M31)
    (ha : ∀ j < a.val.length, (a.val.getD j 0#u32).val < p)
    (hb : ∀ j < b.val.length, (b.val.getD j 0#u32).val < p) :
    ∃ r : m31.M31, m31.M31.dot_product a b = .ok r ∧ r.val < p ∧
      (r.val : F) = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        ((a.val.getD j 0#u32).val : F) * ((b.val.getD j 0#u32).val : F) := by
  have hp : p = 2147483647 := rfl
  let N := min a.val.length b.val.length
  let nU : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hnU : nU.val = N := by
    unfold nU N
    by_cases h : Slice.len a < Slice.len b
    · have hl : a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
      rw [if_pos h, Slice.len_val, Slice.length, Nat.min_eq_left (le_of_lt hl)]
    · have hl : b.val.length ≤ a.val.length := by
        have h' : ¬ (Slice.len a).val < (Slice.len b).val := h
        rw [Slice.len_val, Slice.length, Slice.len_val, Slice.length] at h'; omega
      rw [if_neg h, Slice.len_val, Slice.length, Nat.min_eq_right hl]
  obtain ⟨a1, ha1_eq, ha1_val⟩ := m31_slice_take a nU (by rw [hnU]; exact Nat.min_le_left _ _)
  obtain ⟨b1, hb1_eq, hb1_val⟩ := m31_slice_take b nU (by rw [hnU]; exact Nat.min_le_right _ _)
  have hlen_a1 : a1.val.length = N := by rw [ha1_val, List.length_take, hnU]; exact Nat.min_eq_left (Nat.min_le_left _ _)
  have hlen_b1 : b1.val.length = N := by rw [hb1_val, List.length_take, hnU]; exact Nat.min_eq_left (Nat.min_le_right _ _)
  have ha1_get : ∀ j < N, a1.val.getD j 0#u32 = a.val.getD j 0#u32 := fun j hj => by
    rw [ha1_val, m31_getD_take _ _ _ (by omega)]
  have hb1_get : ∀ j < N, b1.val.getD j 0#u32 = b.val.getD j 0#u32 := fun j hj => by
    rw [hb1_val, m31_getD_take _ _ _ (by omega)]
  let f : ℕ → F := fun j => ((a.val.getD j 0#u32).val : F) * ((b.val.getD j 0#u32).val : F)
  -- Loop 0: 8-wide chunks
  obtain ⟨⟨a2, b2, acc0⟩, hloop0, hlen_eq, hrem_le, ha2_drop, hb2_drop, hacc0_lt, hacc0_F⟩ :
      ∃ y : Slice m31.M31 × Slice m31.M31 × U64,
        m31.M31.dot_product_loop0 a1 b1 0#u64 = .ok y ∧
        y.1.val.length = y.2.1.val.length ∧
        y.1.val.length ≤ N ∧
        y.1.val = a1.val.drop (N - y.1.val.length) ∧
        y.2.1.val = b1.val.drop (N - y.1.val.length) ∧
        y.2.2.val < p ∧
        (y.2.2.val : F) = ∑ j ∈ Finset.range (N - y.1.val.length), f j := by
    unfold m31.M31.dot_product_loop0
    refine loop_spec
      (fun (x : Slice m31.M31 × Slice m31.M31 × U64) => m31.M31.dot_product_loop0.body x.1 x.2.1 x.2.2)
      (fun k x => x.1.val.length = x.2.1.val.length ∧ x.1.val.length ≤ N ∧ k = x.1.val.length / 8 ∧
        x.1.val = a1.val.drop (N - x.1.val.length) ∧ x.2.1.val = b1.val.drop (N - x.1.val.length) ∧
        x.2.2.val < p ∧ (x.2.2.val : F) = ∑ j ∈ Finset.range (N - x.1.val.length), f j)
      (fun y => y.1.val.length = y.2.1.val.length ∧ y.1.val.length ≤ N ∧
        y.1.val = a1.val.drop (N - y.1.val.length) ∧ y.2.1.val = b1.val.drop (N - y.1.val.length) ∧
        y.2.2.val < p ∧ (y.2.2.val : F) = ∑ j ∈ Finset.range (N - y.1.val.length), f j)
      ?_ ?_ (N / 8) (a1, b1, 0#u64)
      ⟨by rw [hlen_a1, hlen_b1], le_of_eq hlen_a1, by rw [hlen_a1],
        by rw [hlen_a1, Nat.sub_self, List.drop_zero], by rw [hlen_a1, Nat.sub_self, List.drop_zero],
        by change (0#u64).val < p; decide, by rw [hlen_a1, Nat.sub_self, Finset.range_zero, Finset.sum_empty]; rfl⟩
    · rintro k ⟨sa, sb, acc⟩ ⟨heq, hle, hk, hsa, hsb, hacc_lt, hacc_F⟩
      dsimp only at heq hle hk hsa hsb hacc_lt hacc_F ⊢
      have hge8 : 8 ≤ sa.val.length := by omega
      have hge_a : Slice.len sa ≥ 8#usize := by
        change (8#usize).val ≤ (Slice.len sa).val; rw [Slice.len_val, Slice.length]; exact hge8
      have hge_b : Slice.len sb ≥ 8#usize := by
        change 8 ≤ (Slice.len sb).val; rw [Slice.len_val, Slice.length]; omega
      let off := N - sa.val.length
      have hgeta : ∀ d < 8, sa.val.getD d 0#u32 = a.val.getD (off + d) 0#u32 := fun d hd => by
        rw [hsa, m31_getD_drop, ha1_get _ (by omega)]
      have hgetb : ∀ d < 8, sb.val.getD d 0#u32 = b.val.getD (off + d) 0#u32 := fun d hd => by
        rw [hsb, m31_getD_drop, hb1_get _ (by omega)]
      have hba : ∀ d < 8, (sa.val.getD d 0#u32).val < p := fun d hd => by
        rw [hgeta d hd]; exact ha _ (lt_of_lt_of_le (by omega : off + d < N) (Nat.min_le_left _ _))
      have hbb : ∀ d < 8, (sb.val.getD d 0#u32).val < p := fun d hd => by
        rw [hgetb d hd]; exact hb _ (lt_of_lt_of_le (by omega : off + d < N) (Nat.min_le_right _ _))
      obtain ⟨acc1, hacc1, hacc1_lt, hacc1_F⟩ := dot4_step acc
        (sa.val.getD 0 0#u32) (sb.val.getD 0 0#u32) (sa.val.getD 1 0#u32) (sb.val.getD 1 0#u32)
        (sa.val.getD 2 0#u32) (sb.val.getD 2 0#u32) (sa.val.getD 3 0#u32) (sb.val.getD 3 0#u32)
        hacc_lt (hba 0 (by omega)) (hbb 0 (by omega)) (hba 1 (by omega)) (hbb 1 (by omega))
        (hba 2 (by omega)) (hbb 2 (by omega)) (hba 3 (by omega)) (hbb 3 (by omega))
      obtain ⟨acc2, hacc2, hacc2_lt, hacc2_F⟩ := dot4_step acc1
        (sa.val.getD 4 0#u32) (sb.val.getD 4 0#u32) (sa.val.getD 5 0#u32) (sb.val.getD 5 0#u32)
        (sa.val.getD 6 0#u32) (sb.val.getD 6 0#u32) (sa.val.getD 7 0#u32) (sb.val.getD 7 0#u32)
        hacc1_lt (hba 4 (by omega)) (hbb 4 (by omega)) (hba 5 (by omega)) (hbb 5 (by omega))
        (hba 6 (by omega)) (hbb 6 (by omega)) (hba 7 (by omega)) (hbb 7 (by omega))
      have hda := m31_slice_drop sa 8#usize (by change 8 ≤ _; omega)
      have hdb := m31_slice_drop sb 8#usize (by change 8 ≤ _; omega)
      unfold m31.M31.dot_product_loop0.body
      simp only [hge_a, hge_b, ↓reduceIte, p64_ok, lift, bind_ok,
        m31_slice_idx_k sa 0#usize 0 rfl (by omega), m31_slice_idx_k sb 0#usize 0 rfl (by omega),
        m31_slice_idx_k sa 1#usize 1 rfl (by omega), m31_slice_idx_k sb 1#usize 1 rfl (by omega),
        m31_slice_idx_k sa 2#usize 2 rfl (by omega), m31_slice_idx_k sb 2#usize 2 rfl (by omega),
        m31_slice_idx_k sa 3#usize 3 rfl (by omega), m31_slice_idx_k sb 3#usize 3 rfl (by omega),
        m31_slice_idx_k sa 4#usize 4 rfl (by omega), m31_slice_idx_k sb 4#usize 4 rfl (by omega),
        m31_slice_idx_k sa 5#usize 5 rfl (by omega), m31_slice_idx_k sb 5#usize 5 rfl (by omega),
        m31_slice_idx_k sa 6#usize 6 rfl (by omega), m31_slice_idx_k sb 6#usize 6 rfl (by omega),
        m31_slice_idx_k sa 7#usize 7 rfl (by omega), m31_slice_idx_k sb 7#usize 7 rfl (by omega),
        hacc1, hacc2, hda, hdb]
      have hl_a' : (sa.drop 8#usize).val.length = sa.val.length - 8 := by rw [m31_slice_drop_val, List.length_drop]; rfl
      have hl_b' : (sb.drop 8#usize).val.length = sb.val.length - 8 := by rw [m31_slice_drop_val, List.length_drop]; rfl
      refine ⟨(sa.drop 8#usize, sb.drop 8#usize, acc2), rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_, hacc2_lt, ?_⟩
      · dsimp only; conv_lhs => rw [m31_slice_drop_val, hsa, List.drop_drop]
        rw [hl_a']; congr 1; change N - sa.val.length + 8 = N - (sa.val.length - 8); omega
      · dsimp only; conv_lhs => rw [m31_slice_drop_val, hsb, List.drop_drop]
        rw [hl_a']; congr 1; change N - sa.val.length + 8 = N - (sa.val.length - 8); omega
      · dsimp only
        rw [hl_a', show N - (sa.val.length - 8) = off + 8 by omega]
        simp only [Finset.sum_range_succ, Nat.add_zero]
        rw [hacc2_F, hacc1_F, hacc_F,
          hgeta 0 (by omega), hgetb 0 (by omega), hgeta 1 (by omega), hgetb 1 (by omega),
          hgeta 2 (by omega), hgetb 2 (by omega), hgeta 3 (by omega), hgetb 3 (by omega),
          hgeta 4 (by omega), hgetb 4 (by omega), hgeta 5 (by omega), hgetb 5 (by omega),
          hgeta 6 (by omega), hgetb 6 (by omega), hgeta 7 (by omega), hgetb 7 (by omega)]
        simp only [f, Nat.add_zero, show off + 1 = 1 + off by omega, show off + 2 = 2 + off by omega,
          show off + 3 = 3 + off by omega, show off + 4 = 4 + off by omega, show off + 5 = 5 + off by omega,
          show off + 6 = 6 + off by omega, show off + 7 = 7 + off by omega]
        ring
    · rintro ⟨sa, sb, acc⟩ ⟨heq, hle, hk, hsa, hsb, hacc_lt, hacc_F⟩
      dsimp only at heq hle hk hsa hsb hacc_lt hacc_F ⊢
      have hlt8 : ¬ (Slice.len sa ≥ 8#usize) := by
        change ¬ (8 ≤ (Slice.len sa).val); rw [Slice.len_val, Slice.length]; omega
      unfold m31.M31.dot_product_loop0.body
      simp only [hlt8, ↓reduceIte]
      exact ⟨(sa, sb, acc), rfl, heq, hle, hsa, hsb, hacc_lt, hacc_F⟩
  dsimp only at hlen_eq hrem_le ha2_drop hb2_drop hacc0_lt hacc0_F
  -- Loop 1: scalar tail
  let rem := a2.val.length
  let off := N - rem
  obtain ⟨acc1, hloop1, hacc1_lt, hacc1_F⟩ :
      ∃ acc1 : U64, m31.M31.dot_product_loop1 a2 b2 acc0 0#usize = .ok acc1 ∧
        acc1.val < p ∧ (acc1.val : F) = ∑ j ∈ Finset.range N, f j := by
    unfold m31.M31.dot_product_loop1
    refine loop_spec
      (fun (x : U64 × Usize) => m31.M31.dot_product_loop1.body a2 b2 x.1 x.2)
      (fun k x => x.2.val ≤ rem ∧ k = rem - x.2.val ∧ x.1.val < p ∧
        (x.1.val : F) = ∑ j ∈ Finset.range (off + x.2.val), f j)
      (fun r => r.val < p ∧ (r.val : F) = ∑ j ∈ Finset.range N, f j)
      ?_ ?_ rem (acc0, 0#usize)
      ⟨Nat.zero_le _, by simp, hacc0_lt, by simpa [off] using hacc0_F⟩
    · rintro k ⟨acc, i⟩ ⟨hi_le, hk, hacc_lt, hacc_F⟩
      dsimp only at hi_le hk hacc_lt hacc_F ⊢
      have hi_a : i < Slice.len a2 := by change i.val < (Slice.len a2).val; rw [Slice.len_val, Slice.length]; omega
      have hi_b : i < Slice.len b2 := by change i.val < (Slice.len b2).val; rw [Slice.len_val, Slice.length]; omega
      have hga : a2.val.getD i.val 0#u32 = a.val.getD (off + i.val) 0#u32 := by
        rw [ha2_drop, m31_getD_drop, ha1_get _ (by omega)]
      have hgb : b2.val.getD i.val 0#u32 = b.val.getD (off + i.val) 0#u32 := by
        rw [hb2_drop, m31_getD_drop, hb1_get _ (by omega)]
      have hba : (a2.val.getD i.val 0#u32).val < p := by
        rw [hga]; exact ha _ (lt_of_lt_of_le (by omega : off + i.val < N) (Nat.min_le_left _ _))
      have hbb : (b2.val.getD i.val 0#u32).val < p := by
        rw [hgb]; exact hb _ (lt_of_lt_of_le (by omega : off + i.val < N) (Nat.min_le_right _ _))
      have hmul : (core.num.U64.wrapping_mul (UScalar.cast .U64 (a2.val.getD i.val 0#u32))
          (UScalar.cast .U64 (b2.val.getD i.val 0#u32))).val =
          (a2.val.getD i.val 0#u32).val * (b2.val.getD i.val 0#u32).val := by
        rw [mul64 (by rw [cast64, cast64]; exact lt_trans (Nat.mul_lt_mul'' hba hbb) (by decide)), cast64, cast64]
      have hmul_b : (a2.val.getD i.val 0#u32).val * (b2.val.getD i.val 0#u32).val ≤ (p - 1) * (p - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hQ : (p - 1) * (p - 1) = 4611686009837453316 := rfl
      rw [hQ] at hmul_b
      have hadd : (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul
          (UScalar.cast .U64 (a2.val.getD i.val 0#u32)) (UScalar.cast .U64 (b2.val.getD i.val 0#u32)))).val =
          acc.val + (a2.val.getD i.val 0#u32).val * (b2.val.getD i.val 0#u32).val := by
        rw [add64 (by omega), hmul]
      obtain ⟨acc', hacc', vacc'⟩ := modp (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul
        (UScalar.cast .U64 (a2.val.getD i.val 0#u32)) (UScalar.cast .U64 (b2.val.getD i.val 0#u32))))
      have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        have hbn := (Slice.len a2).hBounds; rw [← UScalar.size_def, Slice.len_val, Slice.length] at hbn
        exact f_usize_add i 1#usize (by change i.val + 1 < _; omega)
      unfold m31.M31.dot_product_loop1.body
      simp only [hi_a, hi_b, ↓reduceIte, p64_ok, lift, bind_ok,
        m31_slice_idx a2 i (by omega), m31_slice_idx b2 i (by omega), hacc']
      refine ⟨(acc', core.num.Usize.wrapping_add i 1#usize), rfl, by dsimp only; rw [hi1]; omega, by dsimp only; rw [hi1]; omega,
        by rw [vacc']; exact Nat.mod_lt _ (by decide), ?_⟩
      dsimp only; rw [hi1, ← Nat.add_assoc, Finset.sum_range_succ, vacc', cast_mod, hadd, Nat.cast_add, Nat.cast_mul,
        hacc_F, hga, hgb]
    · rintro ⟨acc, i⟩ ⟨hi_le, hk, hacc_lt, hacc_F⟩
      dsimp only at hi_le hk hacc_lt hacc_F ⊢
      have hi_a : ¬ i < Slice.len a2 := by
        change ¬ i.val < (Slice.len a2).val; rw [Slice.len_val, Slice.length]; omega
      unfold m31.M31.dot_product_loop1.body
      simp only [hi_a, ↓reduceIte]
      exact ⟨acc, rfl, hacc_lt, by rw [hacc_F, show off + i.val = N by omega]⟩
  refine ⟨UScalar.cast .U32 acc1, ?_, ?_, ?_⟩
  · unfold m31.M31.dot_product
    have hn_res : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = .ok nU := by
      unfold nU; split_ifs <;> rfl
    simp only [hn_res, ha1_eq, hb1_eq, hloop0, hloop1, lift, bind_ok, uncurry_pair]
  · rw [cast32 (lt_trans hacc1_lt (by decide))]; exact hacc1_lt
  · rw [cast32 (lt_trans hacc1_lt (by decide))]; exact hacc1_F

private theorem sum16_ok (acc : U64) (s : Slice m31.M31)
    (hlen : 16 ≤ s.val.length)
    (hs : ∀ j < 16, (s.val.getD j 0#u32).val < p)
    (hacc : acc.val + 16 * p < 2 ^ 64) :
    ∃ r : U64, m31.sum16 acc s = .ok r ∧
      r.val = acc.val + ∑ j ∈ Finset.range 16, (s.val.getD j 0#u32).val := by
  have hp : p = 2147483647 := rfl
  let g : ℕ → ℕ := fun j => (s.val.getD j 0#u32).val
  have hg : ∀ j < 16, g j < p := hs
  have step : ∀ (u : U64) (j : ℕ), j < 16 → u.val + (16 - j) * p < 2 ^ 64 →
      (core.num.U64.wrapping_add u (UScalar.cast .U64 (s.val.getD j 0#u32))).val = u.val + g j := by
    intro u j hj hu
    have hgj := hg j hj
    have hp1 : p ≤ (16 - j) * p := Nat.le_mul_of_pos_left p (by omega)
    rw [add64 (by rw [cast64]; change u.val + g j < _; omega), cast64]
  unfold m31.sum16
  simp only [lift, bind_ok,
    m31_slice_idx_k s 0#usize 0 rfl (by omega), m31_slice_idx_k s 1#usize 1 rfl (by omega),
    m31_slice_idx_k s 2#usize 2 rfl (by omega), m31_slice_idx_k s 3#usize 3 rfl (by omega),
    m31_slice_idx_k s 4#usize 4 rfl (by omega), m31_slice_idx_k s 5#usize 5 rfl (by omega),
    m31_slice_idx_k s 6#usize 6 rfl (by omega), m31_slice_idx_k s 7#usize 7 rfl (by omega),
    m31_slice_idx_k s 8#usize 8 rfl (by omega), m31_slice_idx_k s 9#usize 9 rfl (by omega),
    m31_slice_idx_k s 10#usize 10 rfl (by omega), m31_slice_idx_k s 11#usize 11 rfl (by omega),
    m31_slice_idx_k s 12#usize 12 rfl (by omega), m31_slice_idx_k s 13#usize 13 rfl (by omega),
    m31_slice_idx_k s 14#usize 14 rfl (by omega), m31_slice_idx_k s 15#usize 15 rfl (by omega)]
  refine ⟨_, rfl, ?_⟩
  have h0 := step acc 0 (by omega) (by omega)
  have h1 := step _ 1 (by omega) (by rw [h0]; have := hg 0 (by omega); omega)
  have h2 := step _ 2 (by omega) (by rw [h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); omega)
  have h3 := step _ 3 (by omega) (by rw [h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); omega)
  have h4 := step _ 4 (by omega) (by rw [h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); omega)
  have h5 := step _ 5 (by omega) (by rw [h4, h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); have := hg 4 (by omega); omega)
  have h6 := step _ 6 (by omega) (by rw [h5, h4, h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); have := hg 4 (by omega); have := hg 5 (by omega); omega)
  have h7 := step _ 7 (by omega) (by rw [h6, h5, h4, h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); have := hg 4 (by omega); have := hg 5 (by omega); have := hg 6 (by omega); omega)
  have h8 := step _ 8 (by omega) (by rw [h7, h6, h5, h4, h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); have := hg 4 (by omega); have := hg 5 (by omega); have := hg 6 (by omega); have := hg 7 (by omega); omega)
  have h9 := step _ 9 (by omega) (by rw [h8, h7, h6, h5, h4, h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); have := hg 4 (by omega); have := hg 5 (by omega); have := hg 6 (by omega); have := hg 7 (by omega); have := hg 8 (by omega); omega)
  have h10 := step _ 10 (by omega) (by rw [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); have := hg 4 (by omega); have := hg 5 (by omega); have := hg 6 (by omega); have := hg 7 (by omega); have := hg 8 (by omega); have := hg 9 (by omega); omega)
  have h11 := step _ 11 (by omega) (by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); have := hg 4 (by omega); have := hg 5 (by omega); have := hg 6 (by omega); have := hg 7 (by omega); have := hg 8 (by omega); have := hg 9 (by omega); have := hg 10 (by omega); omega)
  have h12 := step _ 12 (by omega) (by rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); have := hg 4 (by omega); have := hg 5 (by omega); have := hg 6 (by omega); have := hg 7 (by omega); have := hg 8 (by omega); have := hg 9 (by omega); have := hg 10 (by omega); have := hg 11 (by omega); omega)
  have h13 := step _ 13 (by omega) (by rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); have := hg 4 (by omega); have := hg 5 (by omega); have := hg 6 (by omega); have := hg 7 (by omega); have := hg 8 (by omega); have := hg 9 (by omega); have := hg 10 (by omega); have := hg 11 (by omega); have := hg 12 (by omega); omega)
  have h14 := step _ 14 (by omega) (by rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); have := hg 4 (by omega); have := hg 5 (by omega); have := hg 6 (by omega); have := hg 7 (by omega); have := hg 8 (by omega); have := hg 9 (by omega); have := hg 10 (by omega); have := hg 11 (by omega); have := hg 12 (by omega); have := hg 13 (by omega); omega)
  have h15 := step _ 15 (by omega) (by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; have := hg 0 (by omega); have := hg 1 (by omega); have := hg 2 (by omega); have := hg 3 (by omega); have := hg 4 (by omega); have := hg 5 (by omega); have := hg 6 (by omega); have := hg 7 (by omega); have := hg 8 (by omega); have := hg 9 (by omega); have := hg 10 (by omega); have := hg 11 (by omega); have := hg 12 (by omega); have := hg 13 (by omega); have := hg 14 (by omega); omega)
  rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  dsimp only [g]; ring

private theorem sum_range_lt {g : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, g j < p) :
    ∑ j ∈ Finset.range n, g j ≤ n * p := by
  calc ∑ j ∈ Finset.range n, g j ≤ ∑ _ ∈ Finset.range n, p :=
        Finset.sum_le_sum fun j hj => le_of_lt (h j (Finset.mem_range.mp hj))
    _ = n * p := by simp

private theorem sum_range_add (g : ℕ → ℕ) (a b : ℕ) :
    ∑ j ∈ Finset.range (a + b), g j = (∑ j ∈ Finset.range a, g j) + ∑ j ∈ Finset.range b, g (a + j) := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.add_assoc]

/-- **`M31::sum`** computes `∑ j < xs.len, xs[j]` in `ZMod p`. -/
theorem m31_sum_correct (xs : Slice m31.M31)
    (hxs : ∀ j < xs.val.length, (xs.val.getD j 0#u32).val < p) :
    ∃ r : m31.M31, m31.M31.sum xs = .ok r ∧ r.val < p ∧
      (r.val : F) = ∑ j ∈ Finset.range xs.val.length, ((xs.val.getD j 0#u32).val : F) := by
  have hp : p = 2147483647 := rfl
  let N := xs.val.length
  let g : ℕ → ℕ := fun j => (xs.val.getD j 0#u32).val
  -- Helper for one chunk of length L ≤ 1048576
  have chunk_ok : ∀ (s : Slice m31.M31) (acc : U64),
      s.val.length ≤ 1048576 → acc.val < p →
      (∀ j < s.val.length, (s.val.getD j 0#u32).val < p) →
      ∃ (acc1 : U64) (s1 : Slice m31.M31) (acc2 acc3 : U64),
        m31.M31.sum_loop0_loop0 acc s = .ok (acc1, s1) ∧
        m31.M31.sum_loop0_loop1 acc1 s1 0#usize = .ok acc2 ∧
        (acc2 % pU : Result U64) = .ok acc3 ∧
        acc3.val < p ∧
        (acc3.val : F) = (acc.val : F) + ∑ j ∈ Finset.range s.val.length, ((s.val.getD j 0#u32).val : F) := by
    intro s acc hL hacc hs
    let L := s.val.length
    let gs : ℕ → ℕ := fun j => (s.val.getD j 0#u32).val
    -- Inner loop 0: 32-wide
    obtain ⟨⟨acc1, s1⟩, hl0, hs1_le, hs1_drop, hacc1_eq⟩ :
        ∃ y : U64 × Slice m31.M31, m31.M31.sum_loop0_loop0 acc s = .ok y ∧
          y.2.val.length ≤ L ∧ y.2.val = s.val.drop (L - y.2.val.length) ∧
          y.1.val = acc.val + ∑ j ∈ Finset.range (L - y.2.val.length), gs j := by
      unfold m31.M31.sum_loop0_loop0
      refine loop_spec
        (fun (x : U64 × Slice m31.M31) => m31.M31.sum_loop0_loop0.body x.1 x.2)
        (fun k x => x.2.val.length ≤ L ∧ k = x.2.val.length / 32 ∧
          x.2.val = s.val.drop (L - x.2.val.length) ∧
          x.1.val = acc.val + ∑ j ∈ Finset.range (L - x.2.val.length), gs j)
        (fun y => y.2.val.length ≤ L ∧ y.2.val = s.val.drop (L - y.2.val.length) ∧
          y.1.val = acc.val + ∑ j ∈ Finset.range (L - y.2.val.length), gs j)
        ?_ ?_ (L / 32) (acc, s)
        ⟨le_refl L, rfl, by simp [L], by simp [L]⟩
      · rintro k ⟨a, t⟩ ⟨ht_le, hk, ht_drop, ha_eq⟩
        dsimp only at ht_le hk ht_drop ha_eq ⊢
        have h32 : 32 ≤ t.val.length := by omega
        have hge32 : Slice.len t ≥ 32#usize := by
          change (32#usize).val ≤ (Slice.len t).val; rw [Slice.len_val, Slice.length]; exact h32
        let off := L - t.val.length
        have hpre : ∑ j ∈ Finset.range (L - t.val.length), gs j ≤ (L - t.val.length) * p :=
          sum_range_lt fun j hj => hs j (by omega)
        have hpre_ub : (L - t.val.length) * p ≤ 1048576 * p := Nat.mul_le_mul_right p (by omega)
        have h16_a : ∀ j < 16, (t.val.getD j 0#u32).val < p := fun j hj => by
          rw [ht_drop, m31_getD_drop]; exact hs _ (by omega)
        obtain ⟨a1, ha1, va1⟩ := sum16_ok a t (by omega) h16_a (by rw [ha_eq]; omega)
        have hd16 := m31_slice_drop t 16#usize (by change 16 ≤ _; omega)
        have ht1_len : (t.drop 16#usize).val.length = t.val.length - 16 := by
          rw [m31_slice_drop_val, List.length_drop]; rfl
        have h16_b : ∀ j < 16, ((t.drop 16#usize).val.getD j 0#u32).val < p := fun j hj => by
          rw [m31_slice_drop_val, m31_getD_drop, ht_drop, m31_getD_drop]
          change (s.val.getD (L - t.val.length + (16 + j)) 0#u32).val < p
          exact hs _ (by omega)
        have hsum16_a : ∑ j ∈ Finset.range 16, (t.val.getD j 0#u32).val ≤ 16 * p := sum_range_lt h16_a
        obtain ⟨a2, ha2, va2⟩ := sum16_ok a1 (t.drop 16#usize) (by omega) h16_b (by rw [va1, ha_eq]; omega)
        have hd32 := m31_slice_drop t 32#usize (by change 32 ≤ _; omega)
        have ht2_len : (t.drop 32#usize).val.length = t.val.length - 32 := by
          rw [m31_slice_drop_val, List.length_drop]; rfl
        unfold m31.M31.sum_loop0_loop0.body
        simp only [hge32, ↓reduceIte, ha1, hd16, ha2, hd32, bind_ok]
        refine ⟨(a2, t.drop 32#usize), rfl, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
        · dsimp only; conv_lhs => rw [m31_slice_drop_val, ht_drop, List.drop_drop]
          rw [ht2_len]; congr 1; change L - t.val.length + 32 = L - (t.val.length - 32); omega
        · dsimp only
          have hs_a : ∑ j ∈ Finset.range 16, (t.val.getD j 0#u32).val = ∑ j ∈ Finset.range 16, gs (off + j) :=
            Finset.sum_congr rfl fun j _ => by dsimp only [gs, off]; conv_lhs => rw [ht_drop, m31_getD_drop]
          have hs_b : ∑ j ∈ Finset.range 16, ((t.drop 16#usize).val.getD j 0#u32).val =
              ∑ j ∈ Finset.range 16, gs (off + 16 + j) :=
            Finset.sum_congr rfl fun j _ => by
              dsimp only [gs, off]
              conv_lhs => rw [m31_slice_drop_val, m31_getD_drop, ht_drop, m31_getD_drop]
              change (s.val.getD (L - t.val.length + (16 + j)) 0#u32).val = _
              rw [Nat.add_assoc]
          rw [ht2_len, show L - (t.val.length - 32) = (off + 16) + 16 by omega,
            sum_range_add gs (off + 16) 16, sum_range_add gs off 16, va2, va1, ha_eq, hs_a, hs_b]
          dsimp only [off]; ring
      · rintro ⟨a, t⟩ ⟨ht_le, hk, ht_drop, ha_eq⟩
        dsimp only at ht_le hk ht_drop ha_eq ⊢
        have hlt32 : ¬ (Slice.len t ≥ 32#usize) := by
          change ¬ (32 ≤ (Slice.len t).val); rw [Slice.len_val, Slice.length]; omega
        unfold m31.M31.sum_loop0_loop0.body
        simp only [hlt32, ↓reduceIte]
        exact ⟨(a, t), rfl, ht_le, ht_drop, ha_eq⟩
    dsimp only at hs1_le hs1_drop hacc1_eq
    -- Inner loop 1: tail
    let rem := s1.val.length
    let off := L - rem
    obtain ⟨acc2, hl1, hacc2_eq⟩ :
        ∃ acc2 : U64, m31.M31.sum_loop0_loop1 acc1 s1 0#usize = .ok acc2 ∧
          acc2.val = acc.val + ∑ j ∈ Finset.range L, gs j := by
      unfold m31.M31.sum_loop0_loop1
      refine loop_spec
        (fun (x : U64 × Usize) => m31.M31.sum_loop0_loop1.body s1 x.1 x.2)
        (fun k x => x.2.val ≤ rem ∧ k = rem - x.2.val ∧
          x.1.val = acc.val + ∑ j ∈ Finset.range (off + x.2.val), gs j)
        (fun r => r.val = acc.val + ∑ j ∈ Finset.range L, gs j)
        ?_ ?_ rem (acc1, 0#usize)
        ⟨Nat.zero_le _, by simp, by simpa [off] using hacc1_eq⟩
      · rintro k ⟨a, i⟩ ⟨hi_le, hk, ha_eq⟩
        dsimp only at hi_le hk ha_eq ⊢
        have hi_lt : i < Slice.len s1 := by change i.val < (Slice.len s1).val; rw [Slice.len_val, Slice.length]; omega
        have hpre : ∑ j ∈ Finset.range (off + i.val), gs j ≤ (off + i.val) * p :=
          sum_range_lt fun j hj => hs j (by omega)
        have hpre_ub : (off + i.val) * p ≤ 1048576 * p := Nat.mul_le_mul_right p (by omega)
        have hgi : (s1.val.getD i.val 0#u32).val = gs (off + i.val) := by
          rw [hs1_drop, m31_getD_drop]
        have hbi : gs (off + i.val) < p := hs _ (by omega)
        have hadd : (core.num.U64.wrapping_add a (UScalar.cast .U64 (s1.val.getD i.val 0#u32))).val =
            a.val + gs (off + i.val) := by
          rw [add64 (by rw [cast64, hgi, ha_eq]; omega), cast64, hgi]
        have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
          have hbn := (Slice.len s1).hBounds; rw [← UScalar.size_def, Slice.len_val, Slice.length] at hbn
          exact f_usize_add i 1#usize (by change i.val + 1 < _; omega)
        unfold m31.M31.sum_loop0_loop1.body
        simp only [hi_lt, ↓reduceIte, lift, bind_ok, m31_slice_idx s1 i (by omega)]
        refine ⟨(_, core.num.Usize.wrapping_add i 1#usize), rfl, by dsimp only; rw [hi1]; omega, by dsimp only; rw [hi1]; omega, ?_⟩
        dsimp only; rw [hadd, ha_eq, hi1, ← Nat.add_assoc, Finset.sum_range_succ, Nat.add_assoc]
      · rintro ⟨a, i⟩ ⟨hi_le, hk, ha_eq⟩
        dsimp only at hi_le hk ha_eq ⊢
        have hi_lt : ¬ i < Slice.len s1 := by
          change ¬ i.val < (Slice.len s1).val; rw [Slice.len_val, Slice.length]; omega
        unfold m31.M31.sum_loop0_loop1.body
        simp only [hi_lt, ↓reduceIte]
        exact ⟨a, rfl, by rw [ha_eq, show off + i.val = L by omega]⟩
    obtain ⟨acc3, hmod, vacc3⟩ := modp acc2
    refine ⟨acc1, s1, acc2, acc3, hl0, hl1, hmod, by rw [vacc3]; exact Nat.mod_lt _ (by decide), ?_⟩
    rw [vacc3, cast_mod, hacc2_eq, Nat.cast_add, Nat.cast_sum]
  -- Outer loop: chunks of at most 1_048_576
  obtain ⟨acc_fin, hloop0, hacc_lt, hacc_F⟩ :
      ∃ acc_fin : U64, m31.M31.sum_loop0 xs 0#u64 = .ok acc_fin ∧
        acc_fin.val < p ∧ (acc_fin.val : F) = ∑ j ∈ Finset.range N, (g j : F) := by
    unfold m31.M31.sum_loop0
    refine loop_spec
      (fun (x : Slice m31.M31 × U64) => m31.M31.sum_loop0.body x.1 x.2)
      (fun k x => x.1.val.length ≤ N ∧ k = (x.1.val.length + 1048575) / 1048576 ∧
        x.1.val = xs.val.drop (N - x.1.val.length) ∧ x.2.val < p ∧
        (x.2.val : F) = ∑ j ∈ Finset.range (N - x.1.val.length), (g j : F))
      (fun r => r.val < p ∧ (r.val : F) = ∑ j ∈ Finset.range N, (g j : F))
      ?_ ?_ ((N + 1048575) / 1048576) (xs, 0#u64)
      ⟨le_refl N, rfl, by simp [N], by change (0#u64).val < p; decide, by simp [N]⟩
    · rintro k ⟨t, acc⟩ ⟨ht_le, hk, ht_drop, hacc_lt, hacc_F⟩
      dsimp only at ht_le hk ht_drop hacc_lt hacc_F ⊢
      have ht_pos : 0 < t.val.length := by omega
      have hne : core.slice.Slice.is_empty t = .ok false := by
        simp only [core.slice.Slice.is_empty, Slice.length, show t.val.length ≠ 0 by omega, decide_false]
      let off := N - t.val.length
      let clenU : Usize := if Slice.len t > 1048576#usize then 1048576#usize else Slice.len t
      have hclen : clenU.val = min 1048576 t.val.length := by
        unfold clenU
        by_cases h : Slice.len t > 1048576#usize
        · have hl : 1048576 < t.val.length := by simpa [Slice.len_val, Slice.length] using h
          rw [if_pos h, Nat.min_eq_left (le_of_lt hl)]; rfl
        · have hl : t.val.length ≤ 1048576 := by
            have h' : ¬ (1048576#usize).val < (Slice.len t).val := h
            rw [Slice.len_val, Slice.length] at h'; change ¬ 1048576 < t.val.length at h'; omega
          rw [if_neg h, Slice.len_val, Slice.length, Nat.min_eq_right hl]
      obtain ⟨s, hs_eq, hs_val⟩ := m31_slice_take t clenU (by rw [hclen]; exact Nat.min_le_right _ _)
      have hs_len : s.val.length = clenU.val := by
        rw [hs_val, List.length_take]; exact Nat.min_eq_left (by rw [hclen]; exact Nat.min_le_right _ _)
      have hs_b : ∀ j < s.val.length, (s.val.getD j 0#u32).val < p := fun j hj => by
        rw [hs_val, m31_getD_take _ _ _ (by omega), ht_drop, m31_getD_drop]
        exact hxs _ (by omega)
      obtain ⟨acc1, s1, acc2, acc3, hl0, hl1, hmod, hacc3_lt, hacc3_F⟩ :=
        chunk_ok s acc (by rw [hs_len, hclen]; exact Nat.min_le_left _ _) hacc_lt hs_b
      have hdrop := m31_slice_drop t clenU (by rw [hclen]; exact Nat.min_le_right _ _)
      have hclen_res : (if Slice.len t > 1048576#usize then ok 1048576#usize else ok (Slice.len t)) = .ok clenU := by
        unfold clenU; split_ifs <;> rfl
      unfold m31.M31.sum_loop0.body
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hclen_res, hs_eq, hl0, hl1, p64_ok, hmod, hdrop, bind_ok, uncurry_pair]
      have ht'_len : (t.drop clenU).val.length = t.val.length - clenU.val := by
        rw [m31_slice_drop_val, List.length_drop]
      refine ⟨(t.drop clenU, acc3), rfl, by dsimp only; omega, by dsimp only; omega, ?_, hacc3_lt, ?_⟩
      · dsimp only; conv_lhs => rw [m31_slice_drop_val, ht_drop, List.drop_drop]
        rw [ht'_len]; congr 1; omega
      · dsimp only
        rw [ht'_len, show N - (t.val.length - clenU.val) = off + clenU.val by omega]
        have hsum_F : ∑ j ∈ Finset.range (off + clenU.val), (g j : F) =
            (∑ j ∈ Finset.range off, (g j : F)) + ∑ j ∈ Finset.range clenU.val, (g (off + j) : F) := by
          rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, sum_range_add]
        rw [hsum_F, hacc3_F, hacc_F, hs_len]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < clenU.val := Finset.mem_range.mp hj
        rw [hs_val, m31_getD_take _ _ _ hj', ht_drop, m31_getD_drop]
    · rintro ⟨t, acc⟩ ⟨ht_le, hk, ht_drop, hacc_lt, hacc_F⟩
      dsimp only at ht_le hk ht_drop hacc_lt hacc_F ⊢
      have ht0 : t.val.length = 0 := by omega
      have he : core.slice.Slice.is_empty t = .ok true := by
        simp only [core.slice.Slice.is_empty, Slice.length, ht0, decide_true]
      unfold m31.M31.sum_loop0.body
      simp only [he, ↓reduceIte, bind_ok]
      exact ⟨acc, rfl, hacc_lt, by simpa [ht0] using hacc_F⟩
  refine ⟨UScalar.cast .U32 acc_fin, ?_, ?_, ?_⟩
  · unfold m31.M31.sum; simp only [hloop0, lift, bind_ok]
  · rw [cast32 (lt_trans hacc_lt (by decide))]; exact hacc_lt
  · rw [cast32 (lt_trans hacc_lt (by decide))]; exact hacc_F

private theorem horner_step (f : ℕ → F) (x : F) (m n : ℕ) (hm : 0 < m) :
    (∑ j ∈ Finset.range n, f (m + j) * x ^ j) * x + f (m - 1) =
      ∑ j ∈ Finset.range (n + 1), f (m - 1 + j) * x ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, add_right_comm, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [mul_assoc, ← pow_succ, show m - 1 + (n + 1) = m + n by omega]

/-- **`M31::eval_poly`** evaluates `∑ j < coeffs.len, coeffs[j] * x^j` in `ZMod p`. -/
theorem m31_eval_poly_correct (coeffs : Slice m31.M31) (x : m31.M31)
    (hc : ∀ j < coeffs.val.length, (coeffs.val.getD j 0#u32).val < p) (hx : x.val < p) :
    ∃ r : m31.M31, m31.M31.eval_poly coeffs x = .ok r ∧ r.val < p ∧
      (r.val : F) = ∑ j ∈ Finset.range coeffs.val.length,
        ((coeffs.val.getD j 0#u32).val : F) * (x.val : F) ^ j := by
  have hp : p = 2147483647 := rfl
  let N := coeffs.val.length
  let cf : ℕ → F := fun j => ((coeffs.val.getD j 0#u32).val : F)
  let xF : F := (x.val : F)
  by_cases hN0 : coeffs.val.length = 0
  · refine ⟨m31.M31.ZERO, ?_, by unfold m31.M31.ZERO; decide, ?_⟩
    · unfold m31.M31.eval_poly
      simp only [core.slice.Slice.is_empty, Slice.length, hN0, decide_true, ↓reduceIte, bind_ok]
    · simp only [hN0, Finset.range_zero, Finset.sum_empty]; unfold m31.M31.ZERO; rfl
  · have hne : core.slice.Slice.is_empty coeffs = .ok false := by
      simp only [core.slice.Slice.is_empty, Slice.length, hN0, decide_false]
    set x1 : U64 := UScalar.cast .U64 x
    have hx1_v : x1.val = x.val := cast64 x
    have Bx1 : x1.val < p := by rw [hx1_v]; exact hx
    have hmul_b : ∀ u v : U64, u.val < p → v.val < p →
        (core.num.U64.wrapping_mul u v).val = u.val * v.val ∧ u.val * v.val ≤ (p - 1) * (p - 1) := by
      intro u v hu hv
      have B : u.val * v.val ≤ (p - 1) * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
      exact ⟨mul64 (lt_of_le_of_lt B (by decide)), B⟩
    have hQ : (p - 1) * (p - 1) = 4611686009837453316 := rfl
    obtain ⟨hm11, _⟩ := hmul_b x1 x1 Bx1 Bx1
    obtain ⟨x2, hx2, vx2⟩ := modp (core.num.U64.wrapping_mul x1 x1)
    have Bx2 : x2.val < p := by rw [vx2]; exact Nat.mod_lt _ (by decide)
    have Fx2 : (x2.val : F) = xF ^ 2 := by rw [vx2, cast_mod, hm11, hx1_v]; push_cast; ring
    obtain ⟨hm21, _⟩ := hmul_b x2 x1 Bx2 Bx1
    obtain ⟨x3, hx3, vx3⟩ := modp (core.num.U64.wrapping_mul x2 x1)
    have Bx3 : x3.val < p := by rw [vx3]; exact Nat.mod_lt _ (by decide)
    have Fx3 : (x3.val : F) = xF ^ 3 := by rw [vx3, cast_mod, hm21, Nat.cast_mul, Fx2, hx1_v]; ring
    obtain ⟨hm22, _⟩ := hmul_b x2 x2 Bx2 Bx2
    obtain ⟨x4, hx4, vx4⟩ := modp (core.num.U64.wrapping_mul x2 x2)
    have Bx4 : x4.val < p := by rw [vx4]; exact Nat.mod_lt _ (by decide)
    have Fx4 : (x4.val : F) = xF ^ 4 := by rw [vx4, cast_mod, hm22, Nat.cast_mul, Fx2]; ring
    -- Loop 0: degree-4 Horner from top
    obtain ⟨⟨c1, acc0⟩, hloop0, hc1_le, hc1_take, hacc0_lt, hacc0_F⟩ :
        ∃ y : Slice m31.M31 × U64,
          m31.M31.eval_poly_loop0 pU coeffs x1 x2 x3 x4 0#u64 = .ok y ∧
          y.1.val.length ≤ N ∧ y.1.val = coeffs.val.take y.1.val.length ∧
          y.2.val < p ∧ (y.2.val : F) = ∑ j ∈ Finset.range (N - y.1.val.length), cf (y.1.val.length + j) * xF ^ j := by
      unfold m31.M31.eval_poly_loop0
      refine loop_spec
        (fun (y : Slice m31.M31 × U64) => m31.M31.eval_poly_loop0.body pU x1 x2 x3 x4 y.1 y.2)
        (fun k y => y.1.val.length ≤ N ∧ k = y.1.val.length / 4 ∧ y.1.val = coeffs.val.take y.1.val.length ∧
          y.2.val < p ∧ (y.2.val : F) = ∑ j ∈ Finset.range (N - y.1.val.length), cf (y.1.val.length + j) * xF ^ j)
        (fun y => y.1.val.length ≤ N ∧ y.1.val = coeffs.val.take y.1.val.length ∧
          y.2.val < p ∧ (y.2.val : F) = ∑ j ∈ Finset.range (N - y.1.val.length), cf (y.1.val.length + j) * xF ^ j)
        ?_ ?_ (N / 4) (coeffs, 0#u64)
        ⟨le_refl N, rfl, by simp [N], by change (0#u64).val < p; decide, by simp [N]⟩
      · rintro k ⟨cs, acc⟩ ⟨hle, hk, htake, hacc_lt, hacc_F⟩
        dsimp only at hle hk htake hacc_lt hacc_F ⊢
        have h4 : 4 ≤ cs.val.length := by omega
        have hge4 : Slice.len cs ≥ 4#usize := by
          change (4#usize).val ≤ (Slice.len cs).val; rw [Slice.len_val, Slice.length]; exact h4
        set base := core.num.Usize.wrapping_sub (Slice.len cs) 4#usize
        have hbase : base.val = cs.val.length - 4 := by
          rw [f_usize_sub (Slice.len cs) 4#usize (by change 4 ≤ (Slice.len cs).val; rw [Slice.len_val, Slice.length]; exact h4),
            Slice.len_val, Slice.length]; rfl
        have hdrop := m31_slice_drop cs base (by rw [hbase]; omega)
        set t := cs.drop base
        have ht_len : t.val.length = 4 := by rw [m31_slice_drop_val, List.length_drop, hbase]; omega
        have ht_get : ∀ d < 4, t.val.getD d 0#u32 = coeffs.val.getD (base.val + d) 0#u32 := fun d hd => by
          rw [m31_slice_drop_val, m31_getD_drop, htake, m31_getD_take _ _ _ (by omega)]
        have ht_b : ∀ d < 4, (t.val.getD d 0#u32).val < p := fun d hd => by
          rw [ht_get d hd]; exact hc _ (by omega)
        obtain ⟨mp4, Bp4⟩ := hmul_b acc x4 hacc_lt Bx4; rw [hQ] at Bp4
        obtain ⟨mp3, Bp3⟩ := hmul_b (UScalar.cast .U64 (t.val.getD 3 0#u32)) x3 (by rw [cast64]; exact ht_b 3 (by omega)) Bx3
        rw [cast64] at mp3 Bp3; rw [hQ] at Bp3
        obtain ⟨mp2, Bp2⟩ := hmul_b (UScalar.cast .U64 (t.val.getD 2 0#u32)) x2 (by rw [cast64]; exact ht_b 2 (by omega)) Bx2
        rw [cast64] at mp2 Bp2; rw [hQ] at Bp2
        obtain ⟨mp1, Bp1⟩ := hmul_b (UScalar.cast .U64 (t.val.getD 1 0#u32)) x1 (by rw [cast64]; exact ht_b 1 (by omega)) Bx1
        rw [cast64] at mp1 Bp1; rw [hQ] at Bp1
        have Bc0 : (UScalar.cast .U64 (t.val.getD 0 0#u32)).val < p := by rw [cast64]; exact ht_b 0 (by omega)
        have ha1 : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc x4)
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 3 0#u32)) x3)).val =
            acc.val * x4.val + (t.val.getD 3 0#u32).val * x3.val := by
          rw [add64 (by omega), mp4, mp3]
        have ha2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc x4)
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 3 0#u32)) x3))
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 2 0#u32)) x2)).val =
            acc.val * x4.val + (t.val.getD 3 0#u32).val * x3.val + (t.val.getD 2 0#u32).val * x2.val := by
          rw [add64 (by rw [ha1]; omega), ha1, mp2]
        have ha3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
            (core.num.U64.wrapping_mul acc x4)
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 3 0#u32)) x3))
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 2 0#u32)) x2))
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 1 0#u32)) x1)).val =
            acc.val * x4.val + (t.val.getD 3 0#u32).val * x3.val + (t.val.getD 2 0#u32).val * x2.val +
              (t.val.getD 1 0#u32).val * x1.val := by
          rw [add64 (by rw [ha2]; omega), ha2, mp1]
        have ha4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
            (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc x4)
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 3 0#u32)) x3))
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 2 0#u32)) x2))
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 1 0#u32)) x1))
            (UScalar.cast .U64 (t.val.getD 0 0#u32))).val =
            acc.val * x4.val + (t.val.getD 3 0#u32).val * x3.val + (t.val.getD 2 0#u32).val * x2.val +
              (t.val.getD 1 0#u32).val * x1.val + (t.val.getD 0 0#u32).val := by
          rw [add64 (by rw [ha3]; omega), ha3, cast64 (t.val.getD 0 0#u32)]
        obtain ⟨acc1, hacc1, vacc1⟩ := modp (core.num.U64.wrapping_add (core.num.U64.wrapping_add
          (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc x4)
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 3 0#u32)) x3))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 2 0#u32)) x2))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (t.val.getD 1 0#u32)) x1))
          (UScalar.cast .U64 (t.val.getD 0 0#u32)))
        obtain ⟨cs1, hcs1, hcs1_val⟩ := m31_slice_take cs base (by rw [hbase]; omega)
        have hcs1_len : cs1.val.length = cs.val.length - 4 := by
          rw [hcs1_val, List.length_take, hbase]; exact Nat.min_eq_left (by omega)
        unfold m31.M31.eval_poly_loop0.body
        dsimp only [base] at hdrop hcs1
        have hi3 := m31_slice_idx_k t 3#usize 3 rfl (by omega)
        have hi2 := m31_slice_idx_k t 2#usize 2 rfl (by omega)
        have hi1 := m31_slice_idx_k t 1#usize 1 rfl (by omega)
        have hi0 := m31_slice_idx_k t 0#usize 0 rfl (by omega)
        simp only [hge4, ↓reduceIte, lift, bind_ok, hdrop, hi3, hi2, hi1, hi0, hacc1, hcs1]
        refine ⟨(cs1, acc1), rfl, by dsimp only; omega, by dsimp only; omega, ?_, by rw [vacc1]; exact Nat.mod_lt _ (by decide), ?_⟩
        · dsimp only; conv_lhs => rw [hcs1_val, htake, List.take_take]
          rw [hcs1_len, hbase, Nat.min_eq_left (by omega)]
        · dsimp only
          have hs1 := horner_step cf xF cs.val.length (N - cs.val.length) (by omega)
          have hs2 := horner_step cf xF (cs.val.length - 1) (N - cs.val.length + 1) (by omega)
          have hs3 := horner_step cf xF (cs.val.length - 2) (N - cs.val.length + 2) (by omega)
          have hs4 := horner_step cf xF (cs.val.length - 3) (N - cs.val.length + 3) (by omega)
          rw [show cs.val.length - 1 - 1 = cs.val.length - 2 by omega] at hs2
          rw [show cs.val.length - 2 - 1 = cs.val.length - 3 by omega] at hs3
          rw [show cs.val.length - 3 - 1 = cs.val.length - 4 by omega] at hs4
          rw [hcs1_len, show N - (cs.val.length - 4) = N - cs.val.length + 3 + 1 by omega]
          rw [← hs4, ← hs3, ← hs2, ← hs1, ← hacc_F]
          rw [vacc1, cast_mod, ha4]
          push_cast
          rw [Fx4, Fx3, Fx2, hx1_v, ht_get 3 (by omega), ht_get 2 (by omega),
            ht_get 1 (by omega), ht_get 0 (by omega)]
          simp only [hbase, cf, show cs.val.length - 4 + 3 = cs.val.length - 1 by omega,
            show cs.val.length - 4 + 2 = cs.val.length - 2 by omega,
            show cs.val.length - 4 + 1 = cs.val.length - 3 by omega, Nat.add_zero]
          ring
      · rintro ⟨cs, acc⟩ ⟨hle, hk, htake, hacc_lt, hacc_F⟩
        dsimp only at hle hk htake hacc_lt hacc_F ⊢
        have hlt4 : ¬ (Slice.len cs ≥ 4#usize) := by
          change ¬ (4 ≤ (Slice.len cs).val); rw [Slice.len_val, Slice.length]; omega
        unfold m31.M31.eval_poly_loop0.body
        simp only [hlt4, ↓reduceIte]
        exact ⟨(cs, acc), rfl, hle, htake, hacc_lt, hacc_F⟩
    dsimp only at hc1_le hc1_take hacc0_lt hacc0_F
    -- Loop 1: degree-1 Horner tail
    obtain ⟨acc1, hloop1, hacc1_lt, hacc1_F⟩ :
        ∃ acc1 : U64, m31.M31.eval_poly_loop1 pU c1 x1 acc0 (Slice.len c1) = .ok acc1 ∧
          acc1.val < p ∧ (acc1.val : F) = ∑ j ∈ Finset.range N, cf j * xF ^ j := by
      unfold m31.M31.eval_poly_loop1
      refine loop_spec
        (fun (y : U64 × Usize) => m31.M31.eval_poly_loop1.body pU c1 x1 y.1 y.2)
        (fun k y => y.2.val ≤ c1.val.length ∧ k = y.2.val ∧ y.1.val < p ∧
          (y.1.val : F) = ∑ j ∈ Finset.range (N - y.2.val), cf (y.2.val + j) * xF ^ j)
        (fun r => r.val < p ∧ (r.val : F) = ∑ j ∈ Finset.range N, cf j * xF ^ j)
        ?_ ?_ c1.val.length (acc0, Slice.len c1)
        ⟨by rw [Slice.len_val, Slice.length], by rw [Slice.len_val, Slice.length], hacc0_lt,
          by rw [Slice.len_val, Slice.length]; exact hacc0_F⟩
      · rintro k ⟨acc, i⟩ ⟨hi_le, hk, hacc_lt, hacc_F⟩
        dsimp only at hi_le hk hacc_lt hacc_F ⊢
        have hpos : i > 0#usize := by change 0 < i.val; omega
        set i' := core.num.Usize.wrapping_sub i 1#usize
        have hi' : i'.val = i.val - 1 := by
          rw [f_usize_sub i 1#usize (by change 1 ≤ i.val; omega)]; rfl
        have hgc : c1.val.getD i'.val 0#u32 = coeffs.val.getD (i.val - 1) 0#u32 := by
          rw [hc1_take, m31_getD_take _ _ _ (by omega), hi']
        have hbc : (c1.val.getD i'.val 0#u32).val < p := by rw [hgc]; exact hc _ (by omega)
        obtain ⟨hm, Bm⟩ := hmul_b acc x1 hacc_lt Bx1; rw [hQ] at Bm
        have hadd : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc x1)
            (UScalar.cast .U64 (c1.val.getD i'.val 0#u32))).val =
            acc.val * x1.val + (c1.val.getD i'.val 0#u32).val := by
          rw [add64 (by rw [hm, cast64 (c1.val.getD i'.val 0#u32)]; omega), hm, cast64 (c1.val.getD i'.val 0#u32)]
        obtain ⟨acc', hacc', vacc'⟩ := modp (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc x1)
          (UScalar.cast .U64 (c1.val.getD i'.val 0#u32)))
        have hidx := m31_slice_idx c1 i' (by omega)
        dsimp only [i'] at hidx hacc'
        unfold m31.M31.eval_poly_loop1.body
        simp only [hpos, ↓reduceIte, lift, bind_ok, hidx, hacc']
        refine ⟨(acc', i'), rfl, by dsimp only; omega, by dsimp only; omega, by rw [vacc']; exact Nat.mod_lt _ (by decide), ?_⟩
        dsimp only
        have hs := horner_step cf xF i.val (N - i.val) (by omega)
        rw [hi', show N - (i.val - 1) = N - i.val + 1 by omega, ← hs, ← hacc_F]
        rw [vacc', cast_mod, hadd, Nat.cast_add, Nat.cast_mul, hx1_v, hgc]
      · rintro ⟨acc, i⟩ ⟨hi_le, hk, hacc_lt, hacc_F⟩
        dsimp only at hi_le hk hacc_lt hacc_F ⊢
        have h0 : ¬ i > 0#usize := by change ¬ 0 < i.val; omega
        have hi0 : i.val = 0 := by omega
        unfold m31.M31.eval_poly_loop1.body
        simp only [h0, ↓reduceIte]
        exact ⟨acc, rfl, hacc_lt, by simpa [hi0] using hacc_F⟩
    refine ⟨UScalar.cast .U32 acc1, ?_, ?_, ?_⟩
    · unfold m31.M31.eval_poly
      dsimp only [x1] at hx2 hx3 hx4 hloop0 hloop1
      simp only [hne, Bool.false_eq_true, ↓reduceIte, p64_ok, hx2, hx3, hx4, hloop0, hloop1, lift, bind_ok, uncurry_pair]
    · rw [cast32 (lt_trans hacc1_lt (by decide))]; exact hacc1_lt
    · rw [cast32 (lt_trans hacc1_lt (by decide))]; exact hacc1_F

#print axioms from_canonical_correct
#print axioms qm31_mul_correct
#print axioms sub_correct
#print axioms reduce_correct
#print axioms add_correct
#print axioms neg_correct
#print axioms mul_correct
#print axioms add_wide_correct
#print axioms sub_wide_correct
#print axioms mul_wide_correct
#print axioms m31_dot_product_correct
#print axioms m31_sum_correct
#print axioms m31_eval_poly_correct

end SolmathFields.Correct
