import KoalaBear
import Mathlib.RingTheory.AdjoinRoot

/-! # `KoalaBearExt4` computes in `KoalaBear[X] / (X^4 - 3)`

Every public operation on `koala_bear::KoalaBearExt4` (`ZERO`, `ONE`, `new`, `coords`,
`from_base`, `add`, `sub`, `neg`, `mul`, `square`, `mul_base`, `try_inv`, `from_le_bytes`,
`to_le_bytes`) is proved overflow-free and exact in `EKB = FKB[X] / (X^4 - 3)`. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct.KoalaBearExt
open Aeneas Aeneas.Std Aeneas.Std.Result Polynomial
open SolmathFields.Correct SolmathFields.Correct.KoalaBear

/-! ## The quartic extension `FKB[X] / (X^4 - 3)` -/

/-- The defining binomial `X^4 - 3` over `FKB = ZMod 2130706433`. -/
noncomputable def kbExt4Poly : FKB[X] := X ^ 4 - C 3

abbrev EKB := AdjoinRoot kbExt4Poly

/-- `X` in `EKB`. -/
noncomputable def xKB : EKB := AdjoinRoot.root kbExt4Poly

theorem xKB_pow4 : xKB ^ 4 = 3 := by
  have h : Polynomial.aeval xKB kbExt4Poly = 0 := by
    unfold xKB; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [kbExt4Poly, map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at h
  linear_combination h

/-- The element with coordinates `c 0, c 1, c 2, c 3` on `1, X, X^2, X^3`. -/
noncomputable def embed (c : ℕ → FKB) : EKB :=
  algebraMap FKB EKB (c 0) + algebraMap FKB EKB (c 1) * xKB +
    algebraMap FKB EKB (c 2) * xKB ^ 2 + algebraMap FKB EKB (c 3) * xKB ^ 3

/-- The value of a `KoalaBearExt4` in `EKB`. -/
noncomputable def absE (a : koala_bear.KoalaBearExt4) : EKB :=
  embed fun k => (lb a k : FKB)

/-- Every limb of a `KoalaBearExt4` is canonical (`< pKB`). -/
def CanonE (a : koala_bear.KoalaBearExt4) : Prop := ∀ k < 4, lb a k < pKB

theorem embed_congr {c d : ℕ → FKB} (h : ∀ k < 4, c k = d k) : embed c = embed d := by
  unfold embed; rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

theorem embed_add (c d : ℕ → FKB) : embed (fun k => c k + d k) = embed c + embed d := by
  simp only [embed, map_add]; ring

theorem embed_sub (c d : ℕ → FKB) : embed (fun k => c k - d k) = embed c - embed d := by
  simp only [embed, map_sub]; ring

theorem embed_neg (c : ℕ → FKB) : embed (fun k => -c k) = -embed c := by
  simp only [embed, map_neg]; ring

theorem embed_smul (c : ℕ → FKB) (s : FKB) :
    embed (fun k => c k * s) = embed c * algebraMap FKB EKB s := by
  simp only [embed, map_mul]; ring

theorem embed_mul (x y : ℕ → FKB) :
    embed (fun k =>
      if k = 0 then x 0 * y 0 + 3 * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1)
      else if k = 1 then x 0 * y 1 + x 1 * y 0 + 3 * (x 2 * y 3 + x 3 * y 2)
      else if k = 2 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + 3 * (x 3 * y 3)
      else x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0) =
    embed x * embed y := by
  unfold embed
  simp only [ite_true, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 2 by decide, ite_false, map_add, map_mul, map_ofNat]
  linear_combination
    (algebraMap FKB EKB (x 1) * algebraMap FKB EKB (y 3) +
      algebraMap FKB EKB (x 2) * algebraMap FKB EKB (y 2) +
      algebraMap FKB EKB (x 3) * algebraMap FKB EKB (y 1) +
      (algebraMap FKB EKB (x 2) * algebraMap FKB EKB (y 3) +
        algebraMap FKB EKB (x 3) * algebraMap FKB EKB (y 2)) * xKB +
      algebraMap FKB EKB (x 3) * algebraMap FKB EKB (y 3) * xKB ^ 2) * (-xKB_pow4)

theorem make_spec (w x y z : U32) (g : ℕ → FKB)
    (cw : w.val < pKB) (cx : x.val < pKB) (cy : y.val < pKB) (cz : z.val < pKB)
    (vw : (w.val : FKB) = g 0) (vx : (x.val : FKB) = g 1)
    (vy : (y.val : FKB) = g 2) (vz : (z.val : FKB) = g 3) :
    CanonE (Array.make 4#usize [w, x, y, z]) ∧
      ∀ k < 4, (lb (Array.make 4#usize [w, x, y, z]) k : FKB) = g k := by
  constructor
  · intro k hk; interval_cases k
    · exact cw
    · exact cx
    · exact cy
    · exact cz
  · intro k hk; interval_cases k
    · exact vw
    · exact vx
    · exact vy
    · exact vz

/-! ## Constants and constructors -/

theorem zero_correct :
    CanonE koala_bear.KoalaBearExt4.ZERO ∧ absE koala_bear.KoalaBearExt4.ZERO = 0 := by
  have hz : koala_bear.KoalaBearExt4.ZERO = Array.make 4#usize [0#u32, 0#u32, 0#u32, 0#u32] := by
    unfold koala_bear.KoalaBearExt4.ZERO; rfl
  rw [hz]
  constructor
  · intro k hk; interval_cases k <;> decide
  · unfold absE embed; simp [lb0, lb1, lb2, lb3]

theorem one_correct :
    CanonE koala_bear.KoalaBearExt4.ONE ∧ absE koala_bear.KoalaBearExt4.ONE = 1 := by
  have ho : koala_bear.KoalaBearExt4.ONE = Array.make 4#usize [1#u32, 0#u32, 0#u32, 0#u32] := by
    unfold koala_bear.KoalaBearExt4.ONE; rfl
  rw [ho]
  constructor
  · intro k hk; interval_cases k <;> decide
  · unfold absE embed; simp [lb0, lb1, lb2, lb3]

theorem new_correct (a b c d : koala_bear.KoalaBear) :
    ∃ r, koala_bear.KoalaBearExt4.new a b c d = .ok r ∧
      lb r 0 = a.val ∧ lb r 1 = b.val ∧ lb r 2 = c.val ∧ lb r 3 = d.val ∧
      ((a.val < pKB ∧ b.val < pKB ∧ c.val < pKB ∧ d.val < pKB) → CanonE r) ∧
      absE r = embed (fun k => if k = 0 then a.val else if k = 1 then b.val
        else if k = 2 then c.val else d.val) := by
  refine ⟨Array.make 4#usize [a, b, c, d], rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rintro ⟨ha, hb, hc, hd⟩ k hk
    interval_cases k
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · unfold absE; exact embed_congr fun k hk => by interval_cases k <;> rfl

private theorem array4_eta {α : Type} [Inhabited α] (a : Array α 4#usize) :
    Array.make 4#usize
      [a.val.getD 0 default, a.val.getD 1 default, a.val.getD 2 default, a.val.getD 3 default] = a := by
  rcases a with ⟨l⟩
  rcases l with _ | ⟨x0, l⟩
  rcases l with _ | ⟨x1, l⟩
  rcases l with _ | ⟨x2, l⟩
  rcases l with _ | ⟨x3, l⟩
  rcases l with ⟨⟩
  rfl

theorem coords_correct (a : koala_bear.KoalaBearExt4) :
    ∃ c, koala_bear.KoalaBearExt4.coords a = .ok c ∧
      (∀ k < 4, lb c k = lb a k) ∧ c = a := by
  unfold koala_bear.KoalaBearExt4.coords
  simp only [ix0, ix1, ix2, ix3, bind_ok]
  have heq := array4_eta a
  refine ⟨_, rfl, ?_, heq⟩
  intro k _; rw [heq]

theorem from_base_correct (v : koala_bear.KoalaBear) :
    ∃ r, koala_bear.KoalaBearExt4.from_base v = .ok r ∧
      (v.val < pKB → CanonE r) ∧
      absE r = algebraMap FKB EKB (v.val : FKB) := by
  refine ⟨Array.make 4#usize [v, 0#u32, 0#u32, 0#u32], rfl, ?_, ?_⟩
  · intro hv k hk; interval_cases k
    · exact hv
    · rw [lb1]; decide
    · rw [lb2]; decide
    · rw [lb3]; decide
  · unfold absE embed; simp [lb0, lb1, lb2, lb3]

/-! ## Addition, subtraction, negation, scalar multiplication -/

/-- **`KoalaBearExt4::add`** adds coordinatewise in `FKB`, for all inputs without overflow. -/
theorem add_correct (a b : koala_bear.KoalaBearExt4) :
    ∃ r, koala_bear.KoalaBearExt4.add a b = .ok r ∧ CanonE r ∧
      (∀ k < 4, (lb r k : FKB) = lb a k + lb b k) ∧ absE r = absE a + absE b := by
  obtain ⟨r0, h0, c0, w0⟩ := KoalaBear.add_correct (a.val.getD 0 default) (b.val.getD 0 default)
  obtain ⟨r1, h1, c1, w1⟩ := KoalaBear.add_correct (a.val.getD 1 default) (b.val.getD 1 default)
  obtain ⟨r2, h2, c2, w2⟩ := KoalaBear.add_correct (a.val.getD 2 default) (b.val.getD 2 default)
  obtain ⟨r3, h3, c3, w3⟩ := KoalaBear.add_correct (a.val.getD 3 default) (b.val.getD 3 default)
  obtain ⟨C, V⟩ := make_spec r0 r1 r2 r3 (fun k => (lb a k : FKB) + lb b k) c0 c1 c2 c3
    w0 w1 w2 w3
  refine ⟨_, ?_, C, V, ?_⟩
  · unfold koala_bear.KoalaBearExt4.add
    simp only [ix0, ix1, ix2, ix3, h0, h1, h2, h3, bind_ok]
  · unfold absE; rw [embed_congr V, embed_add]

/-- **`KoalaBearExt4::sub`** subtracts coordinatewise in `FKB` for canonical right operand. -/
theorem sub_correct (a b : koala_bear.KoalaBearExt4) (hb : CanonE b) :
    ∃ r, koala_bear.KoalaBearExt4.sub a b = .ok r ∧ CanonE r ∧
      (∀ k < 4, (lb r k : FKB) = lb a k - lb b k) ∧ absE r = absE a - absE b := by
  have hb0 : (b.val.getD 0 default).val ≤ (a.val.getD 0 default).val + pKB := by
    have := hb 0 (by omega); change lb b 0 ≤ lb a 0 + pKB; omega
  have hb1 : (b.val.getD 1 default).val ≤ (a.val.getD 1 default).val + pKB := by
    have := hb 1 (by omega); change lb b 1 ≤ lb a 1 + pKB; omega
  have hb2 : (b.val.getD 2 default).val ≤ (a.val.getD 2 default).val + pKB := by
    have := hb 2 (by omega); change lb b 2 ≤ lb a 2 + pKB; omega
  have hb3 : (b.val.getD 3 default).val ≤ (a.val.getD 3 default).val + pKB := by
    have := hb 3 (by omega); change lb b 3 ≤ lb a 3 + pKB; omega
  obtain ⟨r0, h0, c0, w0⟩ := KoalaBear.sub_correct (a.val.getD 0 default) (b.val.getD 0 default) hb0
  obtain ⟨r1, h1, c1, w1⟩ := KoalaBear.sub_correct (a.val.getD 1 default) (b.val.getD 1 default) hb1
  obtain ⟨r2, h2, c2, w2⟩ := KoalaBear.sub_correct (a.val.getD 2 default) (b.val.getD 2 default) hb2
  obtain ⟨r3, h3, c3, w3⟩ := KoalaBear.sub_correct (a.val.getD 3 default) (b.val.getD 3 default) hb3
  obtain ⟨C, V⟩ := make_spec r0 r1 r2 r3 (fun k => (lb a k : FKB) - lb b k) c0 c1 c2 c3
    w0 w1 w2 w3
  refine ⟨_, ?_, C, V, ?_⟩
  · unfold koala_bear.KoalaBearExt4.sub
    simp only [ix0, ix1, ix2, ix3, h0, h1, h2, h3, bind_ok]
  · unfold absE; rw [embed_congr V, embed_sub]

/-- **`KoalaBearExt4::neg`** negates coordinatewise in `FKB` for canonical input. -/
theorem neg_correct (a : koala_bear.KoalaBearExt4) (ha : CanonE a) :
    ∃ r, koala_bear.KoalaBearExt4.neg a = .ok r ∧ CanonE r ∧
      (∀ k < 4, (lb r k : FKB) = -(lb a k : FKB)) ∧ absE r = -absE a := by
  obtain ⟨r0, h0, c0, w0⟩ := KoalaBear.neg_correct (a.val.getD 0 default) (ha 0 (by omega)).le
  obtain ⟨r1, h1, c1, w1⟩ := KoalaBear.neg_correct (a.val.getD 1 default) (ha 1 (by omega)).le
  obtain ⟨r2, h2, c2, w2⟩ := KoalaBear.neg_correct (a.val.getD 2 default) (ha 2 (by omega)).le
  obtain ⟨r3, h3, c3, w3⟩ := KoalaBear.neg_correct (a.val.getD 3 default) (ha 3 (by omega)).le
  obtain ⟨C, V⟩ := make_spec r0 r1 r2 r3 (fun k => -(lb a k : FKB)) c0 c1 c2 c3 w0 w1 w2 w3
  refine ⟨_, ?_, C, V, ?_⟩
  · unfold koala_bear.KoalaBearExt4.neg
    simp only [ix0, ix1, ix2, ix3, h0, h1, h2, h3, bind_ok]
  · unfold absE; rw [embed_congr V, embed_neg]

/-- **`KoalaBearExt4::mul_base`** scales every coordinate by a base-field element. -/
theorem mul_base_correct (a : koala_bear.KoalaBearExt4) (s : koala_bear.KoalaBear) :
    ∃ r, koala_bear.KoalaBearExt4.mul_base a s = .ok r ∧ CanonE r ∧
      (∀ k < 4, (lb r k : FKB) = lb a k * s.val) ∧
      absE r = absE a * algebraMap FKB EKB (s.val : FKB) := by
  obtain ⟨r0, h0, c0, w0⟩ := KoalaBear.mul_correct (a.val.getD 0 default) s
  obtain ⟨r1, h1, c1, w1⟩ := KoalaBear.mul_correct (a.val.getD 1 default) s
  obtain ⟨r2, h2, c2, w2⟩ := KoalaBear.mul_correct (a.val.getD 2 default) s
  obtain ⟨r3, h3, c3, w3⟩ := KoalaBear.mul_correct (a.val.getD 3 default) s
  obtain ⟨C, V⟩ := make_spec r0 r1 r2 r3 (fun k => (lb a k : FKB) * s.val) c0 c1 c2 c3 w0 w1 w2 w3
  refine ⟨_, ?_, C, V, ?_⟩
  · unfold koala_bear.KoalaBearExt4.mul_base
    simp only [ix0, ix1, ix2, ix3, h0, h1, h2, h3, bind_ok]
  · unfold absE; rw [embed_congr V, embed_smul]

/-! ## Multiplication and squaring -/

private theorem mul_bound {x y : U32} (hx : x.val < pKB) (hy : y.val < pKB) :
    (core.num.U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y)).val = x.val * y.val ∧
      (core.num.U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y)).val ≤ 4539909899366170624 := by
  have hQ : (pKB - 1) * (pKB - 1) = 4539909899366170624 := rfl
  have h : x.val * y.val ≤ 4539909899366170624 := by
    rw [← hQ]; exact Nat.mul_le_mul (by omega) (by omega)
  have hm : (core.num.U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y)).val = x.val * y.val := by
    rw [mul64 (by rw [cast64, cast64]; exact lt_of_le_of_lt h (by decide)), cast64, cast64]
  exact ⟨hm, hm ▸ h⟩

private theorem add_bound {x y : U64} {bx by_ : ℕ} (hx : x.val ≤ bx) (hy : y.val ≤ by_)
    (h : bx + by_ < 2 ^ 64) :
    (core.num.U64.wrapping_add x y).val = x.val + y.val ∧
      (core.num.U64.wrapping_add x y).val ≤ bx + by_ := by
  have ha := add64 (a := x) (b := y) (by omega)
  exact ⟨ha, by omega⟩

private theorem mul3_bound {x : U64} (hx : x.val < pKB) :
    (core.num.U64.wrapping_mul koala_bear.W64 x).val = 3 * x.val ∧
      (core.num.U64.wrapping_mul koala_bear.W64 x).val ≤ 6392119296 := by
  have hm : (core.num.U64.wrapping_mul koala_bear.W64 x).val = 3 * x.val := by
    rw [mul64 (by rw [w64_val]; exact lt_trans (Nat.mul_lt_mul_of_pos_left hx (by decide)) (by decide)),
      w64_val]
  have hp : pKB = 2130706433 := rfl
  exact ⟨hm, by omega⟩

private theorem modpKB_of {x : U64} {bx : ℕ} (_ : x.val ≤ bx) :
    ∃ r : U64, (x % pKBU) = Result.ok r ∧ r.val = x.val % pKB := modpKB x

private theorem cast32_modKB {r c : U64} (h : r.val = c.val % pKB) :
    (UScalar.cast .U32 r).val < pKB ∧ ((UScalar.cast .U32 r).val : FKB) = c.val := by
  have B : r.val < pKB := by rw [h]; exact Nat.mod_lt _ pKB_pos
  rw [cast32 (lt_trans B (by decide))]
  exact ⟨B, by rw [h, cast_modKB]⟩

/-- **`KoalaBearExt4::mul`** multiplies in `FKB[X] / (X^4 - 3)`. For canonical inputs every
intermediate `u64` stays strictly below `2^64`, the result is canonical, and its value in `EKB`
is `absE a * absE b`. -/
theorem mul_correct (a b : koala_bear.KoalaBearExt4) (ha : CanonE a) (hb : CanonE b) :
    ∃ r, koala_bear.KoalaBearExt4.mul a b = .ok r ∧ CanonE r ∧
      (let x := fun k => (lb a k : FKB)
       let y := fun k => (lb b k : FKB)
       (lb r 0 : FKB) = x 0 * y 0 + 3 * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1) ∧
       (lb r 1 : FKB) = x 0 * y 1 + x 1 * y 0 + 3 * (x 2 * y 3 + x 3 * y 2) ∧
       (lb r 2 : FKB) = x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + 3 * (x 3 * y 3) ∧
       (lb r 3 : FKB) = x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0) ∧
      absE r = absE a * absE b := by
  obtain ⟨a0, ea0, ha0⟩ : ∃ x, Array.index_usize a 0#usize = .ok x ∧ x = a.val.getD 0 default := ⟨_, ix0 a, rfl⟩
  obtain ⟨a1, ea1, ha1⟩ : ∃ x, Array.index_usize a 1#usize = .ok x ∧ x = a.val.getD 1 default := ⟨_, ix1 a, rfl⟩
  obtain ⟨a2, ea2, ha2⟩ : ∃ x, Array.index_usize a 2#usize = .ok x ∧ x = a.val.getD 2 default := ⟨_, ix2 a, rfl⟩
  obtain ⟨a3, ea3, ha3⟩ : ∃ x, Array.index_usize a 3#usize = .ok x ∧ x = a.val.getD 3 default := ⟨_, ix3 a, rfl⟩
  obtain ⟨b0, eb0, hb0⟩ : ∃ x, Array.index_usize b 0#usize = .ok x ∧ x = b.val.getD 0 default := ⟨_, ix0 b, rfl⟩
  obtain ⟨b1, eb1, hb1⟩ : ∃ x, Array.index_usize b 1#usize = .ok x ∧ x = b.val.getD 1 default := ⟨_, ix1 b, rfl⟩
  obtain ⟨b2, eb2, hb2⟩ : ∃ x, Array.index_usize b 2#usize = .ok x ∧ x = b.val.getD 2 default := ⟨_, ix2 b, rfl⟩
  obtain ⟨b3, eb3, hb3⟩ : ∃ x, Array.index_usize b 3#usize = .ok x ∧ x = b.val.getD 3 default := ⟨_, ix3 b, rfl⟩
  have A0 : a0.val < pKB := by rw [ha0]; exact ha 0 (by omega)
  have A1 : a1.val < pKB := by rw [ha1]; exact ha 1 (by omega)
  have A2 : a2.val < pKB := by rw [ha2]; exact ha 2 (by omega)
  have A3 : a3.val < pKB := by rw [ha3]; exact ha 3 (by omega)
  have B0 : b0.val < pKB := by rw [hb0]; exact hb 0 (by omega)
  have B1 : b1.val < pKB := by rw [hb1]; exact hb 1 (by omega)
  have B2 : b2.val < pKB := by rw [hb2]; exact hb 2 (by omega)
  have B3 : b3.val < pKB := by rw [hb3]; exact hb 3 (by omega)
  unfold koala_bear.KoalaBearExt4.mul
  simp only [ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3, KoalaBear.p64_ok, lift, bind_ok]
  obtain ⟨m13, l13⟩ := mul_bound A1 B3
  obtain ⟨m22, l22⟩ := mul_bound A2 B2
  obtain ⟨m31, l31⟩ := mul_bound A3 B1
  obtain ⟨m00, l00⟩ := mul_bound A0 B0
  obtain ⟨m23, l23⟩ := mul_bound A2 B3
  obtain ⟨m32, l32⟩ := mul_bound A3 B2
  obtain ⟨m01, l01⟩ := mul_bound A0 B1
  obtain ⟨m10, l10⟩ := mul_bound A1 B0
  obtain ⟨m33, l33⟩ := mul_bound A3 B3
  obtain ⟨m02, l02⟩ := mul_bound A0 B2
  obtain ⟨m11, l11⟩ := mul_bound A1 B1
  obtain ⟨m20, l20⟩ := mul_bound A2 B0
  obtain ⟨m03, l03⟩ := mul_bound A0 B3
  obtain ⟨m12, l12⟩ := mul_bound A1 B2
  obtain ⟨m21, l21⟩ := mul_bound A2 B1
  obtain ⟨m30, l30⟩ := mul_bound A3 B0
  -- t0, c0
  obtain ⟨s0a, ls0a⟩ := add_bound l13 l22 (by decide)
  obtain ⟨s0b, ls0b⟩ := add_bound ls0a l31 (by decide)
  obtain ⟨t0, ht0, vt0⟩ := modpKB_of ls0b
  simp only [ht0, bind_ok]
  have Bt0 : t0.val < pKB := by rw [vt0]; exact Nat.mod_lt _ pKB_pos
  obtain ⟨sw0, lw0⟩ := mul3_bound Bt0
  obtain ⟨s0c, ls0c⟩ := add_bound l00 lw0 (by decide)
  obtain ⟨c0, hc0, vc0⟩ := modpKB_of ls0c
  simp only [hc0, bind_ok]
  -- t1, c1
  obtain ⟨s1a, ls1a⟩ := add_bound l23 l32 (by decide)
  obtain ⟨t1, ht1, vt1⟩ := modpKB_of ls1a
  simp only [ht1, bind_ok]
  have Bt1 : t1.val < pKB := by rw [vt1]; exact Nat.mod_lt _ pKB_pos
  obtain ⟨sw1, lw1⟩ := mul3_bound Bt1
  obtain ⟨s1b, ls1b⟩ := add_bound l01 l10 (by decide)
  obtain ⟨s1c, ls1c⟩ := add_bound ls1b lw1 (by decide)
  obtain ⟨c1, hc1, vc1⟩ := modpKB_of ls1c
  simp only [hc1, bind_ok]
  -- t2, c2
  obtain ⟨t2, ht2, vt2⟩ := modpKB_of l33
  simp only [ht2, bind_ok]
  have Bt2 : t2.val < pKB := by rw [vt2]; exact Nat.mod_lt _ pKB_pos
  obtain ⟨sw2, lw2⟩ := mul3_bound Bt2
  obtain ⟨s2a, ls2a⟩ := add_bound l02 l11 (by decide)
  obtain ⟨s2b, ls2b⟩ := add_bound ls2a l20 (by decide)
  obtain ⟨s2c, ls2c⟩ := add_bound ls2b lw2 (by decide)
  obtain ⟨c2, hc2, vc2⟩ := modpKB_of ls2c
  simp only [hc2, bind_ok]
  -- c3
  obtain ⟨s3a, ls3a⟩ := add_bound l03 l12 (by decide)
  obtain ⟨s3b, ls3b⟩ := add_bound ls3a l21 (by decide)
  obtain ⟨s3c, ls3c⟩ := add_bound ls3b l30 (by decide)
  obtain ⟨c3, hc3, vc3⟩ := modpKB_of ls3c
  simp only [hc3, bind_ok]
  obtain ⟨L0, V0⟩ := cast32_modKB vc0
  obtain ⟨L1, V1⟩ := cast32_modKB vc1
  obtain ⟨L2, V2⟩ := cast32_modKB vc2
  obtain ⟨L3, V3⟩ := cast32_modKB vc3
  have F0 : ((UScalar.cast .U32 c0).val : FKB) =
      (lb a 0 : FKB) * lb b 0 + 3 * (lb a 1 * lb b 3 + lb a 2 * lb b 2 + lb a 3 * lb b 1) := by
    rw [V0, s0c, sw0, m00]; push_cast; rw [vt0, cast_modKB, s0b, s0a, m13, m22, m31]
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; simp only [getD_lb]; push_cast; ring
  have F1 : ((UScalar.cast .U32 c1).val : FKB) =
      (lb a 0 : FKB) * lb b 1 + lb a 1 * lb b 0 + 3 * (lb a 2 * lb b 3 + lb a 3 * lb b 2) := by
    rw [V1, s1c, s1b, sw1, m01, m10]; push_cast; rw [vt1, cast_modKB, s1a, m23, m32]
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; simp only [getD_lb]; push_cast; ring
  have F2 : ((UScalar.cast .U32 c2).val : FKB) =
      (lb a 0 : FKB) * lb b 2 + lb a 1 * lb b 1 + lb a 2 * lb b 0 + 3 * (lb a 3 * lb b 3) := by
    rw [V2, s2c, s2b, s2a, sw2, m02, m11, m20]; push_cast; rw [vt2, cast_modKB, m33]
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; simp only [getD_lb]; push_cast; ring
  have F3 : ((UScalar.cast .U32 c3).val : FKB) =
      (lb a 0 : FKB) * lb b 3 + lb a 1 * lb b 2 + lb a 2 * lb b 1 + lb a 3 * lb b 0 := by
    rw [V3, s3c, s3b, s3a, m03, m12, m21, m30]
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; simp only [getD_lb]; push_cast; ring
  let g : ℕ → FKB := fun k =>
    let x := fun j => (lb a j : FKB)
    let y := fun j => (lb b j : FKB)
    if k = 0 then x 0 * y 0 + 3 * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1)
    else if k = 1 then x 0 * y 1 + x 1 * y 0 + 3 * (x 2 * y 3 + x 3 * y 2)
    else if k = 2 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + 3 * (x 3 * y 3)
    else x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0
  obtain ⟨C, V⟩ := make_spec (UScalar.cast .U32 c0) (UScalar.cast .U32 c1)
    (UScalar.cast .U32 c2) (UScalar.cast .U32 c3) g L0 L1 L2 L3 F0 F1 F2 F3
  refine ⟨_, rfl, C, ⟨F0, F1, F2, F3⟩, ?_⟩
  unfold absE; rw [embed_congr V]; dsimp only [g]
  exact embed_mul (fun k => (lb a k : FKB)) (fun k => (lb b k : FKB))

/-- **`KoalaBearExt4::square`** squares in `FKB[X] / (X^4 - 3)`. For canonical inputs every
intermediate `u64` stays strictly below `2^64`, the result is canonical, and its value in `EKB`
is `absE a ^ 2`. -/
theorem square_correct (a : koala_bear.KoalaBearExt4) (ha : CanonE a) :
    ∃ r, koala_bear.KoalaBearExt4.square a = .ok r ∧ CanonE r ∧
      (let x := fun k => (lb a k : FKB)
       (lb r 0 : FKB) = x 0 ^ 2 + 3 * (2 * x 1 * x 3 + x 2 ^ 2) ∧
       (lb r 1 : FKB) = 2 * (x 0 * x 1 + 3 * x 2 * x 3) ∧
       (lb r 2 : FKB) = 2 * x 0 * x 2 + x 1 ^ 2 + 3 * x 3 ^ 2 ∧
       (lb r 3 : FKB) = 2 * (x 0 * x 3 + x 1 * x 2)) ∧
      absE r = absE a ^ 2 := by
  set a0 := a.val.getD 0 default
  set a1 := a.val.getD 1 default
  set a2 := a.val.getD 2 default
  set a3 := a.val.getD 3 default
  have A0 : a0.val < pKB := ha 0 (by omega)
  have A1 : a1.val < pKB := ha 1 (by omega)
  have A2 : a2.val < pKB := ha 2 (by omega)
  have A3 : a3.val < pKB := ha 3 (by omega)
  have hp : pKB = 2130706433 := rfl
  have hQ : (pKB - 1) * (pKB - 1) = 4539909899366170624 := rfl
  have m64 : ∀ x y : U64, x.val < pKB → y.val < pKB →
      (core.num.U64.wrapping_mul x y).val = x.val * y.val ∧
        x.val * y.val ≤ 4539909899366170624 := by
    intro x y hx hy
    have h : x.val * y.val ≤ (pKB - 1) * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [hQ] at h
    exact ⟨mul64 (by omega), h⟩
  have m264 : ∀ x y : U64, x.val ≤ 2 * (pKB - 1) → y.val < pKB →
      (core.num.U64.wrapping_mul x y).val = x.val * y.val ∧
        x.val * y.val ≤ 2 * 4539909899366170624 := by
    intro x y hx hy
    have h : x.val * y.val ≤ (2 * (pKB - 1)) * (pKB - 1) := Nat.mul_le_mul hx (by omega)
    have h2 : (2 * (pKB - 1)) * (pKB - 1) = 2 * 4539909899366170624 := by decide
    rw [h2] at h
    exact ⟨mul64 (by omega), h⟩
  unfold koala_bear.KoalaBearExt4.square
  simp only [ix0, ix1, ix2, ix3, KoalaBear.p64_ok, lift, bind_ok]
  have ca0 : (UScalar.cast .U64 a0).val = a0.val := cast64 a0
  have ca1 : (UScalar.cast .U64 a1).val = a1.val := cast64 a1
  have ca2 : (UScalar.cast .U64 a2).val = a2.val := cast64 a2
  have ca3 : (UScalar.cast .U64 a3).val = a3.val := cast64 a3
  generalize UScalar.cast .U64 a0 = x0 at ca0 ⊢
  generalize UScalar.cast .U64 a1 = x1 at ca1 ⊢
  generalize UScalar.cast .U64 a2 = x2 at ca2 ⊢
  generalize UScalar.cast .U64 a3 = x3 at ca3 ⊢
  have X0 : x0.val < pKB := by omega
  have X1 : x1.val < pKB := by omega
  have X2 : x2.val < pKB := by omega
  have X3 : x3.val < pKB := by omega
  -- wa2, wa3
  obtain ⟨sw2, _⟩ := mul3_bound X2
  generalize core.num.U64.wrapping_mul koala_bear.W64 x2 = w2 at sw2 ⊢
  obtain ⟨wa2, hwa2, vwa2⟩ := modpKB w2
  have Bw2 : wa2.val < pKB := by rw [vwa2]; exact Nat.mod_lt _ pKB_pos
  obtain ⟨sw3, _⟩ := mul3_bound X3
  generalize core.num.U64.wrapping_mul koala_bear.W64 x3 = w3 at sw3 ⊢
  obtain ⟨wa3, hwa3, vwa3⟩ := modpKB w3
  have Bw3 : wa3.val < pKB := by rw [vwa3]; exact Nat.mod_lt _ pKB_pos
  simp only [hwa2, hwa3, bind_ok]
  -- c0
  obtain ⟨m00, l00⟩ := m64 x0 x0 X0 X0
  generalize core.num.U64.wrapping_mul x0 x0 = q00 at m00 ⊢
  rw [← m00] at l00
  have d1 := add64 (a := x1) (b := x1) (by omega)
  generalize core.num.U64.wrapping_add x1 x1 = x1d at d1 ⊢
  obtain ⟨m13, l13⟩ := m264 x1d wa3 (by omega) Bw3
  generalize core.num.U64.wrapping_mul x1d wa3 = q13 at m13 ⊢
  rw [← m13] at l13
  have s0a := add64 (a := q00) (b := q13) (by omega)
  generalize core.num.U64.wrapping_add q00 q13 = u0a at s0a ⊢
  obtain ⟨m22, l22⟩ := m64 x2 wa2 X2 Bw2
  generalize core.num.U64.wrapping_mul x2 wa2 = q22 at m22 ⊢
  rw [← m22] at l22
  have s0b := add64 (a := u0a) (b := q22) (by omega)
  generalize core.num.U64.wrapping_add u0a q22 = u0b at s0b ⊢
  obtain ⟨c0, hc0, vc0⟩ := modpKB u0b
  -- c1
  obtain ⟨m01, l01⟩ := m64 x0 x1 X0 X1
  generalize core.num.U64.wrapping_mul x0 x1 = q01 at m01 ⊢
  rw [← m01] at l01
  obtain ⟨m23, l23⟩ := m64 wa2 x3 Bw2 X3
  generalize core.num.U64.wrapping_mul wa2 x3 = q23 at m23 ⊢
  rw [← m23] at l23
  have s1a := add64 (a := q01) (b := q23) (by omega)
  generalize core.num.U64.wrapping_add q01 q23 = u1a at s1a ⊢
  have s1b := add64 (a := u1a) (b := u1a) (by omega)
  generalize core.num.U64.wrapping_add u1a u1a = u1b at s1b ⊢
  obtain ⟨c1, hc1, vc1⟩ := modpKB u1b
  -- c2
  have d0 := add64 (a := x0) (b := x0) (by omega)
  generalize core.num.U64.wrapping_add x0 x0 = x0d at d0 ⊢
  obtain ⟨m02, l02⟩ := m264 x0d x2 (by omega) X2
  generalize core.num.U64.wrapping_mul x0d x2 = q02 at m02 ⊢
  rw [← m02] at l02
  obtain ⟨m11, l11⟩ := m64 x1 x1 X1 X1
  generalize core.num.U64.wrapping_mul x1 x1 = q11 at m11 ⊢
  rw [← m11] at l11
  have s2a := add64 (a := q02) (b := q11) (by omega)
  generalize core.num.U64.wrapping_add q02 q11 = u2a at s2a ⊢
  obtain ⟨m33, l33⟩ := m64 wa3 x3 Bw3 X3
  generalize core.num.U64.wrapping_mul wa3 x3 = q33 at m33 ⊢
  rw [← m33] at l33
  have s2b := add64 (a := u2a) (b := q33) (by omega)
  generalize core.num.U64.wrapping_add u2a q33 = u2b at s2b ⊢
  obtain ⟨c2, hc2, vc2⟩ := modpKB u2b
  -- c3
  obtain ⟨m03, l03⟩ := m64 x0 x3 X0 X3
  generalize core.num.U64.wrapping_mul x0 x3 = q03 at m03 ⊢
  rw [← m03] at l03
  obtain ⟨m12, l12⟩ := m64 x1 x2 X1 X2
  generalize core.num.U64.wrapping_mul x1 x2 = q12 at m12 ⊢
  rw [← m12] at l12
  have s3a := add64 (a := q03) (b := q12) (by omega)
  generalize core.num.U64.wrapping_add q03 q12 = u3a at s3a ⊢
  have s3b := add64 (a := u3a) (b := u3a) (by omega)
  generalize core.num.U64.wrapping_add u3a u3a = u3b at s3b ⊢
  obtain ⟨c3, hc3, vc3⟩ := modpKB u3b
  simp only [hc0, hc1, hc2, hc3, bind_ok]
  obtain ⟨L0, V0⟩ := cast32_modKB vc0
  obtain ⟨L1, V1⟩ := cast32_modKB vc1
  obtain ⟨L2, V2⟩ := cast32_modKB vc2
  obtain ⟨L3, V3⟩ := cast32_modKB vc3
  have fw2 : (wa2.val : FKB) = 3 * (a2.val : FKB) := by
    rw [vwa2, cast_modKB, sw2, ca2]; push_cast; ring
  have fw3 : (wa3.val : FKB) = 3 * (a3.val : FKB) := by
    rw [vwa3, cast_modKB, sw3, ca3]; push_cast; ring
  have F0 : ((UScalar.cast .U32 c0).val : FKB) =
      (a0.val : FKB) ^ 2 + 3 * (2 * a1.val * a3.val + (a2.val : FKB) ^ 2) := by
    rw [V0, s0b, s0a, m00, m13, d1, m22]; push_cast; rw [fw2, fw3, ca0, ca1, ca2]; ring
  have F1 : ((UScalar.cast .U32 c1).val : FKB) =
      2 * (a0.val * a1.val + 3 * a2.val * a3.val) := by
    rw [V1, s1b, s1a, m01, m23]; push_cast; rw [fw2, ca0, ca1, ca3]; ring
  have F2 : ((UScalar.cast .U32 c2).val : FKB) =
      2 * a0.val * a2.val + (a1.val : FKB) ^ 2 + 3 * (a3.val : FKB) ^ 2 := by
    rw [V2, s2b, s2a, m02, d0, m11, m33]; push_cast; rw [fw3, ca0, ca1, ca2, ca3]; ring
  have F3 : ((UScalar.cast .U32 c3).val : FKB) =
      2 * (a0.val * a3.val + a1.val * a2.val) := by
    rw [V3, s3b, s3a, m03, m12]; push_cast; rw [ca0, ca1, ca2, ca3]; ring
  let g : ℕ → FKB := fun k =>
    let x := fun j => (lb a j : FKB)
    if k = 0 then x 0 * x 0 + 3 * (x 1 * x 3 + x 2 * x 2 + x 3 * x 1)
    else if k = 1 then x 0 * x 1 + x 1 * x 0 + 3 * (x 2 * x 3 + x 3 * x 2)
    else if k = 2 then x 0 * x 2 + x 1 * x 1 + x 2 * x 0 + 3 * (x 3 * x 3)
    else x 0 * x 3 + x 1 * x 2 + x 2 * x 1 + x 3 * x 0
  obtain ⟨C, V⟩ := make_spec (UScalar.cast .U32 c0) (UScalar.cast .U32 c1)
    (UScalar.cast .U32 c2) (UScalar.cast .U32 c3) g L0 L1 L2 L3
    (by dsimp only [g]; rw [F0]; change _ = (a0.val : FKB) * a0.val + 3 * (a1.val * a3.val + a2.val * a2.val + a3.val * a1.val); ring)
    (by dsimp only [g]; rw [F1]; change _ = (a0.val : FKB) * a1.val + a1.val * a0.val + 3 * (a2.val * a3.val + a3.val * a2.val); ring)
    (by dsimp only [g]; rw [F2]; change _ = (a0.val : FKB) * a2.val + a1.val * a1.val + a2.val * a0.val + 3 * (a3.val * a3.val); ring)
    (by dsimp only [g]; rw [F3]; change _ = (a0.val : FKB) * a3.val + a1.val * a2.val + a2.val * a1.val + a3.val * a0.val; ring)
  refine ⟨_, rfl, C, ⟨F0, F1, F2, F3⟩, ?_⟩
  unfold absE; rw [embed_congr V]; dsimp only [g]
  rw [embed_mul (fun k => (lb a k : FKB)) (fun k => (lb a k : FKB)), sq]

/-! ## Multiplicative inverse in `EKB` -/

private theorem sq_eq_zero_kb {x : FKB} (h : x ^ 2 = 0) : x = 0 := by
  have hm : x * x = 0 := by rw [← sq]; exact h
  rcases mul_eq_zero.mp hm with hx | hx <;> exact hx

/-- The quartic norm `N(a)` vanishes iff all four coordinates vanish, because neither `3` nor `-3`
is a square in `FKB`. -/
theorem quartic_norm_eq_zero_iff (a0 a1 a2 a3 : FKB) :
    (a0 ^ 2 + 3 * a2 ^ 2 - 3 * (2 * a1 * a3)) ^ 2 -
      3 * (2 * a0 * a2 - a1 ^ 2 - 3 * a3 ^ 2) ^ 2 = 0 ↔
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  set n0 := a0 ^ 2 + 3 * a2 ^ 2 - 3 * (2 * a1 * a3)
  set n1 := 2 * a0 * a2 - a1 ^ 2 - 3 * a3 ^ 2
  constructor
  · intro hnorm
    have hn1 : n1 = 0 := by
      by_contra h
      apply three_not_square (n0 * n1⁻¹)
      have hsq : (n0 * n1⁻¹) ^ 2 * n1 ^ 2 = 3 * n1 ^ 2 := by
        rw [mul_pow, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 h), mul_one]
        linear_combination hnorm
      exact mul_right_cancel₀ (pow_ne_zero 2 h) hsq
    have hn0 : n0 = 0 := sq_eq_zero_kb (by rw [hn1] at hnorm; linear_combination hnorm)
    have hsum : ∀ x y : FKB, x ^ 2 + 3 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by
      intro x y hxy
      have hy : y = 0 := by
        by_contra h
        apply neg_three_not_square (x * y⁻¹)
        have hsq : (x * y⁻¹) ^ 2 * y ^ 2 = -3 * y ^ 2 := by
          rw [mul_pow, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 h), mul_one]
          linear_combination hxy
        exact mul_right_cancel₀ (pow_ne_zero 2 h) hsq
      exact ⟨sq_eq_zero_kb (by rw [hy] at hxy; linear_combination hxy), hy⟩
    by_cases h13 : a1 = 0 ∧ a3 = 0
    · rcases h13 with ⟨rfl, rfl⟩
      have h02 : a0 ^ 2 + 3 * a2 ^ 2 = 0 := by
        dsimp only [n0] at hn0; linear_combination hn0
      rcases hsum a0 a2 h02 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exfalso
      have hd : a1 ^ 2 - 3 * a3 ^ 2 ≠ 0 := by
        intro h0
        have ha3 : a3 = 0 := by
          by_contra h
          apply three_not_square (a1 * a3⁻¹)
          have hsq : (a1 * a3⁻¹) ^ 2 * a3 ^ 2 = 3 * a3 ^ 2 := by
            rw [mul_pow, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 h), mul_one]
            linear_combination h0
          exact mul_right_cancel₀ (pow_ne_zero 2 h) hsq
        have ha1 : a1 = 0 := sq_eq_zero_kb (by rw [ha3] at h0; linear_combination h0)
        exact h13 ⟨ha1, ha3⟩
      set u := a0 * a1 - 3 * a2 * a3
      set v := a2 * a1 - a0 * a3
      have huv : u ^ 2 + 3 * v ^ 2 = 0 := by
        dsimp only [u, v, n0, n1] at hn0 hn1 ⊢
        linear_combination (a1 ^ 2 + 3 * a3 ^ 2) * hn0 - (6 * a1 * a3) * hn1
      have h2uv : 2 * u * v = (a1 ^ 2 - 3 * a3 ^ 2) ^ 2 := by
        dsimp only [u, v, n0, n1] at hn0 hn1 ⊢
        linear_combination -(2 * a1 * a3) * hn0 + (a1 ^ 2 + 3 * a3 ^ 2) * hn1
      rcases hsum u v huv with ⟨hu0, hv0⟩
      rw [hu0, mul_zero, zero_mul] at h2uv
      exact pow_ne_zero 2 hd h2uv.symm
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [n0, n1]; ring

/-- **`KoalaBearExt4::try_inv`** returns `None` iff all four canonical limbs are zero, and
otherwise returns a canonical multiplicative inverse in `EKB`. -/
theorem try_inv_correct (a : koala_bear.KoalaBearExt4) (ha : CanonE a) :
    ((∀ k < 4, lb a k = 0) → koala_bear.KoalaBearExt4.try_inv a = .ok none) ∧
    ((¬ ∀ k < 4, lb a k = 0) → ∃ r, koala_bear.KoalaBearExt4.try_inv a = .ok (some r) ∧
      CanonE r ∧ absE a * absE r = 1) := by
  obtain ⟨co, hco, lco, eco⟩ := coords_correct a
  set a0 := a.val.getD 0 default
  set a1 := a.val.getD 1 default
  set a2 := a.val.getD 2 default
  set a3 := a.val.getD 3 default
  have A0 : a0.val < pKB := ha 0 (by omega)
  have A1 : a1.val < pKB := ha 1 (by omega)
  have A2 : a2.val < pKB := ha 2 (by omega)
  have A3 : a3.val < pKB := ha 3 (by omega)
  obtain ⟨a0_sq, ha0_sq, ca0_sq, va0_sq⟩ := KoalaBear.square_correct a0
  obtain ⟨a1_sq, ha1_sq, ca1_sq, va1_sq⟩ := KoalaBear.square_correct a1
  obtain ⟨a2_sq, ha2_sq, ca2_sq, va2_sq⟩ := KoalaBear.square_correct a2
  obtain ⟨a3_sq, ha3_sq, ca3_sq, va3_sq⟩ := KoalaBear.square_correct a3
  obtain ⟨kb, hkb, ckb, vkb⟩ := KoalaBear.mul_correct a1 a3
  obtain ⟨two_a1a3, htwo_a1a3, ctwo_a1a3, vtwo_a1a3⟩ := KoalaBear.add_correct kb kb
  obtain ⟨kb1, hkb1, ckb1, vkb1⟩ := KoalaBear.mul_correct a0 a2
  obtain ⟨two_a0a2, htwo_a0a2, ctwo_a0a2, vtwo_a0a2⟩ := KoalaBear.add_correct kb1 kb1
  obtain ⟨kb2, hkb2, ckb2, vkb2⟩ := KoalaBear.mul_correct koala_bear.W a2_sq
  obtain ⟨kb3, hkb3, ckb3, vkb3⟩ := KoalaBear.add_correct a0_sq kb2
  obtain ⟨kb4, hkb4, ckb4, vkb4⟩ := KoalaBear.mul_correct koala_bear.W two_a1a3
  obtain ⟨n0, hn0, cn0, vn0⟩ := KoalaBear.sub_correct kb3 kb4 (by omega)
  obtain ⟨kb5, hkb5, ckb5, vkb5⟩ := KoalaBear.sub_correct two_a0a2 a1_sq (by omega)
  obtain ⟨kb6, hkb6, ckb6, vkb6⟩ := KoalaBear.mul_correct koala_bear.W a3_sq
  obtain ⟨n1, hn1, cn1, vn1⟩ := KoalaBear.sub_correct kb5 kb6 (by omega)
  obtain ⟨kb7, hkb7, ckb7, vkb7⟩ := KoalaBear.square_correct n0
  obtain ⟨kb8, hkb8, ckb8, vkb8⟩ := KoalaBear.square_correct n1
  obtain ⟨kb9, hkb9, ckb9, vkb9⟩ := KoalaBear.mul_correct koala_bear.W kb8
  obtain ⟨norm, hnorm, cnorm, vnorm⟩ := KoalaBear.sub_correct kb7 kb9 (by omega)
  have en0 : (n0.val : FKB) =
      (a0.val : FKB) ^ 2 + 3 * (a2.val : FKB) ^ 2 - 3 * (2 * a1.val * a3.val) := by
    rw [vn0, vkb3, va0_sq, vkb2, va2_sq, vkb4, vtwo_a1a3, vkb, w_val]; push_cast; ring
  have en1 : (n1.val : FKB) =
      2 * a0.val * a2.val - (a1.val : FKB) ^ 2 - 3 * (a3.val : FKB) ^ 2 := by
    rw [vn1, vkb5, vtwo_a0a2, vkb1, va1_sq, vkb6, va3_sq, w_val]; push_cast; ring
  have enorm : (norm.val : FKB) = (n0.val : FKB) ^ 2 - 3 * (n1.val : FKB) ^ 2 := by
    rw [vnorm, vkb7, vkb9, vkb8, w_val]; push_cast; ring
  have hnorm_zero : norm.val = 0 ↔ ∀ k < 4, lb a k = 0 := by
    have hz : ∀ x : U32, x.val < pKB → ((x.val : FKB) = 0 ↔ x.val = 0) := by
      intro x hx
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx, ZMod.val_zero] at hv
        exact hv
      · intro h; simp [h]
    rw [← hz norm cnorm, enorm, en0, en1, quartic_norm_eq_zero_iff,
      hz a0 A0, hz a1 A1, hz a2 A2, hz a3 A3]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ k hk; interval_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · intro h; exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩
  constructor
  · intro hall
    unfold koala_bear.KoalaBearExt4.try_inv
    rw [hco, bind_ok, eco]
    have ha0_sq' : koala_bear.KoalaBear.square (a.val.getD 0 default) = ok a0_sq := ha0_sq
    have ha1_sq' : koala_bear.KoalaBear.square (a.val.getD 1 default) = ok a1_sq := ha1_sq
    have ha2_sq' : koala_bear.KoalaBear.square (a.val.getD 2 default) = ok a2_sq := ha2_sq
    have ha3_sq' : koala_bear.KoalaBear.square (a.val.getD 3 default) = ok a3_sq := ha3_sq
    have hkb' : koala_bear.KoalaBear.mul (a.val.getD 1 default) (a.val.getD 3 default) = ok kb := hkb
    have hkb1' : koala_bear.KoalaBear.mul (a.val.getD 0 default) (a.val.getD 2 default) = ok kb1 := hkb1
    simp only [ix0, ix1, ix2, ix3, ha0_sq', ha1_sq', ha2_sq', ha3_sq', hkb', htwo_a1a3, hkb1',
      htwo_a0a2, hkb2, hkb3, hkb4, hn0, hkb5, hkb6, hn1, hkb7, hkb8, hkb9, hnorm,
      (KoalaBear.try_inv_correct norm cnorm).1 (hnorm_zero.mpr hall), bind_ok]
  · intro hne
    have hnorm_ne : norm.val ≠ 0 := mt hnorm_zero.mp hne
    obtain ⟨v, hv, cv, vmul, -⟩ := (KoalaBear.try_inv_correct norm cnorm).2 hnorm_ne
    obtain ⟨d0, hd0, cd0, vd0⟩ := KoalaBear.mul_correct n0 v
    obtain ⟨kb10, hkb10, ckb10, vkb10⟩ := KoalaBear.neg_correct n1 cn1.le
    obtain ⟨d1, hd1, cd1, vd1⟩ := KoalaBear.mul_correct kb10 v
    obtain ⟨kb11, hkb11, ckb11, vkb11⟩ := KoalaBear.mul_correct a0 d0
    obtain ⟨kb12, hkb12, ckb12, vkb12⟩ := KoalaBear.mul_correct a2 d1
    obtain ⟨kb13, hkb13, ckb13, vkb13⟩ := KoalaBear.mul_correct koala_bear.W kb12
    obtain ⟨c0, hc0, cc0, vc0⟩ := KoalaBear.add_correct kb11 kb13
    obtain ⟨kb14, hkb14, ckb14, vkb14⟩ := KoalaBear.mul_correct a0 d1
    obtain ⟨kb15, hkb15, ckb15, vkb15⟩ := KoalaBear.mul_correct a2 d0
    obtain ⟨c2, hc2, cc2, vc2⟩ := KoalaBear.add_correct kb14 kb15
    obtain ⟨kb16, hkb16, ckb16, vkb16⟩ := KoalaBear.mul_correct a1 d0
    obtain ⟨kb17, hkb17, ckb17, vkb17⟩ := KoalaBear.mul_correct a3 d1
    obtain ⟨kb18, hkb18, ckb18, vkb18⟩ := KoalaBear.mul_correct koala_bear.W kb17
    obtain ⟨kb19, hkb19, ckb19, vkb19⟩ := KoalaBear.add_correct kb16 kb18
    obtain ⟨c1, hc1, cc1, vc1⟩ := KoalaBear.neg_correct kb19 ckb19.le
    obtain ⟨kb20, hkb20, ckb20, vkb20⟩ := KoalaBear.mul_correct a1 d1
    obtain ⟨kb21, hkb21, ckb21, vkb21⟩ := KoalaBear.mul_correct a3 d0
    obtain ⟨kb22, hkb22, ckb22, vkb22⟩ := KoalaBear.add_correct kb20 kb21
    obtain ⟨c3, hc3, cc3, vc3⟩ := KoalaBear.neg_correct kb22 ckb22.le
    refine ⟨Array.make 4#usize [c0, c1, c2, c3], ?_, ?_, ?_⟩
    · unfold koala_bear.KoalaBearExt4.try_inv
      rw [hco, bind_ok, eco]
      have ha0_sq' : koala_bear.KoalaBear.square (a.val.getD 0 default) = ok a0_sq := ha0_sq
      have ha1_sq' : koala_bear.KoalaBear.square (a.val.getD 1 default) = ok a1_sq := ha1_sq
      have ha2_sq' : koala_bear.KoalaBear.square (a.val.getD 2 default) = ok a2_sq := ha2_sq
      have ha3_sq' : koala_bear.KoalaBear.square (a.val.getD 3 default) = ok a3_sq := ha3_sq
      have hkb' : koala_bear.KoalaBear.mul (a.val.getD 1 default) (a.val.getD 3 default) = ok kb := hkb
      have hkb1' : koala_bear.KoalaBear.mul (a.val.getD 0 default) (a.val.getD 2 default) = ok kb1 := hkb1
      have hkb11' : koala_bear.KoalaBear.mul (a.val.getD 0 default) d0 = ok kb11 := hkb11
      have hkb12' : koala_bear.KoalaBear.mul (a.val.getD 2 default) d1 = ok kb12 := hkb12
      have hkb14' : koala_bear.KoalaBear.mul (a.val.getD 0 default) d1 = ok kb14 := hkb14
      have hkb15' : koala_bear.KoalaBear.mul (a.val.getD 2 default) d0 = ok kb15 := hkb15
      have hkb16' : koala_bear.KoalaBear.mul (a.val.getD 1 default) d0 = ok kb16 := hkb16
      have hkb17' : koala_bear.KoalaBear.mul (a.val.getD 3 default) d1 = ok kb17 := hkb17
      have hkb20' : koala_bear.KoalaBear.mul (a.val.getD 1 default) d1 = ok kb20 := hkb20
      have hkb21' : koala_bear.KoalaBear.mul (a.val.getD 3 default) d0 = ok kb21 := hkb21
      simp only [ix0, ix1, ix2, ix3, ha0_sq', ha1_sq', ha2_sq', ha3_sq', hkb', htwo_a1a3, hkb1',
        htwo_a0a2, hkb2, hkb3, hkb4, hn0, hkb5, hkb6, hn1, hkb7, hkb8, hkb9, hnorm, hv, hd0,
        hkb10, hd1, hkb11', hkb12', hkb13, hc0, hkb14', hkb15', hc2, hkb16', hkb17', hkb18, hkb19,
        hc1, hkb20', hkb21', hkb22, hc3, koala_bear.KoalaBearExt4.new, bind_ok]
    · intro k hk; interval_cases k
      · exact cc0
      · exact cc1
      · exact cc2
      · exact cc3
    · have hc0' : (c0.val : FKB) = (a0.val * n0.val - 3 * a2.val * n1.val) * v.val := by
        rw [vc0, vkb11, vd0, vkb13, vkb12, vd1, vkb10, w_val]; push_cast; ring
      have hc1' : (c1.val : FKB) = -(a1.val * n0.val - 3 * a3.val * n1.val) * v.val := by
        rw [vc1, vkb19, vkb16, vd0, vkb18, vkb17, vd1, vkb10, w_val]; push_cast; ring
      have hc2' : (c2.val : FKB) = (a2.val * n0.val - a0.val * n1.val) * v.val := by
        rw [vc2, vkb14, vd1, vkb10, vkb15, vd0]; ring
      have hc3' : (c3.val : FKB) = -(a3.val * n0.val - a1.val * n1.val) * v.val := by
        rw [vc3, vkb22, vkb20, vd1, vkb10, vkb21, vd0]; ring
      have hnv : ((n0.val : FKB) ^ 2 - 3 * (n1.val : FKB) ^ 2) * v.val = 1 := by
        rw [← enorm]; exact vmul
      have h0 : (a0.val : FKB) * c0.val + 3 * (a1.val * c3.val + a2.val * c2.val + a3.val * c1.val) = 1 := by
        rw [hc0', hc1', hc2', hc3', ← hnv, en0, en1]; ring
      have h1 : (a0.val : FKB) * c1.val + a1.val * c0.val + 3 * (a2.val * c3.val + a3.val * c2.val) = 0 := by
        rw [hc0', hc1', hc2', hc3']; ring
      have h2 : (a0.val : FKB) * c2.val + a1.val * c1.val + a2.val * c0.val + 3 * (a3.val * c3.val) = 0 := by
        rw [hc0', hc1', hc2', hc3', en0, en1]; ring
      have h3 : (a0.val : FKB) * c3.val + a1.val * c2.val + a2.val * c1.val + a3.val * c0.val = 0 := by
        rw [hc0', hc1', hc2', hc3']; ring
      unfold absE
      rw [← embed_mul]
      have htriv : embed (fun k =>
          let x := fun j => (lb a j : FKB)
          let y := fun j => (lb (Array.make 4#usize [c0, c1, c2, c3]) j : FKB)
          if k = 0 then x 0 * y 0 + 3 * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1)
          else if k = 1 then x 0 * y 1 + x 1 * y 0 + 3 * (x 2 * y 3 + x 3 * y 2)
          else if k = 2 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + 3 * (x 3 * y 3)
          else x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0) =
          embed (fun k => if k = 0 then 1 else 0) := by
        apply embed_congr
        intro k hk
        interval_cases k
        · simpa [lb0, lb1, lb2, lb3, lb, a0, a1, a2, a3] using h0
        · simpa [lb0, lb1, lb2, lb3, lb, a0, a1, a2, a3] using h1
        · simpa [lb0, lb1, lb2, lb3, lb, a0, a1, a2, a3] using h2
        · simpa [lb0, lb1, lb2, lb3, lb, a0, a1, a2, a3] using h3
      rw [htriv]
      unfold embed; simp

/-! ## Byte encoding -/

/-- **`KoalaBearExt4::from_le_bytes`** decodes 16 bytes into four canonical limbs, or `None` if
any limb is `≥ pKB`. -/
theorem from_le_bytes_correct (b : Array U8 16#usize) :
    let w0 := core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val.getD 0 default, b.val.getD 1 default, b.val.getD 2 default, b.val.getD 3 default])
    let w1 := core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val.getD 4 default, b.val.getD 5 default, b.val.getD 6 default, b.val.getD 7 default])
    let w2 := core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val.getD 8 default, b.val.getD 9 default, b.val.getD 10 default, b.val.getD 11 default])
    let w3 := core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val.getD 12 default, b.val.getD 13 default, b.val.getD 14 default, b.val.getD 15 default])
    ∃ o, koala_bear.KoalaBearExt4.from_le_bytes b = .ok o ∧
      o = if w0.val < pKB ∧ w1.val < pKB ∧ w2.val < pKB ∧ w3.val < pKB
          then some (Array.make 4#usize [w0, w1, w2, w3])
          else none := by
  intro w0 w1 w2 w3
  unfold koala_bear.KoalaBearExt4.from_le_bytes
  have hi : ∀ (i : Usize) (n : ℕ), i.val = n → n < 16 →
      Array.index_usize b i = .ok (b.val.getD n default) := by
    intro i n e hn
    have h16 : (16#usize).val = 16 := rfl
    rw [← e]; exact idxD b i (by omega)
  simp only [hi 0#usize 0 rfl (by decide), hi 1#usize 1 rfl (by decide),
    hi 2#usize 2 rfl (by decide), hi 3#usize 3 rfl (by decide),
    hi 4#usize 4 rfl (by decide), hi 5#usize 5 rfl (by decide),
    hi 6#usize 6 rfl (by decide), hi 7#usize 7 rfl (by decide),
    hi 8#usize 8 rfl (by decide), hi 9#usize 9 rfl (by decide),
    hi 10#usize 10 rfl (by decide), hi 11#usize 11 rfl (by decide),
    hi 12#usize 12 rfl (by decide), hi 13#usize 13 rfl (by decide),
    hi 14#usize 14 rfl (by decide), hi 15#usize 15 rfl (by decide),
    KoalaBear.from_le_bytes_correct, bind_ok]
  refine ⟨if w0.val < pKB ∧ w1.val < pKB ∧ w2.val < pKB ∧ w3.val < pKB
          then some (Array.make 4#usize [w0, w1, w2, w3])
          else none, ?_, rfl⟩
  by_cases h0 : w0.val < pKB <;> by_cases h1 : w1.val < pKB <;>
    by_cases h2 : w2.val < pKB <;> by_cases h3 : w3.val < pKB
  all_goals
    dsimp only [w0, w1, w2, w3] at h0 h1 h2 h3 ⊢
    simp only [h0, h1, h2, h3, ite_true, ite_false, and_true, and_false,
      koala_bear.KoalaBearExt4.new, bind_ok]

/-- `from_le_bytes ∘ to_le_bytes` is the identity on canonical `KoalaBearExt4` values. -/
theorem bytes_roundtrip (a : koala_bear.KoalaBearExt4) (ha : CanonE a) :
    ∃ b : Array U8 16#usize, koala_bear.KoalaBearExt4.to_le_bytes a = .ok b ∧
      koala_bear.KoalaBearExt4.from_le_bytes b = .ok (some a) := by
  set a0 := a.val.getD 0 default
  set a1 := a.val.getD 1 default
  set a2 := a.val.getD 2 default
  set a3 := a.val.getD 3 default
  set b0 := core.num.U32.to_le_bytes a0
  set b1 := core.num.U32.to_le_bytes a1
  set b2 := core.num.U32.to_le_bytes a2
  set b3 := core.num.U32.to_le_bytes a3
  let out : Array U8 16#usize := Array.make 16#usize [
    b0.val.getD 0 default, b0.val.getD 1 default, b0.val.getD 2 default, b0.val.getD 3 default,
    b1.val.getD 0 default, b1.val.getD 1 default, b1.val.getD 2 default, b1.val.getD 3 default,
    b2.val.getD 0 default, b2.val.getD 1 default, b2.val.getD 2 default, b2.val.getD 3 default,
    b3.val.getD 0 default, b3.val.getD 1 default, b3.val.getD 2 default, b3.val.getD 3 default]
  have hto : koala_bear.KoalaBearExt4.to_le_bytes a = .ok out := by
    unfold koala_bear.KoalaBearExt4.to_le_bytes
    simp only [ix0, ix1, ix2, ix3, lift, bind_ok]
    rfl
  refine ⟨out, hto, ?_⟩
  obtain ⟨o, ho, eo⟩ := from_le_bytes_correct out
  rw [ho, eo]
  have c0 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 0 default, out.val.getD 1 default,
       out.val.getD 2 default, out.val.getD 3 default]) = a0 := by
    change core.num.U32.from_le_bytes (Array.make 4#usize
      [b0.val.getD 0 default, b0.val.getD 1 default,
       b0.val.getD 2 default, b0.val.getD 3 default]) = a0
    rw [array4_eta b0, u32_bytes_roundtrip]
  have c1 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 4 default, out.val.getD 5 default,
       out.val.getD 6 default, out.val.getD 7 default]) = a1 := by
    change core.num.U32.from_le_bytes (Array.make 4#usize
      [b1.val.getD 0 default, b1.val.getD 1 default,
       b1.val.getD 2 default, b1.val.getD 3 default]) = a1
    rw [array4_eta b1, u32_bytes_roundtrip]
  have c2 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 8 default, out.val.getD 9 default,
       out.val.getD 10 default, out.val.getD 11 default]) = a2 := by
    change core.num.U32.from_le_bytes (Array.make 4#usize
      [b2.val.getD 0 default, b2.val.getD 1 default,
       b2.val.getD 2 default, b2.val.getD 3 default]) = a2
    rw [array4_eta b2, u32_bytes_roundtrip]
  have c3 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 12 default, out.val.getD 13 default,
       out.val.getD 14 default, out.val.getD 15 default]) = a3 := by
    change core.num.U32.from_le_bytes (Array.make 4#usize
      [b3.val.getD 0 default, b3.val.getD 1 default,
       b3.val.getD 2 default, b3.val.getD 3 default]) = a3
    rw [array4_eta b3, u32_bytes_roundtrip]
  have heqa : Array.make 4#usize [a0, a1, a2, a3] = a := array4_eta a
  have hA0 : a0.val < pKB := ha 0 (by omega)
  have hA1 : a1.val < pKB := ha 1 (by omega)
  have hA2 : a2.val < pKB := ha 2 (by omega)
  have hA3 : a3.val < pKB := ha 3 (by omega)
  rw [c0, c1, c2, c3, ite_eq_left ⟨hA0, hA1, hA2, hA3⟩, heqa]

#print axioms zero_correct
#print axioms one_correct
#print axioms new_correct
#print axioms coords_correct
#print axioms from_base_correct
#print axioms add_correct
#print axioms sub_correct
#print axioms neg_correct
#print axioms mul_base_correct
#print axioms mul_correct
#print axioms square_correct
#print axioms try_inv_correct
#print axioms from_le_bytes_correct
#print axioms bytes_roundtrip

end SolmathFields.Correct.KoalaBearExt
