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


local macro "natifyE" : tactic => `(tactic|
  simp only [umodP_val, wadd, wsub, wmul, cast64, cast32, p_val, p64_val, P64_val, w64_val, getD_lb])

private theorem canon_ltKB (x : U64) : (UScalar.cast .U32 (umod x (UScalar.cast .U64 koala_bear.P))).val < pKB := by
  have hm : (umod x (UScalar.cast .U64 koala_bear.P)).val < pKB := by
    rw [umodP_val]; exact Nat.mod_lt _ pKB_pos
  rw [cast32 (lt_trans hm (by decide))]; exact hm

private theorem canon_makeKB (a b c d : U32) (ha : a.val < pKB) (hb : b.val < pKB)
    (hc : c.val < pKB) (hd : d.val < pKB) : CanonE (Array.make 4#usize [a, b, c, d]) := by
  intro k hk; interval_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem nat_to_fieldKB {u : U64} {m : ℕ} {v : FKB} (h1 : u.val = m) (h2 : (m : FKB) = v) :
    (u.val : FKB) = v := by rw [h1, h2]

private theorem u32_to_fieldKB {x : U64} {m : ℕ} {v : FKB}
    (h1 : (umod x (UScalar.cast .U64 koala_bear.P)).val = m) (h2 : (m : FKB) = v) :
    ((UScalar.cast .U32 (umod x (UScalar.cast .U64 koala_bear.P))).val : FKB) = v := by
  have hm : (umod x (UScalar.cast .U64 koala_bear.P)).val < pKB := by
    rw [umodP_val]; exact Nat.mod_lt _ pKB_pos
  rw [cast32 (lt_trans hm (by decide)), h1, h2]

macro "bounds4KB" ha:ident hb:ident : tactic => `(tactic| (
  have A0 := $ha 0 (by omega); have A1 := $ha 1 (by omega); have A2 := $ha 2 (by omega); have A3 := $ha 3 (by omega)
  have B0 := $hb 0 (by omega); have B1 := $hb 1 (by omega); have B2 := $hb 2 (by omega); have B3 := $hb 3 (by omega)
  have := pbKB A0 B0; have := pbKB A0 B1; have := pbKB A0 B2; have := pbKB A0 B3
  have := pbKB A1 B0; have := pbKB A1 B1; have := pbKB A1 B2; have := pbKB A1 B3
  have := pbKB A2 B0; have := pbKB A2 B1; have := pbKB A2 B2; have := pbKB A2 B3
  have := pbKB A3 B0; have := pbKB A3 B1; have := pbKB A3 B2; have := pbKB A3 B3))

/-- **`KoalaBearExt4::try_inv`** returns `None` iff all four canonical limbs are zero, and
otherwise returns a canonical multiplicative inverse in `EKB`. -/
theorem try_inv_correct (a : koala_bear.KoalaBearExt4) (ha : CanonE a) :
    ((∀ k < 4, lb a k = 0) → koala_bear.KoalaBearExt4.try_inv a = .ok none) ∧
    ((¬ ∀ k < 4, lb a k = 0) → ∃ r, koala_bear.KoalaBearExt4.try_inv a = .ok (some r) ∧
      CanonE r ∧ absE a * absE r = 1) := by
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have hp : pKB = 2130706433 := rfl
  unfold koala_bear.KoalaBearExt4.try_inv
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  set wa2 : U64 := umod (core.num.U64.wrapping_mul koala_bear.W64 (UScalar.cast .U64 (a.val.getD 2 default))) (UScalar.cast .U64 koala_bear.P)
  set wa3 : U64 := umod (core.num.U64.wrapping_mul koala_bear.W64 (UScalar.cast .U64 (a.val.getD 3 default))) (UScalar.cast .U64 koala_bear.P)
  set na1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (a.val.getD 1 default))
  set na3 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (a.val.getD 3 default))
  have hwa2 : wa2.val = 3 * lb a 2 % pKB := by simp only [wa2]; natifyE; unwrapKB
  have hwa3 : wa3.val = 3 * lb a 3 % pKB := by simp only [wa3]; natifyE; unwrapKB
  have Bwa2 : wa2.val < pKB := by rw [hwa2]; exact Nat.mod_lt _ pKB_pos
  have Bwa3 : wa3.val < pKB := by rw [hwa3]; exact Nat.mod_lt _ pKB_pos
  have hna1 : na1.val = pKB - lb a 1 := by simp only [na1]; natifyE; omgKB
  have hna3 : na3.val = pKB - lb a 3 := by simp only [na3]; natifyE; omgKB
  have h2na1 : (U64.wrapping_shl na1 1#u32).val = 2 * (pKB - lb a 1) := by rw [dbl64 (by omega), hna1]
  have h2a0 : (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32).val = 2 * lb a 0 := by
    rw [dbl64 (by rw [cast64, getD_lb]; omega), cast64, getD_lb]
  have := pbKB A0 A0; have := pbKB A2 Bwa2; have := pbKB A0 A2; have := pbKB A1 A1
  have h_2na1_wa3 : 2 * (pKB - lb a 1) * wa3.val ≤ 2 * pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h_2a0_a2 : 2 * lb a 0 * lb a 2 ≤ 2 * (pKB - 1) * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h_na1_a1 : (pKB - lb a 1) * lb a 1 ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h_na3_wa3 : (pKB - lb a 3) * wa3.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
  set n0 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
    (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) (UScalar.cast .U64 (a.val.getD 0 default)))
    (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wa2))
    (core.num.U64.wrapping_mul (U64.wrapping_shl na1 1#u32) wa3)) (UScalar.cast .U64 koala_bear.P)
  set n1 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
    (core.num.U64.wrapping_mul (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32) (UScalar.cast .U64 (a.val.getD 2 default)))
    (core.num.U64.wrapping_mul na1 (UScalar.cast .U64 (a.val.getD 1 default))))
    (core.num.U64.wrapping_mul na3 wa3)) (UScalar.cast .U64 koala_bear.P)
  have hn0 : n0.val = (lb a 0 * lb a 0 + lb a 2 * wa2.val + 2 * (pKB - lb a 1) * wa3.val) % pKB := by
    simp only [n0]; natifyE; rw [h2na1]; unwrapKB
  have hn1 : n1.val = (2 * lb a 0 * lb a 2 + (pKB - lb a 1) * lb a 1 + (pKB - lb a 3) * wa3.val) % pKB := by
    simp only [n1]; natifyE; rw [h2a0, hna1, hna3]; unwrapKB
  have Bn0 : n0.val < pKB := by rw [hn0]; exact Nat.mod_lt _ pKB_pos
  have Bn1 : n1.val < pKB := by rw [hn1]; exact Nat.mod_lt _ pKB_pos
  set nn1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) n1
  have hnn1 : nn1.val = pKB - n1.val := by simp only [nn1]; natifyE; omgKB
  have hprod_nn1 : (pKB - n1.val) * n1.val ≤ pKB * pKB / 4 := by
    have hq : 4 * ((pKB - n1.val) * n1.val) ≤ pKB * pKB := by
      by_cases h2 : 2 * n1.val ≤ pKB
      · have heq : 4 * ((pKB - n1.val) * n1.val) + (pKB - 2 * n1.val) * (pKB - 2 * n1.val) = pKB * pKB := by
          zify [Bn1.le, h2]; ring
        omega
      · have h2' : pKB ≤ 2 * n1.val := by omega
        have heq : 4 * ((pKB - n1.val) * n1.val) + (2 * n1.val - pKB) * (2 * n1.val - pKB) = pKB * pKB := by
          zify [Bn1.le, h2']; ring
        omega
    omega
  have := pbKB Bn0 Bn0
  set nm64 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n0 n0)
    (core.num.U64.wrapping_mul koala_bear.W64 (core.num.U64.wrapping_mul nn1 n1))) (UScalar.cast .U64 koala_bear.P)
  have hnm64 : nm64.val = (n0.val * n0.val + 3 * ((pKB - n1.val) * n1.val)) % pKB := by
    simp only [nm64]; natifyE; rw [hnn1]; unwrapKB
  have Bnm64 : nm64.val < pKB := by rw [hnm64]; exact Nat.mod_lt _ pKB_pos
  set nm : koala_bear.KoalaBear := UScalar.cast .U32 nm64
  have hnm_val : nm.val = nm64.val := cast32 (lt_trans Bnm64 (by decide))
  have Bnm : nm.val < pKB := by rw [hnm_val]; exact Bnm64
  have Fwa2 : (wa2.val : FKB) = 3 * (lb a 2 : FKB) := by rw [hwa2]; tofieldKB
  have Fwa3 : (wa3.val : FKB) = 3 * (lb a 3 : FKB) := by rw [hwa3]; tofieldKB
  have Fna1 : ((pKB - lb a 1 : ℕ) : FKB) = -(lb a 1 : FKB) := by rw [Nat.cast_sub A1.le, ZMod.natCast_self]; ring
  have Fna3 : ((pKB - lb a 3 : ℕ) : FKB) = -(lb a 3 : FKB) := by rw [Nat.cast_sub A3.le, ZMod.natCast_self]; ring
  have Fn0 : (n0.val : FKB) = (lb a 0 : FKB) ^ 2 + 3 * (lb a 2 : FKB) ^ 2 - 3 * (2 * (lb a 1 : FKB) * (lb a 3 : FKB)) := by
    rw [hn0, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_ofNat, Fwa2, Fwa3, Fna1]; ring
  have Fn1 : (n1.val : FKB) = 2 * (lb a 0 : FKB) * (lb a 2 : FKB) - (lb a 1 : FKB) ^ 2 - 3 * (lb a 3 : FKB) ^ 2 := by
    rw [hn1, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_ofNat, Fwa3, Fna1, Fna3]; ring
  have Fnn1 : ((pKB - n1.val : ℕ) : FKB) = -(n1.val : FKB) := by rw [Nat.cast_sub Bn1.le, ZMod.natCast_self]; ring
  have EN : (nm.val : FKB) = (n0.val : FKB) ^ 2 - 3 * (n1.val : FKB) ^ 2 := by
    rw [hnm_val, hnm64, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat, Fnn1]; ring
  constructor
  · intro hz
    have hF : (nm.val : FKB) = 0 := by
      rw [EN, Fn0, Fn1, hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]; simp
    have h0 : nm.val = 0 := val_zeroKB Bnm hF
    simp only [(KoalaBear.try_inv_correct nm Bnm).1 h0, bind_ok]
  · intro hnz
    have hn : nm.val ≠ 0 := by
      intro h0
      have h1 : (nm.val : FKB) = 0 := by rw [h0, Nat.cast_zero]
      rw [EN, Fn0, Fn1] at h1
      obtain ⟨z0, z1, z2, z3⟩ := (quartic_norm_eq_zero_iff _ _ _ _).mp h1
      apply hnz
      intro k hk; interval_cases k
      · exact val_zeroKB A0 z0
      · exact val_zeroKB A1 z1
      · exact val_zeroKB A2 z2
      · exact val_zeroKB A3 z3
    obtain ⟨v, ev, bv, vv, -⟩ := (KoalaBear.try_inv_correct nm Bnm).2 hn
    simp only [ev, bind_ok]
    have := pbKB Bn0 bv
    have h_nn1_v : (pKB - n1.val) * v.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
    set d0 : U64 := umod (core.num.U64.wrapping_mul n0 (UScalar.cast .U64 v)) (UScalar.cast .U64 koala_bear.P)
    set d1 : U64 := umod (core.num.U64.wrapping_mul nn1 (UScalar.cast .U64 v)) (UScalar.cast .U64 koala_bear.P)
    have hd0 : d0.val = n0.val * v.val % pKB := by simp only [d0]; natifyE; unwrapKB
    have hd1 : d1.val = (pKB - n1.val) * v.val % pKB := by simp only [d1]; natifyE; rw [hnn1]; unwrapKB
    have Bd0 : d0.val < pKB := by rw [hd0]; exact Nat.mod_lt _ pKB_pos
    have Bd1 : d1.val < pKB := by rw [hd1]; exact Nat.mod_lt _ pKB_pos
    set wd1 : U64 := core.num.U64.wrapping_mul koala_bear.W64 d1
    have hwd1 : wd1.val = 3 * d1.val := by simp only [wd1]; natifyE; omgKB
    have := pbKB A0 Bd0; have := pbKB A0 Bd1; have := pbKB A2 Bd0
    have h_a2_wd1 : lb a 2 * (3 * d1.val) ≤ 3 * ((pKB - 1) * (pKB - 1)) := by
      have := pbKB A2 Bd1; rw [show lb a 2 * (3 * d1.val) = 3 * (lb a 2 * d1.val) by ring]; exact Nat.mul_le_mul_left 3 this
    have h_na1_d0 : (pKB - lb a 1) * d0.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h_na3_wd1 : (pKB - lb a 3) * (3 * d1.val) ≤ 3 * (pKB * (pKB - 1)) := by
      have h1 : (pKB - lb a 3) * d1.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
      rw [show (pKB - lb a 3) * (3 * d1.val) = 3 * ((pKB - lb a 3) * d1.val) by ring]; exact Nat.mul_le_mul_left 3 h1
    have h_na1_d1 : (pKB - lb a 1) * d1.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h_na3_d0 : (pKB - lb a 3) * d0.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
    set res : koala_bear.KoalaBearExt4 := Array.make 4#usize [
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d0) (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wd1)) (UScalar.cast .U64 koala_bear.P)),
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d0) (core.num.U64.wrapping_mul na3 wd1)) (UScalar.cast .U64 koala_bear.P)),
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d1) (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) d0)) (UScalar.cast .U64 koala_bear.P)),
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d1) (core.num.U64.wrapping_mul na3 d0)) (UScalar.cast .U64 koala_bear.P))]
    refine ⟨res, rfl, canon_makeKB _ _ _ _ (canon_ltKB _) (canon_ltKB _) (canon_ltKB _) (canon_ltKB _), ?_⟩
    have Fd0 : (d0.val : FKB) = (n0.val : FKB) * v.val := by rw [hd0, ZMod.natCast_mod, Nat.cast_mul]
    have Fd1 : (d1.val : FKB) = -(n1.val : FKB) * v.val := by rw [hd1, ZMod.natCast_mod, Nat.cast_mul, Fnn1]
    have hc0 : (lb res 0 : FKB) = (lb a 0 : FKB) * d0.val + 3 * (lb a 2 : FKB) * d1.val := by
      simp only [res, lb0]
      apply u32_to_fieldKB (m := (lb a 0 * d0.val + lb a 2 * (3 * d1.val)) % pKB)
      · natifyE; rw [hwd1]; unwrapKB
      · tofieldKB
    have hc1 : (lb res 1 : FKB) = -((lb a 1 : FKB) * d0.val + 3 * (lb a 3 : FKB) * d1.val) := by
      simp only [res, lb1]
      apply u32_to_fieldKB (m := ((pKB - lb a 1) * d0.val + (pKB - lb a 3) * (3 * d1.val)) % pKB)
      · natifyE; rw [hna1, hna3, hwd1]; unwrapKB
      · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Fna1, Fna3]; ring
    have hc2 : (lb res 2 : FKB) = (lb a 0 : FKB) * d1.val + (lb a 2 : FKB) * d0.val := by
      simp only [res, lb2]
      apply u32_to_fieldKB (m := (lb a 0 * d1.val + lb a 2 * d0.val) % pKB)
      · natifyE; unwrapKB
      · tofieldKB
    have hc3 : (lb res 3 : FKB) = -((lb a 1 : FKB) * d1.val + (lb a 3 : FKB) * d0.val) := by
      simp only [res, lb3]
      apply u32_to_fieldKB (m := ((pKB - lb a 1) * d1.val + (pKB - lb a 3) * d0.val) % pKB)
      · natifyE; rw [hna1, hna3]; unwrapKB
      · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Fna1, Fna3]; ring
    have hnv : ((n0.val : FKB) ^ 2 - 3 * (n1.val : FKB) ^ 2) * v.val = 1 := by rw [← EN]; exact vv
    have h0 : (lb a 0 : FKB) * lb res 0 + 3 * (lb a 1 * lb res 3 + lb a 2 * lb res 2 + lb a 3 * lb res 1) = 1 := by
      rw [hc0, hc1, hc2, hc3, Fd0, Fd1, ← hnv, Fn0, Fn1]; ring
    have h1 : (lb a 0 : FKB) * lb res 1 + lb a 1 * lb res 0 + 3 * (lb a 2 * lb res 3 + lb a 3 * lb res 2) = 0 := by
      rw [hc0, hc1, hc2, hc3, Fd0, Fd1]; ring
    have h2 : (lb a 0 : FKB) * lb res 2 + lb a 1 * lb res 1 + lb a 2 * lb res 0 + 3 * (lb a 3 * lb res 3) = 0 := by
      rw [hc0, hc1, hc2, hc3, Fd0, Fd1, Fn0, Fn1]; ring
    have h3 : (lb a 0 : FKB) * lb res 3 + lb a 1 * lb res 2 + lb a 2 * lb res 1 + lb a 3 * lb res 0 = 0 := by
      rw [hc0, hc1, hc2, hc3, Fd0, Fd1]; ring
    unfold absE; rw [← embed_mul]
    have htriv : embed (fun k =>
        let x := fun j => (lb a j : FKB)
        let y := fun j => (lb res j : FKB)
        if k = 0 then x 0 * y 0 + 3 * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1)
        else if k = 1 then x 0 * y 1 + x 1 * y 0 + 3 * (x 2 * y 3 + x 3 * y 2)
        else if k = 2 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + 3 * (x 3 * y 3)
        else x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0) =
        embed (fun k => if k = 0 then 1 else 0) := by
      apply embed_congr; intro k hk; interval_cases k
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · simpa using h3
    rw [htriv]; unfold embed; simp

/-! ## Byte encoding -/

private theorem slice_list_lenKB {α : Type} (l : List α) (s e : ℕ) (_hse : s ≤ e) (he : e ≤ l.length) :
    (l.slice s e).length = e - s := by
  simp only [List.slice, List.length_drop, List.length_take]; omega

private theorem array_index_mut_copy_rangeKB {n m : Usize}
    (out : Array U8 n) (src : Array U8 m) (s e : Usize)
    (hse : s.val ≤ e.val) (he : e.val ≤ n.val) (hlen : e.val - s.val = m.val) :
    ∃ (sl : Slice U8) (back : Slice U8 → Array U8 n),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        out { start := s, «end» := e } = .ok (sl, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 sl (Array.to_slice src) =
        .ok (Array.to_slice src) ∧
      (back (Array.to_slice src)).val = List.setSlice! out.val s.val src.val := by
  have h1 : s ≤ e := hse
  have h2 : e ≤ n := he
  refine ⟨Slice.from (out.val.slice s.val e.val) (by scalar_tac),
    fun o => out.from_slice (Slice.from (List.setSlice! out.val s.val o.val) (by scalar_tac)), ?_, ?_, ?_⟩
  · simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
      Array.to_slice, Slice.length]
    simp only [UScalar.le_equiv] at h1 h2
    simp [h1, h2]
  · have hsl : (Slice.from (out.val.slice s.val e.val) (by scalar_tac)).len = (Array.to_slice src).len := by
      apply UScalar.val_eq_imp
      simp only [Slice.len_val, Slice.length, Slice.from_val, Array.to_slice, src.property,
        slice_list_lenKB out.val s.val e.val hse (by rw [out.property]; exact he), hlen]
    simp [core.slice.Slice.copy_from_slice, hsl]
  · simp [Array.from_slice, Array.to_slice]

private theorem setSlice_bytes16KB (b0 b1 b2 b3 : Array U8 4#usize) :
    List.setSlice! (List.setSlice! (List.setSlice! (List.setSlice! (Array.repeat 16#usize 0#u8).val
      0 b0.val) 4 b1.val) 8 b2.val) 12 b3.val =
      b0.val ++ b1.val ++ b2.val ++ b3.val := by
  have h0 : b0.val.length = 4 := b0.property
  have h1 : b1.val.length = 4 := b1.property
  have h2 : b2.val.length = 4 := b2.property
  have h3 : b3.val.length = 4 := b3.property
  generalize b0.val = l0 at h0 ⊢
  generalize b1.val = l1 at h1 ⊢
  generalize b2.val = l2 at h2 ⊢
  generalize b3.val = l3 at h3 ⊢
  match l0, l1, l2, l3 with
  | [x0, x1, x2, x3], [y0, y1, y2, y3], [z0, z1, z2, z3], [w0, w1, w2, w3] =>
    simp [Array.repeat, List.setSlice!]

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
  have hlt : ∀ x : U32, (x < koala_bear.P) ↔ x.val < pKB := by
    intro x; change x.val < koala_bear.P.val ↔ _; rw [p_val]
  simp only [hi 0#usize 0 rfl (by decide), hi 1#usize 1 rfl (by decide),
    hi 2#usize 2 rfl (by decide), hi 3#usize 3 rfl (by decide),
    hi 4#usize 4 rfl (by decide), hi 5#usize 5 rfl (by decide),
    hi 6#usize 6 rfl (by decide), hi 7#usize 7 rfl (by decide),
    hi 8#usize 8 rfl (by decide), hi 9#usize 9 rfl (by decide),
    hi 10#usize 10 rfl (by decide), hi 11#usize 11 rfl (by decide),
    hi 12#usize 12 rfl (by decide), hi 13#usize 13 rfl (by decide),
    hi 14#usize 14 rfl (by decide), hi 15#usize 15 rfl (by decide),
    lift, bind_ok]
  refine ⟨if w0.val < pKB ∧ w1.val < pKB ∧ w2.val < pKB ∧ w3.val < pKB
          then some (Array.make 4#usize [w0, w1, w2, w3])
          else none, ?_, rfl⟩
  by_cases h0 : w0.val < pKB <;> by_cases h1 : w1.val < pKB <;>
    by_cases h2 : w2.val < pKB <;> by_cases h3 : w3.val < pKB
  all_goals
    dsimp only [w0, w1, w2, w3] at h0 h1 h2 h3 ⊢
    simp only [hlt, h0, h1, h2, h3, ite_true, ite_false, and_true, and_false]

/-- **`KoalaBearExt4::to_le_bytes`** concatenates the little-endian bytes of its four limbs. -/
theorem to_le_bytes_eq (a : koala_bear.KoalaBearExt4) :
    ∃ out, koala_bear.KoalaBearExt4.to_le_bytes a = .ok out ∧
      out.val = (core.num.U32.to_le_bytes (a.val.getD 0 default)).val ++
        (core.num.U32.to_le_bytes (a.val.getD 1 default)).val ++
        (core.num.U32.to_le_bytes (a.val.getD 2 default)).val ++
        (core.num.U32.to_le_bytes (a.val.getD 3 default)).val := by
  set b0 := core.num.U32.to_le_bytes (a.val.getD 0 default)
  set b1 := core.num.U32.to_le_bytes (a.val.getD 1 default)
  set b2 := core.num.U32.to_le_bytes (a.val.getD 2 default)
  set b3 := core.num.U32.to_le_bytes (a.val.getD 3 default)
  obtain ⟨s0, bk0, hi0, hc0, hv0⟩ := array_index_mut_copy_rangeKB (Array.repeat 16#usize 0#u8) b0 0#usize 4#usize (by decide) (by decide) rfl
  obtain ⟨s1, bk1, hi1, hc1, hv1⟩ := array_index_mut_copy_rangeKB (bk0 (Array.to_slice b0)) b1 4#usize 8#usize (by decide) (by decide) rfl
  obtain ⟨s2, bk2, hi2, hc2, hv2⟩ := array_index_mut_copy_rangeKB (bk1 (Array.to_slice b1)) b2 8#usize 12#usize (by decide) (by decide) rfl
  obtain ⟨s3, bk3, hi3, hc3, hv3⟩ := array_index_mut_copy_rangeKB (bk2 (Array.to_slice b2)) b3 12#usize 16#usize (by decide) (by decide) rfl
  have blift : ∀ {α β : Type} (x : α) (f : α → Result β), (lift x >>= f) = f x := fun _ _ => by simp [lift]
  have hrun : koala_bear.KoalaBearExt4.to_le_bytes a = .ok (bk3 (Array.to_slice b3)) := by
    unfold koala_bear.KoalaBearExt4.to_le_bytes
    dsimp only
    rw [hi0]; refine (Aeneas.Std.bind_ok _ _).trans ?_
    rw [ix0]; refine (Aeneas.Std.bind_ok _ _).trans ((blift _ _).trans ((blift _ _).trans ?_))
    rw [hc0]; refine (Aeneas.Std.bind_ok _ _).trans ?_
    rw [hi1]; refine (Aeneas.Std.bind_ok _ _).trans ?_
    rw [ix1]; refine (Aeneas.Std.bind_ok _ _).trans ((blift _ _).trans ((blift _ _).trans ?_))
    rw [hc1]; refine (Aeneas.Std.bind_ok _ _).trans ?_
    rw [hi2]; refine (Aeneas.Std.bind_ok _ _).trans ?_
    rw [ix2]; refine (Aeneas.Std.bind_ok _ _).trans ((blift _ _).trans ((blift _ _).trans ?_))
    rw [hc2]; refine (Aeneas.Std.bind_ok _ _).trans ?_
    rw [hi3]; refine (Aeneas.Std.bind_ok _ _).trans ?_
    rw [ix3]; refine (Aeneas.Std.bind_ok _ _).trans ((blift _ _).trans ((blift _ _).trans ?_))
    rw [hc3]; exact Aeneas.Std.bind_ok _ _
  refine ⟨bk3 (Array.to_slice b3), hrun, ?_⟩
  rw [hv3, hv2, hv1, hv0]
  have h0 : (0#usize).val = 0 := rfl
  have h4 : (4#usize).val = 4 := rfl
  have h8 : (8#usize).val = 8 := rfl
  have h12 : (12#usize).val = 12 := rfl
  rw [h0, h4, h8, h12]
  exact setSlice_bytes16KB b0 b1 b2 b3

/-- `from_le_bytes ∘ to_le_bytes` is the identity on canonical `KoalaBearExt4` values. -/
theorem bytes_roundtrip (a : koala_bear.KoalaBearExt4) (ha : CanonE a) :
    ∃ b : Array U8 16#usize, koala_bear.KoalaBearExt4.to_le_bytes a = .ok b ∧
      koala_bear.KoalaBearExt4.from_le_bytes b = .ok (some a) := by
  obtain ⟨out, hto, hout⟩ := to_le_bytes_eq a
  refine ⟨out, hto, ?_⟩
  obtain ⟨o, ho, eo⟩ := from_le_bytes_correct out
  rw [ho, eo]
  set a0 := a.val.getD 0 default
  set a1 := a.val.getD 1 default
  set a2 := a.val.getD 2 default
  set a3 := a.val.getD 3 default
  set b0 := core.num.U32.to_le_bytes a0
  set b1 := core.num.U32.to_le_bytes a1
  set b2 := core.num.U32.to_le_bytes a2
  set b3 := core.num.U32.to_le_bytes a3
  have hbytes : out.val =
      [b0.val.getD 0 default, b0.val.getD 1 default, b0.val.getD 2 default, b0.val.getD 3 default,
       b1.val.getD 0 default, b1.val.getD 1 default, b1.val.getD 2 default, b1.val.getD 3 default,
       b2.val.getD 0 default, b2.val.getD 1 default, b2.val.getD 2 default, b2.val.getD 3 default,
       b3.val.getD 0 default, b3.val.getD 1 default, b3.val.getD 2 default, b3.val.getD 3 default] := by
    rw [hout, ← array4_eta b0, ← array4_eta b1, ← array4_eta b2, ← array4_eta b3]
    rfl
  have c0 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 0 default, out.val.getD 1 default, out.val.getD 2 default, out.val.getD 3 default]) = a0 := by
    have h : Array.make 4#usize
        [out.val.getD 0 default, out.val.getD 1 default, out.val.getD 2 default, out.val.getD 3 default] = b0 := by
      apply (Array.eq_iff _ _).2; rw [Array.make_val, hbytes]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact (Array.eq_iff _ _).1 (array4_eta b0)
    rw [h, u32_bytes_roundtrip]
  have c1 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 4 default, out.val.getD 5 default, out.val.getD 6 default, out.val.getD 7 default]) = a1 := by
    have h : Array.make 4#usize
        [out.val.getD 4 default, out.val.getD 5 default, out.val.getD 6 default, out.val.getD 7 default] = b1 := by
      apply (Array.eq_iff _ _).2; rw [Array.make_val, hbytes]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact (Array.eq_iff _ _).1 (array4_eta b1)
    rw [h, u32_bytes_roundtrip]
  have c2 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 8 default, out.val.getD 9 default, out.val.getD 10 default, out.val.getD 11 default]) = a2 := by
    have h : Array.make 4#usize
        [out.val.getD 8 default, out.val.getD 9 default, out.val.getD 10 default, out.val.getD 11 default] = b2 := by
      apply (Array.eq_iff _ _).2; rw [Array.make_val, hbytes]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact (Array.eq_iff _ _).1 (array4_eta b2)
    rw [h, u32_bytes_roundtrip]
  have c3 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 12 default, out.val.getD 13 default, out.val.getD 14 default, out.val.getD 15 default]) = a3 := by
    have h : Array.make 4#usize
        [out.val.getD 12 default, out.val.getD 13 default, out.val.getD 14 default, out.val.getD 15 default] = b3 := by
      apply (Array.eq_iff _ _).2; rw [Array.make_val, hbytes]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact (Array.eq_iff _ _).1 (array4_eta b3)
    rw [h, u32_bytes_roundtrip]
  have hA0 : a0.val < pKB := ha 0 (by omega)
  have hA1 : a1.val < pKB := ha 1 (by omega)
  have hA2 : a2.val < pKB := ha 2 (by omega)
  have hA3 : a3.val < pKB := ha 3 (by omega)
  rw [c0, c1, c2, c3, ite_eq_left ⟨hA0, hA1, hA2, hA3⟩, array4_eta a]

/-! ## Extension dot products, batch inversion, and polynomial evaluation -/

/-- Multiplication of two extension elements represented as `ℕ → FKB` on `1, X, X^2, X^3`. -/
def extMulKB (x y : ℕ → FKB) (k : ℕ) : FKB :=
  if k = 0 then x 0 * y 0 + 3 * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1)
  else if k = 1 then x 0 * y 1 + x 1 * y 0 + 3 * (x 2 * y 3 + x 3 * y 2)
  else if k = 2 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + 3 * (x 3 * y 3)
  else x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0

/-- **`KoalaBearExt4::dot_base`**: inner product of an extension slice and a base-field slice over
the common prefix `0 .. min a.len b.len`, returning a canonical extension element. -/
theorem dot_base_correct (a : Slice koala_bear.KoalaBearExt4) (b : Slice koala_bear.KoalaBear)
    (ha : ∀ i < a.val.length, CanonE (a.val.getD i default))
    (hb : ∀ i < b.val.length, (b.val.getD i default).val < pKB) :
    ∃ r, koala_bear.KoalaBearExt4.dot_base a b = .ok r ∧ CanonE r ∧
      (∀ k < 4, (lb r k : FKB) = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        (lb (a.val.getD j default) k : FKB) * ((b.val.getD j default).val : FKB)) ∧
      absE r = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        absE (a.val.getD j default) * algebraMap FKB EKB ((b.val.getD j default).val : FKB) := by
  have hp : pKB = 2130706433 := rfl
  let N := min a.val.length b.val.length
  let term : ℕ → ℕ → FKB := fun k j => (lb (a.val.getD j default) k : FKB) * ((b.val.getD j default).val : FKB)
  have hgd_a : ∀ (l : List koala_bear.KoalaBearExt4) (d j : ℕ), (l.drop d).getD j default = l.getD (d + j) default := fun l d j => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hgd_b : ∀ (l : List U32) (d j : ℕ), (l.drop d).getD j default = l.getD (d + j) default := fun l d j => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hgd_take_a : ∀ (l : List koala_bear.KoalaBearExt4) (m j : ℕ), j < m → (l.take m).getD j default = l.getD j default := fun l m j hjm => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hjm, ↓reduceIte]
  have hgd_take_b : ∀ (l : List U32) (m j : ℕ), j < m → (l.take m).getD j default = l.getD j default := fun l m j hjm => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hjm, ↓reduceIte]
  have step4 : ∀ (acc : U64) (x0 x1 x2 x3 y0 y1 y2 y3 : U32),
      acc.val < pKB → x0.val < pKB → x1.val < pKB → x2.val < pKB → x3.val < pKB →
      y0.val < pKB → y1.val < pKB → y2.val < pKB → y3.val < pKB →
      let s := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul (UScalar.cast .U64 x0) (UScalar.cast .U64 y0)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x1) (UScalar.cast .U64 y1)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x2) (UScalar.cast .U64 y2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x3) (UScalar.cast .U64 y3))
      (umod s (UScalar.cast .U64 koala_bear.P)).val < pKB ∧
      ((umod s (UScalar.cast .U64 koala_bear.P)).val : FKB) =
        (acc.val : FKB) + x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val := by
    intro acc x0 x1 x2 x3 y0 y1 y2 y3 hacc hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
    have := pbKB hx0 hy0; have := pbKB hx1 hy1; have := pbKB hx2 hy2; have := pbKB hx3 hy3
    refine ⟨by natifyE; omgKB, ?_⟩
    have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul (UScalar.cast .U64 x0) (UScalar.cast .U64 y0)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x1) (UScalar.cast .U64 y1)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x2) (UScalar.cast .U64 y2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x3) (UScalar.cast .U64 y3)))
        (UScalar.cast .U64 koala_bear.P)).val =
        (acc.val + x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val) % pKB := by
      natifyE; unwrapKB
    rw [e]; tofieldKB
  unfold koala_bear.KoalaBearExt4.dot_base koala_bear.KoalaBearExt4.dot_base_loop0 koala_bear.KoalaBearExt4.dot_base_loop1
  set n0 : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hn0_ok : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = ok n0 := by
    by_cases h : Slice.len a < Slice.len b <;> simp [n0, h]
  have hn0_val : n0.val = N := by
    by_cases h : Slice.len a < Slice.len b
    · have h' : a.val.length < b.val.length := by
        change (Slice.len a).val < (Slice.len b).val at h; simp only [Slice.len_val, Slice.length] at h; exact h
      simp only [n0, N, h, ↓reduceIte, Slice.len_val, Slice.length]; omega
    · have h' : ¬ a.val.length < b.val.length := by
        change ¬ (Slice.len a).val < (Slice.len b).val at h; simp only [Slice.len_val, Slice.length] at h; exact h
      simp only [n0, N, h, ↓reduceIte, Slice.len_val, Slice.length]; omega
  obtain ⟨a0, ha0_ok, ha0_val⟩ := slice_take_ok a n0 (by rw [hn0_val]; exact Nat.min_le_left _ _)
  obtain ⟨b0, hb0_ok, hb0_val⟩ := slice_take_ok b n0 (by rw [hn0_val]; exact Nat.min_le_right _ _)
  have ha0_len : a0.val.length = N := by rw [ha0_val, List.length_take, hn0_val]; omega
  have hb0_len : b0.val.length = N := by rw [hb0_val, List.length_take, hn0_val]; omega
  have ha0_elem : ∀ j < N, a0.val.getD j default = a.val.getD j default := fun j hj => by
    rw [ha0_val, hgd_take_a _ _ _ (by rw [hn0_val]; exact hj)]
  have hb0_elem : ∀ j < N, b0.val.getD j default = b.val.getD j default := fun j hj => by
    rw [hb0_val, hgd_take_b _ _ _ (by rw [hn0_val]; exact hj)]
  let I0 : ℕ → (Slice koala_bear.KoalaBearExt4 × Slice koala_bear.KoalaBear × U64 × U64 × U64 × U64) → Prop :=
    fun q s =>
      let (a1, b1, c0, c1, c2, c3) := s
      q = min a1.val.length b1.val.length / 4 ∧ c0.val < pKB ∧ c1.val < pKB ∧ c2.val < pKB ∧ c3.val < pKB ∧
      ∃ d, a1.val = a0.val.drop d ∧ b1.val = b0.val.drop d ∧ d ≤ N ∧
        (c0.val : FKB) = ∑ j ∈ Finset.range d, term 0 j ∧
        (c1.val : FKB) = ∑ j ∈ Finset.range d, term 1 j ∧
        (c2.val : FKB) = ∑ j ∈ Finset.range d, term 2 j ∧
        (c3.val : FKB) = ∑ j ∈ Finset.range d, term 3 j
  let P0 : (Slice koala_bear.KoalaBearExt4 × Slice koala_bear.KoalaBear × U64 × U64 × U64 × U64) → Prop :=
    fun s =>
      let (a1, b1, c0, c1, c2, c3) := s
      min a1.val.length b1.val.length < 4 ∧ c0.val < pKB ∧ c1.val < pKB ∧ c2.val < pKB ∧ c3.val < pKB ∧
      ∃ d, a1.val = a0.val.drop d ∧ b1.val = b0.val.drop d ∧ d ≤ N ∧
        (c0.val : FKB) = ∑ j ∈ Finset.range d, term 0 j ∧
        (c1.val : FKB) = ∑ j ∈ Finset.range d, term 1 j ∧
        (c2.val : FKB) = ∑ j ∈ Finset.range d, term 2 j ∧
        (c3.val : FKB) = ∑ j ∈ Finset.range d, term 3 j
  have hloop0 : ∃ y, loop (fun s => koala_bear.KoalaBearExt4.dot_base_loop0.body s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
      (a0, b0, 0#u64, 0#u64, 0#u64, 0#u64) = .ok y ∧ P0 y := by
    refine loop_spec _ I0 P0 ?_ ?_ (min a0.val.length b0.val.length / 4) (a0, b0, 0#u64, 0#u64, 0#u64, 0#u64)
      ⟨rfl, by decide, by decide, by decide, by decide, 0, by simp, by simp, Nat.zero_le _, by simp, by simp, by simp, by simp⟩
    · rintro q ⟨a1, b1, c0, c1, c2, c3⟩ ⟨hq, hc0, hc1, hc2, hc3, d, ha1, hb1, hd, vc0, vc1, vc2, vc3⟩
      have ha1_len : 4 ≤ a1.val.length := by omega
      have hb1_len : 4 ≤ b1.val.length := by omega
      have hd4 : d + 4 ≤ N := by rw [ha1, List.length_drop, ha0_len] at ha1_len; omega
      have c_a : Slice.len a1 ≥ 4#usize := by change (4#usize).val ≤ (Slice.len a1).val; rw [Slice.len_val]; exact ha1_len
      have c_b : Slice.len b1 ≥ 4#usize := by change (4#usize).val ≤ (Slice.len b1).val; rw [Slice.len_val]; exact hb1_len
      have getA : ∀ j < 4, a1.val.getD j default = a.val.getD (d + j) default := fun j hj => by
        rw [ha1, hgd_a, ha0_elem (d + j) (by omega)]
      have getB : ∀ j < 4, b1.val.getD j default = b.val.getD (d + j) default := fun j hj => by
        rw [hb1, hgd_b, hb0_elem (d + j) (by omega)]
      have bA : ∀ j < 4, ∀ m < 4, ((a1.val.getD j default).val.getD m default).val < pKB := fun j hj m hm => by
        rw [getA j hj]; exact ha (d + j) (by omega) m hm
      have bB : ∀ j < 4, (b1.val.getD j default).val < pKB := fun j hj => by
        rw [getB j hj]; exact hb (d + j) (by omega)
      have mkStep := fun (m : ℕ) (hm : m < 4) (acc : U64) (hacc : acc.val < pKB) =>
        step4 acc ((a1.val.getD 0 default).val.getD m default) ((a1.val.getD 1 default).val.getD m default)
          ((a1.val.getD 2 default).val.getD m default) ((a1.val.getD 3 default).val.getD m default)
          (b1.val.getD 0 default) (b1.val.getD 1 default) (b1.val.getD 2 default) (b1.val.getD 3 default)
          hacc (bA 0 (by omega) m hm) (bA 1 (by omega) m hm) (bA 2 (by omega) m hm) (bA 3 (by omega) m hm)
          (bB 0 (by omega)) (bB 1 (by omega)) (bB 2 (by omega)) (bB 3 (by omega))
      obtain ⟨hc0', vc0'⟩ := mkStep 0 (by omega) c0 hc0
      obtain ⟨hc1', vc1'⟩ := mkStep 1 (by omega) c1 hc1
      obtain ⟨hc2', vc2'⟩ := mkStep 2 (by omega) c2 hc2
      obtain ⟨hc3', vc3'⟩ := mkStep 3 (by omega) c3 hc3
      unfold koala_bear.KoalaBearExt4.dot_base_loop0.body
      simp only [c_a, c_b, ↓reduceIte,
        slice_idx_k a1 0#usize 0 rfl (by omega), slice_idx_k a1 1#usize 1 rfl (by omega),
        slice_idx_k a1 2#usize 2 rfl (by omega), slice_idx_k a1 3#usize 3 rfl (by omega),
        slice_idx_k b1 0#usize 0 rfl (by omega), slice_idx_k b1 1#usize 1 rfl (by omega),
        slice_idx_k b1 2#usize 2 rfl (by omega), slice_idx_k b1 3#usize 3 rfl (by omega),
        ix0, ix1, ix2, ix3, P64_ok, remP,
        slice_drop_ok a1 4#usize (by change 4 ≤ _; exact ha1_len),
        slice_drop_ok b1 4#usize (by change 4 ≤ _; exact hb1_len),
        lift, bind_ok]
      have h4v : (4#usize).val = 4 := rfl
      refine ⟨_, rfl, ?_, hc0', hc1', hc2', hc3', d + 4, ?_, ?_, hd4, ?_, ?_, ?_, ?_⟩
      · rw [slice_drop_val, slice_drop_val, h4v, List.length_drop, List.length_drop]; omega
      · rw [slice_drop_val, h4v, ha1, List.drop_drop, Nat.add_comm]
      · rw [slice_drop_val, h4v, hb1, List.drop_drop, Nat.add_comm]
      · rw [vc0', vc0, getA 0 (by omega), getA 1 (by omega), getA 2 (by omega), getA 3 (by omega),
            getB 0 (by omega), getB 1 (by omega), getB 2 (by omega), getB 3 (by omega)]
        simp only [Finset.sum_range_succ, term, lb, Nat.add_zero]
      · rw [vc1', vc1, getA 0 (by omega), getA 1 (by omega), getA 2 (by omega), getA 3 (by omega),
            getB 0 (by omega), getB 1 (by omega), getB 2 (by omega), getB 3 (by omega)]
        simp only [Finset.sum_range_succ, term, lb, Nat.add_zero]
      · rw [vc2', vc2, getA 0 (by omega), getA 1 (by omega), getA 2 (by omega), getA 3 (by omega),
            getB 0 (by omega), getB 1 (by omega), getB 2 (by omega), getB 3 (by omega)]
        simp only [Finset.sum_range_succ, term, lb, Nat.add_zero]
      · rw [vc3', vc3, getA 0 (by omega), getA 1 (by omega), getA 2 (by omega), getA 3 (by omega),
            getB 0 (by omega), getB 1 (by omega), getB 2 (by omega), getB 3 (by omega)]
        simp only [Finset.sum_range_succ, term, lb, Nat.add_zero]
    · rintro ⟨a1, b1, c0, c1, c2, c3⟩ ⟨hq, hc0, hc1, hc2, hc3, d, ha1, hb1, hd, vc0, vc1, vc2, vc3⟩
      have hlt : min a1.val.length b1.val.length < 4 := by omega
      unfold koala_bear.KoalaBearExt4.dot_base_loop0.body
      by_cases ca : Slice.len a1 ≥ 4#usize
      · have ha1_ge : 4 ≤ a1.val.length := by
          have := ca; change (4#usize).val ≤ (Slice.len a1).val at this
          simp only [Slice.len_val, Slice.length] at this; change 4 ≤ _ at this; exact this
        have cb : ¬ Slice.len b1 ≥ 4#usize := by
          intro h; change (4#usize).val ≤ (Slice.len b1).val at h
          simp only [Slice.len_val, Slice.length] at h; change 4 ≤ _ at h; omega
        simp only [ca, cb, ↓reduceIte]
        exact ⟨_, rfl, hlt, hc0, hc1, hc2, hc3, d, ha1, hb1, hd, vc0, vc1, vc2, vc3⟩
      · simp only [ca, ↓reduceIte]
        exact ⟨_, rfl, hlt, hc0, hc1, hc2, hc3, d, ha1, hb1, hd, vc0, vc1, vc2, vc3⟩
  obtain ⟨⟨a1, b1, c0, c1, c2, c3⟩, hl0, hlt4, hc0, hc1, hc2, hc3, d, ha1, hb1, hd, vc0, vc1, vc2, vc3⟩ := hloop0
  simp only [hn0_ok, ha0_ok, hb0_ok, hl0, bind_ok]
  set rem : Usize := if Slice.len a1 < Slice.len b1 then Slice.len a1 else Slice.len b1
  have hrem_ok : (if Slice.len a1 < Slice.len b1 then ok (Slice.len a1) else ok (Slice.len b1)) = ok rem := by
    by_cases h : Slice.len a1 < Slice.len b1 <;> simp [rem, h]
  have hrem_val : rem.val = min a1.val.length b1.val.length := by
    by_cases h : Slice.len a1 < Slice.len b1
    · have h' : a1.val.length < b1.val.length := by
        change (Slice.len a1).val < (Slice.len b1).val at h; simp only [Slice.len_val, Slice.length] at h; exact h
      simp only [rem, h, ↓reduceIte, Slice.len_val, Slice.length]; omega
    · have h' : ¬ a1.val.length < b1.val.length := by
        change ¬ (Slice.len a1).val < (Slice.len b1).val at h; simp only [Slice.len_val, Slice.length] at h; exact h
      simp only [rem, h, ↓reduceIte, Slice.len_val, Slice.length]; omega
  have hdn : d + rem.val = N := by
    rw [hrem_val, ha1, hb1, List.length_drop, List.length_drop, ha0_len, hb0_len]; omega
  change ∃ r, (do
    let rem ← if Slice.len a1 < Slice.len b1 then ok (Slice.len a1) else ok (Slice.len b1)
    let (c01, c11, c21, c31) ← loop (fun s => koala_bear.KoalaBearExt4.dot_base_loop1.body a1 b1 rem s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) (c0, c1, c2, c3, 0#usize)
    let i4 ← lift (UScalar.cast .U32 c01)
    let i5 ← lift (UScalar.cast .U32 c11)
    let i6 ← lift (UScalar.cast .U32 c21)
    let i7 ← lift (UScalar.cast .U32 c31)
    ok (Array.make 4#usize [i4, i5, i6, i7])) = ok r ∧ _
  rw [hrem_ok, bind_ok]
  let I1 : ℕ → (U64 × U64 × U64 × U64 × Usize) → Prop := fun q s =>
    let (u0, u1, u2, u3, i) := s
    i.val ≤ rem.val ∧ q = rem.val - i.val ∧ u0.val < pKB ∧ u1.val < pKB ∧ u2.val < pKB ∧ u3.val < pKB ∧
    (u0.val : FKB) = ∑ j ∈ Finset.range (d + i.val), term 0 j ∧
    (u1.val : FKB) = ∑ j ∈ Finset.range (d + i.val), term 1 j ∧
    (u2.val : FKB) = ∑ j ∈ Finset.range (d + i.val), term 2 j ∧
    (u3.val : FKB) = ∑ j ∈ Finset.range (d + i.val), term 3 j
  let P1 : (U64 × U64 × U64 × U64) → Prop := fun s =>
    let (u0, u1, u2, u3) := s
    u0.val < pKB ∧ u1.val < pKB ∧ u2.val < pKB ∧ u3.val < pKB ∧
    (u0.val : FKB) = ∑ j ∈ Finset.range N, term 0 j ∧
    (u1.val : FKB) = ∑ j ∈ Finset.range N, term 1 j ∧
    (u2.val : FKB) = ∑ j ∈ Finset.range N, term 2 j ∧
    (u3.val : FKB) = ∑ j ∈ Finset.range N, term 3 j
  have hloop1 : ∃ y, loop (fun s => koala_bear.KoalaBearExt4.dot_base_loop1.body a1 b1 rem s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
      (c0, c1, c2, c3, 0#usize) = .ok y ∧ P1 y := by
    refine loop_spec _ I1 P1 ?_ ?_ rem.val (c0, c1, c2, c3, 0#usize)
      ⟨Nat.zero_le _, by simp, hc0, hc1, hc2, hc3, by simpa using vc0, by simpa using vc1, by simpa using vc2, by simpa using vc3⟩
    · rintro q ⟨u0, u1, u2, u3, i⟩ ⟨hle, hq, hu0, hu1, hu2, hu3, vu0, vu1, vu2, vu3⟩
      have hi : i < rem := by change i.val < rem.val; omega
      have hia : i.val < a1.val.length := by omega
      have hib : i.val < b1.val.length := by omega
      have hgetA : a1.val.getD i.val default = a.val.getD (d + i.val) default := by
        rw [ha1, hgd_a, ha0_elem (d + i.val) (by omega)]
      have hgetB : b1.val.getD i.val default = b.val.getD (d + i.val) default := by
        rw [hb1, hgd_b, hb0_elem (d + i.val) (by omega)]
      have hbi : (b1.val.getD i.val default).val < pKB := by rw [hgetB]; exact hb (d + i.val) (by omega)
      have hai : CanonE (a1.val.getD i.val default) := by rw [hgetA]; exact ha (d + i.val) (by omega)
      have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
        have hnb := rem.hBounds; exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
      have mk1 : ∀ (m : ℕ) (_ : m < 4) (u : U64), u.val < pKB →
          (umod (core.num.U64.wrapping_add u (core.num.U64.wrapping_mul
              (UScalar.cast .U64 ((a1.val.getD i.val default).val.getD m default))
              (UScalar.cast .U64 (b1.val.getD i.val default)))) (UScalar.cast .U64 koala_bear.P)).val < pKB ∧
          (umod (core.num.U64.wrapping_add u (core.num.U64.wrapping_mul
              (UScalar.cast .U64 ((a1.val.getD i.val default).val.getD m default))
              (UScalar.cast .U64 (b1.val.getD i.val default)))) (UScalar.cast .U64 koala_bear.P)).val =
              (u.val + lb (a1.val.getD i.val default) m * (b1.val.getD i.val default).val) % pKB := by
        intro m hm u hu
        have := pbKB (hai m hm) hbi
        have e : (umod (core.num.U64.wrapping_add u (core.num.U64.wrapping_mul
            (UScalar.cast .U64 ((a1.val.getD i.val default).val.getD m default))
            (UScalar.cast .U64 (b1.val.getD i.val default)))) (UScalar.cast .U64 koala_bear.P)).val =
            (u.val + lb (a1.val.getD i.val default) m * (b1.val.getD i.val default).val) % pKB := by
          natifyE; unwrapKB
        exact ⟨by rw [e]; exact Nat.mod_lt _ pKB_pos, e⟩
      obtain ⟨hu0', eu0⟩ := mk1 0 (by omega) u0 hu0
      obtain ⟨hu1', eu1⟩ := mk1 1 (by omega) u1 hu1
      obtain ⟨hu2', eu2⟩ := mk1 2 (by omega) u2 hu2
      obtain ⟨hu3', eu3⟩ := mk1 3 (by omega) u3 hu3
      unfold koala_bear.KoalaBearExt4.dot_base_loop1.body
      simp only [hi, ↓reduceIte, slice_idx_ok a1 i hia, slice_idx_ok b1 i hib, ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
      refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, hu0', hu1', hu2', hu3', ?_, ?_, ?_, ?_⟩
      · rw [eu0, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vu0, hgetA, hgetB, his,
            show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]
      · rw [eu1, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vu1, hgetA, hgetB, his,
            show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]
      · rw [eu2, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vu2, hgetA, hgetB, his,
            show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]
      · rw [eu3, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vu3, hgetA, hgetB, his,
            show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]
    · rintro ⟨u0, u1, u2, u3, i⟩ ⟨hle, hq, hu0, hu1, hu2, hu3, vu0, vu1, vu2, vu3⟩
      have hi : ¬ i < rem := by change ¬ i.val < rem.val; omega
      have heq : i.val = rem.val := by omega
      unfold koala_bear.KoalaBearExt4.dot_base_loop1.body
      simp only [hi, ↓reduceIte]
      exact ⟨(u0, u1, u2, u3), rfl, hu0, hu1, hu2, hu3, by rw [vu0, heq, hdn], by rw [vu1, heq, hdn],
        by rw [vu2, heq, hdn], by rw [vu3, heq, hdn]⟩
  obtain ⟨⟨u0, u1, u2, u3⟩, hl1, hu0, hu1, hu2, hu3, vu0, vu1, vu2, vu3⟩ := hloop1
  rw [hl1]; simp only [bind_ok, lift]
  have hcan : CanonE (Array.make 4#usize [UScalar.cast .U32 u0, UScalar.cast .U32 u1, UScalar.cast .U32 u2, UScalar.cast .U32 u3]) :=
    canon_makeKB _ _ _ _ (by rw [cast32 (lt_trans hu0 (by decide))]; exact hu0)
      (by rw [cast32 (lt_trans hu1 (by decide))]; exact hu1)
      (by rw [cast32 (lt_trans hu2 (by decide))]; exact hu2)
      (by rw [cast32 (lt_trans hu3 (by decide))]; exact hu3)
  have hcoords : ∀ k < 4, (lb (Array.make 4#usize [UScalar.cast .U32 u0, UScalar.cast .U32 u1, UScalar.cast .U32 u2, UScalar.cast .U32 u3]) k : FKB) =
      ∑ j ∈ Finset.range (min a.val.length b.val.length), (lb (a.val.getD j default) k : FKB) * ((b.val.getD j default).val : FKB) := by
    intro k hk; interval_cases k
    · rw [lb0, cast32 (lt_trans hu0 (by decide))]; exact vu0
    · rw [lb1, cast32 (lt_trans hu1 (by decide))]; exact vu1
    · rw [lb2, cast32 (lt_trans hu2 (by decide))]; exact vu2
    · rw [lb3, cast32 (lt_trans hu3 (by decide))]; exact vu3
  refine ⟨_, rfl, hcan, hcoords, ?_⟩
  unfold absE
  rw [embed_congr hcoords]
  unfold embed
  simp only [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp only [map_mul]; ring

/-- **`KoalaBearExt4::dot_product`**: inner product of two extension slices over the common prefix
`0 .. min a.len b.len`, returning a canonical extension element in `EKB`. -/
theorem dot_product_correct (a b : Slice koala_bear.KoalaBearExt4)
    (ha : ∀ i < a.val.length, CanonE (a.val.getD i default))
    (hb : ∀ i < b.val.length, CanonE (b.val.getD i default)) :
    ∃ r, koala_bear.KoalaBearExt4.dot_product a b = .ok r ∧ CanonE r ∧
      (∀ k < 4, (lb r k : FKB) = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        extMulKB (fun m => (lb (a.val.getD j default) m : FKB)) (fun m => (lb (b.val.getD j default) m : FKB)) k) ∧
      absE r = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        absE (a.val.getD j default) * absE (b.val.getD j default) := by
  have hp : pKB = 2130706433 := rfl
  let N := min a.val.length b.val.length
  let A : ℕ → ℕ → FKB := fun j m => (lb (a.val.getD j default) m : FKB)
  let B : ℕ → ℕ → FKB := fun j m => (lb (b.val.getD j default) m : FKB)
  let t0 : ℕ → FKB := fun j => A j 0 * B j 0
  let t1 : ℕ → FKB := fun j => A j 0 * B j 1 + A j 1 * B j 0
  let t2 : ℕ → FKB := fun j => A j 0 * B j 2 + A j 1 * B j 1 + A j 2 * B j 0
  let t3 : ℕ → FKB := fun j => A j 0 * B j 3 + A j 1 * B j 2 + A j 2 * B j 1 + A j 3 * B j 0
  let t4 : ℕ → FKB := fun j => A j 1 * B j 3 + A j 2 * B j 2 + A j 3 * B j 1
  let t5 : ℕ → FKB := fun j => A j 2 * B j 3 + A j 3 * B j 2
  let t6 : ℕ → FKB := fun j => A j 3 * B j 3
  have hgd_take : ∀ (l : List koala_bear.KoalaBearExt4) (m j : ℕ), j < m → (l.take m).getD j default = l.getD j default := fun l m j hjm => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hjm, ↓reduceIte]
  have hgd_drop : ∀ (l : List koala_bear.KoalaBearExt4) (d j : ℕ), (l.drop d).getD j default = l.getD (d + j) default := fun l d j => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  unfold koala_bear.KoalaBearExt4.dot_product koala_bear.KoalaBearExt4.dot_product_loop0 koala_bear.KoalaBearExt4.dot_product_loop1
  set n0 : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hn0_ok : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = ok n0 := by
    by_cases h : Slice.len a < Slice.len b <;> simp [n0, h]
  have hn0_val : n0.val = N := by
    by_cases h : Slice.len a < Slice.len b
    · have h' : a.val.length < b.val.length := by
        change (Slice.len a).val < (Slice.len b).val at h; simp only [Slice.len_val, Slice.length] at h; exact h
      simp only [n0, N, h, ↓reduceIte, Slice.len_val, Slice.length]; omega
    · have h' : ¬ a.val.length < b.val.length := by
        change ¬ (Slice.len a).val < (Slice.len b).val at h; simp only [Slice.len_val, Slice.length] at h; exact h
      simp only [n0, N, h, ↓reduceIte, Slice.len_val, Slice.length]; omega
  obtain ⟨a_eq, hae_ok, hae_val⟩ := slice_take_ok a n0 (by rw [hn0_val]; exact Nat.min_le_left _ _)
  obtain ⟨b_eq, hbe_ok, hbe_val⟩ := slice_take_ok b n0 (by rw [hn0_val]; exact Nat.min_le_right _ _)
  have hae_len : a_eq.val.length = N := by rw [hae_val, List.length_take, hn0_val]; omega
  have hbe_len : b_eq.val.length = N := by rw [hbe_val, List.length_take, hn0_val]; omega
  have hae_elem : ∀ j < N, a_eq.val.getD j default = a.val.getD j default := fun j hj => by
    rw [hae_val, hgd_take _ _ _ (by rw [hn0_val]; exact hj)]
  have hbe_elem : ∀ j < N, b_eq.val.getD j default = b.val.getD j default := fun j hj => by
    rw [hbe_val, hgd_take _ _ _ (by rw [hn0_val]; exact hj)]
  let I0 : ℕ → (U64 × U64 × U64 × U64 × Slice koala_bear.KoalaBearExt4 × Slice koala_bear.KoalaBearExt4) → Prop :=
    fun q s =>
      let (d0, d1, d5, d6, sa, sb) := s
      q = min sa.val.length sb.val.length / 2 ∧ d0.val < pKB ∧ d1.val < pKB ∧ d5.val < pKB ∧ d6.val < pKB ∧
      ∃ k, sa.val = a_eq.val.drop k ∧ sb.val = b_eq.val.drop k ∧ k ≤ N ∧
        (d0.val : FKB) = ∑ j ∈ Finset.range k, t0 j ∧
        (d1.val : FKB) = ∑ j ∈ Finset.range k, t1 j ∧
        (d5.val : FKB) = ∑ j ∈ Finset.range k, t5 j ∧
        (d6.val : FKB) = ∑ j ∈ Finset.range k, t6 j
  let P0 : (U64 × U64 × U64 × U64 × Slice koala_bear.KoalaBearExt4 × Slice koala_bear.KoalaBearExt4) → Prop :=
    fun s =>
      let (d0, d1, d5, d6, sa, sb) := s
      min sa.val.length sb.val.length < 2 ∧ d0.val < pKB ∧ d1.val < pKB ∧ d5.val < pKB ∧ d6.val < pKB ∧
      ∃ k, sa.val = a_eq.val.drop k ∧ sb.val = b_eq.val.drop k ∧ k ≤ N ∧
        (d0.val : FKB) = ∑ j ∈ Finset.range k, t0 j ∧
        (d1.val : FKB) = ∑ j ∈ Finset.range k, t1 j ∧
        (d5.val : FKB) = ∑ j ∈ Finset.range k, t5 j ∧
        (d6.val : FKB) = ∑ j ∈ Finset.range k, t6 j
  have hloop0 : ∃ y, loop (fun s => koala_bear.KoalaBearExt4.dot_product_loop0.body s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
      (0#u64, 0#u64, 0#u64, 0#u64, a_eq, b_eq) = .ok y ∧ P0 y := by
    refine loop_spec _ I0 P0 ?_ ?_ (min a_eq.val.length b_eq.val.length / 2) (0#u64, 0#u64, 0#u64, 0#u64, a_eq, b_eq)
      ⟨rfl, by decide, by decide, by decide, by decide, 0, by simp, by simp, Nat.zero_le _, by simp, by simp, by simp, by simp⟩
    · rintro q ⟨d0, d1, d5, d6, sa, sb⟩ ⟨hq, hd0, hd1, hd5, hd6, k, hpa, hpb, hk, vd0, vd1, vd5, vd6⟩
      have hpa2 : 2 ≤ sa.val.length := by omega
      have hpb2 : 2 ≤ sb.val.length := by omega
      have hk2 : k + 2 ≤ N := by rw [hpa, List.length_drop, hae_len] at hpa2; omega
      have ca : Slice.len sa ≥ 2#usize := by change (2#usize).val ≤ (Slice.len sa).val; rw [Slice.len_val]; exact hpa2
      have cb : Slice.len sb ≥ 2#usize := by change (2#usize).val ≤ (Slice.len sb).val; rw [Slice.len_val]; exact hpb2
      have gA : ∀ j < 2, sa.val.getD j default = a.val.getD (k + j) default := fun j hj => by
        rw [hpa, hgd_drop, hae_elem (k + j) (by omega)]
      have gB : ∀ j < 2, sb.val.getD j default = b.val.getD (k + j) default := fun j hj => by
        rw [hpb, hgd_drop, hbe_elem (k + j) (by omega)]
      have bA0 := ha (k + 0) (by omega); have bA1 := ha (k + 1) (by omega)
      have bB0 := hb (k + 0) (by omega); have bB1 := hb (k + 1) (by omega)
      rw [← gA 0 (by omega)] at bA0; rw [← gA 1 (by omega)] at bA1
      rw [← gB 0 (by omega)] at bB0; rw [← gB 1 (by omega)] at bB1
      have := pbKB (bA0 0 (by omega)) (bB0 0 (by omega)); have := pbKB (bA1 0 (by omega)) (bB1 0 (by omega))
      have := pbKB (bA0 0 (by omega)) (bB0 1 (by omega)); have := pbKB (bA0 1 (by omega)) (bB0 0 (by omega))
      have := pbKB (bA1 0 (by omega)) (bB1 1 (by omega)); have := pbKB (bA1 1 (by omega)) (bB1 0 (by omega))
      have := pbKB (bA0 2 (by omega)) (bB0 3 (by omega)); have := pbKB (bA0 3 (by omega)) (bB0 2 (by omega))
      have := pbKB (bA1 2 (by omega)) (bB1 3 (by omega)); have := pbKB (bA1 3 (by omega)) (bB1 2 (by omega))
      have := pbKB (bA0 3 (by omega)) (bB0 3 (by omega)); have := pbKB (bA1 3 (by omega)) (bB1 3 (by omega))
      unfold koala_bear.KoalaBearExt4.dot_product_loop0.body
      simp only [ca, cb, ↓reduceIte,
        slice_idx_k sa 0#usize 0 rfl (by omega), slice_idx_k sa 1#usize 1 rfl (by omega),
        slice_idx_k sb 0#usize 0 rfl (by omega), slice_idx_k sb 1#usize 1 rfl (by omega),
        ix0, ix1, ix2, ix3, P64_ok, remP,
        slice_drop_ok sa 2#usize (by change 2 ≤ _; exact hpa2),
        slice_drop_ok sb 2#usize (by change 2 ≤ _; exact hpb2),
        lift, bind_ok]
      have h2v : (2#usize).val = 2 := rfl
      refine ⟨_, rfl, ?_, by natifyE; omgKB, by natifyE; omgKB, by natifyE; omgKB, by natifyE; omgKB, k + 2, ?_, ?_, hk2, ?_, ?_, ?_, ?_⟩
      · rw [slice_drop_val, slice_drop_val, h2v, List.length_drop, List.length_drop]; omega
      · rw [slice_drop_val, h2v, hpa, List.drop_drop, Nat.add_comm]
      · rw [slice_drop_val, h2v, hpb, List.drop_drop, Nat.add_comm]
      · apply nat_to_fieldKB (m := (d0.val + lb (sa.val.getD 0 default) 0 * lb (sb.val.getD 0 default) 0 +
            lb (sa.val.getD 1 default) 0 * lb (sb.val.getD 1 default) 0) % pKB)
        · natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, vd0,
            gA 0 (by omega), gA 1 (by omega), gB 0 (by omega), gB 1 (by omega)]
          simp only [Finset.sum_range_succ, t0, A, B, Nat.add_zero]
      · apply nat_to_fieldKB (m := (d1.val + lb (sa.val.getD 0 default) 0 * lb (sb.val.getD 0 default) 1 +
            lb (sa.val.getD 0 default) 1 * lb (sb.val.getD 0 default) 0 +
            lb (sa.val.getD 1 default) 0 * lb (sb.val.getD 1 default) 1 +
            lb (sa.val.getD 1 default) 1 * lb (sb.val.getD 1 default) 0) % pKB)
        · natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vd1,
            gA 0 (by omega), gA 1 (by omega), gB 0 (by omega), gB 1 (by omega)]
          simp only [Finset.sum_range_succ, t1, A, B, Nat.add_zero]; ring
      · apply nat_to_fieldKB (m := (d5.val + lb (sa.val.getD 0 default) 2 * lb (sb.val.getD 0 default) 3 +
            lb (sa.val.getD 0 default) 3 * lb (sb.val.getD 0 default) 2 +
            lb (sa.val.getD 1 default) 2 * lb (sb.val.getD 1 default) 3 +
            lb (sa.val.getD 1 default) 3 * lb (sb.val.getD 1 default) 2) % pKB)
        · natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vd5,
            gA 0 (by omega), gA 1 (by omega), gB 0 (by omega), gB 1 (by omega)]
          simp only [Finset.sum_range_succ, t5, A, B, Nat.add_zero]; ring
      · apply nat_to_fieldKB (m := (d6.val + lb (sa.val.getD 0 default) 3 * lb (sb.val.getD 0 default) 3 +
            lb (sa.val.getD 1 default) 3 * lb (sb.val.getD 1 default) 3) % pKB)
        · natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, vd6,
            gA 0 (by omega), gA 1 (by omega), gB 0 (by omega), gB 1 (by omega)]
          simp only [Finset.sum_range_succ, t6, A, B, Nat.add_zero]
    · rintro ⟨d0, d1, d5, d6, sa, sb⟩ ⟨hq, hd0, hd1, hd5, hd6, k, hpa, hpb, hk, vd0, vd1, vd5, vd6⟩
      have hlt2 : min sa.val.length sb.val.length < 2 := by omega
      unfold koala_bear.KoalaBearExt4.dot_product_loop0.body
      by_cases ca : Slice.len sa ≥ 2#usize
      · have hpa2 : 2 ≤ sa.val.length := by
          have := ca; change (2#usize).val ≤ (Slice.len sa).val at this
          simp only [Slice.len_val, Slice.length] at this; change 2 ≤ _ at this; exact this
        have cb : ¬ Slice.len sb ≥ 2#usize := by
          intro h; change (2#usize).val ≤ (Slice.len sb).val at h
          simp only [Slice.len_val, Slice.length] at h; change 2 ≤ _ at h; omega
        simp only [ca, cb, ↓reduceIte]
        exact ⟨_, rfl, hlt2, hd0, hd1, hd5, hd6, k, hpa, hpb, hk, vd0, vd1, vd5, vd6⟩
      · simp only [ca, ↓reduceIte]
        exact ⟨_, rfl, hlt2, hd0, hd1, hd5, hd6, k, hpa, hpb, hk, vd0, vd1, vd5, vd6⟩
  let I1 : ℕ → (U64 × U64 × U64 × Slice koala_bear.KoalaBearExt4 × Slice koala_bear.KoalaBearExt4) → Prop :=
    fun q s =>
      let (d2, d3, d4, sa, sb) := s
      q = min sa.val.length sb.val.length ∧ d2.val < pKB ∧ d3.val < pKB ∧ d4.val < pKB ∧
      ∃ k, sa.val = a_eq.val.drop k ∧ sb.val = b_eq.val.drop k ∧ k ≤ N ∧
        (d2.val : FKB) = ∑ j ∈ Finset.range k, t2 j ∧
        (d3.val : FKB) = ∑ j ∈ Finset.range k, t3 j ∧
        (d4.val : FKB) = ∑ j ∈ Finset.range k, t4 j
  let P1 : (U64 × U64 × U64) → Prop := fun s =>
    let (d2, d3, d4) := s
    d2.val < pKB ∧ d3.val < pKB ∧ d4.val < pKB ∧
    (d2.val : FKB) = ∑ j ∈ Finset.range N, t2 j ∧
    (d3.val : FKB) = ∑ j ∈ Finset.range N, t3 j ∧
    (d4.val : FKB) = ∑ j ∈ Finset.range N, t4 j
  have hloop1 : ∃ y, loop (fun s => koala_bear.KoalaBearExt4.dot_product_loop1.body s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
      (0#u64, 0#u64, 0#u64, a_eq, b_eq) = .ok y ∧ P1 y := by
    refine loop_spec _ I1 P1 ?_ ?_ (min a_eq.val.length b_eq.val.length) (0#u64, 0#u64, 0#u64, a_eq, b_eq)
      ⟨rfl, by decide, by decide, by decide, 0, by simp, by simp, Nat.zero_le _, by simp, by simp, by simp⟩
    · rintro q ⟨d2, d3, d4, sa, sb⟩ ⟨hq, hd2, hd3, hd4, k, hpa, hpb, hk, vd2, vd3, vd4⟩
      have hpa1 : 1 ≤ sa.val.length := by omega
      have hpb1 : 1 ≤ sb.val.length := by omega
      have hk1 : k + 1 ≤ N := by rw [hpa, List.length_drop, hae_len] at hpa1; omega
      have gA : sa.val.getD 0 default = a.val.getD k default := by rw [hpa, hgd_drop, Nat.add_zero, hae_elem k (by omega)]
      have gB : sb.val.getD 0 default = b.val.getD k default := by rw [hpb, hgd_drop, Nat.add_zero, hbe_elem k (by omega)]
      have bA := ha k (by omega); have bB := hb k (by omega)
      rw [← gA] at bA; rw [← gB] at bB
      set ea := sa.val.getD 0 default; set eb := sb.val.getD 0 default
      bounds4KB bA bB
      unfold koala_bear.KoalaBearExt4.dot_product_loop1.body
      simp only [slice_is_empty_eq, show (decide (sa.val.length = 0)) = false by rw [decide_eq_false_iff_not]; omega,
        show (decide (sb.val.length = 0)) = false by rw [decide_eq_false_iff_not]; omega, Bool.false_eq_true, ↓reduceIte,
        slice_idx_k sa 0#usize 0 rfl (by omega), slice_idx_k sb 0#usize 0 rfl (by omega),
        ix0, ix1, ix2, ix3, P64_ok, remP,
        slice_drop_ok sa 1#usize (by change 1 ≤ _; exact hpa1),
        slice_drop_ok sb 1#usize (by change 1 ≤ _; exact hpb1),
        lift, bind_ok]
      have h1v : (1#usize).val = 1 := rfl
      refine ⟨_, rfl, ?_, by natifyE; omgKB, by natifyE; omgKB, by natifyE; omgKB, k + 1, ?_, ?_, hk1, ?_, ?_, ?_⟩
      · rw [slice_drop_val, slice_drop_val, h1v, List.length_drop, List.length_drop]; omega
      · rw [slice_drop_val, h1v, hpa, List.drop_drop, Nat.add_comm]
      · rw [slice_drop_val, h1v, hpb, List.drop_drop, Nat.add_comm]
      · apply nat_to_fieldKB (m := (d2.val + lb ea 0 * lb eb 2 + lb ea 1 * lb eb 1 + lb ea 2 * lb eb 0) % pKB)
        · natifyE; simp only [show sa.val.getD 0 default = ea from rfl, show sb.val.getD 0 default = eb from rfl]; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vd2, gA, gB, Finset.sum_range_succ]; simp only [t2, A, B]; ring
      · apply nat_to_fieldKB (m := (d3.val + lb ea 0 * lb eb 3 + lb ea 1 * lb eb 2 + lb ea 2 * lb eb 1 + lb ea 3 * lb eb 0) % pKB)
        · natifyE; simp only [show sa.val.getD 0 default = ea from rfl, show sb.val.getD 0 default = eb from rfl]; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vd3, gA, gB, Finset.sum_range_succ]; simp only [t3, A, B]; ring
      · apply nat_to_fieldKB (m := (d4.val + lb ea 1 * lb eb 3 + lb ea 2 * lb eb 2 + lb ea 3 * lb eb 1) % pKB)
        · natifyE; simp only [show sa.val.getD 0 default = ea from rfl, show sb.val.getD 0 default = eb from rfl]; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vd4, gA, gB, Finset.sum_range_succ]; simp only [t4, A, B]; ring
    · rintro ⟨d2, d3, d4, sa, sb⟩ ⟨hq, hd2, hd3, hd4, k, hpa, hpb, hk, vd2, vd3, vd4⟩
      have hkN : k = N := by rw [hpa, hpb, List.length_drop, List.length_drop, hae_len, hbe_len] at hq; omega
      have hpa0 : sa.val.length = 0 := by rw [hpa, List.length_drop, hae_len]; omega
      unfold koala_bear.KoalaBearExt4.dot_product_loop1.body
      simp only [slice_is_empty_eq, show (decide (sa.val.length = 0)) = true by simp [hpa0], ↓reduceIte, bind_ok]
      exact ⟨(d2, d3, d4), rfl, hd2, hd3, hd4, by rw [vd2, hkN], by rw [vd3, hkN], by rw [vd4, hkN]⟩
  obtain ⟨⟨d0, d1, d5, d6, sa, sb⟩, hl0, hlt2, hd0, hd1, hd5, hd6, k, hpa, hpb, hk, vd0, vd1, vd5, vd6⟩ := hloop0
  obtain ⟨⟨d2, d3, d4⟩, hl1, hd2, hd3, hd4, vd2, vd3, vd4⟩ := hloop1
  simp only [hn0_ok, hae_ok, hbe_ok, hl0, bind_ok]
  have hlen_pa : sa.val.length = N - k := by rw [hpa, List.length_drop, hae_len]
  have hlen_pb : sb.val.length = N - k := by rw [hpb, List.length_drop, hbe_len]
  have htail : ∃ (d01 d11 d51 d61 : U64),
      (∀ (F : U64 × U64 × U64 × U64 → Result koala_bear.KoalaBearExt4),
        (do
          let b1 ← core.slice.Slice.is_empty sa
          let x ← if b1 then ok (d0, d1, d5, d6)
          else do
            let b2 ← core.slice.Slice.is_empty sb
            if b2 then ok (d0, d1, d5, d6)
            else
              let bbe ← Slice.index_usize sa 0#usize
              let i2 ← Array.index_usize bbe 0#usize; let a0 ← lift (UScalar.cast .U64 i2)
              let i3 ← Array.index_usize bbe 1#usize; let a1 ← lift (UScalar.cast .U64 i3)
              let i4 ← Array.index_usize bbe 2#usize; let a2 ← lift (UScalar.cast .U64 i4)
              let i5 ← Array.index_usize bbe 3#usize; let a3 ← lift (UScalar.cast .U64 i5)
              let bbe1 ← Slice.index_usize sb 0#usize
              let i6 ← Array.index_usize bbe1 0#usize; let b0 ← lift (UScalar.cast .U64 i6)
              let i7 ← Array.index_usize bbe1 1#usize; let b11 ← lift (UScalar.cast .U64 i7)
              let i8 ← Array.index_usize bbe1 2#usize; let b21 ← lift (UScalar.cast .U64 i8)
              let i9 ← Array.index_usize bbe1 3#usize; let b3 ← lift (UScalar.cast .U64 i9)
              let i10 ← lift (core.num.U64.wrapping_mul a0 b0)
              let i11 ← lift (core.num.U64.wrapping_add d0 i10)
              let i12 ← koala_bear.lanes.P64
              let d02 ← i11 % i12
              let i13 ← lift (core.num.U64.wrapping_mul a0 b11)
              let i14 ← lift (core.num.U64.wrapping_add d1 i13)
              let i15 ← lift (core.num.U64.wrapping_mul a1 b0)
              let i16 ← lift (core.num.U64.wrapping_add i14 i15)
              let d12 ← i16 % i12
              let i17 ← lift (core.num.U64.wrapping_mul a2 b3)
              let i18 ← lift (core.num.U64.wrapping_add d5 i17)
              let i19 ← lift (core.num.U64.wrapping_mul a3 b21)
              let i20 ← lift (core.num.U64.wrapping_add i18 i19)
              let d52 ← i20 % i12
              let i21 ← lift (core.num.U64.wrapping_mul a3 b3)
              let i22 ← lift (core.num.U64.wrapping_add d6 i21)
              let d62 ← i22 % i12
              ok (d02, d12, d52, d62)
          F x) = F (d01, d11, d51, d61)) ∧
      d01.val < pKB ∧ d11.val < pKB ∧ d51.val < pKB ∧ d61.val < pKB ∧
      (d01.val : FKB) = ∑ j ∈ Finset.range N, t0 j ∧
      (d11.val : FKB) = ∑ j ∈ Finset.range N, t1 j ∧
      (d51.val : FKB) = ∑ j ∈ Finset.range N, t5 j ∧
      (d61.val : FKB) = ∑ j ∈ Finset.range N, t6 j := by
    by_cases hke : k = N
    · refine ⟨d0, d1, d5, d6, ?_, hd0, hd1, hd5, hd6, by rw [vd0, hke], by rw [vd1, hke], by rw [vd5, hke], by rw [vd6, hke]⟩
      intro F
      simp only [slice_is_empty_eq, show (decide (sa.val.length = 0)) = true by simp [hlen_pa, hke], ↓reduceIte, bind_ok]
    · have hk1 : k + 1 = N := by omega
      have gA : sa.val.getD 0 default = a.val.getD k default := by rw [hpa, hgd_drop, Nat.add_zero, hae_elem k (by omega)]
      have gB : sb.val.getD 0 default = b.val.getD k default := by rw [hpb, hgd_drop, Nat.add_zero, hbe_elem k (by omega)]
      have bA := ha k (by omega); have bB := hb k (by omega)
      rw [← gA] at bA; rw [← gB] at bB
      set ea := sa.val.getD 0 default; set eb := sb.val.getD 0 default
      bounds4KB bA bB
      refine ⟨
        umod (core.num.U64.wrapping_add d0 (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 0 default)) (UScalar.cast .U64 (eb.val.getD 0 default)))) (UScalar.cast .U64 koala_bear.P),
        umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d1 (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 0 default)) (UScalar.cast .U64 (eb.val.getD 1 default)))) (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 1 default)) (UScalar.cast .U64 (eb.val.getD 0 default)))) (UScalar.cast .U64 koala_bear.P),
        umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d5 (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 2 default)) (UScalar.cast .U64 (eb.val.getD 3 default)))) (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 3 default)) (UScalar.cast .U64 (eb.val.getD 2 default)))) (UScalar.cast .U64 koala_bear.P),
        umod (core.num.U64.wrapping_add d6 (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 3 default)) (UScalar.cast .U64 (eb.val.getD 3 default)))) (UScalar.cast .U64 koala_bear.P),
        ?_, by natifyE; omgKB, by natifyE; omgKB, by natifyE; omgKB, by natifyE; omgKB, ?_, ?_, ?_, ?_⟩
      · intro F
        simp only [slice_is_empty_eq, show (decide (sa.val.length = 0)) = false by rw [decide_eq_false_iff_not]; omega,
          show (decide (sb.val.length = 0)) = false by rw [decide_eq_false_iff_not]; omega, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k sa 0#usize 0 rfl (by omega), slice_idx_k sb 0#usize 0 rfl (by omega),
          ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
        rfl
      · apply nat_to_fieldKB (m := (d0.val + lb ea 0 * lb eb 0) % pKB)
        · natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vd0, gA, gB, ← hk1, Finset.sum_range_succ]
      · apply nat_to_fieldKB (m := (d1.val + lb ea 0 * lb eb 1 + lb ea 1 * lb eb 0) % pKB)
        · natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, vd1, gA, gB, ← hk1, Finset.sum_range_succ]; simp only [t1, A, B]; ring
      · apply nat_to_fieldKB (m := (d5.val + lb ea 2 * lb eb 3 + lb ea 3 * lb eb 2) % pKB)
        · natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, vd5, gA, gB, ← hk1, Finset.sum_range_succ]; simp only [t5, A, B]; ring
      · apply nat_to_fieldKB (m := (d6.val + lb ea 3 * lb eb 3) % pKB)
        · natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vd6, gA, gB, ← hk1, Finset.sum_range_succ]
  obtain ⟨d01, d11, d51, d61, htail_cont, hd01, hd11, hd51, hd61, vd01, vd11, vd51, vd61⟩ := htail
  have hrun : (do
      let b1 ← core.slice.Slice.is_empty sa
      let (d01, d11, d51, d61) ←
        if b1 then ok (d0, d1, d5, d6)
        else do
          let b2 ← core.slice.Slice.is_empty sb
          if b2 then ok (d0, d1, d5, d6)
          else
            let bbe ← Slice.index_usize sa 0#usize
            let i2 ← Array.index_usize bbe 0#usize; let a0 ← lift (UScalar.cast .U64 i2)
            let i3 ← Array.index_usize bbe 1#usize; let a1 ← lift (UScalar.cast .U64 i3)
            let i4 ← Array.index_usize bbe 2#usize; let a2 ← lift (UScalar.cast .U64 i4)
            let i5 ← Array.index_usize bbe 3#usize; let a3 ← lift (UScalar.cast .U64 i5)
            let bbe1 ← Slice.index_usize sb 0#usize
            let i6 ← Array.index_usize bbe1 0#usize; let b0 ← lift (UScalar.cast .U64 i6)
            let i7 ← Array.index_usize bbe1 1#usize; let b11 ← lift (UScalar.cast .U64 i7)
            let i8 ← Array.index_usize bbe1 2#usize; let b21 ← lift (UScalar.cast .U64 i8)
            let i9 ← Array.index_usize bbe1 3#usize; let b3 ← lift (UScalar.cast .U64 i9)
            let i10 ← lift (core.num.U64.wrapping_mul a0 b0)
            let i11 ← lift (core.num.U64.wrapping_add d0 i10)
            let i12 ← koala_bear.lanes.P64
            let d02 ← i11 % i12
            let i13 ← lift (core.num.U64.wrapping_mul a0 b11)
            let i14 ← lift (core.num.U64.wrapping_add d1 i13)
            let i15 ← lift (core.num.U64.wrapping_mul a1 b0)
            let i16 ← lift (core.num.U64.wrapping_add i14 i15)
            let d12 ← i16 % i12
            let i17 ← lift (core.num.U64.wrapping_mul a2 b3)
            let i18 ← lift (core.num.U64.wrapping_add d5 i17)
            let i19 ← lift (core.num.U64.wrapping_mul a3 b21)
            let i20 ← lift (core.num.U64.wrapping_add i18 i19)
            let d52 ← i20 % i12
            let i21 ← lift (core.num.U64.wrapping_mul a3 b3)
            let i22 ← lift (core.num.U64.wrapping_add d6 i21)
            let d62 ← i22 % i12
            ok (d02, d12, d52, d62)
      let (d2', d3', d4') ← loop (fun s => koala_bear.KoalaBearExt4.dot_product_loop1.body s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) (0#u64, 0#u64, 0#u64, a_eq, b_eq)
      let i2 ← lift (core.num.U64.wrapping_mul koala_bear.W64 d4')
      let i3 ← lift (core.num.U64.wrapping_add d01 i2)
      let i4 ← koala_bear.lanes.P64
      let c0 ← i3 % i4
      let i5 ← lift (core.num.U64.wrapping_mul koala_bear.W64 d51)
      let i6 ← lift (core.num.U64.wrapping_add d11 i5)
      let c1 ← i6 % i4
      let i7 ← lift (core.num.U64.wrapping_mul koala_bear.W64 d61)
      let i8 ← lift (core.num.U64.wrapping_add d2' i7)
      let c2 ← i8 % i4
      let i9 ← lift (UScalar.cast .U32 c0)
      let i10 ← lift (UScalar.cast .U32 c1)
      let i11 ← lift (UScalar.cast .U32 c2)
      let i12 ← lift (UScalar.cast .U32 d3')
      ok (Array.make 4#usize [i9, i10, i11, i12])) =
    ok (Array.make 4#usize [
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add d01 (core.num.U64.wrapping_mul koala_bear.W64 d4)) (UScalar.cast .U64 koala_bear.P)),
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add d11 (core.num.U64.wrapping_mul koala_bear.W64 d51)) (UScalar.cast .U64 koala_bear.P)),
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add d2 (core.num.U64.wrapping_mul koala_bear.W64 d61)) (UScalar.cast .U64 koala_bear.P)),
      UScalar.cast .U32 d3]) := by
    rw [htail_cont]
    rw [hl1]; simp only [bind_ok, P64_ok, remP, lift]; rfl
  have hcoords : ∀ k < 4, (lb (Array.make 4#usize [
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add d01 (core.num.U64.wrapping_mul koala_bear.W64 d4)) (UScalar.cast .U64 koala_bear.P)),
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add d11 (core.num.U64.wrapping_mul koala_bear.W64 d51)) (UScalar.cast .U64 koala_bear.P)),
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add d2 (core.num.U64.wrapping_mul koala_bear.W64 d61)) (UScalar.cast .U64 koala_bear.P)),
      UScalar.cast .U32 d3]) k : FKB) =
      ∑ j ∈ Finset.range (min a.val.length b.val.length),
        extMulKB (fun m => (lb (a.val.getD j default) m : FKB)) (fun m => (lb (b.val.getD j default) m : FKB)) k := by
    intro k hk; interval_cases k
    · rw [lb0]
      apply u32_to_fieldKB (m := (d01.val + 3 * d4.val) % pKB)
      · natifyE; unwrapKB
      · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, vd01, vd4, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [extMulKB, t0, t4, A, B]
    · rw [lb1]
      apply u32_to_fieldKB (m := (d11.val + 3 * d51.val) % pKB)
      · natifyE; unwrapKB
      · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, vd11, vd51, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [extMulKB, t1, t5, A, B]
    · rw [lb2]
      apply u32_to_fieldKB (m := (d2.val + 3 * d61.val) % pKB)
      · natifyE; unwrapKB
      · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, vd2, vd61, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [extMulKB, t2, t6, A, B]
    · rw [lb3, cast32 (lt_trans hd3 (by decide)), vd3]
      refine Finset.sum_congr rfl fun j _ => by simp [extMulKB, t3, A, B]
  refine ⟨_, hrun, canon_makeKB _ _ _ _ (canon_ltKB _) (canon_ltKB _) (canon_ltKB _)
    (by rw [cast32 (lt_trans hd3 (by decide))]; exact hd3), hcoords, ?_⟩
  unfold absE
  rw [embed_congr hcoords]
  unfold embed
  simp only [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm := embed_mul (fun m => (lb (a.val.getD j default) m : FKB)) (fun m => (lb (b.val.getD j default) m : FKB))
  unfold embed at hm; rw [← hm]; unfold extMulKB; rfl

/-- Quartic norm of a `KoalaBearExt4` element in `FKB`. -/
def extNormKB (a : koala_bear.KoalaBearExt4) : FKB :=
  let x := fun k => (lb a k : FKB)
  (x 0 ^ 2 + 3 * x 2 ^ 2 - 3 * (2 * x 1 * x 3)) ^ 2 -
    3 * (2 * x 0 * x 2 - x 1 ^ 2 - 3 * x 3 ^ 2) ^ 2

/-- **`KoalaBearExt4::batch_inv`**: returns `true` iff `vals` is empty or `scratch.len ≥ vals.len`
and every entry of `vals` is nonzero; on `false` `vals` is unchanged; on `true` every output entry
is canonical and is the multiplicative inverse of the corresponding input entry in `EKB`. -/
theorem batch_inv_correct (vals scratch : Slice koala_bear.KoalaBearExt4)
    (hv : ∀ i < vals.val.length, CanonE (vals.val.getD i default)) :
    ∃ (okb : Bool) (vals' scratch' : Slice koala_bear.KoalaBearExt4),
      koala_bear.KoalaBearExt4.batch_inv vals scratch = .ok (okb, vals', scratch') ∧
      (okb = true ↔ vals.val.length = 0 ∨
        (vals.val.length ≤ scratch.val.length ∧ ∀ i < vals.val.length, ¬ ∀ k < 4, lb (vals.val.getD i default) k = 0)) ∧
      (okb = false → vals' = vals) ∧
      (okb = true → vals'.val.length = vals.val.length ∧
        ∀ i < vals.val.length, CanonE (vals'.val.getD i default) ∧
          absE (vals.val.getD i default) * absE (vals'.val.getD i default) = 1) := by
  have hp : pKB = 2130706433 := rfl
  let N := vals.val.length
  let n : Usize := Slice.len vals
  have hn : n.val = N := by simp [n, N]
  have hnorm_zero_iff : ∀ (a : koala_bear.KoalaBearExt4), CanonE a → (extNormKB a = 0 ↔ ∀ k < 4, lb a k = 0) := by
    intro a ha
    constructor
    · intro h0 k hk
      obtain ⟨z0, z1, z2, z3⟩ := (quartic_norm_eq_zero_iff _ _ _ _).mp h0
      interval_cases k
      · exact val_zeroKB (ha 0 (by omega)) z0
      · exact val_zeroKB (ha 1 (by omega)) z1
      · exact val_zeroKB (ha 2 (by omega)) z2
      · exact val_zeroKB (ha 3 (by omega)) z3
    · intro hz
      unfold extNormKB; dsimp only
      rw [hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]; simp
  unfold koala_bear.KoalaBearExt4.batch_inv koala_bear.KoalaBearExt4.batch_inv_loop0 koala_bear.KoalaBearExt4.batch_inv_loop1
  by_cases h0 : N = 0
  · have hn0 : n = 0#usize := UScalar.eq_of_val_eq (by rw [hn, h0]; rfl)
    simp only [show Slice.len vals = 0#usize from hn0, ↓reduceIte]
    exact ⟨true, vals, scratch, rfl, ⟨fun _ => Or.inl h0, fun _ => rfl⟩, (fun h => by cases h), fun _ => ⟨rfl, fun i hi => by omega⟩⟩
  · have hn0 : ¬ (Slice.len vals = 0#usize) := fun h => h0 (by have := congrArg UScalar.val h; simp only [Slice.len_val, Slice.length] at this; exact this)
    simp only [hn0, ↓reduceIte]
    by_cases hsc : scratch.val.length < N
    · have hsc' : Slice.len scratch < Slice.len vals := by
        change (Slice.len scratch).val < (Slice.len vals).val
        simp only [Slice.len_val, Slice.length]; exact hsc
      simp only [hsc', ↓reduceIte]
      refine ⟨false, vals, scratch, rfl, ?_, fun _ => rfl, fun h => by cases h⟩
      constructor
      · intro h; cases h
      · rintro (he | ⟨hle, _⟩) <;> omega
    · have hsc' : ¬ (Slice.len scratch < Slice.len vals) := by
        intro h; change (Slice.len scratch).val < (Slice.len vals).val at h
        simp only [Slice.len_val, Slice.length] at h; omega
      simp only [hsc', ↓reduceIte]
      obtain ⟨sc1, bk, hmut, hsc1_val⟩ := slice_index_mut_take_ok scratch (Slice.len vals) (by simp only [Slice.len_val, Slice.length]; omega)
      have hsc1_len : sc1.val.length = N := by rw [hsc1_val, List.length_take]; simp only [Slice.len_val, Slice.length]; omega
      simp only [hmut, bind_ok]
      let n0F : koala_bear.KoalaBearExt4 → FKB := fun a =>
        (lb a 0 : FKB) ^ 2 + 3 * (lb a 2 : FKB) ^ 2 - 3 * (2 * (lb a 1 : FKB) * (lb a 3 : FKB))
      let n1F : koala_bear.KoalaBearExt4 → FKB := fun a =>
        2 * (lb a 0 : FKB) * (lb a 2 : FKB) - (lb a 1 : FKB) ^ 2 - 3 * (lb a 3 : FKB) ^ 2
      let I0 : ℕ → (Slice koala_bear.KoalaBearExt4 × U64 × Usize) → Prop := fun q s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ q = N - i.val ∧ sc.val.length = N ∧ acc.val < pKB ∧
        (acc.val : FKB) = ∏ m ∈ Finset.range i.val, extNormKB (vals.val.getD m default) ∧
        ∀ m < i.val, CanonE (sc.val.getD m default) ∧
          (lb (sc.val.getD m default) 0 : FKB) = n0F (vals.val.getD m default) ∧
          (lb (sc.val.getD m default) 1 : FKB) = n1F (vals.val.getD m default) ∧
          (lb (sc.val.getD m default) 2 : FKB) = ∏ t ∈ Finset.range m, extNormKB (vals.val.getD t default) ∧
          (lb (sc.val.getD m default) 3 : FKB) = extNormKB (vals.val.getD m default)
      let P0 : (Slice koala_bear.KoalaBearExt4 × U64) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ acc.val < pKB ∧
        (acc.val : FKB) = ∏ m ∈ Finset.range N, extNormKB (vals.val.getD m default) ∧
        ∀ m < N, CanonE (sc.val.getD m default) ∧
          (lb (sc.val.getD m default) 0 : FKB) = n0F (vals.val.getD m default) ∧
          (lb (sc.val.getD m default) 1 : FKB) = n1F (vals.val.getD m default) ∧
          (lb (sc.val.getD m default) 2 : FKB) = ∏ t ∈ Finset.range m, extNormKB (vals.val.getD t default) ∧
          (lb (sc.val.getD m default) 3 : FKB) = extNormKB (vals.val.getD m default)
      have hloop0 : ∃ y, loop (fun s => koala_bear.KoalaBearExt4.batch_inv_loop0.body vals n s.1 s.2.1 s.2.2) (sc1, 1#u64, 0#usize) = .ok y ∧ P0 y := by
        refine loop_spec _ I0 P0 ?_ ?_ N (sc1, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, hsc1_len, by decide, by simp, fun m hm => by change m < 0 at hm; omega⟩
        · rintro q ⟨sc, acc, i⟩ ⟨hle, hq, hsl, hacc, vacc, hpref⟩
          have hi : i < n := by change i.val < n.val; rw [hn]; omega
          have hiN : i.val < N := by omega
          set a := vals.val.getD i.val default
          have ha : CanonE a := hv i.val hiN
          have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
          set wa2 : U64 := umod (core.num.U64.wrapping_mul koala_bear.W64 (UScalar.cast .U64 (a.val.getD 2 default))) (UScalar.cast .U64 koala_bear.P)
          set wa3 : U64 := umod (core.num.U64.wrapping_mul koala_bear.W64 (UScalar.cast .U64 (a.val.getD 3 default))) (UScalar.cast .U64 koala_bear.P)
          set na1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (a.val.getD 1 default))
          set na3 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (a.val.getD 3 default))
          have hwa2 : wa2.val = 3 * lb a 2 % pKB := by simp only [wa2]; natifyE; unwrapKB
          have hwa3 : wa3.val = 3 * lb a 3 % pKB := by simp only [wa3]; natifyE; unwrapKB
          have Bwa2 : wa2.val < pKB := by rw [hwa2]; exact Nat.mod_lt _ pKB_pos
          have Bwa3 : wa3.val < pKB := by rw [hwa3]; exact Nat.mod_lt _ pKB_pos
          have hna1 : na1.val = pKB - lb a 1 := by simp only [na1]; natifyE; omgKB
          have hna3 : na3.val = pKB - lb a 3 := by simp only [na3]; natifyE; omgKB
          have h2na1 : (U64.wrapping_shl na1 1#u32).val = 2 * (pKB - lb a 1) := by rw [dbl64 (by omega), hna1]
          have h2a0 : (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32).val = 2 * lb a 0 := by
            rw [dbl64 (by rw [cast64, getD_lb]; omega), cast64, getD_lb]
          have := pbKB A0 A0; have := pbKB A2 Bwa2; have := pbKB A0 A2; have := pbKB A1 A1
          have h_2na1_wa3 : 2 * (pKB - lb a 1) * wa3.val ≤ 2 * pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
          have h_2a0_a2 : 2 * lb a 0 * lb a 2 ≤ 2 * (pKB - 1) * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
          have h_na1_a1 : (pKB - lb a 1) * lb a 1 ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
          have h_na3_wa3 : (pKB - lb a 3) * wa3.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
          set n0 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) (UScalar.cast .U64 (a.val.getD 0 default)))
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wa2))
            (core.num.U64.wrapping_mul (U64.wrapping_shl na1 1#u32) wa3)) (UScalar.cast .U64 koala_bear.P)
          set n1 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
            (core.num.U64.wrapping_mul (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32) (UScalar.cast .U64 (a.val.getD 2 default)))
            (core.num.U64.wrapping_mul na1 (UScalar.cast .U64 (a.val.getD 1 default))))
            (core.num.U64.wrapping_mul na3 wa3)) (UScalar.cast .U64 koala_bear.P)
          have hn0_eq : n0.val = (lb a 0 * lb a 0 + lb a 2 * wa2.val + 2 * (pKB - lb a 1) * wa3.val) % pKB := by
            simp only [n0]; natifyE; rw [h2na1]; unwrapKB
          have hn1_eq : n1.val = (2 * lb a 0 * lb a 2 + (pKB - lb a 1) * lb a 1 + (pKB - lb a 3) * wa3.val) % pKB := by
            simp only [n1]; natifyE; rw [h2a0, hna1, hna3]; unwrapKB
          have Bn0 : n0.val < pKB := by rw [hn0_eq]; exact Nat.mod_lt _ pKB_pos
          have Bn1 : n1.val < pKB := by rw [hn1_eq]; exact Nat.mod_lt _ pKB_pos
          have hprod_nn1 : (pKB - n1.val) * n1.val ≤ pKB * pKB / 4 := by
            have hq : 4 * ((pKB - n1.val) * n1.val) ≤ pKB * pKB := by
              by_cases h2 : 2 * n1.val ≤ pKB
              · have heq : 4 * ((pKB - n1.val) * n1.val) + (pKB - 2 * n1.val) * (pKB - 2 * n1.val) = pKB * pKB := by zify [Bn1.le, h2]; ring
                omega
              · have h2' : pKB ≤ 2 * n1.val := by omega
                have heq : 4 * ((pKB - n1.val) * n1.val) + (2 * n1.val - pKB) * (2 * n1.val - pKB) = pKB * pKB := by zify [Bn1.le, h2']; ring
                omega
            omega
          have := pbKB Bn0 Bn0
          set nm : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n0 n0)
            (core.num.U64.wrapping_mul koala_bear.W64 (core.num.U64.wrapping_mul (core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) n1) n1)))
            (UScalar.cast .U64 koala_bear.P)
          have hnm : nm.val = (n0.val * n0.val + 3 * ((pKB - n1.val) * n1.val)) % pKB := by
            simp only [nm]; natifyE
            rw [show (2130706433 + (2 ^ 64 - n1.val)) % 2 ^ 64 = pKB - n1.val by omgKB]
            unwrapKB
          have Bnm : nm.val < pKB := by rw [hnm]; exact Nat.mod_lt _ pKB_pos
          have := pbKB hacc Bnm
          set entry : koala_bear.KoalaBearExt4 := Array.make 4#usize [UScalar.cast .U32 n0, UScalar.cast .U32 n1, UScalar.cast .U32 acc, UScalar.cast .U32 nm]
          obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i entry (by omega)
          have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
            have hnb := n.hBounds; rw [hn] at hnb
            exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
          have Fwa2 : (wa2.val : FKB) = 3 * (lb a 2 : FKB) := by rw [hwa2]; tofieldKB
          have Fwa3 : (wa3.val : FKB) = 3 * (lb a 3 : FKB) := by rw [hwa3]; tofieldKB
          have Fna1 : ((pKB - lb a 1 : ℕ) : FKB) = -(lb a 1 : FKB) := by rw [Nat.cast_sub A1.le, ZMod.natCast_self]; ring
          have Fna3 : ((pKB - lb a 3 : ℕ) : FKB) = -(lb a 3 : FKB) := by rw [Nat.cast_sub A3.le, ZMod.natCast_self]; ring
          have Fn0 : (n0.val : FKB) = n0F a := by
            rw [hn0_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul, Nat.cast_ofNat, Fwa2, Fwa3, Fna1]; simp only [n0F]; ring
          have Fn1 : (n1.val : FKB) = n1F a := by
            rw [hn1_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul, Nat.cast_ofNat, Fwa3, Fna1, Fna3]; simp only [n1F]; ring
          have Fnn1 : ((pKB - n1.val : ℕ) : FKB) = -(n1.val : FKB) := by rw [Nat.cast_sub Bn1.le, ZMod.natCast_self]; ring
          have Fnm : (nm.val : FKB) = extNormKB a := by
            rw [hnm, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Fnn1, Fn0, Fn1]
            simp only [extNormKB, n0F, n1F]; ring
          unfold koala_bear.KoalaBearExt4.batch_inv_loop0.body
          simp only [hi, ↓reduceIte, slice_idx_ok vals i hiN, ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
          dsimp only [entry, n0, n1, nm, wa2, wa3, na1, na3, a] at hupd
          rw [hupd]; simp only [bind_ok]
          refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hsc', List.length_set]; exact hsl,
            by natifyE; omgKB, ?_, ?_⟩
          · have e : (umod (core.num.U64.wrapping_mul acc nm) (UScalar.cast .U64 koala_bear.P)).val = acc.val * nm.val % pKB := by
              natifyE; unwrapKB
            rw [e, ZMod.natCast_mod, Nat.cast_mul, vacc, Fnm, his, Finset.prod_range_succ]
          · intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              refine ⟨canon_makeKB _ _ _ _
                (by rw [cast32 (lt_trans Bn0 (by decide))]; exact Bn0)
                (by rw [cast32 (lt_trans Bn1 (by decide))]; exact Bn1)
                (by rw [cast32 (lt_trans hacc (by decide))]; exact hacc)
                (by rw [cast32 (lt_trans Bnm (by decide))]; exact Bnm),
                by rw [lb0, cast32 (lt_trans Bn0 (by decide))]; exact Fn0,
                by rw [lb1, cast32 (lt_trans Bn1 (by decide))]; exact Fn1,
                by rw [lb2, cast32 (lt_trans hacc (by decide))]; exact vacc,
                by rw [lb3, cast32 (lt_trans Bnm (by decide))]; exact Fnm⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]
              exact hpref m (by omega)
        · rintro ⟨sc, acc, i⟩ ⟨hle, hq, hsl, hacc, vacc, hpref⟩
          have hni : ¬ i < n := by change ¬ i.val < n.val; rw [hn]; omega
          have heq : i.val = N := by omega
          unfold koala_bear.KoalaBearExt4.batch_inv_loop0.body
          simp only [hni, ↓reduceIte]
          exact ⟨(sc, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩
      obtain ⟨⟨sc2, acc⟩, hl0, hsc2_len, hacc, vacc, hpref⟩ := hloop0
      change ∃ okb vals' scratch', (do
        let (scratch2, acc) ← loop (fun s => koala_bear.KoalaBearExt4.batch_inv_loop0.body vals n s.1 s.2.1 s.2.2) (sc1, 1#u64, 0#usize)
        let i1 ← lift (UScalar.cast .U32 acc)
        let o ← koala_bear.KoalaBear.try_inv i1
        match o with
        | none => ok (false, vals, bk scratch2)
        | some v =>
          let inv_acc ← lift (UScalar.cast .U64 v)
          let vals1 ← loop (fun s => koala_bear.KoalaBearExt4.batch_inv_loop1.body scratch2 s.1 s.2.1 s.2.2) (vals, inv_acc, n)
          ok (true, vals1, bk scratch2)) = ok (okb, vals', scratch') ∧ _
      rw [hl0]; simp only [bind_ok, lift]
      set acc32 : koala_bear.KoalaBear := UScalar.cast .U32 acc
      change ∃ okb vals' scratch', (do
        let o ← koala_bear.KoalaBear.try_inv acc32
        match o with
        | none => ok (false, vals, bk sc2)
        | some v =>
          let vals1 ← loop (fun s => koala_bear.KoalaBearExt4.batch_inv_loop1.body sc2 s.1 s.2.1 s.2.2) (vals, UScalar.cast .U64 v, n)
          ok (true, vals1, bk sc2)) = ok (okb, vals', scratch') ∧ _
      have hacc32 : acc32.val = acc.val := cast32 (lt_trans hacc (by decide))
      have Bacc32 : acc32.val < pKB := by rw [hacc32]; exact hacc
      have hzero_iff : acc32.val = 0 ↔ ∃ i < N, ∀ k < 4, lb (vals.val.getD i default) k = 0 := by
        constructor
        · intro hz
          have hF : (∏ m ∈ Finset.range N, extNormKB (vals.val.getD m default)) = 0 := by
            rw [← vacc, ← hacc32, hz, Nat.cast_zero]
          obtain ⟨k, hk, hkf⟩ := prod_eq_zero_iffKB.mp hF
          exact ⟨k, hk, (hnorm_zero_iff _ (hv k hk)).mp hkf⟩
        · rintro ⟨k, hk, hkz⟩
          have hF : (acc32.val : FKB) = 0 := by
            rw [hacc32, vacc]
            exact prod_eq_zero_iffKB.mpr ⟨k, hk, (hnorm_zero_iff _ (hv k hk)).mpr hkz⟩
          exact val_zeroKB Bacc32 hF
      by_cases haz : acc32.val = 0
      · rw [(KoalaBear.try_inv_correct acc32 Bacc32).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        refine ⟨false, vals, bk sc2, rfl, ?_, fun _ => rfl, fun h => by cases h⟩
        constructor
        · intro h; cases h
        · rintro (he | ⟨_, hall⟩)
          · exact absurd he h0
          · exact absurd hkz (hall k hk)
      · obtain ⟨v, ev, bv, vv, -⟩ := (KoalaBear.try_inv_correct acc32 Bacc32).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, ¬ ∀ k < 4, lb (vals.val.getD i default) k = 0 := by
          intro i hi hiz; exact haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice koala_bear.KoalaBearExt4 × U64 × Usize) → Prop := fun q s =>
          let (vs, inv_acc, j) := s
          j.val = q ∧ j.val ≤ N ∧ vs.val.length = N ∧ inv_acc.val < pKB ∧
          (inv_acc.val : FKB) * (∏ m ∈ Finset.range j.val, extNormKB (vals.val.getD m default)) = 1 ∧
          (∀ m < j.val, vs.val.getD m default = vals.val.getD m default) ∧
          (∀ m, j.val ≤ m → m < N → CanonE (vs.val.getD m default) ∧
            absE (vals.val.getD m default) * absE (vs.val.getD m default) = 1)
        let P1 : Slice koala_bear.KoalaBearExt4 → Prop := fun vs =>
          vs.val.length = N ∧ ∀ m < N, CanonE (vs.val.getD m default) ∧
            absE (vals.val.getD m default) * absE (vs.val.getD m default) = 1
        have hloop1 : ∃ vs, loop (fun s => koala_bear.KoalaBearExt4.batch_inv_loop1.body sc2 s.1 s.2.1 s.2.2)
            (vals, UScalar.cast .U64 v, n) = .ok vs ∧ P1 vs := by
          refine loop_spec _ I1 P1 ?_ ?_ N (vals, UScalar.cast .U64 v, n)
            ⟨hn, le_of_eq hn, rfl, by rw [cast64]; exact bv, by rw [cast64, hn, ← vacc, ← hacc32, mul_comm]; exact vv,
              fun _ _ => rfl, fun m hm hlt => by omega⟩
          · rintro q ⟨vs, inv_acc, j⟩ ⟨hj, hle, hvsl, hinv, vinv, hlo, hhi⟩
            have hpos : j > 0#usize := by change 0 < j.val; omega
            have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = q := by
              rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = q; omega
            have hqN : q < N := by omega
            set scq := sc2.val.getD q default
            obtain ⟨hscq, Fn0q, Fn1q, Fprefq, Fnmq⟩ := hpref q hqN
            have hscq' : CanonE scq := hscq
            have Bn0q := hscq' 0 (by omega); have Bn1q := hscq' 1 (by omega)
            have Bprefq := hscq' 2 (by omega); have Bnmq := hscq' 3 (by omega)
            have hcur_eq : vs.val.getD q default = vals.val.getD q default := hlo q (by omega)
            set a := vs.val.getD q default
            have ha : CanonE a := by rw [show a = vals.val.getD q default from hcur_eq]; exact hv q hqN
            have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
            have := pbKB Bprefq hinv; have := pbKB hinv Bnmq
            set inv : U64 := umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (scq.val.getD 2 default)) inv_acc) (UScalar.cast .U64 koala_bear.P)
            set inv_acc1 : U64 := umod (core.num.U64.wrapping_mul inv_acc (UScalar.cast .U64 (scq.val.getD 3 default))) (UScalar.cast .U64 koala_bear.P)
            have hinv_eq : inv.val = lb scq 2 * inv_acc.val % pKB := by simp only [inv]; natifyE; unwrapKB
            have Binv : inv.val < pKB := by rw [hinv_eq]; exact Nat.mod_lt _ pKB_pos
            have hinv1_eq : inv_acc1.val = inv_acc.val * lb scq 3 % pKB := by simp only [inv_acc1]; natifyE; unwrapKB
            have Binv1 : inv_acc1.val < pKB := by rw [hinv1_eq]; exact Nat.mod_lt _ pKB_pos
            have := pbKB Bn0q Binv
            have h_nn1_inv : (pKB - lb scq 1) * inv.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
            set d0 : U64 := umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (scq.val.getD 0 default)) inv) (UScalar.cast .U64 koala_bear.P)
            set nn1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (scq.val.getD 1 default))
            have hnn1 : nn1.val = pKB - lb scq 1 := by simp only [nn1]; natifyE; omgKB
            set d1 : U64 := umod (core.num.U64.wrapping_mul nn1 inv) (UScalar.cast .U64 koala_bear.P)
            have hd0 : d0.val = lb scq 0 * inv.val % pKB := by simp only [d0]; natifyE; unwrapKB
            have hd1 : d1.val = (pKB - lb scq 1) * inv.val % pKB := by simp only [d1]; natifyE; rw [hnn1]; unwrapKB
            have Bd0 : d0.val < pKB := by rw [hd0]; exact Nat.mod_lt _ pKB_pos
            have Bd1 : d1.val < pKB := by rw [hd1]; exact Nat.mod_lt _ pKB_pos
            set wd1 : U64 := core.num.U64.wrapping_mul koala_bear.W64 d1
            have hwd1 : wd1.val = 3 * d1.val := by simp only [wd1]; natifyE; omgKB
            set na1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (a.val.getD 1 default))
            set na3 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (a.val.getD 3 default))
            have hna1 : na1.val = pKB - lb a 1 := by simp only [na1]; natifyE; omgKB
            have hna3 : na3.val = pKB - lb a 3 := by simp only [na3]; natifyE; omgKB
            have := pbKB A0 Bd0; have := pbKB A0 Bd1; have := pbKB A2 Bd0
            have h_a2_wd1 : lb a 2 * (3 * d1.val) ≤ 3 * ((pKB - 1) * (pKB - 1)) := by
              have := pbKB A2 Bd1; rw [show lb a 2 * (3 * d1.val) = 3 * (lb a 2 * d1.val) by ring]; exact Nat.mul_le_mul_left 3 this
            have h_na1_d0 : (pKB - lb a 1) * d0.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
            have h_na3_wd1 : (pKB - lb a 3) * (3 * d1.val) ≤ 3 * (pKB * (pKB - 1)) := by
              have h1 : (pKB - lb a 3) * d1.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
              rw [show (pKB - lb a 3) * (3 * d1.val) = 3 * ((pKB - lb a 3) * d1.val) by ring]; exact Nat.mul_le_mul_left 3 h1
            have h_na1_d1 : (pKB - lb a 1) * d1.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
            have h_na3_d0 : (pKB - lb a 3) * d0.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
            set out_q : koala_bear.KoalaBearExt4 := Array.make 4#usize [
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d0) (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wd1)) (UScalar.cast .U64 koala_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d0) (core.num.U64.wrapping_mul na3 wd1)) (UScalar.cast .U64 koala_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d1) (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) d0)) (UScalar.cast .U64 koala_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d1) (core.num.U64.wrapping_mul na3 d0)) (UScalar.cast .U64 koala_bear.P))]
            obtain ⟨vs', hupd, hvs'⟩ := slice_update_ok vs (core.num.Usize.wrapping_sub j 1#usize) out_q (by rw [hj1]; omega)
            unfold koala_bear.KoalaBearExt4.batch_inv_loop1.body
            simp only [hpos, ↓reduceIte, lift, bind_ok,
              slice_idx_k sc2 _ q hj1 (by omega), slice_idx_k vs _ q hj1 (by omega),
              ix0, ix1, ix2, ix3, P64_ok, remP]
            dsimp only [out_q, d0, d1, nn1, wd1, inv, na1, na3, scq, a] at hupd
            rw [hupd]; simp only [bind_ok]
            have hprod_step : (∏ m ∈ Finset.range (q + 1), extNormKB (vals.val.getD m default)) =
                (∏ m ∈ Finset.range q, extNormKB (vals.val.getD m default)) * extNormKB (vals.val.getD q default) :=
              Finset.prod_range_succ _ q
            rw [hj, hprod_step] at vinv
            have Finv_norm : (inv.val : FKB) * extNormKB (vals.val.getD q default) = 1 := by
              rw [hinv_eq, ZMod.natCast_mod, Nat.cast_mul, Fprefq]; linear_combination vinv
            have Fna1 : ((pKB - lb a 1 : ℕ) : FKB) = -(lb a 1 : FKB) := by rw [Nat.cast_sub A1.le, ZMod.natCast_self]; ring
            have Fna3 : ((pKB - lb a 3 : ℕ) : FKB) = -(lb a 3 : FKB) := by rw [Nat.cast_sub A3.le, ZMod.natCast_self]; ring
            have Fnn1q : ((pKB - lb scq 1 : ℕ) : FKB) = -(lb scq 1 : FKB) := by rw [Nat.cast_sub Bn1q.le, ZMod.natCast_self]; ring
            have Fd0 : (d0.val : FKB) = n0F a * inv.val := by rw [hd0, ZMod.natCast_mod, Nat.cast_mul, Fn0q, hcur_eq]
            have Fd1 : (d1.val : FKB) = -(n1F a) * inv.val := by rw [hd1, ZMod.natCast_mod, Nat.cast_mul, Fnn1q, Fn1q, hcur_eq]
            have Fc0 : (lb out_q 0 : FKB) = (lb a 0 : FKB) * d0.val + 3 * (lb a 2 : FKB) * d1.val := by
              simp only [out_q, lb0]
              apply u32_to_fieldKB (m := (lb a 0 * d0.val + lb a 2 * (3 * d1.val)) % pKB)
              · natifyE; rw [hwd1]; unwrapKB
              · tofieldKB
            have Fc1 : (lb out_q 1 : FKB) = -((lb a 1 : FKB) * d0.val + 3 * (lb a 3 : FKB) * d1.val) := by
              simp only [out_q, lb1]
              apply u32_to_fieldKB (m := ((pKB - lb a 1) * d0.val + (pKB - lb a 3) * (3 * d1.val)) % pKB)
              · natifyE; rw [hna1, hna3, hwd1]; unwrapKB
              · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Fna1, Fna3]; ring
            have Fc2 : (lb out_q 2 : FKB) = (lb a 0 : FKB) * d1.val + (lb a 2 : FKB) * d0.val := by
              simp only [out_q, lb2]
              apply u32_to_fieldKB (m := (lb a 0 * d1.val + lb a 2 * d0.val) % pKB)
              · natifyE; unwrapKB
              · tofieldKB
            have Fc3 : (lb out_q 3 : FKB) = -((lb a 1 : FKB) * d1.val + (lb a 3 : FKB) * d0.val) := by
              simp only [out_q, lb3]
              apply u32_to_fieldKB (m := ((pKB - lb a 1) * d1.val + (pKB - lb a 3) * d0.val) % pKB)
              · natifyE; rw [hna1, hna3]; unwrapKB
              · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Fna1, Fna3]; ring
            refine ⟨_, rfl, hj1, by omega, by rw [hvs', List.length_set]; exact hvsl, Binv1, ?_, ?_, ?_⟩
            · rw [hj1, hinv1_eq, ZMod.natCast_mod, Nat.cast_mul, Fnmq]; linear_combination vinv
            · intro m hm; rw [hj1] at hm; rw [hvs', hj1]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show q ≠ m by omega)]
              exact hlo m (by omega)
            · intro m hm hlt; rw [hj1] at hm; rw [hvs', hj1]
              by_cases hmq : m = q
              · subst hmq
                rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                refine ⟨canon_makeKB _ _ _ _ (canon_ltKB _) (canon_ltKB _) (canon_ltKB _) (canon_ltKB _), ?_⟩
                rw [show vals.val.getD m default = a from hcur_eq.symm]
                have h0' : (lb a 0 : FKB) * lb out_q 0 + 3 * (lb a 1 * lb out_q 3 + lb a 2 * lb out_q 2 + lb a 3 * lb out_q 1) = 1 := by
                  rw [Fc0, Fc1, Fc2, Fc3, Fd0, Fd1]
                  simp only [n0F, n1F, extNormKB, show vals.val.getD m default = a from hcur_eq.symm] at Finv_norm ⊢
                  linear_combination Finv_norm
                have h1' : (lb a 0 : FKB) * lb out_q 1 + lb a 1 * lb out_q 0 + 3 * (lb a 2 * lb out_q 3 + lb a 3 * lb out_q 2) = 0 := by
                  rw [Fc0, Fc1, Fc2, Fc3, Fd0, Fd1]; ring
                have h2' : (lb a 0 : FKB) * lb out_q 2 + lb a 1 * lb out_q 1 + lb a 2 * lb out_q 0 + 3 * (lb a 3 * lb out_q 3) = 0 := by
                  rw [Fc0, Fc1, Fc2, Fc3, Fd0, Fd1]; simp only [n0F, n1F]; ring
                have h3' : (lb a 0 : FKB) * lb out_q 3 + lb a 1 * lb out_q 2 + lb a 2 * lb out_q 1 + lb a 3 * lb out_q 0 = 0 := by
                  rw [Fc0, Fc1, Fc2, Fc3, Fd0, Fd1]; ring
                unfold absE; rw [← embed_mul]
                have htriv : embed (fun k =>
                    let x := fun j => (lb a j : FKB)
                    let y := fun j => (lb out_q j : FKB)
                    if k = 0 then x 0 * y 0 + 3 * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1)
                    else if k = 1 then x 0 * y 1 + x 1 * y 0 + 3 * (x 2 * y 3 + x 3 * y 2)
                    else if k = 2 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + 3 * (x 3 * y 3)
                    else x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0) =
                    embed (fun k => if k = 0 then 1 else 0) := by
                  apply embed_congr; intro k hk; interval_cases k
                  · simpa using h0'
                  · simpa using h1'
                  · simpa using h2'
                  · simpa using h3'
                rw [htriv]; unfold embed; simp
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmq)]
                exact hhi m (by omega) hlt
          · rintro ⟨vs, inv_acc, j⟩ ⟨hj, _, hvsl, _, _, _, hhi⟩
            have hnpos : ¬ j > 0#usize := by change ¬ 0 < j.val; omega
            unfold koala_bear.KoalaBearExt4.batch_inv_loop1.body
            simp only [hnpos, ↓reduceIte]
            exact ⟨vs, rfl, hvsl, fun m hm => hhi m (by omega) hm⟩
        obtain ⟨vals1, hl1, hv1_len, hv1_inv⟩ := hloop1
        dsimp only; rw [hl1, bind_ok]
        exact ⟨true, vals1, bk sc2, rfl, ⟨fun _ => Or.inr ⟨by omega, hall_nz⟩, fun _ => rfl⟩,
          (fun h => by cases h), fun _ => ⟨hv1_len, hv1_inv⟩⟩

/-- Horner evaluation of an extension-field polynomial `coeffs[0] + x * (coeffs[1] + ...)` in `EKB`. -/
noncomputable def extHornerKB : List koala_bear.KoalaBearExt4 → EKB → EKB
  | [], _ => 0
  | c :: cs, x => extHornerKB cs x * x + absE c

/-- Coordinate-level Horner evaluation in `FKB^4`. -/
def extHornerCoordsKB (coeffs : List koala_bear.KoalaBearExt4) (x : ℕ → FKB) : ℕ → FKB
  | k => match coeffs with
    | [] => 0
    | c :: cs => extMulKB (extHornerCoordsKB cs x) x k + (lb c k : FKB)

theorem embed_extHornerCoordsKB (coeffs : List koala_bear.KoalaBearExt4) (x : koala_bear.KoalaBearExt4) :
    embed (extHornerCoordsKB coeffs (fun m => (lb x m : FKB))) = extHornerKB coeffs (absE x) := by
  induction coeffs with
  | nil => unfold embed extHornerKB; simp [extHornerCoordsKB]
  | cons c cs ih =>
    unfold extHornerKB
    rw [← ih]
    have hstep : extHornerCoordsKB (c :: cs) (fun m => (lb x m : FKB)) =
        fun k => extMulKB (extHornerCoordsKB cs (fun m => (lb x m : FKB))) (fun m => (lb x m : FKB)) k + (lb c k : FKB) := rfl
    rw [hstep, embed_add]
    congr 1
    unfold absE extMulKB
    exact embed_mul (extHornerCoordsKB cs (fun m => (lb x m : FKB))) (fun m => (lb x m : FKB))

/-- **`KoalaBearExt4::eval_poly`**: evaluates `∑_{j < n} coeffs[j] * x^j` in `EKB` via Horner's
method, returning a canonical extension element without panicking or overflowing. -/
theorem eval_poly_correct (coeffs : Slice koala_bear.KoalaBearExt4) (x : koala_bear.KoalaBearExt4)
    (hc : ∀ i < coeffs.val.length, CanonE (coeffs.val.getD i default)) (hx : CanonE x) :
    ∃ r, koala_bear.KoalaBearExt4.eval_poly coeffs x = .ok r ∧ CanonE r ∧
      (∀ k < 4, (lb r k : FKB) = extHornerCoordsKB coeffs.val (fun m => (lb x m : FKB)) k) ∧
      absE r = extHornerKB coeffs.val (absE x) := by
  have hp : pKB = 2130706433 := rfl
  have B0 := hx 0 (by omega); have B1 := hx 1 (by omega); have B2 := hx 2 (by omega); have B3 := hx 3 (by omega)
  let xf : ℕ → FKB := fun m => (lb x m : FKB)
  unfold koala_bear.KoalaBearExt4.eval_poly koala_bear.KoalaBearExt4.eval_poly_loop
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  set b0 : U64 := UScalar.cast .U64 (x.val.getD 0 default)
  set b1 : U64 := UScalar.cast .U64 (x.val.getD 1 default)
  set b2 : U64 := UScalar.cast .U64 (x.val.getD 2 default)
  set b3 : U64 := UScalar.cast .U64 (x.val.getD 3 default)
  set wb1 : U64 := umod (core.num.U64.wrapping_mul koala_bear.W64 b1) (UScalar.cast .U64 koala_bear.P)
  set wb2 : U64 := umod (core.num.U64.wrapping_mul koala_bear.W64 b2) (UScalar.cast .U64 koala_bear.P)
  set wb3 : U64 := umod (core.num.U64.wrapping_mul koala_bear.W64 b3) (UScalar.cast .U64 koala_bear.P)
  have hb0 : b0.val = lb x 0 := cast64 _
  have hb1 : b1.val = lb x 1 := cast64 _
  have hb2 : b2.val = lb x 2 := cast64 _
  have hb3 : b3.val = lb x 3 := cast64 _
  have Bb0 : b0.val < pKB := by rw [hb0]; exact B0
  have Bb1 : b1.val < pKB := by rw [hb1]; exact B1
  have Bb2 : b2.val < pKB := by rw [hb2]; exact B2
  have Bb3 : b3.val < pKB := by rw [hb3]; exact B3
  have hwb1 : wb1.val = 3 * lb x 1 % pKB := by simp only [wb1, b1]; natifyE; unwrapKB
  have hwb2 : wb2.val = 3 * lb x 2 % pKB := by simp only [wb2, b2]; natifyE; unwrapKB
  have hwb3 : wb3.val = 3 * lb x 3 % pKB := by simp only [wb3, b3]; natifyE; unwrapKB
  have Bwb1 : wb1.val < pKB := by rw [hwb1]; exact Nat.mod_lt _ pKB_pos
  have Bwb2 : wb2.val < pKB := by rw [hwb2]; exact Nat.mod_lt _ pKB_pos
  have Bwb3 : wb3.val < pKB := by rw [hwb3]; exact Nat.mod_lt _ pKB_pos
  have Fwb1 : (wb1.val : FKB) = 3 * xf 1 := by rw [hwb1]; tofieldKB
  have Fwb2 : (wb2.val : FKB) = 3 * xf 2 := by rw [hwb2]; tofieldKB
  have Fwb3 : (wb3.val : FKB) = 3 * xf 3 := by rw [hwb3]; tofieldKB
  let I : ℕ → (U64 × U64 × U64 × U64 × Usize) → Prop := fun q s =>
    let (a0, a1, a2, a3, i) := s
    i.val = q ∧ q ≤ coeffs.val.length ∧ a0.val < pKB ∧ a1.val < pKB ∧ a2.val < pKB ∧ a3.val < pKB ∧
    (a0.val : FKB) = extHornerCoordsKB (coeffs.val.drop q) xf 0 ∧
    (a1.val : FKB) = extHornerCoordsKB (coeffs.val.drop q) xf 1 ∧
    (a2.val : FKB) = extHornerCoordsKB (coeffs.val.drop q) xf 2 ∧
    (a3.val : FKB) = extHornerCoordsKB (coeffs.val.drop q) xf 3
  let Q : (U64 × U64 × U64 × U64) → Prop := fun s =>
    let (a0, a1, a2, a3) := s
    a0.val < pKB ∧ a1.val < pKB ∧ a2.val < pKB ∧ a3.val < pKB ∧
    (a0.val : FKB) = extHornerCoordsKB coeffs.val xf 0 ∧
    (a1.val : FKB) = extHornerCoordsKB coeffs.val xf 1 ∧
    (a2.val : FKB) = extHornerCoordsKB coeffs.val xf 2 ∧
    (a3.val : FKB) = extHornerCoordsKB coeffs.val xf 3
  have hloop : ∃ y, loop (fun s => koala_bear.KoalaBearExt4.eval_poly_loop.body (UScalar.cast .U64 koala_bear.P) coeffs b0 b1 b2 b3 wb1 wb2 wb3 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
      (0#u64, 0#u64, 0#u64, 0#u64, Slice.len coeffs) = .ok y ∧ Q y := by
    refine loop_spec _ I Q ?_ ?_ coeffs.val.length (0#u64, 0#u64, 0#u64, 0#u64, Slice.len coeffs)
      ⟨by simp, le_refl _, by decide, by decide, by decide, by decide,
        by simp [extHornerCoordsKB], by simp [extHornerCoordsKB], by simp [extHornerCoordsKB], by simp [extHornerCoordsKB]⟩
    · rintro q ⟨a0, a1, a2, a3, i⟩ ⟨hi, hle, ha0, ha1, ha2, ha3, va0, va1, va2, va3⟩
      have hpos : i > 0#usize := by change 0 < i.val; omega
      have hi1 : (core.num.Usize.wrapping_sub i 1#usize).val = q := by
        rw [sub_usize_val (by change 1 ≤ i.val; omega)]; change i.val - 1 = q; omega
      have hqlt : q < coeffs.val.length := by omega
      set d := coeffs.val.getD q default
      have hd := hc q hqlt
      have D0 := hd 0 (by omega); have D1 := hd 1 (by omega); have D2 := hd 2 (by omega); have D3 := hd 3 (by omega)
      have := pbKB ha0 Bb0; have := pbKB ha1 Bwb3; have := pbKB ha2 Bwb2; have := pbKB ha3 Bwb1
      have := pbKB ha0 Bb1; have := pbKB ha1 Bb0; have := pbKB ha2 Bwb3; have := pbKB ha3 Bwb2
      have := pbKB ha0 Bb2; have := pbKB ha1 Bb1; have := pbKB ha2 Bb0; have := pbKB ha3 Bwb3
      have := pbKB ha0 Bb3; have := pbKB ha1 Bb2; have := pbKB ha2 Bb1; have := pbKB ha3 Bb0
      unfold koala_bear.KoalaBearExt4.eval_poly_loop.body
      simp only [hpos, ↓reduceIte, lift, bind_ok, slice_idx_k coeffs _ q hi1 hqlt, ix0, ix1, ix2, ix3, remP]
      have hdrop_cons : coeffs.val.drop q = d :: coeffs.val.drop (q + 1) := by
        rw [List.drop_eq_getElem_cons hqlt]
        congr 1; simp only [d, List.getD_eq_getElem _ _ hqlt]
      refine ⟨_, rfl, hi1, by omega, by natifyE; omgKB, by natifyE; omgKB, by natifyE; omgKB, by natifyE; omgKB, ?_, ?_, ?_, ?_⟩
      · rw [hdrop_cons, extHornerCoordsKB, extMulKB, ite_eq_left rfl, ← va0, ← va1, ← va2, ← va3]
        apply nat_to_fieldKB (m := (a0.val * b0.val + a1.val * wb3.val + a2.val * wb2.val + a3.val * wb1.val + lb d 0) % pKB)
        · dsimp only [d]; natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hb0, Fwb3, Fwb2, Fwb1]; simp only [xf]; ring
      · rw [hdrop_cons, extHornerCoordsKB, extMulKB, ite_eq_right (by decide), ite_eq_left rfl, ← va0, ← va1, ← va2, ← va3]
        apply nat_to_fieldKB (m := (a0.val * b1.val + a1.val * b0.val + a2.val * wb3.val + a3.val * wb2.val + lb d 1) % pKB)
        · dsimp only [d]; natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hb0, hb1, Fwb3, Fwb2]; simp only [xf]; ring
      · rw [hdrop_cons, extHornerCoordsKB, extMulKB, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ← va0, ← va1, ← va2, ← va3]
        apply nat_to_fieldKB (m := (a0.val * b2.val + a1.val * b1.val + a2.val * b0.val + a3.val * wb3.val + lb d 2) % pKB)
        · dsimp only [d]; natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hb0, hb1, hb2, Fwb3]; simp only [xf]; ring
      · rw [hdrop_cons, extHornerCoordsKB, extMulKB, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ← va0, ← va1, ← va2, ← va3]
        apply nat_to_fieldKB (m := (a0.val * b3.val + a1.val * b2.val + a2.val * b1.val + a3.val * b0.val + lb d 3) % pKB)
        · dsimp only [d]; natifyE; unwrapKB
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hb0, hb1, hb2, hb3]
    · rintro ⟨a0, a1, a2, a3, i⟩ ⟨hi, _, ha0, ha1, ha2, ha3, va0, va1, va2, va3⟩
      have hnpos : ¬ i > 0#usize := by change ¬ 0 < i.val; omega
      unfold koala_bear.KoalaBearExt4.eval_poly_loop.body
      simp only [hnpos, ↓reduceIte]
      exact ⟨(a0, a1, a2, a3), rfl, ha0, ha1, ha2, ha3, by simpa using va0, by simpa using va1, by simpa using va2, by simpa using va3⟩
  obtain ⟨⟨r0, r1, r2, r3⟩, hl, hr0, hr1, hr2, hr3, vr0, vr1, vr2, vr3⟩ := hloop
  rw [hl]; simp only [bind_ok]
  have hcan : CanonE (Array.make 4#usize [UScalar.cast .U32 r0, UScalar.cast .U32 r1, UScalar.cast .U32 r2, UScalar.cast .U32 r3]) :=
    canon_makeKB _ _ _ _ (by rw [cast32 (lt_trans hr0 (by decide))]; exact hr0)
      (by rw [cast32 (lt_trans hr1 (by decide))]; exact hr1)
      (by rw [cast32 (lt_trans hr2 (by decide))]; exact hr2)
      (by rw [cast32 (lt_trans hr3 (by decide))]; exact hr3)
  have hcoords : ∀ k < 4, (lb (Array.make 4#usize [UScalar.cast .U32 r0, UScalar.cast .U32 r1, UScalar.cast .U32 r2, UScalar.cast .U32 r3]) k : FKB) =
      extHornerCoordsKB coeffs.val (fun m => (lb x m : FKB)) k := by
    intro k hk; interval_cases k
    · rw [lb0, cast32 (lt_trans hr0 (by decide))]; exact vr0
    · rw [lb1, cast32 (lt_trans hr1 (by decide))]; exact vr1
    · rw [lb2, cast32 (lt_trans hr2 (by decide))]; exact vr2
    · rw [lb3, cast32 (lt_trans hr3 (by decide))]; exact vr3
  refine ⟨_, rfl, hcan, hcoords, ?_⟩
  unfold absE; rw [embed_congr hcoords]; exact embed_extHornerCoordsKB coeffs.val x

/-! ## Out-of-place batch inversion and `KoalaBearExt4Wide` -/

/-- **`KoalaBearExt4::batch_inv_into`**: writes inverses of `xs` into `out`, returning `true` iff
`out.len == xs.len` and every entry of `xs` is nonzero. -/
theorem batch_inv_into_correct (xs out : Slice koala_bear.KoalaBearExt4)
    (hv : ∀ i < xs.val.length, CanonE (xs.val.getD i default)) :
    ∃ (okb : Bool) (out' : Slice koala_bear.KoalaBearExt4),
      koala_bear.KoalaBearExt4.batch_inv_into xs out = .ok (okb, out') ∧
      out'.val.length = out.val.length ∧
      (okb = true ↔ out.val.length = xs.val.length ∧
        ∀ i < xs.val.length, ¬ ∀ k < 4, lb (xs.val.getD i default) k = 0) ∧
      (okb = true → ∀ i < xs.val.length, CanonE (out'.val.getD i default) ∧
        absE (xs.val.getD i default) * absE (out'.val.getD i default) = 1) := by
  have hp : pKB = 2130706433 := rfl
  let N := xs.val.length
  let n : Usize := Slice.len xs
  have hn : n.val = N := by simp [n, Slice.length, N]
  have hnorm_zero_iff : ∀ (a : koala_bear.KoalaBearExt4), CanonE a → (extNormKB a = 0 ↔ ∀ k < 4, lb a k = 0) := by
    intro a ha
    constructor
    · intro h0 k hk
      obtain ⟨z0, z1, z2, z3⟩ := (quartic_norm_eq_zero_iff _ _ _ _).mp h0
      interval_cases k
      · exact val_zeroKB (ha 0 (by omega)) z0
      · exact val_zeroKB (ha 1 (by omega)) z1
      · exact val_zeroKB (ha 2 (by omega)) z2
      · exact val_zeroKB (ha 3 (by omega)) z3
    · intro hz
      unfold extNormKB; dsimp only
      rw [hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]; simp
  unfold koala_bear.KoalaBearExt4.batch_inv_into koala_bear.KoalaBearExt4.batch_inv_into_loop0 koala_bear.KoalaBearExt4.batch_inv_into_loop1
  by_cases hlen : (Slice.len out != Slice.len xs) = true
  · have hneq : out.val.length ≠ N := by
      intro e; exact (bne_iff_ne.mp hlen) (UScalar.eq_of_val_eq (by simp [Slice.length, N, e]))
    simp only [hlen, ↓reduceIte]
    exact ⟨false, out, rfl, rfl, ⟨(fun h => by cases h), fun h => absurd h.1 hneq⟩, fun h => by cases h⟩
  · have hlen_eq : out.val.length = N := by
      have h : Slice.len out = Slice.len xs := by by_contra hc; exact hlen (bne_iff_ne.mpr hc)
      have hv' := congrArg UScalar.val h; simpa [Slice.length, N] using hv'
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : N = 0
    · have hn0 : Slice.len xs = 0#usize := UScalar.eq_of_val_eq (by simp [Slice.length, N, h0])
      simp only [hn0, ↓reduceIte]
      exact ⟨true, out, rfl, rfl, ⟨fun _ => ⟨hlen_eq, fun i hi => by omega⟩, fun _ => rfl⟩, fun _ i hi => by omega⟩
    · have hn0 : ¬ (Slice.len xs = 0#usize) := fun h => h0 (by have := congrArg UScalar.val h; simpa [Slice.length, N] using this)
      simp only [hn0, ↓reduceIte]
      let n0F : koala_bear.KoalaBearExt4 → FKB := fun a =>
        (lb a 0 : FKB) ^ 2 + 3 * (lb a 2 : FKB) ^ 2 - 3 * (2 * (lb a 1 : FKB) * (lb a 3 : FKB))
      let n1F : koala_bear.KoalaBearExt4 → FKB := fun a =>
        2 * (lb a 0 : FKB) * (lb a 2 : FKB) - (lb a 1 : FKB) ^ 2 - 3 * (lb a 3 : FKB) ^ 2
      let I0 : ℕ → (Slice koala_bear.KoalaBearExt4 × U64 × Usize) → Prop := fun q s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ q = N - i.val ∧ sc.val.length = N ∧ acc.val < pKB ∧
        (acc.val : FKB) = ∏ m ∈ Finset.range i.val, extNormKB (xs.val.getD m default) ∧
        ∀ m < i.val, CanonE (sc.val.getD m default) ∧
          (lb (sc.val.getD m default) 0 : FKB) = n0F (xs.val.getD m default) ∧
          (lb (sc.val.getD m default) 1 : FKB) = n1F (xs.val.getD m default) ∧
          (lb (sc.val.getD m default) 2 : FKB) = ∏ t ∈ Finset.range m, extNormKB (xs.val.getD t default) ∧
          (lb (sc.val.getD m default) 3 : FKB) = extNormKB (xs.val.getD m default)
      let P0 : (Slice koala_bear.KoalaBearExt4 × U64) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ acc.val < pKB ∧
        (acc.val : FKB) = ∏ m ∈ Finset.range N, extNormKB (xs.val.getD m default) ∧
        ∀ m < N, CanonE (sc.val.getD m default) ∧
          (lb (sc.val.getD m default) 0 : FKB) = n0F (xs.val.getD m default) ∧
          (lb (sc.val.getD m default) 1 : FKB) = n1F (xs.val.getD m default) ∧
          (lb (sc.val.getD m default) 2 : FKB) = ∏ t ∈ Finset.range m, extNormKB (xs.val.getD t default) ∧
          (lb (sc.val.getD m default) 3 : FKB) = extNormKB (xs.val.getD m default)
      have hloop0 : ∃ y, loop (fun s => koala_bear.KoalaBearExt4.batch_inv_into_loop0.body xs n s.1 s.2.1 s.2.2) (out, 1#u64, 0#usize) = .ok y ∧ P0 y := by
        refine loop_spec _ I0 P0 ?_ ?_ N (out, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, hlen_eq, by decide, by simp, fun m hm => by change m < 0 at hm; omega⟩
        · rintro q ⟨sc, acc, i⟩ ⟨hle, hq, hsl, hacc, vacc, hpref⟩
          have hi : i < n := by change i.val < n.val; rw [hn]; omega
          have hiN : i.val < N := by omega
          set a := xs.val.getD i.val default
          have ha : CanonE a := hv i.val hiN
          have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
          set wa2 : U64 := umod (core.num.U64.wrapping_mul koala_bear.W64 (UScalar.cast .U64 (a.val.getD 2 default))) (UScalar.cast .U64 koala_bear.P)
          set wa3 : U64 := umod (core.num.U64.wrapping_mul koala_bear.W64 (UScalar.cast .U64 (a.val.getD 3 default))) (UScalar.cast .U64 koala_bear.P)
          set na1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (a.val.getD 1 default))
          set na3 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (a.val.getD 3 default))
          have hwa2 : wa2.val = 3 * lb a 2 % pKB := by simp only [wa2]; natifyE; unwrapKB
          have hwa3 : wa3.val = 3 * lb a 3 % pKB := by simp only [wa3]; natifyE; unwrapKB
          have Bwa2 : wa2.val < pKB := by rw [hwa2]; exact Nat.mod_lt _ pKB_pos
          have Bwa3 : wa3.val < pKB := by rw [hwa3]; exact Nat.mod_lt _ pKB_pos
          have hna1 : na1.val = pKB - lb a 1 := by simp only [na1]; natifyE; omgKB
          have hna3 : na3.val = pKB - lb a 3 := by simp only [na3]; natifyE; omgKB
          have h2na1 : (U64.wrapping_shl na1 1#u32).val = 2 * (pKB - lb a 1) := by rw [dbl64 (by omega), hna1]
          have h2a0 : (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32).val = 2 * lb a 0 := by
            rw [dbl64 (by rw [cast64, getD_lb]; omega), cast64, getD_lb]
          have := pbKB A0 A0; have := pbKB A2 Bwa2; have := pbKB A0 A2; have := pbKB A1 A1
          have h_2na1_wa3 : 2 * (pKB - lb a 1) * wa3.val ≤ 2 * pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
          have h_2a0_a2 : 2 * lb a 0 * lb a 2 ≤ 2 * (pKB - 1) * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
          have h_na1_a1 : (pKB - lb a 1) * lb a 1 ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
          have h_na3_wa3 : (pKB - lb a 3) * wa3.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
          set n0 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) (UScalar.cast .U64 (a.val.getD 0 default)))
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wa2))
            (core.num.U64.wrapping_mul (U64.wrapping_shl na1 1#u32) wa3)) (UScalar.cast .U64 koala_bear.P)
          set n1 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
            (core.num.U64.wrapping_mul (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32) (UScalar.cast .U64 (a.val.getD 2 default)))
            (core.num.U64.wrapping_mul na1 (UScalar.cast .U64 (a.val.getD 1 default))))
            (core.num.U64.wrapping_mul na3 wa3)) (UScalar.cast .U64 koala_bear.P)
          have hn0_eq : n0.val = (lb a 0 * lb a 0 + lb a 2 * wa2.val + 2 * (pKB - lb a 1) * wa3.val) % pKB := by
            simp only [n0]; natifyE; rw [h2na1]; unwrapKB
          have hn1_eq : n1.val = (2 * lb a 0 * lb a 2 + (pKB - lb a 1) * lb a 1 + (pKB - lb a 3) * wa3.val) % pKB := by
            simp only [n1]; natifyE; rw [h2a0, hna1, hna3]; unwrapKB
          have Bn0 : n0.val < pKB := by rw [hn0_eq]; exact Nat.mod_lt _ pKB_pos
          have Bn1 : n1.val < pKB := by rw [hn1_eq]; exact Nat.mod_lt _ pKB_pos
          have hprod_nn1 : (pKB - n1.val) * n1.val ≤ pKB * pKB / 4 := by
            have hq : 4 * ((pKB - n1.val) * n1.val) ≤ pKB * pKB := by
              by_cases h2 : 2 * n1.val ≤ pKB
              · have heq : 4 * ((pKB - n1.val) * n1.val) + (pKB - 2 * n1.val) * (pKB - 2 * n1.val) = pKB * pKB := by zify [Bn1.le, h2]; ring
                omega
              · have h2' : pKB ≤ 2 * n1.val := by omega
                have heq : 4 * ((pKB - n1.val) * n1.val) + (2 * n1.val - pKB) * (2 * n1.val - pKB) = pKB * pKB := by zify [Bn1.le, h2']; ring
                omega
            omega
          have := pbKB Bn0 Bn0
          set nm : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n0 n0)
            (core.num.U64.wrapping_mul koala_bear.W64 (core.num.U64.wrapping_mul (core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) n1) n1)))
            (UScalar.cast .U64 koala_bear.P)
          have hnm : nm.val = (n0.val * n0.val + 3 * ((pKB - n1.val) * n1.val)) % pKB := by
            simp only [nm]; natifyE
            rw [show (2130706433 + (2 ^ 64 - n1.val)) % 2 ^ 64 = pKB - n1.val by omgKB]
            unwrapKB
          have Bnm : nm.val < pKB := by rw [hnm]; exact Nat.mod_lt _ pKB_pos
          have := pbKB hacc Bnm
          set entry : koala_bear.KoalaBearExt4 := Array.make 4#usize [UScalar.cast .U32 n0, UScalar.cast .U32 n1, UScalar.cast .U32 acc, UScalar.cast .U32 nm]
          obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i entry (by omega)
          have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
            have hnb := n.hBounds; rw [hn] at hnb
            exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
          have Fwa2 : (wa2.val : FKB) = 3 * (lb a 2 : FKB) := by rw [hwa2]; tofieldKB
          have Fwa3 : (wa3.val : FKB) = 3 * (lb a 3 : FKB) := by rw [hwa3]; tofieldKB
          have Fna1 : ((pKB - lb a 1 : ℕ) : FKB) = -(lb a 1 : FKB) := by rw [Nat.cast_sub A1.le, ZMod.natCast_self]; ring
          have Fna3 : ((pKB - lb a 3 : ℕ) : FKB) = -(lb a 3 : FKB) := by rw [Nat.cast_sub A3.le, ZMod.natCast_self]; ring
          have Fn0 : (n0.val : FKB) = n0F a := by
            rw [hn0_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul, Nat.cast_ofNat, Fwa2, Fwa3, Fna1]; simp only [n0F]; ring
          have Fn1 : (n1.val : FKB) = n1F a := by
            rw [hn1_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul, Nat.cast_ofNat, Fwa3, Fna1, Fna3]; simp only [n1F]; ring
          have Fnn1 : ((pKB - n1.val : ℕ) : FKB) = -(n1.val : FKB) := by rw [Nat.cast_sub Bn1.le, ZMod.natCast_self]; ring
          have Fnm : (nm.val : FKB) = extNormKB a := by
            rw [hnm, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Fnn1, Fn0, Fn1]
            simp only [extNormKB, n0F, n1F]; ring
          unfold koala_bear.KoalaBearExt4.batch_inv_into_loop0.body
          simp only [hi, ↓reduceIte, slice_idx_ok xs i hiN, ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
          dsimp only [entry, n0, n1, nm, wa2, wa3, na1, na3, a] at hupd
          rw [hupd]; simp only [bind_ok]
          refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hsc', List.length_set]; exact hsl,
            by natifyE; omgKB, ?_, ?_⟩
          · have e : (umod (core.num.U64.wrapping_mul acc nm) (UScalar.cast .U64 koala_bear.P)).val = acc.val * nm.val % pKB := by
              natifyE; unwrapKB
            rw [e, ZMod.natCast_mod, Nat.cast_mul, vacc, Fnm, his, Finset.prod_range_succ]
          · intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              refine ⟨canon_makeKB _ _ _ _
                (by rw [cast32 (lt_trans Bn0 (by decide))]; exact Bn0)
                (by rw [cast32 (lt_trans Bn1 (by decide))]; exact Bn1)
                (by rw [cast32 (lt_trans hacc (by decide))]; exact hacc)
                (by rw [cast32 (lt_trans Bnm (by decide))]; exact Bnm),
                by rw [lb0, cast32 (lt_trans Bn0 (by decide))]; exact Fn0,
                by rw [lb1, cast32 (lt_trans Bn1 (by decide))]; exact Fn1,
                by rw [lb2, cast32 (lt_trans hacc (by decide))]; exact vacc,
                by rw [lb3, cast32 (lt_trans Bnm (by decide))]; exact Fnm⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]
              exact hpref m (by omega)
        · rintro ⟨sc, acc, i⟩ ⟨hle, hq, hsl, hacc, vacc, hpref⟩
          have hni : ¬ i < n := by change ¬ i.val < n.val; rw [hn]; omega
          have heq : i.val = N := by omega
          unfold koala_bear.KoalaBearExt4.batch_inv_into_loop0.body
          simp only [hni, ↓reduceIte]
          exact ⟨(sc, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩
      obtain ⟨⟨out1, acc⟩, hl0, hout1_len, hacc, vacc, hpref⟩ := hloop0
      change ∃ okb out', (do
        let (out1, acc) ← loop (fun s => koala_bear.KoalaBearExt4.batch_inv_into_loop0.body xs n s.1 s.2.1 s.2.2) (out, 1#u64, 0#usize)
        let i1 ← lift (UScalar.cast .U32 acc)
        let o ← koala_bear.KoalaBear.try_inv i1
        match o with
        | none => ok (false, out1)
        | some v =>
          let inv_acc ← lift (UScalar.cast .U64 v)
          let out2 ← loop (fun s => koala_bear.KoalaBearExt4.batch_inv_into_loop1.body xs s.1 s.2.1 s.2.2) (out1, inv_acc, n)
          ok (true, out2)) = ok (okb, out') ∧ _
      rw [hl0, bind_ok]; simp only [lift, bind_ok]
      set acc32 : koala_bear.KoalaBear := UScalar.cast .U32 acc
      change ∃ okb out', (do
        let o ← koala_bear.KoalaBear.try_inv acc32
        match o with
        | none => ok (false, out1)
        | some v =>
          let out2 ← loop (fun s => koala_bear.KoalaBearExt4.batch_inv_into_loop1.body xs s.1 s.2.1 s.2.2) (out1, UScalar.cast .U64 v, n)
          ok (true, out2)) = ok (okb, out') ∧ _
      have hacc32 : acc32.val = acc.val := cast32 (lt_trans hacc (by decide))
      have Bacc32 : acc32.val < pKB := by rw [hacc32]; exact hacc
      have hzero_iff : acc32.val = 0 ↔ ∃ i < N, ∀ k < 4, lb (xs.val.getD i default) k = 0 := by
        constructor
        · intro hz
          have hF : (∏ m ∈ Finset.range N, extNormKB (xs.val.getD m default)) = 0 := by
            rw [← vacc, ← hacc32, hz, Nat.cast_zero]
          obtain ⟨k, hk, hkf⟩ := prod_eq_zero_iffKB.mp hF
          exact ⟨k, hk, (hnorm_zero_iff _ (hv k hk)).mp hkf⟩
        · rintro ⟨k, hk, hkz⟩
          have hF : (acc32.val : FKB) = 0 := by
            rw [hacc32, vacc]
            exact prod_eq_zero_iffKB.mpr ⟨k, hk, (hnorm_zero_iff _ (hv k hk)).mpr hkz⟩
          exact val_zeroKB Bacc32 hF
      by_cases haz : acc32.val = 0
      · rw [(KoalaBear.try_inv_correct acc32 Bacc32).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        refine ⟨false, out1, rfl, by omega, ?_, fun h => by cases h⟩
        constructor
        · intro h; cases h
        · rintro ⟨_, hall⟩; exact absurd hkz (hall k hk)
      · obtain ⟨v, ev, bv, vv, -⟩ := (KoalaBear.try_inv_correct acc32 Bacc32).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, ¬ ∀ k < 4, lb (xs.val.getD i default) k = 0 := by
          intro i hi hiz; exact haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice koala_bear.KoalaBearExt4 × U64 × Usize) → Prop := fun q s =>
          let (os, inv_acc, j) := s
          j.val = q ∧ q ≤ N ∧ os.val.length = N ∧ inv_acc.val < pKB ∧
          (inv_acc.val : FKB) * (∏ m ∈ Finset.range j.val, extNormKB (xs.val.getD m default)) = 1 ∧
          (∀ m < j.val, CanonE (os.val.getD m default) ∧
            (lb (os.val.getD m default) 0 : FKB) = n0F (xs.val.getD m default) ∧
            (lb (os.val.getD m default) 1 : FKB) = n1F (xs.val.getD m default) ∧
            (lb (os.val.getD m default) 2 : FKB) = ∏ t ∈ Finset.range m, extNormKB (xs.val.getD t default) ∧
            (lb (os.val.getD m default) 3 : FKB) = extNormKB (xs.val.getD m default)) ∧
          (∀ m, j.val ≤ m → m < N → CanonE (os.val.getD m default) ∧
            absE (xs.val.getD m default) * absE (os.val.getD m default) = 1)
        let P1 : Slice koala_bear.KoalaBearExt4 → Prop := fun os =>
          os.val.length = N ∧ ∀ m < N, CanonE (os.val.getD m default) ∧
            absE (xs.val.getD m default) * absE (os.val.getD m default) = 1
        have hloop1 : ∃ os, loop (fun s => koala_bear.KoalaBearExt4.batch_inv_into_loop1.body xs s.1 s.2.1 s.2.2)
            (out1, UScalar.cast .U64 v, n) = .ok os ∧ P1 os := by
          refine loop_spec _ I1 P1 ?_ ?_ N (out1, UScalar.cast .U64 v, n)
            ⟨hn, le_of_eq hn, hout1_len, by rw [cast64]; exact bv, by rw [cast64, hn, ← vacc, ← hacc32, mul_comm]; exact vv,
              fun m hm => hpref m (by omega), fun m hm hlt => by omega⟩
          · rintro q ⟨os, inv_acc, j⟩ ⟨hj, hle, hosl, hinv, vinv, hlo, hhi⟩
            have hpos : j > 0#usize := by change 0 < j.val; omega
            have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = q := by
              rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = q; omega
            have hqN : q < N := by omega
            set scq := os.val.getD q default
            obtain ⟨hscq, Fn0q, Fn1q, Fprefq, Fnmq⟩ := hlo q (by omega)
            have hscq' : CanonE scq := hscq
            have Bn0q := hscq' 0 (by omega); have Bn1q := hscq' 1 (by omega)
            have Bprefq := hscq' 2 (by omega); have Bnmq := hscq' 3 (by omega)
            set a := xs.val.getD q default
            have ha : CanonE a := hv q hqN
            have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
            have := pbKB Bprefq hinv; have := pbKB hinv Bnmq
            set inv : U64 := umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (scq.val.getD 2 default)) inv_acc) (UScalar.cast .U64 koala_bear.P)
            set inv_acc1 : U64 := umod (core.num.U64.wrapping_mul inv_acc (UScalar.cast .U64 (scq.val.getD 3 default))) (UScalar.cast .U64 koala_bear.P)
            have hinv_eq : inv.val = lb scq 2 * inv_acc.val % pKB := by simp only [inv]; natifyE; unwrapKB
            have Binv : inv.val < pKB := by rw [hinv_eq]; exact Nat.mod_lt _ pKB_pos
            have hinv1_eq : inv_acc1.val = inv_acc.val * lb scq 3 % pKB := by simp only [inv_acc1]; natifyE; unwrapKB
            have Binv1 : inv_acc1.val < pKB := by rw [hinv1_eq]; exact Nat.mod_lt _ pKB_pos
            have := pbKB Bn0q Binv
            have h_nn1_inv : (pKB - lb scq 1) * inv.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
            set d0 : U64 := umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (scq.val.getD 0 default)) inv) (UScalar.cast .U64 koala_bear.P)
            set nn1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (scq.val.getD 1 default))
            have hnn1 : nn1.val = pKB - lb scq 1 := by simp only [nn1]; natifyE; omgKB
            set d1 : U64 := umod (core.num.U64.wrapping_mul nn1 inv) (UScalar.cast .U64 koala_bear.P)
            have hd0 : d0.val = lb scq 0 * inv.val % pKB := by simp only [d0]; natifyE; unwrapKB
            have hd1 : d1.val = (pKB - lb scq 1) * inv.val % pKB := by simp only [d1]; natifyE; rw [hnn1]; unwrapKB
            have Bd0 : d0.val < pKB := by rw [hd0]; exact Nat.mod_lt _ pKB_pos
            have Bd1 : d1.val < pKB := by rw [hd1]; exact Nat.mod_lt _ pKB_pos
            set wd1 : U64 := core.num.U64.wrapping_mul koala_bear.W64 d1
            have hwd1 : wd1.val = 3 * d1.val := by simp only [wd1]; natifyE; omgKB
            set na1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (a.val.getD 1 default))
            set na3 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 koala_bear.P) (UScalar.cast .U64 (a.val.getD 3 default))
            have hna1 : na1.val = pKB - lb a 1 := by simp only [na1]; natifyE; omgKB
            have hna3 : na3.val = pKB - lb a 3 := by simp only [na3]; natifyE; omgKB
            have := pbKB A0 Bd0; have := pbKB A0 Bd1; have := pbKB A2 Bd0
            have h_a2_wd1 : lb a 2 * (3 * d1.val) ≤ 3 * ((pKB - 1) * (pKB - 1)) := by
              have := pbKB A2 Bd1; rw [show lb a 2 * (3 * d1.val) = 3 * (lb a 2 * d1.val) by ring]; exact Nat.mul_le_mul_left 3 this
            have h_na1_d0 : (pKB - lb a 1) * d0.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
            have h_na3_wd1 : (pKB - lb a 3) * (3 * d1.val) ≤ 3 * (pKB * (pKB - 1)) := by
              have h1 : (pKB - lb a 3) * d1.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
              rw [show (pKB - lb a 3) * (3 * d1.val) = 3 * ((pKB - lb a 3) * d1.val) by ring]; exact Nat.mul_le_mul_left 3 h1
            have h_na1_d1 : (pKB - lb a 1) * d1.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
            have h_na3_d0 : (pKB - lb a 3) * d0.val ≤ pKB * (pKB - 1) := Nat.mul_le_mul (by omega) (by omega)
            set out_q : koala_bear.KoalaBearExt4 := Array.make 4#usize [
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d0) (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wd1)) (UScalar.cast .U64 koala_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d0) (core.num.U64.wrapping_mul na3 wd1)) (UScalar.cast .U64 koala_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d1) (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) d0)) (UScalar.cast .U64 koala_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d1) (core.num.U64.wrapping_mul na3 d0)) (UScalar.cast .U64 koala_bear.P))]
            obtain ⟨os', hupd, hos'⟩ := slice_update_ok os (core.num.Usize.wrapping_sub j 1#usize) out_q (by rw [hj1]; omega)
            unfold koala_bear.KoalaBearExt4.batch_inv_into_loop1.body
            simp only [hpos, ↓reduceIte, lift, bind_ok,
              slice_idx_k os _ q hj1 (by omega), slice_idx_k xs _ q hj1 (by omega),
              ix0, ix1, ix2, ix3, P64_ok, remP]
            dsimp only [out_q, d0, d1, nn1, wd1, inv, na1, na3, scq, a] at hupd
            rw [hupd]; simp only [bind_ok]
            have hprod_step : (∏ m ∈ Finset.range (q + 1), extNormKB (xs.val.getD m default)) =
                (∏ m ∈ Finset.range q, extNormKB (xs.val.getD m default)) * extNormKB (xs.val.getD q default) :=
              Finset.prod_range_succ _ q
            rw [hj, hprod_step] at vinv
            have Finv_norm : (inv.val : FKB) * extNormKB (xs.val.getD q default) = 1 := by
              rw [hinv_eq, ZMod.natCast_mod, Nat.cast_mul, Fprefq]; linear_combination vinv
            have Fna1 : ((pKB - lb a 1 : ℕ) : FKB) = -(lb a 1 : FKB) := by rw [Nat.cast_sub A1.le, ZMod.natCast_self]; ring
            have Fna3 : ((pKB - lb a 3 : ℕ) : FKB) = -(lb a 3 : FKB) := by rw [Nat.cast_sub A3.le, ZMod.natCast_self]; ring
            have Fnn1q : ((pKB - lb scq 1 : ℕ) : FKB) = -(lb scq 1 : FKB) := by rw [Nat.cast_sub Bn1q.le, ZMod.natCast_self]; ring
            have Fd0 : (d0.val : FKB) = n0F a * inv.val := by rw [hd0, ZMod.natCast_mod, Nat.cast_mul, Fn0q]
            have Fd1 : (d1.val : FKB) = -(n1F a) * inv.val := by rw [hd1, ZMod.natCast_mod, Nat.cast_mul, Fnn1q, Fn1q]
            have Fc0 : (lb out_q 0 : FKB) = (lb a 0 : FKB) * d0.val + 3 * (lb a 2 : FKB) * d1.val := by
              simp only [out_q, lb0]
              apply u32_to_fieldKB (m := (lb a 0 * d0.val + lb a 2 * (3 * d1.val)) % pKB)
              · natifyE; rw [hwd1]; unwrapKB
              · tofieldKB
            have Fc1 : (lb out_q 1 : FKB) = -((lb a 1 : FKB) * d0.val + 3 * (lb a 3 : FKB) * d1.val) := by
              simp only [out_q, lb1]
              apply u32_to_fieldKB (m := ((pKB - lb a 1) * d0.val + (pKB - lb a 3) * (3 * d1.val)) % pKB)
              · natifyE; rw [hna1, hna3, hwd1]; unwrapKB
              · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Fna1, Fna3]; ring
            have Fc2 : (lb out_q 2 : FKB) = (lb a 0 : FKB) * d1.val + (lb a 2 : FKB) * d0.val := by
              simp only [out_q, lb2]
              apply u32_to_fieldKB (m := (lb a 0 * d1.val + lb a 2 * d0.val) % pKB)
              · natifyE; unwrapKB
              · tofieldKB
            have Fc3 : (lb out_q 3 : FKB) = -((lb a 1 : FKB) * d1.val + (lb a 3 : FKB) * d0.val) := by
              simp only [out_q, lb3]
              apply u32_to_fieldKB (m := ((pKB - lb a 1) * d1.val + (pKB - lb a 3) * d0.val) % pKB)
              · natifyE; rw [hna1, hna3]; unwrapKB
              · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Fna1, Fna3]; ring
            refine ⟨_, rfl, hj1, by omega, by rw [hos', List.length_set]; exact hosl, Binv1, ?_, ?_, ?_⟩
            · rw [hj1, hinv1_eq, ZMod.natCast_mod, Nat.cast_mul, Fnmq]; linear_combination vinv
            · intro m hm; rw [hj1] at hm; rw [hos', hj1]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show q ≠ m by omega)]
              exact hlo m (by omega)
            · intro m hm hlt; rw [hj1] at hm; rw [hos', hj1]
              by_cases hmq : m = q
              · subst hmq
                rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                refine ⟨canon_makeKB _ _ _ _ (canon_ltKB _) (canon_ltKB _) (canon_ltKB _) (canon_ltKB _), ?_⟩
                have h0' : (lb a 0 : FKB) * lb out_q 0 + 3 * (lb a 1 * lb out_q 3 + lb a 2 * lb out_q 2 + lb a 3 * lb out_q 1) = 1 := by
                  rw [Fc0, Fc1, Fc2, Fc3, Fd0, Fd1]
                  simp only [n0F, n1F, extNormKB, a] at Finv_norm ⊢
                  linear_combination Finv_norm
                have h1' : (lb a 0 : FKB) * lb out_q 1 + lb a 1 * lb out_q 0 + 3 * (lb a 2 * lb out_q 3 + lb a 3 * lb out_q 2) = 0 := by
                  rw [Fc0, Fc1, Fc2, Fc3, Fd0, Fd1]; ring
                have h2' : (lb a 0 : FKB) * lb out_q 2 + lb a 1 * lb out_q 1 + lb a 2 * lb out_q 0 + 3 * (lb a 3 * lb out_q 3) = 0 := by
                  rw [Fc0, Fc1, Fc2, Fc3, Fd0, Fd1]; simp only [n0F, n1F]; ring
                have h3' : (lb a 0 : FKB) * lb out_q 3 + lb a 1 * lb out_q 2 + lb a 2 * lb out_q 1 + lb a 3 * lb out_q 0 = 0 := by
                  rw [Fc0, Fc1, Fc2, Fc3, Fd0, Fd1]; ring
                unfold absE; rw [← embed_mul]
                have htriv : embed (fun k =>
                    let x := fun j => (lb a j : FKB)
                    let y := fun j => (lb out_q j : FKB)
                    if k = 0 then x 0 * y 0 + 3 * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1)
                    else if k = 1 then x 0 * y 1 + x 1 * y 0 + 3 * (x 2 * y 3 + x 3 * y 2)
                    else if k = 2 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + 3 * (x 3 * y 3)
                    else x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0) =
                    embed (fun k => if k = 0 then 1 else 0) := by
                  apply embed_congr; intro k hk; interval_cases k
                  · simpa using h0'
                  · simpa using h1'
                  · simpa using h2'
                  · simpa using h3'
                rw [htriv]; unfold embed; simp
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmq)]
                exact hhi m (by omega) hlt
          · rintro ⟨os, inv_acc, j⟩ ⟨hj, _, hosl, _, _, _, hhi⟩
            have hnpos : ¬ j > 0#usize := by change ¬ 0 < j.val; omega
            unfold koala_bear.KoalaBearExt4.batch_inv_into_loop1.body
            simp only [hnpos, ↓reduceIte]
            exact ⟨os, rfl, hosl, fun m hm => hhi m (by omega) hm⟩
        obtain ⟨out2, hl1, ho2_len, ho2_inv⟩ := hloop1
        dsimp only; rw [hl1, bind_ok]
        exact ⟨true, out2, rfl, by omega, ⟨fun _ => ⟨hlen_eq, hall_nz⟩, fun _ => rfl⟩, fun _ => ho2_inv⟩

/-- Limb `k` of a four-limb `u64` array (`KoalaBearExt4Wide`). -/
def lbW (a : Array U64 4#usize) (k : ℕ) : ℕ := (a.val.getD k default).val
/-- Canonical wide quartic element: every `u64` limb is below `pKB`. -/
def CanonEW (a : Array U64 4#usize) : Prop := ∀ k < 4, lbW a k < pKB
/-- Value of a `KoalaBearExt4Wide` in `EKB`. -/
noncomputable def absEW (a : koala_bear.KoalaBearExt4Wide) : EKB :=
  embed fun k => (lbW a k : FKB)

private theorem lbW0 (a b c d : U64) : lbW (Array.make 4#usize [a, b, c, d]) 0 = a.val := rfl
private theorem lbW1 (a b c d : U64) : lbW (Array.make 4#usize [a, b, c, d]) 1 = b.val := rfl
private theorem lbW2 (a b c d : U64) : lbW (Array.make 4#usize [a, b, c, d]) 2 = c.val := rfl
private theorem lbW3 (a b c d : U64) : lbW (Array.make 4#usize [a, b, c, d]) 3 = d.val := rfl
private theorem getD_lbW (a : Array U64 4#usize) (k : ℕ) : (a.val.getD k default).val = lbW a k := rfl

private theorem canonEW_make (a b c d : U64) (ha : a.val < pKB) (hb : b.val < pKB) (hc : c.val < pKB) (hd : d.val < pKB) :
    CanonEW (Array.make 4#usize [a, b, c, d]) := by
  intro k hk; interval_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem wide_new_correct (a b c d : U64) :
    koala_bear.KoalaBearExt4Wide.new a b c d =
      .ok (if a.val < pKB ∧ b.val < pKB ∧ c.val < pKB ∧ d.val < pKB then some (Array.make 4#usize [a, b, c, d]) else none) := by
  unfold koala_bear.KoalaBearExt4Wide.new
  simp only [P64_ok, bind_ok]
  have hlt : ∀ x : U64, (x < UScalar.cast .U64 koala_bear.P) ↔ x.val < pKB := fun x => by
    change x.val < (UScalar.cast .U64 koala_bear.P).val ↔ _; rw [P64_val]
  by_cases ha : a.val < pKB <;> by_cases hb : b.val < pKB <;> by_cases hc : c.val < pKB <;> by_cases hd : d.val < pKB <;>
    simp [hlt, ha, hb, hc, hd]

theorem wide_coords_correct (a : koala_bear.KoalaBearExt4Wide) :
    koala_bear.KoalaBearExt4Wide.coords a = .ok a := rfl

theorem wide_from_ext4_correct (a : koala_bear.KoalaBearExt4) (ha : CanonE a) :
    ∃ w, koala_bear.KoalaBearExt4Wide.from_ext4 a = .ok w ∧ CanonEW w ∧
      (∀ k < 4, lbW w k = lb a k) ∧ absEW w = absE a := by
  unfold koala_bear.KoalaBearExt4Wide.from_ext4
  simp only [ix0, ix1, ix2, ix3, lift, bind_ok]
  have hcoords : ∀ k < 4, lbW (Array.make 4#usize [
      UScalar.cast .U64 (a.val.getD 0 default), UScalar.cast .U64 (a.val.getD 1 default),
      UScalar.cast .U64 (a.val.getD 2 default), UScalar.cast .U64 (a.val.getD 3 default)]) k = lb a k := by
    intro k hk; interval_cases k
    · rw [lbW0, cast64]; rfl
    · rw [lbW1, cast64]; rfl
    · rw [lbW2, cast64]; rfl
    · rw [lbW3, cast64]; rfl
  refine ⟨_, rfl, canonEW_make _ _ _ _ (by rw [cast64]; exact ha 0 (by omega))
    (by rw [cast64]; exact ha 1 (by omega)) (by rw [cast64]; exact ha 2 (by omega))
    (by rw [cast64]; exact ha 3 (by omega)), hcoords, ?_⟩
  unfold absEW absE; exact embed_congr fun k hk => by rw [hcoords k hk]

theorem wide_to_ext4_correct (a : koala_bear.KoalaBearExt4Wide) (ha : CanonEW a) :
    ∃ r, koala_bear.KoalaBearExt4Wide.to_ext4 a = .ok r ∧ CanonE r ∧
      (∀ k < 4, lb r k = lbW a k) ∧ absE r = absEW a := by
  unfold koala_bear.KoalaBearExt4Wide.to_ext4
  simp only [ix0, ix1, ix2, ix3, lift, bind_ok]
  have c0 := cast32 (lt_trans (ha 0 (by omega)) (by decide))
  have c1 := cast32 (lt_trans (ha 1 (by omega)) (by decide))
  have c2 := cast32 (lt_trans (ha 2 (by omega)) (by decide))
  have c3 := cast32 (lt_trans (ha 3 (by omega)) (by decide))
  have hcoords : ∀ k < 4, lb (Array.make 4#usize [
      UScalar.cast .U32 (a.val.getD 0 default), UScalar.cast .U32 (a.val.getD 1 default),
      UScalar.cast .U32 (a.val.getD 2 default), UScalar.cast .U32 (a.val.getD 3 default)]) k = lbW a k := by
    intro k hk; interval_cases k
    · rw [lb0, c0]; rfl
    · rw [lb1, c1]; rfl
    · rw [lb2, c2]; rfl
    · rw [lb3, c3]; rfl
  refine ⟨_, rfl, canon_makeKB _ _ _ _ (by rw [c0]; exact ha 0 (by omega))
    (by rw [c1]; exact ha 1 (by omega)) (by rw [c2]; exact ha 2 (by omega))
    (by rw [c3]; exact ha 3 (by omega)), hcoords, ?_⟩
  unfold absE absEW; exact embed_congr fun k hk => by rw [hcoords k hk]

theorem wide_from_base_correct (v : koala_bear.KoalaBear) (hv : v.val < pKB) :
    ∃ w, koala_bear.KoalaBearExt4Wide.from_base v = .ok w ∧ CanonEW w ∧
      absEW w = algebraMap FKB EKB (v.val : FKB) := by
  unfold koala_bear.KoalaBearExt4Wide.from_base
  simp only [lift, bind_ok]
  refine ⟨_, rfl, canonEW_make _ _ _ _ (by rw [cast64]; exact hv) (by decide) (by decide) (by decide), ?_⟩
  unfold absEW embed
  simp [lbW0, lbW1, lbW2, lbW3, cast64]

theorem wide_add_correct (a b : koala_bear.KoalaBearExt4Wide) (ha : CanonEW a) (hb : CanonEW b) :
    ∃ r, koala_bear.KoalaBearExt4Wide.add a b = .ok r ∧ CanonEW r ∧ absEW r = absEW a + absEW b := by
  unfold koala_bear.KoalaBearExt4Wide.add
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have B0 := hb 0 (by omega); have B1 := hb 1 (by omega); have B2 := hb 2 (by omega); have B3 := hb 3 (by omega)
  refine ⟨_, rfl, canonEW_make _ _ _ _ (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB), ?_⟩
  unfold absEW; rw [← embed_add]
  apply embed_congr; intro k hk; interval_cases k
  · simp only [lbW0]; apply nat_to_fieldKB (m := (lbW a 0 + lbW b 0 + pKB) % pKB)
    · natifyE; rw [getD_lbW, getD_lbW]; unwrapKB
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]
  · simp only [lbW1]; apply nat_to_fieldKB (m := (lbW a 1 + lbW b 1 + pKB) % pKB)
    · natifyE; rw [getD_lbW, getD_lbW]; unwrapKB
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]
  · simp only [lbW2]; apply nat_to_fieldKB (m := (lbW a 2 + lbW b 2 + pKB) % pKB)
    · natifyE; rw [getD_lbW, getD_lbW]; unwrapKB
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]
  · simp only [lbW3]; apply nat_to_fieldKB (m := (lbW a 3 + lbW b 3 + pKB) % pKB)
    · natifyE; rw [getD_lbW, getD_lbW]; unwrapKB
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]

theorem wide_sub_correct (a b : koala_bear.KoalaBearExt4Wide) (ha : CanonEW a) (hb : CanonEW b) :
    ∃ r, koala_bear.KoalaBearExt4Wide.sub a b = .ok r ∧ CanonEW r ∧ absEW r = absEW a - absEW b := by
  unfold koala_bear.KoalaBearExt4Wide.sub
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have B0 := hb 0 (by omega); have B1 := hb 1 (by omega); have B2 := hb 2 (by omega); have B3 := hb 3 (by omega)
  have h2p : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 koala_bear.P)).val = 2 * pKB := by
    rw [U64.wrapping_mul_val_eq, size64, P64_val]; change (2 * pKB) % 2 ^ 64 = 2 * pKB; omgKB
  refine ⟨_, rfl, canonEW_make _ _ _ _ (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB), ?_⟩
  unfold absEW; rw [← embed_sub]
  apply embed_congr; intro k hk; interval_cases k
  · simp only [lbW0]; apply nat_to_fieldKB (m := (lbW a 0 + (2 * pKB - lbW b 0)) % pKB)
    · natifyE; rw [h2p, getD_lbW, getD_lbW]; omgKB
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omgKB), Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self]; ring
  · simp only [lbW1]; apply nat_to_fieldKB (m := (lbW a 1 + (2 * pKB - lbW b 1)) % pKB)
    · natifyE; rw [h2p, getD_lbW, getD_lbW]; omgKB
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omgKB), Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self]; ring
  · simp only [lbW2]; apply nat_to_fieldKB (m := (lbW a 2 + (2 * pKB - lbW b 2)) % pKB)
    · natifyE; rw [h2p, getD_lbW, getD_lbW]; omgKB
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omgKB), Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self]; ring
  · simp only [lbW3]; apply nat_to_fieldKB (m := (lbW a 3 + (2 * pKB - lbW b 3)) % pKB)
    · natifyE; rw [h2p, getD_lbW, getD_lbW]; omgKB
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omgKB), Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self]; ring

theorem wide_neg_correct (a : koala_bear.KoalaBearExt4Wide) (ha : CanonEW a) :
    ∃ r, koala_bear.KoalaBearExt4Wide.neg a = .ok r ∧ CanonEW r ∧ absEW r = -absEW a := by
  unfold koala_bear.KoalaBearExt4Wide.neg
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  refine ⟨_, rfl, canonEW_make _ _ _ _ (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB), ?_⟩
  unfold absEW; rw [← embed_neg]
  apply embed_congr; intro k hk; interval_cases k
  · simp only [lbW0]; apply nat_to_fieldKB (m := (pKB - lbW a 0) % pKB)
    · natifyE; rw [getD_lbW]; omgKB
    · rw [ZMod.natCast_mod, Nat.cast_sub A0.le, ZMod.natCast_self]; ring
  · simp only [lbW1]; apply nat_to_fieldKB (m := (pKB - lbW a 1) % pKB)
    · natifyE; rw [getD_lbW]; omgKB
    · rw [ZMod.natCast_mod, Nat.cast_sub A1.le, ZMod.natCast_self]; ring
  · simp only [lbW2]; apply nat_to_fieldKB (m := (pKB - lbW a 2) % pKB)
    · natifyE; rw [getD_lbW]; omgKB
    · rw [ZMod.natCast_mod, Nat.cast_sub A2.le, ZMod.natCast_self]; ring
  · simp only [lbW3]; apply nat_to_fieldKB (m := (pKB - lbW a 3) % pKB)
    · natifyE; rw [getD_lbW]; omgKB
    · rw [ZMod.natCast_mod, Nat.cast_sub A3.le, ZMod.natCast_self]; ring

theorem wide_mul_correct (a b : koala_bear.KoalaBearExt4Wide) (ha : CanonEW a) (hb : CanonEW b) :
    ∃ r, koala_bear.KoalaBearExt4Wide.mul a b = .ok r ∧ CanonEW r ∧ absEW r = absEW a * absEW b := by
  unfold koala_bear.KoalaBearExt4Wide.mul
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have B0 := hb 0 (by omega); have B1 := hb 1 (by omega); have B2 := hb 2 (by omega); have B3 := hb 3 (by omega)
  have := pbKB A0 B0; have := pbKB A0 B1; have := pbKB A0 B2; have := pbKB A0 B3
  have := pbKB A1 B0; have := pbKB A1 B1; have := pbKB A1 B2; have := pbKB A1 B3
  have := pbKB A2 B0; have := pbKB A2 B1; have := pbKB A2 B2; have := pbKB A2 B3
  have := pbKB A3 B0; have := pbKB A3 B1; have := pbKB A3 B2; have := pbKB A3 B3
  refine ⟨_, rfl, canonEW_make _ _ _ _ (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB), ?_⟩
  unfold absEW; rw [← embed_mul]
  apply embed_congr; intro k hk; interval_cases k
  · simp only [lbW0, ite_true]
    apply nat_to_fieldKB (m := (lbW a 0 * lbW b 0 + 3 * ((lbW a 1 * lbW b 3 + lbW a 2 * lbW b 2 + lbW a 3 * lbW b 1) % pKB)) % pKB)
    · natifyE; simp only [getD_lbW]; unwrapKB
    · tofieldKB
  · simp only [lbW1, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
    apply nat_to_fieldKB (m := (lbW a 0 * lbW b 1 + lbW a 1 * lbW b 0 + 3 * ((lbW a 2 * lbW b 3 + lbW a 3 * lbW b 2) % pKB)) % pKB)
    · natifyE; simp only [getD_lbW]; unwrapKB
    · tofieldKB
  · simp only [lbW2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
    apply nat_to_fieldKB (m := (lbW a 0 * lbW b 2 + lbW a 1 * lbW b 1 + lbW a 2 * lbW b 0 + 3 * (lbW a 3 * lbW b 3 % pKB)) % pKB)
    · natifyE; simp only [getD_lbW]; unwrapKB
    · tofieldKB
  · simp only [lbW3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false]
    apply nat_to_fieldKB (m := (lbW a 0 * lbW b 3 + lbW a 1 * lbW b 2 + lbW a 2 * lbW b 1 + lbW a 3 * lbW b 0) % pKB)
    · natifyE; simp only [getD_lbW]; unwrapKB
    · tofieldKB

theorem wide_square_correct (a : koala_bear.KoalaBearExt4Wide) (ha : CanonEW a) :
    ∃ r, koala_bear.KoalaBearExt4Wide.square a = .ok r ∧ CanonEW r ∧ absEW r = absEW a * absEW a := by
  unfold koala_bear.KoalaBearExt4Wide.square
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have := pbKB A0 A0; have := pbKB A0 A1; have := pbKB A0 A3; have := pbKB A1 A2; have := pbKB A1 A1
  have w2 : 3 * lbW a 2 % pKB < pKB := Nat.mod_lt _ pKB_pos
  have w3 : 3 * lbW a 3 % pKB < pKB := Nat.mod_lt _ pKB_pos
  have q1 := Nat.mul_le_mul (show lbW a 1 + lbW a 1 ≤ 2 * (pKB - 1) by omega) (show 3 * lbW a 3 % pKB ≤ pKB - 1 by omega)
  have q2 := pbKB A2 w2; have q3 := pbKB w2 A3; have q4 := pbKB w3 A3
  have q5 := Nat.mul_le_mul (show lbW a 0 + lbW a 0 ≤ 2 * (pKB - 1) by omega) (show lbW a 2 ≤ pKB - 1 by omega)
  refine ⟨_, rfl, canonEW_make _ _ _ _ (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB), ?_⟩
  unfold absEW; rw [← embed_mul]
  apply embed_congr; intro k hk; interval_cases k
  · simp only [lbW0, ite_true]
    apply nat_to_fieldKB (m := (lbW a 0 * lbW a 0 + (lbW a 1 + lbW a 1) * (3 * lbW a 3 % pKB) + lbW a 2 * (3 * lbW a 2 % pKB)) % pKB)
    · natifyE; simp only [getD_lbW]; unwrapKB
    · tofieldKB
  · simp only [lbW1, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
    apply nat_to_fieldKB (m := (lbW a 0 * lbW a 1 + (3 * lbW a 2 % pKB) * lbW a 3 + (lbW a 0 * lbW a 1 + (3 * lbW a 2 % pKB) * lbW a 3)) % pKB)
    · natifyE; simp only [getD_lbW]; unwrapKB
    · tofieldKB
  · simp only [lbW2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
    apply nat_to_fieldKB (m := ((lbW a 0 + lbW a 0) * lbW a 2 + lbW a 1 * lbW a 1 + (3 * lbW a 3 % pKB) * lbW a 3) % pKB)
    · natifyE; simp only [getD_lbW]; unwrapKB
    · tofieldKB
  · simp only [lbW3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false]
    apply nat_to_fieldKB (m := (lbW a 0 * lbW a 3 + lbW a 1 * lbW a 2 + (lbW a 0 * lbW a 3 + lbW a 1 * lbW a 2)) % pKB)
    · natifyE; simp only [getD_lbW]; unwrapKB
    · tofieldKB

theorem wide_mul_base_correct (a : koala_bear.KoalaBearExt4Wide) (s : U64) (ha : CanonEW a) (hs : s.val < pKB) :
    ∃ r, koala_bear.KoalaBearExt4Wide.mul_base a s = .ok r ∧ CanonEW r ∧
      absEW r = absEW a * algebraMap FKB EKB (s.val : FKB) := by
  unfold koala_bear.KoalaBearExt4Wide.mul_base
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have := pbKB A0 hs; have := pbKB A1 hs; have := pbKB A2 hs; have := pbKB A3 hs
  refine ⟨_, rfl, canonEW_make _ _ _ _ (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB) (by natifyE; omgKB), ?_⟩
  unfold absEW; rw [← embed_smul]
  apply embed_congr; intro k hk; interval_cases k
  · simp only [lbW0]; apply nat_to_fieldKB (m := (lbW a 0 * s.val) % pKB)
    · natifyE; rw [getD_lbW]; unwrapKB
    · tofieldKB
  · simp only [lbW1]; apply nat_to_fieldKB (m := (lbW a 1 * s.val) % pKB)
    · natifyE; rw [getD_lbW]; unwrapKB
    · tofieldKB
  · simp only [lbW2]; apply nat_to_fieldKB (m := (lbW a 2 * s.val) % pKB)
    · natifyE; rw [getD_lbW]; unwrapKB
    · tofieldKB
  · simp only [lbW3]; apply nat_to_fieldKB (m := (lbW a 3 * s.val) % pKB)
    · natifyE; rw [getD_lbW]; unwrapKB
    · tofieldKB

#print axioms batch_inv_into_correct
#print axioms wide_new_correct
#print axioms wide_coords_correct
#print axioms wide_from_ext4_correct
#print axioms wide_to_ext4_correct
#print axioms wide_from_base_correct
#print axioms wide_add_correct
#print axioms wide_sub_correct
#print axioms wide_neg_correct
#print axioms wide_mul_correct
#print axioms wide_square_correct
#print axioms wide_mul_base_correct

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
#print axioms to_le_bytes_eq
#print axioms bytes_roundtrip
#print axioms dot_base_correct
#print axioms dot_product_correct
#print axioms batch_inv_correct
#print axioms eval_poly_correct

end SolmathFields.Correct.KoalaBearExt
