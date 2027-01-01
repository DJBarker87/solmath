import Quintic

/-! # Correctness of `solmath_fields::decic` over `G10 = F5[Y] / (Y^2 + 1)`

Proves that `Y^2 + 1` is irreducible over `F5 = M31[X] / (X^5 - X - 6)` (so `G10` is a
field of cardinality `p^10`) and that the translated Rust operations in `src/decic.rs`
compute the corresponding field operations on canonical representatives.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result Polynomial

/-! ## Field tower: `G10 = F5[Y] / (Y^2 + 1)` -/

/-- Defining polynomial of the degree-2 extension over `F5`. -/
noncomputable def decicPoly : F5[X] := X ^ 2 - C (-1)

theorem decicPoly_eq : decicPoly = X ^ 2 + 1 := by
  simp [decicPoly]

/-- `Y^2 + 1` is irreducible over `F5` because `|F5| = p^5 ≡ 3 (mod 4)`. -/
theorem decic_irreducible : Irreducible decicPoly := by
  have hp : p ≡ 3 [MOD 4] := by decide
  have hm : Nat.card F5 % 4 = 3 := by
    rw [card_f5]
    exact (hp.pow 5).trans (by decide : 3 ^ 5 ≡ 3 [MOD 4])
  have : Finite F5 := Nat.finite_of_card_ne_zero (by rw [card_f5]; exact pow_ne_zero _ prime_p.ne_zero)
  let _ := Fintype.ofFinite F5
  rw [Nat.card_eq_fintype_card] at hm
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro y hy
  exact FiniteField.isSquare_neg_one_iff.mp ⟨y, by rw [← sq, hy]⟩ hm

instance instFactIrredDecic : Fact (Irreducible decicPoly) := ⟨decic_irreducible⟩

/-- The degree-10 extension `G10 = F5[Y] / (Y^2 + 1)`. -/
abbrev G10 := AdjoinRoot decicPoly

theorem card_g10 : Nat.card G10 = p ^ 10 := by
  rw [quotient_card decic_irreducible.ne_zero, card_f5, decicPoly, natDegree_sub_C, natDegree_X_pow,
    ← pow_mul]

/-- `yG10`, the class of `Y` in `G10 = F5[Y] / (Y^2 + 1)`. -/
noncomputable def yG10 : G10 := AdjoinRoot.root decicPoly

theorem yG10_sq : yG10 ^ 2 = -1 := by
  have h : aeval yG10 decicPoly = 0 := by
    unfold yG10; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have e : ∀ t : G10, aeval t decicPoly = t ^ 2 + 1 := by
    intro t; simp only [decicPoly_eq, map_add, map_pow, aeval_X, map_one]
  rw [e] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ## Representation of `Decic` -/

/-- Both `Quintic` components of a `Decic` are canonical. -/
def Canon10 (x : decic.Decic) : Prop := Canon5 x.lo ∧ Canon5 x.hi

/-- Value of a `Decic` in `G10 = F5[Y] / (Y^2 + 1)`. -/
noncomputable def absG10 (x : decic.Decic) : G10 :=
  algebraMap F5 G10 (absF5 x.lo) + yG10 * algebraMap F5 G10 (absF5 x.hi)

/-! ## Constants and constructors -/

theorem decic_zero_correct : Canon10 decic.Decic.ZERO ∧ absG10 decic.Decic.ZERO = 0 := by
  rw [decic.Decic.ZERO]
  refine ⟨⟨quintic_zero_correct.1, quintic_zero_correct.1⟩, ?_⟩
  simp [absG10, quintic_zero_correct.2]

theorem decic_one_correct : Canon10 decic.Decic.ONE ∧ absG10 decic.Decic.ONE = 1 := by
  rw [decic.Decic.ONE]
  refine ⟨⟨quintic_one_correct.1, quintic_zero_correct.1⟩, ?_⟩
  simp [absG10, quintic_one_correct.2, quintic_zero_correct.2]

theorem decic_y_correct : Canon10 decic.Decic.Y ∧ absG10 decic.Decic.Y = yG10 := by
  rw [decic.Decic.Y]
  refine ⟨⟨quintic_zero_correct.1, quintic_one_correct.1⟩, ?_⟩
  simp [absG10, quintic_zero_correct.2, quintic_one_correct.2]

theorem decic_new_correct (lo hi : quintic.Quintic) :
    ∃ r, decic.Decic.new lo hi = Result.ok r ∧
      absG10 r = algebraMap F5 G10 (absF5 lo) + yG10 * algebraMap F5 G10 (absF5 hi) ∧
      (Canon5 lo → Canon5 hi → Canon10 r) :=
  ⟨⟨lo, hi⟩, rfl, rfl, fun hlo hhi => ⟨hlo, hhi⟩⟩

/-- **`Decic::lo`** returns the constant (`1`) coordinate in `F5`. -/
theorem decic_lo_correct (x : decic.Decic) :
    decic.Decic.impl.lo x = Result.ok x.lo := rfl

/-- **`Decic::hi`** returns the quadratic (`Y`) coordinate in `F5`. -/
theorem decic_hi_correct (x : decic.Decic) :
    decic.Decic.impl.hi x = Result.ok x.hi := rfl

theorem decic_from_f_correct (lo : quintic.Quintic) :
    ∃ r, decic.Decic.from_f lo = Result.ok r ∧
      absG10 r = algebraMap F5 G10 (absF5 lo) ∧ (Canon5 lo → Canon10 r) := by
  refine ⟨⟨lo, quintic.Quintic.ZERO⟩, rfl, ?_, fun h => ⟨h, quintic_zero_correct.1⟩⟩
  simp [absG10, quintic_zero_correct.2]

theorem decic_from_m31_correct (v : m31.M31) :
    ∃ r, decic.Decic.from_m31 v = Result.ok r ∧
      absG10 r = algebraMap F5 G10 (algebraMap F F5 (absM31 v)) ∧
      (CanonM31 v → Canon10 r) := by
  obtain ⟨q, eq, rq, cq⟩ := quintic_from_m31_correct v
  refine ⟨⟨q, quintic.Quintic.ZERO⟩, ?_, ?_, fun hv => ⟨cq hv, quintic_zero_correct.1⟩⟩
  · simp only [decic.Decic.from_m31, eq, bind_ok]
  · simp [absG10, rq, quintic_zero_correct.2]

/-! ## Linear and scalar operations -/

/-- **`Decic::add`** computes addition in `G10 = F5[Y] / (Y^2 + 1)`. -/
theorem decic_add_correct (x y : decic.Decic) (hx : Canon10 x) (hy : Canon10 y) :
    ∃ z, decic.Decic.add x y = Result.ok z ∧ Canon10 z ∧ absG10 z = absG10 x + absG10 y := by
  obtain ⟨a, ea, ca, ra⟩ := quintic_add_correct x.lo y.lo hx.1 hy.1
  obtain ⟨b, eb, cb, rb⟩ := quintic_add_correct x.hi y.hi hx.2 hy.2
  refine ⟨⟨a, b⟩, by simp only [decic.Decic.add, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG10, ra, rb, map_add]; ring

/-- **`Decic::add_f`** adds an `F5` element to a `G10` element. -/
theorem decic_add_f_correct (x : decic.Decic) (y : quintic.Quintic) (hx : Canon10 x) (hy : Canon5 y) :
    ∃ z, decic.Decic.add_f x y = Result.ok z ∧ Canon10 z ∧
      absG10 z = absG10 x + algebraMap F5 G10 (absF5 y) := by
  obtain ⟨a, ea, ca, ra⟩ := quintic_add_correct x.lo y hx.1 hy
  refine ⟨⟨a, x.hi⟩, by simp only [decic.Decic.add_f, ea, bind_ok], ⟨ca, hx.2⟩, ?_⟩
  simp only [absG10, ra, map_add]; ring

/-- **`Decic::sub`** computes subtraction in `G10`. -/
theorem decic_sub_correct (x y : decic.Decic) (hx : Canon10 x) (hy : Canon10 y) :
    ∃ z, decic.Decic.sub x y = Result.ok z ∧ Canon10 z ∧ absG10 z = absG10 x - absG10 y := by
  obtain ⟨a, ea, ca, ra⟩ := quintic_sub_correct x.lo y.lo hx.1 hy.1
  obtain ⟨b, eb, cb, rb⟩ := quintic_sub_correct x.hi y.hi hx.2 hy.2
  refine ⟨⟨a, b⟩, by simp only [decic.Decic.sub, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG10, ra, rb, map_sub]; ring

/-- **`Decic::sub_f`** subtracts an `F5` element from a `G10` element. -/
theorem decic_sub_f_correct (x : decic.Decic) (y : quintic.Quintic) (hx : Canon10 x) (hy : Canon5 y) :
    ∃ z, decic.Decic.sub_f x y = Result.ok z ∧ Canon10 z ∧
      absG10 z = absG10 x - algebraMap F5 G10 (absF5 y) := by
  obtain ⟨a, ea, ca, ra⟩ := quintic_sub_correct x.lo y hx.1 hy
  refine ⟨⟨a, x.hi⟩, by simp only [decic.Decic.sub_f, ea, bind_ok], ⟨ca, hx.2⟩, ?_⟩
  simp only [absG10, ra, map_sub]; ring

/-- **`Decic::neg`** computes negation in `G10`. -/
theorem decic_neg_correct (x : decic.Decic) (hx : Canon10 x) :
    ∃ z, decic.Decic.neg x = Result.ok z ∧ Canon10 z ∧ absG10 z = -absG10 x := by
  obtain ⟨a, ea, ca, ra⟩ := quintic_neg_correct x.lo hx.1
  obtain ⟨b, eb, cb, rb⟩ := quintic_neg_correct x.hi hx.2
  refine ⟨⟨a, b⟩, by simp only [decic.Decic.neg, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG10, ra, rb, map_neg]; ring

/-- **`Decic::double`** computes `2 * x` in `G10`. -/
theorem decic_double_correct (x : decic.Decic) (hx : Canon10 x) :
    ∃ z, decic.Decic.double x = Result.ok z ∧ Canon10 z ∧ absG10 z = absG10 x + absG10 x := by
  obtain ⟨a, ea, ca, ra⟩ := quintic_double_correct x.lo hx.1
  obtain ⟨b, eb, cb, rb⟩ := quintic_double_correct x.hi hx.2
  refine ⟨⟨a, b⟩, by simp only [decic.Decic.double, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG10, ra, rb, map_add]; ring

/-- **`Decic::mul_m31`** scales a `G10` element by an `M31` scalar. -/
theorem decic_mul_m31_correct (x : decic.Decic) (y : m31.M31) (hx : Canon10 x) (hy : CanonM31 y) :
    ∃ z, decic.Decic.mul_m31 x y = Result.ok z ∧ Canon10 z ∧
      absG10 z = absG10 x * algebraMap F5 G10 (algebraMap F F5 (absM31 y)) := by
  obtain ⟨a, ea, ca, ra⟩ := quintic_mul_m31_correct x.lo y hx.1 hy
  obtain ⟨b, eb, cb, rb⟩ := quintic_mul_m31_correct x.hi y hx.2 hy
  refine ⟨⟨a, b⟩, by simp only [decic.Decic.mul_m31, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG10, ra, rb, map_mul]; ring

/-- **`Decic::mul_f`** scales a `G10` element by an `F5` element. -/
theorem decic_mul_f_correct (x : decic.Decic) (y : quintic.Quintic) (hx : Canon10 x) (hy : Canon5 y) :
    ∃ z, decic.Decic.mul_f x y = Result.ok z ∧ Canon10 z ∧
      absG10 z = absG10 x * algebraMap F5 G10 (absF5 y) := by
  obtain ⟨a, ea, ca, ra⟩ := quintic_mul_correct x.lo y hx.1 hy
  obtain ⟨b, eb, cb, rb⟩ := quintic_mul_correct x.hi y hx.2 hy
  refine ⟨⟨a, b⟩, by simp only [decic.Decic.mul_f, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG10, ra, rb, map_mul]; ring

/-- **`Decic::mul_f_add`** computes `x * y + w` for `x, w ∈ G10` and `y ∈ F5`. -/
theorem decic_mul_f_add_correct (x w : decic.Decic) (y : quintic.Quintic)
    (hx : Canon10 x) (hw : Canon10 w) (hy : Canon5 y) :
    ∃ z, decic.Decic.mul_f_add x y w = Result.ok z ∧ Canon10 z ∧
      absG10 z = absG10 x * algebraMap F5 G10 (absF5 y) + absG10 w := by
  obtain ⟨a, ea, ca, ra⟩ := quintic_mul_add_correct x.lo y w.lo hx.1 hy hw.1
  obtain ⟨b, eb, cb, rb⟩ := quintic_mul_add_correct x.hi y w.hi hx.2 hy hw.2
  refine ⟨⟨a, b⟩, by simp only [decic.Decic.mul_f_add, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG10, ra, rb, map_add, map_mul]; ring

/-! ## Karatsuba multiplication, fused multiply-add, squaring, and inversion -/

private theorem off3_mul : decic.Decic.mul.OFF3 = Result.ok 6442450941#u64 := by
  unfold decic.Decic.mul.OFF3 quintic.P_U64; rfl

private theorem p_cast_zero : ((p : ℕ) : F) = 0 := ZMod.natCast_self p

private theorem decic_lo_fit {u : U64} {a : F} (hu : Fits5 u lazyCap a)
    {v : U32} (hv : CanonM31 v) :
    Fits5 (U64.wrapping_sub (U64.wrapping_add u quintic.P_U64) (UScalar.cast .U64 v))
      (lazyCap + p) (a - absM31 v) := by
  have h1 := hu.1
  have h2 : v.val < p := hv
  have ha := add64s (a := u) (b := quintic.P_U64) (by rw [quintic_p64_val]; unfold lazyCap p at *; omega)
  rw [quintic_p64_val] at ha
  have hle : v.val ≤ u.val + p := by omega
  rw [Fits5, sub64s (by rw [ha, cast64]; exact hle), ha, cast64, Nat.cast_sub hle,
    Nat.cast_add, hu.2, p_cast_zero, add_zero]
  exact ⟨by omega, rfl⟩

private theorem decic_hi_fit {m : U64} {c : F} (hm : Fits5 m lazyCap c)
    {lo p1 : U32} (hlo : CanonM31 lo) (hp1 : CanonM31 p1) :
    Fits5 (U64.wrapping_sub (U64.wrapping_sub (U64.wrapping_add m 6442450941#u64) (UScalar.cast .U64 lo))
        (U64.wrapping_add (UScalar.cast .U64 p1) (UScalar.cast .U64 p1)))
      (lazyCap + 3 * p) (c - absM31 lo - (absM31 p1 + absM31 p1)) := by
  have h1 := hm.1
  have h2 : lo.val < p := hlo
  have h3 : p1.val < p := hp1
  have e3 : (6442450941#u64).val = 3 * p := rfl
  have hc3 : ((3 * p : ℕ) : F) = 0 := by rw [Nat.cast_mul, p_cast_zero, mul_zero]
  have ha := add64s (a := m) (b := 6442450941#u64) (by rw [e3]; unfold lazyCap p at *; omega)
  rw [e3] at ha
  have hl1 : lo.val ≤ m.val + 3 * p := by omega
  have hb := sub64s (a := U64.wrapping_add m 6442450941#u64) (b := UScalar.cast .U64 lo) (by rw [ha, cast64]; exact hl1)
  rw [ha, cast64] at hb
  have hd : (U64.wrapping_add (UScalar.cast .U64 p1) (UScalar.cast .U64 p1)).val = p1.val + p1.val := by
    rw [add64s (by rw [cast64]; unfold p at *; omega), cast64]
  have hl2 : p1.val + p1.val ≤ m.val + 3 * p - lo.val := by omega
  rw [Fits5, sub64s (by rw [hb, hd]; exact hl2), hb, hd, Nat.cast_sub hl2, Nat.cast_sub hl1,
    Nat.cast_add, Nat.cast_add, hm.2, hc3, add_zero]
  exact ⟨by omega, rfl⟩

private theorem shl1_u32_val (v : U32) (hv : CanonM31 v) :
    (U64.wrapping_shl (UScalar.cast .U64 v) 1#u32).val = 2 * v.val := by
  have hv' : v.val < p := hv
  have hbv : (U64.wrapping_shl (UScalar.cast .U64 v) 1#u32).val =
      ((UScalar.cast .U64 v).val * 2 ^ 1) % 2 ^ 64 := by
    change ((UScalar.cast .U64 v).bv <<< (1 % 64)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl
  rw [hbv, cast64]
  exact (Nat.mod_eq_of_lt (by unfold p at hv'; omega)).trans (by omega)

private theorem decic_s_fit {lo p1 w : U32} (hlo : CanonM31 lo) (hp1 : CanonM31 p1) (hw : CanonM31 w) :
    Fits5 (U64.wrapping_sub
        (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 lo) (U64.wrapping_shl (UScalar.cast .U64 p1) 1#u32))
          quintic.P_U64)
        (UScalar.cast .U64 w))
      (4 * p) (absM31 lo + 2 * absM31 p1 - absM31 w) := by
  have h1 : lo.val < p := hlo
  have h2 : p1.val < p := hp1
  have h3 : w.val < p := hw
  have hsh := shl1_u32_val p1 hp1
  have ha1 : (U64.wrapping_add (UScalar.cast .U64 lo) (U64.wrapping_shl (UScalar.cast .U64 p1) 1#u32)).val =
      lo.val + 2 * p1.val := by
    rw [add64s (by rw [cast64, hsh]; unfold p at *; omega), cast64, hsh]
  have ha2 : (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 lo)
      (U64.wrapping_shl (UScalar.cast .U64 p1) 1#u32)) quintic.P_U64).val =
      lo.val + 2 * p1.val + p := by
    rw [add64s (by rw [ha1, quintic_p64_val]; unfold p at *; omega), ha1, quintic_p64_val]
  have hle : w.val ≤ lo.val + 2 * p1.val + p := by omega
  rw [Fits5, sub64s (by rw [ha2, cast64]; exact hle), ha2, cast64, Nat.cast_sub hle,
    Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, p_cast_zero, add_zero]
  exact ⟨by omega, rfl⟩

private theorem decic_diff_fit {a b : U32} (ha : CanonM31 a) (hb : CanonM31 b) :
    Fits5 (U64.wrapping_sub (U64.wrapping_add (UScalar.cast .U64 a) quintic.P_U64) (UScalar.cast .U64 b))
      (2 * p) (absM31 a - absM31 b) := by
  have h1 : a.val < p := ha
  have h2 : b.val < p := hb
  have hadd : (U64.wrapping_add (UScalar.cast .U64 a) quintic.P_U64).val = a.val + p := by
    rw [add64s (by rw [cast64, quintic_p64_val]; unfold p at *; omega), cast64, quintic_p64_val]
  have hle : b.val ≤ a.val + p := by omega
  rw [Fits5, sub64s (by rw [hadd, cast64]; exact hle), hadd, cast64, Nat.cast_sub hle,
    Nat.cast_add, p_cast_zero, add_zero]
  exact ⟨by omega, rfl⟩

private theorem karatsuba_identity (a b c d : F5) :
    let j := algebraMap F5 G10
    j (a * c - b * d) + yG10 * j ((a + b) * (c + d) - (a * c - b * d) - (b * d + b * d)) =
      (j a + yG10 * j b) * (j c + yG10 * j d) := by
  simp only [map_sub, map_mul, map_add]
  linear_combination -(algebraMap F5 G10 b * algebraMap F5 G10 d) * yG10_sq

private theorem q5_make0 (a b c d e : U32) : q5Limb (Array.make 5#usize [a, b, c, d, e]) 0 = a := rfl
private theorem q5_make1 (a b c d e : U32) : q5Limb (Array.make 5#usize [a, b, c, d, e]) 1 = b := rfl
private theorem q5_make2 (a b c d e : U32) : q5Limb (Array.make 5#usize [a, b, c, d, e]) 2 = c := rfl
private theorem q5_make3 (a b c d e : U32) : q5Limb (Array.make 5#usize [a, b, c, d, e]) 3 = d := rfl
private theorem q5_make4 (a b c d e : U32) : q5Limb (Array.make 5#usize [a, b, c, d, e]) 4 = e := rfl

/-- **`Decic::mul`** computes multiplication in `G10 = F5[Y] / (Y^2 + 1)` via lazy Karatsuba. -/
theorem decic_mul_correct (x y : decic.Decic) (hx : Canon10 x) (hy : Canon10 y) :
    ∃ z, decic.Decic.mul x y = Result.ok z ∧ Canon10 z ∧ absG10 z = absG10 x * absG10 y := by
  obtain ⟨h, eh, ch, rh⟩ := quintic_mul_correct x.hi y.hi hx.2 hy.2
  obtain ⟨ch0, ch1, ch2, ch3, ch4⟩ := ch
  obtain ⟨l, el, a0, a1, a2, a3, a4, l0, l1, l2, l3, l4, rl⟩ := quintic_mul_lazy_correct x.lo y.lo hx.1 hy.1
  obtain ⟨p0, ep0, cp0, rp0⟩ := reduce_fit (decic_lo_fit l0 ch0)
  obtain ⟨p1, ep1, cp1, rp1⟩ := reduce_fit (decic_lo_fit l1 ch1)
  obtain ⟨p2, ep2, cp2, rp2⟩ := reduce_fit (decic_lo_fit l2 ch2)
  obtain ⟨p3, ep3, cp3, rp3⟩ := reduce_fit (decic_lo_fit l3 ch3)
  obtain ⟨p4, ep4, cp4, rp4⟩ := reduce_fit (decic_lo_fit l4 ch4)
  obtain ⟨u, eu, cu, ru⟩ := quintic_add_correct x.lo x.hi hx.1 hx.2
  obtain ⟨v, ev, cv, rv⟩ := quintic_add_correct y.lo y.hi hy.1 hy.2
  obtain ⟨m, em, d0, d1, d2, d3, d4, m0, m1, m2, m3, m4, rm⟩ := quintic_mul_lazy_correct u v cu cv
  obtain ⟨q0, eq0, cq0, rq0⟩ := reduce_fit (decic_hi_fit m0 cp0 ch0)
  obtain ⟨q1, eq1, cq1, rq1⟩ := reduce_fit (decic_hi_fit m1 cp1 ch1)
  obtain ⟨q2, eq2, cq2, rq2⟩ := reduce_fit (decic_hi_fit m2 cp2 ch2)
  obtain ⟨q3, eq3, cq3, rq3⟩ := reduce_fit (decic_hi_fit m3 cp3 ch3)
  obtain ⟨q4, eq4, cq4, rq4⟩ := reduce_fit (decic_hi_fit m4 cp4 ch4)
  refine ⟨⟨five p0 p1 p2 p3 p4, five q0 q1 q2 q3 q4⟩, ?_,
    ⟨⟨cp0, cp1, cp2, cp3, cp4⟩, ⟨cq0, cq1, cq2, cq3, cq4⟩⟩, ?_⟩
  · simp only [decic.Decic.mul, eh, el, eu, ev, em, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      q5_make0, q5_make1, q5_make2, q5_make3, q5_make4,
      off3_mul, cn_add64, cn_sub64, bind_lift, bind_ok,
      ep0, ep1, ep2, ep3, ep4, eq0, eq1, eq2, eq3, eq4, five]
  · have rh' : eval5 (absM31 (q5Limb h 0)) (absM31 (q5Limb h 1)) (absM31 (q5Limb h 2))
        (absM31 (q5Limb h 3)) (absM31 (q5Limb h 4)) = absF5 x.hi * absF5 y.hi := rh
    have rlo : absF5 (five p0 p1 p2 p3 p4) = absF5 x.lo * absF5 y.lo - absF5 x.hi * absF5 y.hi := by
      rw [abs_five, rp0, rp1, rp2, rp3, rp4, eval5_sub, rl, rh']
    have rhi : absF5 (five q0 q1 q2 q3 q4) =
        (absF5 x.lo + absF5 x.hi) * (absF5 y.lo + absF5 y.hi) -
          (absF5 x.lo * absF5 y.lo - absF5 x.hi * absF5 y.hi) -
          (absF5 x.hi * absF5 y.hi + absF5 x.hi * absF5 y.hi) := by
      rw [abs_five, rq0, rq1, rq2, rq3, rq4, eval5_sub, eval5_sub, eval5_add, rm, ru, rv,
        ← abs_five, rlo, rh']
    simp only [absG10, rlo, rhi]
    exact karatsuba_identity _ _ _ _

/-- **`Decic::mul_add`** computes `x * y + w` in `G10 = F5[Y] / (Y^2 + 1)`. -/
theorem decic_mul_add_correct (x y w : decic.Decic) (hx : Canon10 x) (hy : Canon10 y) (hw : Canon10 w) :
    ∃ z, decic.Decic.mul_add x y w = Result.ok z ∧ Canon10 z ∧ absG10 z = absG10 x * absG10 y + absG10 w := by
  obtain ⟨h, eh, ch, rh⟩ := quintic_mul_correct x.hi y.hi hx.2 hy.2
  obtain ⟨ch0, ch1, ch2, ch3, ch4⟩ := ch
  obtain ⟨l, el, a0, a1, a2, a3, a4, l0, l1, l2, l3, l4, rl⟩ := quintic_mul_lazy_correct x.lo y.lo hx.1 hy.1
  obtain ⟨wl0, wl1, wl2, wl3, wl4⟩ := hw.1
  obtain ⟨wh0, wh1, wh2, wh3, wh4⟩ := hw.2
  obtain ⟨p0, ep0, cp0, rp0⟩ := reduce_fit (sum_fit (decic_lo_fit l0 ch0) (limb_fit wl0) (by decide))
  obtain ⟨p1, ep1, cp1, rp1⟩ := reduce_fit (sum_fit (decic_lo_fit l1 ch1) (limb_fit wl1) (by decide))
  obtain ⟨p2, ep2, cp2, rp2⟩ := reduce_fit (sum_fit (decic_lo_fit l2 ch2) (limb_fit wl2) (by decide))
  obtain ⟨p3, ep3, cp3, rp3⟩ := reduce_fit (sum_fit (decic_lo_fit l3 ch3) (limb_fit wl3) (by decide))
  obtain ⟨p4, ep4, cp4, rp4⟩ := reduce_fit (sum_fit (decic_lo_fit l4 ch4) (limb_fit wl4) (by decide))
  obtain ⟨s0, es0, cs0, rs0⟩ := reduce_fit (decic_s_fit cp0 ch0 wl0)
  obtain ⟨s1, es1, cs1, rs1⟩ := reduce_fit (decic_s_fit cp1 ch1 wl1)
  obtain ⟨s2, es2, cs2, rs2⟩ := reduce_fit (decic_s_fit cp2 ch2 wl2)
  obtain ⟨s3, es3, cs3, rs3⟩ := reduce_fit (decic_s_fit cp3 ch3 wl3)
  obtain ⟨s4, es4, cs4, rs4⟩ := reduce_fit (decic_s_fit cp4 ch4 wl4)
  obtain ⟨u, eu, cu, ru⟩ := quintic_add_correct x.lo x.hi hx.1 hx.2
  obtain ⟨v, ev, cv, rv⟩ := quintic_add_correct y.lo y.hi hy.1 hy.2
  obtain ⟨m, em, d0, d1, d2, d3, d4, m0, m1, m2, m3, m4, rm⟩ := quintic_mul_lazy_correct u v cu cv
  obtain ⟨q0, eq0, cq0, rq0⟩ := reduce_fit (sum_fit (decic_lo_fit m0 cs0) (limb_fit wh0) (by decide))
  obtain ⟨q1, eq1, cq1, rq1⟩ := reduce_fit (sum_fit (decic_lo_fit m1 cs1) (limb_fit wh1) (by decide))
  obtain ⟨q2, eq2, cq2, rq2⟩ := reduce_fit (sum_fit (decic_lo_fit m2 cs2) (limb_fit wh2) (by decide))
  obtain ⟨q3, eq3, cq3, rq3⟩ := reduce_fit (sum_fit (decic_lo_fit m3 cs3) (limb_fit wh3) (by decide))
  obtain ⟨q4, eq4, cq4, rq4⟩ := reduce_fit (sum_fit (decic_lo_fit m4 cs4) (limb_fit wh4) (by decide))
  refine ⟨⟨five p0 p1 p2 p3 p4, five q0 q1 q2 q3 q4⟩, ?_,
    ⟨⟨cp0, cp1, cp2, cp3, cp4⟩, ⟨cq0, cq1, cq2, cq3, cq4⟩⟩, ?_⟩
  · simp only [decic.Decic.mul_add, eh, el, eu, ev, em, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      q5_make0, q5_make1, q5_make2, q5_make3, q5_make4,
      cn_add64, cn_sub64, bind_lift, bind_ok,
      ep0, ep1, ep2, ep3, ep4, es0, es1, es2, es3, es4, eq0, eq1, eq2, eq3, eq4, five]
  · have rh' : eval5 (absM31 (q5Limb h 0)) (absM31 (q5Limb h 1)) (absM31 (q5Limb h 2))
        (absM31 (q5Limb h 3)) (absM31 (q5Limb h 4)) = absF5 x.hi * absF5 y.hi := rh
    have rlo : absF5 (five p0 p1 p2 p3 p4) = absF5 x.lo * absF5 y.lo - absF5 x.hi * absF5 y.hi + absF5 w.lo := by
      rw [abs_five, rp0, rp1, rp2, rp3, rp4, eval5_add, eval5_sub, rl, rh']; rfl
    have rs_eq : absF5 (five s0 s1 s2 s3 s4) = absF5 x.lo * absF5 y.lo + absF5 x.hi * absF5 y.hi := by
      rw [abs_five, rs0, rs1, rs2, rs3, rs4, rp0, rp1, rp2, rp3, rp4]
      have hsub2 (a b c : F) : a - b + c + 2 * b - c = a + b := by ring
      simp only [hsub2, eval5_add, rl, rh']
    have rhi : absF5 (five q0 q1 q2 q3 q4) =
        (absF5 x.lo + absF5 x.hi) * (absF5 y.lo + absF5 y.hi) -
          (absF5 x.lo * absF5 y.lo + absF5 x.hi * absF5 y.hi) + absF5 w.hi := by
      rw [abs_five, rq0, rq1, rq2, rq3, rq4, eval5_add, eval5_sub, rm, ru, rv, ← abs_five, rs_eq]; rfl
    simp only [absG10, rlo, rhi, map_add, map_sub, map_mul]
    linear_combination -(algebraMap F5 G10 (absF5 x.hi) * algebraMap F5 G10 (absF5 y.hi)) * yG10_sq

/-- **`Decic::square`** computes `x^2` in `G10 = F5[Y] / (Y^2 + 1)`. -/
theorem decic_square_correct (x : decic.Decic) (hx : Canon10 x) :
    ∃ z, decic.Decic.square x = Result.ok z ∧ Canon10 z ∧ absG10 z = absG10 x ^ 2 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx.1
  obtain ⟨b0, b1, b2, b3, b4⟩ := hx.2
  obtain ⟨d0, ed0, cd0, rd0⟩ := reduce_fit (decic_diff_fit a0 b0)
  obtain ⟨d1, ed1, cd1, rd1⟩ := reduce_fit (decic_diff_fit a1 b1)
  obtain ⟨d2, ed2, cd2, rd2⟩ := reduce_fit (decic_diff_fit a2 b2)
  obtain ⟨d3, ed3, cd3, rd3⟩ := reduce_fit (decic_diff_fit a3 b3)
  obtain ⟨d4, ed4, cd4, rd4⟩ := reduce_fit (decic_diff_fit a4 b4)
  obtain ⟨s0, es0, cs0, rs0⟩ := reduce_fit (sum_fit (limb_fit a0) (limb_fit b0) (by decide))
  obtain ⟨s1, es1, cs1, rs1⟩ := reduce_fit (sum_fit (limb_fit a1) (limb_fit b1) (by decide))
  obtain ⟨s2, es2, cs2, rs2⟩ := reduce_fit (sum_fit (limb_fit a2) (limb_fit b2) (by decide))
  obtain ⟨s3, es3, cs3, rs3⟩ := reduce_fit (sum_fit (limb_fit a3) (limb_fit b3) (by decide))
  obtain ⟨s4, es4, cs4, rs4⟩ := reduce_fit (sum_fit (limb_fit a4) (limb_fit b4) (by decide))
  let diff := five d0 d1 d2 d3 d4
  let sum := five s0 s1 s2 s3 s4
  have cdiff : Canon5 diff := ⟨cd0, cd1, cd2, cd3, cd4⟩
  have csum : Canon5 sum := ⟨cs0, cs1, cs2, cs3, cs4⟩
  obtain ⟨lo, elo, clo, rlo⟩ := quintic_mul_correct diff sum cdiff csum
  obtain ⟨hi, ehi, chi, rhi⟩ := quintic_mul_double_correct x.lo x.hi hx.1 hx.2
  refine ⟨⟨lo, hi⟩, ?_, ⟨clo, chi⟩, ?_⟩
  · dsimp only [diff, sum, five] at elo
    simp only [decic.Decic.square, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      cn_add64, cn_sub64, bind_lift, bind_ok,
      ed0, ed1, ed2, ed3, ed4, es0, es1, es2, es3, es4, elo, ehi]
  · have rdiff : absF5 diff = absF5 x.lo - absF5 x.hi := by
      rw [abs_five, rd0, rd1, rd2, rd3, rd4, eval5_sub]; rfl
    have rsum : absF5 sum = absF5 x.lo + absF5 x.hi := by
      rw [abs_five, rs0, rs1, rs2, rs3, rs4, eval5_add]; rfl
    simp only [absG10, rlo, rdiff, rsum, rhi, map_mul, map_sub, map_add, map_ofNat]
    linear_combination -(algebraMap F5 G10 (absF5 x.hi) ^ 2) * yG10_sq

private theorem f5_sum_sq_eq_zero {a b : F5} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, sq_eq_zero_iff] at h
    exact ⟨h, rfl⟩
  · exfalso
    apply den_f5_ne_zero (a / b)
    have hdiv : (a / b) ^ 2 + 1 = (a ^ 2 + b ^ 2) / b ^ 2 := by field_simp [hb]
    rw [hdiv, h, zero_div]

private theorem norm_g10_zero_iff (x : decic.Decic) :
    absF5 x.lo ^ 2 + absF5 x.hi ^ 2 = 0 ↔ absG10 x = 0 := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := f5_sum_sq_eq_zero h
    simp [absG10, ha, hb]
  · intro h
    have hprod : algebraMap F5 G10 (absF5 x.lo ^ 2 + absF5 x.hi ^ 2) =
        absG10 x * (algebraMap F5 G10 (absF5 x.lo) - yG10 * algebraMap F5 G10 (absF5 x.hi)) := by
      simp only [absG10, map_add, map_pow]
      linear_combination (algebraMap F5 G10 (absF5 x.hi) ^ 2) * yG10_sq
    rw [h, zero_mul] at hprod
    exact (algebraMap F5 G10).injective (hprod.trans (map_zero _).symm)

private theorem six_fit_2p {x : U64} {a : F} (hx : Fits5 x 4294967292 a) :
    Fits5 (U64.wrapping_mul 6#u64 x) 25769803752 (6 * a) := by
  have h := hx.1
  have e : (6#u64).val = 6 := rfl
  rw [Fits5, mul64s (by rw [e]; omega), e, Nat.cast_mul, hx.2, Nat.cast_ofNat]
  exact ⟨by omega, rfl⟩

/-- **`sum_of_squares`** computes `a^2 + b^2` in `F5 = F[X] / (X^5 - X - 6)`. -/
theorem sum_of_squares_correct (a b : quintic.Quintic) (ha : Canon5 a) (hb : Canon5 b) :
    ∃ z, decic.sum_of_squares a b = Result.ok z ∧ Canon5 z ∧ absF5 z = absF5 a ^ 2 + absF5 b ^ 2 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4⟩ := hb
  have t5a := sum_fit (product_fit a1 a4) (product_fit a2 a3) (by decide)
  have t5b := sum_fit (product_fit b1 b4) (product_fit b2 b3) (by decide)
  have c5 := sum_fit (fold_fit_p (self_add_fit t5a (by decide))) (fold_fit_p (self_add_fit t5b (by decide))) (by decide)
  have c6 := sum_fit
    (fold_fit_p (sum_fit (self_add_fit (product_fit a2 a4) (by decide)) (product_fit a3 a3) (by decide)))
    (fold_fit_p (sum_fit (self_add_fit (product_fit b2 b4) (by decide)) (product_fit b3 b3) (by decide)))
    (by decide)
  have c7 := fold_fit_p (self_add_fit (sum_fit (product_fit a3 a4) (product_fit b3 b4) (by decide)) (by decide))
  have c8 := fold_fit_p (sum_fit (product_fit a4 a4) (product_fit b4 b4) (by decide))
  obtain ⟨r0, er0, cr0, vr0⟩ := reduce_fit (sum_fit (sum_fit (product_fit a0 a0) (product_fit b0 b0) (by decide))
    (six_fit_2p c5) (by decide))
  have t1 := sum_fit (product_fit a0 a1) (product_fit b0 b1) (by decide)
  obtain ⟨r1, er1, cr1, vr1⟩ := reduce_fit (sum_fit (sum_fit (self_add_fit t1 (by decide)) c5 (by decide))
    (six_fit_2p c6) (by decide))
  have t2a := fold_fit_p (sum_fit (self_add_fit (product_fit a0 a2) (by decide)) (product_fit a1 a1) (by decide))
  obtain ⟨r2, er2, cr2, vr2⟩ := reduce_fit (sum_fit (sum_fit (sum_fit (sum_fit t2a
    (self_add_fit (product_fit b0 b2) (by decide)) (by decide)) (product_fit b1 b1) (by decide))
    c6 (by decide)) (six_fit_p c7) (by decide))
  have t3a := fold_fit_p (self_add_fit (sum_fit (product_fit a0 a3) (product_fit a1 a2) (by decide)) (by decide))
  have t3b := self_add_fit (sum_fit (product_fit b0 b3) (product_fit b1 b2) (by decide)) (by decide)
  obtain ⟨r3, er3, cr3, vr3⟩ := reduce_fit (sum_fit (sum_fit (sum_fit t3a t3b (by decide)) c7 (by decide))
    (six_fit_p c8) (by decide))
  have t4a := fold_fit_p (self_add_fit (sum_fit (product_fit a0 a4) (product_fit a1 a3) (by decide)) (by decide))
  have t4b := fold_fit_p (self_add_fit (sum_fit (product_fit b0 b4) (product_fit b1 b3) (by decide)) (by decide))
  obtain ⟨r4, er4, cr4, vr4⟩ := reduce_fit (sum_fit (sum_fit (sum_fit (sum_fit t4a t4b (by decide))
    (product_fit a2 a2) (by decide)) (product_fit b2 b2) (by decide)) c8 (by decide))
  refine ⟨five r0 r1 r2 r3 r4, ?_, ⟨cr0, cr1, cr2, cr3, cr4⟩, ?_⟩
  · simp only [wide5] at er0 er1 er2 er3 er4
    simp only [decic.sum_of_squares, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      bind_ok, bind_lift, cn_add64, cn_mul64, rem_p_eq, er0, er1, er2, er3, er4, five]
  · rw [abs_five, vr0, vr1, vr2, vr3, vr4, absF5, absF5, ← eval5_square, ← eval5_square, ← eval5_add]
    congr 1 <;> ring

/-- **`Decic::try_inv`** computes the exact multiplicative inverse in `G10 = F5[Y] / (Y^2 + 1)`. -/
theorem decic_try_inv_correct (x : decic.Decic) (hx : Canon10 x) :
    ∃ r, decic.Decic.try_inv x = Result.ok r ∧
      (r = none ↔ absG10 x = 0) ∧
      (∀ z, r = some z → Canon10 z ∧ absG10 z = (absG10 x)⁻¹) := by
  obtain ⟨norm, enorm, cnorm, rnorm⟩ := sum_of_squares_correct x.lo x.hi hx.1 hx.2
  obtain ⟨oi, eoi, hnone, hsome⟩ := inv_f_correct norm cnorm
  cases oi with
  | none =>
    have hn0 : absF5 x.lo ^ 2 + absF5 x.hi ^ 2 = 0 := rnorm ▸ hnone.mp rfl
    have hx0 : absG10 x = 0 := (norm_g10_zero_iff x).mp hn0
    refine ⟨none, ?_, by simp [hx0], by simp⟩
    simp only [decic.Decic.try_inv, enorm, eoi, bind_ok]
  | some invNorm =>
    have hnnz : absF5 norm ≠ 0 := fun h => by
      have := hnone.mpr h; contradiction
    have hxnz : absG10 x ≠ 0 := fun h => hnnz (rnorm.trans ((norm_g10_zero_iff x).mpr h))
    obtain ⟨cinv, rinv⟩ := hsome invNorm rfl
    obtain ⟨lo, elo, clo, rlo⟩ := quintic_mul_correct x.lo invNorm hx.1 cinv
    obtain ⟨hi0, ehi0, chi0, rhi0⟩ := quintic_mul_correct x.hi invNorm hx.2 cinv
    obtain ⟨hi, ehi, chi, rhi⟩ := quintic_neg_correct hi0 chi0
    refine ⟨some ⟨lo, hi⟩, ?_, by simp [hxnz], ?_⟩
    · simp only [decic.Decic.try_inv, enorm, eoi, bind_ok, elo, ehi0, ehi]
    · intro z hz
      cases hz
      refine ⟨⟨clo, chi⟩, ?_⟩
      apply eq_inv_of_mul_eq_one_right
      have hmul : absG10 x * absG10 ⟨lo, hi⟩ =
          algebraMap F5 G10 ((absF5 x.lo ^ 2 + absF5 x.hi ^ 2) * (absF5 norm)⁻¹) := by
        simp only [absG10, rlo, rhi, rhi0, rinv, map_mul, map_neg, map_add, map_pow]
        linear_combination -(algebraMap F5 G10 (absF5 x.hi) ^ 2 * algebraMap F5 G10 (absF5 norm)⁻¹) * yG10_sq
      rw [hmul, ← rnorm, mul_inv_cancel₀ hnnz, map_one]

/-! ## `DenseDotGF` accumulator -/

/-- Invariant for `DenseDotGF` after `n` pushed `G10 × F5` products. -/
def DenseDotGFInv (d : decic.DenseDotGF) (n : ℕ) (v : G10) : Prop :=
  ∃ vlo vhi : F5, DenseDotInv d.lo n vlo ∧ DenseDotInv d.hi n vhi ∧
    algebraMap F5 G10 vlo + yG10 * algebraMap F5 G10 vhi = v

theorem dense_dot_gf_new_correct :
    ∃ d, decic.DenseDotGF.new = Result.ok d ∧ DenseDotGFInv d 0 0 := by
  obtain ⟨dd, edd, hdd⟩ := dense_dot_new_correct
  refine ⟨⟨dd, dd⟩, ?_, 0, 0, hdd, hdd, by simp⟩
  simp only [decic.DenseDotGF.new, edd, bind_ok]

theorem dense_dot_gf_push_correct {d : decic.DenseDotGF} {n : ℕ} {v : G10}
    (hd : DenseDotGFInv d n v) (room : (n + 1) * cap5 < 18446744073709551616)
    {g : decic.Decic} {f : quintic.Quintic} (hg : Canon10 g) (hf : Canon5 f) :
    ∃ t, decic.DenseDotGF.push d g f = Result.ok t ∧
      DenseDotGFInv t (n + 1) (v + absG10 g * algebraMap F5 G10 (absF5 f)) := by
  obtain ⟨vlo, vhi, hlo, hhi, hv⟩ := hd
  obtain ⟨tlo, elo, htlo⟩ := dense_dot_push_correct hlo room hg.1 hf
  obtain ⟨thi, ehi, hthi⟩ := dense_dot_push_correct hhi room hg.2 hf
  refine ⟨⟨tlo, thi⟩, ?_, _, _, htlo, hthi, ?_⟩
  · simp only [decic.DenseDotGF.push, elo, ehi, bind_ok]
  · simp only [map_add, map_mul, ← hv, absG10]; ring

theorem dense_dot_gf_finish_correct {d : decic.DenseDotGF} {n : ℕ} {v : G10}
    (hd : DenseDotGFInv d n v) :
    ∃ z, decic.DenseDotGF.finish d = Result.ok z ∧ Canon10 z ∧ absG10 z = v := by
  obtain ⟨vlo, vhi, hlo, hhi, hv⟩ := hd
  obtain ⟨zlo, elo, clo, rlo⟩ := dense_dot_finish_correct d.lo
  obtain ⟨zhi, ehi, chi, rhi⟩ := dense_dot_finish_correct d.hi
  refine ⟨⟨zlo, zhi⟩, ?_, ⟨clo, chi⟩, ?_⟩
  · simp only [decic.DenseDotGF.finish, elo, ehi, bind_ok]
  · simp only [absG10, rlo, rhi, hlo.2, hhi.2, hv]

/-! ## Byte codecs and samplers -/

/-- **`Decic::from_le_bytes`** returns `None` if the slice length is not 40; otherwise it
decodes ten little-endian `u32` words into `(lo, hi)` and accepts them without reduction
iff all ten are `< p`. -/
theorem decic_from_le_bytes_correct (b : Slice U8) :
    decic.Decic.from_le_bytes b = .ok (
      if b.val.length = 40 then
        let l := fun k => core.num.U32.from_le_bytes (Array.make 4#usize
          [b.val.getD (4 * k) default, b.val.getD (4 * k + 1) default,
           b.val.getD (4 * k + 2) default, b.val.getD (4 * k + 3) default])
        if ((l 0).val < p ∧ (l 1).val < p ∧ (l 2).val < p ∧ (l 3).val < p ∧ (l 4).val < p) ∧
           ((l 5).val < p ∧ (l 6).val < p ∧ (l 7).val < p ∧ (l 8).val < p ∧ (l 9).val < p) then
          some { lo := Array.make 5#usize [l 0, l 1, l 2, l 3, l 4],
                 hi := Array.make 5#usize [l 5, l 6, l 7, l 8, l 9] }
        else none
      else none) := by
  unfold decic.Decic.from_le_bytes
  have hne : (Slice.len b != 40#usize) = decide (b.val.length ≠ 40) := by
    simp only [bne]
    have : Slice.len b = 40#usize ↔ b.val.length = 40 := by
      constructor
      · intro h; have := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length] using this
      · intro h; apply UScalar.val_eq_imp; simpa [Slice.len_val, Slice.length] using h
    by_cases hb : b.val.length = 40 <;> simp [this, hb]
  by_cases hlen : b.val.length = 40
  · have h20 : (20#usize : Usize) ≤ Slice.len b := by
      change (20#usize).val ≤ (Slice.len b).val
      rw [Slice.len_val, Slice.length, hlen]; decide
    have h40 : (40#usize : Usize) ≤ Slice.len b := by
      change (40#usize).val ≤ (Slice.len b).val
      rw [Slice.len_val, Slice.length, hlen]; decide
    have hs0 : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) b { «end» := 20#usize } =
        .ok (Slice.from (b.val.slice 0 20) (by scalar_tac)) := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
        Slice.length, hlen]
      simp
    have hs1 : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8) b { start := 20#usize, «end» := 40#usize } =
        .ok (Slice.from (b.val.slice 20 40) (by scalar_tac)) := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
        Slice.length, hlen]
      simp
    set s0 := Slice.from (b.val.slice 0 20) (by scalar_tac)
    set s1 := Slice.from (b.val.slice 20 40) (by scalar_tac)
    have ls0 : s0.val.length = 20 := by
      simp only [s0, Slice.from_val, slice_list_len b.val 0 20 (by decide) (by omega)]
    have ls1 : s1.val.length = 20 := by
      simp only [s1, Slice.from_val, slice_list_len b.val 20 40 (by decide) (by omega)]
    have gs0 : ∀ j < 20, s0.val.getD j default = b.val.getD j default := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by omega : j < s0.val.length),
        List.getD_eq_getElem _ _ (by omega : j < b.val.length)]
      simp [s0, List.slice, List.getElem_take]
    have gs1 : ∀ j < 20, s1.val.getD j default = b.val.getD (20 + j) default := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by omega : j < s1.val.length),
        List.getD_eq_getElem _ _ (by omega : 20 + j < b.val.length)]
      simp [s1, List.slice, List.getElem_take, List.getElem_drop]
    have hq0 : quintic.Quintic.from_le_bytes s0 = .ok (
        let l := fun k => core.num.U32.from_le_bytes (Array.make 4#usize
          [b.val.getD (4 * k) default, b.val.getD (4 * k + 1) default,
           b.val.getD (4 * k + 2) default, b.val.getD (4 * k + 3) default])
        if (l 0).val < p ∧ (l 1).val < p ∧ (l 2).val < p ∧ (l 3).val < p ∧ (l 4).val < p then
          some (Array.make 5#usize [l 0, l 1, l 2, l 3, l 4])
        else none) := by
      rw [quintic_from_le_bytes_correct s0]
      simp only [ls0, ↓reduceIte]
      have hg : ∀ k < 5,
          [s0.val.getD (4 * k) default, s0.val.getD (4 * k + 1) default,
           s0.val.getD (4 * k + 2) default, s0.val.getD (4 * k + 3) default] =
          [b.val.getD (4 * k) default, b.val.getD (4 * k + 1) default,
           b.val.getD (4 * k + 2) default, b.val.getD (4 * k + 3) default] := by
        intro k hk
        rw [gs0 (4 * k) (by omega), gs0 (4 * k + 1) (by omega),
          gs0 (4 * k + 2) (by omega), gs0 (4 * k + 3) (by omega)]
      simp only [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]
    have hq1 : quintic.Quintic.from_le_bytes s1 = .ok (
        let l := fun k => core.num.U32.from_le_bytes (Array.make 4#usize
          [b.val.getD (4 * k) default, b.val.getD (4 * k + 1) default,
           b.val.getD (4 * k + 2) default, b.val.getD (4 * k + 3) default])
        if (l 5).val < p ∧ (l 6).val < p ∧ (l 7).val < p ∧ (l 8).val < p ∧ (l 9).val < p then
          some (Array.make 5#usize [l 5, l 6, l 7, l 8, l 9])
        else none) := by
      rw [quintic_from_le_bytes_correct s1]
      simp only [ls1, ↓reduceIte]
      have hg : ∀ k < 5,
          [s1.val.getD (4 * k) default, s1.val.getD (4 * k + 1) default,
           s1.val.getD (4 * k + 2) default, s1.val.getD (4 * k + 3) default] =
          [b.val.getD (4 * (k + 5)) default, b.val.getD (4 * (k + 5) + 1) default,
           b.val.getD (4 * (k + 5) + 2) default, b.val.getD (4 * (k + 5) + 3) default] := by
        intro k hk
        rw [gs1 (4 * k) (by omega), gs1 (4 * k + 1) (by omega),
          gs1 (4 * k + 2) (by omega), gs1 (4 * k + 3) (by omega)]
        simp only [show 20 + 4 * k = 4 * (k + 5) by omega,
          show 20 + (4 * k + 1) = 4 * (k + 5) + 1 by omega,
          show 20 + (4 * k + 2) = 4 * (k + 5) + 2 by omega,
          show 20 + (4 * k + 3) = 4 * (k + 5) + 3 by omega]
      simp only [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]
    have hne_f : (Slice.len b != 40#usize) = false := by rw [hne, hlen]; decide
    let l := fun k => core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val.getD (4 * k) default, b.val.getD (4 * k + 1) default,
       b.val.getD (4 * k + 2) default, b.val.getD (4 * k + 3) default])
    simp only [hne_f, hlen, Bool.false_eq_true, ↓reduceIte, hs0, bind_ok, hq0]
    by_cases c0 : (l 0).val < p ∧ (l 1).val < p ∧ (l 2).val < p ∧ (l 3).val < p ∧ (l 4).val < p
    · dsimp only [l] at c0
      simp only [c0, ↓reduceIte, true_and, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        bind_ok, hs1, hq1]
      by_cases c1 : (l 5).val < p ∧ (l 6).val < p ∧ (l 7).val < p ∧ (l 8).val < p ∧ (l 9).val < p
      · dsimp only [l] at c1
        simp only [c1, and_self, ↓reduceIte, bind_ok]
      · dsimp only [l] at c1
        simp only [c1, ↓reduceIte,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, bind_ok]
    · dsimp only [l] at c0
      simp only [c0, ↓reduceIte, false_and, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, bind_ok]
  · simp [hne, hlen]

/-- **`Decic::to_le_bytes`** encodes `lo` followed by `hi` as 40 little-endian bytes. -/
theorem decic_to_le_bytes_correct (x : decic.Decic) :
    ∃ bs : Array U8 40#usize, decic.Decic.to_le_bytes x = .ok bs ∧
      ∃ blo bhi : Array U8 20#usize,
        quintic.Quintic.to_le_bytes x.lo = .ok blo ∧
        quintic.Quintic.to_le_bytes x.hi = .ok bhi ∧
        bs.val = blo.val ++ bhi.val := by
  obtain ⟨blo, hlo, _⟩ := quintic_to_le_bytes_correct x.lo
  obtain ⟨bhi, hhi, _⟩ := quintic_to_le_bytes_correct x.hi
  let out0 := Array.repeat 40#usize 0#u8
  obtain ⟨sl0, bk0, him0, hc0, hv0⟩ := array_index_mut_copy_range_to out0 blo 20#usize (by decide) (by decide)
  let out1 := bk0 (Array.to_slice blo)
  obtain ⟨sl1, bk1, him1, hc1, hv1⟩ := array_index_mut_copy_range out1 bhi 20#usize 40#usize (by decide) (by decide) (by decide)
  let out2 := bk1 (Array.to_slice bhi)
  refine ⟨out2, ?_, blo, bhi, hlo, hhi, ?_⟩
  · have h1 :
        (do
          let (s3, index_mut_back1) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out1 { start := 20#usize, «end» := 40#usize }
          let a1 ← quintic.Quintic.to_le_bytes x.hi
          let s4 ← lift (Array.to_slice a1)
          let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
          ok (index_mut_back1 s5)) = .ok out2 := by
      rw [him1]; refine (Aeneas.Std.bind_ok _ _).trans ?_
      rw [hhi]; refine (Aeneas.Std.bind_ok _ _).trans ((bind_lift _ _).trans ?_)
      rw [hc1]; exact Aeneas.Std.bind_ok _ _
    have h0 :
        (do
          let (s, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice U8)) out0 { «end» := 20#usize }
          let a ← quintic.Quintic.to_le_bytes x.lo
          let s1 ← lift (Array.to_slice a)
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
          let out1 := index_mut_back s2
          let (s3, index_mut_back1) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8)) out1 { start := 20#usize, «end» := 40#usize }
          let a1 ← quintic.Quintic.to_le_bytes x.hi
          let s4 ← lift (Array.to_slice a1)
          let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
          ok (index_mut_back1 s5)) = .ok out2 := by
      rw [him0]; refine (Aeneas.Std.bind_ok _ _).trans ?_
      rw [hlo]; refine (Aeneas.Std.bind_ok _ _).trans ((bind_lift _ _).trans ?_)
      rw [hc0]; exact (Aeneas.Std.bind_ok _ _).trans h1
    exact h0
  · have llo : blo.val.length = 20 := blo.property
    have lhi : bhi.val.length = 20 := bhi.property
    have l0 : out0.val.length = 40 := out0.property
    have l1 : out1.val.length = 40 := out1.property
    have e1 : out1.val = blo.val ++ out0.val.drop 20 := by
      have : out1.val = out0.val.setSlice! 0 blo.val := hv0
      rw [this, list_setSlice!_eq _ _ _ (by omega)]; simp [llo]
    have e2 : out2.val = blo.val ++ bhi.val := by
      have : out2.val = out1.val.setSlice! 20 bhi.val := hv1
      rw [this, list_setSlice!_eq _ _ _ (by omega), e1, lhi]
      rw [List.take_left' llo, List.drop_eq_nil_of_le (by simp [llo, l0])]
      simp
    exact e2

/-- **`Decic::from_le_bytes` inverts `Decic::to_le_bytes`** on canonical elements. -/
theorem decic_bytes_roundtrip (x : decic.Decic) (hx : Canon10 x) :
    ∃ bs : Array U8 40#usize, decic.Decic.to_le_bytes x = .ok bs ∧
      decic.Decic.from_le_bytes bs.to_slice = .ok (some x) := by
  obtain ⟨bs, hto, blo, bhi, hlo, hhi, hbs⟩ := decic_to_le_bytes_correct x
  obtain ⟨blo', hlo', hrt_lo⟩ := quintic_bytes_roundtrip x.lo hx.1
  obtain ⟨bhi', hhi', hrt_hi⟩ := quintic_bytes_roundtrip x.hi hx.2
  have eqlo : blo = blo' := by simpa using hlo.symm.trans hlo'
  have eqhi : bhi = bhi' := by simpa using hhi.symm.trans hhi'
  subst eqlo; subst eqhi
  refine ⟨bs, hto, ?_⟩
  unfold decic.Decic.from_le_bytes
  have hlen : bs.to_slice.val.length = 40 := by simp [Array.to_slice, bs.property]
  have hne : (Slice.len bs.to_slice != 40#usize) = false := by
    simp only [bne, beq_iff_eq, Bool.not_eq_false']
    apply UScalar.val_eq_imp; simp
  have hs0 : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) bs.to_slice { «end» := 20#usize } =
      .ok blo.to_slice := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
      Slice.length, hlen]
    have h20 : (20#usize).val ≤ 40 := by decide
    simp only [h20, ↓reduceIte, Result.ok.injEq]
    apply Aeneas.Std.Slice.ext
    simp only [Slice.from_val, Array.to_slice, hbs, List.slice, List.drop_zero]
    have hl : (20#usize).val - 0 = blo.val.length := by rw [blo.property]; rfl
    rw [hl, List.take_left]
  have hs1 : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) bs.to_slice { start := 20#usize, «end» := 40#usize } =
      .ok bhi.to_slice := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
      Slice.length, hlen]
    have h1 : (20#usize : Usize) ≤ 40#usize := by decide
    have h2 : (40#usize).val ≤ 40 := by decide
    simp only [h1, h2, and_self, ↓reduceIte, Result.ok.injEq]
    apply Aeneas.Std.Slice.ext
    simp only [Slice.from_val, Array.to_slice, hbs, List.slice,
      List.drop_left' blo.property]
    rw [List.take_of_length_le (by rw [bhi.property]; decide)]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hs0, bind_ok, hrt_lo,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, hs1, hrt_hi]

/-- **`decic::ordinary_sample_g`** never panics on any pair of 32-byte blocks and returns the
canonical `Decic` whose `(lo, hi)` components have base-`p` values
`leVal block0.val % p ^ 5` and `leVal block1.val % p ^ 5`. -/
theorem ordinary_sample_g_correct (block0 block1 : Array U8 32#usize) :
    ∃ d : decic.Decic, decic.ordinary_sample_g block0 block1 = .ok d ∧
      Canon10 d ∧
      baseP d.lo = leVal block0.val % p ^ 5 ∧
      baseP d.hi = leVal block1.val % p ^ 5 := by
  obtain ⟨q0, hq0, hc0, hb0⟩ := ordinary_sample_f_correct block0
  obtain ⟨q1, hq1, hc1, hb1⟩ := ordinary_sample_f_correct block1
  refine ⟨{ lo := q0, hi := q1 }, ?_, ⟨hc0, hc1⟩, hb0, hb1⟩
  simp only [decic.ordinary_sample_g, hq0, hq1, bind_ok]

/-- **`decic::gamma_sample_g`** never panics on any pair of 32-byte blocks and returns a
canonical nonzero `Decic` whose `lo` component has base-`p` value
`leVal block0.val % (p ^ 5 - 1) + 1` (hence nonzero) and whose `hi` component has base-`p`
value `leVal block1.val % p ^ 5`. -/
theorem gamma_sample_g_correct (block0 block1 : Array U8 32#usize) :
    ∃ d : decic.Decic, decic.gamma_sample_g block0 block1 = .ok d ∧
      Canon10 d ∧ absG10 d ≠ 0 ∧
      baseP d.lo = leVal block0.val % (p ^ 5 - 1) + 1 ∧
      baseP d.hi = leVal block1.val % p ^ 5 := by
  obtain ⟨q0, hq0, hc0, hnz0, hb0⟩ := gamma_sample_f_correct block0
  obtain ⟨q1, hq1, hc1, hb1⟩ := ordinary_sample_f_correct block1
  refine ⟨{ lo := q0, hi := q1 }, ?_, ⟨hc0, hc1⟩, ?_, hb0, hb1⟩
  · simp only [decic.gamma_sample_g, hq0, hq1, bind_ok]
  · intro hz
    have hnorm : absF5 q0 ^ 2 + absF5 q1 ^ 2 = 0 := (norm_g10_zero_iff { lo := q0, hi := q1 }).mpr hz
    exact hnz0 (f5_sum_sq_eq_zero hnorm).1

#print axioms decic_irreducible
#print axioms card_g10
#print axioms decic_zero_correct
#print axioms decic_one_correct
#print axioms decic_y_correct
#print axioms decic_new_correct
#print axioms decic_lo_correct
#print axioms decic_hi_correct
#print axioms decic_from_f_correct
#print axioms decic_from_m31_correct
#print axioms decic_add_correct
#print axioms decic_add_f_correct
#print axioms decic_sub_correct
#print axioms decic_sub_f_correct
#print axioms decic_neg_correct
#print axioms decic_double_correct
#print axioms decic_mul_m31_correct
#print axioms decic_mul_f_correct
#print axioms decic_mul_f_add_correct
#print axioms decic_mul_correct
#print axioms decic_mul_add_correct
#print axioms decic_square_correct
#print axioms sum_of_squares_correct
#print axioms decic_try_inv_correct
#print axioms dense_dot_gf_new_correct
#print axioms dense_dot_gf_push_correct
#print axioms dense_dot_gf_finish_correct
#print axioms decic_from_le_bytes_correct
#print axioms decic_to_le_bytes_correct
#print axioms decic_bytes_roundtrip
#print axioms ordinary_sample_g_correct
#print axioms gamma_sample_g_correct

end SolmathFields.Correct
