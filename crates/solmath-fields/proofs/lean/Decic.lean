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

private theorem off64_mul : decic.Decic.mul.OFF64 = Result.ok 137438953408#u64 := by
  unfold decic.Decic.mul.OFF64 quintic.P_U64; rfl

private theorem off128_mul : decic.Decic.mul.OFF128 = Result.ok 274877906816#u64 := by
  unfold decic.Decic.mul.OFF128 quintic.P_U64; rfl

private theorem off64_mul_add : decic.Decic.mul_add.OFF64 = Result.ok 137438953408#u64 := by
  unfold decic.Decic.mul_add.OFF64 quintic.P_U64; rfl

private theorem off128_mul_add : decic.Decic.mul_add.OFF128 = Result.ok 274877906816#u64 := by
  unfold decic.Decic.mul_add.OFF128 quintic.P_U64; rfl

private theorem low_fit {x y : U64} {a b : F} (hx : Fits5 x cap5 a) (hy : Fits5 y cap5 b) :
    Fits5 (U64.wrapping_sub (U64.wrapping_add x 137438953408#u64) y) 274877906816 (a - b) := by
  have e : (137438953408#u64).val = cap5 := rfl
  have hc : (cap5 : F) = 0 := by
    change ((64 * p : ℕ) : F) = 0
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have h := hx.1; have h' := hy.1
  have ha := add64s (a := x) (b := 137438953408#u64) (by rw [e]; unfold cap5 at *; omega)
  rw [e] at ha
  have hl : y.val ≤ x.val + cap5 := by omega
  rw [Fits5, sub64s (by rw [ha]; exact hl), ha, Nat.cast_sub hl, Nat.cast_add,
    hx.2, hy.2, hc, add_zero]
  exact ⟨by unfold cap5 at *; omega, rfl⟩

private theorem high_fit {x y z : U64} {a b c : F}
    (hx : Fits5 x cap5 a) (hy : Fits5 y cap5 b) (hz : Fits5 z cap5 c) :
    Fits5 (U64.wrapping_sub (U64.wrapping_sub (U64.wrapping_add x 274877906816#u64) y) z)
      412316860224 (a - b - c) := by
  have e : (274877906816#u64).val = 2 * cap5 := rfl
  have hc : ((2 * cap5 : ℕ) : F) = 0 := by
    change ((128 * p : ℕ) : F) = 0
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have h := hx.1; have h' := hy.1; have h'' := hz.1
  have ha := add64s (a := x) (b := 274877906816#u64) (by rw [e]; unfold cap5 at *; omega)
  rw [e] at ha
  have hl : y.val ≤ x.val + 2 * cap5 := by omega
  have hm : z.val ≤ x.val + 2 * cap5 - y.val := by omega
  have hb := sub64s (a := U64.wrapping_add x 274877906816#u64) (b := y) (by rw [ha]; exact hl)
  rw [ha] at hb
  rw [Fits5, sub64s (by rw [hb]; exact hm), hb, Nat.cast_sub hm, Nat.cast_sub hl,
    Nat.cast_add, hx.2, hy.2, hz.2, hc, add_zero]
  exact ⟨by unfold cap5 at *; omega, rfl⟩

private theorem karatsuba_identity (a b c d : F5) :
    let j := algebraMap F5 G10
    j (a * c - b * d) + yG10 * j ((a + b) * (c + d) - a * c - b * d) =
      (j a + yG10 * j b) * (j c + yG10 * j d) := by
  simp only [map_sub, map_mul, map_add]
  linear_combination -(algebraMap F5 G10 b * algebraMap F5 G10 d) * yG10_sq

/-- **`Decic::mul`** computes multiplication in `G10 = F5[Y] / (Y^2 + 1)` via Karatsuba. -/
theorem decic_mul_correct (x y : decic.Decic) (hx : Canon10 x) (hy : Canon10 y) :
    ∃ z, decic.Decic.mul x y = Result.ok z ∧ Canon10 z ∧ absG10 z = absG10 x * absG10 y := by
  obtain ⟨u, eu, cu, ru⟩ := quintic_add_correct x.lo x.hi hx.1 hx.2
  obtain ⟨v, ev, cv, rv⟩ := quintic_add_correct y.lo y.hi hy.1 hy.2
  obtain ⟨l, el, a0, a1, a2, a3, a4, l0, l1, l2, l3, l4, rl⟩ := quintic_mul_raw_correct x.lo y.lo hx.1 hy.1
  obtain ⟨h, eh, b0, b1, b2, b3, b4, h0, h1, h2, h3, h4, rh⟩ := quintic_mul_raw_correct x.hi y.hi hx.2 hy.2
  obtain ⟨m, em, d0, d1, d2, d3, d4, m0, m1, m2, m3, m4, rm⟩ := quintic_mul_raw_correct u v cu cv
  obtain ⟨p0, ep0, cp0, rp0⟩ := reduce_fit (low_fit l0 h0)
  obtain ⟨p1, ep1, cp1, rp1⟩ := reduce_fit (low_fit l1 h1)
  obtain ⟨p2, ep2, cp2, rp2⟩ := reduce_fit (low_fit l2 h2)
  obtain ⟨p3, ep3, cp3, rp3⟩ := reduce_fit (low_fit l3 h3)
  obtain ⟨p4, ep4, cp4, rp4⟩ := reduce_fit (low_fit l4 h4)
  obtain ⟨q0, eq0, cq0, rq0⟩ := reduce_fit (high_fit m0 l0 h0)
  obtain ⟨q1, eq1, cq1, rq1⟩ := reduce_fit (high_fit m1 l1 h1)
  obtain ⟨q2, eq2, cq2, rq2⟩ := reduce_fit (high_fit m2 l2 h2)
  obtain ⟨q3, eq3, cq3, rq3⟩ := reduce_fit (high_fit m3 l3 h3)
  obtain ⟨q4, eq4, cq4, rq4⟩ := reduce_fit (high_fit m4 l4 h4)
  refine ⟨⟨five p0 p1 p2 p3 p4, five q0 q1 q2 q3 q4⟩, ?_,
    ⟨⟨cp0, cp1, cp2, cp3, cp4⟩, ⟨cq0, cq1, cq2, cq3, cq4⟩⟩, ?_⟩
  · simp only [decic.Decic.mul, el, eh, eu, ev, em, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      off64_mul, off128_mul, bind_lift, bind_ok, ep0, ep1, ep2, ep3, ep4, eq0, eq1, eq2, eq3, eq4, five]
  · simp only [absG10, abs_five, rp0, rp1, rp2, rp3, rp4, rq0, rq1, rq2, rq3, rq4,
      eval5_sub, rl, rh, rm, ru, rv]
    exact karatsuba_identity _ _ _ _

/-- **`Decic::mul_add`** computes `x * y + w` in `G10 = F5[Y] / (Y^2 + 1)`. -/
theorem decic_mul_add_correct (x y w : decic.Decic) (hx : Canon10 x) (hy : Canon10 y) (hw : Canon10 w) :
    ∃ z, decic.Decic.mul_add x y w = Result.ok z ∧ Canon10 z ∧ absG10 z = absG10 x * absG10 y + absG10 w := by
  obtain ⟨u, eu, cu, ru⟩ := quintic_add_correct x.lo x.hi hx.1 hx.2
  obtain ⟨v, ev, cv, rv⟩ := quintic_add_correct y.lo y.hi hy.1 hy.2
  obtain ⟨l, el, a0, a1, a2, a3, a4, l0, l1, l2, l3, l4, rl⟩ := quintic_mul_raw_correct x.lo y.lo hx.1 hy.1
  obtain ⟨h, eh, b0, b1, b2, b3, b4, h0, h1, h2, h3, h4, rh⟩ := quintic_mul_raw_correct x.hi y.hi hx.2 hy.2
  obtain ⟨m, em, d0, d1, d2, d3, d4, m0, m1, m2, m3, m4, rm⟩ := quintic_mul_raw_correct u v cu cv
  obtain ⟨wl0, wl1, wl2, wl3, wl4⟩ := hw.1
  obtain ⟨wh0, wh1, wh2, wh3, wh4⟩ := hw.2
  obtain ⟨p0, ep0, cp0, rp0⟩ := reduce_fit (sum_fit (low_fit l0 h0) (limb_fit wl0) (by decide))
  obtain ⟨p1, ep1, cp1, rp1⟩ := reduce_fit (sum_fit (low_fit l1 h1) (limb_fit wl1) (by decide))
  obtain ⟨p2, ep2, cp2, rp2⟩ := reduce_fit (sum_fit (low_fit l2 h2) (limb_fit wl2) (by decide))
  obtain ⟨p3, ep3, cp3, rp3⟩ := reduce_fit (sum_fit (low_fit l3 h3) (limb_fit wl3) (by decide))
  obtain ⟨p4, ep4, cp4, rp4⟩ := reduce_fit (sum_fit (low_fit l4 h4) (limb_fit wl4) (by decide))
  obtain ⟨q0, eq0, cq0, rq0⟩ := reduce_fit (sum_fit (high_fit m0 l0 h0) (limb_fit wh0) (by decide))
  obtain ⟨q1, eq1, cq1, rq1⟩ := reduce_fit (sum_fit (high_fit m1 l1 h1) (limb_fit wh1) (by decide))
  obtain ⟨q2, eq2, cq2, rq2⟩ := reduce_fit (sum_fit (high_fit m2 l2 h2) (limb_fit wh2) (by decide))
  obtain ⟨q3, eq3, cq3, rq3⟩ := reduce_fit (sum_fit (high_fit m3 l3 h3) (limb_fit wh3) (by decide))
  obtain ⟨q4, eq4, cq4, rq4⟩ := reduce_fit (sum_fit (high_fit m4 l4 h4) (limb_fit wh4) (by decide))
  refine ⟨⟨five p0 p1 p2 p3 p4, five q0 q1 q2 q3 q4⟩, ?_,
    ⟨⟨cp0, cp1, cp2, cp3, cp4⟩, ⟨cq0, cq1, cq2, cq3, cq4⟩⟩, ?_⟩
  · simp only [decic.Decic.mul_add, el, eh, eu, ev, em, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      off64_mul_add, off128_mul_add, bind_lift, bind_ok,
      ep0, ep1, ep2, ep3, ep4, eq0, eq1, eq2, eq3, eq4, five]
  · simp only [absG10, abs_five, rp0, rp1, rp2, rp3, rp4, rq0, rq1, rq2, rq3, rq4,
      eval5_add, eval5_sub, rl, rh, rm, ru, rv, map_add]
    have hk := karatsuba_identity (absF5 x.lo) (absF5 x.hi) (absF5 y.lo) (absF5 y.hi)
    dsimp only at hk
    change algebraMap F5 G10 (absF5 x.lo * absF5 y.lo - absF5 x.hi * absF5 y.hi) +
        algebraMap F5 G10 (absF5 w.lo) +
        yG10 * (algebraMap F5 G10 ((absF5 x.lo + absF5 x.hi) * (absF5 y.lo + absF5 y.hi) -
          absF5 x.lo * absF5 y.lo - absF5 x.hi * absF5 y.hi) + algebraMap F5 G10 (absF5 w.hi)) = _
    linear_combination hk

/-- **`Decic::square`** computes `x^2` in `G10 = F5[Y] / (Y^2 + 1)`. -/
theorem decic_square_correct (x : decic.Decic) (hx : Canon10 x) :
    ∃ z, decic.Decic.square x = Result.ok z ∧ Canon10 z ∧ absG10 z = absG10 x ^ 2 := by
  obtain ⟨d, ed, cd, rd⟩ := quintic_sub_correct x.lo x.hi hx.1 hx.2
  obtain ⟨s, es, cs, rs⟩ := quintic_add_correct x.lo x.hi hx.1 hx.2
  obtain ⟨lo, elo, clo, rlo⟩ := quintic_mul_correct d s cd cs
  obtain ⟨r, er, a0, a1, a2, a3, a4, h0, h1, h2, h3, h4, hr⟩ := quintic_mul_raw_correct x.lo x.hi hx.1 hx.2
  obtain ⟨q0, eq0, cq0, rq0⟩ := reduce_fit (twice_fit h0 (by decide))
  obtain ⟨q1, eq1, cq1, rq1⟩ := reduce_fit (twice_fit h1 (by decide))
  obtain ⟨q2, eq2, cq2, rq2⟩ := reduce_fit (twice_fit h2 (by decide))
  obtain ⟨q3, eq3, cq3, rq3⟩ := reduce_fit (twice_fit h3 (by decide))
  obtain ⟨q4, eq4, cq4, rq4⟩ := reduce_fit (twice_fit h4 (by decide))
  refine ⟨⟨lo, five q0 q1 q2 q3 q4⟩, ?_, ⟨clo, cq0, cq1, cq2, cq3, cq4⟩, ?_⟩
  · simp only [decic.Decic.square, ed, es, elo, er, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      bind_lift, bind_ok, eq0, eq1, eq2, eq3, eq4, five]
  · have h2 : eval5 (2 * a0) (2 * a1) (2 * a2) (2 * a3) (2 * a4) = 2 * eval5 a0 a1 a2 a3 a4 := by
      simp only [eval5, map_mul, map_ofNat]; ring
    simp only [absG10, abs_five, rlo, rd, rs, rq0, rq1, rq2, rq3, rq4, h2, hr,
      map_mul, map_sub, map_add, map_ofNat]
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

/-- **`Decic::try_inv`** computes the exact multiplicative inverse in `G10 = F5[Y] / (Y^2 + 1)`. -/
theorem decic_try_inv_correct (x : decic.Decic) (hx : Canon10 x) :
    ∃ r, decic.Decic.try_inv x = Result.ok r ∧
      (r = none ↔ absG10 x = 0) ∧
      (∀ z, r = some z → Canon10 z ∧ absG10 z = (absG10 x)⁻¹) := by
  obtain ⟨s0, es0, cs0, rs0⟩ := quintic_square_correct x.lo hx.1
  obtain ⟨s1, es1, cs1, rs1⟩ := quintic_square_correct x.hi hx.2
  obtain ⟨norm, enorm, cnorm, rnorm⟩ := quintic_add_correct s0 s1 cs0 cs1
  rw [rs0, rs1] at rnorm
  obtain ⟨oi, eoi, hnone, hsome⟩ := inv_f_correct norm cnorm
  cases oi with
  | none =>
    have hn0 : absF5 x.lo ^ 2 + absF5 x.hi ^ 2 = 0 := rnorm ▸ hnone.mp rfl
    have hx0 : absG10 x = 0 := (norm_g10_zero_iff x).mp hn0
    refine ⟨none, ?_, by simp [hx0], by simp⟩
    simp only [decic.Decic.try_inv, es0, es1, enorm, eoi, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some invNorm =>
    have hnnz : absF5 norm ≠ 0 := fun h => by
      have := hnone.mpr h; contradiction
    have hxnz : absG10 x ≠ 0 := fun h => hnnz (rnorm.trans ((norm_g10_zero_iff x).mpr h))
    obtain ⟨cinv, rinv⟩ := hsome invNorm rfl
    obtain ⟨lo, elo, clo, rlo⟩ := quintic_mul_correct x.lo invNorm hx.1 cinv
    obtain ⟨nhi, enhi, cnhi, rnhi⟩ := quintic_neg_correct x.hi hx.2
    obtain ⟨hi, ehi, chi, rhi⟩ := quintic_mul_correct nhi invNorm cnhi cinv
    refine ⟨some ⟨lo, hi⟩, ?_, by simp [hxnz], ?_⟩
    · simp only [decic.Decic.try_inv, es0, es1, enorm, eoi, bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch, elo, enhi, ehi]
    · intro z hz
      cases hz
      refine ⟨⟨clo, chi⟩, ?_⟩
      apply eq_inv_of_mul_eq_one_right
      have hmul : absG10 x * absG10 ⟨lo, hi⟩ =
          algebraMap F5 G10 ((absF5 x.lo ^ 2 + absF5 x.hi ^ 2) * (absF5 norm)⁻¹) := by
        simp only [absG10, rlo, rhi, rnhi, rinv, map_mul, map_neg, map_add, map_pow]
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
