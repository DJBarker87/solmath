import BabyBearQuintic

/-! # Correctness of `solmath_fields::baby_bear::decic` over `G10 = F5[Y] / (Y^2 - 11)`

Proves that `Y^2 - 11` is irreducible over `F5 = BabyBear[X] / (X^5 - 2)` (so `G10` is a field of
cardinality `p^10`) and that every public function in `src/baby_bear/decic.rs` is overflow-free
and exact in `G10` on canonical representatives.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace SolmathFields.Correct.BabyBearDecic
open Aeneas Aeneas.Std Aeneas.Std.Result Polynomial
open SolmathFields.Correct.BabyBear
open SolmathFields.Correct.BabyBearQuintic

abbrev p : ℕ := BabyBear.p
abbrev F := BabyBear.F

/-! ## Field tower: `G10 = F5[Y] / (Y^2 - 11)` -/

/-- `11^((p - 1) / 2) = -1` in `F = ZMod 2013265921`. -/
theorem eleven_pow_half : (11 : F) ^ ((p - 1) / 2) = -1 := by
  have h1 : (p - 1) / 2 = 15 * 2 ^ 26 := by decide
  have h15 : ((11 : F) ^ 15) = ((1227303670 : ℕ) : F) := by decide
  have h2 : sqChain p 26 1227303670 = 2013265920 := by decide
  have h3 := sqChain_eq p 26 1227303670
  rw [h2] at h3
  rw [h1, pow_mul, h15, ← h3]
  decide

/-- `11` is not a square in `F5 = BabyBear[X] / (X^5 - 2)`. -/
theorem eleven_nonsq_f5 (y : F5) : y ^ 2 ≠ algebraMap F F5 11 := by
  intro hy
  have h11neF : (11 : F) ≠ 0 := by decide
  have h2neF : (2 : F) ≠ 0 := by decide
  have : Fact (Nat.Prime p) := ⟨p_prime⟩
  letI := Fintype.ofFinite F5
  have hcard : Fintype.card F5 = p ^ 5 := by rw [← Nat.card_eq_fintype_card, card_f5]
  have h11ne : (algebraMap F F5 11 : F5) ≠ 0 := by
    intro h0
    have h0' : (11 : F) = 0 := (algebraMap F F5).injective (by rw [map_zero]; exact h0)
    exact h11neF h0'
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hy; exact h11ne hy.symm
  have hfermat : y ^ (p ^ 5 - 1) = 1 := by
    rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one y hy0
  have hdiv : 2 * ((p - 1) / 2 * (1 + p + p ^ 2 + p ^ 3 + p ^ 4)) = p ^ 5 - 1 := by decide
  have h1 : (algebraMap F F5 11) ^ ((p - 1) / 2 * (1 + p + p ^ 2 + p ^ 3 + p ^ 4)) = 1 := by
    rw [← hy, ← pow_mul, hdiv, hfermat]
  have hodd : Odd (1 + p + p ^ 2 + p ^ 3 + p ^ 4) := by decide
  rw [pow_mul, ← map_pow, eleven_pow_half, map_neg, map_one, hodd.neg_one_pow] at h1
  have hne : (-1 : F5) ≠ 1 := by
    intro heq
    have h2 : (2 : F) = 0 := (algebraMap F F5).injective (by
      rw [map_ofNat, map_zero]
      linear_combination -heq)
    exact h2neF h2
  exact hne h1

/-- Defining polynomial `Y^2 - 11` over `F5`. -/
noncomputable def bbDecicPoly : F5[X] := X ^ 2 - C (algebraMap F F5 11)

/-- `Y^2 - 11` is irreducible over `F5`. -/
theorem bb_decic_irreducible : Irreducible bbDecicPoly := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro y hy
  exact eleven_nonsq_f5 y hy

instance instFactIrredBBDecic : Fact (Irreducible bbDecicPoly) := ⟨bb_decic_irreducible⟩

/-- The degree-10 extension `G10 = F5[Y] / (Y^2 - 11)`. -/
abbrev G10 := AdjoinRoot bbDecicPoly

theorem card_g10 : Nat.card G10 = p ^ 10 := by
  rw [quotient_card bb_decic_irreducible.ne_zero, card_f5, bbDecicPoly, natDegree_sub_C,
    natDegree_X_pow, ← pow_mul]

/-- Generator `Y` in `G10 = F5[Y] / (Y^2 - 11)`. -/
noncomputable def yG10 : G10 := AdjoinRoot.root bbDecicPoly

theorem yG10_sq : yG10 ^ 2 = algebraMap F5 G10 (algebraMap F F5 11) := by
  have h : aeval yG10 bbDecicPoly = 0 := by
    unfold yG10; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  simp only [bbDecicPoly, map_sub, map_pow, aeval_X, aeval_C] at h
  exact sub_eq_zero.mp h

theorem yG10_sq_val : yG10 ^ 2 = 11 := by
  rw [yG10_sq, map_ofNat, map_ofNat]

private theorem ok_bind {α β : Type} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hm : m = .ok a) (hf : f a = r) : (m >>= f) = r := by
  rw [hm]; exact (Aeneas.Std.bind_ok a f).trans hf

instance : Inhabited baby_bear.decic.Decic := ⟨baby_bear.decic.Decic.ZERO⟩

private theorem q5_limb_make0 (a0 a1 a2 a3 a4 : U32) (h) :
    q5Limb (Array.make 5#usize [a0, a1, a2, a3, a4] h) 0 = a0 := rfl
private theorem q5_limb_make1 (a0 a1 a2 a3 a4 : U32) (h) :
    q5Limb (Array.make 5#usize [a0, a1, a2, a3, a4] h) 1 = a1 := rfl
private theorem q5_limb_make2 (a0 a1 a2 a3 a4 : U32) (h) :
    q5Limb (Array.make 5#usize [a0, a1, a2, a3, a4] h) 2 = a2 := rfl
private theorem q5_limb_make3 (a0 a1 a2 a3 a4 : U32) (h) :
    q5Limb (Array.make 5#usize [a0, a1, a2, a3, a4] h) 3 = a3 := rfl
private theorem q5_limb_make4 (a0 a1 a2 a3 a4 : U32) (h) :
    q5Limb (Array.make 5#usize [a0, a1, a2, a3, a4] h) 4 = a4 := rfl

/-! ## Canonical representatives and abstraction into `G10` -/

def Canon10 (x : baby_bear.decic.Decic) : Prop := Canon5 x.lo ∧ Canon5 x.hi

noncomputable def absG10 (x : baby_bear.decic.Decic) : G10 :=
  algebraMap F5 G10 (absF5 x.lo) + algebraMap F5 G10 (absF5 x.hi) * yG10

theorem W10_val : baby_bear.decic.W_U64.val = 11 := by unfold baby_bear.decic.W_U64; rfl

theorem decic_zero_correct : Canon10 baby_bear.decic.Decic.ZERO ∧ absG10 baby_bear.decic.Decic.ZERO = 0 := by
  unfold baby_bear.decic.Decic.ZERO
  refine ⟨⟨zero_correct.1, zero_correct.1⟩, ?_⟩
  simp [absG10, zero_correct.2]

theorem decic_one_correct : Canon10 baby_bear.decic.Decic.ONE ∧ absG10 baby_bear.decic.Decic.ONE = 1 := by
  unfold baby_bear.decic.Decic.ONE
  refine ⟨⟨one_correct.1, zero_correct.1⟩, ?_⟩
  simp [absG10, one_correct.2, zero_correct.2]

theorem decic_y_correct : Canon10 baby_bear.decic.Decic.Y ∧ absG10 baby_bear.decic.Decic.Y = yG10 := by
  unfold baby_bear.decic.Decic.Y
  refine ⟨⟨zero_correct.1, one_correct.1⟩, ?_⟩
  simp [absG10, zero_correct.2, one_correct.2]

theorem new_correct (lo hi : baby_bear.quintic.Quintic) :
    ∃ z, baby_bear.decic.Decic.new lo hi = .ok z ∧ z.lo = lo ∧ z.hi = hi ∧
      (Canon5 lo → Canon5 hi → Canon10 z) ∧
      absG10 z = algebraMap F5 G10 (absF5 lo) + algebraMap F5 G10 (absF5 hi) * yG10 :=
  ⟨⟨lo, hi⟩, rfl, rfl, rfl, fun hlo hhi => ⟨hlo, hhi⟩, rfl⟩

theorem from_f_correct (lo : baby_bear.quintic.Quintic) (hlo : Canon5 lo) :
    ∃ z, baby_bear.decic.Decic.from_f lo = .ok z ∧ Canon10 z ∧
      absG10 z = algebraMap F5 G10 (absF5 lo) := by
  refine ⟨⟨lo, baby_bear.quintic.Quintic.ZERO⟩, rfl, ⟨hlo, zero_correct.1⟩, ?_⟩
  simp [absG10, zero_correct.2]

theorem from_base_correct (v : baby_bear.BabyBear) (hv : v.val < p) :
    ∃ z, baby_bear.decic.Decic.from_base v = .ok z ∧ Canon10 z ∧
      absG10 z = algebraMap F5 G10 (algebraMap F F5 (v.val : F)) := by
  obtain ⟨q, hq, cq, vq⟩ := BabyBearQuintic.from_base_correct v hv
  refine ⟨⟨q, baby_bear.quintic.Quintic.ZERO⟩, ?_, ⟨cq, zero_correct.1⟩, ?_⟩
  · unfold baby_bear.decic.Decic.from_base; simp only [hq, bind_ok]
  · simp [absG10, vq, zero_correct.2]

/-! ## Basic arithmetic (`add`, `add_f`, `sub`, `sub_f`, `neg`, `double`, `mul_base`, `mul_f`, `mul_f_add`) -/

theorem add_correct (x y : baby_bear.decic.Decic) (hx : Canon10 x) (hy : Canon10 y) :
    ∃ z, baby_bear.decic.Decic.add x y = .ok z ∧ Canon10 z ∧ absG10 z = absG10 x + absG10 y := by
  obtain ⟨lo, elo, clo, vlo⟩ := BabyBearQuintic.add_correct x.lo y.lo hx.1 hy.1
  obtain ⟨hi, ehi, chi, vhi⟩ := BabyBearQuintic.add_correct x.hi y.hi hx.2 hy.2
  refine ⟨⟨lo, hi⟩, ?_, ⟨clo, chi⟩, ?_⟩
  · unfold baby_bear.decic.Decic.add; simp only [elo, ehi, bind_ok]
  · simp only [absG10, vlo, vhi, map_add]; ring

theorem add_f_correct (x : baby_bear.decic.Decic) (y : baby_bear.quintic.Quintic)
    (hx : Canon10 x) (hy : Canon5 y) :
    ∃ z, baby_bear.decic.Decic.add_f x y = .ok z ∧ Canon10 z ∧
      absG10 z = absG10 x + algebraMap F5 G10 (absF5 y) := by
  obtain ⟨lo, elo, clo, vlo⟩ := BabyBearQuintic.add_correct x.lo y hx.1 hy
  refine ⟨⟨lo, x.hi⟩, ?_, ⟨clo, hx.2⟩, ?_⟩
  · unfold baby_bear.decic.Decic.add_f; simp only [elo, bind_ok]
  · simp only [absG10, vlo, map_add]; ring

theorem sub_correct (x y : baby_bear.decic.Decic) (hx : Canon10 x) (hy : Canon10 y) :
    ∃ z, baby_bear.decic.Decic.sub x y = .ok z ∧ Canon10 z ∧ absG10 z = absG10 x - absG10 y := by
  obtain ⟨lo, elo, clo, vlo⟩ := BabyBearQuintic.sub_correct x.lo y.lo hx.1 hy.1
  obtain ⟨hi, ehi, chi, vhi⟩ := BabyBearQuintic.sub_correct x.hi y.hi hx.2 hy.2
  refine ⟨⟨lo, hi⟩, ?_, ⟨clo, chi⟩, ?_⟩
  · unfold baby_bear.decic.Decic.sub; simp only [elo, ehi, bind_ok]
  · simp only [absG10, vlo, vhi, map_sub]; ring

theorem sub_f_correct (x : baby_bear.decic.Decic) (y : baby_bear.quintic.Quintic)
    (hx : Canon10 x) (hy : Canon5 y) :
    ∃ z, baby_bear.decic.Decic.sub_f x y = .ok z ∧ Canon10 z ∧
      absG10 z = absG10 x - algebraMap F5 G10 (absF5 y) := by
  obtain ⟨lo, elo, clo, vlo⟩ := BabyBearQuintic.sub_correct x.lo y hx.1 hy
  refine ⟨⟨lo, x.hi⟩, ?_, ⟨clo, hx.2⟩, ?_⟩
  · unfold baby_bear.decic.Decic.sub_f; simp only [elo, bind_ok]
  · simp only [absG10, vlo, map_sub]; ring

theorem neg_correct (x : baby_bear.decic.Decic) (hx : Canon10 x) :
    ∃ z, baby_bear.decic.Decic.neg x = .ok z ∧ Canon10 z ∧ absG10 z = -absG10 x := by
  obtain ⟨lo, elo, clo, vlo⟩ := BabyBearQuintic.neg_correct x.lo hx.1
  obtain ⟨hi, ehi, chi, vhi⟩ := BabyBearQuintic.neg_correct x.hi hx.2
  refine ⟨⟨lo, hi⟩, ?_, ⟨clo, chi⟩, ?_⟩
  · unfold baby_bear.decic.Decic.neg; simp only [elo, ehi, bind_ok]
  · simp only [absG10, vlo, vhi, map_neg]; ring

theorem double_correct (x : baby_bear.decic.Decic) (hx : Canon10 x) :
    ∃ z, baby_bear.decic.Decic.double x = .ok z ∧ Canon10 z ∧ absG10 z = absG10 x + absG10 x := by
  unfold baby_bear.decic.Decic.double
  exact add_correct x x hx hx

theorem mul_base_correct (x : baby_bear.decic.Decic) (y : baby_bear.BabyBear)
    (hx : Canon10 x) (hy : y.val < p) :
    ∃ z, baby_bear.decic.Decic.mul_base x y = .ok z ∧ Canon10 z ∧
      absG10 z = absG10 x * algebraMap F5 G10 (algebraMap F F5 (y.val : F)) := by
  obtain ⟨lo, elo, clo, vlo⟩ := BabyBearQuintic.mul_base_correct x.lo y hx.1 hy
  obtain ⟨hi, ehi, chi, vhi⟩ := BabyBearQuintic.mul_base_correct x.hi y hx.2 hy
  refine ⟨⟨lo, hi⟩, ?_, ⟨clo, chi⟩, ?_⟩
  · unfold baby_bear.decic.Decic.mul_base; simp only [elo, ehi, bind_ok]
  · simp only [absG10, vlo, vhi, map_mul]; ring

theorem mul_f_correct (x : baby_bear.decic.Decic) (y : baby_bear.quintic.Quintic)
    (hx : Canon10 x) (hy : Canon5 y) :
    ∃ z, baby_bear.decic.Decic.mul_f x y = .ok z ∧ Canon10 z ∧
      absG10 z = absG10 x * algebraMap F5 G10 (absF5 y) := by
  obtain ⟨lo, elo, clo, vlo⟩ := BabyBearQuintic.mul_correct x.lo y hx.1 hy
  obtain ⟨hi, ehi, chi, vhi⟩ := BabyBearQuintic.mul_correct x.hi y hx.2 hy
  refine ⟨⟨lo, hi⟩, ?_, ⟨clo, chi⟩, ?_⟩
  · unfold baby_bear.decic.Decic.mul_f; simp only [elo, ehi, bind_ok]
  · simp only [absG10, vlo, vhi, map_mul]; ring

theorem mul_f_add_correct (x w : baby_bear.decic.Decic) (y : baby_bear.quintic.Quintic)
    (hx : Canon10 x) (hy : Canon5 y) (hw : Canon10 w) :
    ∃ z, baby_bear.decic.Decic.mul_f_add x y w = .ok z ∧ Canon10 z ∧
      absG10 z = absG10 x * algebraMap F5 G10 (absF5 y) + absG10 w := by
  obtain ⟨lo, elo, clo, vlo⟩ := BabyBearQuintic.mul_add_correct x.lo y w.lo hx.1 hy hw.1
  obtain ⟨hi, ehi, chi, vhi⟩ := BabyBearQuintic.mul_add_correct x.hi y w.hi hx.2 hy hw.2
  refine ⟨⟨lo, hi⟩, ?_, ⟨clo, chi⟩, ?_⟩
  · unfold baby_bear.decic.Decic.mul_f_add; simp only [elo, ehi, bind_ok]
  · simp only [absG10, vlo, vhi, map_add, map_mul]; ring

/-! ## Karatsuba multiplication (`mul`, `mul_add`) and squaring (`square`) -/

private theorem mul_WM1_ok : baby_bear.decic.Decic.mul.WM1 = .ok 10#u64 := by
  unfold baby_bear.decic.Decic.mul.WM1 baby_bear.decic.W_U64; rfl

private theorem mul_add_WM1_ok : baby_bear.decic.Decic.mul_add.WM1 = .ok 10#u64 := by
  unfold baby_bear.decic.Decic.mul_add.WM1 baby_bear.decic.W_U64; rfl

private theorem decic_lo_step {u : U64} {q : U32} (hu : u.val ≤ lazyCap) (hq : q.val < p) :
    ∃ r : U32,
      baby_bear.quintic.red1
        (core.num.U64.wrapping_add u (core.num.U64.wrapping_mul baby_bear.decic.W_U64 (UScalar.cast .U64 q))) = .ok r ∧
      r.val < p ∧ (r.val : F) = (u.val : F) + 11 * (q.val : F) := by
  have hW : Fits baby_bear.decic.W_U64 11 11 := ⟨le_of_eq W10_val, by rw [W10_val]; norm_num⟩
  exact fits_red1 (fits_add ⟨hu, rfl⟩ (fits_mul hW (fits_cast hq) (by decide)) (by decide))

private theorem decic_hi_step {u : U64} {lo q : U32} (hu : u.val ≤ lazyCap) (hlo : lo.val < p) (hq : q.val < p) :
    ∃ r : U32,
      baby_bear.quintic.red1
        (core.num.U64.wrapping_add
          (core.num.U64.wrapping_sub (core.num.U64.wrapping_add u baby_bear.quintic.P_U64) (UScalar.cast .U64 lo))
          (core.num.U64.wrapping_mul 10#u64 (UScalar.cast .U64 q))) = .ok r ∧
      r.val < p ∧ (r.val : F) = (u.val : F) - (lo.val : F) + 10 * (q.val : F) := by
  have hsub_val : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add u baby_bear.quintic.P_U64)
      (UScalar.cast .U64 lo)).val = u.val + p - lo.val := by
    rw [wsub, wadd, P_U64_val, cast64]
    have h1 : u.val + p < 2 ^ 64 := lt_of_le_of_lt (Nat.add_le_add_right hu p) (by decide)
    rw [Nat.mod_eq_of_lt h1]
    have h2 : u.val + p + (2 ^ 64 - lo.val) = 2 ^ 64 + (u.val + p - lo.val) := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsub_fit : Fits (core.num.U64.wrapping_sub (core.num.U64.wrapping_add u baby_bear.quintic.P_U64)
      (UScalar.cast .U64 lo)) (lazyCap + p) ((u.val : F) - (lo.val : F)) := by
    refine ⟨by rw [hsub_val]; omega, ?_⟩
    rw [hsub_val, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  have h10 : Fits 10#u64 10 10 := ⟨by decide, by norm_num⟩
  exact fits_red1 (fits_add hsub_fit (fits_mul h10 (fits_cast hq) (by decide)) (by decide))

private theorem decic_mul_alg (a b c d : F5) :
    algebraMap F5 G10 (a * c + algebraMap F F5 11 * (b * d)) +
      algebraMap F5 G10 ((a + b) * (c + d) - (a * c + algebraMap F F5 11 * (b * d)) +
        algebraMap F F5 10 * (b * d)) * yG10 =
    (algebraMap F5 G10 a + algebraMap F5 G10 b * yG10) *
      (algebraMap F5 G10 c + algebraMap F5 G10 d * yG10) := by
  simp only [map_add, map_sub, map_mul, map_ofNat]
  linear_combination -(algebraMap F5 G10 b * algebraMap F5 G10 d) * yG10_sq_val

theorem mul_correct (x y : baby_bear.decic.Decic) (hx : Canon10 x) (hy : Canon10 y) :
    ∃ z, baby_bear.decic.Decic.mul x y = .ok z ∧ Canon10 z ∧ absG10 z = absG10 x * absG10 y := by
  obtain ⟨p1, ep1, cp1, vp1⟩ := BabyBearQuintic.mul_correct x.hi y.hi hx.2 hy.2
  obtain ⟨p0, ep0, hp0, vp0⟩ := BabyBearQuintic.mul_lazy_correct x.lo y.lo hx.1 hy.1
  obtain ⟨cp1_0, cp1_1, cp1_2, cp1_3, cp1_4⟩ := cp1
  obtain ⟨l0, el0, cl0, vl0⟩ := decic_lo_step (hp0 0 (by decide)) cp1_0
  obtain ⟨l1, el1, cl1, vl1⟩ := decic_lo_step (hp0 1 (by decide)) cp1_1
  obtain ⟨l2, el2, cl2, vl2⟩ := decic_lo_step (hp0 2 (by decide)) cp1_2
  obtain ⟨l3, el3, cl3, vl3⟩ := decic_lo_step (hp0 3 (by decide)) cp1_3
  obtain ⟨l4, el4, cl4, vl4⟩ := decic_lo_step (hp0 4 (by decide)) cp1_4
  obtain ⟨sa, esa, csa, vsa⟩ := BabyBearQuintic.add_correct x.lo x.hi hx.1 hx.2
  obtain ⟨sb, esb, csb, vsb⟩ := BabyBearQuintic.add_correct y.lo y.hi hy.1 hy.2
  obtain ⟨p2, ep2, hp2, vp2⟩ := BabyBearQuintic.mul_lazy_correct sa sb csa csb
  obtain ⟨h0, eh0, ch0, vh0⟩ := decic_hi_step (hp2 0 (by decide)) cl0 cp1_0
  obtain ⟨h1, eh1, ch1, vh1⟩ := decic_hi_step (hp2 1 (by decide)) cl1 cp1_1
  obtain ⟨h2, eh2, ch2, vh2⟩ := decic_hi_step (hp2 2 (by decide)) cl2 cp1_2
  obtain ⟨h3, eh3, ch3, vh3⟩ := decic_hi_step (hp2 3 (by decide)) cl3 cp1_3
  obtain ⟨h4, eh4, ch4, vh4⟩ := decic_hi_step (hp2 4 (by decide)) cl4 cp1_4
  refine ⟨⟨five l0 l1 l2 l3 l4, five h0 h1 h2 h3 h4⟩, ?_,
    ⟨⟨cl0, cl1, cl2, cl3, cl4⟩, ⟨ch0, ch1, ch2, ch3, ch4⟩⟩, ?_⟩
  · unfold baby_bear.decic.Decic.mul
    simp only [ep1, ep0, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok,
      el0, el1, el2, el3, el4, esa, esb, ep2, mul_WM1_ok,
      q5_limb_make0, q5_limb_make1, q5_limb_make2, q5_limb_make3, q5_limb_make4,
      eh0, eh1, eh2, eh3, eh4]
    rfl
  · have hlo_v : absF5 (five l0 l1 l2 l3 l4) = absF5 x.lo * absF5 y.lo +
        algebraMap F F5 11 * (absF5 x.hi * absF5 y.hi) := by
      rw [abs_five, vl0, vl1, vl2, vl3, vl4, eval5_add]
      have h11 : eval5 (11 * ((q5Limb p1 0).val : F)) (11 * ((q5Limb p1 1).val : F))
          (11 * ((q5Limb p1 2).val : F)) (11 * ((q5Limb p1 3).val : F)) (11 * ((q5Limb p1 4).val : F)) =
          algebraMap F F5 11 * absF5 p1 := by
        simp only [absF5, eval5, map_mul]; ring
      rw [h11, vp1]; exact congrArg (· + _) vp0
    have hhi_v : absF5 (five h0 h1 h2 h3 h4) =
        (absF5 x.lo + absF5 x.hi) * (absF5 y.lo + absF5 y.hi) -
        (absF5 x.lo * absF5 y.lo + algebraMap F F5 11 * (absF5 x.hi * absF5 y.hi)) +
        algebraMap F F5 10 * (absF5 x.hi * absF5 y.hi) := by
      rw [abs_five, vh0, vh1, vh2, vh3, vh4, eval5_add, eval5_sub]
      have h10 : eval5 (10 * ((q5Limb p1 0).val : F)) (10 * ((q5Limb p1 1).val : F))
          (10 * ((q5Limb p1 2).val : F)) (10 * ((q5Limb p1 3).val : F)) (10 * ((q5Limb p1 4).val : F)) =
          algebraMap F F5 10 * absF5 p1 := by
        simp only [absF5, eval5, map_mul]; ring
      rw [h10, vp1, ← abs_five, hlo_v]
      have hp2' : eval5 ((q5Limb p2 0).val : F) ((q5Limb p2 1).val : F) ((q5Limb p2 2).val : F)
          ((q5Limb p2 3).val : F) ((q5Limb p2 4).val : F) = (absF5 x.lo + absF5 x.hi) * (absF5 y.lo + absF5 y.hi) := by
        change evalWide5 p2 = _; rw [vp2, vsa, vsb]
      rw [hp2']
    simp only [absG10, hlo_v, hhi_v]
    exact decic_mul_alg (absF5 x.lo) (absF5 x.hi) (absF5 y.lo) (absF5 y.hi)

theorem mul_add_correct (x y w : baby_bear.decic.Decic) (hx : Canon10 x) (hy : Canon10 y) (hw : Canon10 w) :
    ∃ z, baby_bear.decic.Decic.mul_add x y w = .ok z ∧ Canon10 z ∧
      absG10 z = absG10 x * absG10 y + absG10 w := by
  obtain ⟨p1, ep1, cp1, vp1⟩ := BabyBearQuintic.mul_correct x.hi y.hi hx.2 hy.2
  obtain ⟨p0, ep0, hp0, vp0⟩ := BabyBearQuintic.mul_lazy_correct x.lo y.lo hx.1 hy.1
  obtain ⟨cp1_0, cp1_1, cp1_2, cp1_3, cp1_4⟩ := cp1
  obtain ⟨wl0, wl1, wl2, wl3, wl4⟩ := hw.1
  obtain ⟨wh0, wh1, wh2, wh3, wh4⟩ := hw.2
  have lo_step : ∀ {u : U64} {q a : U32}, u.val ≤ lazyCap → q.val < p → a.val < p →
      ∃ r : U32,
        baby_bear.quintic.red1
          (core.num.U64.wrapping_add
            (core.num.U64.wrapping_add u (core.num.U64.wrapping_mul baby_bear.decic.W_U64 (UScalar.cast .U64 q)))
            (UScalar.cast .U64 a)) = .ok r ∧
        r.val < p ∧ (r.val : F) = (u.val : F) + 11 * (q.val : F) + (a.val : F) := by
    intro u q a hu hq ha
    have hW : Fits baby_bear.decic.W_U64 11 11 := ⟨le_of_eq W10_val, by rw [W10_val]; norm_num⟩
    exact fits_red1 (fits_add (fits_add ⟨hu, rfl⟩ (fits_mul hW (fits_cast hq) (by decide)) (by decide))
      (fits_cast ha) (by decide))
  obtain ⟨l0, el0, cl0, vl0⟩ := lo_step (hp0 0 (by decide)) cp1_0 wl0
  obtain ⟨l1, el1, cl1, vl1⟩ := lo_step (hp0 1 (by decide)) cp1_1 wl1
  obtain ⟨l2, el2, cl2, vl2⟩ := lo_step (hp0 2 (by decide)) cp1_2 wl2
  obtain ⟨l3, el3, cl3, vl3⟩ := lo_step (hp0 3 (by decide)) cp1_3 wl3
  obtain ⟨l4, el4, cl4, vl4⟩ := lo_step (hp0 4 (by decide)) cp1_4 wl4
  obtain ⟨sa, esa, csa, vsa⟩ := BabyBearQuintic.add_correct x.lo x.hi hx.1 hx.2
  obtain ⟨sb, esb, csb, vsb⟩ := BabyBearQuintic.add_correct y.lo y.hi hy.1 hy.2
  obtain ⟨p2, ep2, hp2, vp2⟩ := BabyBearQuintic.mul_lazy_correct sa sb csa csb
  have hi_step : ∀ {u : U64} {lo q al ah : U32},
      u.val ≤ lazyCap → lo.val < p → q.val < p → al.val < p → ah.val < p →
      ∃ r : U32,
        baby_bear.quintic.red1
          (core.num.U64.wrapping_add
            (core.num.U64.wrapping_add
              (core.num.U64.wrapping_add
                (core.num.U64.wrapping_sub (core.num.U64.wrapping_add u baby_bear.quintic.P_U64) (UScalar.cast .U64 lo))
                (core.num.U64.wrapping_mul 10#u64 (UScalar.cast .U64 q)))
              (UScalar.cast .U64 al))
            (UScalar.cast .U64 ah)) = .ok r ∧
        r.val < p ∧ (r.val : F) = (u.val : F) - (lo.val : F) + 10 * (q.val : F) + (al.val : F) + (ah.val : F) := by
    intro u lo q al ah hu hlo hq hal hah
    have hsub_val : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add u baby_bear.quintic.P_U64)
        (UScalar.cast .U64 lo)).val = u.val + p - lo.val := by
      rw [wsub, wadd, P_U64_val, cast64]
      have h1 : u.val + p < 2 ^ 64 := lt_of_le_of_lt (Nat.add_le_add_right hu p) (by decide)
      rw [Nat.mod_eq_of_lt h1]
      have h2 : u.val + p + (2 ^ 64 - lo.val) = 2 ^ 64 + (u.val + p - lo.val) := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hsub_fit : Fits (core.num.U64.wrapping_sub (core.num.U64.wrapping_add u baby_bear.quintic.P_U64)
        (UScalar.cast .U64 lo)) (lazyCap + p) ((u.val : F) - (lo.val : F)) := by
      refine ⟨by rw [hsub_val]; omega, ?_⟩
      rw [hsub_val, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
    have h10 : Fits 10#u64 10 10 := ⟨by decide, by norm_num⟩
    exact fits_red1 (fits_add (fits_add (fits_add hsub_fit (fits_mul h10 (fits_cast hq) (by decide)) (by decide))
      (fits_cast hal) (by decide)) (fits_cast hah) (by decide))
  obtain ⟨h0, eh0, ch0, vh0⟩ := hi_step (hp2 0 (by decide)) cl0 cp1_0 wl0 wh0
  obtain ⟨h1, eh1, ch1, vh1⟩ := hi_step (hp2 1 (by decide)) cl1 cp1_1 wl1 wh1
  obtain ⟨h2, eh2, ch2, vh2⟩ := hi_step (hp2 2 (by decide)) cl2 cp1_2 wl2 wh2
  obtain ⟨h3, eh3, ch3, vh3⟩ := hi_step (hp2 3 (by decide)) cl3 cp1_3 wl3 wh3
  obtain ⟨h4, eh4, ch4, vh4⟩ := hi_step (hp2 4 (by decide)) cl4 cp1_4 wl4 wh4
  refine ⟨⟨five l0 l1 l2 l3 l4, five h0 h1 h2 h3 h4⟩, ?_,
    ⟨⟨cl0, cl1, cl2, cl3, cl4⟩, ⟨ch0, ch1, ch2, ch3, ch4⟩⟩, ?_⟩
  · unfold baby_bear.decic.Decic.mul_add
    simp only [ep1, ep0, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok,
      el0, el1, el2, el3, el4, esa, esb, ep2, mul_add_WM1_ok,
      q5_limb_make0, q5_limb_make1, q5_limb_make2, q5_limb_make3, q5_limb_make4,
      eh0, eh1, eh2, eh3, eh4]
    rfl
  · have hlo_v : absF5 (five l0 l1 l2 l3 l4) =
        absF5 x.lo * absF5 y.lo + algebraMap F F5 11 * (absF5 x.hi * absF5 y.hi) + absF5 w.lo := by
      rw [abs_five, vl0, vl1, vl2, vl3, vl4, eval5_add, eval5_add]
      have h11 : eval5 (11 * ((q5Limb p1 0).val : F)) (11 * ((q5Limb p1 1).val : F))
          (11 * ((q5Limb p1 2).val : F)) (11 * ((q5Limb p1 3).val : F)) (11 * ((q5Limb p1 4).val : F)) =
          algebraMap F F5 11 * absF5 p1 := by
        simp only [absF5, eval5, map_mul]; ring
      rw [h11, vp1]; exact congrArg (fun t => t + _ + _) vp0
    have hhi_v : absF5 (five h0 h1 h2 h3 h4) =
        (absF5 x.lo + absF5 x.hi) * (absF5 y.lo + absF5 y.hi) -
        (absF5 x.lo * absF5 y.lo + algebraMap F F5 11 * (absF5 x.hi * absF5 y.hi)) +
        algebraMap F F5 10 * (absF5 x.hi * absF5 y.hi) + absF5 w.hi := by
      rw [abs_five, vh0, vh1, vh2, vh3, vh4, eval5_add, eval5_add, eval5_add, eval5_sub]
      have h10 : eval5 (10 * ((q5Limb p1 0).val : F)) (10 * ((q5Limb p1 1).val : F))
          (10 * ((q5Limb p1 2).val : F)) (10 * ((q5Limb p1 3).val : F)) (10 * ((q5Limb p1 4).val : F)) =
          algebraMap F F5 10 * absF5 p1 := by
        simp only [absF5, eval5, map_mul]; ring
      rw [h10, vp1, ← abs_five, hlo_v]
      have hp2' : eval5 ((q5Limb p2 0).val : F) ((q5Limb p2 1).val : F) ((q5Limb p2 2).val : F)
          ((q5Limb p2 3).val : F) ((q5Limb p2 4).val : F) = (absF5 x.lo + absF5 x.hi) * (absF5 y.lo + absF5 y.hi) := by
        change evalWide5 p2 = _; rw [vp2, vsa, vsb]
      rw [hp2']; change _ + _ + absF5 w.lo + absF5 w.hi = _; ring
    simp only [absG10, hlo_v, hhi_v, map_add, map_sub, map_mul, map_ofNat]
    linear_combination -(algebraMap F5 G10 (absF5 x.hi) * algebraMap F5 G10 (absF5 y.hi)) * yG10_sq_val

theorem square_correct (x : baby_bear.decic.Decic) (hx : Canon10 x) :
    ∃ z, baby_bear.decic.Decic.square x = .ok z ∧ Canon10 z ∧ absG10 z = absG10 x * absG10 x := by
  obtain ⟨a2, ea2, ca2, va2⟩ := BabyBearQuintic.square_correct x.lo hx.1
  obtain ⟨b2, eb2, cb2, vb2⟩ := BabyBearQuintic.square_correct x.hi hx.2
  obtain ⟨hi, ehi, chi, vhi⟩ := BabyBearQuintic.mul_double_correct x.lo x.hi hx.1 hx.2
  obtain ⟨ca0, ca1, ca2', ca3, ca4⟩ := ca2
  obtain ⟨cb0, cb1, cb2', cb3, cb4⟩ := cb2
  have step : ∀ {a b : U32}, a.val < p → b.val < p →
      ∃ r : U32,
        baby_bear.quintic.red1
          (core.num.U64.wrapping_add (UScalar.cast .U64 a)
            (core.num.U64.wrapping_mul baby_bear.decic.W_U64 (UScalar.cast .U64 b))) = .ok r ∧
        r.val < p ∧ (r.val : F) = (a.val : F) + 11 * (b.val : F) := by
    intro a b ha hb
    have hW : Fits baby_bear.decic.W_U64 11 11 := ⟨le_of_eq W10_val, by rw [W10_val]; norm_num⟩
    exact fits_red1 (fits_add (fits_cast ha) (fits_mul hW (fits_cast hb) (by decide)) (by decide))
  obtain ⟨l0, el0, cl0, vl0⟩ := step ca0 cb0
  obtain ⟨l1, el1, cl1, vl1⟩ := step ca1 cb1
  obtain ⟨l2, el2, cl2, vl2⟩ := step ca2' cb2'
  obtain ⟨l3, el3, cl3, vl3⟩ := step ca3 cb3
  obtain ⟨l4, el4, cl4, vl4⟩ := step ca4 cb4
  refine ⟨⟨five l0 l1 l2 l3 l4, hi⟩, ?_, ⟨⟨cl0, cl1, cl2, cl3, cl4⟩, chi⟩, ?_⟩
  · unfold baby_bear.decic.Decic.square
    simp only [ea2, eb2, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok,
      el0, el1, el2, el3, el4, ehi]
    rfl
  · have hlo_v : absF5 (five l0 l1 l2 l3 l4) =
        absF5 x.lo * absF5 x.lo + algebraMap F F5 11 * (absF5 x.hi * absF5 x.hi) := by
      rw [abs_five, vl0, vl1, vl2, vl3, vl4, eval5_add]
      have h11 : eval5 (11 * ((q5Limb b2 0).val : F)) (11 * ((q5Limb b2 1).val : F))
          (11 * ((q5Limb b2 2).val : F)) (11 * ((q5Limb b2 3).val : F)) (11 * ((q5Limb b2 4).val : F)) =
          algebraMap F F5 11 * absF5 b2 := by
        simp only [absF5, eval5, map_mul]; ring
      rw [h11, vb2]; exact congrArg (· + _) va2
    simp only [absG10, hlo_v, vhi, map_add, map_mul, map_ofNat]
    linear_combination -(algebraMap F5 G10 (absF5 x.hi) * algebraMap F5 G10 (absF5 x.hi)) * yG10_sq_val

/-! ## Norm and inversion (`norm_sq_diff`, `try_inv`) -/

private theorem norm_WP_ok : baby_bear.decic.norm_sq_diff.WP = .ok 22145925131#u64 := by
  unfold baby_bear.decic.norm_sq_diff.WP baby_bear.decic.W_U64 baby_bear.quintic.P_U64; rfl

theorem norm_sq_diff_correct (a b : baby_bear.quintic.Quintic) (ha : Canon5 a) (hb : Canon5 b) :
    ∃ n, baby_bear.decic.norm_sq_diff a b = .ok n ∧ Canon5 n ∧
      absF5 n = absF5 a ^ 2 - algebraMap F F5 11 * absF5 b ^ 2 := by
  obtain ⟨a2, ea2, ca2, va2⟩ := BabyBearQuintic.square_correct a ha
  obtain ⟨b2, eb2, cb2, vb2⟩ := BabyBearQuintic.square_correct b hb
  obtain ⟨ca0, ca1, ca2', ca3, ca4⟩ := ca2
  obtain ⟨cb0, cb1, cb2', cb3, cb4⟩ := cb2
  have step : ∀ {u v : U32}, u.val < p → v.val < p →
      ∃ r : U32,
        baby_bear.quintic.red1
          (core.num.U64.wrapping_sub
            (core.num.U64.wrapping_add (UScalar.cast .U64 u) 22145925131#u64)
            (core.num.U64.wrapping_mul baby_bear.decic.W_U64 (UScalar.cast .U64 v))) = .ok r ∧
        r.val < p ∧ (r.val : F) = (u.val : F) - 11 * (v.val : F) := by
    intro u v hu hv
    obtain ⟨r, hr, hlt, hv'⟩ := red1_correct _
    refine ⟨r, hr, hlt, ?_⟩
    rw [hv']
    have hval : (core.num.U64.wrapping_sub
        (core.num.U64.wrapping_add (UScalar.cast .U64 u) 22145925131#u64)
        (core.num.U64.wrapping_mul baby_bear.decic.W_U64 (UScalar.cast .U64 v))).val =
        u.val + 11 * p - 11 * v.val := by
      have hp_eq : p = 2013265921 := rfl
      rw [wsub, wadd, wmul, W10_val, cast64, cast64]
      have h1 : u.val + (22145925131#u64).val < 2 ^ 64 := by change u.val + 22145925131 < 2 ^ 64; omega
      have h2 : 11 * v.val < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
      have h3 : u.val + 22145925131 + (2 ^ 64 - 11 * v.val) = 2 ^ 64 + (u.val + 11 * p - 11 * v.val) := by
        omega
      change (u.val + 22145925131 + (2 ^ 64 - 11 * v.val)) % 2 ^ 64 = _
      rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hval, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self]
    ring
  obtain ⟨n0, en0, cn0, vn0⟩ := step ca0 cb0
  obtain ⟨n1, en1, cn1, vn1⟩ := step ca1 cb1
  obtain ⟨n2, en2, cn2, vn2⟩ := step ca2' cb2'
  obtain ⟨n3, en3, cn3, vn3⟩ := step ca3 cb3
  obtain ⟨n4, en4, cn4, vn4⟩ := step ca4 cb4
  refine ⟨five n0 n1 n2 n3 n4, ?_, ⟨cn0, cn1, cn2, cn3, cn4⟩, ?_⟩
  · unfold baby_bear.decic.norm_sq_diff
    simp only [ea2, eb2, norm_WP_ok, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok,
      en0, en1, en2, en3, en4]
    rfl
  · rw [abs_five, vn0, vn1, vn2, vn3, vn4, eval5_sub]
    have h11 : eval5 (11 * ((q5Limb b2 0).val : F)) (11 * ((q5Limb b2 1).val : F))
        (11 * ((q5Limb b2 2).val : F)) (11 * ((q5Limb b2 3).val : F)) (11 * ((q5Limb b2 4).val : F)) =
        algebraMap F F5 11 * absF5 b2 := by
      simp only [absF5, eval5, map_mul]; ring
    rw [h11, vb2, sq, sq]; exact congrArg (· - _) va2

private theorem norm_zero_iff (a b : F5) :
    a ^ 2 - algebraMap F F5 11 * b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · subst hb; refine ⟨?_, rfl⟩; simpa using h
    · exfalso
      have hsq : (a / b) ^ 2 = algebraMap F F5 11 := by
        field_simp; linear_combination h
      exact eleven_nonsq_f5 (a / b) hsq
  · rintro ⟨rfl, rfl⟩; ring

private theorem absG10_zero_iff (x : baby_bear.decic.Decic) :
    absG10 x = 0 ↔ absF5 x.lo = 0 ∧ absF5 x.hi = 0 := by
  constructor
  · intro h
    have hconj : (algebraMap F5 G10 (absF5 x.lo) + algebraMap F5 G10 (absF5 x.hi) * yG10) *
        (algebraMap F5 G10 (absF5 x.lo) - algebraMap F5 G10 (absF5 x.hi) * yG10) = 0 := by
      change absG10 x * _ = 0
      rw [h, zero_mul]
    have hnorm : algebraMap F5 G10 (absF5 x.lo ^ 2 - algebraMap F F5 11 * absF5 x.hi ^ 2) = 0 := by
      simp only [map_sub, map_pow, map_mul]
      linear_combination hconj + algebraMap F5 G10 (absF5 x.hi) ^ 2 * yG10_sq
    exact (norm_zero_iff _ _).mp ((algebraMap F5 G10).injective (by rw [map_zero]; exact hnorm))
  · rintro ⟨hlo, hhi⟩; simp [absG10, hlo, hhi]

theorem try_inv_correct (x : baby_bear.decic.Decic) (hx : Canon10 x) :
    (absG10 x = 0 → baby_bear.decic.Decic.try_inv x = .ok none) ∧
    (absG10 x ≠ 0 → ∃ y, baby_bear.decic.Decic.try_inv x = .ok (some y) ∧ Canon10 y ∧
      absG10 x * absG10 y = 1) := by
  obtain ⟨norm, enorm, cnorm, vnorm⟩ := norm_sq_diff_correct x.lo x.hi hx.1 hx.2
  obtain ⟨hinv0, hinv1⟩ := inv_f_correct norm cnorm
  constructor
  · intro hx0
    obtain ⟨hlo, hhi⟩ := (absG10_zero_iff x).mp hx0
    have hn0 : absF5 norm = 0 := by rw [vnorm, hlo, hhi]; ring
    unfold baby_bear.decic.Decic.try_inv
    simp only [enorm, hinv0 hn0, bind_ok]
  · intro hxne
    have hnne : absF5 norm ≠ 0 := by
      intro h0; apply hxne; rw [absG10_zero_iff]; exact (norm_zero_iff _ _).mp (vnorm ▸ h0)
    obtain ⟨iv, eiv, civ, viv⟩ := hinv1 hnne
    obtain ⟨q, eq, cq, vq⟩ := BabyBearQuintic.mul_correct x.lo iv hx.1 civ
    obtain ⟨q1, eq1, cq1, vq1⟩ := BabyBearQuintic.mul_correct x.hi iv hx.2 civ
    obtain ⟨q2, eq2, cq2, vq2⟩ := BabyBearQuintic.neg_correct q1 cq1
    refine ⟨⟨q, q2⟩, ?_, ⟨cq, cq2⟩, ?_⟩
    · unfold baby_bear.decic.Decic.try_inv
      simp only [enorm, eiv, eq, eq1, eq2, bind_ok]
    · simp only [absG10, vq, vq2, vq1, map_neg, map_mul]
      have h1 : algebraMap F5 G10 (absF5 norm * absF5 iv) = 1 := by rw [viv, map_one]
      rw [vnorm, map_mul, map_sub, map_pow, map_mul, map_pow] at h1
      linear_combination h1 - algebraMap F5 G10 (absF5 x.hi) ^ 2 * algebraMap F5 G10 (absF5 iv) * yG10_sq

/-! ## `DenseDotGF` -/

def DenseDotGFInv (d : baby_bear.decic.DenseDotGF) (n : ℕ) (v : G10) : Prop :=
  ∃ vlo vhi : F5, DenseDotInv d.lo n vlo ∧ DenseDotInv d.hi n vhi ∧
    v = algebraMap F5 G10 vlo + algebraMap F5 G10 vhi * yG10

theorem dense_dot_gf_new_correct :
    ∃ d, baby_bear.decic.DenseDotGF.new = .ok d ∧ DenseDotGFInv d 0 0 := by
  obtain ⟨dd, edd, idd⟩ := dense_dot_new_correct
  refine ⟨⟨dd, dd⟩, ?_, 0, 0, idd, idd, by simp⟩
  unfold baby_bear.decic.DenseDotGF.new; simp only [edd, bind_ok]

theorem dense_dot_gf_push_correct {d : baby_bear.decic.DenseDotGF} {n : ℕ} {v : G10}
    (hd : DenseDotGFInv d n v) (room : (n + 1) * rawCap < 2 ^ 64)
    {g : baby_bear.decic.Decic} {f : baby_bear.quintic.Quintic} (hg : Canon10 g) (hf : Canon5 f) :
    ∃ d', baby_bear.decic.DenseDotGF.push d g f = .ok d' ∧
      DenseDotGFInv d' (n + 1) (v + absG10 g * algebraMap F5 G10 (absF5 f)) := by
  obtain ⟨vlo, vhi, hlo, hhi, hv⟩ := hd
  obtain ⟨dlo, elo, ilo⟩ := dense_dot_push_correct hlo room hg.1 hf
  obtain ⟨dhi, ehi, ihi⟩ := dense_dot_push_correct hhi room hg.2 hf
  refine ⟨⟨dlo, dhi⟩, ?_, _, _, ilo, ihi, ?_⟩
  · unfold baby_bear.decic.DenseDotGF.push; simp only [elo, ehi, bind_ok]
  · simp only [hv, absG10, map_add, map_mul]; ring

theorem dense_dot_gf_finish_correct {d : baby_bear.decic.DenseDotGF} {n : ℕ} {v : G10}
    (hd : DenseDotGFInv d n v) :
    ∃ z, baby_bear.decic.DenseDotGF.finish d = .ok z ∧ Canon10 z ∧ absG10 z = v := by
  obtain ⟨vlo, vhi, hlo, hhi, hv⟩ := hd
  obtain ⟨lo, elo, clo, vlo'⟩ := dense_dot_finish_correct d.lo
  obtain ⟨hi, ehi, chi, vhi'⟩ := dense_dot_finish_correct d.hi
  refine ⟨⟨lo, hi⟩, ?_, ⟨clo, chi⟩, ?_⟩
  · unfold baby_bear.decic.DenseDotGF.finish; simp only [elo, ehi, bind_ok]
  · simp only [absG10, vlo', vhi', hlo.2, hhi.2, hv]

/-! ## Slice routines (`dot_base`, `dot_f`, `dot_product`, `batch_inv`) -/

private theorem min_len_ok {α β : Type} (a : Slice α) (b : Slice β) :
    ∃ n : Usize, (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = .ok n ∧
      n.val = min a.val.length b.val.length := by
  by_cases h : Slice.len a < Slice.len b
  · have h' : a.val.length < b.val.length := by
      change (Slice.len a).val < (Slice.len b).val at h; simpa [Slice.len_val, Slice.length] using h
    exact ⟨Slice.len a, by simp [h], by simp [Slice.len_val, Slice.length]; omega⟩
  · have h' : ¬ a.val.length < b.val.length := by
      change ¬ (Slice.len a).val < (Slice.len b).val at h; simpa [Slice.len_val, Slice.length] using h
    exact ⟨Slice.len b, by simp [h], by simp [Slice.len_val, Slice.length]; omega⟩

private theorem dot_base_loop0_step (a : Slice baby_bear.decic.Decic) (b : Slice baby_bear.BabyBear)
    (n : Usize) (acc : baby_bear.quintic.ScalarDot) (i : Usize) :
    baby_bear.decic.Decic.dot_base_loop0 a b n acc i =
      (do let r ← baby_bear.decic.Decic.dot_base_loop0.body a b n acc i
          match r with
          | .cont (acc1, i1) => baby_bear.decic.Decic.dot_base_loop0 a b n acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.decic.Decic.dot_base_loop0
  rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_base_loop1_step (a : Slice baby_bear.decic.Decic) (b : Slice baby_bear.BabyBear)
    (n : Usize) (acc : baby_bear.quintic.ScalarDot) (i : Usize) :
    baby_bear.decic.Decic.dot_base_loop1 a b n acc i =
      (do let r ← baby_bear.decic.Decic.dot_base_loop1.body a b n acc i
          match r with
          | .cont (acc1, i1) => baby_bear.decic.Decic.dot_base_loop1 a b n acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.decic.Decic.dot_base_loop1
  rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_f_loop0_step (a : Slice baby_bear.decic.Decic) (b : Slice baby_bear.quintic.Quintic)
    (n : Usize) (acc : baby_bear.quintic.Quintic) (i : Usize) :
    baby_bear.decic.Decic.dot_f_loop0 a b n acc i =
      (do let r ← baby_bear.decic.Decic.dot_f_loop0.body a b n acc i
          match r with
          | .cont (acc1, i1) => baby_bear.decic.Decic.dot_f_loop0 a b n acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.decic.Decic.dot_f_loop0
  rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_f_loop1_step (a : Slice baby_bear.decic.Decic) (b : Slice baby_bear.quintic.Quintic)
    (n : Usize) (acc : baby_bear.quintic.Quintic) (i : Usize) :
    baby_bear.decic.Decic.dot_f_loop1 a b n acc i =
      (do let r ← baby_bear.decic.Decic.dot_f_loop1.body a b n acc i
          match r with
          | .cont (acc1, i1) => baby_bear.decic.Decic.dot_f_loop1 a b n acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.decic.Decic.dot_f_loop1
  rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_product_loop0_step (a b : Slice baby_bear.decic.Decic)
    (n : Usize) (acc : baby_bear.quintic.Quintic) (i : Usize) :
    baby_bear.decic.Decic.dot_product_loop0 a b n acc i =
      (do let r ← baby_bear.decic.Decic.dot_product_loop0.body a b n acc i
          match r with
          | .cont (acc1, i1) => baby_bear.decic.Decic.dot_product_loop0 a b n acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.decic.Decic.dot_product_loop0
  rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_product_loop1_step (a b : Slice baby_bear.decic.Decic)
    (n : Usize) (acc : baby_bear.quintic.Quintic) (i : Usize) :
    baby_bear.decic.Decic.dot_product_loop1 a b n acc i =
      (do let r ← baby_bear.decic.Decic.dot_product_loop1.body a b n acc i
          match r with
          | .cont (acc1, i1) => baby_bear.decic.Decic.dot_product_loop1 a b n acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.decic.Decic.dot_product_loop1
  rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_product_loop2_step (a b : Slice baby_bear.decic.Decic)
    (n : Usize) (acc : baby_bear.quintic.Quintic) (i : Usize) :
    baby_bear.decic.Decic.dot_product_loop2 a b n acc i =
      (do let r ← baby_bear.decic.Decic.dot_product_loop2.body a b n acc i
          match r with
          | .cont (acc1, i1) => baby_bear.decic.Decic.dot_product_loop2 a b n acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.decic.Decic.dot_product_loop2
  rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem batch_inv_loop0_step (vals : Slice baby_bear.decic.Decic) (n : Usize)
    (sc : Slice baby_bear.decic.Decic) (acc : baby_bear.quintic.Quintic) (i : Usize) :
    baby_bear.decic.Decic.batch_inv_loop0 vals n sc acc i =
      (do let r ← baby_bear.decic.Decic.batch_inv_loop0.body vals n sc acc i
          match r with
          | .cont (sc1, acc1, i1) => baby_bear.decic.Decic.batch_inv_loop0 vals n sc1 acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.decic.Decic.batch_inv_loop0
  rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem batch_inv_loop1_step (vs sc2 : Slice baby_bear.decic.Decic)
    (iv : baby_bear.quintic.Quintic) (j : Usize) :
    baby_bear.decic.Decic.batch_inv_loop1 vs sc2 iv j =
      (do let r ← baby_bear.decic.Decic.batch_inv_loop1.body sc2 vs iv j
          match r with
          | .cont (vs1, iv1, j1) => baby_bear.decic.Decic.batch_inv_loop1 vs1 sc2 iv1 j1
          | .done res => ok res) := by
  unfold baby_bear.decic.Decic.batch_inv_loop1
  rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

theorem dot_base_correct (a : Slice baby_bear.decic.Decic) (b : Slice baby_bear.BabyBear)
    (ha : ∀ i < a.val.length, Canon10 (a.val.getD i default))
    (hb : ∀ i < b.val.length, (b.val.getD i default).val < p) :
    ∃ r, baby_bear.decic.Decic.dot_base a b = .ok r ∧ Canon10 r ∧
      absG10 r = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        absG10 (a.val.getD j default) * algebraMap F5 G10 (algebraMap F F5 ((b.val.getD j default).val : F)) := by
  obtain ⟨n, hn_ok, hn_val⟩ := min_len_ok a b
  have hna : n.val ≤ a.val.length := by omega
  have hnb : n.val ≤ b.val.length := by omega
  have hloop0 : ∀ (k : ℕ) (i : Usize) (acc : baby_bear.quintic.ScalarDot) (v : F5),
      i.val + k = n.val → ScalarDotInv acc i.val v →
      ∃ acc', baby_bear.decic.Decic.dot_base_loop0 a b n acc i = .ok acc' ∧
        ScalarDotInv acc' n.val (v + ∑ j ∈ Finset.range k,
          absF5 (a.val.getD (i.val + j) default).lo * algebraMap F F5 ((b.val.getD (i.val + j) default).val : F)) := by
    intro k
    induction k with
    | zero =>
      intro i acc v hik hinv
      rw [dot_base_loop0_step]; unfold baby_bear.decic.Decic.dot_base_loop0.body
      have hlt : ¬ i < n := by change ¬ i.val < n.val; omega
      simp only [hlt, ↓reduceIte, bind_ok, pure, Finset.range_zero, Finset.sum_empty, add_zero]
      exact ⟨acc, rfl, by simpa [show i.val = n.val by omega] using hinv⟩
    | succ k ih =>
      intro i acc v hik hinv
      rw [dot_base_loop0_step]; unfold baby_bear.decic.Decic.dot_base_loop0.body
      have hlt : i < n := by change i.val < n.val; omega
      have hcnt : i.val + 1 < UScalar.size .Usize := by rw [UScalar.size_def]; have := n.hBounds; omega
      obtain ⟨acc1, eacc1, iacc1⟩ := scalar_dot_push_correct hinv hcnt
        (ha i.val (by omega)).1 (hb i.val (by omega))
      have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt hcnt
      obtain ⟨acc', eacc', iacc'⟩ := ih (core.num.Usize.wrapping_add i 1#usize) acc1 _ (by omega)
        (by rw [hi1]; exact iacc1)
      refine ⟨acc', ?_, ?_⟩
      · simp only [hlt, ↓reduceIte, slice_idx_ok a i (by omega), slice_idx_ok b i (by omega),
          eacc1, lift, bind_ok]
        exact eacc'
      · have hsum :
            v + absF5 (a.val.getD i.val default).lo * algebraMap F F5 ((b.val.getD i.val default).val : F) +
              ∑ j ∈ Finset.range k,
                absF5 (a.val.getD ((core.num.Usize.wrapping_add i 1#usize).val + j) default).lo *
                  algebraMap F F5 ((b.val.getD ((core.num.Usize.wrapping_add i 1#usize).val + j) default).val : F) =
            v + ∑ j ∈ Finset.range (k + 1),
              absF5 (a.val.getD (i.val + j) default).lo *
                algebraMap F F5 ((b.val.getD (i.val + j) default).val : F) := by
          rw [Finset.sum_range_succ', hi1]
          simp only [Nat.add_zero]
          have hsc : (∑ j ∈ Finset.range k,
              absF5 (a.val.getD (i.val + 1 + j) default).lo *
                algebraMap F F5 ((b.val.getD (i.val + 1 + j) default).val : F)) =
              ∑ j ∈ Finset.range k,
              absF5 (a.val.getD (i.val + (j + 1)) default).lo *
                algebraMap F F5 ((b.val.getD (i.val + (j + 1)) default).val : F) :=
            Finset.sum_congr rfl fun j _ => by
              have heq : i.val + 1 + j = i.val + (j + 1) := by omega
              rw [heq]
          rw [hsc]; ring
        rw [← hsum]; exact iacc'
  have hloop1 : ∀ (k : ℕ) (i : Usize) (acc : baby_bear.quintic.ScalarDot) (v : F5),
      i.val + k = n.val → ScalarDotInv acc i.val v →
      ∃ acc', baby_bear.decic.Decic.dot_base_loop1 a b n acc i = .ok acc' ∧
        ScalarDotInv acc' n.val (v + ∑ j ∈ Finset.range k,
          absF5 (a.val.getD (i.val + j) default).hi * algebraMap F F5 ((b.val.getD (i.val + j) default).val : F)) := by
    intro k
    induction k with
    | zero =>
      intro i acc v hik hinv
      rw [dot_base_loop1_step]; unfold baby_bear.decic.Decic.dot_base_loop1.body
      have hlt : ¬ i < n := by change ¬ i.val < n.val; omega
      simp only [hlt, ↓reduceIte, bind_ok, pure, Finset.range_zero, Finset.sum_empty, add_zero]
      exact ⟨acc, rfl, by simpa [show i.val = n.val by omega] using hinv⟩
    | succ k ih =>
      intro i acc v hik hinv
      rw [dot_base_loop1_step]; unfold baby_bear.decic.Decic.dot_base_loop1.body
      have hlt : i < n := by change i.val < n.val; omega
      have hcnt : i.val + 1 < UScalar.size .Usize := by rw [UScalar.size_def]; have := n.hBounds; omega
      obtain ⟨acc1, eacc1, iacc1⟩ := scalar_dot_push_correct hinv hcnt
        (ha i.val (by omega)).2 (hb i.val (by omega))
      have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt hcnt
      obtain ⟨acc', eacc', iacc'⟩ := ih (core.num.Usize.wrapping_add i 1#usize) acc1 _ (by omega)
        (by rw [hi1]; exact iacc1)
      refine ⟨acc', ?_, ?_⟩
      · simp only [hlt, ↓reduceIte, slice_idx_ok a i (by omega), slice_idx_ok b i (by omega),
          eacc1, lift, bind_ok]
        exact eacc'
      · have hsum :
            v + absF5 (a.val.getD i.val default).hi * algebraMap F F5 ((b.val.getD i.val default).val : F) +
              ∑ j ∈ Finset.range k,
                absF5 (a.val.getD ((core.num.Usize.wrapping_add i 1#usize).val + j) default).hi *
                  algebraMap F F5 ((b.val.getD ((core.num.Usize.wrapping_add i 1#usize).val + j) default).val : F) =
            v + ∑ j ∈ Finset.range (k + 1),
              absF5 (a.val.getD (i.val + j) default).hi *
                algebraMap F F5 ((b.val.getD (i.val + j) default).val : F) := by
          rw [Finset.sum_range_succ', hi1]
          simp only [Nat.add_zero]
          have hsc : (∑ j ∈ Finset.range k,
              absF5 (a.val.getD (i.val + 1 + j) default).hi *
                algebraMap F F5 ((b.val.getD (i.val + 1 + j) default).val : F)) =
              ∑ j ∈ Finset.range k,
              absF5 (a.val.getD (i.val + (j + 1)) default).hi *
                algebraMap F F5 ((b.val.getD (i.val + (j + 1)) default).val : F) :=
            Finset.sum_congr rfl fun j _ => by
              have heq : i.val + 1 + j = i.val + (j + 1) := by omega
              rw [heq]
          rw [hsc]; ring
        rw [← hsum]; exact iacc'
  obtain ⟨sd0, esd0, isd0⟩ := scalar_dot_new_correct
  obtain ⟨lo1, elo1, ilo1⟩ := hloop0 n.val 0#usize sd0 0 (by simp) isd0
  obtain ⟨hi1, ehi1, ihi1⟩ := hloop1 n.val 0#usize sd0 0 (by simp) isd0
  obtain ⟨q, eq, cq, vq⟩ := scalar_dot_finish_correct lo1
  obtain ⟨q1, eq1, cq1, vq1⟩ := scalar_dot_finish_correct hi1
  refine ⟨⟨q, q1⟩, ?_, ⟨cq, cq1⟩, ?_⟩
  · unfold baby_bear.decic.Decic.dot_base
    dsimp only
    simp only [hn_ok, esd0, elo1, ehi1, eq, eq1, bind_ok]
  · simp only [absG10, vq, vq1, ilo1.2.2, ihi1.2.2, UScalar.ofNatCore_val_eq, zero_add, Nat.zero_add, ← hn_val]
    simp only [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib, map_mul]
    apply Finset.sum_congr rfl; intro j _; ring

theorem dot_f_correct (a : Slice baby_bear.decic.Decic) (b : Slice baby_bear.quintic.Quintic)
    (ha : ∀ i < a.val.length, Canon10 (a.val.getD i default))
    (hb : ∀ i < b.val.length, Canon5 (b.val.getD i default)) :
    ∃ r, baby_bear.decic.Decic.dot_f a b = .ok r ∧ Canon10 r ∧
      absG10 r = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        absG10 (a.val.getD j default) * algebraMap F5 G10 (absF5 (b.val.getD j default)) := by
  obtain ⟨n, hn_ok, hn_val⟩ := min_len_ok a b
  have hna : n.val ≤ a.val.length := by omega
  have hnb : n.val ≤ b.val.length := by omega
  have hloop0 : ∀ (k : ℕ) (i : Usize) (acc : baby_bear.quintic.Quintic),
      i.val + k = n.val → Canon5 acc →
      ∃ acc', baby_bear.decic.Decic.dot_f_loop0 a b n acc i = .ok acc' ∧ Canon5 acc' ∧
        absF5 acc' = absF5 acc + ∑ j ∈ Finset.range k,
          absF5 (a.val.getD (i.val + j) default).lo * absF5 (b.val.getD (i.val + j) default) := by
    intro k
    induction k with
    | zero =>
      intro i acc hik hacc
      rw [dot_f_loop0_step]; unfold baby_bear.decic.Decic.dot_f_loop0.body
      have hlt : ¬ i < n := by change ¬ i.val < n.val; omega
      simp only [hlt, ↓reduceIte, bind_ok, pure, Finset.range_zero, Finset.sum_empty, add_zero]
      exact ⟨acc, rfl, hacc, rfl⟩
    | succ k ih =>
      intro i acc hik hacc
      rw [dot_f_loop0_step]; unfold baby_bear.decic.Decic.dot_f_loop0.body
      have hlt : i < n := by change i.val < n.val; omega
      have hcnt : i.val + 1 < UScalar.size .Usize := by rw [UScalar.size_def]; have := n.hBounds; omega
      obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := BabyBearQuintic.mul_add_correct _ _ _
        (ha i.val (by omega)).1 (hb i.val (by omega)) hacc
      have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt hcnt
      obtain ⟨acc', eacc', cacc', vacc'⟩ := ih (core.num.Usize.wrapping_add i 1#usize) acc1 (by omega) cacc1
      refine ⟨acc', ?_, cacc', ?_⟩
      · simp only [hlt, ↓reduceIte, slice_idx_ok a i (by omega), slice_idx_ok b i (by omega),
          eacc1, lift, bind_ok]
        exact eacc'
      · rw [vacc', vacc1, Finset.sum_range_succ', hi1]
        simp only [Nat.add_zero]
        have hs : (∑ j ∈ Finset.range k, absF5 (a.val.getD (i.val + 1 + j) default).lo *
            absF5 (b.val.getD (i.val + 1 + j) default)) =
            ∑ j ∈ Finset.range k, absF5 (a.val.getD (i.val + (j + 1)) default).lo *
            absF5 (b.val.getD (i.val + (j + 1)) default) :=
          Finset.sum_congr rfl fun j _ => by
            have heq : i.val + 1 + j = i.val + (j + 1) := by omega
            rw [heq]
        rw [hs]; ring
  have hloop1 : ∀ (k : ℕ) (i : Usize) (acc : baby_bear.quintic.Quintic),
      i.val + k = n.val → Canon5 acc →
      ∃ acc', baby_bear.decic.Decic.dot_f_loop1 a b n acc i = .ok acc' ∧ Canon5 acc' ∧
        absF5 acc' = absF5 acc + ∑ j ∈ Finset.range k,
          absF5 (a.val.getD (i.val + j) default).hi * absF5 (b.val.getD (i.val + j) default) := by
    intro k
    induction k with
    | zero =>
      intro i acc hik hacc
      rw [dot_f_loop1_step]; unfold baby_bear.decic.Decic.dot_f_loop1.body
      have hlt : ¬ i < n := by change ¬ i.val < n.val; omega
      simp only [hlt, ↓reduceIte, bind_ok, pure, Finset.range_zero, Finset.sum_empty, add_zero]
      exact ⟨acc, rfl, hacc, rfl⟩
    | succ k ih =>
      intro i acc hik hacc
      rw [dot_f_loop1_step]; unfold baby_bear.decic.Decic.dot_f_loop1.body
      have hlt : i < n := by change i.val < n.val; omega
      have hcnt : i.val + 1 < UScalar.size .Usize := by rw [UScalar.size_def]; have := n.hBounds; omega
      obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := BabyBearQuintic.mul_add_correct _ _ _
        (ha i.val (by omega)).2 (hb i.val (by omega)) hacc
      have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt hcnt
      obtain ⟨acc', eacc', cacc', vacc'⟩ := ih (core.num.Usize.wrapping_add i 1#usize) acc1 (by omega) cacc1
      refine ⟨acc', ?_, cacc', ?_⟩
      · simp only [hlt, ↓reduceIte, slice_idx_ok a i (by omega), slice_idx_ok b i (by omega),
          eacc1, lift, bind_ok]
        exact eacc'
      · rw [vacc', vacc1, Finset.sum_range_succ', hi1]
        simp only [Nat.add_zero]
        have hs : (∑ j ∈ Finset.range k, absF5 (a.val.getD (i.val + 1 + j) default).hi *
            absF5 (b.val.getD (i.val + 1 + j) default)) =
            ∑ j ∈ Finset.range k, absF5 (a.val.getD (i.val + (j + 1)) default).hi *
            absF5 (b.val.getD (i.val + (j + 1)) default) :=
          Finset.sum_congr rfl fun j _ => by
            have heq : i.val + 1 + j = i.val + (j + 1) := by omega
            rw [heq]
        rw [hs]; ring
  obtain ⟨lo, elo, clo, vlo⟩ := hloop0 n.val 0#usize baby_bear.quintic.Quintic.ZERO (by simp) zero_correct.1
  obtain ⟨hi, ehi, chi, vhi⟩ := hloop1 n.val 0#usize baby_bear.quintic.Quintic.ZERO (by simp) zero_correct.1
  refine ⟨⟨lo, hi⟩, ?_, ⟨clo, chi⟩, ?_⟩
  · unfold baby_bear.decic.Decic.dot_f; dsimp only; simp only [hn_ok, elo, ehi, bind_ok]
  · simp only [absG10, vlo, vhi, zero_correct.2, UScalar.ofNatCore_val_eq, zero_add, Nat.zero_add, ← hn_val]
    simp only [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib, map_mul]
    apply Finset.sum_congr rfl; intro j _; ring

theorem dot_product_correct (a b : Slice baby_bear.decic.Decic)
    (ha : ∀ i < a.val.length, Canon10 (a.val.getD i default))
    (hb : ∀ i < b.val.length, Canon10 (b.val.getD i default)) :
    ∃ r, baby_bear.decic.Decic.dot_product a b = .ok r ∧ Canon10 r ∧
      absG10 r = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        absG10 (a.val.getD j default) * absG10 (b.val.getD j default) := by
  obtain ⟨n, hn_ok, hn_val⟩ := min_len_ok a b
  have hna : n.val ≤ a.val.length := by omega
  have hnb : n.val ≤ b.val.length := by omega
  have hloop0 : ∀ (k : ℕ) (i : Usize) (acc : baby_bear.quintic.Quintic),
      i.val + k = n.val → Canon5 acc →
      ∃ acc', baby_bear.decic.Decic.dot_product_loop0 a b n acc i = .ok acc' ∧ Canon5 acc' ∧
        absF5 acc' = absF5 acc + ∑ j ∈ Finset.range k,
          absF5 (a.val.getD (i.val + j) default).lo * absF5 (b.val.getD (i.val + j) default).lo := by
    intro k
    induction k with
    | zero =>
      intro i acc hik hacc
      rw [dot_product_loop0_step]; unfold baby_bear.decic.Decic.dot_product_loop0.body
      have hlt : ¬ i < n := by change ¬ i.val < n.val; omega
      simp only [hlt, ↓reduceIte, bind_ok, pure, Finset.range_zero, Finset.sum_empty, add_zero]
      exact ⟨acc, rfl, hacc, rfl⟩
    | succ k ih =>
      intro i acc hik hacc
      rw [dot_product_loop0_step]; unfold baby_bear.decic.Decic.dot_product_loop0.body
      have hlt : i < n := by change i.val < n.val; omega
      have hcnt : i.val + 1 < UScalar.size .Usize := by rw [UScalar.size_def]; have := n.hBounds; omega
      obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := BabyBearQuintic.mul_add_correct _ _ _
        (ha i.val (by omega)).1 (hb i.val (by omega)).1 hacc
      have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt hcnt
      obtain ⟨acc', eacc', cacc', vacc'⟩ := ih (core.num.Usize.wrapping_add i 1#usize) acc1 (by omega) cacc1
      refine ⟨acc', ?_, cacc', ?_⟩
      · simp only [hlt, ↓reduceIte, slice_idx_ok a i (by omega), slice_idx_ok b i (by omega),
          eacc1, lift, bind_ok]
        exact eacc'
      · rw [vacc', vacc1, Finset.sum_range_succ', hi1]
        simp only [Nat.add_zero]
        have hs : (∑ j ∈ Finset.range k, absF5 (a.val.getD (i.val + 1 + j) default).lo *
            absF5 (b.val.getD (i.val + 1 + j) default).lo) =
            ∑ j ∈ Finset.range k, absF5 (a.val.getD (i.val + (j + 1)) default).lo *
            absF5 (b.val.getD (i.val + (j + 1)) default).lo :=
          Finset.sum_congr rfl fun j _ => by
            have heq : i.val + 1 + j = i.val + (j + 1) := by omega
            rw [heq]
        rw [hs]; ring
  have hloop1 : ∀ (k : ℕ) (i : Usize) (acc : baby_bear.quintic.Quintic),
      i.val + k = n.val → Canon5 acc →
      ∃ acc', baby_bear.decic.Decic.dot_product_loop1 a b n acc i = .ok acc' ∧ Canon5 acc' ∧
        absF5 acc' = absF5 acc + ∑ j ∈ Finset.range k,
          absF5 (a.val.getD (i.val + j) default).hi * absF5 (b.val.getD (i.val + j) default).hi := by
    intro k
    induction k with
    | zero =>
      intro i acc hik hacc
      rw [dot_product_loop1_step]; unfold baby_bear.decic.Decic.dot_product_loop1.body
      have hlt : ¬ i < n := by change ¬ i.val < n.val; omega
      simp only [hlt, ↓reduceIte, bind_ok, pure, Finset.range_zero, Finset.sum_empty, add_zero]
      exact ⟨acc, rfl, hacc, rfl⟩
    | succ k ih =>
      intro i acc hik hacc
      rw [dot_product_loop1_step]; unfold baby_bear.decic.Decic.dot_product_loop1.body
      have hlt : i < n := by change i.val < n.val; omega
      have hcnt : i.val + 1 < UScalar.size .Usize := by rw [UScalar.size_def]; have := n.hBounds; omega
      obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := BabyBearQuintic.mul_add_correct _ _ _
        (ha i.val (by omega)).2 (hb i.val (by omega)).2 hacc
      have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt hcnt
      obtain ⟨acc', eacc', cacc', vacc'⟩ := ih (core.num.Usize.wrapping_add i 1#usize) acc1 (by omega) cacc1
      refine ⟨acc', ?_, cacc', ?_⟩
      · simp only [hlt, ↓reduceIte, slice_idx_ok a i (by omega), slice_idx_ok b i (by omega),
          eacc1, lift, bind_ok]
        exact eacc'
      · rw [vacc', vacc1, Finset.sum_range_succ', hi1]
        simp only [Nat.add_zero]
        have hs : (∑ j ∈ Finset.range k, absF5 (a.val.getD (i.val + 1 + j) default).hi *
            absF5 (b.val.getD (i.val + 1 + j) default).hi) =
            ∑ j ∈ Finset.range k, absF5 (a.val.getD (i.val + (j + 1)) default).hi *
            absF5 (b.val.getD (i.val + (j + 1)) default).hi :=
          Finset.sum_congr rfl fun j _ => by
            have heq : i.val + 1 + j = i.val + (j + 1) := by omega
            rw [heq]
        rw [hs]; ring
  have hloop2 : ∀ (k : ℕ) (i : Usize) (acc : baby_bear.quintic.Quintic),
      i.val + k = n.val → Canon5 acc →
      ∃ acc', baby_bear.decic.Decic.dot_product_loop2 a b n acc i = .ok acc' ∧ Canon5 acc' ∧
        absF5 acc' = absF5 acc + ∑ j ∈ Finset.range k,
          (absF5 (a.val.getD (i.val + j) default).lo + absF5 (a.val.getD (i.val + j) default).hi) *
          (absF5 (b.val.getD (i.val + j) default).lo + absF5 (b.val.getD (i.val + j) default).hi) := by
    intro k
    induction k with
    | zero =>
      intro i acc hik hacc
      rw [dot_product_loop2_step]; unfold baby_bear.decic.Decic.dot_product_loop2.body
      have hlt : ¬ i < n := by change ¬ i.val < n.val; omega
      simp only [hlt, ↓reduceIte, bind_ok, pure, Finset.range_zero, Finset.sum_empty, add_zero]
      exact ⟨acc, rfl, hacc, rfl⟩
    | succ k ih =>
      intro i acc hik hacc
      rw [dot_product_loop2_step]; unfold baby_bear.decic.Decic.dot_product_loop2.body
      have hlt : i < n := by change i.val < n.val; omega
      have hcnt : i.val + 1 < UScalar.size .Usize := by rw [UScalar.size_def]; have := n.hBounds; omega
      obtain ⟨sa, esa, csa, vsa⟩ := BabyBearQuintic.add_correct _ _ (ha i.val (by omega)).1 (ha i.val (by omega)).2
      obtain ⟨sb, esb, csb, vsb⟩ := BabyBearQuintic.add_correct _ _ (hb i.val (by omega)).1 (hb i.val (by omega)).2
      obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := BabyBearQuintic.mul_add_correct sa sb acc csa csb hacc
      have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt hcnt
      obtain ⟨acc', eacc', cacc', vacc'⟩ := ih (core.num.Usize.wrapping_add i 1#usize) acc1 (by omega) cacc1
      refine ⟨acc', ?_, cacc', ?_⟩
      · simp only [hlt, ↓reduceIte, slice_idx_ok a i (by omega), slice_idx_ok b i (by omega),
          esa, esb, eacc1, lift, bind_ok]
        exact eacc'
      · rw [vacc', vacc1, vsa, vsb, Finset.sum_range_succ', hi1]
        simp only [Nat.add_zero]
        have hs : (∑ j ∈ Finset.range k,
            (absF5 (a.val.getD (i.val + 1 + j) default).lo + absF5 (a.val.getD (i.val + 1 + j) default).hi) *
            (absF5 (b.val.getD (i.val + 1 + j) default).lo + absF5 (b.val.getD (i.val + 1 + j) default).hi)) =
            ∑ j ∈ Finset.range k,
            (absF5 (a.val.getD (i.val + (j + 1)) default).lo + absF5 (a.val.getD (i.val + (j + 1)) default).hi) *
            (absF5 (b.val.getD (i.val + (j + 1)) default).lo + absF5 (b.val.getD (i.val + (j + 1)) default).hi) :=
          Finset.sum_congr rfl fun j _ => by
            have heq : i.val + 1 + j = i.val + (j + 1) := by omega
            rw [heq]
        rw [hs]; ring
  obtain ⟨s0, es0, cs0, vs0⟩ := hloop0 n.val 0#usize baby_bear.quintic.Quintic.ZERO (by simp) zero_correct.1
  obtain ⟨s1, es1, cs1, vs1⟩ := hloop1 n.val 0#usize baby_bear.quintic.Quintic.ZERO (by simp) zero_correct.1
  obtain ⟨s2, es2, cs2, vs2⟩ := hloop2 n.val 0#usize baby_bear.quintic.Quintic.ZERO (by simp) zero_correct.1
  have ⟨c00, c01, c02, c03, c04⟩ := cs0
  have ⟨c10, c11, c12, c13, c14⟩ := cs1
  have step : ∀ {u v : U32}, u.val < p → v.val < p →
      ∃ r : U32,
        baby_bear.quintic.red1
          (core.num.U64.wrapping_add (UScalar.cast .U64 u)
            (core.num.U64.wrapping_mul baby_bear.decic.W_U64 (UScalar.cast .U64 v))) = .ok r ∧
        r.val < p ∧ (r.val : F) = (u.val : F) + 11 * (v.val : F) := by
    intro u v hu hv
    have hW : Fits baby_bear.decic.W_U64 11 11 := ⟨le_of_eq W10_val, by rw [W10_val]; norm_num⟩
    exact fits_red1 (fits_add (fits_cast hu) (fits_mul hW (fits_cast hv) (by decide)) (by decide))
  obtain ⟨l0, el0, cl0, vl0⟩ := step c00 c10
  obtain ⟨l1, el1, cl1, vl1⟩ := step c01 c11
  obtain ⟨l2, el2, cl2, vl2⟩ := step c02 c12
  obtain ⟨l3, el3, cl3, vl3⟩ := step c03 c13
  obtain ⟨l4, el4, cl4, vl4⟩ := step c04 c14
  obtain ⟨q, eq, cq, vq⟩ := BabyBearQuintic.sub_correct s2 s0 cs2 cs0
  obtain ⟨hi, ehi, chi, vhi⟩ := BabyBearQuintic.sub_correct q s1 cq cs1
  refine ⟨⟨five l0 l1 l2 l3 l4, hi⟩, ?_, ⟨⟨cl0, cl1, cl2, cl3, cl4⟩, chi⟩, ?_⟩
  · unfold baby_bear.decic.Decic.dot_product
    dsimp only
    simp only [hn_ok, es0, es1, es2, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok,
      el0, el1, el2, el3, el4, eq, ehi]
    rfl
  · have hlo_v : absF5 (five l0 l1 l2 l3 l4) = absF5 s0 + algebraMap F F5 11 * absF5 s1 := by
      rw [abs_five, vl0, vl1, vl2, vl3, vl4, eval5_add]
      have h11 : eval5 (11 * ((q5Limb s1 0).val : F)) (11 * ((q5Limb s1 1).val : F))
          (11 * ((q5Limb s1 2).val : F)) (11 * ((q5Limb s1 3).val : F)) (11 * ((q5Limb s1 4).val : F)) =
          algebraMap F F5 11 * absF5 s1 := by
        simp only [absF5, eval5, map_mul]; ring
      rw [h11]; rfl
    simp only [absG10, hlo_v, vhi, vq, vs0, vs1, vs2, zero_correct.2, UScalar.ofNatCore_val_eq,
      zero_add, Nat.zero_add, ← hn_val]
    simp only [map_add, map_sub, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    linear_combination -(algebraMap F5 G10 (absF5 (a.val.getD j default).hi) *
      algebraMap F5 G10 (absF5 (b.val.getD j default).hi)) * yG10_sq

/-! ## `batch_inv` -/

theorem batch_inv_correct (vals scratch : Slice baby_bear.decic.Decic)
    (hv : ∀ i < vals.val.length, Canon10 (vals.val.getD i default)) :
    ∃ (okb : Bool) (vals' scratch' : Slice baby_bear.decic.Decic),
      baby_bear.decic.Decic.batch_inv vals scratch = .ok (okb, vals', scratch') ∧
      (okb = true ↔ vals.val.length = 0 ∨
        (vals.val.length ≤ scratch.val.length ∧ ∀ i < vals.val.length, absG10 (vals.val.getD i default) ≠ 0)) ∧
      (okb = false → vals' = vals) ∧
      (okb = true → vals'.val.length = vals.val.length ∧
        ∀ i < vals.val.length, Canon10 (vals'.val.getD i default) ∧
          absG10 (vals.val.getD i default) * absG10 (vals'.val.getD i default) = 1) := by
  let N := vals.val.length
  let normF : ℕ → F5 := fun j =>
    absF5 (vals.val.getD j default).lo ^ 2 - algebraMap F F5 11 * absF5 (vals.val.getD j default).hi ^ 2
  by_cases hn0 : Slice.len vals = 0#usize
  · have hlen0 : vals.val.length = 0 := by
      have := congrArg UScalar.val hn0; simpa [Slice.len_val, Slice.length] using this
    unfold baby_bear.decic.Decic.batch_inv
    simp only [hn0, ↓reduceIte]
    exact ⟨true, vals, scratch, rfl, by simp [hlen0], Bool.noConfusion,
      fun _ => ⟨rfl, fun i hi => by omega⟩⟩
  · have hlen_pos : 0 < vals.val.length := by
      by_contra h
      apply hn0
      exact UScalar.eq_of_val_eq (by simp only [Slice.len_val, Slice.length, UScalar.ofNatCore_val_eq]; omega)
    by_cases hsc : Slice.len scratch < Slice.len vals
    · have hlt : scratch.val.length < vals.val.length := by
        change (Slice.len scratch).val < (Slice.len vals).val at hsc
        simpa [Slice.len_val, Slice.length] using hsc
      unfold baby_bear.decic.Decic.batch_inv
      simp only [hn0, hsc, ↓reduceIte]
      refine ⟨false, vals, scratch, rfl, ?_, fun _ => rfl, Bool.noConfusion⟩
      exact ⟨Bool.noConfusion, fun h => by rcases h with h0 | ⟨hle, _⟩ <;> omega⟩
    · have hle : vals.val.length ≤ scratch.val.length := by
        change ¬ (Slice.len scratch).val < (Slice.len vals).val at hsc
        simp only [Slice.len_val, Slice.length] at hsc; omega
      let n := Slice.len vals
      have hn_val : n.val = vals.val.length := by simp [n, Slice.len_val, Slice.length]
      let s1 : Slice baby_bear.decic.Decic := Slice.from (scratch.val.slice 0 n.val) (by scalar_tac)
      have hs1_len : s1.val.length = N := by simp [s1, List.slice, N, hn_val]; omega
      let back : Slice baby_bear.decic.Decic → Slice baby_bear.decic.Decic :=
        fun o => Slice.from (List.setSlice! scratch.val 0 o.val) (by scalar_tac)
      have hmut_ok : core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice baby_bear.decic.Decic)
          scratch { «end» := n } = .ok (s1, back) := by
        have hle' : n.val ≤ scratch.length := by simpa [Slice.length, hn_val] using hle
        simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
          UScalar.le_equiv, Slice.length] at hle' ⊢
        simp [hle', s1, back]
      have hloop0 : ∀ (k : ℕ) (i : Usize) (sc : Slice baby_bear.decic.Decic) (acc : baby_bear.quintic.Quintic),
          i.val + k = N → sc.val.length = N → Canon5 acc →
          absF5 acc = ∏ j ∈ Finset.range i.val, normF j →
          (∀ j < i.val, Canon10 (sc.val.getD j default) ∧
            absF5 (sc.val.getD j default).lo = ∏ m ∈ Finset.range j, normF m ∧
            absF5 (sc.val.getD j default).hi = normF j) →
          ∃ sc' acc', baby_bear.decic.Decic.batch_inv_loop0 vals n sc acc i = .ok (sc', acc') ∧
            sc'.val.length = N ∧ Canon5 acc' ∧
            absF5 acc' = ∏ j ∈ Finset.range N, normF j ∧
            (∀ j < N, Canon10 (sc'.val.getD j default) ∧
              absF5 (sc'.val.getD j default).lo = ∏ m ∈ Finset.range j, normF m ∧
              absF5 (sc'.val.getD j default).hi = normF j) := by
        intro k
        induction k with
        | zero =>
          intro i sc acc hik hsc_len hacc vacc hpref
          rw [batch_inv_loop0_step]; unfold baby_bear.decic.Decic.batch_inv_loop0.body
          have hlt : ¬ i < n := by change ¬ i.val < n.val; omega
          have hiN : i.val = N := by omega
          refine ⟨sc, acc, ?_, hsc_len, hacc, hiN ▸ vacc, hiN ▸ hpref⟩
          simp only [hlt, ↓reduceIte, bind_ok]
        | succ k ih =>
          intro i sc acc hik hsc_len hacc vacc hpref
          rw [batch_inv_loop0_step]; unfold baby_bear.decic.Decic.batch_inv_loop0.body
          have hlt : i < n := by change i.val < n.val; omega
          have hi_lt : i.val < vals.val.length := by omega
          obtain ⟨nm, enm, cnm, vnm⟩ := norm_sq_diff_correct _ _ (hv i.val hi_lt).1 (hv i.val hi_lt).2
          have hupd : Slice.update sc i ⟨acc, nm⟩ = .ok (sc.set i ⟨acc, nm⟩) := by
            simp [Slice.update, Slice.set, Slice.setAtNat, List.getElem?_eq_getElem (by omega : i.val < sc.val.length)]
          obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := BabyBearQuintic.mul_correct acc nm hacc cnm
          have hcnt : i.val + 1 < UScalar.size .Usize := by
            rw [UScalar.size_def]; have := n.hBounds; omega
          have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt hcnt
          have hsc1_len : (sc.set i ⟨acc, nm⟩).val.length = N := by simp [Slice.set, Slice.setAtNat, hsc_len]
          have hpref1 : ∀ j < i.val + 1, Canon10 ((sc.set i ⟨acc, nm⟩).val.getD j default) ∧
              absF5 ((sc.set i ⟨acc, nm⟩).val.getD j default).lo = ∏ m ∈ Finset.range j, normF m ∧
              absF5 ((sc.set i ⟨acc, nm⟩).val.getD j default).hi = normF j := by
            intro j hj
            have hset_val : (sc.set i ⟨acc, nm⟩).val = sc.val.set i.val ⟨acc, nm⟩ := by simp [Slice.set, Slice.setAtNat]
            rw [hset_val]
            by_cases hji : j = i.val
            · subst hji
              rw [List.getD_eq_getElem _ _ (by simp [hsc_len]; omega), List.getElem_set_self]
              exact ⟨⟨hacc, cnm⟩, vacc, vnm⟩
            · rw [List.getD_eq_getElem _ _ (by simp [hsc_len]; omega), List.getElem_set_ne (by omega),
                ← List.getD_eq_getElem _ _ (by omega)]
              exact hpref j (by omega)
          obtain ⟨sc', acc', eloop, hsc'_len, cacc', vacc', hpref'⟩ := ih (core.num.Usize.wrapping_add i 1#usize)
            (sc.set i ⟨acc, nm⟩) acc1 (by omega) hsc1_len cacc1
            (by rw [hi1, Finset.prod_range_succ, vacc1, vacc, vnm])
            (by rw [hi1]; exact hpref1)
          refine ⟨sc', acc', ?_, hsc'_len, cacc', vacc', hpref'⟩
          simp only [hlt, ↓reduceIte, slice_idx_ok vals i hi_lt, enm, hupd, eacc1, lift, bind_ok]
          exact eloop
      obtain ⟨sc2, acc, eloop0, hsc2_len, cacc, vacc, hpref⟩ := hloop0 N 0#usize s1 baby_bear.quintic.Quintic.ONE
        (by simp) hs1_len one_correct.1 (by simp [one_correct.2])
        (fun j hj => by simp only [UScalar.ofNatCore_val_eq] at hj; omega)
      obtain ⟨hinv0, hinv1⟩ := inv_f_correct acc cacc
      by_cases hall : ∀ i < N, absG10 (vals.val.getD i default) ≠ 0
      · have hnorm_ne : ∀ i < N, normF i ≠ 0 := by
          intro i hi h0; apply hall i hi; rw [absG10_zero_iff]; exact (norm_zero_iff _ _).mp h0
        have hacc_ne : absF5 acc ≠ 0 := by
          rw [vacc]; exact Finset.prod_ne_zero_iff.mpr (fun j hj => hnorm_ne j (Finset.mem_range.mp hj))
        obtain ⟨iv0, eiv0, civ0, viv0⟩ := hinv1 hacc_ne
        have hloop1 : ∀ (m : ℕ) (j : Usize) (vs : Slice baby_bear.decic.Decic) (iv : baby_bear.quintic.Quintic),
            j.val = m → j.val ≤ N → vs.val.length = N → Canon5 iv →
            absF5 iv * (∏ r ∈ Finset.range m, normF r) = 1 →
            (∀ k < m, vs.val.getD k default = vals.val.getD k default) →
            (∀ k, m ≤ k → k < N → Canon10 (vs.val.getD k default) ∧
              absG10 (vals.val.getD k default) * absG10 (vs.val.getD k default) = 1) →
            ∃ vs', baby_bear.decic.Decic.batch_inv_loop1 vs sc2 iv j = .ok vs' ∧
              vs'.val.length = N ∧
              ∀ k < N, Canon10 (vs'.val.getD k default) ∧
                absG10 (vals.val.getD k default) * absG10 (vs'.val.getD k default) = 1 := by
          intro m
          induction m with
          | zero =>
            intro j vs iv hj _ hvs_len _ _ _ hdone
            rw [batch_inv_loop1_step]; unfold baby_bear.decic.Decic.batch_inv_loop1.body
            have hgt : ¬ j > 0#usize := by change ¬ j.val > 0; omega
            refine ⟨vs, ?_, hvs_len, fun k hk => hdone k (by omega) hk⟩
            simp only [hgt, ↓reduceIte, bind_ok]
          | succ m ih =>
            intro j vs iv hj hjN hvs_len civ viv hkeep hdone
            rw [batch_inv_loop1_step]; unfold baby_bear.decic.Decic.batch_inv_loop1.body
            have hgt : j > 0#usize := by change j.val > 0; omega
            let j1 := core.num.Usize.wrapping_sub j 1#usize
            have hj1 : j1.val = m := by
              rw [show j1 = core.num.Usize.wrapping_sub j 1#usize from rfl, core.num.Usize.wrapping_sub_val_eq]
              have hlt : j.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact j.hBounds
              have h2 : j.val + (UScalar.size .Usize - 1) = UScalar.size .Usize + m := by omega
              change (j.val + (UScalar.size .Usize - 1)) % UScalar.size .Usize = m
              rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have hmN : m < N := by omega
            obtain ⟨csc_m, vsc_lo, vsc_hi⟩ := hpref m hmN
            obtain ⟨inv_nm, einv_nm, cinv_nm, vinv_nm⟩ := BabyBearQuintic.mul_correct _ iv csc_m.1 civ
            obtain ⟨iv1, eiv1, civ1, viv1⟩ := BabyBearQuintic.mul_correct iv _ civ csc_m.2
            have hvs_m : vs.val.getD m default = vals.val.getD m default := hkeep m (by omega)
            have hcm : Canon10 (vs.val.getD m default) := by rw [hvs_m]; exact hv m hmN
            obtain ⟨q, eq, cq, vq⟩ := BabyBearQuintic.mul_correct _ inv_nm hcm.1 cinv_nm
            obtain ⟨q1, eq1, cq1, vq1⟩ := BabyBearQuintic.mul_correct _ inv_nm hcm.2 cinv_nm
            obtain ⟨q2, eq2, cq2, vq2⟩ := BabyBearQuintic.neg_correct q1 cq1
            have hupd : Slice.update vs j1 ⟨q, q2⟩ = .ok (vs.set j1 ⟨q, q2⟩) := by
              simp [Slice.update, Slice.set, Slice.setAtNat, List.getElem?_eq_getElem (by omega : j1.val < vs.val.length)]
            have hpr : ∏ r ∈ Finset.range (m + 1), normF r = (∏ r ∈ Finset.range m, normF r) * normF m :=
              Finset.prod_range_succ normF m
            rw [hpr] at viv
            have hiv1_prod : absF5 iv1 * (∏ r ∈ Finset.range m, normF r) = 1 := by
              rw [viv1, vsc_hi]; linear_combination viv
            have hinv_nm_mul : normF m * absF5 inv_nm = 1 := by
              rw [vinv_nm, vsc_lo]; linear_combination viv
            have hm_inv : absG10 (vals.val.getD m default) * absG10 ⟨q, q2⟩ = 1 := by
              simp only [absG10, vq, vq2, vq1, hvs_m, map_neg, map_mul]
              have h1 : algebraMap F5 G10 (normF m * absF5 inv_nm) = 1 := by rw [hinv_nm_mul, map_one]
              simp only [normF, map_mul, map_sub, map_pow] at h1
              linear_combination h1 - algebraMap F5 G10 (absF5 (vals.val.getD m default).hi) ^ 2 *
                algebraMap F5 G10 (absF5 inv_nm) * yG10_sq
            obtain ⟨vs', evs', hvs'_len, hvs'_done⟩ := ih j1 (vs.set j1 ⟨q, q2⟩) iv1 hj1 (by omega)
              (by simp [Slice.set, Slice.setAtNat, hvs_len]) civ1 hiv1_prod
              (fun k hk => by
                have hset_val : (vs.set j1 ⟨q, q2⟩).val = vs.val.set m ⟨q, q2⟩ := by simp [Slice.set, Slice.setAtNat, hj1]
                rw [hset_val, List.getD_eq_getElem _ _ (by simp [hvs_len]; omega),
                  List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ _ (by omega)]
                exact hkeep k (by omega))
              (fun k hk1 hk2 => by
                have hset_val : (vs.set j1 ⟨q, q2⟩).val = vs.val.set m ⟨q, q2⟩ := by simp [Slice.set, Slice.setAtNat, hj1]
                rw [hset_val]
                by_cases hkm : k = m
                · subst hkm
                  rw [List.getD_eq_getElem _ _ (by simp [hvs_len]; omega), List.getElem_set_self]
                  exact ⟨⟨cq, cq2⟩, hm_inv⟩
                · rw [List.getD_eq_getElem _ _ (by simp [hvs_len]; omega),
                    List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ _ (by omega)]
                  exact hdone k (by omega) hk2)
            refine ⟨vs', ?_, hvs'_len, hvs'_done⟩
            simp only [hgt, ↓reduceIte, lift, bind_ok]
            simp only [show core.num.Usize.wrapping_sub j 1#usize = j1 from rfl,
              slice_idx_ok sc2 j1 (by omega), slice_idx_ok vs j1 (by omega),
              hj1, einv_nm, eiv1, eq, eq1, eq2, hupd, bind_ok]
            exact evs'
        obtain ⟨vals1, eloop1, hvals1_len, hvals1_done⟩ := hloop1 N n vals iv0
          hn_val (by omega) rfl civ0
          (by rw [← vacc, mul_comm]; exact viv0)
          (fun k _ => rfl) (fun k hk1 hk2 => by omega)
        refine ⟨true, vals1, back sc2, ?_, ⟨fun _ => Or.inr ⟨hle, hall⟩, fun _ => rfl⟩, Bool.noConfusion,
          fun _ => ⟨hvals1_len, hvals1_done⟩⟩
        unfold baby_bear.decic.Decic.batch_inv
        dsimp only
        simp only [hn0, hsc, ↓reduceIte]
        refine ok_bind hmut_ok (ok_bind eloop0 (ok_bind eiv0 (ok_bind eloop1 rfl)))
      · push_neg at hall
        obtain ⟨k, hkN, hk0⟩ := hall
        have hnk0 : normF k = 0 := by
          obtain ⟨hlo, hhi⟩ := (absG10_zero_iff _).mp hk0
          dsimp only [normF]; rw [hlo, hhi]; ring
        have hacc0 : absF5 acc = 0 := by
          rw [vacc]; exact Finset.prod_eq_zero (Finset.mem_range.mpr hkN) hnk0
        refine ⟨false, vals, back sc2, ?_, ?_, fun _ => rfl, Bool.noConfusion⟩
        · unfold baby_bear.decic.Decic.batch_inv
          dsimp only
          simp only [hn0, hsc, ↓reduceIte]
          refine ok_bind hmut_ok (ok_bind eloop0 (ok_bind (hinv0 hacc0) rfl))
        · constructor
          · exact Bool.noConfusion
          · rintro (h0 | ⟨_, hall'⟩)
            · omega
            · exact absurd hk0 (hall' k hkN)

private theorem batch_inv_into_loop0_step
    (xs out : Slice baby_bear.decic.Decic) (n : Usize) (acc : baby_bear.quintic.Quintic) (i : Usize) :
    baby_bear.decic.Decic.batch_inv_into_loop0 xs out n acc i =
      (do let r ← baby_bear.decic.Decic.batch_inv_into_loop0.body xs n out acc i
          match r with
          | .cont (out1, acc1, i1) =>
            baby_bear.decic.Decic.batch_inv_into_loop0 xs out1 n acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.decic.Decic.batch_inv_into_loop0; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem batch_inv_into_loop1_step
    (xs out : Slice baby_bear.decic.Decic) (inv_acc : baby_bear.quintic.Quintic) (j : Usize) :
    baby_bear.decic.Decic.batch_inv_into_loop1 xs out inv_acc j =
      (do let r ← baby_bear.decic.Decic.batch_inv_into_loop1.body xs out inv_acc j
          match r with
          | .cont (out1, inv_acc1, j1) =>
            baby_bear.decic.Decic.batch_inv_into_loop1 xs out1 inv_acc1 j1
          | .done res => ok res) := by
  unfold baby_bear.decic.Decic.batch_inv_into_loop1; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

theorem batch_inv_into_correct (xs out : Slice baby_bear.decic.Decic)
    (hxs : ∀ i < xs.val.length, Canon10 (xs.val.getD i default)) :
    ∃ (okb : Bool) (out' : Slice baby_bear.decic.Decic),
      baby_bear.decic.Decic.batch_inv_into xs out = .ok (okb, out') ∧
      (okb = true ↔ out.val.length = xs.val.length ∧
        ∀ i < xs.val.length, absG10 (xs.val.getD i default) ≠ 0) ∧
      (okb = true → out'.val.length = xs.val.length ∧
        ∀ i < xs.val.length, Canon10 (out'.val.getD i default) ∧
          absG10 (xs.val.getD i default) * absG10 (out'.val.getD i default) = 1) := by
  let N := xs.val.length
  let normF : ℕ → F5 := fun j =>
    absF5 (xs.val.getD j default).lo ^ 2 - algebraMap F F5 11 * absF5 (xs.val.getD j default).hi ^ 2
  by_cases hne_len : (Slice.len out != Slice.len xs) = true
  · have hneq : out.val.length ≠ xs.val.length := by
      intro e; exact bne_iff_ne.mp hne_len (UScalar.eq_of_val_eq (by simpa [Slice.len_val, Slice.length] using e))
    unfold baby_bear.decic.Decic.batch_inv_into
    simp only [hne_len, ↓reduceIte]
    exact ⟨false, out, rfl, ⟨Bool.noConfusion, fun h => absurd h.1 hneq⟩, Bool.noConfusion⟩
  · have heq_len : out.val.length = xs.val.length := by
      have h : Slice.len out = Slice.len xs := by by_contra h'; exact hne_len (bne_iff_ne.mpr h')
      have hv := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length] using hv
    by_cases hn0 : Slice.len xs = 0#usize
    · have hlen0 : xs.val.length = 0 := by
        have := congrArg UScalar.val hn0; simpa [Slice.len_val, Slice.length] using this
      unfold baby_bear.decic.Decic.batch_inv_into
      simp only [hne_len, Bool.false_eq_true, ↓reduceIte]
      simp only [hn0, ↓reduceIte]
      exact ⟨true, out, rfl, ⟨fun _ => ⟨heq_len, fun i hi => by omega⟩, fun _ => rfl⟩,
        fun _ => ⟨heq_len, fun i hi => by omega⟩⟩
    · have hlen_pos : 0 < xs.val.length := by
        by_contra h
        apply hn0
        exact UScalar.eq_of_val_eq (by simp only [Slice.len_val, Slice.length, UScalar.ofNatCore_val_eq]; omega)
      let n := Slice.len xs
      have hn_val : n.val = N := by simp [n, N, Slice.len_val, Slice.length]
      have hloop0 : ∀ (k : ℕ) (i : Usize) (os : Slice baby_bear.decic.Decic) (acc : baby_bear.quintic.Quintic),
          i.val + k = N → os.val.length = N → Canon5 acc →
          absF5 acc = ∏ j ∈ Finset.range i.val, normF j →
          (∀ j < i.val, Canon10 (os.val.getD j default) ∧
            absF5 (os.val.getD j default).lo = ∏ m ∈ Finset.range j, normF m ∧
            absF5 (os.val.getD j default).hi = normF j) →
          ∃ os' acc', baby_bear.decic.Decic.batch_inv_into_loop0 xs os n acc i = .ok (os', acc') ∧
            os'.val.length = N ∧ Canon5 acc' ∧
            absF5 acc' = ∏ j ∈ Finset.range N, normF j ∧
            (∀ j < N, Canon10 (os'.val.getD j default) ∧
              absF5 (os'.val.getD j default).lo = ∏ m ∈ Finset.range j, normF m ∧
              absF5 (os'.val.getD j default).hi = normF j) := by
        intro k
        induction k with
        | zero =>
          intro i os acc hik hos_len hacc vacc hpref
          rw [batch_inv_into_loop0_step]; unfold baby_bear.decic.Decic.batch_inv_into_loop0.body
          have hlt : ¬ i < n := by change ¬ i.val < n.val; omega
          have hiN : i.val = N := by omega
          refine ⟨os, acc, ?_, hos_len, hacc, hiN ▸ vacc, hiN ▸ hpref⟩
          simp only [hlt, ↓reduceIte, bind_ok]
        | succ k ih =>
          intro i os acc hik hos_len hacc vacc hpref
          rw [batch_inv_into_loop0_step]; unfold baby_bear.decic.Decic.batch_inv_into_loop0.body
          have hlt : i < n := by change i.val < n.val; omega
          have hi_lt : i.val < xs.val.length := by omega
          obtain ⟨nm, enm, cnm, vnm⟩ := norm_sq_diff_correct _ _ (hxs i.val hi_lt).1 (hxs i.val hi_lt).2
          have hupd : Slice.update os i ⟨acc, nm⟩ = .ok (os.set i ⟨acc, nm⟩) := by
            simp [Slice.update, Slice.set, Slice.setAtNat, List.getElem?_eq_getElem (by omega : i.val < os.val.length)]
          obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := BabyBearQuintic.mul_correct acc nm hacc cnm
          have hcnt : i.val + 1 < UScalar.size .Usize := by
            rw [UScalar.size_def]; have := n.hBounds; omega
          have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt hcnt
          have hos1_len : (os.set i ⟨acc, nm⟩).val.length = N := by simp [Slice.set, Slice.setAtNat, hos_len]
          have hpref1 : ∀ j < i.val + 1, Canon10 ((os.set i ⟨acc, nm⟩).val.getD j default) ∧
              absF5 ((os.set i ⟨acc, nm⟩).val.getD j default).lo = ∏ m ∈ Finset.range j, normF m ∧
              absF5 ((os.set i ⟨acc, nm⟩).val.getD j default).hi = normF j := by
            intro j hj
            have hset_val : (os.set i ⟨acc, nm⟩).val = os.val.set i.val ⟨acc, nm⟩ := by simp [Slice.set, Slice.setAtNat]
            rw [hset_val]
            by_cases hji : j = i.val
            · subst hji
              rw [List.getD_eq_getElem _ _ (by simp [hos_len]; omega), List.getElem_set_self]
              exact ⟨⟨hacc, cnm⟩, vacc, vnm⟩
            · rw [List.getD_eq_getElem _ _ (by simp [hos_len]; omega), List.getElem_set_ne (by omega),
                ← List.getD_eq_getElem _ _ (by omega)]
              exact hpref j (by omega)
          obtain ⟨os', acc', eloop, hos'_len, cacc', vacc', hpref'⟩ := ih (core.num.Usize.wrapping_add i 1#usize)
            (os.set i ⟨acc, nm⟩) acc1 (by omega) hos1_len cacc1
            (by rw [hi1, Finset.prod_range_succ, vacc1, vacc, vnm])
            (by rw [hi1]; exact hpref1)
          refine ⟨os', acc', ?_, hos'_len, cacc', vacc', hpref'⟩
          simp only [hlt, ↓reduceIte, slice_idx_ok xs i hi_lt, enm, hupd, eacc1, lift, bind_ok]
          exact eloop
      obtain ⟨out1, acc, eloop0, hout1_len, cacc, vacc, hpref⟩ := hloop0 N 0#usize out baby_bear.quintic.Quintic.ONE
        (by simp) heq_len one_correct.1 (by simp [one_correct.2])
        (fun j hj => by simp only [UScalar.ofNatCore_val_eq] at hj; omega)
      obtain ⟨hinv0, hinv1⟩ := inv_f_correct acc cacc
      by_cases hall : ∀ i < N, absG10 (xs.val.getD i default) ≠ 0
      · have hnorm_ne : ∀ i < N, normF i ≠ 0 := by
          intro i hi h0; apply hall i hi; rw [absG10_zero_iff]; exact (norm_zero_iff _ _).mp h0
        have hacc_ne : absF5 acc ≠ 0 := by
          rw [vacc]; exact Finset.prod_ne_zero_iff.mpr (fun j hj => hnorm_ne j (Finset.mem_range.mp hj))
        obtain ⟨iv0, eiv0, civ0, viv0⟩ := hinv1 hacc_ne
        have hloop1 : ∀ (m : ℕ) (j : Usize) (os : Slice baby_bear.decic.Decic) (iv : baby_bear.quintic.Quintic),
            j.val = m → j.val ≤ N → os.val.length = N → Canon5 iv →
            absF5 iv * (∏ r ∈ Finset.range m, normF r) = 1 →
            (∀ k < m, Canon10 (os.val.getD k default) ∧
              absF5 (os.val.getD k default).lo = ∏ r ∈ Finset.range k, normF r ∧
              absF5 (os.val.getD k default).hi = normF k) →
            (∀ k, m ≤ k → k < N → Canon10 (os.val.getD k default) ∧
              absG10 (xs.val.getD k default) * absG10 (os.val.getD k default) = 1) →
            ∃ os', baby_bear.decic.Decic.batch_inv_into_loop1 xs os iv j = .ok os' ∧
              os'.val.length = N ∧
              ∀ k < N, Canon10 (os'.val.getD k default) ∧
                absG10 (xs.val.getD k default) * absG10 (os'.val.getD k default) = 1 := by
          intro m
          induction m with
          | zero =>
            intro j os iv hj _ hos_len _ _ _ hdone
            rw [batch_inv_into_loop1_step]; unfold baby_bear.decic.Decic.batch_inv_into_loop1.body
            have hgt : ¬ j > 0#usize := by change ¬ j.val > 0; omega
            refine ⟨os, ?_, hos_len, fun k hk => hdone k (by omega) hk⟩
            simp only [hgt, ↓reduceIte, bind_ok]
          | succ m ih =>
            intro j os iv hj hjN hos_len civ viv hkeep hdone
            rw [batch_inv_into_loop1_step]; unfold baby_bear.decic.Decic.batch_inv_into_loop1.body
            have hgt : j > 0#usize := by change j.val > 0; omega
            let j1 := core.num.Usize.wrapping_sub j 1#usize
            have hj1 : j1.val = m := by
              rw [show j1 = core.num.Usize.wrapping_sub j 1#usize from rfl, core.num.Usize.wrapping_sub_val_eq]
              have hlt : j.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact j.hBounds
              have h2 : j.val + (UScalar.size .Usize - 1) = UScalar.size .Usize + m := by omega
              change (j.val + (UScalar.size .Usize - 1)) % UScalar.size .Usize = m
              rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have hmN : m < N := by omega
            obtain ⟨csc_m, vsc_lo, vsc_hi⟩ := hkeep m (by omega)
            obtain ⟨inv_nm, einv_nm, cinv_nm, vinv_nm⟩ := BabyBearQuintic.mul_correct _ iv csc_m.1 civ
            obtain ⟨iv1, eiv1, civ1, viv1⟩ := BabyBearQuintic.mul_correct iv _ civ csc_m.2
            have hcm : Canon10 (xs.val.getD m default) := hxs m hmN
            obtain ⟨q, eq, cq, vq⟩ := BabyBearQuintic.mul_correct _ inv_nm hcm.1 cinv_nm
            obtain ⟨q1, eq1, cq1, vq1⟩ := BabyBearQuintic.mul_correct _ inv_nm hcm.2 cinv_nm
            obtain ⟨q2, eq2, cq2, vq2⟩ := BabyBearQuintic.neg_correct q1 cq1
            have hupd : Slice.update os j1 ⟨q, q2⟩ = .ok (os.set j1 ⟨q, q2⟩) := by
              simp [Slice.update, Slice.set, Slice.setAtNat, List.getElem?_eq_getElem (by omega : j1.val < os.val.length)]
            have hpr : ∏ r ∈ Finset.range (m + 1), normF r = (∏ r ∈ Finset.range m, normF r) * normF m :=
              Finset.prod_range_succ normF m
            rw [hpr] at viv
            have hiv1_prod : absF5 iv1 * (∏ r ∈ Finset.range m, normF r) = 1 := by
              rw [viv1, vsc_hi]; linear_combination viv
            have hinv_nm_mul : normF m * absF5 inv_nm = 1 := by
              rw [vinv_nm, vsc_lo]; linear_combination viv
            have hm_inv : absG10 (xs.val.getD m default) * absG10 ⟨q, q2⟩ = 1 := by
              simp only [absG10, vq, vq2, vq1, map_neg, map_mul]
              have h1 : algebraMap F5 G10 (normF m * absF5 inv_nm) = 1 := by rw [hinv_nm_mul, map_one]
              simp only [normF, map_mul, map_sub, map_pow] at h1
              linear_combination h1 - algebraMap F5 G10 (absF5 (xs.val.getD m default).hi) ^ 2 *
                algebraMap F5 G10 (absF5 inv_nm) * yG10_sq
            obtain ⟨os', eos', hos'_len, hos'_done⟩ := ih j1 (os.set j1 ⟨q, q2⟩) iv1 hj1 (by omega)
              (by simp [Slice.set, Slice.setAtNat, hos_len]) civ1 hiv1_prod
              (fun k hk => by
                have hset_val : (os.set j1 ⟨q, q2⟩).val = os.val.set m ⟨q, q2⟩ := by simp [Slice.set, Slice.setAtNat, hj1]
                rw [hset_val, List.getD_eq_getElem _ _ (by simp [hos_len]; omega),
                  List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ _ (by omega)]
                exact hkeep k (by omega))
              (fun k hk1 hk2 => by
                have hset_val : (os.set j1 ⟨q, q2⟩).val = os.val.set m ⟨q, q2⟩ := by simp [Slice.set, Slice.setAtNat, hj1]
                rw [hset_val]
                by_cases hkm : k = m
                · subst hkm
                  rw [List.getD_eq_getElem _ _ (by simp [hos_len]; omega), List.getElem_set_self]
                  exact ⟨⟨cq, cq2⟩, hm_inv⟩
                · rw [List.getD_eq_getElem _ _ (by simp [hos_len]; omega),
                    List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ _ (by omega)]
                  exact hdone k (by omega) hk2)
            refine ⟨os', ?_, hos'_len, hos'_done⟩
            simp only [hgt, ↓reduceIte, lift, bind_ok]
            simp only [show core.num.Usize.wrapping_sub j 1#usize = j1 from rfl,
              slice_idx_ok os j1 (by omega), slice_idx_ok xs j1 (by omega),
              hj1, einv_nm, eiv1, eq, eq1, eq2, hupd, bind_ok]
            exact eos'
        obtain ⟨out2, eloop1, hout2_len, hout2_done⟩ := hloop1 N n out1 iv0
          hn_val (by omega) hout1_len civ0
          (by rw [← vacc, mul_comm]; exact viv0)
          hpref (fun k hk1 hk2 => by omega)
        refine ⟨true, out2, ?_, ⟨fun _ => ⟨heq_len, hall⟩, fun _ => rfl⟩,
          fun _ => ⟨hout2_len, hout2_done⟩⟩
        unfold baby_bear.decic.Decic.batch_inv_into
        dsimp only
        simp only [hne_len, Bool.false_eq_true, hn0, ↓reduceIte]
        refine ok_bind eloop0 (ok_bind eiv0 (ok_bind eloop1 rfl))
      · push_neg at hall
        obtain ⟨k, hkN, hk0⟩ := hall
        have hnk0 : normF k = 0 := by
          obtain ⟨hlo, hhi⟩ := (absG10_zero_iff _).mp hk0
          dsimp only [normF]; rw [hlo, hhi]; ring
        have hacc0 : absF5 acc = 0 := by
          rw [vacc]; exact Finset.prod_eq_zero (Finset.mem_range.mpr hkN) hnk0
        refine ⟨false, out1, ?_, ⟨Bool.noConfusion, fun h => absurd hk0 (h.2 k hkN)⟩, Bool.noConfusion⟩
        unfold baby_bear.decic.Decic.batch_inv_into
        dsimp only
        simp only [hne_len, Bool.false_eq_true, hn0, ↓reduceIte]
        refine ok_bind eloop0 (ok_bind (hinv0 hacc0) rfl)

/-! ## Byte serialization (`from_le_bytes`, `to_le_bytes`, `bytes_roundtrip`) -/

open Classical in
theorem from_le_bytes_correct (b : Slice U8) :
    baby_bear.decic.Decic.from_le_bytes b = .ok (
      if b.val.length = 40 then
        let l := fun k => core.num.U32.from_le_bytes (Array.make 4#usize
          [b.val.getD (4 * k) default, b.val.getD (4 * k + 1) default,
           b.val.getD (4 * k + 2) default, b.val.getD (4 * k + 3) default])
        if (∀ k < 10, (l k).val < p) then
          some { lo := five (l 0) (l 1) (l 2) (l 3) (l 4),
                 hi := five (l 5) (l 6) (l 7) (l 8) (l 9) }
        else none
      else none) := by
  unfold baby_bear.decic.Decic.from_le_bytes
  have hne : (Slice.len b != 40#usize) = decide (b.val.length ≠ 40) := by
    simp only [bne]
    have : Slice.len b = 40#usize ↔ b.val.length = 40 := by
      constructor
      · intro h; have := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length] using this
      · intro h; apply UScalar.val_eq_imp; simpa [Slice.len_val, Slice.length] using h
    by_cases hb : b.val.length = 40 <;> simp [this, hb]
  by_cases hlen : b.val.length = 40
  · have hs0 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) b { «end» := 20#usize } =
        .ok (Slice.from (b.val.take 20) (by scalar_tac)) := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
        Slice.length, hlen, List.slice, List.drop_zero]
      simp
    have hs1 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b
        { start := 20#usize, «end» := 40#usize } =
        .ok (Slice.from ((b.val.drop 20).take 20) (by scalar_tac)) := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
        Slice.length, hlen, List.slice]
      simp
    have htake : ∀ k < 20, (b.val.take 20).getD k default = b.val.getD k default := fun k hk => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte]
    have hdrop : ∀ k < 20, ((b.val.drop 20).take 20).getD k default = b.val.getD (20 + k) default := fun k hk => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop]
    simp only [hne, hlen, ↓reduceIte, hs0, hs1, BabyBearQuintic.from_le_bytes_correct,
      Slice.from_val, List.length_take, List.length_drop, bind_ok]
    simp only [show min 20 40 = 20 by decide, show min 20 (40 - 20) = 20 by decide, ↓reduceIte]
    simp only [htake 0 (by decide), htake 1 (by decide), htake 2 (by decide), htake 3 (by decide),
      htake 4 (by decide), htake 5 (by decide), htake 6 (by decide), htake 7 (by decide),
      htake 8 (by decide), htake 9 (by decide), htake 10 (by decide), htake 11 (by decide),
      htake 12 (by decide), htake 13 (by decide), htake 14 (by decide), htake 15 (by decide),
      htake 16 (by decide), htake 17 (by decide), htake 18 (by decide), htake 19 (by decide),
      hdrop 0 (by decide), hdrop 1 (by decide), hdrop 2 (by decide), hdrop 3 (by decide),
      hdrop 4 (by decide), hdrop 5 (by decide), hdrop 6 (by decide), hdrop 7 (by decide),
      hdrop 8 (by decide), hdrop 9 (by decide), hdrop 10 (by decide), hdrop 11 (by decide),
      hdrop 12 (by decide), hdrop 13 (by decide), hdrop 14 (by decide), hdrop 15 (by decide),
      hdrop 16 (by decide), hdrop 17 (by decide), hdrop 18 (by decide), hdrop 19 (by decide)]
    have hall : (∀ k < 10, (core.num.U32.from_le_bytes (Array.make 4#usize
        [b.val.getD (4 * k) default, b.val.getD (4 * k + 1) default,
         b.val.getD (4 * k + 2) default, b.val.getD (4 * k + 3) default])).val < p) ↔
        (((core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 0 default, b.val.getD 1 default, b.val.getD 2 default, b.val.getD 3 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 4 default, b.val.getD 5 default, b.val.getD 6 default, b.val.getD 7 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 8 default, b.val.getD 9 default, b.val.getD 10 default, b.val.getD 11 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 12 default, b.val.getD 13 default, b.val.getD 14 default, b.val.getD 15 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 16 default, b.val.getD 17 default, b.val.getD 18 default, b.val.getD 19 default])).val < p) ∧
         ((core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 20 default, b.val.getD 21 default, b.val.getD 22 default, b.val.getD 23 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 24 default, b.val.getD 25 default, b.val.getD 26 default, b.val.getD 27 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 28 default, b.val.getD 29 default, b.val.getD 30 default, b.val.getD 31 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 32 default, b.val.getD 33 default, b.val.getD 34 default, b.val.getD 35 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 36 default, b.val.getD 37 default, b.val.getD 38 default, b.val.getD 39 default])).val < p)) := by
      constructor
      · intro h
        exact ⟨⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩,
          ⟨h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide)⟩⟩
      · rintro ⟨⟨h0, h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8, h9⟩⟩ k hk
        interval_cases k <;> assumption
    have hd40 : decide (40 ≠ 40) = false := rfl
    simp only [hd40, Bool.false_eq_true, ↓reduceIte]
    by_cases h : ∀ k < 10, (core.num.U32.from_le_bytes (Array.make 4#usize
        [b.val.getD (4 * k) default, b.val.getD (4 * k + 1) default,
         b.val.getD (4 * k + 2) default, b.val.getD (4 * k + 3) default])).val < p
    · obtain ⟨hlo, hhi⟩ := hall.mp h
      rw [if_pos h]
      simp only [hlo, hhi, and_self, ↓reduceIte, five]
    · have hnot : ¬(((core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 0 default, b.val.getD 1 default, b.val.getD 2 default, b.val.getD 3 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 4 default, b.val.getD 5 default, b.val.getD 6 default, b.val.getD 7 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 8 default, b.val.getD 9 default, b.val.getD 10 default, b.val.getD 11 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 12 default, b.val.getD 13 default, b.val.getD 14 default, b.val.getD 15 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 16 default, b.val.getD 17 default, b.val.getD 18 default, b.val.getD 19 default])).val < p) ∧
         ((core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 20 default, b.val.getD 21 default, b.val.getD 22 default, b.val.getD 23 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 24 default, b.val.getD 25 default, b.val.getD 26 default, b.val.getD 27 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 28 default, b.val.getD 29 default, b.val.getD 30 default, b.val.getD 31 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 32 default, b.val.getD 33 default, b.val.getD 34 default, b.val.getD 35 default])).val < p ∧
          (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 36 default, b.val.getD 37 default, b.val.getD 38 default, b.val.getD 39 default])).val < p)) := mt hall.mpr h
      simp only [h, ↓reduceIte]
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hnot
      · rfl
      · rfl
      · rfl
  · simp [hne, hlen]

theorem to_le_bytes_correct (x : baby_bear.decic.Decic) :
    ∃ bs : Array U8 40#usize, baby_bear.decic.Decic.to_le_bytes x = .ok bs ∧
      bs.val = (core.num.U32.to_le_bytes (q5Limb x.lo 0)).val ++
        (core.num.U32.to_le_bytes (q5Limb x.lo 1)).val ++
        (core.num.U32.to_le_bytes (q5Limb x.lo 2)).val ++
        (core.num.U32.to_le_bytes (q5Limb x.lo 3)).val ++
        (core.num.U32.to_le_bytes (q5Limb x.lo 4)).val ++
        (core.num.U32.to_le_bytes (q5Limb x.hi 0)).val ++
        (core.num.U32.to_le_bytes (q5Limb x.hi 1)).val ++
        (core.num.U32.to_le_bytes (q5Limb x.hi 2)).val ++
        (core.num.U32.to_le_bytes (q5Limb x.hi 3)).val ++
        (core.num.U32.to_le_bytes (q5Limb x.hi 4)).val := by
  obtain ⟨blo, eblo, vblo⟩ := BabyBearQuintic.to_le_bytes_correct x.lo
  obtain ⟨bhi, ebhi, vbhi⟩ := BabyBearQuintic.to_le_bytes_correct x.hi
  let out0 := Array.repeat 40#usize 0#u8
  obtain ⟨sl0, bk0, him0, hc0, hv0⟩ := array_index_mut_copy_range_to out0 blo 20#usize (by decide) (by decide)
  let out1 := bk0 (Array.to_slice blo)
  obtain ⟨sl1, bk1, him1, hc1, hv1⟩ := array_index_mut_copy_range out1 bhi 20#usize 40#usize (by decide) (by decide) (by decide)
  refine ⟨bk1 (Array.to_slice bhi), ?_, ?_⟩
  · unfold baby_bear.decic.Decic.to_le_bytes
    refine ok_bind him0 (ok_bind eblo (ok_bind (rfl : lift _ = .ok _) (ok_bind hc0 ?_)))
    refine ok_bind him1 (ok_bind ebhi (ok_bind (rfl : lift _ = .ok _) (ok_bind hc1 rfl)))
  · have hv0' : out1.val = out0.val.setSlice! 0 blo.val := hv0
    have hv1' : (bk1 (Array.to_slice bhi)).val = out1.val.setSlice! 20 bhi.val := hv1
    rw [hv1', list_setSlice!_eq _ _ 20 (by rw [out1.property, bhi.property]; decide),
      hv0', list_setSlice!_eq _ _ 0 (by rw [out0.property, blo.property]; decide)]
    have htake : (List.take 0 out0.val ++ blo.val ++ List.drop (0 + blo.val.length) out0.val).take 20 = blo.val := by
      simp [blo.property]
    have hdrop : (List.take 0 out0.val ++ blo.val ++ List.drop (0 + blo.val.length) out0.val).drop (20 + bhi.val.length) = [] := by
      apply List.drop_eq_nil_of_le
      have hlen_mid : (List.take 0 out0.val ++ blo.val ++ List.drop (0 + blo.val.length) out0.val).length = 40 := by
        simp [out0.property, blo.property]
      rw [hlen_mid, bhi.property]; decide
    rw [htake, hdrop, List.append_nil, vblo, vbhi]
    simp [List.append_assoc]

theorem bytes_roundtrip (x : baby_bear.decic.Decic) (hx : Canon10 x) :
    ∃ bs : Array U8 40#usize, baby_bear.decic.Decic.to_le_bytes x = .ok bs ∧
      baby_bear.decic.Decic.from_le_bytes (Array.to_slice bs) = .ok (some x) := by
  obtain ⟨blo, eblo, hrt_lo⟩ := BabyBearQuintic.bytes_roundtrip x.lo hx.1
  obtain ⟨bhi, ebhi, hrt_hi⟩ := BabyBearQuintic.bytes_roundtrip x.hi hx.2
  let out0 := Array.repeat 40#usize 0#u8
  obtain ⟨sl0, bk0, him0, hc0, hv0⟩ := array_index_mut_copy_range_to out0 blo 20#usize (by decide) (by decide)
  let out1 := bk0 (Array.to_slice blo)
  obtain ⟨sl1, bk1, him1, hc1, hv1⟩ := array_index_mut_copy_range out1 bhi 20#usize 40#usize (by decide) (by decide) (by decide)
  let bs := bk1 (Array.to_slice bhi)
  have ebs : baby_bear.decic.Decic.to_le_bytes x = .ok bs := by
    unfold baby_bear.decic.Decic.to_le_bytes
    refine ok_bind him0 (ok_bind eblo (ok_bind (rfl : lift _ = .ok _) (ok_bind hc0 ?_)))
    refine ok_bind him1 (ok_bind ebhi (ok_bind (rfl : lift _ = .ok _) (ok_bind hc1 rfl)))
  have hbs_val : bs.val = blo.val ++ bhi.val := by
    have hv0' : out1.val = out0.val.setSlice! 0 blo.val := hv0
    have hv1' : bs.val = out1.val.setSlice! 20 bhi.val := hv1
    rw [hv1', list_setSlice!_eq _ _ 20 (by rw [out1.property, bhi.property]; decide),
      hv0', list_setSlice!_eq _ _ 0 (by rw [out0.property, blo.property]; decide)]
    have htake : (List.take 0 out0.val ++ blo.val ++ List.drop (0 + blo.val.length) out0.val).take 20 = blo.val := by
      simp [blo.property]
    have hdrop : (List.take 0 out0.val ++ blo.val ++ List.drop (0 + blo.val.length) out0.val).drop (20 + bhi.val.length) = [] := by
      apply List.drop_eq_nil_of_le
      have hlen_mid : (List.take 0 out0.val ++ blo.val ++ List.drop (0 + blo.val.length) out0.val).length = 40 := by
        simp [out0.property, blo.property]
      rw [hlen_mid, bhi.property]; decide
    rw [htake, hdrop, List.append_nil]
  refine ⟨bs, ebs, ?_⟩
  unfold baby_bear.decic.Decic.from_le_bytes
  have hlen : (Array.to_slice bs).val.length = 40 := by simp [Array.to_slice, bs.property]
  have hne : (Slice.len (Array.to_slice bs) != 40#usize) = false := by
    simp only [bne, beq_iff_eq, Bool.not_eq_false']
    exact UScalar.eq_of_val_eq (by simp [Slice.len_val, Slice.length, hlen])
  have hs0 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice bs) { «end» := 20#usize } = .ok (Array.to_slice blo) := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
      Slice.length, hlen, List.slice, List.drop_zero]
    have hle : (20#usize).val ≤ 40 := by decide
    simp only [hle, ↓reduceIte]
    congr 1; apply Slice.ext
    simp only [Slice.from_val, Array.val_to_slice, hbs_val, UScalar.ofNatCore_val_eq, Nat.sub_zero]
    rw [List.take_append_of_le_length (by rw [blo.property]; decide),
      List.take_of_length_le (by rw [blo.property]; decide)]
  have hs1 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice bs) { start := 20#usize, «end» := 40#usize } = .ok (Array.to_slice bhi) := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
      Slice.length, hlen, List.slice]
    have hcond : 20#usize ≤ 40#usize ∧ (40#usize).val ≤ 40 := by decide
    simp only [hcond, and_self, ↓reduceIte]
    congr 1; apply Slice.ext
    simp only [Slice.from_val, Array.val_to_slice, hbs_val, UScalar.ofNatCore_val_eq]
    rw [List.drop_append_of_le_length (by rw [blo.property]; decide),
      List.drop_of_length_le (by rw [blo.property]; decide), List.nil_append,
      List.take_of_length_le (by rw [bhi.property]; decide)]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hs0, hs1, hrt_lo, hrt_hi, bind_ok]

/-! ## Samplers (`ordinary_sample_g`, `gamma_sample_g`) -/

theorem ordinary_sample_g_correct (block0 block1 : Array U8 32#usize) :
    ∃ z, baby_bear.decic.ordinary_sample_g block0 block1 = .ok z ∧ Canon10 z ∧
      baseP z.lo = leVal block0.val % p ^ 5 ∧ baseP z.hi = leVal block1.val % p ^ 5 := by
  obtain ⟨lo, elo, clo, vlo⟩ := ordinary_sample_f_correct block0
  obtain ⟨hi, ehi, chi, vhi⟩ := ordinary_sample_f_correct block1
  refine ⟨⟨lo, hi⟩, ?_, ⟨clo, chi⟩, vlo, vhi⟩
  unfold baby_bear.decic.ordinary_sample_g; simp only [elo, ehi, bind_ok]

theorem gamma_sample_g_correct (block0 block1 : Array U8 32#usize) :
    ∃ z, baby_bear.decic.gamma_sample_g block0 block1 = .ok z ∧ Canon10 z ∧
      baseP z.lo = leVal block0.val % (p ^ 5 - 1) + 1 ∧ baseP z.hi = leVal block1.val % p ^ 5 ∧
      absG10 z ≠ 0 := by
  obtain ⟨lo, elo, clo, vlo, hlo_ne⟩ := gamma_sample_f_correct block0
  obtain ⟨hi, ehi, chi, vhi⟩ := ordinary_sample_f_correct block1
  refine ⟨⟨lo, hi⟩, ?_, ⟨clo, chi⟩, vlo, vhi, ?_⟩
  · unfold baby_bear.decic.gamma_sample_g; simp only [elo, ehi, bind_ok]
  · intro h0; exact hlo_ne ((absG10_zero_iff ⟨lo, hi⟩).mp h0).1

#print axioms bb_decic_irreducible
#print axioms card_g10
#print axioms decic_zero_correct
#print axioms decic_one_correct
#print axioms decic_y_correct
#print axioms new_correct
#print axioms from_f_correct
#print axioms from_base_correct
#print axioms add_correct
#print axioms add_f_correct
#print axioms sub_correct
#print axioms sub_f_correct
#print axioms neg_correct
#print axioms double_correct
#print axioms mul_base_correct
#print axioms mul_f_correct
#print axioms mul_f_add_correct
#print axioms mul_correct
#print axioms mul_add_correct
#print axioms square_correct
#print axioms norm_sq_diff_correct
#print axioms try_inv_correct
#print axioms dense_dot_gf_new_correct
#print axioms dense_dot_gf_push_correct
#print axioms dense_dot_gf_finish_correct
#print axioms dot_base_correct
#print axioms dot_f_correct
#print axioms dot_product_correct
#print axioms batch_inv_correct
#print axioms batch_inv_into_correct
#print axioms from_le_bytes_correct
#print axioms to_le_bytes_correct
#print axioms bytes_roundtrip
#print axioms ordinary_sample_g_correct
#print axioms gamma_sample_g_correct

end SolmathFields.Correct.BabyBearDecic
