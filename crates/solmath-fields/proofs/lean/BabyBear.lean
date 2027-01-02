import Common
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # BabyBear: the base field `ZMod (15 * 2^27 + 1)` and its quartic extension `F[X] / (X^4 - 11)` -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace SolmathFields.Correct.BabyBear
open Aeneas Aeneas.Std Aeneas.Std.Result

abbrev p : ℕ := 2013265921
abbrev F := ZMod p
/-- The non-residue: `X^4 = W`. -/
abbrev W : ℕ := 11

theorem P_val : baby_bear.P.val = p := by unfold baby_bear.P; rfl
theorem P64_ok : baby_bear.lanes.P64 = .ok (UScalar.cast .U64 baby_bear.P) := by unfold baby_bear.lanes.P64; rfl
theorem P64_val : (UScalar.cast .U64 baby_bear.P).val = p := by rw [cast64, P_val]
theorem W64_val : baby_bear.W64.val = W := by unfold baby_bear.W64; rfl
theorem W_val : baby_bear.W.val = W := by unfold baby_bear.W; rfl

theorem remP (x : U64) :
    (x % (UScalar.cast .U64 baby_bear.P) : Result U64) = Result.ok (umod x (UScalar.cast .U64 baby_bear.P)) :=
  rem_eq _ _ (by rw [P64_val]; decide)

theorem umodP_val (x : U64) : (umod x (UScalar.cast .U64 baby_bear.P)).val = x.val % p := by
  rw [umod_val, P64_val]

/-- Canonical: every limb below `p`. -/
def Canon (a : Array U32 4#usize) : Prop := ∀ k < 4, lb a k < p

theorem canon_make (a b c d : U32) (ha : a.val < p) (hb : b.val < p) (hc : c.val < p) (hd : d.val < p) :
    Canon (Array.make 4#usize [a, b, c, d]) := by
  intro k hk; interval_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem cast_mod (n : ℕ) : ((n % p : ℕ) : F) = n := ZMod.natCast_mod n p

theorem nat_to_field {n m : ℕ} {q : F} (h : n = m) (hq : (m : F) = q) : (n : F) = q := by rw [h, hq]

theorem canon_lt (x : ℕ) : x % p % 2 ^ 32 < p :=
  lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))

theorem pb {x y : ℕ} (hx : x < p) (hy : y < p) : x * y ≤ (p - 1) * (p - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

/-! ## Base field -/

theorem new_eq (x : U32) : baby_bear.BabyBear.new x = .ok (if x.val < p then some x else none) := by
  unfold baby_bear.BabyBear.new
  by_cases h : x.val < p
  · have : x < baby_bear.P := by
      change x.val < baby_bear.P.val; rw [P_val]; exact h
    simp [this, h]
  · have : ¬ x < baby_bear.P := by
      change ¬ x.val < baby_bear.P.val; rw [P_val]; exact h
    simp [this, h]

theorem get_eq (x : baby_bear.BabyBear) : baby_bear.BabyBear.get x = .ok x := rfl

/-- Rewrites machine values to natural numbers. -/
macro "natify" : tactic => `(tactic| (
  simp only [cast32v, umodP_val, umod_val, wadd, wmul, wsub, cast64, getD_lb, W64_val, W_val, P_val, P64_val]))

/-- `omega` with the modulus unfolded to a literal. -/
macro "omg" : tactic => `(tactic| ((try simp only [p, W] at *) <;> omega))

/-- Removes each machine wrap-around that `omega` shows cannot happen. -/
macro "unwrap" : tactic => `(tactic| (
  simp (disch := (simp only [p, W] at *; omega)) only [Nat.mod_eq_of_lt]))

/-- From a natural-number identity to the field identity. -/
macro "tofield" : tactic => `(tactic| (
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]; try ring))

/-- **`BabyBear::from_canonical`** wraps a caller-guaranteed canonical `x < p` at zero cost. -/
theorem from_canonical_correct (x : U32) (hx : x.val < p) :
    ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.from_canonical x = .ok r ∧ r.val < p ∧ r.val = x.val :=
  ⟨x, rfl, hx, rfl⟩

/-- **`BabyBear::reduce`** is the remainder modulo `p`, for every `u64`. -/
theorem reduce_correct (x : U64) :
    ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.reduce x = .ok r ∧ r.val < p ∧ r.val = x.val % p := by
  unfold baby_bear.BabyBear.reduce
  simp only [P64_ok, remP, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  natify
  have := u64v x
  constructor <;> omg

theorem add_correct (a b : baby_bear.BabyBear) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.add a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val + b.val := by
  unfold baby_bear.BabyBear.add
  simp only [P64_ok, lift, bind_ok]
  obtain ⟨r, h, hr, v⟩ := reduce_correct (core.num.U64.wrapping_add
    (core.num.U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b)) (UScalar.cast .U64 baby_bear.P))
  refine ⟨r, h, hr, ?_⟩
  have e : r.val = (a.val + b.val + p) % p := by rw [v]; natify; omg
  rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]

theorem sub_correct (a b : baby_bear.BabyBear) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.sub a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val - b.val := by
  unfold baby_bear.BabyBear.sub
  simp only [P64_ok, lift, bind_ok]
  obtain ⟨r, h, hr, v⟩ := reduce_correct (core.num.U64.wrapping_sub
    (core.num.U64.wrapping_add (UScalar.cast .U64 a) (U64.wrapping_mul 2#u64 (UScalar.cast .U64 baby_bear.P)))
    (UScalar.cast .U64 b))
  refine ⟨r, h, hr, ?_⟩
  have h2p : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 baby_bear.P)).val = 2 * p := by
    rw [U64.wrapping_mul_val_eq, size64, P64_val]; change (2 * p) % 2 ^ 64 = 2 * p; omg
  have e : r.val = (a.val + (2 * p - b.val)) % p := by
    rw [v]; natify; rw [h2p]; omg
  rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omg), Nat.cast_mul, Nat.cast_ofNat,
    ZMod.natCast_self]; ring

theorem neg_correct (a : baby_bear.BabyBear) (ha : a.val < p) :
    ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.neg a = .ok r ∧ r.val < p ∧ (r.val : F) = -a.val := by
  unfold baby_bear.BabyBear.neg
  simp only [P64_ok, lift, bind_ok]
  obtain ⟨r, h, hr, v⟩ := reduce_correct (core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 a))
  refine ⟨r, h, hr, ?_⟩
  have e : r.val = (p - a.val) % p := by rw [v]; natify; omg
  rw [e, ZMod.natCast_mod, Nat.cast_sub ha.le, ZMod.natCast_self]; ring

theorem mul_correct (a b : baby_bear.BabyBear) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.mul a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val * b.val := by
  unfold baby_bear.BabyBear.mul
  simp only [lift, bind_ok]
  obtain ⟨r, h, hr, v⟩ := reduce_correct (core.num.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  refine ⟨r, h, hr, ?_⟩
  have := pb ha hb
  have e : r.val = (a.val * b.val) % p := by rw [v]; natify; omg
  rw [e]; tofield

theorem square_correct (a : baby_bear.BabyBear) (ha : a.val < p) :
    ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.square a = .ok r ∧ r.val < p ∧ (r.val : F) = a.val ^ 2 := by
  unfold baby_bear.BabyBear.square
  obtain ⟨r, h, hr, v⟩ := mul_correct a a ha ha
  exact ⟨r, h, hr, by rw [v, sq]⟩

private theorem slice_take_ok {α : Type} (s : Slice α) (k : Usize) (h : k.val ≤ s.val.length) :
    ∃ t : Slice α,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := k } = .ok t ∧
      t.val = s.val.take k.val := by
  have hk : k ≤ Slice.len s := by change k.val ≤ (Slice.len s).val; rw [Slice.len_val]; exact h
  refine ⟨Slice.from (s.val.slice 0 k.val) (by scalar_tac), ?_, ?_⟩
  · simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
      Slice.length]
    simp [h]
  · simp [Slice.from_val, List.slice]

/-- **`BabyBear::dot_product`** returns without panicking or overflowing for any two slices of
canonical elements (equal or unequal lengths). The result is canonical and equals the inner
product in `F` over the common prefix `0 .. min a.length b.length`, ignoring any trailing
elements of the longer slice. -/
theorem dot_product_correct (a b : Slice baby_bear.BabyBear)
    (ha : ∀ i < a.val.length, (a.val.getD i default).val < p)
    (hb : ∀ i < b.val.length, (b.val.getD i default).val < p) :
    ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.dot_product a b = .ok r ∧ r.val < p ∧
      (r.val : F) = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        ((a.val.getD j default).val : F) * ((b.val.getD j default).val : F) := by
  let N := min a.val.length b.val.length
  let term : ℕ → F := fun j => ((a.val.getD j default).val : F) * ((b.val.getD j default).val : F)
  have hgd_take : ∀ (l : List U32) (m j : ℕ), j < m → (l.take m).getD j default = l.getD j default := by
    intro l m j hj; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]
  have hgd_drop : ∀ (l : List U32) (d j : ℕ), (l.drop d).getD j default = l.getD (d + j) default := by
    intro l d j; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have step4 : ∀ (acc : U64) (x0 x1 x2 x3 y0 y1 y2 y3 : U32),
      acc.val < p → x0.val < p → x1.val < p → x2.val < p → x3.val < p →
      y0.val < p → y1.val < p → y2.val < p → y3.val < p →
      let s := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul (UScalar.cast .U64 x0) (UScalar.cast .U64 y0)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x1) (UScalar.cast .U64 y1)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x2) (UScalar.cast .U64 y2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x3) (UScalar.cast .U64 y3))
      (umod s (UScalar.cast .U64 baby_bear.P)).val < p ∧
      ((umod s (UScalar.cast .U64 baby_bear.P)).val : F) =
        (acc.val : F) + x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val := by
    intro acc x0 x1 x2 x3 y0 y1 y2 y3 hacc hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
    have := pb hx0 hy0; have := pb hx1 hy1; have := pb hx2 hy2; have := pb hx3 hy3
    refine ⟨by natify; omg, ?_⟩
    have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul (UScalar.cast .U64 x0) (UScalar.cast .U64 y0)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x1) (UScalar.cast .U64 y1)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x2) (UScalar.cast .U64 y2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x3) (UScalar.cast .U64 y3)))
        (UScalar.cast .U64 baby_bear.P)).val =
        (acc.val + x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val) % p := by
      natify; unwrap; all_goals omg
    rw [e]; tofield
  unfold baby_bear.BabyBear.dot_product baby_bear.BabyBear.dot_product_loop0 baby_bear.BabyBear.dot_product_loop1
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
    rw [ha0_val, hgd_take _ _ _ (by rw [hn0_val]; exact hj)]
  have hb0_elem : ∀ j < N, b0.val.getD j default = b.val.getD j default := fun j hj => by
    rw [hb0_val, hgd_take _ _ _ (by rw [hn0_val]; exact hj)]
  let I0 : ℕ → (Slice baby_bear.BabyBear × Slice baby_bear.BabyBear × U64) → Prop :=
    fun k s =>
      let (a1, b1, acc) := s
      k = min a1.val.length b1.val.length / 8 ∧ acc.val < p ∧
      ∃ d, a1.val = a0.val.drop d ∧ b1.val = b0.val.drop d ∧ d ≤ N ∧
        (acc.val : F) = ∑ j ∈ Finset.range d, term j
  let P0 : (Slice baby_bear.BabyBear × Slice baby_bear.BabyBear × U64) → Prop :=
    fun s =>
      let (a1, b1, acc) := s
      min a1.val.length b1.val.length < 8 ∧ acc.val < p ∧
      ∃ d, a1.val = a0.val.drop d ∧ b1.val = b0.val.drop d ∧ d ≤ N ∧
        (acc.val : F) = ∑ j ∈ Finset.range d, term j
  have step0 : ∀ k s, I0 (k + 1) s →
      ∃ s', baby_bear.BabyBear.dot_product_loop0.body s.1 s.2.1 s.2.2 = .ok (.cont s') ∧ I0 k s' := by
    rintro k ⟨a1, b1, acc⟩ ⟨hk, hacc, d, ha1, hb1, hd, vacc⟩
    have ha1_len : 8 ≤ a1.val.length := by omega
    have hb1_len : 8 ≤ b1.val.length := by omega
    have hd8 : d + 8 ≤ N := by rw [ha1, List.length_drop, ha0_len] at ha1_len; omega
    have c_a : Slice.len a1 ≥ 8#usize := by
      change (8#usize).val ≤ (Slice.len a1).val; rw [Slice.len_val]; exact ha1_len
    have c_b : Slice.len b1 ≥ 8#usize := by
      change (8#usize).val ≤ (Slice.len b1).val; rw [Slice.len_val]; exact hb1_len
    have getA : ∀ j < 8, a1.val.getD j default = a.val.getD (d + j) default := fun j hj => by
      rw [ha1, hgd_drop, ha0_elem (d + j) (by omega)]
    have getB : ∀ j < 8, b1.val.getD j default = b.val.getD (d + j) default := fun j hj => by
      rw [hb1, hgd_drop, hb0_elem (d + j) (by omega)]
    have boundA : ∀ j < 8, (a1.val.getD j default).val < p := fun j hj => by
      rw [getA j hj]; exact ha (d + j) (by omega)
    have boundB : ∀ j < 8, (b1.val.getD j default).val < p := fun j hj => by
      rw [getB j hj]; exact hb (d + j) (by omega)
    obtain ⟨hacc1, vacc1⟩ := step4 acc
      (a1.val.getD 0 default) (a1.val.getD 1 default) (a1.val.getD 2 default) (a1.val.getD 3 default)
      (b1.val.getD 0 default) (b1.val.getD 1 default) (b1.val.getD 2 default) (b1.val.getD 3 default)
      hacc (boundA 0 (by omega)) (boundA 1 (by omega)) (boundA 2 (by omega)) (boundA 3 (by omega))
      (boundB 0 (by omega)) (boundB 1 (by omega)) (boundB 2 (by omega)) (boundB 3 (by omega))
    obtain ⟨hacc2, vacc2⟩ := step4 _
      (a1.val.getD 4 default) (a1.val.getD 5 default) (a1.val.getD 6 default) (a1.val.getD 7 default)
      (b1.val.getD 4 default) (b1.val.getD 5 default) (b1.val.getD 6 default) (b1.val.getD 7 default)
      hacc1 (boundA 4 (by omega)) (boundA 5 (by omega)) (boundA 6 (by omega)) (boundA 7 (by omega))
      (boundB 4 (by omega)) (boundB 5 (by omega)) (boundB 6 (by omega)) (boundB 7 (by omega))
    unfold baby_bear.BabyBear.dot_product_loop0.body
    simp only [c_a, c_b, ↓reduceIte,
      slice_idx_k a1 0#usize 0 rfl (by omega), slice_idx_k a1 1#usize 1 rfl (by omega),
      slice_idx_k a1 2#usize 2 rfl (by omega), slice_idx_k a1 3#usize 3 rfl (by omega),
      slice_idx_k a1 4#usize 4 rfl (by omega), slice_idx_k a1 5#usize 5 rfl (by omega),
      slice_idx_k a1 6#usize 6 rfl (by omega), slice_idx_k a1 7#usize 7 rfl (by omega),
      slice_idx_k b1 0#usize 0 rfl (by omega), slice_idx_k b1 1#usize 1 rfl (by omega),
      slice_idx_k b1 2#usize 2 rfl (by omega), slice_idx_k b1 3#usize 3 rfl (by omega),
      slice_idx_k b1 4#usize 4 rfl (by omega), slice_idx_k b1 5#usize 5 rfl (by omega),
      slice_idx_k b1 6#usize 6 rfl (by omega), slice_idx_k b1 7#usize 7 rfl (by omega),
      P64_ok, remP,
      slice_drop_ok a1 8#usize (by change 8 ≤ _; exact ha1_len),
      slice_drop_ok b1 8#usize (by change 8 ≤ _; exact hb1_len),
      lift, bind_ok]
    have h8v : (8#usize).val = 8 := rfl
    refine ⟨_, rfl, ?_, hacc2, d + 8, ?_, ?_, hd8, ?_⟩
    · rw [slice_drop_val, slice_drop_val, h8v, List.length_drop, List.length_drop]; omega
    · rw [slice_drop_val, h8v, ha1, List.drop_drop, Nat.add_comm]
    · rw [slice_drop_val, h8v, hb1, List.drop_drop, Nat.add_comm]
    · rw [vacc2, vacc1, vacc]
      rw [getA 0 (by omega), getA 1 (by omega), getA 2 (by omega), getA 3 (by omega),
        getA 4 (by omega), getA 5 (by omega), getA 6 (by omega), getA 7 (by omega),
        getB 0 (by omega), getB 1 (by omega), getB 2 (by omega), getB 3 (by omega),
        getB 4 (by omega), getB 5 (by omega), getB 6 (by omega), getB 7 (by omega)]
      simp only [Finset.sum_range_succ, term, Nat.add_zero]
  have last0 : ∀ s, I0 0 s → ∃ y, baby_bear.BabyBear.dot_product_loop0.body s.1 s.2.1 s.2.2 = .ok (.done y) ∧ P0 y := by
    rintro ⟨a1, b1, acc⟩ ⟨hk, hacc, d, ha1, hb1, hd, vacc⟩
    have hlt : min a1.val.length b1.val.length < 8 := by omega
    unfold baby_bear.BabyBear.dot_product_loop0.body
    by_cases ca : Slice.len a1 ≥ 8#usize
    · have ha1_ge : 8 ≤ a1.val.length := by
        have := ca; change (8#usize).val ≤ (Slice.len a1).val at this
        simp only [Slice.len_val, Slice.length] at this; change 8 ≤ _ at this; exact this
      have cb : ¬ Slice.len b1 ≥ 8#usize := by
        intro h; change (8#usize).val ≤ (Slice.len b1).val at h
        simp only [Slice.len_val, Slice.length] at h; change 8 ≤ _ at h; omega
      simp only [ca, cb, ↓reduceIte]
      exact ⟨_, rfl, hlt, hacc, d, ha1, hb1, hd, vacc⟩
    · simp only [ca, ↓reduceIte]
      exact ⟨_, rfl, hlt, hacc, d, ha1, hb1, hd, vacc⟩
  obtain ⟨⟨a1, b1, acc⟩, hloop0, hlt8, hacc, d, ha1, hb1, hd, vacc⟩ :=
    loop_spec (fun s => baby_bear.BabyBear.dot_product_loop0.body s.1 s.2.1 s.2.2) I0 P0 step0 last0
      (min a0.val.length b0.val.length / 8) (a0, b0, 0#u64)
      ⟨rfl, by decide, 0, by simp, by simp, Nat.zero_le _, by simp⟩
  simp only [hn0_ok, ha0_ok, hb0_ok, hloop0, bind_ok]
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
  change ∃ r, (do
    let rem ← if Slice.len a1 < Slice.len b1 then ok (Slice.len a1) else ok (Slice.len b1)
    let acc1 ← loop (fun x => baby_bear.BabyBear.dot_product_loop1.body a1 b1 rem x.1 x.2) (acc, 0#usize)
    let i4 ← lift (UScalar.cast .U32 acc1)
    ok i4) = ok r ∧ _
  rw [hrem_ok, bind_ok]
  let I1 : ℕ → (U64 × Usize) → Prop := fun k s =>
    s.2.val ≤ rem.val ∧ k = rem.val - s.2.val ∧ s.1.val < p ∧
    (s.1.val : F) = ∑ j ∈ Finset.range (d + s.2.val), term j
  let P1 : U64 → Prop := fun r => r.val < p ∧ (r.val : F) = ∑ j ∈ Finset.range N, term j
  have hdn : d + rem.val = N := by
    rw [hrem_val, ha1, hb1, List.length_drop, List.length_drop, ha0_len, hb0_len]; omega
  have step1 : ∀ k s, I1 (k + 1) s →
      ∃ s', baby_bear.BabyBear.dot_product_loop1.body a1 b1 rem s.1 s.2 = .ok (.cont s') ∧ I1 k s' := by
    rintro k ⟨acc1, i⟩ ⟨hle, hk, hacc1, vacc1⟩
    dsimp only at hle hk hacc1 vacc1 ⊢
    have hi : i < rem := by change i.val < rem.val; omega
    have hia : i.val < a1.val.length := by omega
    have hib : i.val < b1.val.length := by omega
    have hai : (a1.val.getD i.val default).val < p := by
      rw [ha1, hgd_drop, ha0_elem (d + i.val) (by omega)]; exact ha (d + i.val) (by omega)
    have hbi : (b1.val.getD i.val default).val < p := by
      rw [hb1, hgd_drop, hb0_elem (d + i.val) (by omega)]; exact hb (d + i.val) (by omega)
    have := pb hai hbi
    have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
      have hnb := rem.hBounds
      exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
    unfold baby_bear.BabyBear.dot_product_loop1.body
    simp only [hi, ↓reduceIte, slice_idx_ok a1 i hia, slice_idx_ok b1 i hib, P64_ok, remP, lift, bind_ok]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [his]; omega
    · dsimp only; rw [his]; omega
    · dsimp only; natify; omg
    · dsimp only
      have e : (umod (core.num.U64.wrapping_add acc1 (core.num.U64.wrapping_mul
          (UScalar.cast .U64 (a1.val.getD i.val default)) (UScalar.cast .U64 (b1.val.getD i.val default))))
          (UScalar.cast .U64 baby_bear.P)).val =
          (acc1.val + (a1.val.getD i.val default).val * (b1.val.getD i.val default).val) % p := by
        natify; unwrap; all_goals omg
      rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vacc1, ha1, hb1, hgd_drop, hgd_drop,
        ha0_elem (d + i.val) (by omega), hb0_elem (d + i.val) (by omega), his]
      rw [show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]
  have last1 : ∀ s, I1 0 s → ∃ y, baby_bear.BabyBear.dot_product_loop1.body a1 b1 rem s.1 s.2 = .ok (.done y) ∧ P1 y := by
    rintro ⟨acc1, i⟩ ⟨hle, hk, hacc1, vacc1⟩
    dsimp only at hle hk hacc1 vacc1 ⊢
    have hi : ¬ i < rem := by change ¬ i.val < rem.val; omega
    have heq : i.val = rem.val := by omega
    unfold baby_bear.BabyBear.dot_product_loop1.body
    simp only [hi, ↓reduceIte]
    exact ⟨acc1, rfl, hacc1, by rw [vacc1, heq, hdn]⟩
  obtain ⟨acc1, hloop1, hacc1, vacc1⟩ :=
    loop_spec (fun s => baby_bear.BabyBear.dot_product_loop1.body a1 b1 rem s.1 s.2) I1 P1 step1 last1
      rem.val (acc, 0#usize) ⟨Nat.zero_le _, by simp, hacc, by simpa using vacc⟩
  simp only [hloop1, lift, bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [cast32 (lt_trans hacc1 (by decide))]; exact hacc1
  · rw [cast32 (lt_trans hacc1 (by decide))]; exact vacc1

/-! ## The quartic extension -/

/-- The simp set for the straight-line extension kernels. -/
macro "eval4" : tactic => `(tactic| (
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]))

/-- Limb bounds and the sixteen product bounds of two canonical elements. -/
macro "bounds4" a:ident b:ident ha:ident hb:ident : tactic => `(tactic| (
  have A0 := $ha 0 (by omega); have A1 := $ha 1 (by omega); have A2 := $ha 2 (by omega); have A3 := $ha 3 (by omega)
  have B0 := $hb 0 (by omega); have B1 := $hb 1 (by omega); have B2 := $hb 2 (by omega); have B3 := $hb 3 (by omega)
  have := pb A0 B0; have := pb A0 B1; have := pb A0 B2; have := pb A0 B3
  have := pb A1 B0; have := pb A1 B1; have := pb A1 B2; have := pb A1 B3
  have := pb A2 B0; have := pb A2 B1; have := pb A2 B2; have := pb A2 B3
  have := pb A3 B0; have := pb A3 B1; have := pb A3 B2; have := pb A3 B3))

theorem ext_mul_correct (a b : baby_bear.BabyBearExt4) (ha : Canon a) (hb : Canon b) :
    ∃ r, baby_bear.BabyBearExt4.mul a b = .ok r ∧ Canon r ∧
      let x := fun k => (lb a k : F)
      let y := fun k => (lb b k : F)
      (lb r 0 : F) = x 0 * y 0 + W * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1) ∧
      (lb r 1 : F) = x 0 * y 1 + x 1 * y 0 + W * (x 2 * y 3 + x 3 * y 2) ∧
      (lb r 2 : F) = x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + W * (x 3 * y 3) ∧
      (lb r 3 : F) = x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 := by
  unfold baby_bear.BabyBearExt4.mul
  eval4
  bounds4 a b ha hb
  refine ⟨_, rfl, canon_make _ _ _ _ ?_ ?_ ?_ ?_, ?_⟩
  · natify; omg
  · natify; omg
  · natify; omg
  · natify; omg
  simp only [lb0, lb1, lb2, lb3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply nat_to_field (m := (lb a 0 * lb b 0 + W * ((lb a 1 * lb b 3 + lb a 2 * lb b 2 + lb a 3 * lb b 1) % p)) % p)
    · natify; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := (lb a 0 * lb b 1 + lb a 1 * lb b 0 + W * ((lb a 2 * lb b 3 + lb a 3 * lb b 2) % p)) % p)
    · natify; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := (lb a 0 * lb b 2 + lb a 1 * lb b 1 + lb a 2 * lb b 0 + W * ((lb a 3 * lb b 3) % p)) % p)
    · natify; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := (lb a 0 * lb b 3 + lb a 1 * lb b 2 + lb a 2 * lb b 1 + lb a 3 * lb b 0) % p)
    · natify; unwrap; all_goals omg
    · tofield

/-! ## Further base-field functions -/

theorem to_monty_correct (a : baby_bear.BabyBear) (ha : a.val < p) :
    ∃ m : U32, baby_bear.BabyBear.to_monty a = .ok m ∧ m.val < p ∧ m.val = a.val * 2 ^ 32 % p := by
  unfold baby_bear.BabyBear.to_monty
  simp only [P64_ok, remP, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have s : (U64.wrapping_shl (UScalar.cast .U64 a) 32#u32).val = a.val * 2 ^ 32 := by
    rw [shl64 (by decide) (by rw [cast64]; change a.val * 2 ^ 32 < 2 ^ 64; omg), cast64]; rfl
  natify; rw [s]; unwrap
  all_goals first | omg | (constructor <;> omg)

/-- `R_INV` is the inverse of `2^32` modulo `p`. -/
theorem R_INV_val : baby_bear.R_INV.val = 943718400 := by unfold baby_bear.R_INV; rfl

theorem from_monty_some (m : U32) (h : m.val < p) :
    ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.from_monty m = .ok (some r) ∧ r.val = m.val * 943718400 % p := by
  have hlt : m < baby_bear.P := by change m.val < baby_bear.P.val; rw [P_val]; exact h
  unfold baby_bear.BabyBear.from_monty
  simp only [hlt, ite_true, P64_ok, remP, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  natify; rw [R_INV_val]
  have := u32v m
  unwrap

theorem from_monty_none (m : U32) (h : ¬ m.val < p) : baby_bear.BabyBear.from_monty m = .ok none := by
  have hlt : ¬ m < baby_bear.P := by change ¬ m.val < baby_bear.P.val; rw [P_val]; exact h
  unfold baby_bear.BabyBear.from_monty
  simp only [hlt, ite_false]

/-- **`from_monty`** accepts exactly the values below `p` and divides them by `2^32`. -/
theorem from_monty_correct (m : U32) :
    (m.val < p → ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.from_monty m = .ok (some r) ∧
      (r.val : F) * 2 ^ 32 = m.val) ∧
    (¬ m.val < p → baby_bear.BabyBear.from_monty m = .ok none) := by
  refine ⟨fun h => ?_, from_monty_none m⟩
  obtain ⟨r, hr, v⟩ := from_monty_some m h
  refine ⟨r, hr, ?_⟩
  have h1 : ((943718400 * 2 ^ 32 : ℕ) : F) = 1 := by rw [← cast_mod]; norm_num
  rw [v, cast_mod, Nat.cast_mul, mul_assoc, show ((943718400 : ℕ) : F) * 2 ^ 32 = 1 by exact_mod_cast h1, mul_one]

/-- Converting to Montgomery form and back is the identity on canonical values. -/
theorem monty_roundtrip (a : baby_bear.BabyBear) (ha : a.val < p) :
    ∃ m, baby_bear.BabyBear.to_monty a = .ok m ∧ baby_bear.BabyBear.from_monty m = .ok (some a) := by
  obtain ⟨m, h, hm, v⟩ := to_monty_correct a ha
  obtain ⟨r, hr, w⟩ := from_monty_some m hm
  refine ⟨m, h, ?_⟩
  rw [hr]
  congr 2
  apply UScalar.eq_of_val_eq
  rw [w, v, Nat.mod_mul_mod, Nat.mul_assoc, show 2 ^ 32 * 943718400 = 1 + p * 2013265919 by norm_num, Nat.mul_add,
    Nat.mul_one, Nat.mul_left_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem to_le_bytes_eq (a : baby_bear.BabyBear) :
    baby_bear.BabyBear.to_le_bytes a = .ok (core.num.U32.to_le_bytes a) := rfl

/-- `from_le_bytes` reads a little-endian `u32` and accepts it exactly when it is below `p`. -/
theorem from_le_bytes_eq (b : Array U8 4#usize) :
    baby_bear.BabyBear.from_le_bytes b =
      .ok (if (core.num.U32.from_le_bytes b).val < p then some (core.num.U32.from_le_bytes b) else none) := by
  unfold baby_bear.BabyBear.from_le_bytes
  simp only [lift, bind_ok, new_eq]

/-- Decoding the encoding of a canonical value gives the value back. -/
theorem bytes_roundtrip (a : baby_bear.BabyBear) (ha : a.val < p) :
    baby_bear.BabyBear.from_le_bytes (core.num.U32.to_le_bytes a) = .ok (some a) := by
  rw [from_le_bytes_eq, u32_bytes_roundtrip, if_pos ha]

theorem size32 : UScalar.size .U32 = 2 ^ 32 := by simp [UScalar.size_def, UScalarTy.U32_numBits_eq]

/-- `pow2 x k` squares `k` times. -/
theorem pow2_correct (x : baby_bear.BabyBear) (k : U32) (hx : x.val < p) :
    ∃ r : baby_bear.BabyBear, baby_bear.pow2 x k = .ok r ∧ r.val < p ∧ (r.val : F) = (x.val : F) ^ (2 ^ k.val) := by
  unfold baby_bear.pow2 baby_bear.pow2_loop
  have L := loop_spec (fun (y : baby_bear.BabyBear × U32) => baby_bear.pow2_loop.body y.1 y.2)
    (fun n y => y.2.val = n ∧ n ≤ k.val ∧ y.1.val < p ∧ (y.1.val : F) = (x.val : F) ^ (2 ^ (k.val - n)))
    (fun r => r.val < p ∧ (r.val : F) = (x.val : F) ^ (2 ^ k.val))
    (by
      rintro n ⟨y, j⟩ ⟨hj, hn, hy, vy⟩
      dsimp only at hj hn hy vy
      have pos : j > 0#u32 := by
        show (0#u32 : U32).val < j.val; rw [show (0#u32 : U32).val = 0 from rfl]; omega
      obtain ⟨y2, e2, b2, v2⟩ := square_correct y hy
      refine ⟨(y2, core.num.U32.wrapping_sub j 1#u32), ?_, ?_, by omega, b2, ?_⟩
      · unfold baby_bear.pow2_loop.body; simp only [pos, ite_true, e2, lift, bind_ok]
      · have := u32v j
        simp only [core.num.U32.wrapping_sub_val_eq, size32]
        rw [show (1#u32 : U32).val = 1 from rfl]; omega
      · rw [v2, vy, ← pow_mul]; congr 1
        rw [show k.val - n = (k.val - (n + 1)) + 1 by omega, pow_succ])
    (by
      rintro ⟨y, j⟩ ⟨hj, -, hy, vy⟩
      dsimp only at hj hy vy
      have npos : ¬ j > 0#u32 := by
        show ¬ (0#u32 : U32).val < j.val; rw [show (0#u32 : U32).val = 0 from rfl]; omega
      refine ⟨y, ?_, hy, by rw [vy, Nat.sub_zero]⟩
      unfold baby_bear.pow2_loop.body; simp only [npos, ite_false])
  exact L k.val (x, k) ⟨rfl, le_refl _, hx, by rw [Nat.sub_self, pow_zero, pow_one]⟩

set_option maxRecDepth 100000 in
theorem p_prime : Nat.Prime p := by norm_num

instance : Fact (Nat.Prime p) := ⟨p_prime⟩

theorem natCast_ne_zero {n : ℕ} (h0 : n ≠ 0) (hp : n < p) : (n : F) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd; exact h0 (Nat.eq_zero_of_dvd_of_lt hd hp)

/-- **`BabyBear::try_inv`**: `None` for zero, otherwise the inverse, computed as `a^(p-2)`. -/
theorem try_inv_correct (a : baby_bear.BabyBear) (ha : a.val < p) :
    (a.val = 0 → baby_bear.BabyBear.try_inv a = .ok none) ∧
    (a.val ≠ 0 → ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.try_inv a = .ok (some r) ∧ r.val < p ∧
      (r.val : F) * a.val = 1) := by
  constructor
  · intro h0
    have : a = 0#u32 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
    unfold baby_bear.BabyBear.try_inv; simp only [this, ite_true]
  · intro h0
    have hne : ¬ a = 0#u32 := fun h => h0 (by rw [h]; rfl)
    unfold baby_bear.BabyBear.try_inv
    simp only [hne, ite_false]
    obtain ⟨bb, e1, b1, v1⟩ := pow2_correct a 4#u32 ha
    obtain ⟨y, e2, b2, v2⟩ := mul_correct bb a b1 ha
    obtain ⟨bb1, e3, b3, v3⟩ := square_correct y b2
    obtain ⟨y3, e4, b4, v4⟩ := mul_correct bb1 y b3 b2
    obtain ⟨bb2, e5, b5, v5⟩ := square_correct y3 b4
    obtain ⟨y7, e6, b6, v6⟩ := mul_correct bb2 y b5 b2
    obtain ⟨y14, e7, b7, v7⟩ := square_correct y7 b6
    obtain ⟨y15, e8, b8, v8⟩ := mul_correct y14 y b7 b2
    obtain ⟨bb3, e9, b9, v9⟩ := pow2_correct y14 7#u32 b7
    obtain ⟨t1, e10, b10, v10⟩ := mul_correct bb3 y15 b9 b8
    obtain ⟨bb4, e11, b11, v11⟩ := pow2_correct t1 8#u32 b10
    obtain ⟨t2, e12, b12, v12⟩ := mul_correct bb4 y15 b11 b8
    obtain ⟨bb5, e13, b13, v13⟩ := pow2_correct t2 8#u32 b12
    obtain ⟨r, e14, b14, v14⟩ := mul_correct bb5 y15 b13 b8
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, bind_ok]
    refine ⟨r, rfl, b14, ?_⟩
    set x : F := (a.val : F)
    have ey : (y.val : F) = x ^ 17 := by rw [v2, v1]; change x ^ (2 ^ 4) * x = _; ring
    have ey3 : (y3.val : F) = x ^ 51 := by rw [v4, v3, ey]; ring
    have ey7 : (y7.val : F) = x ^ 119 := by rw [v6, v5, ey3, ey]; ring
    have ey14 : (y14.val : F) = x ^ 238 := by rw [v7, ey7]; ring
    have ey15 : (y15.val : F) = x ^ 255 := by rw [v8, ey14, ey]; ring
    have et1 : (t1.val : F) = x ^ 30719 := by
      rw [v10, v9, ey14, ey15]; change (x ^ 238) ^ (2 ^ 7) * x ^ 255 = _
      rw [← pow_mul, ← pow_add]; rfl
    have et2 : (t2.val : F) = x ^ 7864319 := by
      rw [v12, v11, et1, ey15]; change (x ^ 30719) ^ (2 ^ 8) * x ^ 255 = _
      rw [← pow_mul, ← pow_add]; rfl
    have E : (r.val : F) = x ^ (p - 2) := by
      rw [v14, v13, et2, ey15]; change (x ^ 7864319) ^ (2 ^ 8) * x ^ 255 = _
      rw [← pow_mul, ← pow_add]; rfl
    rw [E, ← pow_succ, show p - 2 + 1 = p - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one (natCast_ne_zero h0 ha)

/-! ## Further extension functions -/

theorem ext_new_eq (a b c d : baby_bear.BabyBear) :
    baby_bear.BabyBearExt4.new a b c d = .ok (Array.make 4#usize [a, b, c, d]) := rfl

theorem ext_from_base_eq (v : baby_bear.BabyBear) :
    baby_bear.BabyBearExt4.from_base v = .ok (Array.make 4#usize [v, 0#u32, 0#u32, 0#u32]) := rfl

theorem expand4 {α : Type} [Inhabited α] (x : Array α 4#usize) :
    Array.make 4#usize [x.val.getD 0 default, x.val.getD 1 default, x.val.getD 2 default, x.val.getD 3 default] = x := by
  apply (Array.eq_iff _ _).2
  have h : x.val.length = 4 := x.property
  simp only [Array.make_val]
  generalize x.val = l at h ⊢
  match l with
  | [a, b, c, d] => rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h

/-- `coords` returns the limbs unchanged. -/
theorem ext_coords_eq (a : baby_bear.BabyBearExt4) : baby_bear.BabyBearExt4.coords a = .ok a := by
  unfold baby_bear.BabyBearExt4.coords
  simp only [ix0, ix1, ix2, ix3, bind_ok, expand4]

theorem ext_add_correct (a b : baby_bear.BabyBearExt4) (ha : Canon a) (hb : Canon b) :
    ∃ r, baby_bear.BabyBearExt4.add a b = .ok r ∧ Canon r ∧ ∀ k < 4, (lb r k : F) = lb a k + lb b k := by
  unfold baby_bear.BabyBearExt4.add
  simp only [ix0, ix1, ix2, ix3, bind_ok]
  obtain ⟨r0, h0, c0, v0⟩ := add_correct _ _ (ha 0 (by omega)) (hb 0 (by omega))
  obtain ⟨r1, h1, c1, v1⟩ := add_correct _ _ (ha 1 (by omega)) (hb 1 (by omega))
  obtain ⟨r2, h2, c2, v2⟩ := add_correct _ _ (ha 2 (by omega)) (hb 2 (by omega))
  obtain ⟨r3, h3, c3, v3⟩ := add_correct _ _ (ha 3 (by omega)) (hb 3 (by omega))
  simp only [h0, h1, h2, h3, bind_ok]
  refine ⟨_, rfl, canon_make _ _ _ _ c0 c1 c2 c3, ?_⟩
  intro k hk; interval_cases k
  · exact v0
  · exact v1
  · exact v2
  · exact v3

theorem ext_sub_correct (a b : baby_bear.BabyBearExt4) (ha : Canon a) (hb : Canon b) :
    ∃ r, baby_bear.BabyBearExt4.sub a b = .ok r ∧ Canon r ∧ ∀ k < 4, (lb r k : F) = lb a k - lb b k := by
  unfold baby_bear.BabyBearExt4.sub
  simp only [ix0, ix1, ix2, ix3, bind_ok]
  obtain ⟨r0, h0, c0, v0⟩ := sub_correct _ _ (ha 0 (by omega)) (hb 0 (by omega))
  obtain ⟨r1, h1, c1, v1⟩ := sub_correct _ _ (ha 1 (by omega)) (hb 1 (by omega))
  obtain ⟨r2, h2, c2, v2⟩ := sub_correct _ _ (ha 2 (by omega)) (hb 2 (by omega))
  obtain ⟨r3, h3, c3, v3⟩ := sub_correct _ _ (ha 3 (by omega)) (hb 3 (by omega))
  simp only [h0, h1, h2, h3, bind_ok]
  refine ⟨_, rfl, canon_make _ _ _ _ c0 c1 c2 c3, ?_⟩
  intro k hk; interval_cases k
  · exact v0
  · exact v1
  · exact v2
  · exact v3

theorem ext_neg_correct (a : baby_bear.BabyBearExt4) (ha : Canon a) :
    ∃ r, baby_bear.BabyBearExt4.neg a = .ok r ∧ Canon r ∧ ∀ k < 4, (lb r k : F) = -(lb a k : F) := by
  unfold baby_bear.BabyBearExt4.neg
  simp only [ix0, ix1, ix2, ix3, bind_ok]
  obtain ⟨r0, h0, c0, v0⟩ := neg_correct _ (ha 0 (by omega))
  obtain ⟨r1, h1, c1, v1⟩ := neg_correct _ (ha 1 (by omega))
  obtain ⟨r2, h2, c2, v2⟩ := neg_correct _ (ha 2 (by omega))
  obtain ⟨r3, h3, c3, v3⟩ := neg_correct _ (ha 3 (by omega))
  simp only [h0, h1, h2, h3, bind_ok]
  refine ⟨_, rfl, canon_make _ _ _ _ c0 c1 c2 c3, ?_⟩
  intro k hk; interval_cases k
  · exact v0
  · exact v1
  · exact v2
  · exact v3

theorem ext_mul_base_correct (a : baby_bear.BabyBearExt4) (s : baby_bear.BabyBear) (ha : Canon a) (hs : s.val < p) :
    ∃ r, baby_bear.BabyBearExt4.mul_base a s = .ok r ∧ Canon r ∧ ∀ k < 4, (lb r k : F) = lb a k * s.val := by
  unfold baby_bear.BabyBearExt4.mul_base
  simp only [ix0, ix1, ix2, ix3, bind_ok]
  obtain ⟨r0, h0, c0, v0⟩ := mul_correct _ _ (ha 0 (by omega)) hs
  obtain ⟨r1, h1, c1, v1⟩ := mul_correct _ _ (ha 1 (by omega)) hs
  obtain ⟨r2, h2, c2, v2⟩ := mul_correct _ _ (ha 2 (by omega)) hs
  obtain ⟨r3, h3, c3, v3⟩ := mul_correct _ _ (ha 3 (by omega)) hs
  simp only [h0, h1, h2, h3, bind_ok]
  refine ⟨_, rfl, canon_make _ _ _ _ c0 c1 c2 c3, ?_⟩
  intro k hk; interval_cases k
  · exact v0
  · exact v1
  · exact v2
  · exact v3

theorem ext_square_correct (a : baby_bear.BabyBearExt4) (ha : Canon a) :
    ∃ r, baby_bear.BabyBearExt4.square a = .ok r ∧ Canon r ∧
      let x := fun k => (lb a k : F)
      (lb r 0 : F) = x 0 * x 0 + W * (x 1 * x 3 + x 2 * x 2 + x 3 * x 1) ∧
      (lb r 1 : F) = x 0 * x 1 + x 1 * x 0 + W * (x 2 * x 3 + x 3 * x 2) ∧
      (lb r 2 : F) = x 0 * x 2 + x 1 * x 1 + x 2 * x 0 + W * (x 3 * x 3) ∧
      (lb r 3 : F) = x 0 * x 3 + x 1 * x 2 + x 2 * x 1 + x 3 * x 0 := by
  unfold baby_bear.BabyBearExt4.square
  eval4
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have := pb A0 A0; have := pb A0 A1; have := pb A0 A3; have := pb A1 A2; have := pb A1 A1
  have w2 : 11 * lb a 2 % p < p := Nat.mod_lt _ (by decide)
  have w3 : 11 * lb a 3 % p < p := Nat.mod_lt _ (by decide)
  have q1 := Nat.mul_le_mul (show lb a 1 + lb a 1 ≤ 2 * (p - 1) by omega) (show 11 * lb a 3 % p ≤ p - 1 by omega)
  have q2 := pb A2 w2
  have q3 := pb w2 A3
  have q4 := pb w3 A3
  have q5 := Nat.mul_le_mul (show lb a 0 + lb a 0 ≤ 2 * (p - 1) by omega) (show lb a 2 ≤ p - 1 by omega)
  refine ⟨_, rfl, canon_make _ _ _ _ ?_ ?_ ?_ ?_, ?_⟩
  · natify; exact canon_lt _
  · natify; exact canon_lt _
  · natify; exact canon_lt _
  · natify; exact canon_lt _
  simp only [lb0, lb1, lb2, lb3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply nat_to_field (m := (lb a 0 * lb a 0 + (lb a 1 + lb a 1) * (11 * lb a 3 % p) + lb a 2 * (11 * lb a 2 % p)) % p)
    · natify; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := (lb a 0 * lb a 1 + (11 * lb a 2 % p) * lb a 3 + (lb a 0 * lb a 1 + (11 * lb a 2 % p) * lb a 3)) % p)
    · natify; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := ((lb a 0 + lb a 0) * lb a 2 + lb a 1 * lb a 1 + (11 * lb a 3 % p) * lb a 3) % p)
    · natify; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := (lb a 0 * lb a 3 + lb a 1 * lb a 2 + (lb a 0 * lb a 3 + lb a 1 * lb a 2)) % p)
    · natify; unwrap; all_goals omg
    · tofield

private theorem slice_list_len {α : Type} (l : List α) (s e : ℕ) (hse : s ≤ e) (he : e ≤ l.length) :
    (l.slice s e).length = e - s := by
  simp [List.slice, List.length_take, List.length_drop]; omega

private theorem array_index_mut_copy_range {N M : Usize} (out : Array U8 N) (src : Array U8 M)
    (s e : Usize) (hse : s.val ≤ e.val) (he : e.val ≤ N.val) (hlen : e.val - s.val = M.val) :
    ∃ sl back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        out { start := s, «end» := e } = .ok (sl, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 sl (Array.to_slice src) =
        .ok (Array.to_slice src) ∧
      (back (Array.to_slice src)).val = List.setSlice! out.val s.val src.val := by
  have h1 : s ≤ e := hse
  have h2 : e ≤ N := he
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
        slice_list_len out.val s.val e.val hse (by rw [out.property]; exact he), hlen]
    simp [core.slice.Slice.copy_from_slice, hsl]
  · simp [Array.from_slice, Array.to_slice]

private theorem setSlice_bytes16 (b0 b1 b2 b3 : Array U8 4#usize) :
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

theorem ext_to_le_bytes_eq (a : baby_bear.BabyBearExt4) :
    ∃ out, baby_bear.BabyBearExt4.to_le_bytes a = .ok out ∧
      out.val = (core.num.U32.to_le_bytes (a.val.getD 0 default)).val ++
        (core.num.U32.to_le_bytes (a.val.getD 1 default)).val ++
        (core.num.U32.to_le_bytes (a.val.getD 2 default)).val ++
        (core.num.U32.to_le_bytes (a.val.getD 3 default)).val := by
  set b0 := core.num.U32.to_le_bytes (a.val.getD 0 default)
  set b1 := core.num.U32.to_le_bytes (a.val.getD 1 default)
  set b2 := core.num.U32.to_le_bytes (a.val.getD 2 default)
  set b3 := core.num.U32.to_le_bytes (a.val.getD 3 default)
  obtain ⟨s0, bk0, hi0, hc0, hv0⟩ := array_index_mut_copy_range (Array.repeat 16#usize 0#u8) b0 0#usize 4#usize (by decide) (by decide) rfl
  obtain ⟨s1, bk1, hi1, hc1, hv1⟩ := array_index_mut_copy_range (bk0 (Array.to_slice b0)) b1 4#usize 8#usize (by decide) (by decide) rfl
  obtain ⟨s2, bk2, hi2, hc2, hv2⟩ := array_index_mut_copy_range (bk1 (Array.to_slice b1)) b2 8#usize 12#usize (by decide) (by decide) rfl
  obtain ⟨s3, bk3, hi3, hc3, hv3⟩ := array_index_mut_copy_range (bk2 (Array.to_slice b2)) b3 12#usize 16#usize (by decide) (by decide) rfl
  have blift : ∀ {α β : Type} (x : α) (f : α → Result β), (lift x >>= f) = f x := fun _ _ => by simp [lift]
  have hrun : baby_bear.BabyBearExt4.to_le_bytes a = .ok (bk3 (Array.to_slice b3)) := by
    unfold baby_bear.BabyBearExt4.to_le_bytes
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
  exact setSlice_bytes16 b0 b1 b2 b3

/-! ## Inverse in the extension -/

theorem val_zero {n : ℕ} (hp : n < p) (h : (n : F) = 0) : n = 0 := by
  by_contra h0; exact natCast_ne_zero h0 hp h

theorem nonsq11 : ∀ r : ZMod 11, ((2013265921 % 11 : ℕ) : ZMod 11) ≠ r * r := by decide

/-- `W = 11` is not a square in `F`, so `X^4 - 11` is irreducible. -/
theorem W_nonsq (t : F) : t ^ 2 ≠ 11 := by
  haveI := Fact.mk p_prime
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro h
  have hs : IsSquare ((11 : ℕ) : F) := ⟨t, by rw [← sq, h]; norm_num⟩
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide) (by decide), ← ZMod.natCast_mod p 11] at hs
  obtain ⟨r, hr⟩ := hs
  exact nonsq11 r hr

theorem negW_nonsq (t : F) : t ^ 2 ≠ -11 := by
  intro h
  haveI := Fact.mk p_prime
  obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by decide : p % 4 ≠ 3)
  exact W_nonsq (t * i) (by rw [mul_pow, h, sq i, ← hi]; ring)

theorem sq_ne (c : F) (hc : ∀ t : F, t ^ 2 ≠ c) {u v : F} (h : u ^ 2 = c * v ^ 2) : u = 0 ∧ v = 0 := by
  haveI := Fact.mk p_prime
  by_cases hv : v = 0
  · subst hv; refine ⟨?_, rfl⟩; simpa using h
  · exact absurd (by field_simp; linear_combination h) (hc (u / v))

/-- The norm from the extension to `F` vanishes only at zero. -/
theorem norm_zero (x0 x1 x2 x3 : F)
    (h : (x0 ^ 2 + 11 * x2 ^ 2 - 11 * (x1 * x3 + x1 * x3)) ^ 2 -
      11 * (x0 * x2 + x0 * x2 - x1 ^ 2 - 11 * x3 ^ 2) ^ 2 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  obtain ⟨h0, h1⟩ := sq_ne 11 W_nonsq (u := x0 ^ 2 + 11 * x2 ^ 2 - 11 * (x1 * x3 + x1 * x3))
    (v := x0 * x2 + x0 * x2 - x1 ^ 2 - 11 * x3 ^ 2) (by linear_combination h)
  obtain ⟨hP, hQ⟩ := sq_ne (-11) negW_nonsq (u := x0 ^ 2 - 11 * x2 ^ 2) (v := x1 ^ 2 - 11 * x3 ^ 2)
    (by linear_combination (x0 ^ 2 + 11 * x2 ^ 2 + 22 * x1 * x3) * h0 -
      11 * (2 * x0 * x2 + x1 ^ 2 + 11 * x3 ^ 2) * h1)
  obtain ⟨a0, a2⟩ := sq_ne 11 W_nonsq (u := x0) (v := x2) (by linear_combination hP)
  obtain ⟨a1, a3⟩ := sq_ne 11 W_nonsq (u := x1) (v := x3) (by linear_combination hQ)
  exact ⟨a0, a1, a2, a3⟩

/-- **`BabyBearExt4::try_inv`**: `None` for zero, otherwise an element whose product with the input is one. -/
theorem ext_try_inv_correct (a : baby_bear.BabyBearExt4) (ha : Canon a) :
    ((∀ k < 4, lb a k = 0) → baby_bear.BabyBearExt4.try_inv a = .ok none) ∧
    (¬ (∀ k < 4, lb a k = 0) → ∃ r, baby_bear.BabyBearExt4.try_inv a = .ok (some r) ∧ Canon r ∧
      let x := fun k => (lb r k : F)
      let y := fun k => (lb a k : F)
      x 0 * y 0 + W * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1) = 1 ∧
      x 0 * y 1 + x 1 * y 0 + W * (x 2 * y 3 + x 3 * y 2) = 0 ∧
      x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + W * (x 3 * y 3) = 0 ∧
      x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 = 0) := by
  have A0 : lb a 0 < p := ha 0 (by omega)
  have A1 : lb a 1 < p := ha 1 (by omega)
  have A2 : lb a 2 < p := ha 2 (by omega)
  have A3 : lb a 3 < p := ha 3 (by omega)
  have hp : p = 2013265921 := rfl
  have hW : W = 11 := rfl
  unfold baby_bear.BabyBearExt4.try_inv
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  set wa2 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 (UScalar.cast .U64 (a.val.getD 2 default))) (UScalar.cast .U64 baby_bear.P)
  set wa3 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 (UScalar.cast .U64 (a.val.getD 3 default))) (UScalar.cast .U64 baby_bear.P)
  set na1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (a.val.getD 1 default))
  set na3 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (a.val.getD 3 default))
  have hwa2 : wa2.val = 11 * lb a 2 % p := by simp only [wa2]; natify; unwrap; all_goals omg
  have hwa3 : wa3.val = 11 * lb a 3 % p := by simp only [wa3]; natify; unwrap; all_goals omg
  have Bwa2 : wa2.val < p := by rw [hwa2]; exact Nat.mod_lt _ (by decide)
  have Bwa3 : wa3.val < p := by rw [hwa3]; exact Nat.mod_lt _ (by decide)
  have hna1 : na1.val = p - lb a 1 := by simp only [na1]; natify; omg
  have hna3 : na3.val = p - lb a 3 := by simp only [na3]; natify; omg
  have h2na1 : (U64.wrapping_shl na1 1#u32).val = 2 * (p - lb a 1) := by
    rw [dbl64 (by omega), hna1]
  have h2a0 : (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32).val = 2 * lb a 0 := by
    rw [dbl64 (by rw [cast64, getD_lb]; omega), cast64, getD_lb]
  have := pb A0 A0; have := pb A2 Bwa2; have := pb A0 A2; have := pb A1 A1
  have h_2na1_wa3 : 2 * (p - lb a 1) * wa3.val ≤ 2 * p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h_2a0_a2 : 2 * lb a 0 * lb a 2 ≤ 2 * (p - 1) * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h_na1_a1 : (p - lb a 1) * lb a 1 ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h_na3_wa3 : (p - lb a 3) * wa3.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
  set n0 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
    (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) (UScalar.cast .U64 (a.val.getD 0 default)))
    (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wa2))
    (core.num.U64.wrapping_mul (U64.wrapping_shl na1 1#u32) wa3)) (UScalar.cast .U64 baby_bear.P)
  set n1 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
    (core.num.U64.wrapping_mul (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32) (UScalar.cast .U64 (a.val.getD 2 default)))
    (core.num.U64.wrapping_mul na1 (UScalar.cast .U64 (a.val.getD 1 default))))
    (core.num.U64.wrapping_mul na3 wa3)) (UScalar.cast .U64 baby_bear.P)
  have hn0 : n0.val = (lb a 0 * lb a 0 + lb a 2 * wa2.val + 2 * (p - lb a 1) * wa3.val) % p := by
    simp only [n0]; natify; rw [h2na1]; unwrap; all_goals omg
  have hn1 : n1.val = (2 * lb a 0 * lb a 2 + (p - lb a 1) * lb a 1 + (p - lb a 3) * wa3.val) % p := by
    simp only [n1]; natify; rw [h2a0, hna1, hna3]; unwrap; all_goals omg
  have Bn0 : n0.val < p := by rw [hn0]; exact Nat.mod_lt _ (by decide)
  have Bn1 : n1.val < p := by rw [hn1]; exact Nat.mod_lt _ (by decide)
  set nn1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) n1
  have hnn1 : nn1.val = p - n1.val := by simp only [nn1]; natify; omg
  have hprod_nn1 : (p - n1.val) * n1.val ≤ p * p / 4 := by
    have hq : 4 * ((p - n1.val) * n1.val) ≤ p * p := by
      by_cases h2 : 2 * n1.val ≤ p
      · have heq : 4 * ((p - n1.val) * n1.val) + (p - 2 * n1.val) * (p - 2 * n1.val) = p * p := by
          zify [Bn1.le, h2]; ring
        omega
      · have h2' : p ≤ 2 * n1.val := by omega
        have heq : 4 * ((p - n1.val) * n1.val) + (2 * n1.val - p) * (2 * n1.val - p) = p * p := by
          zify [Bn1.le, h2']; ring
        omega
    omega
  have := pb Bn0 Bn0
  set nm64 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n0 n0)
    (core.num.U64.wrapping_mul baby_bear.W64 (core.num.U64.wrapping_mul nn1 n1))) (UScalar.cast .U64 baby_bear.P)
  have hnm64 : nm64.val = (n0.val * n0.val + 11 * ((p - n1.val) * n1.val)) % p := by
    simp only [nm64]; natify; rw [hnn1]; unwrap; all_goals omg
  have Bnm64 : nm64.val < p := by rw [hnm64]; exact Nat.mod_lt _ (by decide)
  set nm : baby_bear.BabyBear := UScalar.cast .U32 nm64
  have Bnm : nm.val < p := by rw [show nm.val = nm64.val from cast32 (lt_trans Bnm64 (by decide))]; exact Bnm64
  have hnm_val : nm.val = nm64.val := cast32 (lt_trans Bnm64 (by decide))
  have Fwa2 : (wa2.val : F) = 11 * (lb a 2 : F) := by rw [hwa2]; tofield
  have Fwa3 : (wa3.val : F) = 11 * (lb a 3 : F) := by rw [hwa3]; tofield
  have Fna1 : ((p - lb a 1 : ℕ) : F) = -(lb a 1 : F) := by rw [Nat.cast_sub A1.le, ZMod.natCast_self]; ring
  have Fna3 : ((p - lb a 3 : ℕ) : F) = -(lb a 3 : F) := by rw [Nat.cast_sub A3.le, ZMod.natCast_self]; ring
  have Fn0 : (n0.val : F) = (lb a 0 : F) ^ 2 + 11 * (lb a 2 : F) ^ 2 - 11 * ((lb a 1 : F) * (lb a 3 : F) + (lb a 1 : F) * (lb a 3 : F)) := by
    rw [hn0, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_ofNat, Fwa2, Fwa3, Fna1]; ring
  have Fn1 : (n1.val : F) = (lb a 0 : F) * (lb a 2 : F) + (lb a 0 : F) * (lb a 2 : F) - (lb a 1 : F) ^ 2 - 11 * (lb a 3 : F) ^ 2 := by
    rw [hn1, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_ofNat, Fwa3, Fna1, Fna3]; ring
  have Fnn1 : ((p - n1.val : ℕ) : F) = -(n1.val : F) := by rw [Nat.cast_sub Bn1.le, ZMod.natCast_self]; ring
  have EN : (nm.val : F) = (n0.val : F) ^ 2 - 11 * (n1.val : F) ^ 2 := by
    rw [hnm_val, hnm64, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat, Fnn1]; ring
  constructor
  · intro hz
    have hF : (nm.val : F) = 0 := by
      rw [EN, Fn0, Fn1, hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]; simp
    have h0 : nm.val = 0 := val_zero Bnm hF
    simp only [(try_inv_correct nm Bnm).1 h0, bind_ok]
  · intro hnz
    have hn : nm.val ≠ 0 := by
      intro h0
      have h1 : (nm.val : F) = 0 := by rw [h0, Nat.cast_zero]
      rw [EN, Fn0, Fn1] at h1
      obtain ⟨z0, z1, z2, z3⟩ := norm_zero _ _ _ _ h1
      apply hnz
      intro k hk; interval_cases k
      · exact val_zero A0 z0
      · exact val_zero A1 z1
      · exact val_zero A2 z2
      · exact val_zero A3 z3
    obtain ⟨v, ev, bv, vv⟩ := (try_inv_correct nm Bnm).2 hn
    simp only [ev, bind_ok]
    have h_n0_v := pb Bn0 bv
    have h_nn1_v : (p - n1.val) * v.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
    set d0 : U64 := umod (core.num.U64.wrapping_mul n0 (UScalar.cast .U64 v)) (UScalar.cast .U64 baby_bear.P)
    set d1 : U64 := umod (core.num.U64.wrapping_mul nn1 (UScalar.cast .U64 v)) (UScalar.cast .U64 baby_bear.P)
    have hd0 : d0.val = n0.val * v.val % p := by simp only [d0]; natify; unwrap; all_goals omg
    have hd1 : d1.val = (p - n1.val) * v.val % p := by simp only [d1]; natify; rw [hnn1]; unwrap; all_goals omg
    have Bd0 : d0.val < p := by rw [hd0]; exact Nat.mod_lt _ (by decide)
    have Bd1 : d1.val < p := by rw [hd1]; exact Nat.mod_lt _ (by decide)
    set wd1 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 d1) (UScalar.cast .U64 baby_bear.P)
    have hwd1 : wd1.val = 11 * d1.val % p := by simp only [wd1]; natify; unwrap; all_goals omg
    have Bwd1 : wd1.val < p := by rw [hwd1]; exact Nat.mod_lt _ (by decide)
    have := pb A0 Bd0; have := pb A2 Bwd1; have := pb A0 Bd1; have := pb A2 Bd0
    have h_na1_d0 : (p - lb a 1) * d0.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h_na3_wd1 : (p - lb a 3) * wd1.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h_na1_d1 : (p - lb a 1) * d1.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h_na3_d0 : (p - lb a 3) * d0.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
    refine ⟨_, rfl, canon_make _ _ _ _ (by natify; exact canon_lt _) (by natify; exact canon_lt _)
      (by natify; exact canon_lt _) (by natify; exact canon_lt _), ?_⟩
    have Fd0 : (d0.val : F) = (n0.val : F) * v.val := by rw [hd0, ZMod.natCast_mod, Nat.cast_mul]
    have Fd1 : (d1.val : F) = -(n1.val : F) * v.val := by rw [hd1, ZMod.natCast_mod, Nat.cast_mul, Fnn1]
    have Fwd1 : (wd1.val : F) = 11 * (d1.val : F) := by rw [hwd1]; tofield
    have hc0 : (lb (Array.make 4#usize [UScalar.cast .U32 (umod (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d0)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wd1)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d0)
        (core.num.U64.wrapping_mul na3 wd1)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d1)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) d0)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d1)
        (core.num.U64.wrapping_mul na3 d0)) (UScalar.cast .U64 baby_bear.P))]) 0 : F) =
        (lb a 0 : F) * d0.val + 11 * (lb a 2 : F) * d1.val := by
      rw [lb0]
      apply nat_to_field (m := (lb a 0 * d0.val + lb a 2 * wd1.val) % p)
      · natify; unwrap; all_goals omg
      · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Fwd1]; ring
    have hc1 : (lb (Array.make 4#usize [UScalar.cast .U32 (umod (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d0)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wd1)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d0)
        (core.num.U64.wrapping_mul na3 wd1)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d1)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) d0)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d1)
        (core.num.U64.wrapping_mul na3 d0)) (UScalar.cast .U64 baby_bear.P))]) 1 : F) =
        -((lb a 1 : F) * d0.val + 11 * (lb a 3 : F) * d1.val) := by
      rw [lb1]
      apply nat_to_field (m := ((p - lb a 1) * d0.val + (p - lb a 3) * wd1.val) % p)
      · natify; rw [hna1, hna3]; unwrap; all_goals omg
      · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Fna1, Fna3, Fwd1]; ring
    have hc2 : (lb (Array.make 4#usize [UScalar.cast .U32 (umod (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d0)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wd1)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d0)
        (core.num.U64.wrapping_mul na3 wd1)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d1)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) d0)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d1)
        (core.num.U64.wrapping_mul na3 d0)) (UScalar.cast .U64 baby_bear.P))]) 2 : F) =
        (lb a 0 : F) * d1.val + (lb a 2 : F) * d0.val := by
      rw [lb2]
      apply nat_to_field (m := (lb a 0 * d1.val + lb a 2 * d0.val) % p)
      · natify; unwrap; all_goals omg
      · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have hc3 : (lb (Array.make 4#usize [UScalar.cast .U32 (umod (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d0)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wd1)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d0)
        (core.num.U64.wrapping_mul na3 wd1)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d1)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) d0)) (UScalar.cast .U64 baby_bear.P)),
        UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d1)
        (core.num.U64.wrapping_mul na3 d0)) (UScalar.cast .U64 baby_bear.P))]) 3 : F) =
        -((lb a 1 : F) * d1.val + (lb a 3 : F) * d0.val) := by
      rw [lb3]
      apply nat_to_field (m := ((p - lb a 1) * d1.val + (p - lb a 3) * d0.val) % p)
      · natify; rw [hna1, hna3]; unwrap; all_goals omg
      · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Fna1, Fna3]; ring
    rw [EN] at vv
    change _ ∧ _ ∧ _ ∧ _
    rw [hc0, hc1, hc2, hc3, Fd0, Fd1, hW]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Fn0, Fn1] at vv ⊢; linear_combination vv
    · ring
    · rw [Fn0, Fn1]; ring
    · ring

/-! ## Extension bytes -/

theorem idxL {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (k : ℕ) (hk : i.val = k)
    (h : k < n.val) : Array.index_usize a i = .ok (a.val.getD k default) := by
  rw [idxD a i (by rw [hk]; exact h), hk]

/-- **`BabyBearExt4::from_le_bytes`** reads four little-endian `u32` limbs and accepts them exactly when all
four are below `p`. -/
theorem ext_from_le_bytes_eq (b : Array U8 16#usize) :
    let w0 := core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val.getD 0 default, b.val.getD 1 default, b.val.getD 2 default, b.val.getD 3 default])
    let w1 := core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val.getD 4 default, b.val.getD 5 default, b.val.getD 6 default, b.val.getD 7 default])
    let w2 := core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val.getD 8 default, b.val.getD 9 default, b.val.getD 10 default, b.val.getD 11 default])
    let w3 := core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val.getD 12 default, b.val.getD 13 default, b.val.getD 14 default, b.val.getD 15 default])
    baby_bear.BabyBearExt4.from_le_bytes b =
      .ok (if w0.val < p ∧ w1.val < p ∧ w2.val < p ∧ w3.val < p then some (Array.make 4#usize [w0, w1, w2, w3])
        else none) := by
  unfold baby_bear.BabyBearExt4.from_le_bytes
  rw [idxL b 0#usize 0 rfl (by decide), idxL b 1#usize 1 rfl (by decide), idxL b 2#usize 2 rfl (by decide), idxL b 3#usize 3 rfl (by decide), idxL b 4#usize 4 rfl (by decide), idxL b 5#usize 5 rfl (by decide), idxL b 6#usize 6 rfl (by decide), idxL b 7#usize 7 rfl (by decide), idxL b 8#usize 8 rfl (by decide), idxL b 9#usize 9 rfl (by decide), idxL b 10#usize 10 rfl (by decide), idxL b 11#usize 11 rfl (by decide), idxL b 12#usize 12 rfl (by decide), idxL b 13#usize 13 rfl (by decide), idxL b 14#usize 14 rfl (by decide), idxL b 15#usize 15 rfl (by decide)]
  simp only [lift, bind_ok]
  have hlt : ∀ x : U32, (x < baby_bear.P) ↔ x.val < p := fun x => by
    change x.val < baby_bear.P.val ↔ _; rw [P_val]
  by_cases h0 : (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 0 default, b.val.getD 1 default, b.val.getD 2 default, b.val.getD 3 default])).val < p <;>
  by_cases h1 : (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 4 default, b.val.getD 5 default, b.val.getD 6 default, b.val.getD 7 default])).val < p <;>
  by_cases h2 : (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 8 default, b.val.getD 9 default, b.val.getD 10 default, b.val.getD 11 default])).val < p <;>
  by_cases h3 : (core.num.U32.from_le_bytes (Array.make 4#usize [b.val.getD 12 default, b.val.getD 13 default, b.val.getD 14 default, b.val.getD 15 default])).val < p <;>
  simp only [hlt, h0, h1, h2, h3, ↓reduceIte, and_true, and_false]

/-- **`BabyBearExt4::from_le_bytes` inverts `BabyBearExt4::to_le_bytes`** on canonical elements. -/
theorem ext_bytes_roundtrip (a : baby_bear.BabyBearExt4) (ha : Canon a) :
    ∃ out : Array U8 16#usize, baby_bear.BabyBearExt4.to_le_bytes a = .ok out ∧
      baby_bear.BabyBearExt4.from_le_bytes out = .ok (some a) := by
  obtain ⟨out, hto, hout⟩ := ext_to_le_bytes_eq a
  refine ⟨out, hto, ?_⟩
  rw [ext_from_le_bytes_eq out]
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
    rw [hout, ← expand4 b0, ← expand4 b1, ← expand4 b2, ← expand4 b3]
    rfl
  have c0 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 0 default, out.val.getD 1 default, out.val.getD 2 default, out.val.getD 3 default]) = a0 := by
    have h : Array.make 4#usize
        [out.val.getD 0 default, out.val.getD 1 default, out.val.getD 2 default, out.val.getD 3 default] = b0 := by
      apply (Array.eq_iff _ _).2; rw [Array.make_val, hbytes]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact (Array.eq_iff _ _).1 (expand4 b0)
    rw [h, u32_bytes_roundtrip]
  have c1 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 4 default, out.val.getD 5 default, out.val.getD 6 default, out.val.getD 7 default]) = a1 := by
    have h : Array.make 4#usize
        [out.val.getD 4 default, out.val.getD 5 default, out.val.getD 6 default, out.val.getD 7 default] = b1 := by
      apply (Array.eq_iff _ _).2; rw [Array.make_val, hbytes]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact (Array.eq_iff _ _).1 (expand4 b1)
    rw [h, u32_bytes_roundtrip]
  have c2 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 8 default, out.val.getD 9 default, out.val.getD 10 default, out.val.getD 11 default]) = a2 := by
    have h : Array.make 4#usize
        [out.val.getD 8 default, out.val.getD 9 default, out.val.getD 10 default, out.val.getD 11 default] = b2 := by
      apply (Array.eq_iff _ _).2; rw [Array.make_val, hbytes]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact (Array.eq_iff _ _).1 (expand4 b2)
    rw [h, u32_bytes_roundtrip]
  have c3 : core.num.U32.from_le_bytes (Array.make 4#usize
      [out.val.getD 12 default, out.val.getD 13 default, out.val.getD 14 default, out.val.getD 15 default]) = a3 := by
    have h : Array.make 4#usize
        [out.val.getD 12 default, out.val.getD 13 default, out.val.getD 14 default, out.val.getD 15 default] = b3 := by
      apply (Array.eq_iff _ _).2; rw [Array.make_val, hbytes]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact (Array.eq_iff _ _).1 (expand4 b3)
    rw [h, u32_bytes_roundtrip]
  have hA0 : a0.val < p := ha 0 (by omega)
  have hA1 : a1.val < p := ha 1 (by omega)
  have hA2 : a2.val < p := ha 2 (by omega)
  have hA3 : a3.val < p := ha 3 (by omega)
  have heqa : Array.make 4#usize [a0, a1, a2, a3] = a := expand4 a
  rw [c0, c1, c2, c3, if_pos ⟨hA0, hA1, hA2, hA3⟩, heqa]


/-! ## Slice helpers for batch inversion, polynomial evaluation, and extension dot products -/

private theorem slice_update_ok {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (v : α)
    (hi : i.val < s.val.length) :
    ∃ s' : Slice α, Slice.update s i v = .ok s' ∧ s'.val = s.val.set i.val v := by
  unfold Slice.update
  have hget : s.val[i.val]? = some (s.val[i.val]'hi) := List.getElem?_eq_getElem hi
  rw [hget]
  exact ⟨_, rfl, by simp [Slice.from_val]⟩

private theorem slice_index_mut_take_ok {α : Type} (s : Slice α) (k : Usize) (hk : k.val ≤ s.val.length) :
    ∃ (sl : Slice α) (back : Slice α → Slice α),
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := k } = .ok (sl, back) ∧
      sl.val = s.val.take k.val := by
  refine ⟨Slice.from (s.val.slice 0 k.val) (by scalar_tac),
    fun o => Slice.from (List.setSlice! s.val 0 o.val) (by scalar_tac), ?_, ?_⟩
  · simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      Slice.length]
    simp [hk]
  · simp [Slice.from_val, List.slice]

private theorem slice_is_empty_eq {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s = .ok (decide (s.val.length = 0)) := by
  unfold core.slice.Slice.is_empty
  by_cases h : s.val.length = 0
  · simp [h]
  · simp [h]

private theorem sub_usize_val {a b : Usize} (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.Usize.wrapping_sub_val_eq, UScalar.size_def]
  have ha := a.hBounds
  have h1 : a.val + (2 ^ UScalarTy.Usize.numBits - b.val) = (a.val - b.val) + 2 ^ UScalarTy.Usize.numBits := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem prod_eq_zero_iff {n : ℕ} {f : ℕ → F} :
    (∏ k ∈ Finset.range n, f k) = 0 ↔ ∃ k < n, f k = 0 := by
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range]

/-! ## Base-field batch inversion and polynomial evaluation -/


private abbrev pU : U64 := UScalar.cast .U64 baby_bear.P
private theorem p64_ok : baby_bear.lanes.P64 = .ok pU := P64_ok
private theorem modp (x : U64) : ∃ r : U64, (x % pU) = Result.ok r ∧ r.val = x.val % p :=
  ⟨umod x pU, remP x, umodP_val x⟩


private theorem inv_slice_idx (s : Slice baby_bear.BabyBear) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok (s.val.getD i.val 0#u32) := by
  unfold Slice.index_usize
  have h1 : s[i]? = some (s.val.getD i.val 0#u32) := by
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rw [h1]

private theorem inv_slice_upd (s : Slice baby_bear.BabyBear) (i : Usize) (v : baby_bear.BabyBear) (h : i.val < s.val.length) :
    ∃ s' : Slice baby_bear.BabyBear, Slice.update s i v = .ok s' ∧ s'.val.length = s.val.length ∧
      ∀ k, s'.val.getD k 0#u32 = if k = i.val then v else s.val.getD k 0#u32 := by
  unfold Slice.update
  rw [List.getElem?_eq_getElem h]
  refine ⟨_, rfl, by simp [Slice.from_val], fun k => ?_⟩
  rw [Slice.from_val]
  by_cases hk : k = i.val
  · subst hk; rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self]
  · rw [ite_eq_right hk]
    by_cases hlt : k < s.val.length
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hlt, List.getElem_set_ne (Ne.symm hk)]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem inv_slice_imu (s : Slice baby_bear.BabyBear) (i : Usize) (h : i.val < s.val.length) :
    ∃ x back, Slice.index_mut_usize s i = .ok (x, back) ∧
      x = s.val.getD i.val 0#u32 ∧
      ∀ v, (back v).val.length = s.val.length ∧
        ∀ k, (back v).val.getD k 0#u32 = if k = i.val then v else s.val.getD k 0#u32 := by
  unfold Slice.index_mut_usize
  rw [inv_slice_idx s i h]
  refine ⟨s.val.getD i.val 0#u32, s.set i, by simp, rfl, fun v => ?_⟩
  have hval : (s.set i v).val = s.val.set i.val v := by simp [Slice.set, Slice.setAtNat]
  refine ⟨by rw [hval, List.length_set], fun k => ?_⟩
  rw [hval]
  by_cases hk : k = i.val
  · subst hk; rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self]
  · rw [ite_eq_right hk]
    by_cases hlt : k < s.val.length
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hlt, List.getElem_set_ne (Ne.symm hk)]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem usize_add_eq (a b : Usize) (h : a.val + b.val < UScalar.size .Usize) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt h

private theorem usize_sub_eq (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have ha := a.hBounds; rw [← UScalar.size_def] at ha
  rw [show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def prefProd (xs : Slice baby_bear.BabyBear) (k : ℕ) : F :=
  ∏ j ∈ Finset.range k, ((xs.val.getD j 0#u32).val : F)

private def suffProd (xs : Slice baby_bear.BabyBear) (j n : ℕ) : F :=
  ∏ k ∈ Finset.Ico j n, ((xs.val.getD k 0#u32).val : F)

private theorem pref_mul_suff (xs : Slice baby_bear.BabyBear) {j n : ℕ} (h : j ≤ n) :
    prefProd xs j * suffProd xs j n = prefProd xs n := by
  unfold prefProd suffProd
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
  have hunion : Finset.range j ∪ Finset.Ico j n = Finset.range n := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Finset.prod_union hdisj, hunion]

private theorem suff_cons (xs : Slice baby_bear.BabyBear) {j n : ℕ} (h : j < n) :
    ((xs.val.getD j 0#u32).val : F) * suffProd xs (j + 1) n = suffProd xs j n := by
  unfold suffProd
  have hmem : j ∉ Finset.Ico (j + 1) n := by simp
  have hEq : insert j (Finset.Ico (j + 1) n) = Finset.Ico j n := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  rw [← hEq, Finset.prod_insert hmem]

private theorem mul_mod_step (a b : U64) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : U64, (core.num.U64.wrapping_mul a b % pU : Result U64) = .ok r ∧
      r.val < p ∧ (r.val : F) = (a.val : F) * b.val := by
  have hm : (core.num.U64.wrapping_mul a b).val = a.val * b.val :=
    mul64 (lt_trans (Nat.mul_lt_mul'' ha hb) (by decide))
  obtain ⟨r, hr, vr⟩ := modp (core.num.U64.wrapping_mul a b)
  refine ⟨r, hr, by rw [vr]; exact Nat.mod_lt _ (by decide), ?_⟩
  rw [vr, cast_mod, hm, Nat.cast_mul]

/-- Forward pass shared by `batch_inv` and `batch_inv_in_place`. -/
private theorem batch_inv_prefixes_correct (xs prefixes : Slice baby_bear.BabyBear)
    (hpos : 0 < xs.val.length) (hlen : xs.val.length ≤ prefixes.val.length)
    (hxs : ∀ j < xs.val.length, (xs.val.getD j 0#u32).val < p) :
    ∃ (acc : baby_bear.BabyBear) (pref' : Slice baby_bear.BabyBear),
      baby_bear.batch_inv_prefixes xs prefixes = .ok (acc, pref') ∧
      pref'.val.length = prefixes.val.length ∧
      acc.val < p ∧ (acc.val : F) = prefProd xs xs.val.length ∧
      (∀ k < xs.val.length, (pref'.val.getD k 0#u32).val < p ∧
        ((pref'.val.getD k 0#u32).val : F) = prefProd xs k) := by
  let N := xs.val.length
  set nU := Slice.len xs
  have hnU : nU.val = N := by rw [Slice.len_val, Slice.length]
  have hNb : N < UScalar.size .Usize := by have hb := nU.hBounds; rwa [← UScalar.size_def, hnU] at hb
  -- Scalar tail loop lemma (works for both loop1 and loop2)
  have tail_step : ∀ (p0 : Slice baby_bear.BabyBear) (acc0 : U64) (i0 : Usize),
      p0.val.length = prefixes.val.length → 1 ≤ i0.val → i0.val ≤ N →
      acc0.val < p → (acc0.val : F) = prefProd xs i0.val →
      (∀ k < i0.val, (p0.val.getD k 0#u32).val < p ∧ ((p0.val.getD k 0#u32).val : F) = prefProd xs k) →
      (∃ y : Slice baby_bear.BabyBear × U64,
        baby_bear.batch_inv_prefixes_loop1 xs p0 nU acc0 i0 = .ok y ∧
        y.1.val.length = prefixes.val.length ∧ y.2.val < p ∧ (y.2.val : F) = prefProd xs N ∧
        ∀ k < N, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k) ∧
      (∃ y : Slice baby_bear.BabyBear × U64,
        baby_bear.batch_inv_prefixes_loop2 xs p0 nU acc0 i0 = .ok y ∧
        y.1.val.length = prefixes.val.length ∧ y.2.val < p ∧ (y.2.val : F) = prefProd xs N ∧
        ∀ k < N, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k) := by
    intro p0 acc0 i0 hpl hi0_ge hi0_le hacc0_lt hacc0_F hpref0
    have run_tail : ∀ (body : Slice baby_bear.BabyBear → U64 → Usize → Result (ControlFlow (Slice baby_bear.BabyBear × U64 × Usize) (Slice baby_bear.BabyBear × U64))),
        (∀ p' a' i', body p' a' i' = baby_bear.batch_inv_prefixes_loop1.body xs nU p' a' i') →
        ∃ y : Slice baby_bear.BabyBear × U64,
          loop (fun (p', a', i') => body p' a' i') (p0, acc0, i0) = .ok y ∧
          y.1.val.length = prefixes.val.length ∧ y.2.val < p ∧ (y.2.val : F) = prefProd xs N ∧
          ∀ k < N, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k := by
      intro body hbody
      refine loop_spec (fun (x : Slice baby_bear.BabyBear × U64 × Usize) => body x.1 x.2.1 x.2.2)
        (fun rem x => x.2.2.val ≤ N ∧ rem = N - x.2.2.val ∧ x.1.val.length = prefixes.val.length ∧
          x.2.1.val < p ∧ (x.2.1.val : F) = prefProd xs x.2.2.val ∧
          ∀ k < x.2.2.val, (x.1.val.getD k 0#u32).val < p ∧ ((x.1.val.getD k 0#u32).val : F) = prefProd xs k)
        (fun y => y.1.val.length = prefixes.val.length ∧ y.2.val < p ∧ (y.2.val : F) = prefProd xs N ∧
          ∀ k < N, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k)
        ?_ ?_ (N - i0.val) (p0, acc0, i0)
        ⟨hi0_le, rfl, hpl, hacc0_lt, hacc0_F, hpref0⟩
      · rintro rem ⟨pr, acc, i⟩ ⟨hi_le, hrem, hprl, hacc_lt, hacc_F, hpr⟩
        dsimp only at hi_le hrem hprl hacc_lt hacc_F hpr ⊢
        have hilt : i < nU := by change i.val < nU.val; omega
        obtain ⟨pr', hupd, hpr'l, hpr'g⟩ := inv_slice_upd pr i (UScalar.cast .U32 acc) (by omega)
        have hxi := inv_slice_idx xs i (by omega)
        have hxb : (UScalar.cast .U64 (xs.val.getD i.val 0#u32)).val < p := by rw [cast64]; exact hxs i.val (by omega)
        obtain ⟨acc', hmul, hacc'_lt, hacc'_F⟩ := mul_mod_step acc (UScalar.cast .U64 (xs.val.getD i.val 0#u32)) hacc_lt hxb
        have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := usize_add_eq i 1#usize (by change i.val + 1 < _; omega)
        rw [hbody]; unfold baby_bear.batch_inv_prefixes_loop1.body
        simp only [hilt, ↓reduceIte, p64_ok, lift, bind_ok, hupd, hxi, hmul]
        refine ⟨(pr', acc', Usize.wrapping_add i 1#usize), rfl, by dsimp only; rw [hi1]; omega, by dsimp only; rw [hi1]; omega, by dsimp only; omega, hacc'_lt, ?_, ?_⟩
        · dsimp only; rw [hi1, hacc'_F, hacc_F, cast64]; unfold prefProd; rw [Finset.prod_range_succ]
        · intro k hk; dsimp only at hk ⊢; rw [hi1] at hk
          rw [hpr'g k]
          by_cases hki : k = i.val
          · subst hki; rw [ite_eq_left rfl, cast32 (lt_trans hacc_lt (by decide))]; exact ⟨hacc_lt, hacc_F⟩
          · rw [ite_eq_right hki]; exact hpr k (by omega)
      · rintro ⟨pr, acc, i⟩ ⟨hi_le, hrem, hprl, hacc_lt, hacc_F, hpr⟩
        dsimp only at hi_le hrem hprl hacc_lt hacc_F hpr ⊢
        have hnlt : ¬ i < nU := by change ¬ i.val < nU.val; omega
        have hiN : i.val = N := by omega
        rw [hbody]; unfold baby_bear.batch_inv_prefixes_loop1.body
        simp only [hnlt, ↓reduceIte]
        exact ⟨(pr, acc), rfl, hprl, hacc_lt, by rwa [hiN] at hacc_F, by rwa [hiN] at hpr⟩
    exact ⟨run_tail _ (fun _ _ _ => rfl), run_tail _ (fun _ _ _ => rfl)⟩
  -- Initial element 0
  obtain ⟨_, back0, himu0, _, hback0⟩ := inv_slice_imu prefixes 0#usize (by change 0 < _; omega)
  have hx0 := inv_slice_idx xs 0#usize (by change 0 < _; omega)
  set s0 := back0 baby_bear.BabyBear.ONE
  have hs0_len : s0.val.length = prefixes.val.length := (hback0 baby_bear.BabyBear.ONE).1
  have hs0_get : ∀ k < 1, (s0.val.getD k 0#u32).val < p ∧ ((s0.val.getD k 0#u32).val : F) = prefProd xs k := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    dsimp only [s0]; rw [(hback0 baby_bear.BabyBear.ONE).2 0]; simp only [show (0#usize).val = 0 from rfl, ↓reduceIte]
    exact ⟨by unfold baby_bear.BabyBear.ONE; decide, by unfold prefProd baby_bear.BabyBear.ONE; simp⟩
  set acc0 : U64 := UScalar.cast .U64 (xs.val.getD (0#usize).val 0#u32)
  have hacc0_lt : acc0.val < p := by rw [cast64]; exact hxs 0 hpos
  have hacc0_F : (acc0.val : F) = prefProd xs 1 := by
    rw [cast64]; unfold prefProd; simp only [Finset.prod_range_one]; rfl
  by_cases hN4 : nU ≥ 4#usize
  · have hN4' : 4 ≤ N := by change 4 ≤ nU.val at hN4; omega
    set lim := Usize.wrapping_sub nU 3#usize
    have hlim : lim.val = N - 3 := by rw [usize_sub_eq nU 3#usize (by change 3 ≤ nU.val; omega), hnU]; rfl
    -- Loop 0: 4-wide prefix products
    obtain ⟨⟨p1, acc1, i1⟩, hloop0, hi1_ge, hi1_le, hp1_len, hacc1_lt, hacc1_F, hp1⟩ :
        ∃ y : Slice baby_bear.BabyBear × U64 × Usize,
          baby_bear.batch_inv_prefixes_loop0 xs s0 acc0 1#usize lim = .ok y ∧
          1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = prefixes.val.length ∧
          y.2.1.val < p ∧ (y.2.1.val : F) = prefProd xs y.2.2.val ∧
          ∀ k < y.2.2.val, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k := by
      unfold baby_bear.batch_inv_prefixes_loop0
      refine loop_spec (fun (x : Slice baby_bear.BabyBear × U64 × Usize) => baby_bear.batch_inv_prefixes_loop0.body xs lim x.1 x.2.1 x.2.2)
        (fun rem x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ N ∧
          rem = (lim.val - x.2.2.val + 3) / 4 ∧ x.1.val.length = prefixes.val.length ∧
          x.2.1.val < p ∧ (x.2.1.val : F) = prefProd xs x.2.2.val ∧
          ∀ k < x.2.2.val, (x.1.val.getD k 0#u32).val < p ∧ ((x.1.val.getD k 0#u32).val : F) = prefProd xs k)
        (fun y => 1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = prefixes.val.length ∧
          y.2.1.val < p ∧ (y.2.1.val : F) = prefProd xs y.2.2.val ∧
          ∀ k < y.2.2.val, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k)
        ?_ ?_ ((lim.val - 1 + 3) / 4) (s0, acc0, 1#usize)
        ⟨by change 1 ≤ (1#usize).val; decide, by change 1 ≤ N; omega, rfl, hs0_len, hacc0_lt, hacc0_F, hs0_get⟩
      · rintro rem ⟨pr, acc, i⟩ ⟨hi_ge, hi_le, hrem, hprl, hacc_lt, hacc_F, hpr⟩
        dsimp only at hi_ge hi_le hrem hprl hacc_lt hacc_F hpr ⊢
        have hilt : i < lim := by change i.val < lim.val; omega
        have hi3_lt : i.val + 3 < N := by omega
        have ei1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := usize_add_eq i 1#usize (by change i.val + 1 < _; omega)
        have ei2 : (Usize.wrapping_add i 2#usize).val = i.val + 2 := usize_add_eq i 2#usize (by change i.val + 2 < _; omega)
        have ei3 : (Usize.wrapping_add i 3#usize).val = i.val + 3 := usize_add_eq i 3#usize (by change i.val + 3 < _; omega)
        have ei4 : (Usize.wrapping_add i 4#usize).val = i.val + 4 := usize_add_eq i 4#usize (by change i.val + 4 < _; omega)
        have hx_3 := inv_slice_idx xs (Usize.wrapping_add i 3#usize) (by rw [ei3]; omega)
        have hx_2 := inv_slice_idx xs (Usize.wrapping_add i 2#usize) (by rw [ei2]; omega)
        have hx_1 := inv_slice_idx xs (Usize.wrapping_add i 1#usize) (by rw [ei1]; omega)
        have hx_0 := inv_slice_idx xs i (by omega)
        rw [ei3] at hx_3; rw [ei2] at hx_2; rw [ei1] at hx_1
        obtain ⟨pr1, hu0, hl1, hg1⟩ := inv_slice_upd pr i (UScalar.cast .U32 acc) (by omega)
        obtain ⟨a1, hm0, Ba1, Fa1⟩ := mul_mod_step acc (UScalar.cast .U64 (xs.val.getD i.val 0#u32)) hacc_lt (by rw [cast64]; exact hxs _ (by omega))
        obtain ⟨pr2, hu1, hl2, hg2⟩ := inv_slice_upd pr1 (Usize.wrapping_add i 1#usize) (UScalar.cast .U32 a1) (by rw [hl1, ei1]; omega)
        obtain ⟨a2, hm1, Ba2, Fa2⟩ := mul_mod_step a1 (UScalar.cast .U64 (xs.val.getD (i.val + 1) 0#u32)) Ba1 (by rw [cast64]; exact hxs _ (by omega))
        obtain ⟨pr3, hu2, hl3, hg3⟩ := inv_slice_upd pr2 (Usize.wrapping_add i 2#usize) (UScalar.cast .U32 a2) (by rw [hl2, hl1, ei2]; omega)
        obtain ⟨a3, hm2, Ba3, Fa3⟩ := mul_mod_step a2 (UScalar.cast .U64 (xs.val.getD (i.val + 2) 0#u32)) Ba2 (by rw [cast64]; exact hxs _ (by omega))
        obtain ⟨pr4, hu3, hl4, hg4⟩ := inv_slice_upd pr3 (Usize.wrapping_add i 3#usize) (UScalar.cast .U32 a3) (by rw [hl3, hl2, hl1, ei3]; omega)
        obtain ⟨a4, hm3, Ba4, Fa4⟩ := mul_mod_step a3 (UScalar.cast .U64 (xs.val.getD (i.val + 3) 0#u32)) Ba3 (by rw [cast64]; exact hxs _ (by omega))
        unfold baby_bear.batch_inv_prefixes_loop0.body
        simp only [hilt, ↓reduceIte, p64_ok, lift, bind_ok, hx_3, hx_2, hx_1, hx_0,
          hu0, hm0, hu1, hm1, hu2, hm2, hu3, hm3]
        have Fa1' : (a1.val : F) = prefProd xs (i.val + 1) := by
          rw [Fa1, hacc_F, cast64]; unfold prefProd; conv_rhs => rw [Finset.prod_range_succ]
        have Fa2' : (a2.val : F) = prefProd xs (i.val + 2) := by
          rw [Fa2, Fa1', cast64, show i.val + 2 = (i.val + 1) + 1 by omega]; unfold prefProd; conv_rhs => rw [Finset.prod_range_succ]
        have Fa3' : (a3.val : F) = prefProd xs (i.val + 3) := by
          rw [Fa3, Fa2', cast64, show i.val + 3 = (i.val + 2) + 1 by omega]; unfold prefProd; conv_rhs => rw [Finset.prod_range_succ]
        have Fa4' : (a4.val : F) = prefProd xs (i.val + 4) := by
          rw [Fa4, Fa3', cast64, show i.val + 4 = (i.val + 3) + 1 by omega]; unfold prefProd; conv_rhs => rw [Finset.prod_range_succ]
        refine ⟨(pr4, a4, Usize.wrapping_add i 4#usize), rfl, by dsimp only; rw [ei4]; omega, by dsimp only; rw [ei4]; omega,
          by dsimp only; rw [ei4]; omega, by dsimp only; omega, Ba4, by dsimp only; rw [ei4]; exact Fa4', ?_⟩
        intro k hk; dsimp only at hk ⊢; rw [ei4] at hk
        rw [hg4 k, hg3 k, hg2 k, hg1 k, ei3, ei2, ei1]
        by_cases h3 : k = i.val + 3
        · subst h3; rw [ite_eq_left rfl, cast32 (lt_trans Ba3 (by decide))]; exact ⟨Ba3, Fa3'⟩
        · rw [ite_eq_right h3]
          by_cases h2 : k = i.val + 2
          · subst h2; rw [ite_eq_left rfl, cast32 (lt_trans Ba2 (by decide))]; exact ⟨Ba2, Fa2'⟩
          · rw [ite_eq_right h2]
            by_cases h1 : k = i.val + 1
            · subst h1; rw [ite_eq_left rfl, cast32 (lt_trans Ba1 (by decide))]; exact ⟨Ba1, Fa1'⟩
            · rw [ite_eq_right h1]
              by_cases h0 : k = i.val
              · subst h0; rw [ite_eq_left rfl, cast32 (lt_trans hacc_lt (by decide))]; exact ⟨hacc_lt, hacc_F⟩
              · rw [ite_eq_right h0]; exact hpr k (by omega)
      · rintro ⟨pr, acc, i⟩ ⟨hi_ge, hi_le, hrem, hprl, hacc_lt, hacc_F, hpr⟩
        dsimp only at hi_ge hi_le hrem hprl hacc_lt hacc_F hpr ⊢
        have hnlt : ¬ i < lim := by change ¬ i.val < lim.val; omega
        unfold baby_bear.batch_inv_prefixes_loop0.body
        simp only [hnlt, ↓reduceIte]
        exact ⟨(pr, acc, i), rfl, hi_ge, hi_le, hprl, hacc_lt, hacc_F, hpr⟩
    dsimp only at hi1_ge hi1_le hp1_len hacc1_lt hacc1_F hp1
    obtain ⟨⟨p2, acc2⟩, hloop1, hp2_len, hacc2_lt, hacc2_F, hp2⟩ :=
      (tail_step p1 acc1 i1 hp1_len hi1_ge hi1_le hacc1_lt hacc1_F hp1).1
    dsimp only at hp2_len hacc2_lt hacc2_F hp2
    refine ⟨UScalar.cast .U32 acc2, p2, ?_, hp2_len,
      by rw [cast32 (lt_trans hacc2_lt (by decide))]; exact hacc2_lt,
      by rw [cast32 (lt_trans hacc2_lt (by decide))]; exact hacc2_F, hp2⟩
    unfold baby_bear.batch_inv_prefixes
    dsimp only [s0, acc0, lim, nU] at hN4 hloop0 hloop1
    simp only [himu0, hx0, hN4, ↓reduceIte, lift, bind_ok, uncurry_pair, hloop0, hloop1]
  · obtain ⟨⟨p1, acc1⟩, hloop2, hp1_len, hacc1_lt, hacc1_F, hp1⟩ :=
      (tail_step s0 acc0 1#usize hs0_len (by change 1 ≤ (1#usize).val; decide) (by change 1 ≤ N; omega) hacc0_lt hacc0_F hs0_get).2
    dsimp only at hp1_len hacc1_lt hacc1_F hp1
    refine ⟨UScalar.cast .U32 acc1, p1, ?_, hp1_len,
      by rw [cast32 (lt_trans hacc1_lt (by decide))]; exact hacc1_lt,
      by rw [cast32 (lt_trans hacc1_lt (by decide))]; exact hacc1_F, hp1⟩
    unfold baby_bear.batch_inv_prefixes
    dsimp only [s0, acc0, nU] at hN4 hloop2
    simp only [himu0, hx0, hN4, ↓reduceIte, lift, bind_ok, uncurry_pair, hloop2]

private theorem prefProd_eq_zero_iff (xs : Slice baby_bear.BabyBear)
    (hxs : ∀ j < xs.val.length, (xs.val.getD j 0#u32).val < p) :
    prefProd xs xs.val.length = 0 ↔ ∃ k < xs.val.length, (xs.val.getD k 0#u32).val = 0 := by
  unfold prefProd
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k, hk, h0⟩
    have hk' := Finset.mem_range.mp hk
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact ⟨k, hk', Nat.eq_zero_of_dvd_of_lt h0 (hxs k hk')⟩
  · rintro ⟨k, hk, h0⟩
    exact ⟨k, Finset.mem_range.mpr hk, by rw [h0]; rfl⟩

/-- `batch_inv_into`: returns `false` iff length mismatch or some element is zero; otherwise `true` with
every output canonical and `out[k] * xs[k] = 1` in `ZMod p`. -/
private theorem batch_inv_into_core (xs out : Slice baby_bear.BabyBear)
    (hxs : ∀ j < xs.val.length, (xs.val.getD j 0#u32).val < p) :
    ∃ (ok_b : Bool) (out' : Slice baby_bear.BabyBear),
      baby_bear.BabyBear.batch_inv_into xs out = .ok (ok_b, out') ∧
      out'.val.length = out.val.length ∧
      (ok_b = true ↔ out.val.length = xs.val.length ∧ ∀ k < xs.val.length, (xs.val.getD k 0#u32).val ≠ 0) ∧
      (ok_b = true → ∀ k < xs.val.length, (out'.val.getD k 0#u32).val < p ∧
        ((out'.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
  let N := xs.val.length
  set nU := Slice.len xs
  have hnU : nU.val = N := by rw [Slice.len_val, Slice.length]
  by_cases hlen : (Slice.len out != nU) = true
  · have hneq : out.val.length ≠ N := by
      intro e
      have hne : Slice.len out ≠ nU := bne_iff_ne.mp hlen
      exact hne (UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, hnU, e]))
    refine ⟨false, out, ?_, rfl, by constructor <;> intro h; exact absurd h (by decide); exact absurd h.1 hneq, by simp⟩
    unfold baby_bear.BabyBear.batch_inv_into; dsimp only [nU] at hlen; simp only [hlen, ↓reduceIte]
  · have hlen_eq : out.val.length = N := by
      have h : Slice.len out = nU := by
        by_contra hne; exact hlen (bne_iff_ne.mpr hne)
      have hv := congrArg UScalar.val h
      rwa [Slice.len_val, Slice.length, hnU] at hv
    by_cases hN0 : nU = 0#usize
    · have hN0' : N = 0 := by rw [← hnU, hN0]; rfl
      refine ⟨true, out, ?_, rfl, ⟨fun _ => ⟨hlen_eq, fun k hk => by omega⟩, fun _ => rfl⟩, fun _ k hk => by omega⟩
      unfold baby_bear.BabyBear.batch_inv_into; dsimp only [nU] at hlen hN0; rw [ite_eq_right hlen]; simp only [hN0, ↓reduceIte]
    · have hNpos : 0 < N := by
        by_contra h; apply hN0; exact UScalar.eq_of_val_eq (by rw [hnU]; change N = 0; omega)
      obtain ⟨acc, out1, hpref, hout1_len, hacc_lt, hacc_F, hout1⟩ :=
        batch_inv_prefixes_correct xs out hNpos (le_of_eq hlen_eq.symm) hxs
      by_cases hacc0 : acc.val = 0
      · have hinv0 := (try_inv_correct acc hacc_lt).1 hacc0
        have hex0 : ∃ k < N, (xs.val.getD k 0#u32).val = 0 := by
          rw [← prefProd_eq_zero_iff xs hxs, ← hacc_F, hacc0]; rfl
        refine ⟨false, out1, ?_, hout1_len, ?_, by simp⟩
        · unfold baby_bear.BabyBear.batch_inv_into
          dsimp only [nU] at hlen hN0
          rw [ite_eq_right hlen]
          simp only [hN0, ↓reduceIte, hpref, hinv0, bind_ok, uncurry_pair]
        · constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨_, hnz⟩; obtain ⟨k, hk, h0⟩ := hex0; exact absurd h0 (hnz k hk)
      · obtain ⟨v, hinv, Bv, Fv⟩ := (try_inv_correct acc hacc_lt).2 hacc0
        have hnz : ∀ k < N, (xs.val.getD k 0#u32).val ≠ 0 := by
          intro k hk h0
          have h0' : prefProd xs N = 0 := (prefProd_eq_zero_iff xs hxs).mpr ⟨k, hk, h0⟩
          rw [← hacc_F] at h0'
          have : (v.val : F) * 0 = 1 := by rw [← h0']; exact Fv
          simp at this
        have hinv_prod : (v.val : F) * prefProd xs N = 1 := by rwa [hacc_F] at Fv
        -- Helper for one backward update at index j' = j - 1
        have bstep : ∀ (o : Slice baby_bear.BabyBear) (ia : U64) (j : Usize),
            o.val.length = N → 1 < j.val → j.val ≤ N → ia.val < p →
            (ia.val : F) = (v.val : F) * suffProd xs j.val N →
            (∀ k < j.val, (o.val.getD k 0#u32).val < p ∧ ((o.val.getD k 0#u32).val : F) = prefProd xs k) →
            (∀ k, j.val ≤ k → k < N → (o.val.getD k 0#u32).val < p ∧
              ((o.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) →
            ∃ (o' : Slice baby_bear.BabyBear) (ia' : U64) (r : U64),
              Slice.index_usize xs (Usize.wrapping_sub j 1#usize) = .ok (xs.val.getD (j.val - 1) 0#u32) ∧
              Slice.index_usize o (Usize.wrapping_sub j 1#usize) = .ok (o.val.getD (j.val - 1) 0#u32) ∧
              (core.num.U64.wrapping_mul (UScalar.cast .U64 (o.val.getD (j.val - 1) 0#u32)) ia % pU : Result U64) = .ok r ∧
              Slice.update o (Usize.wrapping_sub j 1#usize) (UScalar.cast .U32 r) = .ok o' ∧
              (core.num.U64.wrapping_mul ia (UScalar.cast .U64 (xs.val.getD (j.val - 1) 0#u32)) % pU : Result U64) = .ok ia' ∧
              o'.val.length = N ∧ ia'.val < p ∧
              (ia'.val : F) = (v.val : F) * suffProd xs (j.val - 1) N ∧
              (∀ k < j.val - 1, (o'.val.getD k 0#u32).val < p ∧ ((o'.val.getD k 0#u32).val : F) = prefProd xs k) ∧
              (∀ k, j.val - 1 ≤ k → k < N → (o'.val.getD k 0#u32).val < p ∧
                ((o'.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          intro o ia j hol hj1 hjN hia_lt hia_F hlo hhi
          have ej : (Usize.wrapping_sub j 1#usize).val = j.val - 1 := usize_sub_eq j 1#usize (by change 1 ≤ j.val; omega)
          have hxi := inv_slice_idx xs (Usize.wrapping_sub j 1#usize) (by rw [ej]; omega)
          have hoi := inv_slice_idx o (Usize.wrapping_sub j 1#usize) (by rw [ej, hol]; omega)
          rw [ej] at hxi hoi
          obtain ⟨r, hr, Br, Fr⟩ := mul_mod_step (UScalar.cast .U64 (o.val.getD (j.val - 1) 0#u32)) ia
            (by rw [cast64]; exact (hlo _ (by omega)).1) hia_lt
          obtain ⟨o', hu, ho'l, ho'g⟩ := inv_slice_upd o (Usize.wrapping_sub j 1#usize) (UScalar.cast .U32 r) (by rw [ej, hol]; omega)
          obtain ⟨ia', hia', Bia', Fia'⟩ := mul_mod_step ia (UScalar.cast .U64 (xs.val.getD (j.val - 1) 0#u32))
            hia_lt (by rw [cast64]; exact hxs _ (by omega))
          refine ⟨o', ia', r, hxi, hoi, hr, hu, hia', by omega, Bia', ?_, ?_, ?_⟩
          · rw [Fia', hia_F, cast64]
            have hc := suff_cons xs (j := j.val - 1) (n := N) (by omega)
            rw [show j.val - 1 + 1 = j.val by omega] at hc
            rw [mul_assoc, mul_comm (suffProd xs j.val N), hc]
          · intro k hk; rw [ho'g k, ej, ite_eq_right (by omega)]; exact hlo k (by omega)
          · intro k hk1 hk2; rw [ho'g k, ej]
            by_cases hkeq : k = j.val - 1
            · subst hkeq; rw [if_pos rfl, cast32 (lt_trans Br (by decide))]
              refine ⟨Br, ?_⟩
              rw [Fr, cast64, (hlo _ (by omega)).2, hia_F]
              have hc := suff_cons xs (j := j.val - 1) (n := N) (by omega)
              rw [show j.val - 1 + 1 = j.val by omega] at hc
              have hpms := pref_mul_suff xs (j := j.val - 1) (n := N) (by omega)
              calc prefProd xs (j.val - 1) * ((v.val : F) * suffProd xs j.val N) * ((xs.val.getD (j.val - 1) 0#u32).val : F)
                  = (v.val : F) * (prefProd xs (j.val - 1) * (((xs.val.getD (j.val - 1) 0#u32).val : F) * suffProd xs j.val N)) := by ring
                _ = (v.val : F) * (prefProd xs (j.val - 1) * suffProd xs (j.val - 1) N) := by rw [hc]
                _ = (v.val : F) * prefProd xs N := by rw [hpms]
                _ = 1 := hinv_prod
            · rw [ite_eq_right hkeq]; exact hhi k (by omega) hk2
        -- Loop 0: 4-wide backward pass
        set ia0 : U64 := UScalar.cast .U64 v
        have hia0_lt : ia0.val < p := by rw [cast64]; exact Bv
        have hia0_F : (ia0.val : F) = (v.val : F) * suffProd xs N N := by
          rw [cast64]; unfold suffProd; simp
        obtain ⟨⟨out2, ia1, j1⟩, hloop0, hj1_ge, hj1_le, hout2_len, hia1_lt, hia1_F, hout2_lo, hout2_hi⟩ :
            ∃ y : Slice baby_bear.BabyBear × U64 × Usize,
              baby_bear.BabyBear.batch_inv_into_loop0 xs out1 nU ia0 nU = .ok y ∧
              1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = N ∧
              y.2.1.val < p ∧ (y.2.1.val : F) = (v.val : F) * suffProd xs y.2.2.val N ∧
              (∀ k < y.2.2.val, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k) ∧
              (∀ k, y.2.2.val ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold baby_bear.BabyBear.batch_inv_into_loop0
          refine loop_spec (fun (x : Slice baby_bear.BabyBear × U64 × Usize) => baby_bear.BabyBear.batch_inv_into_loop0.body xs nU x.1 x.2.1 x.2.2)
            (fun rem x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ N ∧ rem = (x.2.2.val - 1) / 4 ∧ x.1.val.length = N ∧
              x.2.1.val < p ∧ (x.2.1.val : F) = (v.val : F) * suffProd xs x.2.2.val N ∧
              (∀ k < x.2.2.val, (x.1.val.getD k 0#u32).val < p ∧ ((x.1.val.getD k 0#u32).val : F) = prefProd xs k) ∧
              (∀ k, x.2.2.val ≤ k → k < N → (x.1.val.getD k 0#u32).val < p ∧
                ((x.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1))
            (fun y => 1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = N ∧
              y.2.1.val < p ∧ (y.2.1.val : F) = (v.val : F) * suffProd xs y.2.2.val N ∧
              (∀ k < y.2.2.val, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k) ∧
              (∀ k, y.2.2.val ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1))
            ?_ ?_ ((N - 1) / 4) (out1, ia0, nU)
            ⟨by dsimp only; rw [hnU]; omega, by dsimp only; rw [hnU], by dsimp only; rw [hnU],
              by dsimp only; omega, hia0_lt, by dsimp only; rw [hnU]; exact hia0_F,
              by dsimp only; rw [hnU]; exact hout1, fun k hk1 hk2 => by dsimp only at hk1; rw [hnU] at hk1; omega⟩
          · rintro rem ⟨o, ia, j⟩ ⟨hj_ge, hj_le, hrem, hol, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hol hia_lt hia_F hlo hhi ⊢
            have hj5 : j ≥ 5#usize := by change 5 ≤ j.val; omega
            have hjn : j ≤ nU := by change j.val ≤ nU.val; omega
            have es1 : (Usize.wrapping_sub j 1#usize).val = j.val - 1 := usize_sub_eq j 1#usize (by change 1 ≤ j.val; omega)
            have es2 : (Usize.wrapping_sub j 2#usize).val = j.val - 2 := usize_sub_eq j 2#usize (by change 2 ≤ j.val; omega)
            have es3 : (Usize.wrapping_sub j 3#usize).val = j.val - 3 := usize_sub_eq j 3#usize (by change 3 ≤ j.val; omega)
            have es4 : (Usize.wrapping_sub j 4#usize).val = j.val - 4 := usize_sub_eq j 4#usize (by change 4 ≤ j.val; omega)
            set jm1 := Usize.wrapping_sub j 1#usize
            set jm2 := Usize.wrapping_sub j 2#usize
            set jm3 := Usize.wrapping_sub j 3#usize
            have ej2 : Usize.wrapping_sub jm1 1#usize = jm2 := UScalar.eq_of_val_eq (by
              rw [usize_sub_eq jm1 1#usize (by change 1 ≤ jm1.val; rw [es1]; omega), es1, es2]; change j.val - 1 - 1 = j.val - 2; omega)
            have ej3 : Usize.wrapping_sub jm2 1#usize = jm3 := UScalar.eq_of_val_eq (by
              rw [usize_sub_eq jm2 1#usize (by change 1 ≤ jm2.val; rw [es2]; omega), es2, es3]; change j.val - 2 - 1 = j.val - 3; omega)
            have ej4 : Usize.wrapping_sub jm3 1#usize = Usize.wrapping_sub j 4#usize := UScalar.eq_of_val_eq (by
              rw [usize_sub_eq jm3 1#usize (by change 1 ≤ jm3.val; rw [es3]; omega), es3, es4]; change j.val - 3 - 1 = j.val - 4; omega)
            obtain ⟨o1, ia1, r0, hx0, ho0, hr0, hu0, hia1, hl1, Bi1, Fi1, hlo1, hhi1⟩ :=
              bstep o ia j hol (by omega) hj_le hia_lt hia_F hlo hhi
            obtain ⟨o2, ia2, r1, hx1, ho1, hr1, hu1, hia2, hl2, Bi2, Fi2, hlo2, hhi2⟩ :=
              bstep o1 ia1 jm1 hl1 (by rw [es1]; omega) (by rw [es1]; omega) Bi1 (by rw [es1]; exact Fi1)
                (by rw [es1]; exact hlo1) (by rw [es1]; exact hhi1)
            rw [es1, show j.val - 1 - 1 = j.val - 2 by omega] at hx1 ho1 hr1 hia2 Fi2 hlo2 hhi2
            obtain ⟨o3, ia3, r2, hx2, ho2, hr2, hu2, hia3, hl3, Bi3, Fi3, hlo3, hhi3⟩ :=
              bstep o2 ia2 jm2 hl2 (by rw [es2]; omega) (by rw [es2]; omega) Bi2 (by rw [es2]; exact Fi2)
                (by rw [es2]; exact hlo2) (by rw [es2]; exact hhi2)
            rw [es2, show j.val - 2 - 1 = j.val - 3 by omega] at hx2 ho2 hr2 hia3 Fi3 hlo3 hhi3
            obtain ⟨o4, ia4, r3, hx3, ho3, hr3, hu3, hia4, hl4, Bi4, Fi4, hlo4, hhi4⟩ :=
              bstep o3 ia3 jm3 hl3 (by rw [es3]; omega) (by rw [es3]; omega) Bi3 (by rw [es3]; exact Fi3)
                (by rw [es3]; exact hlo3) (by rw [es3]; exact hhi3)
            rw [es3, show j.val - 3 - 1 = j.val - 4 by omega] at hx3 ho3 hr3 hia4 Fi4 hlo4 hhi4
            rw [ej2] at hx1 ho1 hu1; rw [ej3] at hx2 ho2 hu2; rw [ej4] at hx3 ho3 hu3
            dsimp only [jm1, jm2, jm3] at hx1 ho1 hu1 hx2 ho2 hu2 hx3 ho3 hu3
            unfold baby_bear.BabyBear.batch_inv_into_loop0.body
            simp only [hj5, hjn, ↓reduceIte, p64_ok, lift, bind_ok,
              hx0, ho0, hr0, hu0, hia1, hx1, ho1, hr1, hu1, hia2, hx2, ho2, hr2, hu2, hia3, hx3, ho3, hr3, hu3, hia4]
            refine ⟨(o4, ia4, Usize.wrapping_sub j 4#usize), rfl, by dsimp only; rw [es4]; omega, by dsimp only; rw [es4]; omega,
              by dsimp only; rw [es4]; omega, hl4, Bi4, by dsimp only; rw [es4]; exact Fi4,
              by dsimp only; rw [es4]; exact hlo4, by dsimp only; rw [es4]; exact hhi4⟩
          · rintro ⟨o, ia, j⟩ ⟨hj_ge, hj_le, hrem, hol, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hol hia_lt hia_F hlo hhi ⊢
            have hlt5 : ¬ j ≥ 5#usize := by change ¬ 5 ≤ j.val; omega
            unfold baby_bear.BabyBear.batch_inv_into_loop0.body
            simp only [hlt5, ↓reduceIte]
            exact ⟨(o, ia, j), rfl, hj_ge, hj_le, hol, hia_lt, hia_F, hlo, hhi⟩
        dsimp only at hj1_ge hj1_le hout2_len hia1_lt hia1_F hout2_lo hout2_hi
        -- Loop 1: scalar backward tail
        obtain ⟨⟨out3, ia2⟩, hloop1, hout3_len, hia2_lt, hia2_F, hout3_hi⟩ :
            ∃ y : Slice baby_bear.BabyBear × U64,
              baby_bear.BabyBear.batch_inv_into_loop1 xs out2 nU ia1 j1 = .ok y ∧
              y.1.val.length = N ∧ y.2.val < p ∧ (y.2.val : F) = (v.val : F) * suffProd xs 1 N ∧
              (∀ k, 1 ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold baby_bear.BabyBear.batch_inv_into_loop1
          refine loop_spec (fun (x : Slice baby_bear.BabyBear × U64 × Usize) => baby_bear.BabyBear.batch_inv_into_loop1.body xs nU x.1 x.2.1 x.2.2)
            (fun rem x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ N ∧ rem = x.2.2.val - 1 ∧ x.1.val.length = N ∧
              x.2.1.val < p ∧ (x.2.1.val : F) = (v.val : F) * suffProd xs x.2.2.val N ∧
              (∀ k < x.2.2.val, (x.1.val.getD k 0#u32).val < p ∧ ((x.1.val.getD k 0#u32).val : F) = prefProd xs k) ∧
              (∀ k, x.2.2.val ≤ k → k < N → (x.1.val.getD k 0#u32).val < p ∧
                ((x.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1))
            (fun y => y.1.val.length = N ∧ y.2.val < p ∧ (y.2.val : F) = (v.val : F) * suffProd xs 1 N ∧
              (∀ k, 1 ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1))
            ?_ ?_ (j1.val - 1) (out2, ia1, j1)
            ⟨hj1_ge, hj1_le, rfl, hout2_len, hia1_lt, hia1_F, hout2_lo, hout2_hi⟩
          · rintro rem ⟨o, ia, j⟩ ⟨hj_ge, hj_le, hrem, hol, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hol hia_lt hia_F hlo hhi ⊢
            have hj1 : j > 1#usize := by change 1 < j.val; omega
            have hjn : j ≤ nU := by change j.val ≤ nU.val; omega
            have es1 : (Usize.wrapping_sub j 1#usize).val = j.val - 1 := usize_sub_eq j 1#usize (by change 1 ≤ j.val; omega)
            obtain ⟨o', ia', r, hx, ho, hr, hu, hia', hl', Bi', Fi', hlo', hhi'⟩ :=
              bstep o ia j hol (by omega) hj_le hia_lt hia_F hlo hhi
            unfold baby_bear.BabyBear.batch_inv_into_loop1.body
            simp only [hj1, hjn, ↓reduceIte, p64_ok, lift, bind_ok, hx, ho, hr, hu, hia']
            exact ⟨(o', ia', Usize.wrapping_sub j 1#usize), rfl, by dsimp only; rw [es1]; omega, by dsimp only; rw [es1]; omega,
              by dsimp only; rw [es1]; omega, hl', Bi', by dsimp only; rw [es1]; exact Fi', by dsimp only; rw [es1]; exact hlo', by dsimp only; rw [es1]; exact hhi'⟩
          · rintro ⟨o, ia, j⟩ ⟨hj_ge, hj_le, hrem, hol, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hol hia_lt hia_F hlo hhi ⊢
            have hng : ¬ j > 1#usize := by change ¬ 1 < j.val; omega
            have hj_eq : j.val = 1 := by omega
            unfold baby_bear.BabyBear.batch_inv_into_loop1.body
            simp only [hng, ↓reduceIte]
            exact ⟨(o, ia), rfl, hol, hia_lt, by rwa [hj_eq] at hia_F, by rwa [hj_eq] at hhi⟩
        dsimp only at hout3_len hia2_lt hia2_F hout3_hi
        obtain ⟨out4, hu0, hout4_len, hout4_get⟩ := inv_slice_upd out3 0#usize (UScalar.cast .U32 ia2) (by change 0 < _; omega)
        refine ⟨true, out4, ?_, by omega, ⟨fun _ => ⟨hlen_eq, hnz⟩, fun _ => rfl⟩, ?_⟩
        · unfold baby_bear.BabyBear.batch_inv_into
          dsimp only [nU, ia0] at hlen hN0 hloop0 hloop1
          rw [ite_eq_right hlen]
          simp only [hN0, ↓reduceIte, hpref, hinv, lift, bind_ok, uncurry_pair, hloop0, hloop1, hu0]
        · intro _ k hk; rw [hout4_get k]
          by_cases hk0 : k = 0
          · subst hk0; simp only [show (0#usize).val = 0 from rfl, ↓reduceIte]
            rw [cast32 (lt_trans hia2_lt (by decide))]
            refine ⟨hia2_lt, ?_⟩
            rw [hia2_F]
            have hc := suff_cons xs (j := 0) (n := N) hNpos
            have hs0 : suffProd xs 0 N = prefProd xs N := by
              have h := pref_mul_suff xs (j := 0) (n := N) (Nat.zero_le N)
              unfold prefProd at h; simp only [Finset.range_zero, Finset.prod_empty, one_mul] at h; exact h
            calc (v.val : F) * suffProd xs 1 N * ((xs.val.getD 0 0#u32).val : F)
                = (v.val : F) * (((xs.val.getD 0 0#u32).val : F) * suffProd xs 1 N) := by ring
              _ = (v.val : F) * suffProd xs 0 N := by rw [hc]
              _ = (v.val : F) * prefProd xs N := by rw [hs0]
              _ = 1 := hinv_prod
          · rw [ite_eq_right (by change k ≠ 0; exact hk0)]; exact hout3_hi k (by omega) hk

/-- `batch_inv`: returns `false` (leaving `xs` unchanged) iff `scratch.len < xs.len` or some
element is zero; otherwise `true` with every `xs'[k]` canonical and `xs'[k] * xs[k] = 1` in `ZMod p`. -/
private theorem batch_inv_core (xs scratch : Slice baby_bear.BabyBear)
    (hxs : ∀ j < xs.val.length, (xs.val.getD j 0#u32).val < p) :
    ∃ (ok_b : Bool) (xs' scratch' : Slice baby_bear.BabyBear),
      baby_bear.BabyBear.batch_inv xs scratch = .ok (ok_b, xs', scratch') ∧
      xs'.val.length = xs.val.length ∧
      (ok_b = true ↔ xs.val.length ≤ scratch.val.length ∧ ∀ k < xs.val.length, (xs.val.getD k 0#u32).val ≠ 0) ∧
      (ok_b = false → xs' = xs) ∧
      (ok_b = true → ∀ k < xs.val.length, (xs'.val.getD k 0#u32).val < p ∧
        ((xs'.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
  let N := xs.val.length
  set nU := Slice.len xs
  have hnU : nU.val = N := by rw [Slice.len_val, Slice.length]
  by_cases hlen : Slice.len scratch < nU
  · have hlt : scratch.val.length < N := by
      change (Slice.len scratch).val < nU.val at hlen; rwa [Slice.len_val, Slice.length, hnU] at hlen
    refine ⟨false, xs, scratch, ?_, rfl, by constructor <;> intro h <;> [exact absurd h (by decide); omega], fun _ => rfl, by simp⟩
    unfold baby_bear.BabyBear.batch_inv; dsimp only [nU] at hlen; simp only [hlen, ↓reduceIte]
  · have hlen_ge : N ≤ scratch.val.length := by
      have h : ¬ (Slice.len scratch).val < nU.val := hlen
      rw [Slice.len_val, Slice.length, hnU] at h; omega
    by_cases hN0 : nU = 0#usize
    · have hN0' : N = 0 := by rw [← hnU, hN0]; rfl
      refine ⟨true, xs, scratch, ?_, rfl, ⟨fun _ => ⟨hlen_ge, fun k hk => by omega⟩, fun _ => rfl⟩, by simp, fun _ k hk => by omega⟩
      unfold baby_bear.BabyBear.batch_inv; dsimp only [nU] at hlen hN0; rw [ite_eq_right hlen]; simp only [hN0, ↓reduceIte]
    · have hNpos : 0 < N := by
        by_contra h; apply hN0; exact UScalar.eq_of_val_eq (by rw [hnU]; change N = 0; omega)
      obtain ⟨acc, scr1, hpref, hscr1_len, hacc_lt, hacc_F, hscr1⟩ :=
        batch_inv_prefixes_correct xs scratch hNpos hlen_ge hxs
      by_cases hacc0 : acc.val = 0
      · have hinv0 := (try_inv_correct acc hacc_lt).1 hacc0
        have hex0 : ∃ k < N, (xs.val.getD k 0#u32).val = 0 := by
          rw [← prefProd_eq_zero_iff xs hxs, ← hacc_F, hacc0]; rfl
        refine ⟨false, xs, scr1, ?_, rfl, ?_, fun _ => rfl, by simp⟩
        · unfold baby_bear.BabyBear.batch_inv
          dsimp only [nU] at hlen hN0
          simp only [hlen, ↓reduceIte, hN0, hpref, hinv0, bind_ok, uncurry_pair]
        · constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨_, hnz⟩; obtain ⟨k, hk, h0⟩ := hex0; exact absurd h0 (hnz k hk)
      · obtain ⟨v, hinv, Bv, Fv⟩ := (try_inv_correct acc hacc_lt).2 hacc0
        have hnz : ∀ k < N, (xs.val.getD k 0#u32).val ≠ 0 := by
          intro k hk h0
          have h0' : prefProd xs N = 0 := (prefProd_eq_zero_iff xs hxs).mpr ⟨k, hk, h0⟩
          rw [← hacc_F] at h0'
          have : (v.val : F) * 0 = 1 := by rw [← h0']; exact Fv
          simp at this
        have hinv_prod : (v.val : F) * prefProd xs N = 1 := by rwa [hacc_F] at Fv
        -- Helper for one in-place backward step at j - 1
        have bstep : ∀ (x : Slice baby_bear.BabyBear) (ia : U64) (j : Usize),
            x.val.length = N → 1 < j.val → j.val ≤ N → ia.val < p →
            (ia.val : F) = (v.val : F) * suffProd xs j.val N →
            (∀ k < j.val, x.val.getD k 0#u32 = xs.val.getD k 0#u32) →
            (∀ k, j.val ≤ k → k < N → (x.val.getD k 0#u32).val < p ∧
              ((x.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) →
            ∃ (x' : Slice baby_bear.BabyBear) (ia' : U64) (r : U64),
              Slice.index_usize x (Usize.wrapping_sub j 1#usize) = .ok (xs.val.getD (j.val - 1) 0#u32) ∧
              Slice.index_usize scr1 (Usize.wrapping_sub j 1#usize) = .ok (scr1.val.getD (j.val - 1) 0#u32) ∧
              (core.num.U64.wrapping_mul (UScalar.cast .U64 (scr1.val.getD (j.val - 1) 0#u32)) ia % pU : Result U64) = .ok r ∧
              Slice.update x (Usize.wrapping_sub j 1#usize) (UScalar.cast .U32 r) = .ok x' ∧
              (core.num.U64.wrapping_mul ia (UScalar.cast .U64 (xs.val.getD (j.val - 1) 0#u32)) % pU : Result U64) = .ok ia' ∧
              x'.val.length = N ∧ ia'.val < p ∧
              (ia'.val : F) = (v.val : F) * suffProd xs (j.val - 1) N ∧
              (∀ k < j.val - 1, x'.val.getD k 0#u32 = xs.val.getD k 0#u32) ∧
              (∀ k, j.val - 1 ≤ k → k < N → (x'.val.getD k 0#u32).val < p ∧
                ((x'.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          intro x ia j hxl hj1 hjN hia_lt hia_F hlo hhi
          have ej : (Usize.wrapping_sub j 1#usize).val = j.val - 1 := usize_sub_eq j 1#usize (by change 1 ≤ j.val; omega)
          have hxi := inv_slice_idx x (Usize.wrapping_sub j 1#usize) (by rw [ej, hxl]; omega)
          have hpi := inv_slice_idx scr1 (Usize.wrapping_sub j 1#usize) (by rw [ej, hscr1_len]; omega)
          rw [ej, hlo _ (by omega)] at hxi; rw [ej] at hpi
          obtain ⟨r, hr, Br, Fr⟩ := mul_mod_step (UScalar.cast .U64 (scr1.val.getD (j.val - 1) 0#u32)) ia
            (by rw [cast64]; exact (hscr1 _ (by omega)).1) hia_lt
          obtain ⟨x', hu, hx'l, hx'g⟩ := inv_slice_upd x (Usize.wrapping_sub j 1#usize) (UScalar.cast .U32 r) (by rw [ej, hxl]; omega)
          obtain ⟨ia', hia', Bia', Fia'⟩ := mul_mod_step ia (UScalar.cast .U64 (xs.val.getD (j.val - 1) 0#u32))
            hia_lt (by rw [cast64]; exact hxs _ (by omega))
          refine ⟨x', ia', r, hxi, hpi, hr, hu, hia', by omega, Bia', ?_, ?_, ?_⟩
          · rw [Fia', hia_F, cast64]
            have hc := suff_cons xs (j := j.val - 1) (n := N) (by omega)
            rw [show j.val - 1 + 1 = j.val by omega] at hc
            rw [mul_assoc, mul_comm (suffProd xs j.val N), hc]
          · intro k hk; rw [hx'g k, ej, ite_eq_right (by omega)]; exact hlo k (by omega)
          · intro k hk1 hk2; rw [hx'g k, ej]
            by_cases hkeq : k = j.val - 1
            · subst hkeq; rw [if_pos rfl, cast32 (lt_trans Br (by decide))]
              refine ⟨Br, ?_⟩
              rw [Fr, cast64, (hscr1 _ (by omega)).2, hia_F]
              have hc := suff_cons xs (j := j.val - 1) (n := N) (by omega)
              rw [show j.val - 1 + 1 = j.val by omega] at hc
              have hpms := pref_mul_suff xs (j := j.val - 1) (n := N) (by omega)
              calc prefProd xs (j.val - 1) * ((v.val : F) * suffProd xs j.val N) * ((xs.val.getD (j.val - 1) 0#u32).val : F)
                  = (v.val : F) * (prefProd xs (j.val - 1) * (((xs.val.getD (j.val - 1) 0#u32).val : F) * suffProd xs j.val N)) := by ring
                _ = (v.val : F) * (prefProd xs (j.val - 1) * suffProd xs (j.val - 1) N) := by rw [hc]
                _ = (v.val : F) * prefProd xs N := by rw [hpms]
                _ = 1 := hinv_prod
            · rw [ite_eq_right hkeq]; exact hhi k (by omega) hk2
        -- Loop 0: 4-wide in-place backward pass
        set ia0 : U64 := UScalar.cast .U64 v
        have hia0_lt : ia0.val < p := by rw [cast64]; exact Bv
        have hia0_F : (ia0.val : F) = (v.val : F) * suffProd xs N N := by
          rw [cast64]; unfold suffProd; simp
        obtain ⟨⟨xs1, ia1, j1⟩, hloop0, hj1_ge, hj1_le, hxs1_len, hia1_lt, hia1_F, hxs1_lo, hxs1_hi⟩ :
            ∃ y : Slice baby_bear.BabyBear × U64 × Usize,
              baby_bear.batch_inv_finish_in_place_loop0 xs scr1 nU ia0 nU = .ok y ∧
              1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = N ∧
              y.2.1.val < p ∧ (y.2.1.val : F) = (v.val : F) * suffProd xs y.2.2.val N ∧
              (∀ k < y.2.2.val, y.1.val.getD k 0#u32 = xs.val.getD k 0#u32) ∧
              (∀ k, y.2.2.val ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold baby_bear.batch_inv_finish_in_place_loop0
          refine loop_spec (fun (x : Slice baby_bear.BabyBear × U64 × Usize) => baby_bear.batch_inv_finish_in_place_loop0.body scr1 nU x.1 x.2.1 x.2.2)
            (fun rem x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ N ∧ rem = (x.2.2.val - 1) / 4 ∧ x.1.val.length = N ∧
              x.2.1.val < p ∧ (x.2.1.val : F) = (v.val : F) * suffProd xs x.2.2.val N ∧
              (∀ k < x.2.2.val, x.1.val.getD k 0#u32 = xs.val.getD k 0#u32) ∧
              (∀ k, x.2.2.val ≤ k → k < N → (x.1.val.getD k 0#u32).val < p ∧
                ((x.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1))
            (fun y => 1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = N ∧
              y.2.1.val < p ∧ (y.2.1.val : F) = (v.val : F) * suffProd xs y.2.2.val N ∧
              (∀ k < y.2.2.val, y.1.val.getD k 0#u32 = xs.val.getD k 0#u32) ∧
              (∀ k, y.2.2.val ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1))
            ?_ ?_ ((N - 1) / 4) (xs, ia0, nU)
            ⟨by dsimp only; rw [hnU]; omega, by dsimp only; rw [hnU], by dsimp only; rw [hnU],
              rfl, hia0_lt, by dsimp only; rw [hnU]; exact hia0_F,
              fun _ _ => rfl, fun k hk1 hk2 => by dsimp only at hk1; rw [hnU] at hk1; omega⟩
          · rintro rem ⟨x, ia, j⟩ ⟨hj_ge, hj_le, hrem, hxl, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hxl hia_lt hia_F hlo hhi ⊢
            have hj5 : j ≥ 5#usize := by change 5 ≤ j.val; omega
            have hjn : j ≤ nU := by change j.val ≤ nU.val; omega
            have es1 : (Usize.wrapping_sub j 1#usize).val = j.val - 1 := usize_sub_eq j 1#usize (by change 1 ≤ j.val; omega)
            have es2 : (Usize.wrapping_sub j 2#usize).val = j.val - 2 := usize_sub_eq j 2#usize (by change 2 ≤ j.val; omega)
            have es3 : (Usize.wrapping_sub j 3#usize).val = j.val - 3 := usize_sub_eq j 3#usize (by change 3 ≤ j.val; omega)
            have es4 : (Usize.wrapping_sub j 4#usize).val = j.val - 4 := usize_sub_eq j 4#usize (by change 4 ≤ j.val; omega)
            set jm1 := Usize.wrapping_sub j 1#usize
            set jm2 := Usize.wrapping_sub j 2#usize
            set jm3 := Usize.wrapping_sub j 3#usize
            have ej2 : Usize.wrapping_sub jm1 1#usize = jm2 := UScalar.eq_of_val_eq (by
              rw [usize_sub_eq jm1 1#usize (by change 1 ≤ jm1.val; rw [es1]; omega), es1, es2]; change j.val - 1 - 1 = j.val - 2; omega)
            have ej3 : Usize.wrapping_sub jm2 1#usize = jm3 := UScalar.eq_of_val_eq (by
              rw [usize_sub_eq jm2 1#usize (by change 1 ≤ jm2.val; rw [es2]; omega), es2, es3]; change j.val - 2 - 1 = j.val - 3; omega)
            have ej4 : Usize.wrapping_sub jm3 1#usize = Usize.wrapping_sub j 4#usize := UScalar.eq_of_val_eq (by
              rw [usize_sub_eq jm3 1#usize (by change 1 ≤ jm3.val; rw [es3]; omega), es3, es4]; change j.val - 3 - 1 = j.val - 4; omega)
            obtain ⟨x1, ia1, r0, hx0, hp0, hr0, hu0, hia1, hl1, Bi1, Fi1, hlo1, hhi1⟩ :=
              bstep x ia j hxl (by omega) hj_le hia_lt hia_F hlo hhi
            obtain ⟨x2, ia2, r1, hx1, hp1, hr1, hu1, hia2, hl2, Bi2, Fi2, hlo2, hhi2⟩ :=
              bstep x1 ia1 jm1 hl1 (by rw [es1]; omega) (by rw [es1]; omega) Bi1 (by rw [es1]; exact Fi1)
                (by rw [es1]; exact hlo1) (by rw [es1]; exact hhi1)
            rw [es1, show j.val - 1 - 1 = j.val - 2 by omega] at hx1 hp1 hr1 hia2 Fi2 hlo2 hhi2
            obtain ⟨x3, ia3, r2, hx2, hp2, hr2, hu2, hia3, hl3, Bi3, Fi3, hlo3, hhi3⟩ :=
              bstep x2 ia2 jm2 hl2 (by rw [es2]; omega) (by rw [es2]; omega) Bi2 (by rw [es2]; exact Fi2)
                (by rw [es2]; exact hlo2) (by rw [es2]; exact hhi2)
            rw [es2, show j.val - 2 - 1 = j.val - 3 by omega] at hx2 hp2 hr2 hia3 Fi3 hlo3 hhi3
            obtain ⟨x4, ia4, r3, hx3, hp3, hr3, hu3, hia4, hl4, Bi4, Fi4, hlo4, hhi4⟩ :=
              bstep x3 ia3 jm3 hl3 (by rw [es3]; omega) (by rw [es3]; omega) Bi3 (by rw [es3]; exact Fi3)
                (by rw [es3]; exact hlo3) (by rw [es3]; exact hhi3)
            rw [es3, show j.val - 3 - 1 = j.val - 4 by omega] at hx3 hp3 hr3 hia4 Fi4 hlo4 hhi4
            rw [ej2] at hx1 hp1 hu1; rw [ej3] at hx2 hp2 hu2; rw [ej4] at hx3 hp3 hu3
            dsimp only [jm1, jm2, jm3] at hx1 hp1 hu1 hx2 hp2 hu2 hx3 hp3 hu3
            unfold baby_bear.batch_inv_finish_in_place_loop0.body
            simp only [hj5, hjn, ↓reduceIte, p64_ok, lift, bind_ok,
              hx0, hp0, hr0, hu0, hia1, hx1, hp1, hr1, hu1, hia2, hx2, hp2, hr2, hu2, hia3, hx3, hp3, hr3, hu3, hia4]
            refine ⟨(x4, ia4, Usize.wrapping_sub j 4#usize), rfl, by dsimp only; rw [es4]; omega, by dsimp only; rw [es4]; omega,
              by dsimp only; rw [es4]; omega, hl4, Bi4, by dsimp only; rw [es4]; exact Fi4,
              by dsimp only; rw [es4]; exact hlo4, by dsimp only; rw [es4]; exact hhi4⟩
          · rintro ⟨x, ia, j⟩ ⟨hj_ge, hj_le, hrem, hxl, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hxl hia_lt hia_F hlo hhi ⊢
            have hlt5 : ¬ j ≥ 5#usize := by change ¬ 5 ≤ j.val; omega
            unfold baby_bear.batch_inv_finish_in_place_loop0.body
            simp only [hlt5, ↓reduceIte]
            exact ⟨(x, ia, j), rfl, hj_ge, hj_le, hxl, hia_lt, hia_F, hlo, hhi⟩
        dsimp only at hj1_ge hj1_le hxs1_len hia1_lt hia1_F hxs1_lo hxs1_hi
        -- Loop 1: scalar in-place backward tail
        obtain ⟨⟨xs2, ia2⟩, hloop1, hxs2_len, hia2_lt, hia2_F, hxs2_hi⟩ :
            ∃ y : Slice baby_bear.BabyBear × U64,
              baby_bear.batch_inv_finish_in_place_loop1 xs1 scr1 nU ia1 j1 = .ok y ∧
              y.1.val.length = N ∧ y.2.val < p ∧ (y.2.val : F) = (v.val : F) * suffProd xs 1 N ∧
              (∀ k, 1 ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold baby_bear.batch_inv_finish_in_place_loop1
          refine loop_spec (fun (x : Slice baby_bear.BabyBear × U64 × Usize) => baby_bear.batch_inv_finish_in_place_loop1.body scr1 nU x.1 x.2.1 x.2.2)
            (fun rem x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ N ∧ rem = x.2.2.val - 1 ∧ x.1.val.length = N ∧
              x.2.1.val < p ∧ (x.2.1.val : F) = (v.val : F) * suffProd xs x.2.2.val N ∧
              (∀ k < x.2.2.val, x.1.val.getD k 0#u32 = xs.val.getD k 0#u32) ∧
              (∀ k, x.2.2.val ≤ k → k < N → (x.1.val.getD k 0#u32).val < p ∧
                ((x.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1))
            (fun y => y.1.val.length = N ∧ y.2.val < p ∧ (y.2.val : F) = (v.val : F) * suffProd xs 1 N ∧
              (∀ k, 1 ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1))
            ?_ ?_ (j1.val - 1) (xs1, ia1, j1)
            ⟨hj1_ge, hj1_le, rfl, hxs1_len, hia1_lt, hia1_F, hxs1_lo, hxs1_hi⟩
          · rintro rem ⟨x, ia, j⟩ ⟨hj_ge, hj_le, hrem, hxl, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hxl hia_lt hia_F hlo hhi ⊢
            have hj1 : j > 1#usize := by change 1 < j.val; omega
            have hjn : j ≤ nU := by change j.val ≤ nU.val; omega
            have es1 : (Usize.wrapping_sub j 1#usize).val = j.val - 1 := usize_sub_eq j 1#usize (by change 1 ≤ j.val; omega)
            obtain ⟨x', ia', r, hx, hp', hr, hu, hia', hl', Bi', Fi', hlo', hhi'⟩ :=
              bstep x ia j hxl (by omega) hj_le hia_lt hia_F hlo hhi
            unfold baby_bear.batch_inv_finish_in_place_loop1.body
            simp only [hj1, hjn, ↓reduceIte, p64_ok, lift, bind_ok, hx, hp', hr, hu, hia']
            exact ⟨(x', ia', Usize.wrapping_sub j 1#usize), rfl, by dsimp only; rw [es1]; omega, by dsimp only; rw [es1]; omega,
              by dsimp only; rw [es1]; omega, hl', Bi', by dsimp only; rw [es1]; exact Fi', by dsimp only; rw [es1]; exact hlo', by dsimp only; rw [es1]; exact hhi'⟩
          · rintro ⟨x, ia, j⟩ ⟨hj_ge, hj_le, hrem, hxl, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hxl hia_lt hia_F hlo hhi ⊢
            have hng : ¬ j > 1#usize := by change ¬ 1 < j.val; omega
            have hj_eq : j.val = 1 := by omega
            unfold baby_bear.batch_inv_finish_in_place_loop1.body
            simp only [hng, ↓reduceIte]
            exact ⟨(x, ia), rfl, hxl, hia_lt, by rwa [hj_eq] at hia_F, by rwa [hj_eq] at hhi⟩
        dsimp only at hxs2_len hia2_lt hia2_F hxs2_hi
        obtain ⟨xs3, hu0, hxs3_len, hxs3_get⟩ := inv_slice_upd xs2 0#usize (UScalar.cast .U32 ia2) (by change 0 < _; omega)
        have hfin : baby_bear.batch_inv_finish_in_place xs scr1 v = .ok xs3 := by
          unfold baby_bear.batch_inv_finish_in_place
          dsimp only [nU, ia0] at hloop0 hloop1
          simp only [lift, bind_ok, uncurry_pair, hloop0, hloop1, hu0]
        refine ⟨true, xs3, scr1, ?_, by omega, ⟨fun _ => ⟨hlen_ge, hnz⟩, fun _ => rfl⟩, by simp, ?_⟩
        · unfold baby_bear.BabyBear.batch_inv
          dsimp only [nU] at hlen hN0
          rw [ite_eq_right hlen]
          simp only [hN0, ↓reduceIte, hpref, hinv, hfin, bind_ok, uncurry_pair]
        · intro _ k hk; rw [hxs3_get k]
          by_cases hk0 : k = 0
          · subst hk0; simp only [show (0#usize).val = 0 from rfl, ↓reduceIte]
            rw [cast32 (lt_trans hia2_lt (by decide))]
            refine ⟨hia2_lt, ?_⟩
            rw [hia2_F]
            have hc := suff_cons xs (j := 0) (n := N) hNpos
            have hs0 : suffProd xs 0 N = prefProd xs N := by
              have h := pref_mul_suff xs (j := 0) (n := N) (Nat.zero_le N)
              unfold prefProd at h; simp only [Finset.range_zero, Finset.prod_empty, one_mul] at h; exact h
            calc (v.val : F) * suffProd xs 1 N * ((xs.val.getD 0 0#u32).val : F)
                = (v.val : F) * (((xs.val.getD 0 0#u32).val : F) * suffProd xs 1 N) := by ring
              _ = (v.val : F) * suffProd xs 0 N := by rw [hc]
              _ = (v.val : F) * prefProd xs N := by rw [hs0]
              _ = 1 := hinv_prod
          · rw [ite_eq_right (by change k ≠ 0; exact hk0)]; exact hxs2_hi k (by omega) hk

/-- **`BabyBear::batch_inv`**: returns `true` iff `scratch.len ≥ vals.len` and every entry of `vals`
is nonzero; on `false` `vals` is unchanged; on `true` every output entry is canonical and is the
multiplicative inverse of the corresponding input entry in `F`. -/
theorem batch_inv_correct (vals scratch : Slice baby_bear.BabyBear)
    (hv : ∀ i < vals.val.length, (vals.val.getD i default).val < p) :
    ∃ (okb : Bool) (vals' scratch' : Slice baby_bear.BabyBear),
      baby_bear.BabyBear.batch_inv vals scratch = .ok (okb, vals', scratch') ∧
      (okb = true ↔ vals.val.length = 0 ∨
        (vals.val.length ≤ scratch.val.length ∧ ∀ i < vals.val.length, (vals.val.getD i default).val ≠ 0)) ∧
      (okb = false → vals' = vals) ∧
      (okb = true → vals'.val.length = vals.val.length ∧
        ∀ i < vals.val.length,
          (vals'.val.getD i default).val < p ∧
          ((vals'.val.getD i default).val : F) * ((vals.val.getD i default).val : F) = 1) := by
  obtain ⟨okb, vals', scratch', hrun, hlen, hiff, hfalse, htrue⟩ := batch_inv_core vals scratch hv
  refine ⟨okb, vals', scratch', hrun, ?_, hfalse, fun h => ⟨hlen, htrue h⟩⟩
  rw [hiff]
  constructor
  · intro h; exact Or.inr h
  · rintro (h0 | h)
    · exact ⟨by omega, fun i hi => by omega⟩
    · exact h

/-- **`BabyBear::batch_inv_into`**: writes inverses of `xs` into `out`, returning `true` iff
`out.len == xs.len` and every entry of `xs` is nonzero. -/
theorem batch_inv_into_correct (xs out : Slice baby_bear.BabyBear)
    (hv : ∀ i < xs.val.length, (xs.val.getD i default).val < p) :
    ∃ (okb : Bool) (out' : Slice baby_bear.BabyBear),
      baby_bear.BabyBear.batch_inv_into xs out = .ok (okb, out') ∧
      out'.val.length = out.val.length ∧
      (okb = true ↔ out.val.length = xs.val.length ∧ ∀ i < xs.val.length, (xs.val.getD i default).val ≠ 0) ∧
      (okb = true → ∀ i < xs.val.length,
        (out'.val.getD i default).val < p ∧
        ((out'.val.getD i default).val : F) * ((xs.val.getD i default).val : F) = 1) :=
  batch_inv_into_core xs out hv

/-- Mathematical polynomial evaluation `∑_{j < n} coeffs[j] * x^j` in `F`. -/
def polyEval (coeffs : Slice baby_bear.BabyBear) (x : F) : F :=
  ∑ j ∈ Finset.range coeffs.val.length, ((coeffs.val.getD j default).val : F) * x ^ j

/-- **`BabyBear::eval_poly`**: evaluates `∑_{j < n} coeffs[j] * x^j` in `F` via 4-step Horner
accumulation, returning a canonical element without panicking or overflowing. -/
theorem eval_poly_correct (coeffs : Slice baby_bear.BabyBear) (x : baby_bear.BabyBear)
    (hc : ∀ i < coeffs.val.length, (coeffs.val.getD i default).val < p) (hx : x.val < p) :
    ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.eval_poly coeffs x = .ok r ∧ r.val < p ∧
      (r.val : F) = polyEval coeffs (x.val : F) := by
  have hp : p = 2013265921 := rfl
  let xf : F := (x.val : F)
  -- Shared 1-step Horner lemma for both loop1 (parameterized by P64) and loop2
  have horner1 : ∀ (cs : Slice baby_bear.BabyBear) (acc0 : U64) (m : Usize),
      m.val = cs.val.length → acc0.val < p →
      (∀ i < cs.val.length, (cs.val.getD i default).val < p) →
      (∃ acc1, loop (fun s => baby_bear.BabyBear.eval_poly_loop1.body (UScalar.cast .U64 baby_bear.P) cs (UScalar.cast .U64 x) s.1 s.2)
          (acc0, m) = .ok acc1 ∧ acc1.val < p ∧
          (acc1.val : F) = (acc0.val : F) * xf ^ cs.val.length + polyEval cs xf) ∧
      (∃ acc1, loop (fun s => baby_bear.BabyBear.eval_poly_loop2.body cs (UScalar.cast .U64 x) s.1 s.2)
          (acc0, m) = .ok acc1 ∧ acc1.val < p ∧
          (acc1.val : F) = (acc0.val : F) * xf ^ cs.val.length + polyEval cs xf) := by
    intro cs acc0 m hm hacc0 hcs
    let I : ℕ → (U64 × Usize) → Prop := fun k s =>
      let (acc, i) := s
      i.val = k ∧ k ≤ cs.val.length ∧ acc.val < p ∧
      (acc.val : F) * xf ^ k + (∑ j ∈ Finset.range k, ((cs.val.getD j default).val : F) * xf ^ j) =
        (acc0.val : F) * xf ^ cs.val.length + polyEval cs xf
    let Q : U64 → Prop := fun r => r.val < p ∧ (r.val : F) = (acc0.val : F) * xf ^ cs.val.length + polyEval cs xf
    have hstep_val : ∀ (acc : U64) (c : U32), acc.val < p → c.val < p →
        let r := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc (UScalar.cast .U64 x)) (UScalar.cast .U64 c)) (UScalar.cast .U64 baby_bear.P)
        r.val < p ∧ (r.val : F) = (acc.val : F) * xf + (c.val : F) := by
      intro acc c hacc hcv
      have := pb hacc hx
      refine ⟨by natify; omg, ?_⟩
      have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc (UScalar.cast .U64 x)) (UScalar.cast .U64 c))
          (UScalar.cast .U64 baby_bear.P)).val = (acc.val * x.val + c.val) % p := by
        natify; unwrap; all_goals omg
      rw [e]; tofield
    constructor
    · refine loop_spec _ I Q ?_ ?_ cs.val.length (acc0, m) ⟨hm, le_refl _, hacc0, rfl⟩
      · rintro k ⟨acc, i⟩ ⟨hi, hle, hacc, vacc⟩
        have hpos : i > 0#usize := by change 0 < i.val; omega
        have hi1 : (core.num.Usize.wrapping_sub i 1#usize).val = k := by
          rw [sub_usize_val (by change 1 ≤ i.val; omega)]; change i.val - 1 = k; omega
        obtain ⟨hacc', vacc'⟩ := hstep_val acc (cs.val.getD k default) hacc (hcs k (by omega))
        unfold baby_bear.BabyBear.eval_poly_loop1.body
        simp only [hpos, ↓reduceIte, lift, bind_ok, slice_idx_k cs _ k hi1 (by omega), remP]
        refine ⟨_, rfl, hi1, by omega, hacc', ?_⟩
        rw [vacc', ← vacc, Finset.sum_range_succ, pow_succ]; ring
      · rintro ⟨acc, i⟩ ⟨hi, _, hacc, vacc⟩
        have hnpos : ¬ (i > 0#usize) := by change ¬ 0 < i.val; omega
        unfold baby_bear.BabyBear.eval_poly_loop1.body
        simp only [hnpos, ↓reduceIte]
        exact ⟨acc, rfl, hacc, by simpa [hi] using vacc⟩
    · refine loop_spec _ I Q ?_ ?_ cs.val.length (acc0, m) ⟨hm, le_refl _, hacc0, rfl⟩
      · rintro k ⟨acc, i⟩ ⟨hi, hle, hacc, vacc⟩
        have hpos : i > 0#usize := by change 0 < i.val; omega
        have hi1 : (core.num.Usize.wrapping_sub i 1#usize).val = k := by
          rw [sub_usize_val (by change 1 ≤ i.val; omega)]; change i.val - 1 = k; omega
        obtain ⟨hacc', vacc'⟩ := hstep_val acc (cs.val.getD k default) hacc (hcs k (by omega))
        unfold baby_bear.BabyBear.eval_poly_loop2.body
        simp only [hpos, ↓reduceIte, lift, bind_ok, slice_idx_k cs _ k hi1 (by omega), P64_ok, remP]
        refine ⟨_, rfl, hi1, by omega, hacc', ?_⟩
        rw [vacc', ← vacc, Finset.sum_range_succ, pow_succ]; ring
      · rintro ⟨acc, i⟩ ⟨hi, _, hacc, vacc⟩
        have hnpos : ¬ (i > 0#usize) := by change ¬ 0 < i.val; omega
        unfold baby_bear.BabyBear.eval_poly_loop2.body
        simp only [hnpos, ↓reduceIte]
        exact ⟨acc, rfl, hacc, by simpa [hi] using vacc⟩
  unfold baby_bear.BabyBear.eval_poly baby_bear.BabyBear.eval_poly_loop0 baby_bear.BabyBear.eval_poly_loop1 baby_bear.BabyBear.eval_poly_loop2
  simp only [lift, bind_ok]
  have h4v : (4#usize).val = 4 := rfl
  by_cases hge : coeffs.val.length ≥ 4
  · have hge' : Slice.len coeffs ≥ 4#usize := by
      change (4#usize).val ≤ (Slice.len coeffs).val; simp only [Slice.len_val, Slice.length, h4v]; exact hge
    simp only [hge', ↓reduceIte, P64_ok, remP, bind_ok]
    set x1 : U64 := UScalar.cast .U64 x
    set x2 : U64 := umod (core.num.U64.wrapping_mul x1 x1) (UScalar.cast .U64 baby_bear.P)
    set x3 : U64 := umod (core.num.U64.wrapping_mul x2 x1) (UScalar.cast .U64 baby_bear.P)
    set x4 : U64 := umod (core.num.U64.wrapping_mul x2 x2) (UScalar.cast .U64 baby_bear.P)
    have hx1 : x1.val = x.val := cast64 x
    have := pb hx hx
    have hx2 : x2.val = x.val * x.val % p := by simp only [x2, x1]; natify; unwrap; all_goals omg
    have Bx2 : x2.val < p := by rw [hx2]; exact Nat.mod_lt _ (by decide)
    have := pb Bx2 hx; have := pb Bx2 Bx2
    have hx3 : x3.val = x2.val * x.val % p := by simp only [x3, x1]; natify; unwrap; all_goals omg
    have Bx3 : x3.val < p := by rw [hx3]; exact Nat.mod_lt _ (by decide)
    have hx4 : x4.val = x2.val * x2.val % p := by simp only [x4]; natify; unwrap; all_goals omg
    have Bx4 : x4.val < p := by rw [hx4]; exact Nat.mod_lt _ (by decide)
    have Fx2 : (x2.val : F) = xf ^ 2 := by rw [hx2]; tofield
    have Fx3 : (x3.val : F) = xf ^ 3 := by rw [hx3, ZMod.natCast_mod, Nat.cast_mul, Fx2]; ring
    have Fx4 : (x4.val : F) = xf ^ 4 := by rw [hx4, ZMod.natCast_mod, Nat.cast_mul, Fx2]; ring
    let I0 : ℕ → (Slice baby_bear.BabyBear × U64) → Prop := fun q s =>
      let (cs, acc) := s
      q = cs.val.length / 4 ∧ cs.val.length ≤ coeffs.val.length ∧ cs.val = coeffs.val.take cs.val.length ∧
      acc.val < p ∧ (acc.val : F) * xf ^ cs.val.length + polyEval cs xf = polyEval coeffs xf
    let P0 : (Slice baby_bear.BabyBear × U64) → Prop := fun s =>
      let (cs, acc) := s
      cs.val.length ≤ coeffs.val.length ∧ cs.val = coeffs.val.take cs.val.length ∧
      acc.val < p ∧ (acc.val : F) * xf ^ cs.val.length + polyEval cs xf = polyEval coeffs xf
    have hloop0 : ∃ y, loop (fun s => baby_bear.BabyBear.eval_poly_loop0.body (UScalar.cast .U64 baby_bear.P) x1 x2 x3 x4 s.1 s.2)
        (coeffs, 0#u64) = .ok y ∧ P0 y := by
      refine loop_spec _ I0 P0 ?_ ?_ (coeffs.val.length / 4) (coeffs, 0#u64)
        ⟨rfl, le_refl _, by simp, by decide, by simp⟩
      · rintro q ⟨cs, acc⟩ ⟨hq, hle, htk, hacc, vacc⟩
        have hlen4 : 4 ≤ cs.val.length := by omega
        have hc4 : Slice.len cs ≥ 4#usize := by
          change (4#usize).val ≤ (Slice.len cs).val; simp only [Slice.len_val, Slice.length, h4v]; exact hlen4
        let k : Usize := core.num.Usize.wrapping_sub (Slice.len cs) 4#usize
        have hk : k.val = cs.val.length - 4 := by
          simp only [k]; rw [sub_usize_val (by simp only [Slice.len_val, Slice.length, h4v]; omega)]
          simp only [Slice.len_val, Slice.length, h4v]
        have hdrop := slice_drop_ok cs (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize) (by rw [hk]; omega)
        obtain ⟨cs1, htake, hcs1_val⟩ := slice_take_ok cs (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize) (by rw [hk]; omega)
        have htail_len : (cs.drop k).val.length = 4 := by rw [slice_drop_val, List.length_drop, hk]; omega
        have hcs1_len : cs1.val.length = cs.val.length - 4 := by rw [hcs1_val, List.length_take, hk]; omega
        have htail_get : ∀ j < 4, (cs.drop k).val.getD j default = cs.val.getD (k.val + j) default := fun j _ => by
          rw [slice_drop_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        have hcs_elem : ∀ j < cs.val.length, (cs.val.getD j default).val < p := fun j hj => by
          rw [htk]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]
          exact hc j (by omega)
        have Bt3 : ((cs.drop k).val.getD 3 default).val < p := by rw [htail_get 3 (by omega)]; exact hcs_elem _ (by omega)
        have Bt2 : ((cs.drop k).val.getD 2 default).val < p := by rw [htail_get 2 (by omega)]; exact hcs_elem _ (by omega)
        have Bt1 : ((cs.drop k).val.getD 1 default).val < p := by rw [htail_get 1 (by omega)]; exact hcs_elem _ (by omega)
        have Bt0 : ((cs.drop k).val.getD 0 default).val < p := by rw [htail_get 0 (by omega)]; exact hcs_elem _ (by omega)
        have := pb hacc Bx4; have := pb Bt3 Bx3; have := pb Bt2 Bx2; have := pb Bt1 hx
        unfold baby_bear.BabyBear.eval_poly_loop0.body
        dsimp only
        simp only [hc4, ↓reduceIte, lift, bind_ok, hdrop,
          slice_idx_k (cs.drop (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize)) 3#usize 3 rfl (by dsimp only [k] at htail_len; omega),
          slice_idx_k (cs.drop (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize)) 2#usize 2 rfl (by dsimp only [k] at htail_len; omega),
          slice_idx_k (cs.drop (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize)) 1#usize 1 rfl (by dsimp only [k] at htail_len; omega),
          slice_idx_k (cs.drop (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize)) 0#usize 0 rfl (by dsimp only [k] at htail_len; omega),
          remP, htake]
        refine ⟨_, rfl, by omega, by omega, ?_, by natify; omg, ?_⟩
        · rw [hcs1_val, show (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize).val = cs.val.length - 4 from hk,
            List.length_take, Nat.min_eq_left (by omega)]
          conv_lhs => arg 2; rw [htk]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        · have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
              (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc x4)
                (core.num.U64.wrapping_mul (UScalar.cast .U64 ((cs.drop k).val.getD 3 default)) x3))
              (core.num.U64.wrapping_mul (UScalar.cast .U64 ((cs.drop k).val.getD 2 default)) x2))
              (core.num.U64.wrapping_mul (UScalar.cast .U64 ((cs.drop k).val.getD 1 default)) x1))
              (UScalar.cast .U64 ((cs.drop k).val.getD 0 default))) (UScalar.cast .U64 baby_bear.P)).val =
              (acc.val * x4.val + ((cs.drop k).val.getD 3 default).val * x3.val +
                ((cs.drop k).val.getD 2 default).val * x2.val +
                ((cs.drop k).val.getD 1 default).val * x1.val +
                ((cs.drop k).val.getD 0 default).val) % p := by
            natify; rw [hx1]; unwrap; all_goals omg
          rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Fx4, Fx3, Fx2, hx1,
            htail_get 3 (by omega), htail_get 2 (by omega), htail_get 1 (by omega), htail_get 0 (by omega)]
          have hpoly_split : polyEval cs xf = polyEval cs1 xf +
              ((cs.val.getD k.val default).val : F) * xf ^ k.val +
              ((cs.val.getD (k.val + 1) default).val : F) * xf ^ (k.val + 1) +
              ((cs.val.getD (k.val + 2) default).val : F) * xf ^ (k.val + 2) +
              ((cs.val.getD (k.val + 3) default).val : F) * xf ^ (k.val + 3) := by
            unfold polyEval
            rw [show cs.val.length = k.val + 4 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, hcs1_len, hk]
            have hsum_eq : ∑ j ∈ Finset.range (cs.val.length - 4), ((cs.val.getD j default).val : F) * xf ^ j =
                ∑ j ∈ Finset.range (cs.val.length - 4), ((cs1.val.getD j default).val : F) * xf ^ j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj' : j < cs.val.length - 4 := Finset.mem_range.mp hj
              rw [hcs1_val, show (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize).val = cs.val.length - 4 from hk]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte]
            rw [hsum_eq]
          rw [← vacc, hpoly_split, hcs1_len, ← hk, show cs.val.length = k.val + 4 by omega]
          simp only [Nat.add_zero, pow_add]; ring
      · rintro ⟨cs, acc⟩ ⟨hq, hle, htk, hacc, vacc⟩
        have hlt : ¬ Slice.len cs ≥ 4#usize := by
          intro h; change (4#usize).val ≤ (Slice.len cs).val at h
          simp only [Slice.len_val, Slice.length, h4v] at h; omega
        unfold baby_bear.BabyBear.eval_poly_loop0.body
        simp only [hlt, ↓reduceIte]
        exact ⟨(cs, acc), rfl, hle, htk, hacc, vacc⟩
    obtain ⟨⟨cs1, acc⟩, hl0, hle1, htk1, hacc, vacc⟩ := hloop0
    have hcs1_b : ∀ i < cs1.val.length, (cs1.val.getD i default).val < p := fun i hi => by
      rw [htk1]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
      exact hc i (by omega)
    obtain ⟨acc1, hl1, hacc1, vacc1⟩ := (horner1 cs1 acc (Slice.len cs1) (by simp) hacc hcs1_b).1
    change ∃ r, (do
      let (coeffs1, acc) ← loop (fun s => baby_bear.BabyBear.eval_poly_loop0.body (UScalar.cast .U64 baby_bear.P) x1 x2 x3 x4 s.1 s.2) (coeffs, 0#u64)
      let acc1 ← loop (fun s => baby_bear.BabyBear.eval_poly_loop1.body (UScalar.cast .U64 baby_bear.P) coeffs1 x1 s.1 s.2) (acc, Slice.len coeffs1)
      ok (UScalar.cast .U32 acc1)) = ok r ∧ _
    rw [hl0]; simp only [bind_ok]
    change ∃ r, (do
      let acc1 ← loop (fun s => baby_bear.BabyBear.eval_poly_loop1.body (UScalar.cast .U64 baby_bear.P) cs1 x1 s.1 s.2) (acc, Slice.len cs1)
      ok (UScalar.cast .U32 acc1)) = ok r ∧ _
    rw [hl1]; simp only [bind_ok]
    refine ⟨UScalar.cast .U32 acc1, rfl, ?_, ?_⟩
    · rw [cast32 (lt_trans hacc1 (by decide))]; exact hacc1
    · rw [cast32 (lt_trans hacc1 (by decide)), vacc1, vacc]
  · have hge' : ¬ (Slice.len coeffs ≥ 4#usize) := by
      intro h; change (4#usize).val ≤ (Slice.len coeffs).val at h
      simp only [Slice.len_val, Slice.length, h4v] at h; omega
    simp only [hge', ↓reduceIte]
    obtain ⟨acc1, hl2, hacc1, vacc1⟩ := (horner1 coeffs 0#u64 (Slice.len coeffs) (by simp [Slice.length]) (by decide) hc).2
    rw [hl2]; simp only [bind_ok]
    refine ⟨UScalar.cast .U32 acc1, rfl, ?_, ?_⟩
    · rw [cast32 (lt_trans hacc1 (by decide))]; exact hacc1
    · rw [cast32 (lt_trans hacc1 (by decide)), vacc1]; simp [xf]

/-! ## Extension dot products, batch inversion, and polynomial evaluation -/

/-- Multiplication of two extension elements represented as `ℕ → F` on `1, X, X^2, X^3`. -/
def extMulF (x y : ℕ → F) (k : ℕ) : F :=
  if k = 0 then x 0 * y 0 + W * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1)
  else if k = 1 then x 0 * y 1 + x 1 * y 0 + W * (x 2 * y 3 + x 3 * y 2)
  else if k = 2 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + W * (x 3 * y 3)
  else x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0

/-- **`BabyBearExt4::dot_base`**: returns a canonical extension element whose coordinates are the
inner products of the four coordinate slices of `a` with `b` over `0 .. min a.len b.len`. -/
theorem ext_dot_base_correct (a : Slice baby_bear.BabyBearExt4) (b : Slice baby_bear.BabyBear)
    (ha : ∀ i < a.val.length, Canon (a.val.getD i default))
    (hb : ∀ i < b.val.length, (b.val.getD i default).val < p) :
    ∃ r, baby_bear.BabyBearExt4.dot_base a b = .ok r ∧ Canon r ∧
      ∀ k < 4, (lb r k : F) = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        (lb (a.val.getD j default) k : F) * ((b.val.getD j default).val : F) := by
  let N := min a.val.length b.val.length
  let term : ℕ → ℕ → F := fun k j => (lb (a.val.getD j default) k : F) * ((b.val.getD j default).val : F)
  have hgd_take : ∀ {α : Type} [Inhabited α] (l : List α) (m j : ℕ), j < m → (l.take m).getD j default = l.getD j default := by
    intro α _ l m j hj; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]
  have hgd_drop : ∀ {α : Type} [Inhabited α] (l : List α) (d j : ℕ), (l.drop d).getD j default = l.getD (d + j) default := by
    intro α _ l d j; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have step4 : ∀ (acc : U64) (x0 x1 x2 x3 y0 y1 y2 y3 : U32),
      acc.val < p → x0.val < p → x1.val < p → x2.val < p → x3.val < p →
      y0.val < p → y1.val < p → y2.val < p → y3.val < p →
      let s := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul (UScalar.cast .U64 x0) (UScalar.cast .U64 y0)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x1) (UScalar.cast .U64 y1)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x2) (UScalar.cast .U64 y2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x3) (UScalar.cast .U64 y3))
      (umod s (UScalar.cast .U64 baby_bear.P)).val < p ∧
      ((umod s (UScalar.cast .U64 baby_bear.P)).val : F) =
        (acc.val : F) + x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val := by
    intro acc x0 x1 x2 x3 y0 y1 y2 y3 hacc hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
    have := pb hx0 hy0; have := pb hx1 hy1; have := pb hx2 hy2; have := pb hx3 hy3
    refine ⟨by natify; omg, ?_⟩
    have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul (UScalar.cast .U64 x0) (UScalar.cast .U64 y0)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x1) (UScalar.cast .U64 y1)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x2) (UScalar.cast .U64 y2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x3) (UScalar.cast .U64 y3)))
        (UScalar.cast .U64 baby_bear.P)).val =
        (acc.val + x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val) % p := by
      natify; unwrap; all_goals omg
    rw [e]; tofield
  unfold baby_bear.BabyBearExt4.dot_base baby_bear.BabyBearExt4.dot_base_loop0 baby_bear.BabyBearExt4.dot_base_loop1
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
    rw [ha0_val, hgd_take _ _ _ (by rw [hn0_val]; exact hj)]
  have hb0_elem : ∀ j < N, b0.val.getD j default = b.val.getD j default := fun j hj => by
    rw [hb0_val, hgd_take _ _ _ (by rw [hn0_val]; exact hj)]
  let I0 : ℕ → (Slice baby_bear.BabyBearExt4 × Slice baby_bear.BabyBear × U64 × U64 × U64 × U64) → Prop :=
    fun q s =>
      let (a1, b1, c0, c1, c2, c3) := s
      q = min a1.val.length b1.val.length / 4 ∧ c0.val < p ∧ c1.val < p ∧ c2.val < p ∧ c3.val < p ∧
      ∃ d, a1.val = a0.val.drop d ∧ b1.val = b0.val.drop d ∧ d ≤ N ∧
        (c0.val : F) = ∑ j ∈ Finset.range d, term 0 j ∧
        (c1.val : F) = ∑ j ∈ Finset.range d, term 1 j ∧
        (c2.val : F) = ∑ j ∈ Finset.range d, term 2 j ∧
        (c3.val : F) = ∑ j ∈ Finset.range d, term 3 j
  let P0 : (Slice baby_bear.BabyBearExt4 × Slice baby_bear.BabyBear × U64 × U64 × U64 × U64) → Prop :=
    fun s =>
      let (a1, b1, c0, c1, c2, c3) := s
      c0.val < p ∧ c1.val < p ∧ c2.val < p ∧ c3.val < p ∧
      ∃ d, a1.val = a0.val.drop d ∧ b1.val = b0.val.drop d ∧ d ≤ N ∧
        (c0.val : F) = ∑ j ∈ Finset.range d, term 0 j ∧
        (c1.val : F) = ∑ j ∈ Finset.range d, term 1 j ∧
        (c2.val : F) = ∑ j ∈ Finset.range d, term 2 j ∧
        (c3.val : F) = ∑ j ∈ Finset.range d, term 3 j
  have hloop0 : ∃ y, loop (fun s => baby_bear.BabyBearExt4.dot_base_loop0.body s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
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
        rw [ha1, hgd_drop, ha0_elem (d + j) (by omega)]
      have getB : ∀ j < 4, b1.val.getD j default = b.val.getD (d + j) default := fun j hj => by
        rw [hb1, hgd_drop, hb0_elem (d + j) (by omega)]
      have bA : ∀ j < 4, ∀ k < 4, ((a1.val.getD j default).val.getD k default).val < p := fun j hj k hk => by
        rw [getA j hj]; exact ha (d + j) (by omega) k hk
      have bB : ∀ j < 4, (b1.val.getD j default).val < p := fun j hj => by
        rw [getB j hj]; exact hb (d + j) (by omega)
      obtain ⟨hc0', vc0'⟩ := step4 c0
        ((a1.val.getD 0 default).val.getD 0 default) ((a1.val.getD 1 default).val.getD 0 default)
        ((a1.val.getD 2 default).val.getD 0 default) ((a1.val.getD 3 default).val.getD 0 default)
        (b1.val.getD 0 default) (b1.val.getD 1 default) (b1.val.getD 2 default) (b1.val.getD 3 default)
        hc0 (bA 0 (by omega) 0 (by omega)) (bA 1 (by omega) 0 (by omega)) (bA 2 (by omega) 0 (by omega)) (bA 3 (by omega) 0 (by omega))
        (bB 0 (by omega)) (bB 1 (by omega)) (bB 2 (by omega)) (bB 3 (by omega))
      obtain ⟨hc1', vc1'⟩ := step4 c1
        ((a1.val.getD 0 default).val.getD 1 default) ((a1.val.getD 1 default).val.getD 1 default)
        ((a1.val.getD 2 default).val.getD 1 default) ((a1.val.getD 3 default).val.getD 1 default)
        (b1.val.getD 0 default) (b1.val.getD 1 default) (b1.val.getD 2 default) (b1.val.getD 3 default)
        hc1 (bA 0 (by omega) 1 (by omega)) (bA 1 (by omega) 1 (by omega)) (bA 2 (by omega) 1 (by omega)) (bA 3 (by omega) 1 (by omega))
        (bB 0 (by omega)) (bB 1 (by omega)) (bB 2 (by omega)) (bB 3 (by omega))
      obtain ⟨hc2', vc2'⟩ := step4 c2
        ((a1.val.getD 0 default).val.getD 2 default) ((a1.val.getD 1 default).val.getD 2 default)
        ((a1.val.getD 2 default).val.getD 2 default) ((a1.val.getD 3 default).val.getD 2 default)
        (b1.val.getD 0 default) (b1.val.getD 1 default) (b1.val.getD 2 default) (b1.val.getD 3 default)
        hc2 (bA 0 (by omega) 2 (by omega)) (bA 1 (by omega) 2 (by omega)) (bA 2 (by omega) 2 (by omega)) (bA 3 (by omega) 2 (by omega))
        (bB 0 (by omega)) (bB 1 (by omega)) (bB 2 (by omega)) (bB 3 (by omega))
      obtain ⟨hc3', vc3'⟩ := step4 c3
        ((a1.val.getD 0 default).val.getD 3 default) ((a1.val.getD 1 default).val.getD 3 default)
        ((a1.val.getD 2 default).val.getD 3 default) ((a1.val.getD 3 default).val.getD 3 default)
        (b1.val.getD 0 default) (b1.val.getD 1 default) (b1.val.getD 2 default) (b1.val.getD 3 default)
        hc3 (bA 0 (by omega) 3 (by omega)) (bA 1 (by omega) 3 (by omega)) (bA 2 (by omega) 3 (by omega)) (bA 3 (by omega) 3 (by omega))
        (bB 0 (by omega)) (bB 1 (by omega)) (bB 2 (by omega)) (bB 3 (by omega))
      unfold baby_bear.BabyBearExt4.dot_base_loop0.body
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
        simp only [Finset.sum_range_succ, term, getD_lb, Nat.add_zero]
      · rw [vc1', vc1, getA 0 (by omega), getA 1 (by omega), getA 2 (by omega), getA 3 (by omega),
          getB 0 (by omega), getB 1 (by omega), getB 2 (by omega), getB 3 (by omega)]
        simp only [Finset.sum_range_succ, term, getD_lb, Nat.add_zero]
      · rw [vc2', vc2, getA 0 (by omega), getA 1 (by omega), getA 2 (by omega), getA 3 (by omega),
          getB 0 (by omega), getB 1 (by omega), getB 2 (by omega), getB 3 (by omega)]
        simp only [Finset.sum_range_succ, term, getD_lb, Nat.add_zero]
      · rw [vc3', vc3, getA 0 (by omega), getA 1 (by omega), getA 2 (by omega), getA 3 (by omega),
          getB 0 (by omega), getB 1 (by omega), getB 2 (by omega), getB 3 (by omega)]
        simp only [Finset.sum_range_succ, term, getD_lb, Nat.add_zero]
    · rintro ⟨a1, b1, c0, c1, c2, c3⟩ ⟨hq, hc0, hc1, hc2, hc3, d, ha1, hb1, hd, vc0, vc1, vc2, vc3⟩
      unfold baby_bear.BabyBearExt4.dot_base_loop0.body
      by_cases ca : Slice.len a1 ≥ 4#usize
      · have ha1_ge : 4 ≤ a1.val.length := by
          have := ca; change (4#usize).val ≤ (Slice.len a1).val at this
          simp only [Slice.len_val, Slice.length] at this; change 4 ≤ _ at this; exact this
        have cb : ¬ Slice.len b1 ≥ 4#usize := by
          intro h; change (4#usize).val ≤ (Slice.len b1).val at h
          simp only [Slice.len_val, Slice.length] at h; change 4 ≤ _ at h; omega
        simp only [ca, cb, ↓reduceIte]
        exact ⟨_, rfl, hc0, hc1, hc2, hc3, d, ha1, hb1, hd, vc0, vc1, vc2, vc3⟩
      · simp only [ca, ↓reduceIte]
        exact ⟨_, rfl, hc0, hc1, hc2, hc3, d, ha1, hb1, hd, vc0, vc1, vc2, vc3⟩
  obtain ⟨⟨a1, b1, c0, c1, c2, c3⟩, hl0, hc0, hc1, hc2, hc3, d, ha1, hb1, hd, vc0, vc1, vc2, vc3⟩ := hloop0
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
    let rem' ← if Slice.len a1 < Slice.len b1 then ok (Slice.len a1) else ok (Slice.len b1)
    let (c01, c11, c21, c31) ← loop (fun s => baby_bear.BabyBearExt4.dot_base_loop1.body a1 b1 rem' s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) (c0, c1, c2, c3, 0#usize)
    let i4 ← lift (UScalar.cast .U32 c01)
    let i5 ← lift (UScalar.cast .U32 c11)
    let i6 ← lift (UScalar.cast .U32 c21)
    let i7 ← lift (UScalar.cast .U32 c31)
    ok (Array.make 4#usize [i4, i5, i6, i7])) = ok r ∧ _
  rw [hrem_ok, bind_ok]
  let I1 : ℕ → (U64 × U64 × U64 × U64 × Usize) → Prop := fun q s =>
    let (u0, u1, u2, u3, i) := s
    i.val ≤ rem.val ∧ q = rem.val - i.val ∧ u0.val < p ∧ u1.val < p ∧ u2.val < p ∧ u3.val < p ∧
    (u0.val : F) = ∑ j ∈ Finset.range (d + i.val), term 0 j ∧
    (u1.val : F) = ∑ j ∈ Finset.range (d + i.val), term 1 j ∧
    (u2.val : F) = ∑ j ∈ Finset.range (d + i.val), term 2 j ∧
    (u3.val : F) = ∑ j ∈ Finset.range (d + i.val), term 3 j
  let P1 : (U64 × U64 × U64 × U64) → Prop := fun s =>
    let (u0, u1, u2, u3) := s
    u0.val < p ∧ u1.val < p ∧ u2.val < p ∧ u3.val < p ∧
    (u0.val : F) = ∑ j ∈ Finset.range N, term 0 j ∧
    (u1.val : F) = ∑ j ∈ Finset.range N, term 1 j ∧
    (u2.val : F) = ∑ j ∈ Finset.range N, term 2 j ∧
    (u3.val : F) = ∑ j ∈ Finset.range N, term 3 j
  have hstep1 : ∀ (acc : U64) (xv yv : U32), acc.val < p → xv.val < p → yv.val < p →
      (umod (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul (UScalar.cast .U64 xv) (UScalar.cast .U64 yv)))
        (UScalar.cast .U64 baby_bear.P)).val < p ∧
      ((umod (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul (UScalar.cast .U64 xv) (UScalar.cast .U64 yv)))
        (UScalar.cast .U64 baby_bear.P)).val : F) = (acc.val : F) + xv.val * yv.val := by
    intro acc xv yv hacc hxv hyv; have := pb hxv hyv
    refine ⟨by natify; omg, ?_⟩
    have e : (umod (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul (UScalar.cast .U64 xv) (UScalar.cast .U64 yv)))
        (UScalar.cast .U64 baby_bear.P)).val = (acc.val + xv.val * yv.val) % p := by natify; unwrap; all_goals omg
    rw [e]; tofield
  have hloop1 : ∃ y, loop (fun s => baby_bear.BabyBearExt4.dot_base_loop1.body a1 b1 rem s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
      (c0, c1, c2, c3, 0#usize) = .ok y ∧ P1 y := by
    refine loop_spec _ I1 P1 ?_ ?_ rem.val (c0, c1, c2, c3, 0#usize)
      ⟨Nat.zero_le _, by simp, hc0, hc1, hc2, hc3, by simpa using vc0, by simpa using vc1, by simpa using vc2, by simpa using vc3⟩
    · rintro q ⟨u0, u1, u2, u3, i⟩ ⟨hle, hq, hu0, hu1, hu2, hu3, vu0, vu1, vu2, vu3⟩
      have hi : i < rem := by change i.val < rem.val; omega
      have hia : i.val < a1.val.length := by omega
      have hib : i.val < b1.val.length := by omega
      have hgetA : a1.val.getD i.val default = a.val.getD (d + i.val) default := by
        rw [ha1, hgd_drop, ha0_elem (d + i.val) (by omega)]
      have hgetB : b1.val.getD i.val default = b.val.getD (d + i.val) default := by
        rw [hb1, hgd_drop, hb0_elem (d + i.val) (by omega)]
      have hbi : (b1.val.getD i.val default).val < p := by rw [hgetB]; exact hb (d + i.val) (by omega)
      have hai : ∀ k < 4, ((a1.val.getD i.val default).val.getD k default).val < p := fun k hk => by
        rw [hgetA]; exact ha (d + i.val) (by omega) k hk
      obtain ⟨hu0', vu0'⟩ := hstep1 u0 _ _ hu0 (hai 0 (by omega)) hbi
      obtain ⟨hu1', vu1'⟩ := hstep1 u1 _ _ hu1 (hai 1 (by omega)) hbi
      obtain ⟨hu2', vu2'⟩ := hstep1 u2 _ _ hu2 (hai 2 (by omega)) hbi
      obtain ⟨hu3', vu3'⟩ := hstep1 u3 _ _ hu3 (hai 3 (by omega)) hbi
      have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
        have hnb := rem.hBounds; exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
      unfold baby_bear.BabyBearExt4.dot_base_loop1.body
      simp only [hi, ↓reduceIte, slice_idx_ok a1 i hia, slice_idx_ok b1 i hib, ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
      refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, hu0', hu1', hu2', hu3', ?_, ?_, ?_, ?_⟩
      · rw [vu0', vu0, hgetA, hgetB, his, show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]; rfl
      · rw [vu1', vu1, hgetA, hgetB, his, show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]; rfl
      · rw [vu2', vu2, hgetA, hgetB, his, show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]; rfl
      · rw [vu3', vu3, hgetA, hgetB, his, show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]; rfl
    · rintro ⟨u0, u1, u2, u3, i⟩ ⟨hle, hq, hu0, hu1, hu2, hu3, vu0, vu1, vu2, vu3⟩
      have hni : ¬ i < rem := by change ¬ i.val < rem.val; omega
      have heq : i.val = rem.val := by omega
      unfold baby_bear.BabyBearExt4.dot_base_loop1.body
      simp only [hni, ↓reduceIte]
      exact ⟨(u0, u1, u2, u3), rfl, hu0, hu1, hu2, hu3, by rw [vu0, heq, hdn], by rw [vu1, heq, hdn],
        by rw [vu2, heq, hdn], by rw [vu3, heq, hdn]⟩
  obtain ⟨⟨r0, r1, r2, r3⟩, hl1, hr0, hr1, hr2, hr3, vr0, vr1, vr2, vr3⟩ := hloop1
  rw [hl1]; simp only [bind_ok, lift]
  refine ⟨_, rfl, canon_make _ _ _ _
    (by rw [cast32 (lt_trans hr0 (by decide))]; exact hr0)
    (by rw [cast32 (lt_trans hr1 (by decide))]; exact hr1)
    (by rw [cast32 (lt_trans hr2 (by decide))]; exact hr2)
    (by rw [cast32 (lt_trans hr3 (by decide))]; exact hr3), ?_⟩
  intro k hk; interval_cases k
  · rw [lb0, cast32 (lt_trans hr0 (by decide))]; exact vr0
  · rw [lb1, cast32 (lt_trans hr1 (by decide))]; exact vr1
  · rw [lb2, cast32 (lt_trans hr2 (by decide))]; exact vr2
  · rw [lb3, cast32 (lt_trans hr3 (by decide))]; exact vr3

/-- **`BabyBearExt4::dot_product`**: returns a canonical extension element equal to the inner
product `∑_{j < min a.len b.len} a[j] * b[j]` in `F[X] / (X^4 - 11)`. -/
theorem ext_dot_product_correct (a b : Slice baby_bear.BabyBearExt4)
    (ha : ∀ i < a.val.length, Canon (a.val.getD i default))
    (hb : ∀ i < b.val.length, Canon (b.val.getD i default)) :
    ∃ r, baby_bear.BabyBearExt4.dot_product a b = .ok r ∧ Canon r ∧
      ∀ k < 4, (lb r k : F) = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        extMulF (fun m => (lb (a.val.getD j default) m : F)) (fun m => (lb (b.val.getD j default) m : F)) k := by
  let N := min a.val.length b.val.length
  let A : ℕ → ℕ → F := fun j m => (lb (a.val.getD j default) m : F)
  let B : ℕ → ℕ → F := fun j m => (lb (b.val.getD j default) m : F)
  let t0 : ℕ → F := fun j => A j 0 * B j 0
  let t1 : ℕ → F := fun j => A j 0 * B j 1 + A j 1 * B j 0
  let t2 : ℕ → F := fun j => A j 0 * B j 2 + A j 1 * B j 1 + A j 2 * B j 0
  let t3 : ℕ → F := fun j => A j 0 * B j 3 + A j 1 * B j 2 + A j 2 * B j 1 + A j 3 * B j 0
  let t4 : ℕ → F := fun j => A j 1 * B j 3 + A j 2 * B j 2 + A j 3 * B j 1
  let t5 : ℕ → F := fun j => A j 2 * B j 3 + A j 3 * B j 2
  let t6 : ℕ → F := fun j => A j 3 * B j 3
  have hgd_take : ∀ (l : List baby_bear.BabyBearExt4) (m j : ℕ), j < m → (l.take m).getD j default = l.getD j default := by
    intro l m j hj; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]
  have hgd_drop : ∀ (l : List baby_bear.BabyBearExt4) (d j : ℕ), (l.drop d).getD j default = l.getD (d + j) default := by
    intro l d j; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  unfold baby_bear.BabyBearExt4.dot_product baby_bear.BabyBearExt4.dot_product_loop0 baby_bear.BabyBearExt4.dot_product_loop1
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
  -- Loop 0: accumulates d0, d1, d5, d6 two elements at a time
  let I0 : ℕ → (U64 × U64 × U64 × U64 × Slice baby_bear.BabyBearExt4 × Slice baby_bear.BabyBearExt4) → Prop :=
    fun q s =>
      let (d0, d1, d5, d6, pa, pb) := s
      q = min pa.val.length pb.val.length / 2 ∧ d0.val < p ∧ d1.val < p ∧ d5.val < p ∧ d6.val < p ∧
      ∃ k, pa.val = a_eq.val.drop k ∧ pb.val = b_eq.val.drop k ∧ k ≤ N ∧
        (d0.val : F) = ∑ j ∈ Finset.range k, t0 j ∧
        (d1.val : F) = ∑ j ∈ Finset.range k, t1 j ∧
        (d5.val : F) = ∑ j ∈ Finset.range k, t5 j ∧
        (d6.val : F) = ∑ j ∈ Finset.range k, t6 j
  let P0 : (U64 × U64 × U64 × U64 × Slice baby_bear.BabyBearExt4 × Slice baby_bear.BabyBearExt4) → Prop :=
    fun s =>
      let (d0, d1, d5, d6, pa, pb) := s
      min pa.val.length pb.val.length < 2 ∧ d0.val < p ∧ d1.val < p ∧ d5.val < p ∧ d6.val < p ∧
      ∃ k, pa.val = a_eq.val.drop k ∧ pb.val = b_eq.val.drop k ∧ k ≤ N ∧
        (d0.val : F) = ∑ j ∈ Finset.range k, t0 j ∧
        (d1.val : F) = ∑ j ∈ Finset.range k, t1 j ∧
        (d5.val : F) = ∑ j ∈ Finset.range k, t5 j ∧
        (d6.val : F) = ∑ j ∈ Finset.range k, t6 j
  have hloop0 : ∃ y, loop (fun s => baby_bear.BabyBearExt4.dot_product_loop0.body s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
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
      have := pb (bA0 0 (by omega)) (bB0 0 (by omega)); have := pb (bA1 0 (by omega)) (bB1 0 (by omega))
      have := pb (bA0 0 (by omega)) (bB0 1 (by omega)); have := pb (bA0 1 (by omega)) (bB0 0 (by omega))
      have := pb (bA1 0 (by omega)) (bB1 1 (by omega)); have := pb (bA1 1 (by omega)) (bB1 0 (by omega))
      have := pb (bA0 2 (by omega)) (bB0 3 (by omega)); have := pb (bA0 3 (by omega)) (bB0 2 (by omega))
      have := pb (bA1 2 (by omega)) (bB1 3 (by omega)); have := pb (bA1 3 (by omega)) (bB1 2 (by omega))
      have := pb (bA0 3 (by omega)) (bB0 3 (by omega)); have := pb (bA1 3 (by omega)) (bB1 3 (by omega))
      unfold baby_bear.BabyBearExt4.dot_product_loop0.body
      simp only [ca, cb, ↓reduceIte,
        slice_idx_k sa 0#usize 0 rfl (by omega), slice_idx_k sa 1#usize 1 rfl (by omega),
        slice_idx_k sb 0#usize 0 rfl (by omega), slice_idx_k sb 1#usize 1 rfl (by omega),
        ix0, ix1, ix2, ix3, P64_ok, remP,
        slice_drop_ok sa 2#usize (by change 2 ≤ _; exact hpa2),
        slice_drop_ok sb 2#usize (by change 2 ≤ _; exact hpb2),
        lift, bind_ok]
      have h2v : (2#usize).val = 2 := rfl
      refine ⟨_, rfl, ?_, by natify; omg, by natify; omg, by natify; omg, by natify; omg, k + 2, ?_, ?_, hk2, ?_, ?_, ?_, ?_⟩
      · rw [slice_drop_val, slice_drop_val, h2v, List.length_drop, List.length_drop]; omega
      · rw [slice_drop_val, h2v, hpa, List.drop_drop, Nat.add_comm]
      · rw [slice_drop_val, h2v, hpb, List.drop_drop, Nat.add_comm]
      · apply nat_to_field (m := (d0.val + lb (sa.val.getD 0 default) 0 * lb (sb.val.getD 0 default) 0 +
            lb (sa.val.getD 1 default) 0 * lb (sb.val.getD 1 default) 0) % p)
        · natify; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, vd0,
            gA 0 (by omega), gA 1 (by omega), gB 0 (by omega), gB 1 (by omega)]
          simp only [Finset.sum_range_succ, t0, A, B, Nat.add_zero]
      · apply nat_to_field (m := (d1.val + lb (sa.val.getD 0 default) 0 * lb (sb.val.getD 0 default) 1 +
            lb (sa.val.getD 0 default) 1 * lb (sb.val.getD 0 default) 0 +
            lb (sa.val.getD 1 default) 0 * lb (sb.val.getD 1 default) 1 +
            lb (sa.val.getD 1 default) 1 * lb (sb.val.getD 1 default) 0) % p)
        · natify; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vd1,
            gA 0 (by omega), gA 1 (by omega), gB 0 (by omega), gB 1 (by omega)]
          simp only [Finset.sum_range_succ, t1, A, B, Nat.add_zero]; ring
      · apply nat_to_field (m := (d5.val + lb (sa.val.getD 0 default) 2 * lb (sb.val.getD 0 default) 3 +
            lb (sa.val.getD 0 default) 3 * lb (sb.val.getD 0 default) 2 +
            lb (sa.val.getD 1 default) 2 * lb (sb.val.getD 1 default) 3 +
            lb (sa.val.getD 1 default) 3 * lb (sb.val.getD 1 default) 2) % p)
        · natify; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vd5,
            gA 0 (by omega), gA 1 (by omega), gB 0 (by omega), gB 1 (by omega)]
          simp only [Finset.sum_range_succ, t5, A, B, Nat.add_zero]; ring
      · apply nat_to_field (m := (d6.val + lb (sa.val.getD 0 default) 3 * lb (sb.val.getD 0 default) 3 +
            lb (sa.val.getD 1 default) 3 * lb (sb.val.getD 1 default) 3) % p)
        · natify; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, vd6,
            gA 0 (by omega), gA 1 (by omega), gB 0 (by omega), gB 1 (by omega)]
          simp only [Finset.sum_range_succ, t6, A, B, Nat.add_zero]
    · rintro ⟨d0, d1, d5, d6, pa, pb⟩ ⟨hq, hd0, hd1, hd5, hd6, k, hpa, hpb, hk, vd0, vd1, vd5, vd6⟩
      have hlt2 : min pa.val.length pb.val.length < 2 := by omega
      unfold baby_bear.BabyBearExt4.dot_product_loop0.body
      by_cases ca : Slice.len pa ≥ 2#usize
      · have hpa2 : 2 ≤ pa.val.length := by
          have := ca; change (2#usize).val ≤ (Slice.len pa).val at this
          simp only [Slice.len_val, Slice.length] at this; change 2 ≤ _ at this; exact this
        have cb : ¬ Slice.len pb ≥ 2#usize := by
          intro h; change (2#usize).val ≤ (Slice.len pb).val at h
          simp only [Slice.len_val, Slice.length] at h; change 2 ≤ _ at h; omega
        simp only [ca, cb, ↓reduceIte]
        exact ⟨_, rfl, hlt2, hd0, hd1, hd5, hd6, k, hpa, hpb, hk, vd0, vd1, vd5, vd6⟩
      · simp only [ca, ↓reduceIte]
        exact ⟨_, rfl, hlt2, hd0, hd1, hd5, hd6, k, hpa, hpb, hk, vd0, vd1, vd5, vd6⟩
  -- Loop 1: accumulates d2, d3, d4 one element at a time
  let I1 : ℕ → (U64 × U64 × U64 × Slice baby_bear.BabyBearExt4 × Slice baby_bear.BabyBearExt4) → Prop :=
    fun q s =>
      let (d2, d3, d4, pa, pb) := s
      q = min pa.val.length pb.val.length ∧ d2.val < p ∧ d3.val < p ∧ d4.val < p ∧
      ∃ k, pa.val = a_eq.val.drop k ∧ pb.val = b_eq.val.drop k ∧ k ≤ N ∧
        (d2.val : F) = ∑ j ∈ Finset.range k, t2 j ∧
        (d3.val : F) = ∑ j ∈ Finset.range k, t3 j ∧
        (d4.val : F) = ∑ j ∈ Finset.range k, t4 j
  let P1 : (U64 × U64 × U64) → Prop := fun s =>
    let (d2, d3, d4) := s
    d2.val < p ∧ d3.val < p ∧ d4.val < p ∧
    (d2.val : F) = ∑ j ∈ Finset.range N, t2 j ∧
    (d3.val : F) = ∑ j ∈ Finset.range N, t3 j ∧
    (d4.val : F) = ∑ j ∈ Finset.range N, t4 j
  have hloop1 : ∃ y, loop (fun s => baby_bear.BabyBearExt4.dot_product_loop1.body s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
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
      bounds4 ea eb bA bB
      unfold baby_bear.BabyBearExt4.dot_product_loop1.body
      simp only [slice_is_empty_eq, show (decide (sa.val.length = 0)) = false by rw [decide_eq_false_iff_not]; omega,
        show (decide (sb.val.length = 0)) = false by rw [decide_eq_false_iff_not]; omega, Bool.false_eq_true, ↓reduceIte,
        slice_idx_k sa 0#usize 0 rfl (by omega), slice_idx_k sb 0#usize 0 rfl (by omega),
        ix0, ix1, ix2, ix3, P64_ok, remP,
        slice_drop_ok sa 1#usize (by change 1 ≤ _; exact hpa1),
        slice_drop_ok sb 1#usize (by change 1 ≤ _; exact hpb1),
        lift, bind_ok]
      have h1v : (1#usize).val = 1 := rfl
      refine ⟨_, rfl, ?_, by natify; omg, by natify; omg, by natify; omg, k + 1, ?_, ?_, hk1, ?_, ?_, ?_⟩
      · rw [slice_drop_val, slice_drop_val, h1v, List.length_drop, List.length_drop]; omega
      · rw [slice_drop_val, h1v, hpa, List.drop_drop, Nat.add_comm]
      · rw [slice_drop_val, h1v, hpb, List.drop_drop, Nat.add_comm]
      · apply nat_to_field (m := (d2.val + lb ea 0 * lb eb 2 +
            lb ea 1 * lb eb 1 + lb ea 2 * lb eb 0) % p)
        · natify; simp only [show sa.val.getD 0 default = ea from rfl, show sb.val.getD 0 default = eb from rfl]; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vd2, gA, gB, Finset.sum_range_succ]; simp only [t2, A, B]; ring
      · apply nat_to_field (m := (d3.val + lb ea 0 * lb eb 3 +
            lb ea 1 * lb eb 2 + lb ea 2 * lb eb 1 + lb ea 3 * lb eb 0) % p)
        · natify; simp only [show sa.val.getD 0 default = ea from rfl, show sb.val.getD 0 default = eb from rfl]; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vd3, gA, gB, Finset.sum_range_succ]; simp only [t3, A, B]; ring
      · apply nat_to_field (m := (d4.val + lb ea 1 * lb eb 3 +
            lb ea 2 * lb eb 2 + lb ea 3 * lb eb 1) % p)
        · natify; simp only [show sa.val.getD 0 default = ea from rfl, show sb.val.getD 0 default = eb from rfl]; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vd4, gA, gB, Finset.sum_range_succ]; simp only [t4, A, B]; ring
    · rintro ⟨d2, d3, d4, pa, pb⟩ ⟨hq, hd2, hd3, hd4, k, hpa, hpb, hk, vd2, vd3, vd4⟩
      have hkN : k = N := by rw [hpa, hpb, List.length_drop, List.length_drop, hae_len, hbe_len] at hq; omega
      have hpa0 : pa.val.length = 0 := by rw [hpa, List.length_drop, hae_len]; omega
      unfold baby_bear.BabyBearExt4.dot_product_loop1.body
      simp only [slice_is_empty_eq, show (decide (pa.val.length = 0)) = true by simp [hpa0], ↓reduceIte, bind_ok]
      exact ⟨(d2, d3, d4), rfl, hd2, hd3, hd4, by rw [vd2, hkN], by rw [vd3, hkN], by rw [vd4, hkN]⟩
  obtain ⟨⟨d0, d1, d5, d6, sa, sb⟩, hl0, hlt2, hd0, hd1, hd5, hd6, k, hpa, hpb, hk, vd0, vd1, vd5, vd6⟩ := hloop0
  obtain ⟨⟨d2, d3, d4⟩, hl1, hd2, hd3, hd4, vd2, vd3, vd4⟩ := hloop1
  simp only [hn0_ok, hae_ok, hbe_ok, hl0, bind_ok]
  have hlen_pa : sa.val.length = N - k := by rw [hpa, List.length_drop, hae_len]
  have hlen_pb : sb.val.length = N - k := by rw [hpb, List.length_drop, hbe_len]
  -- Handle optional odd tail element after loop 0 (in continuation form)
  have htail : ∃ (d01 d11 d51 d61 : U64),
      (∀ (F : U64 × U64 × U64 × U64 → Result baby_bear.BabyBearExt4),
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
              let i12 ← baby_bear.lanes.P64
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
      d01.val < p ∧ d11.val < p ∧ d51.val < p ∧ d61.val < p ∧
      (d01.val : F) = ∑ j ∈ Finset.range N, t0 j ∧
      (d11.val : F) = ∑ j ∈ Finset.range N, t1 j ∧
      (d51.val : F) = ∑ j ∈ Finset.range N, t5 j ∧
      (d61.val : F) = ∑ j ∈ Finset.range N, t6 j := by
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
      bounds4 ea eb bA bB
      refine ⟨
        umod (core.num.U64.wrapping_add d0 (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 0 default)) (UScalar.cast .U64 (eb.val.getD 0 default)))) (UScalar.cast .U64 baby_bear.P),
        umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d1 (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 0 default)) (UScalar.cast .U64 (eb.val.getD 1 default)))) (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 1 default)) (UScalar.cast .U64 (eb.val.getD 0 default)))) (UScalar.cast .U64 baby_bear.P),
        umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d5 (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 2 default)) (UScalar.cast .U64 (eb.val.getD 3 default)))) (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 3 default)) (UScalar.cast .U64 (eb.val.getD 2 default)))) (UScalar.cast .U64 baby_bear.P),
        umod (core.num.U64.wrapping_add d6 (core.num.U64.wrapping_mul (UScalar.cast .U64 (ea.val.getD 3 default)) (UScalar.cast .U64 (eb.val.getD 3 default)))) (UScalar.cast .U64 baby_bear.P),
        ?_, by natify; omg, by natify; omg, by natify; omg, by natify; omg, ?_, ?_, ?_, ?_⟩
      · intro F
        simp only [slice_is_empty_eq, show (decide (sa.val.length = 0)) = false by rw [decide_eq_false_iff_not]; omega,
          show (decide (sb.val.length = 0)) = false by rw [decide_eq_false_iff_not]; omega, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k sa 0#usize 0 rfl (by omega), slice_idx_k sb 0#usize 0 rfl (by omega),
          ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
        rfl
      · apply nat_to_field (m := (d0.val + lb ea 0 * lb eb 0) % p)
        · natify; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vd0, gA, gB, ← hk1, Finset.sum_range_succ]
      · apply nat_to_field (m := (d1.val + lb ea 0 * lb eb 1 + lb ea 1 * lb eb 0) % p)
        · natify; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, vd1, gA, gB, ← hk1, Finset.sum_range_succ]; simp only [t1, A, B]; ring
      · apply nat_to_field (m := (d5.val + lb ea 2 * lb eb 3 + lb ea 3 * lb eb 2) % p)
        · natify; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, vd5, gA, gB, ← hk1, Finset.sum_range_succ]; simp only [t5, A, B]; ring
      · apply nat_to_field (m := (d6.val + lb ea 3 * lb eb 3) % p)
        · natify; unwrap; all_goals omg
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
            let i12 ← baby_bear.lanes.P64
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
      let (d2', d3', d4') ← loop (fun s => baby_bear.BabyBearExt4.dot_product_loop1.body s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) (0#u64, 0#u64, 0#u64, a_eq, b_eq)
      let i2 ← lift (core.num.U64.wrapping_mul baby_bear.W64 d4')
      let i3 ← lift (core.num.U64.wrapping_add d01 i2)
      let i4 ← baby_bear.lanes.P64
      let c0 ← i3 % i4
      let i5 ← lift (core.num.U64.wrapping_mul baby_bear.W64 d51)
      let i6 ← lift (core.num.U64.wrapping_add d11 i5)
      let c1 ← i6 % i4
      let i7 ← lift (core.num.U64.wrapping_mul baby_bear.W64 d61)
      let i8 ← lift (core.num.U64.wrapping_add d2' i7)
      let c2 ← i8 % i4
      let i9 ← lift (UScalar.cast .U32 c0)
      let i10 ← lift (UScalar.cast .U32 c1)
      let i11 ← lift (UScalar.cast .U32 c2)
      let i12 ← lift (UScalar.cast .U32 d3')
      ok (Array.make 4#usize [i9, i10, i11, i12])) =
    ok (Array.make 4#usize [
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add d01 (core.num.U64.wrapping_mul baby_bear.W64 d4)) (UScalar.cast .U64 baby_bear.P)),
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add d11 (core.num.U64.wrapping_mul baby_bear.W64 d51)) (UScalar.cast .U64 baby_bear.P)),
      UScalar.cast .U32 (umod (core.num.U64.wrapping_add d2 (core.num.U64.wrapping_mul baby_bear.W64 d61)) (UScalar.cast .U64 baby_bear.P)),
      UScalar.cast .U32 d3]) := by
    rw [htail_cont]
    rw [hl1]; simp only [bind_ok, P64_ok, remP, lift]; rfl
  refine ⟨_, hrun, canon_make _ _ _ _
    (by natify; exact canon_lt _) (by natify; exact canon_lt _) (by natify; exact canon_lt _)
    (by rw [cast32 (lt_trans hd3 (by decide))]; exact hd3), ?_⟩
  intro k hk; interval_cases k
  · rw [lb0]
    apply nat_to_field (m := (d01.val + W * d4.val) % p)
    · natify; unwrap; all_goals omg
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vd01, vd4, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [extMulF, t0, t4, A, B]
  · rw [lb1]
    apply nat_to_field (m := (d11.val + W * d51.val) % p)
    · natify; unwrap; all_goals omg
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vd11, vd51, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [extMulF, t1, t5, A, B]
  · rw [lb2]
    apply nat_to_field (m := (d2.val + W * d61.val) % p)
    · natify; unwrap; all_goals omg
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vd2, vd61, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [extMulF, t2, t6, A, B]
  · rw [lb3, cast32 (lt_trans hd3 (by decide)), vd3]
    refine Finset.sum_congr rfl fun j _ => by simp [extMulF, t3, A, B]

/-- Norm of a `BabyBearExt4` element into `F`. -/
def extNormF (a : baby_bear.BabyBearExt4) : F :=
  let x := fun k => (lb a k : F)
  (x 0 ^ 2 + 11 * x 2 ^ 2 - 11 * (x 1 * x 3 + x 1 * x 3)) ^ 2 -
    11 * (x 0 * x 2 + x 0 * x 2 - x 1 ^ 2 - 11 * x 3 ^ 2) ^ 2

/-- **`BabyBearExt4::batch_inv`**: norm-based Montgomery batch inversion. Returns `true` iff
`scratch.len ≥ vals.len` and every entry of `vals` is nonzero; on `false` `vals` is unchanged;
on `true` every output entry is canonical and satisfies `vals'[i] * vals[i] = 1` in `F[X]/(X^4 - 11)`. -/
theorem ext_batch_inv_correct (vals scratch : Slice baby_bear.BabyBearExt4)
    (hv : ∀ i < vals.val.length, Canon (vals.val.getD i default)) :
    ∃ (okb : Bool) (vals' scratch' : Slice baby_bear.BabyBearExt4),
      baby_bear.BabyBearExt4.batch_inv vals scratch = .ok (okb, vals', scratch') ∧
      (okb = true ↔ vals.val.length = 0 ∨
        (vals.val.length ≤ scratch.val.length ∧ ∀ i < vals.val.length, ¬ ∀ k < 4, lb (vals.val.getD i default) k = 0)) ∧
      (okb = false → vals' = vals) ∧
      (okb = true → vals'.val.length = vals.val.length ∧
        ∀ i < vals.val.length, Canon (vals'.val.getD i default) ∧
          let x := fun k => (lb (vals'.val.getD i default) k : F)
          let y := fun k => (lb (vals.val.getD i default) k : F)
          extMulF x y 0 = 1 ∧ extMulF x y 1 = 0 ∧ extMulF x y 2 = 0 ∧ extMulF x y 3 = 0) := by
  have hp : p = 2013265921 := rfl
  have hW : W = 11 := rfl
  let N := vals.val.length
  let n : Usize := Slice.len vals
  have hn : n.val = N := by simp [n, Slice.len_val, Slice.length, N]
  have hnorm_zero_iff : ∀ (a : baby_bear.BabyBearExt4), Canon a → (extNormF a = 0 ↔ ∀ k < 4, lb a k = 0) := by
    intro a ha
    constructor
    · intro h0 k hk
      obtain ⟨z0, z1, z2, z3⟩ := norm_zero _ _ _ _ h0
      interval_cases k
      · exact val_zero (ha 0 (by omega)) z0
      · exact val_zero (ha 1 (by omega)) z1
      · exact val_zero (ha 2 (by omega)) z2
      · exact val_zero (ha 3 (by omega)) z3
    · intro hz
      unfold extNormF
      dsimp only
      rw [hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]; simp
  unfold baby_bear.BabyBearExt4.batch_inv baby_bear.BabyBearExt4.batch_inv_loop0 baby_bear.BabyBearExt4.batch_inv_loop1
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
      let n0F : baby_bear.BabyBearExt4 → F := fun a =>
        (lb a 0 : F) ^ 2 + 11 * (lb a 2 : F) ^ 2 - 11 * ((lb a 1 : F) * (lb a 3 : F) + (lb a 1 : F) * (lb a 3 : F))
      let n1F : baby_bear.BabyBearExt4 → F := fun a =>
        (lb a 0 : F) * (lb a 2 : F) + (lb a 0 : F) * (lb a 2 : F) - (lb a 1 : F) ^ 2 - 11 * (lb a 3 : F) ^ 2
      -- Loop 0: store (n0, n1, prefix, norm) in scratch[i] and accumulate product of norms
      let I0 : ℕ → (Slice baby_bear.BabyBearExt4 × U64 × Usize) → Prop := fun q s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ q = N - i.val ∧ sc.val.length = N ∧ acc.val < p ∧
        (acc.val : F) = ∏ m ∈ Finset.range i.val, extNormF (vals.val.getD m default) ∧
        ∀ m < i.val, Canon (sc.val.getD m default) ∧
          (lb (sc.val.getD m default) 0 : F) = n0F (vals.val.getD m default) ∧
          (lb (sc.val.getD m default) 1 : F) = n1F (vals.val.getD m default) ∧
          (lb (sc.val.getD m default) 2 : F) = ∏ t ∈ Finset.range m, extNormF (vals.val.getD t default) ∧
          (lb (sc.val.getD m default) 3 : F) = extNormF (vals.val.getD m default)
      let P0 : (Slice baby_bear.BabyBearExt4 × U64) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ acc.val < p ∧
        (acc.val : F) = ∏ m ∈ Finset.range N, extNormF (vals.val.getD m default) ∧
        ∀ m < N, Canon (sc.val.getD m default) ∧
          (lb (sc.val.getD m default) 0 : F) = n0F (vals.val.getD m default) ∧
          (lb (sc.val.getD m default) 1 : F) = n1F (vals.val.getD m default) ∧
          (lb (sc.val.getD m default) 2 : F) = ∏ t ∈ Finset.range m, extNormF (vals.val.getD t default) ∧
          (lb (sc.val.getD m default) 3 : F) = extNormF (vals.val.getD m default)
      have hloop0 : ∃ y, loop (fun s => baby_bear.BabyBearExt4.batch_inv_loop0.body vals n s.1 s.2.1 s.2.2) (sc1, 1#u64, 0#usize) = .ok y ∧ P0 y := by
        refine loop_spec _ I0 P0 ?_ ?_ N (sc1, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, hsc1_len, by decide, by simp, fun m hm => by change m < 0 at hm; omega⟩
        · rintro q ⟨sc, acc, i⟩ ⟨hle, hq, hsl, hacc, vacc, hpref⟩
          have hi : i < n := by change i.val < n.val; rw [hn]; omega
          have hiN : i.val < N := by omega
          set a := vals.val.getD i.val default
          have ha : Canon a := hv i.val hiN
          have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
          set wa2 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 (UScalar.cast .U64 (a.val.getD 2 default))) (UScalar.cast .U64 baby_bear.P)
          set wa3 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 (UScalar.cast .U64 (a.val.getD 3 default))) (UScalar.cast .U64 baby_bear.P)
          set na1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (a.val.getD 1 default))
          set na3 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (a.val.getD 3 default))
          have hwa2 : wa2.val = 11 * lb a 2 % p := by simp only [wa2]; natify; unwrap; all_goals omg
          have hwa3 : wa3.val = 11 * lb a 3 % p := by simp only [wa3]; natify; unwrap; all_goals omg
          have Bwa2 : wa2.val < p := by rw [hwa2]; exact Nat.mod_lt _ (by decide)
          have Bwa3 : wa3.val < p := by rw [hwa3]; exact Nat.mod_lt _ (by decide)
          have hna1 : na1.val = p - lb a 1 := by simp only [na1]; natify; omg
          have hna3 : na3.val = p - lb a 3 := by simp only [na3]; natify; omg
          have h2na1 : (U64.wrapping_shl na1 1#u32).val = 2 * (p - lb a 1) := by rw [dbl64 (by omega), hna1]
          have h2a0 : (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32).val = 2 * lb a 0 := by
            rw [dbl64 (by rw [cast64, getD_lb]; omega), cast64, getD_lb]
          have := pb A0 A0; have := pb A2 Bwa2; have := pb A0 A2; have := pb A1 A1
          have h_2na1_wa3 : 2 * (p - lb a 1) * wa3.val ≤ 2 * p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
          have h_2a0_a2 : 2 * lb a 0 * lb a 2 ≤ 2 * (p - 1) * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
          have h_na1_a1 : (p - lb a 1) * lb a 1 ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
          have h_na3_wa3 : (p - lb a 3) * wa3.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
          set n0 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) (UScalar.cast .U64 (a.val.getD 0 default)))
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wa2))
            (core.num.U64.wrapping_mul (U64.wrapping_shl na1 1#u32) wa3)) (UScalar.cast .U64 baby_bear.P)
          set n1 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
            (core.num.U64.wrapping_mul (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32) (UScalar.cast .U64 (a.val.getD 2 default)))
            (core.num.U64.wrapping_mul na1 (UScalar.cast .U64 (a.val.getD 1 default))))
            (core.num.U64.wrapping_mul na3 wa3)) (UScalar.cast .U64 baby_bear.P)
          have hn0_eq : n0.val = (lb a 0 * lb a 0 + lb a 2 * wa2.val + 2 * (p - lb a 1) * wa3.val) % p := by
            simp only [n0]; natify; rw [h2na1]; unwrap; all_goals omg
          have hn1_eq : n1.val = (2 * lb a 0 * lb a 2 + (p - lb a 1) * lb a 1 + (p - lb a 3) * wa3.val) % p := by
            simp only [n1]; natify; rw [h2a0, hna1, hna3]; unwrap; all_goals omg
          have Bn0 : n0.val < p := by rw [hn0_eq]; exact Nat.mod_lt _ (by decide)
          have Bn1 : n1.val < p := by rw [hn1_eq]; exact Nat.mod_lt _ (by decide)
          have hnn1_val : (core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) n1).val = p - n1.val := by natify; omg
          have hprod_nn1 : (p - n1.val) * n1.val ≤ p * p / 4 := by
            have hq : 4 * ((p - n1.val) * n1.val) ≤ p * p := by
              by_cases h2 : 2 * n1.val ≤ p
              · have heq : 4 * ((p - n1.val) * n1.val) + (p - 2 * n1.val) * (p - 2 * n1.val) = p * p := by zify [Bn1.le, h2]; ring
                omega
              · have h2' : p ≤ 2 * n1.val := by omega
                have heq : 4 * ((p - n1.val) * n1.val) + (2 * n1.val - p) * (2 * n1.val - p) = p * p := by zify [Bn1.le, h2']; ring
                omega
            omega
          have := pb Bn0 Bn0
          set nm : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n0 n0)
            (core.num.U64.wrapping_mul baby_bear.W64 (core.num.U64.wrapping_mul (core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) n1) n1)))
            (UScalar.cast .U64 baby_bear.P)
          have hnm : nm.val = (n0.val * n0.val + 11 * ((p - n1.val) * n1.val)) % p := by
            simp only [nm]; natify
            rw [show (2013265921 + (2 ^ 64 - n1.val)) % 2 ^ 64 = p - n1.val by omg]
            unwrap; all_goals omg
          have Bnm : nm.val < p := by rw [hnm]; exact Nat.mod_lt _ (by decide)
          have := pb hacc Bnm
          set entry : baby_bear.BabyBearExt4 := Array.make 4#usize [UScalar.cast .U32 n0, UScalar.cast .U32 n1, UScalar.cast .U32 acc, UScalar.cast .U32 nm]
          obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i entry (by omega)
          have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
            have hnb := n.hBounds; rw [hn] at hnb
            exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
          have Fwa2 : (wa2.val : F) = 11 * (lb a 2 : F) := by rw [hwa2]; tofield
          have Fwa3 : (wa3.val : F) = 11 * (lb a 3 : F) := by rw [hwa3]; tofield
          have Fna1 : ((p - lb a 1 : ℕ) : F) = -(lb a 1 : F) := by rw [Nat.cast_sub A1.le, ZMod.natCast_self]; ring
          have Fna3 : ((p - lb a 3 : ℕ) : F) = -(lb a 3 : F) := by rw [Nat.cast_sub A3.le, ZMod.natCast_self]; ring
          have Fn0 : (n0.val : F) = n0F a := by
            rw [hn0_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul, Nat.cast_ofNat, Fwa2, Fwa3, Fna1]; simp only [n0F]; ring
          have Fn1 : (n1.val : F) = n1F a := by
            rw [hn1_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul, Nat.cast_ofNat, Fwa3, Fna1, Fna3]; simp only [n1F]; ring
          have Fnn1 : ((p - n1.val : ℕ) : F) = -(n1.val : F) := by rw [Nat.cast_sub Bn1.le, ZMod.natCast_self]; ring
          have Fnm : (nm.val : F) = extNormF a := by
            rw [hnm, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Fnn1, Fn0, Fn1]
            simp only [extNormF, n0F, n1F]; ring
          unfold baby_bear.BabyBearExt4.batch_inv_loop0.body
          simp only [hi, ↓reduceIte, slice_idx_ok vals i hiN, ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
          dsimp only [entry, n0, n1, nm, wa2, wa3, na1, na3, a] at hupd
          rw [hupd]; simp only [bind_ok]
          refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hsc', List.length_set]; exact hsl,
            by natify; omg, ?_, ?_⟩
          · have e : (umod (core.num.U64.wrapping_mul acc nm) (UScalar.cast .U64 baby_bear.P)).val = acc.val * nm.val % p := by
              natify; unwrap; all_goals omg
            rw [e, ZMod.natCast_mod, Nat.cast_mul, vacc, Fnm, his, Finset.prod_range_succ]
          · intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              refine ⟨canon_make _ _ _ _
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
          unfold baby_bear.BabyBearExt4.batch_inv_loop0.body
          simp only [hni, ↓reduceIte]
          exact ⟨(sc, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩
      obtain ⟨⟨sc2, acc⟩, hl0, hsc2_len, hacc, vacc, hpref⟩ := hloop0
      change ∃ okb vals' scratch', (do
        let (scratch2, acc) ← loop (fun s => baby_bear.BabyBearExt4.batch_inv_loop0.body vals n s.1 s.2.1 s.2.2) (sc1, 1#u64, 0#usize)
        let i1 ← lift (UScalar.cast .U32 acc)
        let o ← baby_bear.BabyBear.try_inv i1
        match o with
        | none => ok (false, vals, bk scratch2)
        | some v =>
          let inv_acc ← lift (UScalar.cast .U64 v)
          let vals1 ← loop (fun s => baby_bear.BabyBearExt4.batch_inv_loop1.body scratch2 s.1 s.2.1 s.2.2) (vals, inv_acc, n)
          ok (true, vals1, bk scratch2)) = ok (okb, vals', scratch') ∧ _
      rw [hl0]; simp only [bind_ok, lift]
      set acc32 : baby_bear.BabyBear := UScalar.cast .U32 acc
      change ∃ okb vals' scratch', (do
        let o ← baby_bear.BabyBear.try_inv acc32
        match o with
        | none => ok (false, vals, bk sc2)
        | some v =>
          let vals1 ← loop (fun s => baby_bear.BabyBearExt4.batch_inv_loop1.body sc2 s.1 s.2.1 s.2.2) (vals, UScalar.cast .U64 v, n)
          ok (true, vals1, bk sc2)) = ok (okb, vals', scratch') ∧ _
      have hacc32 : acc32.val = acc.val := cast32 (lt_trans hacc (by decide))
      have Bacc32 : acc32.val < p := by rw [hacc32]; exact hacc
      have hzero_iff : acc32.val = 0 ↔ ∃ i < N, ∀ k < 4, lb (vals.val.getD i default) k = 0 := by
        constructor
        · intro hz
          have hF : (∏ m ∈ Finset.range N, extNormF (vals.val.getD m default)) = 0 := by
            rw [← vacc, ← hacc32, hz, Nat.cast_zero]
          obtain ⟨k, hk, hkf⟩ := prod_eq_zero_iff.mp hF
          exact ⟨k, hk, (hnorm_zero_iff _ (hv k hk)).mp hkf⟩
        · rintro ⟨k, hk, hkz⟩
          have hF : (acc32.val : F) = 0 := by
            rw [hacc32, vacc]
            exact prod_eq_zero_iff.mpr ⟨k, hk, (hnorm_zero_iff _ (hv k hk)).mpr hkz⟩
          exact val_zero Bacc32 hF
      by_cases haz : acc32.val = 0
      · rw [(try_inv_correct acc32 Bacc32).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        refine ⟨false, vals, bk sc2, rfl, ?_, fun _ => rfl, fun h => by cases h⟩
        constructor
        · intro h; cases h
        · rintro (he | ⟨_, hall⟩)
          · exact absurd he h0
          · exact absurd hkz (hall k hk)
      · obtain ⟨v, ev, bv, vv⟩ := (try_inv_correct acc32 Bacc32).2 haz
        rw [ev, bind_ok]; simp only [lift, bind_ok]
        have hall_nz : ∀ i < N, ¬ ∀ k < 4, lb (vals.val.getD i default) k = 0 := by
          intro i hi hiz; exact haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        -- Loop 1: backward sweep computing each Ext4 inverse from norm inverse
        let I1 : ℕ → (Slice baby_bear.BabyBearExt4 × U64 × Usize) → Prop := fun q s =>
          let (vs, inv_acc, j) := s
          j.val = q ∧ j.val ≤ N ∧ vs.val.length = N ∧ inv_acc.val < p ∧
          (inv_acc.val : F) * (∏ m ∈ Finset.range j.val, extNormF (vals.val.getD m default)) = 1 ∧
          (∀ m < j.val, vs.val.getD m default = vals.val.getD m default) ∧
          (∀ m, j.val ≤ m → m < N → Canon (vs.val.getD m default) ∧
            let x := fun k => (lb (vs.val.getD m default) k : F)
            let y := fun k => (lb (vals.val.getD m default) k : F)
            extMulF x y 0 = 1 ∧ extMulF x y 1 = 0 ∧ extMulF x y 2 = 0 ∧ extMulF x y 3 = 0)
        let P1 : Slice baby_bear.BabyBearExt4 → Prop := fun vs =>
          vs.val.length = N ∧ ∀ m < N, Canon (vs.val.getD m default) ∧
            let x := fun k => (lb (vs.val.getD m default) k : F)
            let y := fun k => (lb (vals.val.getD m default) k : F)
            extMulF x y 0 = 1 ∧ extMulF x y 1 = 0 ∧ extMulF x y 2 = 0 ∧ extMulF x y 3 = 0
        have hloop1 : ∃ vs, loop (fun s => baby_bear.BabyBearExt4.batch_inv_loop1.body sc2 s.1 s.2.1 s.2.2)
            (vals, UScalar.cast .U64 v, n) = .ok vs ∧ P1 vs := by
          refine loop_spec _ I1 P1 ?_ ?_ N (vals, UScalar.cast .U64 v, n)
            ⟨hn, le_of_eq hn, rfl, by rw [cast64]; exact bv, by rw [cast64, hn, ← vacc, ← hacc32]; exact vv,
              fun _ _ => rfl, fun m hm hlt => by omega⟩
          · rintro q ⟨vs, inv_acc, j⟩ ⟨hj, hle, hvsl, hinv, vinv, hlo, hhi⟩
            have hpos : j > 0#usize := by change 0 < j.val; omega
            have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = q := by
              rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = q; omega
            have hqN : q < N := by omega
            set scq := sc2.val.getD q default
            obtain ⟨hscq, Fn0q, Fn1q, Fprefq, Fnmq⟩ := hpref q hqN
            have hscq' : Canon scq := hscq
            have Bn0q := hscq' 0 (by omega); have Bn1q := hscq' 1 (by omega)
            have Bprefq := hscq' 2 (by omega); have Bnmq := hscq' 3 (by omega)
            have hcur_eq : vs.val.getD q default = vals.val.getD q default := hlo q (by omega)
            set a := vs.val.getD q default
            have ha : Canon a := by rw [show a = vals.val.getD q default from hcur_eq]; exact hv q hqN
            have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
            have := pb Bprefq hinv; have := pb hinv Bnmq
            set inv : U64 := umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (scq.val.getD 2 default)) inv_acc) (UScalar.cast .U64 baby_bear.P)
            set inv_acc1 : U64 := umod (core.num.U64.wrapping_mul inv_acc (UScalar.cast .U64 (scq.val.getD 3 default))) (UScalar.cast .U64 baby_bear.P)
            have hinv_eq : inv.val = lb scq 2 * inv_acc.val % p := by simp only [inv]; natify; unwrap; all_goals omg
            have Binv : inv.val < p := by rw [hinv_eq]; exact Nat.mod_lt _ (by decide)
            have hinv1_eq : inv_acc1.val = inv_acc.val * lb scq 3 % p := by simp only [inv_acc1]; natify; unwrap; all_goals omg
            have Binv1 : inv_acc1.val < p := by rw [hinv1_eq]; exact Nat.mod_lt _ (by decide)
            have := pb Bn0q Binv
            have h_nn1_inv : (p - lb scq 1) * inv.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
            set d0 : U64 := umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (scq.val.getD 0 default)) inv) (UScalar.cast .U64 baby_bear.P)
            set nn1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (scq.val.getD 1 default))
            have hnn1 : nn1.val = p - lb scq 1 := by simp only [nn1]; natify; omg
            set d1 : U64 := umod (core.num.U64.wrapping_mul nn1 inv) (UScalar.cast .U64 baby_bear.P)
            have hd0 : d0.val = lb scq 0 * inv.val % p := by simp only [d0]; natify; unwrap; all_goals omg
            have hd1 : d1.val = (p - lb scq 1) * inv.val % p := by simp only [d1]; natify; rw [hnn1]; unwrap; all_goals omg
            have Bd0 : d0.val < p := by rw [hd0]; exact Nat.mod_lt _ (by decide)
            have Bd1 : d1.val < p := by rw [hd1]; exact Nat.mod_lt _ (by decide)
            set wd1 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 d1) (UScalar.cast .U64 baby_bear.P)
            have hwd1 : wd1.val = 11 * d1.val % p := by simp only [wd1]; natify; unwrap; all_goals omg
            have Bwd1 : wd1.val < p := by rw [hwd1]; exact Nat.mod_lt _ (by decide)
            set na1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (a.val.getD 1 default))
            set na3 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (a.val.getD 3 default))
            have hna1 : na1.val = p - lb a 1 := by simp only [na1]; natify; omg
            have hna3 : na3.val = p - lb a 3 := by simp only [na3]; natify; omg
            have := pb A0 Bd0; have := pb A2 Bwd1; have := pb A0 Bd1; have := pb A2 Bd0
            have h_na1_d0 : (p - lb a 1) * d0.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
            have h_na3_wd1 : (p - lb a 3) * wd1.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
            have h_na1_d1 : (p - lb a 1) * d1.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
            have h_na3_d0 : (p - lb a 3) * d0.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
            set out_q : baby_bear.BabyBearExt4 := Array.make 4#usize [
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d0) (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wd1)) (UScalar.cast .U64 baby_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d0) (core.num.U64.wrapping_mul na3 wd1)) (UScalar.cast .U64 baby_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d1) (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) d0)) (UScalar.cast .U64 baby_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d1) (core.num.U64.wrapping_mul na3 d0)) (UScalar.cast .U64 baby_bear.P))]
            obtain ⟨vs', hupd, hvs'⟩ := slice_update_ok vs (core.num.Usize.wrapping_sub j 1#usize) out_q (by rw [hj1]; omega)
            unfold baby_bear.BabyBearExt4.batch_inv_loop1.body
            simp only [hpos, ↓reduceIte, lift, bind_ok,
              slice_idx_k sc2 _ q hj1 (by omega), slice_idx_k vs _ q hj1 (by omega),
              ix0, ix1, ix2, ix3, P64_ok, remP]
            dsimp only [out_q, d0, d1, nn1, wd1, inv, na1, na3, scq, a] at hupd
            rw [hupd]; simp only [bind_ok]
            have hprod_step : (∏ m ∈ Finset.range (q + 1), extNormF (vals.val.getD m default)) =
                (∏ m ∈ Finset.range q, extNormF (vals.val.getD m default)) * extNormF (vals.val.getD q default) :=
              Finset.prod_range_succ _ q
            rw [hj, hprod_step] at vinv
            have Finv_norm : (inv.val : F) * extNormF (vals.val.getD q default) = 1 := by
              rw [hinv_eq, ZMod.natCast_mod, Nat.cast_mul, Fprefq]; linear_combination vinv
            have Fna1 : ((p - lb a 1 : ℕ) : F) = -(lb a 1 : F) := by rw [Nat.cast_sub A1.le, ZMod.natCast_self]; ring
            have Fna3 : ((p - lb a 3 : ℕ) : F) = -(lb a 3 : F) := by rw [Nat.cast_sub A3.le, ZMod.natCast_self]; ring
            have Fnn1q : ((p - lb scq 1 : ℕ) : F) = -(lb scq 1 : F) := by rw [Nat.cast_sub Bn1q.le, ZMod.natCast_self]; ring
            have Fd0 : (d0.val : F) = n0F a * inv.val := by rw [hd0, ZMod.natCast_mod, Nat.cast_mul, Fn0q, hcur_eq]
            have Fd1 : (d1.val : F) = -(n1F a) * inv.val := by rw [hd1, ZMod.natCast_mod, Nat.cast_mul, Fnn1q, Fn1q, hcur_eq]
            have Fwd1 : (wd1.val : F) = 11 * (d1.val : F) := by rw [hwd1]; tofield
            have Fc0 : (lb out_q 0 : F) = (lb a 0 : F) * d0.val + 11 * (lb a 2 : F) * d1.val := by
              simp only [out_q, lb0]
              apply nat_to_field (m := (lb a 0 * d0.val + lb a 2 * wd1.val) % p)
              · natify; unwrap; all_goals omg
              · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Fwd1]; ring
            have Fc1 : (lb out_q 1 : F) = -((lb a 1 : F) * d0.val + 11 * (lb a 3 : F) * d1.val) := by
              simp only [out_q, lb1]
              apply nat_to_field (m := ((p - lb a 1) * d0.val + (p - lb a 3) * wd1.val) % p)
              · natify; rw [hna1, hna3]; unwrap; all_goals omg
              · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Fna1, Fna3, Fwd1]; ring
            have Fc2 : (lb out_q 2 : F) = (lb a 0 : F) * d1.val + (lb a 2 : F) * d0.val := by
              simp only [out_q, lb2]
              apply nat_to_field (m := (lb a 0 * d1.val + lb a 2 * d0.val) % p)
              · natify; unwrap; all_goals omg
              · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
            have Fc3 : (lb out_q 3 : F) = -((lb a 1 : F) * d1.val + (lb a 3 : F) * d0.val) := by
              simp only [out_q, lb3]
              apply nat_to_field (m := ((p - lb a 1) * d1.val + (p - lb a 3) * d0.val) % p)
              · natify; rw [hna1, hna3]; unwrap; all_goals omg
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
                refine ⟨canon_make _ _ _ _ (by natify; exact canon_lt _) (by natify; exact canon_lt _)
                  (by natify; exact canon_lt _) (by natify; exact canon_lt _), ?_⟩
                simp only [extMulF, hW, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
                  show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                  show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Fc0, Fc1, Fc2, Fc3, Fd0, Fd1, show a = vals.val.getD m default from hcur_eq]
                simp only [n0F, n1F, extNormF] at Finv_norm ⊢
                refine ⟨by linear_combination Finv_norm, by ring, by ring, by ring⟩
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmq)]
                exact hhi m (by omega) hlt
          · rintro ⟨vs, inv_acc, j⟩ ⟨hj, _, hvsl, _, _, _, hhi⟩
            have hnpos : ¬ j > 0#usize := by change ¬ 0 < j.val; omega
            unfold baby_bear.BabyBearExt4.batch_inv_loop1.body
            simp only [hnpos, ↓reduceIte]
            exact ⟨vs, rfl, hvsl, fun m hm => hhi m (by omega) hm⟩
        obtain ⟨vals1, hl1, hv1_len, hv1_inv⟩ := hloop1
        rw [hl1, bind_ok]
        exact ⟨true, vals1, bk sc2, rfl, ⟨fun _ => Or.inr ⟨by omega, hall_nz⟩, fun _ => rfl⟩,
          (fun h => by cases h), fun _ => ⟨hv1_len, hv1_inv⟩⟩

/-- Horner evaluation of an extension-field polynomial `coeffs[0] + x * (coeffs[1] + ...)` in `F^4`. -/
def extHorner (coeffs : List baby_bear.BabyBearExt4) (x : ℕ → F) : ℕ → F
  | k => match coeffs with
    | [] => 0
    | c :: cs => extMulF (extHorner cs x) x k + (lb c k : F)

/-- **`BabyBearExt4::eval_poly`**: evaluates `coeffs` at `x` by Horner's rule in `F[X] / (X^4 - 11)`,
returning a canonical element without panicking or overflowing. -/
theorem ext_eval_poly_correct (coeffs : Slice baby_bear.BabyBearExt4) (x : baby_bear.BabyBearExt4)
    (hc : ∀ i < coeffs.val.length, Canon (coeffs.val.getD i default)) (hx : Canon x) :
    ∃ r, baby_bear.BabyBearExt4.eval_poly coeffs x = .ok r ∧ Canon r ∧
      ∀ k < 4, (lb r k : F) = extHorner coeffs.val (fun m => (lb x m : F)) k := by
  have hp : p = 2013265921 := rfl
  have hW : W = 11 := rfl
  have B0 := hx 0 (by omega); have B1 := hx 1 (by omega); have B2 := hx 2 (by omega); have B3 := hx 3 (by omega)
  let xf : ℕ → F := fun m => (lb x m : F)
  unfold baby_bear.BabyBearExt4.eval_poly baby_bear.BabyBearExt4.eval_poly_loop
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  set b0 : U64 := UScalar.cast .U64 (x.val.getD 0 default)
  set b1 : U64 := UScalar.cast .U64 (x.val.getD 1 default)
  set b2 : U64 := UScalar.cast .U64 (x.val.getD 2 default)
  set b3 : U64 := UScalar.cast .U64 (x.val.getD 3 default)
  set wb1 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 b1) (UScalar.cast .U64 baby_bear.P)
  set wb2 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 b2) (UScalar.cast .U64 baby_bear.P)
  set wb3 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 b3) (UScalar.cast .U64 baby_bear.P)
  have hb0 : b0.val = lb x 0 := cast64 _
  have hb1 : b1.val = lb x 1 := cast64 _
  have hb2 : b2.val = lb x 2 := cast64 _
  have hb3 : b3.val = lb x 3 := cast64 _
  have Bb0 : b0.val < p := by rw [hb0]; exact B0
  have Bb1 : b1.val < p := by rw [hb1]; exact B1
  have Bb2 : b2.val < p := by rw [hb2]; exact B2
  have Bb3 : b3.val < p := by rw [hb3]; exact B3
  have hwb1 : wb1.val = 11 * lb x 1 % p := by simp only [wb1, b1]; natify; unwrap; all_goals omg
  have hwb2 : wb2.val = 11 * lb x 2 % p := by simp only [wb2, b2]; natify; unwrap; all_goals omg
  have hwb3 : wb3.val = 11 * lb x 3 % p := by simp only [wb3, b3]; natify; unwrap; all_goals omg
  have Bwb1 : wb1.val < p := by rw [hwb1]; exact Nat.mod_lt _ (by decide)
  have Bwb2 : wb2.val < p := by rw [hwb2]; exact Nat.mod_lt _ (by decide)
  have Bwb3 : wb3.val < p := by rw [hwb3]; exact Nat.mod_lt _ (by decide)
  have Fwb1 : (wb1.val : F) = 11 * xf 1 := by rw [hwb1]; tofield
  have Fwb2 : (wb2.val : F) = 11 * xf 2 := by rw [hwb2]; tofield
  have Fwb3 : (wb3.val : F) = 11 * xf 3 := by rw [hwb3]; tofield
  let I : ℕ → (U64 × U64 × U64 × U64 × Usize) → Prop := fun q s =>
    let (a0, a1, a2, a3, i) := s
    i.val = q ∧ q ≤ coeffs.val.length ∧ a0.val < p ∧ a1.val < p ∧ a2.val < p ∧ a3.val < p ∧
    (a0.val : F) = extHorner (coeffs.val.drop q) xf 0 ∧
    (a1.val : F) = extHorner (coeffs.val.drop q) xf 1 ∧
    (a2.val : F) = extHorner (coeffs.val.drop q) xf 2 ∧
    (a3.val : F) = extHorner (coeffs.val.drop q) xf 3
  let Q : (U64 × U64 × U64 × U64) → Prop := fun s =>
    let (a0, a1, a2, a3) := s
    a0.val < p ∧ a1.val < p ∧ a2.val < p ∧ a3.val < p ∧
    (a0.val : F) = extHorner coeffs.val xf 0 ∧
    (a1.val : F) = extHorner coeffs.val xf 1 ∧
    (a2.val : F) = extHorner coeffs.val xf 2 ∧
    (a3.val : F) = extHorner coeffs.val xf 3
  have hloop : ∃ y, loop (fun s => baby_bear.BabyBearExt4.eval_poly_loop.body (UScalar.cast .U64 baby_bear.P) coeffs b0 b1 b2 b3 wb1 wb2 wb3 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
      (0#u64, 0#u64, 0#u64, 0#u64, Slice.len coeffs) = .ok y ∧ Q y := by
    refine loop_spec _ I Q ?_ ?_ coeffs.val.length (0#u64, 0#u64, 0#u64, 0#u64, Slice.len coeffs)
      ⟨by simp [Slice.length], le_refl _, by decide, by decide, by decide, by decide,
        by simp [extHorner], by simp [extHorner], by simp [extHorner], by simp [extHorner]⟩
    · rintro q ⟨a0, a1, a2, a3, i⟩ ⟨hi, hle, ha0, ha1, ha2, ha3, va0, va1, va2, va3⟩
      have hpos : i > 0#usize := by change 0 < i.val; omega
      have hi1 : (core.num.Usize.wrapping_sub i 1#usize).val = q := by
        rw [sub_usize_val (by change 1 ≤ i.val; omega)]; change i.val - 1 = q; omega
      have hqlt : q < coeffs.val.length := by omega
      set d := coeffs.val.getD q default
      have hd := hc q hqlt
      have D0 := hd 0 (by omega); have D1 := hd 1 (by omega); have D2 := hd 2 (by omega); have D3 := hd 3 (by omega)
      have := pb ha0 Bb0; have := pb ha1 Bwb3; have := pb ha2 Bwb2; have := pb ha3 Bwb1
      have := pb ha0 Bb1; have := pb ha1 Bb0; have := pb ha2 Bwb3; have := pb ha3 Bwb2
      have := pb ha0 Bb2; have := pb ha1 Bb1; have := pb ha2 Bb0; have := pb ha3 Bwb3
      have := pb ha0 Bb3; have := pb ha1 Bb2; have := pb ha2 Bb1; have := pb ha3 Bb0
      unfold baby_bear.BabyBearExt4.eval_poly_loop.body
      simp only [hpos, ↓reduceIte, lift, bind_ok, slice_idx_k coeffs _ q hi1 hqlt, ix0, ix1, ix2, ix3, remP]
      have hdrop_cons : coeffs.val.drop q = d :: coeffs.val.drop (q + 1) := by
        rw [List.drop_eq_getElem_cons hqlt]
        congr 1; simp only [d, List.getD_eq_getElem _ _ hqlt]
      refine ⟨_, rfl, hi1, by omega, by natify; omg, by natify; omg, by natify; omg, by natify; omg, ?_, ?_, ?_, ?_⟩
      · rw [hdrop_cons, extHorner, extMulF, ite_eq_left rfl, ← va0, ← va1, ← va2, ← va3]
        apply nat_to_field (m := (a0.val * b0.val + a1.val * wb3.val + a2.val * wb2.val + a3.val * wb1.val + lb d 0) % p)
        · dsimp only [d]; natify; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hb0, Fwb3, Fwb2, Fwb1, hW]; simp only [xf]; ring
      · rw [hdrop_cons, extHorner, extMulF, ite_eq_right (by decide), ite_eq_left rfl, ← va0, ← va1, ← va2, ← va3]
        apply nat_to_field (m := (a0.val * b1.val + a1.val * b0.val + a2.val * wb3.val + a3.val * wb2.val + lb d 1) % p)
        · dsimp only [d]; natify; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hb0, hb1, Fwb3, Fwb2, hW]; simp only [xf]; ring
      · rw [hdrop_cons, extHorner, extMulF, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ← va0, ← va1, ← va2, ← va3]
        apply nat_to_field (m := (a0.val * b2.val + a1.val * b1.val + a2.val * b0.val + a3.val * wb3.val + lb d 2) % p)
        · dsimp only [d]; natify; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hb0, hb1, hb2, Fwb3, hW]; simp only [xf]; ring
      · rw [hdrop_cons, extHorner, extMulF, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ← va0, ← va1, ← va2, ← va3]
        apply nat_to_field (m := (a0.val * b3.val + a1.val * b2.val + a2.val * b1.val + a3.val * b0.val + lb d 3) % p)
        · dsimp only [d]; natify; unwrap; all_goals omg
        · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hb0, hb1, hb2, hb3]
    · rintro ⟨a0, a1, a2, a3, i⟩ ⟨hi, _, ha0, ha1, ha2, ha3, va0, va1, va2, va3⟩
      have hnpos : ¬ i > 0#usize := by change ¬ 0 < i.val; omega
      unfold baby_bear.BabyBearExt4.eval_poly_loop.body
      simp only [hnpos, ↓reduceIte]
      exact ⟨(a0, a1, a2, a3), rfl, ha0, ha1, ha2, ha3, by simpa using va0, by simpa using va1, by simpa using va2, by simpa using va3⟩
  obtain ⟨⟨r0, r1, r2, r3⟩, hl, hr0, hr1, hr2, hr3, vr0, vr1, vr2, vr3⟩ := hloop
  rw [hl]; simp only [bind_ok, lift]
  refine ⟨_, rfl, canon_make _ _ _ _
    (by rw [cast32 (lt_trans hr0 (by decide))]; exact hr0)
    (by rw [cast32 (lt_trans hr1 (by decide))]; exact hr1)
    (by rw [cast32 (lt_trans hr2 (by decide))]; exact hr2)
    (by rw [cast32 (lt_trans hr3 (by decide))]; exact hr3), ?_⟩
  intro k hk; interval_cases k
  · rw [lb0, cast32 (lt_trans hr0 (by decide))]; exact vr0
  · rw [lb1, cast32 (lt_trans hr1 (by decide))]; exact vr1
  · rw [lb2, cast32 (lt_trans hr2 (by decide))]; exact vr2
  · rw [lb3, cast32 (lt_trans hr3 (by decide))]; exact vr3

#print axioms batch_inv_correct
#print axioms eval_poly_correct
#print axioms ext_dot_base_correct
#print axioms ext_dot_product_correct
#print axioms ext_batch_inv_correct
#print axioms ext_eval_poly_correct

/-! ## Wide base operations, out-of-place batch inversion, and `BabyBearExt4Wide` -/

/-- **`BabyBear::add_wide`** computes `(a + b) mod p` on canonical `u64` inputs. -/
theorem add_wide_correct (a b : U64) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : U64, baby_bear.BabyBear.add_wide a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val + b.val := by
  unfold baby_bear.BabyBear.add_wide
  simp only [P64_ok, remP, lift, bind_ok]
  refine ⟨_, rfl, by natify; omg, ?_⟩
  have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) (UScalar.cast .U64 baby_bear.P))
      (UScalar.cast .U64 baby_bear.P)).val = (a.val + b.val + p) % p := by natify; unwrap; all_goals omg
  rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- **`BabyBear::sub_wide`** computes `(a - b) mod p` on canonical `u64` inputs. -/
theorem sub_wide_correct (a b : U64) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : U64, baby_bear.BabyBear.sub_wide a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val - b.val := by
  unfold baby_bear.BabyBear.sub_wide
  simp only [P64_ok, remP, lift, bind_ok]
  have h2p : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 baby_bear.P)).val = 2 * p := by
    rw [U64.wrapping_mul_val_eq, size64, P64_val]; change (2 * p) % 2 ^ 64 = 2 * p; omg
  refine ⟨_, rfl, by natify; omg, ?_⟩
  have e : (umod (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a (U64.wrapping_mul 2#u64 (UScalar.cast .U64 baby_bear.P))) b)
      (UScalar.cast .U64 baby_bear.P)).val = (a.val + (2 * p - b.val)) % p := by
    natify; rw [h2p]; omg
  rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omg), Nat.cast_mul, Nat.cast_ofNat,
    ZMod.natCast_self]; ring

/-- **`BabyBear::mul_wide`** computes `(a * b) mod p` on canonical `u64` inputs. -/
theorem mul_wide_correct (a b : U64) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : U64, baby_bear.BabyBear.mul_wide a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val * b.val := by
  unfold baby_bear.BabyBear.mul_wide
  simp only [P64_ok, remP, lift, bind_ok]
  have := pb ha hb
  refine ⟨_, rfl, by natify; omg, ?_⟩
  have e : (umod (core.num.U64.wrapping_mul a b) (UScalar.cast .U64 baby_bear.P)).val = (a.val * b.val) % p := by
    natify; unwrap; all_goals omg
  rw [e]; tofield

/-- **`BabyBearExt4::batch_inv_into`**: writes inverses of `xs` into `out`, returning `true` iff
`out.len == xs.len` and every entry of `xs` is nonzero. -/
theorem ext_batch_inv_into_correct (xs out : Slice baby_bear.BabyBearExt4)
    (hv : ∀ i < xs.val.length, Canon (xs.val.getD i default)) :
    ∃ (okb : Bool) (out' : Slice baby_bear.BabyBearExt4),
      baby_bear.BabyBearExt4.batch_inv_into xs out = .ok (okb, out') ∧
      out'.val.length = out.val.length ∧
      (okb = true ↔ out.val.length = xs.val.length ∧
        ∀ i < xs.val.length, ¬ ∀ k < 4, lb (xs.val.getD i default) k = 0) ∧
      (okb = true → ∀ i < xs.val.length, Canon (out'.val.getD i default) ∧
        let x := fun k => (lb (out'.val.getD i default) k : F)
        let y := fun k => (lb (xs.val.getD i default) k : F)
        extMulF x y 0 = 1 ∧ extMulF x y 1 = 0 ∧ extMulF x y 2 = 0 ∧ extMulF x y 3 = 0) := by
  have hp : p = 2013265921 := rfl
  have hW : W = 11 := rfl
  let N := xs.val.length
  let n : Usize := Slice.len xs
  have hn : n.val = N := by simp [n, Slice.len_val, Slice.length, N]
  have hnorm_zero_iff : ∀ (a : baby_bear.BabyBearExt4), Canon a → (extNormF a = 0 ↔ ∀ k < 4, lb a k = 0) := by
    intro a ha
    constructor
    · intro h0 k hk
      obtain ⟨z0, z1, z2, z3⟩ := norm_zero _ _ _ _ h0
      interval_cases k
      · exact val_zero (ha 0 (by omega)) z0
      · exact val_zero (ha 1 (by omega)) z1
      · exact val_zero (ha 2 (by omega)) z2
      · exact val_zero (ha 3 (by omega)) z3
    · intro hz
      unfold extNormF; dsimp only
      rw [hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]; simp
  unfold baby_bear.BabyBearExt4.batch_inv_into baby_bear.BabyBearExt4.batch_inv_into_loop0 baby_bear.BabyBearExt4.batch_inv_into_loop1
  by_cases hlen : (Slice.len out != Slice.len xs) = true
  · have hneq : out.val.length ≠ N := by
      intro e; exact (bne_iff_ne.mp hlen) (UScalar.eq_of_val_eq (by simp [Slice.len_val, Slice.length, N, e]))
    simp only [hlen, ↓reduceIte]
    exact ⟨false, out, rfl, rfl, ⟨(fun h => by cases h), fun h => absurd h.1 hneq⟩, fun h => by cases h⟩
  · have hlen_eq : out.val.length = N := by
      have h : Slice.len out = Slice.len xs := by by_contra hc; exact hlen (bne_iff_ne.mpr hc)
      have hv' := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length, N] using hv'
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : N = 0
    · have hn0 : Slice.len xs = 0#usize := UScalar.eq_of_val_eq (by simp [Slice.len_val, Slice.length, N, h0])
      simp only [hn0, ↓reduceIte]
      exact ⟨true, out, rfl, rfl, ⟨fun _ => ⟨hlen_eq, fun i hi => by omega⟩, fun _ => rfl⟩, fun _ i hi => by omega⟩
    · have hn0 : ¬ (Slice.len xs = 0#usize) := fun h => h0 (by have := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length, N] using this)
      simp only [hn0, ↓reduceIte]
      let n0F : baby_bear.BabyBearExt4 → F := fun a =>
        (lb a 0 : F) ^ 2 + 11 * (lb a 2 : F) ^ 2 - 11 * ((lb a 1 : F) * (lb a 3 : F) + (lb a 1 : F) * (lb a 3 : F))
      let n1F : baby_bear.BabyBearExt4 → F := fun a =>
        (lb a 0 : F) * (lb a 2 : F) + (lb a 0 : F) * (lb a 2 : F) - (lb a 1 : F) ^ 2 - 11 * (lb a 3 : F) ^ 2
      let I0 : ℕ → (Slice baby_bear.BabyBearExt4 × U64 × Usize) → Prop := fun q s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ q = N - i.val ∧ sc.val.length = N ∧ acc.val < p ∧
        (acc.val : F) = ∏ m ∈ Finset.range i.val, extNormF (xs.val.getD m default) ∧
        ∀ m < i.val, Canon (sc.val.getD m default) ∧
          (lb (sc.val.getD m default) 0 : F) = n0F (xs.val.getD m default) ∧
          (lb (sc.val.getD m default) 1 : F) = n1F (xs.val.getD m default) ∧
          (lb (sc.val.getD m default) 2 : F) = ∏ t ∈ Finset.range m, extNormF (xs.val.getD t default) ∧
          (lb (sc.val.getD m default) 3 : F) = extNormF (xs.val.getD m default)
      let P0 : (Slice baby_bear.BabyBearExt4 × U64) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ acc.val < p ∧
        (acc.val : F) = ∏ m ∈ Finset.range N, extNormF (xs.val.getD m default) ∧
        ∀ m < N, Canon (sc.val.getD m default) ∧
          (lb (sc.val.getD m default) 0 : F) = n0F (xs.val.getD m default) ∧
          (lb (sc.val.getD m default) 1 : F) = n1F (xs.val.getD m default) ∧
          (lb (sc.val.getD m default) 2 : F) = ∏ t ∈ Finset.range m, extNormF (xs.val.getD t default) ∧
          (lb (sc.val.getD m default) 3 : F) = extNormF (xs.val.getD m default)
      have hloop0 : ∃ y, loop (fun s => baby_bear.BabyBearExt4.batch_inv_into_loop0.body xs n s.1 s.2.1 s.2.2) (out, 1#u64, 0#usize) = .ok y ∧ P0 y := by
        refine loop_spec _ I0 P0 ?_ ?_ N (out, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, hlen_eq, by decide, by simp, fun m hm => by change m < 0 at hm; omega⟩
        · rintro q ⟨sc, acc, i⟩ ⟨hle, hq, hsl, hacc, vacc, hpref⟩
          have hi : i < n := by change i.val < n.val; rw [hn]; omega
          have hiN : i.val < N := by omega
          set a := xs.val.getD i.val default
          have ha : Canon a := hv i.val hiN
          have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
          set wa2 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 (UScalar.cast .U64 (a.val.getD 2 default))) (UScalar.cast .U64 baby_bear.P)
          set wa3 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 (UScalar.cast .U64 (a.val.getD 3 default))) (UScalar.cast .U64 baby_bear.P)
          set na1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (a.val.getD 1 default))
          set na3 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (a.val.getD 3 default))
          have hwa2 : wa2.val = 11 * lb a 2 % p := by simp only [wa2]; natify; unwrap; all_goals omg
          have hwa3 : wa3.val = 11 * lb a 3 % p := by simp only [wa3]; natify; unwrap; all_goals omg
          have Bwa2 : wa2.val < p := by rw [hwa2]; exact Nat.mod_lt _ (by decide)
          have Bwa3 : wa3.val < p := by rw [hwa3]; exact Nat.mod_lt _ (by decide)
          have hna1 : na1.val = p - lb a 1 := by simp only [na1]; natify; omg
          have hna3 : na3.val = p - lb a 3 := by simp only [na3]; natify; omg
          have sh_na1 : (U64.wrapping_shl na1 1#u32).val = 2 * (p - lb a 1) := by rw [dbl64 (by rw [hna1]; omg), hna1]
          have sh_a0 : (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32).val = 2 * lb a 0 := by
            rw [dbl64 (by natify; omg)]; natify
          have := pb A0 A0; have := pb A2 Bwa2
          have q_na1_wa3 : 2 * (p - lb a 1) * wa3.val ≤ 2 * p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
          have q_a0_a2 : 2 * lb a 0 * lb a 2 ≤ 2 * (p - 1) * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
          have q_na1_a1 : (p - lb a 1) * lb a 1 ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
          have q_na3_wa3 : (p - lb a 3) * wa3.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
          set n0 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) (UScalar.cast .U64 (a.val.getD 0 default)))
            (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wa2))
            (core.num.U64.wrapping_mul (U64.wrapping_shl na1 1#u32) wa3)) (UScalar.cast .U64 baby_bear.P)
          set n1 : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
            (core.num.U64.wrapping_mul (U64.wrapping_shl (UScalar.cast .U64 (a.val.getD 0 default)) 1#u32) (UScalar.cast .U64 (a.val.getD 2 default)))
            (core.num.U64.wrapping_mul na1 (UScalar.cast .U64 (a.val.getD 1 default))))
            (core.num.U64.wrapping_mul na3 wa3)) (UScalar.cast .U64 baby_bear.P)
          have hn0_eq : n0.val = (lb a 0 * lb a 0 + lb a 2 * wa2.val + 2 * (p - lb a 1) * wa3.val) % p := by
            simp only [n0]; natify; rw [sh_na1]; unwrap; all_goals omg
          have hn1_eq : n1.val = (2 * lb a 0 * lb a 2 + (p - lb a 1) * lb a 1 + (p - lb a 3) * wa3.val) % p := by
            simp only [n1]; natify; rw [sh_a0, hna1, hna3]; unwrap; all_goals omg
          have Bn0 : n0.val < p := by rw [hn0_eq]; exact Nat.mod_lt _ (by decide)
          have Bn1 : n1.val < p := by rw [hn1_eq]; exact Nat.mod_lt _ (by decide)
          set nn1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) n1
          have hnn1 : nn1.val = p - n1.val := by simp only [nn1]; natify; omg
          have := pb Bn0 Bn0
          have q_nn1_n1 : (p - n1.val) * n1.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
          have q_W_nn1_n1 : 11 * ((p - n1.val) * n1.val) ≤ 11 * (p * (p - 1)) := Nat.mul_le_mul_left 11 q_nn1_n1
          have hWnn1_bound : (p - n1.val) * n1.val ≤ p * p / 4 := by
            have hq : 4 * ((p - n1.val) * n1.val) ≤ p * p := by
              by_cases h2 : 2 * n1.val ≤ p
              · have heq : 4 * ((p - n1.val) * n1.val) + (p - 2 * n1.val) * (p - 2 * n1.val) = p * p := by zify [Bn1.le, h2]; ring
                omega
              · have h2' : p ≤ 2 * n1.val := by omega
                have heq : 4 * ((p - n1.val) * n1.val) + (2 * n1.val - p) * (2 * n1.val - p) = p * p := by zify [Bn1.le, h2']; ring
                omega
            omega
          set nm : U64 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n0 n0)
            (core.num.U64.wrapping_mul baby_bear.W64 (core.num.U64.wrapping_mul nn1 n1))) (UScalar.cast .U64 baby_bear.P)
          have hnm_eq : nm.val = (n0.val * n0.val + 11 * ((p - n1.val) * n1.val)) % p := by
            simp only [nm]; natify; rw [hnn1]; unwrap; all_goals omg
          have Bnm : nm.val < p := by rw [hnm_eq]; exact Nat.mod_lt _ (by decide)
          have := pb hacc Bnm
          set entry : baby_bear.BabyBearExt4 := Array.make 4#usize [UScalar.cast .U32 n0, UScalar.cast .U32 n1, UScalar.cast .U32 acc, UScalar.cast .U32 nm]
          obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i entry (by omega)
          have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
            have hnb := n.hBounds; rw [hn] at hnb
            exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
          have Fwa2 : (wa2.val : F) = 11 * (lb a 2 : F) := by rw [hwa2]; tofield
          have Fwa3 : (wa3.val : F) = 11 * (lb a 3 : F) := by rw [hwa3]; tofield
          have Fna1 : ((p - lb a 1 : ℕ) : F) = -(lb a 1 : F) := by rw [Nat.cast_sub A1.le, ZMod.natCast_self]; ring
          have Fna3 : ((p - lb a 3 : ℕ) : F) = -(lb a 3 : F) := by rw [Nat.cast_sub A3.le, ZMod.natCast_self]; ring
          have Fn0 : (n0.val : F) = n0F a := by
            rw [hn0_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul, Nat.cast_ofNat, Fwa2, Fwa3, Fna1]; simp only [n0F]; ring
          have Fn1 : (n1.val : F) = n1F a := by
            rw [hn1_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul, Nat.cast_ofNat, Fwa3, Fna1, Fna3]; simp only [n1F]; ring
          have Fnn1 : ((p - n1.val : ℕ) : F) = -(n1.val : F) := by rw [Nat.cast_sub Bn1.le, ZMod.natCast_self]; ring
          have Fnm : (nm.val : F) = extNormF a := by
            rw [hnm_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
              Fnn1, Fn0, Fn1]; simp only [n0F, n1F, extNormF]; ring
          unfold baby_bear.BabyBearExt4.batch_inv_into_loop0.body
          simp only [hi, ↓reduceIte, lift, bind_ok, slice_idx_k xs i i.val rfl hiN,
            ix0, ix1, ix2, ix3, P64_ok, remP]
          dsimp only [entry, n0, n1, nm, nn1, wa2, wa3, na1, na3, a] at hupd
          rw [hupd]; simp only [bind_ok]
          refine ⟨_, rfl, by omega, by omega, by rw [hsc', List.length_set]; exact hsl,
            by natify; omg, ?_, ?_⟩
          · rw [his, Finset.prod_range_succ, ← vacc]
            have e : (umod (core.num.U64.wrapping_mul acc nm) (UScalar.cast .U64 baby_bear.P)).val = acc.val * nm.val % p := by
              natify; unwrap; all_goals omg
            rw [e, ZMod.natCast_mod, Nat.cast_mul, Fnm]
          · intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              have c0 := cast32 (lt_trans Bn0 (by decide))
              have c1 := cast32 (lt_trans Bn1 (by decide))
              have c2 := cast32 (lt_trans hacc (by decide))
              have c3 := cast32 (lt_trans Bnm (by decide))
              refine ⟨canon_make _ _ _ _ (by omega) (by omega) (by omega) (by omega), ?_, ?_, ?_, ?_⟩
              · simp only [entry, lb0, c0]; exact Fn0
              · simp only [entry, lb1, c1]; exact Fn1
              · simp only [entry, lb2, c2]; exact vacc
              · simp only [entry, lb3, c3]; exact Fnm
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]
              exact hpref m (by omega)
        · rintro ⟨sc, acc, i⟩ ⟨hle, hq, hsl, hacc, vacc, hpref⟩
          have hi : ¬ (i < n) := by change ¬ i.val < n.val; rw [hn]; omega
          unfold baby_bear.BabyBearExt4.batch_inv_into_loop0.body
          simp only [hi, ↓reduceIte]
          have hiN : i.val = N := by omega
          exact ⟨(sc, acc), rfl, hsl, hacc, by rwa [hiN] at vacc, by simpa [hiN] using hpref⟩
      obtain ⟨⟨out1, acc⟩, hl0, hout1_len, hacc_lt, vacc, hpref⟩ := hloop0
      have hacc32 : (UScalar.cast .U32 acc).val = acc.val := cast32 (lt_trans hacc_lt (by decide))
      have hinv_all := try_inv_correct (UScalar.cast .U32 acc) (by rw [hacc32]; exact hacc_lt)
      change ∃ okb out', (do
        let (out1, acc) ← loop (fun s => baby_bear.BabyBearExt4.batch_inv_into_loop0.body xs n s.1 s.2.1 s.2.2) (out, 1#u64, 0#usize)
        let i1 ← lift (UScalar.cast .U32 acc)
        let o ← baby_bear.BabyBear.try_inv i1
        match o with
        | none => ok (false, out1)
        | some v =>
          let inv_acc ← lift (UScalar.cast .U64 v)
          let out2 ← loop (fun s => baby_bear.BabyBearExt4.batch_inv_into_loop1.body xs s.1 s.2.1 s.2.2) (out1, inv_acc, n)
          ok (true, out2)) = ok (okb, out') ∧ _
      rw [hl0, bind_ok]; simp only [lift, bind_ok]
      change ∃ okb out', (do
        let o ← baby_bear.BabyBear.try_inv (UScalar.cast .U32 acc)
        match o with
        | none => ok (false, out1)
        | some v =>
          let out2 ← loop (fun s => baby_bear.BabyBearExt4.batch_inv_into_loop1.body xs s.1 s.2.1 s.2.2) (out1, UScalar.cast .U64 v, n)
          ok (true, out2)) = ok (okb, out') ∧ _
      by_cases hacc0 : acc.val = 0
      · have hnone : baby_bear.BabyBear.try_inv (UScalar.cast .U32 acc) = .ok none := hinv_all.1 (by rw [hacc32]; exact hacc0)
        rw [hnone, bind_ok]
        have hex0 : ∃ m < N, ∀ k < 4, lb (xs.val.getD m default) k = 0 := by
          have hp0 : (∏ m ∈ Finset.range N, extNormF (xs.val.getD m default)) = 0 := by rw [← vacc, hacc0]; rfl
          obtain ⟨m, hm, hm0⟩ := prod_eq_zero_iff.mp hp0
          exact ⟨m, hm, (hnorm_zero_iff _ (hv m hm)).mp hm0⟩
        refine ⟨false, out1, rfl, by omega, ?_, fun h => by cases h⟩
        constructor
        · intro h; cases h
        · rintro ⟨_, hnz⟩; obtain ⟨m, hm, hm0⟩ := hex0; exact absurd hm0 (hnz m hm)
      · obtain ⟨v, hv_ok, bv, vv⟩ := hinv_all.2 (by rw [hacc32]; exact hacc0)
        rw [hv_ok, bind_ok]
        have hall_nz : ∀ m < N, ¬ ∀ k < 4, lb (xs.val.getD m default) k = 0 := by
          intro m hm hm0
          have hp0 : (∏ t ∈ Finset.range N, extNormF (xs.val.getD t default)) = 0 :=
            prod_eq_zero_iff.mpr ⟨m, hm, (hnorm_zero_iff _ (hv m hm)).mpr hm0⟩
          rw [← vacc] at hp0
          exact hacc0 (val_zero hacc_lt hp0)
        let I1 : ℕ → (Slice baby_bear.BabyBearExt4 × U64 × Usize) → Prop := fun q s =>
          let (os, inv_acc, j) := s
          j.val = q ∧ q ≤ N ∧ os.val.length = N ∧ inv_acc.val < p ∧
          (inv_acc.val : F) * (∏ m ∈ Finset.range j.val, extNormF (xs.val.getD m default)) = 1 ∧
          (∀ m < j.val, Canon (os.val.getD m default) ∧
            (lb (os.val.getD m default) 0 : F) = n0F (xs.val.getD m default) ∧
            (lb (os.val.getD m default) 1 : F) = n1F (xs.val.getD m default) ∧
            (lb (os.val.getD m default) 2 : F) = ∏ t ∈ Finset.range m, extNormF (xs.val.getD t default) ∧
            (lb (os.val.getD m default) 3 : F) = extNormF (xs.val.getD m default)) ∧
          (∀ m, j.val ≤ m → m < N → Canon (os.val.getD m default) ∧
            let x := fun k => (lb (os.val.getD m default) k : F)
            let y := fun k => (lb (xs.val.getD m default) k : F)
            extMulF x y 0 = 1 ∧ extMulF x y 1 = 0 ∧ extMulF x y 2 = 0 ∧ extMulF x y 3 = 0)
        let P1 : Slice baby_bear.BabyBearExt4 → Prop := fun os =>
          os.val.length = N ∧ ∀ m < N, Canon (os.val.getD m default) ∧
            let x := fun k => (lb (os.val.getD m default) k : F)
            let y := fun k => (lb (xs.val.getD m default) k : F)
            extMulF x y 0 = 1 ∧ extMulF x y 1 = 0 ∧ extMulF x y 2 = 0 ∧ extMulF x y 3 = 0
        have hloop1 : ∃ os, loop (fun s => baby_bear.BabyBearExt4.batch_inv_into_loop1.body xs s.1 s.2.1 s.2.2)
            (out1, UScalar.cast .U64 v, n) = .ok os ∧ P1 os := by
          refine loop_spec _ I1 P1 ?_ ?_ N (out1, UScalar.cast .U64 v, n)
            ⟨hn, le_of_eq hn, hout1_len, by rw [cast64]; exact bv, by rw [cast64, hn, ← vacc, ← hacc32]; exact vv,
              fun m hm => hpref m (by omega), fun m hm hlt => by omega⟩
          · rintro q ⟨os, inv_acc, j⟩ ⟨hj, hle, hosl, hinv, vinv, hlo, hhi⟩
            have hpos : j > 0#usize := by change 0 < j.val; omega
            have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = q := by
              rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = q; omega
            have hqN : q < N := by omega
            set scq := os.val.getD q default
            obtain ⟨hscq, Fn0q, Fn1q, Fprefq, Fnmq⟩ := hlo q (by omega)
            have hscq' : Canon scq := hscq
            have Bn0q := hscq' 0 (by omega); have Bn1q := hscq' 1 (by omega)
            have Bprefq := hscq' 2 (by omega); have Bnmq := hscq' 3 (by omega)
            set a := xs.val.getD q default
            have ha : Canon a := hv q hqN
            have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
            have := pb Bprefq hinv; have := pb hinv Bnmq
            set inv : U64 := umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (scq.val.getD 2 default)) inv_acc) (UScalar.cast .U64 baby_bear.P)
            set inv_acc1 : U64 := umod (core.num.U64.wrapping_mul inv_acc (UScalar.cast .U64 (scq.val.getD 3 default))) (UScalar.cast .U64 baby_bear.P)
            have hinv_eq : inv.val = lb scq 2 * inv_acc.val % p := by simp only [inv]; natify; unwrap; all_goals omg
            have Binv : inv.val < p := by rw [hinv_eq]; exact Nat.mod_lt _ (by decide)
            have hinv1_eq : inv_acc1.val = inv_acc.val * lb scq 3 % p := by simp only [inv_acc1]; natify; unwrap; all_goals omg
            have Binv1 : inv_acc1.val < p := by rw [hinv1_eq]; exact Nat.mod_lt _ (by decide)
            have := pb Bn0q Binv
            have h_nn1_inv : (p - lb scq 1) * inv.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
            set d0 : U64 := umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (scq.val.getD 0 default)) inv) (UScalar.cast .U64 baby_bear.P)
            set nn1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (scq.val.getD 1 default))
            have hnn1 : nn1.val = p - lb scq 1 := by simp only [nn1]; natify; omg
            set d1 : U64 := umod (core.num.U64.wrapping_mul nn1 inv) (UScalar.cast .U64 baby_bear.P)
            have hd0 : d0.val = lb scq 0 * inv.val % p := by simp only [d0]; natify; unwrap; all_goals omg
            have hd1 : d1.val = (p - lb scq 1) * inv.val % p := by simp only [d1]; natify; rw [hnn1]; unwrap; all_goals omg
            have Bd0 : d0.val < p := by rw [hd0]; exact Nat.mod_lt _ (by decide)
            have Bd1 : d1.val < p := by rw [hd1]; exact Nat.mod_lt _ (by decide)
            set wd1 : U64 := umod (core.num.U64.wrapping_mul baby_bear.W64 d1) (UScalar.cast .U64 baby_bear.P)
            have hwd1 : wd1.val = 11 * d1.val % p := by simp only [wd1]; natify; unwrap; all_goals omg
            have Bwd1 : wd1.val < p := by rw [hwd1]; exact Nat.mod_lt _ (by decide)
            set na1 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (a.val.getD 1 default))
            set na3 : U64 := core.num.U64.wrapping_sub (UScalar.cast .U64 baby_bear.P) (UScalar.cast .U64 (a.val.getD 3 default))
            have hna1 : na1.val = p - lb a 1 := by simp only [na1]; natify; omg
            have hna3 : na3.val = p - lb a 3 := by simp only [na3]; natify; omg
            have := pb A0 Bd0; have := pb A2 Bwd1; have := pb A0 Bd1; have := pb A2 Bd0
            have h_na1_d0 : (p - lb a 1) * d0.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
            have h_na3_wd1 : (p - lb a 3) * wd1.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
            have h_na1_d1 : (p - lb a 1) * d1.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
            have h_na3_d0 : (p - lb a 3) * d0.val ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
            set out_q : baby_bear.BabyBearExt4 := Array.make 4#usize [
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d0) (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) wd1)) (UScalar.cast .U64 baby_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d0) (core.num.U64.wrapping_mul na3 wd1)) (UScalar.cast .U64 baby_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 0 default)) d1) (core.num.U64.wrapping_mul (UScalar.cast .U64 (a.val.getD 2 default)) d0)) (UScalar.cast .U64 baby_bear.P)),
              UScalar.cast .U32 (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul na1 d1) (core.num.U64.wrapping_mul na3 d0)) (UScalar.cast .U64 baby_bear.P))]
            obtain ⟨os', hupd, hos'⟩ := slice_update_ok os (core.num.Usize.wrapping_sub j 1#usize) out_q (by rw [hj1]; omega)
            unfold baby_bear.BabyBearExt4.batch_inv_into_loop1.body
            simp only [hpos, ↓reduceIte, lift, bind_ok,
              slice_idx_k os _ q hj1 (by omega), slice_idx_k xs _ q hj1 (by omega),
              ix0, ix1, ix2, ix3, P64_ok, remP]
            dsimp only [out_q, d0, d1, nn1, wd1, inv, na1, na3, scq, a] at hupd
            rw [hupd]; simp only [bind_ok]
            have hprod_step : (∏ m ∈ Finset.range (q + 1), extNormF (xs.val.getD m default)) =
                (∏ m ∈ Finset.range q, extNormF (xs.val.getD m default)) * extNormF (xs.val.getD q default) :=
              Finset.prod_range_succ _ q
            rw [hj, hprod_step] at vinv
            have Finv_norm : (inv.val : F) * extNormF (xs.val.getD q default) = 1 := by
              rw [hinv_eq, ZMod.natCast_mod, Nat.cast_mul, Fprefq]; linear_combination vinv
            have Fna1 : ((p - lb a 1 : ℕ) : F) = -(lb a 1 : F) := by rw [Nat.cast_sub A1.le, ZMod.natCast_self]; ring
            have Fna3 : ((p - lb a 3 : ℕ) : F) = -(lb a 3 : F) := by rw [Nat.cast_sub A3.le, ZMod.natCast_self]; ring
            have Fnn1q : ((p - lb scq 1 : ℕ) : F) = -(lb scq 1 : F) := by rw [Nat.cast_sub Bn1q.le, ZMod.natCast_self]; ring
            have Fd0 : (d0.val : F) = n0F a * inv.val := by rw [hd0, ZMod.natCast_mod, Nat.cast_mul, Fn0q]
            have Fd1 : (d1.val : F) = -(n1F a) * inv.val := by rw [hd1, ZMod.natCast_mod, Nat.cast_mul, Fnn1q, Fn1q]
            have Fwd1 : (wd1.val : F) = 11 * (d1.val : F) := by rw [hwd1]; tofield
            have Fc0 : (lb out_q 0 : F) = (lb a 0 : F) * d0.val + 11 * (lb a 2 : F) * d1.val := by
              simp only [out_q, lb0]
              apply nat_to_field (m := (lb a 0 * d0.val + lb a 2 * wd1.val) % p)
              · natify; unwrap; all_goals omg
              · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Fwd1]; ring
            have Fc1 : (lb out_q 1 : F) = -((lb a 1 : F) * d0.val + 11 * (lb a 3 : F) * d1.val) := by
              simp only [out_q, lb1]
              apply nat_to_field (m := ((p - lb a 1) * d0.val + (p - lb a 3) * wd1.val) % p)
              · natify; rw [hna1, hna3]; unwrap; all_goals omg
              · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Fna1, Fna3, Fwd1]; ring
            have Fc2 : (lb out_q 2 : F) = (lb a 0 : F) * d1.val + (lb a 2 : F) * d0.val := by
              simp only [out_q, lb2]
              apply nat_to_field (m := (lb a 0 * d1.val + lb a 2 * d0.val) % p)
              · natify; unwrap; all_goals omg
              · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
            have Fc3 : (lb out_q 3 : F) = -((lb a 1 : F) * d1.val + (lb a 3 : F) * d0.val) := by
              simp only [out_q, lb3]
              apply nat_to_field (m := ((p - lb a 1) * d1.val + (p - lb a 3) * d0.val) % p)
              · natify; rw [hna1, hna3]; unwrap; all_goals omg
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
                refine ⟨canon_make _ _ _ _ (by natify; exact canon_lt _) (by natify; exact canon_lt _)
                  (by natify; exact canon_lt _) (by natify; exact canon_lt _), ?_⟩
                simp only [extMulF, hW, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
                  show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                  show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Fc0, Fc1, Fc2, Fc3, Fd0, Fd1]
                simp only [n0F, n1F, extNormF, a] at Finv_norm ⊢
                refine ⟨by linear_combination Finv_norm, by ring, by ring, by ring⟩
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmq)]
                exact hhi m (by omega) hlt
          · rintro ⟨os, inv_acc, j⟩ ⟨hj, _, hosl, _, _, _, hhi⟩
            have hnpos : ¬ j > 0#usize := by change ¬ 0 < j.val; omega
            unfold baby_bear.BabyBearExt4.batch_inv_into_loop1.body
            simp only [hnpos, ↓reduceIte]
            exact ⟨os, rfl, hosl, fun m hm => hhi m (by omega) hm⟩
        obtain ⟨out2, hl1, ho2_len, ho2_inv⟩ := hloop1
        dsimp only; rw [hl1, bind_ok]
        exact ⟨true, out2, rfl, by omega, ⟨fun _ => ⟨hlen_eq, hall_nz⟩, fun _ => rfl⟩, fun _ => ho2_inv⟩

/-- Limb `k` of a four-limb `u64` array (`BabyBearExt4Wide`). -/
def lbW (a : Array U64 4#usize) (k : ℕ) : ℕ := (a.val.getD k default).val
/-- Canonical wide quartic element: every `u64` limb is below `p`. -/
def CanonW (a : Array U64 4#usize) : Prop := ∀ k < 4, lbW a k < p

private theorem lbW0 (a b c d : U64) : lbW (Array.make 4#usize [a, b, c, d]) 0 = a.val := rfl
private theorem lbW1 (a b c d : U64) : lbW (Array.make 4#usize [a, b, c, d]) 1 = b.val := rfl
private theorem lbW2 (a b c d : U64) : lbW (Array.make 4#usize [a, b, c, d]) 2 = c.val := rfl
private theorem lbW3 (a b c d : U64) : lbW (Array.make 4#usize [a, b, c, d]) 3 = d.val := rfl
private theorem getD_lbW (a : Array U64 4#usize) (k : ℕ) : (a.val.getD k default).val = lbW a k := rfl

private theorem canonW_make (a b c d : U64) (ha : a.val < p) (hb : b.val < p) (hc : c.val < p) (hd : d.val < p) :
    CanonW (Array.make 4#usize [a, b, c, d]) := by
  intro k hk; interval_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem wide_new_eq (a b c d : U64) :
    baby_bear.BabyBearExt4Wide.new a b c d =
      .ok (if a.val < p ∧ b.val < p ∧ c.val < p ∧ d.val < p then some (Array.make 4#usize [a, b, c, d]) else none) := by
  unfold baby_bear.BabyBearExt4Wide.new
  simp only [P64_ok, bind_ok]
  have hlt : ∀ x : U64, (x < UScalar.cast .U64 baby_bear.P) ↔ x.val < p := fun x => by
    change x.val < (UScalar.cast .U64 baby_bear.P).val ↔ _; rw [P64_val]
  by_cases ha : a.val < p <;> by_cases hb : b.val < p <;> by_cases hc : c.val < p <;> by_cases hd : d.val < p <;>
    simp [hlt, ha, hb, hc, hd]

theorem wide_coords_eq (a : baby_bear.BabyBearExt4Wide) :
    baby_bear.BabyBearExt4Wide.coords a = .ok a := rfl

theorem wide_from_ext4_correct (a : baby_bear.BabyBearExt4) (ha : Canon a) :
    ∃ w, baby_bear.BabyBearExt4Wide.from_ext4 a = .ok w ∧ CanonW w ∧ ∀ k < 4, lbW w k = lb a k := by
  unfold baby_bear.BabyBearExt4Wide.from_ext4
  simp only [ix0, ix1, ix2, ix3, lift, bind_ok]
  refine ⟨_, rfl, canonW_make _ _ _ _ (by rw [cast64]; exact ha 0 (by omega))
    (by rw [cast64]; exact ha 1 (by omega)) (by rw [cast64]; exact ha 2 (by omega))
    (by rw [cast64]; exact ha 3 (by omega)), fun k hk => ?_⟩
  interval_cases k
  · rw [lbW0, cast64]; rfl
  · rw [lbW1, cast64]; rfl
  · rw [lbW2, cast64]; rfl
  · rw [lbW3, cast64]; rfl

theorem wide_to_ext4_correct (a : baby_bear.BabyBearExt4Wide) (ha : CanonW a) :
    ∃ r, baby_bear.BabyBearExt4Wide.to_ext4 a = .ok r ∧ Canon r ∧ ∀ k < 4, lb r k = lbW a k := by
  unfold baby_bear.BabyBearExt4Wide.to_ext4
  simp only [ix0, ix1, ix2, ix3, lift, bind_ok]
  have c0 := cast32 (lt_trans (ha 0 (by omega)) (by decide))
  have c1 := cast32 (lt_trans (ha 1 (by omega)) (by decide))
  have c2 := cast32 (lt_trans (ha 2 (by omega)) (by decide))
  have c3 := cast32 (lt_trans (ha 3 (by omega)) (by decide))
  refine ⟨_, rfl, canon_make _ _ _ _ (by rw [c0]; exact ha 0 (by omega))
    (by rw [c1]; exact ha 1 (by omega)) (by rw [c2]; exact ha 2 (by omega))
    (by rw [c3]; exact ha 3 (by omega)), fun k hk => ?_⟩
  interval_cases k
  · rw [lb0, c0]; rfl
  · rw [lb1, c1]; rfl
  · rw [lb2, c2]; rfl
  · rw [lb3, c3]; rfl

theorem wide_from_base_correct (v : baby_bear.BabyBear) (hv : v.val < p) :
    ∃ w, baby_bear.BabyBearExt4Wide.from_base v = .ok w ∧ CanonW w ∧
      lbW w 0 = v.val ∧ lbW w 1 = 0 ∧ lbW w 2 = 0 ∧ lbW w 3 = 0 := by
  unfold baby_bear.BabyBearExt4Wide.from_base
  simp only [lift, bind_ok]
  refine ⟨_, rfl, canonW_make _ _ _ _ (by rw [cast64]; exact hv) (by decide) (by decide) (by decide),
    by simp [lbW0, cast64], rfl, rfl, rfl⟩

theorem wide_add_correct (a b : baby_bear.BabyBearExt4Wide) (ha : CanonW a) (hb : CanonW b) :
    ∃ r, baby_bear.BabyBearExt4Wide.add a b = .ok r ∧ CanonW r ∧
      ∀ k < 4, (lbW r k : F) = lbW a k + lbW b k := by
  unfold baby_bear.BabyBearExt4Wide.add
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have B0 := hb 0 (by omega); have B1 := hb 1 (by omega); have B2 := hb 2 (by omega); have B3 := hb 3 (by omega)
  refine ⟨_, rfl, canonW_make _ _ _ _ (by natify; omg) (by natify; omg) (by natify; omg) (by natify; omg), ?_⟩
  intro k hk; interval_cases k
  · simp only [lbW0]; apply nat_to_field (m := (lbW a 0 + lbW b 0 + p) % p)
    · natify; rw [getD_lbW, getD_lbW]; unwrap; all_goals omg
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]
  · simp only [lbW1]; apply nat_to_field (m := (lbW a 1 + lbW b 1 + p) % p)
    · natify; rw [getD_lbW, getD_lbW]; unwrap; all_goals omg
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]
  · simp only [lbW2]; apply nat_to_field (m := (lbW a 2 + lbW b 2 + p) % p)
    · natify; rw [getD_lbW, getD_lbW]; unwrap; all_goals omg
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]
  · simp only [lbW3]; apply nat_to_field (m := (lbW a 3 + lbW b 3 + p) % p)
    · natify; rw [getD_lbW, getD_lbW]; unwrap; all_goals omg
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]

theorem wide_sub_correct (a b : baby_bear.BabyBearExt4Wide) (ha : CanonW a) (hb : CanonW b) :
    ∃ r, baby_bear.BabyBearExt4Wide.sub a b = .ok r ∧ CanonW r ∧
      ∀ k < 4, (lbW r k : F) = lbW a k - lbW b k := by
  unfold baby_bear.BabyBearExt4Wide.sub
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have B0 := hb 0 (by omega); have B1 := hb 1 (by omega); have B2 := hb 2 (by omega); have B3 := hb 3 (by omega)
  have h2p : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 baby_bear.P)).val = 2 * p := by
    rw [U64.wrapping_mul_val_eq, size64, P64_val]; change (2 * p) % 2 ^ 64 = 2 * p; omg
  refine ⟨_, rfl, canonW_make _ _ _ _ (by natify; omg) (by natify; omg) (by natify; omg) (by natify; omg), ?_⟩
  intro k hk; interval_cases k
  · simp only [lbW0]; apply nat_to_field (m := (lbW a 0 + (2 * p - lbW b 0)) % p)
    · natify; rw [h2p, getD_lbW, getD_lbW]; omg
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omg), Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self]; ring
  · simp only [lbW1]; apply nat_to_field (m := (lbW a 1 + (2 * p - lbW b 1)) % p)
    · natify; rw [h2p, getD_lbW, getD_lbW]; omg
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omg), Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self]; ring
  · simp only [lbW2]; apply nat_to_field (m := (lbW a 2 + (2 * p - lbW b 2)) % p)
    · natify; rw [h2p, getD_lbW, getD_lbW]; omg
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omg), Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self]; ring
  · simp only [lbW3]; apply nat_to_field (m := (lbW a 3 + (2 * p - lbW b 3)) % p)
    · natify; rw [h2p, getD_lbW, getD_lbW]; omg
    · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omg), Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self]; ring

theorem wide_neg_correct (a : baby_bear.BabyBearExt4Wide) (ha : CanonW a) :
    ∃ r, baby_bear.BabyBearExt4Wide.neg a = .ok r ∧ CanonW r ∧
      ∀ k < 4, (lbW r k : F) = -(lbW a k : F) := by
  unfold baby_bear.BabyBearExt4Wide.neg
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  refine ⟨_, rfl, canonW_make _ _ _ _ (by natify; omg) (by natify; omg) (by natify; omg) (by natify; omg), ?_⟩
  intro k hk; interval_cases k
  · simp only [lbW0]; apply nat_to_field (m := (p - lbW a 0) % p)
    · natify; rw [getD_lbW]; omg
    · rw [ZMod.natCast_mod, Nat.cast_sub A0.le, ZMod.natCast_self]; ring
  · simp only [lbW1]; apply nat_to_field (m := (p - lbW a 1) % p)
    · natify; rw [getD_lbW]; omg
    · rw [ZMod.natCast_mod, Nat.cast_sub A1.le, ZMod.natCast_self]; ring
  · simp only [lbW2]; apply nat_to_field (m := (p - lbW a 2) % p)
    · natify; rw [getD_lbW]; omg
    · rw [ZMod.natCast_mod, Nat.cast_sub A2.le, ZMod.natCast_self]; ring
  · simp only [lbW3]; apply nat_to_field (m := (p - lbW a 3) % p)
    · natify; rw [getD_lbW]; omg
    · rw [ZMod.natCast_mod, Nat.cast_sub A3.le, ZMod.natCast_self]; ring

theorem wide_mul_correct (a b : baby_bear.BabyBearExt4Wide) (ha : CanonW a) (hb : CanonW b) :
    ∃ r, baby_bear.BabyBearExt4Wide.mul a b = .ok r ∧ CanonW r ∧
      let x := fun k => (lbW a k : F)
      let y := fun k => (lbW b k : F)
      (lbW r 0 : F) = x 0 * y 0 + W * (x 1 * y 3 + x 2 * y 2 + x 3 * y 1) ∧
      (lbW r 1 : F) = x 0 * y 1 + x 1 * y 0 + W * (x 2 * y 3 + x 3 * y 2) ∧
      (lbW r 2 : F) = x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + W * (x 3 * y 3) ∧
      (lbW r 3 : F) = x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 := by
  unfold baby_bear.BabyBearExt4Wide.mul
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have B0 := hb 0 (by omega); have B1 := hb 1 (by omega); have B2 := hb 2 (by omega); have B3 := hb 3 (by omega)
  have := pb A0 B0; have := pb A0 B1; have := pb A0 B2; have := pb A0 B3
  have := pb A1 B0; have := pb A1 B1; have := pb A1 B2; have := pb A1 B3
  have := pb A2 B0; have := pb A2 B1; have := pb A2 B2; have := pb A2 B3
  have := pb A3 B0; have := pb A3 B1; have := pb A3 B2; have := pb A3 B3
  refine ⟨_, rfl, canonW_make _ _ _ _ (by natify; omg) (by natify; omg) (by natify; omg) (by natify; omg), ?_⟩
  simp only [lbW0, lbW1, lbW2, lbW3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply nat_to_field (m := (lbW a 0 * lbW b 0 + 11 * ((lbW a 1 * lbW b 3 + lbW a 2 * lbW b 2 + lbW a 3 * lbW b 1) % p)) % p)
    · natify; simp only [getD_lbW]; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := (lbW a 0 * lbW b 1 + lbW a 1 * lbW b 0 + 11 * ((lbW a 2 * lbW b 3 + lbW a 3 * lbW b 2) % p)) % p)
    · natify; simp only [getD_lbW]; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := (lbW a 0 * lbW b 2 + lbW a 1 * lbW b 1 + lbW a 2 * lbW b 0 + 11 * (lbW a 3 * lbW b 3 % p)) % p)
    · natify; simp only [getD_lbW]; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := (lbW a 0 * lbW b 3 + lbW a 1 * lbW b 2 + lbW a 2 * lbW b 1 + lbW a 3 * lbW b 0) % p)
    · natify; simp only [getD_lbW]; unwrap; all_goals omg
    · tofield

theorem wide_square_correct (a : baby_bear.BabyBearExt4Wide) (ha : CanonW a) :
    ∃ r, baby_bear.BabyBearExt4Wide.square a = .ok r ∧ CanonW r ∧
      let x := fun k => (lbW a k : F)
      (lbW r 0 : F) = x 0 * x 0 + W * (x 1 * x 3 + x 2 * x 2 + x 3 * x 1) ∧
      (lbW r 1 : F) = x 0 * x 1 + x 1 * x 0 + W * (x 2 * x 3 + x 3 * x 2) ∧
      (lbW r 2 : F) = x 0 * x 2 + x 1 * x 1 + x 2 * x 0 + W * (x 3 * x 3) ∧
      (lbW r 3 : F) = x 0 * x 3 + x 1 * x 2 + x 2 * x 1 + x 3 * x 0 := by
  unfold baby_bear.BabyBearExt4Wide.square
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have := pb A0 A0; have := pb A0 A1; have := pb A0 A3; have := pb A1 A2; have := pb A1 A1
  have w2 : 11 * lbW a 2 % p < p := Nat.mod_lt _ (by decide)
  have w3 : 11 * lbW a 3 % p < p := Nat.mod_lt _ (by decide)
  have q1 := Nat.mul_le_mul (show lbW a 1 + lbW a 1 ≤ 2 * (p - 1) by omega) (show 11 * lbW a 3 % p ≤ p - 1 by omega)
  have q2 := pb A2 w2; have q3 := pb w2 A3; have q4 := pb w3 A3
  have q5 := Nat.mul_le_mul (show lbW a 0 + lbW a 0 ≤ 2 * (p - 1) by omega) (show lbW a 2 ≤ p - 1 by omega)
  refine ⟨_, rfl, canonW_make _ _ _ _ (by natify; omg) (by natify; omg) (by natify; omg) (by natify; omg), ?_⟩
  simp only [lbW0, lbW1, lbW2, lbW3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply nat_to_field (m := (lbW a 0 * lbW a 0 + (lbW a 1 + lbW a 1) * (11 * lbW a 3 % p) + lbW a 2 * (11 * lbW a 2 % p)) % p)
    · natify; simp only [getD_lbW]; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := (lbW a 0 * lbW a 1 + (11 * lbW a 2 % p) * lbW a 3 + (lbW a 0 * lbW a 1 + (11 * lbW a 2 % p) * lbW a 3)) % p)
    · natify; simp only [getD_lbW]; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := ((lbW a 0 + lbW a 0) * lbW a 2 + lbW a 1 * lbW a 1 + (11 * lbW a 3 % p) * lbW a 3) % p)
    · natify; simp only [getD_lbW]; unwrap; all_goals omg
    · tofield
  · apply nat_to_field (m := (lbW a 0 * lbW a 3 + lbW a 1 * lbW a 2 + (lbW a 0 * lbW a 3 + lbW a 1 * lbW a 2)) % p)
    · natify; simp only [getD_lbW]; unwrap; all_goals omg
    · tofield

theorem wide_mul_base_correct (a : baby_bear.BabyBearExt4Wide) (s : U64) (ha : CanonW a) (hs : s.val < p) :
    ∃ r, baby_bear.BabyBearExt4Wide.mul_base a s = .ok r ∧ CanonW r ∧
      ∀ k < 4, (lbW r k : F) = lbW a k * s.val := by
  unfold baby_bear.BabyBearExt4Wide.mul_base
  simp only [ix0, ix1, ix2, ix3, P64_ok, remP, lift, bind_ok]
  have A0 := ha 0 (by omega); have A1 := ha 1 (by omega); have A2 := ha 2 (by omega); have A3 := ha 3 (by omega)
  have := pb A0 hs; have := pb A1 hs; have := pb A2 hs; have := pb A3 hs
  refine ⟨_, rfl, canonW_make _ _ _ _ (by natify; omg) (by natify; omg) (by natify; omg) (by natify; omg), ?_⟩
  intro k hk; interval_cases k
  · simp only [lbW0]; apply nat_to_field (m := (lbW a 0 * s.val) % p)
    · natify; rw [getD_lbW]; unwrap; all_goals omg
    · tofield
  · simp only [lbW1]; apply nat_to_field (m := (lbW a 1 * s.val) % p)
    · natify; rw [getD_lbW]; unwrap; all_goals omg
    · tofield
  · simp only [lbW2]; apply nat_to_field (m := (lbW a 2 * s.val) % p)
    · natify; rw [getD_lbW]; unwrap; all_goals omg
    · tofield
  · simp only [lbW3]; apply nat_to_field (m := (lbW a 3 * s.val) % p)
    · natify; rw [getD_lbW]; unwrap; all_goals omg
    · tofield

#print axioms add_wide_correct
#print axioms sub_wide_correct
#print axioms mul_wide_correct
#print axioms batch_inv_into_correct
#print axioms ext_batch_inv_into_correct
#print axioms wide_new_eq
#print axioms wide_coords_eq
#print axioms wide_from_ext4_correct
#print axioms wide_to_ext4_correct
#print axioms wide_from_base_correct
#print axioms wide_add_correct
#print axioms wide_sub_correct
#print axioms wide_neg_correct
#print axioms wide_mul_correct
#print axioms wide_square_correct
#print axioms wide_mul_base_correct

#print axioms reduce_correct
#print axioms add_correct
#print axioms sub_correct
#print axioms neg_correct
#print axioms mul_correct
#print axioms square_correct
#print axioms dot_product_correct
#print axioms pow2_correct
#print axioms try_inv_correct
#print axioms to_monty_correct
#print axioms from_monty_correct
#print axioms monty_roundtrip
#print axioms from_le_bytes_eq
#print axioms bytes_roundtrip
#print axioms ext_coords_eq
#print axioms ext_add_correct
#print axioms ext_sub_correct
#print axioms ext_neg_correct
#print axioms ext_mul_correct
#print axioms ext_mul_base_correct
#print axioms ext_square_correct
#print axioms ext_try_inv_correct
#print axioms ext_from_le_bytes_eq
#print axioms ext_to_le_bytes_eq
#print axioms ext_bytes_roundtrip
#print axioms from_canonical_correct
#print axioms new_eq
#print axioms get_eq
#print axioms to_le_bytes_eq
#print axioms ext_new_eq
#print axioms ext_from_base_eq

end SolmathFields.Correct.BabyBear
