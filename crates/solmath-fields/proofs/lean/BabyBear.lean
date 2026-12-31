import Common
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # BabyBear: the base field `ZMod (15 * 2^27 + 1)` and its quartic extension `F[X] / (X^4 - 11)` -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace SolmathFields.Correct.BabyBear
open Aeneas Aeneas.Std Aeneas.Std.Result

abbrev p : ℕ := 2013265921
abbrev F := ZMod p
/-- The non-residue: `X^4 = W`. -/
abbrev W : ℕ := 11

theorem P_val : baby_bear.P.val = p := by unfold baby_bear.P; rfl
theorem P64_ok : baby_bear.P64 = .ok (UScalar.cast .U64 baby_bear.P) := by unfold baby_bear.P64; rfl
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
  let term : ℕ → F := fun j => ((a.val.getD j default).val : F) * ((b.val.getD j default).val : F)
  let I0 : ℕ → (Slice baby_bear.BabyBear × Slice baby_bear.BabyBear × U64) → Prop :=
    fun k s =>
      let (a1, b1, acc) := s
      k = min a1.val.length b1.val.length / 3 ∧ acc.val < p ∧
      ∃ d, a1.val = a.val.drop d ∧ b1.val = b.val.drop d ∧ d ≤ min a.val.length b.val.length ∧
        (acc.val : F) = ∑ j ∈ Finset.range d, term j
  let P0 : (Slice baby_bear.BabyBear × Slice baby_bear.BabyBear × U64) → Prop :=
    fun s =>
      let (a1, b1, acc) := s
      min a1.val.length b1.val.length < 3 ∧ acc.val < p ∧
      ∃ d, a1.val = a.val.drop d ∧ b1.val = b.val.drop d ∧ d ≤ min a.val.length b.val.length ∧
        (acc.val : F) = ∑ j ∈ Finset.range d, term j
  have hgd : ∀ (l : List U32) (d j : ℕ), (l.drop d).getD j default = l.getD (d + j) default := by
    intro l d j; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have step0 : ∀ k s, I0 (k + 1) s →
      ∃ s', baby_bear.BabyBear.dot_product_loop0.body s.1 s.2.1 s.2.2 = .ok (.cont s') ∧ I0 k s' := by
    rintro k ⟨a1, b1, acc⟩ ⟨hk, hacc, d, ha1, hb1, hd, vacc⟩
    have ha1_len : 3 ≤ a1.val.length := by omega
    have hb1_len : 3 ≤ b1.val.length := by omega
    have c_a : Slice.len a1 ≥ 3#usize := by
      change (3#usize).val ≤ (Slice.len a1).val; rw [Slice.len_val]; exact ha1_len
    have c_b : Slice.len b1 ≥ 3#usize := by
      change (3#usize).val ≤ (Slice.len b1).val; rw [Slice.len_val]; exact hb1_len
    have ha0 : (a1.val.getD 0 default).val < p := by
      rw [ha1, hgd]; exact ha (d + 0) (by rw [ha1, List.length_drop] at ha1_len; omega)
    have ha1v : (a1.val.getD 1 default).val < p := by
      rw [ha1, hgd]; exact ha (d + 1) (by rw [ha1, List.length_drop] at ha1_len; omega)
    have ha2 : (a1.val.getD 2 default).val < p := by
      rw [ha1, hgd]; exact ha (d + 2) (by rw [ha1, List.length_drop] at ha1_len; omega)
    have hb0 : (b1.val.getD 0 default).val < p := by
      rw [hb1, hgd]; exact hb (d + 0) (by rw [hb1, List.length_drop] at hb1_len; omega)
    have hb1v : (b1.val.getD 1 default).val < p := by
      rw [hb1, hgd]; exact hb (d + 1) (by rw [hb1, List.length_drop] at hb1_len; omega)
    have hb2 : (b1.val.getD 2 default).val < p := by
      rw [hb1, hgd]; exact hb (d + 2) (by rw [hb1, List.length_drop] at hb1_len; omega)
    have := pb ha0 hb0; have := pb ha1v hb1v; have := pb ha2 hb2
    unfold baby_bear.BabyBear.dot_product_loop0.body
    simp only [c_a, c_b, ↓reduceIte,
      slice_idx_k a1 0#usize 0 rfl (by omega),
      slice_idx_k a1 1#usize 1 rfl (by omega),
      slice_idx_k a1 2#usize 2 rfl (by omega),
      slice_idx_k b1 0#usize 0 rfl (by omega),
      slice_idx_k b1 1#usize 1 rfl (by omega),
      slice_idx_k b1 2#usize 2 rfl (by omega),
      P64_ok, remP,
      slice_drop_ok a1 3#usize (by change 3 ≤ _; exact ha1_len),
      slice_drop_ok b1 3#usize (by change 3 ≤ _; exact hb1_len),
      lift, bind_ok]
    have h3v : (3#usize).val = 3 := rfl
    refine ⟨_, rfl, ?_, ?_, d + 3, ?_, ?_, ?_, ?_⟩
    · rw [slice_drop_val, slice_drop_val, h3v, List.length_drop, List.length_drop]; omega
    · natify; omg
    · rw [slice_drop_val, h3v, ha1, List.drop_drop, Nat.add_comm]
    · rw [slice_drop_val, h3v, hb1, List.drop_drop, Nat.add_comm]
    · rw [ha1, List.length_drop] at ha1_len; rw [hb1, List.length_drop] at hb1_len; omega
    · have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add acc
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (a1.val.getD 0 default)) (UScalar.cast .U64 (b1.val.getD 0 default))))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (a1.val.getD 1 default)) (UScalar.cast .U64 (b1.val.getD 1 default))))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (a1.val.getD 2 default)) (UScalar.cast .U64 (b1.val.getD 2 default))))
          (UScalar.cast .U64 baby_bear.P)).val =
          (acc.val + (a1.val.getD 0 default).val * (b1.val.getD 0 default).val +
            (a1.val.getD 1 default).val * (b1.val.getD 1 default).val +
            (a1.val.getD 2 default).val * (b1.val.getD 2 default).val) % p := by
        natify; unwrap; all_goals omg
      rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vacc, ha1, hb1, hgd, hgd, hgd, hgd, hgd, hgd]
      simp only [Finset.sum_range_succ, term, Nat.add_zero]
  have last0 : ∀ s, I0 0 s → ∃ y, baby_bear.BabyBear.dot_product_loop0.body s.1 s.2.1 s.2.2 = .ok (.done y) ∧ P0 y := by
    rintro ⟨a1, b1, acc⟩ ⟨hk, hacc, d, ha1, hb1, hd, vacc⟩
    have hlt : min a1.val.length b1.val.length < 3 := by omega
    unfold baby_bear.BabyBear.dot_product_loop0.body
    by_cases ca : Slice.len a1 ≥ 3#usize
    · have ha1_ge : 3 ≤ a1.val.length := by
        have := ca; change (3#usize).val ≤ (Slice.len a1).val at this
        simp only [Slice.len_val, Slice.length] at this; change 3 ≤ _ at this; exact this
      have cb : ¬ Slice.len b1 ≥ 3#usize := by
        intro h; change (3#usize).val ≤ (Slice.len b1).val at h
        simp only [Slice.len_val, Slice.length] at h; change 3 ≤ _ at h; omega
      simp only [ca, cb, ↓reduceIte]
      exact ⟨_, rfl, hlt, hacc, d, ha1, hb1, hd, vacc⟩
    · simp only [ca, ↓reduceIte]
      exact ⟨_, rfl, hlt, hacc, d, ha1, hb1, hd, vacc⟩
  unfold baby_bear.BabyBear.dot_product baby_bear.BabyBear.dot_product_loop0 baby_bear.BabyBear.dot_product_loop1
  obtain ⟨⟨a1, b1, acc⟩, hloop0, hlt3, hacc, d, ha1, hb1, hd, vacc⟩ :=
    loop_spec (fun s => baby_bear.BabyBear.dot_product_loop0.body s.1 s.2.1 s.2.2) I0 P0 step0 last0
      (min a.val.length b.val.length / 3) (a, b, 0#u64)
      ⟨rfl, by decide, 0, by simp, by simp, Nat.zero_le _, by simp⟩
  simp only [hloop0, bind_ok]
  change ∃ r, (do
    let n ← if Slice.len a1 < Slice.len b1 then ok (Slice.len a1) else ok (Slice.len b1)
    let acc1 ← loop (fun x => baby_bear.BabyBear.dot_product_loop1.body a1 b1 n x.1 x.2) (acc, 0#usize)
    let i2 ← lift (UScalar.cast .U32 acc1)
    ok i2) = ok r ∧ _
  set n : Usize := if Slice.len a1 < Slice.len b1 then Slice.len a1 else Slice.len b1
  have hn_ok : (if Slice.len a1 < Slice.len b1 then ok (Slice.len a1) else ok (Slice.len b1)) = ok n := by
    by_cases h : Slice.len a1 < Slice.len b1 <;> simp [n, h]
  have hn_val : n.val = min a1.val.length b1.val.length := by
    by_cases h : Slice.len a1 < Slice.len b1
    · have h' : a1.val.length < b1.val.length := by
        change (Slice.len a1).val < (Slice.len b1).val at h; simp only [Slice.len_val, Slice.length] at h; exact h
      simp only [n, h, ↓reduceIte, Slice.len_val, Slice.length]; omega
    · have h' : ¬ a1.val.length < b1.val.length := by
        change ¬ (Slice.len a1).val < (Slice.len b1).val at h; simp only [Slice.len_val, Slice.length] at h; exact h
      simp only [n, h, ↓reduceIte, Slice.len_val, Slice.length]; omega
  rw [hn_ok, bind_ok]
  let I1 : ℕ → (U64 × Usize) → Prop := fun k s =>
    s.2.val ≤ n.val ∧ k = n.val - s.2.val ∧ s.1.val < p ∧
    (s.1.val : F) = ∑ j ∈ Finset.range (d + s.2.val), term j
  let P1 : U64 → Prop := fun r => r.val < p ∧
    (r.val : F) = ∑ j ∈ Finset.range (min a.val.length b.val.length), term j
  have hdn : d + n.val = min a.val.length b.val.length := by
    rw [hn_val, ha1, hb1, List.length_drop, List.length_drop]; omega
  have step1 : ∀ k s, I1 (k + 1) s →
      ∃ s', baby_bear.BabyBear.dot_product_loop1.body a1 b1 n s.1 s.2 = .ok (.cont s') ∧ I1 k s' := by
    rintro k ⟨acc1, i⟩ ⟨hle, hk, hacc1, vacc1⟩
    dsimp only at hle hk hacc1 vacc1 ⊢
    have hi : i < n := by change i.val < n.val; omega
    have hia : i.val < a1.val.length := by omega
    have hib : i.val < b1.val.length := by omega
    have hai : (a1.val.getD i.val default).val < p := by
      rw [ha1, hgd]; exact ha (d + i.val) (by rw [ha1, List.length_drop] at hia; omega)
    have hbi : (b1.val.getD i.val default).val < p := by
      rw [hb1, hgd]; exact hb (d + i.val) (by rw [hb1, List.length_drop] at hib; omega)
    have := pb hai hbi
    have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
      have hnb := n.hBounds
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
      rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vacc1, ha1, hb1, hgd, hgd, his]
      rw [show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]
  have last1 : ∀ s, I1 0 s → ∃ y, baby_bear.BabyBear.dot_product_loop1.body a1 b1 n s.1 s.2 = .ok (.done y) ∧ P1 y := by
    rintro ⟨acc1, i⟩ ⟨hle, hk, hacc1, vacc1⟩
    dsimp only at hle hk hacc1 vacc1 ⊢
    have hi : ¬ i < n := by change ¬ i.val < n.val; omega
    have heq : i.val = n.val := by omega
    unfold baby_bear.BabyBear.dot_product_loop1.body
    simp only [hi, ↓reduceIte]
    exact ⟨acc1, rfl, hacc1, by rw [vacc1, heq, hdn]⟩
  obtain ⟨acc1, hloop1, hacc1, vacc1⟩ :=
    loop_spec (fun s => baby_bear.BabyBear.dot_product_loop1.body a1 b1 n s.1 s.2) I1 P1 step1 last1
      n.val (acc, 0#usize) ⟨Nat.zero_le _, by simp, hacc, by simpa using vacc⟩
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
    obtain ⟨x2, e1, b1, v1⟩ := square_correct a ha
    obtain ⟨x3, e2, b2, v2⟩ := mul_correct x2 a b1 ha
    obtain ⟨y1, e3, b3, v3⟩ := square_correct x3 b2
    obtain ⟨u3, e4, b4, v4⟩ := mul_correct y1 a b3 ha
    obtain ⟨y2, e5, b5, v5⟩ := pow2_correct u3 3#u32 b4
    obtain ⟨u6, e6, b6, v6⟩ := mul_correct y2 u3 b5 b4
    obtain ⟨y3, e7, b7, v7⟩ := pow2_correct u6 6#u32 b6
    obtain ⟨u12, e8, b8, v8⟩ := mul_correct y3 u6 b7 b6
    obtain ⟨y4, e9, b9, v9⟩ := pow2_correct u12 12#u32 b8
    obtain ⟨u24, e10, b10, v10⟩ := mul_correct y4 u12 b9 b8
    obtain ⟨y5, e11, b11, v11⟩ := pow2_correct u24 3#u32 b10
    obtain ⟨u27, e12, b12, v12⟩ := mul_correct y5 u3 b11 b4
    obtain ⟨p27, e13, b13, v13⟩ := mul_correct u27 a b12 ha
    obtain ⟨p28, e14, b14, v14⟩ := square_correct p27 b13
    obtain ⟨y6, e15, b15, v15⟩ := square_correct p28 b14
    obtain ⟨q3, e16, b16, v16⟩ := mul_correct y6 p28 b15 b14
    obtain ⟨y7, e17, b17, v17⟩ := square_correct q3 b16
    obtain ⟨q7, e18, b18, v18⟩ := mul_correct y7 p28 b17 b14
    obtain ⟨r, e19, b19, v19⟩ := mul_correct q7 u27 b18 b12
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, bind_ok]
    refine ⟨r, rfl, b19, ?_⟩
    have k3 : (3#u32 : U32).val = 3 := rfl
    have k6 : (6#u32 : U32).val = 6 := rfl
    have k12 : (12#u32 : U32).val = 12 := rfl
    rw [k3] at v5 v11; rw [k6] at v7; rw [k12] at v9
    have E : (r.val : F) = (a.val : F) ^ (p - 2) := by
      rw [v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1]
      norm_num only; ring
    rw [E, ← pow_succ, show p - 2 + 1 = p - 1 by norm_num]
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

theorem ext_to_le_bytes_eq (a : baby_bear.BabyBearExt4) :
    ∃ out, baby_bear.BabyBearExt4.to_le_bytes a = .ok out ∧
      out.val = (core.num.U32.to_le_bytes (a.val.getD 0 default)).val ++
        (core.num.U32.to_le_bytes (a.val.getD 1 default)).val ++
        (core.num.U32.to_le_bytes (a.val.getD 2 default)).val ++
        (core.num.U32.to_le_bytes (a.val.getD 3 default)).val := by
  unfold baby_bear.BabyBearExt4.to_le_bytes
  simp only [ix0, ix1, ix2, ix3, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [Array.make_val]
  generalize core.num.U32.to_le_bytes (a.val.getD 0 default) = x0
  generalize core.num.U32.to_le_bytes (a.val.getD 1 default) = x1
  generalize core.num.U32.to_le_bytes (a.val.getD 2 default) = x2
  generalize core.num.U32.to_le_bytes (a.val.getD 3 default) = x3
  rw [← expand4 x0, ← expand4 x1, ← expand4 x2, ← expand4 x3]
  simp [Array.make_val]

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
  have A0 : (a.val.getD 0 default).val < p := ha 0 (by omega)
  have A1 : (a.val.getD 1 default).val < p := ha 1 (by omega)
  have A2 : (a.val.getD 2 default).val < p := ha 2 (by omega)
  have A3 : (a.val.getD 3 default).val < p := ha 3 (by omega)
  have hW : baby_bear.W.val < p := by rw [W_val]; decide
  unfold baby_bear.BabyBearExt4.try_inv
  rw [ext_coords_eq]
  simp only [ix0, ix1, ix2, ix3, bind_ok]
  obtain ⟨s0, e1, b1, v1⟩ := square_correct _ A0
  obtain ⟨s1, e2, b2, v2⟩ := square_correct _ A1
  obtain ⟨s2, e3, b3, v3⟩ := square_correct _ A2
  obtain ⟨s3, e4, b4, v4⟩ := square_correct _ A3
  obtain ⟨m13, e5, b5, v5⟩ := mul_correct _ _ A1 A3
  obtain ⟨t13, e6, b6, v6⟩ := add_correct _ _ b5 b5
  obtain ⟨m02, e7, b7, v7⟩ := mul_correct _ _ A0 A2
  obtain ⟨t02, e8, b8, v8⟩ := add_correct _ _ b7 b7
  obtain ⟨q2, e9, b9, v9⟩ := mul_correct _ _ hW b3
  obtain ⟨q3, e10, b10, v10⟩ := add_correct _ _ b1 b9
  obtain ⟨q4, e11, b11, v11⟩ := mul_correct _ _ hW b6
  obtain ⟨n0, e12, b12, v12⟩ := sub_correct _ _ b10 b11
  obtain ⟨q5, e13, b13, v13⟩ := sub_correct _ _ b8 b2
  obtain ⟨q6, e14, b14, v14⟩ := mul_correct _ _ hW b4
  obtain ⟨n1, e15, b15, v15⟩ := sub_correct _ _ b13 b14
  obtain ⟨q7, e16, b16, v16⟩ := square_correct _ b12
  obtain ⟨q8, e17, b17, v17⟩ := square_correct _ b15
  obtain ⟨q9, e18, b18, v18⟩ := mul_correct _ _ hW b17
  obtain ⟨nm, e19, b19, v19⟩ := sub_correct _ _ b16 b18
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, bind_ok]
  have EN : (nm.val : F) =
      (((a.val.getD 0 default).val : F) ^ 2 + 11 * ((a.val.getD 2 default).val : F) ^ 2 -
        11 * (((a.val.getD 1 default).val : F) * ((a.val.getD 3 default).val : F) +
          ((a.val.getD 1 default).val : F) * ((a.val.getD 3 default).val : F))) ^ 2 -
      11 * (((a.val.getD 0 default).val : F) * ((a.val.getD 2 default).val : F) +
          ((a.val.getD 0 default).val : F) * ((a.val.getD 2 default).val : F) -
          ((a.val.getD 1 default).val : F) ^ 2 - 11 * ((a.val.getD 3 default).val : F) ^ 2) ^ 2 := by
    simp only [v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, W_val, W,
      Nat.cast_ofNat]
  constructor
  · intro hz
    have z : ∀ k < 4, ((a.val.getD k default).val : F) = 0 := fun k hk => by
      rw [show (a.val.getD k default).val = lb a k from rfl, hz k hk, Nat.cast_zero]
    have hz0 := z 0 (by omega)
    have hz1 := z 1 (by omega)
    have hz2 := z 2 (by omega)
    have hz3 := z 3 (by omega)
    have hF : (nm.val : F) = 0 := by rw [EN, hz0, hz1, hz2, hz3]; ring
    have hn : nm.val = 0 := val_zero b19 hF
    simp only [(try_inv_correct nm b19).1 hn, bind_ok]
  · intro hnz
    have hn : nm.val ≠ 0 := by
      intro h0
      have h1 : (nm.val : F) = 0 := by rw [h0, Nat.cast_zero]
      rw [EN] at h1
      obtain ⟨z0, z1, z2, z3⟩ := norm_zero _ _ _ _ h1
      apply hnz
      intro k hk
      interval_cases k
      · exact val_zero A0 z0
      · exact val_zero A1 z1
      · exact val_zero A2 z2
      · exact val_zero A3 z3
    obtain ⟨v, ev, bv, vv⟩ := (try_inv_correct nm b19).2 hn
    simp only [ev, bind_ok]
    obtain ⟨d0, e20, b20, v20⟩ := mul_correct _ _ b12 bv
    obtain ⟨q10, e21, b21, v21⟩ := neg_correct _ b15
    obtain ⟨d1, e22, b22, v22⟩ := mul_correct _ _ b21 bv
    obtain ⟨q11, e23, b23, v23⟩ := mul_correct _ _ A0 b20
    obtain ⟨q12, e24, b24, v24⟩ := mul_correct _ _ A2 b22
    obtain ⟨q13, e25, b25, v25⟩ := mul_correct _ _ hW b24
    obtain ⟨c0, e26, b26, v26⟩ := add_correct _ _ b23 b25
    obtain ⟨q14, e27, b27, v27⟩ := mul_correct _ _ A0 b22
    obtain ⟨q15, e28, b28, v28⟩ := mul_correct _ _ A2 b20
    obtain ⟨c2, e29, b29, v29⟩ := add_correct _ _ b27 b28
    obtain ⟨q16, e30, b30, v30⟩ := mul_correct _ _ A1 b20
    obtain ⟨q17, e31, b31, v31⟩ := mul_correct _ _ A3 b22
    obtain ⟨q18, e32, b32, v32⟩ := mul_correct _ _ hW b31
    obtain ⟨q19, e33, b33, v33⟩ := add_correct _ _ b30 b32
    obtain ⟨c1, e34, b34, v34⟩ := neg_correct _ b33
    obtain ⟨q20, e35, b35, v35⟩ := mul_correct _ _ A1 b22
    obtain ⟨q21, e36, b36, v36⟩ := mul_correct _ _ A3 b20
    obtain ⟨q22, e37, b37, v37⟩ := add_correct _ _ b35 b36
    obtain ⟨c3, e38, b38, v38⟩ := neg_correct _ b37
    simp only [e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38,
      ext_new_eq, bind_ok]
    refine ⟨_, rfl, canon_make _ _ _ _ b26 b34 b29 b38, ?_⟩
    rw [EN] at vv
    simp only [lb0, lb1, lb2, lb3, v38, v37, v36, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24,
      v23, v22, v21, v20, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, W_val, W,
      Nat.cast_ofNat, getD_lb]
    simp only [getD_lb] at vv
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination vv
    · ring
    · ring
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
  simp only [bind_ok, from_le_bytes_eq]
  split_ifs <;> simp_all [ext_new_eq] <;> omega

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

end SolmathFields.Correct.BabyBear
