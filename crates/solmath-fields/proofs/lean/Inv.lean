import Qm31
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.FieldTheory.Finite.Basic

/-! # `M31::try_inv`, `M31::batch_inv`, `M31::batch_inv_in_place`, `Qm31::try_inv`, and `quintic::m31_inv` -/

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

/-! ## `M31::try_inv` via the 37-operation addition chain -/

private theorem m31_square_correct (a : m31.M31) (ha : a.val < p) :
    ∃ r : m31.M31, m31.M31.square a = .ok r ∧ r.val < p ∧ (r.val : F) = (a.val : F) ^ 2 := by
  obtain ⟨r, er, Br, Vr⟩ := mul_correct a a ha ha
  exact ⟨r, er, Br, by rw [Vr, sq]⟩

private theorem m31_pow2_correct (a : m31.M31) (k : U32) (ha : a.val < p) :
    ∃ r : m31.M31, m31.pow2 a k = .ok r ∧ r.val < p ∧ (r.val : F) = (a.val : F) ^ (2 ^ k.val) := by
  unfold m31.pow2 m31.pow2_loop
  let I := fun n (x : m31.M31 × U32) => x.2.val ≤ k.val ∧ n = x.2.val ∧ x.1.val < p ∧
    (x.1.val : F) = (a.val : F) ^ (2 ^ (k.val - x.2.val))
  refine loop_spec (fun x => m31.pow2_loop.body x.1 x.2) I
    (fun (r : m31.M31) => r.val < p ∧ (r.val : F) = (a.val : F) ^ (2 ^ k.val)) ?_ ?_ k.val (a, k)
    ⟨le_refl _, rfl, ha, by simp⟩
  · rintro n ⟨x, j⟩ ⟨hj_le, hn, hx, vx⟩
    dsimp only at hj_le hn hx vx ⊢
    have hpos : j > 0#u32 := by change 0 < j.val; omega
    obtain ⟨r, er, Br, Vr⟩ := m31_square_correct x hx
    have hj1 : (core.num.U32.wrapping_sub j 1#u32).val = j.val - 1 := by
      rw [core.num.U32.wrapping_sub_val_eq, UScalar.size_def, UScalarTy.U32_numBits_eq]
      have hjb := u32_lt j
      change (j.val + (2 ^ 32 - 1)) % 2 ^ 32 = j.val - 1
      rw [show j.val + (2 ^ 32 - 1) = (j.val - 1) + 2 ^ 32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨(r, core.num.U32.wrapping_sub j 1#u32), ?_, ?_⟩
    · unfold m31.pow2_loop.body; simp only [hpos, ↓reduceIte, er, lift, bind_ok]
    · refine ⟨by dsimp only; omega, by dsimp only; omega, Br, ?_⟩
      dsimp only
      rw [Vr, vx, hj1, show k.val - (j.val - 1) = (k.val - j.val) + 1 by omega, ← pow_mul, pow_succ]
  · rintro ⟨x, j⟩ ⟨hj_le, hn, hx, vx⟩
    dsimp only at hj_le hn hx vx ⊢
    have h0 : ¬ j > 0#u32 := by change ¬ 0 < j.val; omega
    have hj0 : j.val = 0 := by omega
    refine ⟨x, ?_, hx, by simpa [hj0] using vx⟩
    unfold m31.pow2_loop.body; simp only [h0, ↓reduceIte]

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
    have c4 : (4#u32 : U32).val = 4 := rfl
    have c12 : (12#u32 : U32).val = 12 := rfl
    have c3 : (3#u32 : U32).val = 3 := rfl
    obtain ⟨x2, e1, B1, V1⟩ := m31_square_correct x hx
    obtain ⟨x4, e2, B2, V2⟩ := m31_square_correct x2 B1
    obtain ⟨x5, e3, B3, V3⟩ := mul_correct x4 x B2 hx
    obtain ⟨m, e4, B4, V4⟩ := m31_square_correct x5 B3
    obtain ⟨p1, e5, B5, V5⟩ := mul_correct m x5 B4 B3
    obtain ⟨m1, e6, B6, V6⟩ := m31_pow2_correct p1 4#u32 B5
    obtain ⟨p2, e7, B7, V7⟩ := mul_correct m1 p1 B6 B5
    obtain ⟨m2, e8, B8, V8⟩ := m31_pow2_correct p2 4#u32 B7
    obtain ⟨p3, e9, B9, V9⟩ := mul_correct m2 p1 B8 B5
    obtain ⟨m3, e10, B10, V10⟩ := m31_pow2_correct p3 12#u32 B9
    obtain ⟨p6, e11, B11, V11⟩ := mul_correct m3 p3 B10 B9
    obtain ⟨m4, e12, B12, V12⟩ := m31_pow2_correct p6 4#u32 B11
    obtain ⟨p7, e13, B13, V13⟩ := mul_correct m4 p1 B12 B5
    obtain ⟨m5, e14, B14, V14⟩ := m31_pow2_correct p7 3#u32 B13
    obtain ⟨r, e15, B15, V15⟩ := mul_correct m5 x5 B14 B3
    refine ⟨r, ?_, B15, ?_⟩
    · unfold m31.M31.try_inv
      simp only [hne, ↓reduceIte, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, bind_ok]
    · have Vr : (r.val : F) = (x.val : F) ^ (p - 2) := by
        rw [c4] at V6 V8 V12; rw [c12] at V10; rw [c3] at V14
        rw [V15, V14, V13, V12, V11, V10, V9, V8, V7, V6, V5, V4, V3, V2, V1]
        ring
      have nz : (x.val : F) ≠ 0 := by
        intro e; rw [ZMod.natCast_eq_zero_iff] at e
        exact h (Nat.eq_zero_of_dvd_of_lt e hx)
      rw [Vr, ← pow_succ, show p - 2 + 1 = p - 1 from rfl]
      exact ZMod.pow_card_sub_one_eq_one nz

/-! ## `M31::batch_inv` and `M31::batch_inv_in_place` (Montgomery's trick) -/

private theorem inv_slice_idx (s : Slice m31.M31) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok (s.val.getD i.val 0#u32) := by
  unfold Slice.index_usize
  have h1 : s[i]? = some (s.val.getD i.val 0#u32) := by
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rw [h1]

private theorem inv_slice_upd (s : Slice m31.M31) (i : Usize) (v : m31.M31) (h : i.val < s.val.length) :
    ∃ s' : Slice m31.M31, Slice.update s i v = .ok s' ∧ s'.val.length = s.val.length ∧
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

private theorem inv_slice_imu (s : Slice m31.M31) (i : Usize) (h : i.val < s.val.length) :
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

private def prefProd (xs : Slice m31.M31) (k : ℕ) : F :=
  ∏ j ∈ Finset.range k, ((xs.val.getD j 0#u32).val : F)

private def suffProd (xs : Slice m31.M31) (j n : ℕ) : F :=
  ∏ k ∈ Finset.Ico j n, ((xs.val.getD k 0#u32).val : F)

private theorem pref_mul_suff (xs : Slice m31.M31) {j n : ℕ} (h : j ≤ n) :
    prefProd xs j * suffProd xs j n = prefProd xs n := by
  unfold prefProd suffProd
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
  have hunion : Finset.range j ∪ Finset.Ico j n = Finset.range n := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Finset.prod_union hdisj, hunion]

private theorem suff_cons (xs : Slice m31.M31) {j n : ℕ} (h : j < n) :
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
private theorem batch_inv_prefixes_correct (xs prefixes : Slice m31.M31)
    (hpos : 0 < xs.val.length) (hlen : xs.val.length ≤ prefixes.val.length)
    (hxs : ∀ j < xs.val.length, (xs.val.getD j 0#u32).val < p) :
    ∃ (acc : m31.M31) (pref' : Slice m31.M31),
      m31.batch_inv_prefixes xs prefixes = .ok (acc, pref') ∧
      pref'.val.length = prefixes.val.length ∧
      acc.val < p ∧ (acc.val : F) = prefProd xs xs.val.length ∧
      (∀ k < xs.val.length, (pref'.val.getD k 0#u32).val < p ∧
        ((pref'.val.getD k 0#u32).val : F) = prefProd xs k) := by
  let N := xs.val.length
  set nU := Slice.len xs
  have hnU : nU.val = N := by rw [Slice.len_val, Slice.length]
  have hNb : N < UScalar.size .Usize := by have hb := nU.hBounds; rwa [← UScalar.size_def, hnU] at hb
  -- Scalar tail loop lemma (works for both loop1 and loop2)
  have tail_step : ∀ (p0 : Slice m31.M31) (acc0 : U64) (i0 : Usize),
      p0.val.length = prefixes.val.length → 1 ≤ i0.val → i0.val ≤ N →
      acc0.val < p → (acc0.val : F) = prefProd xs i0.val →
      (∀ k < i0.val, (p0.val.getD k 0#u32).val < p ∧ ((p0.val.getD k 0#u32).val : F) = prefProd xs k) →
      (∃ y : Slice m31.M31 × U64,
        m31.batch_inv_prefixes_loop1 xs p0 nU acc0 i0 = .ok y ∧
        y.1.val.length = prefixes.val.length ∧ y.2.val < p ∧ (y.2.val : F) = prefProd xs N ∧
        ∀ k < N, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k) ∧
      (∃ y : Slice m31.M31 × U64,
        m31.batch_inv_prefixes_loop2 xs p0 nU acc0 i0 = .ok y ∧
        y.1.val.length = prefixes.val.length ∧ y.2.val < p ∧ (y.2.val : F) = prefProd xs N ∧
        ∀ k < N, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k) := by
    intro p0 acc0 i0 hpl hi0_ge hi0_le hacc0_lt hacc0_F hpref0
    have run_tail : ∀ (body : Slice m31.M31 → U64 → Usize → Result (ControlFlow (Slice m31.M31 × U64 × Usize) (Slice m31.M31 × U64))),
        (∀ p' a' i', body p' a' i' = m31.batch_inv_prefixes_loop1.body xs nU p' a' i') →
        ∃ y : Slice m31.M31 × U64,
          loop (fun (p', a', i') => body p' a' i') (p0, acc0, i0) = .ok y ∧
          y.1.val.length = prefixes.val.length ∧ y.2.val < p ∧ (y.2.val : F) = prefProd xs N ∧
          ∀ k < N, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k := by
      intro body hbody
      refine loop_spec (fun (x : Slice m31.M31 × U64 × Usize) => body x.1 x.2.1 x.2.2)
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
        rw [hbody]; unfold m31.batch_inv_prefixes_loop1.body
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
        rw [hbody]; unfold m31.batch_inv_prefixes_loop1.body
        simp only [hnlt, ↓reduceIte]
        exact ⟨(pr, acc), rfl, hprl, hacc_lt, by rwa [hiN] at hacc_F, by rwa [hiN] at hpr⟩
    exact ⟨run_tail _ (fun _ _ _ => rfl), run_tail _ (fun _ _ _ => rfl)⟩
  -- Initial element 0
  obtain ⟨_, back0, himu0, _, hback0⟩ := inv_slice_imu prefixes 0#usize (by change 0 < _; omega)
  have hx0 := inv_slice_idx xs 0#usize (by change 0 < _; omega)
  set s0 := back0 m31.M31.ONE
  have hs0_len : s0.val.length = prefixes.val.length := (hback0 m31.M31.ONE).1
  have hs0_get : ∀ k < 1, (s0.val.getD k 0#u32).val < p ∧ ((s0.val.getD k 0#u32).val : F) = prefProd xs k := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    dsimp only [s0]; rw [(hback0 m31.M31.ONE).2 0]; simp only [show (0#usize).val = 0 from rfl, ↓reduceIte]
    exact ⟨by unfold m31.M31.ONE; decide, by unfold prefProd m31.M31.ONE; simp⟩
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
        ∃ y : Slice m31.M31 × U64 × Usize,
          m31.batch_inv_prefixes_loop0 xs s0 acc0 1#usize lim = .ok y ∧
          1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = prefixes.val.length ∧
          y.2.1.val < p ∧ (y.2.1.val : F) = prefProd xs y.2.2.val ∧
          ∀ k < y.2.2.val, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k := by
      unfold m31.batch_inv_prefixes_loop0
      refine loop_spec (fun (x : Slice m31.M31 × U64 × Usize) => m31.batch_inv_prefixes_loop0.body xs lim x.1 x.2.1 x.2.2)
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
        unfold m31.batch_inv_prefixes_loop0.body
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
        unfold m31.batch_inv_prefixes_loop0.body
        simp only [hnlt, ↓reduceIte]
        exact ⟨(pr, acc, i), rfl, hi_ge, hi_le, hprl, hacc_lt, hacc_F, hpr⟩
    dsimp only at hi1_ge hi1_le hp1_len hacc1_lt hacc1_F hp1
    obtain ⟨⟨p2, acc2⟩, hloop1, hp2_len, hacc2_lt, hacc2_F, hp2⟩ :=
      (tail_step p1 acc1 i1 hp1_len hi1_ge hi1_le hacc1_lt hacc1_F hp1).1
    dsimp only at hp2_len hacc2_lt hacc2_F hp2
    refine ⟨UScalar.cast .U32 acc2, p2, ?_, hp2_len,
      by rw [cast32 (lt_trans hacc2_lt (by decide))]; exact hacc2_lt,
      by rw [cast32 (lt_trans hacc2_lt (by decide))]; exact hacc2_F, hp2⟩
    unfold m31.batch_inv_prefixes
    dsimp only [s0, acc0, lim, nU] at hN4 hloop0 hloop1
    simp only [himu0, hx0, hN4, ↓reduceIte, lift, bind_ok, uncurry_pair, hloop0, hloop1]
  · obtain ⟨⟨p1, acc1⟩, hloop2, hp1_len, hacc1_lt, hacc1_F, hp1⟩ :=
      (tail_step s0 acc0 1#usize hs0_len (by change 1 ≤ (1#usize).val; decide) (by change 1 ≤ N; omega) hacc0_lt hacc0_F hs0_get).2
    dsimp only at hp1_len hacc1_lt hacc1_F hp1
    refine ⟨UScalar.cast .U32 acc1, p1, ?_, hp1_len,
      by rw [cast32 (lt_trans hacc1_lt (by decide))]; exact hacc1_lt,
      by rw [cast32 (lt_trans hacc1_lt (by decide))]; exact hacc1_F, hp1⟩
    unfold m31.batch_inv_prefixes
    dsimp only [s0, acc0, nU] at hN4 hloop2
    simp only [himu0, hx0, hN4, ↓reduceIte, lift, bind_ok, uncurry_pair, hloop2]

private theorem prefProd_eq_zero_iff (xs : Slice m31.M31)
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

/-- **`M31::batch_inv`**: returns `false` iff length mismatch or some element is zero; otherwise `true` with
every output canonical and `out[k] * xs[k] = 1` in `ZMod p`. -/
theorem m31_batch_inv_correct (xs out : Slice m31.M31)
    (hxs : ∀ j < xs.val.length, (xs.val.getD j 0#u32).val < p) :
    ∃ (ok_b : Bool) (out' : Slice m31.M31),
      m31.M31.batch_inv xs out = .ok (ok_b, out') ∧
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
    unfold m31.M31.batch_inv; dsimp only [nU] at hlen; simp only [hlen, ↓reduceIte]
  · have hlen_eq : out.val.length = N := by
      have h : Slice.len out = nU := by
        by_contra hne; exact hlen (bne_iff_ne.mpr hne)
      have hv := congrArg UScalar.val h
      rwa [Slice.len_val, Slice.length, hnU] at hv
    by_cases hN0 : nU = 0#usize
    · have hN0' : N = 0 := by rw [← hnU, hN0]; rfl
      refine ⟨true, out, ?_, rfl, ⟨fun _ => ⟨hlen_eq, fun k hk => by omega⟩, fun _ => rfl⟩, fun _ k hk => by omega⟩
      unfold m31.M31.batch_inv; dsimp only [nU] at hlen hN0; rw [ite_eq_right hlen]; simp only [hN0, ↓reduceIte]
    · have hNpos : 0 < N := by
        by_contra h; apply hN0; exact UScalar.eq_of_val_eq (by rw [hnU]; change N = 0; omega)
      obtain ⟨acc, out1, hpref, hout1_len, hacc_lt, hacc_F, hout1⟩ :=
        batch_inv_prefixes_correct xs out hNpos (le_of_eq hlen_eq.symm) hxs
      by_cases hacc0 : acc.val = 0
      · have hinv0 := (try_inv_correct acc hacc_lt).1 hacc0
        have hex0 : ∃ k < N, (xs.val.getD k 0#u32).val = 0 := by
          rw [← prefProd_eq_zero_iff xs hxs, ← hacc_F, hacc0]; rfl
        refine ⟨false, out1, ?_, hout1_len, ?_, by simp⟩
        · unfold m31.M31.batch_inv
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
        have bstep : ∀ (o : Slice m31.M31) (ia : U64) (j : Usize),
            o.val.length = N → 1 < j.val → j.val ≤ N → ia.val < p →
            (ia.val : F) = (v.val : F) * suffProd xs j.val N →
            (∀ k < j.val, (o.val.getD k 0#u32).val < p ∧ ((o.val.getD k 0#u32).val : F) = prefProd xs k) →
            (∀ k, j.val ≤ k → k < N → (o.val.getD k 0#u32).val < p ∧
              ((o.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) →
            ∃ (o' : Slice m31.M31) (ia' : U64) (r : U64),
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
            ∃ y : Slice m31.M31 × U64 × Usize,
              m31.M31.batch_inv_loop0 xs out1 nU ia0 nU = .ok y ∧
              1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = N ∧
              y.2.1.val < p ∧ (y.2.1.val : F) = (v.val : F) * suffProd xs y.2.2.val N ∧
              (∀ k < y.2.2.val, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k) ∧
              (∀ k, y.2.2.val ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold m31.M31.batch_inv_loop0
          refine loop_spec (fun (x : Slice m31.M31 × U64 × Usize) => m31.M31.batch_inv_loop0.body xs nU x.1 x.2.1 x.2.2)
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
            unfold m31.M31.batch_inv_loop0.body
            simp only [hj5, hjn, ↓reduceIte, p64_ok, lift, bind_ok,
              hx0, ho0, hr0, hu0, hia1, hx1, ho1, hr1, hu1, hia2, hx2, ho2, hr2, hu2, hia3, hx3, ho3, hr3, hu3, hia4]
            refine ⟨(o4, ia4, Usize.wrapping_sub j 4#usize), rfl, by dsimp only; rw [es4]; omega, by dsimp only; rw [es4]; omega,
              by dsimp only; rw [es4]; omega, hl4, Bi4, by dsimp only; rw [es4]; exact Fi4,
              by dsimp only; rw [es4]; exact hlo4, by dsimp only; rw [es4]; exact hhi4⟩
          · rintro ⟨o, ia, j⟩ ⟨hj_ge, hj_le, hrem, hol, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hol hia_lt hia_F hlo hhi ⊢
            have hlt5 : ¬ j ≥ 5#usize := by change ¬ 5 ≤ j.val; omega
            unfold m31.M31.batch_inv_loop0.body
            simp only [hlt5, ↓reduceIte]
            exact ⟨(o, ia, j), rfl, hj_ge, hj_le, hol, hia_lt, hia_F, hlo, hhi⟩
        dsimp only at hj1_ge hj1_le hout2_len hia1_lt hia1_F hout2_lo hout2_hi
        -- Loop 1: scalar backward tail
        obtain ⟨⟨out3, ia2⟩, hloop1, hout3_len, hia2_lt, hia2_F, hout3_hi⟩ :
            ∃ y : Slice m31.M31 × U64,
              m31.M31.batch_inv_loop1 xs out2 nU ia1 j1 = .ok y ∧
              y.1.val.length = N ∧ y.2.val < p ∧ (y.2.val : F) = (v.val : F) * suffProd xs 1 N ∧
              (∀ k, 1 ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold m31.M31.batch_inv_loop1
          refine loop_spec (fun (x : Slice m31.M31 × U64 × Usize) => m31.M31.batch_inv_loop1.body xs nU x.1 x.2.1 x.2.2)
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
            unfold m31.M31.batch_inv_loop1.body
            simp only [hj1, hjn, ↓reduceIte, p64_ok, lift, bind_ok, hx, ho, hr, hu, hia']
            exact ⟨(o', ia', Usize.wrapping_sub j 1#usize), rfl, by dsimp only; rw [es1]; omega, by dsimp only; rw [es1]; omega,
              by dsimp only; rw [es1]; omega, hl', Bi', by dsimp only; rw [es1]; exact Fi', by dsimp only; rw [es1]; exact hlo', by dsimp only; rw [es1]; exact hhi'⟩
          · rintro ⟨o, ia, j⟩ ⟨hj_ge, hj_le, hrem, hol, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hol hia_lt hia_F hlo hhi ⊢
            have hng : ¬ j > 1#usize := by change ¬ 1 < j.val; omega
            have hj_eq : j.val = 1 := by omega
            unfold m31.M31.batch_inv_loop1.body
            simp only [hng, ↓reduceIte]
            exact ⟨(o, ia), rfl, hol, hia_lt, by rwa [hj_eq] at hia_F, by rwa [hj_eq] at hhi⟩
        dsimp only at hout3_len hia2_lt hia2_F hout3_hi
        obtain ⟨out4, hu0, hout4_len, hout4_get⟩ := inv_slice_upd out3 0#usize (UScalar.cast .U32 ia2) (by change 0 < _; omega)
        refine ⟨true, out4, ?_, by omega, ⟨fun _ => ⟨hlen_eq, hnz⟩, fun _ => rfl⟩, ?_⟩
        · unfold m31.M31.batch_inv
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

/-- **`M31::batch_inv_in_place`**: returns `false` (leaving `xs` unchanged) iff `scratch.len < xs.len` or some
element is zero; otherwise `true` with every `xs'[k]` canonical and `xs'[k] * xs[k] = 1` in `ZMod p`. -/
theorem m31_batch_inv_in_place_correct (xs scratch : Slice m31.M31)
    (hxs : ∀ j < xs.val.length, (xs.val.getD j 0#u32).val < p) :
    ∃ (ok_b : Bool) (xs' scratch' : Slice m31.M31),
      m31.M31.batch_inv_in_place xs scratch = .ok (ok_b, xs', scratch') ∧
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
    unfold m31.M31.batch_inv_in_place; dsimp only [nU] at hlen; simp only [hlen, ↓reduceIte]
  · have hlen_ge : N ≤ scratch.val.length := by
      have h : ¬ (Slice.len scratch).val < nU.val := hlen
      rw [Slice.len_val, Slice.length, hnU] at h; omega
    by_cases hN0 : nU = 0#usize
    · have hN0' : N = 0 := by rw [← hnU, hN0]; rfl
      refine ⟨true, xs, scratch, ?_, rfl, ⟨fun _ => ⟨hlen_ge, fun k hk => by omega⟩, fun _ => rfl⟩, by simp, fun _ k hk => by omega⟩
      unfold m31.M31.batch_inv_in_place; dsimp only [nU] at hlen hN0; rw [ite_eq_right hlen]; simp only [hN0, ↓reduceIte]
    · have hNpos : 0 < N := by
        by_contra h; apply hN0; exact UScalar.eq_of_val_eq (by rw [hnU]; change N = 0; omega)
      obtain ⟨acc, scr1, hpref, hscr1_len, hacc_lt, hacc_F, hscr1⟩ :=
        batch_inv_prefixes_correct xs scratch hNpos hlen_ge hxs
      by_cases hacc0 : acc.val = 0
      · have hinv0 := (try_inv_correct acc hacc_lt).1 hacc0
        have hex0 : ∃ k < N, (xs.val.getD k 0#u32).val = 0 := by
          rw [← prefProd_eq_zero_iff xs hxs, ← hacc_F, hacc0]; rfl
        refine ⟨false, xs, scr1, ?_, rfl, ?_, fun _ => rfl, by simp⟩
        · unfold m31.M31.batch_inv_in_place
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
        have bstep : ∀ (x : Slice m31.M31) (ia : U64) (j : Usize),
            x.val.length = N → 1 < j.val → j.val ≤ N → ia.val < p →
            (ia.val : F) = (v.val : F) * suffProd xs j.val N →
            (∀ k < j.val, x.val.getD k 0#u32 = xs.val.getD k 0#u32) →
            (∀ k, j.val ≤ k → k < N → (x.val.getD k 0#u32).val < p ∧
              ((x.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) →
            ∃ (x' : Slice m31.M31) (ia' : U64) (r : U64),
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
            ∃ y : Slice m31.M31 × U64 × Usize,
              m31.batch_inv_finish_in_place_loop0 xs scr1 nU ia0 nU = .ok y ∧
              1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = N ∧
              y.2.1.val < p ∧ (y.2.1.val : F) = (v.val : F) * suffProd xs y.2.2.val N ∧
              (∀ k < y.2.2.val, y.1.val.getD k 0#u32 = xs.val.getD k 0#u32) ∧
              (∀ k, y.2.2.val ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold m31.batch_inv_finish_in_place_loop0
          refine loop_spec (fun (x : Slice m31.M31 × U64 × Usize) => m31.batch_inv_finish_in_place_loop0.body scr1 nU x.1 x.2.1 x.2.2)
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
            unfold m31.batch_inv_finish_in_place_loop0.body
            simp only [hj5, hjn, ↓reduceIte, p64_ok, lift, bind_ok,
              hx0, hp0, hr0, hu0, hia1, hx1, hp1, hr1, hu1, hia2, hx2, hp2, hr2, hu2, hia3, hx3, hp3, hr3, hu3, hia4]
            refine ⟨(x4, ia4, Usize.wrapping_sub j 4#usize), rfl, by dsimp only; rw [es4]; omega, by dsimp only; rw [es4]; omega,
              by dsimp only; rw [es4]; omega, hl4, Bi4, by dsimp only; rw [es4]; exact Fi4,
              by dsimp only; rw [es4]; exact hlo4, by dsimp only; rw [es4]; exact hhi4⟩
          · rintro ⟨x, ia, j⟩ ⟨hj_ge, hj_le, hrem, hxl, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hxl hia_lt hia_F hlo hhi ⊢
            have hlt5 : ¬ j ≥ 5#usize := by change ¬ 5 ≤ j.val; omega
            unfold m31.batch_inv_finish_in_place_loop0.body
            simp only [hlt5, ↓reduceIte]
            exact ⟨(x, ia, j), rfl, hj_ge, hj_le, hxl, hia_lt, hia_F, hlo, hhi⟩
        dsimp only at hj1_ge hj1_le hxs1_len hia1_lt hia1_F hxs1_lo hxs1_hi
        -- Loop 1: scalar in-place backward tail
        obtain ⟨⟨xs2, ia2⟩, hloop1, hxs2_len, hia2_lt, hia2_F, hxs2_hi⟩ :
            ∃ y : Slice m31.M31 × U64,
              m31.batch_inv_finish_in_place_loop1 xs1 scr1 nU ia1 j1 = .ok y ∧
              y.1.val.length = N ∧ y.2.val < p ∧ (y.2.val : F) = (v.val : F) * suffProd xs 1 N ∧
              (∀ k, 1 ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold m31.batch_inv_finish_in_place_loop1
          refine loop_spec (fun (x : Slice m31.M31 × U64 × Usize) => m31.batch_inv_finish_in_place_loop1.body scr1 nU x.1 x.2.1 x.2.2)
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
            unfold m31.batch_inv_finish_in_place_loop1.body
            simp only [hj1, hjn, ↓reduceIte, p64_ok, lift, bind_ok, hx, hp', hr, hu, hia']
            exact ⟨(x', ia', Usize.wrapping_sub j 1#usize), rfl, by dsimp only; rw [es1]; omega, by dsimp only; rw [es1]; omega,
              by dsimp only; rw [es1]; omega, hl', Bi', by dsimp only; rw [es1]; exact Fi', by dsimp only; rw [es1]; exact hlo', by dsimp only; rw [es1]; exact hhi'⟩
          · rintro ⟨x, ia, j⟩ ⟨hj_ge, hj_le, hrem, hxl, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hxl hia_lt hia_F hlo hhi ⊢
            have hng : ¬ j > 1#usize := by change ¬ 1 < j.val; omega
            have hj_eq : j.val = 1 := by omega
            unfold m31.batch_inv_finish_in_place_loop1.body
            simp only [hng, ↓reduceIte]
            exact ⟨(x, ia), rfl, hxl, hia_lt, by rwa [hj_eq] at hia_F, by rwa [hj_eq] at hhi⟩
        dsimp only at hxs2_len hia2_lt hia2_F hxs2_hi
        obtain ⟨xs3, hu0, hxs3_len, hxs3_get⟩ := inv_slice_upd xs2 0#usize (UScalar.cast .U32 ia2) (by change 0 < _; omega)
        have hfin : m31.batch_inv_finish_in_place xs scr1 v = .ok xs3 := by
          unfold m31.batch_inv_finish_in_place
          dsimp only [nU, ia0] at hloop0 hloop1
          simp only [lift, bind_ok, uncurry_pair, hloop0, hloop1, hu0]
        refine ⟨true, xs3, scr1, ?_, by omega, ⟨fun _ => ⟨hlen_ge, hnz⟩, fun _ => rfl⟩, by simp, ?_⟩
        · unfold m31.M31.batch_inv_in_place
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

/-! ## `Qm31::try_inv` -/

private theorem m31_neg1_non_sq : ∀ t : F, t ^ 2 ≠ -1 := by
  intro t ht
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have h1 : (t ^ 2) ^ 1073741823 = 1 := by
    rw [← pow_mul, show 2 * 1073741823 = p - 1 from rfl]
    exact ZMod.pow_card_sub_one_eq_one ht0
  rw [ht] at h1
  have h2 : (-1 : F) ^ 1073741823 = -1 := Odd.neg_one_pow (show Odd 1073741823 from ⟨536870911, rfl⟩)
  rw [h2] at h1
  exact absurd h1 (by decide)

private theorem m31_five_non_sq : ∀ t : F, t ^ 2 ≠ 5 := by
  intro t ht
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; exact absurd ht (by decide)
  have h1 : (t ^ 2) ^ 1073741823 = 1 := by
    rw [← pow_mul, show 2 * 1073741823 = p - 1 from rfl]
    exact ZMod.pow_card_sub_one_eq_one ht0
  rw [ht] at h1
  have h2 : (5 : F) ^ 1073741823 = -1 := by norm_num [p]; decide
  rw [h2] at h1
  exact absurd h1 (by decide)

private theorem m31_sum_sq_eq_zero {x y : F} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sq_eq_zero_iff] at h
    exact ⟨h, rfl⟩
  · exfalso
    apply m31_neg1_non_sq (x * y⁻¹)
    rw [mul_pow, inv_pow]
    have h' : x ^ 2 = -(y ^ 2) := by linear_combination h
    rw [h', neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hy)]

private theorem qm31_norm_eq_zero {a0 a1 a2 a3 : F}
    (h0 : a0 ^ 2 - a1 ^ 2 - 2 * (a2 ^ 2 - a3 ^ 2) + 2 * a2 * a3 = 0)
    (h1 : 2 * a0 * a1 - (a2 ^ 2 - a3 ^ 2) - 4 * a2 * a3 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have hnorm : (a0 ^ 2 + a1 ^ 2) ^ 2 = 5 * (a2 ^ 2 + a3 ^ 2) ^ 2 := by
    have e1 : a0 ^ 2 - a1 ^ 2 = 2 * (a2 ^ 2 - a3 ^ 2) - 2 * a2 * a3 := by linear_combination h0
    have e2 : 2 * a0 * a1 = (a2 ^ 2 - a3 ^ 2) + 4 * a2 * a3 := by linear_combination h1
    calc (a0 ^ 2 + a1 ^ 2) ^ 2 = (a0 ^ 2 - a1 ^ 2) ^ 2 + (2 * a0 * a1) ^ 2 := by ring
      _ = (2 * (a2 ^ 2 - a3 ^ 2) - 2 * a2 * a3) ^ 2 + ((a2 ^ 2 - a3 ^ 2) + 4 * a2 * a3) ^ 2 := by rw [e1, e2]
      _ = 5 * (a2 ^ 2 + a3 ^ 2) ^ 2 := by ring
  have h23 : a2 ^ 2 + a3 ^ 2 = 0 := by
    by_contra hne
    apply m31_five_non_sq ((a0 ^ 2 + a1 ^ 2) * (a2 ^ 2 + a3 ^ 2)⁻¹)
    rw [mul_pow, inv_pow, hnorm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hne), mul_one]
  obtain ⟨ha2, ha3⟩ := m31_sum_sq_eq_zero h23
  rw [h23] at hnorm
  have h01 : a0 ^ 2 + a1 ^ 2 = 0 := by
    have : (a0 ^ 2 + a1 ^ 2) ^ 2 = 0 := by simpa using hnorm
    exact sq_eq_zero_iff.mp this
  obtain ⟨ha0, ha1⟩ := m31_sum_sq_eq_zero h01
  exact ⟨ha0, ha1, ha2, ha3⟩

/-- **`Qm31::try_inv`**: `None` iff all four limbs are zero; otherwise `Some r` with `r` canonical
and `absQ r * absQ a = 1` in `Q = M31[u] / (u^4 - 4 u^2 + 5)`. -/
theorem qm31_try_inv_correct (a : qm31.Qm31) (ha : Canon a) :
    ((∀ k < 4, limb a k = 0) → qm31.Qm31.try_inv a = .ok none) ∧
    ((∃ k < 4, limb a k ≠ 0) → ∃ r : qm31.Qm31, qm31.Qm31.try_inv a = .ok (some r) ∧
      Canon r ∧ absQ r * absQ a = 1) := by
  obtain ⟨u0, u1, u2, u3, eu0, eu1, eu2, eu3, vu0, vu1, vu2, vu3, A0, A1, A2, A3⟩ := limb4 a ha
  have hp : p = 2147483647 := rfl
  have hp2 : p * p = 4611686014132420609 := rfl
  have h4p2 : 4 * p * p = 18446744056529682436 := rfl
  set a0 : U64 := UScalar.cast .U64 u0
  set a1 : U64 := UScalar.cast .U64 u1
  set a2 : U64 := UScalar.cast .U64 u2
  set a3 : U64 := UScalar.cast .U64 u3
  have ha0 : a0.val = limb a 0 := by rw [cast64, vu0]
  have ha1 : a1.val = limb a 1 := by rw [cast64, vu1]
  have ha2 : a2.val = limb a 2 := by rw [cast64, vu2]
  have ha3 : a3.val = limb a 3 := by rw [cast64, vu3]
  have Ba0 : a0.val < p := by rw [ha0, ← vu0]; exact A0
  have Ba1 : a1.val < p := by rw [ha1, ← vu1]; exact A1
  have Ba2 : a2.val < p := by rw [ha2, ← vu2]; exact A2
  have Ba3 : a3.val < p := by rw [ha3, ← vu3]; exact A3
  -- Prefix evaluation up to `d`
  have hi4 : (core.num.U64.wrapping_add a2 a3).val = a2.val + a3.val := add64 (by omega)
  have hi6 : (core.num.U64.wrapping_add a2 pU).val = a2.val + p := by rw [add64 (by rw [p64_val]; omega), p64_val]
  have hi7 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a2 pU) a3).val = a2.val + p - a3.val := by
    rw [sub64 (by rw [hi6]; omega), hi6]
  have hi8 : (core.num.U64.wrapping_mul (core.num.U64.wrapping_add a2 a3)
      (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a2 pU) a3)).val =
      (a2.val + a3.val) * (a2.val + p - a3.val) := by
    rw [mul64 (by rw [hi4, hi7]; exact lt_of_le_of_lt (Nat.mul_le_mul (show a2.val + a3.val ≤ 2 * p by omega) (show a2.val + p - a3.val ≤ 2 * p by omega)) (by decide)), hi4, hi7]
  obtain ⟨re1, hre1, vre1⟩ := modp (core.num.U64.wrapping_mul (core.num.U64.wrapping_add a2 a3)
    (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a2 pU) a3))
  have Bre1 : re1.val < p := by rw [vre1]; exact Nat.mod_lt _ (by decide)
  have hi9 : (core.num.U64.wrapping_mul a2 a3).val = a2.val * a3.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (by omega : a2.val ≤ p) (by omega : a3.val ≤ p)) (by decide))
  have Bi9 : a2.val * a3.val ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  have hi10 : (U64.wrapping_shl (core.num.U64.wrapping_mul a2 a3) 1#u32).val = 2 * (a2.val * a3.val) := by
    rw [dbl64 (by rw [hi9]; omega), hi9]
  obtain ⟨im1, him1, vim1⟩ := modp (U64.wrapping_shl (core.num.U64.wrapping_mul a2 a3) 1#u32)
  have Bim1 : im1.val < p := by rw [vim1]; exact Nat.mod_lt _ (by decide)
  set nre1 : U64 := core.num.U64.wrapping_sub pU re1
  have hnre1 : nre1.val = p - re1.val := by rw [sub64 (by rw [p64_val]; omega), p64_val]
  have hi11 : (core.num.U64.wrapping_add a0 a1).val = a0.val + a1.val := add64 (by omega)
  have hi12 : (core.num.U64.wrapping_add a0 pU).val = a0.val + p := by rw [add64 (by rw [p64_val]; omega), p64_val]
  have hi13 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a0 pU) a1).val = a0.val + p - a1.val := by
    rw [sub64 (by rw [hi12]; omega), hi12]
  have hi14 : (core.num.U64.wrapping_mul (core.num.U64.wrapping_add a0 a1)
      (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a0 pU) a1)).val =
      (a0.val + a1.val) * (a0.val + p - a1.val) := by
    rw [mul64 (by rw [hi11, hi13]; exact lt_of_le_of_lt (Nat.mul_le_mul (show a0.val + a1.val ≤ 2 * p by omega) (show a0.val + p - a1.val ≤ 2 * p by omega)) (by decide)), hi11, hi13]
  have Bi14 : (a0.val + a1.val) * (a0.val + p - a1.val) ≤ 4 * p * p := by
    calc (a0.val + a1.val) * (a0.val + p - a1.val) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * p * p := by ring
  have hi15 : (U64.wrapping_shl nre1 1#u32).val = 2 * nre1.val := dbl64 (by omega)
  have hi16 : (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (core.num.U64.wrapping_add a0 a1)
        (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a0 pU) a1))
      (U64.wrapping_shl nre1 1#u32)).val =
      (a0.val + a1.val) * (a0.val + p - a1.val) + 2 * nre1.val := by
    rw [add64 (by rw [hi14, hi15]; omega), hi14, hi15]
  have hi17 : (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (core.num.U64.wrapping_add a0 a1)
          (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a0 pU) a1))
        (U64.wrapping_shl nre1 1#u32)) im1).val =
      (a0.val + a1.val) * (a0.val + p - a1.val) + 2 * nre1.val + im1.val := by
    rw [add64 (by rw [hi16]; omega), hi16]
  obtain ⟨n0, hn0, vn0⟩ := modp (core.num.U64.wrapping_add
    (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (core.num.U64.wrapping_add a0 a1)
        (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a0 pU) a1))
      (U64.wrapping_shl nre1 1#u32)) im1)
  have Bn0 : n0.val < p := by rw [vn0]; exact Nat.mod_lt _ (by decide)
  have hi18 : (core.num.U64.wrapping_mul a0 a1).val = a0.val * a1.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (by omega : a0.val ≤ p) (by omega : a1.val ≤ p)) (by decide))
  have Bi18 : a0.val * a1.val ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  have hi19 : (U64.wrapping_shl (core.num.U64.wrapping_mul a0 a1) 1#u32).val = 2 * (a0.val * a1.val) := by
    rw [dbl64 (by rw [hi18]; omega), hi18]
  have hi20 : (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_mul a0 a1) 1#u32) nre1).val =
      2 * (a0.val * a1.val) + nre1.val := by rw [add64 (by rw [hi19]; omega), hi19]
  have hi21 : (core.num.U64.wrapping_sub pU im1).val = p - im1.val := by rw [sub64 (by rw [p64_val]; omega), p64_val]
  have hi22 : (U64.wrapping_shl (core.num.U64.wrapping_sub pU im1) 1#u32).val = 2 * (p - im1.val) := by
    rw [dbl64 (by rw [hi21]; omega), hi21]
  have hi23 : (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_mul a0 a1) 1#u32) nre1)
      (U64.wrapping_shl (core.num.U64.wrapping_sub pU im1) 1#u32)).val =
      2 * (a0.val * a1.val) + nre1.val + 2 * (p - im1.val) := by
    rw [add64 (by rw [hi20, hi22]; omega), hi20, hi22]
  obtain ⟨n1, hn1, vn1⟩ := modp (core.num.U64.wrapping_add
    (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_mul a0 a1) 1#u32) nre1)
    (U64.wrapping_shl (core.num.U64.wrapping_sub pU im1) 1#u32))
  have Bn1 : n1.val < p := by rw [vn1]; exact Nat.mod_lt _ (by decide)
  have hi24 : (core.num.U64.wrapping_mul n0 n0).val = n0.val * n0.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (by omega : n0.val ≤ p) (by omega : n0.val ≤ p)) (by decide))
  have Bi24 : n0.val * n0.val ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  have hi25 : (core.num.U64.wrapping_mul n1 n1).val = n1.val * n1.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (by omega : n1.val ≤ p) (by omega : n1.val ≤ p)) (by decide))
  have Bi25 : n1.val * n1.val ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  have hi26 : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n0 n0) (core.num.U64.wrapping_mul n1 n1)).val =
      n0.val * n0.val + n1.val * n1.val := by rw [add64 (by rw [hi24, hi25]; omega), hi24, hi25]
  obtain ⟨d, hd, vd⟩ := modp (core.num.U64.wrapping_add (core.num.U64.wrapping_mul n0 n0) (core.num.U64.wrapping_mul n1 n1))
  have Bd : d.val < p := by rw [vd]; exact Nat.mod_lt _ (by decide)
  have Bd32 : (UScalar.cast .U32 d).val = d.val := cast32 (lt_trans Bd (by decide))
  -- Field equations for `re1, im1, n0, n1, d`
  have p0 : (p : F) = 0 := ZMod.natCast_self p
  have Fre1 : (re1.val : F) = (a2.val : F) ^ 2 - (a3.val : F) ^ 2 := by
    have hsub : ((a2.val + p - a3.val : ℕ) : F) = (a2.val : F) - (a3.val : F) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, p0, add_zero]
    rw [vre1, cast_mod, hi8, Nat.cast_mul, Nat.cast_add, hsub]; ring
  have Fim1 : (im1.val : F) = 2 * (a2.val : F) * a3.val := by
    rw [vim1, cast_mod, hi10]; push_cast; ring
  have Fnre1 : (nre1.val : F) = -(re1.val : F) := by
    rw [hnre1, Nat.cast_sub (le_of_lt Bre1), p0, zero_sub]
  have Fn0 : (n0.val : F) = (a0.val : F) ^ 2 - (a1.val : F) ^ 2 - 2 * ((a2.val : F) ^ 2 - (a3.val : F) ^ 2) + 2 * a2.val * a3.val := by
    have hsub : ((a0.val + p - a1.val : ℕ) : F) = (a0.val : F) - (a1.val : F) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, p0, add_zero]
    rw [vn0, cast_mod, hi17]; push_cast; rw [hsub, Fnre1, Fre1, Fim1]; ring
  have Fn1 : (n1.val : F) = 2 * (a0.val : F) * a1.val - ((a2.val : F) ^ 2 - (a3.val : F) ^ 2) - 4 * a2.val * a3.val := by
    have hsub : ((p - im1.val : ℕ) : F) = -(im1.val : F) := by
      rw [Nat.cast_sub (le_of_lt Bim1), p0, zero_sub]
    rw [vn1, cast_mod, hi23]; push_cast; rw [Fnre1, hsub, Fre1, Fim1]; ring
  have Fd : (d.val : F) = (n0.val : F) ^ 2 + (n1.val : F) ^ 2 := by
    rw [vd, cast_mod, hi26]; push_cast; ring
  constructor
  · intro hall
    have hz0 : a0.val = 0 := by rw [ha0]; exact hall 0 (by omega)
    have hz1 : a1.val = 0 := by rw [ha1]; exact hall 1 (by omega)
    have hz2 : a2.val = 0 := by rw [ha2]; exact hall 2 (by omega)
    have hz3 : a3.val = 0 := by rw [ha3]; exact hall 3 (by omega)
    have hdF0 : (d.val : F) = 0 := by rw [Fd, Fn0, Fn1, hz0, hz1, hz2, hz3]; norm_num
    have hd0 : d.val = 0 := by
      rw [ZMod.natCast_eq_zero_iff] at hdF0; exact Nat.eq_zero_of_dvd_of_lt hdF0 Bd
    have hinv0 := (try_inv_correct (UScalar.cast .U32 d) (by omega)).1 (by omega)
    unfold qm31.Qm31.try_inv
    dsimp only [a0, a1, a2, a3, nre1] at hre1 him1 hn0 hn1 hd
    simp only [eu0, eu1, eu2, eu3, p64_ok, lift, bind_ok, hre1, him1, hn0, hn1, hd, hinv0]
  · rintro ⟨k, hk, hkne⟩
    have hd_nz : d.val ≠ 0 := by
      intro hd0
      have hdF0 : (d.val : F) = 0 := by rw [hd0]; rfl
      rw [Fd] at hdF0
      obtain ⟨hn0_0, hn1_0⟩ := m31_sum_sq_eq_zero hdF0
      rw [Fn0] at hn0_0; rw [Fn1] at hn1_0
      obtain ⟨ha0_0, ha1_0, ha2_0, ha3_0⟩ := qm31_norm_eq_zero hn0_0 hn1_0
      have to0 : ∀ x : ℕ, x < p → (x : F) = 0 → x = 0 := fun x hx h0 =>
        Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff x p).mp h0) hx
      interval_cases k
      · exact hkne (by rw [← ha0]; exact to0 _ Ba0 ha0_0)
      · exact hkne (by rw [← ha1]; exact to0 _ Ba1 ha1_0)
      · exact hkne (by rw [← ha2]; exact to0 _ Ba2 ha2_0)
      · exact hkne (by rw [← ha3]; exact to0 _ Ba3 ha3_0)
    obtain ⟨v, hinv, Bv, Fv⟩ := (try_inv_correct (UScalar.cast .U32 d) (by omega)).2 (by omega)
    rw [Bd32] at Fv
    set inv_d : U64 := UScalar.cast .U64 v
    have hinv_d : inv_d.val = v.val := cast64 v
    have Binv : inv_d.val < p := by rw [hinv_d]; exact Bv
    obtain ⟨q0, hq0, Bq0, Fq0⟩ := mul_mod_step n0 inv_d Bn0 Binv
    obtain ⟨mq1, hmq1, Bmq1, Fmq1⟩ := mul_mod_step n1 inv_d Bn1 Binv
    set q1 : U64 := core.num.U64.wrapping_sub pU mq1
    set mq0 : U64 := core.num.U64.wrapping_sub pU q0
    have hq1 : q1.val = p - mq1.val := by rw [sub64 (by rw [p64_val]; omega), p64_val]
    have hmq0 : mq0.val = p - q0.val := by rw [sub64 (by rw [p64_val]; omega), p64_val]
    have Fq1 : (q1.val : F) = -(mq1.val : F) := by rw [hq1, Nat.cast_sub (le_of_lt Bmq1), p0, zero_sub]
    have Fmq0 : (mq0.val : F) = -(q0.val : F) := by rw [hmq0, Nat.cast_sub (le_of_lt Bq0), p0, zero_sub]
    have mul_add_mod : ∀ (x y z w : U64), x.val < p → y.val ≤ p → z.val < p → w.val ≤ p →
        ∃ r : U64,
          ((core.num.U64.wrapping_add (core.num.U64.wrapping_mul x y) (core.num.U64.wrapping_mul z w)) % pU : Result U64) = .ok r ∧
          r.val < p ∧ (r.val : F) = (x.val : F) * y.val + (z.val : F) * w.val := by
      intro x y z w hx hy hz hw
      have Bxy : x.val * y.val ≤ p * p := Nat.mul_le_mul (by omega) hy
      have Bzw : z.val * w.val ≤ p * p := Nat.mul_le_mul (by omega) hw
      have hm1 : (core.num.U64.wrapping_mul x y).val = x.val * y.val := mul64 (by omega)
      have hm2 : (core.num.U64.wrapping_mul z w).val = z.val * w.val := mul64 (by omega)
      have ha' : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul x y) (core.num.U64.wrapping_mul z w)).val =
          x.val * y.val + z.val * w.val := by rw [add64 (by rw [hm1, hm2]; omega), hm1, hm2]
      obtain ⟨r, hr, vr⟩ := modp (core.num.U64.wrapping_add (core.num.U64.wrapping_mul x y) (core.num.U64.wrapping_mul z w))
      refine ⟨r, hr, by rw [vr]; exact Nat.mod_lt _ (by decide), ?_⟩
      rw [vr, cast_mod, ha']; push_cast; ring
    obtain ⟨r0, hr0, Br0, Fr0⟩ := mul_add_mod a0 q0 a1 mq1 Ba0 (le_of_lt Bq0) Ba1 (le_of_lt Bmq1)
    obtain ⟨r1, hr1, Br1, Fr1⟩ := mul_add_mod a0 q1 a1 q0 Ba0 (by omega) Ba1 (le_of_lt Bq0)
    obtain ⟨r2, hr2, Br2, Fr2⟩ := mul_add_mod a3 q1 a2 mq0 Ba3 (by omega) Ba2 (by omega)
    obtain ⟨r3, hr3, Br3, Fr3⟩ := mul_add_mod a2 mq1 a3 mq0 Ba2 (le_of_lt Bmq1) Ba3 (by omega)
    refine ⟨Array.make 4#usize [UScalar.cast .U32 r0, UScalar.cast .U32 r1, UScalar.cast .U32 r2, UScalar.cast .U32 r3], ?_, ?_, ?_⟩
    · unfold qm31.Qm31.try_inv
      dsimp only [a0, a1, a2, a3, nre1, inv_d, q1, mq0] at hre1 him1 hn0 hn1 hd hq0 hmq1 hr0 hr1 hr2 hr3
      simp only [eu0, eu1, eu2, eu3, p64_ok, lift, bind_ok, hre1, him1, hn0, hn1, hd, hinv,
        hq0, hmq1, hr0, hr1, hr2, hr3]
    · intro j hj; interval_cases j
      · change (UScalar.cast .U32 r0).val < p; rw [cast32 (lt_trans Br0 (by decide))]; exact Br0
      · change (UScalar.cast .U32 r1).val < p; rw [cast32 (lt_trans Br1 (by decide))]; exact Br1
      · change (UScalar.cast .U32 r2).val < p; rw [cast32 (lt_trans Br2 (by decide))]; exact Br2
      · change (UScalar.cast .U32 r3).val < p; rw [cast32 (lt_trans Br3 (by decide))]; exact Br3
    · unfold absQ embed
      change (algebraMap F Q ((UScalar.cast .U32 r0).val : F) +
          algebraMap F Q ((UScalar.cast .U32 r1).val : F) * iQ +
          algebraMap F Q ((UScalar.cast .U32 r2).val : F) * uQ +
          algebraMap F Q ((UScalar.cast .U32 r3).val : F) * iQ * uQ) * _ = 1
      beta_reduce
      rw [cast32 (lt_trans Br0 (by decide)), cast32 (lt_trans Br1 (by decide)),
        cast32 (lt_trans Br2 (by decide)), cast32 (lt_trans Br3 (by decide))]
      rw [Fr0, Fr1, Fr2, Fr3, Fq1, Fmq0, Fq0, Fmq1, Fn0, Fn1, hinv_d]
      rw [← ha0, ← ha1, ← ha2, ← ha3]
      have hvdQ : algebraMap F Q (v.val : F) *
          ((algebraMap F Q (a0.val : F) ^ 2 - algebraMap F Q (a1.val : F) ^ 2 -
              2 * (algebraMap F Q (a2.val : F) ^ 2 - algebraMap F Q (a3.val : F) ^ 2) +
              2 * algebraMap F Q (a2.val : F) * algebraMap F Q (a3.val : F)) ^ 2 +
            (2 * algebraMap F Q (a0.val : F) * algebraMap F Q (a1.val : F) -
              (algebraMap F Q (a2.val : F) ^ 2 - algebraMap F Q (a3.val : F) ^ 2) -
              4 * algebraMap F Q (a2.val : F) * algebraMap F Q (a3.val : F)) ^ 2) = 1 := by
        have hF : (v.val : F) *
            (((a0.val : F) ^ 2 - (a1.val : F) ^ 2 - 2 * ((a2.val : F) ^ 2 - (a3.val : F) ^ 2) + 2 * a2.val * a3.val) ^ 2 +
              (2 * (a0.val : F) * a1.val - ((a2.val : F) ^ 2 - (a3.val : F) ^ 2) - 4 * a2.val * a3.val) ^ 2) = 1 := by
          rw [← Fn0, ← Fn1, ← Fd]; exact Fv
        have hQ := congrArg (algebraMap F Q) hF
        simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using hQ
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
      generalize algebraMap F Q (a0.val : F) = x0 at hvdQ ⊢
      generalize algebraMap F Q (a1.val : F) = x1 at hvdQ ⊢
      generalize algebraMap F Q (a2.val : F) = x2 at hvdQ ⊢
      generalize algebraMap F Q (a3.val : F) = x3 at hvdQ ⊢
      generalize algebraMap F Q (v.val : F) = iv at hvdQ ⊢
      let n0Q := x0 ^ 2 - x1 ^ 2 - 2 * (x2 ^ 2 - x3 ^ 2) + 2 * x2 * x3
      let n1Q := 2 * x0 * x1 - (x2 ^ 2 - x3 ^ 2) - 4 * x2 * x3
      have h1_i : iQ ^ 2 + 1 = 0 := by linear_combination iQ_sq
      have h1_u : uQ ^ 2 - (2 + iQ) = 0 := by linear_combination uQ_sq
      have hr_eq :
          (x0 * (n0Q * iv) + x1 * (n1Q * iv)) +
            (x0 * -(n1Q * iv) + x1 * (n0Q * iv)) * iQ +
            (x3 * -(n1Q * iv) + x2 * -(n0Q * iv)) * uQ +
            (x2 * (n1Q * iv) + x3 * -(n0Q * iv)) * iQ * uQ =
          iv * (n0Q - n1Q * iQ) * ((x0 + x1 * iQ) - (x2 + x3 * iQ) * uQ) := by
        have h :
            (x0 * (n0Q * iv) + x1 * (n1Q * iv)) +
              (x0 * -(n1Q * iv) + x1 * (n0Q * iv)) * iQ +
              (x3 * -(n1Q * iv) + x2 * -(n0Q * iv)) * uQ +
              (x2 * (n1Q * iv) + x3 * -(n0Q * iv)) * iQ * uQ -
            iv * (n0Q - n1Q * iQ) * ((x0 + x1 * iQ) - (x2 + x3 * iQ) * uQ) =
            iv * (x1 * n1Q - x3 * n1Q * uQ) * (iQ ^ 2 + 1) := by ring
        rw [h1_i, mul_zero] at h
        linear_combination h
      have hmid :
          ((x0 + x1 * iQ) - (x2 + x3 * iQ) * uQ) * (x0 + x1 * iQ + x2 * uQ + x3 * iQ * uQ) =
          n0Q + n1Q * iQ := by
        have h :
            ((x0 + x1 * iQ) - (x2 + x3 * iQ) * uQ) * (x0 + x1 * iQ + x2 * uQ + x3 * iQ * uQ) - (n0Q + n1Q * iQ) =
            -((x2 + x3 * iQ) ^ 2) * (uQ ^ 2 - (2 + iQ)) +
            (x1 ^ 2 - 2 * x3 ^ 2 - 2 * x2 * x3 - x3 ^ 2 * iQ) * (iQ ^ 2 + 1) := by
          dsimp only [n0Q, n1Q]; ring
        rw [h1_u, h1_i, mul_zero, mul_zero, add_zero] at h
        linear_combination h
      have hnormQ : (n0Q - n1Q * iQ) * (n0Q + n1Q * iQ) = n0Q ^ 2 + n1Q ^ 2 := by
        have h : (n0Q - n1Q * iQ) * (n0Q + n1Q * iQ) - (n0Q ^ 2 + n1Q ^ 2) = -(n1Q ^ 2) * (iQ ^ 2 + 1) := by ring
        rw [h1_i, mul_zero] at h
        linear_combination h
      rw [hr_eq, mul_assoc, hmid, mul_assoc, hnormQ]
      exact hvdQ

#print axioms prime_p
#print axioms m31_inv_pow
#print axioms try_inv_correct
#print axioms m31_batch_inv_correct
#print axioms m31_batch_inv_in_place_correct
#print axioms qm31_try_inv_correct

end SolmathFields.Correct
