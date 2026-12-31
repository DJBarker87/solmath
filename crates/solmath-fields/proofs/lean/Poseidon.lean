import SolmathFields.Funs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result

/-! ## Machine arithmetic -/

abbrev p : ℕ := 2147483647

abbrev pU : U64 := 2147483647#u64

theorem p64_ok : m31.P64 = .ok pU := by
  unfold m31.P64 m31.P; rfl

theorem p64_val : pU.val = p := rfl

theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def, UScalarTy.U64_numBits_eq]

theorem sizeU : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq with
  | inl h => rw [h]
  | inr h => rw [h]; decide

theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by
  have h := x.hBounds; rwa [UScalarTy.U32_numBits_eq] at h

theorem cast64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_trans x.bv.isLt (by decide))

theorem cast32 {x : U64} (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

theorem castU32 {x : Usize} (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

theorem add64 {a b : U64} (h : a.val + b.val < 2 ^ 64) :
    (core.num.U64.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.U64.wrapping_add_val_eq, size64]; exact Nat.mod_eq_of_lt h

theorem mul64 {a b : U64} (h : a.val * b.val < 2 ^ 64) :
    (core.num.U64.wrapping_mul a b).val = a.val * b.val := by
  rw [core.num.U64.wrapping_mul_val_eq, size64]; exact Nat.mod_eq_of_lt h

theorem sub64 {a b : U64} (h : b.val ≤ a.val) :
    (core.num.U64.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.U64.wrapping_sub_val_eq, size64]
  have ha : a.val < 2 ^ 64 := by have h1 := a.hBounds; rwa [UScalarTy.U64_numBits_eq] at h1
  rw [show a.val + (2 ^ 64 - b.val) = (a.val - b.val) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem shl64 {a : U64} {n : U32} (hn : n.val < 64) (h : a.val * 2 ^ n.val < 2 ^ 64) :
    (U64.wrapping_shl a n).val = a.val * 2 ^ n.val := by
  simp only [U64.wrapping_shl, UScalar.wrapping_shl, UScalar.val, UScalarTy.U64_numBits_eq]
  change (a.bv <<< (n.val % 64)).toNat = a.val * 2 ^ n.val
  rw [Nat.mod_eq_of_lt hn, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt h

theorem dbl64 {a : U64} (h : 2 * a.val < 2 ^ 64) : (U64.wrapping_shl a 1#u32).val = 2 * a.val := by
  have := shl64 (a := a) (n := 1#u32) (by decide) (by change a.val * 2 ^ 1 < _; omega)
  rw [this]; change a.val * 2 ^ 1 = _; omega

theorem addU {a b : Usize} (h : a.val + b.val < 2 ^ 32) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le h sizeU)

theorem subU {a b : Usize} (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.Usize.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact a.hBounds
  rw [show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `x % P` never fails and is the remainder. -/
theorem modp (x : U64) : ∃ r : U64, (x % pU) = Result.ok r ∧ r.val = x.val % p := by
  have hspec := @UScalar.rem_spec .U64 x pU (by rw [p64_val]; decide)
  obtain ⟨r, hr, hv⟩ : ∃ r : U64, (x % pU) = Result.ok r ∧ r.val = x.val % pU.val := by
    cases h : (x % pU) with
    | ret r => rw [h] at hspec; exact ⟨r, rfl, by simpa [Aeneas.Std.WP.spec_ok] using hspec⟩
    | vis e k => rw [h] at hspec; cases e; simp at hspec
    | div => rw [h] at hspec; simp [Aeneas.Std.WP.spec_div] at hspec
  exact ⟨r, hr, by rw [hv, p64_val]⟩

/-! ## Lanes and loops -/

abbrev Lanes := Array U64 24#usize

/-- The integer in lane `k` (zero past the end). -/
def lane (s : Lanes) (k : ℕ) : ℕ := (s.val.getD k 0#u64).val

theorem len (s : Lanes) : s.val.length = 24 := by have h := s.property; simpa using h

theorem index_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; omega)) := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (a.val[i.val]'hlt)
  rw [List.getElem?_eq_getElem hlt]

theorem update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (hi : i.val < n.val) :
    ∃ a' : Array α n, Array.update a i x = .ok a' ∧ a'.val = a.val.set i.val x := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.update
  have hget : a[i]? = some (a.val[i.val]'hlt) := by
    change a.val[i.val]? = some (a.val[i.val]'hlt)
    exact List.getElem?_eq_getElem hlt
  rw [hget]
  exact ⟨_, rfl, Array.from_val _ _⟩

theorem idx (s : Lanes) (i : Usize) (h : i.val < 24) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = lane s i.val := by
  refine ⟨_, index_ok s i h, ?_⟩
  unfold lane
  rw [List.getD_eq_getElem _ _ (by rw [len]; exact h)]

theorem upd (s : Lanes) (i : Usize) (v : U64) (h : i.val < 24) :
    ∃ s' : Lanes, Array.update s i v = .ok s' ∧
      ∀ k, lane s' k = if k = i.val then v.val else lane s k := by
  obtain ⟨s', h1, h2⟩ := update_ok s i v h
  refine ⟨s', h1, fun k => ?_⟩
  unfold lane
  rw [h2]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, len]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

/-- A loop whose counter reaches its end in `n` steps. -/
theorem loop_spec {α β : Type} (body : α → Result (ControlFlow α β))
    (I : ℕ → α → Prop) (Q : β → Prop)
    (step : ∀ n x, I (n + 1) x → ∃ x', body x = .ok (.cont x') ∧ I n x')
    (last : ∀ x, I 0 x → ∃ y, body x = .ok (.done y) ∧ Q y) :
    ∀ n x, I n x → ∃ y, loop body x = .ok y ∧ Q y := by
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain ⟨y, hb, hq⟩ := last x hx
    exact ⟨y, by rw [loop.eq_1, hb, bind_ok], hq⟩
  | succ n ih =>
    intro x hx
    obtain ⟨x', hb, hx'⟩ := step n x hx
    obtain ⟨y, hl, hq⟩ := ih x' hx'
    exact ⟨y, by rw [loop.eq_1, hb, bind_ok]; exact hl, hq⟩

/-! ## Integer meaning of each kernel -/

theorem width : poseidon2.WIDTH.val = 24 := by unfold poseidon2.WIDTH; rfl

theorem sbox_ok (x : U64) (h : x.val < 2 ^ 31) :
    ∃ y, poseidon2.sbox x = .ok y ∧ y.val = x.val ^ 5 % p := by
  unfold poseidon2.sbox
  simp only [p64_ok, lift, bind_ok]
  have hsq : ∀ a b : ℕ, a < 2 ^ 31 → b < 2 ^ 31 → a * b < 2 ^ 64 := fun a b ha hb =>
    lt_trans (Nat.mul_lt_mul'' ha hb) (by decide)
  obtain ⟨x2, h2, v2⟩ := modp (core.num.U64.wrapping_mul x x)
  rw [h2, bind_ok]
  rw [mul64 (hsq _ _ h h)] at v2
  have b2 : x2.val < 2 ^ 31 := by rw [v2]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨x4, h4, v4⟩ := modp (core.num.U64.wrapping_mul x2 x2)
  rw [h4, bind_ok]
  rw [mul64 (hsq _ _ b2 b2)] at v4
  have b4 : x4.val < 2 ^ 31 := by rw [v4]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨x5, h5, v5⟩ := modp (core.num.U64.wrapping_mul x4 x)
  rw [mul64 (hsq _ _ b4 h)] at v5
  refine ⟨x5, h5, ?_⟩
  rw [v5, v4, v2]
  have : x.val ^ 5 = (x.val * x.val) * (x.val * x.val) * x.val := by ring
  rw [this, Nat.mod_mul_mod, Nat.mul_mod ((x.val * x.val) % p * (x.val * x.val % p)), ← Nat.mul_mod (x.val * x.val),
    ← Nat.mul_mod]

/-- The four-lane block, over the integers. -/
def blockN {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  let b := 4 * (k / 4)
  if k % 4 = 0 then 2 * f b + 3 * f (b + 1) + f (b + 2) + f (b + 3)
  else if k % 4 = 1 then f b + 2 * f (b + 1) + 3 * f (b + 2) + f (b + 3)
  else if k % 4 = 2 then f b + f (b + 1) + 2 * f (b + 2) + 3 * f (b + 3)
  else 3 * f b + f (b + 1) + f (b + 2) + 2 * f (b + 3)

theorem mix_blocks_ok (s : Lanes) (hB : ∀ k < 24, lane s k < 2 ^ 40) :
    ∃ t, poseidon2.mix_blocks s = .ok t ∧ ∀ k < 24, lane t k = blockN (lane s) k := by
  refine loop_spec (fun (x : Lanes × Usize) => poseidon2.mix_blocks_loop.body x.1 x.2)
    (fun n x => x.2.val + 4 * n = 24 ∧ (∀ k < x.2.val, lane x.1 k = blockN (lane s) k) ∧
      ∀ k, x.2.val ≤ k → lane x.1 k = lane s k)
    (fun t => ∀ k < 24, lane t k = blockN (lane s) k) ?_ ?_ 6 (s, 0#usize) ?_
  · rintro n ⟨u, k⟩ ⟨hn, hd, hr⟩
    dsimp only at hn hd hr ⊢
    have hc : k < poseidon2.WIDTH := by change k.val < poseidon2.WIDTH.val; rw [width]; omega
    unfold poseidon2.mix_blocks_loop.body
    simp only [hc, ↓reduceIte, lift, bind_ok]
    have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
    have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
    have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
    have e4 : (core.num.Usize.wrapping_add k 4#usize).val = k.val + 4 := addU (by change k.val + 4 < _; omega)
    obtain ⟨a, ha, va⟩ := idx u k (by omega)
    obtain ⟨b, hb, vb⟩ := idx u _ (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
    obtain ⟨c, hc', vc⟩ := idx u _ (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
    obtain ⟨d, hd', vd⟩ := idx u _ (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
    simp only [ha, hb, hc', hd', bind_ok]
    rw [hr _ (le_refl _)] at va
    rw [e1, hr _ (by omega)] at vb
    rw [e2, hr _ (by omega)] at vc
    rw [e3, hr _ (by omega)] at vd
    have Ba := hB k.val (by omega)
    have Bb := hB (k.val + 1) (by omega)
    have Bc := hB (k.val + 2) (by omega)
    have Bd := hB (k.val + 3) (by omega)
    rw [← va] at Ba; rw [← vb] at Bb; rw [← vc] at Bc; rw [← vd] at Bd
    have t1 : (core.num.U64.wrapping_add a b).val = a.val + b.val := add64 (by omega)
    have t2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) c).val = a.val + b.val + c.val := by
      rw [add64 (by rw [t1]; omega), t1]
    have t3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) c) d).val =
        a.val + b.val + c.val + d.val := by
      rw [add64 (by rw [t2]; omega), t2]
    generalize core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) c) d = t at t3 ⊢
    have out : ∀ x y : U64, x.val < 2 ^ 40 → y.val < 2 ^ 40 →
        (core.num.U64.wrapping_add (core.num.U64.wrapping_add t x) (U64.wrapping_shl y 1#u32)).val =
          t.val + x.val + 2 * y.val := by
      intro x y hx hy
      have q1 : (core.num.U64.wrapping_add t x).val = t.val + x.val := add64 (by omega)
      have q2 : (U64.wrapping_shl y 1#u32).val = 2 * y.val := dbl64 (by omega)
      rw [add64 (by rw [q1, q2]; omega), q1, q2]
    obtain ⟨u1, h1, w1⟩ := upd u k (core.num.U64.wrapping_add (core.num.U64.wrapping_add t a) (U64.wrapping_shl b 1#u32)) (by omega)
    simp only [h1, bind_ok]
    obtain ⟨u2, h2, w2⟩ := upd u1 (core.num.Usize.wrapping_add k 1#usize) (core.num.U64.wrapping_add (core.num.U64.wrapping_add t b) (U64.wrapping_shl c 1#u32)) (by rw [e1]; omega)
    simp only [h2, bind_ok]
    obtain ⟨u3, h3, w3⟩ := upd u2 (core.num.Usize.wrapping_add k 2#usize) (core.num.U64.wrapping_add (core.num.U64.wrapping_add t c) (U64.wrapping_shl d 1#u32)) (by rw [e2]; omega)
    simp only [h3, bind_ok]
    obtain ⟨u4, h4, w4⟩ := upd u3 (core.num.Usize.wrapping_add k 3#usize) (core.num.U64.wrapping_add (core.num.U64.wrapping_add t d) (U64.wrapping_shl a 1#u32)) (by rw [e3]; omega)
    simp only [h4, bind_ok]
    rw [e1, out _ _ Bb Bc] at w2
    rw [e2, out _ _ Bc Bd] at w3
    rw [e3, out _ _ Bd Ba] at w4
    rw [out _ _ Ba Bb] at w1
    refine ⟨_, rfl, by dsimp only; rw [e4]; omega, ?_, ?_⟩
    · intro j hj
      dsimp only at hj ⊢
      rw [e4] at hj
      rw [w4, w3, w2, w1]
      by_cases hlt : j < k.val
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hd j hlt
      · have hb4 : 4 * (j / 4) = k.val := by omega
        unfold blockN
        simp only [hb4, ← va, ← vb, ← vc, ← vd]
        split_ifs <;> omega
    · intro j hj
      dsimp only at hj ⊢
      rw [e4] at hj
      rw [w4, w3, w2, w1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hr j (by omega)
  · rintro ⟨u, k⟩ ⟨hn, hd, hr⟩
    dsimp only at hn hd hr ⊢
    have hc : ¬ k < poseidon2.WIDTH := by change ¬ k.val < poseidon2.WIDTH.val; rw [width]; omega
    unfold poseidon2.mix_blocks_loop.body
    simp only [hc, ↓reduceIte]
    exact ⟨u, rfl, fun j hj => hd j (by omega)⟩
  · exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩

/-- Every lane plus the sum of its column. -/
def columnsN {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  f k + (f (k % 4) + f (k % 4 + 4) + f (k % 4 + 8) + f (k % 4 + 12) + f (k % 4 + 16) + f (k % 4 + 20))

theorem mix_columns_ok (s : Lanes) (hB : ∀ k < 24, lane s k < 2 ^ 40) :
    ∃ t, poseidon2.mix_columns s = .ok t ∧ ∀ k < 24, lane t k = columnsN (lane s) k := by
  refine loop_spec (fun (x : Lanes × Usize) => poseidon2.mix_columns_loop.body x.1 x.2)
    (fun n x => x.2.val + n = 4 ∧ (∀ k < 24, k % 4 < x.2.val → lane x.1 k = columnsN (lane s) k) ∧
      ∀ k < 24, x.2.val ≤ k % 4 → lane x.1 k = lane s k)
    (fun t => ∀ k < 24, lane t k = columnsN (lane s) k) ?_ ?_ 4 (s, 0#usize) ?_
  · rintro n ⟨u, c⟩ ⟨hn, hd, hr⟩
    dsimp only at hn hd hr ⊢
    have hc : c < 4#usize := by change c.val < 4; omega
    unfold poseidon2.mix_columns_loop.body
    simp only [hc, ↓reduceIte, lift, bind_ok]
    have e1 : (core.num.Usize.wrapping_add c 1#usize).val = c.val + 1 := addU (by change c.val + 1 < _; omega)
    have e4 : (core.num.Usize.wrapping_add c 4#usize).val = c.val + 4 := addU (by change c.val + 4 < _; omega)
    have e8 : (core.num.Usize.wrapping_add c 8#usize).val = c.val + 8 := addU (by change c.val + 8 < _; omega)
    have e12 : (core.num.Usize.wrapping_add c 12#usize).val = c.val + 12 := addU (by change c.val + 12 < _; omega)
    have e16 : (core.num.Usize.wrapping_add c 16#usize).val = c.val + 16 := addU (by change c.val + 16 < _; omega)
    have e20 : (core.num.Usize.wrapping_add c 20#usize).val = c.val + 20 := addU (by change c.val + 20 < _; omega)
    generalize core.num.Usize.wrapping_add c 1#usize = c1 at e1 ⊢
    generalize core.num.Usize.wrapping_add c 4#usize = c4 at e4 ⊢
    generalize core.num.Usize.wrapping_add c 8#usize = c8 at e8 ⊢
    generalize core.num.Usize.wrapping_add c 12#usize = c12 at e12 ⊢
    generalize core.num.Usize.wrapping_add c 16#usize = c16 at e16 ⊢
    generalize core.num.Usize.wrapping_add c 20#usize = c20 at e20 ⊢
    obtain ⟨x0, h0, v0⟩ := idx u c (by omega)
    obtain ⟨x1, h1, v1⟩ := idx u c4 (by omega)
    obtain ⟨x2, h2, v2⟩ := idx u c8 (by omega)
    obtain ⟨x3, h3, v3⟩ := idx u c12 (by omega)
    obtain ⟨x4, h4, v4⟩ := idx u c16 (by omega)
    obtain ⟨x5, h5, v5⟩ := idx u c20 (by omega)
    simp only [h0, h1, h2, h3, h4, h5, bind_ok]
    rw [hr _ (by omega) (by omega)] at v0 v1 v2 v3 v4 v5
    rw [e4] at v1; rw [e8] at v2; rw [e12] at v3; rw [e16] at v4; rw [e20] at v5
    have B0 := hB c.val (by omega)
    have B1 := hB (c.val + 4) (by omega)
    have B2 := hB (c.val + 8) (by omega)
    have B3 := hB (c.val + 12) (by omega)
    have B4 := hB (c.val + 16) (by omega)
    have B5 := hB (c.val + 20) (by omega)
    rw [← v0] at B0; rw [← v1] at B1; rw [← v2] at B2; rw [← v3] at B3; rw [← v4] at B4; rw [← v5] at B5
    have t1 := add64 (a := x0) (b := x1) (by omega)
    generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
    have t2 := add64 (a := q1) (b := x2) (by omega)
    generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
    have t3 := add64 (a := q2) (b := x3) (by omega)
    generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
    have t4 := add64 (a := q3) (b := x4) (by omega)
    generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
    have t5 := add64 (a := q4) (b := x5) (by omega)
    generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
    have go : ∀ x : U64, x.val < 2 ^ 40 → (core.num.U64.wrapping_add x sum).val = x.val + sum.val :=
      fun x hx => add64 (by omega)
    obtain ⟨u0, g0, w0⟩ := upd u c (core.num.U64.wrapping_add x0 sum) (by omega)
    simp only [g0, bind_ok]
    rw [go _ B0] at w0
    obtain ⟨y1, k1, z1⟩ := idx u0 c4 (by omega)
    rw [w0, ite_eq_right (by omega), hr _ (by omega) (by omega), e4, ← v1] at z1
    obtain ⟨u1, g1, w1⟩ := upd u0 c4 (core.num.U64.wrapping_add y1 sum) (by omega)
    simp only [k1, g1, bind_ok]
    rw [go _ (by omega), z1] at w1
    obtain ⟨y2, k2, z2⟩ := idx u1 c8 (by omega)
    rw [w1, ite_eq_right (by omega), w0, ite_eq_right (by omega), hr _ (by omega) (by omega), e8, ← v2] at z2
    obtain ⟨u2, g2, w2⟩ := upd u1 c8 (core.num.U64.wrapping_add y2 sum) (by omega)
    simp only [k2, g2, bind_ok]
    rw [go _ (by omega), z2] at w2
    obtain ⟨y3, k3, z3⟩ := idx u2 c12 (by omega)
    rw [w2, ite_eq_right (by omega), w1, ite_eq_right (by omega), w0, ite_eq_right (by omega),
      hr _ (by omega) (by omega), e12, ← v3] at z3
    obtain ⟨u3, g3, w3⟩ := upd u2 c12 (core.num.U64.wrapping_add y3 sum) (by omega)
    simp only [k3, g3, bind_ok]
    rw [go _ (by omega), z3] at w3
    obtain ⟨y4, k4, z4⟩ := idx u3 c16 (by omega)
    rw [w3, ite_eq_right (by omega), w2, ite_eq_right (by omega), w1, ite_eq_right (by omega), w0,
      ite_eq_right (by omega), hr _ (by omega) (by omega), e16, ← v4] at z4
    obtain ⟨u4, g4, w4⟩ := upd u3 c16 (core.num.U64.wrapping_add y4 sum) (by omega)
    simp only [k4, g4, bind_ok]
    rw [go _ (by omega), z4] at w4
    obtain ⟨y5, k5, z5⟩ := idx u4 c20 (by omega)
    rw [w4, ite_eq_right (by omega), w3, ite_eq_right (by omega), w2, ite_eq_right (by omega), w1,
      ite_eq_right (by omega), w0, ite_eq_right (by omega), hr _ (by omega) (by omega), e20, ← v5] at z5
    obtain ⟨u5, g5, w5⟩ := upd u4 c20 (core.num.U64.wrapping_add y5 sum) (by omega)
    simp only [k5, g5, bind_ok]
    rw [go _ (by omega), z5] at w5
    refine ⟨_, rfl, by dsimp only; omega, ?_, ?_⟩
    · intro j hj hj4
      dsimp only at hj4 ⊢
      rw [w5, w4, w3, w2, w1, w0, e4, e8, e12, e16, e20]
      by_cases hlt : j % 4 < c.val
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hd j hj hlt
      · have hm : j % 4 = c.val := by omega
        have hj' : j = c.val ∨ j = c.val + 4 ∨ j = c.val + 8 ∨ j = c.val + 12 ∨ j = c.val + 16 ∨ j = c.val + 20 := by
          omega
        unfold columnsN
        rw [hm, ← v0, ← v1, ← v2, ← v3, ← v4, ← v5]
        rcases hj' with h | h | h | h | h | h <;> subst h <;>
          simp only [← v0, ← v1, ← v2, ← v3, ← v4, ← v5] <;> split_ifs <;> omega
    · intro j hj hj4
      dsimp only at hj4 ⊢
      rw [w5, w4, w3, w2, w1, w0, e4, e8, e12, e16, e20, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hr j hj (by omega)
  · rintro ⟨u, c⟩ ⟨hn, hd, hr⟩
    dsimp only at hn hd hr ⊢
    have hc : ¬ c < 4#usize := by change ¬ c.val < 4; omega
    unfold poseidon2.mix_columns_loop.body
    simp only [hc, ↓reduceIte]
    exact ⟨u, rfl, fun j hj => hd j hj (by omega)⟩
  · exact ⟨rfl, fun j _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl⟩

/-- Entry `k` of a table of 24 round constants. -/
def con (rc : Array U32 24#usize) (k : ℕ) : ℕ := (rc.val.getD k 0#u32).val

theorem con_lt (rc : Array U32 24#usize) (k : ℕ) : con rc k < 2 ^ 32 := u32_lt _

/-- A loop that rewrites each lane once, in order. -/
theorem map_loop (body : Lanes × Usize → Result (ControlFlow (Lanes × Usize) Lanes)) (s : Lanes) (g : ℕ → ℕ) (b : ℕ)
    (i0 : Usize) (h0 : i0.val = b) (hb : b ≤ 24)
    (step : ∀ (u : Lanes) (i : Usize), b ≤ i.val → i.val < 24 → lane u i.val = lane s i.val →
      ∃ (u' : Lanes) (i' : Usize), body (u, i) = .ok (.cont (u', i')) ∧ i'.val = i.val + 1 ∧
        ∀ k, lane u' k = if k = i.val then g i.val else lane u k)
    (last : ∀ (u : Lanes) (i : Usize), i.val = 24 → body (u, i) = .ok (.done u)) :
    ∃ t, loop body (s, i0) = .ok t ∧ (∀ k < b, lane t k = lane s k) ∧ ∀ k < 24, b ≤ k → lane t k = g k := by
  refine loop_spec body
    (fun n x => x.2.val + n = 24 ∧ b ≤ x.2.val ∧ (∀ k < b, lane x.1 k = lane s k) ∧
      (∀ k < x.2.val, b ≤ k → lane x.1 k = g k) ∧ ∀ k, x.2.val ≤ k → lane x.1 k = lane s k)
    (fun t => (∀ k < b, lane t k = lane s k) ∧ ∀ k < 24, b ≤ k → lane t k = g k) ?_ ?_ (24 - b) (s, i0) ?_
  · rintro n ⟨u, i⟩ ⟨hn, hbi, hlo, hd, hr⟩
    dsimp only at hn hbi hlo hd hr ⊢
    obtain ⟨u', i', he, hi', hu⟩ := step u i hbi (by omega) (hr _ (le_refl _))
    refine ⟨_, he, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
    · intro k hk; dsimp only; rw [hu, ite_eq_right (by omega)]; exact hlo k hk
    · intro k hk hbk; dsimp only at hk ⊢; rw [hu]
      by_cases h : k = i.val
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h]; exact hd k (by omega) hbk
    · intro k hk; dsimp only at hk ⊢; rw [hu, ite_eq_right (by omega)]; exact hr k (by omega)
  · rintro ⟨u, i⟩ ⟨hn, hbi, hlo, hd, hr⟩
    dsimp only at hn hbi hlo hd hr ⊢
    exact ⟨u, last u i (by omega), hlo, fun k hk hbk => hd k (by omega) hbk⟩
  · refine ⟨by dsimp only; omega, by dsimp only; omega, fun _ _ => rfl, ?_, fun _ _ => rfl⟩
    intro k hk hbk; dsimp only at hk; omega

theorem lt_width {i : Usize} (h : i.val < 24) : i < poseidon2.WIDTH := by
  change i.val < poseidon2.WIDTH.val; rw [width]; exact h

theorem not_lt_width {i : Usize} (h : i.val = 24) : ¬ i < poseidon2.WIDTH := by
  change ¬ i.val < poseidon2.WIDTH.val; rw [width]; omega

theorem next (i : Usize) (h : i.val < 24) : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
  addU (by change i.val + 1 < _; omega)

theorem full_sbox_ok (s : Lanes) (rc : Array U32 24#usize) (hB : ∀ k < 24, lane s k < 2 ^ 40) :
    ∃ t, poseidon2.full_sbox s rc = .ok t ∧
      ∀ k < 24, lane t k = ((lane s k + con rc k) % p) ^ 5 % p := by
  obtain ⟨t, h, -, ht⟩ := map_loop (fun x => poseidon2.full_sbox_loop.body rc x.1 x.2) s
    (fun k => ((lane s k + con rc k) % p) ^ 5 % p) 0 0#usize rfl (by omega)
    (by
      intro u i _ hi hu
      unfold poseidon2.full_sbox_loop.body
      simp only [lt_width hi, ↓reduceIte, p64_ok, lift, bind_ok]
      obtain ⟨x, hx, vx⟩ := idx u i hi
      have hc := index_ok rc i hi
      have vc : (rc.val[i.val]'(by have := rc.property; have h2 : (24#usize).val = 24 := rfl; omega)).val = con rc i.val := by
        unfold con; rw [List.getD_eq_getElem]
      simp only [hx, hc, bind_ok]
      have B := hB _ hi
      rw [hu] at vx
      have C := con_lt rc i.val
      generalize (rc.val[i.val]'_) = c at vc ⊢
      have a1 : (core.num.U64.wrapping_add x (UScalar.cast .U64 c)).val = lane s i.val + con rc i.val := by
        rw [add64 (by rw [cast64, vc, vx]; omega), cast64, vc, vx]
      obtain ⟨y, hy, vy⟩ := modp (core.num.U64.wrapping_add x (UScalar.cast .U64 c))
      rw [a1] at vy
      simp only [hy, bind_ok]
      have By : y.val < 2 ^ 31 := by rw [vy]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      obtain ⟨z, hz, vz⟩ := sbox_ok y By
      obtain ⟨u', h', w'⟩ := upd u i z hi
      simp only [hz, h', bind_ok]
      refine ⟨u', _, rfl, next i hi, fun k => ?_⟩
      rw [w', vz, vy])
    (by
      intro u i hi
      unfold poseidon2.full_sbox_loop.body
      simp only [not_lt_width hi, ↓reduceIte])
  · exact ⟨t, h, fun k hk => ht k hk (Nat.zero_le _)⟩

theorem reduce_lanes_ok (s : Lanes) :
    ∃ t, poseidon2.reduce_lanes s = .ok t ∧ ∀ k < 24, lane t k = lane s k % p := by
  obtain ⟨t, h, -, ht⟩ := map_loop (fun x => poseidon2.reduce_lanes_loop.body x.1 x.2) s
    (fun k => lane s k % p) 0 0#usize rfl (by omega)
    (by
      intro u i _ hi hu
      unfold poseidon2.reduce_lanes_loop.body
      simp only [lt_width hi, ↓reduceIte, p64_ok, lift, bind_ok]
      obtain ⟨x, hx, vx⟩ := idx u i hi
      obtain ⟨y, hy, vy⟩ := modp x
      obtain ⟨u', h', w'⟩ := upd u i y hi
      simp only [hx, hy, h', bind_ok]
      refine ⟨u', _, rfl, next i hi, fun k => ?_⟩
      rw [w', vy, vx, hu])
    (by
      intro u i hi
      unfold poseidon2.reduce_lanes_loop.body
      simp only [not_lt_width hi, ↓reduceIte])
  · exact ⟨t, h, fun k hk => ht k hk (Nat.zero_le _)⟩

theorem lane_sum_ok (s : Lanes) (hB : ∀ k < 24, lane s k < 2 ^ 40) :
    ∃ r, poseidon2.lane_sum s = .ok r ∧ r.val = ∑ k ∈ Finset.range 24, lane s k := by
  have bound : ∀ n ≤ 24, ∑ k ∈ Finset.range n, lane s k ≤ n * 2 ^ 40 := by
    intro n hn
    calc _ ≤ ∑ _k ∈ Finset.range n, 2 ^ 40 :=
          Finset.sum_le_sum fun k hk => (hB k (by have := Finset.mem_range.mp hk; omega)).le
      _ = _ := by simp
  refine loop_spec (fun (x : U64 × Usize) => poseidon2.lane_sum_loop.body s x.1 x.2)
    (fun n x => x.2.val + n = 24 ∧ x.1.val = ∑ k ∈ Finset.range x.2.val, lane s k)
    (fun r => r.val = ∑ k ∈ Finset.range 24, lane s k) ?_ ?_ 24 (0#u64, 0#usize) ⟨rfl, rfl⟩
  · rintro n ⟨r, i⟩ ⟨hn, hr⟩
    dsimp only at hn hr ⊢
    have hi : i.val < 24 := by omega
    unfold poseidon2.lane_sum_loop.body
    obtain ⟨x, hx, vx⟩ := idx s i hi
    simp only [lt_width hi, ↓reduceIte, lift, hx, bind_ok]
    refine ⟨_, rfl, by dsimp only; rw [next i hi]; omega, ?_⟩
    dsimp only
    have h1 := bound i.val (by omega)
    have h2 := hB _ hi
    rw [next i hi, Finset.sum_range_succ, add64 (by rw [hr, vx]; omega), hr, vx]
  · rintro ⟨r, i⟩ ⟨hn, hr⟩
    dsimp only at hn hr ⊢
    have hi : i.val = 24 := by omega
    unfold poseidon2.lane_sum_loop.body
    simp only [not_lt_width hi, ↓reduceIte]
    exact ⟨r, rfl, by rw [hr, hi]⟩

theorem partial_round_ok (s : Lanes) (rc : U32) (hB : ∀ k < 24, lane s k < p) :
    let x := ((lane s 0 + rc.val) % p) ^ 5 % p
    let f := fun k => if k = 0 then x else lane s k
    let S := ∑ k ∈ Finset.range 24, f k
    ∃ t, poseidon2.partial_round s rc = .ok t ∧
      ∀ k < 24, lane t k = if k = 0 then (S + 2 * (p - x)) % p else (S + lane s k * 2 ^ (k - 1)) % p := by
  intro x f S
  have hp : p = 2147483647 := rfl
  unfold poseidon2.partial_round
  simp only [p64_ok, lift, bind_ok]
  obtain ⟨a, ha, va⟩ := idx s 0#usize (by decide)
  have R := u32_lt rc
  have A := hB 0 (by omega)
  change a.val = lane s 0 at va
  obtain ⟨b, hb, vb⟩ := modp (core.num.U64.wrapping_add a (UScalar.cast .U64 rc))
  rw [add64 (by rw [cast64, va]; omega), cast64, va] at vb
  have Bb : b.val < 2 ^ 31 := by rw [vb]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨c, hc, vc⟩ := sbox_ok b Bb
  rw [vb] at vc
  change c.val = x at vc
  have Bx : x < p := Nat.mod_lt _ (by decide)
  obtain ⟨u, hu, wu⟩ := upd s 0#usize c (by decide)
  have wu' : ∀ k, lane u k = f k := by
    intro k; rw [wu, vc]; rfl
  have Bu : ∀ k < 24, lane u k < p := by
    intro k hk; rw [wu']; dsimp only [f]; split_ifs
    · exact Bx
    · exact hB k hk
  obtain ⟨r, hr, vr⟩ := lane_sum_ok u (fun k hk => lt_trans (Bu k hk) (by decide))
  have vr' : r.val = S := by rw [vr]; exact Finset.sum_congr rfl fun k _ => wu' k
  have BS : S ≤ 24 * 2 ^ 31 := by
    rw [← vr', vr]
    calc _ ≤ ∑ _k ∈ Finset.range 24, 2 ^ 31 :=
          Finset.sum_le_sum fun k hk => (lt_trans (Bu k (Finset.mem_range.mp hk)) (by decide)).le
      _ = _ := by simp
  obtain ⟨d, hd, vd⟩ := idx u 0#usize (by decide)
  change d.val = lane u 0 at vd
  rw [wu'] at vd
  change d.val = x at vd
  have e1 : (core.num.U64.wrapping_sub pU d).val = p - x := by
    rw [sub64 (by rw [vd, p64_val]; omega), vd, p64_val]
  have e2 : (U64.wrapping_shl (core.num.U64.wrapping_sub pU d) 1#u32).val = 2 * (p - x) := by
    rw [dbl64 (by rw [e1]; omega), e1]
  obtain ⟨e, he, ve⟩ := modp (core.num.U64.wrapping_add r
    (U64.wrapping_shl (core.num.U64.wrapping_sub pU d) 1#u32))
  rw [add64 (by rw [e2, vr']; omega), e2, vr'] at ve
  obtain ⟨w, hw, ww⟩ := upd u 0#usize e (by decide)
  simp only [ha, hb, hc, hu, hr, hd, he, hw, bind_ok]
  obtain ⟨t, h, h0, ht⟩ := map_loop (fun y => poseidon2.partial_round_loop.body pU r y.1 y.2) w
    (fun k => (S + lane s k * 2 ^ (k - 1)) % p) 1 1#usize rfl (by omega)
    (by
      intro v i h1 hi hv
      unfold poseidon2.partial_round_loop.body
      simp only [lt_width hi, ↓reduceIte, lift, bind_ok]
      obtain ⟨y, hy, vy⟩ := idx v i hi
      have vy' : y.val = lane s i.val := by
        rw [vy, hv, ww, ite_eq_right (by change i.val ≠ 0; omega), wu']; dsimp only [f]; rw [ite_eq_right (by omega)]
      have q1 : (core.num.Usize.wrapping_sub i 1#usize).val = i.val - 1 := subU (by change 1 ≤ i.val; omega)
      have q2 : (UScalar.cast .U32 (core.num.Usize.wrapping_sub i 1#usize)).val = i.val - 1 := by
        rw [castU32 (by rw [q1]; omega), q1]
      have By : lane s i.val * 2 ^ (i.val - 1) ≤ 2 ^ 31 * 2 ^ 22 :=
        Nat.mul_le_mul (lt_trans (hB _ hi) (by decide)).le (Nat.pow_le_pow_right (by decide) (by omega))
      have q3 : (U64.wrapping_shl y (UScalar.cast .U32 (core.num.Usize.wrapping_sub i 1#usize))).val =
          lane s i.val * 2 ^ (i.val - 1) := by
        rw [shl64 (by rw [q2]; omega) (by rw [q2, vy']; omega), q2, vy']
      obtain ⟨z, hz, vz⟩ := modp (core.num.U64.wrapping_add r
        (U64.wrapping_shl y (UScalar.cast .U32 (core.num.Usize.wrapping_sub i 1#usize))))
      rw [add64 (by rw [q3, vr']; omega), q3, vr'] at vz
      obtain ⟨v', h', w'⟩ := upd v i z hi
      simp only [hy, hz, h', bind_ok]
      refine ⟨v', _, rfl, next i hi, fun k => ?_⟩
      rw [w', vz])
    (by
      intro v i hi
      unfold poseidon2.partial_round_loop.body
      simp only [not_lt_width hi, ↓reduceIte])
  · refine ⟨t, h, fun k hk => ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; rw [h0 0 (by omega), ww, ite_eq_left rfl, ve]; rfl
    · rw [ite_eq_right hk0]; exact ht k hk (by omega)

/-! ## Specification

Poseidon2 (Grassi, Khovratovich and Schofnegger) at width 24 over `F = ZMod (2^31 - 1)`, written without
reference to the Rust. A state is a function on lane numbers; only lanes `0..23` matter. -/

abbrev F := ZMod p

/-- The external matrix: the four-lane block, then every lane plus its column sum. -/
def externalLayer (z : ℕ → F) : ℕ → F := columnsN (blockN z)

/-- The internal matrix `J + diag(-2, 2^0, 2^1, .., 2^22)`, where `J` is all ones. -/
def internalLayer (z : ℕ → F) (k : ℕ) : F :=
  ∑ j ∈ Finset.range 24, z j + if k = 0 then -2 * z 0 else 2 ^ (k - 1) * z k

def fullRound (rc : ℕ → F) (z : ℕ → F) : ℕ → F := externalLayer fun k => (z k + rc k) ^ 5

def partialRound (rc : F) (z : ℕ → F) : ℕ → F := internalLayer fun k => if k = 0 then (z 0 + rc) ^ 5 else z k

/-- `step (n - 1) (.. (step 1 (step 0 z)))`. -/
def rounds (step : ℕ → (ℕ → F) → ℕ → F) : ℕ → (ℕ → F) → ℕ → F
  | 0, z => z
  | n + 1, z => step n (rounds step n z)

/-- Round constants, read from the crate's tables. -/
def initialC (r k : ℕ) : F := con (poseidon2.INITIAL.val.getD r (Array.repeat 24#usize 0#u32)) k
def finalC (r k : ℕ) : F := con (poseidon2.FINAL.val.getD r (Array.repeat 24#usize 0#u32)) k
def internalC (r : ℕ) : F := (poseidon2.INTERNAL.val.getD r 0#u32).val

/-- An external layer, 4 full rounds, 22 partial rounds, 4 full rounds. -/
def permutation (z : ℕ → F) : ℕ → F :=
  rounds (fun r => fullRound (finalC r)) 4
    (rounds (fun r => partialRound (internalC r)) 22
      (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z)))

/-! ## The kernels compute the specification -/

/-- The lanes of `s` represent the field state `z`. -/
def Rep (s : Lanes) (z : ℕ → F) : Prop := ∀ k < 24, (lane s k : F) = z k

theorem cast_mod (n : ℕ) : ((n % p : ℕ) : F) = n := ZMod.natCast_mod n p

theorem external_rep {s : Lanes} {z : ℕ → F} (hB : ∀ k < 24, lane s k < p) (h : Rep s z) :
    ∃ t u, poseidon2.mix_blocks s = .ok t ∧ poseidon2.mix_columns t = .ok u ∧ Rep u (externalLayer z) ∧
      ∀ k < 24, lane u k < 2 ^ 40 := by
  have hp : p = 2147483647 := rfl
  obtain ⟨t, ht, vt⟩ := mix_blocks_ok s fun k hk => lt_trans (hB k hk) (by decide)
  have Bt : ∀ k < 24, lane t k < 7 * p := by
    intro k hk
    have h0 := hB (4 * (k / 4)) (by omega)
    have h1 := hB (4 * (k / 4) + 1) (by omega)
    have h2 := hB (4 * (k / 4) + 2) (by omega)
    have h3 := hB (4 * (k / 4) + 3) (by omega)
    rw [vt k hk]; unfold blockN; dsimp only; split_ifs <;> omega
  obtain ⟨u, hu, vu⟩ := mix_columns_ok t fun k hk => lt_trans (Bt k hk) (by decide)
  have Rt : Rep t (blockN z) := by
    intro k hk
    have h0 := h (4 * (k / 4)) (by omega)
    have h1 := h (4 * (k / 4) + 1) (by omega)
    have h2 := h (4 * (k / 4) + 2) (by omega)
    have h3 := h (4 * (k / 4) + 3) (by omega)
    rw [vt k hk]; unfold blockN; dsimp only
    rw [← h0, ← h1, ← h2, ← h3]; split_ifs <;> push_cast <;> rfl
  refine ⟨t, u, ht, hu, ?_, ?_⟩
  · intro k hk
    rw [vu k hk]; unfold externalLayer columnsN; push_cast
    rw [Rt k hk, Rt _ (by omega), Rt _ (by omega), Rt _ (by omega), Rt _ (by omega), Rt _ (by omega), Rt _ (by omega)]
  · intro k hk
    have a := Bt k hk
    have a0 := Bt (k % 4) (by omega)
    have a1 := Bt (k % 4 + 4) (by omega)
    have a2 := Bt (k % 4 + 8) (by omega)
    have a3 := Bt (k % 4 + 12) (by omega)
    have a4 := Bt (k % 4 + 16) (by omega)
    have a5 := Bt (k % 4 + 20) (by omega)
    rw [vu k hk]; unfold columnsN; omega

theorem full_round_rep {s : Lanes} {z : ℕ → F} (rc : Array U32 24#usize) (hB : ∀ k < 24, lane s k < 2 ^ 40)
    (h : Rep s z) :
    ∃ t, poseidon2.full_round s rc = .ok t ∧ Rep t (fullRound (fun k => con rc k) z) ∧
      ∀ k < 24, lane t k < 2 ^ 40 := by
  obtain ⟨a, ha, va⟩ := full_sbox_ok s rc hB
  have Ra : Rep a fun k => (z k + (con rc k : F)) ^ 5 := by
    intro k hk
    rw [va k hk, cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, h k hk]
  obtain ⟨b, c, hb, hc, Rc, Bc⟩ := external_rep (fun k hk => by rw [va k hk]; exact Nat.mod_lt _ (by decide)) Ra
  exact ⟨c, by unfold poseidon2.full_round; rw [ha, bind_ok, hb, bind_ok, hc], Rc, Bc⟩

theorem partial_round_rep {s : Lanes} {z : ℕ → F} (rc : U32) (hB : ∀ k < 24, lane s k < p) (h : Rep s z) :
    ∃ t, poseidon2.partial_round s rc = .ok t ∧ Rep t (partialRound (rc.val : F) z) ∧ ∀ k < 24, lane t k < p := by
  obtain ⟨t, ht, vt⟩ := partial_round_ok s rc hB
  have Bt : ∀ k < 24, lane t k < p := by
    intro k hk; rw [vt k hk]; split_ifs <;> exact Nat.mod_lt _ (by decide)
  refine ⟨t, ht, ?_, Bt⟩
  have hx : ((((lane s 0 + rc.val) % p) ^ 5 % p : ℕ) : F) = (z 0 + rc.val) ^ 5 := by
    rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, h 0 (by omega)]
  have hS : ((∑ k ∈ Finset.range 24, (if k = 0 then ((lane s 0 + rc.val) % p) ^ 5 % p else lane s k) : ℕ) : F) =
      ∑ k ∈ Finset.range 24, (if k = 0 then (z 0 + (rc.val : F)) ^ 5 else z k) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    split_ifs
    · exact hx
    · exact h k (Finset.mem_range.mp hk)
  intro k hk
  rw [vt k hk]
  unfold partialRound internalLayer
  beta_reduce
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0, ite_eq_left hk0, ite_eq_left rfl, cast_mod, Nat.cast_add, hS, Nat.cast_mul,
      Nat.cast_sub (Nat.mod_lt _ (by decide)).le, hx, ZMod.natCast_self]
    push_cast; ring
  · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hk0, cast_mod, Nat.cast_add, hS, Nat.cast_mul, h k hk]
    push_cast; ring

/-- A loop of rounds over a table. -/
theorem rounds_loop {α : Type} (N : Usize) (hN : N.val < 100) (tab : Array α N) (dflt : α)
    (f : Lanes → α → Result Lanes) (step : ℕ → (ℕ → F) → ℕ → F) (B : ℕ) (body : Lanes × Usize → Result (ControlFlow (Lanes × Usize) Lanes))
    (hbody : ∀ (s : Lanes) (r : Usize) (a : α) (t : Lanes), r.val < N.val → Array.index_usize tab r = .ok a → f s a = .ok t →
      body (s, r) = .ok (.cont (t, core.num.Usize.wrapping_add r 1#usize)))
    (hend : ∀ (s : Lanes) (r : Usize), r.val = N.val → body (s, r) = .ok (.done s))
    (hstep : ∀ (s : Lanes) (z : ℕ → F) (r : ℕ), r < N.val → (∀ k < 24, lane s k < B) → Rep s z →
      ∃ t, f s (tab.val.getD r dflt) = .ok t ∧ Rep t (step r z) ∧ ∀ k < 24, lane t k < B)
    (s : Lanes) (z : ℕ → F) (hB : ∀ k < 24, lane s k < B) (h : Rep s z) :
    ∃ t, loop body (s, 0#usize) = .ok t ∧ Rep t (rounds step N.val z) ∧ ∀ k < 24, lane t k < B := by
  refine loop_spec body
    (fun n x => x.2.val + n = N.val ∧ Rep x.1 (rounds step x.2.val z) ∧ ∀ k < 24, lane x.1 k < B)
    (fun t => Rep t (rounds step N.val z) ∧ ∀ k < 24, lane t k < B) ?_ ?_ N.val (s, 0#usize)
    ⟨Nat.zero_add _, h, hB⟩
  · rintro n ⟨u, r⟩ ⟨hn, hR, hb⟩
    dsimp only at hn hR hb ⊢
    have hr : r.val < N.val := by omega
    obtain ⟨t, ht, Rt, Bt⟩ := hstep u _ r.val hr hb hR
    have hi := index_ok tab r hr
    rw [List.getD_eq_getElem _ _ (by have := tab.property; omega)] at ht
    have e : (core.num.Usize.wrapping_add r 1#usize).val = r.val + 1 := addU (by change r.val + 1 < _; omega)
    refine ⟨_, hbody u r _ t hr hi ht, by dsimp only; omega, ?_, Bt⟩
    dsimp only; rw [e]; exact Rt
  · rintro ⟨u, r⟩ ⟨hn, hR, hb⟩
    dsimp only at hn hR hb ⊢
    have hr : r.val = N.val := by omega
    exact ⟨u, hend u r hr, by rw [← hr]; exact hR, hb⟩

theorem permute_lanes_rep {s : Lanes} {z : ℕ → F} (hB : ∀ k < 24, lane s k < p) (h : Rep s z) :
    ∃ t, poseidon2.permute_lanes s = .ok t ∧ Rep t (permutation z) ∧ ∀ k < 24, lane t k < p := by
  obtain ⟨a, b, ha, hb, Rb, Bb⟩ := external_rep hB h
  obtain ⟨c, hc, Rc, Bc⟩ := rounds_loop 4#usize (by decide) poseidon2.INITIAL (Array.repeat 24#usize 0#u32)
    poseidon2.full_round (fun r => fullRound (initialC r)) (2 ^ 40)
    (fun x => poseidon2.permute_lanes_loop0.body x.1 x.2)
    (by
      intro s r x t hr hx ht
      have hr' : r < 4#usize := hr
      unfold poseidon2.permute_lanes_loop0.body
      simp only [hr', ↓reduceIte, hx, ht, lift, bind_ok])
    (by
      intro s r hr
      have hr' : ¬ r < 4#usize := by change ¬ r.val < (4#usize).val; omega
      unfold poseidon2.permute_lanes_loop0.body
      simp only [hr', ↓reduceIte])
    (fun s z r _ hB h => full_round_rep (poseidon2.INITIAL.val.getD r (Array.repeat 24#usize 0#u32)) hB h) b
    (externalLayer z) Bb Rb
  obtain ⟨d, hd, vd⟩ := reduce_lanes_ok c
  have Rd : Rep d (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z)) := fun k hk => by rw [vd k hk, cast_mod]; exact Rc k hk
  obtain ⟨e, he, Re, Be⟩ := rounds_loop 22#usize (by decide) poseidon2.INTERNAL 0#u32
    poseidon2.partial_round (fun r => partialRound (internalC r)) p
    (fun x => poseidon2.permute_lanes_loop1.body x.1 x.2)
    (by
      intro s r x t hr hx ht
      have hr' : r < 22#usize := hr
      unfold poseidon2.permute_lanes_loop1.body
      simp only [hr', ↓reduceIte, hx, ht, lift, bind_ok])
    (by
      intro s r hr
      have hr' : ¬ r < 22#usize := by change ¬ r.val < (22#usize).val; omega
      unfold poseidon2.permute_lanes_loop1.body
      simp only [hr', ↓reduceIte])
    (fun s z r _ hB h => partial_round_rep (poseidon2.INTERNAL.val.getD r 0#u32) hB h) d
    (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z))
    (fun k hk => by rw [vd k hk]; exact Nat.mod_lt _ (by decide)) Rd
  obtain ⟨f, hf, Rf, Bf⟩ := rounds_loop 4#usize (by decide) poseidon2.FINAL (Array.repeat 24#usize 0#u32)
    poseidon2.full_round (fun r => fullRound (finalC r)) (2 ^ 40)
    (fun x => poseidon2.permute_lanes_loop2.body x.1 x.2)
    (by
      intro s r x t hr hx ht
      have hr' : r < 4#usize := hr
      unfold poseidon2.permute_lanes_loop2.body
      simp only [hr', ↓reduceIte, hx, ht, lift, bind_ok])
    (by
      intro s r hr
      have hr' : ¬ r < 4#usize := by change ¬ r.val < (4#usize).val; omega
      unfold poseidon2.permute_lanes_loop2.body
      simp only [hr', ↓reduceIte])
    (fun s z r _ hB h => full_round_rep (poseidon2.FINAL.val.getD r (Array.repeat 24#usize 0#u32)) hB h) e
    (rounds (fun r => partialRound (internalC r)) 22 (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z))) (fun k hk => lt_trans (Be k hk) (by decide)) Re
  obtain ⟨g, hg, vg⟩ := reduce_lanes_ok f
  refine ⟨g, ?_, fun k hk => by rw [vg k hk, cast_mod]; exact Rf k hk,
    fun k hk => by rw [vg k hk]; exact Nat.mod_lt _ (by decide)⟩
  change loop (fun x => poseidon2.permute_lanes_loop0.body x.1 x.2) (b, 0#usize) = _ at hc
  unfold poseidon2.permute_lanes poseidon2.permute_lanes_loop0 poseidon2.permute_lanes_loop1
    poseidon2.permute_lanes_loop2
  rw [ha, bind_ok, hb, bind_ok]
  erw [hc]; rw [bind_ok, hd, bind_ok]
  erw [he]; rw [bind_ok]
  erw [hf]; rw [bind_ok, hg]

/-! ## The public function -/

abbrev State := Array m31.M31 24#usize

/-- **`poseidon2::permute` is Poseidon2.** On every state whose elements are below `p` (which the `M31` type
guarantees), the Rust returns without panicking, every output is below `p`, and the output is the
specification's permutation of the input. -/
theorem permute_correct (st : State) (hB : ∀ k < 24, con st k < p) :
    ∃ out : State, poseidon2.permute st = .ok out ∧ (∀ k < 24, con out k < p) ∧
      ∀ k < 24, (con out k : F) = permutation (fun j => (con st j : F)) k := by
  unfold poseidon2.permute poseidon2.permute_loop0 poseidon2.permute_loop1
  obtain ⟨s, hs, -, vs⟩ := map_loop (fun x => poseidon2.permute_loop0.body st x.1 x.2) (Array.repeat 24#usize 0#u64)
    (fun k => con st k) 0 0#usize rfl (by omega)
    (by
      intro u i _ hi _
      unfold poseidon2.permute_loop0.body
      have hc := index_ok st i hi
      have vc : (st.val[i.val]'(by have := st.property; have h2 : (24#usize).val = 24 := rfl; omega)).val = con st i.val := by
        unfold con; rw [List.getD_eq_getElem]
      simp only [lt_width hi, ↓reduceIte, hc, lift, bind_ok]
      generalize (st.val[i.val]'_) = c at vc ⊢
      obtain ⟨u', h', w'⟩ := upd u i (UScalar.cast .U64 c) hi
      simp only [h', bind_ok]
      exact ⟨u', _, rfl, next i hi, fun k => by rw [w', cast64, vc]⟩)
    (by
      intro u i hi
      unfold poseidon2.permute_loop0.body
      simp only [not_lt_width hi, ↓reduceIte])
  have Vs : ∀ k < 24, lane s k = con st k := fun k hk => vs k hk (Nat.zero_le _)
  obtain ⟨t, ht, Rt, Bt⟩ := permute_lanes_rep (s := s) (z := fun j => (con st j : F))
    (fun k hk => by rw [Vs k hk]; exact hB k hk) (fun k hk => by rw [Vs k hk])
  obtain ⟨out, ho, vo⟩ : ∃ out : State, loop (fun (x : State × Usize) => poseidon2.permute_loop1.body t x.1 x.2) (st, 0#usize) = .ok out ∧
      ∀ k < 24, con out k = lane t k := by
    refine loop_spec _ (fun n x => x.2.val + n = 24 ∧ ∀ k < x.2.val, con x.1 k = lane t k) _ ?_ ?_ 24 (st, 0#usize)
      ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · rintro n ⟨u, i⟩ ⟨hn, hd⟩
      dsimp only at hn hd ⊢
      have hi : i.val < 24 := by omega
      unfold poseidon2.permute_loop1.body
      obtain ⟨x, hx, vx⟩ := idx t i hi
      obtain ⟨u', h', w'⟩ := update_ok u i (UScalar.cast .U32 x) hi
      simp only [lt_width hi, ↓reduceIte, hx, h', lift, bind_ok]
      refine ⟨_, rfl, by dsimp only; rw [next i hi]; omega, fun k hk => ?_⟩
      dsimp only at hk ⊢
      rw [next i hi] at hk
      have hl : u.val.length = 24 := by have h := u.property; simpa using h
      unfold con; rw [w']
      by_cases h : k = i.val
      · subst h
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hl]; exact hi), List.getElem_set_self,
          cast32 (by rw [vx]; exact lt_trans (Bt _ hi) (by decide)), vx]
      · have := hd k (by omega)
        unfold con at this
        rw [← this]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]
    · rintro ⟨u, i⟩ ⟨hn, hd⟩
      dsimp only at hn hd ⊢
      have hi : i.val = 24 := by omega
      unfold poseidon2.permute_loop1.body
      simp only [not_lt_width hi, ↓reduceIte]
      exact ⟨u, rfl, fun k hk => hd k (by omega)⟩
  refine ⟨out, ?_, fun k hk => by rw [vo k hk]; exact Bt k hk, fun k hk => by rw [vo k hk]; exact Rt k hk⟩
  dsimp only
  erw [hs]; rw [bind_ok, ht, bind_ok]; exact ho

#print axioms permute_correct

end SolmathFields.Correct
