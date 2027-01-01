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

theorem uncurry_pair {α β γ : Type} (f : α → β → γ) (a : α) (b : β) :
    Aeneas.Std.uncurry f (a, b) = f a b := rfl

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

theorem shl64_core {a : U64} {n : U32} (hn : n.val < 64) (h : a.val * 2 ^ n.val < 2 ^ 64) :
    (core.num.U64.wrapping_shl a n).val = a.val * 2 ^ n.val :=
  shl64 hn h

theorem shr64_1 (a : U64) : (U64.wrapping_shr a 1#u32).val = a.val / 2 := by
  simp only [U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, UScalarTy.U64_numBits_eq]
  change (a.bv >>> (1 % 64)).toNat = a.bv.toNat / 2
  rw [show (1 : ℕ) % 64 = 1 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]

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

/-! ## Lanes, columns and loops -/

abbrev Lanes := Array U64 24#usize
abbrev Cols := Array U64 4#usize

/-- The integer in lane `k` (zero past the end). -/
def lane (s : Lanes) (k : ℕ) : ℕ := (s.val.getD k 0#u64).val

/-- The integer in column accumulator `c` (zero past the end). -/
def colVal (col : Cols) (c : ℕ) : ℕ := (col.val.getD c 0#u64).val

theorem len (s : Lanes) : s.val.length = 24 := by have h := s.property; simp

theorem colLen (col : Cols) : col.val.length = 4 := by have h := col.property; simp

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

theorem col_idx (col : Cols) (i : Usize) (h : i.val < 4) :
    ∃ x, Array.index_usize col i = .ok x ∧ x.val = colVal col i.val := by
  refine ⟨_, index_ok col i h, ?_⟩
  unfold colVal
  rw [List.getD_eq_getElem _ _ (by rw [colLen]; exact h)]

theorem col_upd (col : Cols) (i : Usize) (v : U64) (h : i.val < 4) :
    ∃ col' : Cols, Array.update col i v = .ok col' ∧
      ∀ c, colVal col' c = if c = i.val then v.val else colVal col c := by
  obtain ⟨col', h1, h2⟩ := update_ok col i v h
  refine ⟨col', h1, fun c => ?_⟩
  unfold colVal
  rw [h2]
  by_cases hc : c = i.val
  · subst hc
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, colLen]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hc]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hc)]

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

/-! ## Specification

Poseidon2 (Grassi, Khovratovich and Schofnegger) at width 24 over `F = ZMod (2^31 - 1)`, written without
reference to the Rust. A state is a function on lane numbers; only lanes `0..23` matter. -/

theorem width : poseidon2.WIDTH.val = 24 := by unfold poseidon2.WIDTH; rfl

theorem lt_width {i : Usize} (h : i.val < 24) : i < poseidon2.WIDTH := by
  change i.val < poseidon2.WIDTH.val; rw [width]; exact h

theorem not_lt_width {i : Usize} (h : i.val = 24) : ¬ i < poseidon2.WIDTH := by
  change ¬ i.val < poseidon2.WIDTH.val; rw [width]; omega

theorem next (i : Usize) (h : i.val < 24) : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
  addU (by change i.val + 1 < _; omega)

/-- The four-lane block, over any semiring. -/
def blockN {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  let b := 4 * (k / 4)
  if k % 4 = 0 then 2 * f b + 3 * f (b + 1) + f (b + 2) + f (b + 3)
  else if k % 4 = 1 then f b + 2 * f (b + 1) + 3 * f (b + 2) + f (b + 3)
  else if k % 4 = 2 then f b + f (b + 1) + 2 * f (b + 2) + 3 * f (b + 3)
  else 3 * f b + f (b + 1) + f (b + 2) + 2 * f (b + 3)

/-- Sum of column `c` across the six 4-lane blocks. -/
def colSumN {R : Type} [Semiring R] (f : ℕ → R) (c : ℕ) : R :=
  f c + f (c + 4) + f (c + 8) + f (c + 12) + f (c + 16) + f (c + 20)

/-- Every lane plus the sum of its column. -/
def columnsN {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  f k + (f (k % 4) + f (k % 4 + 4) + f (k % 4 + 8) + f (k % 4 + 12) + f (k % 4 + 16) + f (k % 4 + 20))

/-- Entry `k` of a table of 24 round constants. -/
def con (rc : Array U32 24#usize) (k : ℕ) : ℕ := (rc.val.getD k 0#u32).val

theorem con_lt (rc : Array U32 24#usize) (k : ℕ) : con rc k < 2 ^ 32 := u32_lt _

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

/-- The lanes of `s` represent the field state `z`. -/
def Rep (s : Lanes) (z : ℕ → F) : Prop := ∀ k < 24, (lane s k : F) = z k

theorem cast_mod (n : ℕ) : ((n % p : ℕ) : F) = n := ZMod.natCast_mod n p

/-! ## Kernels: S-box, block4, column sums -/

theorem sbox_small_ok (x : U64) (h : x.val < 2 * p) :
    ∃ y, poseidon2.sbox_small x = .ok y ∧ y.val = x.val ^ 5 % p := by
  unfold poseidon2.sbox_small
  simp only [p64_ok, lift, bind_ok]
  have hsq : ∀ a b : ℕ, a < 2 * p → b < 2 * p → a * b < 2 ^ 64 := fun a b ha hb =>
    lt_trans (Nat.mul_lt_mul'' ha hb) (by decide)
  obtain ⟨x2, h2, v2⟩ := modp (core.num.U64.wrapping_mul x x)
  rw [h2, bind_ok]
  rw [mul64 (hsq _ _ h h)] at v2
  have b2 : x2.val < 2 * p := by rw [v2]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨x4, h4, v4⟩ := modp (core.num.U64.wrapping_mul x2 x2)
  rw [h4, bind_ok]
  rw [mul64 (hsq _ _ b2 b2)] at v4
  have b4 : x4.val < 2 * p := by rw [v4]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨x5, h5, v5⟩ := modp (core.num.U64.wrapping_mul x4 x)
  rw [mul64 (hsq _ _ b4 h)] at v5
  refine ⟨x5, h5, ?_⟩
  rw [v5, v4, v2]
  have : x.val ^ 5 = (x.val * x.val) * (x.val * x.val) * x.val := by ring
  rw [this, Nat.mod_mul_mod, Nat.mul_mod ((x.val * x.val) % p * (x.val * x.val % p)), ← Nat.mul_mod (x.val * x.val),
    ← Nat.mul_mod]

theorem sbox_ok (x : U64) :
    ∃ y, poseidon2.sbox x = .ok y ∧ y.val = x.val ^ 5 % p := by
  unfold poseidon2.sbox
  simp only [p64_ok, bind_ok]
  obtain ⟨r, hr, vr⟩ := modp x
  rw [hr, bind_ok]
  have br : r.val < 2 * p := by rw [vr]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y, hy, vy⟩ := sbox_small_ok r br
  refine ⟨y, hy, ?_⟩
  rw [vy, vr, ← Nat.pow_mod]

theorem block4_ok (a b c d : U64) (ha : a.val < 2 ^ 40) (hb : b.val < 2 ^ 40)
    (hc : c.val < 2 ^ 40) (hd : d.val < 2 ^ 40) :
    ∃ y0 y1 y2 y3 : U64, poseidon2.block4 a b c d = .ok (y0, y1, y2, y3) ∧
      y0.val = 2 * a.val + 3 * b.val + c.val + d.val ∧
      y1.val = a.val + 2 * b.val + 3 * c.val + d.val ∧
      y2.val = a.val + b.val + 2 * c.val + 3 * d.val ∧
      y3.val = 3 * a.val + b.val + c.val + 2 * d.val := by
  unfold poseidon2.block4
  simp only [lift, bind_ok]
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
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · rw [out a b ha hb, t3]; omega
  · rw [out b c hb hc, t3]; omega
  · rw [out c d hc hd, t3]; omega
  · rw [out d a hd ha, t3]; omega

theorem sum_cols_ok (s : Lanes) (col : Cols) (hB : ∀ k < 24, lane s k < 2 ^ 40) :
    ∃ col', poseidon2.sum_cols s col = .ok col' ∧ ∀ c < 4, colVal col' c = colSumN (lane s) c := by
  have psum : ∀ m c, m ≤ 6 → c < 4 →
      ∑ j ∈ Finset.range m, lane s (4 * j + c) ≤ m * 2 ^ 40 := by
    intro m c hm hc
    calc _ ≤ ∑ _j ∈ Finset.range m, 2 ^ 40 :=
          Finset.sum_le_sum fun j hj => (hB (4 * j + c) (by have := Finset.mem_range.mp hj; omega)).le
      _ = _ := by simp
  obtain ⟨⟨c0, c1, c2, c3⟩, hloop, v0, v1, v2, v3⟩ :
      ∃ x : U64 × U64 × U64 × U64, poseidon2.sum_cols_loop s 0#u64 0#u64 0#u64 0#u64 0#usize = .ok x ∧
        x.1.val = colSumN (lane s) 0 ∧ x.2.1.val = colSumN (lane s) 1 ∧
        x.2.2.1.val = colSumN (lane s) 2 ∧ x.2.2.2.val = colSumN (lane s) 3 := by
    unfold poseidon2.sum_cols_loop
    refine loop_spec
      (fun (x : U64 × U64 × U64 × U64 × Usize) => poseidon2.sum_cols_loop.body s x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (fun n x => x.2.2.2.2.val + 4 * n = 24 ∧
        x.1.val = ∑ j ∈ Finset.range (x.2.2.2.2.val / 4), lane s (4 * j) ∧
        x.2.1.val = ∑ j ∈ Finset.range (x.2.2.2.2.val / 4), lane s (4 * j + 1) ∧
        x.2.2.1.val = ∑ j ∈ Finset.range (x.2.2.2.2.val / 4), lane s (4 * j + 2) ∧
        x.2.2.2.1.val = ∑ j ∈ Finset.range (x.2.2.2.2.val / 4), lane s (4 * j + 3))
      (fun x => x.1.val = colSumN (lane s) 0 ∧ x.2.1.val = colSumN (lane s) 1 ∧
        x.2.2.1.val = colSumN (lane s) 2 ∧ x.2.2.2.val = colSumN (lane s) 3)
      ?_ ?_ 6 (0#u64, 0#u64, 0#u64, 0#u64, 0#usize) ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rintro n ⟨a0, a1, a2, a3, k⟩ ⟨hn, h0, h1, h2, h3⟩
      dsimp only at hn h0 h1 h2 h3 ⊢
      have hk : k.val < 24 := by omega
      have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
      have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
      have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
      have e4 : (core.num.Usize.wrapping_add k 4#usize).val = k.val + 4 := addU (by change k.val + 4 < _; omega)
      obtain ⟨x0, hx0, vx0⟩ := idx s k hk
      obtain ⟨x1, hx1, vx1⟩ := idx s _ (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨x2, hx2, vx2⟩ := idx s _ (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨x3, hx3, vx3⟩ := idx s _ (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      unfold poseidon2.sum_cols_loop.body
      simp only [lt_width hk, ↓reduceIte, hx0, hx1, hx2, hx3, lift, bind_ok]
      have hd : (k.val + 4) / 4 = k.val / 4 + 1 := by omega
      have h4k : 4 * (k.val / 4) = k.val := by omega
      have B0 := hB k.val hk; have B1 := hB (k.val + 1) (by omega)
      have B2 := hB (k.val + 2) (by omega); have B3 := hB (k.val + 3) (by omega)
      have S0 : a0.val ≤ 6 * 2 ^ 40 := by
        rw [h0]; exact le_trans (by simpa using psum (k.val / 4) 0 (by omega) (by omega)) (by omega)
      have S1 : a1.val ≤ 6 * 2 ^ 40 := by
        rw [h1]; exact le_trans (psum (k.val / 4) 1 (by omega) (by omega)) (by omega)
      have S2 : a2.val ≤ 6 * 2 ^ 40 := by
        rw [h2]; exact le_trans (psum (k.val / 4) 2 (by omega) (by omega)) (by omega)
      have S3 : a3.val ≤ 6 * 2 ^ 40 := by
        rw [h3]; exact le_trans (psum (k.val / 4) 3 (by omega) (by omega)) (by omega)
      refine ⟨_, rfl, by dsimp only; rw [e4]; omega, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [e4, hd, Finset.sum_range_succ, add64 (by rw [vx0]; omega), h0, vx0, h4k]
      · dsimp only; rw [e4, hd, Finset.sum_range_succ, add64 (by rw [vx1, e1]; omega), h1, vx1, e1, h4k]
      · dsimp only; rw [e4, hd, Finset.sum_range_succ, add64 (by rw [vx2, e2]; omega), h2, vx2, e2, h4k]
      · dsimp only; rw [e4, hd, Finset.sum_range_succ, add64 (by rw [vx3, e3]; omega), h3, vx3, e3, h4k]
    · rintro ⟨a0, a1, a2, a3, k⟩ ⟨hn, h0, h1, h2, h3⟩
      dsimp only at hn h0 h1 h2 h3 ⊢
      have hk : k.val = 24 := by omega
      unfold poseidon2.sum_cols_loop.body
      simp only [not_lt_width hk, ↓reduceIte]
      have hdiv : k.val / 4 = 6 := by omega
      rw [hdiv] at h0 h1 h2 h3
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · unfold colSumN; rw [h0]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      · unfold colSumN; rw [h1]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      · unfold colSumN; rw [h2]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      · unfold colSumN; rw [h3]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  unfold poseidon2.sum_cols
  obtain ⟨u1, hu1, wu1⟩ := col_upd col 0#usize c0 (by decide)
  obtain ⟨u2, hu2, wu2⟩ := col_upd u1 1#usize c1 (by decide)
  obtain ⟨u3, hu3, wu3⟩ := col_upd u2 2#usize c2 (by decide)
  obtain ⟨u4, hu4, wu4⟩ := col_upd u3 3#usize c3 (by decide)
  simp only [hloop, bind_ok, uncurry_pair, hu1, hu2, hu3, hu4]
  refine ⟨u4, rfl, fun c hc => ?_⟩
  interval_cases c
  · rw [wu4, wu3, wu2, wu1]; simpa using v0
  · rw [wu4, wu3, wu2]; simpa using v1
  · rw [wu4, wu3]; simpa using v2
  · rw [wu4]; simpa using v3

/-! ## Carried-column representation for full rounds -/

/-- `(s, col)` holds `blockN`-mixed lanes (< `7 * p`) and their exact column sums, representing `z`. -/
def CarryRep (s : Lanes) (col : Cols) (z : ℕ → F) : Prop :=
  (∀ k < 24, lane s k < 7 * p) ∧
  (∀ c < 4, colVal col c = colSumN (lane s) c) ∧
  (∀ k < 24, ((lane s k + colVal col (k % 4) : ℕ) : F) = z k)

theorem carry_col_lt {s : Lanes} {col : Cols} {z : ℕ → F} (h : CarryRep s col z) (c : ℕ) (hc : c < 4) :
    colVal col c < 42 * p := by
  rw [h.2.1 c hc]; unfold colSumN
  have h0 := h.1 c (by omega); have h1 := h.1 (c + 4) (by omega)
  have h2 := h.1 (c + 8) (by omega); have h3 := h.1 (c + 12) (by omega)
  have h4 := h.1 (c + 16) (by omega); have h5 := h.1 (c + 20) (by omega)
  omega

/-- From `blockN` lanes with each input `< p`, `sum_cols` yields `CarryRep` for `externalLayer`. -/
theorem carry_of_blockN (s : Lanes) (col : Cols) (f : ℕ → ℕ) (w : ℕ → F)
    (hf : ∀ k < 24, f k < p) (hfw : ∀ k < 24, (f k : F) = w k)
    (hs : ∀ k < 24, lane s k = blockN f k) :
    ∃ col', poseidon2.sum_cols s col = .ok col' ∧ CarryRep s col' (externalLayer w) := by
  have Bs : ∀ k < 24, lane s k < 7 * p := by
    intro k hk; rw [hs k hk]; unfold blockN; dsimp only
    have h0 := hf (4 * (k / 4)) (by omega); have h1 := hf (4 * (k / 4) + 1) (by omega)
    have h2 := hf (4 * (k / 4) + 2) (by omega); have h3 := hf (4 * (k / 4) + 3) (by omega)
    split_ifs <;> omega
  obtain ⟨col', hcol, vcol⟩ := sum_cols_ok s col (fun k hk => lt_trans (Bs k hk) (by decide))
  have Rs : ∀ k < 24, (lane s k : F) = blockN w k := by
    intro k hk; rw [hs k hk]; unfold blockN; dsimp only
    have h0 := hfw (4 * (k / 4)) (by omega); have h1 := hfw (4 * (k / 4) + 1) (by omega)
    have h2 := hfw (4 * (k / 4) + 2) (by omega); have h3 := hfw (4 * (k / 4) + 3) (by omega)
    split_ifs <;> push_cast <;> rw [h0, h1, h2, h3]
  refine ⟨col', hcol, Bs, vcol, fun k hk => ?_⟩
  rw [vcol (k % 4) (by omega)]
  unfold colSumN externalLayer columnsN
  push_cast
  rw [Rs k hk, Rs (k % 4) (by omega), Rs (k % 4 + 4) (by omega), Rs (k % 4 + 8) (by omega),
    Rs (k % 4 + 12) (by omega), Rs (k % 4 + 16) (by omega), Rs (k % 4 + 20) (by omega)]

abbrev State := Array m31.M31 24#usize

private theorem con_idx (rc : Array U32 24#usize) (i : Usize) (h : i.val < 24) :
    ∃ x : U32, Array.index_usize rc i = .ok x ∧ x.val = con rc i.val := by
  have hlen : rc.val.length = 24 := by have := rc.property; simp
  refine ⟨_, index_ok rc i h, ?_⟩
  unfold con
  rw [List.getD_eq_getElem _ _ (by omega)]

theorem init_external_rep (st : State) (s : Lanes) (col : Cols) (hB : ∀ k < 24, con st k < p) :
    ∃ s1 col1, poseidon2.init_external st s col = .ok (s1, col1) ∧
      CarryRep s1 col1 (externalLayer fun j => (con st j : F)) := by
  obtain ⟨s1, hs1, vs1⟩ :
      ∃ s1, poseidon2.init_external_loop st s 0#usize = .ok s1 ∧
        ∀ k < 24, lane s1 k = blockN (con st) k := by
    unfold poseidon2.init_external_loop
    refine loop_spec (fun (x : Lanes × Usize) => poseidon2.init_external_loop.body st x.1 x.2)
      (fun n x => x.2.val + 4 * n = 24 ∧ ∀ k < x.2.val, lane x.1 k = blockN (con st) k)
      (fun t => ∀ k < 24, lane t k = blockN (con st) k)
      ?_ ?_ 6 (s, 0#usize) ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · rintro n ⟨u, k⟩ ⟨hn, hd⟩
      dsimp only at hn hd ⊢
      have hk : k.val < 24 := by omega
      have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
      have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
      have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
      have e4 : (core.num.Usize.wrapping_add k 4#usize).val = k.val + 4 := addU (by change k.val + 4 < _; omega)
      obtain ⟨m0, i0, v0⟩ := con_idx st k hk
      obtain ⟨m1, i1, v1⟩ := con_idx st _ (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨m2, i2, v2⟩ := con_idx st _ (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨m3, i3, v3⟩ := con_idx st _ (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      rw [e1] at v1; rw [e2] at v2; rw [e3] at v3
      unfold poseidon2.init_external_loop.body
      simp only [lt_width hk, ↓reduceIte, i0, i1, i2, i3, lift, bind_ok]
      have B0 : (UScalar.cast .U64 m0).val < 2 ^ 40 := by rw [cast64, v0]; exact lt_trans (hB _ hk) (by decide)
      have B1 : (UScalar.cast .U64 m1).val < 2 ^ 40 := by rw [cast64, v1]; exact lt_trans (hB _ (by omega)) (by decide)
      have B2 : (UScalar.cast .U64 m2).val < 2 ^ 40 := by rw [cast64, v2]; exact lt_trans (hB _ (by omega)) (by decide)
      have B3 : (UScalar.cast .U64 m3).val < 2 ^ 40 := by rw [cast64, v3]; exact lt_trans (hB _ (by omega)) (by decide)
      obtain ⟨y0, y1, y2, y3, hb4, wy0, wy1, wy2, wy3⟩ := block4_ok _ _ _ _ B0 B1 B2 B3
      simp only [cast64, v0, v1, v2, v3] at wy0 wy1 wy2 wy3
      obtain ⟨u1, hu1, wu1⟩ := upd u k y0 hk
      obtain ⟨u2, hu2, wu2⟩ := upd u1 _ y1 (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨u3, hu3, wu3⟩ := upd u2 _ y2 (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨u4, hu4, wu4⟩ := upd u3 _ y3 (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      simp only [hb4, bind_ok, uncurry_pair, hu1, hu2, hu3, hu4]
      refine ⟨_, rfl, by rw [e4]; omega, fun j hj => ?_⟩
      dsimp only at hj ⊢; rw [e4] at hj
      rw [wu4, wu3, wu2, wu1, e1, e2, e3]
      by_cases hlt : j < k.val
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hd j hlt
      · have hb : 4 * (j / 4) = k.val := by omega
        unfold blockN; simp only [hb]; split_ifs <;> omega
    · rintro ⟨u, k⟩ ⟨hn, hd⟩
      dsimp only at hn hd ⊢
      have hk : k.val = 24 := by omega
      unfold poseidon2.init_external_loop.body
      simp only [not_lt_width hk, ↓reduceIte]
      exact ⟨u, rfl, fun j hj => hd j (by omega)⟩
  obtain ⟨col1, hcol, hC⟩ := carry_of_blockN s1 col (con st) (fun j => (con st j : F)) hB (fun _ _ => rfl) vs1
  refine ⟨s1, col1, ?_, hC⟩
  unfold poseidon2.init_external
  simp only [hs1, hcol, bind_ok]

theorem full_round_carry_rep {s : Lanes} {col : Cols} {z : ℕ → F} (rc : Array U32 24#usize)
    (h : CarryRep s col z) :
    ∃ s1 col1, poseidon2.full_round_carry s col rc = .ok (s1, col1) ∧
      CarryRep s1 col1 (fullRound (fun k => con rc k) z) := by
  have hp : p = 2147483647 := rfl
  obtain ⟨p0, ep0, vp0⟩ := col_idx col 0#usize (by decide)
  obtain ⟨p1, ep1, vp1⟩ := col_idx col 1#usize (by decide)
  obtain ⟨p2, ep2, vp2⟩ := col_idx col 2#usize (by decide)
  obtain ⟨p3, ep3, vp3⟩ := col_idx col 3#usize (by decide)
  change p0.val = colVal col 0 at vp0; change p1.val = colVal col 1 at vp1
  change p2.val = colVal col 2 at vp2; change p3.val = colVal col 3 at vp3
  let f : ℕ → ℕ := fun k => (lane s k + colVal col (k % 4) + con rc k) ^ 5 % p
  have hf_lt : ∀ k < 24, f k < p := fun k _ => Nat.mod_lt _ (by decide)
  have hf_eq : ∀ k < 24, (f k : F) = (z k + con rc k) ^ 5 := by
    intro k hk; unfold f
    rw [cast_mod, Nat.cast_pow, Nat.cast_add, h.2.2 k hk]
  have sstep : ∀ (x pc : U64) (c : U32) (k : ℕ), k < 24 →
      x.val = lane s k → pc.val = colVal col (k % 4) → c.val = con rc k →
      ∃ y, poseidon2.sbox (core.num.U64.wrapping_add (core.num.U64.wrapping_add x pc) (UScalar.cast .U64 c)) = .ok y ∧
        y.val = f k ∧ y.val < 2 ^ 40 := by
    intro x pc c k hk vx vpc vc
    have Bx := h.1 k hk
    have Bpc := carry_col_lt h (k % 4) (by omega)
    have Bc := con_lt rc k
    have a1 : (core.num.U64.wrapping_add x pc).val = lane s k + colVal col (k % 4) := by
      rw [add64 (by omega), vx, vpc]
    have a2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add x pc) (UScalar.cast .U64 c)).val =
        lane s k + colVal col (k % 4) + con rc k := by
      rw [add64 (by rw [a1, cast64, vc]; omega), a1, cast64, vc]
    obtain ⟨y, hy, vy⟩ := sbox_ok (core.num.U64.wrapping_add (core.num.U64.wrapping_add x pc) (UScalar.cast .U64 c))
    rw [a2] at vy
    exact ⟨y, hy, vy, by rw [vy]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  obtain ⟨s1, hs1, vs1⟩ :
      ∃ s1, poseidon2.full_round_carry_loop s rc p0 p1 p2 p3 0#usize = .ok s1 ∧
        ∀ k < 24, lane s1 k = blockN f k := by
    unfold poseidon2.full_round_carry_loop
    refine loop_spec (fun (x : Lanes × Usize) => poseidon2.full_round_carry_loop.body rc p0 p1 p2 p3 x.1 x.2)
      (fun n x => x.2.val + 4 * n = 24 ∧ (∀ k < x.2.val, lane x.1 k = blockN f k) ∧
        ∀ k, x.2.val ≤ k → lane x.1 k = lane s k)
      (fun t => ∀ k < 24, lane t k = blockN f k)
      ?_ ?_ 6 (s, 0#usize) ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _), fun _ _ => rfl⟩
    · rintro n ⟨u, k⟩ ⟨hn, hd, hr⟩
      dsimp only at hn hd hr ⊢
      have hk : k.val < 24 := by omega
      have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
      have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
      have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
      have e4 : (core.num.Usize.wrapping_add k 4#usize).val = k.val + 4 := addU (by change k.val + 4 < _; omega)
      obtain ⟨x0, hx0, vx0⟩ := idx u k hk
      obtain ⟨x1, hx1, vx1⟩ := idx u _ (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨x2, hx2, vx2⟩ := idx u _ (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨x3, hx3, vx3⟩ := idx u _ (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      rw [hr _ (le_refl _)] at vx0
      rw [e1, hr _ (by omega)] at vx1
      rw [e2, hr _ (by omega)] at vx2
      rw [e3, hr _ (by omega)] at vx3
      obtain ⟨c0, r0, vr0⟩ := con_idx rc k hk
      obtain ⟨c1, r1, vr1⟩ := con_idx rc _ (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨c2, r2, vr2⟩ := con_idx rc _ (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨c3, r3, vr3⟩ := con_idx rc _ (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      rw [e1] at vr1; rw [e2] at vr2; rw [e3] at vr3
      unfold poseidon2.full_round_carry_loop.body
      simp only [lt_width hk, ↓reduceIte, hx0, hx1, hx2, hx3, r0, r1, r2, r3, lift, bind_ok]
      obtain ⟨a, ha, va, Ba⟩ := sstep x0 p0 c0 k.val hk vx0 (by rw [vp0]; congr 1; omega) vr0
      obtain ⟨b, hb, vb, Bb⟩ := sstep x1 p1 c1 (k.val + 1) (by omega) vx1 (by rw [vp1]; congr 1; omega) vr1
      obtain ⟨c, hc, vc, Bc⟩ := sstep x2 p2 c2 (k.val + 2) (by omega) vx2 (by rw [vp2]; congr 1; omega) vr2
      obtain ⟨d, hd', vd, Bd⟩ := sstep x3 p3 c3 (k.val + 3) (by omega) vx3 (by rw [vp3]; congr 1; omega) vr3
      obtain ⟨y0, y1, y2, y3, hb4, wy0, wy1, wy2, wy3⟩ := block4_ok a b c d Ba Bb Bc Bd
      rw [va, vb, vc, vd] at wy0 wy1 wy2 wy3
      obtain ⟨u1, hu1, wu1⟩ := upd u k y0 hk
      obtain ⟨u2, hu2, wu2⟩ := upd u1 _ y1 (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨u3, hu3, wu3⟩ := upd u2 _ y2 (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨u4, hu4, wu4⟩ := upd u3 _ y3 (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      simp only [ha, hb, hc, hd', hb4, bind_ok, uncurry_pair, hu1, hu2, hu3, hu4]
      refine ⟨_, rfl, by rw [e4]; omega, ?_, ?_⟩
      · intro j hj; dsimp only at hj ⊢; rw [e4] at hj
        rw [wu4, wu3, wu2, wu1, e1, e2, e3]
        by_cases hlt : j < k.val
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hd j hlt
        · have hb' : 4 * (j / 4) = k.val := by omega
          unfold blockN; simp only [hb']; split_ifs <;> omega
      · intro j hj; dsimp only at hj ⊢; rw [e4] at hj
        rw [wu4, wu3, wu2, wu1, e1, e2, e3,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hr j (by omega)
    · rintro ⟨u, k⟩ ⟨hn, hd, _⟩
      dsimp only at hn hd ⊢
      have hk : k.val = 24 := by omega
      unfold poseidon2.full_round_carry_loop.body
      simp only [not_lt_width hk, ↓reduceIte]
      exact ⟨u, rfl, fun j hj => hd j (by omega)⟩
  obtain ⟨col1, hcol, hC⟩ := carry_of_blockN s1 col f (fun k => (z k + con rc k) ^ 5) hf_lt hf_eq vs1
  refine ⟨s1, col1, ?_, hC⟩
  unfold poseidon2.full_round_carry
  simp only [ep0, ep1, ep2, ep3, hs1, hcol, bind_ok]

theorem full_round_canon_rep {s : Lanes} {col : Cols} {z : ℕ → F} (rc : Array U32 24#usize)
    (hB : ∀ k < 24, lane s k < p) (hrc : ∀ k < 24, con rc k < p) (h : Rep s z) :
    ∃ s1 col1, poseidon2.full_round_canon s col rc = .ok (s1, col1) ∧
      CarryRep s1 col1 (fullRound (fun k => con rc k) z) := by
  have hp : p = 2147483647 := rfl
  let f : ℕ → ℕ := fun k => (lane s k + con rc k) ^ 5 % p
  have hf_lt : ∀ k < 24, f k < p := fun k _ => Nat.mod_lt _ (by decide)
  have hf_eq : ∀ k < 24, (f k : F) = (z k + con rc k) ^ 5 := by
    intro k hk; unfold f
    rw [cast_mod, Nat.cast_pow, Nat.cast_add, h k hk]
  have sstep : ∀ (x : U64) (c : U32) (k : ℕ), k < 24 →
      x.val = lane s k → c.val = con rc k →
      ∃ y, poseidon2.sbox_small (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) = .ok y ∧
        y.val = f k ∧ y.val < 2 ^ 40 := by
    intro x c k hk vx vc
    have Bx := hB k hk; have Bc := hrc k hk
    have a1 : (core.num.U64.wrapping_add x (UScalar.cast .U64 c)).val = lane s k + con rc k := by
      rw [add64 (by rw [cast64, vx, vc]; omega), cast64, vx, vc]
    obtain ⟨y, hy, vy⟩ := sbox_small_ok (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) (by rw [a1]; omega)
    rw [a1] at vy
    exact ⟨y, hy, vy, by rw [vy]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  obtain ⟨s1, hs1, vs1⟩ :
      ∃ s1, poseidon2.full_round_canon_loop s rc 0#usize = .ok s1 ∧
        ∀ k < 24, lane s1 k = blockN f k := by
    unfold poseidon2.full_round_canon_loop
    refine loop_spec (fun (x : Lanes × Usize) => poseidon2.full_round_canon_loop.body rc x.1 x.2)
      (fun n x => x.2.val + 4 * n = 24 ∧ (∀ k < x.2.val, lane x.1 k = blockN f k) ∧
        ∀ k, x.2.val ≤ k → lane x.1 k = lane s k)
      (fun t => ∀ k < 24, lane t k = blockN f k)
      ?_ ?_ 6 (s, 0#usize) ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _), fun _ _ => rfl⟩
    · rintro n ⟨u, k⟩ ⟨hn, hd, hr⟩
      dsimp only at hn hd hr ⊢
      have hk : k.val < 24 := by omega
      have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
      have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
      have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
      have e4 : (core.num.Usize.wrapping_add k 4#usize).val = k.val + 4 := addU (by change k.val + 4 < _; omega)
      obtain ⟨x0, hx0, vx0⟩ := idx u k hk
      obtain ⟨x1, hx1, vx1⟩ := idx u _ (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨x2, hx2, vx2⟩ := idx u _ (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨x3, hx3, vx3⟩ := idx u _ (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      rw [hr _ (le_refl _)] at vx0
      rw [e1, hr _ (by omega)] at vx1
      rw [e2, hr _ (by omega)] at vx2
      rw [e3, hr _ (by omega)] at vx3
      obtain ⟨c0, r0, vr0⟩ := con_idx rc k hk
      obtain ⟨c1, r1, vr1⟩ := con_idx rc _ (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨c2, r2, vr2⟩ := con_idx rc _ (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨c3, r3, vr3⟩ := con_idx rc _ (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      rw [e1] at vr1; rw [e2] at vr2; rw [e3] at vr3
      unfold poseidon2.full_round_canon_loop.body
      simp only [lt_width hk, ↓reduceIte, hx0, hx1, hx2, hx3, r0, r1, r2, r3, lift, bind_ok]
      obtain ⟨a, ha, va, Ba⟩ := sstep x0 c0 k.val hk vx0 vr0
      obtain ⟨b, hb, vb, Bb⟩ := sstep x1 c1 (k.val + 1) (by omega) vx1 vr1
      obtain ⟨c, hc, vc, Bc⟩ := sstep x2 c2 (k.val + 2) (by omega) vx2 vr2
      obtain ⟨d, hd', vd, Bd⟩ := sstep x3 c3 (k.val + 3) (by omega) vx3 vr3
      obtain ⟨y0, y1, y2, y3, hb4, wy0, wy1, wy2, wy3⟩ := block4_ok a b c d Ba Bb Bc Bd
      rw [va, vb, vc, vd] at wy0 wy1 wy2 wy3
      obtain ⟨u1, hu1, wu1⟩ := upd u k y0 hk
      obtain ⟨u2, hu2, wu2⟩ := upd u1 _ y1 (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨u3, hu3, wu3⟩ := upd u2 _ y2 (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨u4, hu4, wu4⟩ := upd u3 _ y3 (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      simp only [ha, hb, hc, hd', hb4, bind_ok, uncurry_pair, hu1, hu2, hu3, hu4]
      refine ⟨_, rfl, by rw [e4]; omega, ?_, ?_⟩
      · intro j hj; dsimp only at hj ⊢; rw [e4] at hj
        rw [wu4, wu3, wu2, wu1, e1, e2, e3]
        by_cases hlt : j < k.val
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hd j hlt
        · have hb' : 4 * (j / 4) = k.val := by omega
          unfold blockN; simp only [hb']; split_ifs <;> omega
      · intro j hj; dsimp only at hj ⊢; rw [e4] at hj
        rw [wu4, wu3, wu2, wu1, e1, e2, e3,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hr j (by omega)
    · rintro ⟨u, k⟩ ⟨hn, hd, _⟩
      dsimp only at hn hd ⊢
      have hk : k.val = 24 := by omega
      unfold poseidon2.full_round_canon_loop.body
      simp only [not_lt_width hk, ↓reduceIte]
      exact ⟨u, rfl, fun j hj => hd j (by omega)⟩
  obtain ⟨col1, hcol, hC⟩ := carry_of_blockN s1 col f (fun k => (z k + con rc k) ^ 5) hf_lt hf_eq vs1
  refine ⟨s1, col1, ?_, hC⟩
  unfold poseidon2.full_round_canon
  simp only [hs1, hcol, bind_ok]

theorem add_col_store_rep {s : Lanes} {col : Cols} {z : ℕ → F} (st : State) (h : CarryRep s col z) :
    ∃ out : State, poseidon2.add_col_store s col st = .ok out ∧
      (∀ k < 24, con out k < p) ∧ ∀ k < 24, (con out k : F) = z k := by
  have hp : p = 2147483647 := rfl
  obtain ⟨c0, ec0, vc0⟩ := col_idx col 0#usize (by decide)
  obtain ⟨c1, ec1, vc1⟩ := col_idx col 1#usize (by decide)
  obtain ⟨c2, ec2, vc2⟩ := col_idx col 2#usize (by decide)
  obtain ⟨c3, ec3, vc3⟩ := col_idx col 3#usize (by decide)
  change c0.val = colVal col 0 at vc0; change c1.val = colVal col 1 at vc1
  change c2.val = colVal col 2 at vc2; change c3.val = colVal col 3 at vc3
  have step1 : ∀ (k : ℕ) (x cc : U64), k < 24 → x.val = lane s k → cc.val = colVal col (k % 4) →
      ∃ r : U64, ((core.num.U64.wrapping_add x cc) % pU : Result U64) = .ok r ∧
        (UScalar.cast .U32 r).val < p ∧ ((UScalar.cast .U32 r).val : F) = z k := by
    intro k x cc hk vx vcc
    have Bx := h.1 k hk
    have Bcc := carry_col_lt h (k % 4) (by omega)
    have ha : (core.num.U64.wrapping_add x cc).val = lane s k + colVal col (k % 4) := by
      rw [add64 (by omega), vx, vcc]
    obtain ⟨r, hr, vr⟩ := modp (core.num.U64.wrapping_add x cc)
    rw [ha] at vr
    have Br : r.val < p := by rw [vr]; exact Nat.mod_lt _ (by decide)
    refine ⟨r, hr, ?_, ?_⟩
    · rw [cast32 (lt_trans Br (by decide))]; exact Br
    · rw [cast32 (lt_trans Br (by decide)), vr, cast_mod, h.2.2 k hk]
  obtain ⟨out, ho, vo⟩ :
      ∃ out : State, poseidon2.add_col_store_loop s st c0 c1 c2 c3 0#usize = .ok out ∧
        ∀ k < 24, con out k < p ∧ (con out k : F) = z k := by
    unfold poseidon2.add_col_store_loop
    refine loop_spec (fun (x : State × Usize) => poseidon2.add_col_store_loop.body s c0 c1 c2 c3 x.1 x.2)
      (fun n x => x.2.val + 4 * n = 24 ∧ ∀ k < x.2.val, con x.1 k < p ∧ (con x.1 k : F) = z k)
      (fun out => ∀ k < 24, con out k < p ∧ (con out k : F) = z k)
      ?_ ?_ 6 (st, 0#usize) ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · rintro n ⟨u, k⟩ ⟨hn, hd⟩
      dsimp only at hn hd ⊢
      have hk : k.val < 24 := by omega
      have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
      have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
      have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
      have e4 : (core.num.Usize.wrapping_add k 4#usize).val = k.val + 4 := addU (by change k.val + 4 < _; omega)
      obtain ⟨x0, hx0, vx0⟩ := idx s k hk
      obtain ⟨x1, hx1, vx1⟩ := idx s _ (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨x2, hx2, vx2⟩ := idx s _ (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨x3, hx3, vx3⟩ := idx s _ (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      rw [e1] at vx1; rw [e2] at vx2; rw [e3] at vx3
      obtain ⟨r0, hr0, B0, V0⟩ := step1 k.val x0 c0 hk vx0 (by rw [vc0]; congr 1; omega)
      obtain ⟨r1, hr1, B1, V1⟩ := step1 (k.val + 1) x1 c1 (by omega) vx1 (by rw [vc1]; congr 1; omega)
      obtain ⟨r2, hr2, B2, V2⟩ := step1 (k.val + 2) x2 c2 (by omega) vx2 (by rw [vc2]; congr 1; omega)
      obtain ⟨r3, hr3, B3, V3⟩ := step1 (k.val + 3) x3 c3 (by omega) vx3 (by rw [vc3]; congr 1; omega)
      obtain ⟨u1, hu1, wu1⟩ := update_ok u k (UScalar.cast .U32 r0) hk
      obtain ⟨u2, hu2, wu2⟩ := update_ok u1 _ (UScalar.cast .U32 r1) (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨u3, hu3, wu3⟩ := update_ok u2 _ (UScalar.cast .U32 r2) (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨u4, hu4, wu4⟩ := update_ok u3 _ (UScalar.cast .U32 r3) (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      unfold poseidon2.add_col_store_loop.body
      simp only [lt_width hk, ↓reduceIte, p64_ok, hx0, hx1, hx2, hx3, hr0, hr1, hr2, hr3,
        hu1, hu2, hu3, hu4, lift, bind_ok]
      have set_con : ∀ (a a' : State) (i : Usize) (v : U32), i.val < 24 → a'.val = a.val.set i.val v →
          ∀ j, con a' j = if j = i.val then v.val else con a j := by
        intro a a' i v hi heq j
        have ha : a.val.length = 24 := by have := a.property; simp
        unfold con; rw [heq]
        by_cases hj : j = i.val
        · subst hj
          rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, ha]; exact hi),
            List.getElem_set_self]
        · rw [ite_eq_right hj]; simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
      have sc1 := set_con u u1 k _ hk wu1
      have sc2 := set_con u1 u2 _ _ (by rw [e1]; omega) wu2
      have sc3 := set_con u2 u3 _ _ (by rw [e2]; omega) wu3
      have sc4 := set_con u3 u4 _ _ (by rw [e3]; omega) wu4
      refine ⟨_, rfl, by rw [e4]; omega, fun j hj => ?_⟩
      dsimp only at hj ⊢; rw [e4] at hj
      rw [sc4, sc3, sc2, sc1, e1, e2, e3]
      by_cases h0 : j = k.val + 3
      · subst h0; simp only [↓reduceIte]; exact ⟨B3, V3⟩
      · rw [ite_eq_right h0]
        by_cases h1' : j = k.val + 2
        · subst h1'; simp only [↓reduceIte]; exact ⟨B2, V2⟩
        · rw [ite_eq_right h1']
          by_cases h2' : j = k.val + 1
          · subst h2'; simp only [↓reduceIte]; exact ⟨B1, V1⟩
          · rw [ite_eq_right h2']
            by_cases h3' : j = k.val
            · subst h3'; simp only [↓reduceIte]; exact ⟨B0, V0⟩
            · rw [ite_eq_right h3']; exact hd j (by omega)
    · rintro ⟨u, k⟩ ⟨hn, hd⟩
      dsimp only at hn hd ⊢
      have hk : k.val = 24 := by omega
      unfold poseidon2.add_col_store_loop.body
      simp only [not_lt_width hk, ↓reduceIte]
      exact ⟨u, rfl, fun j hj => hd j (by omega)⟩
  refine ⟨out, ?_, fun k hk => (vo k hk).1, fun k hk => (vo k hk).2⟩
  unfold poseidon2.add_col_store
  simp only [ec0, ec1, ec2, ec3, ho, bind_ok]

/-! ## Transition into paired partial rounds (`add_col_reduce_init_partial`) -/

def restN (f : ℕ → ℕ) (lo hi : ℕ) : ℕ := ∑ k ∈ Finset.Ico lo hi, f k

def weightN (f : ℕ → ℕ) (lo hi : ℕ) : ℕ := ∑ k ∈ Finset.Ico lo hi, f k * 2 ^ (k - lo)

theorem restN_lt (f : ℕ → ℕ) (lo hi : ℕ) (hB : ∀ k, lo ≤ k → k < hi → f k < p) :
    restN f lo hi ≤ (hi - lo) * p := by
  unfold restN
  calc _ ≤ ∑ _k ∈ Finset.Ico lo hi, p :=
        Finset.sum_le_sum fun k hk => (hB k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2).le
    _ = (hi - lo) * p := by simp [Nat.card_Ico]

theorem weightN_lt (f : ℕ → ℕ) (lo hi : ℕ) (hB : ∀ k, lo ≤ k → k < hi → f k < p) :
    weightN f lo hi ≤ (2 ^ (hi - lo)) * p := by
  unfold weightN
  have h1 : ∑ k ∈ Finset.Ico lo hi, f k * 2 ^ (k - lo) ≤ ∑ k ∈ Finset.Ico lo hi, p * 2 ^ (k - lo) :=
    Finset.sum_le_sum fun k hk =>
      Nat.mul_le_mul_right _ (hB k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2).le
  have h2 : ∀ n, ∑ k ∈ Finset.Ico lo n, 2 ^ (k - lo) < 2 ^ (n - lo) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      by_cases hlm : lo ≤ m
      · rw [Finset.sum_Ico_succ_top hlm, show m + 1 - lo = (m - lo) + 1 by omega, pow_succ]; omega
      · rw [Finset.Ico_eq_empty (by omega)]; simp
  calc _ ≤ ∑ k ∈ Finset.Ico lo hi, p * 2 ^ (k - lo) := h1
    _ = p * ∑ k ∈ Finset.Ico lo hi, 2 ^ (k - lo) := by rw [← Finset.mul_sum]
    _ ≤ p * 2 ^ (hi - lo) := Nat.mul_le_mul_left p (h2 hi).le
    _ = 2 ^ (hi - lo) * p := Nat.mul_comm _ _

theorem weightN_step4 (f : ℕ → ℕ) (k : ℕ) (hk : k + 4 ≤ 24) :
    weightN f k 24 = weightN f (k + 4) 24 * 16 + f (k + 3) * 8 + f (k + 2) * 4 + f (k + 1) * 2 + f k := by
  unfold weightN
  have hsplit : Finset.Ico k 24 = Finset.Ico k (k + 4) ∪ Finset.Ico (k + 4) 24 := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico k (k + 4)) (Finset.Ico (k + 4) 24) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlo : ∑ j ∈ Finset.Ico k (k + 4), f j * 2 ^ (j - k) =
      f (k + 3) * 8 + f (k + 2) * 4 + f (k + 1) * 2 + f k := by
    have h4 : Finset.Ico k (k + 4) = {k, k + 1, k + 2, k + 3} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h4, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [Nat.sub_self, show k + 1 - k = 1 by omega, show k + 2 - k = 2 by omega,
      show k + 3 - k = 3 by omega]
    ring
  have hhi : ∑ j ∈ Finset.Ico (k + 4) 24, f j * 2 ^ (j - k) =
      (∑ j ∈ Finset.Ico (k + 4) 24, f j * 2 ^ (j - (k + 4))) * 16 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_Ico.mp hj).1
    rw [mul_assoc, show j - k = (j - (k + 4)) + 4 by omega, pow_add]; rfl
  rw [hlo, hhi]; ring

theorem restN_step4 (f : ℕ → ℕ) (k : ℕ) (hk : k + 4 ≤ 24) :
    restN f k 24 = restN f (k + 4) 24 + f (k + 3) + f (k + 2) + f (k + 1) + f k := by
  unfold restN
  have hsplit : Finset.Ico k 24 = Finset.Ico k (k + 4) ∪ Finset.Ico (k + 4) 24 := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico k (k + 4)) (Finset.Ico (k + 4) 24) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h4 : Finset.Ico k (k + 4) = {k, k + 1, k + 2, k + 3} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h4, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

theorem add_col_reduce_init_partial_rep {s : Lanes} {col : Cols} {z : ℕ → F} (h : CarryRep s col z) :
    ∃ rest w s', poseidon2.add_col_reduce_init_partial s col = .ok ((rest, w), s') ∧
      (∀ k < 24, lane s' k < p) ∧ Rep s' z ∧
      rest.val = restN (lane s') 1 24 ∧ w.val = weightN (lane s') 1 24 := by
  have hp : p = 2147483647 := rfl
  obtain ⟨c0, ec0, vc0⟩ := col_idx col 0#usize (by decide)
  obtain ⟨c1, ec1, vc1⟩ := col_idx col 1#usize (by decide)
  obtain ⟨c2, ec2, vc2⟩ := col_idx col 2#usize (by decide)
  obtain ⟨c3, ec3, vc3⟩ := col_idx col 3#usize (by decide)
  change c0.val = colVal col 0 at vc0; change c1.val = colVal col 1 at vc1
  change c2.val = colVal col 2 at vc2; change c3.val = colVal col 3 at vc3
  let tgt : ℕ → ℕ := fun k => (lane s k + colVal col (k % 4)) % p
  have htgt_lt : ∀ k < 24, tgt k < p := fun k _ => Nat.mod_lt _ (by decide)
  have htgt_eq : ∀ k < 24, (tgt k : F) = z k := fun k hk => by
    unfold tgt; rw [cast_mod, h.2.2 k hk]
  have red1 : ∀ (x cc : U64) (k : ℕ), k < 24 → x.val = lane s k → cc.val = colVal col (k % 4) →
      ∃ v : U64, ((core.num.U64.wrapping_add x cc) % pU : Result U64) = .ok v ∧ v.val = tgt k ∧ v.val < p := by
    intro x cc k hk vx vcc
    have Bx := h.1 k hk
    have Bcc := carry_col_lt h (k % 4) (by omega)
    have ha : (core.num.U64.wrapping_add x cc).val = lane s k + colVal col (k % 4) := by
      rw [add64 (by omega), vx, vcc]
    obtain ⟨v, hv, vv⟩ := modp (core.num.U64.wrapping_add x cc)
    rw [ha] at vv
    exact ⟨v, hv, vv, by rw [vv]; exact Nat.mod_lt _ (by decide)⟩
  obtain ⟨s1, rest0, w0, hloop, hs1_hi, hs1_lo, hr0, hw0⟩ :
      ∃ s1 rest0 w0, poseidon2.add_col_reduce_init_partial_loop s c0 c1 c2 c3 0#u64 0#u64 20#usize = .ok (s1, rest0, w0) ∧
        (∀ k, 4 ≤ k → k < 24 → lane s1 k = tgt k) ∧
        (∀ k < 4, lane s1 k = lane s k) ∧
        rest0.val = restN tgt 4 24 ∧ w0.val = weightN tgt 4 24 := by
    unfold poseidon2.add_col_reduce_init_partial_loop
    suffices hL : ∃ y, loop
        (fun (x : Lanes × U64 × U64 × Usize) => poseidon2.add_col_reduce_init_partial_loop.body c0 c1 c2 c3 x.1 x.2.1 x.2.2.1 x.2.2.2)
        (s, 0#u64, 0#u64, 20#usize) = .ok y ∧
        (∀ j, 4 ≤ j → j < 24 → lane y.1 j = tgt j) ∧
        (∀ j < 4, lane y.1 j = lane s j) ∧
        y.2.1.val = restN tgt 4 24 ∧ y.2.2.val = weightN tgt 4 24 by
      obtain ⟨⟨s1, rest0, w0⟩, hl, hQ⟩ := hL
      exact ⟨s1, rest0, w0, hl, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2⟩
    refine loop_spec
      (fun (x : Lanes × U64 × U64 × Usize) => poseidon2.add_col_reduce_init_partial_loop.body c0 c1 c2 c3 x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun n x => x.2.2.2.val = 4 * n ∧ n ≤ 5 ∧
        (∀ j, 4 * n + 4 ≤ j → j < 24 → lane x.1 j = tgt j) ∧
        (∀ j < 4 * n + 4, lane x.1 j = lane s j) ∧
        x.2.1.val = restN tgt (4 * n + 4) 24 ∧
        x.2.2.1.val = weightN tgt (4 * n + 4) 24)
      (fun y => (∀ j, 4 ≤ j → j < 24 → lane y.1 j = tgt j) ∧
        (∀ j < 4, lane y.1 j = lane s j) ∧
        y.2.1.val = restN tgt 4 24 ∧ y.2.2.val = weightN tgt 4 24)
      ?_ ?_ 5 (s, 0#u64, 0#u64, 20#usize)
      ⟨rfl, by omega, fun j h1 h2 => by omega, fun _ _ => rfl,
        by unfold restN; simp, by unfold weightN; simp⟩
    · rintro n ⟨u, rest, w, k⟩ ⟨hk, hn, hhi, hlo, hrest, hw⟩
      dsimp only at hk hn hhi hlo hrest hw ⊢
      have hk4 : k ≥ 4#usize := by change 4 ≤ k.val; omega
      have hkn : k.val = 4 * n + 4 := by omega
      have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
      have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
      have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
      have esub : (core.num.Usize.wrapping_sub k 4#usize).val = 4 * n := by
        rw [subU (by change 4 ≤ k.val; omega)]; change k.val - 4 = _; omega
      obtain ⟨x3, hx3, vx3⟩ := idx u _ (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      obtain ⟨x2, hx2, vx2⟩ := idx u _ (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨x1, hx1, vx1⟩ := idx u _ (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨x0, hx0, vx0⟩ := idx u k (by omega)
      rw [e3, hlo _ (by omega)] at vx3
      rw [e2, hlo _ (by omega)] at vx2
      rw [e1, hlo _ (by omega)] at vx1
      rw [hlo _ (by omega)] at vx0
      obtain ⟨v3, hv3, wv3, Bv3⟩ := red1 x3 c3 (k.val + 3) (by omega) vx3 (by rw [vc3]; congr 1; omega)
      obtain ⟨v2, hv2, wv2, Bv2⟩ := red1 x2 c2 (k.val + 2) (by omega) vx2 (by rw [vc2]; congr 1; omega)
      obtain ⟨v1, hv1, wv1, Bv1⟩ := red1 x1 c1 (k.val + 1) (by omega) vx1 (by rw [vc1]; congr 1; omega)
      obtain ⟨v0, hv0, wv0, Bv0⟩ := red1 x0 c0 k.val (by omega) vx0 (by rw [vc0]; congr 1; omega)
      obtain ⟨u1, hu1, wu1⟩ := upd u _ v3 (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < 24)
      obtain ⟨u2, hu2, wu2⟩ := upd u1 _ v2 (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < 24)
      obtain ⟨u3, hu3, wu3⟩ := upd u2 _ v1 (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < 24)
      obtain ⟨u4, hu4, wu4⟩ := upd u3 k v0 (by omega)
      unfold poseidon2.add_col_reduce_init_partial_loop.body
      simp only [hk4, ↓reduceIte, p64_ok, hx3, hx2, hx1, hx0, hv3, hv2, hv1, hv0,
        hu1, hu2, hu3, hu4, lift, bind_ok]
      have B_rest : rest.val ≤ 20 * p := by
        rw [hrest]
        calc _ ≤ (24 - (4 * n + 8)) * p := restN_lt tgt _ 24 (fun j _ hj => htgt_lt j hj)
          _ ≤ 20 * p := Nat.mul_le_mul_right p (by omega)
      have B_w : w.val ≤ 2 ^ 16 * p := by
        rw [hw]
        calc _ ≤ 2 ^ (24 - (4 * n + 8)) * p := weightN_lt tgt _ 24 (fun j _ hj => htgt_lt j hj)
          _ ≤ 2 ^ 16 * p := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide) (by omega))
      have r1 : (core.num.U64.wrapping_add rest v3).val = rest.val + v3.val := add64 (by omega)
      have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest v3) v2).val = rest.val + v3.val + v2.val := by
        rw [add64 (by rw [r1]; omega), r1]
      have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest v3) v2) v1).val =
          rest.val + v3.val + v2.val + v1.val := by
        rw [add64 (by rw [r2]; omega), r2]
      have r4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest v3) v2) v1) v0).val =
          rest.val + v3.val + v2.val + v1.val + v0.val := by
        rw [add64 (by rw [r3]; omega), r3]
      have s4 : (U64.wrapping_shl w 4#u32).val = w.val * 16 := shl64 (by decide) (by change w.val * 16 < _; omega)
      have s3 : (U64.wrapping_shl v3 3#u32).val = v3.val * 8 := shl64 (by decide) (by change v3.val * 8 < _; omega)
      have s2 : (U64.wrapping_shl v2 2#u32).val = v2.val * 4 := shl64 (by decide) (by change v2.val * 4 < _; omega)
      have s1' : (U64.wrapping_shl v1 1#u32).val = v1.val * 2 := shl64 (by decide) (by change v1.val * 2 < _; omega)
      have wa1 : (core.num.U64.wrapping_add (U64.wrapping_shl w 4#u32) (U64.wrapping_shl v3 3#u32)).val = w.val * 16 + v3.val * 8 := by
        rw [add64 (by rw [s4, s3]; omega), s4, s3]
      have wa2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl w 4#u32) (U64.wrapping_shl v3 3#u32)) (U64.wrapping_shl v2 2#u32)).val =
          w.val * 16 + v3.val * 8 + v2.val * 4 := by
        rw [add64 (by rw [wa1, s2]; omega), wa1, s2]
      have wa3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl w 4#u32) (U64.wrapping_shl v3 3#u32)) (U64.wrapping_shl v2 2#u32)) (U64.wrapping_shl v1 1#u32)).val =
          w.val * 16 + v3.val * 8 + v2.val * 4 + v1.val * 2 := by
        rw [add64 (by rw [wa2, s1']; omega), wa2, s1']
      have wa4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl w 4#u32) (U64.wrapping_shl v3 3#u32)) (U64.wrapping_shl v2 2#u32)) (U64.wrapping_shl v1 1#u32)) v0).val =
          w.val * 16 + v3.val * 8 + v2.val * 4 + v1.val * 2 + v0.val := by
        rw [add64 (by rw [wa3]; omega), wa3]
      refine ⟨_, rfl, esub, by omega, ?_, ?_, ?_, ?_⟩
      · intro j hj1 hj2; dsimp only; rw [wu4, wu3, wu2, wu1, e1, e2, e3]
        by_cases hge : 4 * n + 8 ≤ j
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hhi j hge hj2
        · have : j = k.val ∨ j = k.val + 1 ∨ j = k.val + 2 ∨ j = k.val + 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp [wv0, wv1, wv2, wv3]
      · intro j hj; dsimp only; rw [wu4, wu3, wu2, wu1, e1, e2, e3,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hlo j (by omega)
      · dsimp only; rw [r4, hrest, wv3, wv2, wv1, wv0, hkn]
        rw [restN_step4 tgt (4 * n + 4) (by omega)]; rfl
      · dsimp only; rw [wa4, hw, wv3, wv2, wv1, wv0, hkn]
        rw [weightN_step4 tgt (4 * n + 4) (by omega)]; rfl
    · rintro ⟨u, rest, w, k⟩ ⟨hk, _, hhi, hlo, hrest, hw⟩
      dsimp only at hk hhi hlo hrest hw ⊢
      have hk4 : ¬ k ≥ 4#usize := by change ¬ 4 ≤ k.val; omega
      unfold poseidon2.add_col_reduce_init_partial_loop.body
      simp only [hk4, ↓reduceIte]
      exact ⟨_, rfl, fun j hj1 hj2 => hhi j (by omega) hj2, fun j hj => hlo j (by omega),
        by simpa using hrest, by simpa using hw⟩
  -- Now handle lanes 3, 2, 1, 0
  obtain ⟨x3, hx3, vx3⟩ := idx s1 3#usize (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idx s1 2#usize (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idx s1 1#usize (by decide)
  change x3.val = lane s1 3 at vx3; change x2.val = lane s1 2 at vx2; change x1.val = lane s1 1 at vx1
  rw [hs1_lo 3 (by omega)] at vx3; rw [hs1_lo 2 (by omega)] at vx2; rw [hs1_lo 1 (by omega)] at vx1
  obtain ⟨v3, hv3, wv3, Bv3⟩ := red1 x3 c3 3 (by omega) vx3 (by rw [vc3])
  obtain ⟨v2, hv2, wv2, Bv2⟩ := red1 x2 c2 2 (by omega) vx2 (by rw [vc2])
  obtain ⟨v1, hv1, wv1, Bv1⟩ := red1 x1 c1 1 (by omega) vx1 (by rw [vc1])
  obtain ⟨s2, hs2, ws2⟩ := upd s1 3#usize v3 (by decide)
  obtain ⟨s3, hs3, ws3⟩ := upd s2 2#usize v2 (by decide)
  obtain ⟨s4, hs4, ws4⟩ := upd s3 1#usize v1 (by decide)
  obtain ⟨x0, hx0, vx0⟩ := idx s4 0#usize (by decide)
  change x0.val = lane s4 0 at vx0
  rw [ws4, ws3, ws2] at vx0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at vx0
  rw [hs1_lo 0 (by omega)] at vx0
  obtain ⟨v0, hv0, wv0, Bv0⟩ := red1 x0 c0 0 (by omega) vx0 (by rw [vc0])
  obtain ⟨s5, hs5, ws5⟩ := upd s4 0#usize v0 (by decide)
  have hs5_eq : ∀ k < 24, lane s5 k = tgt k := by
    have c0u : (0#usize).val = 0 := rfl; have c1u : (1#usize).val = 1 := rfl
    have c2u : (2#usize).val = 2 := rfl; have c3u : (3#usize).val = 3 := rfl
    intro k hk; rw [ws5, ws4, ws3, ws2, c0u, c1u, c2u, c3u]
    by_cases h0 : k = 0
    · subst h0; simp [wv0]
    · by_cases h1 : k = 1
      · subst h1; simp [wv1]
      · by_cases h2 : k = 2
        · subst h2; simp [wv2]
        · by_cases h3 : k = 3
          · subst h3; simp [wv3]
          · simp only [h0, h1, h2, h3, ↓reduceIte]; exact hs1_hi k (by omega) hk
  have B_r0 : rest0.val ≤ 20 * p := by rw [hr0]; exact restN_lt tgt 4 24 (fun j _ hj => htgt_lt j hj)
  have B_w0 : w0.val ≤ 2 ^ 20 * p := by rw [hw0]; exact weightN_lt tgt 4 24 (fun j _ hj => htgt_lt j hj)
  have r1 : (core.num.U64.wrapping_add rest0 v3).val = rest0.val + v3.val := add64 (by omega)
  have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 v3) v2).val = rest0.val + v3.val + v2.val := by
    rw [add64 (by rw [r1]; omega), r1]
  have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 v3) v2) v1).val =
      rest0.val + v3.val + v2.val + v1.val := by
    rw [add64 (by rw [r2]; omega), r2]
  have sw3 : (U64.wrapping_shl w0 3#u32).val = w0.val * 8 := shl64 (by decide) (by change w0.val * 8 < _; omega)
  have sv3 : (U64.wrapping_shl v3 2#u32).val = v3.val * 4 := shl64 (by decide) (by change v3.val * 4 < _; omega)
  have sv2 : (U64.wrapping_shl v2 1#u32).val = v2.val * 2 := shl64 (by decide) (by change v2.val * 2 < _; omega)
  have wa1 : (core.num.U64.wrapping_add (U64.wrapping_shl w0 3#u32) (U64.wrapping_shl v3 2#u32)).val = w0.val * 8 + v3.val * 4 := by
    rw [add64 (by rw [sw3, sv3]; omega), sw3, sv3]
  have wa2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl w0 3#u32) (U64.wrapping_shl v3 2#u32)) (U64.wrapping_shl v2 1#u32)).val =
      w0.val * 8 + v3.val * 4 + v2.val * 2 := by
    rw [add64 (by rw [wa1, sv2]; omega), wa1, sv2]
  have wa3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl w0 3#u32) (U64.wrapping_shl v3 2#u32)) (U64.wrapping_shl v2 1#u32)) v1).val =
      w0.val * 8 + v3.val * 4 + v2.val * 2 + v1.val := by
    rw [add64 (by rw [wa2]; omega), wa2]
  have hrest_eq : restN (lane s5) 1 24 = restN tgt 4 24 + tgt 3 + tgt 2 + tgt 1 := by
    unfold restN
    have hsplit : Finset.Ico 1 24 = {1, 2, 3} ∪ Finset.Ico 4 24 := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Ico 4 24) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have hsum : ∑ k ∈ Finset.Ico 4 24, lane s5 k = ∑ k ∈ Finset.Ico 4 24, tgt k :=
      Finset.sum_congr rfl fun k hk => hs5_eq k (Finset.mem_Ico.mp hk).2
    rw [hsum, hs5_eq 1 (by omega), hs5_eq 2 (by omega), hs5_eq 3 (by omega)]; ring
  have hw_eq : weightN (lane s5) 1 24 = weightN tgt 4 24 * 8 + tgt 3 * 4 + tgt 2 * 2 + tgt 1 := by
    unfold weightN
    have hsplit : Finset.Ico 1 24 = {1, 2, 3} ∪ Finset.Ico 4 24 := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Ico 4 24) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have hsum : ∑ k ∈ Finset.Ico 4 24, lane s5 k * 2 ^ (k - 1) =
        (∑ k ∈ Finset.Ico 4 24, tgt k * 2 ^ (k - 4)) * 8 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 := (Finset.mem_Ico.mp hk).1; have hk2 := (Finset.mem_Ico.mp hk).2
      rw [hs5_eq k hk2, mul_assoc, show k - 1 = (k - 4) + 3 by omega, pow_add]; rfl
    rw [hsum, hs5_eq 1 (by omega), hs5_eq 2 (by omega), hs5_eq 3 (by omega)]
    ring
  refine ⟨core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 v3) v2) v1,
    core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl w0 3#u32) (U64.wrapping_shl v3 2#u32)) (U64.wrapping_shl v2 1#u32)) v1,
    s5, ?_, fun k hk => by rw [hs5_eq k hk]; exact htgt_lt k hk,
    fun k hk => by rw [hs5_eq k hk]; exact htgt_eq k hk, ?_, ?_⟩
  · unfold poseidon2.add_col_reduce_init_partial
    simp only [ec0, ec1, ec2, ec3, hloop, p64_ok, hx3, hx2, hx1, hv3, hv2, hv1, hs2, hs3, hs4,
      hx0, hv0, hs5, lift, bind_ok, uncurry_pair]
  · rw [r3, hr0, wv3, wv2, wv1, hrest_eq]
  · rw [wa3, hw0, wv3, wv2, wv1, hw_eq]

/-! ## K = 2 paired partial rounds -/

theorem pow2_31 : (2 : F) ^ 31 = 1 := by decide

theorem pow2_mod31 (e : ℕ) : (2 : F) ^ (e % 31) = (2 : F) ^ e := by
  conv_rhs => rw [← Nat.div_add_mod e 31, pow_add, pow_mul, pow2_31, one_pow, one_mul]

/-- Algebraic identity for two consecutive partial rounds in `F = ZMod (2^31 - 1)`. -/
theorem partialRound_two (rc0 rc1 : F) (z : ℕ → F) :
    let rest0 := ∑ j ∈ Finset.Ico 1 24, z j
    let w0 := ∑ j ∈ Finset.Ico 1 24, z j * (2 : F) ^ (j - 1)
    let x0 := (z 0 + rc0) ^ 5
    let sum0 := rest0 + x0
    let s0_mid := rest0 - x0
    let x1 := (s0_mid + rc1) ^ 5
    let rest1 := w0 + 23 * sum0
    let sum1 := rest1 + x1
    let s0_new := rest1 - x1
    ∀ k < 24,
      partialRound rc1 (partialRound rc0 z) k =
        if k = 0 then s0_new
        else z k * (2 : F) ^ ((2 * (k - 1)) % 31) + sum1 + sum0 * (2 : F) ^ (k - 1) := by
  intro rest0 w0 x0 sum0 s0_mid x1 rest1 sum1 s0_new
  have split0 : ∀ g : ℕ → F, ∑ j ∈ Finset.range 24, g j = g 0 + ∑ j ∈ Finset.Ico 1 24, g j := by
    intro g
    have h : Finset.range 24 = insert 0 (Finset.Ico 1 24) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h, Finset.sum_insert (by simp)]
  have hS0 : ∑ j ∈ Finset.range 24, (if j = 0 then x0 else z j) = sum0 := by
    rw [split0]; simp only [↓reduceIte]
    have hrest : ∑ j ∈ Finset.Ico 1 24, (if j = 0 then x0 else z j) = rest0 :=
      Finset.sum_congr rfl fun j hj => by rw [if_neg (by have := (Finset.mem_Ico.mp hj).1; omega)]
    rw [hrest]; ring
  have hmid0 : partialRound rc0 z 0 = s0_mid := by
    unfold partialRound internalLayer; dsimp only
    rw [show (z 0 + rc0) ^ 5 = x0 from rfl, hS0]; simp only [↓reduceIte]; dsimp only [sum0, s0_mid]; ring
  have hmidk : ∀ k, 1 ≤ k → k < 24 → partialRound rc0 z k = sum0 + (2 : F) ^ (k - 1) * z k := by
    intro k hk1 _
    unfold partialRound internalLayer; dsimp only
    rw [show (z 0 + rc0) ^ 5 = x0 from rfl, hS0, if_neg (by omega), if_neg (by omega)]
  have hrest1 : ∑ j ∈ Finset.Ico 1 24, partialRound rc0 z j = rest1 := by
    have h1 : ∑ j ∈ Finset.Ico 1 24, partialRound rc0 z j =
        ∑ j ∈ Finset.Ico 1 24, (sum0 + (2 : F) ^ (j - 1) * z j) :=
      Finset.sum_congr rfl fun j hj => hmidk j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico]
    have h2 : ∑ j ∈ Finset.Ico 1 24, (2 : F) ^ (j - 1) * z j = w0 :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h2]; dsimp only [rest1]; simp only [nsmul_eq_mul]; norm_num; ring
  have hS1 : ∑ j ∈ Finset.range 24, (if j = 0 then (partialRound rc0 z 0 + rc1) ^ 5 else partialRound rc0 z j) = sum1 := by
    rw [split0]; simp only [↓reduceIte, hmid0]
    have h2 : ∑ j ∈ Finset.Ico 1 24, (if j = 0 then (s0_mid + rc1) ^ 5 else partialRound rc0 z j) = rest1 := by
      rw [← hrest1]
      exact Finset.sum_congr rfl fun j hj => by rw [if_neg (by have := (Finset.mem_Ico.mp hj).1; omega)]
    rw [h2]; dsimp only [x1, sum1]; ring
  intro k hk
  set z_mid := partialRound rc0 z
  have hS1' : ∑ j ∈ Finset.range 24, (if j = 0 then (z_mid 0 + rc1) ^ 5 else z_mid j) = sum1 := hS1
  have hmid0' : z_mid 0 = s0_mid := hmid0
  have hmidk' : ∀ k, 1 ≤ k → k < 24 → z_mid k = sum0 + (2 : F) ^ (k - 1) * z k := hmidk
  show partialRound rc1 z_mid k = _
  unfold partialRound internalLayer; dsimp only
  rw [hS1']
  by_cases hk0 : k = 0
  · subst hk0; simp only [↓reduceIte, hmid0']; dsimp only [x1, sum1, s0_new]; ring
  · rw [if_neg hk0, if_neg hk0, if_neg hk0, hmidk' k (by omega) hk, pow2_mod31]
    rw [mul_add, ← mul_assoc, ← pow_add, show (k - 1) + (k - 1) = 2 * (k - 1) by omega]
    ring

/-- One K = 2 lane update: `((s[idx] << sh) + sum1 + s0_cur) % p`. -/
theorem k2_lane_step (s : Lanes) (i : Usize) (sh : U32) (sum1 s0_cur : U64)
    (hi : i.val < 24) (hsh : sh.val ≤ 30) (hs : lane s i.val < p) (hsum1 : sum1.val < p)
    (hs0 : s0_cur.val < p * 2 ^ 22) :
    ∃ (x v : U64) (s' : Lanes),
      Array.index_usize s i = .ok x ∧
      ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl x sh) sum1) s0_cur) % pU : Result U64) = .ok v ∧
      Array.update s i v = .ok s' ∧
      v.val = (lane s i.val * 2 ^ sh.val + sum1.val + s0_cur.val) % p ∧
      v.val < p ∧
      ∀ k, lane s' k = if k = i.val then v.val else lane s k := by
  have hp : p = 2147483647 := rfl
  obtain ⟨x, hx, vx⟩ := idx s i hi
  have Bsh : lane s i.val * 2 ^ sh.val ≤ p * 2 ^ 30 :=
    Nat.mul_le_mul hs.le (Nat.pow_le_pow_right (by decide) hsh)
  have e1 : (U64.wrapping_shl x sh).val = lane s i.val * 2 ^ sh.val := by
    rw [shl64 (by omega) (by rw [vx]; exact lt_of_le_of_lt Bsh (by decide)), vx]
  have e2 : (core.num.U64.wrapping_add (U64.wrapping_shl x sh) sum1).val = lane s i.val * 2 ^ sh.val + sum1.val := by
    rw [add64 (by rw [e1]; omega), e1]
  have e3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl x sh) sum1) s0_cur).val =
      lane s i.val * 2 ^ sh.val + sum1.val + s0_cur.val := by
    rw [add64 (by rw [e2]; omega), e2]
  obtain ⟨v, hv, vv⟩ := modp (core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl x sh) sum1) s0_cur)
  rw [e3] at vv
  obtain ⟨s', hs', ws'⟩ := upd s i v hi
  exact ⟨x, v, s', hx, hv, hs', vv, by rw [vv]; exact Nat.mod_lt _ (by decide), ws'⟩

/-- Target lane value after a K = 2 partial-round pair. -/
def k2Val (s : Lanes) (sum0 sum1 : ℕ) (k : ℕ) : ℕ :=
  (lane s k * 2 ^ ((2 * (k - 1)) % 31) + sum1 + sum0 * 2 ^ (k - 1)) % p

theorem k2Val_lt (s : Lanes) (sum0 sum1 k : ℕ) : k2Val s sum0 sum1 k < p :=
  Nat.mod_lt _ (by decide)

theorem shr_pow2 (sum0 : ℕ) (m : ℕ) (hm : 1 ≤ m) :
    (sum0 * 2 ^ m) / 2 = sum0 * 2 ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ m => simp [pow_succ, ← mul_assoc]

/-- Specification for a 5-lane chunk (`k2_g4`, `k2_g3`, `k2_g2`). -/
def ChunkSpec (s s' : Lanes) (lo hi sum0 sum1 : ℕ) (r w : U64) : Prop :=
  (∀ k, lo ≤ k → k < hi → lane s' k = k2Val s sum0 sum1 k) ∧
  (∀ k, (k < lo ∨ hi ≤ k) → lane s' k = lane s k) ∧
  r.val = restN (lane s') lo hi ∧
  w.val = weightN (lane s') lo hi

private theorem rw5_ok (v4 v3 v2 v1 v0 : U64) (B4 : v4.val < p) (B3 : v3.val < p)
    (B2 : v2.val < p) (B1 : v1.val < p) (B0 : v0.val < p) :
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v4 v3) v2) v1) v0).val =
      v4.val + v3.val + v2.val + v1.val + v0.val ∧
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (U64.wrapping_shl v4 4#u32) (U64.wrapping_shl v3 3#u32)) (U64.wrapping_shl v2 2#u32))
      (U64.wrapping_shl v1 1#u32)) v0).val =
      v4.val * 16 + v3.val * 8 + v2.val * 4 + v1.val * 2 + v0.val := by
  have hp : p = 2147483647 := rfl
  have r1 := add64 (a := v4) (b := v3) (by omega)
  have r2 := add64 (a := core.num.U64.wrapping_add v4 v3) (b := v2) (by rw [r1]; omega)
  have r3 := add64 (a := core.num.U64.wrapping_add (core.num.U64.wrapping_add v4 v3) v2) (b := v1) (by rw [r2, r1]; omega)
  have r4 := add64 (a := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v4 v3) v2) v1) (b := v0) (by rw [r3, r2, r1]; omega)
  have s4 : (U64.wrapping_shl v4 4#u32).val = v4.val * 16 := shl64 (by decide) (by change v4.val * 16 < _; omega)
  have s3 : (U64.wrapping_shl v3 3#u32).val = v3.val * 8 := shl64 (by decide) (by change v3.val * 8 < _; omega)
  have s2 : (U64.wrapping_shl v2 2#u32).val = v2.val * 4 := shl64 (by decide) (by change v2.val * 4 < _; omega)
  have s1 : (U64.wrapping_shl v1 1#u32).val = v1.val * 2 := shl64 (by decide) (by change v1.val * 2 < _; omega)
  have w1 := add64 (a := U64.wrapping_shl v4 4#u32) (b := U64.wrapping_shl v3 3#u32) (by rw [s4, s3]; omega)
  have w2 := add64 (a := core.num.U64.wrapping_add (U64.wrapping_shl v4 4#u32) (U64.wrapping_shl v3 3#u32)) (b := U64.wrapping_shl v2 2#u32) (by rw [w1, s4, s3, s2]; omega)
  have w3 := add64 (a := core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl v4 4#u32) (U64.wrapping_shl v3 3#u32)) (U64.wrapping_shl v2 2#u32)) (b := U64.wrapping_shl v1 1#u32) (by rw [w2, w1, s4, s3, s2, s1]; omega)
  have w4 := add64 (a := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl v4 4#u32) (U64.wrapping_shl v3 3#u32)) (U64.wrapping_shl v2 2#u32)) (U64.wrapping_shl v1 1#u32)) (b := v0) (by rw [w3, w2, w1, s4, s3, s2, s1]; omega)
  exact ⟨by omega, by omega⟩

private theorem rw4_ok (v3 v2 v1 v0 : U64) (B3 : v3.val < p) (B2 : v2.val < p)
    (B1 : v1.val < p) (B0 : v0.val < p) :
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v3 v2) v1) v0).val =
      v3.val + v2.val + v1.val + v0.val ∧
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (U64.wrapping_shl v3 3#u32) (U64.wrapping_shl v2 2#u32)) (U64.wrapping_shl v1 1#u32)) v0).val =
      v3.val * 8 + v2.val * 4 + v1.val * 2 + v0.val := by
  have hp : p = 2147483647 := rfl
  have r1 := add64 (a := v3) (b := v2) (by omega)
  have r2 := add64 (a := core.num.U64.wrapping_add v3 v2) (b := v1) (by rw [r1]; omega)
  have r3 := add64 (a := core.num.U64.wrapping_add (core.num.U64.wrapping_add v3 v2) v1) (b := v0) (by rw [r2, r1]; omega)
  have s3 : (U64.wrapping_shl v3 3#u32).val = v3.val * 8 := shl64 (by decide) (by change v3.val * 8 < _; omega)
  have s2 : (U64.wrapping_shl v2 2#u32).val = v2.val * 4 := shl64 (by decide) (by change v2.val * 4 < _; omega)
  have s1 : (U64.wrapping_shl v1 1#u32).val = v1.val * 2 := shl64 (by decide) (by change v1.val * 2 < _; omega)
  have w1 := add64 (a := U64.wrapping_shl v3 3#u32) (b := U64.wrapping_shl v2 2#u32) (by rw [s3, s2]; omega)
  have w2 := add64 (a := core.num.U64.wrapping_add (U64.wrapping_shl v3 3#u32) (U64.wrapping_shl v2 2#u32)) (b := U64.wrapping_shl v1 1#u32) (by rw [w1, s3, s2, s1]; omega)
  have w3 := add64 (a := core.num.U64.wrapping_add (core.num.U64.wrapping_add (U64.wrapping_shl v3 3#u32) (U64.wrapping_shl v2 2#u32)) (U64.wrapping_shl v1 1#u32)) (b := v0) (by rw [w2, w1, s3, s2, s1]; omega)
  exact ⟨by omega, by omega⟩

private theorem restN_5 (f : ℕ → ℕ) (lo : ℕ) :
    restN f lo (lo + 5) = f (lo + 4) + f (lo + 3) + f (lo + 2) + f (lo + 1) + f lo := by
  unfold restN
  have h : Finset.Ico lo (lo + 5) = {lo, lo + 1, lo + 2, lo + 3, lo + 4} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]; ring

private theorem weightN_5 (f : ℕ → ℕ) (lo : ℕ) :
    weightN f lo (lo + 5) = f (lo + 4) * 16 + f (lo + 3) * 8 + f (lo + 2) * 4 + f (lo + 1) * 2 + f lo := by
  unfold weightN
  have h : Finset.Ico lo (lo + 5) = {lo, lo + 1, lo + 2, lo + 3, lo + 4} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [Nat.sub_self, show lo + 1 - lo = 1 by omega, show lo + 2 - lo = 2 by omega,
    show lo + 3 - lo = 3 by omega, show lo + 4 - lo = 4 by omega]; ring

private theorem restN_4 (f : ℕ → ℕ) (lo : ℕ) :
    restN f lo (lo + 4) = f (lo + 3) + f (lo + 2) + f (lo + 1) + f lo := by
  unfold restN
  have h : Finset.Ico lo (lo + 4) = {lo, lo + 1, lo + 2, lo + 3} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]; ring

private theorem weightN_4 (f : ℕ → ℕ) (lo : ℕ) :
    weightN f lo (lo + 4) = f (lo + 3) * 8 + f (lo + 2) * 4 + f (lo + 1) * 2 + f lo := by
  unfold weightN
  have h : Finset.Ico lo (lo + 4) = {lo, lo + 1, lo + 2, lo + 3} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [Nat.sub_self, show lo + 1 - lo = 1 by omega, show lo + 2 - lo = 2 by omega,
    show lo + 3 - lo = 3 by omega]; ring

private theorem k2_g4_ok (s : Lanes) (s0 sum1 : U64) (sum0 : ℕ)
    (hB : ∀ k < 24, lane s k < p) (hsum0 : sum0 < p) (hsum1 : sum1.val < p)
    (hs0 : s0.val = sum0 * 2 ^ 22) :
    ∃ r w s', poseidon2.k2_g4 s s0 sum1 = .ok ((r, w), s') ∧ ChunkSpec s s' 19 24 sum0 sum1.val r w := by
  have hs0_b : ∀ m ≤ 22, sum0 * 2 ^ m < p * 2 ^ 22 := fun m hm =>
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsum0 (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) hm))
  obtain ⟨_, v4, s1, hx4, hv4, hu4, wv4, B4, ws1⟩ :=
    k2_lane_step s 23#usize 13#u32 sum1 s0 (by decide) (by decide) (hB 23 (by omega)) hsum1 (by rw [hs0]; exact hs0_b 22 (by omega))
  set s01 := U64.wrapping_shr s0 1#u32
  have hs01 : s01.val = sum0 * 2 ^ 21 := by rw [shr64_1, hs0, shr_pow2 _ 22 (by omega)]
  obtain ⟨_, v3, s2, hx3, hv3, hu3, wv3, B3, ws2⟩ :=
    k2_lane_step s1 22#usize 11#u32 sum1 s01 (by decide) (by decide) (by rw [ws1]; simpa using hB 22 (by omega)) hsum1 (by rw [hs01]; exact hs0_b 21 (by omega))
  set s02 := U64.wrapping_shr s01 1#u32
  have hs02 : s02.val = sum0 * 2 ^ 20 := by rw [shr64_1, hs01, shr_pow2 _ 21 (by omega)]
  obtain ⟨_, v2, s3, hx2, hv2, hu2, wv2, B2, ws3⟩ :=
    k2_lane_step s2 21#usize 9#u32 sum1 s02 (by decide) (by decide) (by rw [ws2, ws1]; simpa using hB 21 (by omega)) hsum1 (by rw [hs02]; exact hs0_b 20 (by omega))
  set s03 := U64.wrapping_shr s02 1#u32
  have hs03 : s03.val = sum0 * 2 ^ 19 := by rw [shr64_1, hs02, shr_pow2 _ 20 (by omega)]
  obtain ⟨_, v1, s4, hx1, hv1, hu1, wv1, B1, ws4⟩ :=
    k2_lane_step s3 20#usize 7#u32 sum1 s03 (by decide) (by decide) (by rw [ws3, ws2, ws1]; simpa using hB 20 (by omega)) hsum1 (by rw [hs03]; exact hs0_b 19 (by omega))
  set s04 := U64.wrapping_shr s03 1#u32
  have hs04 : s04.val = sum0 * 2 ^ 18 := by rw [shr64_1, hs03, shr_pow2 _ 19 (by omega)]
  obtain ⟨_, v0, s5, hx0, hv0, hu0, wv0, B0, ws5⟩ :=
    k2_lane_step s4 19#usize 5#u32 sum1 s04 (by decide) (by decide) (by rw [ws4, ws3, ws2, ws1]; simpa using hB 19 (by omega)) hsum1 (by rw [hs04]; exact hs0_b 18 (by omega))
  rw [hs0] at wv4; rw [hs01, ws1] at wv3; rw [hs02, ws2, ws1] at wv2
  rw [hs03, ws3, ws2, ws1] at wv1; rw [hs04, ws4, ws3, ws2, ws1] at wv0
  have c23 : (23#usize).val = 23 := rfl; have c22 : (22#usize).val = 22 := rfl
  have c21 : (21#usize).val = 21 := rfl; have c20 : (20#usize).val = 20 := rfl; have c19 : (19#usize).val = 19 := rfl
  simp only [c23, c22, c21, c20, c19,
    show (22 : ℕ) ≠ 23 by decide, show (21 : ℕ) ≠ 22 by decide, show (21 : ℕ) ≠ 23 by decide,
    show (20 : ℕ) ≠ 21 by decide, show (20 : ℕ) ≠ 22 by decide, show (20 : ℕ) ≠ 23 by decide,
    show (19 : ℕ) ≠ 20 by decide, show (19 : ℕ) ≠ 21 by decide, show (19 : ℕ) ≠ 22 by decide,
    show (19 : ℕ) ≠ 23 by decide, ↓reduceIte] at wv3 wv2 wv1 wv0
  obtain ⟨hr, hw⟩ := rw5_ok v4 v3 v2 v1 v0 B4 B3 B2 B1 B0
  refine ⟨core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v4 v3) v2) v1) v0,
    core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (U64.wrapping_shl v4 4#u32) (U64.wrapping_shl v3 3#u32)) (U64.wrapping_shl v2 2#u32)) (U64.wrapping_shl v1 1#u32)) v0,
    s5, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s01, s02, s03, s04] at hv3 hv2 hv1 hv0
    unfold poseidon2.k2_g4
    simp only [p64_ok, hx4, hv4, hu4, hx3, hv3, hu3, hx2, hv2, hu2, hx1, hv1, hu1, hx0, hv0, hu0, lift, bind_ok]
  · intro k hk1 hk2; interval_cases k <;> (rw [ws5, ws4, ws3, ws2, ws1]; simp [c23, c22, c21, c20, c19, k2Val, wv4, wv3, wv2, wv1, wv0])
  · intro k hk; rw [ws5, ws4, ws3, ws2, ws1, c23, c22, c21, c20, c19]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hr, restN_5 (lane s5) 19]; simp only [ws5, ws4, ws3, ws2, ws1, c23, c22, c21, c20, c19]; simp
  · rw [hw, weightN_5 (lane s5) 19]; simp only [ws5, ws4, ws3, ws2, ws1, c23, c22, c21, c20, c19]; simp

private theorem k2_g3_ok (s : Lanes) (s0 sum1 : U64) (sum0 : ℕ)
    (hB : ∀ k < 24, lane s k < p) (hsum0 : sum0 < p) (hsum1 : sum1.val < p)
    (hs0 : s0.val = sum0 * 2 ^ 17) :
    ∃ r w s', poseidon2.k2_g3 s s0 sum1 = .ok ((r, w), s') ∧ ChunkSpec s s' 14 19 sum0 sum1.val r w := by
  have hs0_b : ∀ m ≤ 22, sum0 * 2 ^ m < p * 2 ^ 22 := fun m hm =>
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsum0 (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) hm))
  obtain ⟨_, v4, s1, hx4, hv4, hu4, wv4, B4, ws1⟩ :=
    k2_lane_step s 18#usize 3#u32 sum1 s0 (by decide) (by decide) (hB 18 (by omega)) hsum1 (by rw [hs0]; exact hs0_b 17 (by omega))
  set s01 := U64.wrapping_shr s0 1#u32
  have hs01 : s01.val = sum0 * 2 ^ 16 := by rw [shr64_1, hs0, shr_pow2 _ 17 (by omega)]
  obtain ⟨_, v3, s2, hx3, hv3, hu3, wv3, B3, ws2⟩ :=
    k2_lane_step s1 17#usize 1#u32 sum1 s01 (by decide) (by decide) (by rw [ws1]; simpa using hB 17 (by omega)) hsum1 (by rw [hs01]; exact hs0_b 16 (by omega))
  set s02 := U64.wrapping_shr s01 1#u32
  have hs02 : s02.val = sum0 * 2 ^ 15 := by rw [shr64_1, hs01, shr_pow2 _ 16 (by omega)]
  obtain ⟨_, v2, s3, hx2, hv2, hu2, wv2, B2, ws3⟩ :=
    k2_lane_step s2 16#usize 30#u32 sum1 s02 (by decide) (by decide) (by rw [ws2, ws1]; simpa using hB 16 (by omega)) hsum1 (by rw [hs02]; exact hs0_b 15 (by omega))
  set s03 := U64.wrapping_shr s02 1#u32
  have hs03 : s03.val = sum0 * 2 ^ 14 := by rw [shr64_1, hs02, shr_pow2 _ 15 (by omega)]
  obtain ⟨_, v1, s4, hx1, hv1, hu1, wv1, B1, ws4⟩ :=
    k2_lane_step s3 15#usize 28#u32 sum1 s03 (by decide) (by decide) (by rw [ws3, ws2, ws1]; simpa using hB 15 (by omega)) hsum1 (by rw [hs03]; exact hs0_b 14 (by omega))
  set s04 := U64.wrapping_shr s03 1#u32
  have hs04 : s04.val = sum0 * 2 ^ 13 := by rw [shr64_1, hs03, shr_pow2 _ 14 (by omega)]
  obtain ⟨_, v0, s5, hx0, hv0, hu0, wv0, B0, ws5⟩ :=
    k2_lane_step s4 14#usize 26#u32 sum1 s04 (by decide) (by decide) (by rw [ws4, ws3, ws2, ws1]; simpa using hB 14 (by omega)) hsum1 (by rw [hs04]; exact hs0_b 13 (by omega))
  rw [hs0] at wv4; rw [hs01, ws1] at wv3; rw [hs02, ws2, ws1] at wv2
  rw [hs03, ws3, ws2, ws1] at wv1; rw [hs04, ws4, ws3, ws2, ws1] at wv0
  have c18 : (18#usize).val = 18 := rfl; have c17 : (17#usize).val = 17 := rfl
  have c16 : (16#usize).val = 16 := rfl; have c15 : (15#usize).val = 15 := rfl; have c14 : (14#usize).val = 14 := rfl
  simp only [c18, c17, c16, c15, c14,
    show (17 : ℕ) ≠ 18 by decide, show (16 : ℕ) ≠ 17 by decide, show (16 : ℕ) ≠ 18 by decide,
    show (15 : ℕ) ≠ 16 by decide, show (15 : ℕ) ≠ 17 by decide, show (15 : ℕ) ≠ 18 by decide,
    show (14 : ℕ) ≠ 15 by decide, show (14 : ℕ) ≠ 16 by decide, show (14 : ℕ) ≠ 17 by decide,
    show (14 : ℕ) ≠ 18 by decide, ↓reduceIte] at wv3 wv2 wv1 wv0
  obtain ⟨hr, hw⟩ := rw5_ok v4 v3 v2 v1 v0 B4 B3 B2 B1 B0
  refine ⟨core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v4 v3) v2) v1) v0,
    core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (U64.wrapping_shl v4 4#u32) (U64.wrapping_shl v3 3#u32)) (U64.wrapping_shl v2 2#u32)) (U64.wrapping_shl v1 1#u32)) v0,
    s5, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s01, s02, s03, s04] at hv3 hv2 hv1 hv0
    unfold poseidon2.k2_g3
    simp only [p64_ok, hx4, hv4, hu4, hx3, hv3, hu3, hx2, hv2, hu2, hx1, hv1, hu1, hx0, hv0, hu0, lift, bind_ok]
  · intro k hk1 hk2; interval_cases k <;> (rw [ws5, ws4, ws3, ws2, ws1]; simp [c18, c17, c16, c15, c14, k2Val, wv4, wv3, wv2, wv1, wv0])
  · intro k hk; rw [ws5, ws4, ws3, ws2, ws1, c18, c17, c16, c15, c14]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hr, restN_5 (lane s5) 14]; simp only [ws5, ws4, ws3, ws2, ws1, c18, c17, c16, c15, c14]; simp
  · rw [hw, weightN_5 (lane s5) 14]; simp only [ws5, ws4, ws3, ws2, ws1, c18, c17, c16, c15, c14]; simp

private theorem k2_g2_ok (s : Lanes) (s0 sum1 : U64) (sum0 : ℕ)
    (hB : ∀ k < 24, lane s k < p) (hsum0 : sum0 < p) (hsum1 : sum1.val < p)
    (hs0 : s0.val = sum0 * 2 ^ 12) :
    ∃ r w s', poseidon2.k2_g2 s s0 sum1 = .ok ((r, w), s') ∧ ChunkSpec s s' 9 14 sum0 sum1.val r w := by
  have hs0_b : ∀ m ≤ 22, sum0 * 2 ^ m < p * 2 ^ 22 := fun m hm =>
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsum0 (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) hm))
  obtain ⟨_, v4, s1, hx4, hv4, hu4, wv4, B4, ws1⟩ :=
    k2_lane_step s 13#usize 24#u32 sum1 s0 (by decide) (by decide) (hB 13 (by omega)) hsum1 (by rw [hs0]; exact hs0_b 12 (by omega))
  set s01 := U64.wrapping_shr s0 1#u32
  have hs01 : s01.val = sum0 * 2 ^ 11 := by rw [shr64_1, hs0, shr_pow2 _ 12 (by omega)]
  obtain ⟨_, v3, s2, hx3, hv3, hu3, wv3, B3, ws2⟩ :=
    k2_lane_step s1 12#usize 22#u32 sum1 s01 (by decide) (by decide) (by rw [ws1]; simpa using hB 12 (by omega)) hsum1 (by rw [hs01]; exact hs0_b 11 (by omega))
  set s02 := U64.wrapping_shr s01 1#u32
  have hs02 : s02.val = sum0 * 2 ^ 10 := by rw [shr64_1, hs01, shr_pow2 _ 11 (by omega)]
  obtain ⟨_, v2, s3, hx2, hv2, hu2, wv2, B2, ws3⟩ :=
    k2_lane_step s2 11#usize 20#u32 sum1 s02 (by decide) (by decide) (by rw [ws2, ws1]; simpa using hB 11 (by omega)) hsum1 (by rw [hs02]; exact hs0_b 10 (by omega))
  set s03 := U64.wrapping_shr s02 1#u32
  have hs03 : s03.val = sum0 * 2 ^ 9 := by rw [shr64_1, hs02, shr_pow2 _ 10 (by omega)]
  obtain ⟨_, v1, s4, hx1, hv1, hu1, wv1, B1, ws4⟩ :=
    k2_lane_step s3 10#usize 18#u32 sum1 s03 (by decide) (by decide) (by rw [ws3, ws2, ws1]; simpa using hB 10 (by omega)) hsum1 (by rw [hs03]; exact hs0_b 9 (by omega))
  set s04 := U64.wrapping_shr s03 1#u32
  have hs04 : s04.val = sum0 * 2 ^ 8 := by rw [shr64_1, hs03, shr_pow2 _ 9 (by omega)]
  obtain ⟨_, v0, s5, hx0, hv0, hu0, wv0, B0, ws5⟩ :=
    k2_lane_step s4 9#usize 16#u32 sum1 s04 (by decide) (by decide) (by rw [ws4, ws3, ws2, ws1]; simpa using hB 9 (by omega)) hsum1 (by rw [hs04]; exact hs0_b 8 (by omega))
  rw [hs0] at wv4; rw [hs01, ws1] at wv3; rw [hs02, ws2, ws1] at wv2
  rw [hs03, ws3, ws2, ws1] at wv1; rw [hs04, ws4, ws3, ws2, ws1] at wv0
  have c13 : (13#usize).val = 13 := rfl; have c12 : (12#usize).val = 12 := rfl
  have c11 : (11#usize).val = 11 := rfl; have c10 : (10#usize).val = 10 := rfl; have c9 : (9#usize).val = 9 := rfl
  simp only [c13, c12, c11, c10, c9,
    show (12 : ℕ) ≠ 13 by decide, show (11 : ℕ) ≠ 12 by decide, show (11 : ℕ) ≠ 13 by decide,
    show (10 : ℕ) ≠ 11 by decide, show (10 : ℕ) ≠ 12 by decide, show (10 : ℕ) ≠ 13 by decide,
    show (9 : ℕ) ≠ 10 by decide, show (9 : ℕ) ≠ 11 by decide, show (9 : ℕ) ≠ 12 by decide,
    show (9 : ℕ) ≠ 13 by decide, ↓reduceIte] at wv3 wv2 wv1 wv0
  obtain ⟨hr, hw⟩ := rw5_ok v4 v3 v2 v1 v0 B4 B3 B2 B1 B0
  refine ⟨core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v4 v3) v2) v1) v0,
    core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (U64.wrapping_shl v4 4#u32) (U64.wrapping_shl v3 3#u32)) (U64.wrapping_shl v2 2#u32)) (U64.wrapping_shl v1 1#u32)) v0,
    s5, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s01, s02, s03, s04] at hv3 hv2 hv1 hv0
    unfold poseidon2.k2_g2
    simp only [p64_ok, hx4, hv4, hu4, hx3, hv3, hu3, hx2, hv2, hu2, hx1, hv1, hu1, hx0, hv0, hu0, lift, bind_ok]
  · intro k hk1 hk2; interval_cases k <;> (rw [ws5, ws4, ws3, ws2, ws1]; simp [c13, c12, c11, c10, c9, k2Val, wv4, wv3, wv2, wv1, wv0])
  · intro k hk; rw [ws5, ws4, ws3, ws2, ws1, c13, c12, c11, c10, c9]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hr, restN_5 (lane s5) 9]; simp only [ws5, ws4, ws3, ws2, ws1, c13, c12, c11, c10, c9]; simp
  · rw [hw, weightN_5 (lane s5) 9]; simp only [ws5, ws4, ws3, ws2, ws1, c13, c12, c11, c10, c9]; simp

private theorem k2_g1_ok (s : Lanes) (s0 sum1 : U64) (sum0 : ℕ)
    (hB : ∀ k < 24, lane s k < p) (hsum0 : sum0 < p) (hsum1 : sum1.val < p)
    (hs0 : s0.val = sum0 * 2 ^ 7) :
    ∃ r w s', poseidon2.k2_g1 s s0 sum1 = .ok ((r, w), s') ∧ ChunkSpec s s' 5 9 sum0 sum1.val r w := by
  have hs0_b : ∀ m ≤ 22, sum0 * 2 ^ m < p * 2 ^ 22 := fun m hm =>
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsum0 (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) hm))
  obtain ⟨_, v3, s1, hx3, hv3, hu3, wv3, B3, ws1⟩ :=
    k2_lane_step s 8#usize 14#u32 sum1 s0 (by decide) (by decide) (hB 8 (by omega)) hsum1 (by rw [hs0]; exact hs0_b 7 (by omega))
  set s01 := U64.wrapping_shr s0 1#u32
  have hs01 : s01.val = sum0 * 2 ^ 6 := by rw [shr64_1, hs0, shr_pow2 _ 7 (by omega)]
  obtain ⟨_, v2, s2, hx2, hv2, hu2, wv2, B2, ws2⟩ :=
    k2_lane_step s1 7#usize 12#u32 sum1 s01 (by decide) (by decide) (by rw [ws1]; simpa using hB 7 (by omega)) hsum1 (by rw [hs01]; exact hs0_b 6 (by omega))
  set s02 := U64.wrapping_shr s01 1#u32
  have hs02 : s02.val = sum0 * 2 ^ 5 := by rw [shr64_1, hs01, shr_pow2 _ 6 (by omega)]
  obtain ⟨_, v1, s3, hx1, hv1, hu1, wv1, B1, ws3⟩ :=
    k2_lane_step s2 6#usize 10#u32 sum1 s02 (by decide) (by decide) (by rw [ws2, ws1]; simpa using hB 6 (by omega)) hsum1 (by rw [hs02]; exact hs0_b 5 (by omega))
  set s03 := U64.wrapping_shr s02 1#u32
  have hs03 : s03.val = sum0 * 2 ^ 4 := by rw [shr64_1, hs02, shr_pow2 _ 5 (by omega)]
  obtain ⟨_, v0, s4, hx0, hv0, hu0, wv0, B0, ws4⟩ :=
    k2_lane_step s3 5#usize 8#u32 sum1 s03 (by decide) (by decide) (by rw [ws3, ws2, ws1]; simpa using hB 5 (by omega)) hsum1 (by rw [hs03]; exact hs0_b 4 (by omega))
  rw [hs0] at wv3; rw [hs01, ws1] at wv2; rw [hs02, ws2, ws1] at wv1; rw [hs03, ws3, ws2, ws1] at wv0
  have c8 : (8#usize).val = 8 := rfl; have c7 : (7#usize).val = 7 := rfl
  have c6 : (6#usize).val = 6 := rfl; have c5 : (5#usize).val = 5 := rfl
  simp only [c8, c7, c6, c5,
    show (7 : ℕ) ≠ 8 by decide, show (6 : ℕ) ≠ 7 by decide, show (6 : ℕ) ≠ 8 by decide,
    show (5 : ℕ) ≠ 6 by decide, show (5 : ℕ) ≠ 7 by decide, show (5 : ℕ) ≠ 8 by decide, ↓reduceIte] at wv2 wv1 wv0
  obtain ⟨hr, hw⟩ := rw4_ok v3 v2 v1 v0 B3 B2 B1 B0
  refine ⟨core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v3 v2) v1) v0,
    core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (U64.wrapping_shl v3 3#u32) (U64.wrapping_shl v2 2#u32)) (U64.wrapping_shl v1 1#u32)) v0,
    s4, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s01, s02, s03] at hv2 hv1 hv0
    unfold poseidon2.k2_g1
    simp only [p64_ok, hx3, hv3, hu3, hx2, hv2, hu2, hx1, hv1, hu1, hx0, hv0, hu0, lift, bind_ok]
  · intro k hk1 hk2; interval_cases k <;> (rw [ws4, ws3, ws2, ws1]; simp [c8, c7, c6, c5, k2Val, wv3, wv2, wv1, wv0])
  · intro k hk; rw [ws4, ws3, ws2, ws1, c8, c7, c6, c5]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hr, restN_4 (lane s4) 5]; simp only [ws4, ws3, ws2, ws1, c8, c7, c6, c5]; simp
  · rw [hw, weightN_4 (lane s4) 5]; simp only [ws4, ws3, ws2, ws1, c8, c7, c6, c5]; simp

private theorem k2_g0_ok (s : Lanes) (s0 sum1 : U64) (sum0 : ℕ)
    (hB : ∀ k < 24, lane s k < p) (hsum0 : sum0 < p) (hsum1 : sum1.val < p)
    (hs0 : s0.val = sum0 * 2 ^ 3) :
    ∃ r w s', poseidon2.k2_g0 s s0 sum1 = .ok ((r, w), s') ∧ ChunkSpec s s' 1 5 sum0 sum1.val r w := by
  have hs0_b : ∀ m ≤ 22, sum0 * 2 ^ m < p * 2 ^ 22 := fun m hm =>
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsum0 (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) hm))
  obtain ⟨_, v3, s1, hx3, hv3, hu3, wv3, B3, ws1⟩ :=
    k2_lane_step s 4#usize 6#u32 sum1 s0 (by decide) (by decide) (hB 4 (by omega)) hsum1 (by rw [hs0]; exact hs0_b 3 (by omega))
  set s01 := U64.wrapping_shr s0 1#u32
  have hs01 : s01.val = sum0 * 2 ^ 2 := by rw [shr64_1, hs0, shr_pow2 _ 3 (by omega)]
  obtain ⟨_, v2, s2, hx2, hv2, hu2, wv2, B2, ws2⟩ :=
    k2_lane_step s1 3#usize 4#u32 sum1 s01 (by decide) (by decide) (by rw [ws1]; simpa using hB 3 (by omega)) hsum1 (by rw [hs01]; exact hs0_b 2 (by omega))
  set s02 := U64.wrapping_shr s01 1#u32
  have hs02 : s02.val = sum0 * 2 ^ 1 := by rw [shr64_1, hs01, shr_pow2 _ 2 (by omega)]
  obtain ⟨_, v1, s3, hx1, hv1, hu1, wv1, B1, ws3⟩ :=
    k2_lane_step s2 2#usize 2#u32 sum1 s02 (by decide) (by decide) (by rw [ws2, ws1]; simpa using hB 2 (by omega)) hsum1 (by rw [hs02]; exact hs0_b 1 (by omega))
  set s03 := U64.wrapping_shr s02 1#u32
  have hs03 : s03.val = sum0 * 2 ^ 0 := by rw [shr64_1, hs02, shr_pow2 _ 1 (by omega)]
  obtain ⟨_, v0, s4, hx0, hv0, hu0, wv0, B0, ws4⟩ :=
    k2_lane_step s3 1#usize 0#u32 sum1 s03 (by decide) (by decide) (by rw [ws3, ws2, ws1]; simpa using hB 1 (by omega)) hsum1 (by rw [hs03]; exact hs0_b 0 (by omega))
  rw [hs0] at wv3; rw [hs01, ws1] at wv2; rw [hs02, ws2, ws1] at wv1; rw [hs03, ws3, ws2, ws1] at wv0
  have c4 : (4#usize).val = 4 := rfl; have c3 : (3#usize).val = 3 := rfl
  have c2 : (2#usize).val = 2 := rfl; have c1 : (1#usize).val = 1 := rfl
  simp only [c4, c3, c2, c1,
    show (3 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
    show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 4 by decide, ↓reduceIte] at wv2 wv1 wv0
  obtain ⟨hr, hw⟩ := rw4_ok v3 v2 v1 v0 B3 B2 B1 B0
  refine ⟨core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v3 v2) v1) v0,
    core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (U64.wrapping_shl v3 3#u32) (U64.wrapping_shl v2 2#u32)) (U64.wrapping_shl v1 1#u32)) v0,
    s4, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s01, s02, s03] at hv2 hv1 hv0
    unfold poseidon2.k2_g0
    simp only [p64_ok, hx3, hv3, hu3, hx2, hv2, hu2, hx1, hv1, hu1, hx0, hv0, hu0, lift, bind_ok]
  · intro k hk1 hk2; interval_cases k <;> (rw [ws4, ws3, ws2, ws1]; simp [c4, c3, c2, c1, k2Val, wv3, wv2, wv1, wv0])
  · intro k hk; rw [ws4, ws3, ws2, ws1, c4, c3, c2, c1]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hr, restN_4 (lane s4) 1]; simp only [ws4, ws3, ws2, ws1, c4, c3, c2, c1]; simp
  · rw [hw, weightN_4 (lane s4) 1]; simp only [ws4, ws3, ws2, ws1, c4, c3, c2, c1]; simp

private theorem restN_split (f : ℕ → ℕ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    restN f a c = restN f a b + restN f b c := by
  unfold restN
  have h1 : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have h2 : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  rw [h1, Finset.sum_union h2]

private theorem weightN_split (f : ℕ → ℕ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    weightN f a c = weightN f b c * 2 ^ (b - a) + weightN f a b := by
  unfold weightN
  have h1 : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have h2 : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  rw [h1, Finset.sum_union h2, add_comm]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 := (Finset.mem_Ico.mp hj).1
  rw [mul_assoc, ← pow_add, show (j - b) + (b - a) = j - a by omega]

theorem partial_k2_lanes_ok (s : Lanes) (sum0 sum1 : U64)
    (hB : ∀ k < 24, lane s k < p) (hsum0 : sum0.val < p) (hsum1 : sum1.val < p) :
    ∃ rest w s', poseidon2.partial_k2_lanes s sum0 sum1 = .ok ((rest, w), s') ∧
      lane s' 0 = lane s 0 ∧
      (∀ k, 1 ≤ k → k < 24 → lane s' k = k2Val s sum0.val sum1.val k) ∧
      rest.val = restN (lane s') 1 24 ∧ w.val = weightN (lane s') 1 24 := by
  have hp : p = 2147483647 := rfl
  have hsh : ∀ m : U32, m.val ≤ 22 → (U64.wrapping_shl sum0 m).val = sum0.val * 2 ^ m.val := by
    intro m hm
    have B : sum0.val * 2 ^ m.val < 2 ^ 64 :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsum0 (Nat.two_pow_pos _))
        (le_trans (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) hm)) (by decide))
    exact shl64 (by omega) B
  obtain ⟨r4, w4, s1, hg4, c4_in, c4_out, vr4, vw4⟩ :=
    k2_g4_ok s (U64.wrapping_shl sum0 22#u32) sum1 sum0.val hB hsum0 hsum1 (hsh 22#u32 (by decide))
  have B1 : ∀ k < 24, lane s1 k < p := fun k hk => by
    by_cases h1 : 19 ≤ k
    · rw [c4_in k h1 hk]; exact k2Val_lt _ _ _ _
    · rw [c4_out k (Or.inl (by omega))]; exact hB k hk
  obtain ⟨r3, w3, s2, hg3, c3_in, c3_out, vr3, vw3⟩ :=
    k2_g3_ok s1 (U64.wrapping_shl sum0 17#u32) sum1 sum0.val B1 hsum0 hsum1 (hsh 17#u32 (by decide))
  have B2 : ∀ k < 24, lane s2 k < p := fun k hk => by
    by_cases h1 : 14 ≤ k ∧ k < 19
    · rw [c3_in k h1.1 h1.2]; exact k2Val_lt _ _ _ _
    · rw [c3_out k (by omega)]; exact B1 k hk
  obtain ⟨r2, w2, s3, hg2, c2_in, c2_out, vr2, vw2⟩ :=
    k2_g2_ok s2 (U64.wrapping_shl sum0 12#u32) sum1 sum0.val B2 hsum0 hsum1 (hsh 12#u32 (by decide))
  have B3 : ∀ k < 24, lane s3 k < p := fun k hk => by
    by_cases h1 : 9 ≤ k ∧ k < 14
    · rw [c2_in k h1.1 h1.2]; exact k2Val_lt _ _ _ _
    · rw [c2_out k (by omega)]; exact B2 k hk
  obtain ⟨r1, w1, s4, hg1, c1_in, c1_out, vr1, vw1⟩ :=
    k2_g1_ok s3 (U64.wrapping_shl sum0 7#u32) sum1 sum0.val B3 hsum0 hsum1 (hsh 7#u32 (by decide))
  have B4 : ∀ k < 24, lane s4 k < p := fun k hk => by
    by_cases h1 : 5 ≤ k ∧ k < 9
    · rw [c1_in k h1.1 h1.2]; exact k2Val_lt _ _ _ _
    · rw [c1_out k (by omega)]; exact B3 k hk
  obtain ⟨r0, w0, s5, hg0, c0_in, c0_out, vr0, vw0⟩ :=
    k2_g0_ok s4 (U64.wrapping_shl sum0 3#u32) sum1 sum0.val B4 hsum0 hsum1 (hsh 3#u32 (by decide))
  have hs5_0 : lane s5 0 = lane s 0 := by
    rw [c0_out 0 (by omega), c1_out 0 (by omega), c2_out 0 (by omega), c3_out 0 (by omega), c4_out 0 (by omega)]
  have hs5_k : ∀ k, 1 ≤ k → k < 24 → lane s5 k = k2Val s sum0.val sum1.val k := by
    intro k hk1 hk2
    by_cases h0 : k < 5
    · rw [c0_in k hk1 h0]; unfold k2Val
      rw [c1_out k (by omega), c2_out k (by omega), c3_out k (by omega), c4_out k (by omega)]
    · rw [c0_out k (by omega)]
      by_cases h1 : k < 9
      · rw [c1_in k (by omega) h1]; unfold k2Val
        rw [c2_out k (by omega), c3_out k (by omega), c4_out k (by omega)]
      · rw [c1_out k (by omega)]
        by_cases h2 : k < 14
        · rw [c2_in k (by omega) h2]; unfold k2Val
          rw [c3_out k (by omega), c4_out k (by omega)]
        · rw [c2_out k (by omega)]
          by_cases h3 : k < 19
          · rw [c3_in k (by omega) h3]; unfold k2Val
            rw [c4_out k (by omega)]
          · rw [c3_out k (by omega), c4_in k (by omega) hk2]
  have hs5_b : ∀ k, 1 ≤ k → k < 24 → lane s5 k < p := fun k hk1 hk2 => by
    rw [hs5_k k hk1 hk2]; exact k2Val_lt _ _ _ _
  have hr4' : r4.val = restN (lane s5) 19 24 := by
    rw [vr4]; unfold restN; refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    rw [c0_out k (by omega), c1_out k (by omega), c2_out k (by omega), c3_out k (by omega)]
  have hr3' : r3.val = restN (lane s5) 14 19 := by
    rw [vr3]; unfold restN; refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    rw [c0_out k (by omega), c1_out k (by omega), c2_out k (by omega)]
  have hr2' : r2.val = restN (lane s5) 9 14 := by
    rw [vr2]; unfold restN; refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    rw [c0_out k (by omega), c1_out k (by omega)]
  have hr1' : r1.val = restN (lane s5) 5 9 := by
    rw [vr1]; unfold restN; refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    rw [c0_out k (by omega)]
  have hw4' : w4.val = weightN (lane s5) 19 24 := by
    rw [vw4]; unfold weightN; refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    rw [c0_out k (by omega), c1_out k (by omega), c2_out k (by omega), c3_out k (by omega)]
  have hw3' : w3.val = weightN (lane s5) 14 19 := by
    rw [vw3]; unfold weightN; refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    rw [c0_out k (by omega), c1_out k (by omega), c2_out k (by omega)]
  have hw2' : w2.val = weightN (lane s5) 9 14 := by
    rw [vw2]; unfold weightN; refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    rw [c0_out k (by omega), c1_out k (by omega)]
  have hw1' : w1.val = weightN (lane s5) 5 9 := by
    rw [vw1]; unfold weightN; refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    rw [c0_out k (by omega)]
  have Br4 : r4.val ≤ 5 * p := by rw [hr4']; exact restN_lt _ 19 24 (fun k h1 h2 => hs5_b k (by omega) h2)
  have Br3 : r3.val ≤ 5 * p := by rw [hr3']; exact restN_lt _ 14 19 (fun k h1 h2 => hs5_b k (by omega) (by omega))
  have Br2 : r2.val ≤ 5 * p := by rw [hr2']; exact restN_lt _ 9 14 (fun k h1 h2 => hs5_b k (by omega) (by omega))
  have Br1 : r1.val ≤ 4 * p := by rw [hr1']; exact restN_lt _ 5 9 (fun k h1 h2 => hs5_b k (by omega) (by omega))
  have Br0 : r0.val ≤ 4 * p := by rw [vr0]; exact restN_lt _ 1 5 (fun k h1 h2 => hs5_b k h1 (by omega))
  have Bw4 : w4.val ≤ 32 * p := by rw [hw4']; exact weightN_lt _ 19 24 (fun k h1 h2 => hs5_b k (by omega) h2)
  have Bw3 : w3.val ≤ 32 * p := by rw [hw3']; exact weightN_lt _ 14 19 (fun k h1 h2 => hs5_b k (by omega) (by omega))
  have Bw2 : w2.val ≤ 32 * p := by rw [hw2']; exact weightN_lt _ 9 14 (fun k h1 h2 => hs5_b k (by omega) (by omega))
  have Bw1 : w1.val ≤ 16 * p := by rw [hw1']; exact weightN_lt _ 5 9 (fun k h1 h2 => hs5_b k (by omega) (by omega))
  have Bw0 : w0.val ≤ 16 * p := by rw [vw0]; exact weightN_lt _ 1 5 (fun k h1 h2 => hs5_b k h1 (by omega))
  -- rest sum
  have ra1 := add64 (a := r4) (b := r3) (by omega)
  have ra2 := add64 (a := core.num.U64.wrapping_add r4 r3) (b := r2) (by rw [ra1]; omega)
  have ra3 := add64 (a := core.num.U64.wrapping_add (core.num.U64.wrapping_add r4 r3) r2) (b := r1) (by rw [ra2, ra1]; omega)
  have ra4 := add64 (a := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add r4 r3) r2) r1) (b := r0) (by rw [ra3, ra2, ra1]; omega)
  -- w Horner combination
  have ws1' : (U64.wrapping_shl w4 5#u32).val = w4.val * 32 := shl64 (by decide) (by change w4.val * 32 < _; omega)
  have wa1 := add64 (a := U64.wrapping_shl w4 5#u32) (b := w3) (by rw [ws1']; omega)
  have ws2' : (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl w4 5#u32) w3) 5#u32).val = (w4.val * 32 + w3.val) * 32 := by
    have h := shl64 (a := core.num.U64.wrapping_add (U64.wrapping_shl w4 5#u32) w3) (n := 5#u32) (by decide)
      (by change _ * 32 < 2 ^ 64; rw [wa1, ws1']; omega)
    rw [h, wa1, ws1']; rfl
  have wa2 := add64 (a := U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl w4 5#u32) w3) 5#u32) (b := w2) (by rw [ws2']; omega)
  have ws3' : (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl w4 5#u32) w3) 5#u32) w2) 4#u32).val =
      ((w4.val * 32 + w3.val) * 32 + w2.val) * 16 := by
    have h := shl64 (a := core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl w4 5#u32) w3) 5#u32) w2) (n := 4#u32) (by decide)
      (by change _ * 16 < 2 ^ 64; rw [wa2, ws2']; omega)
    rw [h, wa2, ws2']; rfl
  have wa3 := add64 (a := U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl w4 5#u32) w3) 5#u32) w2) 4#u32) (b := w1) (by rw [ws3']; omega)
  have ws4' : (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl w4 5#u32) w3) 5#u32) w2) 4#u32) w1) 4#u32).val =
      (((w4.val * 32 + w3.val) * 32 + w2.val) * 16 + w1.val) * 16 := by
    have h := shl64 (a := core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl w4 5#u32) w3) 5#u32) w2) 4#u32) w1) (n := 4#u32) (by decide)
      (by change _ * 16 < 2 ^ 64; rw [wa3, ws3']; omega)
    rw [h, wa3, ws3']; rfl
  have wa4 := add64 (a := U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl w4 5#u32) w3) 5#u32) w2) 4#u32) w1) 4#u32) (b := w0) (by rw [ws4']; omega)
  refine ⟨core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add r4 r3) r2) r1) r0,
    core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl (core.num.U64.wrapping_add (U64.wrapping_shl w4 5#u32) w3) 5#u32) w2) 4#u32) w1) 4#u32) w0,
    s5, ?_, hs5_0, hs5_k, ?_, ?_⟩
  · unfold poseidon2.partial_k2_lanes
    simp only [hg4, hg3, hg2, hg1, hg0, lift, bind_ok, uncurry_pair]
  · rw [ra4, ra3, ra2, ra1, hr4', hr3', hr2', hr1', vr0]
    rw [restN_split (lane s5) 1 5 24 (by omega) (by omega),
      restN_split (lane s5) 5 9 24 (by omega) (by omega),
      restN_split (lane s5) 9 14 24 (by omega) (by omega),
      restN_split (lane s5) 14 19 24 (by omega) (by omega)]
    ring
  · rw [wa4, ws4', hw4', hw3', hw2', hw1', vw0]
    rw [weightN_split (lane s5) 1 5 24 (by omega) (by omega),
      weightN_split (lane s5) 5 9 24 (by omega) (by omega),
      weightN_split (lane s5) 9 14 24 (by omega) (by omega),
      weightN_split (lane s5) 14 19 24 (by omega) (by omega)]
    ring

theorem partial_k2_last_ok (s : Lanes) (sum0 sum1 : U64)
    (hB : ∀ k < 24, lane s k < p) (hsum0 : sum0.val < p) (hsum1 : sum1.val < p) :
    ∃ s', poseidon2.partial_k2_last s sum0 sum1 = .ok s' ∧
      lane s' 0 = lane s 0 ∧
      ∀ k, 1 ≤ k → k < 24 → lane s' k = k2Val s sum0.val sum1.val k := by
  have hp : p = 2147483647 := rfl
  have hs0_b : ∀ m ≤ 22, sum0.val * 2 ^ m < p * 2 ^ 22 := fun m hm =>
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsum0 (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) hm))
  have hs0_init : (U64.wrapping_shl sum0 22#u32).val = sum0.val * 2 ^ 22 :=
    shl64 (by decide) (by change sum0.val * 2 ^ 22 < _; have := hs0_b 22 (by omega); omega)
  -- Loop 0: i = 23 down to 17, sh2 = 2*(i - 1) - 31
  obtain ⟨s1, s0_mid, hloop0, hl0_hi, hl0_lo, hs0_mid⟩ :
      ∃ s1 s0_mid, poseidon2.partial_k2_last_loop0 s sum1 (U64.wrapping_shl sum0 22#u32) 23#usize 13#u64 = .ok (s1, s0_mid) ∧
        (∀ k, 17 ≤ k → k < 24 → lane s1 k = k2Val s sum0.val sum1.val k) ∧
        (∀ k < 17, lane s1 k = lane s k) ∧
        s0_mid.val = sum0.val * 2 ^ 15 := by
    unfold poseidon2.partial_k2_last_loop0
    suffices hL : ∃ y, loop
        (fun (x : Lanes × U64 × Usize × U64) => poseidon2.partial_k2_last_loop0.body sum1 x.1 x.2.1 x.2.2.1 x.2.2.2)
        (s, U64.wrapping_shl sum0 22#u32, 23#usize, 13#u64) = .ok y ∧
        (∀ k, 17 ≤ k → k < 24 → lane y.1 k = k2Val s sum0.val sum1.val k) ∧
        (∀ k < 17, lane y.1 k = lane s k) ∧ y.2.val = sum0.val * 2 ^ 15 by
      obtain ⟨⟨s1, s0_mid⟩, hl, hQ⟩ := hL
      exact ⟨s1, s0_mid, hl, hQ.1, hQ.2.1, hQ.2.2⟩
    refine loop_spec
      (fun (x : Lanes × U64 × Usize × U64) => poseidon2.partial_k2_last_loop0.body sum1 x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun n x => x.2.2.1.val = 16 + n ∧ n ≤ 7 ∧
        x.2.1.val = sum0.val * 2 ^ (15 + n) ∧
        (n > 0 → x.2.2.2.val = 2 * n - 1) ∧
        (∀ k, 16 + n < k → k < 24 → lane x.1 k = k2Val s sum0.val sum1.val k) ∧
        (∀ k ≤ 16 + n, lane x.1 k = lane s k))
      (fun y => (∀ k, 17 ≤ k → k < 24 → lane y.1 k = k2Val s sum0.val sum1.val k) ∧
        (∀ k < 17, lane y.1 k = lane s k) ∧ y.2.val = sum0.val * 2 ^ 15)
      ?_ ?_ 7 (s, U64.wrapping_shl sum0 22#u32, 23#usize, 13#u64)
      ⟨rfl, by omega, hs0_init, fun _ => rfl, fun k h1 h2 => by omega, fun _ _ => rfl⟩
    · rintro n ⟨u, s0c, i, sh2⟩ ⟨hi, hn, hs0c, hsh2, hhi, hlo⟩
      dsimp only at hi hn hs0c hsh2 hhi hlo ⊢
      have hge : i ≥ 17#usize := by change 17 ≤ i.val; omega
      have hsh2_v : sh2.val = 2 * n + 1 := by have := hsh2 (by omega); omega
      have hcast : (UScalar.cast .U32 sh2).val = 2 * n + 1 := by rw [cast32 (by omega), hsh2_v]
      have hmod : (2 * (i.val - 1)) % 31 = 2 * n + 1 := by omega
      obtain ⟨_, v, u', hx, hv, hu, wv, _, wu⟩ :=
        k2_lane_step u i (UScalar.cast .U32 sh2) sum1 s0c (by omega) (by rw [hcast]; omega)
          (by rw [hlo _ (by omega)]; exact hB i.val (by omega)) hsum1
          (by rw [hs0c]; exact hs0_b (15 + (n + 1)) (by omega))
      unfold poseidon2.partial_k2_last_loop0.body
      simp only [hge, ↓reduceIte, p64_ok, hx, lift, bind_ok]
      rw [show core.num.U64.wrapping_shl = U64.wrapping_shl from rfl, hv, bind_ok, hu, bind_ok]
      have hi' : (core.num.Usize.wrapping_sub i 1#usize).val = 16 + n := by
        rw [subU (by change 1 ≤ i.val; omega)]; change i.val - 1 = _; omega
      have hs0' : (U64.wrapping_shr s0c 1#u32).val = sum0.val * 2 ^ (15 + n) := by
        rw [shr64_1, hs0c, shr_pow2 _ (15 + (n + 1)) (by omega)]; rfl
      refine ⟨_, rfl, hi', by omega, hs0', ?_, ?_, ?_⟩
      · intro hn0
        rw [sub64 (by change 2 ≤ sh2.val; omega)]; change sh2.val - 2 = _; omega
      · intro k hk1 hk2; dsimp only; rw [wu]
        by_cases heq : k = i.val
        · subst heq; rw [ite_eq_left rfl, wv, hlo _ (by omega), hcast, hs0c]
          unfold k2Val; rw [hmod, show i.val - 1 = 15 + (n + 1) by omega]
        · rw [ite_eq_right heq]; exact hhi k (by omega) hk2
      · intro k hk; dsimp only; rw [wu, ite_eq_right (by omega)]; exact hlo k (by omega)
    · rintro ⟨u, s0c, i, sh2⟩ ⟨hi, _, hs0c, _, hhi, hlo⟩
      dsimp only at hi hs0c hhi hlo ⊢
      have hge : ¬ i ≥ 17#usize := by change ¬ 17 ≤ i.val; omega
      unfold poseidon2.partial_k2_last_loop0.body
      simp only [hge, ↓reduceIte]
      exact ⟨_, rfl, fun k hk1 hk2 => hhi k (by omega) hk2, fun k hk => hlo k (by omega), by simpa using hs0c⟩
  -- Loop 1: i = 16 down to 1, sh2 = 2*(i - 1)
  obtain ⟨s2, hloop1, hl1_hi, hl1_lo⟩ :
      ∃ s2, poseidon2.partial_k2_last_loop1 s1 sum1 s0_mid 16#usize 30#u64 = .ok s2 ∧
        (∀ k, 1 ≤ k → k < 17 → lane s2 k = k2Val s sum0.val sum1.val k) ∧
        (∀ k, (k = 0 ∨ 17 ≤ k) → lane s2 k = lane s1 k) := by
    unfold poseidon2.partial_k2_last_loop1
    refine loop_spec
      (fun (x : Lanes × U64 × Usize × U64) => poseidon2.partial_k2_last_loop1.body sum1 x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun n x => x.2.2.1.val = n ∧ n ≤ 16 ∧
        (n > 0 → x.2.1.val = sum0.val * 2 ^ (n - 1)) ∧
        (n > 0 → x.2.2.2.val = 2 * (n - 1)) ∧
        (∀ k, n < k → k < 17 → lane x.1 k = k2Val s sum0.val sum1.val k) ∧
        (∀ k, (k ≤ n ∨ 17 ≤ k) → lane x.1 k = lane s1 k))
      (fun s2 => (∀ k, 1 ≤ k → k < 17 → lane s2 k = k2Val s sum0.val sum1.val k) ∧
        (∀ k, (k = 0 ∨ 17 ≤ k) → lane s2 k = lane s1 k))
      ?_ ?_ 16 (s1, s0_mid, 16#usize, 30#u64)
      ⟨rfl, by omega, fun _ => hs0_mid, fun _ => rfl, fun k h1 h2 => by omega, fun _ _ => rfl⟩
    · rintro n ⟨u, s0c, i, sh2⟩ ⟨hi, hn, hs0c, hsh2, hhi, hlo⟩
      dsimp only at hi hn hs0c hsh2 hhi hlo ⊢
      have hge : i ≥ 1#usize := by change 1 ≤ i.val; omega
      have hs0c_v : s0c.val = sum0.val * 2 ^ n := by have := hs0c (by omega); simpa using this
      have hsh2_v : sh2.val = 2 * n := by have := hsh2 (by omega); simpa using this
      have hcast : (UScalar.cast .U32 sh2).val = 2 * n := by rw [cast32 (by omega), hsh2_v]
      have hmod : (2 * (i.val - 1)) % 31 = 2 * n := by omega
      have hu_i : lane u i.val = lane s i.val := by
        rw [hlo i.val (Or.inl (by omega)), hl0_lo i.val (by omega)]
      obtain ⟨_, v, u', hx, hv, hu, wv, _, wu⟩ :=
        k2_lane_step u i (UScalar.cast .U32 sh2) sum1 s0c (by omega) (by rw [hcast]; omega)
          (by rw [hu_i]; exact hB i.val (by omega)) hsum1
          (by rw [hs0c_v]; exact hs0_b n (by omega))
      unfold poseidon2.partial_k2_last_loop1.body
      simp only [hge, ↓reduceIte, p64_ok, hx, lift, bind_ok]
      rw [show core.num.U64.wrapping_shl = U64.wrapping_shl from rfl, hv, bind_ok, hu, bind_ok]
      have hi' : (core.num.Usize.wrapping_sub i 1#usize).val = n := by
        rw [subU (by change 1 ≤ i.val; omega)]; change i.val - 1 = _; omega
      refine ⟨_, rfl, hi', by omega, ?_, ?_, ?_, ?_⟩
      · intro hn0; rw [shr64_1, hs0c_v, shr_pow2 _ n (by omega)]
      · intro hn0; rw [sub64 (by change 2 ≤ sh2.val; omega)]; change sh2.val - 2 = _; omega
      · intro k hk1 hk2; dsimp only; rw [wu]
        by_cases heq : k = i.val
        · subst heq; rw [ite_eq_left rfl, wv, hu_i, hcast, hs0c_v]
          unfold k2Val; rw [hmod, show i.val - 1 = n by omega]
        · rw [ite_eq_right heq]; exact hhi k (by omega) hk2
      · intro k hk; dsimp only; rw [wu, ite_eq_right (by omega)]; exact hlo k (by omega)
    · rintro ⟨u, s0c, i, sh2⟩ ⟨hi, _, _, _, hhi, hlo⟩
      dsimp only at hi hhi hlo ⊢
      have hge : ¬ i ≥ 1#usize := by change ¬ 1 ≤ i.val; omega
      unfold poseidon2.partial_k2_last_loop1.body
      simp only [hge, ↓reduceIte]
      exact ⟨u, rfl, fun k hk1 hk2 => hhi k (by omega) hk2, fun k hk => hlo k (by omega)⟩
  refine ⟨s2, ?_, ?_, ?_⟩
  · unfold poseidon2.partial_k2_last; simp only [lift, bind_ok, hloop0]; exact hloop1
  · rw [hl1_lo 0 (Or.inl rfl), hl0_lo 0 (by omega)]
  · intro k hk1 hk2
    by_cases h17 : k < 17
    · exact hl1_hi k hk1 h17
    · rw [hl1_lo k (Or.inr (by omega))]; exact hl0_hi k (by omega) hk2

theorem internal_lt : ∀ r < 22, (poseidon2.INTERNAL.val.getD r 0#u32).val < p := by
  intro r hr; unfold poseidon2.INTERNAL; interval_cases r <;> decide

theorem final0_lt : ∀ k < 24, con (poseidon2.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) k < p := by
  intro k hk; unfold con poseidon2.FINAL; interval_cases k <;> decide

/-- One K = 2 lane-0 + scalar step (shared by `partial_rounds_k2_loop.body` and the final pair). -/
private theorem k2_pair_scalars {s : Lanes} {rest0 w0 s0 : U64} {z : ℕ → F} {r : ℕ}
    (hr : r + 1 < 22) (hB : ∀ k < 24, lane s k < p) (hR : Rep s z)
    (hs0 : s0.val = lane s 0) (hrest : rest0.val = restN (lane s) 1 24)
    (hw : w0.val = weightN (lane s) 1 24) :
    let rc0 := poseidon2.INTERNAL.val.getD r 0#u32
    let rc1 := poseidon2.INTERNAL.val.getD (r + 1) 0#u32
    let z2 := partialRound (internalC (r + 1)) (partialRound (internalC r) z)
    ∃ x0 sum0 s0_mid x1 sum1 s0_new : U64,
      poseidon2.sbox_small (core.num.U64.wrapping_add s0 (UScalar.cast .U64 rc0)) = .ok x0 ∧
      ((core.num.U64.wrapping_add rest0 x0) % pU : Result U64) = .ok sum0 ∧
      ((core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest0 pU) x0) % pU : Result U64) = .ok s0_mid ∧
      poseidon2.sbox_small (core.num.U64.wrapping_add s0_mid (UScalar.cast .U64 rc1)) = .ok x1 ∧
      ((core.num.U64.wrapping_add (core.num.U64.wrapping_add w0 (core.num.U64.wrapping_mul sum0 23#u64)) x1) % pU : Result U64) = .ok sum1 ∧
      ((core.num.U64.wrapping_sub (core.num.U64.wrapping_add (core.num.U64.wrapping_add w0 (core.num.U64.wrapping_mul sum0 23#u64)) pU) x1) % pU : Result U64) = .ok s0_new ∧
      sum0.val < p ∧ sum1.val < p ∧ s0_new.val < p ∧
      (s0_new.val : F) = z2 0 ∧
      ∀ k, 1 ≤ k → k < 24 → (k2Val s sum0.val sum1.val k : F) = z2 k := by
  intro rc0 rc1 z2
  have hp : p = 2147483647 := rfl
  have Brc0 : rc0.val < p := internal_lt r (by omega)
  have Brc1 : rc1.val < p := internal_lt (r + 1) (by omega)
  have Bs0 : s0.val < p := by rw [hs0]; exact hB 0 (by omega)
  have B_rest0 : rest0.val ≤ 23 * p := by
    rw [hrest]; exact restN_lt _ 1 24 (fun k _ hk => hB k hk)
  have B_w0 : w0.val ≤ 2 ^ 23 * p := by
    rw [hw]; exact weightN_lt _ 1 24 (fun k _ hk => hB k hk)
  have hrest0_F : (rest0.val : F) = ∑ j ∈ Finset.Ico 1 24, z j := by
    rw [hrest]; unfold restN; rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun j hj => hR j (Finset.mem_Ico.mp hj).2
  have hw0_F : (w0.val : F) = ∑ j ∈ Finset.Ico 1 24, z j * (2 : F) ^ (j - 1) := by
    rw [hw]; unfold weightN; rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.cast_mul, hR j (Finset.mem_Ico.mp hj).2]; push_cast; rfl
  have ha0 : (core.num.U64.wrapping_add s0 (UScalar.cast .U64 rc0)).val = s0.val + rc0.val := by
    rw [add64 (by rw [cast64]; omega), cast64]
  obtain ⟨x0, hx0, vx0⟩ := sbox_small_ok _ (by rw [ha0]; omega)
  rw [ha0] at vx0
  have Bx0 : x0.val < p := by rw [vx0]; exact Nat.mod_lt _ (by decide)
  have hx0_F : (x0.val : F) = (z 0 + internalC r) ^ 5 := by
    rw [vx0, cast_mod, Nat.cast_pow, Nat.cast_add, hs0, hR 0 (by omega)]; rfl
  have hs0_add : (core.num.U64.wrapping_add rest0 x0).val = rest0.val + x0.val := add64 (by omega)
  obtain ⟨sum0, hsum0, vsum0⟩ := modp (core.num.U64.wrapping_add rest0 x0)
  rw [hs0_add] at vsum0
  have Bsum0 : sum0.val < p := by rw [vsum0]; exact Nat.mod_lt _ (by decide)
  have hsum0_F : (sum0.val : F) = (∑ j ∈ Finset.Ico 1 24, z j) + (z 0 + internalC r) ^ 5 := by
    rw [vsum0, cast_mod, Nat.cast_add, hrest0_F, hx0_F]
  have hsub0_a : (core.num.U64.wrapping_add rest0 pU).val = rest0.val + p := by
    rw [add64 (by rw [p64_val]; omega), p64_val]
  have hsub0 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest0 pU) x0).val = rest0.val + p - x0.val := by
    rw [sub64 (by rw [hsub0_a]; omega), hsub0_a]
  obtain ⟨s0_mid, hs0_mid, vs0_mid⟩ := modp (core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest0 pU) x0)
  rw [hsub0] at vs0_mid
  have Bs0_mid : s0_mid.val < p := by rw [vs0_mid]; exact Nat.mod_lt _ (by decide)
  have hs0_mid_F : (s0_mid.val : F) = (∑ j ∈ Finset.Ico 1 24, z j) - (z 0 + internalC r) ^ 5 := by
    rw [vs0_mid, cast_mod, Nat.cast_sub (by omega), Nat.cast_add, hrest0_F, hx0_F, ZMod.natCast_self, add_zero]
  have ha1 : (core.num.U64.wrapping_add s0_mid (UScalar.cast .U64 rc1)).val = s0_mid.val + rc1.val := by
    rw [add64 (by rw [cast64]; omega), cast64]
  obtain ⟨x1, hx1, vx1⟩ := sbox_small_ok _ (by rw [ha1]; omega)
  rw [ha1] at vx1
  have Bx1 : x1.val < p := by rw [vx1]; exact Nat.mod_lt _ (by decide)
  have hx1_F : (x1.val : F) = (((∑ j ∈ Finset.Ico 1 24, z j) - (z 0 + internalC r) ^ 5) + internalC (r + 1)) ^ 5 := by
    rw [vx1, cast_mod, Nat.cast_pow, Nat.cast_add, hs0_mid_F]; rfl
  have hm23 : (core.num.U64.wrapping_mul sum0 23#u64).val = sum0.val * 23 :=
    mul64 (by change sum0.val * 23 < _; omega)
  have hrest1 : (core.num.U64.wrapping_add w0 (core.num.U64.wrapping_mul sum0 23#u64)).val = w0.val + sum0.val * 23 := by
    rw [add64 (by rw [hm23]; omega), hm23]
  set rest1U := core.num.U64.wrapping_add w0 (core.num.U64.wrapping_mul sum0 23#u64)
  have B_rest1 : rest1U.val ≤ 2 ^ 23 * p + 23 * p := by rw [hrest1]; omega
  have hrest1_F : (rest1U.val : F) =
      (∑ j ∈ Finset.Ico 1 24, z j * (2 : F) ^ (j - 1)) + 23 * ((∑ j ∈ Finset.Ico 1 24, z j) + (z 0 + internalC r) ^ 5) := by
    rw [hrest1, Nat.cast_add, Nat.cast_mul, hw0_F, hsum0_F]; push_cast; ring
  have hs1_add : (core.num.U64.wrapping_add rest1U x1).val = rest1U.val + x1.val := add64 (by omega)
  obtain ⟨sum1, hsum1, vsum1⟩ := modp (core.num.U64.wrapping_add rest1U x1)
  rw [hs1_add] at vsum1
  have Bsum1 : sum1.val < p := by rw [vsum1]; exact Nat.mod_lt _ (by decide)
  have hsum1_F : (sum1.val : F) = (rest1U.val : F) + (x1.val : F) := by
    rw [vsum1, cast_mod, Nat.cast_add]
  have hsub1_a : (core.num.U64.wrapping_add rest1U pU).val = rest1U.val + p := by
    rw [add64 (by rw [p64_val]; omega), p64_val]
  have hsub1 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest1U pU) x1).val = rest1U.val + p - x1.val := by
    rw [sub64 (by rw [hsub1_a]; omega), hsub1_a]
  obtain ⟨s0_new, hs0_new, vs0_new⟩ := modp (core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest1U pU) x1)
  rw [hsub1] at vs0_new
  have Bs0_new : s0_new.val < p := by rw [vs0_new]; exact Nat.mod_lt _ (by decide)
  have hs0_new_F : (s0_new.val : F) = (rest1U.val : F) - (x1.val : F) := by
    rw [vs0_new, cast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  have hpair := partialRound_two (internalC r) (internalC (r + 1)) z
  refine ⟨x0, sum0, s0_mid, x1, sum1, s0_new, hx0, hsum0, hs0_mid, hx1, hsum1, hs0_new,
    Bsum0, Bsum1, Bs0_new, ?_, ?_⟩
  · have h0 := hpair 0 (by omega); simp only [↓reduceIte] at h0
    rw [hs0_new_F, hrest1_F, hx1_F]; exact h0.symm
  · intro k hk1 hk2
    have hk := hpair k hk2; rw [ite_eq_right (by omega)] at hk
    unfold k2Val
    rw [cast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      hR k hk2, hsum1_F, hrest1_F, hx1_F, hsum0_F]
    push_cast; exact hk.symm

private theorem arr_idx_getD {α : Type} {n : Usize} (a : Array α n) (dflt : α) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i = .ok (a.val.getD i.val dflt) := by
  have hlen : a.val.length = n.val := a.property
  rw [index_ok a i hi, List.getD_eq_getElem _ _ (by omega)]

theorem partial_rounds_k2_rep {s : Lanes} {rest0 w0 : U64} {z : ℕ → F}
    (hB : ∀ k < 24, lane s k < p) (hR : Rep s z)
    (hrest : rest0.val = restN (lane s) 1 24) (hw : w0.val = weightN (lane s) 1 24) :
    ∃ s', poseidon2.partial_rounds_k2 s rest0 w0 = .ok s' ∧
      Rep s' (rounds (fun r => partialRound (internalC r)) 22 z) ∧
      ∀ k < 24, lane s' k < p := by
  obtain ⟨s0_init, hs0_init, vs0_init⟩ := idx s 0#usize (by decide)
  change s0_init.val = lane s 0 at vs0_init
  let stF := fun m => rounds (fun r => partialRound (internalC r)) m z
  -- Main loop: 10 pairs, r = 0, 2, ..., 18 -> finishes at r = 20
  obtain ⟨s1, rest1, w1, s01, hloop, hB1, hR1_0, hR1_hi, hrest1, hw1, Bs01⟩ :
      ∃ s1 rest1 w1 s01,
        poseidon2.partial_rounds_k2_loop s rest0 w0 s0_init 0#usize = .ok (s1, rest1, w1, s01) ∧
        (∀ k < 24, lane s1 k < p) ∧
        (s01.val : F) = stF 20 0 ∧
        (∀ k, 1 ≤ k → k < 24 → (lane s1 k : F) = stF 20 k) ∧
        rest1.val = restN (lane s1) 1 24 ∧
        w1.val = weightN (lane s1) 1 24 ∧
        s01.val < p := by
    unfold poseidon2.partial_rounds_k2_loop
    suffices hL : ∃ y, loop
        (fun (x : Lanes × U64 × U64 × U64 × Usize) =>
          poseidon2.partial_rounds_k2_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
        (s, rest0, w0, s0_init, 0#usize) = .ok y ∧
        (∀ k < 24, lane y.1 k < p) ∧
        (y.2.2.2.val : F) = stF 20 0 ∧
        (∀ k, 1 ≤ k → k < 24 → (lane y.1 k : F) = stF 20 k) ∧
        y.2.1.val = restN (lane y.1) 1 24 ∧
        y.2.2.1.val = weightN (lane y.1) 1 24 ∧
        y.2.2.2.val < p by
      obtain ⟨⟨s1, rest1, w1, s01⟩, hl, hQ⟩ := hL
      exact ⟨s1, rest1, w1, s01, hl, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.2.2.2⟩
    refine loop_spec
      (fun (x : Lanes × U64 × U64 × U64 × Usize) =>
        poseidon2.partial_rounds_k2_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (fun n x => x.2.2.2.2.val + 2 * n = 20 ∧
        (∀ k < 24, lane x.1 k < p) ∧
        x.2.2.2.1.val < p ∧
        (x.2.2.2.1.val : F) = stF x.2.2.2.2.val 0 ∧
        (∀ k, 1 ≤ k → k < 24 → (lane x.1 k : F) = stF x.2.2.2.2.val k) ∧
        x.2.1.val = restN (lane x.1) 1 24 ∧
        x.2.2.1.val = weightN (lane x.1) 1 24)
      (fun y => (∀ k < 24, lane y.1 k < p) ∧
        (y.2.2.2.val : F) = stF 20 0 ∧
        (∀ k, 1 ≤ k → k < 24 → (lane y.1 k : F) = stF 20 k) ∧
        y.2.1.val = restN (lane y.1) 1 24 ∧
        y.2.2.1.val = weightN (lane y.1) 1 24 ∧
        y.2.2.2.val < p)
      ?_ ?_ 10 (s, rest0, w0, s0_init, 0#usize)
      ⟨rfl, hB, by rw [vs0_init]; exact hB 0 (by omega),
        by rw [vs0_init]; exact hR 0 (by omega), fun k _ hk => hR k hk, hrest, hw⟩
    · rintro n ⟨u, ru, wu, s0u, r⟩ ⟨hn, hBu, Bs0u, hR0, hRhi, hru, hwu⟩
      dsimp only at hn hBu Bs0u hR0 hRhi hru hwu ⊢
      have hr20 : r < 20#usize := by change r.val < 20; omega
      have e1 : (core.num.Usize.wrapping_add r 1#usize).val = r.val + 1 := addU (by change r.val + 1 < _; omega)
      have e2 : (core.num.Usize.wrapping_add r 2#usize).val = r.val + 2 := addU (by change r.val + 2 < _; omega)
      have hi0 : Array.index_usize poseidon2.INTERNAL r = .ok (poseidon2.INTERNAL.val.getD r.val 0#u32) :=
        arr_idx_getD poseidon2.INTERNAL 0#u32 r (by change r.val < 22; omega)
      have hi1 : Array.index_usize poseidon2.INTERNAL (core.num.Usize.wrapping_add r 1#usize) =
          .ok (poseidon2.INTERNAL.val.getD (r.val + 1) 0#u32) := by
        rw [arr_idx_getD poseidon2.INTERNAL 0#u32 _ (by change (core.num.Usize.wrapping_add r 1#usize).val < 22; rw [e1]; omega), e1]
      -- Construct a virtual array u_eff whose lane 0 is s0u and lanes 1..23 match u
      obtain ⟨u_eff, _, wu_eff⟩ := upd u 0#usize s0u (by decide)
      have c0u : (0#usize).val = 0 := rfl
      have hu_eff_B : ∀ k < 24, lane u_eff k < p := fun k hk => by
        rw [wu_eff]; split_ifs
        · exact Bs0u
        · exact hBu k hk
      have hu_eff_R : Rep u_eff (stF r.val) := fun k hk => by
        rw [wu_eff, c0u]
        by_cases hk0 : k = 0
        · subst hk0; simp only [↓reduceIte]; exact hR0
        · rw [ite_eq_right hk0]; exact hRhi k (by omega) hk
      have hu_eff_rest : ru.val = restN (lane u_eff) 1 24 := by
        rw [hru]; unfold restN; refine Finset.sum_congr rfl fun k hk => ?_
        rw [wu_eff, c0u, ite_eq_right (by have := (Finset.mem_Ico.mp hk).1; omega)]
      have hu_eff_w : wu.val = weightN (lane u_eff) 1 24 := by
        rw [hwu]; unfold weightN; refine Finset.sum_congr rfl fun k hk => ?_
        rw [wu_eff, c0u, ite_eq_right (by have := (Finset.mem_Ico.mp hk).1; omega)]
      obtain ⟨x0, sum0, s0_mid, x1, sum1, s0_new, hx0, hsum0, hs0_mid, hx1, hsum1, hs0_new,
          Bsum0, Bsum1, Bs0_new, hs0_F, hk2_F⟩ :=
        k2_pair_scalars (s := u_eff) (rest0 := ru) (w0 := wu) (s0 := s0u) (z := stF r.val) (r := r.val)
          (by omega) hu_eff_B hu_eff_R (by rw [wu_eff, c0u]; simp) hu_eff_rest hu_eff_w
      obtain ⟨ru', wu', u', hlanes, hu'_0, hu'_k, hru', hwu'⟩ :=
        partial_k2_lanes_ok u sum0 sum1 hBu Bsum0 Bsum1
      unfold poseidon2.partial_rounds_k2_loop.body
      simp only [hr20, ↓reduceIte, p64_ok, hi0, hi1, hx0, hsum0, hs0_mid, hx1, hsum1, hs0_new,
        lift, bind_ok]
      rw [hlanes, bind_ok]
      refine ⟨_, rfl, by rw [e2]; omega, ?_, Bs0_new, ?_, ?_, hru', hwu'⟩
      · intro k hk
        by_cases hk0 : k = 0
        · subst hk0; rw [hu'_0]; exact hBu 0 (by omega)
        · rw [hu'_k k (by omega) hk]; exact k2Val_lt _ _ _ _
      · dsimp only; rw [e2]; exact hs0_F
      · intro k hk1 hk2; dsimp only; rw [e2, hu'_k k hk1 hk2]
        have heq : k2Val u sum0.val sum1.val k = k2Val u_eff sum0.val sum1.val k := by
          unfold k2Val; rw [wu_eff, c0u, ite_eq_right (by omega)]
        rw [heq]; exact hk2_F k hk1 hk2
    · rintro ⟨u, ru, wu, s0u, r⟩ ⟨hn, hBu, Bs0u, hR0, hRhi, hru, hwu⟩
      dsimp only at hn hBu Bs0u hR0 hRhi hru hwu ⊢
      have hr20 : ¬ r < 20#usize := by change ¬ r.val < 20; omega
      have hrv : r.val = 20 := by omega
      unfold poseidon2.partial_rounds_k2_loop.body
      simp only [hr20, ↓reduceIte]
      rw [hrv] at hR0 hRhi
      exact ⟨_, rfl, hBu, hR0, hRhi, hru, hwu, Bs0u⟩
  -- Final pair (r = 20, 21)
  have hi20 : Array.index_usize poseidon2.INTERNAL 20#usize = .ok (poseidon2.INTERNAL.val.getD 20 0#u32) :=
    arr_idx_getD poseidon2.INTERNAL 0#u32 20#usize (by decide)
  have hi21 : Array.index_usize poseidon2.INTERNAL 21#usize = .ok (poseidon2.INTERNAL.val.getD 21 0#u32) :=
    arr_idx_getD poseidon2.INTERNAL 0#u32 21#usize (by decide)
  obtain ⟨u_eff, _, wu_eff⟩ := upd s1 0#usize s01 (by decide)
  have c0u : (0#usize).val = 0 := rfl
  have hu_eff_B : ∀ k < 24, lane u_eff k < p := fun k hk => by
    rw [wu_eff]; split_ifs
    · exact Bs01
    · exact hB1 k hk
  have hu_eff_R : Rep u_eff (stF 20) := fun k hk => by
    rw [wu_eff, c0u]
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte]; exact hR1_0
    · rw [ite_eq_right hk0]; exact hR1_hi k (by omega) hk
  have hu_eff_rest : rest1.val = restN (lane u_eff) 1 24 := by
    rw [hrest1]; unfold restN; refine Finset.sum_congr rfl fun k hk => ?_
    rw [wu_eff, c0u, ite_eq_right (by have := (Finset.mem_Ico.mp hk).1; omega)]
  have hu_eff_w : w1.val = weightN (lane u_eff) 1 24 := by
    rw [hw1]; unfold weightN; refine Finset.sum_congr rfl fun k hk => ?_
    rw [wu_eff, c0u, ite_eq_right (by have := (Finset.mem_Ico.mp hk).1; omega)]
  obtain ⟨x0, sum0, s0_mid, x1, sum1, s0_new, hx0, hsum0, hs0_mid, hx1, hsum1, hs0_new,
      Bsum0, Bsum1, Bs0_new, hs0_F, hk2_F⟩ :=
    k2_pair_scalars (s := u_eff) (rest0 := rest1) (w0 := w1) (s0 := s01) (z := stF 20) (r := 20)
      (by omega) hu_eff_B hu_eff_R (by rw [wu_eff, c0u]; simp) hu_eff_rest hu_eff_w
  obtain ⟨s2, hs2, ws2⟩ := upd s1 0#usize s0_new (by decide)
  have Bs2 : ∀ k < 24, lane s2 k < p := fun k hk => by
    rw [ws2]; split_ifs
    · exact Bs0_new
    · exact hB1 k hk
  obtain ⟨s3, hs3, hs3_0, hs3_k⟩ := partial_k2_last_ok s2 sum0 sum1 Bs2 Bsum0 Bsum1
  refine ⟨s3, ?_, ?_, ?_⟩
  · unfold poseidon2.partial_rounds_k2
    simp only [hs0_init, hloop, lift, bind_ok, uncurry_pair, p64_ok, hi20, hx0, hsum0, hs0_mid, hi21, hx1, hsum1, hs0_new, hs2, hs3]
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [hs3_0, ws2, c0u]; simp only [↓reduceIte]; exact hs0_F
    · rw [hs3_k k (by omega) hk]
      have heq : k2Val s2 sum0.val sum1.val k = k2Val u_eff sum0.val sum1.val k := by
        unfold k2Val; rw [ws2, wu_eff, c0u, ite_eq_right hk0, ite_eq_right hk0]
      rw [heq]; exact hk2_F k (by omega) hk
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [hs3_0, ws2, c0u]; simp only [↓reduceIte]; exact Bs0_new
    · rw [hs3_k k (by omega) hk]; exact k2Val_lt _ _ _ _

/-! ## The public function -/

private theorem rounds_one (step : ℕ → (ℕ → F) → ℕ → F) (z : ℕ → F) :
    rounds step 1 z = step 0 z := rfl

private theorem rounds_succ (step : ℕ → (ℕ → F) → ℕ → F) (n : ℕ) (z : ℕ → F) :
    rounds step (n + 1) z = step n (rounds step n z) := rfl

/-- **`poseidon2::permute` is Poseidon2.** On every state whose elements are below `p` (which the `M31` type
guarantees), the Rust returns without panicking, every output is below `p`, and the output is the
specification's permutation of the input. -/
theorem permute_correct (st : State) (hB : ∀ k < 24, con st k < p) :
    ∃ out : State, poseidon2.permute st = .ok out ∧ (∀ k < 24, con out k < p) ∧
      ∀ k < 24, (con out k : F) = permutation (fun j => (con st j : F)) k := by
  let z0 : ℕ → F := externalLayer fun j => (con st j : F)
  let z1 : ℕ → F := rounds (fun r => fullRound (initialC r)) 4 z0
  let z2 : ℕ → F := rounds (fun r => partialRound (internalC r)) 22 z1
  obtain ⟨s1, col1, hinit, hC1⟩ := init_external_rep st (Array.repeat 24#usize 0#u64) (Array.repeat 4#usize 0#u64) hB
  -- Initial 4 full rounds
  obtain ⟨s2, col2, hloop0, hC2⟩ :
      ∃ s2 col2, poseidon2.permute_loop0 s1 col1 0#usize = .ok (s2, col2) ∧ CarryRep s2 col2 z1 := by
    unfold poseidon2.permute_loop0
    suffices hL : ∃ y, loop
        (fun (x : Lanes × Cols × Usize) => poseidon2.permute_loop0.body x.1 x.2.1 x.2.2)
        (s1, col1, 0#usize) = .ok y ∧ CarryRep y.1 y.2 z1 by
      obtain ⟨⟨s2, col2⟩, hl, hQ⟩ := hL; exact ⟨s2, col2, hl, hQ⟩
    refine loop_spec
      (fun (x : Lanes × Cols × Usize) => poseidon2.permute_loop0.body x.1 x.2.1 x.2.2)
      (fun n x => x.2.2.val + n = 4 ∧ CarryRep x.1 x.2.1 (rounds (fun r => fullRound (initialC r)) x.2.2.val z0))
      (fun y => CarryRep y.1 y.2 z1)
      ?_ ?_ 4 (s1, col1, 0#usize) ⟨rfl, hC1⟩
    · rintro n ⟨u, c, r⟩ ⟨hn, hCu⟩
      dsimp only at hn hCu ⊢
      have hr : r < 4#usize := by change r.val < 4; omega
      have hi := arr_idx_getD poseidon2.INITIAL (Array.repeat 24#usize 0#u32) r (by change r.val < 4; omega)
      obtain ⟨u', c', hf, hCu'⟩ := full_round_carry_rep (poseidon2.INITIAL.val.getD r.val (Array.repeat 24#usize 0#u32)) hCu
      unfold poseidon2.permute_loop0.body
      simp only [hr, ↓reduceIte, hi, hf, lift, bind_ok]
      have er : (core.num.Usize.wrapping_add r 1#usize).val = r.val + 1 := addU (by change r.val + 1 < _; omega)
      refine ⟨_, rfl, by rw [er]; omega, ?_⟩
      dsimp only; rw [er]; exact hCu'
    · rintro ⟨u, c, r⟩ ⟨hn, hCu⟩
      dsimp only at hn hCu ⊢
      have hr : ¬ r < 4#usize := by change ¬ r.val < 4; omega
      have hrv : r.val = 4 := by omega
      unfold poseidon2.permute_loop0.body
      simp only [hr, ↓reduceIte]
      rw [hrv] at hCu
      exact ⟨_, rfl, hCu⟩
  -- Reduce & init partial
  obtain ⟨rest, w, s3, hred, Bs3, Rs3, hrest, hw⟩ := add_col_reduce_init_partial_rep hC2
  -- 22 partial rounds (K = 2)
  obtain ⟨s4, hpart, Rs4, Bs4⟩ := partial_rounds_k2_rep Bs3 Rs3 hrest hw
  -- Final full round 0 (canonical input, sbox_small)
  have hf0_idx := arr_idx_getD poseidon2.FINAL (Array.repeat 24#usize 0#u32) 0#usize (by decide)
  obtain ⟨s5, col3, hfc0, hC5⟩ := full_round_canon_rep (col := col2)
    (poseidon2.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) Bs4 final0_lt Rs4
  have hC5_1 : CarryRep s5 col3 (rounds (fun r => fullRound (finalC r)) (1#usize).val z2) := by
    have hf0_eq : (fun k => (con (poseidon2.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) k : F)) = finalC 0 := by
      funext k; rfl
    rw [show (1#usize).val = 1 from rfl, rounds_one, ← hf0_eq]
    exact hC5
  -- Final full rounds 1..3
  obtain ⟨s6, col4, hloop1, hC6⟩ :
      ∃ s6 col4, poseidon2.permute_loop1 s5 col3 1#usize = .ok (s6, col4) ∧
        CarryRep s6 col4 (rounds (fun r => fullRound (finalC r)) 4 z2) := by
    unfold poseidon2.permute_loop1
    suffices hL : ∃ y, loop
        (fun (x : Lanes × Cols × Usize) => poseidon2.permute_loop1.body x.1 x.2.1 x.2.2)
        (s5, col3, 1#usize) = .ok y ∧ CarryRep y.1 y.2 (rounds (fun r => fullRound (finalC r)) 4 z2) by
      obtain ⟨⟨s6, col4⟩, hl, hQ⟩ := hL; exact ⟨s6, col4, hl, hQ⟩
    refine loop_spec
      (fun (x : Lanes × Cols × Usize) => poseidon2.permute_loop1.body x.1 x.2.1 x.2.2)
      (fun n x => x.2.2.val + n = 4 ∧ CarryRep x.1 x.2.1 (rounds (fun r => fullRound (finalC r)) x.2.2.val z2))
      (fun y => CarryRep y.1 y.2 (rounds (fun r => fullRound (finalC r)) 4 z2))
      ?_ ?_ 3 (s5, col3, 1#usize) ⟨rfl, hC5_1⟩
    · rintro n ⟨u, c, r⟩ ⟨hn, hCu⟩
      dsimp only at hn hCu ⊢
      have hr : r < 4#usize := by change r.val < 4; omega
      have hi := arr_idx_getD poseidon2.FINAL (Array.repeat 24#usize 0#u32) r (by change r.val < 4; omega)
      obtain ⟨u', c', hf, hCu'⟩ := full_round_carry_rep (poseidon2.FINAL.val.getD r.val (Array.repeat 24#usize 0#u32)) hCu
      unfold poseidon2.permute_loop1.body
      simp only [hr, ↓reduceIte, hi, hf, lift, bind_ok]
      have er : (core.num.Usize.wrapping_add r 1#usize).val = r.val + 1 := addU (by change r.val + 1 < _; omega)
      refine ⟨_, rfl, by rw [er]; omega, ?_⟩
      dsimp only; rw [er]
      have hfr : (fun k => (con (poseidon2.FINAL.val.getD r.val (Array.repeat 24#usize 0#u32)) k : F)) = finalC r.val := by
        funext k; rfl
      rw [rounds_succ, ← hfr]
      exact hCu'
    · rintro ⟨u, c, r⟩ ⟨hn, hCu⟩
      dsimp only at hn hCu ⊢
      have hr : ¬ r < 4#usize := by change ¬ r.val < 4; omega
      have hrv : r.val = 4 := by omega
      unfold poseidon2.permute_loop1.body
      simp only [hr, ↓reduceIte]
      rw [hrv] at hCu
      exact ⟨_, rfl, hCu⟩
  -- Final store
  obtain ⟨out, hout, Bout, Vout⟩ := add_col_store_rep st hC6
  refine ⟨out, ?_, Bout, Vout⟩
  unfold poseidon2.permute
  have c0u : (0#usize).val = 0 := rfl
  rw [c0u] at hf0_idx
  simp only [hinit, hloop0, hred, hpart, hf0_idx, hfc0, hloop1, hout, bind_ok, uncurry_pair]

#print axioms permute_correct

end SolmathFields.Correct
