import BabyBear
import DepBridge

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-! # Poseidon2 over BabyBear at width 16: the Rust computes the permutation

The proof structure follows `Poseidon.lean` (the Mersenne-31 width-24 permutation). -/

namespace SolmathHash.Correct.BabyBear.W16
open Aeneas Aeneas.Std Aeneas.Std.Result
open SolmathFields.Correct hiding p F pU p64_ok p64_val modp cast_mod reduce_correct add_correct
open SolmathFields.Correct.BabyBear SolmathHash SolmathHash.DepBridge

abbrev pU : U64 := UScalar.cast .U64 SolmathFields.baby_bear.P

theorem p64_ok : solmath_fields.baby_bear.lanes.P64 = .ok pU := by rw [baby_bear_P64]; exact P64_ok

theorem p64_val : pU.val = p := P64_val

/-- `x % P` never fails and is the remainder. -/
theorem modp (x : U64) : ∃ r : U64, (x % pU) = Result.ok r ∧ r.val = x.val % p :=
  ⟨_, remP x, umodP_val x⟩

/-! ## Lanes, states, and loops -/


theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← Result.ok (a, b); f x y) = f a b := by rw [bind_ok]; rfl

theorem bind_ok_pair2 {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let ((x, y), z) ← Result.ok ((a, b), c); f x y z) = f a b c := by rw [bind_ok]; rfl

theorem bind_ok_triple {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← Result.ok (a, b, c); f x y z) = f a b c := by rw [bind_ok]; rfl

abbrev Lanes := Array U64 16#usize
abbrev State := Array solmath_fields.baby_bear.BabyBear 16#usize

/-- The integer in lane `k` (zero past the end). -/
def lane (s : Lanes) (k : ℕ) : ℕ := (s.val.getD k 0#u64).val

theorem len (s : Lanes) : s.val.length = 16 := by have h := s.property; simp [h]

/-- Entry `k` of a table of 16 round constants or state elements. -/
def con (rc : Array U32 16#usize) (k : ℕ) : ℕ := (rc.val.getD k 0#u32).val

theorem con_lt (rc : Array U32 16#usize) (k : ℕ) : con rc k < 2 ^ 32 := u32_lt _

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

theorem idx (s : Lanes) (i : Usize) (h : i.val < 16) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = lane s i.val := by
  refine ⟨_, index_ok s i h, ?_⟩
  unfold lane
  rw [List.getD_eq_getElem _ _ (by rw [len]; exact h)]

theorem upd (s : Lanes) (i : Usize) (v : U64) (h : i.val < 16) :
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

theorem state_idx (st : State) (i : Usize) (h : i.val < 16) :
    ∃ x : solmath_fields.baby_bear.BabyBear, Array.index_usize st i = .ok x ∧ x.val = con st i.val := by
  refine ⟨_, index_ok st i h, ?_⟩
  unfold con
  rw [List.getD_eq_getElem _ _ (by have := st.property; have h2 : (16#usize).val = 16 := rfl; omega)]

theorem rc_idx (rc : Array U32 16#usize) (i : Usize) (h : i.val < 16) :
    ∃ x : U32, Array.index_usize rc i = .ok x ∧ x.val = con rc i.val := by
  refine ⟨_, index_ok rc i h, ?_⟩
  unfold con
  rw [List.getD_eq_getElem _ _ (by have := rc.property; have h2 : (16#usize).val = 16 := rfl; omega)]

theorem state_upd (st : State) (i : Usize) (v : solmath_fields.baby_bear.BabyBear) (h : i.val < 16) :
    ∃ st' : State, Array.update st i v = .ok st' ∧
      ∀ k, con st' k = if k = i.val then v.val else con st k := by
  obtain ⟨st', h1, h2⟩ := update_ok st i v h
  have hlen : st.val.length = 16 := by have := st.property; simp [this]
  refine ⟨st', h1, fun k => ?_⟩
  unfold con
  rw [h2]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]


theorem table_idxK {α : Type} {n : Usize} (a : Array α n) (i : Usize) (k : ℕ) (d : α)
    (hk : i.val = k) (h : k < n.val) : Array.index_usize a i = .ok (a.val.getD k d) := by
  have hi : i.val < n.val := by omega
  have hlt : k < a.val.length := by have := a.property; omega
  rw [index_ok a i hi, List.getD_eq_getElem _ _ hlt]
  congr 1; simp only [hk]

theorem idxK (s : Lanes) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 16) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = lane s k := by
  obtain ⟨x, hx, vx⟩ := idx s i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

theorem updK (s : Lanes) (i : Usize) (k : ℕ) (v : U64) (hk : i.val = k) (h : k < 16) :
    ∃ s' : Lanes, Array.update s i v = .ok s' ∧
      ∀ j, lane s' j = if j = k then v.val else lane s j := by
  obtain ⟨s', hs', ws'⟩ := upd s i v (by omega)
  exact ⟨s', hs', fun j => by rw [ws' j, hk]⟩

theorem state_idxK (st : State) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 16) :
    ∃ x : solmath_fields.baby_bear.BabyBear, Array.index_usize st i = .ok x ∧ x.val = con st k := by
  obtain ⟨x, hx, vx⟩ := state_idx st i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

theorem rc_idxK (rc : Array U32 16#usize) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 16) :
    ∃ x : U32, Array.index_usize rc i = .ok x ∧ x.val = con rc k := by
  obtain ⟨x, hx, vx⟩ := rc_idx rc i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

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

theorem width : poseidon2.baby_bear.w16.WIDTH.val = 16 := by unfold poseidon2.baby_bear.w16.WIDTH; rfl

/-- Entry `k` of the internal diagonal `DIAG`, stored as a canonical residue. -/
def dg (k : ℕ) : ℕ := (poseidon2.baby_bear.w16.DIAG.val.getD k 0#u32).val

theorem dg0 : dg 0 = p - 2 := by
  unfold dg poseidon2.baby_bear.w16.DIAG; rfl

theorem sbox_ok (x : U64) (h : x.val < 2 ^ 31) :
    ∃ y, poseidon2.baby_bear.w16.sbox x = .ok y ∧ y.val = x.val ^ 7 % p := by
  unfold poseidon2.baby_bear.w16.sbox
  simp only [p64_ok, lift, bind_ok]
  have hsq : ∀ a b : ℕ, a < 2 ^ 31 → b < 2 ^ 31 → a * b < 2 ^ 64 := fun a b ha hb =>
    lt_trans (Nat.mul_lt_mul'' ha hb) (by decide)
  have hm : ∀ n, n % p < 2 ^ 31 := fun n => lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨x2, h2, v2⟩ := modp (core.num.U64.wrapping_mul x x)
  rw [h2, bind_ok]
  rw [mul64 (hsq _ _ h h)] at v2
  have b2 : x2.val < 2 ^ 31 := by rw [v2]; exact hm _
  obtain ⟨x3, h3, v3⟩ := modp (core.num.U64.wrapping_mul x2 x)
  rw [h3, bind_ok]
  rw [mul64 (hsq _ _ b2 h)] at v3
  have b3 : x3.val < 2 ^ 31 := by rw [v3]; exact hm _
  obtain ⟨x6, h6, v6⟩ := modp (core.num.U64.wrapping_mul x3 x3)
  rw [h6, bind_ok]
  rw [mul64 (hsq _ _ b3 b3)] at v6
  have b6 : x6.val < 2 ^ 31 := by rw [v6]; exact hm _
  obtain ⟨x7, h7, v7⟩ := modp (core.num.U64.wrapping_mul x6 x)
  rw [mul64 (hsq _ _ b6 h)] at v7
  refine ⟨x7, h7, ?_⟩
  rw [v7, v6, v3, v2]
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  simp only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod]
  ring

theorem sbox_umod_ok (x : U64) (c : U32) (hx : x.val < 2 ^ 40) :
    ∃ y, poseidon2.baby_bear.w16.sbox (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU) = .ok y ∧
      y.val = ((x.val + c.val) % p) ^ 7 % p := by
  have hc : c.val < 2 ^ 32 := u32_lt c
  have hv : (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU).val = (x.val + c.val) % p := by
    rw [umodP_val, add64 (by rw [cast64]; omega), cast64]
  have Br : (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU).val < 2 ^ 31 := by
    rw [hv]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y, hy, vy⟩ := sbox_ok _ Br
  rw [hv] at vy
  exact ⟨y, hy, vy⟩

/-- The four-lane block, over the integers. -/
def blockN {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  let b := 4 * (k / 4)
  if k % 4 = 0 then 2 * f b + 3 * f (b + 1) + f (b + 2) + f (b + 3)
  else if k % 4 = 1 then f b + 2 * f (b + 1) + 3 * f (b + 2) + f (b + 3)
  else if k % 4 = 2 then f b + f (b + 1) + 2 * f (b + 2) + 3 * f (b + 3)
  else 3 * f b + f (b + 1) + f (b + 2) + 2 * f (b + 3)

theorem block4_inline_ok (s : Lanes) (k : Usize) (a b c d : U64)
    (hk : k.val + 4 ≤ 16)
    (ha : a.val < 2 ^ 40) (hb : b.val < 2 ^ 40) (hc : c.val < 2 ^ 40) (hd : d.val < 2 ^ 40) :
    ∃ s', poseidon2.baby_bear.w16.block4_inline s k a b c d = .ok s' ∧
      ∀ j, lane s' j =
        if j = k.val then 2 * a.val + 3 * b.val + c.val + d.val
        else if j = k.val + 1 then a.val + 2 * b.val + 3 * c.val + d.val
        else if j = k.val + 2 then a.val + b.val + 2 * c.val + 3 * d.val
        else if j = k.val + 3 then 3 * a.val + b.val + c.val + 2 * d.val
        else lane s j := by
  unfold poseidon2.baby_bear.w16.block4_inline
  simp only [lift, bind_ok]
  have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
  have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
  have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
  have ht01 : (core.num.U64.wrapping_add a b).val = a.val + b.val := add64 (by omega)
  have ht23 : (core.num.U64.wrapping_add c d).val = c.val + d.val := add64 (by omega)
  generalize core.num.U64.wrapping_add a b = t01 at ht01 ⊢
  generalize core.num.U64.wrapping_add c d = t23 at ht23 ⊢
  have ht0123 : (core.num.U64.wrapping_add t01 t23).val = t01.val + t23.val := add64 (by omega)
  generalize core.num.U64.wrapping_add t01 t23 = t0123 at ht0123 ⊢
  have ht01123 : (core.num.U64.wrapping_add t0123 b).val = t0123.val + b.val := add64 (by omega)
  have ht01233 : (core.num.U64.wrapping_add t0123 d).val = t0123.val + d.val := add64 (by omega)
  generalize core.num.U64.wrapping_add t0123 b = t01123 at ht01123 ⊢
  generalize core.num.U64.wrapping_add t0123 d = t01233 at ht01233 ⊢
  have hv0 : (core.num.U64.wrapping_add t01123 t01).val = t01123.val + t01.val := add64 (by omega)
  have h2c : (U64.wrapping_shl c 1#u32).val = 2 * c.val := dbl64 (by omega)
  have hv1 : (core.num.U64.wrapping_add t01123 (U64.wrapping_shl c 1#u32)).val = t01123.val + 2 * c.val := by
    rw [add64 (by rw [h2c]; omega), h2c]
  have hv2 : (core.num.U64.wrapping_add t01233 t23).val = t01233.val + t23.val := add64 (by omega)
  have h2a : (U64.wrapping_shl a 1#u32).val = 2 * a.val := dbl64 (by omega)
  have hv3 : (core.num.U64.wrapping_add t01233 (U64.wrapping_shl a 1#u32)).val = t01233.val + 2 * a.val := by
    rw [add64 (by rw [h2a]; omega), h2a]
  obtain ⟨s1, h1, w1⟩ := upd s k (core.num.U64.wrapping_add t01123 t01) (by omega)
  obtain ⟨s2, h2, w2⟩ := upd s1 (core.num.Usize.wrapping_add k 1#usize) (core.num.U64.wrapping_add t01123 (U64.wrapping_shl c 1#u32)) (by rw [e1]; omega)
  obtain ⟨s3, h3, w3⟩ := upd s2 (core.num.Usize.wrapping_add k 2#usize) (core.num.U64.wrapping_add t01233 t23) (by rw [e2]; omega)
  obtain ⟨s4, h4, w4⟩ := upd s3 (core.num.Usize.wrapping_add k 3#usize) (core.num.U64.wrapping_add t01233 (U64.wrapping_shl a 1#u32)) (by rw [e3]; omega)
  simp only [h1, h2, h3, h4, bind_ok]
  refine ⟨s4, rfl, fun j => ?_⟩
  rw [w4, w3, w2, w1, e1, e2, e3, hv0, hv1, hv2, hv3]
  split_ifs <;> omega

theorem block4_inline_okK (s : Lanes) (i : Usize) (k : ℕ) (a b c d : U64)
    (hi : i.val = k) (hk : k + 4 ≤ 16)
    (ha : a.val < 2 ^ 40) (hb : b.val < 2 ^ 40) (hc : c.val < 2 ^ 40) (hd : d.val < 2 ^ 40) :
    ∃ s', poseidon2.baby_bear.w16.block4_inline s i a b c d = .ok s' ∧
      ∀ j, lane s' j =
        if j = k then 2 * a.val + 3 * b.val + c.val + d.val
        else if j = k + 1 then a.val + 2 * b.val + 3 * c.val + d.val
        else if j = k + 2 then a.val + b.val + 2 * c.val + 3 * d.val
        else if j = k + 3 then 3 * a.val + b.val + c.val + 2 * d.val
        else lane s j := by
  obtain ⟨s', hs', ws'⟩ := block4_inline_ok s i a b c d (by omega) ha hb hc hd
  exact ⟨s', hs', fun j => by rw [ws' j, hi]⟩

/-- Every lane plus the sum of its column. -/
def columnsN {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  f k + (f (k % 4) + f (k % 4 + 4) + f (k % 4 + 8) + f (k % 4 + 12))

theorem init_blocks_ok (state : State) (s : Lanes) (hB : ∀ k < 16, con state k < p) :
    ∃ t, poseidon2.baby_bear.w16.init_blocks state s = .ok t ∧ ∀ k < 16, lane t k = blockN (con state) k := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w16.init_blocks
  simp only [lift, bind_ok]
  obtain ⟨x0, hx0, vx0⟩ := state_idxK state 0#usize 0 rfl (by decide)
  obtain ⟨x1, hx1, vx1⟩ := state_idxK state 1#usize 1 rfl (by decide)
  obtain ⟨x2, hx2, vx2⟩ := state_idxK state 2#usize 2 rfl (by decide)
  obtain ⟨x3, hx3, vx3⟩ := state_idxK state 3#usize 3 rfl (by decide)
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 (UScalar.cast .U64 x0) (UScalar.cast .U64 x1) (UScalar.cast .U64 x2) (UScalar.cast .U64 x3) rfl (by decide) (by rw [cast64, vx0]; have := hB 0 (by decide); omega) (by rw [cast64, vx1]; have := hB 1 (by decide); omega) (by rw [cast64, vx2]; have := hB 2 (by decide); omega) (by rw [cast64, vx3]; have := hB 3 (by decide); omega)
  obtain ⟨x4, hx4, vx4⟩ := state_idxK state 4#usize 4 rfl (by decide)
  obtain ⟨x5, hx5, vx5⟩ := state_idxK state 5#usize 5 rfl (by decide)
  obtain ⟨x6, hx6, vx6⟩ := state_idxK state 6#usize 6 rfl (by decide)
  obtain ⟨x7, hx7, vx7⟩ := state_idxK state 7#usize 7 rfl (by decide)
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 (UScalar.cast .U64 x4) (UScalar.cast .U64 x5) (UScalar.cast .U64 x6) (UScalar.cast .U64 x7) rfl (by decide) (by rw [cast64, vx4]; have := hB 4 (by decide); omega) (by rw [cast64, vx5]; have := hB 5 (by decide); omega) (by rw [cast64, vx6]; have := hB 6 (by decide); omega) (by rw [cast64, vx7]; have := hB 7 (by decide); omega)
  obtain ⟨x8, hx8, vx8⟩ := state_idxK state 8#usize 8 rfl (by decide)
  obtain ⟨x9, hx9, vx9⟩ := state_idxK state 9#usize 9 rfl (by decide)
  obtain ⟨x10, hx10, vx10⟩ := state_idxK state 10#usize 10 rfl (by decide)
  obtain ⟨x11, hx11, vx11⟩ := state_idxK state 11#usize 11 rfl (by decide)
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 (UScalar.cast .U64 x8) (UScalar.cast .U64 x9) (UScalar.cast .U64 x10) (UScalar.cast .U64 x11) rfl (by decide) (by rw [cast64, vx8]; have := hB 8 (by decide); omega) (by rw [cast64, vx9]; have := hB 9 (by decide); omega) (by rw [cast64, vx10]; have := hB 10 (by decide); omega) (by rw [cast64, vx11]; have := hB 11 (by decide); omega)
  obtain ⟨x12, hx12, vx12⟩ := state_idxK state 12#usize 12 rfl (by decide)
  obtain ⟨x13, hx13, vx13⟩ := state_idxK state 13#usize 13 rfl (by decide)
  obtain ⟨x14, hx14, vx14⟩ := state_idxK state 14#usize 14 rfl (by decide)
  obtain ⟨x15, hx15, vx15⟩ := state_idxK state 15#usize 15 rfl (by decide)
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 (UScalar.cast .U64 x12) (UScalar.cast .U64 x13) (UScalar.cast .U64 x14) (UScalar.cast .U64 x15) rfl (by decide) (by rw [cast64, vx12]; have := hB 12 (by decide); omega) (by rw [cast64, vx13]; have := hB 13 (by decide); omega) (by rw [cast64, vx14]; have := hB 14 (by decide); omega) (by rw [cast64, vx15]; have := hB 15 (by decide); omega)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hs1, hs2, hs3, hs4, solmath_fields.baby_bear.BabyBear.get, bind_ok]
  refine ⟨s4, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [cast64, vx0, vx1, vx2, vx3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [cast64, vx4, vx5, vx6, vx7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [cast64, vx8, vx9, vx10, vx11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  rw [ws4]; simp only [cast64, vx12, vx13, vx14, vx15]
  have hdiv : 4 * (k / 4) = 12 := by omega
  unfold blockN; simp only [hdiv]; interval_cases k <;> simp

theorem mix_col_ok (s : Lanes) (c : Usize) (hc : c.val < 4) (hB : ∀ m < 4, lane s (c.val + 4 * m) < 2 ^ 40) :
    ∃ t, poseidon2.baby_bear.w16.mix_col s c = .ok t ∧
      ∀ j < 16, lane t j = if j % 4 = c.val then columnsN (lane s) j else lane s j := by
  unfold poseidon2.baby_bear.w16.mix_col
  simp only [lift, bind_ok]
  have e4 : (core.num.Usize.wrapping_add c 4#usize).val = c.val + 4 := addU (by change c.val + 4 < _; omega)
  have e8 : (core.num.Usize.wrapping_add c 8#usize).val = c.val + 8 := addU (by change c.val + 8 < _; omega)
  have e12 : (core.num.Usize.wrapping_add c 12#usize).val = c.val + 12 := addU (by change c.val + 12 < _; omega)
  obtain ⟨x0, h0, v0⟩ := idx s c (by omega)
  obtain ⟨x1, h1, v1⟩ := idx s (core.num.Usize.wrapping_add c 4#usize) (by rw [e4]; omega)
  rw [e4] at v1
  obtain ⟨x2, h2, v2⟩ := idx s (core.num.Usize.wrapping_add c 8#usize) (by rw [e8]; omega)
  rw [e8] at v2
  obtain ⟨x3, h3, v3⟩ := idx s (core.num.Usize.wrapping_add c 12#usize) (by rw [e12]; omega)
  rw [e12] at v3
  simp only [h0, h1, h2, h3, bind_ok]
  have B0 : x0.val < 2 ^ 40 := by rw [v0]; simpa using hB 0 (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [v1]; simpa using hB 1 (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [v2]; simpa using hB 2 (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [v3]; simpa using hB 3 (by decide)
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = sum at t3 ⊢
  have go : ∀ x : U64, x.val < 2 ^ 40 → (core.num.U64.wrapping_add x sum).val = x.val + sum.val := fun x hx => add64 (by omega)
  obtain ⟨u0, g0, w0⟩ := upd s c (core.num.U64.wrapping_add x0 sum) (by omega)
  rw [go _ B0] at w0
  obtain ⟨u1, g1, w1⟩ := upd u0 (core.num.Usize.wrapping_add c 4#usize) (core.num.U64.wrapping_add x1 sum) (by rw [e4]; omega)
  rw [e4, go _ B1] at w1
  obtain ⟨u2, g2, w2⟩ := upd u1 (core.num.Usize.wrapping_add c 8#usize) (core.num.U64.wrapping_add x2 sum) (by rw [e8]; omega)
  rw [e8, go _ B2] at w2
  obtain ⟨u3, g3, w3⟩ := upd u2 (core.num.Usize.wrapping_add c 12#usize) (core.num.U64.wrapping_add x3 sum) (by rw [e12]; omega)
  rw [e12, go _ B3] at w3
  simp only [g0, g1, g2, g3, bind_ok]
  refine ⟨u3, rfl, fun j hj => ?_⟩
  rw [w3, w2, w1, w0]
  by_cases hmod : j % 4 = c.val
  · rw [ite_eq_left hmod]; unfold columnsN; rw [hmod]
    have hj' : j = c.val ∨ j = c.val + 4 ∨ j = c.val + 8 ∨ j = c.val + 12 := by omega
    rcases hj' with h | h | h | h <;> subst h <;> simp only [← v0, ← v1, ← v2, ← v3] <;> split_ifs <;> omega
  · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem mix_col_okK (s : Lanes) (ci : Usize) (c : ℕ) (hci : ci.val = c) (hc : c < 4)
    (hB : ∀ m < 4, lane s (c + 4 * m) < 2 ^ 40) :
    ∃ t, poseidon2.baby_bear.w16.mix_col s ci = .ok t ∧ ∀ j < 16, lane t j = if j % 4 = c then columnsN (lane s) j else lane s j := by
  obtain ⟨t, ht, wt⟩ := mix_col_ok s ci (by omega) (fun m hm => by rw [hci]; exact hB m hm)
  exact ⟨t, ht, fun j hj => by rw [wt j hj, hci]⟩

theorem mix_all_cols_ok (s : Lanes) (hB : ∀ k < 16, lane s k < 2 ^ 40) :
    ∃ t, poseidon2.baby_bear.w16.mix_all_cols s = .ok t ∧ ∀ k < 16, lane t k = columnsN (lane s) k := by
  unfold poseidon2.baby_bear.w16.mix_all_cols
  obtain ⟨s1, h1, w1⟩ := mix_col_okK s 0#usize 0 rfl (by decide) (fun m hm => hB _ (by omega))
  obtain ⟨s2, h2, w2⟩ := mix_col_okK s1 1#usize 1 rfl (by decide) (fun m hm => by rw [w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  obtain ⟨s3, h3, w3⟩ := mix_col_okK s2 2#usize 2 rfl (by decide) (fun m hm => by rw [w2 _ (by omega), ite_eq_right (by omega), w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  obtain ⟨s4, h4, w4⟩ := mix_col_okK s3 3#usize 3 rfl (by decide) (fun m hm => by rw [w3 _ (by omega), ite_eq_right (by omega), w2 _ (by omega), ite_eq_right (by omega), w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  simp only [h1, h2, h3, h4, bind_ok]
  refine ⟨s4, rfl, fun k hk => ?_⟩
  have hcols : ∀ (u : Lanes) (c : ℕ), c < 4 → (∀ j < 16, j % 4 = c → lane u j = lane s j) →
      ∀ j < 16, j % 4 = c → columnsN (lane u) j = columnsN (lane s) j := by
    intro u c hc hu j hj hmod; unfold columnsN
    rw [hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega)]
  rw [w4 k hk]; by_cases h3' : k % 4 = 3
  · rw [ite_eq_left h3']; exact hcols s3 3 (by decide) (fun j hj hm => by rw [w3 j hj, ite_eq_right (by omega), w2 j hj, ite_eq_right (by omega), w1 j hj, ite_eq_right (by omega)]) k hk h3'
  · rw [ite_eq_right h3', w3 k hk]; by_cases h2' : k % 4 = 2
    · rw [ite_eq_left h2']; exact hcols s2 2 (by decide) (fun j hj hm => by rw [w2 j hj, ite_eq_right (by omega), w1 j hj, ite_eq_right (by omega)]) k hk h2'
    · rw [ite_eq_right h2', w2 k hk]; by_cases h1' : k % 4 = 1
      · rw [ite_eq_left h1']; exact hcols s1 1 (by decide) (fun j hj hm => by rw [w1 j hj, ite_eq_right (by omega)]) k hk h1'
      · rw [ite_eq_right h1', w1 k hk, ite_eq_left (by omega)]

theorem full_sbox_blocks_ok (s : Lanes) (rc : Array U32 16#usize) (hB : ∀ k < 16, lane s k < 2 ^ 40) :
    ∃ t, poseidon2.baby_bear.w16.full_sbox_blocks s rc = .ok t ∧
      ∀ k < 16, lane t k = blockN (fun j => ((lane s j + con rc j) % p) ^ 7 % p) k := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w16.full_sbox_blocks poseidon2.baby_bear.w16.block4_0 poseidon2.baby_bear.w16.block4_4 poseidon2.baby_bear.w16.block4_8 poseidon2.baby_bear.w16.block4_12
  simp only [p64_ok, remP, lift, bind_ok]
  obtain ⟨x0, hx0, vx0⟩ := idxK s 0#usize 0 rfl (by decide)
  obtain ⟨c0, hc0, vc0⟩ := rc_idxK rc 0#usize 0 rfl (by decide)
  obtain ⟨y0, hy0, vy0⟩ := sbox_umod_ok x0 c0 (by rw [vx0]; exact hB 0 (by decide))
  rw [vx0, vc0] at vy0
  obtain ⟨x1, hx1, vx1⟩ := idxK s 1#usize 1 rfl (by decide)
  obtain ⟨c1, hc1, vc1⟩ := rc_idxK rc 1#usize 1 rfl (by decide)
  obtain ⟨y1, hy1, vy1⟩ := sbox_umod_ok x1 c1 (by rw [vx1]; exact hB 1 (by decide))
  rw [vx1, vc1] at vy1
  obtain ⟨x2, hx2, vx2⟩ := idxK s 2#usize 2 rfl (by decide)
  obtain ⟨c2, hc2, vc2⟩ := rc_idxK rc 2#usize 2 rfl (by decide)
  obtain ⟨y2, hy2, vy2⟩ := sbox_umod_ok x2 c2 (by rw [vx2]; exact hB 2 (by decide))
  rw [vx2, vc2] at vy2
  obtain ⟨x3, hx3, vx3⟩ := idxK s 3#usize 3 rfl (by decide)
  obtain ⟨c3, hc3, vc3⟩ := rc_idxK rc 3#usize 3 rfl (by decide)
  obtain ⟨y3, hy3, vy3⟩ := sbox_umod_ok x3 c3 (by rw [vx3]; exact hB 3 (by decide))
  rw [vx3, vc3] at vy3
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 y0 y1 y2 y3 rfl (by decide) (by rw [vy0]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy1]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy2]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy3]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x4, hx4, vx4⟩ := idxK s1 4#usize 4 rfl (by decide)
  rw [ws1] at vx4; simp at vx4
  obtain ⟨c4, hc4, vc4⟩ := rc_idxK rc 4#usize 4 rfl (by decide)
  obtain ⟨y4, hy4, vy4⟩ := sbox_umod_ok x4 c4 (by rw [vx4]; exact hB 4 (by decide))
  rw [vx4, vc4] at vy4
  obtain ⟨x5, hx5, vx5⟩ := idxK s1 5#usize 5 rfl (by decide)
  rw [ws1] at vx5; simp at vx5
  obtain ⟨c5, hc5, vc5⟩ := rc_idxK rc 5#usize 5 rfl (by decide)
  obtain ⟨y5, hy5, vy5⟩ := sbox_umod_ok x5 c5 (by rw [vx5]; exact hB 5 (by decide))
  rw [vx5, vc5] at vy5
  obtain ⟨x6, hx6, vx6⟩ := idxK s1 6#usize 6 rfl (by decide)
  rw [ws1] at vx6; simp at vx6
  obtain ⟨c6, hc6, vc6⟩ := rc_idxK rc 6#usize 6 rfl (by decide)
  obtain ⟨y6, hy6, vy6⟩ := sbox_umod_ok x6 c6 (by rw [vx6]; exact hB 6 (by decide))
  rw [vx6, vc6] at vy6
  obtain ⟨x7, hx7, vx7⟩ := idxK s1 7#usize 7 rfl (by decide)
  rw [ws1] at vx7; simp at vx7
  obtain ⟨c7, hc7, vc7⟩ := rc_idxK rc 7#usize 7 rfl (by decide)
  obtain ⟨y7, hy7, vy7⟩ := sbox_umod_ok x7 c7 (by rw [vx7]; exact hB 7 (by decide))
  rw [vx7, vc7] at vy7
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 y4 y5 y6 y7 rfl (by decide) (by rw [vy4]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy5]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy6]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy7]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x8, hx8, vx8⟩ := idxK s2 8#usize 8 rfl (by decide)
  rw [ws2, ws1] at vx8; simp at vx8
  obtain ⟨c8, hc8, vc8⟩ := rc_idxK rc 8#usize 8 rfl (by decide)
  obtain ⟨y8, hy8, vy8⟩ := sbox_umod_ok x8 c8 (by rw [vx8]; exact hB 8 (by decide))
  rw [vx8, vc8] at vy8
  obtain ⟨x9, hx9, vx9⟩ := idxK s2 9#usize 9 rfl (by decide)
  rw [ws2, ws1] at vx9; simp at vx9
  obtain ⟨c9, hc9, vc9⟩ := rc_idxK rc 9#usize 9 rfl (by decide)
  obtain ⟨y9, hy9, vy9⟩ := sbox_umod_ok x9 c9 (by rw [vx9]; exact hB 9 (by decide))
  rw [vx9, vc9] at vy9
  obtain ⟨x10, hx10, vx10⟩ := idxK s2 10#usize 10 rfl (by decide)
  rw [ws2, ws1] at vx10; simp at vx10
  obtain ⟨c10, hc10, vc10⟩ := rc_idxK rc 10#usize 10 rfl (by decide)
  obtain ⟨y10, hy10, vy10⟩ := sbox_umod_ok x10 c10 (by rw [vx10]; exact hB 10 (by decide))
  rw [vx10, vc10] at vy10
  obtain ⟨x11, hx11, vx11⟩ := idxK s2 11#usize 11 rfl (by decide)
  rw [ws2, ws1] at vx11; simp at vx11
  obtain ⟨c11, hc11, vc11⟩ := rc_idxK rc 11#usize 11 rfl (by decide)
  obtain ⟨y11, hy11, vy11⟩ := sbox_umod_ok x11 c11 (by rw [vx11]; exact hB 11 (by decide))
  rw [vx11, vc11] at vy11
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 y8 y9 y10 y11 rfl (by decide) (by rw [vy8]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy9]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy10]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy11]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x12, hx12, vx12⟩ := idxK s3 12#usize 12 rfl (by decide)
  rw [ws3, ws2, ws1] at vx12; simp at vx12
  obtain ⟨c12, hc12, vc12⟩ := rc_idxK rc 12#usize 12 rfl (by decide)
  obtain ⟨y12, hy12, vy12⟩ := sbox_umod_ok x12 c12 (by rw [vx12]; exact hB 12 (by decide))
  rw [vx12, vc12] at vy12
  obtain ⟨x13, hx13, vx13⟩ := idxK s3 13#usize 13 rfl (by decide)
  rw [ws3, ws2, ws1] at vx13; simp at vx13
  obtain ⟨c13, hc13, vc13⟩ := rc_idxK rc 13#usize 13 rfl (by decide)
  obtain ⟨y13, hy13, vy13⟩ := sbox_umod_ok x13 c13 (by rw [vx13]; exact hB 13 (by decide))
  rw [vx13, vc13] at vy13
  obtain ⟨x14, hx14, vx14⟩ := idxK s3 14#usize 14 rfl (by decide)
  rw [ws3, ws2, ws1] at vx14; simp at vx14
  obtain ⟨c14, hc14, vc14⟩ := rc_idxK rc 14#usize 14 rfl (by decide)
  obtain ⟨y14, hy14, vy14⟩ := sbox_umod_ok x14 c14 (by rw [vx14]; exact hB 14 (by decide))
  rw [vx14, vc14] at vy14
  obtain ⟨x15, hx15, vx15⟩ := idxK s3 15#usize 15 rfl (by decide)
  rw [ws3, ws2, ws1] at vx15; simp at vx15
  obtain ⟨c15, hc15, vc15⟩ := rc_idxK rc 15#usize 15 rfl (by decide)
  obtain ⟨y15, hy15, vy15⟩ := sbox_umod_ok x15 c15 (by rw [vx15]; exact hB 15 (by decide))
  rw [vx15, vc15] at vy15
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 y12 y13 y14 y15 rfl (by decide) (by rw [vy12]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy13]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy14]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy15]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  simp only [hx0, hc0, hy0, hx1, hc1, hy1, hx2, hc2, hy2, hx3, hc3, hy3, hx4, hc4, hy4, hx5, hc5, hy5, hx6, hc6, hy6, hx7, hc7, hy7, hx8, hc8, hy8, hx9, hc9, hy9, hx10, hc10, hy10, hx11, hc11, hy11, hx12, hc12, hy12, hx13, hc13, hy13, hx14, hc14, hy14, hx15, hc15, hy15, hs1, hs2, hs3, hs4, solmath_fields.baby_bear.BabyBear.get, bind_ok]
  refine ⟨s4, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [vy0, vy1, vy2, vy3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [vy4, vy5, vy6, vy7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [vy8, vy9, vy10, vy11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  rw [ws4]; simp only [vy12, vy13, vy14, vy15]
  have hdiv : 4 * (k / 4) = 12 := by omega
  unfold blockN; simp only [hdiv]; interval_cases k <;> simp

theorem sum_ico_expand (f : ℕ → ℕ) : ∑ k ∈ Finset.Ico 1 16, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  rw [Finset.sum_Ico_succ_top (by decide : 1 ≤ 15), Finset.sum_Ico_succ_top (by decide : 1 ≤ 14), Finset.sum_Ico_succ_top (by decide : 1 ≤ 13), Finset.sum_Ico_succ_top (by decide : 1 ≤ 12), Finset.sum_Ico_succ_top (by decide : 1 ≤ 11), Finset.sum_Ico_succ_top (by decide : 1 ≤ 10), Finset.sum_Ico_succ_top (by decide : 1 ≤ 9), Finset.sum_Ico_succ_top (by decide : 1 ≤ 8), Finset.sum_Ico_succ_top (by decide : 1 ≤ 7), Finset.sum_Ico_succ_top (by decide : 1 ≤ 6), Finset.sum_Ico_succ_top (by decide : 1 ≤ 5), Finset.sum_Ico_succ_top (by decide : 1 ≤ 4), Finset.sum_Ico_succ_top (by decide : 1 ≤ 3), Finset.sum_Ico_succ_top (by decide : 1 ≤ 2), Finset.sum_Ico_succ_top (by decide : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty, Nat.zero_add]

theorem col_to_partial_1_ok (s : Lanes) (hB : ∀ m < 4, lane s (1 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.baby_bear.w16.col_to_partial_1 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 1 % p + columnsN (lane s) 5 % p + columnsN (lane s) 9 % p + columnsN (lane s) 13 % p ∧
      ∀ j < 16, lane s' j = if j % 4 = 1 then columnsN (lane s) j % p else lane s j := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w16.col_to_partial_1
  obtain ⟨x0, hx0, vx0⟩ := idxK s 1#usize 1 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 5#usize 5 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 9#usize 9 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 13#usize 13 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  simp only [hx0, hx1, hx2, hx3, solmath_fields.baby_bear.BabyBear.reduce, baby_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = sum at t3 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 1 % p := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv0 : v0.val < p := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 5 % p := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv1 : v1.val < p := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 9 % p := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv2 : v2.val < p := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 13 % p := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv3 : v3.val < p := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 1#usize 1 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 5#usize 5 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 9#usize 9 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 13#usize 13 v3 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, bind_ok]
  refine ⟨_, u4, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3)).val = _
    rw [r3, hv0, hv1, hv2, hv3]
  · intro j hj
    rw [wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 1
    · rw [ite_eq_left hmod]
      have hj' : j = 1 ∨ j = 5 ∨ j = 9 ∨ j = 13 := by omega
      rcases hj' with h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem col_to_partial_2_ok (s : Lanes) (hB : ∀ m < 4, lane s (2 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.baby_bear.w16.col_to_partial_2 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 2 % p + columnsN (lane s) 6 % p + columnsN (lane s) 10 % p + columnsN (lane s) 14 % p ∧
      ∀ j < 16, lane s' j = if j % 4 = 2 then columnsN (lane s) j % p else lane s j := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w16.col_to_partial_2
  obtain ⟨x0, hx0, vx0⟩ := idxK s 2#usize 2 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 6#usize 6 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 10#usize 10 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 14#usize 14 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  simp only [hx0, hx1, hx2, hx3, solmath_fields.baby_bear.BabyBear.reduce, baby_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = sum at t3 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 2 % p := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv0 : v0.val < p := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 6 % p := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv1 : v1.val < p := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 10 % p := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv2 : v2.val < p := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 14 % p := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv3 : v3.val < p := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 2#usize 2 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 6#usize 6 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 10#usize 10 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 14#usize 14 v3 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, bind_ok]
  refine ⟨_, u4, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3)).val = _
    rw [r3, hv0, hv1, hv2, hv3]
  · intro j hj
    rw [wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 2
    · rw [ite_eq_left hmod]
      have hj' : j = 2 ∨ j = 6 ∨ j = 10 ∨ j = 14 := by omega
      rcases hj' with h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem col_to_partial_3_ok (s : Lanes) (hB : ∀ m < 4, lane s (3 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.baby_bear.w16.col_to_partial_3 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 3 % p + columnsN (lane s) 7 % p + columnsN (lane s) 11 % p + columnsN (lane s) 15 % p ∧
      ∀ j < 16, lane s' j = if j % 4 = 3 then columnsN (lane s) j % p else lane s j := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w16.col_to_partial_3
  obtain ⟨x0, hx0, vx0⟩ := idxK s 3#usize 3 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 7#usize 7 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 11#usize 11 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 15#usize 15 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  simp only [hx0, hx1, hx2, hx3, solmath_fields.baby_bear.BabyBear.reduce, baby_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = sum at t3 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 3 % p := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv0 : v0.val < p := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 7 % p := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv1 : v1.val < p := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 11 % p := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv2 : v2.val < p := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 15 % p := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv3 : v3.val < p := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 3#usize 3 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 7#usize 7 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 11#usize 11 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 15#usize 15 v3 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, bind_ok]
  refine ⟨_, u4, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3)).val = _
    rw [r3, hv0, hv1, hv2, hv3]
  · intro j hj
    rw [wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 3
    · rw [ite_eq_left hmod]
      have hj' : j = 3 ∨ j = 7 ∨ j = 11 ∨ j = 15 := by omega
      rcases hj' with h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem cols_to_partial_ok (s : Lanes) (hB : ∀ k < 16, lane s k < 7 * p) :
    ∃ s0 rest s', poseidon2.baby_bear.w16.cols_to_partial s = .ok ((s0, rest), s') ∧
      s0.val = columnsN (lane s) 0 ∧
      (∀ k, 1 ≤ k → k < 16 → lane s' k = columnsN (lane s) k % p) ∧
      rest.val = ∑ k ∈ Finset.Ico 1 16, lane s' k := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w16.cols_to_partial
  obtain ⟨x0, hx0, vx0⟩ := idxK s 0#usize 0 rfl (by decide)
  have B0 : x0.val < 7 * p := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 4#usize 4 rfl (by decide)
  have B1 : x1.val < 7 * p := by rw [vx1]; exact hB 4 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 8#usize 8 rfl (by decide)
  have B2 : x2.val < 7 * p := by rw [vx2]; exact hB 8 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 12#usize 12 rfl (by decide)
  have B3 : x3.val < 7 * p := by rw [vx3]; exact hB 12 (by decide)
  simp only [hx0, hx1, hx2, hx3, solmath_fields.baby_bear.BabyBear.reduce, baby_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = sum0 at t3 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum0).val = x0.val + sum0.val := add64 (by omega)
  set s0 : U64 := core.num.U64.wrapping_add x0 sum0
  have hs0 : s0.val = columnsN (lane s) 0 := by
    simp only [s0, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; omega
  have ha_x1 : (core.num.U64.wrapping_add x1 sum0).val = x1.val + sum0.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum0) pU
  have hv1 : v1.val = columnsN (lane s) 4 % p := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv1 : v1.val < p := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum0).val = x2.val + sum0.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum0) pU
  have hv2 : v2.val = columnsN (lane s) 8 % p := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv2 : v2.val < p := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum0).val = x3.val + sum0.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum0) pU
  have hv3 : v3.val = columnsN (lane s) 12 % p := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv3 : v3.val < p := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 4#usize 4 v1 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 8#usize 8 v2 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 12#usize 12 v3 rfl (by decide)
  set rest0 : U64 := (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3)
  have hrest0 : rest0.val = v1.val + v2.val + v3.val := by
    simp only [rest0]
    have rr2 : (core.num.U64.wrapping_add v1 v2).val = v1.val + v2.val := add64 (by omega)
    have rr3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3).val = v1.val + v2.val + v3.val := by rw [add64 (by rw [rr2]; omega), rr2]
    exact rr3
  have hB_u : ∀ c : ℕ, 1 ≤ c → c < 4 → ∀ m < 4, lane u3 (c + 4 * m) = lane s (c + 4 * m) := by
    intro c hc1 hc4 m hm; rw [wu3, wu2, wu1]; split_ifs <;> first | rfl | omega
  have hcol_eq : ∀ (u : Lanes) (c : ℕ), c < 4 → (∀ j < 16, j % 4 = c → lane u j = lane s j) →
      ∀ j < 16, j % 4 = c → columnsN (lane u) j = columnsN (lane s) j := by
    intro u c hc hu j hj hm; unfold columnsN; rw [hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega)]
  obtain ⟨r1, s4, hc1, vr1, ws4⟩ := col_to_partial_1_ok u3 (fun m hm => by rw [hB_u 1 (by decide) (by decide) m hm]; have := hB (1 + 4 * m) (by omega); omega)
  obtain ⟨r2, s5, hc2, vr2, ws5⟩ := col_to_partial_2_ok s4 (fun m hm => by rw [ws4 _ (by omega), ite_eq_right (by omega), hB_u 2 (by decide) (by decide) m hm]; have := hB (2 + 4 * m) (by omega); omega)
  obtain ⟨r3, s6, hc3, vr3, ws6⟩ := col_to_partial_3_ok s5 (fun m hm => by rw [ws5 _ (by omega), ite_eq_right (by omega), ws4 _ (by omega), ite_eq_right (by omega), hB_u 3 (by decide) (by decide) m hm]; have := hB (3 + 4 * m) (by omega); omega)
  have hce1 : ∀ j < 16, j % 4 = 1 → columnsN (lane u3) j = columnsN (lane s) j := hcol_eq u3 1 (by decide) (fun j hj hm => by rw [wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  have hce2 : ∀ j < 16, j % 4 = 2 → columnsN (lane s4) j = columnsN (lane s) j := hcol_eq s4 2 (by decide) (fun j hj hm => by rw [ws4 j hj, ite_eq_right (by omega), wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  have hce3 : ∀ j < 16, j % 4 = 3 → columnsN (lane s5) j = columnsN (lane s) j := hcol_eq s5 3 (by decide) (fun j hj hm => by rw [ws5 j hj, ite_eq_right (by omega), ws4 j hj, ite_eq_right (by omega), wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  rw [hce1 1 (by decide) (by decide), hce1 5 (by decide) (by decide), hce1 9 (by decide) (by decide), hce1 13 (by decide) (by decide)] at vr1
  rw [hce2 2 (by decide) (by decide), hce2 6 (by decide) (by decide), hce2 10 (by decide) (by decide), hce2 14 (by decide) (by decide)] at vr2
  rw [hce3 3 (by decide) (by decide), hce3 7 (by decide) (by decide), hce3 11 (by decide) (by decide), hce3 15 (by decide) (by decide)] at vr3
  have hlanes : ∀ k, 1 ≤ k → k < 16 → lane s6 k = columnsN (lane s) k % p := by
    intro k hk1 hkW; rw [ws6 k hkW]
    by_cases m3 : k % 4 = 3
    · rw [ite_eq_left m3, hce3 k hkW m3]
    · rw [ite_eq_right m3, ws5 k hkW]; by_cases m2 : k % 4 = 2
      · rw [ite_eq_left m2, hce2 k hkW m2]
      · rw [ite_eq_right m2, ws4 k hkW]; by_cases m1 : k % 4 = 1
        · rw [ite_eq_left m1, hce1 k hkW m1]
        · rw [ite_eq_right m1, wu3, wu2, wu1]
          have hk0 : k = 4 ∨ k = 8 ∨ k = 12 := by omega
          rcases hk0 with h | h | h <;> subst h <;> simp [hv1, hv2, hv3]
  simp only [hu1, hu2, hu3, bind_ok]; rw [hc1, bind_ok_pair, hc2, bind_ok_pair, hc3, bind_ok_pair]
  refine ⟨s0, _, s6, rfl, hs0, hlanes, ?_⟩
  have Br1 : r1.val < 4 * p := by rw [vr1]; have := Nat.mod_lt (columnsN (lane s) 1) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 5) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 9) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 13) (by decide : 0 < p); omega
  have Br2 : r2.val < 4 * p := by rw [vr2]; have := Nat.mod_lt (columnsN (lane s) 2) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 6) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 10) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 14) (by decide : 0 < p); omega
  have Br3 : r3.val < 4 * p := by rw [vr3]; have := Nat.mod_lt (columnsN (lane s) 3) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 7) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 11) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 15) (by decide : 0 < p); omega
  have ha1 : (core.num.U64.wrapping_add rest0 r1).val = rest0.val + r1.val := add64 (by omega)
  have ha2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2).val = rest0.val + r1.val + r2.val := by rw [add64 (by rw [ha1]; omega), ha1]
  have ha3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2) r3).val = rest0.val + r1.val + r2.val + r3.val := by rw [add64 (by rw [ha2]; omega), ha2]
  change (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2) r3).val = _
  rw [ha3, hrest0, hv1, hv2, hv3, vr1, vr2, vr3]
  rw [sum_ico_expand (lane s6)]
  simp only [hlanes 1 (by decide) (by decide), hlanes 2 (by decide) (by decide), hlanes 3 (by decide) (by decide), hlanes 4 (by decide) (by decide), hlanes 5 (by decide) (by decide), hlanes 6 (by decide) (by decide), hlanes 7 (by decide) (by decide), hlanes 8 (by decide) (by decide), hlanes 9 (by decide) (by decide), hlanes 10 (by decide) (by decide), hlanes 11 (by decide) (by decide), hlanes 12 (by decide) (by decide), hlanes 13 (by decide) (by decide), hlanes 14 (by decide) (by decide), hlanes 15 (by decide) (by decide)]
  omega

theorem partial_lane_ok (s : Lanes) (i : Usize) (sum rest : U64)
    (hi : i.val < 16) (hs : lane s i.val < p) (hsum : sum.val < 16 * p) (hrest : rest.val < 16 * p) :
    ∃ rest' s', poseidon2.baby_bear.w16.partial_lane s i sum rest = .ok (rest', s') ∧
      rest'.val = rest.val + (sum.val + lane s i.val * dg i.val) % p ∧
      ∀ k, lane s' k = if k = i.val then (sum.val + lane s i.val * dg i.val) % p else lane s k := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w16.partial_lane
  obtain ⟨x, hx, vx⟩ := idx s i hi
  have hd := index_ok poseidon2.baby_bear.w16.DIAG i hi
  have vd : (poseidon2.baby_bear.w16.DIAG.val[i.val]'(by have := poseidon2.baby_bear.w16.DIAG.property; have h2 : (16#usize).val = 16 := rfl; omega)).val = dg i.val := by
    unfold dg; rw [List.getD_eq_getElem]
  simp only [hx, hd, p64_ok, remP, lift, bind_ok]
  generalize (poseidon2.baby_bear.w16.DIAG.val[i.val]'_) = d at vd ⊢
  have Bx : x.val < 2 ^ 31 := by rw [vx]; exact lt_trans hs (by decide)
  have Bd : d.val < 2 ^ 32 := u32_lt d
  have Bp : x.val * d.val < 2 ^ 63 := lt_of_lt_of_le (Nat.mul_lt_mul'' Bx Bd) (by decide)
  have hmul : (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)).val = lane s i.val * dg i.val := by
    rw [mul64 (by rw [cast64]; omega), cast64, vx, vd]
  rw [vx, vd] at Bp
  set v : U64 := umod (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d))) pU
  have hv : v.val = (sum.val + lane s i.val * dg i.val) % p := by
    simp only [v, umodP_val]; rw [add64 (by rw [hmul]; omega), hmul]
  have Bv : v.val < p := by rw [hv]; exact Nat.mod_lt _ (by decide)
  obtain ⟨s', hupd, ws'⟩ := upd s i v hi
  simp only [hupd, bind_ok]
  refine ⟨core.num.U64.wrapping_add rest v, s', rfl, ?_, fun k => ?_⟩
  · rw [add64 (by omega), hv]
  · rw [ws', hv]

theorem partial_lane_okK (s : Lanes) (i : Usize) (k : ℕ) (sum rest : U64)
    (hk : i.val = k) (hi : k < 16) (hs : lane s k < p) (hsum : sum.val < 16 * p) (hrest : rest.val < 16 * p) :
    ∃ rest' s', poseidon2.baby_bear.w16.partial_lane s i sum rest = .ok (rest', s') ∧
      rest'.val = rest.val + (sum.val + lane s k * dg k) % p ∧
      ∀ j, lane s' j = if j = k then (sum.val + lane s k * dg k) % p else lane s j := by
  obtain ⟨r', s', hok, vr', ws'⟩ := partial_lane_ok s i sum rest (by omega) (by rw [hk]; exact hs) hsum hrest
  exact ⟨r', s', hok, by rw [vr', hk], fun j => by rw [ws' j, hk]⟩

theorem partial_step_ok (s : Lanes) (s0 rest : U64) (rc : U32)
    (hs0 : s0.val < 2 ^ 40) (hB : ∀ k, 1 ≤ k → k < 16 → lane s k < p)
    (hrest : rest.val = ∑ k ∈ Finset.Ico 1 16, lane s k) :
    let x0 := ((s0.val + rc.val) % p) ^ 7 % p
    let S := rest.val + x0
    ∃ next_s0 next_rest s', poseidon2.baby_bear.w16.partial_step s s0 rest rc = .ok ((next_s0, next_rest), s') ∧
      next_s0.val = rest.val + p - x0 ∧
      (∀ k, 1 ≤ k → k < 16 → lane s' k = (S + lane s k * dg k) % p) ∧
      next_rest.val = ∑ k ∈ Finset.Ico 1 16, lane s' k := by
  intro x0 S
  have hp : p = 2013265921 := rfl
  have Brc : rc.val < 2 ^ 32 := u32_lt rc
  have hrest_lt : rest.val < 15 * p := by
    rw [hrest, sum_ico_expand]
    have := hB 1 (by decide) (by decide); have := hB 2 (by decide) (by decide); have := hB 3 (by decide) (by decide); have := hB 4 (by decide) (by decide); have := hB 5 (by decide) (by decide); have := hB 6 (by decide) (by decide); have := hB 7 (by decide) (by decide); have := hB 8 (by decide) (by decide); have := hB 9 (by decide) (by decide); have := hB 10 (by decide) (by decide); have := hB 11 (by decide) (by decide); have := hB 12 (by decide) (by decide); have := hB 13 (by decide) (by decide); have := hB 14 (by decide) (by decide); have := hB 15 (by decide) (by decide); omega
  unfold poseidon2.baby_bear.w16.partial_step
  simp only [p64_ok, remP, lift, bind_ok]
  obtain ⟨ux0, hx0, vx0⟩ := sbox_umod_ok s0 rc hs0
  rw [hx0, bind_ok]
  change ux0.val = x0 at vx0
  have Bx0 : ux0.val < p := by rw [vx0]; exact Nat.mod_lt _ (by decide)
  set sum : U64 := core.num.U64.wrapping_add rest ux0
  have hsum : sum.val = S := by simp only [sum, S]; rw [add64 (by omega), vx0]
  have Bsum : sum.val < 16 * p := by rw [hsum]; omega
  have hns0 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest pU) ux0).val = rest.val + p - x0 := by
    have ha : (core.num.U64.wrapping_add rest pU).val = rest.val + p := by rw [add64 (by rw [p64_val]; omega), p64_val]
    rw [sub64 (by rw [ha]; omega), ha, vx0]
  obtain ⟨r1, s1, hp1, vr1, ws1⟩ := partial_lane_okK s 1#usize 1 sum 0#u64 rfl (by decide) (hB 1 (by decide) (by decide)) Bsum (by change (0 : ℕ) < 16 * p; omega)
  obtain ⟨r2, s2, hp2, vr2, ws2⟩ := partial_lane_okK s1 2#usize 2 sum r1 rfl (by decide) (by rw [ws1]; simp; exact hB 2 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); omega)
  have eq2 : lane s1 2 = lane s 2 := by rw [ws1]; simp
  rw [eq2] at vr2 ws2
  obtain ⟨r3, s3, hp3, vr3, ws3⟩ := partial_lane_okK s2 3#usize 3 sum r2 rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 3 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); omega)
  have eq3 : lane s2 3 = lane s 3 := by rw [ws2, ws1]; simp
  rw [eq3] at vr3 ws3
  obtain ⟨r4, s4, hp4, vr4, ws4⟩ := partial_lane_okK s3 4#usize 4 sum r3 rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 4 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); omega)
  have eq4 : lane s3 4 = lane s 4 := by rw [ws3, ws2, ws1]; simp
  rw [eq4] at vr4 ws4
  obtain ⟨r5, s5, hp5, vr5, ws5⟩ := partial_lane_okK s4 5#usize 5 sum r4 rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 5 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); omega)
  have eq5 : lane s4 5 = lane s 5 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq5] at vr5 ws5
  obtain ⟨r6, s6, hp6, vr6, ws6⟩ := partial_lane_okK s5 6#usize 6 sum r5 rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 6 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); omega)
  have eq6 : lane s5 6 = lane s 6 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq6] at vr6 ws6
  obtain ⟨r7, s7, hp7, vr7, ws7⟩ := partial_lane_okK s6 7#usize 7 sum r6 rfl (by decide) (by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 7 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); omega)
  have eq7 : lane s6 7 = lane s 7 := by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq7] at vr7 ws7
  obtain ⟨r8, s8, hp8, vr8, ws8⟩ := partial_lane_okK s7 8#usize 8 sum r7 rfl (by decide) (by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 8 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < p); omega)
  have eq8 : lane s7 8 = lane s 8 := by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq8] at vr8 ws8
  obtain ⟨r9, s9, hp9, vr9, ws9⟩ := partial_lane_okK s8 9#usize 9 sum r8 rfl (by decide) (by rw [ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 9 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < p); omega)
  have eq9 : lane s8 9 = lane s 9 := by rw [ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq9] at vr9 ws9
  obtain ⟨r10, s10, hp10, vr10, ws10⟩ := partial_lane_okK s9 10#usize 10 sum r9 rfl (by decide) (by rw [ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 10 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); omega)
  have eq10 : lane s9 10 = lane s 10 := by rw [ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq10] at vr10 ws10
  obtain ⟨r11, s11, hp11, vr11, ws11⟩ := partial_lane_okK s10 11#usize 11 sum r10 rfl (by decide) (by rw [ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 11 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); omega)
  have eq11 : lane s10 11 = lane s 11 := by rw [ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq11] at vr11 ws11
  obtain ⟨r12, s12, hp12, vr12, ws12⟩ := partial_lane_okK s11 12#usize 12 sum r11 rfl (by decide) (by rw [ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 12 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr11, vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < p); omega)
  have eq12 : lane s11 12 = lane s 12 := by rw [ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq12] at vr12 ws12
  obtain ⟨r13, s13, hp13, vr13, ws13⟩ := partial_lane_okK s12 13#usize 13 sum r12 rfl (by decide) (by rw [ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 13 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr12, vr11, vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < p); omega)
  have eq13 : lane s12 13 = lane s 13 := by rw [ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq13] at vr13 ws13
  obtain ⟨r14, s14, hp14, vr14, ws14⟩ := partial_lane_okK s13 14#usize 14 sum r13 rfl (by decide) (by rw [ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 14 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr13, vr12, vr11, vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < p); omega)
  have eq14 : lane s13 14 = lane s 14 := by rw [ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq14] at vr14 ws14
  obtain ⟨r15, s15, hp15, vr15, ws15⟩ := partial_lane_okK s14 15#usize 15 sum r14 rfl (by decide) (by rw [ws14, ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 15 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr14, vr13, vr12, vr11, vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 14 * dg 14) (by decide : 0 < p); omega)
  have eq15 : lane s14 15 = lane s 15 := by rw [ws14, ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq15] at vr15 ws15
  rw [hp1, bind_ok_pair, hp2, bind_ok_pair, hp3, bind_ok_pair, hp4, bind_ok_pair, hp5, bind_ok_pair, hp6, bind_ok_pair, hp7, bind_ok_pair, hp8, bind_ok_pair, hp9, bind_ok_pair, hp10, bind_ok_pair, hp11, bind_ok_pair, hp12, bind_ok_pair, hp13, bind_ok_pair, hp14, bind_ok_pair, hp15, bind_ok_pair]
  refine ⟨_, r15, s15, rfl, hns0, ?_, ?_⟩
  · intro k hk1 hk16
    interval_cases k <;> (rw [ws15, ws14, ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1, hsum]; simp)
  · rw [sum_ico_expand (lane s15), vr15, vr14, vr13, vr12, vr11, vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1]
    have hvs : ∀ k, 1 ≤ k → k < 16 → lane s15 k = (sum.val + lane s k * dg k) % p := by
      intro k hk1 hk16; interval_cases k <;> (rw [ws15, ws14, ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp)
    simp only [hvs 1 (by decide) (by decide), hvs 2 (by decide) (by decide), hvs 3 (by decide) (by decide), hvs 4 (by decide) (by decide), hvs 5 (by decide) (by decide), hvs 6 (by decide) (by decide), hvs 7 (by decide) (by decide), hvs 8 (by decide) (by decide), hvs 9 (by decide) (by decide), hvs 10 (by decide) (by decide), hvs 11 (by decide) (by decide), hvs 12 (by decide) (by decide), hvs 13 (by decide) (by decide), hvs 14 (by decide) (by decide), hvs 15 (by decide) (by decide)]
    have h0 : (0#u64).val = 0 := rfl; rw [h0]; omega

theorem last_partial_sbox_ok (s : Lanes) (i : Usize) (sum : U64)
    (hi : i.val < 16) (hs : lane s i.val < p) (hsum : sum.val < 16 * p) :
    ∃ y, poseidon2.baby_bear.w16.last_partial_sbox s i sum = .ok y ∧
      y.val = ((sum.val + lane s i.val * dg i.val +
        con (poseidon2.baby_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) i.val) % p) ^ 7 % p := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w16.last_partial_sbox
  obtain ⟨x, hx, vx⟩ := idx s i hi
  have hd := index_ok poseidon2.baby_bear.w16.DIAG i hi
  have vd : (poseidon2.baby_bear.w16.DIAG.val[i.val]'(by have := poseidon2.baby_bear.w16.DIAG.property; have h2 : (16#usize).val = 16 := rfl; omega)).val = dg i.val := by
    unfold dg; rw [List.getD_eq_getElem]
  have hf0 := table_idxK poseidon2.baby_bear.w16.FINAL 0#usize 0 (Array.repeat 16#usize 0#u32) rfl (by decide)
  obtain ⟨cf, hcf, vcf⟩ := rc_idx (poseidon2.baby_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) i hi
  simp only [hx, hd, hf0, hcf, p64_ok, remP, lift, bind_ok]
  generalize (poseidon2.baby_bear.w16.DIAG.val[i.val]'_) = d at vd ⊢
  have Bx : x.val < 2 ^ 31 := by rw [vx]; exact lt_trans hs (by decide)
  have Bd : d.val < 2 ^ 32 := u32_lt d
  have Bp : x.val * d.val < 2 ^ 63 := lt_of_lt_of_le (Nat.mul_lt_mul'' Bx Bd) (by decide)
  have hmul : (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)).val = lane s i.val * dg i.val := by
    rw [mul64 (by rw [cast64]; omega), cast64, vx, vd]
  rw [vx, vd] at Bp
  have hadd1 : (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d))).val =
      sum.val + lane s i.val * dg i.val := by
    rw [add64 (by rw [hmul]; omega), hmul]
  have Bcf : cf.val < 2 ^ 32 := u32_lt cf
  have hadd2 : (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)).val = sum.val + lane s i.val * dg i.val + cf.val := by
    rw [add64 (by rw [hadd1, cast64]; omega), hadd1, cast64]
  have hmod : (umod (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)) pU).val =
      (sum.val + lane s i.val * dg i.val + con (poseidon2.baby_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) i.val) % p := by
    rw [umodP_val, hadd2, vcf]
  have Bmod : (umod (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)) pU).val < 2 ^ 31 := by
    rw [hmod]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y, hy, vy⟩ := sbox_ok _ Bmod
  rw [hmod] at vy
  exact ⟨y, hy, vy⟩

theorem last_partial_sbox_okK (s : Lanes) (i : Usize) (k : ℕ) (sum : U64)
    (hk : i.val = k) (hi : k < 16) (hs : lane s k < p) (hsum : sum.val < 16 * p) :
    ∃ y, poseidon2.baby_bear.w16.last_partial_sbox s i sum = .ok y ∧
      y.val = ((sum.val + lane s k * dg k +
        con (poseidon2.baby_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) k) % p) ^ 7 % p := by
  obtain ⟨y, hy, vy⟩ := last_partial_sbox_ok s i sum (by omega) (by rw [hk]; exact hs) hsum
  exact ⟨y, hy, by rw [vy, hk]⟩

theorem last_partial_and_final0_blocks_ok (s : Lanes) (s0 rest : U64)
    (hs0 : s0.val < 2 ^ 40) (hB : ∀ k, 1 ≤ k → k < 16 → lane s k < p)
    (hrest : rest.val = ∑ k ∈ Finset.Ico 1 16, lane s k) :
    let x0 := ((s0.val + (poseidon2.baby_bear.w16.INTERNAL.val.getD 12 0#u32).val) % p) ^ 7 % p
    let S := rest.val + x0
    let f := fun k =>
      if k = 0 then ((rest.val + p - x0 + con (poseidon2.baby_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) 0) % p) ^ 7 % p
      else ((S + lane s k * dg k + con (poseidon2.baby_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) k) % p) ^ 7 % p
    ∃ t, poseidon2.baby_bear.w16.last_partial_and_final0_blocks s s0 rest = .ok t ∧
      ∀ k < 16, lane t k = blockN f k := by
  intro x0 S f
  have hp : p = 2013265921 := rfl
  have hrest_lt : rest.val < 15 * p := by
    rw [hrest, sum_ico_expand]
    have := hB 1 (by decide) (by decide); have := hB 2 (by decide) (by decide); have := hB 3 (by decide) (by decide); have := hB 4 (by decide) (by decide); have := hB 5 (by decide) (by decide); have := hB 6 (by decide) (by decide); have := hB 7 (by decide) (by decide); have := hB 8 (by decide) (by decide); have := hB 9 (by decide) (by decide); have := hB 10 (by decide) (by decide); have := hB 11 (by decide) (by decide); have := hB 12 (by decide) (by decide); have := hB 13 (by decide) (by decide); have := hB 14 (by decide) (by decide); have := hB 15 (by decide) (by decide); omega
  unfold poseidon2.baby_bear.w16.last_partial_and_final0_blocks poseidon2.baby_bear.w16.block4_0 poseidon2.baby_bear.w16.block4_4 poseidon2.baby_bear.w16.block4_8 poseidon2.baby_bear.w16.block4_12
  have hi_rc := table_idxK poseidon2.baby_bear.w16.INTERNAL 12#usize 12 0#u32 rfl (by decide)
  obtain ⟨ux0, hx0, vx0⟩ := sbox_umod_ok s0 (poseidon2.baby_bear.w16.INTERNAL.val.getD 12 0#u32) hs0
  have hf0 := table_idxK poseidon2.baby_bear.w16.FINAL 0#usize 0 (Array.repeat 16#usize 0#u32) rfl (by decide)
  obtain ⟨cf0, hcf0, vcf0⟩ := rc_idxK (poseidon2.baby_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) 0#usize 0 rfl (by decide)
  simp only [hi_rc, hf0, hcf0, p64_ok, remP, lift, bind_ok]
  rw [hx0, bind_ok]
  change ux0.val = x0 at vx0
  have Bx0 : ux0.val < p := by rw [vx0]; exact Nat.mod_lt _ (by decide)
  set sum : U64 := core.num.U64.wrapping_add rest ux0
  have hsum : sum.val = S := by simp only [sum, S]; rw [add64 (by omega), vx0]
  have Bsum : sum.val < 16 * p := by rw [hsum]; omega
  set v0 : U64 := core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest pU) ux0
  have hv0 : v0.val = rest.val + p - x0 := by
    have ha : (core.num.U64.wrapping_add rest pU).val = rest.val + p := by rw [add64 (by rw [p64_val]; omega), p64_val]
    simp only [v0]; rw [sub64 (by rw [ha]; omega), ha, vx0]
  have Bv0 : v0.val < 2 ^ 40 := by rw [hv0]; omega
  obtain ⟨y0, hy0, vy0⟩ := sbox_umod_ok v0 cf0 Bv0
  rw [hv0, vcf0] at vy0
  have By0 : y0.val < 2 ^ 40 := by rw [vy0]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y1, hy1, vy1⟩ := last_partial_sbox_okK s 1#usize 1 sum rfl (by decide) (hB 1 (by decide) (by decide)) Bsum
  rw [hsum] at vy1
  have By1 : y1.val < 2 ^ 40 := by rw [vy1]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y2, hy2, vy2⟩ := last_partial_sbox_okK s 2#usize 2 sum rfl (by decide) (hB 2 (by decide) (by decide)) Bsum
  rw [hsum] at vy2
  have By2 : y2.val < 2 ^ 40 := by rw [vy2]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y3, hy3, vy3⟩ := last_partial_sbox_okK s 3#usize 3 sum rfl (by decide) (hB 3 (by decide) (by decide)) Bsum
  rw [hsum] at vy3
  have By3 : y3.val < 2 ^ 40 := by rw [vy3]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 y0 y1 y2 y3 rfl (by decide) By0 By1 By2 By3
  obtain ⟨y4, hy4, vy4⟩ := last_partial_sbox_okK s1 4#usize 4 sum rfl (by decide) (by rw [ws1]; simp; exact hB 4 (by decide) (by decide)) Bsum
  have eq4 : lane s1 4 = lane s 4 := by rw [ws1]; simp
  rw [eq4] at vy4
  rw [hsum] at vy4
  have By4 : y4.val < 2 ^ 40 := by rw [vy4]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y5, hy5, vy5⟩ := last_partial_sbox_okK s1 5#usize 5 sum rfl (by decide) (by rw [ws1]; simp; exact hB 5 (by decide) (by decide)) Bsum
  have eq5 : lane s1 5 = lane s 5 := by rw [ws1]; simp
  rw [eq5] at vy5
  rw [hsum] at vy5
  have By5 : y5.val < 2 ^ 40 := by rw [vy5]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y6, hy6, vy6⟩ := last_partial_sbox_okK s1 6#usize 6 sum rfl (by decide) (by rw [ws1]; simp; exact hB 6 (by decide) (by decide)) Bsum
  have eq6 : lane s1 6 = lane s 6 := by rw [ws1]; simp
  rw [eq6] at vy6
  rw [hsum] at vy6
  have By6 : y6.val < 2 ^ 40 := by rw [vy6]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y7, hy7, vy7⟩ := last_partial_sbox_okK s1 7#usize 7 sum rfl (by decide) (by rw [ws1]; simp; exact hB 7 (by decide) (by decide)) Bsum
  have eq7 : lane s1 7 = lane s 7 := by rw [ws1]; simp
  rw [eq7] at vy7
  rw [hsum] at vy7
  have By7 : y7.val < 2 ^ 40 := by rw [vy7]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 y4 y5 y6 y7 rfl (by decide) By4 By5 By6 By7
  obtain ⟨y8, hy8, vy8⟩ := last_partial_sbox_okK s2 8#usize 8 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 8 (by decide) (by decide)) Bsum
  have eq8 : lane s2 8 = lane s 8 := by rw [ws2, ws1]; simp
  rw [eq8] at vy8
  rw [hsum] at vy8
  have By8 : y8.val < 2 ^ 40 := by rw [vy8]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y9, hy9, vy9⟩ := last_partial_sbox_okK s2 9#usize 9 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 9 (by decide) (by decide)) Bsum
  have eq9 : lane s2 9 = lane s 9 := by rw [ws2, ws1]; simp
  rw [eq9] at vy9
  rw [hsum] at vy9
  have By9 : y9.val < 2 ^ 40 := by rw [vy9]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y10, hy10, vy10⟩ := last_partial_sbox_okK s2 10#usize 10 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 10 (by decide) (by decide)) Bsum
  have eq10 : lane s2 10 = lane s 10 := by rw [ws2, ws1]; simp
  rw [eq10] at vy10
  rw [hsum] at vy10
  have By10 : y10.val < 2 ^ 40 := by rw [vy10]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y11, hy11, vy11⟩ := last_partial_sbox_okK s2 11#usize 11 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 11 (by decide) (by decide)) Bsum
  have eq11 : lane s2 11 = lane s 11 := by rw [ws2, ws1]; simp
  rw [eq11] at vy11
  rw [hsum] at vy11
  have By11 : y11.val < 2 ^ 40 := by rw [vy11]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 y8 y9 y10 y11 rfl (by decide) By8 By9 By10 By11
  obtain ⟨y12, hy12, vy12⟩ := last_partial_sbox_okK s3 12#usize 12 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 12 (by decide) (by decide)) Bsum
  have eq12 : lane s3 12 = lane s 12 := by rw [ws3, ws2, ws1]; simp
  rw [eq12] at vy12
  rw [hsum] at vy12
  have By12 : y12.val < 2 ^ 40 := by rw [vy12]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y13, hy13, vy13⟩ := last_partial_sbox_okK s3 13#usize 13 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 13 (by decide) (by decide)) Bsum
  have eq13 : lane s3 13 = lane s 13 := by rw [ws3, ws2, ws1]; simp
  rw [eq13] at vy13
  rw [hsum] at vy13
  have By13 : y13.val < 2 ^ 40 := by rw [vy13]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y14, hy14, vy14⟩ := last_partial_sbox_okK s3 14#usize 14 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 14 (by decide) (by decide)) Bsum
  have eq14 : lane s3 14 = lane s 14 := by rw [ws3, ws2, ws1]; simp
  rw [eq14] at vy14
  rw [hsum] at vy14
  have By14 : y14.val < 2 ^ 40 := by rw [vy14]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y15, hy15, vy15⟩ := last_partial_sbox_okK s3 15#usize 15 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 15 (by decide) (by decide)) Bsum
  have eq15 : lane s3 15 = lane s 15 := by rw [ws3, ws2, ws1]; simp
  rw [eq15] at vy15
  rw [hsum] at vy15
  have By15 : y15.val < 2 ^ 40 := by rw [vy15]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 y12 y13 y14 y15 rfl (by decide) By12 By13 By14 By15
  simp only [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11, hy12, hy13, hy14, hy15, hs1, hs2, hs3, hs4, solmath_fields.baby_bear.BabyBear.get, bind_ok]
  refine ⟨s4, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [vy0, vy1, vy2, vy3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [vy4, vy5, vy6, vy7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [vy8, vy9, vy10, vy11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN f; simp only [hdiv]; interval_cases k <;> simp
  rw [ws4]; simp only [vy12, vy13, vy14, vy15]
  have hdiv : 4 * (k / 4) = 12 := by omega
  unfold blockN f; simp only [hdiv]; interval_cases k <;> simp

theorem cols_to_state_ok (s : Lanes) (st : State) (hB : ∀ k < 16, lane s k < 2 ^ 40) :
    ∃ out : State, poseidon2.baby_bear.w16.cols_to_state s st = .ok out ∧
      ∀ k < 16, con out k = columnsN (lane s) k % p := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w16.cols_to_state poseidon2.baby_bear.w16.cols_to_state_loop
  refine loop_spec (fun (x : State × Usize) => poseidon2.baby_bear.w16.cols_to_state_loop.body s x.1 x.2)
    (fun n x => x.2.val + n = 4 ∧ ∀ k < 16, k % 4 < x.2.val → con x.1 k = columnsN (lane s) k % p)
    (fun out => ∀ k < 16, con out k = columnsN (lane s) k % p) ?_ ?_ 4 (st, 0#usize) ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro n ⟨u, c⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hc : c < 4#usize := by change c.val < 4; omega
    unfold poseidon2.baby_bear.w16.cols_to_state_loop.body
    simp only [hc, ↓reduceIte, p64_ok, remP, lift, bind_ok]
    have e1 : (core.num.Usize.wrapping_add c 1#usize).val = c.val + 1 := addU (by change c.val + 1 < _; omega)
    have e4 : (core.num.Usize.wrapping_add c 4#usize).val = c.val + 4 := addU (by change c.val + 4 < _; omega)
    have e8 : (core.num.Usize.wrapping_add c 8#usize).val = c.val + 8 := addU (by change c.val + 8 < _; omega)
    have e12 : (core.num.Usize.wrapping_add c 12#usize).val = c.val + 12 := addU (by change c.val + 12 < _; omega)
    obtain ⟨x0, hx0, vx0⟩ := idx s c (by omega)
    obtain ⟨x1, hx1, vx1⟩ := idx s (core.num.Usize.wrapping_add c 4#usize) (by rw [e4]; omega)
    rw [e4] at vx1
    obtain ⟨x2, hx2, vx2⟩ := idx s (core.num.Usize.wrapping_add c 8#usize) (by rw [e8]; omega)
    rw [e8] at vx2
    obtain ⟨x3, hx3, vx3⟩ := idx s (core.num.Usize.wrapping_add c 12#usize) (by rw [e12]; omega)
    rw [e12] at vx3
    simp only [hx0, hx1, hx2, hx3, solmath_fields.baby_bear.BabyBear.reduce, baby_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
    have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB _ (by omega)
    have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB _ (by omega)
    have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB _ (by omega)
    have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB _ (by omega)
    have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
    generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
    have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
    have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q2 x3 = sum at t3 ⊢
    set w0 : solmath_fields.baby_bear.BabyBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x0 sum) pU)
    have hw0 : w0.val = (x0.val + sum.val) % p := by
      have hm : (umod (core.num.U64.wrapping_add x0 sum) pU).val = (x0.val + sum.val) % p := by rw [umodP_val, add64 (by omega)]
      simp only [w0]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w1 : solmath_fields.baby_bear.BabyBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x1 sum) pU)
    have hw1 : w1.val = (x1.val + sum.val) % p := by
      have hm : (umod (core.num.U64.wrapping_add x1 sum) pU).val = (x1.val + sum.val) % p := by rw [umodP_val, add64 (by omega)]
      simp only [w1]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w2 : solmath_fields.baby_bear.BabyBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x2 sum) pU)
    have hw2 : w2.val = (x2.val + sum.val) % p := by
      have hm : (umod (core.num.U64.wrapping_add x2 sum) pU).val = (x2.val + sum.val) % p := by rw [umodP_val, add64 (by omega)]
      simp only [w2]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w3 : solmath_fields.baby_bear.BabyBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x3 sum) pU)
    have hw3 : w3.val = (x3.val + sum.val) % p := by
      have hm : (umod (core.num.U64.wrapping_add x3 sum) pU).val = (x3.val + sum.val) % p := by rw [umodP_val, add64 (by omega)]
      simp only [w3]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    obtain ⟨u0, g0, wu0⟩ := state_upd u c w0 (by omega)
    obtain ⟨u1, g1, wu1⟩ := state_upd u0 (core.num.Usize.wrapping_add c 4#usize) w1 (by rw [e4]; omega)
    rw [e4] at wu1
    obtain ⟨u2, g2, wu2⟩ := state_upd u1 (core.num.Usize.wrapping_add c 8#usize) w2 (by rw [e8]; omega)
    rw [e8] at wu2
    obtain ⟨u3, g3, wu3⟩ := state_upd u2 (core.num.Usize.wrapping_add c 12#usize) w3 (by rw [e12]; omega)
    rw [e12] at wu3
    simp only [g0, g1, g2, g3, bind_ok]
    refine ⟨_, rfl, by dsimp only; rw [e1]; omega, fun j hj hjc => ?_⟩
    dsimp only at hjc ⊢; rw [e1] at hjc
    rw [wu3, wu2, wu1, wu0]
    by_cases hlt : j % 4 < c.val
    · split_ifs <;> first | exact hd j hj hlt | omega
    · have hm : j % 4 = c.val := by omega
      have hj' : j = c.val ∨ j = c.val + 4 ∨ j = c.val + 8 ∨ j = c.val + 12 := by omega
      unfold columnsN; rw [hm]
      rcases hj' with h | h | h | h <;> subst h <;> simp only [hw0, hw1, hw2, hw3, ← vx0, ← vx1, ← vx2, ← vx3] <;> split_ifs <;> first | (congr 1; omega) | omega
  · rintro ⟨u, c⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hc : ¬ c < 4#usize := by change ¬ c.val < 4; omega
    unfold poseidon2.baby_bear.w16.cols_to_state_loop.body
    simp only [hc, ↓reduceIte]
    exact ⟨u, rfl, fun j hj => hd j hj (by omega)⟩

/-! ## Specification

Poseidon2 (Grassi, Khovratovich and Schofnegger) at width 16 over `F = ZMod p`, written without reference
to the Rust. A state is a function on lane numbers; only lanes `0..15` matter. -/

/-- The external matrix: the four-lane block, then every lane plus its column sum. -/
def externalLayer (z : ℕ → F) : ℕ → F := columnsN (blockN z)

/-- The internal matrix `J + diag(V)`, where `J` is all ones and `V` is the crate's `DIAG` table. -/
def internalLayer (z : ℕ → F) (k : ℕ) : F :=
  ∑ j ∈ Finset.range 16, z j + (dg k : F) * z k

def fullRound (rc : ℕ → F) (z : ℕ → F) : ℕ → F := externalLayer fun k => (z k + rc k) ^ 7

def partialRound (rc : F) (z : ℕ → F) : ℕ → F := internalLayer fun k => if k = 0 then (z 0 + rc) ^ 7 else z k

/-- `step (n - 1) (.. (step 1 (step 0 z)))`. -/
def rounds (step : ℕ → (ℕ → F) → ℕ → F) : ℕ → (ℕ → F) → ℕ → F
  | 0, z => z
  | n + 1, z => step n (rounds step n z)

/-- Round constants, read from the crate's tables. -/
def initialC (r k : ℕ) : F := con (poseidon2.baby_bear.w16.INITIAL.val.getD r (Array.repeat 16#usize 0#u32)) k
def finalC (r k : ℕ) : F := con (poseidon2.baby_bear.w16.FINAL.val.getD r (Array.repeat 16#usize 0#u32)) k
def internalC (r : ℕ) : F := (poseidon2.baby_bear.w16.INTERNAL.val.getD r 0#u32).val

/-- An external layer, 4 full rounds, 13 partial rounds, 4 full rounds. -/
def permutation (z : ℕ → F) : ℕ → F :=
  rounds (fun r => fullRound (finalC r)) 4
    (rounds (fun r => partialRound (internalC r)) 13
      (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z)))

/-! ## The kernels compute the specification -/

/-- The lanes of `s` represent the field state `z`. -/
def Rep (s : Lanes) (z : ℕ → F) : Prop := ∀ k < 16, (lane s k : F) = z k

/-- Invariant during the partial rounds: lane 0 lives unreduced in `s0`, lanes `1..15` live
reduced in `s`, and `rest` holds their integer sum. -/
def PRep (s : Lanes) (s0 rest : U64) (z : ℕ → F) : Prop :=
  s0.val < 2 ^ 40 ∧ (s0.val : F) = z 0 ∧
  (∀ k, 1 ≤ k → k < 16 → lane s k < p ∧ (lane s k : F) = z k) ∧
  rest.val = ∑ k ∈ Finset.Ico 1 16, lane s k

theorem cast_mod (n : ℕ) : ((n % p : ℕ) : F) = n := ZMod.natCast_mod n p

theorem columnsN_cast {f : ℕ → ℕ} {g : ℕ → F} (h : ∀ k < 16, (f k : F) = g k) :
    ∀ k < 16, ((columnsN f k : ℕ) : F) = columnsN g k := by
  intro k hk
  unfold columnsN
  push_cast
  rw [h k hk, h (k % 4) (by omega), h (k % 4 + 4) (by omega), h (k % 4 + 8) (by omega), h (k % 4 + 12) (by omega)]

theorem blockN_cast {f : ℕ → ℕ} {g : ℕ → F} (h : ∀ k < 16, (f k : F) = g k) :
    ∀ k < 16, ((blockN f k : ℕ) : F) = blockN g k := by
  intro k hk
  have h0 := h (4 * (k / 4)) (by omega)
  have h1 := h (4 * (k / 4) + 1) (by omega)
  have h2 := h (4 * (k / 4) + 2) (by omega)
  have h3 := h (4 * (k / 4) + 3) (by omega)
  unfold blockN; try dsimp only
  rw [← h0, ← h1, ← h2, ← h3]; split_ifs <;> push_cast <;> rfl

theorem blockN_bound {f : ℕ → ℕ} (hB : ∀ k < 16, f k < p) :
    ∀ k < 16, blockN f k < 7 * p := by
  intro k hk
  have h0 := hB (4 * (k / 4)) (by omega)
  have h1 := hB (4 * (k / 4) + 1) (by omega)
  have h2 := hB (4 * (k / 4) + 2) (by omega)
  have h3 := hB (4 * (k / 4) + 3) (by omega)
  unfold blockN; try dsimp only; split_ifs <;> omega

theorem columnsN_bound {f : ℕ → ℕ} (hB : ∀ k < 16, f k < 7 * p) :
    ∀ k < 16, columnsN f k < 2 ^ 40 := by
  have hp : p = 2013265921 := rfl
  intro k hk
  unfold columnsN
  have h0 := hB k hk
  have hm0 := hB (k % 4) (by omega)
  have hm1 := hB (k % 4 + 4) (by omega)
  have hm2 := hB (k % 4 + 8) (by omega)
  have hm3 := hB (k % 4 + 12) (by omega)
  omega

theorem full_step_rep {s : Lanes} {prev : ℕ → F} (rc : Array U32 16#usize)
    (hB : ∀ k < 16, lane s k < 7 * p) (h : Rep s (blockN prev)) :
    ∃ s1 s2, poseidon2.baby_bear.w16.mix_all_cols s = .ok s1 ∧ poseidon2.baby_bear.w16.full_sbox_blocks s1 rc = .ok s2 ∧
      Rep s2 (blockN (fun k => (externalLayer prev k + (con rc k : F)) ^ 7)) ∧
      ∀ k < 16, lane s2 k < 7 * p := by
  have hp : p = 2013265921 := rfl
  obtain ⟨s1, h1, v1⟩ := mix_all_cols_ok s (fun k hk => by have := hB k hk; omega)
  have Bs1 : ∀ k < 16, lane s1 k < 2 ^ 40 := fun k hk => by rw [v1 k hk]; exact columnsN_bound hB k hk
  have Rs1 : Rep s1 (externalLayer prev) := fun k hk => by
    rw [v1 k hk]; exact columnsN_cast h k hk
  obtain ⟨s2, h2, v2⟩ := full_sbox_blocks_ok s1 rc Bs1
  refine ⟨s1, s2, h1, h2, ?_, ?_⟩
  · intro k hk
    rw [v2 k hk]
    refine blockN_cast (fun j hj => ?_) k hk
    rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Rs1 j hj]
  · intro k hk
    rw [v2 k hk]
    exact blockN_bound (fun j _ => Nat.mod_lt _ (by decide)) k hk

theorem cols_to_partial_rep {s : Lanes} {prev : ℕ → F}
    (hB : ∀ k < 16, lane s k < 7 * p) (h : Rep s (blockN prev)) :
    ∃ s0 rest s', poseidon2.baby_bear.w16.cols_to_partial s = .ok ((s0, rest), s') ∧
      PRep s' s0 rest (externalLayer prev) := by
  obtain ⟨s0, rest, s', hok, hs0, hlanes, hrest⟩ := cols_to_partial_ok s hB
  refine ⟨s0, rest, s', hok, ?_, ?_, ?_, hrest⟩
  · rw [hs0]; exact columnsN_bound hB 0 (by decide)
  · rw [hs0]; exact columnsN_cast h 0 (by decide)
  · intro k hk1 hkW
    rw [hlanes k hk1 hkW]
    exact ⟨Nat.mod_lt _ (by decide), by rw [cast_mod]; exact columnsN_cast h k hkW⟩


theorem full_step_rounds {s : Lanes} {stepC : ℕ → ℕ → F} {z0 : ℕ → F}
    (r : ℕ) (rc : Array U32 16#usize) (hrc : ∀ k, (con rc k : F) = stepC (r + 1) k)
    (hB : ∀ k < 16, lane s k < 7 * p)
    (h : Rep s (blockN (fun k => (rounds (fun i => fullRound (stepC i)) r z0 k + stepC r k) ^ 7))) :
    ∃ s1 s2, poseidon2.baby_bear.w16.mix_all_cols s = .ok s1 ∧ poseidon2.baby_bear.w16.full_sbox_blocks s1 rc = .ok s2 ∧
      Rep s2 (blockN (fun k => (rounds (fun i => fullRound (stepC i)) (r + 1) z0 k + stepC (r + 1) k) ^ 7)) ∧
      ∀ k < 16, lane s2 k < 7 * p := by
  obtain ⟨s1, s2, h1, h2, R, B⟩ := full_step_rep rc hB h
  refine ⟨s1, s2, h1, h2, ?_, B⟩
  have heq : (fun k => (externalLayer (fun j => (rounds (fun i => fullRound (stepC i)) r z0 j + stepC r j) ^ 7) k + (con rc k : F)) ^ 7) =
      (fun k => (rounds (fun i => fullRound (stepC i)) (r + 1) z0 k + stepC (r + 1) k) ^ 7) := by
    funext k; rw [hrc k]; rfl
  rw [heq] at R; exact R

theorem cols_to_partial_rounds {s : Lanes} {stepC : ℕ → ℕ → F} {z0 : ℕ → F}
    (r : ℕ) (hB : ∀ k < 16, lane s k < 7 * p)
    (h : Rep s (blockN (fun k => (rounds (fun i => fullRound (stepC i)) r z0 k + stepC r k) ^ 7))) :
    ∃ s0 rest s', poseidon2.baby_bear.w16.cols_to_partial s = .ok ((s0, rest), s') ∧
      PRep s' s0 rest (rounds (fun i => fullRound (stepC i)) (r + 1) z0) :=
  cols_to_partial_rep hB h

theorem partial_step_rep {s : Lanes} {s0 rest : U64} {z : ℕ → F}
    (hP : PRep s s0 rest z) (rc : U32) :
    ∃ next_s0 next_rest s', poseidon2.baby_bear.w16.partial_step s s0 rest rc = .ok ((next_s0, next_rest), s') ∧
      PRep s' next_s0 next_rest (partialRound (rc.val : F) z) := by
  have hp : p = 2013265921 := rfl
  rcases hP with ⟨hs0B, hs0F, hlanes, hrest⟩
  obtain ⟨ns0, nrest, s', hok, hns0, hsl, hnrest⟩ :=
    partial_step_ok s s0 rest rc hs0B (fun k h1 hW => (hlanes k h1 hW).1) hrest
  set x0 : ℕ := ((s0.val + rc.val) % p) ^ 7 % p
  have Bx0 : x0 < p := Nat.mod_lt _ (by decide)
  have hrestB : rest.val < 15 * p := by
    rw [hrest]
    calc ∑ k ∈ Finset.Ico 1 16, lane s k < ∑ _k ∈ Finset.Ico 1 16, p := by
          apply Finset.sum_lt_sum_of_nonempty (⟨1, by decide⟩ : (Finset.Ico 1 16).Nonempty)
          intro k hk; simp only [Finset.mem_Ico] at hk; exact (hlanes k hk.1 hk.2).1
      _ = 15 * p := by simp
  have Fx0 : (x0 : F) = (z 0 + (rc.val : F)) ^ 7 := by
    simp only [x0]; rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, hs0F]
  have Frest : (rest.val : F) = ∑ k ∈ Finset.Ico 1 16, z k := by
    rw [hrest, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    exact (hlanes k hk.1 hk.2).2
  have Fsum : ((rest.val + x0 : ℕ) : F) =
      ∑ k ∈ Finset.range 16, (if k = 0 then (z 0 + (rc.val : F)) ^ 7 else z k) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by decide : 0 < 16)]
    simp only [ite_true]
    have hrest_eq : ∑ k ∈ Finset.Ico 1 16, (if k = 0 then (z 0 + (rc.val : F)) ^ 7 else z k) =
        ∑ k ∈ Finset.Ico 1 16, z k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk; rw [ite_eq_right (by omega)]
    rw [hrest_eq, Nat.cast_add, Frest, Fx0]; ring
  have Fdg0 : (dg 0 : F) = -2 := by
    rw [dg0, Nat.cast_sub (by decide : 2 ≤ p), ZMod.natCast_self]; ring
  refine ⟨ns0, nrest, s', hok, ?_, ?_, ?_, hnrest⟩
  · rw [hns0]; omega
  · rw [hns0, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    unfold partialRound internalLayer
    beta_reduce
    rw [← Fsum, ite_eq_left rfl, Fdg0, ← Fx0, Nat.cast_add]; ring
  · intro k hk1 hkW
    rw [hsl k hk1 hkW]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    unfold partialRound internalLayer
    beta_reduce
    rw [cast_mod, Nat.cast_add, Nat.cast_mul, Fsum, ite_eq_right (by omega), (hlanes k hk1 hkW).2]; ring

theorem last_partial_and_final0_blocks_rep {s : Lanes} {s0 rest : U64} {z : ℕ → F}
    (hP : PRep s s0 rest z) :
    ∃ t, poseidon2.baby_bear.w16.last_partial_and_final0_blocks s s0 rest = .ok t ∧
      Rep t (blockN (fun k => (partialRound (internalC 12) z k + finalC 0 k) ^ 7)) ∧
      ∀ k < 16, lane t k < 7 * p := by
  have hp : p = 2013265921 := rfl
  rcases hP with ⟨hs0B, hs0F, hlanes, hrest⟩
  obtain ⟨t, hok, vt⟩ :=
    last_partial_and_final0_blocks_ok s s0 rest hs0B (fun k h1 hW => (hlanes k h1 hW).1) hrest
  set x0 : ℕ := ((s0.val + (poseidon2.baby_bear.w16.INTERNAL.val.getD 12 0#u32).val) % p) ^ 7 % p
  have Bx0 : x0 < p := Nat.mod_lt _ (by decide)
  have Fx0 : (x0 : F) = (z 0 + internalC 12) ^ 7 := by
    simp only [x0, internalC]; rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, hs0F]
  have Frest : (rest.val : F) = ∑ k ∈ Finset.Ico 1 16, z k := by
    rw [hrest, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    exact (hlanes k hk.1 hk.2).2
  have Fsum : ((rest.val + x0 : ℕ) : F) =
      ∑ k ∈ Finset.range 16, (if k = 0 then (z 0 + internalC 12) ^ 7 else z k) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by decide : 0 < 16)]
    simp only [ite_true]
    have hrest_eq : ∑ k ∈ Finset.Ico 1 16, (if k = 0 then (z 0 + internalC 12) ^ 7 else z k) =
        ∑ k ∈ Finset.Ico 1 16, z k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk; rw [ite_eq_right (by omega)]
    rw [hrest_eq, Nat.cast_add, Frest, Fx0]; ring
  have Fdg0 : (dg 0 : F) = -2 := by
    rw [dg0, Nat.cast_sub (by decide : 2 ≤ p), ZMod.natCast_self]; ring
  refine ⟨t, hok, ?_, ?_⟩
  · intro k hk
    rw [vt k hk]
    refine blockN_cast (fun j hj => ?_) k hk
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true]
      rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add,
        ZMod.natCast_self, add_zero]
      unfold partialRound internalLayer finalC
      beta_reduce
      rw [← Fsum, ite_eq_left rfl, Fdg0, ← Fx0, Nat.cast_add]; ring
    · simp only [ite_eq_right hj0]
      rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      unfold partialRound internalLayer finalC
      beta_reduce
      rw [Fsum, ite_eq_right hj0, (hlanes j (by omega) hj).2]; ring
  · intro k hk
    rw [vt k hk]
    refine blockN_bound (fun j _ => ?_) k hk
    split_ifs <;> exact Nat.mod_lt _ (by decide)

theorem permute_lanes_rep {s : Lanes} {z : ℕ → F}
    (hB : ∀ k < 16, lane s k < 7 * p) (h : Rep s (blockN z)) :
    let z_f2 := rounds (fun r => fullRound (finalC r)) 3
      (rounds (fun r => partialRound (internalC r)) 13
        (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z)))
    ∃ t, poseidon2.baby_bear.w16.permute_lanes s = .ok t ∧
      Rep t (blockN (fun k => (z_f2 k + finalC 3 k) ^ 7)) ∧
      ∀ k < 16, lane t k < 7 * p := by
  dsimp only
  have hi0 := table_idxK poseidon2.baby_bear.w16.INITIAL 0#usize 0 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hi1 := table_idxK poseidon2.baby_bear.w16.INITIAL 1#usize 1 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hi2 := table_idxK poseidon2.baby_bear.w16.INITIAL 2#usize 2 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hi3 := table_idxK poseidon2.baby_bear.w16.INITIAL 3#usize 3 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hf1 := table_idxK poseidon2.baby_bear.w16.FINAL 1#usize 1 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hf2 := table_idxK poseidon2.baby_bear.w16.FINAL 2#usize 2 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hf3 := table_idxK poseidon2.baby_bear.w16.FINAL 3#usize 3 (Array.repeat 16#usize 0#u32) rfl (by decide)
  obtain ⟨s1, s2, hm1, hf_i0, R2, B2⟩ := full_step_rep (poseidon2.baby_bear.w16.INITIAL.val.getD 0 (Array.repeat 16#usize 0#u32)) hB h
  have R2' : Rep s2 (blockN (fun k => (rounds (fun i => fullRound (initialC i)) 0 (externalLayer z) k + initialC 0 k) ^ 7)) := R2
  obtain ⟨s3, s4, hm2, hf_i1, R4, B4⟩ := full_step_rounds (stepC := initialC) 0 (poseidon2.baby_bear.w16.INITIAL.val.getD 1 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B2 R2'
  obtain ⟨s5, s6, hm3, hf_i2, R6, B6⟩ := full_step_rounds (stepC := initialC) 1 (poseidon2.baby_bear.w16.INITIAL.val.getD 2 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B4 R4
  obtain ⟨s7, s8, hm4, hf_i3, R8, B8⟩ := full_step_rounds (stepC := initialC) 2 (poseidon2.baby_bear.w16.INITIAL.val.getD 3 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B6 R6
  obtain ⟨s0, rest, s9, hcp, hp9⟩ := cols_to_partial_rounds (stepC := initialC) 3 B8 R8
  generalize rounds (fun r => fullRound (initialC r)) 4 (externalLayer z) = z5 at hp9 ⊢
  obtain ⟨⟨s10, s01, rest1⟩, hloop, hp10⟩ : ∃ res,
      poseidon2.baby_bear.w16.permute_lanes_loop s9 s0 rest 0#usize = .ok res ∧
        PRep res.1 res.2.1 res.2.2 (rounds (fun r => partialRound (internalC r)) 12 z5) := by
    unfold poseidon2.baby_bear.w16.permute_lanes_loop
    refine loop_spec (fun x => poseidon2.baby_bear.w16.permute_lanes_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun n x => x.2.2.2.val + n = 12 ∧ PRep x.1 x.2.1 x.2.2.1 (rounds (fun r => partialRound (internalC r)) x.2.2.2.val z5))
      (fun res => PRep res.1 res.2.1 res.2.2 (rounds (fun r => partialRound (internalC r)) 12 z5))
      ?_ ?_ 12 (s9, s0, rest, 0#usize) ⟨rfl, hp9⟩
    · rintro n ⟨u, u0, ur, r⟩ ⟨hn, hP⟩
      dsimp only at hn hP ⊢
      have hr : r < 12#usize := by change r.val < 12; omega
      have hi : Array.index_usize poseidon2.baby_bear.w16.INTERNAL r = .ok (poseidon2.baby_bear.w16.INTERNAL.val.getD r.val 0#u32) :=
        table_idxK poseidon2.baby_bear.w16.INTERNAL r r.val 0#u32 rfl (by change r.val < 13; omega)
      obtain ⟨u0', ur', u', hstep, hP'⟩ := partial_step_rep hP (poseidon2.baby_bear.w16.INTERNAL.val.getD r.val 0#u32)
      have er : (core.num.Usize.wrapping_add r 1#usize).val = r.val + 1 := addU (by change r.val + 1 < _; omega)
      unfold poseidon2.baby_bear.w16.permute_lanes_loop.body
      simp only [hr, ↓reduceIte, hi, hstep, lift, bind_ok]
      refine ⟨(u', u0', ur', core.num.Usize.wrapping_add r 1#usize), rfl, by dsimp only; omega, ?_⟩
      dsimp only; rw [er]; exact hP'
    · rintro ⟨u, u0, ur, r⟩ ⟨hn, hP⟩
      dsimp only at hn hP ⊢
      have hr : ¬ r < 12#usize := by change ¬ r.val < 12; omega
      unfold poseidon2.baby_bear.w16.permute_lanes_loop.body
      simp only [hr, ↓reduceIte]
      have heq : r.val = 12 := by omega
      exact ⟨(u, u0, ur), rfl, by rw [← heq]; exact hP⟩
  try dsimp only at hp10
  obtain ⟨s11, hlp, R11, B11⟩ := last_partial_and_final0_blocks_rep hp10
  have R11' : Rep s11 (blockN (fun k => (rounds (fun i => fullRound (finalC i)) 0 (rounds (fun r => partialRound (internalC r)) 13 z5) k + finalC 0 k) ^ 7)) := R11
  generalize rounds (fun r => partialRound (internalC r)) 13 z5 = zp at R11' ⊢
  obtain ⟨s12, s13, hm5, hf_f1, R13, B13⟩ := full_step_rounds (stepC := finalC) 0 (poseidon2.baby_bear.w16.FINAL.val.getD 1 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B11 R11'
  obtain ⟨s14, s15, hm6, hf_f2, R15, B15⟩ := full_step_rounds (stepC := finalC) 1 (poseidon2.baby_bear.w16.FINAL.val.getD 2 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B13 R13
  obtain ⟨s16, s17, hm7, hf_f3, R17, B17⟩ := full_step_rounds (stepC := finalC) 2 (poseidon2.baby_bear.w16.FINAL.val.getD 3 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B15 R15
  refine ⟨s17, ?_, R17, B17⟩
  unfold poseidon2.baby_bear.w16.permute_lanes
  rw [hm1, bind_ok, hi0, bind_ok, hf_i0, bind_ok,
      hm2, bind_ok, hi1, bind_ok, hf_i1, bind_ok,
      hm3, bind_ok, hi2, bind_ok, hf_i2, bind_ok,
      hm4, bind_ok, hi3, bind_ok, hf_i3, bind_ok,
      hcp, bind_ok_pair2]
  rw [hloop, bind_ok_triple]
  rw [hlp, bind_ok, hm5, bind_ok, hf1, bind_ok, hf_f1, bind_ok,
      hm6, bind_ok, hf2, bind_ok, hf_f2, bind_ok,
      hm7, bind_ok, hf3, bind_ok, hf_f3]

/-! ## The public function -/

/-- **`baby_bear::poseidon2::w16::permute` is Poseidon2.** On every state whose elements are below `p` (which the `BabyBear` type
guarantees), the Rust returns without panicking, every output is below `p`, and the output is the
specification's permutation of the input. -/
theorem permute_correct (st : State) (hB : ∀ k < 16, con st k < p) :
    ∃ out : State, poseidon2.baby_bear.w16.permute st = .ok out ∧ (∀ k < 16, con out k < p) ∧
      ∀ k < 16, (con out k : F) = permutation (fun j => (con st j : F)) k := by
  have hp : p = 2013265921 := rfl
  obtain ⟨s1, h1, v1⟩ := init_blocks_ok st (Array.repeat 16#usize 0#u64) hB
  have Bs1 : ∀ k < 16, lane s1 k < 7 * p := fun k hk => by rw [v1 k hk]; exact blockN_bound hB k hk
  have Rs1 : Rep s1 (blockN (fun j => (con st j : F))) := fun k hk => by
    rw [v1 k hk]; exact blockN_cast (fun _ _ => rfl) k hk
  obtain ⟨s2, h2, R2, B2⟩ := permute_lanes_rep Bs1 Rs1
  obtain ⟨out, h3, v3⟩ := cols_to_state_ok s2 st (fun k hk => by have := B2 k hk; omega)
  refine ⟨out, ?_, fun k hk => by rw [v3 k hk]; exact Nat.mod_lt _ (by decide), fun k hk => ?_⟩
  · unfold poseidon2.baby_bear.w16.permute
    simp only [h1, h2, h3, bind_ok]
  · rw [v3 k hk, cast_mod]
    exact columnsN_cast R2 k hk

/-! ## Compression and hashing -/

/-- Entry `k` of an array of `u32`, zero past the end. -/
def cv {n : Usize} (a : Array U32 n) (k : ℕ) : ℕ := (a.val.getD k 0#u32).val

theorem cv_len {n : Usize} (a : Array U32 n) : a.val.length = n.val := by
  have h := a.property; simpa using h

theorem getD_set (l : List U32) (i k : ℕ) (x : U32) (hi : i < l.length) :
    (l.set i x).getD k 0#u32 = if k = i then x else l.getD k 0#u32 := by
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hi), List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem cv_upd {n : Usize} (a : Array U32 n) (i : Usize) (v : U32) (h : i.val < n.val) :
    ∃ a' : Array U32 n, Array.update a i v = .ok a' ∧ ∀ k, cv a' k = if k = i.val then v.val else cv a k := by
  obtain ⟨a', h1, h2⟩ := update_ok a i v h
  refine ⟨a', h1, fun k => ?_⟩
  unfold cv
  rw [h2, getD_set _ _ _ _ (by rw [cv_len]; exact h)]
  split_ifs <;> rfl

theorem cv_set {n : Usize} (a : Array U32 n) (i : Usize) (v : U32) (h : i.val < n.val) (k : ℕ) :
    cv (Aeneas.Std.Array.set a i v) k = if k = i.val then v.val else cv a k := by
  unfold cv
  rw [Aeneas.Std.Array.set_val_eq, getD_set _ _ _ _ (by rw [cv_len]; exact h)]
  split_ifs <;> rfl

theorem cv_idx {n : Usize} (a : Array U32 n) (i : Usize) (h : i.val < n.val) :
    ∃ x : U32, Array.index_usize a i = .ok x ∧ x.val = cv a i.val := by
  refine ⟨_, index_ok a i h, ?_⟩
  unfold cv
  rw [List.getD_eq_getElem]

theorem cv_ge {n : Usize} (a : Array U32 n) (k : ℕ) (h : n.val ≤ k) : cv a k = 0 := by
  unfold cv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [cv_len]; exact h)]
  rfl

theorem zero_val : (solmath_fields.baby_bear.BabyBear.ZERO : U32).val = 0 := by unfold solmath_fields.baby_bear.BabyBear.ZERO; rfl

theorem cv_repeat (n : Usize) (k : ℕ) : cv (Array.repeat n solmath_fields.baby_bear.BabyBear.ZERO) k = 0 := by
  unfold cv
  rw [Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs
  · exact zero_val
  · rfl

theorem digest8 : poseidon2.baby_bear.w16.DIGEST.val = 8 := by unfold poseidon2.baby_bear.w16.DIGEST; rfl

theorem rate_val : poseidon2.baby_bear.w16.RATE.val = 8 := by unfold poseidon2.baby_bear.w16.RATE; rfl

theorem digest_ok (st : Array solmath_fields.baby_bear.BabyBear 16#usize) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize, poseidon2.baby_bear.w16.digest st = .ok out ∧ ∀ k < 8, cv out k = cv st k := by
  unfold poseidon2.baby_bear.w16.digest
  obtain ⟨x0, h0, v0⟩ := cv_idx st 0#usize (by decide)
  obtain ⟨x1, h1, v1⟩ := cv_idx st 1#usize (by decide)
  obtain ⟨x2, h2, v2⟩ := cv_idx st 2#usize (by decide)
  obtain ⟨x3, h3, v3⟩ := cv_idx st 3#usize (by decide)
  obtain ⟨x4, h4, v4⟩ := cv_idx st 4#usize (by decide)
  obtain ⟨x5, h5, v5⟩ := cv_idx st 5#usize (by decide)
  obtain ⟨x6, h6, v6⟩ := cv_idx st 6#usize (by decide)
  obtain ⟨x7, h7, v7⟩ := cv_idx st 7#usize (by decide)
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, bind_ok]
  refine ⟨_, rfl, fun k hk => ?_⟩
  interval_cases k
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · exact v4
  · exact v5
  · exact v6
  · exact v7

/-- The lanes the compression loop writes: `left`, then `right`, then zeros. -/
def loopIn (left right : Array solmath_fields.baby_bear.BabyBear 8#usize) (k : ℕ) : ℕ :=
  if k < 8 then cv left k else if k < 16 then cv right (k - 8) else 0

theorem compress_loop_ok (left right : Array solmath_fields.baby_bear.BabyBear 8#usize) :
    ∃ st, poseidon2.baby_bear.w16.compress_loop left right (Array.repeat 16#usize solmath_fields.baby_bear.BabyBear.ZERO) 0#usize = .ok st ∧
      ∀ k, cv st k = loopIn left right k := by
  unfold poseidon2.baby_bear.w16.compress_loop
  refine loop_spec (fun (x : Array solmath_fields.baby_bear.BabyBear 16#usize × Usize) => poseidon2.baby_bear.w16.compress_loop.body left right x.1 x.2)
    (fun n x => x.2.val + n = 8 ∧ ∀ k, cv x.1 k =
      if k < x.2.val then cv left k else if 8 ≤ k ∧ k < 8 + x.2.val then cv right (k - 8) else 0)
    (fun st => ∀ k, cv st k = loopIn left right k) ?_ ?_ 8
    (Array.repeat 16#usize solmath_fields.baby_bear.BabyBear.ZERO, 0#usize) ⟨rfl, fun k => ?_⟩
  · rintro n ⟨u, i⟩ ⟨hn, hu⟩
    dsimp only at hn hu ⊢
    have hi : i.val < 8 := by omega
    have hD : i < poseidon2.baby_bear.w16.DIGEST := by change i.val < poseidon2.baby_bear.w16.DIGEST.val; rw [digest8]; exact hi
    have e8 : (core.num.Usize.wrapping_add i poseidon2.baby_bear.w16.DIGEST).val = i.val + 8 := by
      rw [addU (by rw [digest8]; omega), digest8]
    have e1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := addU (by change i.val + 1 < _; omega)
    unfold poseidon2.baby_bear.w16.compress_loop.body
    obtain ⟨a, ha, va⟩ := cv_idx left i hi
    obtain ⟨u1, h1, w1⟩ := cv_upd u i a (by change i.val < 16; omega)
    obtain ⟨b, hb, vb⟩ := cv_idx right i hi
    obtain ⟨u2, h2, w2⟩ := cv_upd u1 (core.num.Usize.wrapping_add i poseidon2.baby_bear.w16.DIGEST) b
      (by rw [e8]; change i.val + 8 < 16; omega)
    simp only [hD, ↓reduceIte, ha, h1, hb, h2, lift, bind_ok]
    refine ⟨_, rfl, by dsimp only; rw [e1]; omega, fun k => ?_⟩
    dsimp only
    rw [w2, w1, e8, hu k, e1, va, vb]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · rintro ⟨u, i⟩ ⟨hn, hu⟩
    dsimp only at hn hu ⊢
    have hD : ¬ i < poseidon2.baby_bear.w16.DIGEST := by change ¬ i.val < poseidon2.baby_bear.w16.DIGEST.val; rw [digest8]; omega
    unfold poseidon2.baby_bear.w16.compress_loop.body
    simp only [hD, ↓reduceIte]
    refine ⟨u, rfl, fun k => ?_⟩
    rw [hu k]
    unfold loopIn
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · rw [cv_repeat]
    have z : (0#usize : Usize).val = 0 := rfl
    simp [z]

/-! ### The sponge -/

/-- The lanes of a state as field elements (zero past the end). -/
def stF (st : Array U32 16#usize) : ℕ → F := fun j => (cv st j : F)

/-- The permutation, extended by zero past the last lane. -/
def perm (z : ℕ → F) : ℕ → F := fun j => if j < 16 then permutation z j else 0

/-- Add a chunk of input to the first lanes. -/
def absorb (z : ℕ → F) (c : List F) : ℕ → F := fun j => if j < c.length then z j + c.getD j 0 else z j

/-- Absorb `8` inputs at a time, permuting after each chunk. -/
def sponge (z : ℕ → F) (xs : List F) : ℕ → F :=
  if h : xs = [] then z else sponge (perm (absorb z (xs.take 8))) (xs.drop 8)
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  have : 0 < xs.length := List.length_pos_of_ne_nil h
  omega

theorem sponge_nil (z : ℕ → F) : sponge z [] = z := by
  rw [sponge]; simp

theorem sponge_cons (z : ℕ → F) (xs : List F) (h : xs ≠ []) :
    sponge z xs = sponge (perm (absorb z (xs.take 8))) (xs.drop 8) := by
  rw [sponge, dif_neg h]

/-- **The hash.** The domain goes in lane `8` and the input length in lane `8 + 1`; an empty input
is permuted once, a non-empty input goes through the sponge; the digest is lanes `0..7`. -/
def hashState (domain : ℕ) (xs : List F) : ℕ → F :=
  let z0 : ℕ → F := fun j =>
    if j = 8 then (domain : F) else if j = 8 + 1 then (xs.length : F) else 0
  if xs = [] then perm z0 else sponge z0 xs

/-- The input as field elements. -/
def xsF (input : Slice solmath_fields.baby_bear.BabyBear) : List F := input.val.map fun x => ((x : U32).val : F)

def xv (input : Slice solmath_fields.baby_bear.BabyBear) (i : ℕ) : ℕ := (input.val.getD i 0#u32).val

theorem xsF_len (input : Slice solmath_fields.baby_bear.BabyBear) : (xsF input).length = input.val.length := by
  unfold xsF; rw [List.length_map]

theorem chunk_len (input : Slice solmath_fields.baby_bear.BabyBear) (a : ℕ) :
    (((xsF input).drop a).take 8).length = min 8 (input.val.length - a) := by
  rw [List.length_take, List.length_drop, xsF_len]

theorem chunk_getD (input : Slice solmath_fields.baby_bear.BabyBear) (a j : ℕ) (h : a + j < input.val.length) (hj : j < 8) :
    (((xsF input).drop a).take 8).getD j 0 = (xv input (a + j) : F) := by
  unfold xsF xv
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj, List.getElem?_drop, List.getElem?_map,
    List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  rfl

theorem drop_chunk (xs : List F) (a : ℕ) :
    (xs.drop a).drop 8 = xs.drop (a + min 8 (xs.length - a)) := by
  rw [List.drop_drop]
  by_cases h : 8 ≤ xs.length - a
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

theorem sidx (input : Slice solmath_fields.baby_bear.BabyBear) (i : Usize) (h : i.val < input.val.length) :
    ∃ x : U32, Slice.index_usize input i = .ok x ∧ x.val = xv input i.val := by
  refine ⟨input.val[i.val]'h, ?_, ?_⟩
  · unfold Slice.index_usize
    rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  · unfold xv; rw [List.getD_eq_getElem]

theorem incU (a : Usize) (n : ℕ) (h : a.val < n) (hn : n ≤ Usize.max) :
    (core.num.Usize.wrapping_add a 1#usize).val = a.val + 1 := by
  rw [core.num.Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq] at hn
  rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
  have h1 : (1#usize : Usize).val = 1 := rfl
  have h2 : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  omega

theorem permute_stF (st : Array solmath_fields.baby_bear.BabyBear 16#usize) (hB : ∀ k < 16, cv st k < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 16#usize, poseidon2.baby_bear.w16.permute st = .ok out ∧ (∀ k < 16, cv out k < p) ∧
      stF out = perm (stF st) := by
  obtain ⟨out, h, B, R⟩ := permute_correct st hB
  refine ⟨out, h, B, funext fun j => ?_⟩
  unfold stF perm
  split_ifs with hj
  · exact R j hj
  · rw [cv_ge out j (by change 16 ≤ j; omega)]; simp

theorem absorb_loop_ok (input : Slice solmath_fields.baby_bear.BabyBear) (st : Array solmath_fields.baby_bear.BabyBear 16#usize) (a0 : Usize)
    (hB : ∀ k < 16, cv st k < p) (hx : ∀ i < input.val.length, xv input i < p) :
    ∃ st' a1, poseidon2.baby_bear.w16.hash_loop0_loop0 input st a0 0#usize = .ok (st', a1) ∧
      a1.val = a0.val + min 8 (input.val.length - a0.val) ∧ (∀ k < 16, cv st' k < p) ∧
      ∀ k, (cv st' k : F) = if k < min 8 (input.val.length - a0.val)
        then (cv st k : F) + (xv input (a0.val + k) : F) else (cv st k : F) := by
  have hmax := input.property
  unfold poseidon2.baby_bear.w16.hash_loop0_loop0
  obtain ⟨y, hy, Q⟩ := loop_spec
    (fun (x : Array solmath_fields.baby_bear.BabyBear 16#usize × Usize × Usize) => poseidon2.baby_bear.w16.hash_loop0_loop0.body input x.1 x.2.1 x.2.2)
    (fun n x => x.2.2.val + n = min 8 (input.val.length - a0.val) ∧ x.2.1.val = a0.val + x.2.2.val ∧
      (∀ k < 16, cv x.1 k < p) ∧
      ∀ k, (cv x.1 k : F) = if k < x.2.2.val then (cv st k : F) + (xv input (a0.val + k) : F) else (cv st k : F))
    (fun y => y.2.val = a0.val + min 8 (input.val.length - a0.val) ∧ (∀ k < 16, cv y.1 k < p) ∧
      ∀ k, (cv y.1 k : F) = if k < min 8 (input.val.length - a0.val)
        then (cv st k : F) + (xv input (a0.val + k) : F) else (cv st k : F))
    (by
      rintro n ⟨u, a, l⟩ ⟨hn, ha, hB', hV⟩
      dsimp only at hn ha hB' hV ⊢
      have hl : l.val < 8 := by omega
      have hal : a.val < input.val.length := by omega
      have hL : l < poseidon2.baby_bear.w16.RATE := by change l.val < poseidon2.baby_bear.w16.RATE.val; rw [rate_val]; exact hl
      have hA : a < Slice.len input := by change a.val < (Slice.len input).val; rw [Slice.len_val]; exact hal
      obtain ⟨x, hxi, vx⟩ := cv_idx u l (by change l.val < 16; omega)
      obtain ⟨z, hz, vz⟩ := sidx input a hal
      have Bx : x.val < p := by rw [vx]; exact hB' _ (by omega)
      have Bz : z.val < p := by rw [vz]; exact hx _ hal
      obtain ⟨r, hr, Br, vr⟩ := add_correct x z Bx Bz
      obtain ⟨u', hu', wu'⟩ := cv_upd u l r (by change l.val < 16; omega)
      have e1 : (core.num.Usize.wrapping_add l 1#usize).val = l.val + 1 := addU (by change l.val + 1 < _; omega)
      have e2 : (core.num.Usize.wrapping_add a 1#usize).val = a.val + 1 := incU a _ hal hmax
      unfold poseidon2.baby_bear.w16.hash_loop0_loop0.body
      simp only [hL, ↓reduceIte, hA, hxi, hz, baby_bear_add, hr, hu', lift, bind_ok]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [e1]; omega
      · dsimp only; rw [e2, e1, ha]; omega
      · intro k hk; dsimp only; rw [wu']; split_ifs
        · exact Br
        · exact hB' k hk
      · intro k; dsimp only; rw [wu', e1]
        split_ifs with h1 h2 h2
        · subst h1; rw [vr, vx, vz, ha, hV, if_neg (lt_irrefl _)]
        · omega
        · rw [hV k, if_pos (by omega)]
        · rw [hV k, if_neg (by omega)])
    (by
      rintro ⟨u, a, l⟩ ⟨hn, ha, hB', hV⟩
      dsimp only at hn ha hB' hV ⊢
      have hlm : l.val = min 8 (input.val.length - a0.val) := by omega
      refine ⟨(u, a), ?_, by dsimp only; omega, hB', fun k => by rw [hV k, hlm]⟩
      unfold poseidon2.baby_bear.w16.hash_loop0_loop0.body
      by_cases hl : l.val < 8
      · have hL : l < poseidon2.baby_bear.w16.RATE := by change l.val < poseidon2.baby_bear.w16.RATE.val; rw [rate_val]; exact hl
        have hA : ¬ a < Slice.len input := by
          change ¬ a.val < (Slice.len input).val; rw [Slice.len_val]; simp only [Slice.length]; omega
        simp only [hL, ↓reduceIte, hA]
      · have hL : ¬ l < poseidon2.baby_bear.w16.RATE := by change ¬ l.val < poseidon2.baby_bear.w16.RATE.val; rw [rate_val]; exact hl
        simp only [hL, ↓reduceIte])
    (min 8 (input.val.length - a0.val)) (st, a0, 0#usize)
    ⟨Nat.zero_add _, (Nat.add_zero _).symm, hB, fun k => (if_neg (Nat.not_lt_zero k)).symm⟩
  exact ⟨y.1, y.2, hy, Q.1, Q.2.1, Q.2.2⟩

theorem sponge_loop_ok (input : Slice solmath_fields.baby_bear.BabyBear) (st : Array solmath_fields.baby_bear.BabyBear 16#usize) (hB : ∀ k < 16, cv st k < p)
    (hx : ∀ i < input.val.length, xv input i < p) :
    ∃ st', poseidon2.baby_bear.w16.hash_loop0 input st 0#usize = .ok st' ∧ (∀ k < 16, cv st' k < p) ∧
      stF st' = sponge (stF st) (xsF input) := by
  unfold poseidon2.baby_bear.w16.hash_loop0
  refine loop_spec (fun (x : Array solmath_fields.baby_bear.BabyBear 16#usize × Usize) => poseidon2.baby_bear.w16.hash_loop0.body input x.1 x.2)
    (fun n x => x.2.val ≤ input.val.length ∧ n = (input.val.length - x.2.val + (8 - 1)) / 8 ∧
      (∀ k < 16, cv x.1 k < p) ∧ sponge (stF x.1) ((xsF input).drop x.2.val) = sponge (stF st) (xsF input))
    (fun st' => (∀ k < 16, cv st' k < p) ∧ stF st' = sponge (stF st) (xsF input)) ?_ ?_
    ((input.val.length + (8 - 1)) / 8) (st, 0#usize) ⟨Nat.zero_le _, rfl, hB, rfl⟩
  · rintro n ⟨u, a⟩ ⟨ha, hn, hB', hS⟩
    dsimp only at ha hn hB' hS ⊢
    have hlt : a.val < input.val.length := by omega
    obtain ⟨u1, a1, h1, e1, B1, V1⟩ := absorb_loop_ok input u a hB' hx
    obtain ⟨u2, h2, B2, R2⟩ := permute_stF u1 B1
    have hc : a < Slice.len input := by change a.val < (Slice.len input).val; rw [Slice.len_val]; exact hlt
    refine ⟨(u2, a1), ?_, ?_, ?_, B2, ?_⟩
    · unfold poseidon2.baby_bear.w16.hash_loop0.body
      simp [hc, h1, h2]
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      have hne : (xsF input).drop a.val ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_drop, xsF_len] at this
        simp at this; omega
      have hA : absorb (stF u) (((xsF input).drop a.val).take 8) = stF u1 := by
        funext j
        unfold absorb stF
        rw [V1 j, chunk_len]
        split_ifs with hj
        · rw [chunk_getD input a.val j (by omega) (by omega)]
        · rfl
      rw [← hS, R2, sponge_cons _ _ hne, hA, drop_chunk, xsF_len, e1]
  · rintro ⟨u, a⟩ ⟨ha, hn, hB', hS⟩
    dsimp only at ha hn hB' hS ⊢
    have he : a.val = input.val.length := by omega
    have hc : ¬ a < Slice.len input := by
      change ¬ a.val < (Slice.len input).val; rw [Slice.len_val]; simp only [Slice.length]; omega
    refine ⟨u, ?_, hB', ?_⟩
    · unfold poseidon2.baby_bear.w16.hash_loop0.body; simp only [hc, ↓reduceIte]
    · rw [← hS, he, List.drop_eq_nil_of_le (by rw [xsF_len]), sponge_nil]

theorem cast_len (input : Slice solmath_fields.baby_bear.BabyBear) : (UScalar.cast .U64 (Slice.len input)).val = input.val.length := by
  have h := input.property
  rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq] at h
  have hb : (Slice.len input).val < 2 ^ UScalarTy.U64.numBits := by
    rw [Slice.len_val, UScalarTy.U64_numBits_eq]
    simp only [Slice.length]
    cases System.Platform.numBits_eq with
    | inl e => rw [e] at h; omega
    | inr e => rw [e] at h; omega
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hb, Slice.len_val]

/-- **`baby_bear::poseidon2::w16::hash` is the sponge.** For a canonical domain and canonical inputs, the Rust returns without
panicking, every output is below `p`, and the output is lanes `0..7` of `hashState`. -/
theorem hash_correct (domain : solmath_fields.baby_bear.BabyBear) (input : Slice solmath_fields.baby_bear.BabyBear) (hd : (domain : U32).val < p)
    (hx : ∀ i < input.val.length, xv input i < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize, poseidon2.baby_bear.w16.hash domain input = .ok out ∧ (∀ k < 8, cv out k < p) ∧
      ∀ k < 8, (cv out k : F) = hashState (domain : U32).val (xsF input) k := by
  obtain ⟨st1, h1, w1⟩ := cv_upd (Array.repeat 16#usize solmath_fields.baby_bear.BabyBear.ZERO) poseidon2.baby_bear.w16.RATE domain
    (by rw [rate_val]; decide)
  obtain ⟨bb, hb, Bbb, vbb⟩ := reduce_correct (UScalar.cast .U64 (Slice.len input))
  rw [cast_len] at vbb
  have e2 : (Std.Usize.wrapping_add poseidon2.baby_bear.w16.RATE 1#usize).val = 8 + 1 := by
    rw [Usize.wrapping_add_val_eq, rate_val]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (show 8 + 1 < 2 ^ 32 by decide) sizeU)
  have hI := index_ok st1 (Std.Usize.wrapping_add poseidon2.baby_bear.w16.RATE 1#usize) (by rw [e2]; decide)
  unfold poseidon2.baby_bear.w16.hash
  simp only [h1, baby_bear_reduce, hb, lift, bind_ok, Array.index_mut_usize, hI]
  have hst : ∀ j, cv (Aeneas.Std.Array.set st1 (Std.Usize.wrapping_add poseidon2.baby_bear.w16.RATE 1#usize) bb) j =
      if j = 8 + 1 then bb.val else if j = 8 then (domain : U32).val else 0 := by
    intro j
    rw [cv_set _ _ _ (by rw [e2]; decide), e2, w1, rate_val, cv_repeat]
  generalize hS2 : Aeneas.Std.Array.set st1 (Std.Usize.wrapping_add poseidon2.baby_bear.w16.RATE 1#usize) bb = st2 at hst
  have v2 : stF st2 = fun j =>
      if j = 8 then ((domain : U32).val : F) else if j = 8 + 1 then ((xsF input).length : F) else 0 := by
    funext j
    unfold stF
    rw [hst j, xsF_len]
    split_ifs <;> first | omega | simp [vbb, cast_mod]
  have B2 : ∀ k < 16, cv st2 k < p := fun k _ => by
    rw [hst k]
    split_ifs
    · exact Bbb
    · exact hd
    · decide
  by_cases hE : input.val.length = 0
  · have hnil : xsF input = [] := List.eq_nil_of_length_eq_zero (by rw [xsF_len]; exact hE)
    obtain ⟨st3, h3, B3, R3⟩ := permute_stF st2 B2
    obtain ⟨st4, h4, B4, R4⟩ := sponge_loop_ok input st3 B3 hx
    obtain ⟨out, h5, v5⟩ := digest_ok st4
    refine ⟨out, ?_, fun k hk => by rw [v5 k hk]; exact B4 k (by omega), fun k hk => ?_⟩
    · simp [Slice.length, hE, hS2, h3, h4, h5]
    · rw [v5 k hk]
      change stF st4 k = _
      rw [R4, show sponge (stF st3) (xsF input) = stF st3 by rw [hnil, sponge_nil], R3, v2]
      unfold hashState
      rw [if_pos hnil]
  · have hnn : xsF input ≠ [] := fun h => hE (by rw [← xsF_len, h]; rfl)
    obtain ⟨st4, h4, B4, R4⟩ := sponge_loop_ok input st2 B2 hx
    obtain ⟨out, h5, v5⟩ := digest_ok st4
    refine ⟨out, ?_, fun k hk => by rw [v5 k hk]; exact B4 k (by omega), fun k hk => ?_⟩
    · simp [Slice.length, hE, hS2, h4, h5]
    · rw [v5 k hk]
      change stF st4 k = _
      rw [R4, v2]
      unfold hashState
      rw [if_neg hnn]

/-- **`baby_bear::poseidon2::w16::compress` is `permute(left || right)[..8]`.** For canonical inputs the Rust returns without
panicking, every output is below `p`, and the output is lanes `0..7` of the specification's permutation. -/
theorem compress_correct (left right : Array solmath_fields.baby_bear.BabyBear 8#usize) (hl : ∀ k < 8, cv left k < p)
    (hr : ∀ k < 8, cv right k < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize, poseidon2.baby_bear.w16.compress left right = .ok out ∧ (∀ k < 8, cv out k < p) ∧
      ∀ k < 8, (cv out k : F) = permutation (fun j => (loopIn left right j : F)) k := by
  obtain ⟨st1, h1, v1⟩ := compress_loop_ok left right
  have B : ∀ k < 16, con st1 k < p := fun k _ => by
    change cv st1 k < p
    rw [v1 k]; unfold loopIn; split_ifs <;> first | exact hd | exact hl _ (by assumption) | exact hr _ (by omega) | decide
  obtain ⟨st2, h2, B2, R2⟩ := permute_correct st1 B
  obtain ⟨out, h3, v3⟩ := digest_ok st2
  refine ⟨out, ?_, fun k hk => by rw [v3 k hk]; exact B2 k (by omega), fun k hk => ?_⟩
  · unfold poseidon2.baby_bear.w16.compress
    simp only [h1, h2, h3, bind_ok]
  · rw [v3 k hk]
    have e : (fun j => (con st1 j : F)) = fun j => (loopIn left right j : F) := funext fun j => by
      change ((cv st1 j : ℕ) : F) = _; rw [v1 j]
    have := R2 k (by omega)
    rw [e] at this
    exact this

/-! ### Merkle tree operations (`baby_bear::poseidon2::w16::merkle`) -/

/-- Two-to-one node compression specification for width-16 BabyBear Poseidon2. -/
def merkleNodeSpec (l r : ℕ → F) : ℕ → F :=
  permutation fun j => if j < 8 then l j else if j < 16 then r (j - 8) else 0

/-- Mathematical Merkle root obtained by folding `cur` upward along `path` using the low bits of `idx`. -/
def merkleRootSpec (nodeFn : (ℕ → F) → (ℕ → F) → ℕ → F) :
    (ℕ → F) → ℕ → List (ℕ → F) → ℕ → F
  | cur, _, [] => cur
  | cur, idx, sib :: rest =>
    let next := if idx % 2 = 1 then nodeFn sib cur else nodeFn cur sib
    merkleRootSpec nodeFn next (idx / 2) rest

private theorem u64_and_one_val (x : U64) : (x &&& 1#u64).val = x.val % 2 := by
  have h : (x &&& 1#u64).val = x.val &&& (1#u64).val := by
    change (BitVec.and x.bv (1#u64).bv).toNat = _
    exact BitVec.toNat_and _ _
  rw [h]; change x.val &&& 1 = x.val % 2; exact Nat.and_one_is_mod x.val

private theorem u64_shr_val (x : U64) (s : U32) (hs : s.val < 64) :
    (U64.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  simp only [U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, UScalarTy.U64_numBits_eq]
  change (x.bv >>> (s.val % 64)).toNat = x.bv.toNat / 2 ^ s.val
  rw [Nat.mod_eq_of_lt hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem cast_usize_u32 (x : Usize) (hx : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hx

private theorem merkle_slice_idx (path : Slice (Array solmath_fields.baby_bear.BabyBear 8#usize)) (i : Usize) (h : i.val < path.val.length) :
    Slice.index_usize path i = .ok (path.val.getD i.val (Array.repeat 8#usize 0#u32)) := by
  unfold Slice.index_usize
  have h1 : path[i]? = some (path.val.getD i.val (Array.repeat 8#usize 0#u32)) := by
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rw [h1]

private theorem merkleNodeSpec_congr {l1 l2 r1 r2 : ℕ → F}
    (hl : ∀ k < 8, l1 k = l2 k) (hr : ∀ k < 8, r1 k = r2 k) :
    merkleNodeSpec l1 r1 = merkleNodeSpec l2 r2 := by
  unfold merkleNodeSpec; congr 1; funext j
  split_ifs with h1 h2
  · exact hl j h1
  · exact hr (j - 8) (by omega)
  · rfl

private theorem merkleRootSpec_congr (m : ℕ) (rest : List (ℕ → F)) {f g : ℕ → F}
    (hfg : ∀ j < 8, f j = g j) :
    ∀ j < 8, merkleRootSpec merkleNodeSpec f m rest j = merkleRootSpec merkleNodeSpec g m rest j := by
  induction rest generalizing m f g with
  | nil => intro j hj; exact hfg j hj
  | cons s rs ih =>
    intro j hj
    unfold merkleRootSpec
    split_ifs
    · exact ih (m / 2) (fun r _ => congrFun (merkleNodeSpec_congr (fun _ _ => rfl) hfg) r) j hj
    · exact ih (m / 2) (fun r _ => congrFun (merkleNodeSpec_congr hfg (fun _ _ => rfl)) r) j hj

/-- **`baby_bear::poseidon2::w16::merkle::leaf`** delegates directly to `w16::hash`. -/
theorem merkle_leaf_correct (domain : solmath_fields.baby_bear.BabyBear) (input : Slice solmath_fields.baby_bear.BabyBear)
    (hd : (domain : U32).val < p) (hx : ∀ i < input.val.length, xv input i < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize, poseidon2.baby_bear.w16.merkle.leaf domain input = .ok out ∧
      (∀ k < 8, cv out k < p) ∧
      ∀ k < 8, (cv out k : F) = hashState (domain : U32).val (xsF input) k := by
  unfold poseidon2.baby_bear.w16.merkle.leaf
  exact hash_correct domain input hd hx

/-- **`baby_bear::poseidon2::w16::merkle::node`** delegates to Plonky3-exact `w16::compress`. -/
theorem merkle_node_correct (left right : Array solmath_fields.baby_bear.BabyBear 8#usize)
    (hl : ∀ k < 8, cv left k < p) (hr : ∀ k < 8, cv right k < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize, poseidon2.baby_bear.w16.merkle.node left right = .ok out ∧
      (∀ k < 8, cv out k < p) ∧
      ∀ k < 8, (cv out k : F) = merkleNodeSpec (fun j => (cv left j : F)) (fun j => (cv right j : F)) k := by
  unfold poseidon2.baby_bear.w16.merkle.node
  obtain ⟨out, hok, hcan, hval⟩ := compress_correct left right hl hr
  refine ⟨out, hok, hcan, fun k hk => (hval k hk).trans ?_⟩
  unfold merkleNodeSpec; congr 1; funext j; unfold loopIn; split_ifs <;> simp

/-- **`baby_bear::poseidon2::w16::merkle::root_from_path`** folds `leaf_digest` along `path` using the bits of `index`. -/
theorem merkle_root_from_path_correct
    (leaf_digest : Array solmath_fields.baby_bear.BabyBear 8#usize) (index : U64) (path : Slice (Array solmath_fields.baby_bear.BabyBear 8#usize))
    (hleaf : ∀ k < 8, cv leaf_digest k < p)
    (hpath : ∀ j < path.val.length, ∀ k < 8, cv (path.val.getD j (Array.repeat 8#usize 0#u32)) k < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize,
      poseidon2.baby_bear.w16.merkle.root_from_path leaf_digest index path = .ok out ∧
      (∀ k < 8, cv out k < p) ∧
      ∀ k < 8, (cv out k : F) =
        merkleRootSpec merkleNodeSpec (fun m => (cv leaf_digest m : F)) index.val
          (path.val.map fun s m => (cv s m : F)) k := by
  let L := path.val.length
  let target : ℕ → F := merkleRootSpec merkleNodeSpec (fun m => (cv leaf_digest m : F)) index.val
    (path.val.map fun s m => (cv s m : F))
  have hL : (Slice.len path).val = L := by rw [Slice.len_val, Slice.length]
  have hLlt : L < UScalar.size .Usize := by
    have := (Slice.len path).hBounds; rw [← UScalar.size_def] at this; omega
  unfold poseidon2.baby_bear.w16.merkle.root_from_path poseidon2.baby_bear.w16.merkle.root_from_path_loop
  refine loop_spec (fun x => poseidon2.baby_bear.w16.merkle.root_from_path_loop.body path x.1 x.2.1 x.2.2)
    (fun n x => x.2.2.val + n = L ∧ (∀ k < 8, cv x.1 k < p) ∧
      ∀ k < 8, merkleRootSpec merkleNodeSpec (fun m => (cv x.1 m : F)) x.2.1.val
        ((path.val.drop x.2.2.val).map fun s m => (cv s m : F)) k = target k)
    (fun out => (∀ k < 8, cv out k < p) ∧ ∀ k < 8, (cv out k : F) = target k)
    ?_ ?_ L (leaf_digest, index, 0#usize) ⟨by simp, hleaf, fun k _ => by simp [target]⟩
  · rintro n ⟨cur, idx, i⟩ ⟨hn, hcur, hinv⟩
    dsimp only at hn hcur hinv ⊢
    have hilt : i.val < L := by omega
    have hlt : i < Slice.len path := by change i.val < (Slice.len path).val; rw [hL]; exact hilt
    have hdrop : path.val.drop i.val = path.val.getD i.val (Array.repeat 8#usize 0#u32) :: path.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hilt]; congr 1; exact (List.getD_eq_getElem _ _ hilt).symm
    have hsib := hpath i.val hilt
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [core.num.Usize.wrapping_add_val_eq]; have h1v : (1#usize).val = 1 := rfl; rw [h1v]
      exact Nat.mod_eq_of_lt (by omega)
    have hshr1 : (U64.wrapping_shr idx 1#u32).val = idx.val / 2 := by
      rw [u64_shr_val idx 1#u32 (by decide)]; rfl
    have hbit : ((idx &&& 1#u64) = 1#u64) ↔ idx.val % 2 = 1 := by
      constructor
      · intro h; have := congrArg UScalar.val h; rwa [u64_and_one_val] at this
      · intro h; apply UScalar.eq_of_val_eq; rw [u64_and_one_val]; exact h
    by_cases hb : (idx &&& 1#u64) = 1#u64
    · have hb1 : idx.val % 2 = 1 := hbit.mp hb
      obtain ⟨nxt, hnxt, hnxt_c, hnxt_v⟩ := merkle_node_correct (path.val.getD i.val (Array.repeat 8#usize 0#u32)) cur hsib hcur
      refine ⟨(nxt, U64.wrapping_shr idx 1#u32, core.num.Usize.wrapping_add i 1#usize), ?_, ?_, hnxt_c, ?_⟩
      · unfold poseidon2.baby_bear.w16.merkle.root_from_path_loop.body
        simp only [hlt, ↓reduceIte, lift, bind_ok, hb, merkle_slice_idx path i hilt, hnxt]
      · dsimp only; omega
      · intro k hk; dsimp only; rw [hshr1, hi1]
        rw [merkleRootSpec_congr (idx.val / 2) _ hnxt_v k hk]
        have := hinv k hk; rw [hdrop, List.map_cons, merkleRootSpec, ite_eq_left hb1] at this; exact this
    · have hb0 : idx.val % 2 ≠ 1 := fun h => hb (hbit.mpr h)
      obtain ⟨nxt, hnxt, hnxt_c, hnxt_v⟩ := merkle_node_correct cur (path.val.getD i.val (Array.repeat 8#usize 0#u32)) hcur hsib
      refine ⟨(nxt, U64.wrapping_shr idx 1#u32, core.num.Usize.wrapping_add i 1#usize), ?_, ?_, hnxt_c, ?_⟩
      · unfold poseidon2.baby_bear.w16.merkle.root_from_path_loop.body
        simp only [hlt, ↓reduceIte, lift, bind_ok, hb, merkle_slice_idx path i hilt, hnxt]
      · dsimp only; omega
      · intro k hk; dsimp only; rw [hshr1, hi1]
        rw [merkleRootSpec_congr (idx.val / 2) _ hnxt_v k hk]
        have := hinv k hk; rw [hdrop, List.map_cons, merkleRootSpec, ite_eq_right hb0] at this; exact this
  · rintro ⟨cur, idx, i⟩ ⟨hn, hcur, hinv⟩
    dsimp only at hn hcur hinv ⊢
    have hiL : i.val = L := by omega
    have hge : ¬ i < Slice.len path := by change ¬ i.val < (Slice.len path).val; rw [hL]; omega
    unfold poseidon2.baby_bear.w16.merkle.root_from_path_loop.body
    simp only [hge, ↓reduceIte]
    refine ⟨cur, rfl, hcur, fun k hk => ?_⟩
    have := hinv k hk; rw [hiL, List.drop_eq_nil_of_le (by omega), List.map_nil, merkleRootSpec] at this; exact this

private theorem digest8_eq_loop (body : Array solmath_fields.baby_bear.BabyBear 8#usize → Array solmath_fields.baby_bear.BabyBear 8#usize → Usize → Result (ControlFlow Usize Bool))
    (hbody : ∀ r c i, body r c i = poseidon2.baby_bear.w16.merkle.verify_path_loop0.body r c i)
    (root computed : Array solmath_fields.baby_bear.BabyBear 8#usize) :
    ∃ b : Bool, loop (body root computed) 0#usize = .ok b ∧
      (b = true ↔ ∀ k < 8, cv computed k = cv root k) := by
  have hd8 : poseidon2.baby_bear.w16.DIGEST.val = 8 := by unfold poseidon2.baby_bear.w16.DIGEST; rfl
  have aux : ∀ n (i : Usize), i.val + n = 8 →
      (∀ k < i.val, cv computed k = cv root k) →
      ∃ b : Bool, loop (body root computed) i = .ok b ∧
        (b = true ↔ ∀ k < 8, cv computed k = cv root k) := by
    intro n; induction n with
    | zero =>
      intro i hn hprev
      have hi : i.val = 8 := by omega
      have hge : ¬ i < poseidon2.baby_bear.w16.DIGEST := by change ¬ i.val < poseidon2.baby_bear.w16.DIGEST.val; rw [hd8]; omega
      refine ⟨true, ?_, ⟨fun _ k hk => hprev k (by omega), fun _ => rfl⟩⟩
      rw [loop.eq_1, hbody]; unfold poseidon2.baby_bear.w16.merkle.verify_path_loop0.body
      simp only [hge, ↓reduceIte, bind_ok]
    | succ n ih =>
      intro i hn hprev
      have hi : i.val < 8 := by omega
      have hlt : i < poseidon2.baby_bear.w16.DIGEST := by change i.val < poseidon2.baby_bear.w16.DIGEST.val; rw [hd8]; exact hi
      have hc : Array.index_usize computed i = .ok (computed.val.getD i.val 0#u32) := by
        rw [index_ok computed i (by change i.val < 8; exact hi), List.getD_eq_getElem]
      have hr : Array.index_usize root i = .ok (root.val.getD i.val 0#u32) := by
        rw [index_ok root i (by change i.val < 8; exact hi), List.getD_eq_getElem]
      by_cases hne : (computed.val.getD i.val 0#u32 != root.val.getD i.val 0#u32) = true
      · have hne' : cv computed i.val ≠ cv root i.val := by
          intro e; exact (bne_iff_ne.mp hne) (UScalar.eq_of_val_eq e)
        refine ⟨false, ?_, ⟨fun h => absurd h (by decide), fun h => absurd (h i.val hi) hne'⟩⟩
        rw [loop.eq_1, hbody]; unfold poseidon2.baby_bear.w16.merkle.verify_path_loop0.body
        simp only [hlt, ↓reduceIte, hc, hr, solmath_fields.baby_bear.BabyBear.get, bind_ok, hne]
      · have heq : cv computed i.val = cv root i.val := by
          have h : computed.val.getD i.val 0#u32 = root.val.getD i.val 0#u32 := by
            by_contra hc'; exact hne (bne_iff_ne.mpr hc')
          exact congrArg UScalar.val h
        have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := addU (by
          have h1v : (1#usize).val = 1 := rfl; omega)
        obtain ⟨b, hb, hbeq⟩ := ih (core.num.Usize.wrapping_add i 1#usize) (by omega) (fun k hk => by
          by_cases hki : k = i.val
          · subst hki; exact heq
          · exact hprev k (by omega))
        refine ⟨b, ?_, hbeq⟩
        rw [loop.eq_1, hbody]; unfold poseidon2.baby_bear.w16.merkle.verify_path_loop0.body
        simp only [hlt, ↓reduceIte, hc, hr, solmath_fields.baby_bear.BabyBear.get, bind_ok, hne, Bool.false_eq_true, lift]
        exact hb
  exact aux 8 0#usize rfl (fun k hk => by change k < 0 at hk; omega)

/-- **`baby_bear::poseidon2::w16::merkle::verify_path`** returns `true` iff `path.len == depth`,
`index < 2^depth`, and the computed Merkle root equals `root`. -/
theorem merkle_verify_path_correct
    (root leaf_digest : Array solmath_fields.baby_bear.BabyBear 8#usize) (index : U64)
    (path : Slice (Array solmath_fields.baby_bear.BabyBear 8#usize)) (depth : Usize)
    (hroot : ∀ k < 8, cv root k < p) (hleaf : ∀ k < 8, cv leaf_digest k < p)
    (hpath : ∀ j < path.val.length, ∀ k < 8, cv (path.val.getD j (Array.repeat 8#usize 0#u32)) k < p) :
    ∃ b : Bool, poseidon2.baby_bear.w16.merkle.verify_path root leaf_digest index path depth = .ok b ∧
      (b = true ↔ path.val.length = depth.val ∧ index.val < 2 ^ depth.val ∧
        ∀ k < 8, (cv root k : F) =
          merkleRootSpec merkleNodeSpec (fun m => (cv leaf_digest m : F)) index.val
            (path.val.map fun s m => (cv s m : F)) k) := by
  have hL : (Slice.len path).val = path.val.length := by rw [Slice.len_val, Slice.length]
  unfold poseidon2.baby_bear.w16.merkle.verify_path
  by_cases hlen : (Slice.len path != depth) = true
  · have hneq : path.val.length ≠ depth.val := by
      intro e; exact (bne_iff_ne.mp hlen) (UScalar.eq_of_val_eq (by rw [hL, e]))
    simp only [hlen, ↓reduceIte]
    exact ⟨false, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h.1 hneq⟩⟩
  · have hlen_eq : path.val.length = depth.val := by
      have h : Slice.len path = depth := by by_contra hne; exact hlen (bne_iff_ne.mpr hne)
      rw [← hL, h]
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨comp, hcomp, hcomp_c, hcomp_v⟩ := merkle_root_from_path_correct leaf_digest index path hleaf hpath
    have hcomp_iff : (∀ k < 8, cv comp k = cv root k) ↔
        (∀ k < 8, (cv root k : F) =
          merkleRootSpec merkleNodeSpec (fun m => (cv leaf_digest m : F)) index.val
            (path.val.map fun s m => (cv s m : F)) k) := by
      constructor
      · intro h k hk; rw [← h k hk]; exact hcomp_v k hk
      · intro h k hk
        have heqF : (cv comp k : F) = (cv root k : F) := (hcomp_v k hk).trans (h k hk).symm
        have hv := congrArg ZMod.val heqF
        rwa [ZMod.val_natCast_of_lt (hcomp_c k hk), ZMod.val_natCast_of_lt (hroot k hk)] at hv
    by_cases hd64 : depth < 64#usize
    · have hdlt : depth.val < 64 := hd64
      have hcast : (UScalar.cast .U32 depth).val = depth.val := cast_usize_u32 depth (by omega)
      have hshr : (U64.wrapping_shr index (UScalar.cast .U32 depth)).val = index.val / 2 ^ depth.val := by
        rw [u64_shr_val _ _ (by omega), hcast]
      simp only [hd64, ↓reduceIte, lift, bind_ok]
      by_cases hnz : (U64.wrapping_shr index (UScalar.cast .U32 depth) != 0#u64) = true
      · have hge : ¬ index.val < 2 ^ depth.val := by
          have hne0 : index.val / 2 ^ depth.val ≠ 0 := by
            intro e; exact (bne_iff_ne.mp hnz) (UScalar.eq_of_val_eq (by rw [hshr, e]; rfl))
          intro hlt; exact hne0 (Nat.div_eq_of_lt hlt)
        simp only [hnz, ↓reduceIte]
        exact ⟨false, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h.2.1 hge⟩⟩
      · have hlt_idx : index.val < 2 ^ depth.val := by
          have h0 : index.val / 2 ^ depth.val = 0 := by
            have h : U64.wrapping_shr index (UScalar.cast .U32 depth) = 0#u64 := by
              by_contra hc; exact hnz (bne_iff_ne.mpr hc)
            have hv := congrArg UScalar.val h; rwa [hshr] at hv
          exact (Nat.div_eq_zero_iff.mp h0).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
        simp only [hnz, Bool.false_eq_true, ↓reduceIte, hcomp, bind_ok]
        unfold poseidon2.baby_bear.w16.merkle.verify_path_loop0
        obtain ⟨b, hb, hbeq⟩ := digest8_eq_loop poseidon2.baby_bear.w16.merkle.verify_path_loop0.body (fun _ _ _ => rfl) root comp
        exact ⟨b, hb, by rw [hbeq, hcomp_iff]; exact ⟨fun h => ⟨hlen_eq, hlt_idx, h⟩, fun h => h.2.2⟩⟩
    · have hdge : 64 ≤ depth.val := by change ¬ depth.val < 64 at hd64; omega
      have hlt_idx : index.val < 2 ^ depth.val := by
        have h64 : index.val < 2 ^ 64 := by have h := index.hBounds; rwa [UScalarTy.U64_numBits_eq] at h
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by decide) hdge)
      simp only [hd64, ↓reduceIte, hcomp, bind_ok]
      unfold poseidon2.baby_bear.w16.merkle.verify_path_loop1
      obtain ⟨b, hb, hbeq⟩ := digest8_eq_loop poseidon2.baby_bear.w16.merkle.verify_path_loop1.body (fun r c i => by
        unfold poseidon2.baby_bear.w16.merkle.verify_path_loop1.body poseidon2.baby_bear.w16.merkle.verify_path_loop0.body; rfl) root comp
      exact ⟨b, hb, by rw [hbeq, hcomp_iff]; exact ⟨fun h => ⟨hlen_eq, hlt_idx, h⟩, fun h => h.2.2⟩⟩

#print axioms merkle_leaf_correct
#print axioms merkle_node_correct
#print axioms merkle_root_from_path_correct
#print axioms merkle_verify_path_correct

#print axioms permute_correct
#print axioms compress_correct
#print axioms hash_correct

end SolmathHash.Correct.BabyBear.W16

/-! # Poseidon2 over BabyBear at width 24: the Rust computes the permutation

The proof structure follows `Poseidon.lean` (the Mersenne-31 width-24 permutation). -/

namespace SolmathHash.Correct.BabyBear.W24
open Aeneas Aeneas.Std Aeneas.Std.Result
open SolmathFields.Correct hiding p F pU p64_ok p64_val modp cast_mod reduce_correct add_correct
open SolmathFields.Correct.BabyBear SolmathHash SolmathHash.DepBridge

abbrev pU : U64 := UScalar.cast .U64 SolmathFields.baby_bear.P

theorem p64_ok : solmath_fields.baby_bear.lanes.P64 = .ok pU := by rw [baby_bear_P64]; exact P64_ok

theorem p64_val : pU.val = p := P64_val

/-- `x % P` never fails and is the remainder. -/
theorem modp (x : U64) : ∃ r : U64, (x % pU) = Result.ok r ∧ r.val = x.val % p :=
  ⟨_, remP x, umodP_val x⟩

/-! ## Lanes, states, and loops -/


theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← Result.ok (a, b); f x y) = f a b := by rw [bind_ok]; rfl

theorem bind_ok_pair2 {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let ((x, y), z) ← Result.ok ((a, b), c); f x y z) = f a b c := by rw [bind_ok]; rfl

theorem bind_ok_triple {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← Result.ok (a, b, c); f x y z) = f a b c := by rw [bind_ok]; rfl

abbrev Lanes := Array U64 24#usize
abbrev State := Array solmath_fields.baby_bear.BabyBear 24#usize

/-- The integer in lane `k` (zero past the end). -/
def lane (s : Lanes) (k : ℕ) : ℕ := (s.val.getD k 0#u64).val

theorem len (s : Lanes) : s.val.length = 24 := by have h := s.property; simp [h]

/-- Entry `k` of a table of 24 round constants or state elements. -/
def con (rc : Array U32 24#usize) (k : ℕ) : ℕ := (rc.val.getD k 0#u32).val

theorem con_lt (rc : Array U32 24#usize) (k : ℕ) : con rc k < 2 ^ 32 := u32_lt _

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

theorem state_idx (st : State) (i : Usize) (h : i.val < 24) :
    ∃ x : solmath_fields.baby_bear.BabyBear, Array.index_usize st i = .ok x ∧ x.val = con st i.val := by
  refine ⟨_, index_ok st i h, ?_⟩
  unfold con
  rw [List.getD_eq_getElem _ _ (by have := st.property; have h2 : (24#usize).val = 24 := rfl; omega)]

theorem rc_idx (rc : Array U32 24#usize) (i : Usize) (h : i.val < 24) :
    ∃ x : U32, Array.index_usize rc i = .ok x ∧ x.val = con rc i.val := by
  refine ⟨_, index_ok rc i h, ?_⟩
  unfold con
  rw [List.getD_eq_getElem _ _ (by have := rc.property; have h2 : (24#usize).val = 24 := rfl; omega)]

theorem state_upd (st : State) (i : Usize) (v : solmath_fields.baby_bear.BabyBear) (h : i.val < 24) :
    ∃ st' : State, Array.update st i v = .ok st' ∧
      ∀ k, con st' k = if k = i.val then v.val else con st k := by
  obtain ⟨st', h1, h2⟩ := update_ok st i v h
  have hlen : st.val.length = 24 := by have := st.property; simp [this]
  refine ⟨st', h1, fun k => ?_⟩
  unfold con
  rw [h2]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]


theorem table_idxK {α : Type} {n : Usize} (a : Array α n) (i : Usize) (k : ℕ) (d : α)
    (hk : i.val = k) (h : k < n.val) : Array.index_usize a i = .ok (a.val.getD k d) := by
  have hi : i.val < n.val := by omega
  have hlt : k < a.val.length := by have := a.property; omega
  rw [index_ok a i hi, List.getD_eq_getElem _ _ hlt]
  congr 1; simp only [hk]

theorem idxK (s : Lanes) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 24) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = lane s k := by
  obtain ⟨x, hx, vx⟩ := idx s i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

theorem updK (s : Lanes) (i : Usize) (k : ℕ) (v : U64) (hk : i.val = k) (h : k < 24) :
    ∃ s' : Lanes, Array.update s i v = .ok s' ∧
      ∀ j, lane s' j = if j = k then v.val else lane s j := by
  obtain ⟨s', hs', ws'⟩ := upd s i v (by omega)
  exact ⟨s', hs', fun j => by rw [ws' j, hk]⟩

theorem state_idxK (st : State) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 24) :
    ∃ x : solmath_fields.baby_bear.BabyBear, Array.index_usize st i = .ok x ∧ x.val = con st k := by
  obtain ⟨x, hx, vx⟩ := state_idx st i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

theorem rc_idxK (rc : Array U32 24#usize) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 24) :
    ∃ x : U32, Array.index_usize rc i = .ok x ∧ x.val = con rc k := by
  obtain ⟨x, hx, vx⟩ := rc_idx rc i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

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

theorem width : poseidon2.baby_bear.w24.WIDTH.val = 24 := by unfold poseidon2.baby_bear.w24.WIDTH; rfl

/-- Entry `k` of the internal diagonal `DIAG`, stored as a canonical residue. -/
def dg (k : ℕ) : ℕ := (poseidon2.baby_bear.w24.DIAG.val.getD k 0#u32).val

theorem dg0 : dg 0 = p - 2 := by
  unfold dg poseidon2.baby_bear.w24.DIAG; rfl

theorem sbox_ok (x : U64) (h : x.val < 2 ^ 31) :
    ∃ y, poseidon2.baby_bear.w24.sbox x = .ok y ∧ y.val = x.val ^ 7 % p := by
  unfold poseidon2.baby_bear.w24.sbox
  simp only [p64_ok, lift, bind_ok]
  have hsq : ∀ a b : ℕ, a < 2 ^ 31 → b < 2 ^ 31 → a * b < 2 ^ 64 := fun a b ha hb =>
    lt_trans (Nat.mul_lt_mul'' ha hb) (by decide)
  have hm : ∀ n, n % p < 2 ^ 31 := fun n => lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨x2, h2, v2⟩ := modp (core.num.U64.wrapping_mul x x)
  rw [h2, bind_ok]
  rw [mul64 (hsq _ _ h h)] at v2
  have b2 : x2.val < 2 ^ 31 := by rw [v2]; exact hm _
  obtain ⟨x3, h3, v3⟩ := modp (core.num.U64.wrapping_mul x2 x)
  rw [h3, bind_ok]
  rw [mul64 (hsq _ _ b2 h)] at v3
  have b3 : x3.val < 2 ^ 31 := by rw [v3]; exact hm _
  obtain ⟨x6, h6, v6⟩ := modp (core.num.U64.wrapping_mul x3 x3)
  rw [h6, bind_ok]
  rw [mul64 (hsq _ _ b3 b3)] at v6
  have b6 : x6.val < 2 ^ 31 := by rw [v6]; exact hm _
  obtain ⟨x7, h7, v7⟩ := modp (core.num.U64.wrapping_mul x6 x)
  rw [mul64 (hsq _ _ b6 h)] at v7
  refine ⟨x7, h7, ?_⟩
  rw [v7, v6, v3, v2]
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  simp only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod]
  ring

theorem sbox_umod_ok (x : U64) (c : U32) (hx : x.val < 2 ^ 40) :
    ∃ y, poseidon2.baby_bear.w24.sbox (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU) = .ok y ∧
      y.val = ((x.val + c.val) % p) ^ 7 % p := by
  have hc : c.val < 2 ^ 32 := u32_lt c
  have hv : (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU).val = (x.val + c.val) % p := by
    rw [umodP_val, add64 (by rw [cast64]; omega), cast64]
  have Br : (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU).val < 2 ^ 31 := by
    rw [hv]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y, hy, vy⟩ := sbox_ok _ Br
  rw [hv] at vy
  exact ⟨y, hy, vy⟩

/-- The four-lane block, over the integers. -/
def blockN {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  let b := 4 * (k / 4)
  if k % 4 = 0 then 2 * f b + 3 * f (b + 1) + f (b + 2) + f (b + 3)
  else if k % 4 = 1 then f b + 2 * f (b + 1) + 3 * f (b + 2) + f (b + 3)
  else if k % 4 = 2 then f b + f (b + 1) + 2 * f (b + 2) + 3 * f (b + 3)
  else 3 * f b + f (b + 1) + f (b + 2) + 2 * f (b + 3)

theorem block4_inline_ok (s : Lanes) (k : Usize) (a b c d : U64)
    (hk : k.val + 4 ≤ 24)
    (ha : a.val < 2 ^ 40) (hb : b.val < 2 ^ 40) (hc : c.val < 2 ^ 40) (hd : d.val < 2 ^ 40) :
    ∃ s', poseidon2.baby_bear.w24.block4_inline s k a b c d = .ok s' ∧
      ∀ j, lane s' j =
        if j = k.val then 2 * a.val + 3 * b.val + c.val + d.val
        else if j = k.val + 1 then a.val + 2 * b.val + 3 * c.val + d.val
        else if j = k.val + 2 then a.val + b.val + 2 * c.val + 3 * d.val
        else if j = k.val + 3 then 3 * a.val + b.val + c.val + 2 * d.val
        else lane s j := by
  unfold poseidon2.baby_bear.w24.block4_inline
  simp only [lift, bind_ok]
  have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
  have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
  have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
  have ht01 : (core.num.U64.wrapping_add a b).val = a.val + b.val := add64 (by omega)
  have ht23 : (core.num.U64.wrapping_add c d).val = c.val + d.val := add64 (by omega)
  generalize core.num.U64.wrapping_add a b = t01 at ht01 ⊢
  generalize core.num.U64.wrapping_add c d = t23 at ht23 ⊢
  have ht0123 : (core.num.U64.wrapping_add t01 t23).val = t01.val + t23.val := add64 (by omega)
  generalize core.num.U64.wrapping_add t01 t23 = t0123 at ht0123 ⊢
  have ht01123 : (core.num.U64.wrapping_add t0123 b).val = t0123.val + b.val := add64 (by omega)
  have ht01233 : (core.num.U64.wrapping_add t0123 d).val = t0123.val + d.val := add64 (by omega)
  generalize core.num.U64.wrapping_add t0123 b = t01123 at ht01123 ⊢
  generalize core.num.U64.wrapping_add t0123 d = t01233 at ht01233 ⊢
  have hv0 : (core.num.U64.wrapping_add t01123 t01).val = t01123.val + t01.val := add64 (by omega)
  have h2c : (U64.wrapping_shl c 1#u32).val = 2 * c.val := dbl64 (by omega)
  have hv1 : (core.num.U64.wrapping_add t01123 (U64.wrapping_shl c 1#u32)).val = t01123.val + 2 * c.val := by
    rw [add64 (by rw [h2c]; omega), h2c]
  have hv2 : (core.num.U64.wrapping_add t01233 t23).val = t01233.val + t23.val := add64 (by omega)
  have h2a : (U64.wrapping_shl a 1#u32).val = 2 * a.val := dbl64 (by omega)
  have hv3 : (core.num.U64.wrapping_add t01233 (U64.wrapping_shl a 1#u32)).val = t01233.val + 2 * a.val := by
    rw [add64 (by rw [h2a]; omega), h2a]
  obtain ⟨s1, h1, w1⟩ := upd s k (core.num.U64.wrapping_add t01123 t01) (by omega)
  obtain ⟨s2, h2, w2⟩ := upd s1 (core.num.Usize.wrapping_add k 1#usize) (core.num.U64.wrapping_add t01123 (U64.wrapping_shl c 1#u32)) (by rw [e1]; omega)
  obtain ⟨s3, h3, w3⟩ := upd s2 (core.num.Usize.wrapping_add k 2#usize) (core.num.U64.wrapping_add t01233 t23) (by rw [e2]; omega)
  obtain ⟨s4, h4, w4⟩ := upd s3 (core.num.Usize.wrapping_add k 3#usize) (core.num.U64.wrapping_add t01233 (U64.wrapping_shl a 1#u32)) (by rw [e3]; omega)
  simp only [h1, h2, h3, h4, bind_ok]
  refine ⟨s4, rfl, fun j => ?_⟩
  rw [w4, w3, w2, w1, e1, e2, e3, hv0, hv1, hv2, hv3]
  split_ifs <;> omega

theorem block4_inline_okK (s : Lanes) (i : Usize) (k : ℕ) (a b c d : U64)
    (hi : i.val = k) (hk : k + 4 ≤ 24)
    (ha : a.val < 2 ^ 40) (hb : b.val < 2 ^ 40) (hc : c.val < 2 ^ 40) (hd : d.val < 2 ^ 40) :
    ∃ s', poseidon2.baby_bear.w24.block4_inline s i a b c d = .ok s' ∧
      ∀ j, lane s' j =
        if j = k then 2 * a.val + 3 * b.val + c.val + d.val
        else if j = k + 1 then a.val + 2 * b.val + 3 * c.val + d.val
        else if j = k + 2 then a.val + b.val + 2 * c.val + 3 * d.val
        else if j = k + 3 then 3 * a.val + b.val + c.val + 2 * d.val
        else lane s j := by
  obtain ⟨s', hs', ws'⟩ := block4_inline_ok s i a b c d (by omega) ha hb hc hd
  exact ⟨s', hs', fun j => by rw [ws' j, hi]⟩

/-- Every lane plus the sum of its column. -/
def columnsN {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  f k + (f (k % 4) + f (k % 4 + 4) + f (k % 4 + 8) + f (k % 4 + 12) + f (k % 4 + 16) + f (k % 4 + 20))

theorem init_blocks_ok (state : State) (s : Lanes) (hB : ∀ k < 24, con state k < p) :
    ∃ t, poseidon2.baby_bear.w24.init_blocks state s = .ok t ∧ ∀ k < 24, lane t k = blockN (con state) k := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.init_blocks
  simp only [lift, bind_ok]
  obtain ⟨x0, hx0, vx0⟩ := state_idxK state 0#usize 0 rfl (by decide)
  obtain ⟨x1, hx1, vx1⟩ := state_idxK state 1#usize 1 rfl (by decide)
  obtain ⟨x2, hx2, vx2⟩ := state_idxK state 2#usize 2 rfl (by decide)
  obtain ⟨x3, hx3, vx3⟩ := state_idxK state 3#usize 3 rfl (by decide)
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 (UScalar.cast .U64 x0) (UScalar.cast .U64 x1) (UScalar.cast .U64 x2) (UScalar.cast .U64 x3) rfl (by decide) (by rw [cast64, vx0]; have := hB 0 (by decide); omega) (by rw [cast64, vx1]; have := hB 1 (by decide); omega) (by rw [cast64, vx2]; have := hB 2 (by decide); omega) (by rw [cast64, vx3]; have := hB 3 (by decide); omega)
  obtain ⟨x4, hx4, vx4⟩ := state_idxK state 4#usize 4 rfl (by decide)
  obtain ⟨x5, hx5, vx5⟩ := state_idxK state 5#usize 5 rfl (by decide)
  obtain ⟨x6, hx6, vx6⟩ := state_idxK state 6#usize 6 rfl (by decide)
  obtain ⟨x7, hx7, vx7⟩ := state_idxK state 7#usize 7 rfl (by decide)
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 (UScalar.cast .U64 x4) (UScalar.cast .U64 x5) (UScalar.cast .U64 x6) (UScalar.cast .U64 x7) rfl (by decide) (by rw [cast64, vx4]; have := hB 4 (by decide); omega) (by rw [cast64, vx5]; have := hB 5 (by decide); omega) (by rw [cast64, vx6]; have := hB 6 (by decide); omega) (by rw [cast64, vx7]; have := hB 7 (by decide); omega)
  obtain ⟨x8, hx8, vx8⟩ := state_idxK state 8#usize 8 rfl (by decide)
  obtain ⟨x9, hx9, vx9⟩ := state_idxK state 9#usize 9 rfl (by decide)
  obtain ⟨x10, hx10, vx10⟩ := state_idxK state 10#usize 10 rfl (by decide)
  obtain ⟨x11, hx11, vx11⟩ := state_idxK state 11#usize 11 rfl (by decide)
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 (UScalar.cast .U64 x8) (UScalar.cast .U64 x9) (UScalar.cast .U64 x10) (UScalar.cast .U64 x11) rfl (by decide) (by rw [cast64, vx8]; have := hB 8 (by decide); omega) (by rw [cast64, vx9]; have := hB 9 (by decide); omega) (by rw [cast64, vx10]; have := hB 10 (by decide); omega) (by rw [cast64, vx11]; have := hB 11 (by decide); omega)
  obtain ⟨x12, hx12, vx12⟩ := state_idxK state 12#usize 12 rfl (by decide)
  obtain ⟨x13, hx13, vx13⟩ := state_idxK state 13#usize 13 rfl (by decide)
  obtain ⟨x14, hx14, vx14⟩ := state_idxK state 14#usize 14 rfl (by decide)
  obtain ⟨x15, hx15, vx15⟩ := state_idxK state 15#usize 15 rfl (by decide)
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 (UScalar.cast .U64 x12) (UScalar.cast .U64 x13) (UScalar.cast .U64 x14) (UScalar.cast .U64 x15) rfl (by decide) (by rw [cast64, vx12]; have := hB 12 (by decide); omega) (by rw [cast64, vx13]; have := hB 13 (by decide); omega) (by rw [cast64, vx14]; have := hB 14 (by decide); omega) (by rw [cast64, vx15]; have := hB 15 (by decide); omega)
  obtain ⟨x16, hx16, vx16⟩ := state_idxK state 16#usize 16 rfl (by decide)
  obtain ⟨x17, hx17, vx17⟩ := state_idxK state 17#usize 17 rfl (by decide)
  obtain ⟨x18, hx18, vx18⟩ := state_idxK state 18#usize 18 rfl (by decide)
  obtain ⟨x19, hx19, vx19⟩ := state_idxK state 19#usize 19 rfl (by decide)
  obtain ⟨s5, hs5, ws5⟩ := block4_inline_okK s4 16#usize 16 (UScalar.cast .U64 x16) (UScalar.cast .U64 x17) (UScalar.cast .U64 x18) (UScalar.cast .U64 x19) rfl (by decide) (by rw [cast64, vx16]; have := hB 16 (by decide); omega) (by rw [cast64, vx17]; have := hB 17 (by decide); omega) (by rw [cast64, vx18]; have := hB 18 (by decide); omega) (by rw [cast64, vx19]; have := hB 19 (by decide); omega)
  obtain ⟨x20, hx20, vx20⟩ := state_idxK state 20#usize 20 rfl (by decide)
  obtain ⟨x21, hx21, vx21⟩ := state_idxK state 21#usize 21 rfl (by decide)
  obtain ⟨x22, hx22, vx22⟩ := state_idxK state 22#usize 22 rfl (by decide)
  obtain ⟨x23, hx23, vx23⟩ := state_idxK state 23#usize 23 rfl (by decide)
  obtain ⟨s6, hs6, ws6⟩ := block4_inline_okK s5 20#usize 20 (UScalar.cast .U64 x20) (UScalar.cast .U64 x21) (UScalar.cast .U64 x22) (UScalar.cast .U64 x23) rfl (by decide) (by rw [cast64, vx20]; have := hB 20 (by decide); omega) (by rw [cast64, vx21]; have := hB 21 (by decide); omega) (by rw [cast64, vx22]; have := hB 22 (by decide); omega) (by rw [cast64, vx23]; have := hB 23 (by decide); omega)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hs1, hs2, hs3, hs4, hs5, hs6, solmath_fields.baby_bear.BabyBear.get, bind_ok]
  refine ⟨s6, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [cast64, vx0, vx1, vx2, vx3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [cast64, vx4, vx5, vx6, vx7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [cast64, vx8, vx9, vx10, vx11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h3 : k < 16
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4]; simp only [cast64, vx12, vx13, vx14, vx15]
    have hdiv : 4 * (k / 4) = 12 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h4 : k < 20
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5]; simp only [cast64, vx16, vx17, vx18, vx19]
    have hdiv : 4 * (k / 4) = 16 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  rw [ws6]; simp only [cast64, vx20, vx21, vx22, vx23]
  have hdiv : 4 * (k / 4) = 20 := by omega
  unfold blockN; simp only [hdiv]; interval_cases k <;> simp

theorem mix_col_ok (s : Lanes) (c : Usize) (hc : c.val < 4) (hB : ∀ m < 6, lane s (c.val + 4 * m) < 2 ^ 40) :
    ∃ t, poseidon2.baby_bear.w24.mix_col s c = .ok t ∧
      ∀ j < 24, lane t j = if j % 4 = c.val then columnsN (lane s) j else lane s j := by
  unfold poseidon2.baby_bear.w24.mix_col
  simp only [lift, bind_ok]
  have e4 : (core.num.Usize.wrapping_add c 4#usize).val = c.val + 4 := addU (by change c.val + 4 < _; omega)
  have e8 : (core.num.Usize.wrapping_add c 8#usize).val = c.val + 8 := addU (by change c.val + 8 < _; omega)
  have e12 : (core.num.Usize.wrapping_add c 12#usize).val = c.val + 12 := addU (by change c.val + 12 < _; omega)
  have e16 : (core.num.Usize.wrapping_add c 16#usize).val = c.val + 16 := addU (by change c.val + 16 < _; omega)
  have e20 : (core.num.Usize.wrapping_add c 20#usize).val = c.val + 20 := addU (by change c.val + 20 < _; omega)
  obtain ⟨x0, h0, v0⟩ := idx s c (by omega)
  obtain ⟨x1, h1, v1⟩ := idx s (core.num.Usize.wrapping_add c 4#usize) (by rw [e4]; omega)
  rw [e4] at v1
  obtain ⟨x2, h2, v2⟩ := idx s (core.num.Usize.wrapping_add c 8#usize) (by rw [e8]; omega)
  rw [e8] at v2
  obtain ⟨x3, h3, v3⟩ := idx s (core.num.Usize.wrapping_add c 12#usize) (by rw [e12]; omega)
  rw [e12] at v3
  obtain ⟨x4, h4, v4⟩ := idx s (core.num.Usize.wrapping_add c 16#usize) (by rw [e16]; omega)
  rw [e16] at v4
  obtain ⟨x5, h5, v5⟩ := idx s (core.num.Usize.wrapping_add c 20#usize) (by rw [e20]; omega)
  rw [e20] at v5
  simp only [h0, h1, h2, h3, h4, h5, bind_ok]
  have B0 : x0.val < 2 ^ 40 := by rw [v0]; simpa using hB 0 (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [v1]; simpa using hB 1 (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [v2]; simpa using hB 2 (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [v3]; simpa using hB 3 (by decide)
  have B4 : x4.val < 2 ^ 40 := by rw [v4]; simpa using hB 4 (by decide)
  have B5 : x5.val < 2 ^ 40 := by rw [v5]; simpa using hB 5 (by decide)
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
  have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
  have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
  have go : ∀ x : U64, x.val < 2 ^ 40 → (core.num.U64.wrapping_add x sum).val = x.val + sum.val := fun x hx => add64 (by omega)
  obtain ⟨u0, g0, w0⟩ := upd s c (core.num.U64.wrapping_add x0 sum) (by omega)
  rw [go _ B0] at w0
  obtain ⟨u1, g1, w1⟩ := upd u0 (core.num.Usize.wrapping_add c 4#usize) (core.num.U64.wrapping_add x1 sum) (by rw [e4]; omega)
  rw [e4, go _ B1] at w1
  obtain ⟨u2, g2, w2⟩ := upd u1 (core.num.Usize.wrapping_add c 8#usize) (core.num.U64.wrapping_add x2 sum) (by rw [e8]; omega)
  rw [e8, go _ B2] at w2
  obtain ⟨u3, g3, w3⟩ := upd u2 (core.num.Usize.wrapping_add c 12#usize) (core.num.U64.wrapping_add x3 sum) (by rw [e12]; omega)
  rw [e12, go _ B3] at w3
  obtain ⟨u4, g4, w4⟩ := upd u3 (core.num.Usize.wrapping_add c 16#usize) (core.num.U64.wrapping_add x4 sum) (by rw [e16]; omega)
  rw [e16, go _ B4] at w4
  obtain ⟨u5, g5, w5⟩ := upd u4 (core.num.Usize.wrapping_add c 20#usize) (core.num.U64.wrapping_add x5 sum) (by rw [e20]; omega)
  rw [e20, go _ B5] at w5
  simp only [g0, g1, g2, g3, g4, g5, bind_ok]
  refine ⟨u5, rfl, fun j hj => ?_⟩
  rw [w5, w4, w3, w2, w1, w0]
  by_cases hmod : j % 4 = c.val
  · rw [ite_eq_left hmod]; unfold columnsN; rw [hmod]
    have hj' : j = c.val ∨ j = c.val + 4 ∨ j = c.val + 8 ∨ j = c.val + 12 ∨ j = c.val + 16 ∨ j = c.val + 20 := by omega
    rcases hj' with h | h | h | h | h | h <;> subst h <;> simp only [← v0, ← v1, ← v2, ← v3, ← v4, ← v5] <;> split_ifs <;> omega
  · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem mix_col_okK (s : Lanes) (ci : Usize) (c : ℕ) (hci : ci.val = c) (hc : c < 4)
    (hB : ∀ m < 6, lane s (c + 4 * m) < 2 ^ 40) :
    ∃ t, poseidon2.baby_bear.w24.mix_col s ci = .ok t ∧ ∀ j < 24, lane t j = if j % 4 = c then columnsN (lane s) j else lane s j := by
  obtain ⟨t, ht, wt⟩ := mix_col_ok s ci (by omega) (fun m hm => by rw [hci]; exact hB m hm)
  exact ⟨t, ht, fun j hj => by rw [wt j hj, hci]⟩

theorem mix_all_cols_ok (s : Lanes) (hB : ∀ k < 24, lane s k < 2 ^ 40) :
    ∃ t, poseidon2.baby_bear.w24.mix_all_cols s = .ok t ∧ ∀ k < 24, lane t k = columnsN (lane s) k := by
  unfold poseidon2.baby_bear.w24.mix_all_cols
  obtain ⟨s1, h1, w1⟩ := mix_col_okK s 0#usize 0 rfl (by decide) (fun m hm => hB _ (by omega))
  obtain ⟨s2, h2, w2⟩ := mix_col_okK s1 1#usize 1 rfl (by decide) (fun m hm => by rw [w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  obtain ⟨s3, h3, w3⟩ := mix_col_okK s2 2#usize 2 rfl (by decide) (fun m hm => by rw [w2 _ (by omega), ite_eq_right (by omega), w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  obtain ⟨s4, h4, w4⟩ := mix_col_okK s3 3#usize 3 rfl (by decide) (fun m hm => by rw [w3 _ (by omega), ite_eq_right (by omega), w2 _ (by omega), ite_eq_right (by omega), w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  simp only [h1, h2, h3, h4, bind_ok]
  refine ⟨s4, rfl, fun k hk => ?_⟩
  have hcols : ∀ (u : Lanes) (c : ℕ), c < 4 → (∀ j < 24, j % 4 = c → lane u j = lane s j) →
      ∀ j < 24, j % 4 = c → columnsN (lane u) j = columnsN (lane s) j := by
    intro u c hc hu j hj hmod; unfold columnsN
    rw [hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega)]
  rw [w4 k hk]; by_cases h3' : k % 4 = 3
  · rw [ite_eq_left h3']; exact hcols s3 3 (by decide) (fun j hj hm => by rw [w3 j hj, ite_eq_right (by omega), w2 j hj, ite_eq_right (by omega), w1 j hj, ite_eq_right (by omega)]) k hk h3'
  · rw [ite_eq_right h3', w3 k hk]; by_cases h2' : k % 4 = 2
    · rw [ite_eq_left h2']; exact hcols s2 2 (by decide) (fun j hj hm => by rw [w2 j hj, ite_eq_right (by omega), w1 j hj, ite_eq_right (by omega)]) k hk h2'
    · rw [ite_eq_right h2', w2 k hk]; by_cases h1' : k % 4 = 1
      · rw [ite_eq_left h1']; exact hcols s1 1 (by decide) (fun j hj hm => by rw [w1 j hj, ite_eq_right (by omega)]) k hk h1'
      · rw [ite_eq_right h1', w1 k hk, ite_eq_left (by omega)]

theorem full_sbox_blocks_ok (s : Lanes) (rc : Array U32 24#usize) (hB : ∀ k < 24, lane s k < 2 ^ 40) :
    ∃ t, poseidon2.baby_bear.w24.full_sbox_blocks s rc = .ok t ∧
      ∀ k < 24, lane t k = blockN (fun j => ((lane s j + con rc j) % p) ^ 7 % p) k := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.full_sbox_blocks poseidon2.baby_bear.w24.block4_0 poseidon2.baby_bear.w24.block4_4 poseidon2.baby_bear.w24.block4_8 poseidon2.baby_bear.w24.block4_12 poseidon2.baby_bear.w24.block4_16 poseidon2.baby_bear.w24.block4_20
  simp only [p64_ok, remP, lift, bind_ok]
  obtain ⟨x0, hx0, vx0⟩ := idxK s 0#usize 0 rfl (by decide)
  obtain ⟨c0, hc0, vc0⟩ := rc_idxK rc 0#usize 0 rfl (by decide)
  obtain ⟨y0, hy0, vy0⟩ := sbox_umod_ok x0 c0 (by rw [vx0]; exact hB 0 (by decide))
  rw [vx0, vc0] at vy0
  obtain ⟨x1, hx1, vx1⟩ := idxK s 1#usize 1 rfl (by decide)
  obtain ⟨c1, hc1, vc1⟩ := rc_idxK rc 1#usize 1 rfl (by decide)
  obtain ⟨y1, hy1, vy1⟩ := sbox_umod_ok x1 c1 (by rw [vx1]; exact hB 1 (by decide))
  rw [vx1, vc1] at vy1
  obtain ⟨x2, hx2, vx2⟩ := idxK s 2#usize 2 rfl (by decide)
  obtain ⟨c2, hc2, vc2⟩ := rc_idxK rc 2#usize 2 rfl (by decide)
  obtain ⟨y2, hy2, vy2⟩ := sbox_umod_ok x2 c2 (by rw [vx2]; exact hB 2 (by decide))
  rw [vx2, vc2] at vy2
  obtain ⟨x3, hx3, vx3⟩ := idxK s 3#usize 3 rfl (by decide)
  obtain ⟨c3, hc3, vc3⟩ := rc_idxK rc 3#usize 3 rfl (by decide)
  obtain ⟨y3, hy3, vy3⟩ := sbox_umod_ok x3 c3 (by rw [vx3]; exact hB 3 (by decide))
  rw [vx3, vc3] at vy3
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 y0 y1 y2 y3 rfl (by decide) (by rw [vy0]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy1]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy2]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy3]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x4, hx4, vx4⟩ := idxK s1 4#usize 4 rfl (by decide)
  rw [ws1] at vx4; simp at vx4
  obtain ⟨c4, hc4, vc4⟩ := rc_idxK rc 4#usize 4 rfl (by decide)
  obtain ⟨y4, hy4, vy4⟩ := sbox_umod_ok x4 c4 (by rw [vx4]; exact hB 4 (by decide))
  rw [vx4, vc4] at vy4
  obtain ⟨x5, hx5, vx5⟩ := idxK s1 5#usize 5 rfl (by decide)
  rw [ws1] at vx5; simp at vx5
  obtain ⟨c5, hc5, vc5⟩ := rc_idxK rc 5#usize 5 rfl (by decide)
  obtain ⟨y5, hy5, vy5⟩ := sbox_umod_ok x5 c5 (by rw [vx5]; exact hB 5 (by decide))
  rw [vx5, vc5] at vy5
  obtain ⟨x6, hx6, vx6⟩ := idxK s1 6#usize 6 rfl (by decide)
  rw [ws1] at vx6; simp at vx6
  obtain ⟨c6, hc6, vc6⟩ := rc_idxK rc 6#usize 6 rfl (by decide)
  obtain ⟨y6, hy6, vy6⟩ := sbox_umod_ok x6 c6 (by rw [vx6]; exact hB 6 (by decide))
  rw [vx6, vc6] at vy6
  obtain ⟨x7, hx7, vx7⟩ := idxK s1 7#usize 7 rfl (by decide)
  rw [ws1] at vx7; simp at vx7
  obtain ⟨c7, hc7, vc7⟩ := rc_idxK rc 7#usize 7 rfl (by decide)
  obtain ⟨y7, hy7, vy7⟩ := sbox_umod_ok x7 c7 (by rw [vx7]; exact hB 7 (by decide))
  rw [vx7, vc7] at vy7
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 y4 y5 y6 y7 rfl (by decide) (by rw [vy4]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy5]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy6]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy7]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x8, hx8, vx8⟩ := idxK s2 8#usize 8 rfl (by decide)
  rw [ws2, ws1] at vx8; simp at vx8
  obtain ⟨c8, hc8, vc8⟩ := rc_idxK rc 8#usize 8 rfl (by decide)
  obtain ⟨y8, hy8, vy8⟩ := sbox_umod_ok x8 c8 (by rw [vx8]; exact hB 8 (by decide))
  rw [vx8, vc8] at vy8
  obtain ⟨x9, hx9, vx9⟩ := idxK s2 9#usize 9 rfl (by decide)
  rw [ws2, ws1] at vx9; simp at vx9
  obtain ⟨c9, hc9, vc9⟩ := rc_idxK rc 9#usize 9 rfl (by decide)
  obtain ⟨y9, hy9, vy9⟩ := sbox_umod_ok x9 c9 (by rw [vx9]; exact hB 9 (by decide))
  rw [vx9, vc9] at vy9
  obtain ⟨x10, hx10, vx10⟩ := idxK s2 10#usize 10 rfl (by decide)
  rw [ws2, ws1] at vx10; simp at vx10
  obtain ⟨c10, hc10, vc10⟩ := rc_idxK rc 10#usize 10 rfl (by decide)
  obtain ⟨y10, hy10, vy10⟩ := sbox_umod_ok x10 c10 (by rw [vx10]; exact hB 10 (by decide))
  rw [vx10, vc10] at vy10
  obtain ⟨x11, hx11, vx11⟩ := idxK s2 11#usize 11 rfl (by decide)
  rw [ws2, ws1] at vx11; simp at vx11
  obtain ⟨c11, hc11, vc11⟩ := rc_idxK rc 11#usize 11 rfl (by decide)
  obtain ⟨y11, hy11, vy11⟩ := sbox_umod_ok x11 c11 (by rw [vx11]; exact hB 11 (by decide))
  rw [vx11, vc11] at vy11
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 y8 y9 y10 y11 rfl (by decide) (by rw [vy8]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy9]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy10]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy11]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x12, hx12, vx12⟩ := idxK s3 12#usize 12 rfl (by decide)
  rw [ws3, ws2, ws1] at vx12; simp at vx12
  obtain ⟨c12, hc12, vc12⟩ := rc_idxK rc 12#usize 12 rfl (by decide)
  obtain ⟨y12, hy12, vy12⟩ := sbox_umod_ok x12 c12 (by rw [vx12]; exact hB 12 (by decide))
  rw [vx12, vc12] at vy12
  obtain ⟨x13, hx13, vx13⟩ := idxK s3 13#usize 13 rfl (by decide)
  rw [ws3, ws2, ws1] at vx13; simp at vx13
  obtain ⟨c13, hc13, vc13⟩ := rc_idxK rc 13#usize 13 rfl (by decide)
  obtain ⟨y13, hy13, vy13⟩ := sbox_umod_ok x13 c13 (by rw [vx13]; exact hB 13 (by decide))
  rw [vx13, vc13] at vy13
  obtain ⟨x14, hx14, vx14⟩ := idxK s3 14#usize 14 rfl (by decide)
  rw [ws3, ws2, ws1] at vx14; simp at vx14
  obtain ⟨c14, hc14, vc14⟩ := rc_idxK rc 14#usize 14 rfl (by decide)
  obtain ⟨y14, hy14, vy14⟩ := sbox_umod_ok x14 c14 (by rw [vx14]; exact hB 14 (by decide))
  rw [vx14, vc14] at vy14
  obtain ⟨x15, hx15, vx15⟩ := idxK s3 15#usize 15 rfl (by decide)
  rw [ws3, ws2, ws1] at vx15; simp at vx15
  obtain ⟨c15, hc15, vc15⟩ := rc_idxK rc 15#usize 15 rfl (by decide)
  obtain ⟨y15, hy15, vy15⟩ := sbox_umod_ok x15 c15 (by rw [vx15]; exact hB 15 (by decide))
  rw [vx15, vc15] at vy15
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 y12 y13 y14 y15 rfl (by decide) (by rw [vy12]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy13]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy14]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy15]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x16, hx16, vx16⟩ := idxK s4 16#usize 16 rfl (by decide)
  rw [ws4, ws3, ws2, ws1] at vx16; simp at vx16
  obtain ⟨c16, hc16, vc16⟩ := rc_idxK rc 16#usize 16 rfl (by decide)
  obtain ⟨y16, hy16, vy16⟩ := sbox_umod_ok x16 c16 (by rw [vx16]; exact hB 16 (by decide))
  rw [vx16, vc16] at vy16
  obtain ⟨x17, hx17, vx17⟩ := idxK s4 17#usize 17 rfl (by decide)
  rw [ws4, ws3, ws2, ws1] at vx17; simp at vx17
  obtain ⟨c17, hc17, vc17⟩ := rc_idxK rc 17#usize 17 rfl (by decide)
  obtain ⟨y17, hy17, vy17⟩ := sbox_umod_ok x17 c17 (by rw [vx17]; exact hB 17 (by decide))
  rw [vx17, vc17] at vy17
  obtain ⟨x18, hx18, vx18⟩ := idxK s4 18#usize 18 rfl (by decide)
  rw [ws4, ws3, ws2, ws1] at vx18; simp at vx18
  obtain ⟨c18, hc18, vc18⟩ := rc_idxK rc 18#usize 18 rfl (by decide)
  obtain ⟨y18, hy18, vy18⟩ := sbox_umod_ok x18 c18 (by rw [vx18]; exact hB 18 (by decide))
  rw [vx18, vc18] at vy18
  obtain ⟨x19, hx19, vx19⟩ := idxK s4 19#usize 19 rfl (by decide)
  rw [ws4, ws3, ws2, ws1] at vx19; simp at vx19
  obtain ⟨c19, hc19, vc19⟩ := rc_idxK rc 19#usize 19 rfl (by decide)
  obtain ⟨y19, hy19, vy19⟩ := sbox_umod_ok x19 c19 (by rw [vx19]; exact hB 19 (by decide))
  rw [vx19, vc19] at vy19
  obtain ⟨s5, hs5, ws5⟩ := block4_inline_okK s4 16#usize 16 y16 y17 y18 y19 rfl (by decide) (by rw [vy16]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy17]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy18]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy19]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x20, hx20, vx20⟩ := idxK s5 20#usize 20 rfl (by decide)
  rw [ws5, ws4, ws3, ws2, ws1] at vx20; simp at vx20
  obtain ⟨c20, hc20, vc20⟩ := rc_idxK rc 20#usize 20 rfl (by decide)
  obtain ⟨y20, hy20, vy20⟩ := sbox_umod_ok x20 c20 (by rw [vx20]; exact hB 20 (by decide))
  rw [vx20, vc20] at vy20
  obtain ⟨x21, hx21, vx21⟩ := idxK s5 21#usize 21 rfl (by decide)
  rw [ws5, ws4, ws3, ws2, ws1] at vx21; simp at vx21
  obtain ⟨c21, hc21, vc21⟩ := rc_idxK rc 21#usize 21 rfl (by decide)
  obtain ⟨y21, hy21, vy21⟩ := sbox_umod_ok x21 c21 (by rw [vx21]; exact hB 21 (by decide))
  rw [vx21, vc21] at vy21
  obtain ⟨x22, hx22, vx22⟩ := idxK s5 22#usize 22 rfl (by decide)
  rw [ws5, ws4, ws3, ws2, ws1] at vx22; simp at vx22
  obtain ⟨c22, hc22, vc22⟩ := rc_idxK rc 22#usize 22 rfl (by decide)
  obtain ⟨y22, hy22, vy22⟩ := sbox_umod_ok x22 c22 (by rw [vx22]; exact hB 22 (by decide))
  rw [vx22, vc22] at vy22
  obtain ⟨x23, hx23, vx23⟩ := idxK s5 23#usize 23 rfl (by decide)
  rw [ws5, ws4, ws3, ws2, ws1] at vx23; simp at vx23
  obtain ⟨c23, hc23, vc23⟩ := rc_idxK rc 23#usize 23 rfl (by decide)
  obtain ⟨y23, hy23, vy23⟩ := sbox_umod_ok x23 c23 (by rw [vx23]; exact hB 23 (by decide))
  rw [vx23, vc23] at vy23
  obtain ⟨s6, hs6, ws6⟩ := block4_inline_okK s5 20#usize 20 y20 y21 y22 y23 rfl (by decide) (by rw [vy20]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy21]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy22]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy23]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  simp only [hx0, hc0, hy0, hx1, hc1, hy1, hx2, hc2, hy2, hx3, hc3, hy3, hx4, hc4, hy4, hx5, hc5, hy5, hx6, hc6, hy6, hx7, hc7, hy7, hx8, hc8, hy8, hx9, hc9, hy9, hx10, hc10, hy10, hx11, hc11, hy11, hx12, hc12, hy12, hx13, hc13, hy13, hx14, hc14, hy14, hx15, hc15, hy15, hx16, hc16, hy16, hx17, hc17, hy17, hx18, hc18, hy18, hx19, hc19, hy19, hx20, hc20, hy20, hx21, hc21, hy21, hx22, hc22, hy22, hx23, hc23, hy23, hs1, hs2, hs3, hs4, hs5, hs6, solmath_fields.baby_bear.BabyBear.get, bind_ok]
  refine ⟨s6, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [vy0, vy1, vy2, vy3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [vy4, vy5, vy6, vy7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [vy8, vy9, vy10, vy11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h3 : k < 16
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4]; simp only [vy12, vy13, vy14, vy15]
    have hdiv : 4 * (k / 4) = 12 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  by_cases h4 : k < 20
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5]; simp only [vy16, vy17, vy18, vy19]
    have hdiv : 4 * (k / 4) = 16 := by omega
    unfold blockN; simp only [hdiv]; interval_cases k <;> simp
  rw [ws6]; simp only [vy20, vy21, vy22, vy23]
  have hdiv : 4 * (k / 4) = 20 := by omega
  unfold blockN; simp only [hdiv]; interval_cases k <;> simp

theorem sum_ico_expand (f : ℕ → ℕ) : ∑ k ∈ Finset.Ico 1 24, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  rw [Finset.sum_Ico_succ_top (by decide : 1 ≤ 23), Finset.sum_Ico_succ_top (by decide : 1 ≤ 22), Finset.sum_Ico_succ_top (by decide : 1 ≤ 21), Finset.sum_Ico_succ_top (by decide : 1 ≤ 20), Finset.sum_Ico_succ_top (by decide : 1 ≤ 19), Finset.sum_Ico_succ_top (by decide : 1 ≤ 18), Finset.sum_Ico_succ_top (by decide : 1 ≤ 17), Finset.sum_Ico_succ_top (by decide : 1 ≤ 16), Finset.sum_Ico_succ_top (by decide : 1 ≤ 15), Finset.sum_Ico_succ_top (by decide : 1 ≤ 14), Finset.sum_Ico_succ_top (by decide : 1 ≤ 13), Finset.sum_Ico_succ_top (by decide : 1 ≤ 12), Finset.sum_Ico_succ_top (by decide : 1 ≤ 11), Finset.sum_Ico_succ_top (by decide : 1 ≤ 10), Finset.sum_Ico_succ_top (by decide : 1 ≤ 9), Finset.sum_Ico_succ_top (by decide : 1 ≤ 8), Finset.sum_Ico_succ_top (by decide : 1 ≤ 7), Finset.sum_Ico_succ_top (by decide : 1 ≤ 6), Finset.sum_Ico_succ_top (by decide : 1 ≤ 5), Finset.sum_Ico_succ_top (by decide : 1 ≤ 4), Finset.sum_Ico_succ_top (by decide : 1 ≤ 3), Finset.sum_Ico_succ_top (by decide : 1 ≤ 2), Finset.sum_Ico_succ_top (by decide : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty, Nat.zero_add]

theorem col_to_partial_1_ok (s : Lanes) (hB : ∀ m < 6, lane s (1 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.baby_bear.w24.col_to_partial_1 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 1 % p + columnsN (lane s) 5 % p + columnsN (lane s) 9 % p + columnsN (lane s) 13 % p + columnsN (lane s) 17 % p + columnsN (lane s) 21 % p ∧
      ∀ j < 24, lane s' j = if j % 4 = 1 then columnsN (lane s) j % p else lane s j := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.col_to_partial_1
  obtain ⟨x0, hx0, vx0⟩ := idxK s 1#usize 1 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 5#usize 5 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 9#usize 9 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 13#usize 13 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  obtain ⟨x4, hx4, vx4⟩ := idxK s 17#usize 17 rfl (by decide)
  have B4 : x4.val < 2 ^ 40 := by rw [vx4]; exact hB 4 (by decide)
  obtain ⟨x5, hx5, vx5⟩ := idxK s 21#usize 21 rfl (by decide)
  have B5 : x5.val < 2 ^ 40 := by rw [vx5]; exact hB 5 (by decide)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, solmath_fields.baby_bear.BabyBear.reduce, baby_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
  have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
  have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 1 % p := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv0 : v0.val < p := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 5 % p := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv1 : v1.val < p := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 9 % p := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv2 : v2.val < p := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 13 % p := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv3 : v3.val < p := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  have ha_x4 : (core.num.U64.wrapping_add x4 sum).val = x4.val + sum.val := add64 (by omega)
  set v4 : U64 := umod (core.num.U64.wrapping_add x4 sum) pU
  have hv4 : v4.val = columnsN (lane s) 17 % p := by
    simp only [v4, umodP_val, ha_x4]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv4 : v4.val < p := by rw [hv4]; exact Nat.mod_lt _ (by decide)
  have ha_x5 : (core.num.U64.wrapping_add x5 sum).val = x5.val + sum.val := add64 (by omega)
  set v5 : U64 := umod (core.num.U64.wrapping_add x5 sum) pU
  have hv5 : v5.val = columnsN (lane s) 21 % p := by
    simp only [v5, umodP_val, ha_x5]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv5 : v5.val < p := by rw [hv5]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 1#usize 1 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 5#usize 5 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 9#usize 9 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 13#usize 13 v3 rfl (by decide)
  obtain ⟨u5, hu5, wu5⟩ := updK u4 17#usize 17 v4 rfl (by decide)
  obtain ⟨u6, hu6, wu6⟩ := updK u5 21#usize 21 v5 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, hu5, hu6, bind_ok]
  refine ⟨_, u6, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    have r4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4).val = v0.val + v1.val + v2.val + v3.val + v4.val := by rw [add64 (by rw [r3]; omega), r3]
    have r5 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5).val = v0.val + v1.val + v2.val + v3.val + v4.val + v5.val := by rw [add64 (by rw [r4]; omega), r4]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5)).val = _
    rw [r5, hv0, hv1, hv2, hv3, hv4, hv5]
  · intro j hj
    rw [wu6, wu5, wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 1
    · rw [ite_eq_left hmod]
      have hj' : j = 1 ∨ j = 5 ∨ j = 9 ∨ j = 13 ∨ j = 17 ∨ j = 21 := by omega
      rcases hj' with h | h | h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3, hv4, hv5]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem col_to_partial_2_ok (s : Lanes) (hB : ∀ m < 6, lane s (2 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.baby_bear.w24.col_to_partial_2 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 2 % p + columnsN (lane s) 6 % p + columnsN (lane s) 10 % p + columnsN (lane s) 14 % p + columnsN (lane s) 18 % p + columnsN (lane s) 22 % p ∧
      ∀ j < 24, lane s' j = if j % 4 = 2 then columnsN (lane s) j % p else lane s j := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.col_to_partial_2
  obtain ⟨x0, hx0, vx0⟩ := idxK s 2#usize 2 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 6#usize 6 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 10#usize 10 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 14#usize 14 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  obtain ⟨x4, hx4, vx4⟩ := idxK s 18#usize 18 rfl (by decide)
  have B4 : x4.val < 2 ^ 40 := by rw [vx4]; exact hB 4 (by decide)
  obtain ⟨x5, hx5, vx5⟩ := idxK s 22#usize 22 rfl (by decide)
  have B5 : x5.val < 2 ^ 40 := by rw [vx5]; exact hB 5 (by decide)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, solmath_fields.baby_bear.BabyBear.reduce, baby_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
  have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
  have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 2 % p := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv0 : v0.val < p := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 6 % p := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv1 : v1.val < p := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 10 % p := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv2 : v2.val < p := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 14 % p := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv3 : v3.val < p := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  have ha_x4 : (core.num.U64.wrapping_add x4 sum).val = x4.val + sum.val := add64 (by omega)
  set v4 : U64 := umod (core.num.U64.wrapping_add x4 sum) pU
  have hv4 : v4.val = columnsN (lane s) 18 % p := by
    simp only [v4, umodP_val, ha_x4]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv4 : v4.val < p := by rw [hv4]; exact Nat.mod_lt _ (by decide)
  have ha_x5 : (core.num.U64.wrapping_add x5 sum).val = x5.val + sum.val := add64 (by omega)
  set v5 : U64 := umod (core.num.U64.wrapping_add x5 sum) pU
  have hv5 : v5.val = columnsN (lane s) 22 % p := by
    simp only [v5, umodP_val, ha_x5]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv5 : v5.val < p := by rw [hv5]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 2#usize 2 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 6#usize 6 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 10#usize 10 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 14#usize 14 v3 rfl (by decide)
  obtain ⟨u5, hu5, wu5⟩ := updK u4 18#usize 18 v4 rfl (by decide)
  obtain ⟨u6, hu6, wu6⟩ := updK u5 22#usize 22 v5 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, hu5, hu6, bind_ok]
  refine ⟨_, u6, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    have r4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4).val = v0.val + v1.val + v2.val + v3.val + v4.val := by rw [add64 (by rw [r3]; omega), r3]
    have r5 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5).val = v0.val + v1.val + v2.val + v3.val + v4.val + v5.val := by rw [add64 (by rw [r4]; omega), r4]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5)).val = _
    rw [r5, hv0, hv1, hv2, hv3, hv4, hv5]
  · intro j hj
    rw [wu6, wu5, wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 2
    · rw [ite_eq_left hmod]
      have hj' : j = 2 ∨ j = 6 ∨ j = 10 ∨ j = 14 ∨ j = 18 ∨ j = 22 := by omega
      rcases hj' with h | h | h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3, hv4, hv5]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem col_to_partial_3_ok (s : Lanes) (hB : ∀ m < 6, lane s (3 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.baby_bear.w24.col_to_partial_3 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 3 % p + columnsN (lane s) 7 % p + columnsN (lane s) 11 % p + columnsN (lane s) 15 % p + columnsN (lane s) 19 % p + columnsN (lane s) 23 % p ∧
      ∀ j < 24, lane s' j = if j % 4 = 3 then columnsN (lane s) j % p else lane s j := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.col_to_partial_3
  obtain ⟨x0, hx0, vx0⟩ := idxK s 3#usize 3 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 7#usize 7 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 11#usize 11 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 15#usize 15 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  obtain ⟨x4, hx4, vx4⟩ := idxK s 19#usize 19 rfl (by decide)
  have B4 : x4.val < 2 ^ 40 := by rw [vx4]; exact hB 4 (by decide)
  obtain ⟨x5, hx5, vx5⟩ := idxK s 23#usize 23 rfl (by decide)
  have B5 : x5.val < 2 ^ 40 := by rw [vx5]; exact hB 5 (by decide)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, solmath_fields.baby_bear.BabyBear.reduce, baby_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
  have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
  have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 3 % p := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv0 : v0.val < p := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 7 % p := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv1 : v1.val < p := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 11 % p := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv2 : v2.val < p := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 15 % p := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv3 : v3.val < p := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  have ha_x4 : (core.num.U64.wrapping_add x4 sum).val = x4.val + sum.val := add64 (by omega)
  set v4 : U64 := umod (core.num.U64.wrapping_add x4 sum) pU
  have hv4 : v4.val = columnsN (lane s) 19 % p := by
    simp only [v4, umodP_val, ha_x4]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv4 : v4.val < p := by rw [hv4]; exact Nat.mod_lt _ (by decide)
  have ha_x5 : (core.num.U64.wrapping_add x5 sum).val = x5.val + sum.val := add64 (by omega)
  set v5 : U64 := umod (core.num.U64.wrapping_add x5 sum) pU
  have hv5 : v5.val = columnsN (lane s) 23 % p := by
    simp only [v5, umodP_val, ha_x5]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv5 : v5.val < p := by rw [hv5]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 3#usize 3 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 7#usize 7 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 11#usize 11 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 15#usize 15 v3 rfl (by decide)
  obtain ⟨u5, hu5, wu5⟩ := updK u4 19#usize 19 v4 rfl (by decide)
  obtain ⟨u6, hu6, wu6⟩ := updK u5 23#usize 23 v5 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, hu5, hu6, bind_ok]
  refine ⟨_, u6, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    have r4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4).val = v0.val + v1.val + v2.val + v3.val + v4.val := by rw [add64 (by rw [r3]; omega), r3]
    have r5 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5).val = v0.val + v1.val + v2.val + v3.val + v4.val + v5.val := by rw [add64 (by rw [r4]; omega), r4]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5)).val = _
    rw [r5, hv0, hv1, hv2, hv3, hv4, hv5]
  · intro j hj
    rw [wu6, wu5, wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 3
    · rw [ite_eq_left hmod]
      have hj' : j = 3 ∨ j = 7 ∨ j = 11 ∨ j = 15 ∨ j = 19 ∨ j = 23 := by omega
      rcases hj' with h | h | h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3, hv4, hv5]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem cols_to_partial_ok (s : Lanes) (hB : ∀ k < 24, lane s k < 7 * p) :
    ∃ s0 rest s', poseidon2.baby_bear.w24.cols_to_partial s = .ok ((s0, rest), s') ∧
      s0.val = columnsN (lane s) 0 ∧
      (∀ k, 1 ≤ k → k < 24 → lane s' k = columnsN (lane s) k % p) ∧
      rest.val = ∑ k ∈ Finset.Ico 1 24, lane s' k := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.cols_to_partial
  obtain ⟨x0, hx0, vx0⟩ := idxK s 0#usize 0 rfl (by decide)
  have B0 : x0.val < 7 * p := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 4#usize 4 rfl (by decide)
  have B1 : x1.val < 7 * p := by rw [vx1]; exact hB 4 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 8#usize 8 rfl (by decide)
  have B2 : x2.val < 7 * p := by rw [vx2]; exact hB 8 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 12#usize 12 rfl (by decide)
  have B3 : x3.val < 7 * p := by rw [vx3]; exact hB 12 (by decide)
  obtain ⟨x4, hx4, vx4⟩ := idxK s 16#usize 16 rfl (by decide)
  have B4 : x4.val < 7 * p := by rw [vx4]; exact hB 16 (by decide)
  obtain ⟨x5, hx5, vx5⟩ := idxK s 20#usize 20 rfl (by decide)
  have B5 : x5.val < 7 * p := by rw [vx5]; exact hB 20 (by decide)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, solmath_fields.baby_bear.BabyBear.reduce, baby_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
  have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
  have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q4 x5 = sum0 at t5 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum0).val = x0.val + sum0.val := add64 (by omega)
  set s0 : U64 := core.num.U64.wrapping_add x0 sum0
  have hs0 : s0.val = columnsN (lane s) 0 := by
    simp only [s0, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; omega
  have ha_x1 : (core.num.U64.wrapping_add x1 sum0).val = x1.val + sum0.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum0) pU
  have hv1 : v1.val = columnsN (lane s) 4 % p := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv1 : v1.val < p := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum0).val = x2.val + sum0.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum0) pU
  have hv2 : v2.val = columnsN (lane s) 8 % p := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv2 : v2.val < p := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum0).val = x3.val + sum0.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum0) pU
  have hv3 : v3.val = columnsN (lane s) 12 % p := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv3 : v3.val < p := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  have ha_x4 : (core.num.U64.wrapping_add x4 sum0).val = x4.val + sum0.val := add64 (by omega)
  set v4 : U64 := umod (core.num.U64.wrapping_add x4 sum0) pU
  have hv4 : v4.val = columnsN (lane s) 16 % p := by
    simp only [v4, umodP_val, ha_x4]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv4 : v4.val < p := by rw [hv4]; exact Nat.mod_lt _ (by decide)
  have ha_x5 : (core.num.U64.wrapping_add x5 sum0).val = x5.val + sum0.val := add64 (by omega)
  set v5 : U64 := umod (core.num.U64.wrapping_add x5 sum0) pU
  have hv5 : v5.val = columnsN (lane s) 20 % p := by
    simp only [v5, umodP_val, ha_x5]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv5 : v5.val < p := by rw [hv5]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 4#usize 4 v1 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 8#usize 8 v2 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 12#usize 12 v3 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 16#usize 16 v4 rfl (by decide)
  obtain ⟨u5, hu5, wu5⟩ := updK u4 20#usize 20 v5 rfl (by decide)
  set rest0 : U64 := (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3) v4) v5)
  have hrest0 : rest0.val = v1.val + v2.val + v3.val + v4.val + v5.val := by
    simp only [rest0]
    have rr2 : (core.num.U64.wrapping_add v1 v2).val = v1.val + v2.val := add64 (by omega)
    have rr3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3).val = v1.val + v2.val + v3.val := by rw [add64 (by rw [rr2]; omega), rr2]
    have rr4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3) v4).val = v1.val + v2.val + v3.val + v4.val := by rw [add64 (by rw [rr3]; omega), rr3]
    have rr5 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3) v4) v5).val = v1.val + v2.val + v3.val + v4.val + v5.val := by rw [add64 (by rw [rr4]; omega), rr4]
    exact rr5
  have hB_u : ∀ c : ℕ, 1 ≤ c → c < 4 → ∀ m < 6, lane u5 (c + 4 * m) = lane s (c + 4 * m) := by
    intro c hc1 hc4 m hm; rw [wu5, wu4, wu3, wu2, wu1]; split_ifs <;> first | rfl | omega
  have hcol_eq : ∀ (u : Lanes) (c : ℕ), c < 4 → (∀ j < 24, j % 4 = c → lane u j = lane s j) →
      ∀ j < 24, j % 4 = c → columnsN (lane u) j = columnsN (lane s) j := by
    intro u c hc hu j hj hm; unfold columnsN; rw [hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega)]
  obtain ⟨r1, s4, hc1, vr1, ws4⟩ := col_to_partial_1_ok u5 (fun m hm => by rw [hB_u 1 (by decide) (by decide) m hm]; have := hB (1 + 4 * m) (by omega); omega)
  obtain ⟨r2, s5, hc2, vr2, ws5⟩ := col_to_partial_2_ok s4 (fun m hm => by rw [ws4 _ (by omega), ite_eq_right (by omega), hB_u 2 (by decide) (by decide) m hm]; have := hB (2 + 4 * m) (by omega); omega)
  obtain ⟨r3, s6, hc3, vr3, ws6⟩ := col_to_partial_3_ok s5 (fun m hm => by rw [ws5 _ (by omega), ite_eq_right (by omega), ws4 _ (by omega), ite_eq_right (by omega), hB_u 3 (by decide) (by decide) m hm]; have := hB (3 + 4 * m) (by omega); omega)
  have hce1 : ∀ j < 24, j % 4 = 1 → columnsN (lane u5) j = columnsN (lane s) j := hcol_eq u5 1 (by decide) (fun j hj hm => by rw [wu5, wu4, wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  have hce2 : ∀ j < 24, j % 4 = 2 → columnsN (lane s4) j = columnsN (lane s) j := hcol_eq s4 2 (by decide) (fun j hj hm => by rw [ws4 j hj, ite_eq_right (by omega), wu5, wu4, wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  have hce3 : ∀ j < 24, j % 4 = 3 → columnsN (lane s5) j = columnsN (lane s) j := hcol_eq s5 3 (by decide) (fun j hj hm => by rw [ws5 j hj, ite_eq_right (by omega), ws4 j hj, ite_eq_right (by omega), wu5, wu4, wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  rw [hce1 1 (by decide) (by decide), hce1 5 (by decide) (by decide), hce1 9 (by decide) (by decide), hce1 13 (by decide) (by decide), hce1 17 (by decide) (by decide), hce1 21 (by decide) (by decide)] at vr1
  rw [hce2 2 (by decide) (by decide), hce2 6 (by decide) (by decide), hce2 10 (by decide) (by decide), hce2 14 (by decide) (by decide), hce2 18 (by decide) (by decide), hce2 22 (by decide) (by decide)] at vr2
  rw [hce3 3 (by decide) (by decide), hce3 7 (by decide) (by decide), hce3 11 (by decide) (by decide), hce3 15 (by decide) (by decide), hce3 19 (by decide) (by decide), hce3 23 (by decide) (by decide)] at vr3
  have hlanes : ∀ k, 1 ≤ k → k < 24 → lane s6 k = columnsN (lane s) k % p := by
    intro k hk1 hkW; rw [ws6 k hkW]
    by_cases m3 : k % 4 = 3
    · rw [ite_eq_left m3, hce3 k hkW m3]
    · rw [ite_eq_right m3, ws5 k hkW]; by_cases m2 : k % 4 = 2
      · rw [ite_eq_left m2, hce2 k hkW m2]
      · rw [ite_eq_right m2, ws4 k hkW]; by_cases m1 : k % 4 = 1
        · rw [ite_eq_left m1, hce1 k hkW m1]
        · rw [ite_eq_right m1, wu5, wu4, wu3, wu2, wu1]
          have hk0 : k = 4 ∨ k = 8 ∨ k = 12 ∨ k = 16 ∨ k = 20 := by omega
          rcases hk0 with h | h | h | h | h <;> subst h <;> simp [hv1, hv2, hv3, hv4, hv5]
  simp only [hu1, hu2, hu3, hu4, hu5, bind_ok]; rw [hc1, bind_ok_pair, hc2, bind_ok_pair, hc3, bind_ok_pair]
  refine ⟨s0, _, s6, rfl, hs0, hlanes, ?_⟩
  have Br1 : r1.val < 6 * p := by rw [vr1]; have := Nat.mod_lt (columnsN (lane s) 1) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 5) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 9) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 13) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 17) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 21) (by decide : 0 < p); omega
  have Br2 : r2.val < 6 * p := by rw [vr2]; have := Nat.mod_lt (columnsN (lane s) 2) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 6) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 10) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 14) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 18) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 22) (by decide : 0 < p); omega
  have Br3 : r3.val < 6 * p := by rw [vr3]; have := Nat.mod_lt (columnsN (lane s) 3) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 7) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 11) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 15) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 19) (by decide : 0 < p); have := Nat.mod_lt (columnsN (lane s) 23) (by decide : 0 < p); omega
  have ha1 : (core.num.U64.wrapping_add rest0 r1).val = rest0.val + r1.val := add64 (by omega)
  have ha2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2).val = rest0.val + r1.val + r2.val := by rw [add64 (by rw [ha1]; omega), ha1]
  have ha3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2) r3).val = rest0.val + r1.val + r2.val + r3.val := by rw [add64 (by rw [ha2]; omega), ha2]
  change (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2) r3).val = _
  rw [ha3, hrest0, hv1, hv2, hv3, hv4, hv5, vr1, vr2, vr3]
  rw [sum_ico_expand (lane s6)]
  simp only [hlanes 1 (by decide) (by decide), hlanes 2 (by decide) (by decide), hlanes 3 (by decide) (by decide), hlanes 4 (by decide) (by decide), hlanes 5 (by decide) (by decide), hlanes 6 (by decide) (by decide), hlanes 7 (by decide) (by decide), hlanes 8 (by decide) (by decide), hlanes 9 (by decide) (by decide), hlanes 10 (by decide) (by decide), hlanes 11 (by decide) (by decide), hlanes 12 (by decide) (by decide), hlanes 13 (by decide) (by decide), hlanes 14 (by decide) (by decide), hlanes 15 (by decide) (by decide), hlanes 16 (by decide) (by decide), hlanes 17 (by decide) (by decide), hlanes 18 (by decide) (by decide), hlanes 19 (by decide) (by decide), hlanes 20 (by decide) (by decide), hlanes 21 (by decide) (by decide), hlanes 22 (by decide) (by decide), hlanes 23 (by decide) (by decide)]
  omega

theorem partial_lane_ok (s : Lanes) (i : Usize) (sum rest : U64)
    (hi : i.val < 24) (hs : lane s i.val < p) (hsum : sum.val < 24 * p) (hrest : rest.val < 24 * p) :
    ∃ rest' s', poseidon2.baby_bear.w24.partial_lane s i sum rest = .ok (rest', s') ∧
      rest'.val = rest.val + (sum.val + lane s i.val * dg i.val) % p ∧
      ∀ k, lane s' k = if k = i.val then (sum.val + lane s i.val * dg i.val) % p else lane s k := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.partial_lane
  obtain ⟨x, hx, vx⟩ := idx s i hi
  have hd := index_ok poseidon2.baby_bear.w24.DIAG i hi
  have vd : (poseidon2.baby_bear.w24.DIAG.val[i.val]'(by have := poseidon2.baby_bear.w24.DIAG.property; have h2 : (24#usize).val = 24 := rfl; omega)).val = dg i.val := by
    unfold dg; rw [List.getD_eq_getElem]
  simp only [hx, hd, p64_ok, remP, lift, bind_ok]
  generalize (poseidon2.baby_bear.w24.DIAG.val[i.val]'_) = d at vd ⊢
  have Bx : x.val < 2 ^ 31 := by rw [vx]; exact lt_trans hs (by decide)
  have Bd : d.val < 2 ^ 32 := u32_lt d
  have Bp : x.val * d.val < 2 ^ 63 := lt_of_lt_of_le (Nat.mul_lt_mul'' Bx Bd) (by decide)
  have hmul : (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)).val = lane s i.val * dg i.val := by
    rw [mul64 (by rw [cast64]; omega), cast64, vx, vd]
  rw [vx, vd] at Bp
  set v : U64 := umod (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d))) pU
  have hv : v.val = (sum.val + lane s i.val * dg i.val) % p := by
    simp only [v, umodP_val]; rw [add64 (by rw [hmul]; omega), hmul]
  have Bv : v.val < p := by rw [hv]; exact Nat.mod_lt _ (by decide)
  obtain ⟨s', hupd, ws'⟩ := upd s i v hi
  simp only [hupd, bind_ok]
  refine ⟨core.num.U64.wrapping_add rest v, s', rfl, ?_, fun k => ?_⟩
  · rw [add64 (by omega), hv]
  · rw [ws', hv]

theorem partial_lane_okK (s : Lanes) (i : Usize) (k : ℕ) (sum rest : U64)
    (hk : i.val = k) (hi : k < 24) (hs : lane s k < p) (hsum : sum.val < 24 * p) (hrest : rest.val < 24 * p) :
    ∃ rest' s', poseidon2.baby_bear.w24.partial_lane s i sum rest = .ok (rest', s') ∧
      rest'.val = rest.val + (sum.val + lane s k * dg k) % p ∧
      ∀ j, lane s' j = if j = k then (sum.val + lane s k * dg k) % p else lane s j := by
  obtain ⟨r', s', hok, vr', ws'⟩ := partial_lane_ok s i sum rest (by omega) (by rw [hk]; exact hs) hsum hrest
  exact ⟨r', s', hok, by rw [vr', hk], fun j => by rw [ws' j, hk]⟩

theorem partial_lanes_lo_ok (s : Lanes) (sum : U64)
    (hB : ∀ k, 1 ≤ k → k < 9 → lane s k < p) (hsum : sum.val < 24 * p) :
    ∃ acc s', poseidon2.baby_bear.w24.partial_lanes_lo s sum = .ok (acc, s') ∧
      acc.val = (sum.val + lane s 1 * dg 1) % p + (sum.val + lane s 2 * dg 2) % p + (sum.val + lane s 3 * dg 3) % p + (sum.val + lane s 4 * dg 4) % p + (sum.val + lane s 5 * dg 5) % p + (sum.val + lane s 6 * dg 6) % p + (sum.val + lane s 7 * dg 7) % p + (sum.val + lane s 8 * dg 8) % p ∧
      ∀ k, lane s' k = if 1 ≤ k ∧ k < 9 then (sum.val + lane s k * dg k) % p else lane s k := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.partial_lanes_lo
  obtain ⟨r1, s1, hp1, vr1, ws1⟩ := partial_lane_okK s 1#usize 1 sum 0#u64 rfl (by decide) (hB 1 (by decide) (by decide)) hsum (by change (0 : ℕ) < 24 * p; omega)
  obtain ⟨r2, s2, hp2, vr2, ws2⟩ := partial_lane_okK s1 2#usize 2 sum r1 rfl (by decide) (by rw [ws1]; simp; exact hB 2 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); omega)
  have eq2 : lane s1 2 = lane s 2 := by rw [ws1]; simp
  rw [eq2] at vr2 ws2
  obtain ⟨r3, s3, hp3, vr3, ws3⟩ := partial_lane_okK s2 3#usize 3 sum r2 rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 3 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); omega)
  have eq3 : lane s2 3 = lane s 3 := by rw [ws2, ws1]; simp
  rw [eq3] at vr3 ws3
  obtain ⟨r4, s4, hp4, vr4, ws4⟩ := partial_lane_okK s3 4#usize 4 sum r3 rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 4 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); omega)
  have eq4 : lane s3 4 = lane s 4 := by rw [ws3, ws2, ws1]; simp
  rw [eq4] at vr4 ws4
  obtain ⟨r5, s5, hp5, vr5, ws5⟩ := partial_lane_okK s4 5#usize 5 sum r4 rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 5 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); omega)
  have eq5 : lane s4 5 = lane s 5 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq5] at vr5 ws5
  obtain ⟨r6, s6, hp6, vr6, ws6⟩ := partial_lane_okK s5 6#usize 6 sum r5 rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 6 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); omega)
  have eq6 : lane s5 6 = lane s 6 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq6] at vr6 ws6
  obtain ⟨r7, s7, hp7, vr7, ws7⟩ := partial_lane_okK s6 7#usize 7 sum r6 rfl (by decide) (by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 7 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); omega)
  have eq7 : lane s6 7 = lane s 7 := by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq7] at vr7 ws7
  obtain ⟨r8, s8, hp8, vr8, ws8⟩ := partial_lane_okK s7 8#usize 8 sum r7 rfl (by decide) (by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 8 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < p); omega)
  have eq8 : lane s7 8 = lane s 8 := by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq8] at vr8 ws8
  rw [hp1, bind_ok_pair, hp2, bind_ok_pair, hp3, bind_ok_pair, hp4, bind_ok_pair, hp5, bind_ok_pair, hp6, bind_ok_pair, hp7, bind_ok_pair, hp8]
  refine ⟨r8, s8, rfl, ?_, ?_⟩
  · have h0 : (0#u64).val = 0 := rfl; rw [vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; omega
  · intro k
    by_cases h : 1 ≤ k ∧ k < 9
    · rw [ite_eq_left h]; rcases h with ⟨h1, h2⟩; interval_cases k <;> (rw [ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp)
    · rw [ite_eq_right h, ws8, ite_eq_right (by omega), ws7, ite_eq_right (by omega), ws6, ite_eq_right (by omega), ws5, ite_eq_right (by omega), ws4, ite_eq_right (by omega), ws3, ite_eq_right (by omega), ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]

theorem partial_lanes_mid_ok (s : Lanes) (sum : U64)
    (hB : ∀ k, 9 ≤ k → k < 17 → lane s k < p) (hsum : sum.val < 24 * p) :
    ∃ acc s', poseidon2.baby_bear.w24.partial_lanes_mid s sum = .ok (acc, s') ∧
      acc.val = (sum.val + lane s 9 * dg 9) % p + (sum.val + lane s 10 * dg 10) % p + (sum.val + lane s 11 * dg 11) % p + (sum.val + lane s 12 * dg 12) % p + (sum.val + lane s 13 * dg 13) % p + (sum.val + lane s 14 * dg 14) % p + (sum.val + lane s 15 * dg 15) % p + (sum.val + lane s 16 * dg 16) % p ∧
      ∀ k, lane s' k = if 9 ≤ k ∧ k < 17 then (sum.val + lane s k * dg k) % p else lane s k := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.partial_lanes_mid
  obtain ⟨r1, s1, hp1, vr1, ws1⟩ := partial_lane_okK s 9#usize 9 sum 0#u64 rfl (by decide) (hB 9 (by decide) (by decide)) hsum (by change (0 : ℕ) < 24 * p; omega)
  obtain ⟨r2, s2, hp2, vr2, ws2⟩ := partial_lane_okK s1 10#usize 10 sum r1 rfl (by decide) (by rw [ws1]; simp; exact hB 10 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); omega)
  have eq2 : lane s1 10 = lane s 10 := by rw [ws1]; simp
  rw [eq2] at vr2 ws2
  obtain ⟨r3, s3, hp3, vr3, ws3⟩ := partial_lane_okK s2 11#usize 11 sum r2 rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 11 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); omega)
  have eq3 : lane s2 11 = lane s 11 := by rw [ws2, ws1]; simp
  rw [eq3] at vr3 ws3
  obtain ⟨r4, s4, hp4, vr4, ws4⟩ := partial_lane_okK s3 12#usize 12 sum r3 rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 12 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < p); omega)
  have eq4 : lane s3 12 = lane s 12 := by rw [ws3, ws2, ws1]; simp
  rw [eq4] at vr4 ws4
  obtain ⟨r5, s5, hp5, vr5, ws5⟩ := partial_lane_okK s4 13#usize 13 sum r4 rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 13 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < p); omega)
  have eq5 : lane s4 13 = lane s 13 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq5] at vr5 ws5
  obtain ⟨r6, s6, hp6, vr6, ws6⟩ := partial_lane_okK s5 14#usize 14 sum r5 rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 14 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < p); omega)
  have eq6 : lane s5 14 = lane s 14 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq6] at vr6 ws6
  obtain ⟨r7, s7, hp7, vr7, ws7⟩ := partial_lane_okK s6 15#usize 15 sum r6 rfl (by decide) (by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 15 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 14 * dg 14) (by decide : 0 < p); omega)
  have eq7 : lane s6 15 = lane s 15 := by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq7] at vr7 ws7
  obtain ⟨r8, s8, hp8, vr8, ws8⟩ := partial_lane_okK s7 16#usize 16 sum r7 rfl (by decide) (by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 16 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 14 * dg 14) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 15 * dg 15) (by decide : 0 < p); omega)
  have eq8 : lane s7 16 = lane s 16 := by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq8] at vr8 ws8
  rw [hp1, bind_ok_pair, hp2, bind_ok_pair, hp3, bind_ok_pair, hp4, bind_ok_pair, hp5, bind_ok_pair, hp6, bind_ok_pair, hp7, bind_ok_pair, hp8]
  refine ⟨r8, s8, rfl, ?_, ?_⟩
  · have h0 : (0#u64).val = 0 := rfl; rw [vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; omega
  · intro k
    by_cases h : 9 ≤ k ∧ k < 17
    · rw [ite_eq_left h]; rcases h with ⟨h1, h2⟩; interval_cases k <;> (rw [ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp)
    · rw [ite_eq_right h, ws8, ite_eq_right (by omega), ws7, ite_eq_right (by omega), ws6, ite_eq_right (by omega), ws5, ite_eq_right (by omega), ws4, ite_eq_right (by omega), ws3, ite_eq_right (by omega), ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]

theorem partial_lanes_hi_ok (s : Lanes) (sum : U64)
    (hB : ∀ k, 17 ≤ k → k < 24 → lane s k < p) (hsum : sum.val < 24 * p) :
    ∃ acc s', poseidon2.baby_bear.w24.partial_lanes_hi s sum = .ok (acc, s') ∧
      acc.val = (sum.val + lane s 17 * dg 17) % p + (sum.val + lane s 18 * dg 18) % p + (sum.val + lane s 19 * dg 19) % p + (sum.val + lane s 20 * dg 20) % p + (sum.val + lane s 21 * dg 21) % p + (sum.val + lane s 22 * dg 22) % p + (sum.val + lane s 23 * dg 23) % p ∧
      ∀ k, lane s' k = if 17 ≤ k ∧ k < 24 then (sum.val + lane s k * dg k) % p else lane s k := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.partial_lanes_hi
  obtain ⟨r1, s1, hp1, vr1, ws1⟩ := partial_lane_okK s 17#usize 17 sum 0#u64 rfl (by decide) (hB 17 (by decide) (by decide)) hsum (by change (0 : ℕ) < 24 * p; omega)
  obtain ⟨r2, s2, hp2, vr2, ws2⟩ := partial_lane_okK s1 18#usize 18 sum r1 rfl (by decide) (by rw [ws1]; simp; exact hB 18 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < p); omega)
  have eq2 : lane s1 18 = lane s 18 := by rw [ws1]; simp
  rw [eq2] at vr2 ws2
  obtain ⟨r3, s3, hp3, vr3, ws3⟩ := partial_lane_okK s2 19#usize 19 sum r2 rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 19 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < p); omega)
  have eq3 : lane s2 19 = lane s 19 := by rw [ws2, ws1]; simp
  rw [eq3] at vr3 ws3
  obtain ⟨r4, s4, hp4, vr4, ws4⟩ := partial_lane_okK s3 20#usize 20 sum r3 rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 20 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 19 * dg 19) (by decide : 0 < p); omega)
  have eq4 : lane s3 20 = lane s 20 := by rw [ws3, ws2, ws1]; simp
  rw [eq4] at vr4 ws4
  obtain ⟨r5, s5, hp5, vr5, ws5⟩ := partial_lane_okK s4 21#usize 21 sum r4 rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 21 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 19 * dg 19) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 20 * dg 20) (by decide : 0 < p); omega)
  have eq5 : lane s4 21 = lane s 21 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq5] at vr5 ws5
  obtain ⟨r6, s6, hp6, vr6, ws6⟩ := partial_lane_okK s5 22#usize 22 sum r5 rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 22 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 19 * dg 19) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 20 * dg 20) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 21 * dg 21) (by decide : 0 < p); omega)
  have eq6 : lane s5 22 = lane s 22 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq6] at vr6 ws6
  obtain ⟨r7, s7, hp7, vr7, ws7⟩ := partial_lane_okK s6 23#usize 23 sum r6 rfl (by decide) (by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 23 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 19 * dg 19) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 20 * dg 20) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 21 * dg 21) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 22 * dg 22) (by decide : 0 < p); omega)
  have eq7 : lane s6 23 = lane s 23 := by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq7] at vr7 ws7
  rw [hp1, bind_ok_pair, hp2, bind_ok_pair, hp3, bind_ok_pair, hp4, bind_ok_pair, hp5, bind_ok_pair, hp6, bind_ok_pair, hp7]
  refine ⟨r7, s7, rfl, ?_, ?_⟩
  · have h0 : (0#u64).val = 0 := rfl; rw [vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; omega
  · intro k
    by_cases h : 17 ≤ k ∧ k < 24
    · rw [ite_eq_left h]; rcases h with ⟨h1, h2⟩; interval_cases k <;> (rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp)
    · rw [ite_eq_right h, ws7, ite_eq_right (by omega), ws6, ite_eq_right (by omega), ws5, ite_eq_right (by omega), ws4, ite_eq_right (by omega), ws3, ite_eq_right (by omega), ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]

theorem partial_step_ok (s : Lanes) (s0 rest : U64) (rc : U32)
    (hs0 : s0.val < 2 ^ 40) (hB : ∀ k, 1 ≤ k → k < 24 → lane s k < p)
    (hrest : rest.val = ∑ k ∈ Finset.Ico 1 24, lane s k) :
    let x0 := ((s0.val + rc.val) % p) ^ 7 % p
    let S := rest.val + x0
    ∃ next_s0 next_rest s', poseidon2.baby_bear.w24.partial_step s s0 rest rc = .ok ((next_s0, next_rest), s') ∧
      next_s0.val = rest.val + p - x0 ∧
      (∀ k, 1 ≤ k → k < 24 → lane s' k = (S + lane s k * dg k) % p) ∧
      next_rest.val = ∑ k ∈ Finset.Ico 1 24, lane s' k := by
  intro x0 S
  have hp : p = 2013265921 := rfl
  have Brc : rc.val < 2 ^ 32 := u32_lt rc
  have hrest_lt : rest.val < 23 * p := by
    rw [hrest, sum_ico_expand]
    have := hB 1 (by decide) (by decide); have := hB 2 (by decide) (by decide); have := hB 3 (by decide) (by decide); have := hB 4 (by decide) (by decide); have := hB 5 (by decide) (by decide); have := hB 6 (by decide) (by decide); have := hB 7 (by decide) (by decide); have := hB 8 (by decide) (by decide); have := hB 9 (by decide) (by decide); have := hB 10 (by decide) (by decide); have := hB 11 (by decide) (by decide); have := hB 12 (by decide) (by decide); have := hB 13 (by decide) (by decide); have := hB 14 (by decide) (by decide); have := hB 15 (by decide) (by decide); have := hB 16 (by decide) (by decide); have := hB 17 (by decide) (by decide); have := hB 18 (by decide) (by decide); have := hB 19 (by decide) (by decide); have := hB 20 (by decide) (by decide); have := hB 21 (by decide) (by decide); have := hB 22 (by decide) (by decide); have := hB 23 (by decide) (by decide); omega
  unfold poseidon2.baby_bear.w24.partial_step
  simp only [p64_ok, remP, lift, bind_ok]
  obtain ⟨ux0, hx0, vx0⟩ := sbox_umod_ok s0 rc hs0
  rw [hx0, bind_ok]
  change ux0.val = x0 at vx0
  have Bx0 : ux0.val < p := by rw [vx0]; exact Nat.mod_lt _ (by decide)
  set sum : U64 := core.num.U64.wrapping_add rest ux0
  have hsum : sum.val = S := by simp only [sum, S]; rw [add64 (by omega), vx0]
  have Bsum : sum.val < 24 * p := by rw [hsum]; omega
  have hns0 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest pU) ux0).val = rest.val + p - x0 := by
    have ha : (core.num.U64.wrapping_add rest pU).val = rest.val + p := by rw [add64 (by rw [p64_val]; omega), p64_val]
    rw [sub64 (by rw [ha]; omega), ha, vx0]
  obtain ⟨r1, s1, hlo, vr1, ws1⟩ := partial_lanes_lo_ok s sum (fun k h1 h2 => hB k h1 (by omega)) Bsum
  obtain ⟨r2, s2, hmid, vr2, ws2⟩ := partial_lanes_mid_ok s1 sum (fun k h1 h2 => by rw [ws1, ite_eq_right (by omega)]; exact hB k (by omega) (by omega)) Bsum
  obtain ⟨r3, s3, hhi, vr3, ws3⟩ := partial_lanes_hi_ok s2 sum (fun k h1 h2 => by rw [ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]; exact hB k (by omega) h2) Bsum
  rw [hlo, bind_ok_pair, hmid, bind_ok_pair, hhi, bind_ok_pair]
  have e_mid : ∀ k, 9 ≤ k → k < 17 → lane s1 k = lane s k := fun k h1 h2 => by rw [ws1, ite_eq_right (by omega)]
  have e_hi : ∀ k, 17 ≤ k → k < 24 → lane s2 k = lane s k := fun k h1 h2 => by rw [ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]
  rw [e_mid 9 (by decide) (by decide), e_mid 10 (by decide) (by decide), e_mid 11 (by decide) (by decide), e_mid 12 (by decide) (by decide), e_mid 13 (by decide) (by decide), e_mid 14 (by decide) (by decide), e_mid 15 (by decide) (by decide), e_mid 16 (by decide) (by decide)] at vr2
  rw [e_hi 17 (by decide) (by decide), e_hi 18 (by decide) (by decide), e_hi 19 (by decide) (by decide), e_hi 20 (by decide) (by decide), e_hi 21 (by decide) (by decide), e_hi 22 (by decide) (by decide), e_hi 23 (by decide) (by decide)] at vr3
  have Br1 : r1.val < 8 * p := by rw [vr1]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < p); omega
  have Br2 : r2.val < 8 * p := by rw [vr2]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 14 * dg 14) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 15 * dg 15) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 16 * dg 16) (by decide : 0 < p); omega
  have Br3 : r3.val < 7 * p := by rw [vr3]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 19 * dg 19) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 20 * dg 20) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 21 * dg 21) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 22 * dg 22) (by decide : 0 < p); have := Nat.mod_lt (sum.val + lane s 23 * dg 23) (by decide : 0 < p); omega
  have hlanes : ∀ k, 1 ≤ k → k < 24 → lane s3 k = (S + lane s k * dg k) % p := by
    intro k hk1 hk24; rw [ws3]
    by_cases h3 : 17 ≤ k ∧ k < 24
    · rw [ite_eq_left h3, e_hi k h3.1 h3.2, hsum]
    · rw [ite_eq_right h3, ws2]; by_cases h2 : 9 ≤ k ∧ k < 17
      · rw [ite_eq_left h2, e_mid k h2.1 h2.2, hsum]
      · rw [ite_eq_right h2, ws1, ite_eq_left (by omega), hsum]
  refine ⟨_, _, s3, rfl, hns0, hlanes, ?_⟩
  have ha1 : (core.num.U64.wrapping_add r1 r2).val = r1.val + r2.val := add64 (by omega)
  have ha2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add r1 r2) r3).val = r1.val + r2.val + r3.val := by rw [add64 (by rw [ha1]; omega), ha1]
  rw [ha2, vr1, vr2, vr3, sum_ico_expand (lane s3)]
  simp only [hlanes 1 (by decide) (by decide), hlanes 2 (by decide) (by decide), hlanes 3 (by decide) (by decide), hlanes 4 (by decide) (by decide), hlanes 5 (by decide) (by decide), hlanes 6 (by decide) (by decide), hlanes 7 (by decide) (by decide), hlanes 8 (by decide) (by decide), hlanes 9 (by decide) (by decide), hlanes 10 (by decide) (by decide), hlanes 11 (by decide) (by decide), hlanes 12 (by decide) (by decide), hlanes 13 (by decide) (by decide), hlanes 14 (by decide) (by decide), hlanes 15 (by decide) (by decide), hlanes 16 (by decide) (by decide), hlanes 17 (by decide) (by decide), hlanes 18 (by decide) (by decide), hlanes 19 (by decide) (by decide), hlanes 20 (by decide) (by decide), hlanes 21 (by decide) (by decide), hlanes 22 (by decide) (by decide), hlanes 23 (by decide) (by decide), hsum]
  omega

theorem last_partial_sbox_ok (s : Lanes) (i : Usize) (sum : U64)
    (hi : i.val < 24) (hs : lane s i.val < p) (hsum : sum.val < 24 * p) :
    ∃ y, poseidon2.baby_bear.w24.last_partial_sbox s i sum = .ok y ∧
      y.val = ((sum.val + lane s i.val * dg i.val +
        con (poseidon2.baby_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) i.val) % p) ^ 7 % p := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.last_partial_sbox
  obtain ⟨x, hx, vx⟩ := idx s i hi
  have hd := index_ok poseidon2.baby_bear.w24.DIAG i hi
  have vd : (poseidon2.baby_bear.w24.DIAG.val[i.val]'(by have := poseidon2.baby_bear.w24.DIAG.property; have h2 : (24#usize).val = 24 := rfl; omega)).val = dg i.val := by
    unfold dg; rw [List.getD_eq_getElem]
  have hf0 := table_idxK poseidon2.baby_bear.w24.FINAL 0#usize 0 (Array.repeat 24#usize 0#u32) rfl (by decide)
  obtain ⟨cf, hcf, vcf⟩ := rc_idx (poseidon2.baby_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) i hi
  simp only [hx, hd, hf0, hcf, p64_ok, remP, lift, bind_ok]
  generalize (poseidon2.baby_bear.w24.DIAG.val[i.val]'_) = d at vd ⊢
  have Bx : x.val < 2 ^ 31 := by rw [vx]; exact lt_trans hs (by decide)
  have Bd : d.val < 2 ^ 32 := u32_lt d
  have Bp : x.val * d.val < 2 ^ 63 := lt_of_lt_of_le (Nat.mul_lt_mul'' Bx Bd) (by decide)
  have hmul : (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)).val = lane s i.val * dg i.val := by
    rw [mul64 (by rw [cast64]; omega), cast64, vx, vd]
  rw [vx, vd] at Bp
  have hadd1 : (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d))).val =
      sum.val + lane s i.val * dg i.val := by
    rw [add64 (by rw [hmul]; omega), hmul]
  have Bcf : cf.val < 2 ^ 32 := u32_lt cf
  have hadd2 : (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)).val = sum.val + lane s i.val * dg i.val + cf.val := by
    rw [add64 (by rw [hadd1, cast64]; omega), hadd1, cast64]
  have hmod : (umod (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)) pU).val =
      (sum.val + lane s i.val * dg i.val + con (poseidon2.baby_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) i.val) % p := by
    rw [umodP_val, hadd2, vcf]
  have Bmod : (umod (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)) pU).val < 2 ^ 31 := by
    rw [hmod]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y, hy, vy⟩ := sbox_ok _ Bmod
  rw [hmod] at vy
  exact ⟨y, hy, vy⟩

theorem last_partial_sbox_okK (s : Lanes) (i : Usize) (k : ℕ) (sum : U64)
    (hk : i.val = k) (hi : k < 24) (hs : lane s k < p) (hsum : sum.val < 24 * p) :
    ∃ y, poseidon2.baby_bear.w24.last_partial_sbox s i sum = .ok y ∧
      y.val = ((sum.val + lane s k * dg k +
        con (poseidon2.baby_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) k) % p) ^ 7 % p := by
  obtain ⟨y, hy, vy⟩ := last_partial_sbox_ok s i sum (by omega) (by rw [hk]; exact hs) hsum
  exact ⟨y, hy, by rw [vy, hk]⟩

theorem last_partial_and_final0_blocks_ok (s : Lanes) (s0 rest : U64)
    (hs0 : s0.val < 2 ^ 40) (hB : ∀ k, 1 ≤ k → k < 24 → lane s k < p)
    (hrest : rest.val = ∑ k ∈ Finset.Ico 1 24, lane s k) :
    let x0 := ((s0.val + (poseidon2.baby_bear.w24.INTERNAL.val.getD 20 0#u32).val) % p) ^ 7 % p
    let S := rest.val + x0
    let f := fun k =>
      if k = 0 then ((rest.val + p - x0 + con (poseidon2.baby_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) 0) % p) ^ 7 % p
      else ((S + lane s k * dg k + con (poseidon2.baby_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) k) % p) ^ 7 % p
    ∃ t, poseidon2.baby_bear.w24.last_partial_and_final0_blocks s s0 rest = .ok t ∧
      ∀ k < 24, lane t k = blockN f k := by
  intro x0 S f
  have hp : p = 2013265921 := rfl
  have hrest_lt : rest.val < 23 * p := by
    rw [hrest, sum_ico_expand]
    have := hB 1 (by decide) (by decide); have := hB 2 (by decide) (by decide); have := hB 3 (by decide) (by decide); have := hB 4 (by decide) (by decide); have := hB 5 (by decide) (by decide); have := hB 6 (by decide) (by decide); have := hB 7 (by decide) (by decide); have := hB 8 (by decide) (by decide); have := hB 9 (by decide) (by decide); have := hB 10 (by decide) (by decide); have := hB 11 (by decide) (by decide); have := hB 12 (by decide) (by decide); have := hB 13 (by decide) (by decide); have := hB 14 (by decide) (by decide); have := hB 15 (by decide) (by decide); have := hB 16 (by decide) (by decide); have := hB 17 (by decide) (by decide); have := hB 18 (by decide) (by decide); have := hB 19 (by decide) (by decide); have := hB 20 (by decide) (by decide); have := hB 21 (by decide) (by decide); have := hB 22 (by decide) (by decide); have := hB 23 (by decide) (by decide); omega
  unfold poseidon2.baby_bear.w24.last_partial_and_final0_blocks poseidon2.baby_bear.w24.block4_0 poseidon2.baby_bear.w24.block4_4 poseidon2.baby_bear.w24.block4_8 poseidon2.baby_bear.w24.block4_12 poseidon2.baby_bear.w24.block4_16 poseidon2.baby_bear.w24.block4_20
  have hi_rc := table_idxK poseidon2.baby_bear.w24.INTERNAL 20#usize 20 0#u32 rfl (by decide)
  obtain ⟨ux0, hx0, vx0⟩ := sbox_umod_ok s0 (poseidon2.baby_bear.w24.INTERNAL.val.getD 20 0#u32) hs0
  have hf0 := table_idxK poseidon2.baby_bear.w24.FINAL 0#usize 0 (Array.repeat 24#usize 0#u32) rfl (by decide)
  obtain ⟨cf0, hcf0, vcf0⟩ := rc_idxK (poseidon2.baby_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) 0#usize 0 rfl (by decide)
  simp only [hi_rc, hf0, hcf0, p64_ok, remP, lift, bind_ok]
  rw [hx0, bind_ok]
  change ux0.val = x0 at vx0
  have Bx0 : ux0.val < p := by rw [vx0]; exact Nat.mod_lt _ (by decide)
  set sum : U64 := core.num.U64.wrapping_add rest ux0
  have hsum : sum.val = S := by simp only [sum, S]; rw [add64 (by omega), vx0]
  have Bsum : sum.val < 24 * p := by rw [hsum]; omega
  set v0 : U64 := core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest pU) ux0
  have hv0 : v0.val = rest.val + p - x0 := by
    have ha : (core.num.U64.wrapping_add rest pU).val = rest.val + p := by rw [add64 (by rw [p64_val]; omega), p64_val]
    simp only [v0]; rw [sub64 (by rw [ha]; omega), ha, vx0]
  have Bv0 : v0.val < 2 ^ 40 := by rw [hv0]; omega
  obtain ⟨y0, hy0, vy0⟩ := sbox_umod_ok v0 cf0 Bv0
  rw [hv0, vcf0] at vy0
  have By0 : y0.val < 2 ^ 40 := by rw [vy0]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y1, hy1, vy1⟩ := last_partial_sbox_okK s 1#usize 1 sum rfl (by decide) (hB 1 (by decide) (by decide)) Bsum
  rw [hsum] at vy1
  have By1 : y1.val < 2 ^ 40 := by rw [vy1]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y2, hy2, vy2⟩ := last_partial_sbox_okK s 2#usize 2 sum rfl (by decide) (hB 2 (by decide) (by decide)) Bsum
  rw [hsum] at vy2
  have By2 : y2.val < 2 ^ 40 := by rw [vy2]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y3, hy3, vy3⟩ := last_partial_sbox_okK s 3#usize 3 sum rfl (by decide) (hB 3 (by decide) (by decide)) Bsum
  rw [hsum] at vy3
  have By3 : y3.val < 2 ^ 40 := by rw [vy3]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 y0 y1 y2 y3 rfl (by decide) By0 By1 By2 By3
  obtain ⟨y4, hy4, vy4⟩ := last_partial_sbox_okK s1 4#usize 4 sum rfl (by decide) (by rw [ws1]; simp; exact hB 4 (by decide) (by decide)) Bsum
  have eq4 : lane s1 4 = lane s 4 := by rw [ws1]; simp
  rw [eq4] at vy4
  rw [hsum] at vy4
  have By4 : y4.val < 2 ^ 40 := by rw [vy4]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y5, hy5, vy5⟩ := last_partial_sbox_okK s1 5#usize 5 sum rfl (by decide) (by rw [ws1]; simp; exact hB 5 (by decide) (by decide)) Bsum
  have eq5 : lane s1 5 = lane s 5 := by rw [ws1]; simp
  rw [eq5] at vy5
  rw [hsum] at vy5
  have By5 : y5.val < 2 ^ 40 := by rw [vy5]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y6, hy6, vy6⟩ := last_partial_sbox_okK s1 6#usize 6 sum rfl (by decide) (by rw [ws1]; simp; exact hB 6 (by decide) (by decide)) Bsum
  have eq6 : lane s1 6 = lane s 6 := by rw [ws1]; simp
  rw [eq6] at vy6
  rw [hsum] at vy6
  have By6 : y6.val < 2 ^ 40 := by rw [vy6]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y7, hy7, vy7⟩ := last_partial_sbox_okK s1 7#usize 7 sum rfl (by decide) (by rw [ws1]; simp; exact hB 7 (by decide) (by decide)) Bsum
  have eq7 : lane s1 7 = lane s 7 := by rw [ws1]; simp
  rw [eq7] at vy7
  rw [hsum] at vy7
  have By7 : y7.val < 2 ^ 40 := by rw [vy7]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 y4 y5 y6 y7 rfl (by decide) By4 By5 By6 By7
  obtain ⟨y8, hy8, vy8⟩ := last_partial_sbox_okK s2 8#usize 8 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 8 (by decide) (by decide)) Bsum
  have eq8 : lane s2 8 = lane s 8 := by rw [ws2, ws1]; simp
  rw [eq8] at vy8
  rw [hsum] at vy8
  have By8 : y8.val < 2 ^ 40 := by rw [vy8]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y9, hy9, vy9⟩ := last_partial_sbox_okK s2 9#usize 9 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 9 (by decide) (by decide)) Bsum
  have eq9 : lane s2 9 = lane s 9 := by rw [ws2, ws1]; simp
  rw [eq9] at vy9
  rw [hsum] at vy9
  have By9 : y9.val < 2 ^ 40 := by rw [vy9]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y10, hy10, vy10⟩ := last_partial_sbox_okK s2 10#usize 10 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 10 (by decide) (by decide)) Bsum
  have eq10 : lane s2 10 = lane s 10 := by rw [ws2, ws1]; simp
  rw [eq10] at vy10
  rw [hsum] at vy10
  have By10 : y10.val < 2 ^ 40 := by rw [vy10]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y11, hy11, vy11⟩ := last_partial_sbox_okK s2 11#usize 11 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 11 (by decide) (by decide)) Bsum
  have eq11 : lane s2 11 = lane s 11 := by rw [ws2, ws1]; simp
  rw [eq11] at vy11
  rw [hsum] at vy11
  have By11 : y11.val < 2 ^ 40 := by rw [vy11]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 y8 y9 y10 y11 rfl (by decide) By8 By9 By10 By11
  obtain ⟨y12, hy12, vy12⟩ := last_partial_sbox_okK s3 12#usize 12 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 12 (by decide) (by decide)) Bsum
  have eq12 : lane s3 12 = lane s 12 := by rw [ws3, ws2, ws1]; simp
  rw [eq12] at vy12
  rw [hsum] at vy12
  have By12 : y12.val < 2 ^ 40 := by rw [vy12]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y13, hy13, vy13⟩ := last_partial_sbox_okK s3 13#usize 13 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 13 (by decide) (by decide)) Bsum
  have eq13 : lane s3 13 = lane s 13 := by rw [ws3, ws2, ws1]; simp
  rw [eq13] at vy13
  rw [hsum] at vy13
  have By13 : y13.val < 2 ^ 40 := by rw [vy13]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y14, hy14, vy14⟩ := last_partial_sbox_okK s3 14#usize 14 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 14 (by decide) (by decide)) Bsum
  have eq14 : lane s3 14 = lane s 14 := by rw [ws3, ws2, ws1]; simp
  rw [eq14] at vy14
  rw [hsum] at vy14
  have By14 : y14.val < 2 ^ 40 := by rw [vy14]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y15, hy15, vy15⟩ := last_partial_sbox_okK s3 15#usize 15 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 15 (by decide) (by decide)) Bsum
  have eq15 : lane s3 15 = lane s 15 := by rw [ws3, ws2, ws1]; simp
  rw [eq15] at vy15
  rw [hsum] at vy15
  have By15 : y15.val < 2 ^ 40 := by rw [vy15]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 y12 y13 y14 y15 rfl (by decide) By12 By13 By14 By15
  obtain ⟨y16, hy16, vy16⟩ := last_partial_sbox_okK s4 16#usize 16 sum rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 16 (by decide) (by decide)) Bsum
  have eq16 : lane s4 16 = lane s 16 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq16] at vy16
  rw [hsum] at vy16
  have By16 : y16.val < 2 ^ 40 := by rw [vy16]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y17, hy17, vy17⟩ := last_partial_sbox_okK s4 17#usize 17 sum rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 17 (by decide) (by decide)) Bsum
  have eq17 : lane s4 17 = lane s 17 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq17] at vy17
  rw [hsum] at vy17
  have By17 : y17.val < 2 ^ 40 := by rw [vy17]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y18, hy18, vy18⟩ := last_partial_sbox_okK s4 18#usize 18 sum rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 18 (by decide) (by decide)) Bsum
  have eq18 : lane s4 18 = lane s 18 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq18] at vy18
  rw [hsum] at vy18
  have By18 : y18.val < 2 ^ 40 := by rw [vy18]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y19, hy19, vy19⟩ := last_partial_sbox_okK s4 19#usize 19 sum rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 19 (by decide) (by decide)) Bsum
  have eq19 : lane s4 19 = lane s 19 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq19] at vy19
  rw [hsum] at vy19
  have By19 : y19.val < 2 ^ 40 := by rw [vy19]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s5, hs5, ws5⟩ := block4_inline_okK s4 16#usize 16 y16 y17 y18 y19 rfl (by decide) By16 By17 By18 By19
  obtain ⟨y20, hy20, vy20⟩ := last_partial_sbox_okK s5 20#usize 20 sum rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 20 (by decide) (by decide)) Bsum
  have eq20 : lane s5 20 = lane s 20 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq20] at vy20
  rw [hsum] at vy20
  have By20 : y20.val < 2 ^ 40 := by rw [vy20]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y21, hy21, vy21⟩ := last_partial_sbox_okK s5 21#usize 21 sum rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 21 (by decide) (by decide)) Bsum
  have eq21 : lane s5 21 = lane s 21 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq21] at vy21
  rw [hsum] at vy21
  have By21 : y21.val < 2 ^ 40 := by rw [vy21]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y22, hy22, vy22⟩ := last_partial_sbox_okK s5 22#usize 22 sum rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 22 (by decide) (by decide)) Bsum
  have eq22 : lane s5 22 = lane s 22 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq22] at vy22
  rw [hsum] at vy22
  have By22 : y22.val < 2 ^ 40 := by rw [vy22]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y23, hy23, vy23⟩ := last_partial_sbox_okK s5 23#usize 23 sum rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 23 (by decide) (by decide)) Bsum
  have eq23 : lane s5 23 = lane s 23 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq23] at vy23
  rw [hsum] at vy23
  have By23 : y23.val < 2 ^ 40 := by rw [vy23]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s6, hs6, ws6⟩ := block4_inline_okK s5 20#usize 20 y20 y21 y22 y23 rfl (by decide) By20 By21 By22 By23
  simp only [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11, hy12, hy13, hy14, hy15, hy16, hy17, hy18, hy19, hy20, hy21, hy22, hy23, hs1, hs2, hs3, hs4, hs5, hs6, solmath_fields.baby_bear.BabyBear.get, bind_ok]
  refine ⟨s6, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [vy0, vy1, vy2, vy3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [vy4, vy5, vy6, vy7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [vy8, vy9, vy10, vy11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h3 : k < 16
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4]; simp only [vy12, vy13, vy14, vy15]
    have hdiv : 4 * (k / 4) = 12 := by omega
    unfold blockN f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h4 : k < 20
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5]; simp only [vy16, vy17, vy18, vy19]
    have hdiv : 4 * (k / 4) = 16 := by omega
    unfold blockN f; simp only [hdiv]; interval_cases k <;> simp
  rw [ws6]; simp only [vy20, vy21, vy22, vy23]
  have hdiv : 4 * (k / 4) = 20 := by omega
  unfold blockN f; simp only [hdiv]; interval_cases k <;> simp

theorem cols_to_state_ok (s : Lanes) (st : State) (hB : ∀ k < 24, lane s k < 2 ^ 40) :
    ∃ out : State, poseidon2.baby_bear.w24.cols_to_state s st = .ok out ∧
      ∀ k < 24, con out k = columnsN (lane s) k % p := by
  have hp : p = 2013265921 := rfl
  unfold poseidon2.baby_bear.w24.cols_to_state poseidon2.baby_bear.w24.cols_to_state_loop
  refine loop_spec (fun (x : State × Usize) => poseidon2.baby_bear.w24.cols_to_state_loop.body s x.1 x.2)
    (fun n x => x.2.val + n = 4 ∧ ∀ k < 24, k % 4 < x.2.val → con x.1 k = columnsN (lane s) k % p)
    (fun out => ∀ k < 24, con out k = columnsN (lane s) k % p) ?_ ?_ 4 (st, 0#usize) ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro n ⟨u, c⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hc : c < 4#usize := by change c.val < 4; omega
    unfold poseidon2.baby_bear.w24.cols_to_state_loop.body
    simp only [hc, ↓reduceIte, p64_ok, remP, lift, bind_ok]
    have e1 : (core.num.Usize.wrapping_add c 1#usize).val = c.val + 1 := addU (by change c.val + 1 < _; omega)
    have e4 : (core.num.Usize.wrapping_add c 4#usize).val = c.val + 4 := addU (by change c.val + 4 < _; omega)
    have e8 : (core.num.Usize.wrapping_add c 8#usize).val = c.val + 8 := addU (by change c.val + 8 < _; omega)
    have e12 : (core.num.Usize.wrapping_add c 12#usize).val = c.val + 12 := addU (by change c.val + 12 < _; omega)
    have e16 : (core.num.Usize.wrapping_add c 16#usize).val = c.val + 16 := addU (by change c.val + 16 < _; omega)
    have e20 : (core.num.Usize.wrapping_add c 20#usize).val = c.val + 20 := addU (by change c.val + 20 < _; omega)
    obtain ⟨x0, hx0, vx0⟩ := idx s c (by omega)
    obtain ⟨x1, hx1, vx1⟩ := idx s (core.num.Usize.wrapping_add c 4#usize) (by rw [e4]; omega)
    rw [e4] at vx1
    obtain ⟨x2, hx2, vx2⟩ := idx s (core.num.Usize.wrapping_add c 8#usize) (by rw [e8]; omega)
    rw [e8] at vx2
    obtain ⟨x3, hx3, vx3⟩ := idx s (core.num.Usize.wrapping_add c 12#usize) (by rw [e12]; omega)
    rw [e12] at vx3
    obtain ⟨x4, hx4, vx4⟩ := idx s (core.num.Usize.wrapping_add c 16#usize) (by rw [e16]; omega)
    rw [e16] at vx4
    obtain ⟨x5, hx5, vx5⟩ := idx s (core.num.Usize.wrapping_add c 20#usize) (by rw [e20]; omega)
    rw [e20] at vx5
    simp only [hx0, hx1, hx2, hx3, hx4, hx5, solmath_fields.baby_bear.BabyBear.reduce, baby_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
    have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB _ (by omega)
    have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB _ (by omega)
    have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB _ (by omega)
    have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB _ (by omega)
    have B4 : x4.val < 2 ^ 40 := by rw [vx4]; exact hB _ (by omega)
    have B5 : x5.val < 2 ^ 40 := by rw [vx5]; exact hB _ (by omega)
    have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
    generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
    have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
    have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
    have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
    have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
    set w0 : solmath_fields.baby_bear.BabyBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x0 sum) pU)
    have hw0 : w0.val = (x0.val + sum.val) % p := by
      have hm : (umod (core.num.U64.wrapping_add x0 sum) pU).val = (x0.val + sum.val) % p := by rw [umodP_val, add64 (by omega)]
      simp only [w0]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w1 : solmath_fields.baby_bear.BabyBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x1 sum) pU)
    have hw1 : w1.val = (x1.val + sum.val) % p := by
      have hm : (umod (core.num.U64.wrapping_add x1 sum) pU).val = (x1.val + sum.val) % p := by rw [umodP_val, add64 (by omega)]
      simp only [w1]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w2 : solmath_fields.baby_bear.BabyBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x2 sum) pU)
    have hw2 : w2.val = (x2.val + sum.val) % p := by
      have hm : (umod (core.num.U64.wrapping_add x2 sum) pU).val = (x2.val + sum.val) % p := by rw [umodP_val, add64 (by omega)]
      simp only [w2]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w3 : solmath_fields.baby_bear.BabyBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x3 sum) pU)
    have hw3 : w3.val = (x3.val + sum.val) % p := by
      have hm : (umod (core.num.U64.wrapping_add x3 sum) pU).val = (x3.val + sum.val) % p := by rw [umodP_val, add64 (by omega)]
      simp only [w3]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w4 : solmath_fields.baby_bear.BabyBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x4 sum) pU)
    have hw4 : w4.val = (x4.val + sum.val) % p := by
      have hm : (umod (core.num.U64.wrapping_add x4 sum) pU).val = (x4.val + sum.val) % p := by rw [umodP_val, add64 (by omega)]
      simp only [w4]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w5 : solmath_fields.baby_bear.BabyBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x5 sum) pU)
    have hw5 : w5.val = (x5.val + sum.val) % p := by
      have hm : (umod (core.num.U64.wrapping_add x5 sum) pU).val = (x5.val + sum.val) % p := by rw [umodP_val, add64 (by omega)]
      simp only [w5]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    obtain ⟨u0, g0, wu0⟩ := state_upd u c w0 (by omega)
    obtain ⟨u1, g1, wu1⟩ := state_upd u0 (core.num.Usize.wrapping_add c 4#usize) w1 (by rw [e4]; omega)
    rw [e4] at wu1
    obtain ⟨u2, g2, wu2⟩ := state_upd u1 (core.num.Usize.wrapping_add c 8#usize) w2 (by rw [e8]; omega)
    rw [e8] at wu2
    obtain ⟨u3, g3, wu3⟩ := state_upd u2 (core.num.Usize.wrapping_add c 12#usize) w3 (by rw [e12]; omega)
    rw [e12] at wu3
    obtain ⟨u4, g4, wu4⟩ := state_upd u3 (core.num.Usize.wrapping_add c 16#usize) w4 (by rw [e16]; omega)
    rw [e16] at wu4
    obtain ⟨u5, g5, wu5⟩ := state_upd u4 (core.num.Usize.wrapping_add c 20#usize) w5 (by rw [e20]; omega)
    rw [e20] at wu5
    simp only [g0, g1, g2, g3, g4, g5, bind_ok]
    refine ⟨_, rfl, by dsimp only; rw [e1]; omega, fun j hj hjc => ?_⟩
    dsimp only at hjc ⊢; rw [e1] at hjc
    rw [wu5, wu4, wu3, wu2, wu1, wu0]
    by_cases hlt : j % 4 < c.val
    · split_ifs <;> first | exact hd j hj hlt | omega
    · have hm : j % 4 = c.val := by omega
      have hj' : j = c.val ∨ j = c.val + 4 ∨ j = c.val + 8 ∨ j = c.val + 12 ∨ j = c.val + 16 ∨ j = c.val + 20 := by omega
      unfold columnsN; rw [hm]
      rcases hj' with h | h | h | h | h | h <;> subst h <;> simp only [hw0, hw1, hw2, hw3, hw4, hw5, ← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5] <;> split_ifs <;> first | (congr 1; omega) | omega
  · rintro ⟨u, c⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hc : ¬ c < 4#usize := by change ¬ c.val < 4; omega
    unfold poseidon2.baby_bear.w24.cols_to_state_loop.body
    simp only [hc, ↓reduceIte]
    exact ⟨u, rfl, fun j hj => hd j hj (by omega)⟩

/-! ## Specification

Poseidon2 (Grassi, Khovratovich and Schofnegger) at width 24 over `F = ZMod p`, written without reference
to the Rust. A state is a function on lane numbers; only lanes `0..23` matter. -/

/-- The external matrix: the four-lane block, then every lane plus its column sum. -/
def externalLayer (z : ℕ → F) : ℕ → F := columnsN (blockN z)

/-- The internal matrix `J + diag(V)`, where `J` is all ones and `V` is the crate's `DIAG` table. -/
def internalLayer (z : ℕ → F) (k : ℕ) : F :=
  ∑ j ∈ Finset.range 24, z j + (dg k : F) * z k

def fullRound (rc : ℕ → F) (z : ℕ → F) : ℕ → F := externalLayer fun k => (z k + rc k) ^ 7

def partialRound (rc : F) (z : ℕ → F) : ℕ → F := internalLayer fun k => if k = 0 then (z 0 + rc) ^ 7 else z k

/-- `step (n - 1) (.. (step 1 (step 0 z)))`. -/
def rounds (step : ℕ → (ℕ → F) → ℕ → F) : ℕ → (ℕ → F) → ℕ → F
  | 0, z => z
  | n + 1, z => step n (rounds step n z)

/-- Round constants, read from the crate's tables. -/
def initialC (r k : ℕ) : F := con (poseidon2.baby_bear.w24.INITIAL.val.getD r (Array.repeat 24#usize 0#u32)) k
def finalC (r k : ℕ) : F := con (poseidon2.baby_bear.w24.FINAL.val.getD r (Array.repeat 24#usize 0#u32)) k
def internalC (r : ℕ) : F := (poseidon2.baby_bear.w24.INTERNAL.val.getD r 0#u32).val

/-- An external layer, 4 full rounds, 21 partial rounds, 4 full rounds. -/
def permutation (z : ℕ → F) : ℕ → F :=
  rounds (fun r => fullRound (finalC r)) 4
    (rounds (fun r => partialRound (internalC r)) 21
      (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z)))

/-! ## The kernels compute the specification -/

/-- The lanes of `s` represent the field state `z`. -/
def Rep (s : Lanes) (z : ℕ → F) : Prop := ∀ k < 24, (lane s k : F) = z k

/-- Invariant during the partial rounds: lane 0 lives unreduced in `s0`, lanes `1..23` live
reduced in `s`, and `rest` holds their integer sum. -/
def PRep (s : Lanes) (s0 rest : U64) (z : ℕ → F) : Prop :=
  s0.val < 2 ^ 40 ∧ (s0.val : F) = z 0 ∧
  (∀ k, 1 ≤ k → k < 24 → lane s k < p ∧ (lane s k : F) = z k) ∧
  rest.val = ∑ k ∈ Finset.Ico 1 24, lane s k

theorem cast_mod (n : ℕ) : ((n % p : ℕ) : F) = n := ZMod.natCast_mod n p

theorem columnsN_cast {f : ℕ → ℕ} {g : ℕ → F} (h : ∀ k < 24, (f k : F) = g k) :
    ∀ k < 24, ((columnsN f k : ℕ) : F) = columnsN g k := by
  intro k hk
  unfold columnsN
  push_cast
  rw [h k hk, h (k % 4) (by omega), h (k % 4 + 4) (by omega), h (k % 4 + 8) (by omega), h (k % 4 + 12) (by omega), h (k % 4 + 16) (by omega), h (k % 4 + 20) (by omega)]

theorem blockN_cast {f : ℕ → ℕ} {g : ℕ → F} (h : ∀ k < 24, (f k : F) = g k) :
    ∀ k < 24, ((blockN f k : ℕ) : F) = blockN g k := by
  intro k hk
  have h0 := h (4 * (k / 4)) (by omega)
  have h1 := h (4 * (k / 4) + 1) (by omega)
  have h2 := h (4 * (k / 4) + 2) (by omega)
  have h3 := h (4 * (k / 4) + 3) (by omega)
  unfold blockN; try dsimp only
  rw [← h0, ← h1, ← h2, ← h3]; split_ifs <;> push_cast <;> rfl

theorem blockN_bound {f : ℕ → ℕ} (hB : ∀ k < 24, f k < p) :
    ∀ k < 24, blockN f k < 7 * p := by
  intro k hk
  have h0 := hB (4 * (k / 4)) (by omega)
  have h1 := hB (4 * (k / 4) + 1) (by omega)
  have h2 := hB (4 * (k / 4) + 2) (by omega)
  have h3 := hB (4 * (k / 4) + 3) (by omega)
  unfold blockN; try dsimp only; split_ifs <;> omega

theorem columnsN_bound {f : ℕ → ℕ} (hB : ∀ k < 24, f k < 7 * p) :
    ∀ k < 24, columnsN f k < 2 ^ 40 := by
  have hp : p = 2013265921 := rfl
  intro k hk
  unfold columnsN
  have h0 := hB k hk
  have hm0 := hB (k % 4) (by omega)
  have hm1 := hB (k % 4 + 4) (by omega)
  have hm2 := hB (k % 4 + 8) (by omega)
  have hm3 := hB (k % 4 + 12) (by omega)
  have hm4 := hB (k % 4 + 16) (by omega)
  have hm5 := hB (k % 4 + 20) (by omega)
  omega

theorem full_step_rep {s : Lanes} {prev : ℕ → F} (rc : Array U32 24#usize)
    (hB : ∀ k < 24, lane s k < 7 * p) (h : Rep s (blockN prev)) :
    ∃ s1 s2, poseidon2.baby_bear.w24.mix_all_cols s = .ok s1 ∧ poseidon2.baby_bear.w24.full_sbox_blocks s1 rc = .ok s2 ∧
      Rep s2 (blockN (fun k => (externalLayer prev k + (con rc k : F)) ^ 7)) ∧
      ∀ k < 24, lane s2 k < 7 * p := by
  have hp : p = 2013265921 := rfl
  obtain ⟨s1, h1, v1⟩ := mix_all_cols_ok s (fun k hk => by have := hB k hk; omega)
  have Bs1 : ∀ k < 24, lane s1 k < 2 ^ 40 := fun k hk => by rw [v1 k hk]; exact columnsN_bound hB k hk
  have Rs1 : Rep s1 (externalLayer prev) := fun k hk => by
    rw [v1 k hk]; exact columnsN_cast h k hk
  obtain ⟨s2, h2, v2⟩ := full_sbox_blocks_ok s1 rc Bs1
  refine ⟨s1, s2, h1, h2, ?_, ?_⟩
  · intro k hk
    rw [v2 k hk]
    refine blockN_cast (fun j hj => ?_) k hk
    rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Rs1 j hj]
  · intro k hk
    rw [v2 k hk]
    exact blockN_bound (fun j _ => Nat.mod_lt _ (by decide)) k hk

theorem cols_to_partial_rep {s : Lanes} {prev : ℕ → F}
    (hB : ∀ k < 24, lane s k < 7 * p) (h : Rep s (blockN prev)) :
    ∃ s0 rest s', poseidon2.baby_bear.w24.cols_to_partial s = .ok ((s0, rest), s') ∧
      PRep s' s0 rest (externalLayer prev) := by
  obtain ⟨s0, rest, s', hok, hs0, hlanes, hrest⟩ := cols_to_partial_ok s hB
  refine ⟨s0, rest, s', hok, ?_, ?_, ?_, hrest⟩
  · rw [hs0]; exact columnsN_bound hB 0 (by decide)
  · rw [hs0]; exact columnsN_cast h 0 (by decide)
  · intro k hk1 hkW
    rw [hlanes k hk1 hkW]
    exact ⟨Nat.mod_lt _ (by decide), by rw [cast_mod]; exact columnsN_cast h k hkW⟩


theorem full_step_rounds {s : Lanes} {stepC : ℕ → ℕ → F} {z0 : ℕ → F}
    (r : ℕ) (rc : Array U32 24#usize) (hrc : ∀ k, (con rc k : F) = stepC (r + 1) k)
    (hB : ∀ k < 24, lane s k < 7 * p)
    (h : Rep s (blockN (fun k => (rounds (fun i => fullRound (stepC i)) r z0 k + stepC r k) ^ 7))) :
    ∃ s1 s2, poseidon2.baby_bear.w24.mix_all_cols s = .ok s1 ∧ poseidon2.baby_bear.w24.full_sbox_blocks s1 rc = .ok s2 ∧
      Rep s2 (blockN (fun k => (rounds (fun i => fullRound (stepC i)) (r + 1) z0 k + stepC (r + 1) k) ^ 7)) ∧
      ∀ k < 24, lane s2 k < 7 * p := by
  obtain ⟨s1, s2, h1, h2, R, B⟩ := full_step_rep rc hB h
  refine ⟨s1, s2, h1, h2, ?_, B⟩
  have heq : (fun k => (externalLayer (fun j => (rounds (fun i => fullRound (stepC i)) r z0 j + stepC r j) ^ 7) k + (con rc k : F)) ^ 7) =
      (fun k => (rounds (fun i => fullRound (stepC i)) (r + 1) z0 k + stepC (r + 1) k) ^ 7) := by
    funext k; rw [hrc k]; rfl
  rw [heq] at R; exact R

theorem cols_to_partial_rounds {s : Lanes} {stepC : ℕ → ℕ → F} {z0 : ℕ → F}
    (r : ℕ) (hB : ∀ k < 24, lane s k < 7 * p)
    (h : Rep s (blockN (fun k => (rounds (fun i => fullRound (stepC i)) r z0 k + stepC r k) ^ 7))) :
    ∃ s0 rest s', poseidon2.baby_bear.w24.cols_to_partial s = .ok ((s0, rest), s') ∧
      PRep s' s0 rest (rounds (fun i => fullRound (stepC i)) (r + 1) z0) :=
  cols_to_partial_rep hB h

theorem partial_step_rep {s : Lanes} {s0 rest : U64} {z : ℕ → F}
    (hP : PRep s s0 rest z) (rc : U32) :
    ∃ next_s0 next_rest s', poseidon2.baby_bear.w24.partial_step s s0 rest rc = .ok ((next_s0, next_rest), s') ∧
      PRep s' next_s0 next_rest (partialRound (rc.val : F) z) := by
  have hp : p = 2013265921 := rfl
  rcases hP with ⟨hs0B, hs0F, hlanes, hrest⟩
  obtain ⟨ns0, nrest, s', hok, hns0, hsl, hnrest⟩ :=
    partial_step_ok s s0 rest rc hs0B (fun k h1 hW => (hlanes k h1 hW).1) hrest
  set x0 : ℕ := ((s0.val + rc.val) % p) ^ 7 % p
  have Bx0 : x0 < p := Nat.mod_lt _ (by decide)
  have hrestB : rest.val < 23 * p := by
    rw [hrest]
    calc ∑ k ∈ Finset.Ico 1 24, lane s k < ∑ _k ∈ Finset.Ico 1 24, p := by
          apply Finset.sum_lt_sum_of_nonempty (⟨1, by decide⟩ : (Finset.Ico 1 24).Nonempty)
          intro k hk; simp only [Finset.mem_Ico] at hk; exact (hlanes k hk.1 hk.2).1
      _ = 23 * p := by simp
  have Fx0 : (x0 : F) = (z 0 + (rc.val : F)) ^ 7 := by
    simp only [x0]; rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, hs0F]
  have Frest : (rest.val : F) = ∑ k ∈ Finset.Ico 1 24, z k := by
    rw [hrest, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    exact (hlanes k hk.1 hk.2).2
  have Fsum : ((rest.val + x0 : ℕ) : F) =
      ∑ k ∈ Finset.range 24, (if k = 0 then (z 0 + (rc.val : F)) ^ 7 else z k) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by decide : 0 < 24)]
    simp only [ite_true]
    have hrest_eq : ∑ k ∈ Finset.Ico 1 24, (if k = 0 then (z 0 + (rc.val : F)) ^ 7 else z k) =
        ∑ k ∈ Finset.Ico 1 24, z k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk; rw [ite_eq_right (by omega)]
    rw [hrest_eq, Nat.cast_add, Frest, Fx0]; ring
  have Fdg0 : (dg 0 : F) = -2 := by
    rw [dg0, Nat.cast_sub (by decide : 2 ≤ p), ZMod.natCast_self]; ring
  refine ⟨ns0, nrest, s', hok, ?_, ?_, ?_, hnrest⟩
  · rw [hns0]; omega
  · rw [hns0, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    unfold partialRound internalLayer
    beta_reduce
    rw [← Fsum, ite_eq_left rfl, Fdg0, ← Fx0, Nat.cast_add]; ring
  · intro k hk1 hkW
    rw [hsl k hk1 hkW]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    unfold partialRound internalLayer
    beta_reduce
    rw [cast_mod, Nat.cast_add, Nat.cast_mul, Fsum, ite_eq_right (by omega), (hlanes k hk1 hkW).2]; ring

theorem last_partial_and_final0_blocks_rep {s : Lanes} {s0 rest : U64} {z : ℕ → F}
    (hP : PRep s s0 rest z) :
    ∃ t, poseidon2.baby_bear.w24.last_partial_and_final0_blocks s s0 rest = .ok t ∧
      Rep t (blockN (fun k => (partialRound (internalC 20) z k + finalC 0 k) ^ 7)) ∧
      ∀ k < 24, lane t k < 7 * p := by
  have hp : p = 2013265921 := rfl
  rcases hP with ⟨hs0B, hs0F, hlanes, hrest⟩
  obtain ⟨t, hok, vt⟩ :=
    last_partial_and_final0_blocks_ok s s0 rest hs0B (fun k h1 hW => (hlanes k h1 hW).1) hrest
  set x0 : ℕ := ((s0.val + (poseidon2.baby_bear.w24.INTERNAL.val.getD 20 0#u32).val) % p) ^ 7 % p
  have Bx0 : x0 < p := Nat.mod_lt _ (by decide)
  have Fx0 : (x0 : F) = (z 0 + internalC 20) ^ 7 := by
    simp only [x0, internalC]; rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, hs0F]
  have Frest : (rest.val : F) = ∑ k ∈ Finset.Ico 1 24, z k := by
    rw [hrest, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    exact (hlanes k hk.1 hk.2).2
  have Fsum : ((rest.val + x0 : ℕ) : F) =
      ∑ k ∈ Finset.range 24, (if k = 0 then (z 0 + internalC 20) ^ 7 else z k) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by decide : 0 < 24)]
    simp only [ite_true]
    have hrest_eq : ∑ k ∈ Finset.Ico 1 24, (if k = 0 then (z 0 + internalC 20) ^ 7 else z k) =
        ∑ k ∈ Finset.Ico 1 24, z k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk; rw [ite_eq_right (by omega)]
    rw [hrest_eq, Nat.cast_add, Frest, Fx0]; ring
  have Fdg0 : (dg 0 : F) = -2 := by
    rw [dg0, Nat.cast_sub (by decide : 2 ≤ p), ZMod.natCast_self]; ring
  refine ⟨t, hok, ?_, ?_⟩
  · intro k hk
    rw [vt k hk]
    refine blockN_cast (fun j hj => ?_) k hk
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true]
      rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add,
        ZMod.natCast_self, add_zero]
      unfold partialRound internalLayer finalC
      beta_reduce
      rw [← Fsum, ite_eq_left rfl, Fdg0, ← Fx0, Nat.cast_add]; ring
    · simp only [ite_eq_right hj0]
      rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      unfold partialRound internalLayer finalC
      beta_reduce
      rw [Fsum, ite_eq_right hj0, (hlanes j (by omega) hj).2]; ring
  · intro k hk
    rw [vt k hk]
    refine blockN_bound (fun j _ => ?_) k hk
    split_ifs <;> exact Nat.mod_lt _ (by decide)

theorem permute_lanes_rep {s : Lanes} {z : ℕ → F}
    (hB : ∀ k < 24, lane s k < 7 * p) (h : Rep s (blockN z)) :
    let z_f2 := rounds (fun r => fullRound (finalC r)) 3
      (rounds (fun r => partialRound (internalC r)) 21
        (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z)))
    ∃ t, poseidon2.baby_bear.w24.permute_lanes s = .ok t ∧
      Rep t (blockN (fun k => (z_f2 k + finalC 3 k) ^ 7)) ∧
      ∀ k < 24, lane t k < 7 * p := by
  dsimp only
  have hi0 := table_idxK poseidon2.baby_bear.w24.INITIAL 0#usize 0 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hi1 := table_idxK poseidon2.baby_bear.w24.INITIAL 1#usize 1 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hi2 := table_idxK poseidon2.baby_bear.w24.INITIAL 2#usize 2 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hi3 := table_idxK poseidon2.baby_bear.w24.INITIAL 3#usize 3 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hf1 := table_idxK poseidon2.baby_bear.w24.FINAL 1#usize 1 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hf2 := table_idxK poseidon2.baby_bear.w24.FINAL 2#usize 2 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hf3 := table_idxK poseidon2.baby_bear.w24.FINAL 3#usize 3 (Array.repeat 24#usize 0#u32) rfl (by decide)
  obtain ⟨s1, s2, hm1, hf_i0, R2, B2⟩ := full_step_rep (poseidon2.baby_bear.w24.INITIAL.val.getD 0 (Array.repeat 24#usize 0#u32)) hB h
  have R2' : Rep s2 (blockN (fun k => (rounds (fun i => fullRound (initialC i)) 0 (externalLayer z) k + initialC 0 k) ^ 7)) := R2
  obtain ⟨s3, s4, hm2, hf_i1, R4, B4⟩ := full_step_rounds (stepC := initialC) 0 (poseidon2.baby_bear.w24.INITIAL.val.getD 1 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B2 R2'
  obtain ⟨s5, s6, hm3, hf_i2, R6, B6⟩ := full_step_rounds (stepC := initialC) 1 (poseidon2.baby_bear.w24.INITIAL.val.getD 2 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B4 R4
  obtain ⟨s7, s8, hm4, hf_i3, R8, B8⟩ := full_step_rounds (stepC := initialC) 2 (poseidon2.baby_bear.w24.INITIAL.val.getD 3 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B6 R6
  obtain ⟨s0, rest, s9, hcp, hp9⟩ := cols_to_partial_rounds (stepC := initialC) 3 B8 R8
  generalize rounds (fun r => fullRound (initialC r)) 4 (externalLayer z) = z5 at hp9 ⊢
  have hic0 := table_idxK poseidon2.baby_bear.w24.INTERNAL 0#usize 0 0#u32 rfl (by decide)
  obtain ⟨s0p1, rp1, sp1, hps0, hpp1⟩ := partial_step_rep hp9 (poseidon2.baby_bear.w24.INTERNAL.val.getD 0 0#u32)
  change PRep sp1 s0p1 rp1 (rounds (fun r => partialRound (internalC r)) 1 z5) at hpp1
  have hic1 := table_idxK poseidon2.baby_bear.w24.INTERNAL 1#usize 1 0#u32 rfl (by decide)
  obtain ⟨s0p2, rp2, sp2, hps1, hpp2⟩ := partial_step_rep hpp1 (poseidon2.baby_bear.w24.INTERNAL.val.getD 1 0#u32)
  change PRep sp2 s0p2 rp2 (rounds (fun r => partialRound (internalC r)) 2 z5) at hpp2
  have hic2 := table_idxK poseidon2.baby_bear.w24.INTERNAL 2#usize 2 0#u32 rfl (by decide)
  obtain ⟨s0p3, rp3, sp3, hps2, hpp3⟩ := partial_step_rep hpp2 (poseidon2.baby_bear.w24.INTERNAL.val.getD 2 0#u32)
  change PRep sp3 s0p3 rp3 (rounds (fun r => partialRound (internalC r)) 3 z5) at hpp3
  have hic3 := table_idxK poseidon2.baby_bear.w24.INTERNAL 3#usize 3 0#u32 rfl (by decide)
  obtain ⟨s0p4, rp4, sp4, hps3, hpp4⟩ := partial_step_rep hpp3 (poseidon2.baby_bear.w24.INTERNAL.val.getD 3 0#u32)
  change PRep sp4 s0p4 rp4 (rounds (fun r => partialRound (internalC r)) 4 z5) at hpp4
  have hic4 := table_idxK poseidon2.baby_bear.w24.INTERNAL 4#usize 4 0#u32 rfl (by decide)
  obtain ⟨s0p5, rp5, sp5, hps4, hpp5⟩ := partial_step_rep hpp4 (poseidon2.baby_bear.w24.INTERNAL.val.getD 4 0#u32)
  change PRep sp5 s0p5 rp5 (rounds (fun r => partialRound (internalC r)) 5 z5) at hpp5
  have hic5 := table_idxK poseidon2.baby_bear.w24.INTERNAL 5#usize 5 0#u32 rfl (by decide)
  obtain ⟨s0p6, rp6, sp6, hps5, hpp6⟩ := partial_step_rep hpp5 (poseidon2.baby_bear.w24.INTERNAL.val.getD 5 0#u32)
  change PRep sp6 s0p6 rp6 (rounds (fun r => partialRound (internalC r)) 6 z5) at hpp6
  have hic6 := table_idxK poseidon2.baby_bear.w24.INTERNAL 6#usize 6 0#u32 rfl (by decide)
  obtain ⟨s0p7, rp7, sp7, hps6, hpp7⟩ := partial_step_rep hpp6 (poseidon2.baby_bear.w24.INTERNAL.val.getD 6 0#u32)
  change PRep sp7 s0p7 rp7 (rounds (fun r => partialRound (internalC r)) 7 z5) at hpp7
  have hic7 := table_idxK poseidon2.baby_bear.w24.INTERNAL 7#usize 7 0#u32 rfl (by decide)
  obtain ⟨s0p8, rp8, sp8, hps7, hpp8⟩ := partial_step_rep hpp7 (poseidon2.baby_bear.w24.INTERNAL.val.getD 7 0#u32)
  change PRep sp8 s0p8 rp8 (rounds (fun r => partialRound (internalC r)) 8 z5) at hpp8
  have hic8 := table_idxK poseidon2.baby_bear.w24.INTERNAL 8#usize 8 0#u32 rfl (by decide)
  obtain ⟨s0p9, rp9, sp9, hps8, hpp9⟩ := partial_step_rep hpp8 (poseidon2.baby_bear.w24.INTERNAL.val.getD 8 0#u32)
  change PRep sp9 s0p9 rp9 (rounds (fun r => partialRound (internalC r)) 9 z5) at hpp9
  have hic9 := table_idxK poseidon2.baby_bear.w24.INTERNAL 9#usize 9 0#u32 rfl (by decide)
  obtain ⟨s0p10, rp10, sp10, hps9, hpp10⟩ := partial_step_rep hpp9 (poseidon2.baby_bear.w24.INTERNAL.val.getD 9 0#u32)
  change PRep sp10 s0p10 rp10 (rounds (fun r => partialRound (internalC r)) 10 z5) at hpp10
  have hic10 := table_idxK poseidon2.baby_bear.w24.INTERNAL 10#usize 10 0#u32 rfl (by decide)
  obtain ⟨s0p11, rp11, sp11, hps10, hpp11⟩ := partial_step_rep hpp10 (poseidon2.baby_bear.w24.INTERNAL.val.getD 10 0#u32)
  change PRep sp11 s0p11 rp11 (rounds (fun r => partialRound (internalC r)) 11 z5) at hpp11
  have hic11 := table_idxK poseidon2.baby_bear.w24.INTERNAL 11#usize 11 0#u32 rfl (by decide)
  obtain ⟨s0p12, rp12, sp12, hps11, hpp12⟩ := partial_step_rep hpp11 (poseidon2.baby_bear.w24.INTERNAL.val.getD 11 0#u32)
  change PRep sp12 s0p12 rp12 (rounds (fun r => partialRound (internalC r)) 12 z5) at hpp12
  have hic12 := table_idxK poseidon2.baby_bear.w24.INTERNAL 12#usize 12 0#u32 rfl (by decide)
  obtain ⟨s0p13, rp13, sp13, hps12, hpp13⟩ := partial_step_rep hpp12 (poseidon2.baby_bear.w24.INTERNAL.val.getD 12 0#u32)
  change PRep sp13 s0p13 rp13 (rounds (fun r => partialRound (internalC r)) 13 z5) at hpp13
  have hic13 := table_idxK poseidon2.baby_bear.w24.INTERNAL 13#usize 13 0#u32 rfl (by decide)
  obtain ⟨s0p14, rp14, sp14, hps13, hpp14⟩ := partial_step_rep hpp13 (poseidon2.baby_bear.w24.INTERNAL.val.getD 13 0#u32)
  change PRep sp14 s0p14 rp14 (rounds (fun r => partialRound (internalC r)) 14 z5) at hpp14
  have hic14 := table_idxK poseidon2.baby_bear.w24.INTERNAL 14#usize 14 0#u32 rfl (by decide)
  obtain ⟨s0p15, rp15, sp15, hps14, hpp15⟩ := partial_step_rep hpp14 (poseidon2.baby_bear.w24.INTERNAL.val.getD 14 0#u32)
  change PRep sp15 s0p15 rp15 (rounds (fun r => partialRound (internalC r)) 15 z5) at hpp15
  have hic15 := table_idxK poseidon2.baby_bear.w24.INTERNAL 15#usize 15 0#u32 rfl (by decide)
  obtain ⟨s0p16, rp16, sp16, hps15, hpp16⟩ := partial_step_rep hpp15 (poseidon2.baby_bear.w24.INTERNAL.val.getD 15 0#u32)
  change PRep sp16 s0p16 rp16 (rounds (fun r => partialRound (internalC r)) 16 z5) at hpp16
  have hic16 := table_idxK poseidon2.baby_bear.w24.INTERNAL 16#usize 16 0#u32 rfl (by decide)
  obtain ⟨s0p17, rp17, sp17, hps16, hpp17⟩ := partial_step_rep hpp16 (poseidon2.baby_bear.w24.INTERNAL.val.getD 16 0#u32)
  change PRep sp17 s0p17 rp17 (rounds (fun r => partialRound (internalC r)) 17 z5) at hpp17
  have hic17 := table_idxK poseidon2.baby_bear.w24.INTERNAL 17#usize 17 0#u32 rfl (by decide)
  obtain ⟨s0p18, rp18, sp18, hps17, hpp18⟩ := partial_step_rep hpp17 (poseidon2.baby_bear.w24.INTERNAL.val.getD 17 0#u32)
  change PRep sp18 s0p18 rp18 (rounds (fun r => partialRound (internalC r)) 18 z5) at hpp18
  have hic18 := table_idxK poseidon2.baby_bear.w24.INTERNAL 18#usize 18 0#u32 rfl (by decide)
  obtain ⟨s0p19, rp19, sp19, hps18, hpp19⟩ := partial_step_rep hpp18 (poseidon2.baby_bear.w24.INTERNAL.val.getD 18 0#u32)
  change PRep sp19 s0p19 rp19 (rounds (fun r => partialRound (internalC r)) 19 z5) at hpp19
  have hic19 := table_idxK poseidon2.baby_bear.w24.INTERNAL 19#usize 19 0#u32 rfl (by decide)
  obtain ⟨s0p20, rp20, sp20, hps19, hpp20⟩ := partial_step_rep hpp19 (poseidon2.baby_bear.w24.INTERNAL.val.getD 19 0#u32)
  change PRep sp20 s0p20 rp20 (rounds (fun r => partialRound (internalC r)) 20 z5) at hpp20
  let s10 := sp20; let s01 := s0p20; let rest1 := rp20
  have hp10 : PRep s10 s01 rest1 (rounds (fun r => partialRound (internalC r)) 20 z5) := hpp20
  try dsimp only at hp10
  obtain ⟨s11, hlp, R11, B11⟩ := last_partial_and_final0_blocks_rep hp10
  have R11' : Rep s11 (blockN (fun k => (rounds (fun i => fullRound (finalC i)) 0 (rounds (fun r => partialRound (internalC r)) 21 z5) k + finalC 0 k) ^ 7)) := R11
  generalize rounds (fun r => partialRound (internalC r)) 21 z5 = zp at R11' ⊢
  obtain ⟨s12, s13, hm5, hf_f1, R13, B13⟩ := full_step_rounds (stepC := finalC) 0 (poseidon2.baby_bear.w24.FINAL.val.getD 1 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B11 R11'
  obtain ⟨s14, s15, hm6, hf_f2, R15, B15⟩ := full_step_rounds (stepC := finalC) 1 (poseidon2.baby_bear.w24.FINAL.val.getD 2 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B13 R13
  obtain ⟨s16, s17, hm7, hf_f3, R17, B17⟩ := full_step_rounds (stepC := finalC) 2 (poseidon2.baby_bear.w24.FINAL.val.getD 3 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B15 R15
  refine ⟨s17, ?_, R17, B17⟩
  unfold poseidon2.baby_bear.w24.permute_lanes
  rw [hm1, bind_ok, hi0, bind_ok, hf_i0, bind_ok,
      hm2, bind_ok, hi1, bind_ok, hf_i1, bind_ok,
      hm3, bind_ok, hi2, bind_ok, hf_i2, bind_ok,
      hm4, bind_ok, hi3, bind_ok, hf_i3, bind_ok,
      hcp, bind_ok_pair2]
  rw [hic0, bind_ok, hps0, bind_ok_pair2]
  rw [hic1, bind_ok, hps1, bind_ok_pair2]
  rw [hic2, bind_ok, hps2, bind_ok_pair2]
  rw [hic3, bind_ok, hps3, bind_ok_pair2]
  rw [hic4, bind_ok, hps4, bind_ok_pair2]
  rw [hic5, bind_ok, hps5, bind_ok_pair2]
  rw [hic6, bind_ok, hps6, bind_ok_pair2]
  rw [hic7, bind_ok, hps7, bind_ok_pair2]
  rw [hic8, bind_ok, hps8, bind_ok_pair2]
  rw [hic9, bind_ok, hps9, bind_ok_pair2]
  rw [hic10, bind_ok, hps10, bind_ok_pair2]
  rw [hic11, bind_ok, hps11, bind_ok_pair2]
  rw [hic12, bind_ok, hps12, bind_ok_pair2]
  rw [hic13, bind_ok, hps13, bind_ok_pair2]
  rw [hic14, bind_ok, hps14, bind_ok_pair2]
  rw [hic15, bind_ok, hps15, bind_ok_pair2]
  rw [hic16, bind_ok, hps16, bind_ok_pair2]
  rw [hic17, bind_ok, hps17, bind_ok_pair2]
  rw [hic18, bind_ok, hps18, bind_ok_pair2]
  rw [hic19, bind_ok, hps19, bind_ok_pair2]
  rw [hlp, bind_ok, hm5, bind_ok, hf1, bind_ok, hf_f1, bind_ok,
      hm6, bind_ok, hf2, bind_ok, hf_f2, bind_ok,
      hm7, bind_ok, hf3, bind_ok, hf_f3]

/-! ## The public function -/

/-- **`baby_bear::poseidon2::w24::permute` is Poseidon2.** On every state whose elements are below `p` (which the `BabyBear` type
guarantees), the Rust returns without panicking, every output is below `p`, and the output is the
specification's permutation of the input. -/
theorem permute_correct (st : State) (hB : ∀ k < 24, con st k < p) :
    ∃ out : State, poseidon2.baby_bear.w24.permute st = .ok out ∧ (∀ k < 24, con out k < p) ∧
      ∀ k < 24, (con out k : F) = permutation (fun j => (con st j : F)) k := by
  have hp : p = 2013265921 := rfl
  obtain ⟨s1, h1, v1⟩ := init_blocks_ok st (Array.repeat 24#usize 0#u64) hB
  have Bs1 : ∀ k < 24, lane s1 k < 7 * p := fun k hk => by rw [v1 k hk]; exact blockN_bound hB k hk
  have Rs1 : Rep s1 (blockN (fun j => (con st j : F))) := fun k hk => by
    rw [v1 k hk]; exact blockN_cast (fun _ _ => rfl) k hk
  obtain ⟨s2, h2, R2, B2⟩ := permute_lanes_rep Bs1 Rs1
  obtain ⟨out, h3, v3⟩ := cols_to_state_ok s2 st (fun k hk => by have := B2 k hk; omega)
  refine ⟨out, ?_, fun k hk => by rw [v3 k hk]; exact Nat.mod_lt _ (by decide), fun k hk => ?_⟩
  · unfold poseidon2.baby_bear.w24.permute
    simp only [h1, h2, h3, bind_ok]
  · rw [v3 k hk, cast_mod]
    exact columnsN_cast R2 k hk

/-! ## Compression and hashing -/

/-- Entry `k` of an array of `u32`, zero past the end. -/
def cv {n : Usize} (a : Array U32 n) (k : ℕ) : ℕ := (a.val.getD k 0#u32).val

theorem cv_len {n : Usize} (a : Array U32 n) : a.val.length = n.val := by
  have h := a.property; simpa using h

theorem getD_set (l : List U32) (i k : ℕ) (x : U32) (hi : i < l.length) :
    (l.set i x).getD k 0#u32 = if k = i then x else l.getD k 0#u32 := by
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hi), List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem cv_upd {n : Usize} (a : Array U32 n) (i : Usize) (v : U32) (h : i.val < n.val) :
    ∃ a' : Array U32 n, Array.update a i v = .ok a' ∧ ∀ k, cv a' k = if k = i.val then v.val else cv a k := by
  obtain ⟨a', h1, h2⟩ := update_ok a i v h
  refine ⟨a', h1, fun k => ?_⟩
  unfold cv
  rw [h2, getD_set _ _ _ _ (by rw [cv_len]; exact h)]
  split_ifs <;> rfl

theorem cv_set {n : Usize} (a : Array U32 n) (i : Usize) (v : U32) (h : i.val < n.val) (k : ℕ) :
    cv (Aeneas.Std.Array.set a i v) k = if k = i.val then v.val else cv a k := by
  unfold cv
  rw [Aeneas.Std.Array.set_val_eq, getD_set _ _ _ _ (by rw [cv_len]; exact h)]
  split_ifs <;> rfl

theorem cv_idx {n : Usize} (a : Array U32 n) (i : Usize) (h : i.val < n.val) :
    ∃ x : U32, Array.index_usize a i = .ok x ∧ x.val = cv a i.val := by
  refine ⟨_, index_ok a i h, ?_⟩
  unfold cv
  rw [List.getD_eq_getElem]

theorem cv_ge {n : Usize} (a : Array U32 n) (k : ℕ) (h : n.val ≤ k) : cv a k = 0 := by
  unfold cv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [cv_len]; exact h)]
  rfl

theorem zero_val : (solmath_fields.baby_bear.BabyBear.ZERO : U32).val = 0 := by unfold solmath_fields.baby_bear.BabyBear.ZERO; rfl

theorem cv_repeat (n : Usize) (k : ℕ) : cv (Array.repeat n solmath_fields.baby_bear.BabyBear.ZERO) k = 0 := by
  unfold cv
  rw [Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs
  · exact zero_val
  · rfl

theorem digest8 : poseidon2.baby_bear.w24.DIGEST.val = 8 := by unfold poseidon2.baby_bear.w24.DIGEST; rfl

theorem rate_val : poseidon2.baby_bear.w24.RATE.val = 16 := by unfold poseidon2.baby_bear.w24.RATE; rfl

theorem digest_ok (st : Array solmath_fields.baby_bear.BabyBear 24#usize) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize, poseidon2.baby_bear.w24.digest st = .ok out ∧ ∀ k < 8, cv out k = cv st k := by
  unfold poseidon2.baby_bear.w24.digest
  obtain ⟨x0, h0, v0⟩ := cv_idx st 0#usize (by decide)
  obtain ⟨x1, h1, v1⟩ := cv_idx st 1#usize (by decide)
  obtain ⟨x2, h2, v2⟩ := cv_idx st 2#usize (by decide)
  obtain ⟨x3, h3, v3⟩ := cv_idx st 3#usize (by decide)
  obtain ⟨x4, h4, v4⟩ := cv_idx st 4#usize (by decide)
  obtain ⟨x5, h5, v5⟩ := cv_idx st 5#usize (by decide)
  obtain ⟨x6, h6, v6⟩ := cv_idx st 6#usize (by decide)
  obtain ⟨x7, h7, v7⟩ := cv_idx st 7#usize (by decide)
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, bind_ok]
  refine ⟨_, rfl, fun k hk => ?_⟩
  interval_cases k
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · exact v4
  · exact v5
  · exact v6
  · exact v7

/-- The lanes the compression loop writes: `left`, then `right`, then zeros. -/
def loopIn (left right : Array solmath_fields.baby_bear.BabyBear 8#usize) (k : ℕ) : ℕ :=
  if k < 8 then cv left k else if k < 16 then cv right (k - 8) else 0

theorem compress_loop_ok (left right : Array solmath_fields.baby_bear.BabyBear 8#usize) :
    ∃ st, poseidon2.baby_bear.w24.compress_loop left right (Array.repeat 24#usize solmath_fields.baby_bear.BabyBear.ZERO) 0#usize = .ok st ∧
      ∀ k, cv st k = loopIn left right k := by
  unfold poseidon2.baby_bear.w24.compress_loop
  refine loop_spec (fun (x : Array solmath_fields.baby_bear.BabyBear 24#usize × Usize) => poseidon2.baby_bear.w24.compress_loop.body left right x.1 x.2)
    (fun n x => x.2.val + n = 8 ∧ ∀ k, cv x.1 k =
      if k < x.2.val then cv left k else if 8 ≤ k ∧ k < 8 + x.2.val then cv right (k - 8) else 0)
    (fun st => ∀ k, cv st k = loopIn left right k) ?_ ?_ 8
    (Array.repeat 24#usize solmath_fields.baby_bear.BabyBear.ZERO, 0#usize) ⟨rfl, fun k => ?_⟩
  · rintro n ⟨u, i⟩ ⟨hn, hu⟩
    dsimp only at hn hu ⊢
    have hi : i.val < 8 := by omega
    have hD : i < poseidon2.baby_bear.w24.DIGEST := by change i.val < poseidon2.baby_bear.w24.DIGEST.val; rw [digest8]; exact hi
    have e8 : (core.num.Usize.wrapping_add i poseidon2.baby_bear.w24.DIGEST).val = i.val + 8 := by
      rw [addU (by rw [digest8]; omega), digest8]
    have e1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := addU (by change i.val + 1 < _; omega)
    unfold poseidon2.baby_bear.w24.compress_loop.body
    obtain ⟨a, ha, va⟩ := cv_idx left i hi
    obtain ⟨u1, h1, w1⟩ := cv_upd u i a (by change i.val < 24; omega)
    obtain ⟨b, hb, vb⟩ := cv_idx right i hi
    obtain ⟨u2, h2, w2⟩ := cv_upd u1 (core.num.Usize.wrapping_add i poseidon2.baby_bear.w24.DIGEST) b
      (by rw [e8]; change i.val + 8 < 24; omega)
    simp only [hD, ↓reduceIte, ha, h1, hb, h2, lift, bind_ok]
    refine ⟨_, rfl, by dsimp only; rw [e1]; omega, fun k => ?_⟩
    dsimp only
    rw [w2, w1, e8, hu k, e1, va, vb]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · rintro ⟨u, i⟩ ⟨hn, hu⟩
    dsimp only at hn hu ⊢
    have hD : ¬ i < poseidon2.baby_bear.w24.DIGEST := by change ¬ i.val < poseidon2.baby_bear.w24.DIGEST.val; rw [digest8]; omega
    unfold poseidon2.baby_bear.w24.compress_loop.body
    simp only [hD, ↓reduceIte]
    refine ⟨u, rfl, fun k => ?_⟩
    rw [hu k]
    unfold loopIn
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · rw [cv_repeat]
    have z : (0#usize : Usize).val = 0 := rfl
    simp [z]

/-! ### The sponge -/

/-- The lanes of a state as field elements (zero past the end). -/
def stF (st : Array U32 24#usize) : ℕ → F := fun j => (cv st j : F)

/-- The permutation, extended by zero past the last lane. -/
def perm (z : ℕ → F) : ℕ → F := fun j => if j < 24 then permutation z j else 0

/-- Add a chunk of input to the first lanes. -/
def absorb (z : ℕ → F) (c : List F) : ℕ → F := fun j => if j < c.length then z j + c.getD j 0 else z j

/-- Absorb `16` inputs at a time, permuting after each chunk. -/
def sponge (z : ℕ → F) (xs : List F) : ℕ → F :=
  if h : xs = [] then z else sponge (perm (absorb z (xs.take 16))) (xs.drop 16)
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  have : 0 < xs.length := List.length_pos_of_ne_nil h
  omega

theorem sponge_nil (z : ℕ → F) : sponge z [] = z := by
  rw [sponge]; simp

theorem sponge_cons (z : ℕ → F) (xs : List F) (h : xs ≠ []) :
    sponge z xs = sponge (perm (absorb z (xs.take 16))) (xs.drop 16) := by
  rw [sponge, dif_neg h]

/-- **The hash.** The domain goes in lane `16` and the input length in lane `16 + 1`; an empty input
is permuted once, a non-empty input goes through the sponge; the digest is lanes `0..7`. -/
def hashState (domain : ℕ) (xs : List F) : ℕ → F :=
  let z0 : ℕ → F := fun j =>
    if j = 16 then (domain : F) else if j = 16 + 1 then (xs.length : F) else 0
  if xs = [] then perm z0 else sponge z0 xs

/-- The input as field elements. -/
def xsF (input : Slice solmath_fields.baby_bear.BabyBear) : List F := input.val.map fun x => ((x : U32).val : F)

def xv (input : Slice solmath_fields.baby_bear.BabyBear) (i : ℕ) : ℕ := (input.val.getD i 0#u32).val

theorem xsF_len (input : Slice solmath_fields.baby_bear.BabyBear) : (xsF input).length = input.val.length := by
  unfold xsF; rw [List.length_map]

theorem chunk_len (input : Slice solmath_fields.baby_bear.BabyBear) (a : ℕ) :
    (((xsF input).drop a).take 16).length = min 16 (input.val.length - a) := by
  rw [List.length_take, List.length_drop, xsF_len]

theorem chunk_getD (input : Slice solmath_fields.baby_bear.BabyBear) (a j : ℕ) (h : a + j < input.val.length) (hj : j < 16) :
    (((xsF input).drop a).take 16).getD j 0 = (xv input (a + j) : F) := by
  unfold xsF xv
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj, List.getElem?_drop, List.getElem?_map,
    List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  rfl

theorem drop_chunk (xs : List F) (a : ℕ) :
    (xs.drop a).drop 16 = xs.drop (a + min 16 (xs.length - a)) := by
  rw [List.drop_drop]
  by_cases h : 16 ≤ xs.length - a
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

theorem sidx (input : Slice solmath_fields.baby_bear.BabyBear) (i : Usize) (h : i.val < input.val.length) :
    ∃ x : U32, Slice.index_usize input i = .ok x ∧ x.val = xv input i.val := by
  refine ⟨input.val[i.val]'h, ?_, ?_⟩
  · unfold Slice.index_usize
    rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  · unfold xv; rw [List.getD_eq_getElem]

theorem incU (a : Usize) (n : ℕ) (h : a.val < n) (hn : n ≤ Usize.max) :
    (core.num.Usize.wrapping_add a 1#usize).val = a.val + 1 := by
  rw [core.num.Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq] at hn
  rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
  have h1 : (1#usize : Usize).val = 1 := rfl
  have h2 : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  omega

theorem permute_stF (st : Array solmath_fields.baby_bear.BabyBear 24#usize) (hB : ∀ k < 24, cv st k < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 24#usize, poseidon2.baby_bear.w24.permute st = .ok out ∧ (∀ k < 24, cv out k < p) ∧
      stF out = perm (stF st) := by
  obtain ⟨out, h, B, R⟩ := permute_correct st hB
  refine ⟨out, h, B, funext fun j => ?_⟩
  unfold stF perm
  split_ifs with hj
  · exact R j hj
  · rw [cv_ge out j (by change 24 ≤ j; omega)]; simp

theorem absorb_loop_ok (input : Slice solmath_fields.baby_bear.BabyBear) (st : Array solmath_fields.baby_bear.BabyBear 24#usize) (a0 : Usize)
    (hB : ∀ k < 24, cv st k < p) (hx : ∀ i < input.val.length, xv input i < p) :
    ∃ st' a1, poseidon2.baby_bear.w24.hash_loop0_loop0 input st a0 0#usize = .ok (st', a1) ∧
      a1.val = a0.val + min 16 (input.val.length - a0.val) ∧ (∀ k < 24, cv st' k < p) ∧
      ∀ k, (cv st' k : F) = if k < min 16 (input.val.length - a0.val)
        then (cv st k : F) + (xv input (a0.val + k) : F) else (cv st k : F) := by
  have hmax := input.property
  unfold poseidon2.baby_bear.w24.hash_loop0_loop0
  obtain ⟨y, hy, Q⟩ := loop_spec
    (fun (x : Array solmath_fields.baby_bear.BabyBear 24#usize × Usize × Usize) => poseidon2.baby_bear.w24.hash_loop0_loop0.body input x.1 x.2.1 x.2.2)
    (fun n x => x.2.2.val + n = min 16 (input.val.length - a0.val) ∧ x.2.1.val = a0.val + x.2.2.val ∧
      (∀ k < 24, cv x.1 k < p) ∧
      ∀ k, (cv x.1 k : F) = if k < x.2.2.val then (cv st k : F) + (xv input (a0.val + k) : F) else (cv st k : F))
    (fun y => y.2.val = a0.val + min 16 (input.val.length - a0.val) ∧ (∀ k < 24, cv y.1 k < p) ∧
      ∀ k, (cv y.1 k : F) = if k < min 16 (input.val.length - a0.val)
        then (cv st k : F) + (xv input (a0.val + k) : F) else (cv st k : F))
    (by
      rintro n ⟨u, a, l⟩ ⟨hn, ha, hB', hV⟩
      dsimp only at hn ha hB' hV ⊢
      have hl : l.val < 16 := by omega
      have hal : a.val < input.val.length := by omega
      have hL : l < poseidon2.baby_bear.w24.RATE := by change l.val < poseidon2.baby_bear.w24.RATE.val; rw [rate_val]; exact hl
      have hA : a < Slice.len input := by change a.val < (Slice.len input).val; rw [Slice.len_val]; exact hal
      obtain ⟨x, hxi, vx⟩ := cv_idx u l (by change l.val < 24; omega)
      obtain ⟨z, hz, vz⟩ := sidx input a hal
      have Bx : x.val < p := by rw [vx]; exact hB' _ (by omega)
      have Bz : z.val < p := by rw [vz]; exact hx _ hal
      obtain ⟨r, hr, Br, vr⟩ := add_correct x z Bx Bz
      obtain ⟨u', hu', wu'⟩ := cv_upd u l r (by change l.val < 24; omega)
      have e1 : (core.num.Usize.wrapping_add l 1#usize).val = l.val + 1 := addU (by change l.val + 1 < _; omega)
      have e2 : (core.num.Usize.wrapping_add a 1#usize).val = a.val + 1 := incU a _ hal hmax
      unfold poseidon2.baby_bear.w24.hash_loop0_loop0.body
      simp only [hL, ↓reduceIte, hA, hxi, hz, baby_bear_add, hr, hu', lift, bind_ok]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [e1]; omega
      · dsimp only; rw [e2, e1, ha]; omega
      · intro k hk; dsimp only; rw [wu']; split_ifs
        · exact Br
        · exact hB' k hk
      · intro k; dsimp only; rw [wu', e1]
        split_ifs with h1 h2 h2
        · subst h1; rw [vr, vx, vz, ha, hV, if_neg (lt_irrefl _)]
        · omega
        · rw [hV k, if_pos (by omega)]
        · rw [hV k, if_neg (by omega)])
    (by
      rintro ⟨u, a, l⟩ ⟨hn, ha, hB', hV⟩
      dsimp only at hn ha hB' hV ⊢
      have hlm : l.val = min 16 (input.val.length - a0.val) := by omega
      refine ⟨(u, a), ?_, by dsimp only; omega, hB', fun k => by rw [hV k, hlm]⟩
      unfold poseidon2.baby_bear.w24.hash_loop0_loop0.body
      by_cases hl : l.val < 16
      · have hL : l < poseidon2.baby_bear.w24.RATE := by change l.val < poseidon2.baby_bear.w24.RATE.val; rw [rate_val]; exact hl
        have hA : ¬ a < Slice.len input := by
          change ¬ a.val < (Slice.len input).val; rw [Slice.len_val]; simp only [Slice.length]; omega
        simp only [hL, ↓reduceIte, hA]
      · have hL : ¬ l < poseidon2.baby_bear.w24.RATE := by change ¬ l.val < poseidon2.baby_bear.w24.RATE.val; rw [rate_val]; exact hl
        simp only [hL, ↓reduceIte])
    (min 16 (input.val.length - a0.val)) (st, a0, 0#usize)
    ⟨Nat.zero_add _, (Nat.add_zero _).symm, hB, fun k => (if_neg (Nat.not_lt_zero k)).symm⟩
  exact ⟨y.1, y.2, hy, Q.1, Q.2.1, Q.2.2⟩

theorem sponge_loop_ok (input : Slice solmath_fields.baby_bear.BabyBear) (st : Array solmath_fields.baby_bear.BabyBear 24#usize) (hB : ∀ k < 24, cv st k < p)
    (hx : ∀ i < input.val.length, xv input i < p) :
    ∃ st', poseidon2.baby_bear.w24.hash_loop0 input st 0#usize = .ok st' ∧ (∀ k < 24, cv st' k < p) ∧
      stF st' = sponge (stF st) (xsF input) := by
  unfold poseidon2.baby_bear.w24.hash_loop0
  refine loop_spec (fun (x : Array solmath_fields.baby_bear.BabyBear 24#usize × Usize) => poseidon2.baby_bear.w24.hash_loop0.body input x.1 x.2)
    (fun n x => x.2.val ≤ input.val.length ∧ n = (input.val.length - x.2.val + (16 - 1)) / 16 ∧
      (∀ k < 24, cv x.1 k < p) ∧ sponge (stF x.1) ((xsF input).drop x.2.val) = sponge (stF st) (xsF input))
    (fun st' => (∀ k < 24, cv st' k < p) ∧ stF st' = sponge (stF st) (xsF input)) ?_ ?_
    ((input.val.length + (16 - 1)) / 16) (st, 0#usize) ⟨Nat.zero_le _, rfl, hB, rfl⟩
  · rintro n ⟨u, a⟩ ⟨ha, hn, hB', hS⟩
    dsimp only at ha hn hB' hS ⊢
    have hlt : a.val < input.val.length := by omega
    obtain ⟨u1, a1, h1, e1, B1, V1⟩ := absorb_loop_ok input u a hB' hx
    obtain ⟨u2, h2, B2, R2⟩ := permute_stF u1 B1
    have hc : a < Slice.len input := by change a.val < (Slice.len input).val; rw [Slice.len_val]; exact hlt
    refine ⟨(u2, a1), ?_, ?_, ?_, B2, ?_⟩
    · unfold poseidon2.baby_bear.w24.hash_loop0.body
      simp [hc, h1, h2]
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      have hne : (xsF input).drop a.val ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_drop, xsF_len] at this
        simp at this; omega
      have hA : absorb (stF u) (((xsF input).drop a.val).take 16) = stF u1 := by
        funext j
        unfold absorb stF
        rw [V1 j, chunk_len]
        split_ifs with hj
        · rw [chunk_getD input a.val j (by omega) (by omega)]
        · rfl
      rw [← hS, R2, sponge_cons _ _ hne, hA, drop_chunk, xsF_len, e1]
  · rintro ⟨u, a⟩ ⟨ha, hn, hB', hS⟩
    dsimp only at ha hn hB' hS ⊢
    have he : a.val = input.val.length := by omega
    have hc : ¬ a < Slice.len input := by
      change ¬ a.val < (Slice.len input).val; rw [Slice.len_val]; simp only [Slice.length]; omega
    refine ⟨u, ?_, hB', ?_⟩
    · unfold poseidon2.baby_bear.w24.hash_loop0.body; simp only [hc, ↓reduceIte]
    · rw [← hS, he, List.drop_eq_nil_of_le (by rw [xsF_len]), sponge_nil]

theorem cast_len (input : Slice solmath_fields.baby_bear.BabyBear) : (UScalar.cast .U64 (Slice.len input)).val = input.val.length := by
  have h := input.property
  rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq] at h
  have hb : (Slice.len input).val < 2 ^ UScalarTy.U64.numBits := by
    rw [Slice.len_val, UScalarTy.U64_numBits_eq]
    simp only [Slice.length]
    cases System.Platform.numBits_eq with
    | inl e => rw [e] at h; omega
    | inr e => rw [e] at h; omega
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hb, Slice.len_val]

/-- **`baby_bear::poseidon2::w24::hash` is the sponge.** For a canonical domain and canonical inputs, the Rust returns without
panicking, every output is below `p`, and the output is lanes `0..7` of `hashState`. -/
theorem hash_correct (domain : solmath_fields.baby_bear.BabyBear) (input : Slice solmath_fields.baby_bear.BabyBear) (hd : (domain : U32).val < p)
    (hx : ∀ i < input.val.length, xv input i < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize, poseidon2.baby_bear.w24.hash domain input = .ok out ∧ (∀ k < 8, cv out k < p) ∧
      ∀ k < 8, (cv out k : F) = hashState (domain : U32).val (xsF input) k := by
  obtain ⟨st1, h1, w1⟩ := cv_upd (Array.repeat 24#usize solmath_fields.baby_bear.BabyBear.ZERO) poseidon2.baby_bear.w24.RATE domain
    (by rw [rate_val]; decide)
  obtain ⟨bb, hb, Bbb, vbb⟩ := reduce_correct (UScalar.cast .U64 (Slice.len input))
  rw [cast_len] at vbb
  have e2 : (Std.Usize.wrapping_add poseidon2.baby_bear.w24.RATE 1#usize).val = 16 + 1 := by
    rw [Usize.wrapping_add_val_eq, rate_val]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (show 16 + 1 < 2 ^ 32 by decide) sizeU)
  have hI := index_ok st1 (Std.Usize.wrapping_add poseidon2.baby_bear.w24.RATE 1#usize) (by rw [e2]; decide)
  unfold poseidon2.baby_bear.w24.hash
  simp only [h1, baby_bear_reduce, hb, lift, bind_ok, Array.index_mut_usize, hI]
  have hst : ∀ j, cv (Aeneas.Std.Array.set st1 (Std.Usize.wrapping_add poseidon2.baby_bear.w24.RATE 1#usize) bb) j =
      if j = 16 + 1 then bb.val else if j = 16 then (domain : U32).val else 0 := by
    intro j
    rw [cv_set _ _ _ (by rw [e2]; decide), e2, w1, rate_val, cv_repeat]
  generalize hS2 : Aeneas.Std.Array.set st1 (Std.Usize.wrapping_add poseidon2.baby_bear.w24.RATE 1#usize) bb = st2 at hst
  have v2 : stF st2 = fun j =>
      if j = 16 then ((domain : U32).val : F) else if j = 16 + 1 then ((xsF input).length : F) else 0 := by
    funext j
    unfold stF
    rw [hst j, xsF_len]
    split_ifs <;> first | omega | simp [vbb, cast_mod]
  have B2 : ∀ k < 24, cv st2 k < p := fun k _ => by
    rw [hst k]
    split_ifs
    · exact Bbb
    · exact hd
    · decide
  by_cases hE : input.val.length = 0
  · have hnil : xsF input = [] := List.eq_nil_of_length_eq_zero (by rw [xsF_len]; exact hE)
    obtain ⟨st3, h3, B3, R3⟩ := permute_stF st2 B2
    obtain ⟨st4, h4, B4, R4⟩ := sponge_loop_ok input st3 B3 hx
    obtain ⟨out, h5, v5⟩ := digest_ok st4
    refine ⟨out, ?_, fun k hk => by rw [v5 k hk]; exact B4 k (by omega), fun k hk => ?_⟩
    · simp [Slice.length, hE, hS2, h3, h4, h5]
    · rw [v5 k hk]
      change stF st4 k = _
      rw [R4, show sponge (stF st3) (xsF input) = stF st3 by rw [hnil, sponge_nil], R3, v2]
      unfold hashState
      rw [if_pos hnil]
  · have hnn : xsF input ≠ [] := fun h => hE (by rw [← xsF_len, h]; rfl)
    obtain ⟨st4, h4, B4, R4⟩ := sponge_loop_ok input st2 B2 hx
    obtain ⟨out, h5, v5⟩ := digest_ok st4
    refine ⟨out, ?_, fun k hk => by rw [v5 k hk]; exact B4 k (by omega), fun k hk => ?_⟩
    · simp [Slice.length, hE, hS2, h4, h5]
    · rw [v5 k hk]
      change stF st4 k = _
      rw [R4, v2]
      unfold hashState
      rw [if_neg hnn]

/-- The state `compress` permutes: `left`, `right`, zeros, and the domain in the last lane. -/
def compressIn (domain : solmath_fields.baby_bear.BabyBear) (left right : Array solmath_fields.baby_bear.BabyBear 8#usize) (k : ℕ) : ℕ :=
  if k = 23 then (domain : U32).val else loopIn left right k

/-- **`baby_bear::poseidon2::w24::compress` is `permute(left || right || 0 || .. || domain)[..8]`.** For canonical inputs the Rust
returns without panicking, every output is below `p`, and the output is lanes `0..7` of the specification's
permutation. -/
theorem compress_correct (domain : solmath_fields.baby_bear.BabyBear) (left right : Array solmath_fields.baby_bear.BabyBear 8#usize) (hd : (domain : U32).val < p)
    (hl : ∀ k < 8, cv left k < p) (hr : ∀ k < 8, cv right k < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize, poseidon2.baby_bear.w24.compress domain left right = .ok out ∧ (∀ k < 8, cv out k < p) ∧
      ∀ k < 8, (cv out k : F) = permutation (fun j => (compressIn domain left right j : F)) k := by
  obtain ⟨st1, h1, v1⟩ := compress_loop_ok left right
  obtain ⟨st2, h2, w2⟩ := cv_upd st1 23#usize domain (by decide)
  have v2 : ∀ k, cv st2 k = compressIn domain left right k := fun k => by
    rw [w2, v1]; rfl
  have B : ∀ k < 24, con st2 k < p := fun k _ => by
    change cv st2 k < p
    rw [v2 k]; unfold compressIn loopIn; split_ifs <;> first | exact hd | exact hl _ (by assumption) | exact hr _ (by omega) | decide
  obtain ⟨st3, h3, B3, R3⟩ := permute_correct st2 B
  obtain ⟨out, h4, v4⟩ := digest_ok st3
  refine ⟨out, ?_, fun k hk => by rw [v4 k hk]; exact B3 k (by omega), fun k hk => ?_⟩
  · unfold poseidon2.baby_bear.w24.compress
    simp only [h1, h2, h3, h4, bind_ok]
  · rw [v4 k hk]
    have e : (fun j => (con st2 j : F)) = fun j => (compressIn domain left right j : F) := funext fun j => by
      change ((cv st2 j : ℕ) : F) = _; rw [v2 j]
    have := R3 k (by omega)
    rw [e] at this
    exact this

/-! ### Merkle tree operations (`baby_bear::poseidon2::w24::merkle`) -/

/-- Two-to-one node compression specification for width-24 BabyBear Poseidon2 (`NODE_DOMAIN = 2`). -/
def merkleNodeSpec (l r : ℕ → F) : ℕ → F :=
  permutation fun j => if j = 23 then (2 : F) else if j < 8 then l j else if j < 16 then r (j - 8) else 0

/-- Mathematical Merkle root obtained by folding `cur` upward along `path` using the low bits of `idx`. -/
def merkleRootSpec (nodeFn : (ℕ → F) → (ℕ → F) → ℕ → F) :
    (ℕ → F) → ℕ → List (ℕ → F) → ℕ → F
  | cur, _, [] => cur
  | cur, idx, sib :: rest =>
    let next := if idx % 2 = 1 then nodeFn sib cur else nodeFn cur sib
    merkleRootSpec nodeFn next (idx / 2) rest

private theorem u64_and_one_val (x : U64) : (x &&& 1#u64).val = x.val % 2 := by
  have h : (x &&& 1#u64).val = x.val &&& (1#u64).val := by
    change (BitVec.and x.bv (1#u64).bv).toNat = _
    exact BitVec.toNat_and _ _
  rw [h]; change x.val &&& 1 = x.val % 2; exact Nat.and_one_is_mod x.val

private theorem u64_shr_val (x : U64) (s : U32) (hs : s.val < 64) :
    (U64.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  simp only [U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, UScalarTy.U64_numBits_eq]
  change (x.bv >>> (s.val % 64)).toNat = x.bv.toNat / 2 ^ s.val
  rw [Nat.mod_eq_of_lt hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem cast_usize_u32 (x : Usize) (hx : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hx

private theorem merkle_slice_idx (path : Slice (Array solmath_fields.baby_bear.BabyBear 8#usize)) (i : Usize) (h : i.val < path.val.length) :
    Slice.index_usize path i = .ok (path.val.getD i.val (Array.repeat 8#usize 0#u32)) := by
  unfold Slice.index_usize
  have h1 : path[i]? = some (path.val.getD i.val (Array.repeat 8#usize 0#u32)) := by
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rw [h1]

private theorem merkleNodeSpec_congr {l1 l2 r1 r2 : ℕ → F}
    (hl : ∀ k < 8, l1 k = l2 k) (hr : ∀ k < 8, r1 k = r2 k) :
    merkleNodeSpec l1 r1 = merkleNodeSpec l2 r2 := by
  unfold merkleNodeSpec; congr 1; funext j
  split_ifs with h23 h1 h2
  · rfl
  · exact hl j h1
  · exact hr (j - 8) (by omega)
  · rfl

private theorem merkleRootSpec_congr (m : ℕ) (rest : List (ℕ → F)) {f g : ℕ → F}
    (hfg : ∀ j < 8, f j = g j) :
    ∀ j < 8, merkleRootSpec merkleNodeSpec f m rest j = merkleRootSpec merkleNodeSpec g m rest j := by
  induction rest generalizing m f g with
  | nil => intro j hj; exact hfg j hj
  | cons s rs ih =>
    intro j hj
    unfold merkleRootSpec
    split_ifs
    · exact ih (m / 2) (fun r _ => congrFun (merkleNodeSpec_congr (fun _ _ => rfl) hfg) r) j hj
    · exact ih (m / 2) (fun r _ => congrFun (merkleNodeSpec_congr hfg (fun _ _ => rfl)) r) j hj

/-- **`baby_bear::poseidon2::w24::merkle::leaf`** delegates directly to `w24::hash`. -/
theorem merkle_leaf_correct (domain : solmath_fields.baby_bear.BabyBear) (input : Slice solmath_fields.baby_bear.BabyBear)
    (hd : (domain : U32).val < p) (hx : ∀ i < input.val.length, xv input i < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize, poseidon2.baby_bear.w24.merkle.leaf domain input = .ok out ∧
      (∀ k < 8, cv out k < p) ∧
      ∀ k < 8, (cv out k : F) = hashState (domain : U32).val (xsF input) k := by
  unfold poseidon2.baby_bear.w24.merkle.leaf
  exact hash_correct domain input hd hx

/-- **`baby_bear::poseidon2::w24::merkle::node`** compresses with `NODE_DOMAIN = 2`. -/
theorem merkle_node_correct (left right : Array solmath_fields.baby_bear.BabyBear 8#usize)
    (hl : ∀ k < 8, cv left k < p) (hr : ∀ k < 8, cv right k < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize, poseidon2.baby_bear.w24.merkle.node left right = .ok out ∧
      (∀ k < 8, cv out k < p) ∧
      ∀ k < 8, (cv out k : F) = merkleNodeSpec (fun j => (cv left j : F)) (fun j => (cv right j : F)) k := by
  unfold poseidon2.baby_bear.w24.merkle.node poseidon2.baby_bear.w24.merkle.NODE_DOMAIN
  rw [baby_bear_reduce]
  obtain ⟨d2, hd2, hB2, hV2⟩ := reduce_correct 2#u64
  have hv2 : d2.val = 2 := by rw [hV2]; decide
  rw [hd2, bind_ok]
  obtain ⟨out, hok, hcan, hval⟩ := compress_correct d2 left right hB2 hl hr
  refine ⟨out, hok, hcan, fun k hk => (hval k hk).trans ?_⟩
  unfold merkleNodeSpec; congr 1; funext j; unfold compressIn loopIn; split_ifs <;> simp [hv2]

/-- **`baby_bear::poseidon2::w24::merkle::root_from_path`** folds `leaf_digest` along `path` using the bits of `index`. -/
theorem merkle_root_from_path_correct
    (leaf_digest : Array solmath_fields.baby_bear.BabyBear 8#usize) (index : U64) (path : Slice (Array solmath_fields.baby_bear.BabyBear 8#usize))
    (hleaf : ∀ k < 8, cv leaf_digest k < p)
    (hpath : ∀ j < path.val.length, ∀ k < 8, cv (path.val.getD j (Array.repeat 8#usize 0#u32)) k < p) :
    ∃ out : Array solmath_fields.baby_bear.BabyBear 8#usize,
      poseidon2.baby_bear.w24.merkle.root_from_path leaf_digest index path = .ok out ∧
      (∀ k < 8, cv out k < p) ∧
      ∀ k < 8, (cv out k : F) =
        merkleRootSpec merkleNodeSpec (fun m => (cv leaf_digest m : F)) index.val
          (path.val.map fun s m => (cv s m : F)) k := by
  let L := path.val.length
  let target : ℕ → F := merkleRootSpec merkleNodeSpec (fun m => (cv leaf_digest m : F)) index.val
    (path.val.map fun s m => (cv s m : F))
  have hL : (Slice.len path).val = L := by rw [Slice.len_val, Slice.length]
  have hLlt : L < UScalar.size .Usize := by
    have := (Slice.len path).hBounds; rw [← UScalar.size_def] at this; omega
  unfold poseidon2.baby_bear.w24.merkle.root_from_path poseidon2.baby_bear.w24.merkle.root_from_path_loop
  refine loop_spec (fun x => poseidon2.baby_bear.w24.merkle.root_from_path_loop.body path x.1 x.2.1 x.2.2)
    (fun n x => x.2.2.val + n = L ∧ (∀ k < 8, cv x.1 k < p) ∧
      ∀ k < 8, merkleRootSpec merkleNodeSpec (fun m => (cv x.1 m : F)) x.2.1.val
        ((path.val.drop x.2.2.val).map fun s m => (cv s m : F)) k = target k)
    (fun out => (∀ k < 8, cv out k < p) ∧ ∀ k < 8, (cv out k : F) = target k)
    ?_ ?_ L (leaf_digest, index, 0#usize) ⟨by simp, hleaf, fun k _ => by simp [target]⟩
  · rintro n ⟨cur, idx, i⟩ ⟨hn, hcur, hinv⟩
    dsimp only at hn hcur hinv ⊢
    have hilt : i.val < L := by omega
    have hlt : i < Slice.len path := by change i.val < (Slice.len path).val; rw [hL]; exact hilt
    have hdrop : path.val.drop i.val = path.val.getD i.val (Array.repeat 8#usize 0#u32) :: path.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hilt]; congr 1; exact (List.getD_eq_getElem _ _ hilt).symm
    have hsib := hpath i.val hilt
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [core.num.Usize.wrapping_add_val_eq]; have h1v : (1#usize).val = 1 := rfl; rw [h1v]
      exact Nat.mod_eq_of_lt (by omega)
    have hshr1 : (U64.wrapping_shr idx 1#u32).val = idx.val / 2 := by
      rw [u64_shr_val idx 1#u32 (by decide)]; rfl
    have hbit : ((idx &&& 1#u64) = 1#u64) ↔ idx.val % 2 = 1 := by
      constructor
      · intro h; have := congrArg UScalar.val h; rwa [u64_and_one_val] at this
      · intro h; apply UScalar.eq_of_val_eq; rw [u64_and_one_val]; exact h
    by_cases hb : (idx &&& 1#u64) = 1#u64
    · have hb1 : idx.val % 2 = 1 := hbit.mp hb
      obtain ⟨nxt, hnxt, hnxt_c, hnxt_v⟩ := merkle_node_correct (path.val.getD i.val (Array.repeat 8#usize 0#u32)) cur hsib hcur
      refine ⟨(nxt, U64.wrapping_shr idx 1#u32, core.num.Usize.wrapping_add i 1#usize), ?_, ?_, hnxt_c, ?_⟩
      · unfold poseidon2.baby_bear.w24.merkle.root_from_path_loop.body
        simp only [hlt, ↓reduceIte, lift, bind_ok, hb, merkle_slice_idx path i hilt, hnxt]
      · dsimp only; omega
      · intro k hk; dsimp only; rw [hshr1, hi1]
        rw [merkleRootSpec_congr (idx.val / 2) _ hnxt_v k hk]
        have := hinv k hk; rw [hdrop, List.map_cons, merkleRootSpec, ite_eq_left hb1] at this; exact this
    · have hb0 : idx.val % 2 ≠ 1 := fun h => hb (hbit.mpr h)
      obtain ⟨nxt, hnxt, hnxt_c, hnxt_v⟩ := merkle_node_correct cur (path.val.getD i.val (Array.repeat 8#usize 0#u32)) hcur hsib
      refine ⟨(nxt, U64.wrapping_shr idx 1#u32, core.num.Usize.wrapping_add i 1#usize), ?_, ?_, hnxt_c, ?_⟩
      · unfold poseidon2.baby_bear.w24.merkle.root_from_path_loop.body
        simp only [hlt, ↓reduceIte, lift, bind_ok, hb, merkle_slice_idx path i hilt, hnxt]
      · dsimp only; omega
      · intro k hk; dsimp only; rw [hshr1, hi1]
        rw [merkleRootSpec_congr (idx.val / 2) _ hnxt_v k hk]
        have := hinv k hk; rw [hdrop, List.map_cons, merkleRootSpec, ite_eq_right hb0] at this; exact this
  · rintro ⟨cur, idx, i⟩ ⟨hn, hcur, hinv⟩
    dsimp only at hn hcur hinv ⊢
    have hiL : i.val = L := by omega
    have hge : ¬ i < Slice.len path := by change ¬ i.val < (Slice.len path).val; rw [hL]; omega
    unfold poseidon2.baby_bear.w24.merkle.root_from_path_loop.body
    simp only [hge, ↓reduceIte]
    refine ⟨cur, rfl, hcur, fun k hk => ?_⟩
    have := hinv k hk; rw [hiL, List.drop_eq_nil_of_le (by omega), List.map_nil, merkleRootSpec] at this; exact this

private theorem digest8_eq_loop (body : Array solmath_fields.baby_bear.BabyBear 8#usize → Array solmath_fields.baby_bear.BabyBear 8#usize → Usize → Result (ControlFlow Usize Bool))
    (hbody : ∀ r c i, body r c i = poseidon2.baby_bear.w24.merkle.verify_path_loop0.body r c i)
    (root computed : Array solmath_fields.baby_bear.BabyBear 8#usize) :
    ∃ b : Bool, loop (body root computed) 0#usize = .ok b ∧
      (b = true ↔ ∀ k < 8, cv computed k = cv root k) := by
  have hd8 : poseidon2.baby_bear.w24.DIGEST.val = 8 := by unfold poseidon2.baby_bear.w24.DIGEST; rfl
  have aux : ∀ n (i : Usize), i.val + n = 8 →
      (∀ k < i.val, cv computed k = cv root k) →
      ∃ b : Bool, loop (body root computed) i = .ok b ∧
        (b = true ↔ ∀ k < 8, cv computed k = cv root k) := by
    intro n; induction n with
    | zero =>
      intro i hn hprev
      have hi : i.val = 8 := by omega
      have hge : ¬ i < poseidon2.baby_bear.w24.DIGEST := by change ¬ i.val < poseidon2.baby_bear.w24.DIGEST.val; rw [hd8]; omega
      refine ⟨true, ?_, ⟨fun _ k hk => hprev k (by omega), fun _ => rfl⟩⟩
      rw [loop.eq_1, hbody]; unfold poseidon2.baby_bear.w24.merkle.verify_path_loop0.body
      simp only [hge, ↓reduceIte, bind_ok]
    | succ n ih =>
      intro i hn hprev
      have hi : i.val < 8 := by omega
      have hlt : i < poseidon2.baby_bear.w24.DIGEST := by change i.val < poseidon2.baby_bear.w24.DIGEST.val; rw [hd8]; exact hi
      have hc : Array.index_usize computed i = .ok (computed.val.getD i.val 0#u32) := by
        rw [index_ok computed i (by change i.val < 8; exact hi), List.getD_eq_getElem]
      have hr : Array.index_usize root i = .ok (root.val.getD i.val 0#u32) := by
        rw [index_ok root i (by change i.val < 8; exact hi), List.getD_eq_getElem]
      by_cases hne : (computed.val.getD i.val 0#u32 != root.val.getD i.val 0#u32) = true
      · have hne' : cv computed i.val ≠ cv root i.val := by
          intro e; exact (bne_iff_ne.mp hne) (UScalar.eq_of_val_eq e)
        refine ⟨false, ?_, ⟨fun h => absurd h (by decide), fun h => absurd (h i.val hi) hne'⟩⟩
        rw [loop.eq_1, hbody]; unfold poseidon2.baby_bear.w24.merkle.verify_path_loop0.body
        simp only [hlt, ↓reduceIte, hc, hr, solmath_fields.baby_bear.BabyBear.get, bind_ok, hne]
      · have heq : cv computed i.val = cv root i.val := by
          have h : computed.val.getD i.val 0#u32 = root.val.getD i.val 0#u32 := by
            by_contra hc'; exact hne (bne_iff_ne.mpr hc')
          exact congrArg UScalar.val h
        have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := addU (by
          have h1v : (1#usize).val = 1 := rfl; omega)
        obtain ⟨b, hb, hbeq⟩ := ih (core.num.Usize.wrapping_add i 1#usize) (by omega) (fun k hk => by
          by_cases hki : k = i.val
          · subst hki; exact heq
          · exact hprev k (by omega))
        refine ⟨b, ?_, hbeq⟩
        rw [loop.eq_1, hbody]; unfold poseidon2.baby_bear.w24.merkle.verify_path_loop0.body
        simp only [hlt, ↓reduceIte, hc, hr, solmath_fields.baby_bear.BabyBear.get, bind_ok, hne, Bool.false_eq_true, lift]
        exact hb
  exact aux 8 0#usize rfl (fun k hk => by change k < 0 at hk; omega)

/-- **`baby_bear::poseidon2::w24::merkle::verify_path`** returns `true` iff `path.len == depth`,
`index < 2^depth`, and the computed Merkle root equals `root`. -/
theorem merkle_verify_path_correct
    (root leaf_digest : Array solmath_fields.baby_bear.BabyBear 8#usize) (index : U64)
    (path : Slice (Array solmath_fields.baby_bear.BabyBear 8#usize)) (depth : Usize)
    (hroot : ∀ k < 8, cv root k < p) (hleaf : ∀ k < 8, cv leaf_digest k < p)
    (hpath : ∀ j < path.val.length, ∀ k < 8, cv (path.val.getD j (Array.repeat 8#usize 0#u32)) k < p) :
    ∃ b : Bool, poseidon2.baby_bear.w24.merkle.verify_path root leaf_digest index path depth = .ok b ∧
      (b = true ↔ path.val.length = depth.val ∧ index.val < 2 ^ depth.val ∧
        ∀ k < 8, (cv root k : F) =
          merkleRootSpec merkleNodeSpec (fun m => (cv leaf_digest m : F)) index.val
            (path.val.map fun s m => (cv s m : F)) k) := by
  have hL : (Slice.len path).val = path.val.length := by rw [Slice.len_val, Slice.length]
  unfold poseidon2.baby_bear.w24.merkle.verify_path
  by_cases hlen : (Slice.len path != depth) = true
  · have hneq : path.val.length ≠ depth.val := by
      intro e; exact (bne_iff_ne.mp hlen) (UScalar.eq_of_val_eq (by rw [hL, e]))
    simp only [hlen, ↓reduceIte]
    exact ⟨false, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h.1 hneq⟩⟩
  · have hlen_eq : path.val.length = depth.val := by
      have h : Slice.len path = depth := by by_contra hne; exact hlen (bne_iff_ne.mpr hne)
      rw [← hL, h]
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨comp, hcomp, hcomp_c, hcomp_v⟩ := merkle_root_from_path_correct leaf_digest index path hleaf hpath
    have hcomp_iff : (∀ k < 8, cv comp k = cv root k) ↔
        (∀ k < 8, (cv root k : F) =
          merkleRootSpec merkleNodeSpec (fun m => (cv leaf_digest m : F)) index.val
            (path.val.map fun s m => (cv s m : F)) k) := by
      constructor
      · intro h k hk; rw [← h k hk]; exact hcomp_v k hk
      · intro h k hk
        have heqF : (cv comp k : F) = (cv root k : F) := (hcomp_v k hk).trans (h k hk).symm
        have hv := congrArg ZMod.val heqF
        rwa [ZMod.val_natCast_of_lt (hcomp_c k hk), ZMod.val_natCast_of_lt (hroot k hk)] at hv
    by_cases hd64 : depth < 64#usize
    · have hdlt : depth.val < 64 := hd64
      have hcast : (UScalar.cast .U32 depth).val = depth.val := cast_usize_u32 depth (by omega)
      have hshr : (U64.wrapping_shr index (UScalar.cast .U32 depth)).val = index.val / 2 ^ depth.val := by
        rw [u64_shr_val _ _ (by omega), hcast]
      simp only [hd64, ↓reduceIte, lift, bind_ok]
      by_cases hnz : (U64.wrapping_shr index (UScalar.cast .U32 depth) != 0#u64) = true
      · have hge : ¬ index.val < 2 ^ depth.val := by
          have hne0 : index.val / 2 ^ depth.val ≠ 0 := by
            intro e; exact (bne_iff_ne.mp hnz) (UScalar.eq_of_val_eq (by rw [hshr, e]; rfl))
          intro hlt; exact hne0 (Nat.div_eq_of_lt hlt)
        simp only [hnz, ↓reduceIte]
        exact ⟨false, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h.2.1 hge⟩⟩
      · have hlt_idx : index.val < 2 ^ depth.val := by
          have h0 : index.val / 2 ^ depth.val = 0 := by
            have h : U64.wrapping_shr index (UScalar.cast .U32 depth) = 0#u64 := by
              by_contra hc; exact hnz (bne_iff_ne.mpr hc)
            have hv := congrArg UScalar.val h; rwa [hshr] at hv
          exact (Nat.div_eq_zero_iff.mp h0).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
        simp only [hnz, Bool.false_eq_true, ↓reduceIte, hcomp, bind_ok]
        unfold poseidon2.baby_bear.w24.merkle.verify_path_loop0
        obtain ⟨b, hb, hbeq⟩ := digest8_eq_loop poseidon2.baby_bear.w24.merkle.verify_path_loop0.body (fun _ _ _ => rfl) root comp
        exact ⟨b, hb, by rw [hbeq, hcomp_iff]; exact ⟨fun h => ⟨hlen_eq, hlt_idx, h⟩, fun h => h.2.2⟩⟩
    · have hdge : 64 ≤ depth.val := by change ¬ depth.val < 64 at hd64; omega
      have hlt_idx : index.val < 2 ^ depth.val := by
        have h64 : index.val < 2 ^ 64 := by have h := index.hBounds; rwa [UScalarTy.U64_numBits_eq] at h
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by decide) hdge)
      simp only [hd64, ↓reduceIte, hcomp, bind_ok]
      unfold poseidon2.baby_bear.w24.merkle.verify_path_loop1
      obtain ⟨b, hb, hbeq⟩ := digest8_eq_loop poseidon2.baby_bear.w24.merkle.verify_path_loop1.body (fun r c i => by
        unfold poseidon2.baby_bear.w24.merkle.verify_path_loop1.body poseidon2.baby_bear.w24.merkle.verify_path_loop0.body; rfl) root comp
      exact ⟨b, hb, by rw [hbeq, hcomp_iff]; exact ⟨fun h => ⟨hlen_eq, hlt_idx, h⟩, fun h => h.2.2⟩⟩

#print axioms merkle_leaf_correct
#print axioms merkle_node_correct
#print axioms merkle_root_from_path_correct
#print axioms merkle_verify_path_correct

#print axioms permute_correct
#print axioms compress_correct
#print axioms hash_correct

end SolmathHash.Correct.BabyBear.W24
