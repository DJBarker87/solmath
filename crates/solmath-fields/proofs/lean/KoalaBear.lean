import Common
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.FieldTheory.Finite.Basic

/-! # `KoalaBear` computes in `ZMod (2^31 - 2^24 + 1)`

Every public operation on `koala_bear::KoalaBear` is proved against `FKB = ZMod 2130706433`,
including primality of `pKB = 2^31 - 2^24 + 1`, the addition-chain inverse `try_inv`,
little-endian byte encoding, and Plonky3 Montgomery conversions `to_monty` / `from_monty`. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct.KoalaBear
open Aeneas Aeneas.Std Aeneas.Std.Result
open SolmathFields.Correct

/-! ## Modulus, constants, and primality -/

abbrev pKB : ℕ := 2130706433

abbrev pKBU : U64 := 2130706433#u64

abbrev FKB := ZMod pKB

theorem pKB_eq : pKB = 2 ^ 31 - 2 ^ 24 + 1 := rfl

theorem pKB_pos : 0 < pKB := by decide

theorem pKB_ne_zero : pKBU.val ≠ 0 := by decide

theorem p_val : koala_bear.P.val = pKB := by unfold koala_bear.P; rfl

theorem p64_ok : koala_bear.lanes.P64 = .ok pKBU := by
  unfold koala_bear.lanes.P64 koala_bear.P; rfl

theorem p64_val : pKBU.val = pKB := rfl

theorem w_val : koala_bear.W.val = 3 := by unfold koala_bear.W; rfl

theorem w64_val : koala_bear.W64.val = 3 := by unfold koala_bear.W64; rfl

theorem zero_val : koala_bear.KoalaBear.ZERO.val = 0 := by unfold koala_bear.KoalaBear.ZERO; rfl

theorem one_val : koala_bear.KoalaBear.ONE.val = 1 := by unfold koala_bear.KoalaBear.ONE; rfl

theorem r_inv_val : koala_bear.R_INV.val = 1057030144 := by unfold koala_bear.R_INV; rfl

theorem cast_modKB (n : ℕ) : ((n % pKB : ℕ) : FKB) = n := ZMod.natCast_mod n pKB

/-- `x % pKBU` never fails and equals the natural-number remainder. -/
theorem modpKB (x : U64) : ∃ r : U64, (x % pKBU) = Result.ok r ∧ r.val = x.val % pKB := by
  refine ⟨umod x pKBU, rem_eq x pKBU pKB_ne_zero, ?_⟩
  rw [umod_val, p64_val]

theorem P64_ok : koala_bear.lanes.P64 = .ok (UScalar.cast .U64 koala_bear.P) := by
  unfold koala_bear.lanes.P64; rfl

theorem P64_val : (UScalar.cast .U64 koala_bear.P).val = pKB := by
  rw [cast64, p_val]

theorem remP (x : U64) : (x % (UScalar.cast .U64 koala_bear.P) : Result U64) = Result.ok (umod x (UScalar.cast .U64 koala_bear.P)) :=
  rem_eq x _ (by rw [P64_val]; decide)

theorem umodP_val (x : U64) : (umod x (UScalar.cast .U64 koala_bear.P)).val = x.val % pKB := by
  rw [umod_val, P64_val]

theorem val_zeroKB {n : ℕ} (hp : n < pKB) (h : (n : FKB) = 0) : n = 0 := by
  by_contra h0
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp, ZMod.val_zero] at hv
  exact h0 hv

theorem pbKB {a b : ℕ} (ha : a < pKB) (hb : b < pKB) : a * b ≤ (pKB - 1) * (pKB - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

theorem slice_take_ok {α : Type} (s : Slice α) (k : Usize) (hk : k.val ≤ s.val.length) :
    ∃ sl : Slice α, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := k } = .ok sl ∧
      sl.val = s.val.take k.val := by
  refine ⟨Slice.from (s.val.slice 0 k.val) (by scalar_tac), ?_, ?_⟩
  · simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length]
    simp [hk]
  · simp [Slice.from_val, List.slice]

theorem slice_update_ok {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (v : α)
    (hi : i.val < s.val.length) :
    ∃ s' : Slice α, Slice.update s i v = .ok s' ∧ s'.val = s.val.set i.val v := by
  unfold Slice.update
  have hget : s.val[i.val]? = some (s.val[i.val]'hi) := List.getElem?_eq_getElem hi
  rw [hget]
  exact ⟨_, rfl, by simp [Slice.from_val]⟩

theorem slice_index_mut_take_ok {α : Type} (s : Slice α) (k : Usize) (hk : k.val ≤ s.val.length) :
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

theorem slice_is_empty_eq {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s = .ok (decide (s.val.length = 0)) := by
  unfold core.slice.Slice.is_empty
  by_cases h : s.val.length = 0 <;> simp [h]

theorem sub_usize_val {a b : Usize} (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.Usize.wrapping_sub_val_eq, UScalar.size_def]
  have ha := a.hBounds
  have h1 : a.val + (2 ^ UScalarTy.Usize.numBits - b.val) = (a.val - b.val) + 2 ^ UScalarTy.Usize.numBits := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

macro "natifyKB" : tactic => `(tactic|
  simp only [umodP_val, wadd, wsub, wmul, cast64, cast32, p64_val, P64_val, w64_val, getD_lb])

macro "omgKB" : tactic => `(tactic| (simp only [pKB] at *; omega))

macro "unwrapKB" : tactic => `(tactic|
  simp (disch := omgKB) only [Nat.mod_eq_of_lt])

macro "tofieldKB" : tactic => `(tactic| (
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  try ring))

/-- Structural binary modular exponentiation, for fast kernel evaluation modulo `pKB`. -/
def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let half := modPowFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (b % m)) % m

theorem modPowFuel_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    modPowFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by omega
    subst h0; simp [modPowFuel]
  | succ fuel ih =>
    unfold modPowFuel
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      have he' : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he', pow_add]
      rw [Nat.mul_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      have he' : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [he', pow_add, pow_add, pow_one]
      simp only [Nat.mul_mod, Nat.mod_mod]

theorem modPow_zmod (b e : ℕ) (he : e < 2 ^ 32) :
    ((b : FKB) ^ e) = ((modPowFuel 32 b e pKB : ℕ) : FKB) := by
  rw [modPowFuel_eq 32 b e pKB he, cast_modKB, Nat.cast_pow]

theorem three_pow_half_mod : modPowFuel 32 3 ((pKB - 1) / 2) pKB = pKB - 1 := by decide

theorem three_pow_127_mod : modPowFuel 32 3 ((pKB - 1) / 127) pKB = 1828256994 := by decide

theorem three_pow_half : (3 : FKB) ^ ((pKB - 1) / 2) = -1 := by
  have h : (3 : FKB) ^ ((pKB - 1) / 2) = ((modPowFuel 32 3 ((pKB - 1) / 2) pKB : ℕ) : FKB) := by
    simpa using modPow_zmod 3 ((pKB - 1) / 2) (by decide)
  rw [three_pow_half_mod] at h
  have hcast : ((pKB - 1 : ℕ) : FKB) = -1 := by
    have h1 : ((pKB - 1 : ℕ) : FKB) + ((1 : ℕ) : FKB) = 0 := by
      rw [← Nat.cast_add, show pKB - 1 + 1 = pKB by decide, ZMod.natCast_self]
    rw [Nat.cast_one] at h1
    linear_combination h1
  exact h.trans hcast

/-- `pKB = 2^31 - 2^24 + 1 = 127 * 2^24 + 1` is prime, by Lucas's primality test with witness `3`. -/
theorem pKB_prime : Nat.Prime pKB := by
  refine lucas_primality pKB (3 : FKB) ?_ ?_
  · have h : pKB - 1 = (pKB - 1) / 2 * 2 := by decide
    rw [h, pow_mul, three_pow_half]
    norm_num
  · intro q hq hdvd
    have hfac : pKB - 1 = 127 * 2 ^ 24 := by decide
    rw [hfac] at hdvd
    have hcases : q = 127 ∨ q = 2 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · left
        exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h1
      · right
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
    rcases hcases with rfl | rfl
    · have h127 : (3 : FKB) ^ ((pKB - 1) / 127) = ((1828256994 : ℕ) : FKB) := by
        have h := modPow_zmod 3 ((pKB - 1) / 127) (by decide)
        rw [three_pow_127_mod] at h
        simp only [Nat.cast_ofNat] at h
        exact h
      rw [h127]
      intro h1
      have := congrArg ZMod.val h1
      revert this; decide
    · rw [three_pow_half]
      intro h1
      have := congrArg ZMod.val h1
      revert this; decide

instance : Fact (Nat.Prime pKB) := ⟨pKB_prime⟩

theorem prod_eq_zero_iffKB {n : ℕ} {f : ℕ → FKB} :
    (∏ k ∈ Finset.range n, f k) = 0 ↔ ∃ k < n, f k = 0 := by
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range]

/-- `3` is a quadratic non-residue modulo `pKB`. -/
theorem three_not_square (x : FKB) : x ^ 2 ≠ 3 := by
  intro hx
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0] at hx; norm_num at hx
    have := congrArg ZMod.val hx; revert this; decide
  have h1 : (3 : FKB) ^ ((pKB - 1) / 2) = 1 := by
    rw [← hx, ← pow_mul, show 2 * ((pKB - 1) / 2) = pKB - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hx0
  rw [three_pow_half] at h1
  have := congrArg ZMod.val h1
  revert this; decide

/-- `-3` is a quadratic non-residue modulo `pKB` (since `4 ∣ pKB - 1`, `-1` is a square). -/
theorem neg_three_not_square (x : FKB) : x ^ 2 ≠ -3 := by
  intro hx
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0] at hx
    have := congrArg ZMod.val hx; revert this; decide
  have h1 : (-3 : FKB) ^ ((pKB - 1) / 2) = 1 := by
    rw [← hx, ← pow_mul, show 2 * ((pKB - 1) / 2) = pKB - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hev : Even ((pKB - 1) / 2) := by decide
  rw [show (-3 : FKB) = (-1 : FKB) * 3 by ring, mul_pow, hev.neg_one_pow, one_mul,
    three_pow_half] at h1
  have := congrArg ZMod.val h1
  revert this; decide

/-! ## Field operations -/

theorem new_correct (x : U32) :
    koala_bear.KoalaBear.new x = .ok (if x.val < pKB then some x else none) := by
  unfold koala_bear.KoalaBear.new
  have h : (x < koala_bear.P) ↔ x.val < pKB := by
    change x.val < koala_bear.P.val ↔ _; rw [p_val]
  by_cases hx : x.val < pKB
  · simp [h.mpr hx, hx]
  · simp [mt h.mp hx, hx]

/-- **`KoalaBear::from_canonical`** wraps a caller-guaranteed canonical `x < pKB` at zero cost. -/
theorem from_canonical_correct (x : U32) (hx : x.val < pKB) :
    ∃ r : koala_bear.KoalaBear, koala_bear.KoalaBear.from_canonical x = .ok r ∧
      r.val < pKB ∧ r.val = x.val :=
  ⟨x, rfl, hx, rfl⟩

theorem get_correct (a : koala_bear.KoalaBear) :
    koala_bear.KoalaBear.get a = .ok a := rfl

/-- **`KoalaBear::reduce`** is the canonical remainder modulo `pKB` for every `u64`. -/
theorem reduce_correct (x : U64) :
    ∃ r : koala_bear.KoalaBear, koala_bear.KoalaBear.reduce x = .ok r ∧
      r.val < pKB ∧ r.val = x.val % pKB ∧ (r.val : FKB) = x.val := by
  unfold koala_bear.KoalaBear.reduce
  obtain ⟨y, hy, vy⟩ := modpKB x
  have B : y.val < pKB := by rw [vy]; exact Nat.mod_lt _ pKB_pos
  have B32 : y.val < 2 ^ 32 := lt_trans B (by decide)
  simp only [p64_ok, lift, hy, bind_ok]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · rw [cast32 B32]; exact B
  · rw [cast32 B32]; exact vy
  · rw [cast32 B32, vy, cast_modKB]

/-- **`KoalaBear::add`** computes addition in `FKB` for all `u32` inputs without overflow. -/
theorem add_correct (a b : koala_bear.KoalaBear) :
    ∃ r : koala_bear.KoalaBear, koala_bear.KoalaBear.add a b = .ok r ∧
      r.val < pKB ∧ (r.val : FKB) = a.val + b.val := by
  have ha := u32_lt a; have hb := u32_lt b
  have hp : pKB = 2130706433 := rfl
  unfold koala_bear.KoalaBear.add
  simp only [p64_ok, lift, bind_ok]
  obtain ⟨r, h, hr, -, v⟩ := reduce_correct
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b)) pKBU)
  refine ⟨r, h, hr, ?_⟩
  have e1 : (core.num.U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val + b.val := by
    rw [add64 (by rw [cast64, cast64]; omega), cast64, cast64]
  rw [v, add64 (by rw [e1, p64_val]; omega), e1, p64_val, Nat.cast_add, Nat.cast_add,
    ZMod.natCast_self, add_zero]

/-- **`KoalaBear::sub`** computes subtraction in `FKB` whenever `b.val ≤ a.val + pKB`
(in particular for all canonical inputs `b.val < pKB`). -/
theorem sub_correct (a b : koala_bear.KoalaBear) (hb : b.val ≤ a.val + pKB) :
    ∃ r : koala_bear.KoalaBear, koala_bear.KoalaBear.sub a b = .ok r ∧
      r.val < pKB ∧ (r.val : FKB) = a.val - b.val := by
  have ha := u32_lt a
  have hp : pKB = 2130706433 := rfl
  unfold koala_bear.KoalaBear.sub
  simp only [p64_ok, lift, bind_ok]
  have h2p : (U64.wrapping_mul 2#u64 pKBU).val = 2 * pKB := by
    rw [U64.wrapping_mul_val_eq, size64, p64_val]; change (2 * pKB) % 2 ^ 64 = 2 * pKB; omega
  have e : (core.num.U64.wrapping_add (UScalar.cast .U64 a) (U64.wrapping_mul 2#u64 pKBU)).val = a.val + 2 * pKB := by
    rw [add64 (by rw [cast64, h2p]; omega), cast64, h2p]
  obtain ⟨r, h, hr, -, v⟩ := reduce_correct
    (core.num.U64.wrapping_sub
      (core.num.U64.wrapping_add (UScalar.cast .U64 a) (U64.wrapping_mul 2#u64 pKBU))
      (UScalar.cast .U64 b))
  refine ⟨r, h, hr, ?_⟩
  rw [v, sub64 (by rw [e, cast64]; omega), e, cast64, Nat.cast_sub (by omega), Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self]
  ring

/-- **`KoalaBear::neg`** computes negation in `FKB` whenever `a.val ≤ pKB`
(in particular for all canonical inputs `a.val < pKB`). -/
theorem neg_correct (a : koala_bear.KoalaBear) (ha : a.val ≤ pKB) :
    ∃ r : koala_bear.KoalaBear, koala_bear.KoalaBear.neg a = .ok r ∧
      r.val < pKB ∧ (r.val : FKB) = -a.val := by
  unfold koala_bear.KoalaBear.neg
  simp only [p64_ok, lift, bind_ok]
  obtain ⟨r, h, hr, -, v⟩ := reduce_correct (core.num.U64.wrapping_sub pKBU (UScalar.cast .U64 a))
  refine ⟨r, h, hr, ?_⟩
  rw [v, sub64 (by rw [cast64, p64_val]; exact ha), cast64, p64_val, Nat.cast_sub ha,
    ZMod.natCast_self, zero_sub]

/-- **`KoalaBear::mul`** computes multiplication in `FKB` for all `u32` inputs without overflow. -/
theorem mul_correct (a b : koala_bear.KoalaBear) :
    ∃ r : koala_bear.KoalaBear, koala_bear.KoalaBear.mul a b = .ok r ∧
      r.val < pKB ∧ (r.val : FKB) = a.val * b.val := by
  have ha := u32_lt a; have hb := u32_lt b
  unfold koala_bear.KoalaBear.mul
  simp only [lift, bind_ok]
  obtain ⟨r, h, hr, -, v⟩ := reduce_correct
    (core.num.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  refine ⟨r, h, hr, ?_⟩
  have B : a.val * b.val < 2 ^ 64 := by
    have : a.val * b.val < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha hb
    omega
  rw [v, mul64 (by rw [cast64, cast64]; exact B), cast64, cast64, Nat.cast_mul]

/-- **`KoalaBear::square`** computes squaring in `FKB` for all `u32` inputs without overflow. -/
theorem square_correct (a : koala_bear.KoalaBear) :
    ∃ r : koala_bear.KoalaBear, koala_bear.KoalaBear.square a = .ok r ∧
      r.val < pKB ∧ (r.val : FKB) = (a.val : FKB) ^ 2 := by
  unfold koala_bear.KoalaBear.square
  obtain ⟨r, h, hr, v⟩ := mul_correct a a
  exact ⟨r, h, hr, by rw [v, sq]⟩

/-- **`KoalaBear::dot_product`** returns without panicking or overflowing for any two slices of
canonical elements (equal or unequal lengths). The result is canonical and equals the inner
product in `FKB` over the common prefix `0 .. min a.length b.length`, ignoring any trailing
elements of the longer slice. -/
theorem dot_product_correct (a b : Slice koala_bear.KoalaBear)
    (ha : ∀ i < a.val.length, (a.val.getD i default).val < pKB)
    (hb : ∀ i < b.val.length, (b.val.getD i default).val < pKB) :
    ∃ r : koala_bear.KoalaBear, koala_bear.KoalaBear.dot_product a b = .ok r ∧ r.val < pKB ∧
      (r.val : FKB) = ∑ j ∈ Finset.range (min a.val.length b.val.length),
        ((a.val.getD j default).val : FKB) * ((b.val.getD j default).val : FKB) := by
  have hp : pKB = 2130706433 := rfl
  let N := min a.val.length b.val.length
  let term : ℕ → FKB := fun j => ((a.val.getD j default).val : FKB) * ((b.val.getD j default).val : FKB)
  have hgd_take : ∀ (l : List U32) (m j : ℕ), j < m → (l.take m).getD j default = l.getD j default := by
    intro l m j hjm; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hjm, ↓reduceIte]
  have hgd_drop : ∀ (l : List U32) (d j : ℕ), (l.drop d).getD j default = l.getD (d + j) default := by
    intro l d j; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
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
    refine ⟨by natifyKB; omgKB, ?_⟩
    have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add acc (core.num.U64.wrapping_mul (UScalar.cast .U64 x0) (UScalar.cast .U64 y0)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x1) (UScalar.cast .U64 y1)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x2) (UScalar.cast .U64 y2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 x3) (UScalar.cast .U64 y3)))
        (UScalar.cast .U64 koala_bear.P)).val =
        (acc.val + x0.val * y0.val + x1.val * y1.val + x2.val * y2.val + x3.val * y3.val) % pKB := by
      natifyKB; unwrapKB
    rw [e]; tofieldKB
  unfold koala_bear.KoalaBear.dot_product koala_bear.KoalaBear.dot_product_loop0 koala_bear.KoalaBear.dot_product_loop1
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
  let I0 : ℕ → (Slice koala_bear.KoalaBear × Slice koala_bear.KoalaBear × U64) → Prop :=
    fun k s =>
      let (a1, b1, acc) := s
      k = min a1.val.length b1.val.length / 8 ∧ acc.val < pKB ∧
      ∃ d, a1.val = a0.val.drop d ∧ b1.val = b0.val.drop d ∧ d ≤ N ∧
        (acc.val : FKB) = ∑ j ∈ Finset.range d, term j
  let P0 : (Slice koala_bear.KoalaBear × Slice koala_bear.KoalaBear × U64) → Prop :=
    fun s =>
      let (a1, b1, acc) := s
      min a1.val.length b1.val.length < 8 ∧ acc.val < pKB ∧
      ∃ d, a1.val = a0.val.drop d ∧ b1.val = b0.val.drop d ∧ d ≤ N ∧
        (acc.val : FKB) = ∑ j ∈ Finset.range d, term j
  have step0 : ∀ k s, I0 (k + 1) s →
      ∃ s', koala_bear.KoalaBear.dot_product_loop0.body s.1 s.2.1 s.2.2 = .ok (.cont s') ∧ I0 k s' := by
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
    have boundA : ∀ j < 8, (a1.val.getD j default).val < pKB := fun j hj => by
      rw [getA j hj]; exact ha (d + j) (by omega)
    have boundB : ∀ j < 8, (b1.val.getD j default).val < pKB := fun j hj => by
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
    unfold koala_bear.KoalaBear.dot_product_loop0.body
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
  have last0 : ∀ s, I0 0 s → ∃ y, koala_bear.KoalaBear.dot_product_loop0.body s.1 s.2.1 s.2.2 = .ok (.done y) ∧ P0 y := by
    rintro ⟨a1, b1, acc⟩ ⟨hk, hacc, d, ha1, hb1, hd, vacc⟩
    have hlt : min a1.val.length b1.val.length < 8 := by omega
    unfold koala_bear.KoalaBear.dot_product_loop0.body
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
    loop_spec (fun s => koala_bear.KoalaBear.dot_product_loop0.body s.1 s.2.1 s.2.2) I0 P0 step0 last0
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
    let acc1 ← loop (fun x => koala_bear.KoalaBear.dot_product_loop1.body a1 b1 rem x.1 x.2) (acc, 0#usize)
    let i4 ← lift (UScalar.cast .U32 acc1)
    ok i4) = ok r ∧ _
  rw [hrem_ok, bind_ok]
  let I1 : ℕ → (U64 × Usize) → Prop := fun k s =>
    s.2.val ≤ rem.val ∧ k = rem.val - s.2.val ∧ s.1.val < pKB ∧
    (s.1.val : FKB) = ∑ j ∈ Finset.range (d + s.2.val), term j
  let P1 : U64 → Prop := fun r => r.val < pKB ∧ (r.val : FKB) = ∑ j ∈ Finset.range N, term j
  have hdn : d + rem.val = N := by
    rw [hrem_val, ha1, hb1, List.length_drop, List.length_drop, ha0_len, hb0_len]; omega
  have step1 : ∀ k s, I1 (k + 1) s →
      ∃ s', koala_bear.KoalaBear.dot_product_loop1.body a1 b1 rem s.1 s.2 = .ok (.cont s') ∧ I1 k s' := by
    rintro k ⟨acc1, i⟩ ⟨hle, hk, hacc1, vacc1⟩
    dsimp only at hle hk hacc1 vacc1 ⊢
    have hi : i < rem := by change i.val < rem.val; omega
    have hia : i.val < a1.val.length := by omega
    have hib : i.val < b1.val.length := by omega
    have hai : (a1.val.getD i.val default).val < pKB := by
      rw [ha1, hgd_drop, ha0_elem (d + i.val) (by omega)]; exact ha (d + i.val) (by omega)
    have hbi : (b1.val.getD i.val default).val < pKB := by
      rw [hb1, hgd_drop, hb0_elem (d + i.val) (by omega)]; exact hb (d + i.val) (by omega)
    have := pbKB hai hbi
    have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
      have hnb := rem.hBounds
      exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
    unfold koala_bear.KoalaBear.dot_product_loop1.body
    simp only [hi, ↓reduceIte, slice_idx_ok a1 i hia, slice_idx_ok b1 i hib, P64_ok, remP, lift, bind_ok]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [his]; omega
    · dsimp only; rw [his]; omega
    · dsimp only; natifyKB; omgKB
    · dsimp only
      have e : (umod (core.num.U64.wrapping_add acc1 (core.num.U64.wrapping_mul
          (UScalar.cast .U64 (a1.val.getD i.val default)) (UScalar.cast .U64 (b1.val.getD i.val default))))
          (UScalar.cast .U64 koala_bear.P)).val =
          (acc1.val + (a1.val.getD i.val default).val * (b1.val.getD i.val default).val) % pKB := by
        natifyKB; unwrapKB
      rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vacc1, ha1, hb1, hgd_drop, hgd_drop,
        ha0_elem (d + i.val) (by omega), hb0_elem (d + i.val) (by omega), his]
      rw [show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]
  have last1 : ∀ s, I1 0 s → ∃ y, koala_bear.KoalaBear.dot_product_loop1.body a1 b1 rem s.1 s.2 = .ok (.done y) ∧ P1 y := by
    rintro ⟨acc1, i⟩ ⟨hle, hk, hacc1, vacc1⟩
    dsimp only at hle hk hacc1 vacc1 ⊢
    have hi : ¬ i < rem := by change ¬ i.val < rem.val; omega
    have heq : i.val = rem.val := by omega
    unfold koala_bear.KoalaBear.dot_product_loop1.body
    simp only [hi, ↓reduceIte]
    exact ⟨acc1, rfl, hacc1, by rw [vacc1, heq, hdn]⟩
  obtain ⟨acc1, hloop1, hacc1, vacc1⟩ :=
    loop_spec (fun s => koala_bear.KoalaBear.dot_product_loop1.body a1 b1 rem s.1 s.2) I1 P1 step1 last1
      rem.val (acc, 0#usize) ⟨Nat.zero_le _, by simp, hacc, by simpa using vacc⟩
  simp only [hloop1, lift, bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [cast32 (lt_trans hacc1 (by decide))]; exact hacc1
  · rw [cast32 (lt_trans hacc1 (by decide))]; exact vacc1

/-! ## Repeated squaring and multiplicative inverse -/

theorem sub32 {a b : U32} (h : b.val ≤ a.val) :
    (core.num.U32.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.U32.wrapping_sub_val_eq, UScalar.size_def, UScalarTy.U32_numBits_eq]
  have ha := u32_lt a
  rw [show a.val + (2 ^ 32 - b.val) = (a.val - b.val) + 2 ^ 32 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `pow2 x k` squares `x` `k` times, returning `x^(2^k)` in `FKB`. -/
theorem pow2_correct (a : koala_bear.KoalaBear) (k : U32) :
    ∃ r : koala_bear.KoalaBear, koala_bear.pow2 a k = .ok r ∧
      (0 < k.val → r.val < pKB) ∧ (r.val : FKB) = (a.val : FKB) ^ (2 ^ k.val) := by
  unfold koala_bear.pow2 koala_bear.pow2_loop
  refine loop_spec (fun x => koala_bear.pow2_loop.body x.1 x.2)
    (fun n x => x.2.val = n ∧ n ≤ k.val ∧ (n < k.val → x.1.val < pKB) ∧
      (x.1.val : FKB) = (a.val : FKB) ^ (2 ^ (k.val - n)))
    (fun r => (0 < k.val → r.val < pKB) ∧ (r.val : FKB) = (a.val : FKB) ^ (2 ^ k.val))
    ?_ ?_ k.val (a, k) ?_
  · rintro n ⟨u, j⟩ ⟨hj, hle, hcan, hval⟩
    dsimp only at hj hle hcan hval ⊢
    have hgt : j > 0#u32 := by change 0 < j.val; omega
    unfold koala_bear.pow2_loop.body
    obtain ⟨u1, hu1, hu1c, hu1v⟩ := square_correct u
    simp only [hgt, ↓reduceIte, hu1, lift, bind_ok]
    have hsub : (core.num.U32.wrapping_sub j 1#u32).val = n := by
      rw [sub32 (by change 1 ≤ j.val; omega)]; change j.val - 1 = n; omega
    refine ⟨_, rfl, hsub, by omega, fun _ => hu1c, ?_⟩
    dsimp only
    rw [hu1v, hval, ← pow_mul, ← pow_succ, show k.val - (n + 1) + 1 = k.val - n by omega]
  · rintro ⟨u, j⟩ ⟨hj, _, hcan, hval⟩
    dsimp only at hj hcan hval ⊢
    have hng : ¬ j > 0#u32 := by change ¬ 0 < j.val; omega
    unfold koala_bear.pow2_loop.body
    simp only [hng, ↓reduceIte]
    exact ⟨u, rfl, hcan, by simpa using hval⟩
  · exact ⟨rfl, le_refl _, fun h => absurd h (lt_irrefl _), by simp⟩

/-- **`KoalaBear::try_inv`** returns `None` for zero and the canonical multiplicative inverse
in `FKB` for every nonzero canonical element. -/
theorem try_inv_correct (a : koala_bear.KoalaBear) (ha : a.val < pKB) :
    (a.val = 0 → koala_bear.KoalaBear.try_inv a = .ok none) ∧
    (a.val ≠ 0 → ∃ r : koala_bear.KoalaBear, koala_bear.KoalaBear.try_inv a = .ok (some r) ∧
      r.val < pKB ∧ (a.val : FKB) * (r.val : FKB) = 1 ∧ (r.val : FKB) = (a.val : FKB)⁻¹) := by
  constructor
  · intro h0
    have heq : a = 0#u32 := UScalar.eq_of_val_eq h0
    unfold koala_bear.KoalaBear.try_inv
    simp [heq]
  · intro hne
    have hne' : a ≠ 0#u32 := fun h => hne (congrArg UScalar.val h)
    unfold koala_bear.KoalaBear.try_inv
    simp only [hne', ↓reduceIte]
    obtain ⟨x2, hx2, -, vx2⟩ := square_correct a
    obtain ⟨x3, hx3, -, vx3⟩ := mul_correct x2 a
    obtain ⟨kb1, hkb1, -, vkb1⟩ := square_correct x3
    obtain ⟨u3, hu3, -, vu3⟩ := mul_correct kb1 a
    obtain ⟨kb2, hkb2, -, vkb2⟩ := pow2_correct u3 3#u32
    obtain ⟨y, hy, -, vy⟩ := mul_correct kb2 u3
    obtain ⟨kb3, hkb3, -, vkb3⟩ := pow2_correct y 7#u32
    obtain ⟨t1, ht1, -, vt1⟩ := mul_correct kb3 y
    obtain ⟨kb4, hkb4, -, vkb4⟩ := pow2_correct t1 6#u32
    obtain ⟨t2, ht2, -, vt2⟩ := mul_correct kb4 y
    obtain ⟨kb5, hkb5, -, vkb5⟩ := pow2_correct t2 6#u32
    obtain ⟨t3, ht3, -, vt3⟩ := mul_correct kb5 y
    obtain ⟨kb6, hkb6, -, vkb6⟩ := pow2_correct t3 6#u32
    obtain ⟨kb7, hkb7, ckb7, vkb7⟩ := mul_correct kb6 y
    simp only [hx2, hx3, hkb1, hu3, hkb2, hy, hkb3, ht1, hkb4, ht2, hkb5, ht3, hkb6, hkb7, bind_ok]
    set x : FKB := (a.val : FKB)
    have ex3 : (x3.val : FKB) = x ^ 3 := by rw [vx3, vx2]; ring
    have eu3 : (u3.val : FKB) = x ^ 7 := by rw [vu3, vkb1, ex3]; ring
    have ey : (y.val : FKB) = x ^ 63 := by
      rw [vy, vkb2, eu3]; change (x ^ 7) ^ (2 ^ 3) * x ^ 7 = _; ring
    have et1 : (t1.val : FKB) = x ^ 8127 := by
      rw [vt1, vkb3, ey]; change (x ^ 63) ^ (2 ^ 7) * x ^ 63 = _
      rw [← pow_mul, ← pow_add]; rfl
    have et2 : (t2.val : FKB) = x ^ 520191 := by
      rw [vt2, vkb4, et1, ey]; change (x ^ 8127) ^ (2 ^ 6) * x ^ 63 = _
      rw [← pow_mul, ← pow_add]; rfl
    have et3 : (t3.val : FKB) = x ^ 33292287 := by
      rw [vt3, vkb5, et2, ey]; change (x ^ 520191) ^ (2 ^ 6) * x ^ 63 = _
      rw [← pow_mul, ← pow_add]; rfl
    have ekb7 : (kb7.val : FKB) = x ^ (pKB - 2) := by
      rw [vkb7, vkb6, et3, ey]; change (x ^ 33292287) ^ (2 ^ 6) * x ^ 63 = _
      rw [← pow_mul, ← pow_add]; rfl
    have hxne : x ≠ 0 := by
      intro hx0
      have hv := congrArg ZMod.val hx0
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha, ZMod.val_zero] at hv
      exact hne hv
    have hmul : x * (kb7.val : FKB) = 1 := by
      rw [ekb7, ← pow_succ', show pKB - 2 + 1 = pKB - 1 by decide]
      exact ZMod.pow_card_sub_one_eq_one hxne
    refine ⟨kb7, rfl, ckb7, hmul, ?_⟩
    exact mul_left_cancel₀ hxne (hmul.trans (mul_inv_cancel₀ hxne).symm)

/-! ## Byte encoding and Montgomery conversions -/

theorem to_le_bytes_correct (a : koala_bear.KoalaBear) :
    koala_bear.KoalaBear.to_le_bytes a = .ok (core.num.U32.to_le_bytes a) := rfl

theorem from_le_bytes_correct (b : Array U8 4#usize) :
    koala_bear.KoalaBear.from_le_bytes b =
      .ok (if (core.num.U32.from_le_bytes b).val < pKB
           then some (core.num.U32.from_le_bytes b) else none) := by
  unfold koala_bear.KoalaBear.from_le_bytes
  simp only [lift, bind_ok]
  exact new_correct _

theorem bytes_roundtrip (a : koala_bear.KoalaBear) (ha : a.val < pKB) :
    ∃ b : Array U8 4#usize, koala_bear.KoalaBear.to_le_bytes a = .ok b ∧
      koala_bear.KoalaBear.from_le_bytes b = .ok (some a) := by
  refine ⟨core.num.U32.to_le_bytes a, to_le_bytes_correct a, ?_⟩
  rw [from_le_bytes_correct, u32_bytes_roundtrip, ite_eq_left ha]

theorem r_inv_mul_r : ((koala_bear.R_INV.val : FKB)) * ((2 ^ 32 : ℕ) : FKB) = 1 := by
  rw [r_inv_val]
  have h : (1057030144 * 2 ^ 32) % pKB = 1 := by decide
  rw [← Nat.cast_mul, ← cast_modKB, h, Nat.cast_one]

/-- **`KoalaBear::to_monty`** computes `a * 2^32 mod pKB` for every `u32` input without overflow. -/
theorem to_monty_correct (a : koala_bear.KoalaBear) :
    ∃ m : U32, koala_bear.KoalaBear.to_monty a = .ok m ∧
      m.val < pKB ∧ m.val = (a.val * 2 ^ 32) % pKB ∧
      (m.val : FKB) = (a.val : FKB) * ((2 ^ 32 : ℕ) : FKB) := by
  have ha := u32_lt a
  unfold koala_bear.KoalaBear.to_monty
  simp only [p64_ok, lift, bind_ok]
  have hshl : (U64.wrapping_shl (UScalar.cast .U64 a) 32#u32).val = a.val * 2 ^ 32 := by
    have hlt : (UScalar.cast .U64 a).val * 2 ^ (32#u32).val < 2 ^ 64 := by
      rw [cast64]; change a.val * 2 ^ 32 < 2 ^ 64; omega
    have h := shl64 (a := UScalar.cast .U64 a) (n := 32#u32) (by decide) hlt
    rw [cast64] at h; exact h
  obtain ⟨y, hy, vy⟩ := modpKB (U64.wrapping_shl (UScalar.cast .U64 a) 32#u32)
  rw [hshl] at vy
  have B : y.val < pKB := by rw [vy]; exact Nat.mod_lt _ pKB_pos
  have B32 : y.val < 2 ^ 32 := lt_trans B (by decide)
  simp only [hy, bind_ok]
  refine ⟨UScalar.cast .U32 y, rfl, ?_, ?_, ?_⟩
  · rw [cast32 B32]; exact B
  · rw [cast32 B32]; exact vy
  · rw [cast32 B32, vy, cast_modKB, Nat.cast_mul]

/-- **`KoalaBear::from_monty`** rejects `m ≥ pKB` and otherwise multiplies by `2^(-32)` in `FKB`. -/
theorem from_monty_correct (m : U32) :
    (¬ m.val < pKB → koala_bear.KoalaBear.from_monty m = .ok none) ∧
    (m.val < pKB → ∃ r : koala_bear.KoalaBear, koala_bear.KoalaBear.from_monty m = .ok (some r) ∧
      r.val < pKB ∧ (r.val : FKB) * ((2 ^ 32 : ℕ) : FKB) = (m.val : FKB)) := by
  have hcmp : (m < koala_bear.P) ↔ m.val < pKB := by
    change m.val < koala_bear.P.val ↔ _; rw [p_val]
  constructor
  · intro hm
    unfold koala_bear.KoalaBear.from_monty
    simp [mt hcmp.mp hm]
  · intro hm
    unfold koala_bear.KoalaBear.from_monty
    simp only [hcmp.mpr hm, ↓reduceIte, p64_ok, lift, bind_ok]
    have hmul : (core.num.U64.wrapping_mul (UScalar.cast .U64 m)
        (UScalar.cast .U64 koala_bear.R_INV)).val = m.val * koala_bear.R_INV.val := by
      rw [mul64, cast64, cast64]
      rw [cast64, cast64, r_inv_val]
      have : m.val < 2 ^ 32 := lt_trans hm (by decide)
      omega
    obtain ⟨y, hy, vy⟩ := modpKB (core.num.U64.wrapping_mul (UScalar.cast .U64 m)
      (UScalar.cast .U64 koala_bear.R_INV))
    rw [hmul] at vy
    have B : y.val < pKB := by rw [vy]; exact Nat.mod_lt _ pKB_pos
    have B32 : y.val < 2 ^ 32 := lt_trans B (by decide)
    simp only [hy, bind_ok]
    refine ⟨UScalar.cast .U32 y, rfl, ?_, ?_⟩
    · rw [cast32 B32]; exact B
    · rw [cast32 B32, vy, cast_modKB, Nat.cast_mul, mul_assoc, r_inv_mul_r, mul_one]

/-- `from_monty ∘ to_monty` is the identity on canonical `KoalaBear` values. -/
theorem monty_roundtrip (a : koala_bear.KoalaBear) (ha : a.val < pKB) :
    ∃ m : U32, koala_bear.KoalaBear.to_monty a = .ok m ∧
      koala_bear.KoalaBear.from_monty m = .ok (some a) := by
  obtain ⟨m, hm, hmc, -, hmv⟩ := to_monty_correct a
  obtain ⟨r, hr, hrc, hrv⟩ := (from_monty_correct m).2 hmc
  refine ⟨m, hm, ?_⟩
  rw [hr]
  congr 1; congr 1
  apply UScalar.eq_of_val_eq
  have h2ne : ((2 ^ 32 : ℕ) : FKB) ≠ 0 := by
    intro h0
    have := r_inv_mul_r
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hfeq : (r.val : FKB) = (a.val : FKB) := mul_right_cancel₀ h2ne (hrv.trans hmv)
  have hv := congrArg ZMod.val hfeq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hrc, Nat.mod_eq_of_lt ha] at hv
  exact hv

/-- `to_monty ∘ from_monty` is the identity on canonical Montgomery residues `m < pKB`. -/
theorem from_to_monty_roundtrip (m : U32) (hm : m.val < pKB) :
    ∃ a : koala_bear.KoalaBear, koala_bear.KoalaBear.from_monty m = .ok (some a) ∧
      koala_bear.KoalaBear.to_monty a = .ok m := by
  obtain ⟨a, ha, hac, hav⟩ := (from_monty_correct m).2 hm
  obtain ⟨m', hm', hm'c, -, hm'v⟩ := to_monty_correct a
  refine ⟨a, ha, ?_⟩
  rw [hm']
  congr 1
  apply UScalar.eq_of_val_eq
  have hfeq : (m'.val : FKB) = (m.val : FKB) := hm'v.trans hav
  have hv := congrArg ZMod.val hfeq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm'c, Nat.mod_eq_of_lt hm] at hv
  exact hv

/-! ## Batch inversion and polynomial evaluation -/


private abbrev p : ℕ := pKB
private abbrev F := FKB
private abbrev pU : U64 := pKBU
private theorem modp (x : U64) : ∃ r : U64, (x % pU) = Result.ok r ∧ r.val = x.val % p := modpKB x
private theorem cast_mod (n : ℕ) : ((n % p : ℕ) : F) = n := cast_modKB n


private theorem inv_slice_idx (s : Slice koala_bear.KoalaBear) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok (s.val.getD i.val 0#u32) := by
  unfold Slice.index_usize
  have h1 : s[i]? = some (s.val.getD i.val 0#u32) := by
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rw [h1]

private theorem inv_slice_upd (s : Slice koala_bear.KoalaBear) (i : Usize) (v : koala_bear.KoalaBear) (h : i.val < s.val.length) :
    ∃ s' : Slice koala_bear.KoalaBear, Slice.update s i v = .ok s' ∧ s'.val.length = s.val.length ∧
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

private theorem inv_slice_imu (s : Slice koala_bear.KoalaBear) (i : Usize) (h : i.val < s.val.length) :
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

private def prefProd (xs : Slice koala_bear.KoalaBear) (k : ℕ) : F :=
  ∏ j ∈ Finset.range k, ((xs.val.getD j 0#u32).val : F)

private def suffProd (xs : Slice koala_bear.KoalaBear) (j n : ℕ) : F :=
  ∏ k ∈ Finset.Ico j n, ((xs.val.getD k 0#u32).val : F)

private theorem pref_mul_suff (xs : Slice koala_bear.KoalaBear) {j n : ℕ} (h : j ≤ n) :
    prefProd xs j * suffProd xs j n = prefProd xs n := by
  unfold prefProd suffProd
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
  have hunion : Finset.range j ∪ Finset.Ico j n = Finset.range n := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Finset.prod_union hdisj, hunion]

private theorem suff_cons (xs : Slice koala_bear.KoalaBear) {j n : ℕ} (h : j < n) :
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
private theorem batch_inv_prefixes_correct (xs prefixes : Slice koala_bear.KoalaBear)
    (hpos : 0 < xs.val.length) (hlen : xs.val.length ≤ prefixes.val.length)
    (hxs : ∀ j < xs.val.length, (xs.val.getD j 0#u32).val < p) :
    ∃ (acc : koala_bear.KoalaBear) (pref' : Slice koala_bear.KoalaBear),
      koala_bear.batch_inv_prefixes xs prefixes = .ok (acc, pref') ∧
      pref'.val.length = prefixes.val.length ∧
      acc.val < p ∧ (acc.val : F) = prefProd xs xs.val.length ∧
      (∀ k < xs.val.length, (pref'.val.getD k 0#u32).val < p ∧
        ((pref'.val.getD k 0#u32).val : F) = prefProd xs k) := by
  let N := xs.val.length
  set nU := Slice.len xs
  have hnU : nU.val = N := by rw [Slice.len_val, Slice.length]
  have hNb : N < UScalar.size .Usize := by have hb := nU.hBounds; rwa [← UScalar.size_def, hnU] at hb
  -- Scalar tail loop lemma (works for both loop1 and loop2)
  have tail_step : ∀ (p0 : Slice koala_bear.KoalaBear) (acc0 : U64) (i0 : Usize),
      p0.val.length = prefixes.val.length → 1 ≤ i0.val → i0.val ≤ N →
      acc0.val < p → (acc0.val : F) = prefProd xs i0.val →
      (∀ k < i0.val, (p0.val.getD k 0#u32).val < p ∧ ((p0.val.getD k 0#u32).val : F) = prefProd xs k) →
      (∃ y : Slice koala_bear.KoalaBear × U64,
        koala_bear.batch_inv_prefixes_loop1 xs p0 nU acc0 i0 = .ok y ∧
        y.1.val.length = prefixes.val.length ∧ y.2.val < p ∧ (y.2.val : F) = prefProd xs N ∧
        ∀ k < N, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k) ∧
      (∃ y : Slice koala_bear.KoalaBear × U64,
        koala_bear.batch_inv_prefixes_loop2 xs p0 nU acc0 i0 = .ok y ∧
        y.1.val.length = prefixes.val.length ∧ y.2.val < p ∧ (y.2.val : F) = prefProd xs N ∧
        ∀ k < N, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k) := by
    intro p0 acc0 i0 hpl hi0_ge hi0_le hacc0_lt hacc0_F hpref0
    have run_tail : ∀ (body : Slice koala_bear.KoalaBear → U64 → Usize → Result (ControlFlow (Slice koala_bear.KoalaBear × U64 × Usize) (Slice koala_bear.KoalaBear × U64))),
        (∀ p' a' i', body p' a' i' = koala_bear.batch_inv_prefixes_loop1.body xs nU p' a' i') →
        ∃ y : Slice koala_bear.KoalaBear × U64,
          loop (fun (p', a', i') => body p' a' i') (p0, acc0, i0) = .ok y ∧
          y.1.val.length = prefixes.val.length ∧ y.2.val < p ∧ (y.2.val : F) = prefProd xs N ∧
          ∀ k < N, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k := by
      intro body hbody
      refine loop_spec (fun (x : Slice koala_bear.KoalaBear × U64 × Usize) => body x.1 x.2.1 x.2.2)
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
        rw [hbody]; unfold koala_bear.batch_inv_prefixes_loop1.body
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
        rw [hbody]; unfold koala_bear.batch_inv_prefixes_loop1.body
        simp only [hnlt, ↓reduceIte]
        exact ⟨(pr, acc), rfl, hprl, hacc_lt, by rwa [hiN] at hacc_F, by rwa [hiN] at hpr⟩
    exact ⟨run_tail _ (fun _ _ _ => rfl), run_tail _ (fun _ _ _ => rfl)⟩
  -- Initial element 0
  obtain ⟨_, back0, himu0, _, hback0⟩ := inv_slice_imu prefixes 0#usize (by change 0 < _; omega)
  have hx0 := inv_slice_idx xs 0#usize (by change 0 < _; omega)
  set s0 := back0 koala_bear.KoalaBear.ONE
  have hs0_len : s0.val.length = prefixes.val.length := (hback0 koala_bear.KoalaBear.ONE).1
  have hs0_get : ∀ k < 1, (s0.val.getD k 0#u32).val < p ∧ ((s0.val.getD k 0#u32).val : F) = prefProd xs k := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    dsimp only [s0]; rw [(hback0 koala_bear.KoalaBear.ONE).2 0]; simp only [show (0#usize).val = 0 from rfl, ↓reduceIte]
    exact ⟨by unfold koala_bear.KoalaBear.ONE; decide, by unfold prefProd koala_bear.KoalaBear.ONE; simp⟩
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
        ∃ y : Slice koala_bear.KoalaBear × U64 × Usize,
          koala_bear.batch_inv_prefixes_loop0 xs s0 acc0 1#usize lim = .ok y ∧
          1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = prefixes.val.length ∧
          y.2.1.val < p ∧ (y.2.1.val : F) = prefProd xs y.2.2.val ∧
          ∀ k < y.2.2.val, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k := by
      unfold koala_bear.batch_inv_prefixes_loop0
      refine loop_spec (fun (x : Slice koala_bear.KoalaBear × U64 × Usize) => koala_bear.batch_inv_prefixes_loop0.body xs lim x.1 x.2.1 x.2.2)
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
        unfold koala_bear.batch_inv_prefixes_loop0.body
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
        unfold koala_bear.batch_inv_prefixes_loop0.body
        simp only [hnlt, ↓reduceIte]
        exact ⟨(pr, acc, i), rfl, hi_ge, hi_le, hprl, hacc_lt, hacc_F, hpr⟩
    dsimp only at hi1_ge hi1_le hp1_len hacc1_lt hacc1_F hp1
    obtain ⟨⟨p2, acc2⟩, hloop1, hp2_len, hacc2_lt, hacc2_F, hp2⟩ :=
      (tail_step p1 acc1 i1 hp1_len hi1_ge hi1_le hacc1_lt hacc1_F hp1).1
    dsimp only at hp2_len hacc2_lt hacc2_F hp2
    refine ⟨UScalar.cast .U32 acc2, p2, ?_, hp2_len,
      by rw [cast32 (lt_trans hacc2_lt (by decide))]; exact hacc2_lt,
      by rw [cast32 (lt_trans hacc2_lt (by decide))]; exact hacc2_F, hp2⟩
    unfold koala_bear.batch_inv_prefixes
    dsimp only [s0, acc0, lim, nU] at hN4 hloop0 hloop1
    simp only [himu0, hx0, hN4, ↓reduceIte, lift, bind_ok, uncurry_pair, hloop0, hloop1]
  · obtain ⟨⟨p1, acc1⟩, hloop2, hp1_len, hacc1_lt, hacc1_F, hp1⟩ :=
      (tail_step s0 acc0 1#usize hs0_len (by change 1 ≤ (1#usize).val; decide) (by change 1 ≤ N; omega) hacc0_lt hacc0_F hs0_get).2
    dsimp only at hp1_len hacc1_lt hacc1_F hp1
    refine ⟨UScalar.cast .U32 acc1, p1, ?_, hp1_len,
      by rw [cast32 (lt_trans hacc1_lt (by decide))]; exact hacc1_lt,
      by rw [cast32 (lt_trans hacc1_lt (by decide))]; exact hacc1_F, hp1⟩
    unfold koala_bear.batch_inv_prefixes
    dsimp only [s0, acc0, nU] at hN4 hloop2
    simp only [himu0, hx0, hN4, ↓reduceIte, lift, bind_ok, uncurry_pair, hloop2]

private theorem prefProd_eq_zero_iff (xs : Slice koala_bear.KoalaBear)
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
private theorem batch_inv_into_core (xs out : Slice koala_bear.KoalaBear)
    (hxs : ∀ j < xs.val.length, (xs.val.getD j 0#u32).val < p) :
    ∃ (ok_b : Bool) (out' : Slice koala_bear.KoalaBear),
      koala_bear.KoalaBear.batch_inv_into xs out = .ok (ok_b, out') ∧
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
    unfold koala_bear.KoalaBear.batch_inv_into; dsimp only [nU] at hlen; simp only [hlen, ↓reduceIte]
  · have hlen_eq : out.val.length = N := by
      have h : Slice.len out = nU := by
        by_contra hne; exact hlen (bne_iff_ne.mpr hne)
      have hv := congrArg UScalar.val h
      rwa [Slice.len_val, Slice.length, hnU] at hv
    by_cases hN0 : nU = 0#usize
    · have hN0' : N = 0 := by rw [← hnU, hN0]; rfl
      refine ⟨true, out, ?_, rfl, ⟨fun _ => ⟨hlen_eq, fun k hk => by omega⟩, fun _ => rfl⟩, fun _ k hk => by omega⟩
      unfold koala_bear.KoalaBear.batch_inv_into; dsimp only [nU] at hlen hN0; rw [ite_eq_right hlen]; simp only [hN0, ↓reduceIte]
    · have hNpos : 0 < N := by
        by_contra h; apply hN0; exact UScalar.eq_of_val_eq (by rw [hnU]; change N = 0; omega)
      obtain ⟨acc, out1, hpref, hout1_len, hacc_lt, hacc_F, hout1⟩ :=
        batch_inv_prefixes_correct xs out hNpos (le_of_eq hlen_eq.symm) hxs
      by_cases hacc0 : acc.val = 0
      · have hinv0 := (try_inv_correct acc hacc_lt).1 hacc0
        have hex0 : ∃ k < N, (xs.val.getD k 0#u32).val = 0 := by
          rw [← prefProd_eq_zero_iff xs hxs, ← hacc_F, hacc0]; rfl
        refine ⟨false, out1, ?_, hout1_len, ?_, by simp⟩
        · unfold koala_bear.KoalaBear.batch_inv_into
          dsimp only [nU] at hlen hN0
          rw [ite_eq_right hlen]
          simp only [hN0, ↓reduceIte, hpref, hinv0, bind_ok, uncurry_pair]
        · constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨_, hnz⟩; obtain ⟨k, hk, h0⟩ := hex0; exact absurd h0 (hnz k hk)
      · obtain ⟨v, hinv, Bv, Fv0, _⟩ := (try_inv_correct acc hacc_lt).2 hacc0
        have Fv : (v.val : F) * (acc.val : F) = 1 := by rw [mul_comm]; exact Fv0
        have hnz : ∀ k < N, (xs.val.getD k 0#u32).val ≠ 0 := by
          intro k hk h0
          have h0' : prefProd xs N = 0 := (prefProd_eq_zero_iff xs hxs).mpr ⟨k, hk, h0⟩
          rw [← hacc_F] at h0'
          have : (v.val : F) * 0 = 1 := by rw [← h0']; exact Fv
          simp at this
        have hinv_prod : (v.val : F) * prefProd xs N = 1 := by rwa [hacc_F] at Fv
        -- Helper for one backward update at index j' = j - 1
        have bstep : ∀ (o : Slice koala_bear.KoalaBear) (ia : U64) (j : Usize),
            o.val.length = N → 1 < j.val → j.val ≤ N → ia.val < p →
            (ia.val : F) = (v.val : F) * suffProd xs j.val N →
            (∀ k < j.val, (o.val.getD k 0#u32).val < p ∧ ((o.val.getD k 0#u32).val : F) = prefProd xs k) →
            (∀ k, j.val ≤ k → k < N → (o.val.getD k 0#u32).val < p ∧
              ((o.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) →
            ∃ (o' : Slice koala_bear.KoalaBear) (ia' : U64) (r : U64),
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
            ∃ y : Slice koala_bear.KoalaBear × U64 × Usize,
              koala_bear.KoalaBear.batch_inv_into_loop0 xs out1 nU ia0 nU = .ok y ∧
              1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = N ∧
              y.2.1.val < p ∧ (y.2.1.val : F) = (v.val : F) * suffProd xs y.2.2.val N ∧
              (∀ k < y.2.2.val, (y.1.val.getD k 0#u32).val < p ∧ ((y.1.val.getD k 0#u32).val : F) = prefProd xs k) ∧
              (∀ k, y.2.2.val ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold koala_bear.KoalaBear.batch_inv_into_loop0
          refine loop_spec (fun (x : Slice koala_bear.KoalaBear × U64 × Usize) => koala_bear.KoalaBear.batch_inv_into_loop0.body xs nU x.1 x.2.1 x.2.2)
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
            unfold koala_bear.KoalaBear.batch_inv_into_loop0.body
            simp only [hj5, hjn, ↓reduceIte, p64_ok, lift, bind_ok,
              hx0, ho0, hr0, hu0, hia1, hx1, ho1, hr1, hu1, hia2, hx2, ho2, hr2, hu2, hia3, hx3, ho3, hr3, hu3, hia4]
            refine ⟨(o4, ia4, Usize.wrapping_sub j 4#usize), rfl, by dsimp only; rw [es4]; omega, by dsimp only; rw [es4]; omega,
              by dsimp only; rw [es4]; omega, hl4, Bi4, by dsimp only; rw [es4]; exact Fi4,
              by dsimp only; rw [es4]; exact hlo4, by dsimp only; rw [es4]; exact hhi4⟩
          · rintro ⟨o, ia, j⟩ ⟨hj_ge, hj_le, hrem, hol, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hol hia_lt hia_F hlo hhi ⊢
            have hlt5 : ¬ j ≥ 5#usize := by change ¬ 5 ≤ j.val; omega
            unfold koala_bear.KoalaBear.batch_inv_into_loop0.body
            simp only [hlt5, ↓reduceIte]
            exact ⟨(o, ia, j), rfl, hj_ge, hj_le, hol, hia_lt, hia_F, hlo, hhi⟩
        dsimp only at hj1_ge hj1_le hout2_len hia1_lt hia1_F hout2_lo hout2_hi
        -- Loop 1: scalar backward tail
        obtain ⟨⟨out3, ia2⟩, hloop1, hout3_len, hia2_lt, hia2_F, hout3_hi⟩ :
            ∃ y : Slice koala_bear.KoalaBear × U64,
              koala_bear.KoalaBear.batch_inv_into_loop1 xs out2 nU ia1 j1 = .ok y ∧
              y.1.val.length = N ∧ y.2.val < p ∧ (y.2.val : F) = (v.val : F) * suffProd xs 1 N ∧
              (∀ k, 1 ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold koala_bear.KoalaBear.batch_inv_into_loop1
          refine loop_spec (fun (x : Slice koala_bear.KoalaBear × U64 × Usize) => koala_bear.KoalaBear.batch_inv_into_loop1.body xs nU x.1 x.2.1 x.2.2)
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
            unfold koala_bear.KoalaBear.batch_inv_into_loop1.body
            simp only [hj1, hjn, ↓reduceIte, p64_ok, lift, bind_ok, hx, ho, hr, hu, hia']
            exact ⟨(o', ia', Usize.wrapping_sub j 1#usize), rfl, by dsimp only; rw [es1]; omega, by dsimp only; rw [es1]; omega,
              by dsimp only; rw [es1]; omega, hl', Bi', by dsimp only; rw [es1]; exact Fi', by dsimp only; rw [es1]; exact hlo', by dsimp only; rw [es1]; exact hhi'⟩
          · rintro ⟨o, ia, j⟩ ⟨hj_ge, hj_le, hrem, hol, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hol hia_lt hia_F hlo hhi ⊢
            have hng : ¬ j > 1#usize := by change ¬ 1 < j.val; omega
            have hj_eq : j.val = 1 := by omega
            unfold koala_bear.KoalaBear.batch_inv_into_loop1.body
            simp only [hng, ↓reduceIte]
            exact ⟨(o, ia), rfl, hol, hia_lt, by rwa [hj_eq] at hia_F, by rwa [hj_eq] at hhi⟩
        dsimp only at hout3_len hia2_lt hia2_F hout3_hi
        obtain ⟨out4, hu0, hout4_len, hout4_get⟩ := inv_slice_upd out3 0#usize (UScalar.cast .U32 ia2) (by change 0 < _; omega)
        refine ⟨true, out4, ?_, by omega, ⟨fun _ => ⟨hlen_eq, hnz⟩, fun _ => rfl⟩, ?_⟩
        · unfold koala_bear.KoalaBear.batch_inv_into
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
private theorem batch_inv_core (xs scratch : Slice koala_bear.KoalaBear)
    (hxs : ∀ j < xs.val.length, (xs.val.getD j 0#u32).val < p) :
    ∃ (ok_b : Bool) (xs' scratch' : Slice koala_bear.KoalaBear),
      koala_bear.KoalaBear.batch_inv xs scratch = .ok (ok_b, xs', scratch') ∧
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
    unfold koala_bear.KoalaBear.batch_inv; dsimp only [nU] at hlen; simp only [hlen, ↓reduceIte]
  · have hlen_ge : N ≤ scratch.val.length := by
      have h : ¬ (Slice.len scratch).val < nU.val := hlen
      rw [Slice.len_val, Slice.length, hnU] at h; omega
    by_cases hN0 : nU = 0#usize
    · have hN0' : N = 0 := by rw [← hnU, hN0]; rfl
      refine ⟨true, xs, scratch, ?_, rfl, ⟨fun _ => ⟨hlen_ge, fun k hk => by omega⟩, fun _ => rfl⟩, by simp, fun _ k hk => by omega⟩
      unfold koala_bear.KoalaBear.batch_inv; dsimp only [nU] at hlen hN0; rw [ite_eq_right hlen]; simp only [hN0, ↓reduceIte]
    · have hNpos : 0 < N := by
        by_contra h; apply hN0; exact UScalar.eq_of_val_eq (by rw [hnU]; change N = 0; omega)
      obtain ⟨acc, scr1, hpref, hscr1_len, hacc_lt, hacc_F, hscr1⟩ :=
        batch_inv_prefixes_correct xs scratch hNpos hlen_ge hxs
      by_cases hacc0 : acc.val = 0
      · have hinv0 := (try_inv_correct acc hacc_lt).1 hacc0
        have hex0 : ∃ k < N, (xs.val.getD k 0#u32).val = 0 := by
          rw [← prefProd_eq_zero_iff xs hxs, ← hacc_F, hacc0]; rfl
        refine ⟨false, xs, scr1, ?_, rfl, ?_, fun _ => rfl, by simp⟩
        · unfold koala_bear.KoalaBear.batch_inv
          dsimp only [nU] at hlen hN0
          simp only [hlen, ↓reduceIte, hN0, hpref, hinv0, bind_ok, uncurry_pair]
        · constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨_, hnz⟩; obtain ⟨k, hk, h0⟩ := hex0; exact absurd h0 (hnz k hk)
      · obtain ⟨v, hinv, Bv, Fv0, _⟩ := (try_inv_correct acc hacc_lt).2 hacc0
        have Fv : (v.val : F) * (acc.val : F) = 1 := by rw [mul_comm]; exact Fv0
        have hnz : ∀ k < N, (xs.val.getD k 0#u32).val ≠ 0 := by
          intro k hk h0
          have h0' : prefProd xs N = 0 := (prefProd_eq_zero_iff xs hxs).mpr ⟨k, hk, h0⟩
          rw [← hacc_F] at h0'
          have : (v.val : F) * 0 = 1 := by rw [← h0']; exact Fv
          simp at this
        have hinv_prod : (v.val : F) * prefProd xs N = 1 := by rwa [hacc_F] at Fv
        -- Helper for one in-place backward step at j - 1
        have bstep : ∀ (x : Slice koala_bear.KoalaBear) (ia : U64) (j : Usize),
            x.val.length = N → 1 < j.val → j.val ≤ N → ia.val < p →
            (ia.val : F) = (v.val : F) * suffProd xs j.val N →
            (∀ k < j.val, x.val.getD k 0#u32 = xs.val.getD k 0#u32) →
            (∀ k, j.val ≤ k → k < N → (x.val.getD k 0#u32).val < p ∧
              ((x.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) →
            ∃ (x' : Slice koala_bear.KoalaBear) (ia' : U64) (r : U64),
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
            ∃ y : Slice koala_bear.KoalaBear × U64 × Usize,
              koala_bear.batch_inv_finish_in_place_loop0 xs scr1 nU ia0 nU = .ok y ∧
              1 ≤ y.2.2.val ∧ y.2.2.val ≤ N ∧ y.1.val.length = N ∧
              y.2.1.val < p ∧ (y.2.1.val : F) = (v.val : F) * suffProd xs y.2.2.val N ∧
              (∀ k < y.2.2.val, y.1.val.getD k 0#u32 = xs.val.getD k 0#u32) ∧
              (∀ k, y.2.2.val ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold koala_bear.batch_inv_finish_in_place_loop0
          refine loop_spec (fun (x : Slice koala_bear.KoalaBear × U64 × Usize) => koala_bear.batch_inv_finish_in_place_loop0.body scr1 nU x.1 x.2.1 x.2.2)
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
            unfold koala_bear.batch_inv_finish_in_place_loop0.body
            simp only [hj5, hjn, ↓reduceIte, p64_ok, lift, bind_ok,
              hx0, hp0, hr0, hu0, hia1, hx1, hp1, hr1, hu1, hia2, hx2, hp2, hr2, hu2, hia3, hx3, hp3, hr3, hu3, hia4]
            refine ⟨(x4, ia4, Usize.wrapping_sub j 4#usize), rfl, by dsimp only; rw [es4]; omega, by dsimp only; rw [es4]; omega,
              by dsimp only; rw [es4]; omega, hl4, Bi4, by dsimp only; rw [es4]; exact Fi4,
              by dsimp only; rw [es4]; exact hlo4, by dsimp only; rw [es4]; exact hhi4⟩
          · rintro ⟨x, ia, j⟩ ⟨hj_ge, hj_le, hrem, hxl, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hxl hia_lt hia_F hlo hhi ⊢
            have hlt5 : ¬ j ≥ 5#usize := by change ¬ 5 ≤ j.val; omega
            unfold koala_bear.batch_inv_finish_in_place_loop0.body
            simp only [hlt5, ↓reduceIte]
            exact ⟨(x, ia, j), rfl, hj_ge, hj_le, hxl, hia_lt, hia_F, hlo, hhi⟩
        dsimp only at hj1_ge hj1_le hxs1_len hia1_lt hia1_F hxs1_lo hxs1_hi
        -- Loop 1: scalar in-place backward tail
        obtain ⟨⟨xs2, ia2⟩, hloop1, hxs2_len, hia2_lt, hia2_F, hxs2_hi⟩ :
            ∃ y : Slice koala_bear.KoalaBear × U64,
              koala_bear.batch_inv_finish_in_place_loop1 xs1 scr1 nU ia1 j1 = .ok y ∧
              y.1.val.length = N ∧ y.2.val < p ∧ (y.2.val : F) = (v.val : F) * suffProd xs 1 N ∧
              (∀ k, 1 ≤ k → k < N → (y.1.val.getD k 0#u32).val < p ∧
                ((y.1.val.getD k 0#u32).val : F) * ((xs.val.getD k 0#u32).val : F) = 1) := by
          unfold koala_bear.batch_inv_finish_in_place_loop1
          refine loop_spec (fun (x : Slice koala_bear.KoalaBear × U64 × Usize) => koala_bear.batch_inv_finish_in_place_loop1.body scr1 nU x.1 x.2.1 x.2.2)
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
            unfold koala_bear.batch_inv_finish_in_place_loop1.body
            simp only [hj1, hjn, ↓reduceIte, p64_ok, lift, bind_ok, hx, hp', hr, hu, hia']
            exact ⟨(x', ia', Usize.wrapping_sub j 1#usize), rfl, by dsimp only; rw [es1]; omega, by dsimp only; rw [es1]; omega,
              by dsimp only; rw [es1]; omega, hl', Bi', by dsimp only; rw [es1]; exact Fi', by dsimp only; rw [es1]; exact hlo', by dsimp only; rw [es1]; exact hhi'⟩
          · rintro ⟨x, ia, j⟩ ⟨hj_ge, hj_le, hrem, hxl, hia_lt, hia_F, hlo, hhi⟩
            dsimp only at hj_ge hj_le hrem hxl hia_lt hia_F hlo hhi ⊢
            have hng : ¬ j > 1#usize := by change ¬ 1 < j.val; omega
            have hj_eq : j.val = 1 := by omega
            unfold koala_bear.batch_inv_finish_in_place_loop1.body
            simp only [hng, ↓reduceIte]
            exact ⟨(x, ia), rfl, hxl, hia_lt, by rwa [hj_eq] at hia_F, by rwa [hj_eq] at hhi⟩
        dsimp only at hxs2_len hia2_lt hia2_F hxs2_hi
        obtain ⟨xs3, hu0, hxs3_len, hxs3_get⟩ := inv_slice_upd xs2 0#usize (UScalar.cast .U32 ia2) (by change 0 < _; omega)
        have hfin : koala_bear.batch_inv_finish_in_place xs scr1 v = .ok xs3 := by
          unfold koala_bear.batch_inv_finish_in_place
          dsimp only [nU, ia0] at hloop0 hloop1
          simp only [lift, bind_ok, uncurry_pair, hloop0, hloop1, hu0]
        refine ⟨true, xs3, scr1, ?_, by omega, ⟨fun _ => ⟨hlen_ge, hnz⟩, fun _ => rfl⟩, by simp, ?_⟩
        · unfold koala_bear.KoalaBear.batch_inv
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

/-- **`KoalaBear::batch_inv`**: returns `true` iff `scratch.len ≥ vals.len` and every entry of `vals`
is nonzero; on `false` `vals` is unchanged; on `true` every output entry is canonical and is the
multiplicative inverse of the corresponding input entry in `FKB`. -/
theorem batch_inv_correct (vals scratch : Slice koala_bear.KoalaBear)
    (hv : ∀ i < vals.val.length, (vals.val.getD i default).val < pKB) :
    ∃ (okb : Bool) (vals' scratch' : Slice koala_bear.KoalaBear),
      koala_bear.KoalaBear.batch_inv vals scratch = .ok (okb, vals', scratch') ∧
      (okb = true ↔ vals.val.length = 0 ∨
        (vals.val.length ≤ scratch.val.length ∧ ∀ i < vals.val.length, (vals.val.getD i default).val ≠ 0)) ∧
      (okb = false → vals' = vals) ∧
      (okb = true → vals'.val.length = vals.val.length ∧
        ∀ i < vals.val.length,
          (vals'.val.getD i default).val < pKB ∧
          ((vals'.val.getD i default).val : FKB) * ((vals.val.getD i default).val : FKB) = 1) := by
  obtain ⟨okb, vals', scratch', hrun, hlen, hiff, hfalse, htrue⟩ := batch_inv_core vals scratch hv
  refine ⟨okb, vals', scratch', hrun, ?_, hfalse, fun h => ⟨hlen, htrue h⟩⟩
  rw [hiff]
  constructor
  · intro h; exact Or.inr h
  · rintro (h0 | h)
    · exact ⟨by omega, fun i hi => by omega⟩
    · exact h

/-- **`KoalaBear::batch_inv_into`**: writes inverses of `xs` into `out`, returning `true` iff
`out.len == xs.len` and every entry of `xs` is nonzero. -/
theorem batch_inv_into_correct (xs out : Slice koala_bear.KoalaBear)
    (hv : ∀ i < xs.val.length, (xs.val.getD i default).val < pKB) :
    ∃ (okb : Bool) (out' : Slice koala_bear.KoalaBear),
      koala_bear.KoalaBear.batch_inv_into xs out = .ok (okb, out') ∧
      out'.val.length = out.val.length ∧
      (okb = true ↔ out.val.length = xs.val.length ∧ ∀ i < xs.val.length, (xs.val.getD i default).val ≠ 0) ∧
      (okb = true → ∀ i < xs.val.length,
        (out'.val.getD i default).val < pKB ∧
        ((out'.val.getD i default).val : FKB) * ((xs.val.getD i default).val : FKB) = 1) :=
  batch_inv_into_core xs out hv

/-- Mathematical polynomial evaluation `∑_{j < n} coeffs[j] * x^j` in `FKB`. -/
def polyEvalKB (coeffs : Slice koala_bear.KoalaBear) (x : FKB) : FKB :=
  ∑ j ∈ Finset.range coeffs.val.length, ((coeffs.val.getD j default).val : FKB) * x ^ j

/-- **`KoalaBear::eval_poly`**: evaluates `∑_{j < n} coeffs[j] * x^j` in `FKB` via 4-step Horner
accumulation, returning a canonical element without panicking or overflowing. -/
theorem eval_poly_correct (coeffs : Slice koala_bear.KoalaBear) (x : koala_bear.KoalaBear)
    (hc : ∀ i < coeffs.val.length, (coeffs.val.getD i default).val < pKB) (hx : x.val < pKB) :
    ∃ r : koala_bear.KoalaBear, koala_bear.KoalaBear.eval_poly coeffs x = .ok r ∧
      r.val < pKB ∧ (r.val : FKB) = polyEvalKB coeffs (x.val : FKB) := by
  have hp : pKB = 2130706433 := rfl
  let xf : FKB := (x.val : FKB)
  have horner1 : ∀ (cs : Slice koala_bear.KoalaBear) (acc0 : U64) (m : Usize),
      m.val = cs.val.length → acc0.val < pKB → (∀ i < cs.val.length, (cs.val.getD i default).val < pKB) →
      (∃ acc1, loop (fun s => koala_bear.KoalaBear.eval_poly_loop1.body (UScalar.cast .U64 koala_bear.P) cs (UScalar.cast .U64 x) s.1 s.2)
          (acc0, m) = .ok acc1 ∧ acc1.val < pKB ∧
          (acc1.val : FKB) = (acc0.val : FKB) * xf ^ cs.val.length + polyEvalKB cs xf) ∧
      (∃ acc1, loop (fun s => koala_bear.KoalaBear.eval_poly_loop2.body cs (UScalar.cast .U64 x) s.1 s.2)
          (acc0, m) = .ok acc1 ∧ acc1.val < pKB ∧
          (acc1.val : FKB) = (acc0.val : FKB) * xf ^ cs.val.length + polyEvalKB cs xf) := by
    intro cs acc0 m hm hacc0 hcs
    let I : ℕ → (U64 × Usize) → Prop := fun k s =>
      let (acc, i) := s
      i.val = k ∧ k ≤ cs.val.length ∧ acc.val < pKB ∧
      (acc.val : FKB) * xf ^ k + (∑ j ∈ Finset.range k, ((cs.val.getD j default).val : FKB) * xf ^ j) =
        (acc0.val : FKB) * xf ^ cs.val.length + polyEvalKB cs xf
    let Q : U64 → Prop := fun r => r.val < pKB ∧ (r.val : FKB) = (acc0.val : FKB) * xf ^ cs.val.length + polyEvalKB cs xf
    have hstep_val : ∀ (acc : U64) (c : U32), acc.val < pKB → c.val < pKB →
        let r := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc (UScalar.cast .U64 x)) (UScalar.cast .U64 c)) (UScalar.cast .U64 koala_bear.P)
        r.val < pKB ∧ (r.val : FKB) = (acc.val : FKB) * xf + (c.val : FKB) := by
      intro acc c hacc hcv
      have := pbKB hacc hx
      refine ⟨by natifyKB; omgKB, ?_⟩
      have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc (UScalar.cast .U64 x)) (UScalar.cast .U64 c))
          (UScalar.cast .U64 koala_bear.P)).val = (acc.val * x.val + c.val) % pKB := by
        natifyKB; unwrapKB
      rw [e]; tofieldKB
    constructor
    · refine loop_spec _ I Q ?_ ?_ cs.val.length (acc0, m) ⟨hm, le_refl _, hacc0, rfl⟩
      · rintro k ⟨acc, i⟩ ⟨hi, hle, hacc, vacc⟩
        have hpos : i > 0#usize := by change 0 < i.val; omega
        have hi1 : (core.num.Usize.wrapping_sub i 1#usize).val = k := by
          rw [sub_usize_val (by change 1 ≤ i.val; omega)]; change i.val - 1 = k; omega
        obtain ⟨hacc', vacc'⟩ := hstep_val acc (cs.val.getD k default) hacc (hcs k (by omega))
        unfold koala_bear.KoalaBear.eval_poly_loop1.body
        simp only [hpos, ↓reduceIte, lift, bind_ok, slice_idx_k cs _ k hi1 (by omega), remP]
        refine ⟨_, rfl, hi1, by omega, hacc', ?_⟩
        rw [vacc', ← vacc, Finset.sum_range_succ, pow_succ]; ring
      · rintro ⟨acc, i⟩ ⟨hi, _, hacc, vacc⟩
        have hnpos : ¬ (i > 0#usize) := by change ¬ 0 < i.val; omega
        unfold koala_bear.KoalaBear.eval_poly_loop1.body
        simp only [hnpos, ↓reduceIte]
        exact ⟨acc, rfl, hacc, by simpa [hi] using vacc⟩
    · refine loop_spec _ I Q ?_ ?_ cs.val.length (acc0, m) ⟨hm, le_refl _, hacc0, rfl⟩
      · rintro k ⟨acc, i⟩ ⟨hi, hle, hacc, vacc⟩
        have hpos : i > 0#usize := by change 0 < i.val; omega
        have hi1 : (core.num.Usize.wrapping_sub i 1#usize).val = k := by
          rw [sub_usize_val (by change 1 ≤ i.val; omega)]; change i.val - 1 = k; omega
        obtain ⟨hacc', vacc'⟩ := hstep_val acc (cs.val.getD k default) hacc (hcs k (by omega))
        unfold koala_bear.KoalaBear.eval_poly_loop2.body
        simp only [hpos, ↓reduceIte, lift, bind_ok, slice_idx_k cs _ k hi1 (by omega), P64_ok, remP]
        refine ⟨_, rfl, hi1, by omega, hacc', ?_⟩
        rw [vacc', ← vacc, Finset.sum_range_succ, pow_succ]; ring
      · rintro ⟨acc, i⟩ ⟨hi, _, hacc, vacc⟩
        have hnpos : ¬ (i > 0#usize) := by change ¬ 0 < i.val; omega
        unfold koala_bear.KoalaBear.eval_poly_loop2.body
        simp only [hnpos, ↓reduceIte]
        exact ⟨acc, rfl, hacc, by simpa [hi] using vacc⟩
  unfold koala_bear.KoalaBear.eval_poly koala_bear.KoalaBear.eval_poly_loop0 koala_bear.KoalaBear.eval_poly_loop1 koala_bear.KoalaBear.eval_poly_loop2
  simp only [lift, bind_ok]
  have h4v : (4#usize).val = 4 := rfl
  by_cases hge : coeffs.val.length ≥ 4
  · have hge' : Slice.len coeffs ≥ 4#usize := by
      change (4#usize).val ≤ (Slice.len coeffs).val; simp only [Slice.len_val, Slice.length, h4v]; exact hge
    simp only [hge', ↓reduceIte, P64_ok, remP, bind_ok]
    set x1 : U64 := UScalar.cast .U64 x
    set x2 : U64 := umod (core.num.U64.wrapping_mul x1 x1) (UScalar.cast .U64 koala_bear.P)
    set x3 : U64 := umod (core.num.U64.wrapping_mul x2 x1) (UScalar.cast .U64 koala_bear.P)
    set x4 : U64 := umod (core.num.U64.wrapping_mul x2 x2) (UScalar.cast .U64 koala_bear.P)
    have hx1 : x1.val = x.val := cast64 x
    have := pbKB hx hx
    have hx2 : x2.val = x.val * x.val % pKB := by simp only [x2, x1]; natifyKB; unwrapKB
    have Bx2 : x2.val < pKB := by rw [hx2]; exact Nat.mod_lt _ (by decide)
    have := pbKB Bx2 hx; have := pbKB Bx2 Bx2
    have hx3 : x3.val = x2.val * x.val % pKB := by simp only [x3, x1]; natifyKB; unwrapKB
    have Bx3 : x3.val < pKB := by rw [hx3]; exact Nat.mod_lt _ (by decide)
    have hx4 : x4.val = x2.val * x2.val % pKB := by simp only [x4]; natifyKB; unwrapKB
    have Bx4 : x4.val < pKB := by rw [hx4]; exact Nat.mod_lt _ (by decide)
    have Fx2 : (x2.val : FKB) = xf ^ 2 := by rw [hx2]; tofieldKB
    have Fx3 : (x3.val : FKB) = xf ^ 3 := by rw [hx3, ZMod.natCast_mod, Nat.cast_mul, Fx2]; ring
    have Fx4 : (x4.val : FKB) = xf ^ 4 := by rw [hx4, ZMod.natCast_mod, Nat.cast_mul, Fx2]; ring
    let I0 : ℕ → (Slice koala_bear.KoalaBear × U64) → Prop := fun q s =>
      let (cs, acc) := s
      q = cs.val.length / 4 ∧ cs.val.length ≤ coeffs.val.length ∧ cs.val = coeffs.val.take cs.val.length ∧
      acc.val < pKB ∧ (acc.val : FKB) * xf ^ cs.val.length + polyEvalKB cs xf = polyEvalKB coeffs xf
    let P0 : (Slice koala_bear.KoalaBear × U64) → Prop := fun s =>
      let (cs, acc) := s
      cs.val.length ≤ coeffs.val.length ∧ cs.val = coeffs.val.take cs.val.length ∧
      acc.val < pKB ∧ (acc.val : FKB) * xf ^ cs.val.length + polyEvalKB cs xf = polyEvalKB coeffs xf
    have hloop0 : ∃ y, loop (fun s => koala_bear.KoalaBear.eval_poly_loop0.body (UScalar.cast .U64 koala_bear.P) x1 x2 x3 x4 s.1 s.2)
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
        have hcs_elem : ∀ j < cs.val.length, (cs.val.getD j default).val < pKB := fun j hj => by
          rw [htk]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]
          exact hc j (by omega)
        have Bt3 : ((cs.drop k).val.getD 3 default).val < pKB := by rw [htail_get 3 (by omega)]; exact hcs_elem _ (by omega)
        have Bt2 : ((cs.drop k).val.getD 2 default).val < pKB := by rw [htail_get 2 (by omega)]; exact hcs_elem _ (by omega)
        have Bt1 : ((cs.drop k).val.getD 1 default).val < pKB := by rw [htail_get 1 (by omega)]; exact hcs_elem _ (by omega)
        have Bt0 : ((cs.drop k).val.getD 0 default).val < pKB := by rw [htail_get 0 (by omega)]; exact hcs_elem _ (by omega)
        have := pbKB hacc Bx4; have := pbKB Bt3 Bx3; have := pbKB Bt2 Bx2; have := pbKB Bt1 hx
        unfold koala_bear.KoalaBear.eval_poly_loop0.body
        dsimp only
        simp only [hc4, ↓reduceIte, lift, bind_ok, hdrop,
          slice_idx_k (cs.drop (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize)) 3#usize 3 rfl (by dsimp only [k] at htail_len; omega),
          slice_idx_k (cs.drop (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize)) 2#usize 2 rfl (by dsimp only [k] at htail_len; omega),
          slice_idx_k (cs.drop (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize)) 1#usize 1 rfl (by dsimp only [k] at htail_len; omega),
          slice_idx_k (cs.drop (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize)) 0#usize 0 rfl (by dsimp only [k] at htail_len; omega),
          remP, htake]
        refine ⟨_, rfl, by omega, by omega, ?_, by natifyKB; omgKB, ?_⟩
        · rw [hcs1_val, show (core.num.Usize.wrapping_sub (Slice.len cs) 4#usize).val = cs.val.length - 4 from hk,
            List.length_take, Nat.min_eq_left (by omega)]
          conv_lhs => arg 2; rw [htk]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        · have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
              (core.num.U64.wrapping_add (core.num.U64.wrapping_mul acc x4)
                (core.num.U64.wrapping_mul (UScalar.cast .U64 ((cs.drop k).val.getD 3 default)) x3))
              (core.num.U64.wrapping_mul (UScalar.cast .U64 ((cs.drop k).val.getD 2 default)) x2))
              (core.num.U64.wrapping_mul (UScalar.cast .U64 ((cs.drop k).val.getD 1 default)) x1))
              (UScalar.cast .U64 ((cs.drop k).val.getD 0 default))) (UScalar.cast .U64 koala_bear.P)).val =
              (acc.val * x4.val + ((cs.drop k).val.getD 3 default).val * x3.val +
                ((cs.drop k).val.getD 2 default).val * x2.val +
                ((cs.drop k).val.getD 1 default).val * x1.val +
                ((cs.drop k).val.getD 0 default).val) % pKB := by
            natifyKB; rw [hx1]; unwrapKB
          rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Fx4, Fx3, Fx2, hx1,
            htail_get 3 (by omega), htail_get 2 (by omega), htail_get 1 (by omega), htail_get 0 (by omega)]
          have hpoly_split : polyEvalKB cs xf = polyEvalKB cs1 xf +
              ((cs.val.getD k.val default).val : FKB) * xf ^ k.val +
              ((cs.val.getD (k.val + 1) default).val : FKB) * xf ^ (k.val + 1) +
              ((cs.val.getD (k.val + 2) default).val : FKB) * xf ^ (k.val + 2) +
              ((cs.val.getD (k.val + 3) default).val : FKB) * xf ^ (k.val + 3) := by
            unfold polyEvalKB
            rw [show cs.val.length = k.val + 4 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, hcs1_len, hk]
            have hsum_eq : ∑ j ∈ Finset.range (cs.val.length - 4), ((cs.val.getD j default).val : FKB) * xf ^ j =
                ∑ j ∈ Finset.range (cs.val.length - 4), ((cs1.val.getD j default).val : FKB) * xf ^ j := by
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
        unfold koala_bear.KoalaBear.eval_poly_loop0.body
        simp only [hlt, ↓reduceIte]
        exact ⟨(cs, acc), rfl, hle, htk, hacc, vacc⟩
    obtain ⟨⟨cs1, acc⟩, hl0, hle1, htk1, hacc, vacc⟩ := hloop0
    have hcs1_b : ∀ i < cs1.val.length, (cs1.val.getD i default).val < pKB := fun i hi => by
      rw [htk1]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
      exact hc i (by omega)
    obtain ⟨acc1, hl1, hacc1, vacc1⟩ := (horner1 cs1 acc (Slice.len cs1) (by simp) hacc hcs1_b).1
    change ∃ r, (do
      let (coeffs1, acc) ← loop (fun s => koala_bear.KoalaBear.eval_poly_loop0.body (UScalar.cast .U64 koala_bear.P) x1 x2 x3 x4 s.1 s.2) (coeffs, 0#u64)
      let acc1 ← loop (fun s => koala_bear.KoalaBear.eval_poly_loop1.body (UScalar.cast .U64 koala_bear.P) coeffs1 x1 s.1 s.2) (acc, Slice.len coeffs1)
      ok (UScalar.cast .U32 acc1)) = ok r ∧ _
    rw [hl0]; simp only [bind_ok]
    change ∃ r, (do
      let acc1 ← loop (fun s => koala_bear.KoalaBear.eval_poly_loop1.body (UScalar.cast .U64 koala_bear.P) cs1 x1 s.1 s.2) (acc, Slice.len cs1)
      ok (UScalar.cast .U32 acc1)) = ok r ∧ _
    rw [hl1]; simp only [bind_ok]
    refine ⟨UScalar.cast .U32 acc1, rfl, ?_, ?_⟩
    · rw [cast32 (lt_trans hacc1 (by decide))]; exact hacc1
    · rw [cast32 (lt_trans hacc1 (by decide)), vacc1, vacc]
  · have hge' : ¬ (Slice.len coeffs ≥ 4#usize) := by
      intro h; change (4#usize).val ≤ (Slice.len coeffs).val at h
      simp only [Slice.len_val, Slice.length, h4v] at h; omega
    simp only [hge', ↓reduceIte]
    obtain ⟨acc1, hl2, hacc1, vacc1⟩ := (horner1 coeffs 0#u64 (Slice.len coeffs) (by simp) (by decide) hc).2
    rw [hl2]; simp only [bind_ok]
    refine ⟨UScalar.cast .U32 acc1, rfl, ?_, ?_⟩
    · rw [cast32 (lt_trans hacc1 (by decide))]; exact hacc1
    · rw [cast32 (lt_trans hacc1 (by decide)), vacc1]; simp [xf]

/-! ## Wide base operations and out-of-place batch inversion -/

/-- **`KoalaBear::add_wide`** computes `(a + b) mod pKB` on canonical `u64` inputs. -/
theorem add_wide_correct (a b : U64) (ha : a.val < pKB) (hb : b.val < pKB) :
    ∃ r : U64, koala_bear.KoalaBear.add_wide a b = .ok r ∧ r.val < pKB ∧ (r.val : FKB) = a.val + b.val := by
  unfold koala_bear.KoalaBear.add_wide
  simp only [P64_ok, remP, lift, bind_ok]
  refine ⟨_, rfl, by natifyKB; omgKB, ?_⟩
  have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) (UScalar.cast .U64 koala_bear.P))
      (UScalar.cast .U64 koala_bear.P)).val = (a.val + b.val + pKB) % pKB := by natifyKB; rw [p_val]; unwrapKB
  rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- **`KoalaBear::sub_wide`** computes `(a - b) mod pKB` on canonical `u64` inputs. -/
theorem sub_wide_correct (a b : U64) (ha : a.val < pKB) (hb : b.val < pKB) :
    ∃ r : U64, koala_bear.KoalaBear.sub_wide a b = .ok r ∧ r.val < pKB ∧ (r.val : FKB) = a.val - b.val := by
  unfold koala_bear.KoalaBear.sub_wide
  simp only [P64_ok, remP, lift, bind_ok]
  have h2p : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 koala_bear.P)).val = 2 * pKB := by
    rw [U64.wrapping_mul_val_eq, size64, P64_val]; change (2 * pKB) % 2 ^ 64 = 2 * pKB; omgKB
  refine ⟨_, rfl, by natifyKB; omgKB, ?_⟩
  have e : (umod (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a (U64.wrapping_mul 2#u64 (UScalar.cast .U64 koala_bear.P))) b)
      (UScalar.cast .U64 koala_bear.P)).val = (a.val + (2 * pKB - b.val)) % pKB := by
    natifyKB; rw [h2p]; omgKB
  rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omgKB), Nat.cast_mul, Nat.cast_ofNat,
    ZMod.natCast_self]; ring

/-- **`KoalaBear::mul_wide`** computes `(a * b) mod pKB` on canonical `u64` inputs. -/
theorem mul_wide_correct (a b : U64) (ha : a.val < pKB) (hb : b.val < pKB) :
    ∃ r : U64, koala_bear.KoalaBear.mul_wide a b = .ok r ∧ r.val < pKB ∧ (r.val : FKB) = a.val * b.val := by
  unfold koala_bear.KoalaBear.mul_wide
  simp only [P64_ok, remP, lift, bind_ok]
  have := pbKB ha hb
  refine ⟨_, rfl, by natifyKB; omgKB, ?_⟩
  have e : (umod (core.num.U64.wrapping_mul a b) (UScalar.cast .U64 koala_bear.P)).val = (a.val * b.val) % pKB := by
    natifyKB; unwrapKB
  rw [e]; tofieldKB

#print axioms add_wide_correct
#print axioms sub_wide_correct
#print axioms mul_wide_correct
#print axioms batch_inv_into_correct

#print axioms pKB_prime
#print axioms new_correct
#print axioms from_canonical_correct
#print axioms reduce_correct
#print axioms get_correct
#print axioms add_correct
#print axioms sub_correct
#print axioms neg_correct
#print axioms mul_correct
#print axioms square_correct
#print axioms dot_product_correct
#print axioms try_inv_correct
#print axioms batch_inv_correct
#print axioms eval_poly_correct
#print axioms from_le_bytes_correct
#print axioms to_le_bytes_correct
#print axioms bytes_roundtrip
#print axioms to_monty_correct
#print axioms from_monty_correct
#print axioms monty_roundtrip
#print axioms from_to_monty_roundtrip

end SolmathFields.Correct.KoalaBear
