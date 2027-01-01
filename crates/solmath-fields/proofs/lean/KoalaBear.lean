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

theorem p64_ok : koala_bear.P64 = .ok pKBU := by
  unfold koala_bear.P64 koala_bear.P; rfl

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

theorem P64_ok : koala_bear.P64 = .ok (UScalar.cast .U64 koala_bear.P) := by
  unfold koala_bear.P64; rfl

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
  have hp : pKB = 2130706433 := rfl
  let N := vals.val.length
  let n : Usize := Slice.len vals
  have hn : n.val = N := by simp [n, Slice.length, N]
  unfold koala_bear.KoalaBear.batch_inv koala_bear.KoalaBear.batch_inv_loop0 koala_bear.KoalaBear.batch_inv_loop1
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
      let I0 : ℕ → (Slice koala_bear.KoalaBear × U64 × Usize) → Prop := fun k s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ k = N - i.val ∧ sc.val.length = N ∧ acc.val < pKB ∧
        (acc.val : FKB) = ∏ m ∈ Finset.range i.val, ((vals.val.getD m default).val : FKB) ∧
        ∀ m < i.val, (sc.val.getD m default).val < pKB ∧
          ((sc.val.getD m default).val : FKB) = ∏ t ∈ Finset.range m, ((vals.val.getD t default).val : FKB)
      let P0 : (Slice koala_bear.KoalaBear × U64) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ acc.val < pKB ∧
        (acc.val : FKB) = ∏ m ∈ Finset.range N, ((vals.val.getD m default).val : FKB) ∧
        ∀ m < N, (sc.val.getD m default).val < pKB ∧
          ((sc.val.getD m default).val : FKB) = ∏ t ∈ Finset.range m, ((vals.val.getD t default).val : FKB)
      have hloop0 : ∃ y, loop (fun x => koala_bear.KoalaBear.batch_inv_loop0.body vals n x.1 x.2.1 x.2.2) (sc1, 1#u64, 0#usize) = .ok y ∧ P0 y := by
        refine loop_spec _ I0 P0 ?_ ?_ N (sc1, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, hsc1_len, by decide, by simp, fun m hm => by change m < 0 at hm; omega⟩
        · rintro k ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
          have hi : i < n := by change i.val < n.val; rw [hn]; omega
          have hiN : i.val < N := by omega
          have hvi := hv i.val hiN
          have := pbKB hacc hvi
          obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i (UScalar.cast .U32 acc) (by omega)
          have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
            have hnb := n.hBounds; rw [hn] at hnb
            exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
          unfold koala_bear.KoalaBear.batch_inv_loop0.body
          simp only [hi, ↓reduceIte, lift, bind_ok, hupd, slice_idx_ok vals i hiN, P64_ok, remP]
          refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hsc', List.length_set]; exact hsl,
            by natifyKB; omgKB, ?_, ?_⟩
          · have e : (umod (core.num.U64.wrapping_mul acc (UScalar.cast .U64 (vals.val.getD i.val default)))
                (UScalar.cast .U64 koala_bear.P)).val = acc.val * (vals.val.getD i.val default).val % pKB := by
              natifyKB; unwrapKB
            rw [e, ZMod.natCast_mod, Nat.cast_mul, vacc, his, Finset.prod_range_succ]
          · intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self,
                cast32 (lt_trans hacc (by decide))]
              exact ⟨hacc, vacc⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]
              exact hpref m (by omega)
        · rintro ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
          have hni : ¬ i < n := by change ¬ i.val < n.val; rw [hn]; omega
          have heq : i.val = N := by omega
          unfold koala_bear.KoalaBear.batch_inv_loop0.body
          simp only [hni, ↓reduceIte]
          exact ⟨(sc, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩
      obtain ⟨⟨sc2, acc⟩, hl0, hsc2_len, hacc, vacc, hpref⟩ := hloop0
      change ∃ okb vals' scratch', (do
        let (scratch2, acc) ← loop (fun x => koala_bear.KoalaBear.batch_inv_loop0.body vals n x.1 x.2.1 x.2.2) (sc1, 1#u64, 0#usize)
        let i1 ← lift (UScalar.cast .U32 acc)
        let o ← koala_bear.KoalaBear.try_inv i1
        match o with
        | none => ok (false, vals, bk scratch2)
        | some v =>
          let inv ← lift (UScalar.cast .U64 v)
          let vals1 ← loop (fun x => koala_bear.KoalaBear.batch_inv_loop1.body scratch2 x.1 x.2.1 x.2.2) (vals, inv, n)
          ok (true, vals1, bk scratch2)) = ok (okb, vals', scratch') ∧ _
      rw [hl0]; simp only [bind_ok, lift]
      set acc32 : koala_bear.KoalaBear := UScalar.cast .U32 acc
      change ∃ okb vals' scratch', (do
        let o ← koala_bear.KoalaBear.try_inv acc32
        match o with
        | none => ok (false, vals, bk sc2)
        | some v =>
          let vals1 ← loop (fun x => koala_bear.KoalaBear.batch_inv_loop1.body sc2 x.1 x.2.1 x.2.2) (vals, UScalar.cast .U64 v, n)
          ok (true, vals1, bk sc2)) = ok (okb, vals', scratch') ∧ _
      have hacc32 : acc32.val = acc.val := cast32 (lt_trans hacc (by decide))
      have Bacc32 : acc32.val < pKB := by rw [hacc32]; exact hacc
      have hzero_iff : acc32.val = 0 ↔ ∃ i < N, (vals.val.getD i default).val = 0 := by
        constructor
        · intro hz
          have hF : (∏ m ∈ Finset.range N, ((vals.val.getD m default).val : FKB)) = 0 := by
            rw [← vacc, ← hacc32, hz, Nat.cast_zero]
          obtain ⟨k, hk, hkf⟩ := prod_eq_zero_iffKB.mp hF
          exact ⟨k, hk, val_zeroKB (hv k hk) hkf⟩
        · rintro ⟨k, hk, hkz⟩
          have hF : (acc32.val : FKB) = 0 := by
            rw [hacc32, vacc]
            exact prod_eq_zero_iffKB.mpr ⟨k, hk, by rw [hkz, Nat.cast_zero]⟩
          exact val_zeroKB Bacc32 hF
      by_cases haz : acc32.val = 0
      · rw [(try_inv_correct acc32 Bacc32).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        refine ⟨false, vals, bk sc2, rfl, ?_, fun _ => rfl, fun h => by cases h⟩
        constructor
        · intro h; cases h
        · rintro (he | ⟨_, hall⟩)
          · exact absurd he h0
          · exact absurd hkz (hall k hk)
      · obtain ⟨v, ev, bv, vv, -⟩ := (try_inv_correct acc32 Bacc32).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, (vals.val.getD i default).val ≠ 0 := by
          intro i hi hiz; exact haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice koala_bear.KoalaBear × U64 × Usize) → Prop := fun k s =>
          let (vs, inv, j) := s
          j.val = k ∧ j.val ≤ N ∧ vs.val.length = N ∧ inv.val < pKB ∧
          (inv.val : FKB) * (∏ m ∈ Finset.range j.val, ((vals.val.getD m default).val : FKB)) = 1 ∧
          (∀ m < j.val, vs.val.getD m default = vals.val.getD m default) ∧
          (∀ m, j.val ≤ m → m < N → (vs.val.getD m default).val < pKB ∧
            ((vs.val.getD m default).val : FKB) * ((vals.val.getD m default).val : FKB) = 1)
        let P1 : Slice koala_bear.KoalaBear → Prop := fun vs =>
          vs.val.length = N ∧ ∀ m < N, (vs.val.getD m default).val < pKB ∧
            ((vs.val.getD m default).val : FKB) * ((vals.val.getD m default).val : FKB) = 1
        have hloop1 : ∃ vs, loop (fun x => koala_bear.KoalaBear.batch_inv_loop1.body sc2 x.1 x.2.1 x.2.2)
            (vals, UScalar.cast .U64 v, n) = .ok vs ∧ P1 vs := by
          refine loop_spec _ I1 P1 ?_ ?_ N (vals, UScalar.cast .U64 v, n)
            ⟨hn, le_of_eq hn, rfl, by rw [cast64]; exact bv, by rw [cast64, hn, ← vacc, ← hacc32, mul_comm]; exact vv,
              fun _ _ => rfl, fun m hm hlt => by omega⟩
          · rintro k ⟨vs, inv, j⟩ ⟨hj, hle, hvsl, hinv, vinv, hlo, hhi⟩
            have hpos : j > 0#usize := by change 0 < j.val; omega
            have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = k := by
              rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = k; omega
            have hkN : k < N := by omega
            have hcur_eq : vs.val.getD k default = vals.val.getD k default := hlo k (by omega)
            have hcur_b : (vs.val.getD k default).val < pKB := by rw [hcur_eq]; exact hv k hkN
            obtain ⟨hpk, vpk⟩ := hpref k hkN
            have := pbKB hpk hinv; have := pbKB hinv hcur_b
            set val_k : U32 := UScalar.cast .U32 (umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (sc2.val.getD k default)) inv) (UScalar.cast .U64 koala_bear.P))
            obtain ⟨vs', hupd, hvs'⟩ := slice_update_ok vs (core.num.Usize.wrapping_sub j 1#usize) val_k (by rw [hj1]; omega)
            unfold koala_bear.KoalaBear.batch_inv_loop1.body
            simp only [hpos, ↓reduceIte, lift, bind_ok,
              slice_idx_k vs (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
              slice_idx_k sc2 (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
              P64_ok, remP]
            dsimp only [val_k] at hupd
            rw [hupd]; simp only [bind_ok]
            have hval_k_val : val_k.val = (sc2.val.getD k default).val * inv.val % pKB := by
              simp only [val_k]
              rw [cast32 (by rw [umodP_val]; exact lt_trans (Nat.mod_lt _ pKB_pos) (by decide))]
              natifyKB; unwrapKB
            have Bval_k : val_k.val < pKB := by rw [hval_k_val]; exact Nat.mod_lt _ (by decide)
            have hinv1_val : (umod (core.num.U64.wrapping_mul inv (UScalar.cast .U64 (vs.val.getD k default)))
                (UScalar.cast .U64 koala_bear.P)).val = inv.val * (vals.val.getD k default).val % pKB := by
              have h1 : (umod (core.num.U64.wrapping_mul inv (UScalar.cast .U64 (vs.val.getD k default)))
                  (UScalar.cast .U64 koala_bear.P)).val = inv.val * (vs.val.getD k default).val % pKB := by
                natifyKB; unwrapKB
              rw [h1, hcur_eq]
            have hprod_step : (∏ m ∈ Finset.range (k + 1), ((vals.val.getD m default).val : FKB)) =
                (∏ m ∈ Finset.range k, ((vals.val.getD m default).val : FKB)) * ((vals.val.getD k default).val : FKB) :=
              Finset.prod_range_succ _ k
            rw [hj, hprod_step] at vinv
            refine ⟨_, rfl, hj1, by omega, by rw [hvs', List.length_set]; exact hvsl,
              by rw [hinv1_val]; exact Nat.mod_lt _ (by decide), ?_, ?_, ?_⟩
            · rw [hj1, hinv1_val, ZMod.natCast_mod, Nat.cast_mul]; linear_combination vinv
            · intro m hm; rw [hj1] at hm; rw [hvs', hj1]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ m by omega)]
              exact hlo m (by omega)
            · intro m hm hlt; rw [hj1] at hm; rw [hvs', hj1]
              by_cases hmk : m = k
              · subst hmk
                rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                refine ⟨Bval_k, ?_⟩
                rw [hval_k_val, ZMod.natCast_mod, Nat.cast_mul, vpk]; linear_combination vinv
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk)]
                exact hhi m (by omega) hlt
          · rintro ⟨vs, inv, j⟩ ⟨hj, _, hvsl, _, _, _, hhi⟩
            have hnpos : ¬ (j > 0#usize) := by change ¬ 0 < j.val; omega
            unfold koala_bear.KoalaBear.batch_inv_loop1.body
            simp only [hnpos, ↓reduceIte]
            exact ⟨vs, rfl, hvsl, fun m hm => hhi m (by omega) hm⟩
        obtain ⟨vals1, hl1, hv1_len, hv1_inv⟩ := hloop1
        dsimp only; rw [hl1, bind_ok]
        exact ⟨true, vals1, bk sc2, rfl, ⟨fun _ => Or.inr ⟨by omega, hall_nz⟩, fun _ => rfl⟩,
          (fun h => by cases h), fun _ => ⟨hv1_len, hv1_inv⟩⟩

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
        ((out'.val.getD i default).val : FKB) * ((xs.val.getD i default).val : FKB) = 1) := by
  have hp : pKB = 2130706433 := rfl
  let N := xs.val.length
  let n : Usize := Slice.len xs
  have hn : n.val = N := by simp [n, Slice.length, N]
  unfold koala_bear.KoalaBear.batch_inv_into koala_bear.KoalaBear.batch_inv_into_loop0 koala_bear.KoalaBear.batch_inv_into_loop1
  by_cases hlen : (Slice.len out != Slice.len xs) = true
  · have hneq : out.val.length ≠ N := by
      intro e; exact (bne_iff_ne.mp hlen) (UScalar.eq_of_val_eq (by simp [Slice.length, N, e]))
    simp only [hlen, ↓reduceIte]
    exact ⟨false, out, rfl, rfl, ⟨(fun h => by cases h), fun h => absurd h.1 hneq⟩, fun h => by cases h⟩
  · have hlen_eq : out.val.length = N := by
      have h : Slice.len out = Slice.len xs := by by_contra hc; exact hlen (bne_iff_ne.mpr hc)
      have hv' := congrArg UScalar.val h; simpa [Slice.length, N] using hv'
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : N = 0
    · have hn0 : Slice.len xs = 0#usize := UScalar.eq_of_val_eq (by simp [Slice.length, N, h0])
      simp only [hn0, ↓reduceIte]
      exact ⟨true, out, rfl, rfl, ⟨fun _ => ⟨hlen_eq, fun i hi => by omega⟩, fun _ => rfl⟩, fun _ i hi => by omega⟩
    · have hn0 : ¬ (Slice.len xs = 0#usize) := fun h => h0 (by have := congrArg UScalar.val h; simpa [Slice.length, N] using this)
      simp only [hn0, ↓reduceIte]
      let I0 : ℕ → (Slice koala_bear.KoalaBear × U64 × Usize) → Prop := fun k s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ k = N - i.val ∧ sc.val.length = N ∧ acc.val < pKB ∧
        (acc.val : FKB) = ∏ m ∈ Finset.range i.val, ((xs.val.getD m default).val : FKB) ∧
        ∀ m < i.val, (sc.val.getD m default).val < pKB ∧
          ((sc.val.getD m default).val : FKB) = ∏ t ∈ Finset.range m, ((xs.val.getD t default).val : FKB)
      let P0 : (Slice koala_bear.KoalaBear × U64) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ acc.val < pKB ∧
        (acc.val : FKB) = ∏ m ∈ Finset.range N, ((xs.val.getD m default).val : FKB) ∧
        ∀ m < N, (sc.val.getD m default).val < pKB ∧
          ((sc.val.getD m default).val : FKB) = ∏ t ∈ Finset.range m, ((xs.val.getD t default).val : FKB)
      have hloop0 : ∃ y, loop (fun x => koala_bear.KoalaBear.batch_inv_into_loop0.body xs n x.1 x.2.1 x.2.2) (out, 1#u64, 0#usize) = .ok y ∧ P0 y := by
        refine loop_spec _ I0 P0 ?_ ?_ N (out, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, hlen_eq, by decide, by simp, fun m hm => by change m < 0 at hm; omega⟩
        · rintro k ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
          have hi : i < n := by change i.val < n.val; rw [hn]; omega
          have hiN : i.val < N := by omega
          have hvi := hv i.val hiN
          have := pbKB hacc hvi
          obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i (UScalar.cast .U32 acc) (by omega)
          have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
            have hnb := n.hBounds; rw [hn] at hnb
            exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
          unfold koala_bear.KoalaBear.batch_inv_into_loop0.body
          simp only [hi, ↓reduceIte, lift, bind_ok, hupd, slice_idx_k xs i i.val rfl hiN, P64_ok, remP]
          refine ⟨_, rfl, by omega, by omega, by rw [hsc', List.length_set]; exact hsl,
            by natifyKB; omgKB, ?_, ?_⟩
          · rw [his, Finset.prod_range_succ, ← vacc]
            have e : (umod (core.num.U64.wrapping_mul acc (UScalar.cast .U64 (xs.val.getD i.val default)))
                (UScalar.cast .U64 koala_bear.P)).val = acc.val * (xs.val.getD i.val default).val % pKB := by
              natifyKB; unwrapKB
            rw [e]; tofieldKB
          · intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self,
                cast32 (lt_trans hacc (by decide))]
              exact ⟨hacc, vacc⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]
              exact hpref m (by omega)
        · rintro ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
          have hi : ¬ (i < n) := by change ¬ i.val < n.val; rw [hn]; omega
          unfold koala_bear.KoalaBear.batch_inv_into_loop0.body
          simp only [hi, ↓reduceIte]
          have hiN : i.val = N := by omega
          exact ⟨(sc, acc), rfl, hsl, hacc, by rwa [hiN] at vacc, by simpa [hiN] using hpref⟩
      obtain ⟨⟨out1, acc⟩, hl0, hout1_len, hacc_lt, vacc, hpref⟩ := hloop0
      have hacc32 : (UScalar.cast .U32 acc).val = acc.val := cast32 (lt_trans hacc_lt (by decide))
      have hinv_all := try_inv_correct (UScalar.cast .U32 acc) (by rw [hacc32]; exact hacc_lt)
      change ∃ okb out', (do
        let (out1, acc) ← loop (fun x => koala_bear.KoalaBear.batch_inv_into_loop0.body xs n x.1 x.2.1 x.2.2) (out, 1#u64, 0#usize)
        let i1 ← lift (UScalar.cast .U32 acc)
        let o ← koala_bear.KoalaBear.try_inv i1
        match o with
        | none => ok (false, out1)
        | some v =>
          let inv ← lift (UScalar.cast .U64 v)
          let out2 ← loop (fun x => koala_bear.KoalaBear.batch_inv_into_loop1.body xs x.1 x.2.1 x.2.2) (out1, inv, n)
          ok (true, out2)) = ok (okb, out') ∧ _
      rw [hl0, bind_ok]; simp only [lift, bind_ok]
      change ∃ okb out', (do
        let o ← koala_bear.KoalaBear.try_inv (UScalar.cast .U32 acc)
        match o with
        | none => ok (false, out1)
        | some v =>
          let out2 ← loop (fun x => koala_bear.KoalaBear.batch_inv_into_loop1.body xs x.1 x.2.1 x.2.2) (out1, UScalar.cast .U64 v, n)
          ok (true, out2)) = ok (okb, out') ∧ _
      by_cases hacc0 : acc.val = 0
      · have hnone : koala_bear.KoalaBear.try_inv (UScalar.cast .U32 acc) = .ok none := hinv_all.1 (by rw [hacc32]; exact hacc0)
        rw [hnone, bind_ok]
        have hex0 : ∃ m < N, (xs.val.getD m default).val = 0 := by
          have hp0 : (∏ m ∈ Finset.range N, ((xs.val.getD m default).val : FKB)) = 0 := by rw [← vacc, hacc0]; rfl
          obtain ⟨m, hm, hm0⟩ := prod_eq_zero_iffKB.mp hp0
          exact ⟨m, hm, val_zeroKB (hv m hm) hm0⟩
        refine ⟨false, out1, rfl, by omega, ?_, fun h => by cases h⟩
        constructor
        · intro h; cases h
        · rintro ⟨_, hnz⟩; obtain ⟨m, hm, hm0⟩ := hex0; exact absurd hm0 (hnz m hm)
      · obtain ⟨v, hv_ok, bv, vv, -⟩ := hinv_all.2 (by rw [hacc32]; exact hacc0)
        rw [hv_ok, bind_ok]
        have hall_nz : ∀ m < N, (xs.val.getD m default).val ≠ 0 := by
          intro m hm hm0
          have hp0 : (∏ t ∈ Finset.range N, ((xs.val.getD t default).val : FKB)) = 0 :=
            prod_eq_zero_iffKB.mpr ⟨m, hm, by rw [hm0]; rfl⟩
          rw [← vacc] at hp0
          exact hacc0 (val_zeroKB hacc_lt hp0)
        let I1 : ℕ → (Slice koala_bear.KoalaBear × U64 × Usize) → Prop := fun k s =>
          let (os, inv, j) := s
          j.val = k ∧ k ≤ N ∧ os.val.length = N ∧ inv.val < pKB ∧
          (inv.val : FKB) * (∏ m ∈ Finset.range j.val, ((xs.val.getD m default).val : FKB)) = 1 ∧
          (∀ m < j.val, (os.val.getD m default).val < pKB ∧
            ((os.val.getD m default).val : FKB) = ∏ t ∈ Finset.range m, ((xs.val.getD t default).val : FKB)) ∧
          (∀ m, j.val ≤ m → m < N → (os.val.getD m default).val < pKB ∧
            ((os.val.getD m default).val : FKB) * ((xs.val.getD m default).val : FKB) = 1)
        let P1 : Slice koala_bear.KoalaBear → Prop := fun os =>
          os.val.length = N ∧ ∀ m < N, (os.val.getD m default).val < pKB ∧
            ((os.val.getD m default).val : FKB) * ((xs.val.getD m default).val : FKB) = 1
        have hloop1 : ∃ os, loop (fun x => koala_bear.KoalaBear.batch_inv_into_loop1.body xs x.1 x.2.1 x.2.2)
            (out1, UScalar.cast .U64 v, n) = .ok os ∧ P1 os := by
          refine loop_spec _ I1 P1 ?_ ?_ N (out1, UScalar.cast .U64 v, n)
            ⟨hn, le_of_eq hn, hout1_len, by rw [cast64]; exact bv, by rw [cast64, hn, ← vacc, ← hacc32, mul_comm]; exact vv,
              fun m hm => hpref m (by omega), fun m hm hlt => by omega⟩
          · rintro k ⟨os, inv, j⟩ ⟨hj, hle, hosl, hinv, vinv, hlo, hhi⟩
            have hpos : j > 0#usize := by change 0 < j.val; omega
            have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = k := by
              rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = k; omega
            have hkN : k < N := by omega
            have hcur_b : (xs.val.getD k default).val < pKB := hv k hkN
            obtain ⟨hpk, vpk⟩ := hlo k (by omega)
            have := pbKB hpk hinv; have := pbKB hinv hcur_b
            set val_k : U32 := UScalar.cast .U32 (umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (os.val.getD k default)) inv) (UScalar.cast .U64 koala_bear.P))
            obtain ⟨os', hupd, hos'⟩ := slice_update_ok os (core.num.Usize.wrapping_sub j 1#usize) val_k (by rw [hj1]; omega)
            unfold koala_bear.KoalaBear.batch_inv_into_loop1.body
            simp only [hpos, ↓reduceIte, lift, bind_ok,
              slice_idx_k xs (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
              slice_idx_k os (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
              P64_ok, remP]
            dsimp only [val_k] at hupd
            rw [hupd]; simp only [bind_ok]
            have hval_k_val : val_k.val = (os.val.getD k default).val * inv.val % pKB := by
              simp only [val_k]
              rw [cast32 (by rw [umodP_val]; exact lt_trans (Nat.mod_lt _ pKB_pos) (by decide))]
              natifyKB; unwrapKB
            have Bval_k : val_k.val < pKB := by rw [hval_k_val]; exact Nat.mod_lt _ (by decide)
            have hinv1_val : (umod (core.num.U64.wrapping_mul inv (UScalar.cast .U64 (xs.val.getD k default)))
                (UScalar.cast .U64 koala_bear.P)).val = inv.val * (xs.val.getD k default).val % pKB := by
              natifyKB; unwrapKB
            have hprod_step : (∏ m ∈ Finset.range (k + 1), ((xs.val.getD m default).val : FKB)) =
                (∏ m ∈ Finset.range k, ((xs.val.getD m default).val : FKB)) * ((xs.val.getD k default).val : FKB) :=
              Finset.prod_range_succ _ k
            rw [hj, hprod_step] at vinv
            refine ⟨_, rfl, hj1, by omega, by rw [hos', List.length_set]; exact hosl,
              by rw [hinv1_val]; exact Nat.mod_lt _ (by decide), ?_, ?_, ?_⟩
            · rw [hj1, hinv1_val, ZMod.natCast_mod, Nat.cast_mul]; linear_combination vinv
            · intro m hm; rw [hj1] at hm; rw [hos', hj1]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ m by omega)]
              exact hlo m (by omega)
            · intro m hm hlt; rw [hj1] at hm; rw [hos', hj1]
              by_cases hmk : m = k
              · subst hmk
                rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                refine ⟨Bval_k, ?_⟩
                rw [hval_k_val, ZMod.natCast_mod, Nat.cast_mul, vpk]; linear_combination vinv
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk)]
                exact hhi m (by omega) hlt
          · rintro ⟨os, inv, j⟩ ⟨hj, _, hosl, _, _, _, hhi⟩
            have hnpos : ¬ (j > 0#usize) := by change ¬ 0 < j.val; omega
            unfold koala_bear.KoalaBear.batch_inv_into_loop1.body
            simp only [hnpos, ↓reduceIte]
            exact ⟨os, rfl, hosl, fun m hm => hhi m (by omega) hm⟩
        obtain ⟨out2, hl1, ho2_len, ho2_inv⟩ := hloop1
        dsimp only; rw [hl1, bind_ok]
        exact ⟨true, out2, rfl, by omega, ⟨fun _ => ⟨hlen_eq, hall_nz⟩, fun _ => rfl⟩, fun _ => ho2_inv⟩

#print axioms add_wide_correct
#print axioms sub_wide_correct
#print axioms mul_wide_correct
#print axioms batch_inv_into_correct

#print axioms pKB_prime
#print axioms new_correct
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
