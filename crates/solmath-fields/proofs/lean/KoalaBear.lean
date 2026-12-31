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
  have pbKB : ∀ {x y : ℕ}, x < pKB → y < pKB → x * y ≤ (pKB - 1) * (pKB - 1) :=
    fun hx hy => Nat.mul_le_mul (by omega) (by omega)
  have remPKB : ∀ x : U64, (x % pKBU : Result U64) = Result.ok (umod x pKBU) :=
    fun x => rem_eq x pKBU (by rw [p64_val]; decide)
  let term : ℕ → FKB := fun j => ((a.val.getD j default).val : FKB) * ((b.val.getD j default).val : FKB)
  let I0 : ℕ → (Slice koala_bear.KoalaBear × Slice koala_bear.KoalaBear × U64) → Prop :=
    fun k s =>
      let (a1, b1, acc) := s
      k = min a1.val.length b1.val.length / 3 ∧ acc.val < pKB ∧
      ∃ d, a1.val = a.val.drop d ∧ b1.val = b.val.drop d ∧ d ≤ min a.val.length b.val.length ∧
        (acc.val : FKB) = ∑ j ∈ Finset.range d, term j
  let P0 : (Slice koala_bear.KoalaBear × Slice koala_bear.KoalaBear × U64) → Prop :=
    fun s =>
      let (a1, b1, acc) := s
      min a1.val.length b1.val.length < 3 ∧ acc.val < pKB ∧
      ∃ d, a1.val = a.val.drop d ∧ b1.val = b.val.drop d ∧ d ≤ min a.val.length b.val.length ∧
        (acc.val : FKB) = ∑ j ∈ Finset.range d, term j
  have hgd : ∀ (l : List U32) (d j : ℕ), (l.drop d).getD j default = l.getD (d + j) default := by
    intro l d j; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have step0 : ∀ k s, I0 (k + 1) s →
      ∃ s', koala_bear.KoalaBear.dot_product_loop0.body s.1 s.2.1 s.2.2 = .ok (.cont s') ∧ I0 k s' := by
    rintro k ⟨a1, b1, acc⟩ ⟨hk, hacc, d, ha1, hb1, hd, vacc⟩
    have ha1_len : 3 ≤ a1.val.length := by omega
    have hb1_len : 3 ≤ b1.val.length := by omega
    have c_a : Slice.len a1 ≥ 3#usize := by
      change (3#usize).val ≤ (Slice.len a1).val; rw [Slice.len_val]; exact ha1_len
    have c_b : Slice.len b1 ≥ 3#usize := by
      change (3#usize).val ≤ (Slice.len b1).val; rw [Slice.len_val]; exact hb1_len
    have ha0 : (a1.val.getD 0 default).val < pKB := by
      rw [ha1, hgd]; exact ha (d + 0) (by rw [ha1, List.length_drop] at ha1_len; omega)
    have ha1v : (a1.val.getD 1 default).val < pKB := by
      rw [ha1, hgd]; exact ha (d + 1) (by rw [ha1, List.length_drop] at ha1_len; omega)
    have ha2 : (a1.val.getD 2 default).val < pKB := by
      rw [ha1, hgd]; exact ha (d + 2) (by rw [ha1, List.length_drop] at ha1_len; omega)
    have hb0 : (b1.val.getD 0 default).val < pKB := by
      rw [hb1, hgd]; exact hb (d + 0) (by rw [hb1, List.length_drop] at hb1_len; omega)
    have hb1v : (b1.val.getD 1 default).val < pKB := by
      rw [hb1, hgd]; exact hb (d + 1) (by rw [hb1, List.length_drop] at hb1_len; omega)
    have hb2 : (b1.val.getD 2 default).val < pKB := by
      rw [hb1, hgd]; exact hb (d + 2) (by rw [hb1, List.length_drop] at hb1_len; omega)
    have := pbKB ha0 hb0; have := pbKB ha1v hb1v; have := pbKB ha2 hb2
    unfold koala_bear.KoalaBear.dot_product_loop0.body
    simp only [c_a, c_b, ↓reduceIte,
      slice_idx_k a1 0#usize 0 rfl (by omega),
      slice_idx_k a1 1#usize 1 rfl (by omega),
      slice_idx_k a1 2#usize 2 rfl (by omega),
      slice_idx_k b1 0#usize 0 rfl (by omega),
      slice_idx_k b1 1#usize 1 rfl (by omega),
      slice_idx_k b1 2#usize 2 rfl (by omega),
      p64_ok, remPKB,
      slice_drop_ok a1 3#usize (by change 3 ≤ _; exact ha1_len),
      slice_drop_ok b1 3#usize (by change 3 ≤ _; exact hb1_len),
      lift, bind_ok]
    have h3v : (3#usize).val = 3 := rfl
    refine ⟨_, rfl, ?_, ?_, d + 3, ?_, ?_, ?_, ?_⟩
    · rw [slice_drop_val, slice_drop_val, h3v, List.length_drop, List.length_drop]; omega
    · rw [umod_val, p64_val]; exact Nat.mod_lt _ pKB_pos
    · rw [slice_drop_val, h3v, ha1, List.drop_drop, Nat.add_comm]
    · rw [slice_drop_val, h3v, hb1, List.drop_drop, Nat.add_comm]
    · rw [ha1, List.length_drop] at ha1_len; rw [hb1, List.length_drop] at hb1_len; omega
    · have e : (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add acc
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (a1.val.getD 0 default)) (UScalar.cast .U64 (b1.val.getD 0 default))))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (a1.val.getD 1 default)) (UScalar.cast .U64 (b1.val.getD 1 default))))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (a1.val.getD 2 default)) (UScalar.cast .U64 (b1.val.getD 2 default))))
          pKBU).val =
          (acc.val + (a1.val.getD 0 default).val * (b1.val.getD 0 default).val +
            (a1.val.getD 1 default).val * (b1.val.getD 1 default).val +
            (a1.val.getD 2 default).val * (b1.val.getD 2 default).val) % pKB := by
        simp only [umod_val, p64_val, wadd, wmul, cast64]
        simp (disch := (simp only [pKB] at *; omega)) only [Nat.mod_eq_of_lt]
      rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, vacc, ha1, hb1, hgd, hgd, hgd, hgd, hgd, hgd]
      simp only [Finset.sum_range_succ, term, Nat.add_zero]
  have last0 : ∀ s, I0 0 s → ∃ y, koala_bear.KoalaBear.dot_product_loop0.body s.1 s.2.1 s.2.2 = .ok (.done y) ∧ P0 y := by
    rintro ⟨a1, b1, acc⟩ ⟨hk, hacc, d, ha1, hb1, hd, vacc⟩
    have hlt : min a1.val.length b1.val.length < 3 := by omega
    unfold koala_bear.KoalaBear.dot_product_loop0.body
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
  unfold koala_bear.KoalaBear.dot_product koala_bear.KoalaBear.dot_product_loop0 koala_bear.KoalaBear.dot_product_loop1
  obtain ⟨⟨a1, b1, acc⟩, hloop0, hlt3, hacc, d, ha1, hb1, hd, vacc⟩ :=
    loop_spec (fun s => koala_bear.KoalaBear.dot_product_loop0.body s.1 s.2.1 s.2.2) I0 P0 step0 last0
      (min a.val.length b.val.length / 3) (a, b, 0#u64)
      ⟨rfl, by decide, 0, by simp, by simp, Nat.zero_le _, by simp⟩
  simp only [hloop0, bind_ok]
  change ∃ r, (do
    let n ← if Slice.len a1 < Slice.len b1 then ok (Slice.len a1) else ok (Slice.len b1)
    let acc1 ← loop (fun x => koala_bear.KoalaBear.dot_product_loop1.body a1 b1 n x.1 x.2) (acc, 0#usize)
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
    s.2.val ≤ n.val ∧ k = n.val - s.2.val ∧ s.1.val < pKB ∧
    (s.1.val : FKB) = ∑ j ∈ Finset.range (d + s.2.val), term j
  let P1 : U64 → Prop := fun r => r.val < pKB ∧
    (r.val : FKB) = ∑ j ∈ Finset.range (min a.val.length b.val.length), term j
  have hdn : d + n.val = min a.val.length b.val.length := by
    rw [hn_val, ha1, hb1, List.length_drop, List.length_drop]; omega
  have step1 : ∀ k s, I1 (k + 1) s →
      ∃ s', koala_bear.KoalaBear.dot_product_loop1.body a1 b1 n s.1 s.2 = .ok (.cont s') ∧ I1 k s' := by
    rintro k ⟨acc1, i⟩ ⟨hle, hk, hacc1, vacc1⟩
    dsimp only at hle hk hacc1 vacc1 ⊢
    have hi : i < n := by change i.val < n.val; omega
    have hia : i.val < a1.val.length := by omega
    have hib : i.val < b1.val.length := by omega
    have hai : (a1.val.getD i.val default).val < pKB := by
      rw [ha1, hgd]; exact ha (d + i.val) (by rw [ha1, List.length_drop] at hia; omega)
    have hbi : (b1.val.getD i.val default).val < pKB := by
      rw [hb1, hgd]; exact hb (d + i.val) (by rw [hb1, List.length_drop] at hib; omega)
    have := pbKB hai hbi
    have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
      have hnb := n.hBounds
      exact Nat.mod_eq_of_lt (by change i.val + 1 < _; omega)
    unfold koala_bear.KoalaBear.dot_product_loop1.body
    simp only [hi, ↓reduceIte, slice_idx_ok a1 i hia, slice_idx_ok b1 i hib, p64_ok, remPKB, lift, bind_ok]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [his]; omega
    · dsimp only; rw [his]; omega
    · dsimp only; rw [umod_val, p64_val]; exact Nat.mod_lt _ pKB_pos
    · dsimp only
      have e : (umod (core.num.U64.wrapping_add acc1 (core.num.U64.wrapping_mul
          (UScalar.cast .U64 (a1.val.getD i.val default)) (UScalar.cast .U64 (b1.val.getD i.val default))))
          pKBU).val =
          (acc1.val + (a1.val.getD i.val default).val * (b1.val.getD i.val default).val) % pKB := by
        simp only [umod_val, p64_val, wadd, wmul, cast64]
        simp (disch := (simp only [pKB] at *; omega)) only [Nat.mod_eq_of_lt]
      rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, vacc1, ha1, hb1, hgd, hgd, his]
      rw [show d + (i.val + 1) = (d + i.val) + 1 by omega, Finset.sum_range_succ]
  have last1 : ∀ s, I1 0 s → ∃ y, koala_bear.KoalaBear.dot_product_loop1.body a1 b1 n s.1 s.2 = .ok (.done y) ∧ P1 y := by
    rintro ⟨acc1, i⟩ ⟨hle, hk, hacc1, vacc1⟩
    dsimp only at hle hk hacc1 vacc1 ⊢
    have hi : ¬ i < n := by change ¬ i.val < n.val; omega
    have heq : i.val = n.val := by omega
    unfold koala_bear.KoalaBear.dot_product_loop1.body
    simp only [hi, ↓reduceIte]
    exact ⟨acc1, rfl, hacc1, by rw [vacc1, heq, hdn]⟩
  obtain ⟨acc1, hloop1, hacc1, vacc1⟩ :=
    loop_spec (fun s => koala_bear.KoalaBear.dot_product_loop1.body a1 b1 n s.1 s.2) I1 P1 step1 last1
      n.val (acc, 0#usize) ⟨Nat.zero_le _, by simp, hacc, by simpa using vacc⟩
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
    obtain ⟨kb, hkb, -, vkb⟩ := square_correct x3
    obtain ⟨u3, hu3, -, vu3⟩ := mul_correct kb a
    obtain ⟨kb1, hkb1, -, vkb1⟩ := pow2_correct u3 3#u32
    obtain ⟨u6, hu6, -, vu6⟩ := mul_correct kb1 u3
    obtain ⟨kb2, hkb2, -, vkb2⟩ := pow2_correct u6 6#u32
    obtain ⟨u12, hu12, -, vu12⟩ := mul_correct kb2 u6
    obtain ⟨kb3, hkb3, -, vkb3⟩ := pow2_correct u12 12#u32
    obtain ⟨u24, hu24, -, vu24⟩ := mul_correct kb3 u12
    obtain ⟨p24, hp24, -, vp24⟩ := mul_correct u24 a
    obtain ⟨p25, hp25, -, vp25⟩ := square_correct p24
    obtain ⟨kb4, hkb4, -, vkb4⟩ := square_correct p25
    obtain ⟨kb5, hkb5, -, vkb5⟩ := mul_correct kb4 p25
    obtain ⟨kb6, hkb6, -, vkb6⟩ := square_correct kb5
    obtain ⟨q3, hq3, -, vq3⟩ := mul_correct kb6 p25
    obtain ⟨kb7, hkb7, -, vkb7⟩ := pow2_correct q3 3#u32
    obtain ⟨q6, hq6, -, vq6⟩ := mul_correct kb7 q3
    obtain ⟨kb8, hkb8, ckb8, vkb8⟩ := mul_correct q6 u24
    simp only [hx2, hx3, hkb, hu3, hkb1, hu6, hkb2, hu12, hkb3, hu24, hp24, hp25,
      hkb4, hkb5, hkb6, hq3, hkb7, hq6, hkb8, bind_ok]
    set x : FKB := (a.val : FKB)
    have ex3 : (x3.val : FKB) = x ^ 3 := by rw [vx3, vx2]; ring
    have eu3 : (u3.val : FKB) = x ^ 7 := by rw [vu3, vkb, ex3]; ring
    have eu6 : (u6.val : FKB) = x ^ 63 := by
      rw [vu6, vkb1, eu3]; change (x ^ 7) ^ (2 ^ 3) * x ^ 7 = _; ring
    have eu12 : (u12.val : FKB) = x ^ 4095 := by
      rw [vu12, vkb2, eu6]; change (x ^ 63) ^ (2 ^ 6) * x ^ 63 = _; ring
    have eu24 : (u24.val : FKB) = x ^ 16777215 := by
      rw [vu24, vkb3, eu12]; change (x ^ 4095) ^ (2 ^ 12) * x ^ 4095 = _
      rw [← pow_mul, ← pow_add]; rfl
    have ep24 : (p24.val : FKB) = x ^ 16777216 := by
      rw [vp24, eu24, ← pow_succ]
    have ep25 : (p25.val : FKB) = x ^ 33554432 := by
      rw [vp25, ep24, ← pow_mul]
    have eq3 : (q3.val : FKB) = x ^ 234881024 := by
      rw [vq3, vkb6, vkb5, vkb4, ep25]
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
    have eq6 : (q6.val : FKB) = x ^ 2113929216 := by
      rw [vq6, vkb7, eq3]; change (x ^ 234881024) ^ (2 ^ 3) * x ^ 234881024 = _
      rw [← pow_mul, ← pow_add]; rfl
    have ekb8 : (kb8.val : FKB) = x ^ (pKB - 2) := by
      rw [vkb8, eq6, eu24, ← pow_add]; rfl
    have hxne : x ≠ 0 := by
      intro hx0
      have hv := congrArg ZMod.val hx0
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha, ZMod.val_zero] at hv
      exact hne hv
    have hmul : x * (kb8.val : FKB) = 1 := by
      rw [ekb8, ← pow_succ', show pKB - 2 + 1 = pKB - 1 by decide]
      exact ZMod.pow_card_sub_one_eq_one hxne
    refine ⟨kb8, rfl, ckb8, hmul, ?_⟩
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
#print axioms from_le_bytes_correct
#print axioms to_le_bytes_correct
#print axioms bytes_roundtrip
#print axioms to_monty_correct
#print axioms from_monty_correct
#print axioms monty_roundtrip
#print axioms from_to_monty_roundtrip

end SolmathFields.Correct.KoalaBear
