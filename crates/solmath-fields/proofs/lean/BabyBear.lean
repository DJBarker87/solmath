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
  simp only [lift, bind_ok]
  obtain ⟨r, h, hr, v⟩ := reduce_correct (core.num.U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  refine ⟨r, h, hr, ?_⟩
  have e : r.val = (a.val + b.val) % p := by rw [v]; natify; omg
  rw [e]; tofield

theorem sub_correct (a b : baby_bear.BabyBear) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : baby_bear.BabyBear, baby_bear.BabyBear.sub a b = .ok r ∧ r.val < p ∧ (r.val : F) = a.val - b.val := by
  unfold baby_bear.BabyBear.sub
  simp only [P64_ok, lift, bind_ok]
  obtain ⟨r, h, hr, v⟩ := reduce_correct (core.num.U64.wrapping_sub
    (core.num.U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 baby_bear.P)) (UScalar.cast .U64 b))
  refine ⟨r, h, hr, ?_⟩
  have e : r.val = (a.val + (p - b.val)) % p := by rw [v]; natify; omg
  rw [e, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hb.le, ZMod.natCast_self]; ring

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

end SolmathFields.Correct.BabyBear
