import Common
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.FieldTheory.Finite.Basic

/-! # `Goldilocks` computes in `ZMod (2^64 - 2^32 + 1)`

Every public operation on `goldilocks::Goldilocks` is proved overflow-free, panic-free,
canonical, and exact against `FGL = ZMod 18446744069414584321`, including primality of
`pGL = 2^64 - 2^32 + 1`, non-residue certificates for `W2 = 7` and `W5 = 3`, the fixed
72-operation addition-chain inverse `try_inv`, Euclidean `try_inv_vartime`, four-pass `dot_product`, one-pass `sum`,
degree-4 Horner `eval_poly`, `batch_inv`, `batch_inv_into`, `batch_inv_vartime` and little-endian byte codecs. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace SolmathFields.Correct.Goldilocks
open Aeneas Aeneas.Std Aeneas.Std.Result ControlFlow
open SolmathFields.Correct

/-! ## Modulus, constants, and primality -/

abbrev pGL : ℕ := 18446744069414584321

abbrev epsGL : ℕ := 4294967295

abbrev pGLU : U64 := 18446744069414584321#u64

abbrev FGL := ZMod pGL

theorem pGL_eq : pGL = 2 ^ 64 - 2 ^ 32 + 1 := rfl
theorem epsGL_eq : epsGL = 2 ^ 32 - 1 := rfl
theorem pGL_plus_eps : pGL + epsGL = 2 ^ 64 := rfl
theorem pGL_pos : 0 < pGL := by decide
theorem pGL_ne_zero : pGLU.val ≠ 0 := by decide

theorem p_val : goldilocks.P.val = pGL := by unfold goldilocks.P; rfl
theorem p_eq : goldilocks.P = pGLU := by unfold goldilocks.P; rfl
theorem eps_val : goldilocks.lanes.EPS.val = epsGL := by unfold goldilocks.lanes.EPS; rfl
theorem zeta_val : goldilocks.ZETA.val = 1041288259238279555 := by unfold goldilocks.ZETA; rfl
theorem zeta2_val : goldilocks.ZETA2.val = 15820824984080659046 := by unfold goldilocks.ZETA2; rfl
theorem zeta3_val : goldilocks.ZETA3.val = 211587555138949697 := by unfold goldilocks.ZETA3; rfl
theorem zeta4_val : goldilocks.ZETA4.val = 1373043270956696022 := by unfold goldilocks.ZETA4; rfl
theorem zero_val : goldilocks.Goldilocks.ZERO.val = 0 := by unfold goldilocks.Goldilocks.ZERO; rfl
theorem one_val : goldilocks.Goldilocks.ONE.val = 1 := by unfold goldilocks.Goldilocks.ONE; rfl

theorem cast_modGL (n : ℕ) : ((n % pGL : ℕ) : FGL) = n := ZMod.natCast_mod n pGL

theorem pGL_cast_zero : (pGL : FGL) = 0 := ZMod.natCast_self pGL

macro "omgGL" : tactic => `(tactic| (simp only [pGL, epsGL] at *; omega))

theorem mul32_lt_2p64 {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a * b < 2 ^ 64 := by
  have h1 : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem mul32_div_lt {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (a * b) / 2 ^ 32 < 2 ^ 32 := by
  have := mul32_lt_2p64 ha hb; omega

theorem two64_zmod : (2 : FGL) ^ 64 = (epsGL : FGL) := by
  have h : (2 ^ 64 : ℕ) = pGL + epsGL := rfl
  have hc : ((2 ^ 64 : ℕ) : FGL) = (pGL : FGL) + (epsGL : FGL) := by rw [h, Nat.cast_add]
  rw [Nat.cast_pow, Nat.cast_ofNat, pGL_cast_zero, zero_add] at hc
  exact hc

theorem two96_zmod : (2 : FGL) ^ 96 = -1 := by
  have h : (2 ^ 96 : ℕ) + 1 = pGL * (2 ^ 32 + 1) := rfl
  have hc : ((2 ^ 96 : ℕ) : FGL) + 1 = (pGL : FGL) * (((2 ^ 32 + 1 : ℕ) : FGL)) := by
    rw [← Nat.cast_one, ← Nat.cast_add, h, Nat.cast_mul]
  rw [Nat.cast_pow, Nat.cast_ofNat, pGL_cast_zero, zero_mul] at hc
  linear_combination hc

theorem remP (x : U64) : (x % goldilocks.P : Result U64) = Result.ok (umod x goldilocks.P) :=
  rem_eq x goldilocks.P (by rw [p_val]; decide)

theorem umodP_val (x : U64) : (umod x goldilocks.P).val = x.val % pGL := by
  rw [umod_val, p_val]

theorem val_zeroGL {n : ℕ} (hp : n < pGL) (h : (n : FGL) = 0) : n = 0 := by
  by_contra h0
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp, ZMod.val_zero] at hv
  exact h0 hv

/-! ## Modular exponentiation and primality of `pGL` -/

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

theorem modPow_zmod_m (m fuel b e : ℕ) (he : e < 2 ^ fuel) :
    ((b : ZMod m) ^ e) = ((modPowFuel fuel b e m : ℕ) : ZMod m) := by
  rw [modPowFuel_eq fuel b e m he, ZMod.natCast_mod, Nat.cast_pow]

theorem modPow_zmod (b e : ℕ) (he : e < 2 ^ 64) :
    ((b : FGL) ^ e) = ((modPowFuel 64 b e pGL : ℕ) : FGL) :=
  modPow_zmod_m pGL 64 b e he

private theorem prime_257 : Nat.Prime 257 := by
  refine lucas_primality 257 (3 : ZMod 257) ?_ ?_
  · have h := modPow_zmod_m 257 9 3 256 (by decide)
    have hv : modPowFuel 9 3 256 257 = 1 := by decide
    change (3 : ZMod 257) ^ 256 = 1
    rw [← Nat.cast_ofNat (n := 3), h, hv]; rfl
  · intro q hq hdvd
    have hq2 : q = 2 := by
      have hfac : 257 - 1 = 2 ^ 8 := by decide
      rw [hfac] at hdvd
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hdvd)
    subst hq2
    have h := modPow_zmod_m 257 8 3 128 (by decide)
    have hv : modPowFuel 8 3 128 257 = 256 := by decide
    change (3 : ZMod 257) ^ 128 ≠ 1
    rw [← Nat.cast_ofNat (n := 3), h, hv]
    intro heq
    have := congrArg ZMod.val heq
    revert this; decide

private theorem prime_65537 : Nat.Prime 65537 := by
  refine lucas_primality 65537 (3 : ZMod 65537) ?_ ?_
  · have h := modPow_zmod_m 65537 17 3 65536 (by decide)
    have hv : modPowFuel 17 3 65536 65537 = 1 := by decide
    change (3 : ZMod 65537) ^ 65536 = 1
    rw [← Nat.cast_ofNat (n := 3), h, hv]; rfl
  · intro q hq hdvd
    have hq2 : q = 2 := by
      have hfac : 65537 - 1 = 2 ^ 16 := by decide
      rw [hfac] at hdvd
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hdvd)
    subst hq2
    have h := modPow_zmod_m 65537 16 3 32768 (by decide)
    have hv : modPowFuel 16 3 32768 65537 = 65536 := by decide
    change (3 : ZMod 65537) ^ 32768 ≠ 1
    rw [← Nat.cast_ofNat (n := 3), h, hv]
    intro heq
    have := congrArg ZMod.val heq
    revert this; decide

theorem seven_pow_half_mod : modPowFuel 64 7 ((pGL - 1) / 2) pGL = pGL - 1 := by decide
theorem seven_pow_3_mod : modPowFuel 64 7 ((pGL - 1) / 3) pGL = 18446744065119617025 := by decide
theorem seven_pow_5_mod : modPowFuel 64 7 ((pGL - 1) / 5) pGL = 1373043270956696022 := by decide
theorem seven_pow_17_mod : modPowFuel 64 7 ((pGL - 1) / 17) pGL = 16301593560560007290 := by decide
theorem seven_pow_257_mod : modPowFuel 64 7 ((pGL - 1) / 257) pGL = 995085315851368103 := by decide
theorem seven_pow_65537_mod : modPowFuel 64 7 ((pGL - 1) / 65537) pGL = 8478886009461009681 := by decide

theorem seven_pow_half : (7 : FGL) ^ ((pGL - 1) / 2) = -1 := by
  have h := modPow_zmod 7 ((pGL - 1) / 2) (by decide)
  rw [seven_pow_half_mod] at h
  rw [← Nat.cast_ofNat (n := 7), h]
  have h1 : ((pGL - 1 : ℕ) : FGL) + ((1 : ℕ) : FGL) = 0 := by
    rw [← Nat.cast_add, show pGL - 1 + 1 = pGL by decide, pGL_cast_zero]
  rw [Nat.cast_one] at h1
  linear_combination h1

/-- `pGL = 2^64 - 2^32 + 1` is prime, by Lucas's primality test with witness `7` and
factorization `pGL - 1 = 2^32 * 3 * 5 * 17 * 257 * 65537`. -/
theorem pGL_prime : Nat.Prime pGL := by
  refine lucas_primality pGL (7 : FGL) ?_ ?_
  · have h : pGL - 1 = (pGL - 1) / 2 * 2 := by decide
    rw [h, pow_mul, seven_pow_half]
    norm_num
  · intro q hq hdvd
    have hfac : pGL - 1 = 2 ^ 32 * (3 * (5 * (17 * (257 * 65537)))) := by decide
    rw [hfac] at hdvd
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 17 ∨ q = 257 ∨ q = 65537 := by
      rcases hq.dvd_mul.mp hdvd with h2 | hrest
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
      · rcases hq.dvd_mul.mp hrest with h3 | hrest
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3))
        · rcases hq.dvd_mul.mp hrest with h5 | hrest
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5)))
          · rcases hq.dvd_mul.mp hrest with h17 | hrest
            · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h17))))
            · rcases hq.dvd_mul.mp hrest with h257 | h65537
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq prime_257).mp h257)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_65537).mp h65537)))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [seven_pow_half]; intro h1; have := congrArg ZMod.val h1; revert this; decide
    · rw [← Nat.cast_ofNat (n := 7), modPow_zmod 7 ((pGL - 1) / 3) (by decide), seven_pow_3_mod]
      intro h1; have := congrArg ZMod.val h1; revert this; decide
    · rw [← Nat.cast_ofNat (n := 7), modPow_zmod 7 ((pGL - 1) / 5) (by decide), seven_pow_5_mod]
      intro h1; have := congrArg ZMod.val h1; revert this; decide
    · rw [← Nat.cast_ofNat (n := 7), modPow_zmod 7 ((pGL - 1) / 17) (by decide), seven_pow_17_mod]
      intro h1; have := congrArg ZMod.val h1; revert this; decide
    · rw [← Nat.cast_ofNat (n := 7), modPow_zmod 7 ((pGL - 1) / 257) (by decide), seven_pow_257_mod]
      intro h1; have := congrArg ZMod.val h1; revert this; decide
    · rw [← Nat.cast_ofNat (n := 7), modPow_zmod 7 ((pGL - 1) / 65537) (by decide), seven_pow_65537_mod]
      intro h1; have := congrArg ZMod.val h1; revert this; decide

instance : Fact (Nat.Prime pGL) := ⟨pGL_prime⟩

/-- `7` is a quadratic non-residue modulo `pGL`. -/
theorem seven_not_square (x : FGL) : x ^ 2 ≠ 7 := by
  intro hx
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0] at hx; norm_num at hx
    have := congrArg ZMod.val hx; revert this; decide
  have h1 : (7 : FGL) ^ ((pGL - 1) / 2) = 1 := by
    rw [← hx, ← pow_mul, show 2 * ((pGL - 1) / 2) = pGL - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hx0
  rw [seven_pow_half] at h1
  have := congrArg ZMod.val h1
  revert this; decide

theorem three_pow_fifth_mod : modPowFuel 64 3 ((pGL - 1) / 5) pGL = 1041288259238279555 := by decide

theorem three_pow_fifth : (3 : FGL) ^ ((pGL - 1) / 5) = (goldilocks.ZETA.val : FGL) := by
  rw [← Nat.cast_ofNat (n := 3), modPow_zmod 3 ((pGL - 1) / 5) (by decide), three_pow_fifth_mod, zeta_val]

theorem zeta_pow2_eq : (goldilocks.ZETA.val : FGL) ^ 2 = (goldilocks.ZETA2.val : FGL) := by
  rw [zeta_val, zeta2_val]; decide
theorem zeta_pow3_eq : (goldilocks.ZETA.val : FGL) ^ 3 = (goldilocks.ZETA3.val : FGL) := by
  rw [zeta_val, zeta3_val]; decide
theorem zeta_pow4_eq : (goldilocks.ZETA.val : FGL) ^ 4 = (goldilocks.ZETA4.val : FGL) := by
  rw [zeta_val, zeta4_val]; decide
theorem zeta_pow5_eq : (goldilocks.ZETA.val : FGL) ^ 5 = 1 := by
  rw [zeta_val]; decide
theorem zeta_ne_one : (goldilocks.ZETA.val : FGL) ≠ 1 := by
  rw [zeta_val]; decide
theorem zeta2_ne_one : (goldilocks.ZETA.val : FGL) ^ 2 ≠ 1 := by
  rw [zeta_val]; decide
theorem zeta3_ne_one : (goldilocks.ZETA.val : FGL) ^ 3 ≠ 1 := by
  rw [zeta_val]; decide
theorem zeta4_ne_one : (goldilocks.ZETA.val : FGL) ^ 4 ≠ 1 := by
  rw [zeta_val]; decide

theorem prod_eq_zero_iffGL {n : ℕ} {f : ℕ → FGL} :
    (∏ k ∈ Finset.range n, f k) = 0 ↔ ∃ k < n, f k = 0 := by
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range]

/-! ## Bitwise, shift, and slice helpers on `U64` / `Usize` -/

theorem wshr_val (x : U64) (k : U32) (hk : k.val < 64) :
    (Std.U64.wrapping_shr x k).val = x.val / 2 ^ k.val := by
  change (x.bv >>> (k.val % 64)).toNat = x.bv.toNat / 2 ^ k.val
  rw [Nat.mod_eq_of_lt hk, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem wshl_val (x : U64) (k : U32) (hk : k.val < 64) :
    (Std.U64.wrapping_shl x k).val = (x.val * 2 ^ k.val) % 2 ^ 64 := by
  change (x.bv <<< (k.val % 64)).toNat = (x.bv.toNat * 2 ^ k.val) % 2 ^ 64
  rw [Nat.mod_eq_of_lt hk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem wshr32_val (x : U64) : (Std.U64.wrapping_shr x 32#u32).val = x.val / 2 ^ 32 :=
  wshr_val x 32#u32 (by decide)

theorem wshl32_val (x : U64) : (Std.U64.wrapping_shl x 32#u32).val = (x.val * 2 ^ 32) % 2 ^ 64 :=
  wshl_val x 32#u32 (by decide)

private theorem val_0u64 : (0#u64).val = 0 := rfl
private theorem val_1u64 : (1#u64).val = 1 := rfl
private theorem val_1u32 : (1#u32).val = 1 := rfl
private theorem val_2u32 : (2#u32).val = 2 := rfl
private theorem val_3u32 : (3#u32).val = 3 := rfl
private theorem val_61u32 : (61#u32).val = 61 := rfl
private theorem val_62u32 : (62#u32).val = 62 := rfl
private theorem val_1usize : (1#usize).val = 1 := rfl
private theorem val_4usize : (4#usize).val = 4 := rfl
private theorem val_8usize : (8#usize).val = 8 := rfl

private def powSteps : ℕ → ℕ
  | 0 => 0
  | n + 1 => powSteps ((n + 1) / 2) + 1

private theorem powSteps_zero : powSteps 0 = 0 := by unfold powSteps; rfl

private theorem powSteps_pos (e : ℕ) (he : 0 < e) : powSteps e = powSteps (e / 2) + 1 := by
  cases e with
  | zero => omega
  | succ m => rw [powSteps]

theorem and_eps_val (x : U64) : (x &&& goldilocks.lanes.EPS).val = x.val % 2 ^ 32 := by
  have he : goldilocks.lanes.EPS.bv = BitVec.ofNat 64 (2 ^ 32 - 1) := by unfold goldilocks.lanes.EPS; rfl
  change (x.bv &&& goldilocks.lanes.EPS.bv).toNat = x.bv.toNat % 2 ^ 32
  rw [he, BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.and_two_pow_sub_one_eq_mod x.bv.toNat 32

theorem and_one_val (x : U64) : (x &&& 1#u64).val = x.val % 2 := by
  change (x.bv &&& (1#64)).toNat = x.bv.toNat % 2
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.bv.toNat 1

theorem cast32_64_val (x : U64) :
    (UScalar.cast .U64 (UScalar.cast .U32 x)).val = x.val % 2 ^ 32 := by
  rw [cast64, cast32v]

theorem lor_lo_hi32_val (a b : U64) (ha : a.val < 2 ^ 32) (hb : b.val % 2 ^ 32 = 0) :
    (a ||| b).val = a.val + b.val := by
  have hb_eq : b.val = (b.val / 2 ^ 32) <<< 32 := by rw [Nat.shiftLeft_eq]; omega
  change (a.bv ||| b.bv).toNat = a.bv.toNat + b.bv.toNat
  rw [BitVec.toNat_or]
  change a.val ||| b.val = a.val + b.val
  rw [hb_eq, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.add_comm]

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

theorem add_usize_val {a b L : Usize} (h : a.val + b.val ≤ L.val) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
  have hL := L.hBounds
  exact Nat.mod_eq_of_lt (by omega)

theorem u64_bytes_roundtrip (x : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val, core.num.U64.from_le_bytes, BitVec.toNat_cast]
  have e : List.map U8.bv (core.num.U64.to_le_bytes x).val = x.bv.toLEBytes := by
    simp only [core.num.U64.to_le_bytes, Array.from_val, List.map_map]
    exact List.map_id _
  rw [congrArg (fun l => (BitVec.fromLEBytes l).toNat) e]
  simp only [BitVec.fromLEBytes_toLEBytes (show UScalarTy.U64.numBits % 8 = 0 by decide), BitVec.toNat_cast]

/-! ## Raw Goldilocks arithmetic helpers -/

/-- `reduce_lo_hi lo hi` reduces `lo + hi * 2^64` modulo `pGL` for any `lo : U64` and `hi < 2^32`. -/
theorem reduce_lo_hi_correct (lo hi : U64) (hhi : hi.val < 2 ^ 32) :
    ∃ r : U64, goldilocks.reduce_lo_hi lo hi = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (lo.val : FGL) + (hi.val : FGL) * (epsGL : FGL) := by
  unfold goldilocks.reduce_lo_hi
  simp only [lift, bind_ok]
  have hlo := u64v lo
  have ht1 : (core.num.U64.wrapping_mul hi goldilocks.lanes.EPS).val = hi.val * epsGL := by
    rw [wmul, eps_val, Nat.mod_eq_of_lt]
    have h1 : hi.val * epsGL ≤ (2 ^ 32 - 1) * epsGL := Nat.mul_le_mul_right epsGL (by omega)
    have h2 : (2 ^ 32 - 1) * epsGL < 2 ^ 64 := by decide
    exact lt_of_le_of_lt h1 h2
  have ht1_le : hi.val * epsGL ≤ pGL - 2 ^ 32 := by
    have h1 : hi.val * epsGL ≤ (2 ^ 32 - 1) * epsGL := Nat.mul_le_mul_right epsGL (by omega)
    have h2 : (2 ^ 32 - 1) * epsGL = pGL - 2 ^ 32 := by decide
    exact h2 ▸ h1
  have hc : (core.num.U64.wrapping_sub goldilocks.P (core.num.U64.wrapping_mul hi goldilocks.lanes.EPS)).val =
      pGL - hi.val * epsGL := by
    rw [wsub, p_val, ht1]
    have h1 : pGL + (2 ^ 64 - hi.val * epsGL) = (pGL - hi.val * epsGL) + 2 ^ 64 := by omgGL
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omgGL)]
  split_ifs with hge
  · refine ⟨_, rfl, ?_, ?_⟩
    · have hge' : pGL - hi.val * epsGL ≤ lo.val := by
        change (core.num.U64.wrapping_sub goldilocks.P _).val ≤ lo.val at hge; omgGL
      rw [wsub, hc]
      have h1 : lo.val + (2 ^ 64 - (pGL - hi.val * epsGL)) =
          (lo.val - (pGL - hi.val * epsGL)) + 2 ^ 64 := by omgGL
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omgGL)]
      omgGL
    · have hge' : pGL - hi.val * epsGL ≤ lo.val := by
        change (core.num.U64.wrapping_sub goldilocks.P _).val ≤ lo.val at hge; omgGL
      have hval : (core.num.U64.wrapping_sub lo
          (core.num.U64.wrapping_sub goldilocks.P (core.num.U64.wrapping_mul hi goldilocks.lanes.EPS))).val =
          lo.val + hi.val * epsGL - pGL := by
        rw [wsub, hc]
        have h1 : lo.val + (2 ^ 64 - (pGL - hi.val * epsGL)) =
            (lo.val + hi.val * epsGL - pGL) + 2 ^ 64 := by omgGL
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omgGL)]
      rw [hval]
      have hadd : (lo.val + hi.val * epsGL - pGL) + pGL = lo.val + hi.val * epsGL := by omgGL
      have hc' : (((lo.val + hi.val * epsGL - pGL) : ℕ) : FGL) + (pGL : FGL) =
          ((lo.val + hi.val * epsGL : ℕ) : FGL) := by
        rw [← Nat.cast_add, hadd]
      rw [pGL_cast_zero, add_zero] at hc'
      rw [hc']; push_cast; ring
  · refine ⟨_, rfl, ?_, ?_⟩
    · have hlt : lo.val < pGL - hi.val * epsGL := by
        change ¬ (core.num.U64.wrapping_sub goldilocks.P _).val ≤ lo.val at hge; omgGL
      rw [wadd, ht1, Nat.mod_eq_of_lt (by omgGL)]; omgGL
    · have hlt : lo.val < pGL - hi.val * epsGL := by
        change ¬ (core.num.U64.wrapping_sub goldilocks.P _).val ≤ lo.val at hge; omgGL
      rw [wadd, ht1, Nat.mod_eq_of_lt (by omgGL)]; push_cast; ring

theorem add_raw_correct (a b : U64) (ha : a.val < pGL) (hb : b.val < pGL) :
    ∃ r : U64, goldilocks.lanes.add_raw a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (a.val : FGL) + (b.val : FGL) := by
  unfold goldilocks.lanes.add_raw
  simp only [lift, bind_ok]
  have ht : (core.num.U64.wrapping_sub goldilocks.P b).val = pGL - b.val := by
    rw [wsub, p_val]
    have h1 : pGL + (2 ^ 64 - b.val) = (pGL - b.val) + 2 ^ 64 := by omgGL
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omgGL)]
  split_ifs with hge
  · have hge' : pGL - b.val ≤ a.val := by
      change (core.num.U64.wrapping_sub goldilocks.P b).val ≤ a.val at hge; omgGL
    have hv : (core.num.U64.wrapping_sub a (core.num.U64.wrapping_sub goldilocks.P b)).val =
        a.val + b.val - pGL := by
      rw [wsub, ht]
      have h1 : a.val + (2 ^ 64 - (pGL - b.val)) = (a.val + b.val - pGL) + 2 ^ 64 := by omgGL
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omgGL)]
    refine ⟨_, rfl, by omgGL, ?_⟩
    rw [hv]
    have hadd : (a.val + b.val - pGL) + pGL = a.val + b.val := by omgGL
    have hc : (((a.val + b.val - pGL : ℕ) : FGL)) + (pGL : FGL) = (a.val : FGL) + (b.val : FGL) := by
      rw [← Nat.cast_add, hadd, Nat.cast_add]
    rw [pGL_cast_zero, add_zero] at hc
    exact hc
  · have hlt : a.val < pGL - b.val := by
      change ¬ (core.num.U64.wrapping_sub goldilocks.P b).val ≤ a.val at hge; omgGL
    have hv : (core.num.U64.wrapping_add a b).val = a.val + b.val := by
      rw [wadd, Nat.mod_eq_of_lt (by omgGL)]
    refine ⟨_, rfl, by omgGL, by rw [hv, Nat.cast_add]⟩

theorem sub_raw_bounded (a b : U64) (ha : a.val ≤ pGL) (hb : b.val ≤ pGL) :
    ∃ r : U64, goldilocks.lanes.sub_raw a b = .ok r ∧ r.val ≤ pGL ∧
      (a.val < pGL → r.val < pGL) ∧
      (r.val : FGL) = (a.val : FGL) - (b.val : FGL) := by
  unfold goldilocks.lanes.sub_raw
  simp only [lift, bind_ok]
  split_ifs with hlt
  · have hlt' : a.val < b.val := hlt
    have hd : (core.num.U64.wrapping_sub a b).val = 2 ^ 64 + a.val - b.val := by
      rw [wsub, Nat.mod_eq_of_lt (by omgGL)]; omgGL
    have hv : (core.num.U64.wrapping_add (core.num.U64.wrapping_sub a b) goldilocks.P).val =
        pGL + a.val - b.val := by
      rw [wadd, hd, p_val]
      have h1 : (2 ^ 64 + a.val - b.val) + pGL = (pGL + a.val - b.val) + 2 ^ 64 := by omgGL
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omgGL)]
    refine ⟨_, rfl, by omgGL, by intro; omgGL, ?_⟩
    rw [hv]
    have hadd : (pGL + a.val - b.val) + b.val = pGL + a.val := by omgGL
    have hc : (((pGL + a.val - b.val : ℕ) : FGL)) + (b.val : FGL) = (pGL : FGL) + (a.val : FGL) := by
      rw [← Nat.cast_add, hadd, Nat.cast_add]
    rw [pGL_cast_zero, zero_add] at hc
    linear_combination hc
  · have hge : b.val ≤ a.val := by change ¬ a.val < b.val at hlt; omega
    have hv : (core.num.U64.wrapping_sub a b).val = a.val - b.val := by
      rw [wsub]
      have h1 : a.val + (2 ^ 64 - b.val) = (a.val - b.val) + 2 ^ 64 := by omgGL
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omgGL)]
    refine ⟨_, rfl, by omgGL, by intro; omgGL, ?_⟩
    rw [hv]
    have hadd : (a.val - b.val) + b.val = a.val := by omega
    have hc : (((a.val - b.val : ℕ) : FGL)) + (b.val : FGL) = (a.val : FGL) := by
      rw [← Nat.cast_add, hadd]
    linear_combination hc

theorem sub_raw_right (a b : U64) (ha : a.val < pGL) (hb : b.val ≤ pGL) :
    ∃ r : U64, goldilocks.lanes.sub_raw a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (a.val : FGL) - (b.val : FGL) := by
  obtain ⟨r, e, _, c, v⟩ := sub_raw_bounded a b ha.le hb
  exact ⟨r, e, c ha, v⟩

theorem sub_raw_correct (a b : U64) (ha : a.val < pGL) (hb : b.val < pGL) :
    ∃ r : U64, goldilocks.lanes.sub_raw a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (a.val : FGL) - (b.val : FGL) := by
  obtain ⟨r, e, c, v⟩ := sub_raw_right a b ha hb.le
  exact ⟨r, e, c, v⟩

theorem neg_raw_correct (a : U64) (ha : a.val < pGL) :
    ∃ r : U64, goldilocks.neg_raw a = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = -(a.val : FGL) := by
  unfold goldilocks.neg_raw
  simp only [lift, bind_ok, remP]
  have hd : (core.num.U64.wrapping_sub goldilocks.P a).val = pGL - a.val := by
    rw [wsub, p_val]
    have h1 : pGL + (2 ^ 64 - a.val) = (pGL - a.val) + 2 ^ 64 := by omgGL
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omgGL)]
  refine ⟨_, rfl, by rw [umodP_val]; exact Nat.mod_lt _ pGL_pos, ?_⟩
  rw [umodP_val, cast_modGL, hd]
  have hadd : (pGL - a.val) + a.val = pGL := by omega
  have hc : (((pGL - a.val : ℕ) : FGL)) + (a.val : FGL) = (pGL : FGL) := by
    rw [← Nat.cast_add, hadd]
  rw [pGL_cast_zero] at hc
  linear_combination hc

/-- A natural-number identity `r + k * pGL = lo + hi * epsGL` read in `FGL`. -/
theorem fgl_red {r lo hi k : ℕ} (h : r + k * pGL = lo + hi * epsGL) :
    (r : FGL) = (lo : FGL) + (hi : FGL) * (epsGL : FGL) := by
  have h2 : ((r + k * pGL : ℕ) : FGL) = ((lo + hi * epsGL : ℕ) : FGL) := by rw [h]
  rw [Nat.cast_add, Nat.cast_mul, pGL_cast_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_mul] at h2
  exact h2

/-- Column form of a 128-bit product: with `B + A / 2^32 + C = m + c * 2^64`, the high word of
`A + (B + C) * 2^32 + D * 2^64` is `D + m / 2^32 + c * 2^32`. -/
theorem wide_split (A B C D m c : ℕ) (hT : B + A / 2 ^ 32 + C = m + c * 2 ^ 64) :
    (A + (B + C) * 2 ^ 32 + D * 2 ^ 64) % 2 ^ 64 + (D + m / 2 ^ 32 + c * 2 ^ 32) * 2 ^ 64 =
      A + (B + C) * 2 ^ 32 + D * 2 ^ 64 := by
  have h1 : A + (B + C) * 2 ^ 32 + D * 2 ^ 64 =
      (A % 2 ^ 32 + m % 2 ^ 32 * 2 ^ 32) + (D + m / 2 ^ 32 + c * 2 ^ 32) * 2 ^ 64 := by omega
  have h2 : A % 2 ^ 32 + m % 2 ^ 32 * 2 ^ 32 < 2 ^ 64 := by omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

/-- Column form of a 128-bit square: the high word of `A + B * 2^33 + D * 2^64` is
`D + (B + A / 2^33) / 2^31`. -/
theorem wide_split_sq (A B D : ℕ) :
    (A + B * 2 ^ 33 + D * 2 ^ 64) % 2 ^ 64 + (D + (B + A / 2 ^ 33) / 2 ^ 31) * 2 ^ 64 =
      A + B * 2 ^ 33 + D * 2 ^ 64 := by
  have h1 : A + B * 2 ^ 33 + D * 2 ^ 64 =
      (A % 2 ^ 33 + (B + A / 2 ^ 33) % 2 ^ 31 * 2 ^ 33) +
        (D + (B + A / 2 ^ 33) / 2 ^ 31) * 2 ^ 64 := by omega
  have h2 : A % 2 ^ 33 + (B + A / 2 ^ 33) % 2 ^ 31 * 2 ^ 33 < 2 ^ 64 := by omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

/-- `mul_wide a b` returns the exact 128-bit product as `(lo, hi)` with `lo + hi * 2^64 = a * b`,
for all `a, b : U64`. -/
theorem mul_wide_correct (a b : U64) :
    ∃ lo hi : U64, goldilocks.lanes.mul_wide a b = .ok (lo, hi) ∧
      lo.val + hi.val * 2 ^ 64 = a.val * b.val := by
  unfold goldilocks.lanes.mul_wide
  simp only [lift, bind_ok]
  have ha := u64v a
  have hb := u64v b
  set a0 := a.val % 2 ^ 32
  set a1 := a.val / 2 ^ 32
  set b0 := b.val % 2 ^ 32
  set b1 := b.val / 2 ^ 32
  have ha_eq : a.val = a0 + a1 * 2 ^ 32 := by omega
  have hb_eq : b.val = b0 + b1 * 2 ^ 32 := by omega
  have ha0 : a0 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  have ha1 : a1 < 2 ^ 32 := by omega
  have hb0 : b0 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  have hb1 : b1 < 2 ^ 32 := by omega
  have hK : (2 ^ 32 - 1) * (2 ^ 32 - 1) = 18446744065119617025 := by norm_num
  have hA : a0 * b0 ≤ 18446744065119617025 := hK ▸ Nat.mul_le_mul (by omega) (by omega)
  have hB : a0 * b1 ≤ 18446744065119617025 := hK ▸ Nat.mul_le_mul (by omega) (by omega)
  have hC : a1 * b0 ≤ 18446744065119617025 := hK ▸ Nat.mul_le_mul (by omega) (by omega)
  have hD : a1 * b1 ≤ 18446744065119617025 := hK ▸ Nat.mul_le_mul (by omega) (by omega)
  have hN : a.val * b.val = a0 * b0 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a1 * b1 * 2 ^ 64 := by
    rw [ha_eq, hb_eq]; ring
  set loU := core.num.U64.wrapping_mul a b
  set a0U := a &&& goldilocks.lanes.EPS
  set a1U := Std.U64.wrapping_shr a 32#u32
  set b0U := b &&& goldilocks.lanes.EPS
  set b1U := Std.U64.wrapping_shr b 32#u32
  set p00U := core.num.U64.wrapping_mul a0U b0U
  set p01U := core.num.U64.wrapping_mul a0U b1U
  set p10U := core.num.U64.wrapping_mul a1U b0U
  set p11U := core.num.U64.wrapping_mul a1U b1U
  have vlo : loU.val = (a.val * b.val) % 2 ^ 64 := wmul a b
  have va0 : a0U.val = a0 := and_eps_val a
  have va1 : a1U.val = a1 := wshr_val a 32#u32 (by decide)
  have vb0 : b0U.val = b0 := and_eps_val b
  have vb1 : b1U.val = b1 := wshr_val b 32#u32 (by decide)
  have vp00 : p00U.val = a0 * b0 := by rw [wmul, va0, vb0]; exact Nat.mod_eq_of_lt (by omega)
  have vp01 : p01U.val = a0 * b1 := by rw [wmul, va0, vb1]; exact Nat.mod_eq_of_lt (by omega)
  have vp10 : p10U.val = a1 * b0 := by rw [wmul, va1, vb0]; exact Nat.mod_eq_of_lt (by omega)
  have vp11 : p11U.val = a1 * b1 := by rw [wmul, va1, vb1]; exact Nat.mod_eq_of_lt (by omega)
  set tU := core.num.U64.wrapping_add p01U (Std.U64.wrapping_shr p00U 32#u32)
  set mU := core.num.U64.wrapping_add tU p10U
  set hiU := core.num.U64.wrapping_add p11U (Std.U64.wrapping_shr mU 32#u32)
  -- t = p01 + (p00 >> 32) does not wrap.
  have vt : tU.val = a0 * b1 + a0 * b0 / 2 ^ 32 := by
    rw [wadd, vp01, wshr32_val, vp00]; exact Nat.mod_eq_of_lt (by omega)
  have vm : mU.val = (a0 * b1 + a0 * b0 / 2 ^ 32 + a1 * b0) % 2 ^ 64 := by rw [wadd, vt, vp10]
  have vs : (Std.U64.wrapping_shr mU 32#u32).val = mU.val / 2 ^ 32 := wshr32_val mU
  have vhi : hiU.val = a1 * b1 + mU.val / 2 ^ 32 := by
    rw [wadd, vp11, vs]; exact Nat.mod_eq_of_lt (by omega)
  by_cases h : mU < p10U
  · -- m wrapped: the carry out of the middle column is worth 2^32 in `hi`.
    have hc : mU.val < a1 * b0 := by rw [← vp10]; exact h
    have hT : a0 * b1 + a0 * b0 / 2 ^ 32 + a1 * b0 = mU.val + 2 ^ 64 := by omega
    have vhi1 : (core.num.U64.wrapping_add hiU 4294967296#u64).val =
        a1 * b1 + mU.val / 2 ^ 32 + 2 ^ 32 := by
      rw [wadd, vhi]
      change (a1 * b1 + mU.val / 2 ^ 32 + 4294967296) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    simp only [h, ↓reduceIte]
    refine ⟨_, _, rfl, ?_⟩
    have hs := wide_split (a0 * b0) (a0 * b1) (a1 * b0) (a1 * b1) mU.val 1 (by omega)
    rw [one_mul] at hs
    rw [vlo, vhi1, hN]; exact hs
  · have hc : a1 * b0 ≤ mU.val := by rw [← vp10]; change ¬ mU.val < p10U.val at h; omega
    have hT : a0 * b1 + a0 * b0 / 2 ^ 32 + a1 * b0 = mU.val := by omega
    simp only [h, ↓reduceIte]
    refine ⟨_, _, rfl, ?_⟩
    have hs := wide_split (a0 * b0) (a0 * b1) (a1 * b0) (a1 * b1) mU.val 0 (by omega)
    rw [zero_mul, add_zero] at hs
    rw [vlo, vhi, hN]; exact hs

/-- `square_wide a` returns the exact 128-bit square as `(lo, hi)` with `lo + hi * 2^64 = a * a`,
for all `a : U64`. -/
theorem square_wide_correct (a : U64) :
    ∃ lo hi : U64, goldilocks.lanes.square_wide a = .ok (lo, hi) ∧
      lo.val + hi.val * 2 ^ 64 = a.val * a.val := by
  unfold goldilocks.lanes.square_wide
  simp only [lift, bind_ok]
  have ha := u64v a
  set a0 := a.val % 2 ^ 32
  set a1 := a.val / 2 ^ 32
  have ha_eq : a.val = a0 + a1 * 2 ^ 32 := by omega
  have ha0 : a0 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  have ha1 : a1 < 2 ^ 32 := by omega
  have hK : (2 ^ 32 - 1) * (2 ^ 32 - 1) = 18446744065119617025 := by norm_num
  have hA : a0 * a0 ≤ 18446744065119617025 := hK ▸ Nat.mul_le_mul (by omega) (by omega)
  have hB : a0 * a1 ≤ 18446744065119617025 := hK ▸ Nat.mul_le_mul (by omega) (by omega)
  have hD : a1 * a1 ≤ 18446744065119617025 := hK ▸ Nat.mul_le_mul (by omega) (by omega)
  have hN : a.val * a.val = a0 * a0 + a0 * a1 * 2 ^ 33 + a1 * a1 * 2 ^ 64 := by
    rw [ha_eq]; ring
  set loU := core.num.U64.wrapping_mul a a
  set a0U := a &&& goldilocks.lanes.EPS
  set a1U := Std.U64.wrapping_shr a 32#u32
  set p00U := core.num.U64.wrapping_mul a0U a0U
  set p01U := core.num.U64.wrapping_mul a0U a1U
  set p11U := core.num.U64.wrapping_mul a1U a1U
  have vlo : loU.val = (a.val * a.val) % 2 ^ 64 := wmul a a
  have va0 : a0U.val = a0 := and_eps_val a
  have va1 : a1U.val = a1 := wshr_val a 32#u32 (by decide)
  have vp00 : p00U.val = a0 * a0 := by rw [wmul, va0]; exact Nat.mod_eq_of_lt (by omega)
  have vp01 : p01U.val = a0 * a1 := by rw [wmul, va0, va1]; exact Nat.mod_eq_of_lt (by omega)
  have vp11 : p11U.val = a1 * a1 := by rw [wmul, va1]; exact Nat.mod_eq_of_lt (by omega)
  set sU := core.num.U64.wrapping_add p01U (Std.U64.wrapping_shr p00U 33#u32)
  have vs : sU.val = a0 * a1 + a0 * a0 / 2 ^ 33 := by
    rw [wadd, vp01, wshr_val p00U 33#u32 (by decide), vp00]
    change (a0 * a1 + a0 * a0 / 2 ^ 33) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have vhi : (core.num.U64.wrapping_add p11U (Std.U64.wrapping_shr sU 31#u32)).val =
      a1 * a1 + (a0 * a1 + a0 * a0 / 2 ^ 33) / 2 ^ 31 := by
    rw [wadd, vp11, wshr_val sU 31#u32 (by decide), vs]
    change (a1 * a1 + (a0 * a1 + a0 * a0 / 2 ^ 33) / 2 ^ 31) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, _, rfl, ?_⟩
  rw [vlo, vhi, hN]; exact wide_split_sq (a0 * a0) (a0 * a1) (a1 * a1)

/-- `(h0 + h1 * 2^32 + h1) * (2^32 - 1) mod 2^64` for 32-bit `h0, h1`: it is `h0 * (2^32 - 1) - h1`
when that is non-negative, and `2^64 - h1` otherwise (then `h0 = 0`). -/
theorem eps_fold (h0 h1 : ℕ) (hh0 : h0 < 2 ^ 32) (hh1 : h1 < 2 ^ 32) :
    (h1 ≤ h0 * 4294967295 ∧
        (h0 + h1 * 2 ^ 32 + h1) * 4294967295 % 2 ^ 64 = h0 * 4294967295 - h1) ∨
      (h0 = 0 ∧ 0 < h1 ∧ (h0 + h1 * 2 ^ 32 + h1) * 4294967295 % 2 ^ 64 = 2 ^ 64 - h1) := by
  by_cases hc : h1 ≤ h0 * 4294967295
  · left
    have e : (h0 + h1 * 2 ^ 32 + h1) * 4294967295 = (h0 * 4294967295 - h1) + h1 * 2 ^ 64 := by
      omega
    refine ⟨hc, ?_⟩
    rw [e, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  · right
    have e0 : h0 = 0 := by omega
    subst e0
    have hpos : 0 < h1 := by omega
    have e : (0 + h1 * 2 ^ 32 + h1) * 4294967295 = (2 ^ 64 - h1) + (h1 - 1) * 2 ^ 64 := by
      omega
    refine ⟨rfl, hpos, ?_⟩
    rw [e, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- The unsplit high-word term of `reduce_wide`: `v = (hi + (hi >> 32)) * EPS mod 2^64` is
`hi_lo * EPS - hi_hi` when that is non-negative, and `2^64 - hi_hi` otherwise (then `hi_lo = 0`). -/
theorem reduce_wide_v (hi : U64) :
    let v := core.num.U64.wrapping_mul
      (core.num.U64.wrapping_add hi (Std.U64.wrapping_shr hi 32#u32)) goldilocks.lanes.EPS
    (hi.val / 2 ^ 32 ≤ hi.val % 2 ^ 32 * epsGL ∧
        v.val = hi.val % 2 ^ 32 * epsGL - hi.val / 2 ^ 32 ∧ v.val < pGL) ∨
      (hi.val % 2 ^ 32 = 0 ∧ 0 < hi.val / 2 ^ 32 ∧ v.val = 2 ^ 64 - hi.val / 2 ^ 32 ∧
        pGL ≤ v.val) := by
  have hhi := u64v hi
  have hsum : hi.val + hi.val / 2 ^ 32 =
      hi.val % 2 ^ 32 + hi.val / 2 ^ 32 * 2 ^ 32 + hi.val / 2 ^ 32 := by omega
  have vv : (core.num.U64.wrapping_mul
      (core.num.U64.wrapping_add hi (Std.U64.wrapping_shr hi 32#u32)) goldilocks.lanes.EPS).val =
      (hi.val % 2 ^ 32 + hi.val / 2 ^ 32 * 2 ^ 32 + hi.val / 2 ^ 32) * 4294967295 % 2 ^ 64 := by
    rw [wmul, wadd, wshr32_val, eps_val, Nat.mod_mul_mod, hsum]
  have h0lt : hi.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  have h1lt : hi.val / 2 ^ 32 < 2 ^ 32 := by omega
  intro v
  change (_ ∧ (core.num.U64.wrapping_mul _ _).val = _ ∧ (core.num.U64.wrapping_mul _ _).val < _) ∨
    (_ ∧ _ ∧ (core.num.U64.wrapping_mul _ _).val = _ ∧ _ ≤ (core.num.U64.wrapping_mul _ _).val)
  rw [vv]
  rcases eps_fold (hi.val % 2 ^ 32) (hi.val / 2 ^ 32) h0lt h1lt with ⟨hc, hx⟩ | ⟨h0, hpos, hx⟩
  · left
    refine ⟨hc, hx, ?_⟩
    rw [hx]; change _ < 18446744069414584321; omega
  · right
    refine ⟨h0, hpos, hx, ?_⟩
    rw [hx]; change 18446744069414584321 ≤ _; omega

/-- `reduce_wide lo hi` reduces `lo + hi * 2^64` modulo `pGL` to its canonical residue, for all
`lo, hi : U64`. -/
theorem reduce_wide_correct (lo hi : U64) :
    ∃ r : U64, goldilocks.lanes.reduce_wide lo hi = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (lo.val : FGL) + (hi.val : FGL) * (epsGL : FGL) := by
  unfold goldilocks.lanes.reduce_wide
  simp only [lift, bind_ok]
  have hlo := u64v lo
  have hhi := u64v hi
  have hv := reduce_wide_v hi
  set vU := core.num.U64.wrapping_mul
    (core.num.U64.wrapping_add hi (Std.U64.wrapping_shr hi 32#u32)) goldilocks.lanes.EPS
  set zU := core.num.U64.wrapping_add lo vU
  have vz : zU.val = (lo.val + vU.val) % 2 ^ 64 := wadd lo vU
  have hvb := u64v vU
  rcases hv with ⟨hge, hvv, hvlt⟩ | ⟨h00, h1pos, hvv, hvge⟩
  · -- `hi_lo * EPS - hi_hi >= 0`: `v` is that value, below `pGL`.
    have hnv : ¬ (vU ≥ goldilocks.P) := by
      change ¬ (goldilocks.P.val ≤ vU.val); rw [p_val]; omega
    simp only [hnv, ↓reduceIte]
    by_cases hz : zU < vU
    · have hz' : zU.val < vU.val := hz
      have vz1 : (core.num.U64.wrapping_add zU goldilocks.lanes.EPS).val = lo.val + vU.val - pGL := by
        rw [wadd, eps_val, vz]; omgGL
      have hn1 : ¬ (core.num.U64.wrapping_add zU goldilocks.lanes.EPS ≥ goldilocks.P) := by
        change ¬ (goldilocks.P.val ≤ _); rw [p_val, vz1]; omgGL
      simp only [hz, ↓reduceIte, bind_ok, hn1]
      refine ⟨_, rfl, by rw [vz1]; omgGL, ?_⟩
      rw [vz1]
      exact fgl_red (k := hi.val / 2 ^ 32 + 1) (by omgGL)
    · have hz' : vU.val ≤ zU.val := by change ¬ zU.val < vU.val at hz; omega
      simp only [hz, ↓reduceIte, bind_ok]
      by_cases hp : zU ≥ goldilocks.P
      · have hp' : pGL ≤ zU.val := by rw [← p_val]; exact hp
        have vz1 : (core.num.U64.wrapping_add zU goldilocks.lanes.EPS).val = lo.val + vU.val - pGL := by
          rw [wadd, eps_val, vz]; omgGL
        simp only [hp, ↓reduceIte]
        refine ⟨_, rfl, by rw [vz1]; omgGL, ?_⟩
        rw [vz1]
        exact fgl_red (k := hi.val / 2 ^ 32 + 1) (by omgGL)
      · have hp' : zU.val < pGL := by rw [← p_val]; change ¬ goldilocks.P.val ≤ zU.val at hp; omega
        simp only [hp, ↓reduceIte]
        refine ⟨_, rfl, hp', ?_⟩
        exact fgl_red (k := hi.val / 2 ^ 32) (by omgGL)
  · -- `hi_lo = 0 < hi_hi`: `v = 2^64 - hi_hi`, at least `pGL`.
    have hpv : vU ≥ goldilocks.P := by
      change goldilocks.P.val ≤ vU.val; rw [p_val]; exact hvge
    simp only [hpv, ↓reduceIte]
    by_cases hz : zU < vU
    · have hz' : zU.val < vU.val := hz
      simp only [hz, ↓reduceIte]
      by_cases hp : zU ≥ goldilocks.P
      · have hp' : pGL ≤ zU.val := by rw [← p_val]; exact hp
        have vz1 : (core.num.U64.wrapping_add zU goldilocks.lanes.EPS).val =
            lo.val - hi.val / 2 ^ 32 - pGL := by
          rw [wadd, eps_val, vz]; omgGL
        simp only [hp, ↓reduceIte]
        refine ⟨_, rfl, by rw [vz1]; omgGL, ?_⟩
        rw [vz1]
        exact fgl_red (k := hi.val / 2 ^ 32 + 1) (by omgGL)
      · have hp' : zU.val < pGL := by rw [← p_val]; change ¬ goldilocks.P.val ≤ zU.val at hp; omega
        simp only [hp, ↓reduceIte]
        refine ⟨_, rfl, hp', ?_⟩
        exact fgl_red (k := hi.val / 2 ^ 32) (by omgGL)
    · have hz' : vU.val ≤ zU.val := by change ¬ zU.val < vU.val at hz; omega
      have vz1 : (core.num.U64.wrapping_sub zU goldilocks.lanes.EPS).val =
          lo.val + pGL - hi.val / 2 ^ 32 := by
        rw [wsub, eps_val, vz]; omgGL
      simp only [hz, ↓reduceIte]
      refine ⟨_, rfl, by rw [vz1]; omgGL, ?_⟩
      rw [vz1]
      exact fgl_red (k := hi.val / 2 ^ 32 - 1) (by omgGL)

/-- `reduce_wide_lazy lo hi` returns a `u64` congruent to `lo + hi * 2^64` modulo `pGL` (not
necessarily below `pGL`), for all `lo, hi : U64`. -/
theorem reduce_wide_lazy_correct (lo hi : U64) :
    ∃ r : U64, goldilocks.lanes.reduce_wide_lazy lo hi = .ok r ∧
      (r.val : FGL) = (lo.val : FGL) + (hi.val : FGL) * (epsGL : FGL) := by
  unfold goldilocks.lanes.reduce_wide_lazy
  simp only [lift, bind_ok]
  have hlo := u64v lo
  have hhi := u64v hi
  have hv := reduce_wide_v hi
  set vU := core.num.U64.wrapping_mul
    (core.num.U64.wrapping_add hi (Std.U64.wrapping_shr hi 32#u32)) goldilocks.lanes.EPS
  set zU := core.num.U64.wrapping_add lo vU
  have vz : zU.val = (lo.val + vU.val) % 2 ^ 64 := wadd lo vU
  have hvb := u64v vU
  rcases hv with ⟨hge, hvv, hvlt⟩ | ⟨h00, h1pos, hvv, hvge⟩
  · have hnv : ¬ (vU ≥ goldilocks.P) := by
      change ¬ (goldilocks.P.val ≤ vU.val); rw [p_val]; omega
    simp only [hnv, ↓reduceIte]
    by_cases hz : zU < vU
    · have hz' : zU.val < vU.val := hz
      have vz1 : (core.num.U64.wrapping_add zU goldilocks.lanes.EPS).val = lo.val + vU.val - pGL := by
        rw [wadd, eps_val, vz]; omgGL
      simp only [hz, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      rw [vz1]
      exact fgl_red (k := hi.val / 2 ^ 32 + 1) (by omgGL)
    · have hz' : vU.val ≤ zU.val := by change ¬ zU.val < vU.val at hz; omega
      simp only [hz, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      exact fgl_red (k := hi.val / 2 ^ 32) (by omgGL)
  · have hpv : vU ≥ goldilocks.P := by
      change goldilocks.P.val ≤ vU.val; rw [p_val]; exact hvge
    simp only [hpv, ↓reduceIte]
    by_cases hz : zU ≥ vU
    · have hz' : vU.val ≤ zU.val := hz
      have vz1 : (core.num.U64.wrapping_sub zU goldilocks.lanes.EPS).val =
          lo.val + pGL - hi.val / 2 ^ 32 := by
        rw [wsub, eps_val, vz]; omgGL
      simp only [hz, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      rw [vz1]
      exact fgl_red (k := hi.val / 2 ^ 32 - 1) (by omgGL)
    · have hz' : zU.val < vU.val := by change ¬ vU.val ≤ zU.val at hz; omega
      simp only [hz, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      exact fgl_red (k := hi.val / 2 ^ 32) (by omgGL)

/-- A 128-bit value `lo + hi * 2^64 = n` read in `FGL` with `2^64 = epsGL`. -/
theorem wide_zmod {lo hi n : ℕ} (h : lo + hi * 2 ^ 64 = n) :
    (lo : FGL) + (hi : FGL) * (epsGL : FGL) = (n : FGL) := by
  rw [← h, ← two64_zmod]; push_cast; ring

/-- `mul_raw a b` computes exact canonical `(a * b) mod pGL` for all `a, b : U64`. -/
theorem mul_raw_correct (a b : U64) :
    ∃ r : U64, goldilocks.lanes.mul_raw a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (a.val : FGL) * (b.val : FGL) := by
  unfold goldilocks.lanes.mul_raw
  obtain ⟨lo, hi, hw, hval⟩ := mul_wide_correct a b
  obtain ⟨r, hr, hrc, hrv⟩ := reduce_wide_correct lo hi
  refine ⟨r, by simp only [hw, bind_ok]; exact hr, hrc, ?_⟩
  rw [hrv, wide_zmod hval, Nat.cast_mul]

/-- `square_raw a` computes exact canonical `a^2 mod pGL` for all `a : U64`. -/
theorem square_raw_correct (a : U64) :
    ∃ r : U64, goldilocks.lanes.square_raw a = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (a.val : FGL) * (a.val : FGL) := by
  unfold goldilocks.lanes.square_raw
  obtain ⟨lo, hi, hw, hval⟩ := square_wide_correct a
  obtain ⟨r, hr, hrc, hrv⟩ := reduce_wide_correct lo hi
  refine ⟨r, by simp only [hw, bind_ok]; exact hr, hrc, ?_⟩
  rw [hrv, wide_zmod hval, Nat.cast_mul]

/-- `mul_lazy a b` returns a `u64` congruent to `a * b` modulo `pGL` (not necessarily below
`pGL`), for all `a, b : U64`. -/
theorem mul_lazy_correct (a b : U64) :
    ∃ r : U64, goldilocks.lanes.mul_lazy a b = .ok r ∧
      (r.val : FGL) = (a.val : FGL) * (b.val : FGL) := by
  unfold goldilocks.lanes.mul_lazy
  obtain ⟨lo, hi, hw, hval⟩ := mul_wide_correct a b
  obtain ⟨r, hr, hrv⟩ := reduce_wide_lazy_correct lo hi
  refine ⟨r, by simp only [hw, bind_ok]; exact hr, ?_⟩
  rw [hrv, wide_zmod hval, Nat.cast_mul]

/-- `square_lazy a` returns a `u64` congruent to `a^2` modulo `pGL` (not necessarily below
`pGL`), for all `a : U64`. -/
theorem square_lazy_correct (a : U64) :
    ∃ r : U64, goldilocks.lanes.square_lazy a = .ok r ∧
      (r.val : FGL) = (a.val : FGL) * (a.val : FGL) := by
  unfold goldilocks.lanes.square_lazy
  obtain ⟨lo, hi, hw, hval⟩ := square_wide_correct a
  obtain ⟨r, hr, hrv⟩ := reduce_wide_lazy_correct lo hi
  refine ⟨r, by simp only [hw, bind_ok]; exact hr, ?_⟩
  rw [hrv, wide_zmod hval, Nat.cast_mul]

theorem mul3_raw_correct (x : U64) :
    ∃ r : U64, goldilocks.mul3_raw x = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = 3 * (x.val : FGL) := by
  unfold goldilocks.mul3_raw
  simp only [lift, bind_ok]
  have hx := u64v x
  set x4 := Std.U64.wrapping_shl x 2#u32
  set lo := core.num.U64.wrapping_sub x4 x
  set hi := Std.U64.wrapping_shr x 62#u32
  set hi1 : U64 := if x4 < x then core.num.U64.wrapping_sub hi 1#u64 else hi
  have hhi1_ok : (if x4 < x then ok (core.num.U64.wrapping_sub hi 1#u64) else ok hi) = ok hi1 := by
    by_cases h : x4 < x <;> simp [hi1, h]
  have vx4 : x4.val = (4 * x.val) % 2 ^ 64 := by
    rw [wshl_val x 2#u32 (by decide), val_2u32]; congr 1; ring
  have vhi : hi.val = (4 * x.val) / 2 ^ 64 := by
    rw [wshr_val x 62#u32 (by decide), val_62u32]; omega
  have h4x : x4.val + hi.val * 2 ^ 64 = 4 * x.val := by omega
  have hhi1_lt : hi1.val < 2 ^ 32 ∧ lo.val + hi1.val * 2 ^ 64 = 3 * x.val := by
    by_cases h : x4 < x
    · have hlt : x4.val < x.val := h
      have hhi_pos : 1 ≤ hi.val := by omega
      have vhi1 : hi1.val = hi.val - 1 := by
        simp only [hi1, h, ↓reduceIte]
        rw [wsub, val_1u64]
        have h1 : hi.val + (2 ^ 64 - 1) = (hi.val - 1) + 2 ^ 64 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have vlo : lo.val = 2 ^ 64 + x4.val - x.val := by
        rw [wsub, Nat.mod_eq_of_lt (by omega)]; omega
      constructor <;> omega
    · have hge : x.val ≤ x4.val := by change ¬ x4.val < x.val at h; omega
      have vhi1 : hi1.val = hi.val := by simp only [hi1, h, ↓reduceIte]
      have vlo : lo.val = x4.val - x.val := by
        rw [wsub]
        have h1 : x4.val + (2 ^ 64 - x.val) = (x4.val - x.val) + 2 ^ 64 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      constructor <;> omega
  obtain ⟨r, hr, hrc, hrv⟩ := reduce_lo_hi_correct lo hi1 hhi1_lt.1
  refine ⟨r, ?_, hrc, ?_⟩
  · rw [hhi1_ok, bind_ok]; exact hr
  · rw [hrv]
    have hcast : ((3 * x.val : ℕ) : FGL) = ((lo.val + hi1.val * 2 ^ 64 : ℕ) : FGL) := by
      rw [hhi1_lt.2]
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
    rw [hcast]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; rw [two64_zmod]; ring

theorem mul7_raw_correct (x : U64) :
    ∃ r : U64, goldilocks.mul7_raw x = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = 7 * (x.val : FGL) := by
  unfold goldilocks.mul7_raw
  simp only [lift, bind_ok]
  have hx := u64v x
  set x8 := Std.U64.wrapping_shl x 3#u32
  set lo := core.num.U64.wrapping_sub x8 x
  set hi := Std.U64.wrapping_shr x 61#u32
  set hi1 : U64 := if x8 < x then core.num.U64.wrapping_sub hi 1#u64 else hi
  have hhi1_ok : (if x8 < x then ok (core.num.U64.wrapping_sub hi 1#u64) else ok hi) = ok hi1 := by
    by_cases h : x8 < x <;> simp [hi1, h]
  have vx8 : x8.val = (8 * x.val) % 2 ^ 64 := by
    rw [wshl_val x 3#u32 (by decide), val_3u32]; congr 1; ring
  have vhi : hi.val = (8 * x.val) / 2 ^ 64 := by
    rw [wshr_val x 61#u32 (by decide), val_61u32]; omega
  have h8x : x8.val + hi.val * 2 ^ 64 = 8 * x.val := by omega
  have hhi1_lt : hi1.val < 2 ^ 32 ∧ lo.val + hi1.val * 2 ^ 64 = 7 * x.val := by
    by_cases h : x8 < x
    · have hlt : x8.val < x.val := h
      have hhi_pos : 1 ≤ hi.val := by omega
      have vhi1 : hi1.val = hi.val - 1 := by
        simp only [hi1, h, ↓reduceIte]
        rw [wsub, val_1u64]
        have h1 : hi.val + (2 ^ 64 - 1) = (hi.val - 1) + 2 ^ 64 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have vlo : lo.val = 2 ^ 64 + x8.val - x.val := by
        rw [wsub, Nat.mod_eq_of_lt (by omega)]; omega
      constructor <;> omega
    · have hge : x.val ≤ x8.val := by change ¬ x8.val < x.val at h; omega
      have vhi1 : hi1.val = hi.val := by simp only [hi1, h, ↓reduceIte]
      have vlo : lo.val = x8.val - x.val := by
        rw [wsub]
        have h1 : x8.val + (2 ^ 64 - x.val) = (x8.val - x.val) + 2 ^ 64 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      constructor <;> omega
  obtain ⟨r, hr, hrc, hrv⟩ := reduce_lo_hi_correct lo hi1 hhi1_lt.1
  refine ⟨r, ?_, hrc, ?_⟩
  · rw [hhi1_ok, bind_ok]; exact hr
  · rw [hrv]
    have hcast : ((7 * x.val : ℕ) : FGL) = ((lo.val + hi1.val * 2 ^ 64 : ℕ) : FGL) := by
      rw [hhi1_lt.2]
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
    rw [hcast]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; rw [two64_zmod]; ring

/-- Product-splitting identity in `FGL`: each `u64` splits into 32-bit halves. -/
theorem mul_split_zmod (a b : ℕ) :
    (((a % 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32 : ℕ) : FGL) +
      (((a % 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32 +
        (a % 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32 + (a / 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32 : ℕ) : FGL) * (2 ^ 32 : FGL) +
      (((a % 2 ^ 32 * (b / 2 ^ 32)) / 2 ^ 32 + (a / 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32 +
        (a / 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32 : ℕ) : FGL) * (2 ^ 64 : FGL) +
      (((a / 2 ^ 32 * (b / 2 ^ 32)) / 2 ^ 32 : ℕ) : FGL) * (2 ^ 96 : FGL) =
    (a : FGL) * (b : FGL) := by
  have ha : a = a % 2 ^ 32 + (a / 2 ^ 32) * 2 ^ 32 := by omega
  have hb : b = b % 2 ^ 32 + (b / 2 ^ 32) * 2 ^ 32 := by omega
  have h00 : a % 2 ^ 32 * (b % 2 ^ 32) = (a % 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32 + ((a % 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32) * 2 ^ 32 := by omega
  have h01 : a % 2 ^ 32 * (b / 2 ^ 32) = (a % 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32 + ((a % 2 ^ 32 * (b / 2 ^ 32)) / 2 ^ 32) * 2 ^ 32 := by omega
  have h10 : a / 2 ^ 32 * (b % 2 ^ 32) = (a / 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32 + ((a / 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32) * 2 ^ 32 := by omega
  have h11 : a / 2 ^ 32 * (b / 2 ^ 32) = (a / 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32 + ((a / 2 ^ 32 * (b / 2 ^ 32)) / 2 ^ 32) * 2 ^ 32 := by omega
  have hnat : (a % 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32 +
      ((a % 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32 +
        (a % 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32 + (a / 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32) * 2 ^ 32 +
      ((a % 2 ^ 32 * (b / 2 ^ 32)) / 2 ^ 32 + (a / 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32 +
        (a / 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32) * 2 ^ 64 +
      ((a / 2 ^ 32 * (b / 2 ^ 32)) / 2 ^ 32) * 2 ^ 96 = a * b := by
    nlinarith
  have hc := congrArg (Nat.cast (R := FGL)) hnat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc ⊢
  exact hc

/-! ## Public `Goldilocks` constructors and field operations -/

/-- **`Goldilocks::new`** accepts integers below `pGL` and rejects all others. -/
theorem new_correct (x : U64) :
    goldilocks.Goldilocks.new x = .ok (if x.val < pGL then some x else none) := by
  unfold goldilocks.Goldilocks.new
  by_cases h : x < goldilocks.P
  · have h' : x.val < pGL := by rw [← p_val]; exact h
    simp [h, h']
  · have h' : ¬ x.val < pGL := by rw [← p_val]; exact h
    simp [h, h']

/-- **`Goldilocks::from_canonical`** wraps a caller-guaranteed canonical `x < pGL` at zero cost. -/
theorem from_canonical_correct (x : U64) (hx : x.val < pGL) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.from_canonical x = .ok r ∧
      r.val < pGL ∧ r.val = x.val :=
  ⟨x, rfl, hx, rfl⟩

/-- **`Goldilocks::reduce`** reduces any `u64` modulo `pGL`. -/
theorem reduce_correct (x : U64) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.reduce x = .ok r ∧
      r.val < pGL ∧ (r.val : FGL) = (x.val : FGL) := by
  unfold goldilocks.Goldilocks.reduce
  simp only [remP, bind_ok]
  refine ⟨_, rfl, by rw [umodP_val]; exact Nat.mod_lt _ pGL_pos, by rw [umodP_val, cast_modGL]⟩

/-- **`Goldilocks::get`** returns the canonical `u64` value. -/
theorem get_correct (x : goldilocks.Goldilocks) :
    goldilocks.Goldilocks.get x = .ok x := rfl

/-- **`Goldilocks::add`** adds canonical elements in `FGL`. -/
theorem add_correct (a b : goldilocks.Goldilocks) (ha : a.val < pGL) (hb : b.val < pGL) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.add a b = .ok r ∧
      r.val < pGL ∧ (r.val : FGL) = (a.val : FGL) + (b.val : FGL) := by
  unfold goldilocks.Goldilocks.add
  obtain ⟨r, hr, hrc, hrv⟩ := add_raw_correct a b ha hb
  exact ⟨r, by simp [hr], hrc, hrv⟩

/-- **`Goldilocks::sub`** subtracts canonical elements in `FGL`. -/
theorem sub_correct (a b : goldilocks.Goldilocks) (ha : a.val < pGL) (hb : b.val < pGL) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.sub a b = .ok r ∧
      r.val < pGL ∧ (r.val : FGL) = (a.val : FGL) - (b.val : FGL) := by
  unfold goldilocks.Goldilocks.sub
  obtain ⟨r, hr, hrc, hrv⟩ := sub_raw_correct a b ha hb
  exact ⟨r, by simp [hr], hrc, hrv⟩

/-- **`Goldilocks::neg`** negates a canonical element in `FGL`. -/
theorem neg_correct (a : goldilocks.Goldilocks) (ha : a.val < pGL) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.neg a = .ok r ∧
      r.val < pGL ∧ (r.val : FGL) = -(a.val : FGL) := by
  unfold goldilocks.Goldilocks.neg
  obtain ⟨r, hr, hrc, hrv⟩ := neg_raw_correct a ha
  exact ⟨r, by simp [hr], hrc, hrv⟩

/-- **`Goldilocks::mul`** multiplies in `FGL` without overflow. -/
theorem mul_correct (a b : goldilocks.Goldilocks) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.mul a b = .ok r ∧
      r.val < pGL ∧ (r.val : FGL) = (a.val : FGL) * (b.val : FGL) := by
  unfold goldilocks.Goldilocks.mul
  obtain ⟨r, hr, hrc, hrv⟩ := mul_raw_correct a b
  exact ⟨r, by simp [hr], hrc, hrv⟩

/-- **`Goldilocks::square`** squares in `FGL` without overflow. -/
theorem square_correct (a : goldilocks.Goldilocks) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.square a = .ok r ∧
      r.val < pGL ∧ (r.val : FGL) = (a.val : FGL) ^ 2 := by
  unfold goldilocks.Goldilocks.square
  obtain ⟨r, hr, hrc, hrv⟩ := square_raw_correct a
  exact ⟨r, by simp [hr], hrc, by rw [hrv, sq]⟩

/-! ## Exponentiation `pow` and addition-chain inverse `try_inv` -/

/-- **`Goldilocks::pow`** computes `self ^ exp` in `FGL` by binary square-and-multiply. -/
theorem pow_correct (a : goldilocks.Goldilocks) (exp : U64) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.pow a exp = .ok r ∧
      r.val < pGL ∧ (r.val : FGL) = (a.val : FGL) ^ exp.val := by
  unfold goldilocks.Goldilocks.pow goldilocks.Goldilocks.pow_loop
  suffices h : ∃ r : U64,
      loop (fun (x : U64 × U64 × U64) => goldilocks.Goldilocks.pow_loop.body x.1 x.2.1 x.2.2)
        (exp, 1#u64, a) = .ok r ∧ r.val < pGL ∧ (r.val : FGL) = (a.val : FGL) ^ exp.val by
    obtain ⟨r, hr, hrc, hrv⟩ := h
    exact ⟨r, by simp [hr], hrc, hrv⟩
  let P : U64 → Prop := fun r => r.val < pGL ∧ (r.val : FGL) = (a.val : FGL) ^ exp.val
  let J : ℕ → (U64 × U64 × U64) → Prop := fun n s =>
    powSteps s.1.val = n ∧ s.2.1.val < pGL ∧
      (s.2.1.val : FGL) * (s.2.2.val : FGL) ^ s.1.val = (a.val : FGL) ^ exp.val
  refine loop_spec (fun x => goldilocks.Goldilocks.pow_loop.body x.1 x.2.1 x.2.2) J P ?_ ?_
    (powSteps exp.val) (exp, 1#u64, a) ⟨rfl, by dsimp only; decide, by simp⟩
  · rintro n ⟨e, acc, base⟩ ⟨hsteps, hacc, hinv⟩
    dsimp only at hsteps hacc hinv ⊢
    have he_pos : 0 < e.val := by
      by_contra h0
      have : e.val = 0 := by omega
      rw [this, powSteps_zero] at hsteps; omega
    have hgt : e > 0#u64 := he_pos
    have hsteps' : powSteps (e.val / 2) = n := by
      rw [powSteps_pos e.val he_pos] at hsteps; omega
    unfold goldilocks.Goldilocks.pow_loop.body
    simp only [hgt, ↓reduceIte, lift, bind_ok]
    set bit := e &&& 1#u64
    have hbit : bit.val = e.val % 2 := and_one_val e
    have hacc1 : ∃ acc1 : U64,
        (if bit != 0#u64 then goldilocks.lanes.mul_raw acc base else ok acc) = .ok acc1 ∧
        acc1.val < pGL ∧
        (acc1.val : FGL) * ((base.val : FGL) * (base.val : FGL)) ^ (e.val / 2) = (a.val : FGL) ^ exp.val := by
      by_cases hb : (bit != 0#u64) = true
      · have hmod : e.val % 2 = 1 := by
          have : bit.val ≠ 0 := fun hz => by
            have : bit = 0#u64 := UScalar.eq_of_val_eq hz
            simp [this] at hb
          omega
        obtain ⟨m, hm, hmc, hmv⟩ := mul_raw_correct acc base
        refine ⟨m, by simp [hb, hm], hmc, ?_⟩
        rw [hmv, ← sq, ← pow_mul]
        have heq : e.val = 2 * (e.val / 2) + 1 := by omega
        calc ((acc.val : FGL) * (base.val : FGL)) * (base.val : FGL) ^ (2 * (e.val / 2))
            = (acc.val : FGL) * (base.val : FGL) ^ (2 * (e.val / 2) + 1) := by rw [pow_succ]; ring
          _ = (acc.val : FGL) * (base.val : FGL) ^ e.val := by rw [← heq]
          _ = (a.val : FGL) ^ exp.val := hinv
      · have hmod : e.val % 2 = 0 := by
          have : bit.val = 0 := by simpa [bne_iff_ne] using hb
          omega
        refine ⟨acc, by simp [hb], hacc, ?_⟩
        rw [← sq, ← pow_mul]
        have heq : e.val = 2 * (e.val / 2) := by omega
        rw [← heq]; exact hinv
    obtain ⟨acc1, hacc1_eq, hacc1_c, hacc1_v⟩ := hacc1
    rw [hacc1_eq, bind_ok]
    set e1 := Std.U64.wrapping_shr e 1#u32
    have ve1 : e1.val = e.val / 2 := by rw [wshr_val e 1#u32 (by decide), val_1u32, pow_one]
    by_cases hgt1 : e1 > 0#u64
    · obtain ⟨b1, hb1, _, hb1v⟩ := square_raw_correct base
      refine ⟨(e1, acc1, b1), by simp [hgt1, hb1], ?_, hacc1_c, ?_⟩
      · dsimp only; rw [ve1]; exact hsteps'
      · dsimp only; rw [hb1v, ve1]; exact hacc1_v
    · have he1_0 : e1.val = 0 := by change ¬ 0 < e1.val at hgt1; omega
      refine ⟨(e1, acc1, base), by simp [hgt1], ?_, hacc1_c, ?_⟩
      · dsimp only; rw [ve1]; exact hsteps'
      · dsimp only; rw [he1_0, pow_zero, mul_one]
        rw [← ve1, he1_0, pow_zero, mul_one] at hacc1_v
        exact hacc1_v
  · rintro ⟨e, acc, base⟩ ⟨hsteps, hacc, hinv⟩
    dsimp only at hsteps hacc hinv ⊢
    have he0 : e.val = 0 := by
      by_contra hne
      rw [powSteps_pos e.val (by omega)] at hsteps; omega
    have hng : ¬ e > 0#u64 := by change ¬ 0 < e.val; omega
    unfold goldilocks.Goldilocks.pow_loop.body
    simp only [hng, ↓reduceIte]
    exact ⟨acc, rfl, hacc, by rw [he0, pow_zero, mul_one] at hinv; exact hinv⟩

/-- `pow2_raw x k` squares `x` `k` times using the 2-wide unrolled loop of lazy squarings,
returning a `u64` congruent to `x^(2^k)` in `FGL` (not necessarily below `pGL`). -/
theorem pow2_raw_correct (x : U64) (k : Usize) :
    ∃ r : U64, goldilocks.pow2_raw x k = .ok r ∧
      (r.val : FGL) = (x.val : FGL) ^ (2 ^ k.val) := by
  unfold goldilocks.pow2_raw goldilocks.pow2_raw_loop
  let I : ℕ → (U64 × Usize) → Prop := fun n s =>
    s.2.val / 2 = n ∧ s.2.val ≤ k.val ∧
      (s.1.val : FGL) = (x.val : FGL) ^ (2 ^ (k.val - s.2.val))
  let P : (U64 × Usize) → Prop := fun s =>
    s.2.val < 2 ∧ s.2.val ≤ k.val ∧
      (s.1.val : FGL) = (x.val : FGL) ^ (2 ^ (k.val - s.2.val))
  obtain ⟨⟨x1, k1⟩, hloop, hk1_lt, hk1_le, hx1_val⟩ :=
    loop_spec (fun (x1, k1) => goldilocks.pow2_raw_loop.body x1 k1) I P
      (by
        rintro n ⟨u, j⟩ ⟨hj, hle, hval⟩
        dsimp only at hj hle hval ⊢
        have hge : j ≥ 2#usize := by change 2 ≤ j.val; omega
        unfold goldilocks.pow2_raw_loop.body
        obtain ⟨u1, hu1, vu1⟩ := square_lazy_correct u
        obtain ⟨u2, hu2, vu2⟩ := square_lazy_correct u1
        simp only [hge, ↓reduceIte, hu1, hu2, lift, bind_ok]
        have hsub : (core.num.Usize.wrapping_sub j 2#usize).val = j.val - 2 :=
          sub_usize_val (by change 2 ≤ j.val; omega)
        refine ⟨_, rfl, by dsimp only; rw [hsub]; omega, by dsimp only; rw [hsub]; omega, ?_⟩
        dsimp only
        rw [vu2, vu1, hval, hsub]
        have heq : k.val - (j.val - 2) = (k.val - j.val) + 2 := by omega
        rw [heq, pow_add, pow_mul]; ring)
      (by
        rintro ⟨u, j⟩ ⟨hj, hle, hval⟩
        dsimp only at hj hle hval ⊢
        have hlt : ¬ j ≥ 2#usize := by change ¬ 2 ≤ j.val; omega
        unfold goldilocks.pow2_raw_loop.body
        simp only [hlt, ↓reduceIte]
        exact ⟨(u, j), rfl, by dsimp only; omega, hle, hval⟩)
      (k.val / 2) (x, k) ⟨rfl, le_refl _, by simp⟩
  dsimp only at hk1_lt hk1_le hx1_val
  rw [hloop, bind_ok]
  by_cases hne : (k1 != 0#usize) = true
  · have hk1_1 : k1.val = 1 := by
      have : k1.val ≠ 0 := fun hz => by
        have : k1 = 0#usize := UScalar.eq_of_val_eq hz
        simp [this] at hne
      omega
    obtain ⟨r, hr, hrv⟩ := square_lazy_correct x1
    refine ⟨r, by simp only [uncurry_pair, hne, ↓reduceIte, hr], ?_⟩
    rw [hrv, hx1_val, hk1_1, ← sq, ← pow_mul, ← pow_succ]
    have heq : k.val - 1 + 1 = k.val := by omega
    rw [heq]
  · have hk1_0 : k1.val = 0 := by simpa [bne_iff_ne] using hne
    refine ⟨x1, by simp only [uncurry_pair, hne, Bool.false_eq_true, ↓reduceIte], ?_⟩
    rw [hx1_val, hk1_0, Nat.sub_zero]

/-- **`Goldilocks::try_inv`** returns `None` for zero and the canonical multiplicative inverse
in `FGL` for every nonzero canonical element. -/
theorem try_inv_correct (a : goldilocks.Goldilocks) (ha : a.val < pGL) :
    (a.val = 0 → goldilocks.Goldilocks.try_inv a = .ok none) ∧
    (a.val ≠ 0 → ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.try_inv a = .ok (some r) ∧
      r.val < pGL ∧ (a.val : FGL) * (r.val : FGL) = 1 ∧ (r.val : FGL) = (a.val : FGL)⁻¹) := by
  constructor
  · intro h0
    have heq : a = 0#u64 := UScalar.eq_of_val_eq h0
    unfold goldilocks.Goldilocks.try_inv
    simp [heq]
  · intro hne
    have hne' : a ≠ 0#u64 := fun h => hne (congrArg UScalar.val h)
    unfold goldilocks.Goldilocks.try_inv
    simp only [hne', ↓reduceIte]
    obtain ⟨s0, hs0, vs0⟩ := square_lazy_correct a
    obtain ⟨a2, ha2, va2⟩ := mul_lazy_correct s0 a
    obtain ⟨s1, hs1, vs1⟩ := square_lazy_correct a2
    obtain ⟨a3, ha3, va3⟩ := mul_lazy_correct s1 a
    obtain ⟨p3, hp3, vp3⟩ := pow2_raw_correct a3 3#usize
    obtain ⟨a6, ha6, va6⟩ := mul_lazy_correct p3 a3
    obtain ⟨p6, hp6, vp6⟩ := pow2_raw_correct a6 6#usize
    obtain ⟨a12, ha12, va12⟩ := mul_lazy_correct p6 a6
    obtain ⟨p12, hp12, vp12⟩ := pow2_raw_correct a12 12#usize
    obtain ⟨a24, ha24, va24⟩ := mul_lazy_correct p12 a12
    obtain ⟨p24, hp24, vp24⟩ := pow2_raw_correct a24 6#usize
    obtain ⟨a30, ha30, va30⟩ := mul_lazy_correct p24 a6
    obtain ⟨s30, hs30, vs30⟩ := square_lazy_correct a30
    obtain ⟨a31, ha31, va31⟩ := mul_lazy_correct s30 a
    obtain ⟨p32, hp32, vp32⟩ := pow2_raw_correct a31 32#usize
    obtain ⟨b, hb, vb⟩ := mul_lazy_correct p32 a31
    obtain ⟨sb, hsb, vsb⟩ := square_lazy_correct b
    obtain ⟨r, hr, hrc, vr⟩ := mul_raw_correct sb a
    simp only [hs0, ha2, hs1, ha3, hp3, ha6, hp6, ha12, hp12, ha24, hp24, ha30, hs30, ha31,
      hp32, hb, hsb, hr, bind_ok]
    have hx0 : (a.val : FGL) ≠ 0 := fun hz => hne (val_zeroGL ha hz)
    have hpow : (r.val : FGL) = (a.val : FGL) ^ (pGL - 2) := by
      set x : FGL := (a.val : FGL)
      have ea2 : (a2.val : FGL) = x ^ 3 := by rw [va2, vs0]; ring
      have ea3 : (a3.val : FGL) = x ^ 7 := by rw [va3, vs1, ea2]; ring
      have ea6 : (a6.val : FGL) = x ^ 63 := by
        rw [va6, vp3, ea3]; change (x ^ 7) ^ (2 ^ 3) * x ^ 7 = _; rw [← pow_mul, ← pow_add]; congr 1
      have ea12 : (a12.val : FGL) = x ^ 4095 := by
        rw [va12, vp6, ea6]; change (x ^ 63) ^ (2 ^ 6) * x ^ 63 = _; rw [← pow_mul, ← pow_add]; congr 1
      have ea24 : (a24.val : FGL) = x ^ 16777215 := by
        rw [va24, vp12, ea12]; change (x ^ 4095) ^ (2 ^ 12) * x ^ 4095 = _; rw [← pow_mul, ← pow_add]; congr 1
      have ea30 : (a30.val : FGL) = x ^ 1073741823 := by
        rw [va30, vp24, ea24, ea6]
        change (x ^ 16777215) ^ (2 ^ 6) * x ^ 63 = _
        rw [← pow_mul, ← pow_add]; congr 1
      have ea31 : (a31.val : FGL) = x ^ 2147483647 := by
        rw [va31, vs30, ea30, ← sq, ← pow_mul, ← pow_succ]
      have eb : (b.val : FGL) = x ^ 9223372034707292159 := by
        rw [vb, vp32, ea31]
        change (x ^ 2147483647) ^ (2 ^ 32) * x ^ 2147483647 = _
        rw [← pow_mul, ← pow_add]; congr 1
      rw [vr, vsb, eb, ← sq, ← pow_mul, ← pow_succ]
      congr 1
    have hmul1 : (a.val : FGL) * (r.val : FGL) = 1 := by
      rw [hpow, ← pow_succ', show pGL - 2 + 1 = pGL - 1 by decide]
      exact ZMod.pow_card_sub_one_eq_one hx0
    refine ⟨r, rfl, hrc, hmul1, ?_⟩
    exact mul_left_cancel₀ hx0 (hmul1.trans (mul_inv_cancel₀ hx0).symm)

/-! ## Variable-time inverse (`inv_vartime_raw`, `try_inv_vartime`) -/

/-- Loop rule by a decreasing measure: if every step either finishes with a result satisfying
`Q` or continues to a state that keeps `Inv` and has a smaller `μ`, the loop finishes with a
result satisfying `Q`. -/
theorem loop_measure_spec {α β : Type} (body : α → Result (ControlFlow α β))
    (Inv : α → Prop) (μ : α → ℕ) (Q : β → Prop)
    (step : ∀ x, Inv x → (∃ y, body x = .ok (.done y) ∧ Q y) ∨
      (∃ x', body x = .ok (.cont x') ∧ Inv x' ∧ μ x' < μ x)) :
    ∀ x, Inv x → ∃ y, loop body x = .ok y ∧ Q y := by
  intro x
  induction hm : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx
    rcases step x hx with ⟨y, hb, hq⟩ | ⟨x', hb, hx', hlt⟩
    · exact ⟨y, by rw [loop.eq_1, hb, bind_ok], hq⟩
    · obtain ⟨y, hl, hq⟩ := ih (μ x') (hm ▸ hlt) x' rfl hx'
      exact ⟨y, by rw [loop.eq_1, hb, bind_ok]; exact hl, hq⟩

/-- The quotient by a nonzero divisor, as a pure function. -/
def udivGL (x y : U64) : U64 := ⟨BitVec.udiv x.bv y.bv⟩

theorem udivGL_val (x y : U64) : (udivGL x y).val = x.val / y.val := by
  change (x.bv / y.bv).toNat = x.bv.toNat / y.bv.toNat
  exact BitVec.toNat_udiv

theorem div_eqGL (x y : U64) (h : y.val ≠ 0) : (x / y : Result U64) = Result.ok (udivGL x y) := by
  have hb : ¬ y.bv = 0#64 := by
    intro hb; apply h; change y.bv.toNat = 0; rw [hb]; rfl
  change UScalar.div x y = _
  unfold UScalar.div
  simp [hb, udivGL]

/-- Invariant of one extended-Euclid step that reduces `A` by `B`: both remainders are positive
and coprime, the cofactors satisfy `TA * B + TB * A = pGL`, and `x * TB = e * B`,
`x * TA = -e * A` in `FGL`. -/
def EuclidInv (x e : FGL) (A B TA TB : U64) : Prop :=
  0 < A.val ∧ 0 < B.val ∧ Nat.gcd A.val B.val = 1 ∧ TA.val * B.val + TB.val * A.val = pGL ∧
    x * (TB.val : FGL) = e * (B.val : FGL) ∧ x * (TA.val : FGL) = -e * (A.val : FGL)

theorem euclid_swap1 {x : FGL} {A B TA TB : U64} (h : EuclidInv x 1 A B TA TB) :
    EuclidInv x (-1) B A TB TA := by
  obtain ⟨hA, hB, hg, hid, hcb, hca⟩ := h
  refine ⟨hB, hA, by rw [Nat.gcd_comm]; exact hg, by omega, hca, ?_⟩
  rw [hcb, neg_neg]

theorem euclid_swap2 {x : FGL} {A B TA TB : U64} (h : EuclidInv x (-1) A B TA TB) :
    EuclidInv x 1 B A TB TA := by
  obtain ⟨hA, hB, hg, hid, hcb, hca⟩ := h
  refine ⟨hB, hA, by rw [Nat.gcd_comm]; exact hg, by omega, by rw [hca, neg_neg], hcb⟩

/-- A nonzero remainder means `B` does not divide `A`, so `(A - 1) / B = A / B`. -/
theorem euclid_nat_div {A B : ℕ} (hB : 0 < B) (hr : A % B ≠ 0) : (A - 1) / B = A / B := by
  have h := Nat.div_add_mod A B
  have hlt := Nat.mod_lt A hB
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega

/-- The new cofactor `TA + Q * TB` keeps the identity and is bounded by `pGL`. -/
theorem euclid_nat_bounds {TA TB A B Q R : ℕ} (hB : 0 < B) (hA : A = B * Q + R)
    (hid : TA * B + TB * A = pGL) :
    (TA + Q * TB) * B + TB * R = pGL ∧ TA + Q * TB ≤ pGL := by
  have h1 : (TA + Q * TB) * B + TB * R = TA * B + TB * (B * Q + R) := by ring
  have h2 : (TA + Q * TB) * B + TB * R = pGL := by rw [h1, ← hA, hid]
  have h3 : TA + Q * TB ≤ (TA + Q * TB) * B := Nat.le_mul_of_pos_right _ hB
  refine ⟨h2, ?_⟩
  have h4 : (TA + Q * TB) * B ≤ pGL := by rw [← h2]; exact Nat.le_add_right _ _
  exact le_trans h3 h4

theorem euclid_cong (x e : FGL) {A B TA TB Q R : ℕ} (hA : A = B * Q + R)
    (hcb : x * (TB : FGL) = e * (B : FGL)) (hca : x * (TA : FGL) = -e * (A : FGL)) :
    x * ((TA + Q * TB : ℕ) : FGL) = -e * (R : FGL) := by
  have hAc : (A : FGL) = (B : FGL) * (Q : FGL) + (R : FGL) := by rw [hA]; push_cast; ring
  push_cast
  linear_combination hca + (Q : FGL) * hcb - e * hAc

/-- One extended-Euclid step `r = A % B; if r == 0 {..}; q = (A - 1) / B; TA += q * TB`. On a
zero remainder `B = 1`, so `x * TB = e`; otherwise the invariant holds for `(r, B)` and
`r < B`. -/
theorem euclid_step (x e : FGL) (A B TA TB : U64) (h : EuclidInv x e A B TA TB) :
    ∃ r : U64, (A % B : Result U64) = .ok r ∧
      (r.val = 0 → x * (TB.val : FGL) = e ∧ TB.val ≤ pGL) ∧
      (r.val ≠ 0 → ∃ q : U64, (core.num.U64.wrapping_sub A 1#u64 / B : Result U64) = .ok q ∧
        EuclidInv x e r B (core.num.U64.wrapping_add TA (core.num.U64.wrapping_mul q TB)) TB ∧
        r.val < B.val) := by
  obtain ⟨hA, hB, hg, hid, hcb, hca⟩ := h
  have hrv := umod_val A B
  refine ⟨umod A B, rem_eq A B (by omega), ?_, ?_⟩
  · intro hz
    rw [hrv] at hz
    have hdvd : B.val ∣ A.val := Nat.dvd_of_mod_eq_zero hz
    have hB1 : B.val = 1 := by rw [← hg]; exact (Nat.gcd_eq_right hdvd).symm
    refine ⟨by rw [hcb, hB1, Nat.cast_one, mul_one], ?_⟩
    have : TB.val ≤ TB.val * A.val := Nat.le_mul_of_pos_right _ hA
    omega
  · intro hnz
    have hnz' : A.val % B.val ≠ 0 := by rwa [hrv] at hnz
    have hAu := u64v A
    have hsub : (core.num.U64.wrapping_sub A 1#u64).val = A.val - 1 := by
      rw [wsub]
      change (A.val + (2 ^ 64 - 1)) % 2 ^ 64 = A.val - 1
      rw [show A.val + (2 ^ 64 - 1) = (A.val - 1) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨udivGL (core.num.U64.wrapping_sub A 1#u64) B, div_eqGL _ _ (by omega), ?_⟩
    have hq : (udivGL (core.num.U64.wrapping_sub A 1#u64) B).val = A.val / B.val := by
      rw [udivGL_val, hsub, euclid_nat_div hB hnz']
    generalize udivGL (core.num.U64.wrapping_sub A 1#u64) B = q at hq
    have hAeq : A.val = B.val * (A.val / B.val) + A.val % B.val := (Nat.div_add_mod A.val B.val).symm
    obtain ⟨hid', hle⟩ := euclid_nat_bounds hB hAeq hid
    have hp64 : pGL < 2 ^ 64 := by decide
    have hmulv : (core.num.U64.wrapping_mul q TB).val = A.val / B.val * TB.val := by
      rw [wmul, hq, Nat.mod_eq_of_lt (by omega)]
    have haddv : (core.num.U64.wrapping_add TA (core.num.U64.wrapping_mul q TB)).val =
        TA.val + A.val / B.val * TB.val := by
      rw [wadd, hmulv, Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨by rw [hrv]; omega, hB, ?_, ?_, hcb, ?_⟩, ?_⟩
    · rw [hrv, ← Nat.gcd_rec B.val A.val, Nat.gcd_comm, hg]
    · rw [haddv, hrv]; exact hid'
    · rw [haddv, hrv]; exact euclid_cong x e hAeq hcb hca
    · rw [hrv]; exact Nat.mod_lt _ hB

theorem euclid_exitA {x : FGL} {t : ℕ} (hle : t ≤ pGL) (hx : x * (t : FGL) = 1) : t < pGL := by
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · rw [h, pGL_cast_zero, mul_zero] at hx; exact absurd hx zero_ne_one

theorem euclid_exitB {x : FGL} (t : U64) (hle : t.val ≤ pGL) (hx : x * (t.val : FGL) = -1) :
    (core.num.U64.wrapping_sub goldilocks.P t).val < pGL ∧
      x * ((core.num.U64.wrapping_sub goldilocks.P t).val : FGL) = 1 := by
  have ht0 : t.val ≠ 0 := by
    intro h; rw [h, Nat.cast_zero, mul_zero] at hx; exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have hp64 : pGL < 2 ^ 64 := by decide
  have hv : (core.num.U64.wrapping_sub goldilocks.P t).val = pGL - t.val := by
    rw [wsub, p_val]
    rw [show pGL + (2 ^ 64 - t.val) = (pGL - t.val) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hv]; omega, ?_⟩
  rw [hv, Nat.cast_sub hle, pGL_cast_zero]
  linear_combination -hx

theorem U64_ne_zero_of_val {r : U64} (h : r.val ≠ 0) : ¬ r = 0#u64 :=
  fun h' => h (by rw [h']; rfl)

/-- One iteration of the `inv_vartime_raw` loop (six Euclid steps) either returns the canonical
inverse of `x` or continues with the invariant and a smaller first remainder. -/
theorem inv_vartime_body_spec (x : FGL) (r0 r1 t0 t1 : U64) (h : EuclidInv x 1 r0 r1 t0 t1)
    (hlt : r1.val < r0.val) :
    (∃ y : U64, goldilocks.inv_vartime_raw_loop.body r0 r1 t0 t1 = .ok (.done y) ∧
        (y.val < pGL ∧ x * (y.val : FGL) = 1)) ∨
    (∃ s : U64 × U64 × U64 × U64, goldilocks.inv_vartime_raw_loop.body r0 r1 t0 t1 = .ok (.cont s) ∧
        (EuclidInv x 1 s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ s.2.1.val < s.1.val) ∧ s.1.val < r0.val) := by
  unfold goldilocks.inv_vartime_raw_loop.body
  -- step 1 (reduce `r0` by `r1`)
  obtain ⟨ra, hra, za, na⟩ := euclid_step x 1 r0 r1 t0 t1 h
  simp only [hra, bind_ok]
  by_cases ha0 : ra.val = 0
  · obtain ⟨hx, hle⟩ := za ha0
    left; simp only [show ra = 0#u64 from UScalar.eq_of_val_eq ha0, ↓reduceIte]
    exact ⟨t1, rfl, euclid_exitA hle hx, hx⟩
  obtain ⟨qa, hqa, ia, lta⟩ := na ha0
  simp only [U64_ne_zero_of_val ha0, ↓reduceIte, lift, bind_ok, hqa]
  -- step 2 (reduce `r1` by `ra`)
  obtain ⟨rb, hrb, zb, nb⟩ := euclid_step x (-1) r1 ra t1 _ (euclid_swap1 ia)
  simp only [hrb, bind_ok]
  by_cases hb0 : rb.val = 0
  · obtain ⟨hx, hle⟩ := zb hb0
    left; simp only [show rb = 0#u64 from UScalar.eq_of_val_eq hb0, ↓reduceIte]
    exact ⟨_, rfl, euclid_exitB _ hle hx⟩
  obtain ⟨qb, hqb, ib, ltb⟩ := nb hb0
  simp only [U64_ne_zero_of_val hb0, ↓reduceIte, bind_ok, hqb]
  -- step 3
  obtain ⟨rc, hrc, zc, nc⟩ := euclid_step x 1 ra rb _ _ (euclid_swap2 ib)
  simp only [hrc, bind_ok]
  by_cases hc0 : rc.val = 0
  · obtain ⟨hx, hle⟩ := zc hc0
    left; simp only [show rc = 0#u64 from UScalar.eq_of_val_eq hc0, ↓reduceIte]
    exact ⟨_, rfl, euclid_exitA hle hx, hx⟩
  obtain ⟨qc, hqc, ic, ltc⟩ := nc hc0
  simp only [U64_ne_zero_of_val hc0, ↓reduceIte, bind_ok, hqc]
  -- step 4
  obtain ⟨rd, hrd, zd, nd⟩ := euclid_step x (-1) rb rc _ _ (euclid_swap1 ic)
  simp only [hrd, bind_ok]
  by_cases hd0 : rd.val = 0
  · obtain ⟨hx, hle⟩ := zd hd0
    left; simp only [show rd = 0#u64 from UScalar.eq_of_val_eq hd0, ↓reduceIte]
    exact ⟨_, rfl, euclid_exitB _ hle hx⟩
  obtain ⟨qd, hqd, jd, ltd⟩ := nd hd0
  simp only [U64_ne_zero_of_val hd0, ↓reduceIte, bind_ok, hqd]
  -- step 5
  obtain ⟨re, hre, ze, nE⟩ := euclid_step x 1 rc rd _ _ (euclid_swap2 jd)
  simp only [hre, bind_ok]
  by_cases he0 : re.val = 0
  · obtain ⟨hx, hle⟩ := ze he0
    left; simp only [show re = 0#u64 from UScalar.eq_of_val_eq he0, ↓reduceIte]
    exact ⟨_, rfl, euclid_exitA hle hx, hx⟩
  obtain ⟨qe, hqe, ie, lte⟩ := nE he0
  simp only [U64_ne_zero_of_val he0, ↓reduceIte, bind_ok, hqe]
  -- step 6
  obtain ⟨rf, hrf, zf, nf⟩ := euclid_step x (-1) rd re _ _ (euclid_swap1 ie)
  simp only [hrf, bind_ok]
  by_cases hf0 : rf.val = 0
  · obtain ⟨hx, hle⟩ := zf hf0
    left; simp only [show rf = 0#u64 from UScalar.eq_of_val_eq hf0, ↓reduceIte]
    exact ⟨_, rfl, euclid_exitB _ hle hx⟩
  obtain ⟨qf, hqf, jf, ltf⟩ := nf hf0
  simp only [U64_ne_zero_of_val hf0, ↓reduceIte, bind_ok, hqf]
  right
  exact ⟨_, rfl, ⟨euclid_swap2 jf, ltf⟩, by dsimp only; omega⟩

/-- **`inv_vartime_raw`** (binary-free extended Euclid, six steps per loop iteration) returns the
canonical multiplicative inverse of every nonzero canonical element. -/
theorem inv_vartime_raw_correct (a : U64) (h0 : a.val ≠ 0) (ha : a.val < pGL) :
    ∃ r : U64, goldilocks.inv_vartime_raw a = .ok r ∧ r.val < pGL ∧
      (a.val : FGL) * (r.val : FGL) = 1 := by
  have hinit : EuclidInv (a.val : FGL) 1 goldilocks.P a 0#u64 1#u64 ∧ a.val < goldilocks.P.val := by
    rw [p_val]
    refine ⟨⟨by rw [p_val]; exact pGL_pos, by omega, ?_, ?_, ?_, ?_⟩, ha⟩
    · rw [p_val]
      exact (Nat.Prime.coprime_iff_not_dvd pGL_prime).2
        (fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega))
    · rw [p_val]; change 0 * a.val + 1 * pGL = pGL; omega
    · change (a.val : FGL) * ((1 : ℕ) : FGL) = 1 * (a.val : FGL); push_cast; ring
    · rw [p_val, pGL_cast_zero]; change (a.val : FGL) * ((0 : ℕ) : FGL) = -1 * 0; push_cast; ring
  unfold goldilocks.inv_vartime_raw goldilocks.inv_vartime_raw_loop
  exact loop_measure_spec
    (fun s : U64 × U64 × U64 × U64 => goldilocks.inv_vartime_raw_loop.body s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => EuclidInv (a.val : FGL) 1 s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ s.2.1.val < s.1.val)
    (fun s => s.1.val) (fun y : U64 => y.val < pGL ∧ (a.val : FGL) * (y.val : FGL) = 1)
    (fun s hs => inv_vartime_body_spec _ _ _ _ _ hs.1 hs.2) (goldilocks.P, a, 0#u64, 1#u64) hinit

/-- **`Goldilocks::try_inv_vartime`** returns `None` for zero and the canonical multiplicative
inverse in `FGL` for every nonzero canonical element. -/
theorem try_inv_vartime_correct (a : goldilocks.Goldilocks) (ha : a.val < pGL) :
    (a.val = 0 → goldilocks.Goldilocks.try_inv_vartime a = .ok none) ∧
    (a.val ≠ 0 → ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.try_inv_vartime a = .ok (some r) ∧
      r.val < pGL ∧ (a.val : FGL) * (r.val : FGL) = 1 ∧ (r.val : FGL) = (a.val : FGL)⁻¹) := by
  constructor
  · intro h0
    have heq : a = 0#u64 := UScalar.eq_of_val_eq h0
    unfold goldilocks.Goldilocks.try_inv_vartime
    simp [heq]
  · intro hne
    have hne' : a ≠ 0#u64 := fun h => hne (congrArg UScalar.val h)
    obtain ⟨r, hr, hrc, hmul1⟩ := inv_vartime_raw_correct a hne ha
    unfold goldilocks.Goldilocks.try_inv_vartime
    simp only [hne', ↓reduceIte, hr, bind_ok]
    have hx0 : (a.val : FGL) ≠ 0 := fun hz => hne (val_zeroGL ha hz)
    refine ⟨r, rfl, hrc, hmul1, ?_⟩
    exact mul_left_cancel₀ hx0 (hmul1.trans (mul_inv_cancel₀ hx0).symm)


/-! ## Borrow-counting inner product (`dot_chunk`, `dot_product`) and one-pass `sum` -/

/-- Invariant of a borrow-counting column: `k` is twice the number of borrows and the column
sum is `S = (k / 2) * 2^64 - n`. -/
def BorrowCol (n k : U64) (S : ℕ) : Prop := k.val % 2 = 0 ∧ n.val + S = k.val / 2 * 2 ^ 64

/-- One borrow-counting step `if n < p { k += 2 }; n -= p` adds `p` to the column sum. -/
theorem borrow_step (n k p : U64) (S : ℕ) (hk : k.val + 2 < 2 ^ 64) (h : BorrowCol n k S) :
    BorrowCol (core.num.U64.wrapping_sub n p)
        (if n < p then core.num.U64.wrapping_add k 2#u64 else k) (S + p.val) ∧
      (if n < p then core.num.U64.wrapping_add k 2#u64 else k).val ≤ k.val + 2 := by
  obtain ⟨hk2, hS⟩ := h
  have hp := u64v p
  have hn := u64v n
  have v2 : (2#u64).val = 2 := rfl
  by_cases hlt : n < p
  · have hlt' : n.val < p.val := hlt
    simp only [hlt, ↓reduceIte]
    have hka : (core.num.U64.wrapping_add k 2#u64).val = k.val + 2 := by
      rw [wadd, v2, Nat.mod_eq_of_lt hk]
    have hsub : (core.num.U64.wrapping_sub n p).val = n.val + 2 ^ 64 - p.val := by
      rw [wsub, Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hka]; omega
    · rw [hka, hsub]; omega
    · rw [hka]
  · have hge : p.val ≤ n.val := by
      have : ¬ n.val < p.val := hlt
      omega
    simp only [hlt, ↓reduceIte]
    have hsub : (core.num.U64.wrapping_sub n p).val = n.val - p.val := by
      rw [wsub, show n.val + (2 ^ 64 - p.val) = (n.val - p.val) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨hk2, ?_⟩, by omega⟩
    rw [hsub]; omega

/-- `finish_borrow` turns three borrow-counting columns with sums `S0`, `S1`, `S2` (weights `1`,
`2^32`, `2^64`) into the canonical residue of `S0 + S1 * 2^32 + S2 * 2^64`. -/
theorem finish_borrow_correct (n0 k0 n1 k1 n2 k2 : U64) (S0 S1 S2 : ℕ)
    (h0 : BorrowCol n0 k0 S0) (h1 : BorrowCol n1 k1 S1) (h2 : BorrowCol n2 k2 S2)
    (hk0 : k0.val ≤ 2 ^ 21) (hk1 : k1.val ≤ 2 ^ 22) (hk2 : k2.val ≤ 2 ^ 21) :
    ∃ r : U64, goldilocks.finish_borrow n0 k0 n1 k1 n2 k2 = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (S0 : FGL) + (S1 : FGL) * (2 ^ 32 : FGL) + (S2 : FGL) * (2 ^ 64 : FGL) := by
  obtain ⟨_, hS0⟩ := h0
  obtain ⟨_, hS1⟩ := h1
  obtain ⟨_, hS2⟩ := h2
  have hn1 := u64v n1
  have vlo : (Std.U64.wrapping_shl n1 32#u32).val = (n1.val * 2 ^ 32) % 2 ^ 64 := wshl32_val n1
  have vhi : (Std.U64.wrapping_shr n1 32#u32).val = n1.val / 2 ^ 32 := wshr32_val n1
  obtain ⟨mid, hmid, hmc, hmv⟩ := reduce_lo_hi_correct (Std.U64.wrapping_shl n1 32#u32)
    (Std.U64.wrapping_shr n1 32#u32) (by rw [vhi]; omega)
  obtain ⟨w, hw, hwc, hwv⟩ := reduce_wide_correct n0 n2
  obtain ⟨neg, hneg, hnegc, hnegv⟩ := add_raw_correct w mid hwc hmc
  have vc : ∀ x : U64, (Std.U64.wrapping_shr x 1#u32).val = x.val / 2 := fun x => by
    rw [wshr_val x 1#u32 (by decide), val_1u32, pow_one]
  have vpos : (core.num.U64.wrapping_mul (Std.U64.wrapping_shr k0 1#u32) goldilocks.lanes.EPS).val =
      k0.val / 2 * epsGL := by
    rw [wmul, vc, eps_val]
    exact Nat.mod_eq_of_lt (by simp only [epsGL]; omega)
  have vi6 : (Std.U64.wrapping_shl (Std.U64.wrapping_shr k2 1#u32) 32#u32).val = k2.val / 2 * 2 ^ 32 := by
    rw [wshl32_val, vc]; exact Nat.mod_eq_of_lt (by omega)
  have vi7 : (core.num.U64.wrapping_add (Std.U64.wrapping_shr k1 1#u32)
      (Std.U64.wrapping_shl (Std.U64.wrapping_shr k2 1#u32) 32#u32)).val =
      k1.val / 2 + k2.val / 2 * 2 ^ 32 := by
    rw [wadd, vc, vi6]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨corr, hcorr, hcc, hcv⟩ := sub_raw_correct
    (core.num.U64.wrapping_mul (Std.U64.wrapping_shr k0 1#u32) goldilocks.lanes.EPS)
    (core.num.U64.wrapping_add (Std.U64.wrapping_shr k1 1#u32)
      (Std.U64.wrapping_shl (Std.U64.wrapping_shr k2 1#u32) 32#u32))
    (by rw [vpos]; simp only [pGL, epsGL]; omega) (by rw [vi7]; simp only [pGL]; omega)
  obtain ⟨r, hr, hrc, hrv⟩ := sub_raw_correct corr neg hcc hnegc
  refine ⟨r, ?_, hrc, ?_⟩
  · unfold goldilocks.finish_borrow
    simp only [lift, bind_ok, hmid, hw, hneg, hcorr, hr]
  · rw [hrv, hcv, hnegv, hwv, hmv, vpos, vi7, vlo, vhi]
    have e1 : (n1.val * 2 ^ 32) % 2 ^ 64 + n1.val / 2 ^ 32 * 2 ^ 64 = n1.val * 2 ^ 32 := by omega
    have c0 := congrArg (Nat.cast (R := FGL)) hS0
    have c1 := congrArg (Nat.cast (R := FGL)) hS1
    have c2 := congrArg (Nat.cast (R := FGL)) hS2
    have ce := congrArg (Nat.cast (R := FGL)) e1
    have t64 := two64_zmod
    have t96 := two96_zmod
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at c0 c1 c2 ce ⊢
    linear_combination -c0 - (2 : FGL) ^ 32 * c1 - (2 : FGL) ^ 64 * c2 - ce +
      ((n2.val : FGL) + ((n1.val / 2 ^ 32 : ℕ) : FGL) - ((k0.val / 2 : ℕ) : FGL)) * t64 -
      (((k1.val / 2 : ℕ) : FGL) + ((k2.val / 2 : ℕ) : FGL) * (2 : FGL) ^ 32) * t96

/-- Generic borrow-counting pass over two slices: a loop unrolled by four followed by a tail
loop, each step adding `f a[i] * g b[i]` (both factors below `2^32`) to the column `(n, k)`. -/
theorem borrow_pass_spec
    {α β : Type} [Inhabited α] [Inhabited β]
    (f : α → ℕ) (g : β → ℕ)
    (hf : ∀ x, f x < 2 ^ 32) (hg : ∀ y, g y < 2 ^ 32)
    (body4 : U64 → U64 → Slice α → Slice β → Result (ControlFlow (U64 × U64 × Slice α × Slice β) (U64 × U64 × Slice α × Slice β)))
    (body1 : U64 → U64 → Slice α → Slice β → Result (ControlFlow (U64 × U64 × Slice α × Slice β) (U64 × U64)))
    (step4 : ∀ (n k : U64) (pa : Slice α) (pb : Slice β) (S : ℕ),
      4 ≤ pa.val.length → 4 ≤ pb.val.length → k.val + 8 < 2 ^ 64 → BorrowCol n k S →
      ∃ n' k' : U64, body4 n k pa pb = .ok (.cont (n', k', pa.drop 4#usize, pb.drop 4#usize)) ∧
        BorrowCol n' k' (S + f (pa.val.getD 0 default) * g (pb.val.getD 0 default) +
                             f (pa.val.getD 1 default) * g (pb.val.getD 1 default) +
                             f (pa.val.getD 2 default) * g (pb.val.getD 2 default) +
                             f (pa.val.getD 3 default) * g (pb.val.getD 3 default)) ∧
        k'.val ≤ k.val + 8)
    (done4 : ∀ (n k : U64) (pa : Slice α) (pb : Slice β),
      min pa.val.length pb.val.length < 4 → body4 n k pa pb = .ok (.done (n, k, pa, pb)))
    (step1 : ∀ (n k : U64) (pa : Slice α) (pb : Slice β) (S : ℕ),
      0 < pa.val.length → 0 < pb.val.length → k.val + 2 < 2 ^ 64 → BorrowCol n k S →
      ∃ n' k' : U64, body1 n k pa pb = .ok (.cont (n', k', pa.drop 1#usize, pb.drop 1#usize)) ∧
        BorrowCol n' k' (S + f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) ∧
        k'.val ≤ k.val + 2)
    (done1 : ∀ (n k : U64) (pa : Slice α) (pb : Slice β),
      min pa.val.length pb.val.length = 0 → body1 n k pa pb = .ok (.done (n, k)))
    (a : Slice α) (b : Slice β) (n0 k0 : U64) (S0 : ℕ)
    (hlen : a.val.length = b.val.length)
    (hbound : k0.val + 2 * a.val.length < 2 ^ 64)
    (h0 : BorrowCol n0 k0 S0) :
    ∃ (nm km : U64) (pa : Slice α) (pb : Slice β) (n1 k1 : U64),
      loop (fun (n, k, pa, pb) => body4 n k pa pb) (n0, k0, a, b) = .ok (nm, km, pa, pb) ∧
      loop (fun (n, k, pa, pb) => body1 n k pa pb) (nm, km, pa, pb) = .ok (n1, k1) ∧
      BorrowCol n1 k1 (S0 + ∑ i ∈ Finset.range a.val.length,
        f (a.val.getD i default) * g (b.val.getD i default)) ∧
      k1.val ≤ k0.val + 2 * a.val.length := by
  let term : ℕ → ℕ := fun i => f (a.val.getD i default) * g (b.val.getD i default)
  have hgd_drop : ∀ {γ : Type} [Inhabited γ] (l : List γ) (d j : ℕ),
      (l.drop d).getD j default = l.getD (d + j) default := by
    intro γ _ l d j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  -- Phase 1: loop unrolled by four
  let I4 : ℕ → (U64 × U64 × Slice α × Slice β) → Prop := fun j s =>
    let d := a.val.length - s.2.2.1.val.length
    s.2.2.1.val.length / 4 = j ∧ s.2.2.1.val.length = s.2.2.2.val.length ∧
    s.2.2.1.val = a.val.drop d ∧ s.2.2.2.val = b.val.drop d ∧ d ≤ a.val.length ∧
    BorrowCol s.1 s.2.1 (S0 + ∑ i ∈ Finset.range d, term i) ∧ s.2.1.val ≤ k0.val + 2 * d
  let P4 : (U64 × U64 × Slice α × Slice β) → Prop := fun s =>
    let d := a.val.length - s.2.2.1.val.length
    s.2.2.1.val.length < 4 ∧ s.2.2.1.val.length = s.2.2.2.val.length ∧
    s.2.2.1.val = a.val.drop d ∧ s.2.2.2.val = b.val.drop d ∧ d ≤ a.val.length ∧
    BorrowCol s.1 s.2.1 (S0 + ∑ i ∈ Finset.range d, term i) ∧ s.2.1.val ≤ k0.val + 2 * d
  obtain ⟨⟨nm, km, pa, pb⟩, hloop4, hlt4, hlen_m, hpa, hpb, hdm, bcm, hkm⟩ :=
    loop_spec (fun (n, k, pa, pb) => body4 n k pa pb) I4 P4
      (by
        rintro j ⟨n, k, p1, p2⟩ ⟨hj, heq, hp1, hp2, hd, hb, hkb⟩
        dsimp only at hj heq hp1 hp2 hd hb hkb ⊢
        set d := a.val.length - p1.val.length
        have hp1_le : p1.val.length ≤ a.val.length := by rw [hp1, List.length_drop]; omega
        have hlen4 : 4 ≤ p1.val.length := by omega
        have getA : ∀ j, p1.val.getD j default = a.val.getD (d + j) default := fun j => by
          rw [hp1, hgd_drop]
        have getB : ∀ j, p2.val.getD j default = b.val.getD (d + j) default := fun j => by
          rw [hp2, hgd_drop]
        obtain ⟨n', k', hbody, hb', hk'⟩ := step4 n k p1 p2 (S0 + ∑ i ∈ Finset.range d, term i)
          hlen4 (by omega) (by omega) hb
        have hsum : S0 + ∑ i ∈ Finset.range (d + 4), term i =
            S0 + ∑ i ∈ Finset.range d, term i + f (p1.val.getD 0 default) * g (p2.val.getD 0 default) +
              f (p1.val.getD 1 default) * g (p2.val.getD 1 default) +
              f (p1.val.getD 2 default) * g (p2.val.getD 2 default) +
              f (p1.val.getD 3 default) * g (p2.val.getD 3 default) := by
          simp only [getA, getB, Finset.sum_range_succ, term, Nat.add_zero]
          ring
        refine ⟨_, hbody, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [slice_drop_val, List.length_drop, val_4usize]; omega
        · dsimp only; rw [slice_drop_val, slice_drop_val, List.length_drop, List.length_drop, val_4usize]; omega
        · dsimp only; rw [slice_drop_val, hp1, List.drop_drop, List.length_drop, val_4usize]
          congr 1; omega
        · dsimp only; simp only [slice_drop_val, hp2, List.drop_drop, List.length_drop, val_4usize]
          congr 1; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_4usize]; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_4usize]
          rw [show a.val.length - (p1.val.length - 4) = d + 4 by omega, hsum]
          exact hb'
        · dsimp only; rw [slice_drop_val, List.length_drop, val_4usize]
          rw [show a.val.length - (p1.val.length - 4) = d + 4 by omega]
          omega)
      (by
        rintro ⟨n, k, p1, p2⟩ ⟨hj, heq, hp1, hp2, hd, hb, hkb⟩
        dsimp only [P4] at hj heq hp1 hp2 hd hb hkb ⊢
        exact ⟨_, done4 n k p1 p2 (by omega), by dsimp only; omega, heq, hp1, hp2, hd, hb, hkb⟩)
      (a.val.length / 4) (n0, k0, a, b)
      ⟨rfl, hlen, by simp, by simp, by omega, by simpa using h0, by simp⟩
  -- Phase 2: tail loop
  let I1 : ℕ → (U64 × U64 × Slice α × Slice β) → Prop := fun j s =>
    let d := a.val.length - s.2.2.1.val.length
    s.2.2.1.val.length = j ∧ s.2.2.1.val.length = s.2.2.2.val.length ∧
    s.2.2.1.val = a.val.drop d ∧ s.2.2.2.val = b.val.drop d ∧ d ≤ a.val.length ∧
    BorrowCol s.1 s.2.1 (S0 + ∑ i ∈ Finset.range d, term i) ∧ s.2.1.val ≤ k0.val + 2 * d
  let P1 : (U64 × U64) → Prop := fun s =>
    BorrowCol s.1 s.2 (S0 + ∑ i ∈ Finset.range a.val.length, term i) ∧
      s.2.val ≤ k0.val + 2 * a.val.length
  obtain ⟨⟨n1, k1⟩, hloop1, bc1, hk1⟩ :=
    loop_spec (fun (n, k, pa, pb) => body1 n k pa pb) I1 P1
      (by
        rintro j ⟨n, k, p1, p2⟩ ⟨hj, heq, hp1, hp2, hd, hb, hkb⟩
        dsimp only at hj heq hp1 hp2 hd hb hkb ⊢
        set d := a.val.length - p1.val.length
        have hp1_le : p1.val.length ≤ a.val.length := by rw [hp1, List.length_drop]; omega
        have getA : p1.val.getD 0 default = a.val.getD d default := by rw [hp1, hgd_drop, Nat.add_zero]
        have getB : p2.val.getD 0 default = b.val.getD d default := by rw [hp2, hgd_drop, Nat.add_zero]
        obtain ⟨n', k', hbody, hb', hk'⟩ := step1 n k p1 p2 (S0 + ∑ i ∈ Finset.range d, term i)
          (by omega) (by omega) (by omega) hb
        have hsum : S0 + ∑ i ∈ Finset.range (d + 1), term i =
            S0 + ∑ i ∈ Finset.range d, term i + f (p1.val.getD 0 default) * g (p2.val.getD 0 default) := by
          simp only [getA, getB, Finset.sum_range_succ, term]
          ring
        refine ⟨_, hbody, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]; omega
        · dsimp only; rw [slice_drop_val, slice_drop_val, List.length_drop, List.length_drop, val_1usize]; omega
        · dsimp only; rw [slice_drop_val, hp1, List.drop_drop, List.length_drop, val_1usize]
          congr 1; omega
        · dsimp only; simp only [slice_drop_val, hp2, List.drop_drop, List.length_drop, val_1usize]
          congr 1; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]
          rw [show a.val.length - (p1.val.length - 1) = d + 1 by omega, hsum]
          exact hb'
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]
          rw [show a.val.length - (p1.val.length - 1) = d + 1 by omega]
          omega)
      (by
        rintro ⟨n, k, p1, p2⟩ ⟨hj, heq, hp1, hp2, hd, hb, hkb⟩
        dsimp only at hj heq hp1 hp2 hd hb hkb ⊢
        have hd_eq : a.val.length - p1.val.length = a.val.length := by omega
        rw [hd_eq] at hb hkb
        exact ⟨(n, k), done1 n k p1 p2 (by omega), hb, hkb⟩)
      pa.val.length (nm, km, pa, pb) ⟨rfl, hlen_m, hpa, hpb, hdm, bcm, hkm⟩
  exact ⟨nm, km, pa, pb, n1, k1, hloop4, hloop1, bc1, hk1⟩

/-- Monadic `if` with two `ok` branches. -/
theorem ite_ok_eq {γ : Type} (c : Prop) [Decidable c] (x y : γ) :
    (if c then ok x else ok y : Result γ) = ok (if c then x else y) := by
  split <;> rfl

/-- The `k` update of one borrow-counting step. -/
abbrev borrowK (n k p : U64) : U64 := if n < p then core.num.U64.wrapping_add k 2#u64 else k

/-- One borrow-counting step with the new column sum supplied as `T`. -/
theorem borrow_step1 (n k p : U64) (S T : ℕ) (hT : S + p.val = T) (hk : k.val + 2 < 2 ^ 64)
    (h : BorrowCol n k S) :
    BorrowCol (core.num.U64.wrapping_sub n p) (borrowK n k p) T ∧ (borrowK n k p).val ≤ k.val + 2 := by
  rw [← hT]; exact borrow_step n k p S hk h

/-- Four consecutive borrow-counting steps. -/
theorem borrow_step4 (n k p0 p1 p2 p3 : U64) (S T : ℕ)
    (hT : S + p0.val + p1.val + p2.val + p3.val = T) (hk : k.val + 8 < 2 ^ 64)
    (h : BorrowCol n k S) :
    BorrowCol
      (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
        (core.num.U64.wrapping_sub n p0) p1) p2) p3)
      (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
          (core.num.U64.wrapping_sub n p0) p1) p2)
        (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub n p0) p1)
          (borrowK (core.num.U64.wrapping_sub n p0) (borrowK n k p0) p1) p2) p3) T ∧
    (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
          (core.num.U64.wrapping_sub n p0) p1) p2)
        (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub n p0) p1)
          (borrowK (core.num.U64.wrapping_sub n p0) (borrowK n k p0) p1) p2) p3).val ≤ k.val + 8 := by
  obtain ⟨h0, b0⟩ := borrow_step1 n k p0 S _ rfl (by omega) h
  obtain ⟨h1, b1⟩ := borrow_step1 _ _ p1 _ _ rfl (by omega) h0
  obtain ⟨h2, b2⟩ := borrow_step1 _ _ p2 _ _ rfl (by omega) h1
  obtain ⟨h3, b3⟩ := borrow_step1 _ _ p3 _ _ hT (by omega) h2
  exact ⟨h3, by omega⟩

/-- `dot_chunk a b` computes the exact canonical inner product for equal-length slices of length `≤ 1_048_576`. -/
theorem dot_chunk_correct (a b : Slice goldilocks.Goldilocks)
    (hlen : a.val.length = b.val.length) (hmax : a.val.length ≤ 1048576) :
    ∃ r : U64, goldilocks.dot_chunk a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = ∑ i ∈ Finset.range a.val.length,
        ((a.val.getD i default).val : FGL) * ((b.val.getD i default).val : FGL) := by
  let lo : U64 → ℕ := fun x => x.val % 2 ^ 32
  let hi : U64 → ℕ := fun x => x.val / 2 ^ 32
  have hlo_lt : ∀ x : U64, lo x < 2 ^ 32 := fun x => Nat.mod_lt _ (by positivity)
  have hhi_lt : ∀ x : U64, hi x < 2 ^ 32 := fun x => by have := u64v x; change x.val / 2 ^ 32 < _; omega
  have hLL : ∀ x y : U64, (core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 x))
      (UScalar.cast .U64 (UScalar.cast .U32 y))).val = lo x * lo y := fun x y => by
    rw [wmul, cast32_64_val, cast32_64_val]; exact Nat.mod_eq_of_lt (mul32_lt_2p64 (hlo_lt x) (hlo_lt y))
  have hLH : ∀ x y : U64, (core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 x))
      (Std.U64.wrapping_shr y 32#u32)).val = lo x * hi y := fun x y => by
    rw [wmul, cast32_64_val, wshr32_val]; exact Nat.mod_eq_of_lt (mul32_lt_2p64 (hlo_lt x) (hhi_lt y))
  have hHL : ∀ x y : U64, (core.num.U64.wrapping_mul (Std.U64.wrapping_shr x 32#u32)
      (UScalar.cast .U64 (UScalar.cast .U32 y))).val = hi x * lo y := fun x y => by
    rw [wmul, wshr32_val, cast32_64_val]; exact Nat.mod_eq_of_lt (mul32_lt_2p64 (hhi_lt x) (hlo_lt y))
  have hHH : ∀ x y : U64, (core.num.U64.wrapping_mul (Std.U64.wrapping_shr x 32#u32)
      (Std.U64.wrapping_shr y 32#u32)).val = hi x * hi y := fun x y => by
    rw [wmul, wshr32_val, wshr32_val]; exact Nat.mod_eq_of_lt (mul32_lt_2p64 (hhi_lt x) (hhi_lt y))
  have hge4 : ∀ (s : Slice U64), 4 ≤ s.val.length → Slice.len s ≥ 4#usize := fun s hs => by
    change 4 ≤ (Slice.len s).val; simp only [Slice.len_val, Slice.length]; exact hs
  have hdone4 : ∀ (pa pb : Slice U64), min pa.val.length pb.val.length < 4 →
      ¬ (Slice.len pa ≥ 4#usize ∧ Slice.len pb ≥ 4#usize) := by
    intro pa pb hlt ⟨ha, hb⟩
    change 4 ≤ (Slice.len pa).val at ha; simp only [Slice.len_val, Slice.length] at ha
    change 4 ≤ (Slice.len pb).val at hb; simp only [Slice.len_val, Slice.length] at hb
    omega
  have bc0 : BorrowCol 0#u64 0#u64 0 := ⟨rfl, rfl⟩
  -- Column 0: lo * lo
  obtain ⟨_, _, _, _, n01, k01, hp0a, hp0b, bc01, hk01⟩ := borrow_pass_spec lo lo hlo_lt hlo_lt
    goldilocks.dot_chunk_loop0.body goldilocks.dot_chunk_loop1.body
    (fun n k pa pb S ha hb hk h => by
      unfold goldilocks.dot_chunk_loop0.body
      simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
        slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
        slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
        slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
        slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
        slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, bind_ok, ite_ok_eq]
      exact ⟨_, _, rfl, borrow_step4 n k _ _ _ _ S _ (by simp only [hLL]) hk h⟩)
    (fun n k pa pb hlt => by
      unfold goldilocks.dot_chunk_loop0.body
      by_cases ca : Slice.len pa ≥ 4#usize
      · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩
        simp [ca, cb]
      · simp [ca])
    (fun n k pa pb S ha hb hk h => by
      unfold goldilocks.dot_chunk_loop1.body
      simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
        slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
        slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, bind_ok, ite_ok_eq]
      exact ⟨_, _, rfl, borrow_step1 n k _ S _ (by simp only [hLL]) hk h⟩)
    (fun n k pa pb h0 => by
      unfold goldilocks.dot_chunk_loop1.body
      simp only [slice_is_empty_eq, bind_ok]
      rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
    a b 0#u64 0#u64 0 hlen (by simp only [val_0u64]; omega) bc0
  -- Column 1, first pass: lo * hi
  obtain ⟨_, _, _, _, n11, k11, hp1a, hp1b, bc11, hk11⟩ := borrow_pass_spec lo hi hlo_lt hhi_lt
    goldilocks.dot_chunk_loop2.body goldilocks.dot_chunk_loop3.body
    (fun n k pa pb S ha hb hk h => by
      unfold goldilocks.dot_chunk_loop2.body
      simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
        slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
        slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
        slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
        slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
        slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, bind_ok, ite_ok_eq]
      exact ⟨_, _, rfl, borrow_step4 n k _ _ _ _ S _ (by simp only [hLH]) hk h⟩)
    (fun n k pa pb hlt => by
      unfold goldilocks.dot_chunk_loop2.body
      by_cases ca : Slice.len pa ≥ 4#usize
      · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩
        simp [ca, cb]
      · simp [ca])
    (fun n k pa pb S ha hb hk h => by
      unfold goldilocks.dot_chunk_loop3.body
      simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
        slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
        slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, bind_ok, ite_ok_eq]
      exact ⟨_, _, rfl, borrow_step1 n k _ S _ (by simp only [hLH]) hk h⟩)
    (fun n k pa pb h0 => by
      unfold goldilocks.dot_chunk_loop3.body
      simp only [slice_is_empty_eq, bind_ok]
      rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
    a b 0#u64 0#u64 0 hlen (by simp only [val_0u64]; omega) bc0
  -- Column 1, second pass: hi * lo, continuing the same column
  obtain ⟨_, _, _, _, n13, k13, hp2a, hp2b, bc13, hk13⟩ := borrow_pass_spec hi lo hhi_lt hlo_lt
    goldilocks.dot_chunk_loop4.body goldilocks.dot_chunk_loop5.body
    (fun n k pa pb S ha hb hk h => by
      unfold goldilocks.dot_chunk_loop4.body
      simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
        slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
        slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
        slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
        slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
        slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, bind_ok, ite_ok_eq]
      exact ⟨_, _, rfl, borrow_step4 n k _ _ _ _ S _ (by simp only [hHL]) hk h⟩)
    (fun n k pa pb hlt => by
      unfold goldilocks.dot_chunk_loop4.body
      by_cases ca : Slice.len pa ≥ 4#usize
      · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩
        simp [ca, cb]
      · simp [ca])
    (fun n k pa pb S ha hb hk h => by
      unfold goldilocks.dot_chunk_loop5.body
      simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
        slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
        slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, bind_ok, ite_ok_eq]
      exact ⟨_, _, rfl, borrow_step1 n k _ S _ (by simp only [hHL]) hk h⟩)
    (fun n k pa pb h0 => by
      unfold goldilocks.dot_chunk_loop5.body
      simp only [slice_is_empty_eq, bind_ok]
      rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
    a b n11 k11 _ hlen (by simp only [val_0u64] at hk11; omega) bc11
  -- Column 2: hi * hi
  obtain ⟨_, _, _, _, n21, k21, hp3a, hp3b, bc21, hk21⟩ := borrow_pass_spec hi hi hhi_lt hhi_lt
    goldilocks.dot_chunk_loop6.body goldilocks.dot_chunk_loop7.body
    (fun n k pa pb S ha hb hk h => by
      unfold goldilocks.dot_chunk_loop6.body
      simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
        slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
        slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
        slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
        slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
        slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, bind_ok, ite_ok_eq]
      exact ⟨_, _, rfl, borrow_step4 n k _ _ _ _ S _ (by simp only [hHH]) hk h⟩)
    (fun n k pa pb hlt => by
      unfold goldilocks.dot_chunk_loop6.body
      by_cases ca : Slice.len pa ≥ 4#usize
      · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩
        simp [ca, cb]
      · simp [ca])
    (fun n k pa pb S ha hb hk h => by
      unfold goldilocks.dot_chunk_loop7.body
      simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
        slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
        slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, bind_ok, ite_ok_eq]
      exact ⟨_, _, rfl, borrow_step1 n k _ S _ (by simp only [hHH]) hk h⟩)
    (fun n k pa pb h0 => by
      unfold goldilocks.dot_chunk_loop7.body
      simp only [slice_is_empty_eq, bind_ok]
      rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
    a b 0#u64 0#u64 0 hlen (by simp only [val_0u64]; omega) bc0
  simp only [val_0u64] at hk01 hk11 hk21
  obtain ⟨r, hr, hrc, hrv⟩ := finish_borrow_correct n01 k01 n13 k13 n21 k21 _ _ _
    bc01 bc13 bc21 (by omega) (by omega) (by omega)
  refine ⟨r, ?_, hrc, ?_⟩
  · unfold goldilocks.dot_chunk
    unfold goldilocks.dot_chunk_loop0 goldilocks.dot_chunk_loop1
      goldilocks.dot_chunk_loop2 goldilocks.dot_chunk_loop3
      goldilocks.dot_chunk_loop4 goldilocks.dot_chunk_loop5
      goldilocks.dot_chunk_loop6 goldilocks.dot_chunk_loop7
    simp only at hp0a hp0b hp1a hp1b hp2a hp2b hp3a hp3b ⊢
    simp only [hp0a, hp0b, hp1a, hp1b, hp2a, hp2b, hp3a, hp3b, bind_ok, uncurry_pair]
    exact hr
  · rw [hrv]
    simp only [Nat.zero_add, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, add_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ea : (a.val.getD i default).val = lo (a.val.getD i default) + hi (a.val.getD i default) * 2 ^ 32 := by
      dsimp only [lo, hi]; omega
    have eb : (b.val.getD i default).val = lo (b.val.getD i default) + hi (b.val.getD i default) * 2 ^ 32 := by
      dsimp only [lo, hi]; omega
    have ca := congrArg (Nat.cast (R := FGL)) ea
    have cb := congrArg (Nat.cast (R := FGL)) eb
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ca cb
    rw [ca, cb]
    ring

/-- **`Goldilocks::dot_product`** computes the exact canonical inner product over
`min a.len b.len` elements without overflowing or panicking. -/
theorem dot_product_correct (a b : Slice goldilocks.Goldilocks) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.dot_product a b = .ok r ∧
      r.val < pGL ∧
      (r.val : FGL) = ∑ i ∈ Finset.range (min a.val.length b.val.length),
        ((a.val.getD i default).val : FGL) * ((b.val.getD i default).val : FGL) := by
  unfold goldilocks.Goldilocks.dot_product goldilocks.Goldilocks.dot_product_loop
  set m := min a.val.length b.val.length
  set nU : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hn_ok : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = ok nU := by
    by_cases h : Slice.len a < Slice.len b <;> simp [nU, h]
  have hn_val : nU.val = m := by
    by_cases h : Slice.len a < Slice.len b
    · have hlt : a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
      simp [nU, h, m, Nat.min_eq_left (le_of_lt hlt)]
    · have hge : b.val.length ≤ a.val.length := by
        have : ¬ a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
        omega
      simp [nU, h, m, Nat.min_eq_right hge]
  obtain ⟨a1, hta, ha1_val⟩ := slice_take_ok a nU (by rw [hn_val]; exact Nat.min_le_left _ _)
  obtain ⟨b1, htb, hb1_val⟩ := slice_take_ok b nU (by rw [hn_val]; exact Nat.min_le_right _ _)
  have ha1_len : a1.val.length = m := by rw [ha1_val, List.length_take, hn_val]; exact Nat.min_eq_left (Nat.min_le_left _ _)
  have hb1_len : b1.val.length = m := by rw [hb1_val, List.length_take, hn_val]; exact Nat.min_eq_left (Nat.min_le_right _ _)
  have hget_a1 : ∀ i < m, a1.val.getD i default = a.val.getD i default := fun i hi => by
    rw [ha1_val, hn_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  have hget_b1 : ∀ i < m, b1.val.getD i default = b.val.getD i default := fun i hi => by
    rw [hb1_val, hn_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  let I : ℕ → (Slice goldilocks.Goldilocks × Slice goldilocks.Goldilocks × U64) → Prop := fun k s =>
    let (sa, sb, acc) := s
    let d := m - sa.val.length
    (sa.val.length + 1048575) / 1048576 = k ∧ sa.val.length = sb.val.length ∧
    sa.val = a1.val.drop d ∧ sb.val = b1.val.drop d ∧ d ≤ m ∧ acc.val < pGL ∧
    (acc.val : FGL) = ∑ i ∈ Finset.range d,
      ((a1.val.getD i default).val : FGL) * ((b1.val.getD i default).val : FGL)
  let P : U64 → Prop := fun acc =>
    acc.val < pGL ∧
    (acc.val : FGL) = ∑ i ∈ Finset.range m,
      ((a1.val.getD i default).val : FGL) * ((b1.val.getD i default).val : FGL)
  obtain ⟨r, hloop, hrc, hrv⟩ :=
    loop_spec (fun (a1, b1, acc1) => goldilocks.Goldilocks.dot_product_loop.body a1 b1 acc1) I P
      (by
        rintro k ⟨sa, sb, acc⟩ ⟨hk, heq, hsa, hsb, hd, hacc, vacc⟩
        dsimp only at hk heq hsa hsb hd hacc vacc ⊢
        have hpos : 0 < sa.val.length := by omega
        have hsa_le : sa.val.length ≤ m := by rw [hsa, List.length_drop, ha1_len]; omega
        set d := m - sa.val.length
        set cU : Usize := if Slice.len sa > 1048576#usize then 1048576#usize else Slice.len sa
        have hc_ok : (if Slice.len sa > 1048576#usize then ok 1048576#usize else ok (Slice.len sa)) = ok cU := by
          by_cases h : Slice.len sa > 1048576#usize <;> simp [cU, h]
        have hc_val : cU.val = min sa.val.length 1048576 := by
          by_cases h : Slice.len sa > 1048576#usize
          · have hgt : 1048576 < sa.val.length := by simpa [Slice.len_val, Slice.length] using h
            simp [cU, h, Nat.min_eq_right (le_of_lt hgt)]
          · have hle : sa.val.length ≤ 1048576 := by
              have : ¬ 1048576 < sa.val.length := by simpa [Slice.len_val, Slice.length] using h
              omega
            simp [cU, h, Nat.min_eq_left hle]
        have hc_le : cU.val ≤ sa.val.length := by rw [hc_val]; exact Nat.min_le_left _ _
        have hc_max : cU.val ≤ 1048576 := by rw [hc_val]; exact Nat.min_le_right _ _
        obtain ⟨ca, hca, hca_val⟩ := slice_take_ok sa cU hc_le
        obtain ⟨cb, hcb, hcb_val⟩ := slice_take_ok sb cU (by omega)
        have hca_len : ca.val.length = cU.val := by rw [hca_val, List.length_take]; exact Nat.min_eq_left hc_le
        have hcb_len : cb.val.length = cU.val := by rw [hcb_val, List.length_take]; exact Nat.min_eq_left (by omega)
        obtain ⟨part, hpart, hpart_c, hpart_v⟩ := dot_chunk_correct ca cb (by omega) (by omega)
        obtain ⟨acc1, hacc1, hacc1_c, hacc1_v⟩ := add_raw_correct acc part hacc hpart_c
        unfold goldilocks.Goldilocks.dot_product_loop.body
        simp only [slice_is_empty_eq, show sa.val.length ≠ 0 by omega, show sb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte, hc_ok, hca, hcb, hpart, hacc1,
          slice_drop_ok sa cU hc_le, slice_drop_ok sb cU (by omega), bind_ok]
        have hdrop_len : (sa.drop cU).val.length = sa.val.length - cU.val := by
          rw [slice_drop_val, List.length_drop]
        have hd' : m - (sa.drop cU).val.length = d + cU.val := by rw [hdrop_len]; omega
        refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, hacc1_c, ?_⟩
        · rw [hdrop_len, hc_val]; omega
        · rw [slice_drop_val, slice_drop_val, List.length_drop, List.length_drop]; omega
        · rw [hd', slice_drop_val, hsa, List.drop_drop]
        · rw [hd', slice_drop_val, hsb, List.drop_drop]
        · rw [hd']; omega
        · rw [hd', hacc1_v, vacc, hpart_v, hca_len, Finset.sum_range_add]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < cU.val := Finset.mem_range.mp hj
          have hga : ca.val.getD j default = a1.val.getD (d + j) default := by
            rw [hca_val, hsa]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte, List.getElem?_drop]
          have hgb : cb.val.getD j default = b1.val.getD (d + j) default := by
            rw [hcb_val, hsb]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte, List.getElem?_drop]
          rw [hga, hgb])
      (by
        rintro ⟨sa, sb, acc⟩ ⟨hk, heq, _, _, hd, hacc, vacc⟩
        dsimp only at hk heq hd hacc vacc ⊢
        have hsa0 : sa.val.length = 0 := by omega
        unfold goldilocks.Goldilocks.dot_product_loop.body
        simp only [slice_is_empty_eq, hsa0, decide_true, ↓reduceIte, bind_ok]
        exact ⟨acc, rfl, hacc, by rw [show m - sa.val.length = m by omega] at vacc; exact vacc⟩)
      ((m + 1048575) / 1048576) (a1, b1, 0#u64)
      ⟨by rw [ha1_len], by omega, by simp [ha1_len], by simp [ha1_len], by omega, by decide, by simp [ha1_len]⟩
  refine ⟨r, ?_, hrc, ?_⟩
  · dsimp only; rw [hn_ok, bind_ok, hta, bind_ok, htb, bind_ok, hloop, bind_ok]
  · rw [hrv]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < m := Finset.mem_range.mp hi
    rw [hget_a1 i hi', hget_b1 i hi']

/-- `acc_sub acc p` returns a `u64` congruent to `acc - p` modulo `pGL`, for any `acc` and
`p <= 2^64 - 2^32`. -/
theorem acc_sub_correct (acc p : U64) (hp : p.val ≤ 2 ^ 64 - 2 ^ 32) :
    ∃ r : U64, goldilocks.acc_sub acc p = .ok r ∧
      (r.val : FGL) = (acc.val : FGL) - (p.val : FGL) := by
  unfold goldilocks.acc_sub
  simp only [lift, bind_ok]
  have ha := u64v acc
  have hpb := u64v p
  by_cases h : acc < p
  · -- A borrow leaves `acc - p + 2^64`; adding `P` modulo `2^64` gives `acc - p + pGL`.
    have h' : acc.val < p.val := h
    simp only [h, ↓reduceIte]
    have hd : (core.num.U64.wrapping_sub acc p).val = acc.val + 2 ^ 64 - p.val := by
      rw [wsub]; omega
    have hv : (core.num.U64.wrapping_add (core.num.U64.wrapping_sub acc p) goldilocks.P).val =
        acc.val + pGL - p.val := by
      rw [wadd, hd, p_val]; omgGL
    refine ⟨_, rfl, ?_⟩
    rw [hv]
    have hadd : (acc.val + pGL - p.val) + p.val = acc.val + pGL := by omgGL
    have hc : (((acc.val + pGL - p.val : ℕ) : FGL)) + (p.val : FGL) =
        (acc.val : FGL) + (pGL : FGL) := by
      rw [← Nat.cast_add, hadd, Nat.cast_add]
    rw [pGL_cast_zero, add_zero] at hc
    linear_combination hc
  · have h' : p.val ≤ acc.val := by change ¬ acc.val < p.val at h; omega
    simp only [h, ↓reduceIte]
    have hv : (core.num.U64.wrapping_sub acc p).val = acc.val - p.val := by
      rw [wsub]; omega
    refine ⟨_, rfl, ?_⟩
    rw [hv]
    have hadd : (acc.val - p.val) + p.val = acc.val := by omega
    have hc : (((acc.val - p.val : ℕ) : FGL)) + (p.val : FGL) = (acc.val : FGL) := by
      rw [← Nat.cast_add, hadd]
    linear_combination hc

/-- Column form of a product with the weight kept symbolic (so that no numeral is reduced
modulo the characteristic on one side only). -/
theorem cols_identity {R : Type} [CommRing R] (n0 n1 n2 x0 x1 y0 y1 w : R) :
    (n0 - x0 * y0) + (n1 - x0 * y1 - x1 * y0) * w + (n2 - x1 * y1) * (w * w) =
      n0 + n1 * w + n2 * (w * w) - (x0 + x1 * w) * (y0 + y1 * w) := by
  ring

/-- One term of a fixed dot product: subtracting the four 32x32 products of `x` and `y` from the
three negated columns lowers `n0 + n1 * 2^32 + n2 * 2^64` by `x * y` in `FGL`. -/
theorem acc_cols_step (x y n0 n1 n2 : U64) :
    ∃ m0 m1' m1 m2 : U64,
      goldilocks.acc_sub n0
        (core.num.U64.wrapping_mul (x &&& goldilocks.lanes.EPS) (y &&& goldilocks.lanes.EPS)) = .ok m0 ∧
      goldilocks.acc_sub n1
        (core.num.U64.wrapping_mul (x &&& goldilocks.lanes.EPS) (Std.U64.wrapping_shr y 32#u32)) = .ok m1' ∧
      goldilocks.acc_sub m1'
        (core.num.U64.wrapping_mul (Std.U64.wrapping_shr x 32#u32) (y &&& goldilocks.lanes.EPS)) = .ok m1 ∧
      goldilocks.acc_sub n2
        (core.num.U64.wrapping_mul (Std.U64.wrapping_shr x 32#u32) (Std.U64.wrapping_shr y 32#u32)) =
          .ok m2 ∧
      (m0.val : FGL) + (m1.val : FGL) * (2 ^ 32 : FGL) + (m2.val : FGL) * (2 ^ 64 : FGL) =
        (n0.val : FGL) + (n1.val : FGL) * (2 ^ 32 : FGL) + (n2.val : FGL) * (2 ^ 64 : FGL) -
          (x.val : FGL) * (y.val : FGL) := by
  have hx := u64v x
  have hy := u64v y
  have hxe : x.val = x.val % 2 ^ 32 + x.val / 2 ^ 32 * 2 ^ 32 := by omega
  have hye : y.val = y.val % 2 ^ 32 + y.val / 2 ^ 32 * 2 ^ 32 := by omega
  have hxf : (x.val : FGL) = ((x.val % 2 ^ 32 : ℕ) : FGL) + ((x.val / 2 ^ 32 : ℕ) : FGL) * 2 ^ 32 := by
    have h2 := congrArg (Nat.cast (R := FGL)) hxe
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
    exact h2
  have hyf : (y.val : FGL) = ((y.val % 2 ^ 32 : ℕ) : FGL) + ((y.val / 2 ^ 32 : ℕ) : FGL) * 2 ^ 32 := by
    have h2 := congrArg (Nat.cast (R := FGL)) hye
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
    exact h2
  set x0 := x.val % 2 ^ 32
  set x1 := x.val / 2 ^ 32
  set y0 := y.val % 2 ^ 32
  set y1 := y.val / 2 ^ 32
  have hx0 : x0 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  have hx1 : x1 < 2 ^ 32 := by omega
  have hy0 : y0 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  have hy1 : y1 < 2 ^ 32 := by omega
  have vx0 : (x &&& goldilocks.lanes.EPS).val = x0 := and_eps_val x
  have vx1 : (Std.U64.wrapping_shr x 32#u32).val = x1 := wshr32_val x
  have vy0 : (y &&& goldilocks.lanes.EPS).val = y0 := and_eps_val y
  have vy1 : (Std.U64.wrapping_shr y 32#u32).val = y1 := wshr32_val y
  have hK : (2 ^ 32 - 1) * (2 ^ 32 - 1) = 18446744065119617025 := by norm_num
  have b00 : x0 * y0 ≤ 18446744065119617025 := hK ▸ Nat.mul_le_mul (by omega) (by omega)
  have b01 : x0 * y1 ≤ 18446744065119617025 := hK ▸ Nat.mul_le_mul (by omega) (by omega)
  have b10 : x1 * y0 ≤ 18446744065119617025 := hK ▸ Nat.mul_le_mul (by omega) (by omega)
  have b11 : x1 * y1 ≤ 18446744065119617025 := hK ▸ Nat.mul_le_mul (by omega) (by omega)
  have v00 : (core.num.U64.wrapping_mul (x &&& goldilocks.lanes.EPS) (y &&& goldilocks.lanes.EPS)).val =
      x0 * y0 := by rw [wmul, vx0, vy0]; exact Nat.mod_eq_of_lt (by omega)
  have v01 : (core.num.U64.wrapping_mul (x &&& goldilocks.lanes.EPS) (Std.U64.wrapping_shr y 32#u32)).val =
      x0 * y1 := by rw [wmul, vx0, vy1]; exact Nat.mod_eq_of_lt (by omega)
  have v10 : (core.num.U64.wrapping_mul (Std.U64.wrapping_shr x 32#u32) (y &&& goldilocks.lanes.EPS)).val =
      x1 * y0 := by rw [wmul, vx1, vy0]; exact Nat.mod_eq_of_lt (by omega)
  have v11 : (core.num.U64.wrapping_mul (Std.U64.wrapping_shr x 32#u32)
      (Std.U64.wrapping_shr y 32#u32)).val = x1 * y1 := by
    rw [wmul, vx1, vy1]; exact Nat.mod_eq_of_lt (by omega)
  -- Every product is at most (2^32 - 1)^2 <= 2^64 - 2^32, as `acc_sub` requires.
  obtain ⟨m0, h0, e0⟩ := acc_sub_correct n0 _ (by rw [v00]; omega)
  obtain ⟨m1', h1', e1'⟩ := acc_sub_correct n1 _ (by rw [v01]; omega)
  obtain ⟨m1, h1, e1⟩ := acc_sub_correct m1' _ (by rw [v10]; omega)
  obtain ⟨m2, h2, e2⟩ := acc_sub_correct n2 _ (by rw [v11]; omega)
  refine ⟨m0, m1', m1, m2, h0, h1', h1, h2, ?_⟩
  have h64 : (2 ^ 64 : FGL) = 2 ^ 32 * 2 ^ 32 := pow_add (2 : FGL) 32 32
  rw [e0, e1, e1', e2, v00, v01, v10, v11, h64, hxf, hyf]
  simp only [Nat.cast_mul]
  exact cols_identity _ _ _ _ _ _ _ _

/-- `finish_neg_cols n0 n1 n2` is the canonical residue of `-(n0 + n1 * 2^32 + n2 * 2^64)`, for
all `n0, n1, n2 : U64`. -/
theorem finish_neg_cols_correct (n0 n1 n2 : U64) :
    ∃ r : U64, goldilocks.finish_neg_cols n0 n1 n2 = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = -((n0.val : FGL) + (n1.val : FGL) * (2 ^ 32 : FGL) +
        (n2.val : FGL) * (2 ^ 64 : FGL)) := by
  unfold goldilocks.finish_neg_cols
  simp only [lift, bind_ok]
  have hn1 := u64v n1
  have hshr : (Std.U64.wrapping_shr n1 32#u32).val = n1.val / 2 ^ 32 := wshr32_val n1
  have hshl : (Std.U64.wrapping_shl n1 32#u32).val = (n1.val * 2 ^ 32) % 2 ^ 64 := wshl32_val n1
  obtain ⟨mid, hmid, cmid, vmid⟩ := reduce_lo_hi_correct (Std.U64.wrapping_shl n1 32#u32)
    (Std.U64.wrapping_shr n1 32#u32) (by rw [hshr]; omega)
  obtain ⟨w, hw, cw, vw⟩ := reduce_wide_correct n0 n2
  obtain ⟨t, ht, ct, vt⟩ := add_raw_correct w mid cw cmid
  obtain ⟨r, hr, cr, vr⟩ := neg_raw_correct t ct
  refine ⟨r, by simp only [hmid, hw, ht, bind_ok]; exact hr, cr, ?_⟩
  rw [vr, vt, vw, vmid, hshr, hshl, ← two64_zmod]
  -- n1 * 2^32 = (n1 * 2^32 mod 2^64) + (n1 >> 32) * 2^64.
  have hsplit : (n1.val * 2 ^ 32) % 2 ^ 64 + n1.val / 2 ^ 32 * 2 ^ 64 = n1.val * 2 ^ 32 := by omega
  have hc : (((n1.val * 2 ^ 32) % 2 ^ 64 : ℕ) : FGL) + ((n1.val / 2 ^ 32 : ℕ) : FGL) * (2 : FGL) ^ 64 =
      (n1.val : FGL) * (2 : FGL) ^ 32 := by
    have h2 := congrArg (Nat.cast (R := FGL)) hsplit
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h2
    exact h2
  linear_combination (-1 : FGL) * hc

/-- `dot3_raw a b` computes the exact canonical 3-term inner product in `FGL`. -/
theorem dot3_raw_correct (a b : Array U64 3#usize) :
    ∃ r : U64, goldilocks.dot3_raw a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) =
        ((a.val.getD 0 default).val : FGL) * ((b.val.getD 0 default).val : FGL) +
        ((a.val.getD 1 default).val : FGL) * ((b.val.getD 1 default).val : FGL) +
        ((a.val.getD 2 default).val : FGL) * ((b.val.getD 2 default).val : FGL) := by
  let T : ℕ → FGL := fun m => ∑ j ∈ Finset.range m,
    ((a.val.getD j default).val : FGL) * ((b.val.getD j default).val : FGL)
  let I : ℕ → (U64 × U64 × U64 × Usize) → Prop := fun k s =>
    let (n0, n1, n2, i) := s
    i.val ≤ 3 ∧ 3 - i.val = k ∧
    (n0.val : FGL) + (n1.val : FGL) * (2 ^ 32 : FGL) + (n2.val : FGL) * (2 ^ 64 : FGL) =
      0 - T i.val
  let P : (U64 × U64 × U64) → Prop := fun s =>
    let (n0, n1, n2) := s
    (n0.val : FGL) + (n1.val : FGL) * (2 ^ 32 : FGL) + (n2.val : FGL) * (2 ^ 64 : FGL) =
      0 - T 3
  unfold goldilocks.dot3_raw goldilocks.dot3_raw_loop
  obtain ⟨⟨n0, n1, n2⟩, hloop, hT⟩ :=
    loop_spec (fun (n01, n11, n21, i1) => goldilocks.dot3_raw_loop.body a b n01 n11 n21 i1) I P
      (by
        rintro k ⟨n0, n1, n2, i⟩ ⟨hle, hk, hT⟩
        have hilt : i < 3#usize := by change i.val < 3; omega
        have hiN : i.val < 3 := by omega
        obtain ⟨m0, m1', m1, m2, h0, h1', h1, h2, hm⟩ :=
          acc_cols_step (a.val.getD i.val default) (b.val.getD i.val default) n0 n1 n2
        have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          add_usize_val (L := 3#usize) (by change i.val + 1 ≤ 3; omega)
        unfold goldilocks.dot3_raw_loop.body
        simp only [hilt, ↓reduceIte, idxD a i hiN, idxD b i hiN, lift, bind_ok, h0, h1', h1, h2]
        refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, ?_⟩
        rw [his, hm, hT]; simp only [T, Finset.sum_range_succ]; ring)
      (by
        rintro ⟨n0, n1, n2, i⟩ ⟨hle, hk, hT⟩
        have hiN : i.val = 3 := by omega
        have hng : ¬ i < 3#usize := by change ¬ i.val < 3; omega
        unfold goldilocks.dot3_raw_loop.body
        simp only [hng, ↓reduceIte]
        exact ⟨_, rfl, by rwa [hiN] at hT⟩)
      3 (0#u64, 0#u64, 0#u64, 0#usize) ⟨by decide, rfl, by simp [T]⟩
  rw [hloop, bind_ok]
  obtain ⟨r, hr, hrc, hrv⟩ := finish_neg_cols_correct n0 n1 n2
  refine ⟨r, hr, hrc, ?_⟩
  rw [hrv, hT]; simp only [T, Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- `dot5_raw a b` computes the exact canonical 5-term inner product in `FGL`. -/
theorem dot5_raw_correct (a b : Array U64 5#usize) :
    ∃ r : U64, goldilocks.dot5_raw a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) =
        ((a.val.getD 0 default).val : FGL) * ((b.val.getD 0 default).val : FGL) +
        ((a.val.getD 1 default).val : FGL) * ((b.val.getD 1 default).val : FGL) +
        ((a.val.getD 2 default).val : FGL) * ((b.val.getD 2 default).val : FGL) +
        ((a.val.getD 3 default).val : FGL) * ((b.val.getD 3 default).val : FGL) +
        ((a.val.getD 4 default).val : FGL) * ((b.val.getD 4 default).val : FGL) := by
  let T : ℕ → FGL := fun m => ∑ j ∈ Finset.range m,
    ((a.val.getD j default).val : FGL) * ((b.val.getD j default).val : FGL)
  let I : ℕ → (U64 × U64 × U64 × Usize) → Prop := fun k s =>
    let (n0, n1, n2, i) := s
    i.val ≤ 5 ∧ 5 - i.val = k ∧
    (n0.val : FGL) + (n1.val : FGL) * (2 ^ 32 : FGL) + (n2.val : FGL) * (2 ^ 64 : FGL) =
      0 - T i.val
  let P : (U64 × U64 × U64) → Prop := fun s =>
    let (n0, n1, n2) := s
    (n0.val : FGL) + (n1.val : FGL) * (2 ^ 32 : FGL) + (n2.val : FGL) * (2 ^ 64 : FGL) =
      0 - T 5
  unfold goldilocks.dot5_raw goldilocks.dot5_raw_loop
  obtain ⟨⟨n0, n1, n2⟩, hloop, hT⟩ :=
    loop_spec (fun (n01, n11, n21, i1) => goldilocks.dot5_raw_loop.body a b n01 n11 n21 i1) I P
      (by
        rintro k ⟨n0, n1, n2, i⟩ ⟨hle, hk, hT⟩
        have hilt : i < 5#usize := by change i.val < 5; omega
        have hiN : i.val < 5 := by omega
        obtain ⟨m0, m1', m1, m2, h0, h1', h1, h2, hm⟩ :=
          acc_cols_step (a.val.getD i.val default) (b.val.getD i.val default) n0 n1 n2
        have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          add_usize_val (L := 5#usize) (by change i.val + 1 ≤ 5; omega)
        unfold goldilocks.dot5_raw_loop.body
        simp only [hilt, ↓reduceIte, idxD a i hiN, idxD b i hiN, lift, bind_ok, h0, h1', h1, h2]
        refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, ?_⟩
        rw [his, hm, hT]; simp only [T, Finset.sum_range_succ]; ring)
      (by
        rintro ⟨n0, n1, n2, i⟩ ⟨hle, hk, hT⟩
        have hiN : i.val = 5 := by omega
        have hng : ¬ i < 5#usize := by change ¬ i.val < 5; omega
        unfold goldilocks.dot5_raw_loop.body
        simp only [hng, ↓reduceIte]
        exact ⟨_, rfl, by rwa [hiN] at hT⟩)
      5 (0#u64, 0#u64, 0#u64, 0#usize) ⟨by decide, rfl, by simp [T]⟩
  rw [hloop, bind_ok]
  obtain ⟨r, hr, hrc, hrv⟩ := finish_neg_cols_correct n0 n1 n2
  refine ⟨r, hr, hrc, ?_⟩
  rw [hrv, hT]; simp only [T, Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- `dot4_add_raw a b c` is the canonical residue of `a[0] b[0] + a[1] b[1] + a[2] b[2] +
a[3] b[3] + c`, for any `u64` factors and `c <= pGL`. -/
theorem dot4_add_raw_correct (a b : Array U64 4#usize) (c : U64) (hc : c.val ≤ pGL) :
    ∃ r : U64, goldilocks.dot4_add_raw a b c = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) =
        ((a.val.getD 0 default).val : FGL) * ((b.val.getD 0 default).val : FGL) +
        ((a.val.getD 1 default).val : FGL) * ((b.val.getD 1 default).val : FGL) +
        ((a.val.getD 2 default).val : FGL) * ((b.val.getD 2 default).val : FGL) +
        ((a.val.getD 3 default).val : FGL) * ((b.val.getD 3 default).val : FGL) +
        (c.val : FGL) := by
  let T : ℕ → FGL := fun m => ∑ j ∈ Finset.range m,
    ((a.val.getD j default).val : FGL) * ((b.val.getD j default).val : FGL)
  let I : ℕ → (U64 × U64 × U64 × Usize) → Prop := fun k s =>
    let (n0, n1, n2, i) := s
    i.val ≤ 4 ∧ 4 - i.val = k ∧
    (n0.val : FGL) + (n1.val : FGL) * (2 ^ 32 : FGL) + (n2.val : FGL) * (2 ^ 64 : FGL) =
      -(c.val : FGL) - T i.val
  let P : (U64 × U64 × U64) → Prop := fun s =>
    let (n0, n1, n2) := s
    (n0.val : FGL) + (n1.val : FGL) * (2 ^ 32 : FGL) + (n2.val : FGL) * (2 ^ 64 : FGL) =
      -(c.val : FGL) - T 4
  have hcb := u64v c
  have vn0 : (core.num.U64.wrapping_sub goldilocks.P c).val = pGL - c.val := by
    rw [wsub, p_val]; omgGL
  have en0 : ((core.num.U64.wrapping_sub goldilocks.P c).val : FGL) = -(c.val : FGL) := by
    rw [vn0]
    have hadd : (pGL - c.val) + c.val = pGL := by omega
    have h2 : (((pGL - c.val : ℕ) : FGL)) + (c.val : FGL) = (pGL : FGL) := by
      rw [← Nat.cast_add, hadd]
    rw [pGL_cast_zero] at h2
    linear_combination h2
  unfold goldilocks.dot4_add_raw goldilocks.dot4_add_raw_loop
  simp only [lift, bind_ok]
  obtain ⟨⟨n0, n1, n2⟩, hloop, hT⟩ :=
    loop_spec (fun (n01, n11, n21, i1) => goldilocks.dot4_add_raw_loop.body a b n01 n11 n21 i1) I P
      (by
        rintro k ⟨n0, n1, n2, i⟩ ⟨hle, hk, hT⟩
        have hilt : i < 4#usize := by change i.val < 4; omega
        have hiN : i.val < 4 := by omega
        obtain ⟨m0, m1', m1, m2, h0, h1', h1, h2, hm⟩ :=
          acc_cols_step (a.val.getD i.val default) (b.val.getD i.val default) n0 n1 n2
        have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          add_usize_val (L := 4#usize) (by change i.val + 1 ≤ 4; omega)
        unfold goldilocks.dot4_add_raw_loop.body
        simp only [hilt, ↓reduceIte, idxD a i hiN, idxD b i hiN, lift, bind_ok, h0, h1', h1, h2]
        refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, ?_⟩
        rw [his, hm, hT]; simp only [T, Finset.sum_range_succ]; ring)
      (by
        rintro ⟨n0, n1, n2, i⟩ ⟨hle, hk, hT⟩
        have hiN : i.val = 4 := by omega
        have hng : ¬ i < 4#usize := by change ¬ i.val < 4; omega
        unfold goldilocks.dot4_add_raw_loop.body
        simp only [hng, ↓reduceIte]
        exact ⟨_, rfl, by rwa [hiN] at hT⟩)
      4 (core.num.U64.wrapping_sub goldilocks.P c, 0#u64, 0#u64, 0#usize) ⟨by decide, rfl, by
        change ((core.num.U64.wrapping_sub goldilocks.P c).val : FGL) + ((0#u64).val : FGL) * (2 ^ 32 : FGL) +
          ((0#u64).val : FGL) * (2 ^ 64 : FGL) = -(c.val : FGL) - T 0
        rw [en0]; simp [T]⟩
  rw [hloop, bind_ok]
  obtain ⟨r, hr, hrc, hrv⟩ := finish_neg_cols_correct n0 n1 n2
  refine ⟨r, hr, hrc, ?_⟩
  rw [hrv, hT]; simp only [T, Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- Eight consecutive borrow-counting steps. -/
theorem borrow_step8 (n k p0 p1 p2 p3 p4 p5 p6 p7 : U64) (S T : ℕ)
    (hT : S + p0.val + p1.val + p2.val + p3.val + p4.val + p5.val + p6.val + p7.val = T)
    (hk : k.val + 16 < 2 ^ 64) (h : BorrowCol n k S) :
    BorrowCol
      (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
        (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
          (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub n p0) p1) p2) p3) p4) p5) p6) p7)
      (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
          (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
            (core.num.U64.wrapping_sub n p0) p1) p2) p3) p4) p5) p6)
        (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
            (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
              (core.num.U64.wrapping_sub n p0) p1) p2) p3) p4) p5)
          (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
              (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub n p0) p1) p2) p3) p4)
            (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
                (core.num.U64.wrapping_sub n p0) p1) p2) p3)
              (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
                  (core.num.U64.wrapping_sub n p0) p1) p2)
                (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub n p0) p1)
                  (borrowK (core.num.U64.wrapping_sub n p0) (borrowK n k p0) p1) p2) p3) p4) p5) p6) p7) T ∧
    (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
          (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
            (core.num.U64.wrapping_sub n p0) p1) p2) p3) p4) p5) p6)
        (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
            (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
              (core.num.U64.wrapping_sub n p0) p1) p2) p3) p4) p5)
          (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
              (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub n p0) p1) p2) p3) p4)
            (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
                (core.num.U64.wrapping_sub n p0) p1) p2) p3)
              (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
                  (core.num.U64.wrapping_sub n p0) p1) p2)
                (borrowK (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub n p0) p1)
                  (borrowK (core.num.U64.wrapping_sub n p0) (borrowK n k p0) p1) p2) p3) p4) p5) p6) p7).val ≤
      k.val + 16 := by
  obtain ⟨h0, b0⟩ := borrow_step4 n k p0 p1 p2 p3 S _ rfl (by omega) h
  obtain ⟨h1, b1⟩ := borrow_step4 _ _ p4 p5 p6 p7 _ T hT (by omega) h0
  exact ⟨h1, by omega⟩

/-- One borrow-counting pass over a slice of length `≤ 1_048_576` (loop unrolled by eight, then a
tail loop) starting from the empty column: the result is a column for the sum of the elements. -/
theorem sum_borrow_pass_spec
    (body8 : U64 → U64 → Slice U64 → Result (ControlFlow (U64 × U64 × Slice U64) (U64 × U64 × Slice U64)))
    (body1 : U64 → U64 → Slice U64 → Result (ControlFlow (U64 × U64 × Slice U64) (U64 × U64)))
    (step8 : ∀ (n k : U64) (s : Slice U64) (S : ℕ), 8 ≤ s.val.length → k.val + 16 < 2 ^ 64 →
      BorrowCol n k S →
      ∃ n' k' : U64, body8 n k s = .ok (.cont (n', k', s.drop 8#usize)) ∧
        BorrowCol n' k' (S + (s.val.getD 0 default).val + (s.val.getD 1 default).val +
          (s.val.getD 2 default).val + (s.val.getD 3 default).val + (s.val.getD 4 default).val +
          (s.val.getD 5 default).val + (s.val.getD 6 default).val + (s.val.getD 7 default).val) ∧
        k'.val ≤ k.val + 16)
    (done8 : ∀ (n k : U64) (s : Slice U64), s.val.length < 8 → body8 n k s = .ok (.done (n, k, s)))
    (step1 : ∀ (n k : U64) (s : Slice U64) (S : ℕ), 0 < s.val.length → k.val + 2 < 2 ^ 64 →
      BorrowCol n k S →
      ∃ n' k' : U64, body1 n k s = .ok (.cont (n', k', s.drop 1#usize)) ∧
        BorrowCol n' k' (S + (s.val.getD 0 default).val) ∧ k'.val ≤ k.val + 2)
    (done1 : ∀ (n k : U64) (s : Slice U64), s.val.length = 0 → body1 n k s = .ok (.done (n, k)))
    (xs : Slice U64) (hmax : xs.val.length ≤ 1048576) :
    ∃ (nm km : U64) (rem : Slice U64) (n1 k1 : U64),
      loop (fun (n, k, s) => body8 n k s) (0#u64, 0#u64, xs) = .ok (nm, km, rem) ∧
      loop (fun (n, k, s) => body1 n k s) (nm, km, rem) = .ok (n1, k1) ∧
      BorrowCol n1 k1 (∑ i ∈ Finset.range xs.val.length, (xs.val.getD i default).val) ∧
      k1.val ≤ 2 * xs.val.length := by
  have hgd_drop : ∀ (l : List U64) (d j : ℕ), (l.drop d).getD j default = l.getD (d + j) default := by
    intro l d j; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  let I8 : ℕ → (U64 × U64 × Slice U64) → Prop := fun j p =>
    let d := xs.val.length - p.2.2.val.length
    p.2.2.val.length / 8 = j ∧ p.2.2.val = xs.val.drop d ∧ d ≤ xs.val.length ∧
    BorrowCol p.1 p.2.1 (∑ i ∈ Finset.range d, (xs.val.getD i default).val) ∧ p.2.1.val ≤ 2 * d
  let P8 : (U64 × U64 × Slice U64) → Prop := fun p =>
    let d := xs.val.length - p.2.2.val.length
    p.2.2.val.length < 8 ∧ p.2.2.val = xs.val.drop d ∧ d ≤ xs.val.length ∧
    BorrowCol p.1 p.2.1 (∑ i ∈ Finset.range d, (xs.val.getD i default).val) ∧ p.2.1.val ≤ 2 * d
  obtain ⟨⟨nm, km, rem⟩, hl8, hlt8, hrem, hdm, bcm, hkm⟩ :=
    loop_spec (fun (n, k, s) => body8 n k s) I8 P8
      (by
        rintro j ⟨n, k, s⟩ ⟨hj, hs, hd, hb, hkb⟩
        dsimp only at hj hs hd hb hkb ⊢
        set d := xs.val.length - s.val.length
        have hs_le : s.val.length ≤ xs.val.length := by rw [hs, List.length_drop]; omega
        have hlen8 : 8 ≤ s.val.length := by omega
        have getS : ∀ j, s.val.getD j default = xs.val.getD (d + j) default := fun j => by rw [hs, hgd_drop]
        obtain ⟨n', k', hbody, hb', hk'⟩ := step8 n k s _ hlen8 (by omega) hb
        refine ⟨_, hbody, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [slice_drop_val, List.length_drop, val_8usize]; omega
        · dsimp only; rw [slice_drop_val, hs, List.drop_drop, List.length_drop, val_8usize]
          congr 1; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_8usize]; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_8usize]
          rw [show xs.val.length - (s.val.length - 8) = d + 8 by omega]
          simp only [getS, Nat.add_zero] at hb'
          simp only [Finset.sum_range_succ]
          exact hb'
        · dsimp only; rw [slice_drop_val, List.length_drop, val_8usize]
          rw [show xs.val.length - (s.val.length - 8) = d + 8 by omega]
          omega)
      (by
        rintro ⟨n, k, s⟩ ⟨hj, hs, hd, hb, hkb⟩
        dsimp only [P8] at hj hs hd hb hkb ⊢
        exact ⟨(n, k, s), done8 n k s (by omega), by dsimp only; omega, hs, hd, hb, hkb⟩)
      (xs.val.length / 8) (0#u64, 0#u64, xs)
      ⟨rfl, by simp, by omega,
        by show BorrowCol 0#u64 0#u64 _; simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty]; exact ⟨rfl, rfl⟩,
        by show (0#u64).val ≤ _; rw [val_0u64]; omega⟩
  let I1 : ℕ → (U64 × U64 × Slice U64) → Prop := fun j p =>
    let d := xs.val.length - p.2.2.val.length
    p.2.2.val.length = j ∧ p.2.2.val = xs.val.drop d ∧ d ≤ xs.val.length ∧
    BorrowCol p.1 p.2.1 (∑ i ∈ Finset.range d, (xs.val.getD i default).val) ∧ p.2.1.val ≤ 2 * d
  let P1 : (U64 × U64) → Prop := fun p =>
    BorrowCol p.1 p.2 (∑ i ∈ Finset.range xs.val.length, (xs.val.getD i default).val) ∧
      p.2.val ≤ 2 * xs.val.length
  obtain ⟨⟨n1, k1⟩, hl1, bc1, hk1⟩ :=
    loop_spec (fun (n, k, s) => body1 n k s) I1 P1
      (by
        rintro j ⟨n, k, s⟩ ⟨hj, hs, hd, hb, hkb⟩
        dsimp only at hj hs hd hb hkb ⊢
        set d := xs.val.length - s.val.length
        have hs_le : s.val.length ≤ xs.val.length := by rw [hs, List.length_drop]; omega
        have getS : s.val.getD 0 default = xs.val.getD d default := by rw [hs, hgd_drop, Nat.add_zero]
        obtain ⟨n', k', hbody, hb', hk'⟩ := step1 n k s _ (by omega) (by omega) hb
        refine ⟨_, hbody, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]; omega
        · dsimp only; rw [slice_drop_val, hs, List.drop_drop, List.length_drop, val_1usize]
          congr 1; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]
          rw [show xs.val.length - (s.val.length - 1) = d + 1 by omega, Finset.sum_range_succ, ← getS]
          exact hb'
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]
          rw [show xs.val.length - (s.val.length - 1) = d + 1 by omega]
          omega)
      (by
        rintro ⟨n, k, s⟩ ⟨hj, hs, hd, hb, hkb⟩
        dsimp only at hj hs hd hb hkb ⊢
        rw [show xs.val.length - s.val.length = xs.val.length by omega] at hb hkb
        exact ⟨(n, k), done1 n k s hj, hb, hkb⟩)
      rem.val.length (nm, km, rem) ⟨rfl, hrem, hdm, bcm, hkm⟩
  exact ⟨nm, km, rem, n1, k1, hl8, hl1, bc1, hk1⟩

/-- **`Goldilocks::sum`** sums all slice elements in `FGL` using chunked one-pass borrow-counting
accumulation. -/
theorem sum_correct (xs : Slice goldilocks.Goldilocks) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.sum xs = .ok r ∧
      r.val < pGL ∧
      (r.val : FGL) = ∑ i ∈ Finset.range xs.val.length, ((xs.val.getD i default).val : FGL) := by
  have hge8 : ∀ (s : Slice U64), 8 ≤ s.val.length → Slice.len s ≥ 8#usize := fun s hs => by
    change 8 ≤ (Slice.len s).val; simp only [Slice.len_val, Slice.length]; exact hs
  have hlt8 : ∀ (s : Slice U64), s.val.length < 8 → ¬ Slice.len s ≥ 8#usize := fun s hs h => by
    change 8 ≤ (Slice.len s).val at h; simp only [Slice.len_val, Slice.length] at h; omega
  have vc : ∀ x : U64, (Std.U64.wrapping_shr x 1#u32).val = x.val / 2 := fun x => by
    rw [wshr_val x 1#u32 (by decide), val_1u32, pow_one]
  let I : ℕ → (Slice goldilocks.Goldilocks × U64) → Prop := fun j p =>
    let (s, acc) := p
    let d := xs.val.length - s.val.length
    (s.val.length + 1048575) / 1048576 = j ∧ s.val = xs.val.drop d ∧ d ≤ xs.val.length ∧
    acc.val < pGL ∧ (acc.val : FGL) = ∑ i ∈ Finset.range d, ((xs.val.getD i default).val : FGL)
  let P : U64 → Prop := fun acc =>
    acc.val < pGL ∧ (acc.val : FGL) = ∑ i ∈ Finset.range xs.val.length, ((xs.val.getD i default).val : FGL)
  unfold goldilocks.Goldilocks.sum goldilocks.Goldilocks.sum_loop0
  obtain ⟨r, hloop, hrc, hrv⟩ :=
    loop_spec (fun (xs1, acc1) => goldilocks.Goldilocks.sum_loop0.body xs1 acc1) I P
      (by
        rintro j ⟨s, acc⟩ ⟨hj, hs, hd, hacc, vacc⟩
        dsimp only at hj hs hd hacc vacc ⊢
        have hpos : 0 < s.val.length := by omega
        have hs_le : s.val.length ≤ xs.val.length := by rw [hs, List.length_drop]; omega
        set d := xs.val.length - s.val.length
        set cU : Usize := if Slice.len s > 1048576#usize then 1048576#usize else Slice.len s
        have hc_ok : (if Slice.len s > 1048576#usize then ok 1048576#usize else ok (Slice.len s)) = ok cU := by
          by_cases h : Slice.len s > 1048576#usize <;> simp [cU, h]
        have hc_val : cU.val = min s.val.length 1048576 := by
          by_cases h : Slice.len s > 1048576#usize
          · have hgt : 1048576 < s.val.length := by simpa [Slice.len_val, Slice.length] using h
            simp [cU, h, Nat.min_eq_right (le_of_lt hgt)]
          · have hle : s.val.length ≤ 1048576 := by
              have : ¬ 1048576 < s.val.length := by simpa [Slice.len_val, Slice.length] using h
              omega
            simp [cU, h, Nat.min_eq_left hle]
        have hc_le : cU.val ≤ s.val.length := by rw [hc_val]; exact Nat.min_le_left _ _
        have hc_max : cU.val ≤ 1048576 := by rw [hc_val]; exact Nat.min_le_right _ _
        obtain ⟨ch, hch, hch_val⟩ := slice_take_ok s cU hc_le
        have hch_len : ch.val.length = cU.val := by rw [hch_val, List.length_take]; exact Nat.min_eq_left hc_le
        obtain ⟨_, _, _, n1, k1, hla, hlb, bc1, hk1⟩ := sum_borrow_pass_spec
          goldilocks.Goldilocks.sum_loop0_loop0.body goldilocks.Goldilocks.sum_loop0_loop1.body
          (fun n k s' S h8 hk h => by
            unfold goldilocks.Goldilocks.sum_loop0_loop0.body
            simp only [hge8 s' h8, ↓reduceIte,
              slice_idx_k s' 0#usize 0 rfl (by omega), slice_idx_k s' 1#usize 1 rfl (by omega),
              slice_idx_k s' 2#usize 2 rfl (by omega), slice_idx_k s' 3#usize 3 rfl (by omega),
              slice_idx_k s' 4#usize 4 rfl (by omega), slice_idx_k s' 5#usize 5 rfl (by omega),
              slice_idx_k s' 6#usize 6 rfl (by omega), slice_idx_k s' 7#usize 7 rfl (by omega),
              slice_drop_ok s' 8#usize (by change 8 ≤ _; exact h8), lift, bind_ok, ite_ok_eq]
            exact ⟨_, _, rfl, borrow_step8 n k _ _ _ _ _ _ _ _ S _ rfl hk h⟩)
          (fun n k s' hlt => by unfold goldilocks.Goldilocks.sum_loop0_loop0.body; simp [hlt8 s' hlt])
          (fun n k s' S hp hk h => by
            unfold goldilocks.Goldilocks.sum_loop0_loop1.body
            simp only [slice_is_empty_eq, show s'.val.length ≠ 0 by omega, decide_false, Bool.false_eq_true,
              ↓reduceIte, slice_idx_k s' 0#usize 0 rfl (by omega),
              slice_drop_ok s' 1#usize (by change 1 ≤ _; omega), lift, bind_ok, ite_ok_eq]
            exact ⟨_, _, rfl, borrow_step1 n k _ S _ rfl hk h⟩)
          (fun n k s' h0 => by unfold goldilocks.Goldilocks.sum_loop0_loop1.body; simp [h0])
          ch (by omega)
        have vpos : (core.num.U64.wrapping_mul (Std.U64.wrapping_shr k1 1#u32) goldilocks.lanes.EPS).val =
            k1.val / 2 * epsGL := by
          rw [wmul, vc, eps_val]
          exact Nat.mod_eq_of_lt (by simp only [epsGL]; omega)
        obtain ⟨part, hpart, hpart_c, hpart_v⟩ := sub_raw_correct
          (core.num.U64.wrapping_mul (Std.U64.wrapping_shr k1 1#u32) goldilocks.lanes.EPS)
          (umod n1 goldilocks.P)
          (by rw [vpos]; simp only [pGL, epsGL]; omega)
          (by rw [umodP_val]; exact Nat.mod_lt _ pGL_pos)
        obtain ⟨acc1, hacc1, hacc1_c, hacc1_v⟩ := add_raw_correct acc part hacc hpart_c
        have hbody : goldilocks.Goldilocks.sum_loop0.body s acc = .ok (.cont (s.drop cU, acc1)) := by
          unfold goldilocks.Goldilocks.sum_loop0.body
          unfold goldilocks.Goldilocks.sum_loop0_loop0 goldilocks.Goldilocks.sum_loop0_loop1
          simp only at hla hlb
          simp only [slice_is_empty_eq, show s.val.length ≠ 0 by omega, decide_false, Bool.false_eq_true,
            ↓reduceIte, hc_ok, hch, hla, hlb, lift, remP, hpart, hacc1, slice_drop_ok s cU hc_le, bind_ok,
            uncurry_pair]
        have hdrop_len : (s.drop cU).val.length = s.val.length - cU.val := by rw [slice_drop_val, List.length_drop]
        have hd' : xs.val.length - (s.drop cU).val.length = d + cU.val := by rw [hdrop_len]; omega
        refine ⟨_, hbody, ?_, ?_, ?_, hacc1_c, ?_⟩
        · rw [hdrop_len, hc_val]; omega
        · rw [hd', slice_drop_val, hs, List.drop_drop]
        · rw [hd']; omega
        · rw [hd', hacc1_v, vacc, hpart_v, Finset.sum_range_add, vpos, umodP_val, Nat.cast_mul, cast_modGL]
          congr 1
          have hsum : (∑ x ∈ Finset.range cU.val, ((xs.val.getD (d + x) default).val : FGL)) =
              ((∑ i ∈ Finset.range ch.val.length, (ch.val.getD i default).val : ℕ) : FGL) := by
            rw [Nat.cast_sum, hch_len]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < cU.val := Finset.mem_range.mp hj
            have hgch : ch.val.getD j default = xs.val.getD (d + j) default := by
              rw [hch_val, hs]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte, List.getElem?_drop]
            rw [hgch]
          rw [hsum]
          have c1 := congrArg (Nat.cast (R := FGL)) bc1.2
          have t64 := two64_zmod
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at c1
          linear_combination -c1 - ((k1.val / 2 : ℕ) : FGL) * t64)
      (by
        rintro ⟨s, acc⟩ ⟨hj, hs, hd, hacc, vacc⟩
        dsimp only at hj hs hd hacc vacc ⊢
        have hs0 : s.val.length = 0 := by omega
        unfold goldilocks.Goldilocks.sum_loop0.body
        simp only [slice_is_empty_eq, hs0, decide_true, ↓reduceIte, bind_ok]
        exact ⟨acc, rfl, hacc, by rw [show xs.val.length - s.val.length = xs.val.length by omega] at vacc; exact vacc⟩)
      ((xs.val.length + 1048575) / 1048576) (xs, 0#u64)
      ⟨rfl, by simp, by omega, by decide, by simp⟩
  exact ⟨r, by rw [hloop, bind_ok], hrc, hrv⟩

/-! ## Polynomial evaluation (`eval_poly`) -/

/-- Mathematical polynomial evaluation `∑_{j < n} coeffs[j] * x^j` in `FGL`. -/
def polyEvalGL (coeffs : Slice goldilocks.Goldilocks) (x : FGL) : FGL :=
  ∑ j ∈ Finset.range coeffs.val.length, ((coeffs.val.getD j default).val : FGL) * x ^ j

/-- **`Goldilocks::eval_poly`** evaluates `∑_{j < n} coeffs[j] * x^j` in `FGL` via degree-4 Horner
accumulation, returning a canonical element without panicking or overflowing. -/
theorem eval_poly_correct (coeffs : Slice goldilocks.Goldilocks) (x : goldilocks.Goldilocks)
    (hc : ∀ i < coeffs.val.length, (coeffs.val.getD i default).val < pGL) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.eval_poly coeffs x = .ok r ∧
      r.val < pGL ∧ (r.val : FGL) = polyEvalGL coeffs (x.val : FGL) := by
  let xf : FGL := (x.val : FGL)
  unfold goldilocks.Goldilocks.eval_poly goldilocks.Goldilocks.eval_poly_loop0 goldilocks.Goldilocks.eval_poly_loop1
  obtain ⟨x2, hx2, _, vx2⟩ := square_raw_correct x
  obtain ⟨x3, hx3, _, vx3⟩ := mul_raw_correct x2 x
  obtain ⟨x4, hx4, _, vx4⟩ := square_raw_correct x2
  have fx2 : (x2.val : FGL) = xf ^ 2 := by rw [vx2]; ring
  have fx3 : (x3.val : FGL) = xf ^ 3 := by rw [vx3, fx2]; ring
  have fx4 : (x4.val : FGL) = xf ^ 4 := by rw [vx4, fx2]; ring
  set xs : Array U64 4#usize := Array.make 4#usize [x4, x3, x2, x]
  let I0 : ℕ → (U64 × Slice goldilocks.Goldilocks) → Prop := fun q s =>
    let (acc, rem) := s
    q = rem.val.length / 4 ∧ rem.val.length ≤ coeffs.val.length ∧ rem.val = coeffs.val.take rem.val.length ∧
    acc.val < pGL ∧ (acc.val : FGL) * xf ^ rem.val.length + polyEvalGL rem xf = polyEvalGL coeffs xf
  let P0 : (U64 × Slice goldilocks.Goldilocks) → Prop := fun s =>
    let (acc, rem) := s
    rem.val.length ≤ coeffs.val.length ∧ rem.val = coeffs.val.take rem.val.length ∧
    acc.val < pGL ∧ (acc.val : FGL) * xf ^ rem.val.length + polyEvalGL rem xf = polyEvalGL coeffs xf
  obtain ⟨⟨acc0, rem0⟩, hl0, hle0, htk0, hacc0, vacc0⟩ :=
    loop_spec (fun (acc1, rem1) => goldilocks.Goldilocks.eval_poly_loop0.body xs acc1 rem1) I0 P0
      (by
        rintro q ⟨acc, rem⟩ ⟨hq, hle, htk, hacc, vacc⟩
        have hlen4 : 4 ≤ rem.val.length := by omega
        have hge4 : Slice.len rem ≥ 4#usize := by change 4 ≤ (Slice.len rem).val; simp only [Slice.len_val, Slice.length]; exact hlen4
        set base : Usize := core.num.Usize.wrapping_sub (Slice.len rem) 4#usize
        have hbase : base.val = rem.val.length - 4 := by
          simp only [base]; rw [sub_usize_val (by simp only [Slice.len_val, Slice.length, val_4usize]; omega)]
          simp only [Slice.len_val, Slice.length, val_4usize]
        have hdrop := slice_drop_ok rem base (by rw [hbase]; omega)
        obtain ⟨rem1, htake, hrem1_val⟩ := slice_take_ok rem base (by rw [hbase]; omega)
        have hch_len : (rem.drop base).val.length = 4 := by rw [slice_drop_val, List.length_drop, hbase]; omega
        have hrem1_len : rem1.val.length = rem.val.length - 4 := by rw [hrem1_val, List.length_take, hbase]; omega
        have hch_get : ∀ j < 4, (rem.drop base).val.getD j default = rem.val.getD (base.val + j) default := fun j _ => by
          rw [slice_drop_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        have hc0 : ((rem.drop base).val.getD 0 default).val < pGL := by
          rw [hch_get 0 (by omega), htk]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show base.val + 0 < rem.val.length by omega, ↓reduceIte]
          exact hc _ (by omega)
        -- One Horner step folds four coefficients: acc * x^4 + c3 * x^3 + c2 * x^2 + c1 * x + c0.
        obtain ⟨acc1, hdot, hacc1_c, hdot_v⟩ := dot4_add_raw_correct
          (Array.make 4#usize [acc, (rem.drop base).val.getD 3 default,
            (rem.drop base).val.getD 2 default, (rem.drop base).val.getD 1 default])
          xs ((rem.drop base).val.getD 0 default) (le_of_lt hc0)
        have hacc1_v : (acc1.val : FGL) = (acc.val : FGL) * (x4.val : FGL) +
            (((rem.drop base).val.getD 3 default).val : FGL) * (x3.val : FGL) +
            (((rem.drop base).val.getD 2 default).val : FGL) * (x2.val : FGL) +
            (((rem.drop base).val.getD 1 default).val : FGL) * (x.val : FGL) +
            (((rem.drop base).val.getD 0 default).val : FGL) := hdot_v
        have hbody : goldilocks.Goldilocks.eval_poly_loop0.body xs acc rem = .ok (.cont (acc1, rem1)) := by
          unfold goldilocks.Goldilocks.eval_poly_loop0.body
          dsimp only
          simp only [hge4, ↓reduceIte, lift, bind_ok]
          rw [show core.num.Usize.wrapping_sub (Slice.len rem) 4#usize = base from rfl, hdrop, bind_ok,
            slice_idx_k (rem.drop base) 3#usize 3 rfl (by omega), bind_ok,
            slice_idx_k (rem.drop base) 2#usize 2 rfl (by omega), bind_ok,
            slice_idx_k (rem.drop base) 1#usize 1 rfl (by omega), bind_ok,
            slice_idx_k (rem.drop base) 0#usize 0 rfl (by omega), bind_ok,
            hdot, bind_ok, htake, bind_ok]
        refine ⟨(acc1, rem1), hbody, by omega, by omega, ?_, hacc1_c, ?_⟩
        · rw [hrem1_val, hbase, List.length_take, Nat.min_eq_left (by omega)]
          conv_lhs => arg 2; rw [htk]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        · rw [hacc1_v, fx4, fx3, fx2,
            hch_get 3 (by omega), hch_get 2 (by omega), hch_get 1 (by omega), hch_get 0 (by omega)]
          have hpoly_split : polyEvalGL rem xf = polyEvalGL rem1 xf +
              ((rem.val.getD base.val default).val : FGL) * xf ^ base.val +
              ((rem.val.getD (base.val + 1) default).val : FGL) * xf ^ (base.val + 1) +
              ((rem.val.getD (base.val + 2) default).val : FGL) * xf ^ (base.val + 2) +
              ((rem.val.getD (base.val + 3) default).val : FGL) * xf ^ (base.val + 3) := by
            unfold polyEvalGL
            rw [show rem.val.length = base.val + 4 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, hrem1_len, hbase]
            have hsum_eq : ∑ j ∈ Finset.range (rem.val.length - 4), ((rem.val.getD j default).val : FGL) * xf ^ j =
                ∑ j ∈ Finset.range (rem.val.length - 4), ((rem1.val.getD j default).val : FGL) * xf ^ j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj' : j < rem.val.length - 4 := Finset.mem_range.mp hj
              rw [hrem1_val, hbase]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte]
            rw [hsum_eq]
          rw [← vacc, hpoly_split, hrem1_len, ← hbase, show rem.val.length = base.val + 4 by omega]
          simp only [Nat.add_zero, pow_add]; ring)
      (by
        rintro ⟨acc, rem⟩ ⟨hq, hle, htk, hacc, vacc⟩
        have hlt : ¬ Slice.len rem ≥ 4#usize := by
          intro h; change 4 ≤ (Slice.len rem).val at h; simp only [Slice.len_val, Slice.length] at h; omega
        unfold goldilocks.Goldilocks.eval_poly_loop0.body
        simp only [hlt, ↓reduceIte]
        exact ⟨(acc, rem), rfl, hle, htk, hacc, vacc⟩)
      (coeffs.val.length / 4) (0#u64, coeffs) ⟨rfl, le_refl _, by simp, by decide, by simp⟩
  let I1 : ℕ → (U64 × Slice goldilocks.Goldilocks) → Prop := fun k s =>
    let (acc, rem) := s
    rem.val.length = k ∧ rem.val.length ≤ coeffs.val.length ∧ rem.val = coeffs.val.take rem.val.length ∧
    acc.val < pGL ∧ (acc.val : FGL) * xf ^ rem.val.length + polyEvalGL rem xf = polyEvalGL coeffs xf
  let P1 : U64 → Prop := fun r => r.val < pGL ∧ (r.val : FGL) = polyEvalGL coeffs xf
  obtain ⟨r, hl1, hrc, hrv⟩ :=
    loop_spec (fun (acc1, rem1) => goldilocks.Goldilocks.eval_poly_loop1.body x acc1 rem1) I1 P1
      (by
        rintro k ⟨acc, rem⟩ ⟨hk, hle, htk, hacc, vacc⟩
        have hpos : 0 < rem.val.length := by omega
        set last : Usize := core.num.Usize.wrapping_sub (Slice.len rem) 1#usize
        have hlast : last.val = k := by
          simp only [last]; rw [sub_usize_val (by simp only [Slice.len_val, Slice.length, val_1usize]; omega)]
          simp only [Slice.len_val, Slice.length, val_1usize]; omega
        obtain ⟨m, hm, hm_c, hm_v⟩ := mul_raw_correct acc x
        have hgl : (rem.val.getD k default).val < pGL := by
          rw [htk]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show k < rem.val.length by omega, ↓reduceIte]
          exact hc k (by omega)
        obtain ⟨acc1, hacc1, hacc1_c, hacc1_v⟩ := add_raw_correct m (rem.val.getD k default) hm_c hgl
        obtain ⟨rem1, htake, hrem1_val⟩ := slice_take_ok rem last (by rw [hlast]; omega)
        have hrem1_len : rem1.val.length = k := by rw [hrem1_val, List.length_take, hlast]; omega
        have hbody : goldilocks.Goldilocks.eval_poly_loop1.body x acc rem = .ok (.cont (acc1, rem1)) := by
          unfold goldilocks.Goldilocks.eval_poly_loop1.body
          dsimp only
          simp only [slice_is_empty_eq, show rem.val.length ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
          rw [show core.num.Usize.wrapping_sub (Slice.len rem) 1#usize = last from rfl,
            hm, bind_ok, slice_idx_k rem last k hlast (by omega), bind_ok, hacc1, bind_ok, htake, bind_ok]
        refine ⟨(acc1, rem1), hbody, hrem1_len, by omega, ?_, hacc1_c, ?_⟩
        · rw [hrem1_val, hlast, List.length_take, Nat.min_eq_left (by omega)]
          conv_lhs => arg 2; rw [htk]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        · rw [hrem1_len, hacc1_v, hm_v, ← vacc, hk]
          unfold polyEvalGL
          rw [hk, Finset.sum_range_succ, hrem1_len]
          have hsum_eq : ∑ j ∈ Finset.range k, ((rem1.val.getD j default).val : FGL) * xf ^ j =
              ∑ j ∈ Finset.range k, ((rem.val.getD j default).val : FGL) * xf ^ j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < k := Finset.mem_range.mp hj
            rw [hrem1_val, hlast]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte]
          rw [hsum_eq, pow_succ]; ring)
      (by
        rintro ⟨acc, rem⟩ ⟨hk, _, _, hacc, vacc⟩
        unfold goldilocks.Goldilocks.eval_poly_loop1.body
        simp only [slice_is_empty_eq, hk, decide_true, ↓reduceIte, bind_ok]
        exact ⟨acc, rfl, hacc, by simpa [polyEvalGL, hk] using vacc⟩)
      rem0.val.length (acc0, rem0) ⟨rfl, hle0, htk0, hacc0, vacc0⟩
  refine ⟨r, ?_, hrc, hrv⟩
  dsimp only [xs] at hl0
  simp only at hl0 hl1
  simp only [hx2, hx3, hx4, hl0, hl1, bind_ok, uncurry_pair]

/-! ## Batch inversion (`batch_inv`) -/

/-- **`Goldilocks::batch_inv`**: returns `true` iff `vals` is empty or (`scratch.len ≥ vals.len`
and every entry of `vals` is nonzero); on `false` `vals` is unchanged; on `true` every output
entry is canonical and equals the multiplicative inverse of the input entry in `FGL`. -/
theorem batch_inv_correct (vals scratch : Slice goldilocks.Goldilocks)
    (hv : ∀ i < vals.val.length, (vals.val.getD i default).val < pGL) :
    ∃ (okb : Bool) (vals' scratch' : Slice goldilocks.Goldilocks),
      goldilocks.Goldilocks.batch_inv vals scratch = .ok (okb, vals', scratch') ∧
      (okb = true ↔ vals.val.length = 0 ∨
        (vals.val.length ≤ scratch.val.length ∧ ∀ i < vals.val.length, (vals.val.getD i default).val ≠ 0)) ∧
      (okb = false → vals' = vals) ∧
      (okb = true → vals'.val.length = vals.val.length ∧
        ∀ i < vals.val.length,
          (vals'.val.getD i default).val < pGL ∧
          ((vals'.val.getD i default).val : FGL) * ((vals.val.getD i default).val : FGL) = 1) := by
  let N := vals.val.length
  let n : Usize := Slice.len vals
  have hn : n.val = N := by simp [n, N]
  unfold goldilocks.Goldilocks.batch_inv goldilocks.Goldilocks.batch_inv_loop0 goldilocks.Goldilocks.batch_inv_loop1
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
      let I0 : ℕ → (Slice goldilocks.Goldilocks × U64 × Usize) → Prop := fun k s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ k = N - i.val ∧ sc.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range i.val, ((vals.val.getD m default).val : FGL) ∧
        ∀ m < i.val, (sc.val.getD m default).val < pGL ∧
          ((sc.val.getD m default).val : FGL) = ∏ t ∈ Finset.range m, ((vals.val.getD t default).val : FGL)
      let P0 : (Slice goldilocks.Goldilocks × U64) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range N, ((vals.val.getD m default).val : FGL) ∧
        ∀ m < N, (sc.val.getD m default).val < pGL ∧
          ((sc.val.getD m default).val : FGL) = ∏ t ∈ Finset.range m, ((vals.val.getD t default).val : FGL)
      obtain ⟨⟨sc2, acc⟩, hl0, hsc2_len, hacc, vacc, hpref⟩ :=
        loop_spec (fun x => goldilocks.Goldilocks.batch_inv_loop0.body vals n x.1 x.2.1 x.2.2) I0 P0
          (by
            rintro k ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hi : i < n := by change i.val < n.val; rw [hn]; omega
            have hiN : i.val < N := by omega
            obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i acc (by omega)
            obtain ⟨acc1, hmul, hacc1_c, hacc1_v⟩ := mul_raw_correct acc (vals.val.getD i.val default)
            have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
              add_usize_val (L := n) (by change i.val + 1 ≤ n.val; rw [hn]; omega)
            unfold goldilocks.Goldilocks.batch_inv_loop0.body
            simp only [hi, ↓reduceIte, hupd, slice_idx_ok vals i hiN, hmul, lift, bind_ok]
            refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hsc', List.length_set]; exact hsl,
              hacc1_c, by rw [hacc1_v, vacc, his, Finset.prod_range_succ], ?_⟩
            intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              exact ⟨hacc, vacc⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]
              exact hpref m (by omega))
          (by
            rintro ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hni : ¬ i < n := by change ¬ i.val < n.val; rw [hn]; omega
            have heq : i.val = N := by omega
            unfold goldilocks.Goldilocks.batch_inv_loop0.body
            simp only [hni, ↓reduceIte]
            exact ⟨(sc, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩)
          N (sc1, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, hsc1_len, by decide, by simp, fun m hm => by change m < 0 at hm; omega⟩
      change ∃ okb vals' scratch', (do
        let (scratch2, acc) ← loop (fun x => goldilocks.Goldilocks.batch_inv_loop0.body vals n x.1 x.2.1 x.2.2) (sc1, 1#u64, 0#usize)
        let o ← goldilocks.Goldilocks.try_inv acc
        match o with
        | none => ok (false, vals, bk scratch2)
        | some v =>
          let vals1 ← loop (fun x => goldilocks.Goldilocks.batch_inv_loop1.body scratch2 x.1 x.2.1 x.2.2) (vals, v, n)
          ok (true, vals1, bk scratch2)) = ok (okb, vals', scratch') ∧ _
      rw [hl0]; simp only [bind_ok]
      change ∃ okb vals' scratch', (do
        let o ← goldilocks.Goldilocks.try_inv acc
        match o with
        | none => ok (false, vals, bk sc2)
        | some v =>
          let vals1 ← loop (fun x => goldilocks.Goldilocks.batch_inv_loop1.body sc2 x.1 x.2.1 x.2.2) (vals, v, n)
          ok (true, vals1, bk sc2)) = ok (okb, vals', scratch') ∧ _
      have hzero_iff : acc.val = 0 ↔ ∃ i < N, (vals.val.getD i default).val = 0 := by
        constructor
        · intro hz
          have hF : (∏ m ∈ Finset.range N, ((vals.val.getD m default).val : FGL)) = 0 := by
            rw [← vacc, hz, Nat.cast_zero]
          obtain ⟨k, hk, hkf⟩ := prod_eq_zero_iffGL.mp hF
          exact ⟨k, hk, val_zeroGL (hv k hk) hkf⟩
        · rintro ⟨k, hk, hkz⟩
          have hF : (acc.val : FGL) = 0 := by
            rw [vacc]; exact prod_eq_zero_iffGL.mpr ⟨k, hk, by rw [hkz, Nat.cast_zero]⟩
          exact val_zeroGL hacc hF
      by_cases haz : acc.val = 0
      · rw [(try_inv_correct acc hacc).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        refine ⟨false, vals, bk sc2, rfl, ?_, fun _ => rfl, fun h => by cases h⟩
        constructor
        · intro h; cases h
        · rintro (he | ⟨_, hall⟩)
          · exact absurd he h0
          · exact absurd hkz (hall k hk)
      · obtain ⟨v, ev, bv, vv, -⟩ := (try_inv_correct acc hacc).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, (vals.val.getD i default).val ≠ 0 := fun i hi hiz =>
          haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice goldilocks.Goldilocks × U64 × Usize) → Prop := fun k s =>
          let (vs, inv, j) := s
          j.val = k ∧ j.val ≤ N ∧ vs.val.length = N ∧ inv.val < pGL ∧
          (inv.val : FGL) * (∏ m ∈ Finset.range j.val, ((vals.val.getD m default).val : FGL)) = 1 ∧
          (∀ m < j.val, vs.val.getD m default = vals.val.getD m default) ∧
          (∀ m, j.val ≤ m → m < N → (vs.val.getD m default).val < pGL ∧
            ((vs.val.getD m default).val : FGL) * ((vals.val.getD m default).val : FGL) = 1)
        let P1 : Slice goldilocks.Goldilocks → Prop := fun vs =>
          vs.val.length = N ∧ ∀ m < N, (vs.val.getD m default).val < pGL ∧
            ((vs.val.getD m default).val : FGL) * ((vals.val.getD m default).val : FGL) = 1
        obtain ⟨vals1, hl1, hv1_len, hv1_inv⟩ :=
          loop_spec (fun x => goldilocks.Goldilocks.batch_inv_loop1.body sc2 x.1 x.2.1 x.2.2) I1 P1
            (by
              rintro k ⟨vs, inv, j⟩ ⟨hj, hle, hvsl, hinv, vinv, hlo, hhi⟩
              have hpos : j > 0#usize := by change 0 < j.val; omega
              have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = k := by
                rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = k; omega
              have hkN : k < N := by omega
              have hcur_eq : vs.val.getD k default = vals.val.getD k default := hlo k (by omega)
              obtain ⟨_, vpk⟩ := hpref k hkN
              obtain ⟨val_k, hmk, hmk_c, hmk_v⟩ := mul_raw_correct (sc2.val.getD k default) inv
              obtain ⟨vs', hupd, hvs'⟩ := slice_update_ok vs (core.num.Usize.wrapping_sub j 1#usize) val_k (by rw [hj1]; omega)
              obtain ⟨inv1, hmi, hmi_c, hmi_v⟩ := mul_raw_correct inv (vs.val.getD k default)
              unfold goldilocks.Goldilocks.batch_inv_loop1.body
              simp only [hpos, ↓reduceIte, lift, bind_ok,
                slice_idx_k vs (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                slice_idx_k sc2 (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                hmk, hupd, hmi]
              have hprod_step : (∏ m ∈ Finset.range (k + 1), ((vals.val.getD m default).val : FGL)) =
                  (∏ m ∈ Finset.range k, ((vals.val.getD m default).val : FGL)) * ((vals.val.getD k default).val : FGL) :=
                Finset.prod_range_succ _ k
              rw [hj, hprod_step] at vinv
              refine ⟨_, rfl, hj1, by omega, by rw [hvs', List.length_set]; exact hvsl, hmi_c, ?_, ?_, ?_⟩
              · rw [hj1, hmi_v, hcur_eq]; linear_combination vinv
              · intro m hm; rw [hj1] at hm; rw [hvs', hj1]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ m by omega)]
                exact hlo m (by omega)
              · intro m hm hlt; rw [hj1] at hm; rw [hvs', hj1]
                by_cases hmk' : m = k
                · subst hmk'
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                  refine ⟨hmk_c, ?_⟩
                  rw [hmk_v, vpk]; linear_combination vinv
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk')]
                  exact hhi m (by omega) hlt)
            (by
              rintro ⟨vs, inv, j⟩ ⟨hj, _, hvsl, _, _, _, hhi⟩
              have hnpos : ¬ (j > 0#usize) := by change ¬ 0 < j.val; omega
              unfold goldilocks.Goldilocks.batch_inv_loop1.body
              simp only [hnpos, ↓reduceIte]
              exact ⟨vs, rfl, hvsl, fun m hm => hhi m (by omega) hm⟩)
            N (vals, v, n)
            ⟨hn, le_of_eq hn, rfl, bv, by rw [hn, ← vacc, mul_comm]; exact vv,
              fun _ _ => rfl, fun m hm hlt => by omega⟩
        dsimp only; rw [hl1, bind_ok]
        exact ⟨true, vals1, bk sc2, rfl, ⟨fun _ => Or.inr ⟨by omega, hall_nz⟩, fun _ => rfl⟩,
          (fun h => by cases h), fun _ => ⟨hv1_len, hv1_inv⟩⟩

/-- **`Goldilocks::batch_inv_into`**: writes inverses of `xs` into `out`, returning `true` iff
`out.len = xs.len` and every entry of `xs` is nonzero. -/
theorem batch_inv_into_correct (xs out : Slice goldilocks.Goldilocks)
    (hxs : ∀ i < xs.val.length, (xs.val.getD i default).val < pGL) :
    ∃ (okb : Bool) (out' : Slice goldilocks.Goldilocks),
      goldilocks.Goldilocks.batch_inv_into xs out = .ok (okb, out') ∧
      (okb = true ↔ out.val.length = xs.val.length ∧
        ∀ i < xs.val.length, (xs.val.getD i default).val ≠ 0) ∧
      (okb = true → out'.val.length = xs.val.length ∧
        ∀ i < xs.val.length,
          (out'.val.getD i default).val < pGL ∧
          ((out'.val.getD i default).val : FGL) * ((xs.val.getD i default).val : FGL) = 1) := by
  let N := xs.val.length
  let n : Usize := Slice.len xs
  have hn : n.val = N := by simp [n, N]
  unfold goldilocks.Goldilocks.batch_inv_into goldilocks.Goldilocks.batch_inv_into_loop0
    goldilocks.Goldilocks.batch_inv_into_loop1
  by_cases hne_len : (Slice.len out != Slice.len xs) = true
  · have hneq : out.val.length ≠ N := by
      intro e; exact bne_iff_ne.mp hne_len (UScalar.eq_of_val_eq (by simpa [Slice.len_val, Slice.length, N] using e))
    simp only [hne_len, ↓reduceIte]
    exact ⟨false, out, rfl, ⟨(fun h => by cases h), fun h => absurd h.1 hneq⟩, (fun h => by cases h)⟩
  · have heq_len : out.val.length = N := by
      have h : Slice.len out = Slice.len xs := by by_contra h'; exact hne_len (bne_iff_ne.mpr h')
      have hv := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length, N] using hv
    simp only [hne_len, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : N = 0
    · have hn0 : n = 0#usize := UScalar.eq_of_val_eq (by rw [hn, h0]; rfl)
      simp only [show Slice.len xs = 0#usize from hn0, ↓reduceIte]
      exact ⟨true, out, rfl, ⟨fun _ => ⟨heq_len, fun i hi => by omega⟩, fun _ => rfl⟩,
        fun _ => ⟨heq_len, fun i hi => by omega⟩⟩
    · have hn0 : ¬ (Slice.len xs = 0#usize) := fun h =>
        h0 (by have := congrArg UScalar.val h; simp only [Slice.len_val, Slice.length] at this; exact this)
      simp only [hn0, ↓reduceIte]
      let I0 : ℕ → (Slice goldilocks.Goldilocks × U64 × Usize) → Prop := fun k s =>
        let (os, acc, i) := s
        i.val ≤ N ∧ k = N - i.val ∧ os.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range i.val, ((xs.val.getD m default).val : FGL) ∧
        ∀ m < i.val, (os.val.getD m default).val < pGL ∧
          ((os.val.getD m default).val : FGL) = ∏ t ∈ Finset.range m, ((xs.val.getD t default).val : FGL)
      let P0 : (Slice goldilocks.Goldilocks × U64) → Prop := fun s =>
        let (os, acc) := s
        os.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range N, ((xs.val.getD m default).val : FGL) ∧
        ∀ m < N, (os.val.getD m default).val < pGL ∧
          ((os.val.getD m default).val : FGL) = ∏ t ∈ Finset.range m, ((xs.val.getD t default).val : FGL)
      obtain ⟨⟨out1, acc⟩, hl0, hout1_len, hacc, vacc, hpref⟩ :=
        loop_spec (fun x => goldilocks.Goldilocks.batch_inv_into_loop0.body xs n x.1 x.2.1 x.2.2) I0 P0
          (by
            rintro k ⟨os, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hi : i < n := by change i.val < n.val; rw [hn]; omega
            have hiN : i.val < N := by omega
            obtain ⟨os', hupd, hos'⟩ := slice_update_ok os i acc (by omega)
            obtain ⟨acc1, hmul, hacc1_c, hacc1_v⟩ := mul_raw_correct acc (xs.val.getD i.val default)
            have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
              add_usize_val (L := n) (by change i.val + 1 ≤ n.val; rw [hn]; omega)
            unfold goldilocks.Goldilocks.batch_inv_into_loop0.body
            simp only [hi, ↓reduceIte, hupd, slice_idx_ok xs i hiN, hmul, lift, bind_ok]
            refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hos', List.length_set]; exact hsl,
              hacc1_c, by rw [hacc1_v, vacc, his, Finset.prod_range_succ], ?_⟩
            intro m hm; rw [his] at hm; rw [hos']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              exact ⟨hacc, vacc⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]
              exact hpref m (by omega))
          (by
            rintro ⟨os, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hni : ¬ i < n := by change ¬ i.val < n.val; rw [hn]; omega
            have heq : i.val = N := by omega
            unfold goldilocks.Goldilocks.batch_inv_into_loop0.body
            simp only [hni, ↓reduceIte]
            exact ⟨(os, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩)
          N (out, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, heq_len, by decide, by simp, fun m hm => by change m < 0 at hm; omega⟩
      change ∃ okb out', (do
        let (out1', acc') ← loop (fun x => goldilocks.Goldilocks.batch_inv_into_loop0.body xs n x.1 x.2.1 x.2.2) (out, 1#u64, 0#usize)
        let o ← goldilocks.Goldilocks.try_inv acc'
        match o with
        | none => ok (false, out1')
        | some v =>
          let out2 ← loop (fun x => goldilocks.Goldilocks.batch_inv_into_loop1.body xs x.1 x.2.1 x.2.2) (out1', v, n)
          ok (true, out2)) = ok (okb, out') ∧ _
      rw [hl0]; simp only [bind_ok]
      change ∃ okb out', (do
        let o ← goldilocks.Goldilocks.try_inv acc
        match o with
        | none => ok (false, out1)
        | some v =>
          let out2 ← loop (fun x => goldilocks.Goldilocks.batch_inv_into_loop1.body xs x.1 x.2.1 x.2.2) (out1, v, n)
          ok (true, out2)) = ok (okb, out') ∧ _
      have hzero_iff : acc.val = 0 ↔ ∃ i < N, (xs.val.getD i default).val = 0 := by
        constructor
        · intro hz
          have hF : (∏ m ∈ Finset.range N, ((xs.val.getD m default).val : FGL)) = 0 := by
            rw [← vacc, hz, Nat.cast_zero]
          obtain ⟨k, hk, hkf⟩ := prod_eq_zero_iffGL.mp hF
          exact ⟨k, hk, val_zeroGL (hxs k hk) hkf⟩
        · rintro ⟨k, hk, hkz⟩
          have hF : (acc.val : FGL) = 0 := by
            rw [vacc]; exact prod_eq_zero_iffGL.mpr ⟨k, hk, by rw [hkz, Nat.cast_zero]⟩
          exact val_zeroGL hacc hF
      by_cases haz : acc.val = 0
      · rw [(try_inv_correct acc hacc).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        exact ⟨false, out1, rfl, ⟨(fun h => by cases h), fun h => absurd hkz (h.2 k hk)⟩, (fun h => by cases h)⟩
      · obtain ⟨v, ev, bv, vv, -⟩ := (try_inv_correct acc hacc).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, (xs.val.getD i default).val ≠ 0 := fun i hi hiz =>
          haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice goldilocks.Goldilocks × U64 × Usize) → Prop := fun k s =>
          let (os, inv, j) := s
          j.val = k ∧ j.val ≤ N ∧ os.val.length = N ∧ inv.val < pGL ∧
          (inv.val : FGL) * (∏ m ∈ Finset.range j.val, ((xs.val.getD m default).val : FGL)) = 1 ∧
          (∀ m < j.val, (os.val.getD m default).val < pGL ∧
            ((os.val.getD m default).val : FGL) = ∏ t ∈ Finset.range m, ((xs.val.getD t default).val : FGL)) ∧
          (∀ m, j.val ≤ m → m < N → (os.val.getD m default).val < pGL ∧
            ((os.val.getD m default).val : FGL) * ((xs.val.getD m default).val : FGL) = 1)
        let P1 : Slice goldilocks.Goldilocks → Prop := fun os =>
          os.val.length = N ∧ ∀ m < N, (os.val.getD m default).val < pGL ∧
            ((os.val.getD m default).val : FGL) * ((xs.val.getD m default).val : FGL) = 1
        obtain ⟨out2, hl1, hout2_len, hout2_inv⟩ :=
          loop_spec (fun x => goldilocks.Goldilocks.batch_inv_into_loop1.body xs x.1 x.2.1 x.2.2) I1 P1
            (by
              rintro k ⟨os, inv, j⟩ ⟨hj, hle, hosl, hinv, vinv, hlo, hhi⟩
              have hpos : j > 0#usize := by change 0 < j.val; omega
              have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = k := by
                rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = k; omega
              have hkN : k < N := by omega
              obtain ⟨_, vpk⟩ := hlo k (by omega)
              obtain ⟨val_k, hmk, hmk_c, hmk_v⟩ := mul_raw_correct (os.val.getD k default) inv
              obtain ⟨os', hupd, hos'⟩ := slice_update_ok os (core.num.Usize.wrapping_sub j 1#usize) val_k (by rw [hj1]; omega)
              obtain ⟨inv1, hmi, hmi_c, hmi_v⟩ := mul_raw_correct inv (xs.val.getD k default)
              unfold goldilocks.Goldilocks.batch_inv_into_loop1.body
              simp only [hpos, ↓reduceIte, lift, bind_ok,
                slice_idx_k os (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                slice_idx_k xs (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                hmk, hupd, hmi]
              have hprod_step : (∏ m ∈ Finset.range (k + 1), ((xs.val.getD m default).val : FGL)) =
                  (∏ m ∈ Finset.range k, ((xs.val.getD m default).val : FGL)) * ((xs.val.getD k default).val : FGL) :=
                Finset.prod_range_succ _ k
              rw [hj, hprod_step] at vinv
              refine ⟨_, rfl, hj1, by omega, by rw [hos', List.length_set]; exact hosl, hmi_c, ?_, ?_, ?_⟩
              · rw [hj1, hmi_v]; linear_combination vinv
              · intro m hm; rw [hj1] at hm; rw [hos', hj1]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ m by omega)]
                exact hlo m (by omega)
              · intro m hm hlt; rw [hj1] at hm; rw [hos', hj1]
                by_cases hmk' : m = k
                · subst hmk'
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                  refine ⟨hmk_c, ?_⟩
                  rw [hmk_v, vpk]; linear_combination vinv
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk')]
                  exact hhi m (by omega) hlt)
            (by
              rintro ⟨os, inv, j⟩ ⟨hj, _, hosl, _, _, _, hhi⟩
              have hnpos : ¬ (j > 0#usize) := by change ¬ 0 < j.val; omega
              unfold goldilocks.Goldilocks.batch_inv_into_loop1.body
              simp only [hnpos, ↓reduceIte]
              exact ⟨os, rfl, hosl, fun m hm => hhi m (by omega) hm⟩)
            N (out1, v, n)
            ⟨hn, le_of_eq hn, hout1_len, bv, by rw [hn, ← vacc, mul_comm]; exact vv,
              fun m hm => hpref m (by omega), fun m hm hlt => by omega⟩
        dsimp only; rw [hl1, bind_ok]
        exact ⟨true, out2, rfl, ⟨fun _ => ⟨heq_len, hall_nz⟩, fun _ => rfl⟩,
          fun _ => ⟨hout2_len, hout2_inv⟩⟩

/-- **`Goldilocks::batch_inv_vartime`** (`batch_inv` with `try_inv_vartime` in place of
`try_inv`): returns `true` iff `vals` is empty or (`scratch.len ≥ vals.len` and every entry of
`vals` is nonzero); on `false` `vals` is unchanged; on `true` every output entry is canonical and
equals the multiplicative inverse of the input entry in `FGL`. -/
theorem batch_inv_vartime_correct (vals scratch : Slice goldilocks.Goldilocks)
    (hv : ∀ i < vals.val.length, (vals.val.getD i default).val < pGL) :
    ∃ (okb : Bool) (vals' scratch' : Slice goldilocks.Goldilocks),
      goldilocks.Goldilocks.batch_inv_vartime vals scratch = .ok (okb, vals', scratch') ∧
      (okb = true ↔ vals.val.length = 0 ∨
        (vals.val.length ≤ scratch.val.length ∧ ∀ i < vals.val.length, (vals.val.getD i default).val ≠ 0)) ∧
      (okb = false → vals' = vals) ∧
      (okb = true → vals'.val.length = vals.val.length ∧
        ∀ i < vals.val.length,
          (vals'.val.getD i default).val < pGL ∧
          ((vals'.val.getD i default).val : FGL) * ((vals.val.getD i default).val : FGL) = 1) := by
  let N := vals.val.length
  let n : Usize := Slice.len vals
  have hn : n.val = N := by simp [n, N]
  unfold goldilocks.Goldilocks.batch_inv_vartime goldilocks.Goldilocks.batch_inv_vartime_loop0 goldilocks.Goldilocks.batch_inv_vartime_loop1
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
      let I0 : ℕ → (Slice goldilocks.Goldilocks × U64 × Usize) → Prop := fun k s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ k = N - i.val ∧ sc.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range i.val, ((vals.val.getD m default).val : FGL) ∧
        ∀ m < i.val, (sc.val.getD m default).val < pGL ∧
          ((sc.val.getD m default).val : FGL) = ∏ t ∈ Finset.range m, ((vals.val.getD t default).val : FGL)
      let P0 : (Slice goldilocks.Goldilocks × U64) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range N, ((vals.val.getD m default).val : FGL) ∧
        ∀ m < N, (sc.val.getD m default).val < pGL ∧
          ((sc.val.getD m default).val : FGL) = ∏ t ∈ Finset.range m, ((vals.val.getD t default).val : FGL)
      obtain ⟨⟨sc2, acc⟩, hl0, hsc2_len, hacc, vacc, hpref⟩ :=
        loop_spec (fun x => goldilocks.Goldilocks.batch_inv_vartime_loop0.body vals n x.1 x.2.1 x.2.2) I0 P0
          (by
            rintro k ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hi : i < n := by change i.val < n.val; rw [hn]; omega
            have hiN : i.val < N := by omega
            obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i acc (by omega)
            obtain ⟨acc1, hmul, hacc1_c, hacc1_v⟩ := mul_raw_correct acc (vals.val.getD i.val default)
            have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
              add_usize_val (L := n) (by change i.val + 1 ≤ n.val; rw [hn]; omega)
            unfold goldilocks.Goldilocks.batch_inv_vartime_loop0.body
            simp only [hi, ↓reduceIte, hupd, slice_idx_ok vals i hiN, hmul, lift, bind_ok]
            refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hsc', List.length_set]; exact hsl,
              hacc1_c, by rw [hacc1_v, vacc, his, Finset.prod_range_succ], ?_⟩
            intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              exact ⟨hacc, vacc⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]
              exact hpref m (by omega))
          (by
            rintro ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hni : ¬ i < n := by change ¬ i.val < n.val; rw [hn]; omega
            have heq : i.val = N := by omega
            unfold goldilocks.Goldilocks.batch_inv_vartime_loop0.body
            simp only [hni, ↓reduceIte]
            exact ⟨(sc, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩)
          N (sc1, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, hsc1_len, by decide, by simp, fun m hm => by change m < 0 at hm; omega⟩
      change ∃ okb vals' scratch', (do
        let (scratch2, acc) ← loop (fun x => goldilocks.Goldilocks.batch_inv_vartime_loop0.body vals n x.1 x.2.1 x.2.2) (sc1, 1#u64, 0#usize)
        let o ← goldilocks.Goldilocks.try_inv_vartime acc
        match o with
        | none => ok (false, vals, bk scratch2)
        | some v =>
          let vals1 ← loop (fun x => goldilocks.Goldilocks.batch_inv_vartime_loop1.body scratch2 x.1 x.2.1 x.2.2) (vals, v, n)
          ok (true, vals1, bk scratch2)) = ok (okb, vals', scratch') ∧ _
      rw [hl0]; simp only [bind_ok]
      change ∃ okb vals' scratch', (do
        let o ← goldilocks.Goldilocks.try_inv_vartime acc
        match o with
        | none => ok (false, vals, bk sc2)
        | some v =>
          let vals1 ← loop (fun x => goldilocks.Goldilocks.batch_inv_vartime_loop1.body sc2 x.1 x.2.1 x.2.2) (vals, v, n)
          ok (true, vals1, bk sc2)) = ok (okb, vals', scratch') ∧ _
      have hzero_iff : acc.val = 0 ↔ ∃ i < N, (vals.val.getD i default).val = 0 := by
        constructor
        · intro hz
          have hF : (∏ m ∈ Finset.range N, ((vals.val.getD m default).val : FGL)) = 0 := by
            rw [← vacc, hz, Nat.cast_zero]
          obtain ⟨k, hk, hkf⟩ := prod_eq_zero_iffGL.mp hF
          exact ⟨k, hk, val_zeroGL (hv k hk) hkf⟩
        · rintro ⟨k, hk, hkz⟩
          have hF : (acc.val : FGL) = 0 := by
            rw [vacc]; exact prod_eq_zero_iffGL.mpr ⟨k, hk, by rw [hkz, Nat.cast_zero]⟩
          exact val_zeroGL hacc hF
      by_cases haz : acc.val = 0
      · rw [(try_inv_vartime_correct acc hacc).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        refine ⟨false, vals, bk sc2, rfl, ?_, fun _ => rfl, fun h => by cases h⟩
        constructor
        · intro h; cases h
        · rintro (he | ⟨_, hall⟩)
          · exact absurd he h0
          · exact absurd hkz (hall k hk)
      · obtain ⟨v, ev, bv, vv, -⟩ := (try_inv_vartime_correct acc hacc).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, (vals.val.getD i default).val ≠ 0 := fun i hi hiz =>
          haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice goldilocks.Goldilocks × U64 × Usize) → Prop := fun k s =>
          let (vs, inv, j) := s
          j.val = k ∧ j.val ≤ N ∧ vs.val.length = N ∧ inv.val < pGL ∧
          (inv.val : FGL) * (∏ m ∈ Finset.range j.val, ((vals.val.getD m default).val : FGL)) = 1 ∧
          (∀ m < j.val, vs.val.getD m default = vals.val.getD m default) ∧
          (∀ m, j.val ≤ m → m < N → (vs.val.getD m default).val < pGL ∧
            ((vs.val.getD m default).val : FGL) * ((vals.val.getD m default).val : FGL) = 1)
        let P1 : Slice goldilocks.Goldilocks → Prop := fun vs =>
          vs.val.length = N ∧ ∀ m < N, (vs.val.getD m default).val < pGL ∧
            ((vs.val.getD m default).val : FGL) * ((vals.val.getD m default).val : FGL) = 1
        obtain ⟨vals1, hl1, hv1_len, hv1_inv⟩ :=
          loop_spec (fun x => goldilocks.Goldilocks.batch_inv_vartime_loop1.body sc2 x.1 x.2.1 x.2.2) I1 P1
            (by
              rintro k ⟨vs, inv, j⟩ ⟨hj, hle, hvsl, hinv, vinv, hlo, hhi⟩
              have hpos : j > 0#usize := by change 0 < j.val; omega
              have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = k := by
                rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = k; omega
              have hkN : k < N := by omega
              have hcur_eq : vs.val.getD k default = vals.val.getD k default := hlo k (by omega)
              obtain ⟨_, vpk⟩ := hpref k hkN
              obtain ⟨val_k, hmk, hmk_c, hmk_v⟩ := mul_raw_correct (sc2.val.getD k default) inv
              obtain ⟨vs', hupd, hvs'⟩ := slice_update_ok vs (core.num.Usize.wrapping_sub j 1#usize) val_k (by rw [hj1]; omega)
              obtain ⟨inv1, hmi, hmi_c, hmi_v⟩ := mul_raw_correct inv (vs.val.getD k default)
              unfold goldilocks.Goldilocks.batch_inv_vartime_loop1.body
              simp only [hpos, ↓reduceIte, lift, bind_ok,
                slice_idx_k vs (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                slice_idx_k sc2 (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                hmk, hupd, hmi]
              have hprod_step : (∏ m ∈ Finset.range (k + 1), ((vals.val.getD m default).val : FGL)) =
                  (∏ m ∈ Finset.range k, ((vals.val.getD m default).val : FGL)) * ((vals.val.getD k default).val : FGL) :=
                Finset.prod_range_succ _ k
              rw [hj, hprod_step] at vinv
              refine ⟨_, rfl, hj1, by omega, by rw [hvs', List.length_set]; exact hvsl, hmi_c, ?_, ?_, ?_⟩
              · rw [hj1, hmi_v, hcur_eq]; linear_combination vinv
              · intro m hm; rw [hj1] at hm; rw [hvs', hj1]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ m by omega)]
                exact hlo m (by omega)
              · intro m hm hlt; rw [hj1] at hm; rw [hvs', hj1]
                by_cases hmk' : m = k
                · subst hmk'
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                  refine ⟨hmk_c, ?_⟩
                  rw [hmk_v, vpk]; linear_combination vinv
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk')]
                  exact hhi m (by omega) hlt)
            (by
              rintro ⟨vs, inv, j⟩ ⟨hj, _, hvsl, _, _, _, hhi⟩
              have hnpos : ¬ (j > 0#usize) := by change ¬ 0 < j.val; omega
              unfold goldilocks.Goldilocks.batch_inv_vartime_loop1.body
              simp only [hnpos, ↓reduceIte]
              exact ⟨vs, rfl, hvsl, fun m hm => hhi m (by omega) hm⟩)
            N (vals, v, n)
            ⟨hn, le_of_eq hn, rfl, bv, by rw [hn, ← vacc, mul_comm]; exact vv,
              fun _ _ => rfl, fun m hm hlt => by omega⟩
        dsimp only; rw [hl1, bind_ok]
        exact ⟨true, vals1, bk sc2, rfl, ⟨fun _ => Or.inr ⟨by omega, hall_nz⟩, fun _ => rfl⟩,
          (fun h => by cases h), fun _ => ⟨hv1_len, hv1_inv⟩⟩

/-! ## Little-endian byte codecs (`from_le_bytes`, `to_le_bytes`) -/

/-- **`Goldilocks::from_le_bytes`**: accepts an 8-byte little-endian encoding iff its `u64` value
is strictly below `pGL`. -/
theorem from_le_bytes_correct (b : Array U8 8#usize) :
    let v := core.num.U64.from_le_bytes b
    goldilocks.Goldilocks.from_le_bytes b = .ok (if v.val < pGL then some v else none) := by
  unfold goldilocks.Goldilocks.from_le_bytes
  simp only [lift, bind_ok]
  exact new_correct (core.num.U64.from_le_bytes b)

/-- **`Goldilocks::to_le_bytes`**: encodes a field element as the 8-byte little-endian `u64`. -/
theorem to_le_bytes_correct (x : goldilocks.Goldilocks) :
    goldilocks.Goldilocks.to_le_bytes x = .ok (core.num.U64.to_le_bytes x) := rfl

/-- `from_le_bytes ∘ to_le_bytes` is the identity on canonical `Goldilocks` elements. -/
theorem bytes_roundtrip (x : goldilocks.Goldilocks) (hx : x.val < pGL) :
    ∃ b : Array U8 8#usize, goldilocks.Goldilocks.to_le_bytes x = .ok b ∧
      goldilocks.Goldilocks.from_le_bytes b = .ok (some x) := by
  refine ⟨core.num.U64.to_le_bytes x, to_le_bytes_correct x, ?_⟩
  rw [from_le_bytes_correct, u64_bytes_roundtrip, ite_eq_left hx]

#print axioms pGL_prime
#print axioms add_raw_correct
#print axioms sub_raw_bounded
#print axioms mul_wide_correct
#print axioms square_wide_correct
#print axioms reduce_wide_correct
#print axioms reduce_wide_lazy_correct
#print axioms mul_raw_correct
#print axioms square_raw_correct
#print axioms mul_lazy_correct
#print axioms square_lazy_correct
#print axioms new_correct
#print axioms from_canonical_correct
#print axioms reduce_correct
#print axioms get_correct
#print axioms add_correct
#print axioms sub_correct
#print axioms neg_correct
#print axioms mul_correct
#print axioms square_correct
#print axioms pow_correct
#print axioms try_inv_correct
#print axioms try_inv_vartime_correct
#print axioms dot_product_correct
#print axioms sum_correct
#print axioms eval_poly_correct
#print axioms batch_inv_correct
#print axioms batch_inv_into_correct
#print axioms batch_inv_vartime_correct
#print axioms from_le_bytes_correct
#print axioms to_le_bytes_correct
#print axioms bytes_roundtrip

end SolmathFields.Correct.Goldilocks
