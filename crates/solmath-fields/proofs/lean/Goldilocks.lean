import Common
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.FieldTheory.Finite.Basic

/-! # `Goldilocks` computes in `ZMod (2^64 - 2^32 + 1)`

Every public operation on `goldilocks::Goldilocks` is proved overflow-free, panic-free,
canonical, and exact against `FGL = ZMod 18446744069414584321`, including primality of
`pGL = 2^64 - 2^32 + 1`, non-residue certificates for `W2 = 7` and `W5 = 3`, the fixed
72-operation addition-chain inverse `try_inv`, 4-pass `dot_product`, 2-pass `sum`,
degree-4 Horner `eval_poly`, `batch_inv`, and little-endian byte codecs. -/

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
theorem eps_val : goldilocks.EPS.val = epsGL := by unfold goldilocks.EPS; rfl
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

theorem and_eps_val (x : U64) : (x &&& goldilocks.EPS).val = x.val % 2 ^ 32 := by
  have he : goldilocks.EPS.bv = BitVec.ofNat 64 (2 ^ 32 - 1) := by unfold goldilocks.EPS; rfl
  change (x.bv &&& goldilocks.EPS.bv).toNat = x.bv.toNat % 2 ^ 32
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
  have ht1 : (core.num.U64.wrapping_mul hi goldilocks.EPS).val = hi.val * epsGL := by
    rw [wmul, eps_val, Nat.mod_eq_of_lt]
    have h1 : hi.val * epsGL ≤ (2 ^ 32 - 1) * epsGL := Nat.mul_le_mul_right epsGL (by omega)
    have h2 : (2 ^ 32 - 1) * epsGL < 2 ^ 64 := by decide
    exact lt_of_le_of_lt h1 h2
  have ht1_le : hi.val * epsGL ≤ pGL - 2 ^ 32 := by
    have h1 : hi.val * epsGL ≤ (2 ^ 32 - 1) * epsGL := Nat.mul_le_mul_right epsGL (by omega)
    have h2 : (2 ^ 32 - 1) * epsGL = pGL - 2 ^ 32 := by decide
    exact h2 ▸ h1
  have hc : (core.num.U64.wrapping_sub goldilocks.P (core.num.U64.wrapping_mul hi goldilocks.EPS)).val =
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
          (core.num.U64.wrapping_sub goldilocks.P (core.num.U64.wrapping_mul hi goldilocks.EPS))).val =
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

/-- `reduce_parts lo hi_lo hi_hi` reduces `lo + hi_lo * 2^64 + hi_hi * 2^96` modulo `pGL`
for any `lo : U64` and `hi_lo, hi_hi < 2^32`. -/
theorem reduce_parts_correct (lo hi_lo hi_hi : U64) (h1 : hi_lo.val < 2 ^ 32) (h2 : hi_hi.val < 2 ^ 32) :
    ∃ r : U64, goldilocks.reduce_parts lo hi_lo hi_hi = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (lo.val : FGL) + (hi_lo.val : FGL) * (epsGL : FGL) - (hi_hi.val : FGL) := by
  unfold goldilocks.reduce_parts
  simp only [lift, bind_ok]
  have hlo := u64v lo
  set t0 := core.num.U64.wrapping_sub lo hi_hi
  set t01 : U64 := if lo < hi_hi then core.num.U64.wrapping_sub t0 goldilocks.EPS else t0
  have ht01_ok : (if lo < hi_hi then ok (core.num.U64.wrapping_sub t0 goldilocks.EPS) else ok t0) =
      ok t01 := by
    by_cases h : lo < hi_hi <;> simp [t01, h]
  have ht01_zmod : (t01.val : FGL) = (lo.val : FGL) - (hi_hi.val : FGL) := by
    by_cases h : lo < hi_hi
    · have hlt : lo.val < hi_hi.val := h
      have ht0v : t0.val = 2 ^ 64 + lo.val - hi_hi.val := by
        show (core.num.U64.wrapping_sub lo hi_hi).val = _
        rw [wsub, Nat.mod_eq_of_lt (by omega)]; omega
      have hv : t01.val = pGL + lo.val - hi_hi.val := by
        simp only [t01, h, ↓reduceIte]
        rw [wsub, ht0v, eps_val]
        have heq : (2 ^ 64 + lo.val - hi_hi.val) + (2 ^ 64 - epsGL) =
            (pGL + lo.val - hi_hi.val) + 2 ^ 64 := by omgGL
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omgGL)]
      rw [hv]
      have hadd : (pGL + lo.val - hi_hi.val) + hi_hi.val = pGL + lo.val := by omgGL
      have hc : (((pGL + lo.val - hi_hi.val : ℕ) : FGL)) + (hi_hi.val : FGL) =
          (pGL : FGL) + (lo.val : FGL) := by
        rw [← Nat.cast_add, hadd, Nat.cast_add]
      rw [pGL_cast_zero, zero_add] at hc
      linear_combination hc
    · have hge : hi_hi.val ≤ lo.val := by change ¬ lo.val < hi_hi.val at h; omega
      have hv : t01.val = lo.val - hi_hi.val := by
        simp only [t01, h, ↓reduceIte]
        show (core.num.U64.wrapping_sub lo hi_hi).val = _
        rw [wsub]
        have heq : lo.val + (2 ^ 64 - hi_hi.val) = (lo.val - hi_hi.val) + 2 ^ 64 := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hv]
      have hadd : (lo.val - hi_hi.val) + hi_hi.val = lo.val := by omega
      have hc : (((lo.val - hi_hi.val : ℕ) : FGL)) + (hi_hi.val : FGL) = (lo.val : FGL) := by
        rw [← Nat.cast_add, hadd]
      linear_combination hc
  -- The remaining tail of reduce_parts is identical to reduce_lo_hi t01 hi_lo
  obtain ⟨r, hr, hrc, hrv⟩ := reduce_lo_hi_correct t01 hi_lo h1
  unfold goldilocks.reduce_lo_hi at hr
  simp only [lift, bind_ok] at hr
  refine ⟨r, ?_, hrc, ?_⟩
  · rw [ht01_ok, bind_ok]; exact hr
  · rw [hrv, ht01_zmod]; ring

theorem add_raw_correct (a b : U64) (ha : a.val < pGL) (hb : b.val < pGL) :
    ∃ r : U64, goldilocks.add_raw a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (a.val : FGL) + (b.val : FGL) := by
  unfold goldilocks.add_raw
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

theorem sub_raw_correct (a b : U64) (ha : a.val < pGL) (hb : b.val < pGL) :
    ∃ r : U64, goldilocks.sub_raw a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (a.val : FGL) - (b.val : FGL) := by
  unfold goldilocks.sub_raw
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
    refine ⟨_, rfl, by omgGL, ?_⟩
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
    refine ⟨_, rfl, by omgGL, ?_⟩
    rw [hv]
    have hadd : (a.val - b.val) + b.val = a.val := by omega
    have hc : (((a.val - b.val : ℕ) : FGL)) + (b.val : FGL) = (a.val : FGL) := by
      rw [← Nat.cast_add, hadd]
    linear_combination hc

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

/-- `mul_raw a b` computes exact canonical `(a * b) mod pGL` for all `a, b : U64`. -/
theorem mul_raw_correct (a b : U64) :
    ∃ r : U64, goldilocks.mul_raw a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (a.val : FGL) * (b.val : FGL) := by
  unfold goldilocks.mul_raw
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
  -- Exact natural values of the four 32x32 products
  have hp00_lt : a0 * b0 < 2 ^ 64 := mul32_lt_2p64 ha0 hb0
  have hp01_lt : a0 * b1 < 2 ^ 64 := mul32_lt_2p64 ha0 hb1
  have hp10_lt : a1 * b0 < 2 ^ 64 := mul32_lt_2p64 ha1 hb0
  have hp11_lt : a1 * b1 < 2 ^ 64 := mul32_lt_2p64 ha1 hb1
  set loU := core.num.U64.wrapping_mul a b
  set a0U := a &&& goldilocks.EPS
  set a1U := Std.U64.wrapping_shr a 32#u32
  set b0U := b &&& goldilocks.EPS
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
  have vp00 : p00U.val = a0 * b0 := by rw [wmul, va0, vb0, Nat.mod_eq_of_lt hp00_lt]
  have vp01 : p01U.val = a0 * b1 := by rw [wmul, va0, vb1, Nat.mod_eq_of_lt hp01_lt]
  have vp10 : p10U.val = a1 * b0 := by rw [wmul, va1, vb0, Nat.mod_eq_of_lt hp10_lt]
  have vp11 : p11U.val = a1 * b1 := by rw [wmul, va1, vb1, Nat.mod_eq_of_lt hp11_lt]
  set midU := core.num.U64.wrapping_add p01U p10U
  set hiU := core.num.U64.wrapping_add p11U (Std.U64.wrapping_shr midU 32#u32)
  set hi1U : U64 := if loU < p00U then core.num.U64.wrapping_add hiU 1#u64 else hiU
  set hi_hiU := Std.U64.wrapping_shr hi1U 32#u32
  set hi_hi1U : U64 := if midU < p01U then core.num.U64.wrapping_add hi_hiU 1#u64 else hi_hiU
  have hhi1_ok : (if loU < p00U then ok (core.num.U64.wrapping_add hiU 1#u64) else ok hiU) = ok hi1U := by
    by_cases h : loU < p00U <;> simp [hi1U, h]
  have hhihi1_ok : (if midU < p01U then ok (core.num.U64.wrapping_add hi_hiU 1#u64) else ok hi_hiU) = ok hi_hi1U := by
    by_cases h : midU < p01U <;> simp [hi_hi1U, h]
  -- Exact carry analysis
  set c_mid : ℕ := if midU < p01U then 1 else 0
  have hmid_val : midU.val + c_mid * 2 ^ 64 = a0 * b1 + a1 * b0 := by
    have hmw : midU.val = (a0 * b1 + a1 * b0) % 2 ^ 64 := by rw [wadd, vp01, vp10]
    by_cases h : midU < p01U
    · have hlt : midU.val < a0 * b1 := by rw [← vp01]; exact h
      simp only [c_mid, h, ↓reduceIte]; omega
    · have hge : a0 * b1 ≤ midU.val := by rw [← vp01]; change ¬ midU.val < p01U.val at h; omega
      simp only [c_mid, h, ↓reduceIte]; omega
  -- Note loU = (p00 + (mid % 2^32) * 2^32) % 2^64, so carry out of low 64 bits is exactly (loU < p00U)
  set c_lo : ℕ := if loU < p00U then 1 else 0
  have hlo_eq : loU.val + c_lo * 2 ^ 64 = a0 * b0 + (midU.val % 2 ^ 32) * 2 ^ 32 := by
    have hmod : loU.val = (a0 * b0 + (midU.val % 2 ^ 32) * 2 ^ 32) % 2 ^ 64 := by
      rw [vlo, ha_eq, hb_eq]
      have hexp : (a0 + a1 * 2 ^ 32) * (b0 + b1 * 2 ^ 32) =
          a0 * b0 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a1 * b1 * 2 ^ 64 := by ring
      rw [hexp, ← hmid_val]
      have hsplit : a0 * b0 + (midU.val + c_mid * 2 ^ 64) * 2 ^ 32 + a1 * b1 * 2 ^ 64 =
          a0 * b0 + (midU.val % 2 ^ 32) * 2 ^ 32 +
            (midU.val / 2 ^ 32 + c_mid * 2 ^ 32 + a1 * b1) * 2 ^ 64 := by
        have hm : midU.val = midU.val % 2 ^ 32 + (midU.val / 2 ^ 32) * 2 ^ 32 := by omega
        linarith
      rw [hsplit, Nat.add_mul_mod_self_right]
    have hsum_lt : a0 * b0 + (midU.val % 2 ^ 32) * 2 ^ 32 < 2 * 2 ^ 64 := by
      have : midU.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
      omega
    by_cases h : loU < p00U
    · have hlt : loU.val < a0 * b0 := by rw [← vp00]; exact h
      simp only [c_lo, h, ↓reduceIte]; omega
    · have hge : a0 * b0 ≤ loU.val := by rw [← vp00]; change ¬ loU.val < p00U.val at h; omega
      simp only [c_lo, h, ↓reduceIte]; omega
  -- hi1U does not wrap because a1*b1 <= (2^32-1)^2 = 2^64 - 2^33 + 1, mid/2^32 <= 2^32-1, c_lo <= 1
  have hmid_shr : (Std.U64.wrapping_shr midU 32#u32).val = midU.val / 2 ^ 32 := wshr_val midU 32#u32 (by decide)
  have hhi_sum_lt : a1 * b1 + midU.val / 2 ^ 32 + c_lo < 2 ^ 64 := by
    have h1 : a1 * b1 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : midU.val / 2 ^ 32 < 2 ^ 32 := by have := u64v midU; omega
    have h3 : c_lo ≤ 1 := by simp only [c_lo]; split_ifs <;> omega
    have h4 : (2 ^ 32 - 1) * (2 ^ 32 - 1) + 2 ^ 32 < 2 ^ 64 := by decide
    omega
  have vhiU : hiU.val = a1 * b1 + midU.val / 2 ^ 32 := by
    rw [wadd, vp11, hmid_shr, Nat.mod_eq_of_lt (by omega)]
  have vhi1U : hi1U.val = a1 * b1 + midU.val / 2 ^ 32 + c_lo := by
    by_cases h : loU < p00U
    · simp only [hi1U, c_lo, h, ↓reduceIte]
      rw [wadd, vhiU]; change (a1 * b1 + midU.val / 2 ^ 32 + 1) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by simp only [c_lo, h, ↓reduceIte] at hhi_sum_lt; omega)
    · simp only [hi1U, c_lo, h, ↓reduceIte, Nat.add_zero]; exact vhiU
  -- Exact bound on hi_hi1U < 2^32 (in fact a*b < 2^128 so total upper 64 bits < 2^64, hence hi_hi1 < 2^32!)
  have hhi_total : loU.val + (hi1U.val % 2 ^ 32) * 2 ^ 64 + (hi1U.val / 2 ^ 32 + c_mid) * 2 ^ 96 = a.val * b.val := by
    have h1 : hi1U.val = hi1U.val % 2 ^ 32 + (hi1U.val / 2 ^ 32) * 2 ^ 32 := by omega
    have h2 : midU.val = midU.val % 2 ^ 32 + (midU.val / 2 ^ 32) * 2 ^ 32 := by omega
    rw [ha_eq, hb_eq]
    nlinarith
  have hhihi_lt : hi1U.val / 2 ^ 32 + c_mid < 2 ^ 32 := by
    have hab : a.val * b.val < 2 ^ 128 := by
      have h1 := Nat.mul_lt_mul'' ha hb
      calc a.val * b.val < 2 ^ 64 * 2 ^ 64 := h1
        _ = 2 ^ 128 := by norm_num
    omega
  have vhihi1U : hi_hi1U.val = hi1U.val / 2 ^ 32 + c_mid := by
    have hshr : hi_hiU.val = hi1U.val / 2 ^ 32 := wshr_val hi1U 32#u32 (by decide)
    by_cases h : midU < p01U
    · simp only [hi_hi1U, c_mid, h, ↓reduceIte]
      rw [wadd, hshr]; change (hi1U.val / 2 ^ 32 + 1) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by simp only [c_mid, h, ↓reduceIte] at hhihi_lt; omega)
    · simp only [hi_hi1U, c_mid, h, ↓reduceIte, Nat.add_zero]; exact hshr
  set hi_loU := hi1U &&& goldilocks.EPS
  have vhilo : hi_loU.val = hi1U.val % 2 ^ 32 := and_eps_val hi1U
  have hhilo_lt : hi_loU.val < 2 ^ 32 := by rw [vhilo]; exact Nat.mod_lt _ (by positivity)
  have hhihi_lt' : hi_hi1U.val < 2 ^ 32 := by rw [vhihi1U]; exact hhihi_lt
  obtain ⟨r, hr, hrc, hrv⟩ := reduce_parts_correct loU hi_loU hi_hi1U hhilo_lt hhihi_lt'
  refine ⟨r, ?_, hrc, ?_⟩
  · rw [hhi1_ok, bind_ok, hhihi1_ok, bind_ok]; exact hr
  · rw [hrv, vhilo, vhihi1U]
    have hcast : ((a.val * b.val : ℕ) : FGL) =
        ((loU.val + (hi1U.val % 2 ^ 32) * 2 ^ 64 + (hi1U.val / 2 ^ 32 + c_mid) * 2 ^ 96 : ℕ) : FGL) := by
      rw [hhi_total]
    rw [Nat.cast_mul] at hcast
    rw [hcast]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [two64_zmod, two96_zmod]
    ring

/-- `square_raw a` computes exact canonical `a^2 mod pGL` for all `a : U64`. -/
theorem square_raw_correct (a : U64) :
    ∃ r : U64, goldilocks.square_raw a = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (a.val : FGL) * (a.val : FGL) := by
  unfold goldilocks.square_raw
  simp only [lift, bind_ok]
  have ha := u64v a
  set a0 := a.val % 2 ^ 32
  set a1 := a.val / 2 ^ 32
  have ha_eq : a.val = a0 + a1 * 2 ^ 32 := by omega
  have ha0 : a0 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  have ha1 : a1 < 2 ^ 32 := by omega
  have hp00_lt : a0 * a0 < 2 ^ 64 := mul32_lt_2p64 ha0 ha0
  have hp01_lt : a0 * a1 < 2 ^ 64 := mul32_lt_2p64 ha0 ha1
  have hp11_lt : a1 * a1 < 2 ^ 64 := mul32_lt_2p64 ha1 ha1
  set loU := core.num.U64.wrapping_mul a a
  set a0U := a &&& goldilocks.EPS
  set a1U := Std.U64.wrapping_shr a 32#u32
  set p00U := core.num.U64.wrapping_mul a0U a0U
  set p00_hiU := Std.U64.wrapping_shr p00U 32#u32
  set p01U := core.num.U64.wrapping_mul a0U a1U
  set p11U := core.num.U64.wrapping_mul a1U a1U
  set i1 := p01U &&& goldilocks.EPS
  set i2 := Std.U64.wrapping_shl i1 1#u32
  set mU := core.num.U64.wrapping_add p00_hiU i2
  set i3 := Std.U64.wrapping_shr p01U 32#u32
  set i4 := Std.U64.wrapping_shl i3 1#u32
  set i5 := core.num.U64.wrapping_add p11U i4
  set i6 := Std.U64.wrapping_shr mU 32#u32
  set hiU := core.num.U64.wrapping_add i5 i6
  set i7 := hiU &&& goldilocks.EPS
  set i8 := Std.U64.wrapping_shr hiU 32#u32
  have vlo : loU.val = (a.val * a.val) % 2 ^ 64 := wmul a a
  have va0 : a0U.val = a0 := and_eps_val a
  have va1 : a1U.val = a1 := wshr32_val a
  have vp00 : p00U.val = a0 * a0 := by rw [wmul, va0, Nat.mod_eq_of_lt hp00_lt]
  have vp00_hi : p00_hiU.val = (a0 * a0) / 2 ^ 32 := by rw [wshr32_val p00U, vp00]
  have vp01 : p01U.val = a0 * a1 := by rw [wmul, va0, va1, Nat.mod_eq_of_lt hp01_lt]
  have vp11 : p11U.val = a1 * a1 := by rw [wmul, va1, Nat.mod_eq_of_lt hp11_lt]
  have vi1 : i1.val = (a0 * a1) % 2 ^ 32 := by rw [and_eps_val, vp01]
  have vi2 : i2.val = ((a0 * a1) % 2 ^ 32) * 2 := by
    rw [wshl_val i1 1#u32 (by decide), vi1, val_1u32, pow_one]
    have : (a0 * a1) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
    exact Nat.mod_eq_of_lt (by omega)
  have vm : mU.val = (a0 * a0) / 2 ^ 32 + ((a0 * a1) % 2 ^ 32) * 2 := by
    rw [wadd, vp00_hi, vi2]
    have h1 : (a0 * a0) / 2 ^ 32 < 2 ^ 32 := by omega
    have h2 : (a0 * a1) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
    exact Nat.mod_eq_of_lt (by omega)
  have vi3 : i3.val = (a0 * a1) / 2 ^ 32 := by rw [wshr32_val p01U, vp01]
  have vi4 : i4.val = ((a0 * a1) / 2 ^ 32) * 2 := by
    rw [wshl_val i3 1#u32 (by decide), vi3, val_1u32, pow_one]
    have : (a0 * a1) / 2 ^ 32 < 2 ^ 32 := by omega
    exact Nat.mod_eq_of_lt (by omega)
  have vi6 : i6.val = mU.val / 2 ^ 32 := wshr32_val mU
  -- Exact decomposition of a * a = loU + hiU * 2^64
  have hhi_exact : a1 * a1 + ((a0 * a1) / 2 ^ 32) * 2 + mU.val / 2 ^ 32 = (a.val * a.val) / 2 ^ 64 := by
    have hdecomp : a.val * a.val =
        ((a0 * a0) % 2 ^ 32 + (mU.val % 2 ^ 32) * 2 ^ 32) +
          (a1 * a1 + ((a0 * a1) / 2 ^ 32) * 2 + mU.val / 2 ^ 32) * 2 ^ 64 := by
      have hm1 : mU.val = mU.val % 2 ^ 32 + (mU.val / 2 ^ 32) * 2 ^ 32 := by omega
      have h00 : a0 * a0 = (a0 * a0) % 2 ^ 32 + ((a0 * a0) / 2 ^ 32) * 2 ^ 32 := by omega
      have h01 : a0 * a1 = (a0 * a1) % 2 ^ 32 + ((a0 * a1) / 2 ^ 32) * 2 ^ 32 := by omega
      rw [ha_eq]
      nlinarith
    have hlow_lt : (a0 * a0) % 2 ^ 32 + (mU.val % 2 ^ 32) * 2 ^ 32 < 2 ^ 64 := by
      have h1 : (a0 * a0) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
      have h2 : mU.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
      omega
    omega
  have hhi_lt : a1 * a1 + ((a0 * a1) / 2 ^ 32) * 2 + mU.val / 2 ^ 32 < 2 ^ 64 := by
    rw [hhi_exact]
    have haa : a.val * a.val < 2 ^ 128 := by
      have h1 := Nat.mul_lt_mul'' ha ha
      calc a.val * a.val < 2 ^ 64 * 2 ^ 64 := h1
        _ = 2 ^ 128 := by norm_num
    omega
  have vi5 : i5.val = a1 * a1 + ((a0 * a1) / 2 ^ 32) * 2 := by
    rw [wadd, vp11, vi4, Nat.mod_eq_of_lt (by omega)]
  have vhi : hiU.val = (a.val * a.val) / 2 ^ 64 := by
    rw [wadd, vi5, vi6, Nat.mod_eq_of_lt (by omega)]; exact hhi_exact
  have vi7 : i7.val = hiU.val % 2 ^ 32 := and_eps_val hiU
  have vi8 : i8.val = hiU.val / 2 ^ 32 := wshr32_val hiU
  have hi7_lt : i7.val < 2 ^ 32 := by rw [vi7]; exact Nat.mod_lt _ (by positivity)
  have hi8_lt : i8.val < 2 ^ 32 := by rw [vi8]; have := u64v hiU; omega
  obtain ⟨r, hr, hrc, hrv⟩ := reduce_parts_correct loU i7 i8 hi7_lt hi8_lt
  refine ⟨r, hr, hrc, ?_⟩
  rw [hrv, vi7, vi8]
  have htotal : a.val * a.val = loU.val + (hiU.val % 2 ^ 32) * 2 ^ 64 + (hiU.val / 2 ^ 32) * 2 ^ 96 := by
    have h1 : hiU.val = hiU.val % 2 ^ 32 + (hiU.val / 2 ^ 32) * 2 ^ 32 := by omega
    have h2 : a.val * a.val = (a.val * a.val) % 2 ^ 64 + ((a.val * a.val) / 2 ^ 64) * 2 ^ 64 := by omega
    nlinarith
  have hcast : ((a.val * a.val : ℕ) : FGL) =
      ((loU.val + (hiU.val % 2 ^ 32) * 2 ^ 64 + (hiU.val / 2 ^ 32) * 2 ^ 96 : ℕ) : FGL) := by
    rw [htotal]
  rw [Nat.cast_mul] at hcast
  rw [hcast]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; rw [two64_zmod, two96_zmod]; ring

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

/-- `reduce_4limb s0 s1 s2 s3` reduces `s0 + s1 * 2^32 + s2 * 2^64 + s3 * 2^96` modulo `pGL`
whenever `s0, s1, s2, s3 < 2^56`. -/
theorem reduce_4limb_correct (s0 s1 s2 s3 : U64)
    (h0 : s0.val < 2 ^ 56) (h1 : s1.val < 2 ^ 56) (h2 : s2.val < 2 ^ 56) (h3 : s3.val < 2 ^ 56) :
    ∃ r : U64, goldilocks.reduce_4limb s0 s1 s2 s3 = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (s0.val : FGL) + (s1.val : FGL) * (2 ^ 32 : FGL) +
        (s2.val : FGL) * (2 ^ 64 : FGL) + (s3.val : FGL) * (2 ^ 96 : FGL) := by
  unfold goldilocks.reduce_4limb
  simp only [lift, bind_ok, remP]
  set i := Std.U64.wrapping_shr s0 32#u32
  set m1 := core.num.U64.wrapping_add s1 i
  set i1 := s0 &&& goldilocks.EPS
  set i2 := Std.U64.wrapping_shl m1 32#u32
  set lo := i1 ||| i2
  set i3 := Std.U64.wrapping_shr m1 32#u32
  set m2 := core.num.U64.wrapping_add s2 i3
  set hi_lo := m2 &&& goldilocks.EPS
  set i4 := Std.U64.wrapping_shr m2 32#u32
  set hi_hi := core.num.U64.wrapping_add s3 i4
  have vi : i.val = s0.val / 2 ^ 32 := wshr_val s0 32#u32 (by decide)
  have vm1 : m1.val = s1.val + s0.val / 2 ^ 32 := by rw [wadd, vi, Nat.mod_eq_of_lt (by omega)]
  have vi1 : i1.val = s0.val % 2 ^ 32 := and_eps_val s0
  have vi2 : i2.val = (m1.val % 2 ^ 32) * 2 ^ 32 := by
    rw [wshl32_val m1]
    have hmod : (m1.val * 2 ^ 32) % 2 ^ 64 = (m1.val % 2 ^ 32) * 2 ^ 32 := by
      have : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
      rw [this, Nat.mul_comm m1.val (2 ^ 32), Nat.mul_mod_mul_left, Nat.mul_comm]
    exact hmod
  have vlo : lo.val = s0.val % 2 ^ 32 + (m1.val % 2 ^ 32) * 2 ^ 32 := by
    rw [lor_lo_hi32_val i1 i2 (by rw [vi1]; exact Nat.mod_lt _ (by positivity))
      (by rw [vi2]; omega), vi1, vi2]
  have vi3 : i3.val = m1.val / 2 ^ 32 := wshr_val m1 32#u32 (by decide)
  have vm2 : m2.val = s2.val + m1.val / 2 ^ 32 := by rw [wadd, vi3, Nat.mod_eq_of_lt (by omega)]
  have vhilo : hi_lo.val = m2.val % 2 ^ 32 := and_eps_val m2
  have vi4 : i4.val = m2.val / 2 ^ 32 := wshr_val m2 32#u32 (by decide)
  have vhihi : hi_hi.val = s3.val + m2.val / 2 ^ 32 := by rw [wadd, vi4, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r0, hr0, hr0c, hr0v⟩ := reduce_lo_hi_correct lo hi_lo (by rw [vhilo]; exact Nat.mod_lt _ (by positivity))
  have hred_lt : (umod hi_hi goldilocks.P).val < pGL := by rw [umodP_val]; exact Nat.mod_lt _ pGL_pos
  obtain ⟨r, hr, hrc, hrv⟩ := sub_raw_correct r0 (umod hi_hi goldilocks.P) hr0c hred_lt
  refine ⟨r, ?_, hrc, ?_⟩
  · simp only [hr0, bind_ok]; exact hr
  · rw [hrv, hr0v, umodP_val, cast_modGL]
    have htotal : lo.val + hi_lo.val * 2 ^ 64 + hi_hi.val * 2 ^ 96 =
        s0.val + s1.val * 2 ^ 32 + s2.val * 2 ^ 64 + s3.val * 2 ^ 96 := by
      have hs0 : s0.val = s0.val % 2 ^ 32 + (s0.val / 2 ^ 32) * 2 ^ 32 := by omega
      have hm1d : m1.val = m1.val % 2 ^ 32 + (m1.val / 2 ^ 32) * 2 ^ 32 := by omega
      have hm2d : m2.val = m2.val % 2 ^ 32 + (m2.val / 2 ^ 32) * 2 ^ 32 := by omega
      nlinarith
    have hcast : ((lo.val + hi_lo.val * 2 ^ 64 + hi_hi.val * 2 ^ 96 : ℕ) : FGL) =
        ((s0.val + s1.val * 2 ^ 32 + s2.val * 2 ^ 64 + s3.val * 2 ^ 96 : ℕ) : FGL) := by
      rw [htotal]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [two64_zmod, two96_zmod] at hcast ⊢
    linear_combination hcast

/-- `finish_4pass` recovers the exact 4-limb decomposition from wrapped sums `(r0, h1, r1, h2, r2, h3)`
when the true low-32 and high-32 sums `L0, H1, L1, H2, L2, H3` all stay below `2^54`. -/
theorem finish_4pass_correct (r0 h1 r1 h2 r2 h3 : U64) (L0 H1 L1 H2 L2 H3 : ℕ)
    (hL0 : L0 < 2 ^ 54) (hH1 : H1 < 2 ^ 54) (hL1 : L1 < 2 ^ 54)
    (hH2 : H2 < 2 ^ 54) (hL2 : L2 < 2 ^ 54) (hH3 : H3 < 2 ^ 54)
    (er0 : r0.val = (L0 + H1 * 2 ^ 32) % 2 ^ 64) (eh1 : h1.val = H1)
    (er1 : r1.val = (L1 + H2 * 2 ^ 32) % 2 ^ 64) (eh2 : h2.val = H2)
    (er2 : r2.val = (L2 + H3 * 2 ^ 32) % 2 ^ 64) (eh3 : h3.val = H3) :
    ∃ r : U64, goldilocks.finish_4pass r0 h1 r1 h2 r2 h3 = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = (L0 : FGL) + ((H1 + L1 : ℕ) : FGL) * (2 ^ 32 : FGL) +
        ((H2 + L2 : ℕ) : FGL) * (2 ^ 64 : FGL) + (H3 : FGL) * (2 ^ 96 : FGL) := by
  have hrec : ∀ (r h : U64) (L H : ℕ), L < 2 ^ 54 →
      r.val = (L + H * 2 ^ 32) % 2 ^ 64 → h.val = H →
      (core.num.U64.wrapping_sub r (Std.U64.wrapping_shl h 32#u32)).val = L := by
    intro r h L H hL er eh
    rw [wsub, wshl32_val, er, eh]
    have h1 : (L + H * 2 ^ 32) % 2 ^ 64 + (2 ^ 64 - (H * 2 ^ 32) % 2 ^ 64) ≡ L [MOD 2 ^ 64] := by
      have hm : (H * 2 ^ 32) % 2 ^ 64 ≤ 2 ^ 64 := le_of_lt (Nat.mod_lt _ (by positivity))
      have hmod1 : (L + H * 2 ^ 32) % 2 ^ 64 ≡ L + (H * 2 ^ 32) % 2 ^ 64 [MOD 2 ^ 64] := by
        simp [Nat.ModEq, Nat.add_mod]
      have hmod2 : (L + (H * 2 ^ 32) % 2 ^ 64) + (2 ^ 64 - (H * 2 ^ 32) % 2 ^ 64) = L + 2 ^ 64 := by omega
      calc (L + H * 2 ^ 32) % 2 ^ 64 + (2 ^ 64 - (H * 2 ^ 32) % 2 ^ 64)
          ≡ (L + (H * 2 ^ 32) % 2 ^ 64) + (2 ^ 64 - (H * 2 ^ 32) % 2 ^ 64) [MOD 2 ^ 64] :=
            Nat.ModEq.add_right _ hmod1
        _ = L + 2 ^ 64 := hmod2
        _ ≡ L [MOD 2 ^ 64] := by rw [Nat.ModEq, Nat.add_mod_right]
    rw [Nat.ModEq] at h1
    rw [Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega)] at h1
    exact h1
  unfold goldilocks.finish_4pass
  simp only [lift, bind_ok]
  have vs0 := hrec r0 h1 L0 H1 hL0 er0 eh1
  have vd1 := hrec r1 h2 L1 H2 hL1 er1 eh2
  have vd2 := hrec r2 h3 L2 H3 hL2 er2 eh3
  set s0 := core.num.U64.wrapping_sub r0 (Std.U64.wrapping_shl h1 32#u32)
  set s1 := core.num.U64.wrapping_add h1 (core.num.U64.wrapping_sub r1 (Std.U64.wrapping_shl h2 32#u32))
  set s2 := core.num.U64.wrapping_add h2 (core.num.U64.wrapping_sub r2 (Std.U64.wrapping_shl h3 32#u32))
  have vs1 : s1.val = H1 + L1 := by rw [wadd, eh1, vd1, Nat.mod_eq_of_lt (by omega)]
  have vs2 : s2.val = H2 + L2 := by rw [wadd, eh2, vd2, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r, hr, hrc, hrv⟩ := reduce_4limb_correct s0 s1 s2 h3
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨r, hr, hrc, ?_⟩
  rw [hrv, vs0, vs1, vs2, eh3]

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

/-- Single 32x32 product update step for the 4-pass accumulator `(r, h)`. -/
theorem pass_step_update (r h : U64) (L H x y : ℕ)
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hH : H + (x * y) / 2 ^ 32 < 2 ^ 64)
    (er : r.val = (L + H * 2 ^ 32) % 2 ^ 64) (eh : h.val = H)
    (xU yU : U64) (vx : xU.val = x) (vy : yU.val = y) :
    let p := core.num.U64.wrapping_mul xU yU
    let r' := core.num.U64.wrapping_add r p
    let h' := core.num.U64.wrapping_add h (Std.U64.wrapping_shr p 32#u32)
    r'.val = ((L + (x * y) % 2 ^ 32) + (H + (x * y) / 2 ^ 32) * 2 ^ 32) % 2 ^ 64 ∧
      h'.val = H + (x * y) / 2 ^ 32 := by
  have hxy : x * y < 2 ^ 64 := mul32_lt_2p64 hx hy
  have vp : (core.num.U64.wrapping_mul xU yU).val = x * y := by
    rw [wmul, vx, vy, Nat.mod_eq_of_lt hxy]
  have vshr : (Std.U64.wrapping_shr (core.num.U64.wrapping_mul xU yU) 32#u32).val = (x * y) / 2 ^ 32 := by
    rw [wshr32_val, vp]
  constructor
  · rw [wadd, er, vp, Nat.mod_add_mod]
    congr 1
    have hxy_d : x * y = (x * y) % 2 ^ 32 + ((x * y) / 2 ^ 32) * 2 ^ 32 := by omega
    linarith
  · rw [wadd, eh, vshr, Nat.mod_eq_of_lt hH]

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
        (if bit != 0#u64 then goldilocks.mul_raw acc base else ok acc) = .ok acc1 ∧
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

/-- `pow2_raw x k` squares `x` `k` times using the 2-wide unrolled loop, returning `x^(2^k)` in `FGL`. -/
theorem pow2_raw_correct (x : U64) (k : Usize) :
    ∃ r : U64, goldilocks.pow2_raw x k = .ok r ∧ (0 < k.val → r.val < pGL) ∧
      (r.val : FGL) = (x.val : FGL) ^ (2 ^ k.val) := by
  unfold goldilocks.pow2_raw goldilocks.pow2_raw_loop
  let I : ℕ → (U64 × Usize) → Prop := fun n s =>
    s.2.val / 2 = n ∧ s.2.val ≤ k.val ∧ (s.2.val < k.val → s.1.val < pGL) ∧
      (s.1.val : FGL) = (x.val : FGL) ^ (2 ^ (k.val - s.2.val))
  let P : (U64 × Usize) → Prop := fun s =>
    s.2.val < 2 ∧ s.2.val ≤ k.val ∧ (s.2.val < k.val → s.1.val < pGL) ∧
      (s.1.val : FGL) = (x.val : FGL) ^ (2 ^ (k.val - s.2.val))
  obtain ⟨⟨x1, k1⟩, hloop, hk1_lt, hk1_le, hx1_can, hx1_val⟩ :=
    loop_spec (fun (x1, k1) => goldilocks.pow2_raw_loop.body x1 k1) I P
      (by
        rintro n ⟨u, j⟩ ⟨hj, hle, hcan, hval⟩
        dsimp only at hj hle hcan hval ⊢
        have hge : j ≥ 2#usize := by change 2 ≤ j.val; omega
        unfold goldilocks.pow2_raw_loop.body
        obtain ⟨u1, hu1, _, vu1⟩ := square_raw_correct u
        obtain ⟨u2, hu2, cu2, vu2⟩ := square_raw_correct u1
        simp only [hge, ↓reduceIte, hu1, hu2, lift, bind_ok]
        have hsub : (core.num.Usize.wrapping_sub j 2#usize).val = j.val - 2 :=
          sub_usize_val (by change 2 ≤ j.val; omega)
        refine ⟨_, rfl, by dsimp only; rw [hsub]; omega, by dsimp only; rw [hsub]; omega,
          fun _ => cu2, ?_⟩
        dsimp only
        rw [vu2, vu1, hval, hsub]
        have heq : k.val - (j.val - 2) = (k.val - j.val) + 2 := by omega
        rw [heq, pow_add, pow_mul]; ring)
      (by
        rintro ⟨u, j⟩ ⟨hj, hle, hcan, hval⟩
        dsimp only at hj hle hcan hval ⊢
        have hlt : ¬ j ≥ 2#usize := by change ¬ 2 ≤ j.val; omega
        unfold goldilocks.pow2_raw_loop.body
        simp only [hlt, ↓reduceIte]
        exact ⟨(u, j), rfl, by dsimp only; omega, hle, hcan, hval⟩)
      (k.val / 2) (x, k) ⟨rfl, le_refl _, fun h => absurd h (lt_irrefl _), by simp⟩
  dsimp only at hk1_lt hk1_le hx1_can hx1_val
  rw [hloop, bind_ok]
  by_cases hne : (k1 != 0#usize) = true
  · have hk1_1 : k1.val = 1 := by
      have : k1.val ≠ 0 := fun hz => by
        have : k1 = 0#usize := UScalar.eq_of_val_eq hz
        simp [this] at hne
      omega
    obtain ⟨r, hr, hrc, hrv⟩ := square_raw_correct x1
    refine ⟨r, by simp only [uncurry_pair, hne, ↓reduceIte, hr], fun _ => hrc, ?_⟩
    rw [hrv, hx1_val, hk1_1, ← sq, ← pow_mul, ← pow_succ]
    have heq : k.val - 1 + 1 = k.val := by omega
    rw [heq]
  · have hk1_0 : k1.val = 0 := by simpa [bne_iff_ne] using hne
    refine ⟨x1, by simp only [uncurry_pair, hne, Bool.false_eq_true, ↓reduceIte], fun hpos => hx1_can (by omega), ?_⟩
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
    obtain ⟨s0, hs0, -, vs0⟩ := square_raw_correct a
    obtain ⟨a2, ha2, -, va2⟩ := mul_raw_correct s0 a
    obtain ⟨s1, hs1, -, vs1⟩ := square_raw_correct a2
    obtain ⟨a3, ha3, -, va3⟩ := mul_raw_correct s1 a
    obtain ⟨p3, hp3, -, vp3⟩ := pow2_raw_correct a3 3#usize
    obtain ⟨a6, ha6, -, va6⟩ := mul_raw_correct p3 a3
    obtain ⟨p6, hp6, -, vp6⟩ := pow2_raw_correct a6 6#usize
    obtain ⟨a12, ha12, -, va12⟩ := mul_raw_correct p6 a6
    obtain ⟨p12, hp12, -, vp12⟩ := pow2_raw_correct a12 12#usize
    obtain ⟨a24, ha24, -, va24⟩ := mul_raw_correct p12 a12
    obtain ⟨p24, hp24, -, vp24⟩ := pow2_raw_correct a24 6#usize
    obtain ⟨a30, ha30, -, va30⟩ := mul_raw_correct p24 a6
    obtain ⟨s30, hs30, -, vs30⟩ := square_raw_correct a30
    obtain ⟨a31, ha31, -, va31⟩ := mul_raw_correct s30 a
    obtain ⟨p32, hp32, -, vp32⟩ := pow2_raw_correct a31 32#usize
    obtain ⟨b, hb, -, vb⟩ := mul_raw_correct p32 a31
    obtain ⟨sb, hsb, -, vsb⟩ := square_raw_correct b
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

/-! ## 4-pass inner product (`dot_chunk`, `dot_product`) and 2-pass `sum` -/

/-- One 4-pass slice loop (4-wide body + 1-wide tail) accumulating `f(a[i]) * g(b[i])`. -/
theorem slice_pass_spec
    {α β : Type} [Inhabited α] [Inhabited β]
    (f : α → ℕ) (g : β → ℕ)
    (hf : ∀ x, f x < 2 ^ 32) (hg : ∀ y, g y < 2 ^ 32)
    (body4 : U64 → U64 → Slice α → Slice β → Result (ControlFlow (U64 × U64 × Slice α × Slice β) (U64 × U64 × Slice α × Slice β)))
    (body1 : U64 → U64 → Slice α → Slice β → Result (ControlFlow (U64 × U64 × Slice α × Slice β) (U64 × U64)))
    (step4 : ∀ (r h : U64) (pa : Slice α) (pb : Slice β) (L H : ℕ),
      4 ≤ pa.val.length → 4 ≤ pb.val.length →
      H + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) / 2 ^ 32 +
          (f (pa.val.getD 1 default) * g (pb.val.getD 1 default)) / 2 ^ 32 +
          (f (pa.val.getD 2 default) * g (pb.val.getD 2 default)) / 2 ^ 32 +
          (f (pa.val.getD 3 default) * g (pb.val.getD 3 default)) / 2 ^ 32 < 2 ^ 64 →
      r.val = (L + H * 2 ^ 32) % 2 ^ 64 → h.val = H →
      ∃ r' h' : U64, body4 r h pa pb = .ok (.cont (r', h', pa.drop 4#usize, pb.drop 4#usize)) ∧
        r'.val = ((L + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) % 2 ^ 32 +
                       (f (pa.val.getD 1 default) * g (pb.val.getD 1 default)) % 2 ^ 32 +
                       (f (pa.val.getD 2 default) * g (pb.val.getD 2 default)) % 2 ^ 32 +
                       (f (pa.val.getD 3 default) * g (pb.val.getD 3 default)) % 2 ^ 32) +
                  (H + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) / 2 ^ 32 +
                       (f (pa.val.getD 1 default) * g (pb.val.getD 1 default)) / 2 ^ 32 +
                       (f (pa.val.getD 2 default) * g (pb.val.getD 2 default)) / 2 ^ 32 +
                       (f (pa.val.getD 3 default) * g (pb.val.getD 3 default)) / 2 ^ 32) * 2 ^ 32) % 2 ^ 64 ∧
        h'.val = H + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) / 2 ^ 32 +
                     (f (pa.val.getD 1 default) * g (pb.val.getD 1 default)) / 2 ^ 32 +
                     (f (pa.val.getD 2 default) * g (pb.val.getD 2 default)) / 2 ^ 32 +
                     (f (pa.val.getD 3 default) * g (pb.val.getD 3 default)) / 2 ^ 32)
    (done4 : ∀ (r h : U64) (pa : Slice α) (pb : Slice β),
      min pa.val.length pb.val.length < 4 → body4 r h pa pb = .ok (.done (r, h, pa, pb)))
    (step1 : ∀ (r h : U64) (pa : Slice α) (pb : Slice β) (L H : ℕ),
      0 < pa.val.length → 0 < pb.val.length →
      H + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) / 2 ^ 32 < 2 ^ 64 →
      r.val = (L + H * 2 ^ 32) % 2 ^ 64 → h.val = H →
      ∃ r' h' : U64, body1 r h pa pb = .ok (.cont (r', h', pa.drop 1#usize, pb.drop 1#usize)) ∧
        r'.val = ((L + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) % 2 ^ 32) +
                  (H + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) / 2 ^ 32) * 2 ^ 32) % 2 ^ 64 ∧
        h'.val = H + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) / 2 ^ 32)
    (done1 : ∀ (r h : U64) (pa : Slice α) (pb : Slice β),
      min pa.val.length pb.val.length = 0 → body1 r h pa pb = .ok (.done (r, h)))
    (a : Slice α) (b : Slice β) (r0 h0 : U64) (L0 H0 : ℕ)
    (hlen : a.val.length = b.val.length)
    (hbound : H0 + a.val.length * 2 ^ 32 < 2 ^ 64)
    (er0 : r0.val = (L0 + H0 * 2 ^ 32) % 2 ^ 64) (eh0 : h0.val = H0) :
    ∃ (rm hm : U64) (pa : Slice α) (pb : Slice β) (r1 h1 : U64),
      loop (fun (r, h, pa, pb) => body4 r h pa pb) (r0, h0, a, b) = .ok (rm, hm, pa, pb) ∧
      loop (fun (r, h, pa, pb) => body1 r h pa pb) (rm, hm, pa, pb) = .ok (r1, h1) ∧
      r1.val = ((L0 + ∑ i ∈ Finset.range a.val.length, (f (a.val.getD i default) * g (b.val.getD i default)) % 2 ^ 32) +
                (H0 + ∑ i ∈ Finset.range a.val.length, (f (a.val.getD i default) * g (b.val.getD i default)) / 2 ^ 32) * 2 ^ 32) % 2 ^ 64 ∧
      h1.val = H0 + ∑ i ∈ Finset.range a.val.length, (f (a.val.getD i default) * g (b.val.getD i default)) / 2 ^ 32 := by
  let termL : ℕ → ℕ := fun i => (f (a.val.getD i default) * g (b.val.getD i default)) % 2 ^ 32
  let termH : ℕ → ℕ := fun i => (f (a.val.getD i default) * g (b.val.getD i default)) / 2 ^ 32
  have htermH_lt : ∀ i, termH i < 2 ^ 32 := fun i =>
    mul32_div_lt (hf (a.val.getD i default)) (hg (b.val.getD i default))
  have hsumH_le : ∀ d, ∑ i ∈ Finset.range d, termH i ≤ d * 2 ^ 32 := fun d => by
    calc ∑ i ∈ Finset.range d, termH i ≤ ∑ _i ∈ Finset.range d, 2 ^ 32 :=
          Finset.sum_le_sum fun i _ => le_of_lt (htermH_lt i)
      _ = d * 2 ^ 32 := by simp
  have hgd_drop : ∀ {γ : Type} [Inhabited γ] (l : List γ) (d j : ℕ),
      (l.drop d).getD j default = l.getD (d + j) default := by
    intro γ _ l d j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  -- Phase 1: 4-wide loop
  let I4 : ℕ → (U64 × U64 × Slice α × Slice β) → Prop := fun k s =>
    let d := a.val.length - s.2.2.1.val.length
    s.2.2.1.val.length / 4 = k ∧ s.2.2.1.val.length = s.2.2.2.val.length ∧
    s.2.2.1.val = a.val.drop d ∧ s.2.2.2.val = b.val.drop d ∧ d ≤ a.val.length ∧
    s.1.val = ((L0 + ∑ i ∈ Finset.range d, termL i) + (H0 + ∑ i ∈ Finset.range d, termH i) * 2 ^ 32) % 2 ^ 64 ∧
    s.2.1.val = H0 + ∑ i ∈ Finset.range d, termH i
  let P4 : (U64 × U64 × Slice α × Slice β) → Prop := fun s =>
    let d := a.val.length - s.2.2.1.val.length
    s.2.2.1.val.length < 4 ∧ s.2.2.1.val.length = s.2.2.2.val.length ∧
    s.2.2.1.val = a.val.drop d ∧ s.2.2.2.val = b.val.drop d ∧ d ≤ a.val.length ∧
    s.1.val = ((L0 + ∑ i ∈ Finset.range d, termL i) + (H0 + ∑ i ∈ Finset.range d, termH i) * 2 ^ 32) % 2 ^ 64 ∧
    s.2.1.val = H0 + ∑ i ∈ Finset.range d, termH i
  obtain ⟨⟨rm, hm, pa, pb⟩, hloop4, hlt4, hlen_m, hpa, hpb, hdm, erm, ehm⟩ :=
    loop_spec (fun (r, h, pa, pb) => body4 r h pa pb) I4 P4
      (by
        rintro k ⟨r, h, p1, p2⟩ ⟨hk, heq, hp1, hp2, hd, er, eh⟩
        dsimp only at hk heq hp1 hp2 hd er eh ⊢
        set d := a.val.length - p1.val.length
        have hp1_le : p1.val.length ≤ a.val.length := by rw [hp1, List.length_drop]; omega
        have hlen4 : 4 ≤ p1.val.length := by omega
        have getA : ∀ j, p1.val.getD j default = a.val.getD (d + j) default := fun j => by
          rw [hp1, hgd_drop]
        have getB : ∀ j, p2.val.getD j default = b.val.getD (d + j) default := fun j => by
          rw [hp2, hgd_drop]
        have hHb : H0 + (∑ i ∈ Finset.range d, termH i) + termH (d + 0) + termH (d + 1) + termH (d + 2) + termH (d + 3) < 2 ^ 64 := by
          have := hsumH_le d
          have := htermH_lt (d + 0); have := htermH_lt (d + 1)
          have := htermH_lt (d + 2); have := htermH_lt (d + 3)
          have : (d + 4) * 2 ^ 32 ≤ a.val.length * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨r', h', hbody, er', eh'⟩ := step4 r h p1 p2 (L0 + ∑ i ∈ Finset.range d, termL i)
          (H0 + ∑ i ∈ Finset.range d, termH i) hlen4 (by omega)
          (by simpa only [getA, getB] using hHb) er eh
        refine ⟨_, hbody, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [slice_drop_val, List.length_drop, val_4usize]; omega
        · dsimp only; rw [slice_drop_val, slice_drop_val, List.length_drop, List.length_drop, val_4usize]; omega
        · dsimp only; rw [slice_drop_val, hp1, List.drop_drop, List.length_drop, val_4usize]
          congr 1; omega
        · dsimp only; simp only [slice_drop_val, hp2, List.drop_drop, List.length_drop, val_4usize]
          congr 1; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_4usize]; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_4usize]
          rw [show a.val.length - (p1.val.length - 4) = d + 4 by omega, er']
          simp only [getA, getB, Finset.sum_range_succ, termL, termH, Nat.add_zero]
          congr 1; ring
        · dsimp only; rw [slice_drop_val, List.length_drop, val_4usize]
          rw [show a.val.length - (p1.val.length - 4) = d + 4 by omega, eh']
          simp only [getA, getB, Finset.sum_range_succ, termH, Nat.add_zero]
          ring)
      (by
        rintro ⟨r, h, p1, p2⟩ ⟨hk, heq, hp1, hp2, hd, er, eh⟩
        dsimp only [P4] at hk heq hp1 hp2 hd er eh ⊢
        exact ⟨_, done4 r h p1 p2 (by omega), by dsimp only; omega, heq, hp1, hp2, hd, er, eh⟩)
      (a.val.length / 4) (r0, h0, a, b)
      ⟨rfl, hlen, by simp, by simp, by omega, by simpa using er0, by simpa using eh0⟩
  -- Phase 2: 1-wide tail loop
  let I1 : ℕ → (U64 × U64 × Slice α × Slice β) → Prop := fun k s =>
    let d := a.val.length - s.2.2.1.val.length
    s.2.2.1.val.length = k ∧ s.2.2.1.val.length = s.2.2.2.val.length ∧
    s.2.2.1.val = a.val.drop d ∧ s.2.2.2.val = b.val.drop d ∧ d ≤ a.val.length ∧
    s.1.val = ((L0 + ∑ i ∈ Finset.range d, termL i) + (H0 + ∑ i ∈ Finset.range d, termH i) * 2 ^ 32) % 2 ^ 64 ∧
    s.2.1.val = H0 + ∑ i ∈ Finset.range d, termH i
  let P1 : (U64 × U64) → Prop := fun s =>
    s.1.val = ((L0 + ∑ i ∈ Finset.range a.val.length, termL i) +
      (H0 + ∑ i ∈ Finset.range a.val.length, termH i) * 2 ^ 32) % 2 ^ 64 ∧
    s.2.val = H0 + ∑ i ∈ Finset.range a.val.length, termH i
  obtain ⟨⟨r1, h1⟩, hloop1, er1, eh1⟩ :=
    loop_spec (fun (r, h, pa, pb) => body1 r h pa pb) I1 P1
      (by
        rintro k ⟨r, h, p1, p2⟩ ⟨hk, heq, hp1, hp2, hd, er, eh⟩
        dsimp only at hk heq hp1 hp2 hd er eh ⊢
        set d := a.val.length - p1.val.length
        have hp1_le : p1.val.length ≤ a.val.length := by rw [hp1, List.length_drop]; omega
        have getA : p1.val.getD 0 default = a.val.getD d default := by rw [hp1, hgd_drop, Nat.add_zero]
        have getB : p2.val.getD 0 default = b.val.getD d default := by rw [hp2, hgd_drop, Nat.add_zero]
        have hHb : H0 + (∑ i ∈ Finset.range d, termH i) + termH d < 2 ^ 64 := by
          have := hsumH_le d; have := htermH_lt d
          have : (d + 1) * 2 ^ 32 ≤ a.val.length * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨r', h', hbody, er', eh'⟩ := step1 r h p1 p2 (L0 + ∑ i ∈ Finset.range d, termL i)
          (H0 + ∑ i ∈ Finset.range d, termH i) (by omega) (by omega)
          (by simpa only [getA, getB] using hHb) er eh
        refine ⟨_, hbody, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]; omega
        · dsimp only; rw [slice_drop_val, slice_drop_val, List.length_drop, List.length_drop, val_1usize]; omega
        · dsimp only; rw [slice_drop_val, hp1, List.drop_drop, List.length_drop, val_1usize]
          congr 1; omega
        · dsimp only; simp only [slice_drop_val, hp2, List.drop_drop, List.length_drop, val_1usize]
          congr 1; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]
          rw [show a.val.length - (p1.val.length - 1) = d + 1 by omega, er']
          simp only [getA, getB, Finset.sum_range_succ, termL, termH]
          congr 1; ring
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]
          rw [show a.val.length - (p1.val.length - 1) = d + 1 by omega, eh']
          simp only [getA, getB, Finset.sum_range_succ, termH]
          ring)
      (by
        rintro ⟨r, h, p1, p2⟩ ⟨hk, heq, hp1, hp2, hd, er, eh⟩
        dsimp only at hk heq hp1 hp2 hd er eh ⊢
        have hd_eq : a.val.length - p1.val.length = a.val.length := by omega
        rw [hd_eq] at er eh
        exact ⟨(r, h), done1 r h p1 p2 (by omega), er, eh⟩)
      pa.val.length (rm, hm, pa, pb) ⟨rfl, hlen_m, hpa, hpb, hdm, erm, ehm⟩
  exact ⟨rm, hm, pa, pb, r1, h1, hloop4, hloop1, er1, eh1⟩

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
  have hstep4_gen : ∀ (f g : U64 → ℕ)
      (fU : U64 → U64) (gU : U64 → U64)
      (vf : ∀ x, (fU x).val = f x) (vg : ∀ y, (gU y).val = g y)
      (hf : ∀ x, f x < 2 ^ 32) (hg : ∀ y, g y < 2 ^ 32)
      (r h : U64) (pa pb : Slice U64) (L H : ℕ),
      4 ≤ pa.val.length → 4 ≤ pb.val.length →
      H + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) / 2 ^ 32 +
          (f (pa.val.getD 1 default) * g (pb.val.getD 1 default)) / 2 ^ 32 +
          (f (pa.val.getD 2 default) * g (pb.val.getD 2 default)) / 2 ^ 32 +
          (f (pa.val.getD 3 default) * g (pb.val.getD 3 default)) / 2 ^ 32 < 2 ^ 64 →
      r.val = (L + H * 2 ^ 32) % 2 ^ 64 → h.val = H →
      let p0 := core.num.U64.wrapping_mul (fU (pa.val.getD 0 default)) (gU (pb.val.getD 0 default))
      let r1 := core.num.U64.wrapping_add r p0
      let h1 := core.num.U64.wrapping_add h (Std.U64.wrapping_shr p0 32#u32)
      let p1 := core.num.U64.wrapping_mul (fU (pa.val.getD 1 default)) (gU (pb.val.getD 1 default))
      let r2 := core.num.U64.wrapping_add r1 p1
      let h2 := core.num.U64.wrapping_add h1 (Std.U64.wrapping_shr p1 32#u32)
      let p2 := core.num.U64.wrapping_mul (fU (pa.val.getD 2 default)) (gU (pb.val.getD 2 default))
      let r3 := core.num.U64.wrapping_add r2 p2
      let h3 := core.num.U64.wrapping_add h2 (Std.U64.wrapping_shr p2 32#u32)
      let p3 := core.num.U64.wrapping_mul (fU (pa.val.getD 3 default)) (gU (pb.val.getD 3 default))
      let r4 := core.num.U64.wrapping_add r3 p3
      let h4 := core.num.U64.wrapping_add h3 (Std.U64.wrapping_shr p3 32#u32)
      r4.val = ((L + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) % 2 ^ 32 +
                     (f (pa.val.getD 1 default) * g (pb.val.getD 1 default)) % 2 ^ 32 +
                     (f (pa.val.getD 2 default) * g (pb.val.getD 2 default)) % 2 ^ 32 +
                     (f (pa.val.getD 3 default) * g (pb.val.getD 3 default)) % 2 ^ 32) +
                (H + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) / 2 ^ 32 +
                     (f (pa.val.getD 1 default) * g (pb.val.getD 1 default)) / 2 ^ 32 +
                     (f (pa.val.getD 2 default) * g (pb.val.getD 2 default)) / 2 ^ 32 +
                     (f (pa.val.getD 3 default) * g (pb.val.getD 3 default)) / 2 ^ 32) * 2 ^ 32) % 2 ^ 64 ∧
      h4.val = H + (f (pa.val.getD 0 default) * g (pb.val.getD 0 default)) / 2 ^ 32 +
                   (f (pa.val.getD 1 default) * g (pb.val.getD 1 default)) / 2 ^ 32 +
                   (f (pa.val.getD 2 default) * g (pb.val.getD 2 default)) / 2 ^ 32 +
                   (f (pa.val.getD 3 default) * g (pb.val.getD 3 default)) / 2 ^ 32 := by
    intro f g fU gU vf vg hf hg r h pa pb L H _ _ hHb er eh
    have s0 := pass_step_update r h L H (f (pa.val.getD 0 default)) (g (pb.val.getD 0 default))
      (hf _) (hg _) (by omega) er eh _ _ (vf _) (vg _)
    have s1 := pass_step_update _ _ _ _ (f (pa.val.getD 1 default)) (g (pb.val.getD 1 default))
      (hf _) (hg _) (by omega) s0.1 s0.2 _ _ (vf _) (vg _)
    have s2 := pass_step_update _ _ _ _ (f (pa.val.getD 2 default)) (g (pb.val.getD 2 default))
      (hf _) (hg _) (by omega) s1.1 s1.2 _ _ (vf _) (vg _)
    exact pass_step_update _ _ _ _ (f (pa.val.getD 3 default)) (g (pb.val.getD 3 default))
      (hf _) (hg _) (by omega) s2.1 s2.2 _ _ (vf _) (vg _)
  have hge4 : ∀ (s : Slice U64), 4 ≤ s.val.length → Slice.len s ≥ 4#usize := fun s hs => by
    change 4 ≤ (Slice.len s).val; simp only [Slice.len_val, Slice.length]; exact hs
  have hdone4 : ∀ (pa pb : Slice U64), min pa.val.length pb.val.length < 4 →
      ¬ (Slice.len pa ≥ 4#usize ∧ Slice.len pb ≥ 4#usize) := by
    intro pa pb hlt ⟨ha, hb⟩
    change 4 ≤ (Slice.len pa).val at ha; simp only [Slice.len_val, Slice.length] at ha
    change 4 ≤ (Slice.len pb).val at hb; simp only [Slice.len_val, Slice.length] at hb
    omega
  -- Pass 0: lo * lo
  obtain ⟨_, _, _, _, r0, h1, hp0a, hp0b, er0, eh1⟩ := slice_pass_spec lo lo hlo_lt hlo_lt
    goldilocks.dot_chunk_loop0.body goldilocks.dot_chunk_loop1.body
    (fun r h pa pb L H ha hb hHb er eh => by
      unfold goldilocks.dot_chunk_loop0.body
      simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
        slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
        slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
        slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
        slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
        slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, bind_ok]
      exact ⟨_, _, rfl, hstep4_gen lo lo (fun x => UScalar.cast .U64 (UScalar.cast .U32 x))
        (fun x => UScalar.cast .U64 (UScalar.cast .U32 x)) cast32_64_val cast32_64_val
        hlo_lt hlo_lt r h pa pb L H ha hb hHb er eh⟩)
    (fun r h pa pb hlt => by
      unfold goldilocks.dot_chunk_loop0.body
      by_cases ca : Slice.len pa ≥ 4#usize
      · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩
        simp [ca, cb]
      · simp [ca])
    (fun r h pa pb L H ha hb hHb er eh => by
      unfold goldilocks.dot_chunk_loop1.body
      simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
        slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
        slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, bind_ok]
      exact ⟨_, _, rfl, pass_step_update r h L H (lo _) (lo _) (hlo_lt _) (hlo_lt _) hHb er eh
        _ _ (cast32_64_val _) (cast32_64_val _)⟩)
    (fun r h pa pb h0 => by
      unfold goldilocks.dot_chunk_loop1.body
      simp only [slice_is_empty_eq, bind_ok]
      rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
    a b 0#u64 0#u64 0 0 hlen (by omega) rfl rfl
  -- Pass 1: lo * hi
  obtain ⟨_, _, _, _, r1a, h2a, hp1a, hp1b, er1a, eh2a⟩ := slice_pass_spec lo hi hlo_lt hhi_lt
    goldilocks.dot_chunk_loop2.body goldilocks.dot_chunk_loop3.body
    (fun r h pa pb L H ha hb hHb er eh => by
      unfold goldilocks.dot_chunk_loop2.body
      simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
        slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
        slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
        slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
        slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
        slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, bind_ok]
      exact ⟨_, _, rfl, hstep4_gen lo hi (fun x => UScalar.cast .U64 (UScalar.cast .U32 x))
        (fun x => Std.U64.wrapping_shr x 32#u32) cast32_64_val wshr32_val
        hlo_lt hhi_lt r h pa pb L H ha hb hHb er eh⟩)
    (fun r h pa pb hlt => by
      unfold goldilocks.dot_chunk_loop2.body
      by_cases ca : Slice.len pa ≥ 4#usize
      · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩
        simp [ca, cb]
      · simp [ca])
    (fun r h pa pb L H ha hb hHb er eh => by
      unfold goldilocks.dot_chunk_loop3.body
      simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
        slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
        slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, bind_ok]
      exact ⟨_, _, rfl, pass_step_update r h L H (lo _) (hi _) (hlo_lt _) (hhi_lt _) hHb er eh
        _ _ (cast32_64_val _) (wshr32_val _)⟩)
    (fun r h pa pb h0 => by
      unfold goldilocks.dot_chunk_loop3.body
      simp only [slice_is_empty_eq, bind_ok]
      rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
    a b 0#u64 0#u64 0 0 hlen (by omega) rfl rfl
  -- Bound on H2a for Pass 2
  have hH2a_le : ∑ i ∈ Finset.range a.val.length, (lo (a.val.getD i default) * hi (b.val.getD i default)) / 2 ^ 32 ≤
      a.val.length * 2 ^ 32 := by
    calc _ ≤ ∑ _i ∈ Finset.range a.val.length, 2 ^ 32 :=
          Finset.sum_le_sum fun i _ => le_of_lt (mul32_div_lt (hlo_lt _) (hhi_lt _))
      _ = a.val.length * 2 ^ 32 := by simp
  -- Pass 2: hi * lo (added into r1a, h2a)
  obtain ⟨_, _, _, _, r1, h2, hp2a, hp2b, er1, eh2⟩ := slice_pass_spec hi lo hhi_lt hlo_lt
    goldilocks.dot_chunk_loop4.body goldilocks.dot_chunk_loop5.body
    (fun r h pa pb L H ha hb hHb er eh => by
      unfold goldilocks.dot_chunk_loop4.body
      simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
        slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
        slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
        slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
        slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
        slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, bind_ok]
      exact ⟨_, _, rfl, hstep4_gen hi lo (fun x => Std.U64.wrapping_shr x 32#u32)
        (fun x => UScalar.cast .U64 (UScalar.cast .U32 x)) wshr32_val
        cast32_64_val hhi_lt hlo_lt r h pa pb L H ha hb hHb er eh⟩)
    (fun r h pa pb hlt => by
      unfold goldilocks.dot_chunk_loop4.body
      by_cases ca : Slice.len pa ≥ 4#usize
      · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩
        simp [ca, cb]
      · simp [ca])
    (fun r h pa pb L H ha hb hHb er eh => by
      unfold goldilocks.dot_chunk_loop5.body
      simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
        slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
        slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, bind_ok]
      exact ⟨_, _, rfl, pass_step_update r h L H (hi _) (lo _) (hhi_lt _) (hlo_lt _) hHb er eh
        _ _ (wshr32_val _) (cast32_64_val _)⟩)
    (fun r h pa pb h0 => by
      unfold goldilocks.dot_chunk_loop5.body
      simp only [slice_is_empty_eq, bind_ok]
      rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
    a b r1a h2a
    (0 + ∑ i ∈ Finset.range a.val.length, (lo (a.val.getD i default) * hi (b.val.getD i default)) % 2 ^ 32)
    (0 + ∑ i ∈ Finset.range a.val.length, (lo (a.val.getD i default) * hi (b.val.getD i default)) / 2 ^ 32)
    hlen (by omega) er1a eh2a
  -- Pass 3: hi * hi
  obtain ⟨_, _, _, _, r2, h3, hp3a, hp3b, er2, eh3⟩ := slice_pass_spec hi hi hhi_lt hhi_lt
    goldilocks.dot_chunk_loop6.body goldilocks.dot_chunk_loop7.body
    (fun r h pa pb L H ha hb hHb er eh => by
      unfold goldilocks.dot_chunk_loop6.body
      simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
        slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
        slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
        slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
        slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
        slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, bind_ok]
      exact ⟨_, _, rfl, hstep4_gen hi hi (fun x => Std.U64.wrapping_shr x 32#u32)
        (fun x => Std.U64.wrapping_shr x 32#u32) wshr32_val
        wshr32_val hhi_lt hhi_lt r h pa pb L H ha hb hHb er eh⟩)
    (fun r h pa pb hlt => by
      unfold goldilocks.dot_chunk_loop6.body
      by_cases ca : Slice.len pa ≥ 4#usize
      · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩
        simp [ca, cb]
      · simp [ca])
    (fun r h pa pb L H ha hb hHb er eh => by
      unfold goldilocks.dot_chunk_loop7.body
      simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte,
        slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
        slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
        slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, bind_ok]
      exact ⟨_, _, rfl, pass_step_update r h L H (hi _) (hi _) (hhi_lt _) (hhi_lt _) hHb er eh
        _ _ (wshr32_val _) (wshr32_val _)⟩)
    (fun r h pa pb h0 => by
      unfold goldilocks.dot_chunk_loop7.body
      simp only [slice_is_empty_eq, bind_ok]
      rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
    a b 0#u64 0#u64 0 0 hlen (by omega) rfl rfl
  -- Combine via finish_4pass
  have hsum_bd : ∀ (F : ℕ → ℕ), (∀ i, F i < 2 ^ 32) →
      ∑ i ∈ Finset.range a.val.length, F i < 2 ^ 52 := by
    intro F hF
    calc ∑ i ∈ Finset.range a.val.length, F i ≤ ∑ _i ∈ Finset.range a.val.length, (2 ^ 32 - 1) :=
          Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (hF i)
      _ = a.val.length * (2 ^ 32 - 1) := by simp
      _ < 2 ^ 52 := by omega
  have hdiv_lt : ∀ (f g : U64 → ℕ), (∀ x, f x < 2 ^ 32) → (∀ y, g y < 2 ^ 32) →
      ∀ i, (f (a.val.getD i default) * g (b.val.getD i default)) / 2 ^ 32 < 2 ^ 32 := fun f g hf hg i =>
    mul32_div_lt (hf _) (hg _)
  set L0 := ∑ i ∈ Finset.range a.val.length, (lo (a.val.getD i default) * lo (b.val.getD i default)) % 2 ^ 32
  set H1 := ∑ i ∈ Finset.range a.val.length, (lo (a.val.getD i default) * lo (b.val.getD i default)) / 2 ^ 32
  set L1 := (∑ i ∈ Finset.range a.val.length, (lo (a.val.getD i default) * hi (b.val.getD i default)) % 2 ^ 32) +
            (∑ i ∈ Finset.range a.val.length, (hi (a.val.getD i default) * lo (b.val.getD i default)) % 2 ^ 32)
  set H2 := (∑ i ∈ Finset.range a.val.length, (lo (a.val.getD i default) * hi (b.val.getD i default)) / 2 ^ 32) +
            (∑ i ∈ Finset.range a.val.length, (hi (a.val.getD i default) * lo (b.val.getD i default)) / 2 ^ 32)
  set L2 := ∑ i ∈ Finset.range a.val.length, (hi (a.val.getD i default) * hi (b.val.getD i default)) % 2 ^ 32
  set H3 := ∑ i ∈ Finset.range a.val.length, (hi (a.val.getD i default) * hi (b.val.getD i default)) / 2 ^ 32
  have bL0 : L0 < 2 ^ 54 := lt_trans (hsum_bd _ fun _ => Nat.mod_lt _ (by positivity)) (by decide)
  have bH1 : H1 < 2 ^ 54 := lt_trans (hsum_bd _ (hdiv_lt lo lo hlo_lt hlo_lt)) (by decide)
  have bL1 : L1 < 2 ^ 54 := by
    have h1 := hsum_bd (fun i => (lo (a.val.getD i default) * hi (b.val.getD i default)) % 2 ^ 32) (fun _ => Nat.mod_lt _ (by positivity))
    have h2 := hsum_bd (fun i => (hi (a.val.getD i default) * lo (b.val.getD i default)) % 2 ^ 32) (fun _ => Nat.mod_lt _ (by positivity))
    omega
  have bH2 : H2 < 2 ^ 54 := by
    have h1 := hsum_bd _ (hdiv_lt lo hi hlo_lt hhi_lt)
    have h2 := hsum_bd _ (hdiv_lt hi lo hhi_lt hlo_lt)
    omega
  have bL2 : L2 < 2 ^ 54 := lt_trans (hsum_bd _ fun _ => Nat.mod_lt _ (by positivity)) (by decide)
  have bH3 : H3 < 2 ^ 54 := lt_trans (hsum_bd _ (hdiv_lt hi hi hhi_lt hhi_lt)) (by decide)
  simp only [Nat.zero_add] at er0 eh1 er1 eh2 er2 eh3
  obtain ⟨r, hr, hrc, hrv⟩ := finish_4pass_correct r0 h1 r1 h2 r2 h3 L0 H1 L1 H2 L2 H3
    bL0 bH1 bL1 bH2 bL2 bH3 er0 eh1 er1 eh2 er2 eh3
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
    simp only [L0, H1, L1, H2, L2, H3, Nat.cast_add, Nat.cast_sum, Finset.sum_mul, add_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm := mul_split_zmod (a.val.getD i default).val (b.val.getD i default).val
    simp only [Nat.cast_add] at hm
    dsimp only [lo, hi]
    linear_combination hm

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

/-- Generic 3-element or 5-element 4-pass inner product step for `dot3_raw` and `dot5_raw`. -/
private theorem dotN_step {n : Usize} (a b : Array U64 n) (r0 h1 r1 h2 r2 h3 : U64) (i : Usize)
    (L0 H1 L1 H2 L2 H3 : ℕ) (_hi : i.val < n.val)
    (hH1 : H1 + 2 ^ 32 < 2 ^ 64) (hH2 : H2 + 2 * 2 ^ 32 < 2 ^ 64) (hH3 : H3 + 2 ^ 32 < 2 ^ 64)
    (er0 : r0.val = (L0 + H1 * 2 ^ 32) % 2 ^ 64) (eh1 : h1.val = H1)
    (er1 : r1.val = (L1 + H2 * 2 ^ 32) % 2 ^ 64) (eh2 : h2.val = H2)
    (er2 : r2.val = (L2 + H3 * 2 ^ 32) % 2 ^ 64) (eh3 : h3.val = H3) :
    let x := a.val.getD i.val default
    let y := b.val.getD i.val default
    let a0 := x &&& goldilocks.EPS
    let a1 := Std.U64.wrapping_shr x 32#u32
    let b0 := y &&& goldilocks.EPS
    let b1 := Std.U64.wrapping_shr y 32#u32
    let p00 := core.num.U64.wrapping_mul a0 b0
    let p01 := core.num.U64.wrapping_mul a0 b1
    let p10 := core.num.U64.wrapping_mul a1 b0
    let p11 := core.num.U64.wrapping_mul a1 b1
    let r0' := core.num.U64.wrapping_add r0 p00
    let h1' := core.num.U64.wrapping_add h1 (Std.U64.wrapping_shr p00 32#u32)
    let r1' := core.num.U64.wrapping_add (core.num.U64.wrapping_add r1 p01) p10
    let h2' := core.num.U64.wrapping_add (core.num.U64.wrapping_add h2 (Std.U64.wrapping_shr p01 32#u32))
      (Std.U64.wrapping_shr p10 32#u32)
    let r2' := core.num.U64.wrapping_add r2 p11
    let h3' := core.num.U64.wrapping_add h3 (Std.U64.wrapping_shr p11 32#u32)
    let x0 := x.val % 2 ^ 32; let x1 := x.val / 2 ^ 32
    let y0 := y.val % 2 ^ 32; let y1 := y.val / 2 ^ 32
    r0'.val = ((L0 + (x0 * y0) % 2 ^ 32) + (H1 + (x0 * y0) / 2 ^ 32) * 2 ^ 32) % 2 ^ 64 ∧
    h1'.val = H1 + (x0 * y0) / 2 ^ 32 ∧
    r1'.val = ((L1 + (x0 * y1) % 2 ^ 32 + (x1 * y0) % 2 ^ 32) +
      (H2 + (x0 * y1) / 2 ^ 32 + (x1 * y0) / 2 ^ 32) * 2 ^ 32) % 2 ^ 64 ∧
    h2'.val = H2 + (x0 * y1) / 2 ^ 32 + (x1 * y0) / 2 ^ 32 ∧
    r2'.val = ((L2 + (x1 * y1) % 2 ^ 32) + (H3 + (x1 * y1) / 2 ^ 32) * 2 ^ 32) % 2 ^ 64 ∧
    h3'.val = H3 + (x1 * y1) / 2 ^ 32 := by
  intro x y a0 a1 b0 b1 p00 p01 p10 p11 r0' h1' r1' h2' r2' h3' x0 x1 y0 y1
  have hx := u64v x; have hy := u64v y
  have hx0 : x0 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  have hx1 : x1 < 2 ^ 32 := by omega
  have hy0 : y0 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  have hy1 : y1 < 2 ^ 32 := by omega
  have va0 : a0.val = x0 := and_eps_val x
  have va1 : a1.val = x1 := wshr32_val x
  have vb0 : b0.val = y0 := and_eps_val y
  have vb1 : b1.val = y1 := wshr32_val y
  have d00 := mul32_div_lt hx0 hy0
  have d01 := mul32_div_lt hx0 hy1
  have d10 := mul32_div_lt hx1 hy0
  have d11 := mul32_div_lt hx1 hy1
  have s00 := pass_step_update r0 h1 L0 H1 x0 y0 hx0 hy0 (by omega) er0 eh1 a0 b0 va0 vb0
  have s01 := pass_step_update r1 h2 L1 H2 x0 y1 hx0 hy1 (by omega) er1 eh2 a0 b1 va0 vb1
  have s10 := pass_step_update _ _ _ _ x1 y0 hx1 hy0 (by omega) s01.1 s01.2 a1 b0 va1 vb0
  have s11 := pass_step_update r2 h3 L2 H3 x1 y1 hx1 hy1 (by omega) er2 eh3 a1 b1 va1 vb1
  exact ⟨s00.1, s00.2, s10.1, s10.2, s11.1, s11.2⟩

/-- `dot3_raw a b` computes the exact canonical 3-term inner product in `FGL`. -/
theorem dot3_raw_correct (a b : Array U64 3#usize) :
    ∃ r : U64, goldilocks.dot3_raw a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) =
        ((a.val.getD 0 default).val : FGL) * ((b.val.getD 0 default).val : FGL) +
        ((a.val.getD 1 default).val : FGL) * ((b.val.getD 1 default).val : FGL) +
        ((a.val.getD 2 default).val : FGL) * ((b.val.getD 2 default).val : FGL) := by
  let lo : U64 → ℕ := fun x => x.val % 2 ^ 32
  let hi : U64 → ℕ := fun x => x.val / 2 ^ 32
  let sL0 := fun m => ∑ j ∈ Finset.range m, (lo (a.val.getD j default) * lo (b.val.getD j default)) % 2 ^ 32
  let sH1 := fun m => ∑ j ∈ Finset.range m, (lo (a.val.getD j default) * lo (b.val.getD j default)) / 2 ^ 32
  let sL1 := fun m => ∑ j ∈ Finset.range m,
    ((lo (a.val.getD j default) * hi (b.val.getD j default)) % 2 ^ 32 +
     (hi (a.val.getD j default) * lo (b.val.getD j default)) % 2 ^ 32)
  let sH2 := fun m => ∑ j ∈ Finset.range m,
    ((lo (a.val.getD j default) * hi (b.val.getD j default)) / 2 ^ 32 +
     (hi (a.val.getD j default) * lo (b.val.getD j default)) / 2 ^ 32)
  let sL2 := fun m => ∑ j ∈ Finset.range m, (hi (a.val.getD j default) * hi (b.val.getD j default)) % 2 ^ 32
  let sH3 := fun m => ∑ j ∈ Finset.range m, (hi (a.val.getD j default) * hi (b.val.getD j default)) / 2 ^ 32
  have hbd1 : ∀ (F : ℕ → ℕ), (∀ j, F j < 2 ^ 32) → ∀ m ≤ 3, ∑ j ∈ Finset.range m, F j < 2 ^ 34 := by
    intro F hF m hm
    calc ∑ j ∈ Finset.range m, F j ≤ ∑ _j ∈ Finset.range m, (2 ^ 32 - 1) :=
          Finset.sum_le_sum fun j _ => Nat.le_pred_of_lt (hF j)
      _ = m * (2 ^ 32 - 1) := by simp
      _ < 2 ^ 34 := by omega
  have hbd2 : ∀ (F G : ℕ → ℕ), (∀ j, F j < 2 ^ 32) → (∀ j, G j < 2 ^ 32) →
      ∀ m ≤ 3, ∑ j ∈ Finset.range m, (F j + G j) < 2 ^ 35 := by
    intro F G hF hG m hm
    rw [Finset.sum_add_distrib]
    have h1 := hbd1 F hF m hm; have h2 := hbd1 G hG m hm; omega
  have hlo : ∀ x : U64, lo x < 2 ^ 32 := fun x => Nat.mod_lt _ (by positivity)
  have hhi : ∀ x : U64, hi x < 2 ^ 32 := fun x => by have := u64v x; change x.val / 2 ^ 32 < _; omega
  have hdiv : ∀ (f g : U64 → ℕ), (∀ x, f x < 2 ^ 32) → (∀ y, g y < 2 ^ 32) →
      ∀ j, (f (a.val.getD j default) * g (b.val.getD j default)) / 2 ^ 32 < 2 ^ 32 := fun f g hf hg j =>
    mul32_div_lt (hf _) (hg _)
  let I : ℕ → (U64 × U64 × U64 × U64 × U64 × U64 × Usize) → Prop := fun k s =>
    let (r0, h1, r1, h2, r2, h3, i) := s
    i.val ≤ 3 ∧ 3 - i.val = k ∧
    r0.val = (sL0 i.val + sH1 i.val * 2 ^ 32) % 2 ^ 64 ∧ h1.val = sH1 i.val ∧
    r1.val = (sL1 i.val + sH2 i.val * 2 ^ 32) % 2 ^ 64 ∧ h2.val = sH2 i.val ∧
    r2.val = (sL2 i.val + sH3 i.val * 2 ^ 32) % 2 ^ 64 ∧ h3.val = sH3 i.val
  let P : (U64 × U64 × U64 × U64 × U64 × U64) → Prop := fun s =>
    let (r0, h1, r1, h2, r2, h3) := s
    r0.val = (sL0 3 + sH1 3 * 2 ^ 32) % 2 ^ 64 ∧ h1.val = sH1 3 ∧
    r1.val = (sL1 3 + sH2 3 * 2 ^ 32) % 2 ^ 64 ∧ h2.val = sH2 3 ∧
    r2.val = (sL2 3 + sH3 3 * 2 ^ 32) % 2 ^ 64 ∧ h3.val = sH3 3
  unfold goldilocks.dot3_raw goldilocks.dot3_raw_loop
  obtain ⟨⟨r0, h1, r1, h2, r2, h3⟩, hloop, er0, eh1, er1, eh2, er2, eh3⟩ :=
    loop_spec (fun (r01, h11, r11, h21, r21, h31, i1) => goldilocks.dot3_raw_loop.body a b r01 h11 r11 h21 r21 h31 i1) I P
      (by
        rintro k ⟨r0, h1, r1, h2, r2, h3, i⟩ ⟨hle, hk, er0, eh1, er1, eh2, er2, eh3⟩
        have hilt : i < 3#usize := by change i.val < 3; omega
        have hi3 : i.val < 3 := by omega
        have hstep := dotN_step a b r0 h1 r1 h2 r2 h3 i (sL0 i.val) (sH1 i.val) (sL1 i.val) (sH2 i.val)
          (sL2 i.val) (sH3 i.val) hi3
          (by have : sH1 i.val < 2 ^ 34 := hbd1 _ (hdiv lo lo hlo hlo) i.val hle; omega)
          (by have : sH2 i.val < 2 ^ 35 := hbd2 _ _ (hdiv lo hi hlo hhi) (hdiv hi lo hhi hlo) i.val hle; omega)
          (by have : sH3 i.val < 2 ^ 34 := hbd1 _ (hdiv hi hi hhi hhi) i.val hle; omega)
          er0 eh1 er1 eh2 er2 eh3
        have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          add_usize_val (L := 3#usize) (by change i.val + 1 ≤ 3; omega)
        unfold goldilocks.dot3_raw_loop.body
        simp only [hilt, ↓reduceIte, idxD a i hi3, idxD b i hi3, lift, bind_ok]
        refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [his]; simp only [sL0, sH1, Finset.sum_range_succ]; exact hstep.1
        · rw [his]; simp only [sH1, Finset.sum_range_succ]; exact hstep.2.1
        · rw [his]; simp only [sL1, sH2, Finset.sum_range_succ]; rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hstep.2.2.1
        · rw [his]; simp only [sH2, Finset.sum_range_succ]; rw [← Nat.add_assoc]; exact hstep.2.2.2.1
        · rw [his]; simp only [sL2, sH3, Finset.sum_range_succ]; exact hstep.2.2.2.2.1
        · rw [his]; simp only [sH3, Finset.sum_range_succ]; exact hstep.2.2.2.2.2)
      (by
        rintro ⟨r0, h1, r1, h2, r2, h3, i⟩ ⟨hle, hk, er0, eh1, er1, eh2, er2, eh3⟩
        have hi3 : i.val = 3 := by omega
        have hng : ¬ i < 3#usize := by change ¬ i.val < 3; omega
        unfold goldilocks.dot3_raw_loop.body
        simp only [hng, ↓reduceIte]
        exact ⟨_, rfl, by rwa [hi3] at er0, by rwa [hi3] at eh1, by rwa [hi3] at er1,
          by rwa [hi3] at eh2, by rwa [hi3] at er2, by rwa [hi3] at eh3⟩)
      3 (0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#usize)
      ⟨by decide, rfl, by simp [sL0, sH1], by simp [sH1], by simp [sL1, sH2], by simp [sH2], by simp [sL2, sH3], by simp [sH3]⟩
  rw [hloop, bind_ok]
  obtain ⟨r, hr, hrc, hrv⟩ := finish_4pass_correct r0 h1 r1 h2 r2 h3 (sL0 3) (sH1 3) (sL1 3) (sH2 3) (sL2 3) (sH3 3)
    (lt_trans (hbd1 _ (fun _ => Nat.mod_lt _ (by positivity)) 3 (le_refl _)) (by decide))
    (lt_trans (hbd1 _ (hdiv lo lo hlo hlo) 3 (le_refl _)) (by decide))
    (lt_trans (hbd2 _ _ (fun _ => Nat.mod_lt _ (by positivity)) (fun _ => Nat.mod_lt _ (by positivity)) 3 (le_refl _)) (by decide))
    (lt_trans (hbd2 _ _ (hdiv lo hi hlo hhi) (hdiv hi lo hhi hlo) 3 (le_refl _)) (by decide))
    (lt_trans (hbd1 _ (fun _ => Nat.mod_lt _ (by positivity)) 3 (le_refl _)) (by decide))
    (lt_trans (hbd1 _ (hdiv hi hi hhi hhi) 3 (le_refl _)) (by decide))
    er0 eh1 er1 eh2 er2 eh3
  refine ⟨r, hr, hrc, ?_⟩
  rw [hrv]
  have hsum : (sL0 3 : FGL) + ((sH1 3 + sL1 3 : ℕ) : FGL) * (2 ^ 32 : FGL) +
      ((sH2 3 + sL2 3 : ℕ) : FGL) * (2 ^ 64 : FGL) + (sH3 3 : FGL) * (2 ^ 96 : FGL) =
      ∑ j ∈ Finset.range 3, ((a.val.getD j default).val : FGL) * ((b.val.getD j default).val : FGL) := by
    simp only [sL0, sH1, sL1, sH2, sL2, sH3, Nat.cast_add, Nat.cast_sum, Finset.sum_mul, add_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm := mul_split_zmod (a.val.getD j default).val (b.val.getD j default).val
    simp only [Nat.cast_add] at hm
    dsimp only [lo, hi]
    linear_combination hm
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- `dot5_raw a b` computes the exact canonical 5-term inner product in `FGL`. -/
theorem dot5_raw_correct (a b : Array U64 5#usize) :
    ∃ r : U64, goldilocks.dot5_raw a b = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) =
        ((a.val.getD 0 default).val : FGL) * ((b.val.getD 0 default).val : FGL) +
        ((a.val.getD 1 default).val : FGL) * ((b.val.getD 1 default).val : FGL) +
        ((a.val.getD 2 default).val : FGL) * ((b.val.getD 2 default).val : FGL) +
        ((a.val.getD 3 default).val : FGL) * ((b.val.getD 3 default).val : FGL) +
        ((a.val.getD 4 default).val : FGL) * ((b.val.getD 4 default).val : FGL) := by
  let lo : U64 → ℕ := fun x => x.val % 2 ^ 32
  let hi : U64 → ℕ := fun x => x.val / 2 ^ 32
  let sL0 := fun m => ∑ j ∈ Finset.range m, (lo (a.val.getD j default) * lo (b.val.getD j default)) % 2 ^ 32
  let sH1 := fun m => ∑ j ∈ Finset.range m, (lo (a.val.getD j default) * lo (b.val.getD j default)) / 2 ^ 32
  let sL1 := fun m => ∑ j ∈ Finset.range m,
    ((lo (a.val.getD j default) * hi (b.val.getD j default)) % 2 ^ 32 +
     (hi (a.val.getD j default) * lo (b.val.getD j default)) % 2 ^ 32)
  let sH2 := fun m => ∑ j ∈ Finset.range m,
    ((lo (a.val.getD j default) * hi (b.val.getD j default)) / 2 ^ 32 +
     (hi (a.val.getD j default) * lo (b.val.getD j default)) / 2 ^ 32)
  let sL2 := fun m => ∑ j ∈ Finset.range m, (hi (a.val.getD j default) * hi (b.val.getD j default)) % 2 ^ 32
  let sH3 := fun m => ∑ j ∈ Finset.range m, (hi (a.val.getD j default) * hi (b.val.getD j default)) / 2 ^ 32
  have hbd1 : ∀ (F : ℕ → ℕ), (∀ j, F j < 2 ^ 32) → ∀ m ≤ 5, ∑ j ∈ Finset.range m, F j < 2 ^ 35 := by
    intro F hF m hm
    calc ∑ j ∈ Finset.range m, F j ≤ ∑ _j ∈ Finset.range m, (2 ^ 32 - 1) :=
          Finset.sum_le_sum fun j _ => Nat.le_pred_of_lt (hF j)
      _ = m * (2 ^ 32 - 1) := by simp
      _ < 2 ^ 35 := by omega
  have hbd2 : ∀ (F G : ℕ → ℕ), (∀ j, F j < 2 ^ 32) → (∀ j, G j < 2 ^ 32) →
      ∀ m ≤ 5, ∑ j ∈ Finset.range m, (F j + G j) < 2 ^ 36 := by
    intro F G hF hG m hm
    rw [Finset.sum_add_distrib]
    have h1 := hbd1 F hF m hm; have h2 := hbd1 G hG m hm; omega
  have hlo : ∀ x : U64, lo x < 2 ^ 32 := fun x => Nat.mod_lt _ (by positivity)
  have hhi : ∀ x : U64, hi x < 2 ^ 32 := fun x => by have := u64v x; change x.val / 2 ^ 32 < _; omega
  have hdiv : ∀ (f g : U64 → ℕ), (∀ x, f x < 2 ^ 32) → (∀ y, g y < 2 ^ 32) →
      ∀ j, (f (a.val.getD j default) * g (b.val.getD j default)) / 2 ^ 32 < 2 ^ 32 := fun f g hf hg j =>
    mul32_div_lt (hf _) (hg _)
  let I : ℕ → (U64 × U64 × U64 × U64 × U64 × U64 × Usize) → Prop := fun k s =>
    let (r0, h1, r1, h2, r2, h3, i) := s
    i.val ≤ 5 ∧ 5 - i.val = k ∧
    r0.val = (sL0 i.val + sH1 i.val * 2 ^ 32) % 2 ^ 64 ∧ h1.val = sH1 i.val ∧
    r1.val = (sL1 i.val + sH2 i.val * 2 ^ 32) % 2 ^ 64 ∧ h2.val = sH2 i.val ∧
    r2.val = (sL2 i.val + sH3 i.val * 2 ^ 32) % 2 ^ 64 ∧ h3.val = sH3 i.val
  let P : (U64 × U64 × U64 × U64 × U64 × U64) → Prop := fun s =>
    let (r0, h1, r1, h2, r2, h3) := s
    r0.val = (sL0 5 + sH1 5 * 2 ^ 32) % 2 ^ 64 ∧ h1.val = sH1 5 ∧
    r1.val = (sL1 5 + sH2 5 * 2 ^ 32) % 2 ^ 64 ∧ h2.val = sH2 5 ∧
    r2.val = (sL2 5 + sH3 5 * 2 ^ 32) % 2 ^ 64 ∧ h3.val = sH3 5
  unfold goldilocks.dot5_raw goldilocks.dot5_raw_loop
  obtain ⟨⟨r0, h1, r1, h2, r2, h3⟩, hloop, er0, eh1, er1, eh2, er2, eh3⟩ :=
    loop_spec (fun (r01, h11, r11, h21, r21, h31, i1) => goldilocks.dot5_raw_loop.body a b r01 h11 r11 h21 r21 h31 i1) I P
      (by
        rintro k ⟨r0, h1, r1, h2, r2, h3, i⟩ ⟨hle, hk, er0, eh1, er1, eh2, er2, eh3⟩
        have hilt : i < 5#usize := by change i.val < 5; omega
        have hi5 : i.val < 5 := by omega
        have hstep := dotN_step a b r0 h1 r1 h2 r2 h3 i (sL0 i.val) (sH1 i.val) (sL1 i.val) (sH2 i.val)
          (sL2 i.val) (sH3 i.val) hi5
          (by have : sH1 i.val < 2 ^ 35 := hbd1 _ (hdiv lo lo hlo hlo) i.val hle; omega)
          (by have : sH2 i.val < 2 ^ 36 := hbd2 _ _ (hdiv lo hi hlo hhi) (hdiv hi lo hhi hlo) i.val hle; omega)
          (by have : sH3 i.val < 2 ^ 35 := hbd1 _ (hdiv hi hi hhi hhi) i.val hle; omega)
          er0 eh1 er1 eh2 er2 eh3
        have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          add_usize_val (L := 5#usize) (by change i.val + 1 ≤ 5; omega)
        unfold goldilocks.dot5_raw_loop.body
        simp only [hilt, ↓reduceIte, idxD a i hi5, idxD b i hi5, lift, bind_ok]
        refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [his]; simp only [sL0, sH1, Finset.sum_range_succ]; exact hstep.1
        · rw [his]; simp only [sH1, Finset.sum_range_succ]; exact hstep.2.1
        · rw [his]; simp only [sL1, sH2, Finset.sum_range_succ]; rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hstep.2.2.1
        · rw [his]; simp only [sH2, Finset.sum_range_succ]; rw [← Nat.add_assoc]; exact hstep.2.2.2.1
        · rw [his]; simp only [sL2, sH3, Finset.sum_range_succ]; exact hstep.2.2.2.2.1
        · rw [his]; simp only [sH3, Finset.sum_range_succ]; exact hstep.2.2.2.2.2)
      (by
        rintro ⟨r0, h1, r1, h2, r2, h3, i⟩ ⟨hle, hk, er0, eh1, er1, eh2, er2, eh3⟩
        have hi5 : i.val = 5 := by omega
        have hng : ¬ i < 5#usize := by change ¬ i.val < 5; omega
        unfold goldilocks.dot5_raw_loop.body
        simp only [hng, ↓reduceIte]
        exact ⟨_, rfl, by rwa [hi5] at er0, by rwa [hi5] at eh1, by rwa [hi5] at er1,
          by rwa [hi5] at eh2, by rwa [hi5] at er2, by rwa [hi5] at eh3⟩)
      5 (0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#usize)
      ⟨by decide, rfl, by simp [sL0, sH1], by simp [sH1], by simp [sL1, sH2], by simp [sH2], by simp [sL2, sH3], by simp [sH3]⟩
  rw [hloop, bind_ok]
  obtain ⟨r, hr, hrc, hrv⟩ := finish_4pass_correct r0 h1 r1 h2 r2 h3 (sL0 5) (sH1 5) (sL1 5) (sH2 5) (sL2 5) (sH3 5)
    (lt_trans (hbd1 _ (fun _ => Nat.mod_lt _ (by positivity)) 5 (le_refl _)) (by decide))
    (lt_trans (hbd1 _ (hdiv lo lo hlo hlo) 5 (le_refl _)) (by decide))
    (lt_trans (hbd2 _ _ (fun _ => Nat.mod_lt _ (by positivity)) (fun _ => Nat.mod_lt _ (by positivity)) 5 (le_refl _)) (by decide))
    (lt_trans (hbd2 _ _ (hdiv lo hi hlo hhi) (hdiv hi lo hhi hlo) 5 (le_refl _)) (by decide))
    (lt_trans (hbd1 _ (fun _ => Nat.mod_lt _ (by positivity)) 5 (le_refl _)) (by decide))
    (lt_trans (hbd1 _ (hdiv hi hi hhi hhi) 5 (le_refl _)) (by decide))
    er0 eh1 er1 eh2 er2 eh3
  refine ⟨r, hr, hrc, ?_⟩
  rw [hrv]
  have hsum : (sL0 5 : FGL) + ((sH1 5 + sL1 5 : ℕ) : FGL) * (2 ^ 32 : FGL) +
      ((sH2 5 + sL2 5 : ℕ) : FGL) * (2 ^ 64 : FGL) + (sH3 5 : FGL) * (2 ^ 96 : FGL) =
      ∑ j ∈ Finset.range 5, ((a.val.getD j default).val : FGL) * ((b.val.getD j default).val : FGL) := by
    simp only [sL0, sH1, sL1, sH2, sL2, sH3, Nat.cast_add, Nat.cast_sum, Finset.sum_mul, add_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm := mul_split_zmod (a.val.getD j default).val (b.val.getD j default).val
    simp only [Nat.cast_add] at hm
    dsimp only [lo, hi]
    linear_combination hm
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]

/-- One 8-wide + 1-wide accumulation pass over a slice of length `≤ 1_048_576`, summing `f(x)` with `f(x) < 2^32`. -/
private theorem sum_pass_spec
    (f : U64 → ℕ) (fU : U64 → U64) (_vf : ∀ x, (fU x).val = f x) (hf : ∀ x, f x < 2 ^ 32)
    (body8 : U64 → Slice U64 → Result (ControlFlow (U64 × Slice U64) (U64 × Slice U64)))
    (body1 : U64 → Slice U64 → Result (ControlFlow (U64 × Slice U64) U64))
    (step8 : ∀ (acc : U64) (s : Slice U64), 8 ≤ s.val.length →
      acc.val + f (s.val.getD 0 default) + f (s.val.getD 1 default) + f (s.val.getD 2 default) +
        f (s.val.getD 3 default) + f (s.val.getD 4 default) + f (s.val.getD 5 default) +
        f (s.val.getD 6 default) + f (s.val.getD 7 default) < 2 ^ 64 →
      ∃ acc' : U64, body8 acc s = .ok (.cont (acc', s.drop 8#usize)) ∧
        acc'.val = acc.val + f (s.val.getD 0 default) + f (s.val.getD 1 default) +
          f (s.val.getD 2 default) + f (s.val.getD 3 default) + f (s.val.getD 4 default) +
          f (s.val.getD 5 default) + f (s.val.getD 6 default) + f (s.val.getD 7 default))
    (done8 : ∀ (acc : U64) (s : Slice U64), s.val.length < 8 → body8 acc s = .ok (.done (acc, s)))
    (step1 : ∀ (acc : U64) (s : Slice U64), 0 < s.val.length →
      acc.val + f (s.val.getD 0 default) < 2 ^ 64 →
      ∃ acc' : U64, body1 acc s = .ok (.cont (acc', s.drop 1#usize)) ∧
        acc'.val = acc.val + f (s.val.getD 0 default))
    (done1 : ∀ (acc : U64) (s : Slice U64), s.val.length = 0 → body1 acc s = .ok (.done acc))
    (xs : Slice U64) (hmax : xs.val.length ≤ 1048576) :
    ∃ (am : U64) (rem : Slice U64) (r : U64),
      loop (fun (acc, s) => body8 acc s) (0#u64, xs) = .ok (am, rem) ∧
      loop (fun (acc, s) => body1 acc s) (am, rem) = .ok r ∧
      r.val = ∑ i ∈ Finset.range xs.val.length, f (xs.val.getD i default) := by
  have hsum_le : ∀ d, ∑ i ∈ Finset.range d, f (xs.val.getD i default) ≤ d * 2 ^ 32 := fun d => by
    calc ∑ i ∈ Finset.range d, f (xs.val.getD i default) ≤ ∑ _i ∈ Finset.range d, 2 ^ 32 :=
          Finset.sum_le_sum fun i _ => le_of_lt (hf _)
      _ = d * 2 ^ 32 := by simp
  have hgd_drop : ∀ (l : List U64) (d j : ℕ), (l.drop d).getD j default = l.getD (d + j) default := by
    intro l d j; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  let I8 : ℕ → (U64 × Slice U64) → Prop := fun k p =>
    let d := xs.val.length - p.2.val.length
    p.2.val.length / 8 = k ∧ p.2.val = xs.val.drop d ∧ d ≤ xs.val.length ∧
    p.1.val = ∑ i ∈ Finset.range d, f (xs.val.getD i default)
  let P8 : (U64 × Slice U64) → Prop := fun p =>
    let d := xs.val.length - p.2.val.length
    p.2.val.length < 8 ∧ p.2.val = xs.val.drop d ∧ d ≤ xs.val.length ∧
    p.1.val = ∑ i ∈ Finset.range d, f (xs.val.getD i default)
  obtain ⟨⟨am, rem⟩, hl8, hlt8, hrem, hdm, eam⟩ :=
    loop_spec (fun (acc, s) => body8 acc s) I8 P8
      (by
        rintro k ⟨acc, s⟩ ⟨hk, hs, hd, eacc⟩
        dsimp only at hk hs hd eacc ⊢
        set d := xs.val.length - s.val.length
        have hs_le : s.val.length ≤ xs.val.length := by rw [hs, List.length_drop]; omega
        have hlen8 : 8 ≤ s.val.length := by omega
        have getS : ∀ j, s.val.getD j default = xs.val.getD (d + j) default := fun j => by rw [hs, hgd_drop]
        have hbd : acc.val + f (s.val.getD 0 default) + f (s.val.getD 1 default) + f (s.val.getD 2 default) +
            f (s.val.getD 3 default) + f (s.val.getD 4 default) + f (s.val.getD 5 default) +
            f (s.val.getD 6 default) + f (s.val.getD 7 default) < 2 ^ 64 := by
          have := hsum_le d
          have h0 := hf (s.val.getD 0 default); have h1 := hf (s.val.getD 1 default)
          have h2 := hf (s.val.getD 2 default); have h3 := hf (s.val.getD 3 default)
          have h4 := hf (s.val.getD 4 default); have h5 := hf (s.val.getD 5 default)
          have h6 := hf (s.val.getD 6 default); have h7 := hf (s.val.getD 7 default)
          have : d * 2 ^ 32 ≤ 1048576 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨acc', hb, eacc'⟩ := step8 acc s hlen8 hbd
        refine ⟨_, hb, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [slice_drop_val, List.length_drop, val_8usize]; omega
        · dsimp only; rw [slice_drop_val, hs, List.drop_drop, List.length_drop, val_8usize]
          congr 1; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_8usize]; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_8usize]
          rw [show xs.val.length - (s.val.length - 8) = d + 8 by omega, eacc', eacc]
          simp only [getS, Finset.sum_range_succ, Nat.add_zero])
      (by
        rintro ⟨acc, s⟩ ⟨hk, hs, hd, eacc⟩
        dsimp only [P8] at hk hs hd eacc ⊢
        exact ⟨(acc, s), done8 acc s (by omega), by dsimp only; omega, hs, hd, eacc⟩)
      (xs.val.length / 8) (0#u64, xs) ⟨rfl, by simp, by omega, by simp⟩
  let I1 : ℕ → (U64 × Slice U64) → Prop := fun k p =>
    let d := xs.val.length - p.2.val.length
    p.2.val.length = k ∧ p.2.val = xs.val.drop d ∧ d ≤ xs.val.length ∧
    p.1.val = ∑ i ∈ Finset.range d, f (xs.val.getD i default)
  let P1 : U64 → Prop := fun r => r.val = ∑ i ∈ Finset.range xs.val.length, f (xs.val.getD i default)
  obtain ⟨r, hl1, er⟩ :=
    loop_spec (fun (acc, s) => body1 acc s) I1 P1
      (by
        rintro k ⟨acc, s⟩ ⟨hk, hs, hd, eacc⟩
        dsimp only at hk hs hd eacc ⊢
        set d := xs.val.length - s.val.length
        have hs_le : s.val.length ≤ xs.val.length := by rw [hs, List.length_drop]; omega
        have getS : s.val.getD 0 default = xs.val.getD d default := by rw [hs, hgd_drop, Nat.add_zero]
        have hbd : acc.val + f (s.val.getD 0 default) < 2 ^ 64 := by
          have := hsum_le d; have := hf (s.val.getD 0 default)
          have : d * 2 ^ 32 ≤ 1048576 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨acc', hb, eacc'⟩ := step1 acc s (by omega) hbd
        refine ⟨_, hb, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]; omega
        · dsimp only; rw [slice_drop_val, hs, List.drop_drop, List.length_drop, val_1usize]
          congr 1; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]; omega
        · dsimp only; rw [slice_drop_val, List.length_drop, val_1usize]
          rw [show xs.val.length - (s.val.length - 1) = d + 1 by omega, eacc', eacc, getS, Finset.sum_range_succ])
      (by
        rintro ⟨acc, s⟩ ⟨hk, hs, hd, eacc⟩
        dsimp only at hk hs hd eacc ⊢
        rw [show xs.val.length - s.val.length = xs.val.length by omega] at eacc
        exact ⟨acc, done1 acc s hk, eacc⟩)
      rem.val.length (am, rem) ⟨rfl, hrem, hdm, eam⟩
  exact ⟨am, rem, r, hl8, hl1, er⟩

/-- **`Goldilocks::sum`** sums all slice elements in `FGL` using chunked 2-pass 32-bit accumulation. -/
theorem sum_correct (xs : Slice goldilocks.Goldilocks) :
    ∃ r : goldilocks.Goldilocks, goldilocks.Goldilocks.sum xs = .ok r ∧
      r.val < pGL ∧
      (r.val : FGL) = ∑ i ∈ Finset.range xs.val.length, ((xs.val.getD i default).val : FGL) := by
  let lo : U64 → ℕ := fun x => x.val % 2 ^ 32
  let hi : U64 → ℕ := fun x => x.val / 2 ^ 32
  have hlo : ∀ x : U64, lo x < 2 ^ 32 := fun x => Nat.mod_lt _ (by positivity)
  have hhi : ∀ x : U64, hi x < 2 ^ 32 := fun x => by have := u64v x; change x.val / 2 ^ 32 < _; omega
  have hadd8 : ∀ (f : U64 → ℕ) (fU : U64 → U64), (∀ x, (fU x).val = f x) →
      ∀ (acc : U64) (x0 x1 x2 x3 x4 x5 x6 x7 : U64),
      acc.val + f x0 + f x1 + f x2 + f x3 + f x4 + f x5 + f x6 + f x7 < 2 ^ 64 →
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
          (core.num.U64.wrapping_add (core.num.U64.wrapping_add acc (fU x0)) (fU x1))
          (fU x2)) (fU x3)) (fU x4)) (fU x5)) (fU x6)) (fU x7)).val =
        acc.val + f x0 + f x1 + f x2 + f x3 + f x4 + f x5 + f x6 + f x7 := by
    intro f fU vf acc x0 x1 x2 x3 x4 x5 x6 x7 hbd
    have hstep : ∀ (u v : U64) (U V : ℕ), u.val = U → v.val = V → U + V < 2 ^ 64 →
        (core.num.U64.wrapping_add u v).val = U + V := fun u v U V hu hv hb => by
      rw [wadd, hu, hv, Nat.mod_eq_of_lt hb]
    have e0 := hstep acc (fU x0) acc.val (f x0) rfl (vf x0) (by omega)
    have e1 := hstep _ (fU x1) _ (f x1) e0 (vf x1) (by omega)
    have e2 := hstep _ (fU x2) _ (f x2) e1 (vf x2) (by omega)
    have e3 := hstep _ (fU x3) _ (f x3) e2 (vf x3) (by omega)
    have e4 := hstep _ (fU x4) _ (f x4) e3 (vf x4) (by omega)
    have e5 := hstep _ (fU x5) _ (f x5) e4 (vf x5) (by omega)
    have e6 := hstep _ (fU x6) _ (f x6) e5 (vf x6) (by omega)
    exact hstep _ (fU x7) _ (f x7) e6 (vf x7) (by omega)
  have hge8 : ∀ (s : Slice U64), 8 ≤ s.val.length → Slice.len s ≥ 8#usize := fun s hs => by
    change 8 ≤ (Slice.len s).val; simp only [Slice.len_val, Slice.length]; exact hs
  have hlt8 : ∀ (s : Slice U64), s.val.length < 8 → ¬ Slice.len s ≥ 8#usize := fun s hs h => by
    change 8 ≤ (Slice.len s).val at h; simp only [Slice.len_val, Slice.length] at h; omega
  let I : ℕ → (Slice goldilocks.Goldilocks × U64) → Prop := fun k p =>
    let (s, acc) := p
    let d := xs.val.length - s.val.length
    (s.val.length + 1048575) / 1048576 = k ∧ s.val = xs.val.drop d ∧ d ≤ xs.val.length ∧
    acc.val < pGL ∧ (acc.val : FGL) = ∑ i ∈ Finset.range d, ((xs.val.getD i default).val : FGL)
  let P : U64 → Prop := fun acc =>
    acc.val < pGL ∧ (acc.val : FGL) = ∑ i ∈ Finset.range xs.val.length, ((xs.val.getD i default).val : FGL)
  unfold goldilocks.Goldilocks.sum goldilocks.Goldilocks.sum_loop0
  obtain ⟨r, hloop, hrc, hrv⟩ :=
    loop_spec (fun (xs1, acc1) => goldilocks.Goldilocks.sum_loop0.body xs1 acc1) I P
      (by
        rintro k ⟨s, acc⟩ ⟨hk, hs, hd, hacc, vacc⟩
        dsimp only at hk hs hd hacc vacc ⊢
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
        obtain ⟨_, _, s_lo, hsloa, hslob, eslo⟩ := sum_pass_spec lo (fun x => UScalar.cast .U64 (UScalar.cast .U32 x))
          cast32_64_val hlo
          goldilocks.Goldilocks.sum_loop0_loop0.body goldilocks.Goldilocks.sum_loop0_loop1.body
          (fun acc' s' h8 hbd => by
            unfold goldilocks.Goldilocks.sum_loop0_loop0.body
            simp only [hge8 s' h8, ↓reduceIte,
              slice_idx_k s' 0#usize 0 rfl (by omega), slice_idx_k s' 1#usize 1 rfl (by omega),
              slice_idx_k s' 2#usize 2 rfl (by omega), slice_idx_k s' 3#usize 3 rfl (by omega),
              slice_idx_k s' 4#usize 4 rfl (by omega), slice_idx_k s' 5#usize 5 rfl (by omega),
              slice_idx_k s' 6#usize 6 rfl (by omega), slice_idx_k s' 7#usize 7 rfl (by omega),
              slice_drop_ok s' 8#usize (by change 8 ≤ _; exact h8), lift, bind_ok]
            exact ⟨_, rfl, hadd8 lo (fun x => UScalar.cast .U64 (UScalar.cast .U32 x)) cast32_64_val
              acc' _ _ _ _ _ _ _ _ hbd⟩)
          (fun acc' s' hlt => by unfold goldilocks.Goldilocks.sum_loop0_loop0.body; simp [hlt8 s' hlt])
          (fun acc' s' hp hbd => by
            unfold goldilocks.Goldilocks.sum_loop0_loop1.body
            simp only [slice_is_empty_eq, show s'.val.length ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
              slice_idx_k s' 0#usize 0 rfl (by omega), slice_drop_ok s' 1#usize (by change 1 ≤ _; omega), lift, bind_ok]
            exact ⟨_, rfl, by rw [wadd, cast32_64_val, Nat.mod_eq_of_lt hbd]⟩)
          (fun acc' s' h0 => by unfold goldilocks.Goldilocks.sum_loop0_loop1.body; simp [h0])
          ch (by omega)
        obtain ⟨_, _, s_hi, hshia, hshib, eshi⟩ := sum_pass_spec hi (fun x => Std.U64.wrapping_shr x 32#u32)
          wshr32_val hhi
          goldilocks.Goldilocks.sum_loop0_loop2.body goldilocks.Goldilocks.sum_loop0_loop3.body
          (fun acc' s' h8 hbd => by
            unfold goldilocks.Goldilocks.sum_loop0_loop2.body
            simp only [hge8 s' h8, ↓reduceIte,
              slice_idx_k s' 0#usize 0 rfl (by omega), slice_idx_k s' 1#usize 1 rfl (by omega),
              slice_idx_k s' 2#usize 2 rfl (by omega), slice_idx_k s' 3#usize 3 rfl (by omega),
              slice_idx_k s' 4#usize 4 rfl (by omega), slice_idx_k s' 5#usize 5 rfl (by omega),
              slice_idx_k s' 6#usize 6 rfl (by omega), slice_idx_k s' 7#usize 7 rfl (by omega),
              slice_drop_ok s' 8#usize (by change 8 ≤ _; exact h8), lift, bind_ok]
            exact ⟨_, rfl, hadd8 hi (fun x => Std.U64.wrapping_shr x 32#u32) wshr32_val
              acc' _ _ _ _ _ _ _ _ hbd⟩)
          (fun acc' s' hlt => by unfold goldilocks.Goldilocks.sum_loop0_loop2.body; simp [hlt8 s' hlt])
          (fun acc' s' hp hbd => by
            unfold goldilocks.Goldilocks.sum_loop0_loop3.body
            simp only [slice_is_empty_eq, show s'.val.length ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
              slice_idx_k s' 0#usize 0 rfl (by omega), slice_drop_ok s' 1#usize (by change 1 ≤ _; omega), lift, bind_ok]
            exact ⟨_, rfl, by rw [wadd, wshr32_val, Nat.mod_eq_of_lt hbd]⟩)
          (fun acc' s' h0 => by unfold goldilocks.Goldilocks.sum_loop0_loop3.body; simp [h0])
          ch (by omega)
        have hslo_lt : s_lo.val < 2 ^ 56 := by
          rw [eslo]
          calc _ ≤ ∑ _i ∈ Finset.range ch.val.length, (2 ^ 32 - 1) :=
                Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (hlo _)
            _ = ch.val.length * (2 ^ 32 - 1) := by simp
            _ < 2 ^ 56 := by omega
        have hshi_lt : s_hi.val < 2 ^ 56 := by
          rw [eshi]
          calc _ ≤ ∑ _i ∈ Finset.range ch.val.length, (2 ^ 32 - 1) :=
                Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (hhi _)
            _ = ch.val.length * (2 ^ 32 - 1) := by simp
            _ < 2 ^ 56 := by omega
        obtain ⟨part, hpart, hpart_c, hpart_v⟩ := reduce_4limb_correct s_lo s_hi 0#u64 0#u64
          hslo_lt hshi_lt (by decide) (by decide)
        obtain ⟨acc1, hacc1, hacc1_c, hacc1_v⟩ := add_raw_correct acc part hacc hpart_c
        have hbody : goldilocks.Goldilocks.sum_loop0.body s acc = .ok (.cont (s.drop cU, acc1)) := by
          unfold goldilocks.Goldilocks.sum_loop0.body
          unfold goldilocks.Goldilocks.sum_loop0_loop0 goldilocks.Goldilocks.sum_loop0_loop1
            goldilocks.Goldilocks.sum_loop0_loop2 goldilocks.Goldilocks.sum_loop0_loop3
          simp only at hsloa hslob hshia hshib
          simp only [slice_is_empty_eq, show s.val.length ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
            hc_ok, hch, hsloa, hslob, hshia, hshib, hpart, hacc1, slice_drop_ok s cU hc_le, bind_ok, uncurry_pair]
        have hdrop_len : (s.drop cU).val.length = s.val.length - cU.val := by rw [slice_drop_val, List.length_drop]
        have hd' : xs.val.length - (s.drop cU).val.length = d + cU.val := by rw [hdrop_len]; omega
        refine ⟨_, hbody, ?_, ?_, ?_, hacc1_c, ?_⟩
        · rw [hdrop_len, hc_val]; omega
        · rw [hd', slice_drop_val, hs, List.drop_drop]
        · rw [hd']; omega
        · rw [hd', hacc1_v, vacc, hpart_v, eslo, eshi, hch_len, Finset.sum_range_add]
          simp only [val_0u64, Nat.cast_zero, zero_mul, add_zero, Nat.cast_sum, Finset.sum_mul,
            ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < cU.val := Finset.mem_range.mp hj
          have hgch : ch.val.getD j default = xs.val.getD (d + j) default := by
            rw [hch_val, hs]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte, List.getElem?_drop]
          rw [hgch]
          set v := (xs.val.getD (d + j) default).val
          have hv : v = v % 2 ^ 32 + (v / 2 ^ 32) * 2 ^ 32 := by omega
          have hvc := congrArg (Nat.cast (R := FGL)) hv
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hvc
          exact hvc.symm)
      (by
        rintro ⟨s, acc⟩ ⟨hk, hs, hd, hacc, vacc⟩
        dsimp only at hk hs hd hacc vacc ⊢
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

/-- Algebraic correctness of the 4-wide Horner inner product in `Goldilocks::eval_poly_loop0.body`. -/
private theorem eval_poly4_dot (a0 a1 a2 a3 b0 b1 b2 b3 : U64) :
    let al := a0 &&& goldilocks.EPS
    let ah := Std.U64.wrapping_shr a0 32#u32
    let p0 := core.num.U64.wrapping_mul al (UScalar.cast .U64 (UScalar.cast .U32 b0))
    let p1 := core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 a1)) (UScalar.cast .U64 (UScalar.cast .U32 b1))
    let p2 := core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 a2)) (UScalar.cast .U64 (UScalar.cast .U32 b2))
    let p3 := core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 a3)) (UScalar.cast .U64 (UScalar.cast .U32 b3))
    let r0 := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add p0 p1) p2) p3
    let h1 := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (Std.U64.wrapping_shr p0 32#u32) (Std.U64.wrapping_shr p1 32#u32)) (Std.U64.wrapping_shr p2 32#u32))
      (Std.U64.wrapping_shr p3 32#u32)
    let q0 := core.num.U64.wrapping_mul al (Std.U64.wrapping_shr b0 32#u32)
    let q1 := core.num.U64.wrapping_mul ah (UScalar.cast .U64 (UScalar.cast .U32 b0))
    let q2 := core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 a1)) (Std.U64.wrapping_shr b1 32#u32)
    let q3 := core.num.U64.wrapping_mul (Std.U64.wrapping_shr a1 32#u32) (UScalar.cast .U64 (UScalar.cast .U32 b1))
    let q4 := core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 a2)) (Std.U64.wrapping_shr b2 32#u32)
    let q5 := core.num.U64.wrapping_mul (Std.U64.wrapping_shr a2 32#u32) (UScalar.cast .U64 (UScalar.cast .U32 b2))
    let q6 := core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 a3)) (Std.U64.wrapping_shr b3 32#u32)
    let q7 := core.num.U64.wrapping_mul (Std.U64.wrapping_shr a3 32#u32) (UScalar.cast .U64 (UScalar.cast .U32 b3))
    let r1 := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add (core.num.U64.wrapping_add 0#u64 q0) q1) q2) q3) q4) q5) q6) q7
    let h2 := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add (core.num.U64.wrapping_add 0#u64 (Std.U64.wrapping_shr q0 32#u32))
          (Std.U64.wrapping_shr q1 32#u32)) (Std.U64.wrapping_shr q2 32#u32))
        (Std.U64.wrapping_shr q3 32#u32)) (Std.U64.wrapping_shr q4 32#u32))
      (Std.U64.wrapping_shr q5 32#u32)) (Std.U64.wrapping_shr q6 32#u32)) (Std.U64.wrapping_shr q7 32#u32)
    let u0 := core.num.U64.wrapping_mul ah (Std.U64.wrapping_shr b0 32#u32)
    let u1 := core.num.U64.wrapping_mul (Std.U64.wrapping_shr a1 32#u32) (Std.U64.wrapping_shr b1 32#u32)
    let u2 := core.num.U64.wrapping_mul (Std.U64.wrapping_shr a2 32#u32) (Std.U64.wrapping_shr b2 32#u32)
    let u3 := core.num.U64.wrapping_mul (Std.U64.wrapping_shr a3 32#u32) (Std.U64.wrapping_shr b3 32#u32)
    let r2 := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add u0 u1) u2) u3
    let h3 := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (Std.U64.wrapping_shr u0 32#u32) (Std.U64.wrapping_shr u1 32#u32)) (Std.U64.wrapping_shr u2 32#u32))
      (Std.U64.wrapping_shr u3 32#u32)
    ∃ r : U64, goldilocks.finish_4pass r0 h1 r1 h2 r2 h3 = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) =
        (a0.val : FGL) * (b0.val : FGL) + (a1.val : FGL) * (b1.val : FGL) +
        (a2.val : FGL) * (b2.val : FGL) + (a3.val : FGL) * (b3.val : FGL) := by
  intro al ah p0 p1 p2 p3 r0 h1 q0 q1 q2 q3 q4 q5 q6 q7 r1 h2 u0 u1 u2 u3 r2 h3
  have hlo : ∀ x : U64, x.val % 2 ^ 32 < 2 ^ 32 := fun x => Nat.mod_lt _ (by positivity)
  have hhi : ∀ x : U64, x.val / 2 ^ 32 < 2 ^ 32 := fun x => by have := u64v x; omega
  have hmul32 : ∀ (xU yU : U64) (x y : ℕ), xU.val = x → yU.val = y → x < 2 ^ 32 → y < 2 ^ 32 →
      (core.num.U64.wrapping_mul xU yU).val = x * y ∧
      (Std.U64.wrapping_shr (core.num.U64.wrapping_mul xU yU) 32#u32).val = (x * y) / 2 ^ 32 ∧
      (x * y) / 2 ^ 32 < 2 ^ 32 := by
    intro xU yU x y vx vy hx hy
    have hxy : x * y < 2 ^ 64 := mul32_lt_2p64 hx hy
    have vm : (core.num.U64.wrapping_mul xU yU).val = x * y := by rw [wmul, vx, vy, Nat.mod_eq_of_lt hxy]
    exact ⟨vm, by rw [wshr32_val, vm], by omega⟩
  have hp0 := hmul32 _ _ _ _ (and_eps_val a0) (cast32_64_val b0) (hlo a0) (hlo b0)
  have hp1 := hmul32 _ _ _ _ (cast32_64_val a1) (cast32_64_val b1) (hlo a1) (hlo b1)
  have hp2 := hmul32 _ _ _ _ (cast32_64_val a2) (cast32_64_val b2) (hlo a2) (hlo b2)
  have hp3 := hmul32 _ _ _ _ (cast32_64_val a3) (cast32_64_val b3) (hlo a3) (hlo b3)
  have hq0 := hmul32 _ _ _ _ (and_eps_val a0) (wshr32_val b0) (hlo a0) (hhi b0)
  have hq1 := hmul32 _ _ _ _ (wshr32_val a0) (cast32_64_val b0) (hhi a0) (hlo b0)
  have hq2 := hmul32 _ _ _ _ (cast32_64_val a1) (wshr32_val b1) (hlo a1) (hhi b1)
  have hq3 := hmul32 _ _ _ _ (wshr32_val a1) (cast32_64_val b1) (hhi a1) (hlo b1)
  have hq4 := hmul32 _ _ _ _ (cast32_64_val a2) (wshr32_val b2) (hlo a2) (hhi b2)
  have hq5 := hmul32 _ _ _ _ (wshr32_val a2) (cast32_64_val b2) (hhi a2) (hlo b2)
  have hq6 := hmul32 _ _ _ _ (cast32_64_val a3) (wshr32_val b3) (hlo a3) (hhi b3)
  have hq7 := hmul32 _ _ _ _ (wshr32_val a3) (cast32_64_val b3) (hhi a3) (hlo b3)
  have hu0 := hmul32 _ _ _ _ (wshr32_val a0) (wshr32_val b0) (hhi a0) (hhi b0)
  have hu1 := hmul32 _ _ _ _ (wshr32_val a1) (wshr32_val b1) (hhi a1) (hhi b1)
  have hu2 := hmul32 _ _ _ _ (wshr32_val a2) (wshr32_val b2) (hhi a2) (hhi b2)
  have hu3 := hmul32 _ _ _ _ (wshr32_val a3) (wshr32_val b3) (hhi a3) (hhi b3)
  have hsum4 : ∀ (x0 x1 x2 x3 : U64) (X0 X1 X2 X3 : ℕ),
      x0.val = X0 → x1.val = X1 → x2.val = X2 → x3.val = X3 →
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add x0 x1) x2) x3).val =
        ((X0 % 2 ^ 32 + X1 % 2 ^ 32 + X2 % 2 ^ 32 + X3 % 2 ^ 32) +
         (X0 / 2 ^ 32 + X1 / 2 ^ 32 + X2 / 2 ^ 32 + X3 / 2 ^ 32) * 2 ^ 32) % 2 ^ 64 := by
    intro x0 x1 x2 x3 X0 X1 X2 X3 v0 v1 v2 v3
    simp only [wadd, v0, v1, v2, v3, Nat.mod_add_mod]
    congr 1; omega
  have hsum4_lt : ∀ (x0 x1 x2 x3 : U64) (X0 X1 X2 X3 : ℕ),
      x0.val = X0 → x1.val = X1 → x2.val = X2 → x3.val = X3 → X0 + X1 + X2 + X3 < 2 ^ 64 →
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add x0 x1) x2) x3).val =
        X0 + X1 + X2 + X3 := by
    intro x0 x1 x2 x3 X0 X1 X2 X3 v0 v1 v2 v3 hlt
    simp only [wadd, v0, v1, v2, v3, Nat.mod_add_mod]
    exact Nat.mod_eq_of_lt hlt
  have hsum8 : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : U64) (X0 X1 X2 X3 X4 X5 X6 X7 : ℕ),
      x0.val = X0 → x1.val = X1 → x2.val = X2 → x3.val = X3 →
      x4.val = X4 → x5.val = X5 → x6.val = X6 → x7.val = X7 →
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
          (core.num.U64.wrapping_add (core.num.U64.wrapping_add 0#u64 x0) x1) x2) x3) x4) x5) x6) x7).val =
        ((X0 % 2 ^ 32 + X1 % 2 ^ 32 + X2 % 2 ^ 32 + X3 % 2 ^ 32 + X4 % 2 ^ 32 + X5 % 2 ^ 32 + X6 % 2 ^ 32 + X7 % 2 ^ 32) +
         (X0 / 2 ^ 32 + X1 / 2 ^ 32 + X2 / 2 ^ 32 + X3 / 2 ^ 32 + X4 / 2 ^ 32 + X5 / 2 ^ 32 + X6 / 2 ^ 32 + X7 / 2 ^ 32) * 2 ^ 32) % 2 ^ 64 := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 X0 X1 X2 X3 X4 X5 X6 X7 v0 v1 v2 v3 v4 v5 v6 v7
    simp only [wadd, v0, v1, v2, v3, v4, v5, v6, v7, val_0u64, Nat.zero_add, Nat.mod_add_mod]
    congr 1; omega
  have hsum8_lt : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : U64) (X0 X1 X2 X3 X4 X5 X6 X7 : ℕ),
      x0.val = X0 → x1.val = X1 → x2.val = X2 → x3.val = X3 →
      x4.val = X4 → x5.val = X5 → x6.val = X6 → x7.val = X7 →
      X0 + X1 + X2 + X3 + X4 + X5 + X6 + X7 < 2 ^ 64 →
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
          (core.num.U64.wrapping_add (core.num.U64.wrapping_add 0#u64 x0) x1) x2) x3) x4) x5) x6) x7).val =
        X0 + X1 + X2 + X3 + X4 + X5 + X6 + X7 := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 X0 X1 X2 X3 X4 X5 X6 X7 v0 v1 v2 v3 v4 v5 v6 v7 hlt
    simp only [wadd, v0, v1, v2, v3, v4, v5, v6, v7, val_0u64, Nat.zero_add, Nat.mod_add_mod]
    exact Nat.mod_eq_of_lt hlt
  have h4_54 : ∀ n0 n1 n2 n3 : ℕ, n0 < 2 ^ 32 → n1 < 2 ^ 32 → n2 < 2 ^ 32 → n3 < 2 ^ 32 →
      n0 + n1 + n2 + n3 < 2 ^ 54 := fun _ _ _ _ _ _ _ _ => by omega
  have h8_54 : ∀ n0 n1 n2 n3 n4 n5 n6 n7 : ℕ,
      n0 < 2 ^ 32 → n1 < 2 ^ 32 → n2 < 2 ^ 32 → n3 < 2 ^ 32 →
      n4 < 2 ^ 32 → n5 < 2 ^ 32 → n6 < 2 ^ 32 → n7 < 2 ^ 32 →
      n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 < 2 ^ 54 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega
  have hmod_lt : ∀ n : ℕ, n % 2 ^ 32 < 2 ^ 32 := fun n => Nat.mod_lt n (by positivity)
  have er0 := hsum4 p0 p1 p2 p3 _ _ _ _ hp0.1 hp1.1 hp2.1 hp3.1
  have eh1 := hsum4_lt _ _ _ _ _ _ _ _ hp0.2.1 hp1.2.1 hp2.2.1 hp3.2.1 (lt_trans (h4_54 _ _ _ _ hp0.2.2 hp1.2.2 hp2.2.2 hp3.2.2) (by decide))
  have er1 := hsum8 q0 q1 q2 q3 q4 q5 q6 q7 _ _ _ _ _ _ _ _ hq0.1 hq1.1 hq2.1 hq3.1 hq4.1 hq5.1 hq6.1 hq7.1
  have eh2 := hsum8_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq0.2.1 hq1.2.1 hq2.2.1 hq3.2.1 hq4.2.1 hq5.2.1 hq6.2.1 hq7.2.1
    (lt_trans (h8_54 _ _ _ _ _ _ _ _ hq0.2.2 hq1.2.2 hq2.2.2 hq3.2.2 hq4.2.2 hq5.2.2 hq6.2.2 hq7.2.2) (by decide))
  have er2 := hsum4 u0 u1 u2 u3 _ _ _ _ hu0.1 hu1.1 hu2.1 hu3.1
  have eh3 := hsum4_lt _ _ _ _ _ _ _ _ hu0.2.1 hu1.2.1 hu2.2.1 hu3.2.1 (lt_trans (h4_54 _ _ _ _ hu0.2.2 hu1.2.2 hu2.2.2 hu3.2.2) (by decide))
  obtain ⟨r, hr, hrc, hrv⟩ := finish_4pass_correct r0 h1 r1 h2 r2 h3 _ _ _ _ _ _
    (h4_54 _ _ _ _ (hmod_lt _) (hmod_lt _) (hmod_lt _) (hmod_lt _))
    (h4_54 _ _ _ _ hp0.2.2 hp1.2.2 hp2.2.2 hp3.2.2)
    (h8_54 _ _ _ _ _ _ _ _ (hmod_lt _) (hmod_lt _) (hmod_lt _) (hmod_lt _) (hmod_lt _) (hmod_lt _) (hmod_lt _) (hmod_lt _))
    (h8_54 _ _ _ _ _ _ _ _ hq0.2.2 hq1.2.2 hq2.2.2 hq3.2.2 hq4.2.2 hq5.2.2 hq6.2.2 hq7.2.2)
    (h4_54 _ _ _ _ (hmod_lt _) (hmod_lt _) (hmod_lt _) (hmod_lt _))
    (h4_54 _ _ _ _ hu0.2.2 hu1.2.2 hu2.2.2 hu3.2.2)
    er0 eh1 er1 eh2 er2 eh3
  refine ⟨r, hr, hrc, ?_⟩
  rw [hrv]
  have m0 := mul_split_zmod a0.val b0.val
  have m1 := mul_split_zmod a1.val b1.val
  have m2 := mul_split_zmod a2.val b2.val
  have m3 := mul_split_zmod a3.val b3.val
  simp only [Nat.cast_add] at m0 m1 m2 m3 ⊢
  linear_combination m0 + m1 + m2 + m3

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
  set xs : Array U64 4#usize := Array.make 4#usize [x, x2, x3, x4]
  have hxs0 : Array.index_usize xs 0#usize = .ok x := by rw [ix0]; rfl
  have hxs1 : Array.index_usize xs 1#usize = .ok x2 := by rw [ix1]; rfl
  have hxs2 : Array.index_usize xs 2#usize = .ok x3 := by rw [ix2]; rfl
  have hxs3 : Array.index_usize xs 3#usize = .ok x4 := by rw [ix3]; rfl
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
        obtain ⟨dot, hdot, hdot_c, hdot_v⟩ := eval_poly4_dot acc
          ((rem.drop base).val.getD 3 default) ((rem.drop base).val.getD 2 default) ((rem.drop base).val.getD 1 default)
          x4 x3 x2 x
        obtain ⟨acc1, hacc1, hacc1_c, hacc1_v⟩ := add_raw_correct dot ((rem.drop base).val.getD 0 default) hdot_c hc0
        have hbody : goldilocks.Goldilocks.eval_poly_loop0.body xs acc rem = .ok (.cont (acc1, rem1)) := by
          unfold goldilocks.Goldilocks.eval_poly_loop0.body
          dsimp only
          simp only [hge4, ↓reduceIte, lift, bind_ok]
          rw [show core.num.Usize.wrapping_sub (Slice.len rem) 4#usize = base from rfl, hdrop, bind_ok,
            hxs3, bind_ok, slice_idx_k (rem.drop base) 3#usize 3 rfl (by omega), bind_ok,
            hxs2, bind_ok, slice_idx_k (rem.drop base) 2#usize 2 rfl (by omega), bind_ok,
            hxs1, bind_ok, slice_idx_k (rem.drop base) 1#usize 1 rfl (by omega), bind_ok,
            hxs0, bind_ok, hdot, bind_ok,
            slice_idx_k (rem.drop base) 0#usize 0 rfl (by omega), bind_ok,
            hacc1, bind_ok, htake, bind_ok]
        refine ⟨(acc1, rem1), hbody, by omega, by omega, ?_, hacc1_c, ?_⟩
        · rw [hrem1_val, hbase, List.length_take, Nat.min_eq_left (by omega)]
          conv_lhs => arg 2; rw [htk]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        · rw [hacc1_v, hdot_v, fx4, fx3, fx2,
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
#print axioms new_correct
#print axioms reduce_correct
#print axioms get_correct
#print axioms add_correct
#print axioms sub_correct
#print axioms neg_correct
#print axioms mul_correct
#print axioms square_correct
#print axioms pow_correct
#print axioms try_inv_correct
#print axioms dot_product_correct
#print axioms sum_correct
#print axioms eval_poly_correct
#print axioms batch_inv_correct
#print axioms batch_inv_into_correct
#print axioms from_le_bytes_correct
#print axioms to_le_bytes_correct
#print axioms bytes_roundtrip

end SolmathFields.Correct.Goldilocks
