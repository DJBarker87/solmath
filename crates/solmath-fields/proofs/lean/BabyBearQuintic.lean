import BabyBear
import Bytes
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination

/-! # Correctness of `solmath_fields::baby_bear::quintic` over `F5 = BabyBear[X] / (X^5 - 2)`

Proves that `X^5 - 2` is irreducible over `F = ZMod (15 * 2^27 + 1)` (so `F5` is a field of
cardinality `p^5`) and that every public function in `src/baby_bear/quintic.rs` is overflow-free
and exact in `F5` on canonical representatives.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace SolmathFields.Correct.BabyBearQuintic
open Aeneas Aeneas.Std Aeneas.Std.Result Polynomial
open SolmathFields.Correct.BabyBear

abbrev p : ℕ := BabyBear.p
abbrev F := BabyBear.F

/-! ## Field tower: `F5 = BabyBear[X] / (X^5 - 2)` -/

/-- Repeated squaring modulo `m`: `sqChain m k x = x^(2^k) mod m`. -/
def sqChain (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => sqChain m k ((x * x) % m)

theorem sqChain_eq (m k x : ℕ) :
    ((sqChain m k x : ℕ) : ZMod m) = (x : ZMod m) ^ (2 ^ k) := by
  induction k generalizing x with
  | zero => simp [sqChain]
  | succ k ih =>
    simp only [sqChain, ih, ZMod.natCast_mod, Nat.cast_mul]
    rw [pow_succ', pow_mul, sq]

/-- `2^((p - 1) / 5) = 815_036_133` in `F = ZMod 2013265921`. -/
theorem two_pow_fifth : (2 : F) ^ ((p - 1) / 5) = 815036133 := by
  have h1 : (p - 1) / 5 = 3 * 2 ^ 27 := by decide
  have h2 : sqChain p 27 8 = 815036133 := by decide
  have h3 := sqChain_eq p 27 8
  rw [h2] at h3
  rw [h1, pow_mul]
  have h8 : ((2 : F) ^ 3) = ((8 : ℕ) : F) := by norm_num
  rw [h8, ← h3]
  norm_num

/-- Defining binomial `X^5 - 2` over `F = ZMod 2013265921`. -/
noncomputable def bbQuinticPoly : F[X] := X ^ 5 - C 2

theorem degree_f5 : bbQuinticPoly.natDegree = 5 := by
  rw [bbQuinticPoly, natDegree_sub_C, natDegree_X_pow]

/-- `X^5 - 2` is irreducible over `BabyBear` because `2` is not a fifth power in `ZMod p`. -/
theorem bb_quintic_irreducible : Irreducible bbQuinticPoly := by
  have h2 : (2 : F) ≠ 0 := by decide
  have hne : (815036133 : F) ≠ 1 := by decide
  have hdiv : 5 * ((p - 1) / 5) = p - 1 := by decide
  apply X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 5)
  intro y hy
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hy
    exact h2 hy.symm
  have hfermat : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hpow : (2 : F) ^ ((p - 1) / 5) = 1 := by
    rw [← hy, ← pow_mul, hdiv, hfermat]
  rw [two_pow_fifth] at hpow
  exact hne hpow

instance instFactIrredBBQuintic : Fact (Irreducible bbQuinticPoly) := ⟨bb_quintic_irreducible⟩

/-- The degree-5 extension `F5 = BabyBear[X] / (X^5 - 2)`. -/
abbrev F5 := AdjoinRoot bbQuinticPoly

theorem quotient_card {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0) :
    Nat.card (AdjoinRoot f) = Nat.card K ^ f.natDegree := by
  let _ := Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis
  rw [Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hf).finrank,
    AdjoinRoot.powerBasis_dim]

theorem card_f5 : Nat.card F5 = p ^ 5 := by
  have hn : bbQuinticPoly ≠ 0 := bb_quintic_irreducible.ne_zero
  have cardF : Nat.card F = p := Nat.card_eq_fintype_card.trans (ZMod.card p)
  exact (quotient_card hn).trans (congrArg₂ (fun a b : ℕ => a ^ b) cardF degree_f5)

instance instFiniteF5 : Finite F5 :=
  Nat.finite_of_card_ne_zero (by rw [card_f5]; exact pow_ne_zero _ p_prime.ne_zero)

instance instCharPF5 : CharP F5 p :=
  charP_of_injective_algebraMap (algebraMap F F5).injective p

/-- Generator `X` in `F5 = BabyBear[X] / (X^5 - 2)`. -/
noncomputable def xF5 : F5 := AdjoinRoot.root bbQuinticPoly

theorem root5 : xF5 ^ 5 = 2 := by
  have h : aeval xF5 bbQuinticPoly = 0 := by
    unfold xF5; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  simp only [bbQuinticPoly, map_sub, map_pow, aeval_X, map_ofNat] at h
  exact sub_eq_zero.mp h

theorem xF5_pow_p : xF5 ^ p = algebraMap F F5 815036133 * xF5 := by
  have hp1 : p = 5 * ((p - 1) / 5) + 1 := by decide
  rw [show xF5 ^ p = xF5 ^ (5 * ((p - 1) / 5) + 1) from congrArg (xF5 ^ ·) hp1,
    pow_succ, pow_mul, root5]
  have hmap : (2 : F5) ^ ((p - 1) / 5) = algebraMap F F5 ((2 : F) ^ ((p - 1) / 5)) := by
    simp only [map_pow, map_ofNat]
  rw [hmap, two_pow_fifth]

theorem xF5_pow_p2 : xF5 ^ (p ^ 2) = algebraMap F F5 609564788 * xF5 := by
  have hsq : (815036133 : F) ^ 2 = 609564788 := by decide
  have hfrob : ∀ c : F, (algebraMap F F5 c) ^ p = algebraMap F F5 c := by
    intro c
    rw [← map_pow, ZMod.pow_card]
  rw [sq, pow_mul, xF5_pow_p, mul_pow, hfrob, xF5_pow_p, ← mul_assoc, ← map_mul, ← sq, hsq]

/-! ## Five-limb arrays and abstraction into `F5` -/

def five {α : Type} (a b c d e : α) : Array α 5#usize := Array.make 5#usize [a, b, c, d, e]

def q5Limb {α : Type} [Inhabited α] (x : Array α 5#usize) (i : ℕ) : α := x.val.getD i default

theorem expand_five {α : Type} [Inhabited α] (x : Array α 5#usize) :
    five (q5Limb x 0) (q5Limb x 1) (q5Limb x 2) (q5Limb x 3) (q5Limb x 4) = x := by
  apply Aeneas.Std.Array.ext
  have h : x.val.length = 5 := x.property
  simp only [five, Array.make_val, q5Limb]
  generalize x.val = l at h ⊢
  match l with
  | [a, b, c, d, e] => rfl

theorem q5_idx0 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 0#usize = .ok (q5Limb x 0) := by rw [← expand_five x]; rfl
theorem q5_idx1 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 1#usize = .ok (q5Limb x 1) := by rw [← expand_five x]; rfl
theorem q5_idx2 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 2#usize = .ok (q5Limb x 2) := by rw [← expand_five x]; rfl
theorem q5_idx3 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 3#usize = .ok (q5Limb x 3) := by rw [← expand_five x]; rfl
theorem q5_idx4 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 4#usize = .ok (q5Limb x 4) := by rw [← expand_five x]; rfl

theorem q5_limb_five0 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 0 = a := rfl
theorem q5_limb_five1 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 1 = b := rfl
theorem q5_limb_five2 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 2 = c := rfl
theorem q5_limb_five3 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 3 = d := rfl
theorem q5_limb_five4 {α : Type} [Inhabited α] (a b c d e : α) : q5Limb (five a b c d e) 4 = e := rfl

theorem q5_upd0 {α : Type} [Inhabited α] (a b c d e v : α) :
    Array.update (five a b c d e) 0#usize v = .ok (five v b c d e) := rfl
theorem q5_upd1 {α : Type} [Inhabited α] (a b c d e v : α) :
    Array.update (five a b c d e) 1#usize v = .ok (five a v c d e) := rfl
theorem q5_upd2 {α : Type} [Inhabited α] (a b c d e v : α) :
    Array.update (five a b c d e) 2#usize v = .ok (five a b v d e) := rfl
theorem q5_upd3 {α : Type} [Inhabited α] (a b c d e v : α) :
    Array.update (five a b c d e) 3#usize v = .ok (five a b c v e) := rfl
theorem q5_upd4 {α : Type} [Inhabited α] (a b c d e v : α) :
    Array.update (five a b c d e) 4#usize v = .ok (five a b c d v) := rfl

/-- Canonical limbs: every coordinate is below `p`. -/
def Canon5 (x : baby_bear.quintic.Quintic) : Prop :=
  (q5Limb x 0).val < p ∧ (q5Limb x 1).val < p ∧ (q5Limb x 2).val < p ∧
    (q5Limb x 3).val < p ∧ (q5Limb x 4).val < p

theorem canon5_forall (x : baby_bear.quintic.Quintic) :
    Canon5 x ↔ ∀ i < 5, (q5Limb x i).val < p := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ i hi; interval_cases i <;> assumption
  · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩

/-- Embed five base-field elements into `F5`. -/
noncomputable def eval5 (a b c d e : F) : F5 :=
  algebraMap F F5 a + algebraMap F F5 b * xF5 + algebraMap F F5 c * xF5 ^ 2 +
    algebraMap F F5 d * xF5 ^ 3 + algebraMap F F5 e * xF5 ^ 4

/-- Value of a `Quintic` element in `F5`. -/
noncomputable def absF5 (x : baby_bear.quintic.Quintic) : F5 :=
  eval5 ((q5Limb x 0).val : F) ((q5Limb x 1).val : F) ((q5Limb x 2).val : F)
    ((q5Limb x 3).val : F) ((q5Limb x 4).val : F)

/-- Value of five unreduced `u64` limbs in `F5`. -/
noncomputable def evalWide5 (x : Array U64 5#usize) : F5 :=
  eval5 ((q5Limb x 0).val : F) ((q5Limb x 1).val : F) ((q5Limb x 2).val : F)
    ((q5Limb x 3).val : F) ((q5Limb x 4).val : F)

theorem abs_five (a b c d e : U32) :
    absF5 (five a b c d e) = eval5 (a.val : F) (b.val : F) (c.val : F) (d.val : F) (e.val : F) := rfl

theorem eval5_add (a b c d e f g h i j : F) :
    eval5 (a + f) (b + g) (c + h) (d + i) (e + j) = eval5 a b c d e + eval5 f g h i j := by
  simp only [eval5, map_add]; ring

theorem eval5_sub (a b c d e f g h i j : F) :
    eval5 (a - f) (b - g) (c - h) (d - i) (e - j) = eval5 a b c d e - eval5 f g h i j := by
  simp only [eval5, map_sub]; ring

theorem eval5_neg (a b c d e : F) :
    eval5 (-a) (-b) (-c) (-d) (-e) = -eval5 a b c d e := by
  simp only [eval5, map_neg]; ring

theorem eval5_smul (a b c d e s : F) :
    eval5 (a * s) (b * s) (c * s) (d * s) (e * s) = eval5 a b c d e * algebraMap F F5 s := by
  simp only [eval5, map_mul]; ring

theorem eval5_mul (a b c d e f g h i j : F) :
    let c5 := b * j + c * i + d * h + e * g
    let c6 := c * j + d * i + e * h
    let c7 := d * j + e * i
    let c8 := e * j
    eval5 (a * f + 2 * c5) (a * g + b * f + 2 * c6) (a * h + b * g + c * f + 2 * c7)
      (a * i + b * h + c * g + d * f + 2 * c8) (a * j + b * i + c * h + d * g + e * f) =
      eval5 a b c d e * eval5 f g h i j := by
  simp only [eval5, map_add, map_mul, map_ofNat]
  linear_combination
    -((algebraMap F F5 b * algebraMap F F5 j + algebraMap F F5 c * algebraMap F F5 i +
        algebraMap F F5 d * algebraMap F F5 h + algebraMap F F5 e * algebraMap F F5 g) +
      (algebraMap F F5 c * algebraMap F F5 j + algebraMap F F5 d * algebraMap F F5 i +
        algebraMap F F5 e * algebraMap F F5 h) * xF5 +
      (algebraMap F F5 d * algebraMap F F5 j + algebraMap F F5 e * algebraMap F F5 i) * xF5 ^ 2 +
      (algebraMap F F5 e * algebraMap F F5 j) * xF5 ^ 3) * root5

theorem eval5_square (a b c d e : F) :
    eval5 (a * a + b * (4 * e) + c * (4 * d))
      (a * b + a * b + c * (4 * e) + d * (2 * d))
      (a * c + a * c + b * b + d * (4 * e))
      (a * (2 * d) + (b * c + b * c) + e * (2 * e))
      (a * (2 * e) + b * (2 * d) + c * c) =
      eval5 a b c d e * eval5 a b c d e := by
  rw [← eval5_mul]
  congr 1 <;> ring

noncomputable def quinticBasis : F5 ≃ₗ[F] (Fin 5 → F) :=
  let b := AdjoinRoot.powerBasis bb_quintic_irreducible.ne_zero
  b.basis.equivFun.trans
    (LinearEquiv.funCongrLeft F F
      (finCongr ((AdjoinRoot.powerBasis_dim bb_quintic_irreducible.ne_zero).trans degree_f5)).symm)

theorem basis5 (x : Fin 5 → F) :
    quinticBasis.symm x = eval5 (x 0) (x 1) (x 2) (x 3) (x 4) := by
  let b := AdjoinRoot.powerBasis bb_quintic_irreducible.ne_zero
  have hd : b.dim = 5 := (AdjoinRoot.powerBasis_dim bb_quintic_irreducible.ne_zero).trans degree_f5
  change b.basis.equivFun.symm (fun i => x (finCongr hd i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← (finCongr hd).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fin.sum_univ_five]
  have hpow : ∀ i : Fin 5, b.basis ((finCongr hd).symm i) = xF5 ^ (i : ℕ) := by
    intro i
    rw [b.basis_eq_pow]
    simp [b, xF5]
  simp only [hpow, Algebra.smul_def, eval5, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 by decide, show ((4 : Fin 5) : ℕ) = 4 by decide,
    pow_zero, mul_one, pow_one]

theorem eval5_inj {a b c d e f g h i j : F}
    (eq : eval5 a b c d e = eval5 f g h i j) :
    a = f ∧ b = g ∧ c = h ∧ d = i ∧ e = j := by
  let u : Fin 5 → F := ![a, b, c, d, e]
  let v : Fin 5 → F := ![f, g, h, i, j]
  have h : quinticBasis.symm u = quinticBasis.symm v := by
    rw [basis5, basis5]; exact eq
  have hv : u = v := quinticBasis.symm.injective h
  exact ⟨congrFun hv 0, congrFun hv 1, congrFun hv 2, congrFun hv 3, congrFun hv 4⟩

theorem absF5_eq_zero_iff (x : baby_bear.quintic.Quintic) (hx : Canon5 x) :
    absF5 x = 0 ↔ x = baby_bear.quintic.Quintic.ZERO := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  constructor
  · intro hz
    have h0' : eval5 ((q5Limb x 0).val : F) ((q5Limb x 1).val : F) ((q5Limb x 2).val : F)
        ((q5Limb x 3).val : F) ((q5Limb x 4).val : F) = eval5 0 0 0 0 0 := by
      simpa [absF5, eval5] using hz
    obtain ⟨e0, e1, e2, e3, e4⟩ := eval5_inj h0'
    have to0 : ∀ u : U32, u.val < p → (u.val : F) = 0 → u = 0#u32 := by
      intro u hu hz
      apply UScalar.eq_of_val_eq
      have hdiv : p ∣ u.val := (ZMod.natCast_eq_zero_iff u.val p).mp hz
      exact Nat.eq_zero_of_dvd_of_lt hdiv hu
    rw [← expand_five x]
    rw [to0 _ h0 e0, to0 _ h1 e1, to0 _ h2 e2, to0 _ h3 e3, to0 _ h4 e4]
    unfold baby_bear.quintic.Quintic.ZERO; rfl
  · intro h; rw [h]; unfold baby_bear.quintic.Quintic.ZERO; simp [absF5, eval5, q5Limb]

theorem eval5_frob (a b c d e : F) :
    (eval5 a b c d e) ^ p =
      eval5 a (b * 815036133) (c * 609564788) (d * 1956349769) (e * 645581151) := by
  have hfrob : ∀ u : F, (algebraMap F F5 u) ^ p = algebraMap F F5 u := by
    intro u; rw [← map_pow, ZMod.pow_card]
  have hr2 : (815036133 : F) ^ 2 = 609564788 := by decide
  have hr3 : (815036133 : F) ^ 3 = 1956349769 := by decide
  have hr4 : (815036133 : F) ^ 4 = 645581151 := by decide
  have hp2 : (xF5 ^ 2) ^ p = algebraMap F F5 (815036133 ^ 2) * xF5 ^ 2 := by
    rw [← pow_mul, mul_comm 2 p, pow_mul, xF5_pow_p, mul_pow, ← map_pow]
  have hp3 : (xF5 ^ 3) ^ p = algebraMap F F5 (815036133 ^ 3) * xF5 ^ 3 := by
    rw [← pow_mul, mul_comm 3 p, pow_mul, xF5_pow_p, mul_pow, ← map_pow]
  have hp4 : (xF5 ^ 4) ^ p = algebraMap F F5 (815036133 ^ 4) * xF5 ^ 4 := by
    rw [← pow_mul, mul_comm 4 p, pow_mul, xF5_pow_p, mul_pow, ← map_pow]
  simp only [eval5, add_pow_char, mul_pow, hfrob, xF5_pow_p, hp2, hp3, hp4, hr2, hr3, hr4, map_mul]
  ring

theorem eval5_frob2 (a b c d e : F) :
    (eval5 a b c d e) ^ (p ^ 2) =
      eval5 a (b * 609564788) (c * 645581151) (d * 815036133) (e * 1956349769) := by
  have h1 : (815036133 : F) * 815036133 = 609564788 := by decide
  have h2 : (609564788 : F) * 609564788 = 645581151 := by decide
  have h3 : (1956349769 : F) * 1956349769 = 815036133 := by decide
  have h4 : (645581151 : F) * 645581151 = 1956349769 := by decide
  rw [sq, pow_mul, eval5_frob, eval5_frob]
  rw [mul_assoc b, h1, mul_assoc c, h2, mul_assoc d, h3, mul_assoc e, h4]

/-! ## Bounded `u64` limb arithmetic (`Fits`) and scalar reducers -/

theorem P_U64_val : baby_bear.quintic.P_U64.val = p := by unfold baby_bear.quintic.P_U64; rfl
theorem P_U32_val : baby_bear.quintic.P_U32.val = p := by unfold baby_bear.quintic.P_U32; rfl
theorem W_U64_val : baby_bear.quintic.W_U64.val = 2 := by unfold baby_bear.quintic.W_U64; rfl
theorem DTH_ROOT_val : baby_bear.quintic.DTH_ROOT.val = 815036133 := by
  unfold baby_bear.quintic.DTH_ROOT; rfl
theorem DTH_ROOT_2_val : baby_bear.quintic.DTH_ROOT_2.val = 609564788 := by
  unfold baby_bear.quintic.DTH_ROOT_2; rfl
theorem DTH_ROOT_3_val : baby_bear.quintic.DTH_ROOT_3.val = 1956349769 := by
  unfold baby_bear.quintic.DTH_ROOT_3; rfl
theorem DTH_ROOT_4_val : baby_bear.quintic.DTH_ROOT_4.val = 645581151 := by
  unfold baby_bear.quintic.DTH_ROOT_4; rfl

def udiv (x y : U64) : U64 := ⟨BitVec.udiv x.bv y.bv⟩

theorem udiv_val (x y : U64) : (udiv x y).val = x.val / y.val := BitVec.toNat_udiv

theorem divPQ (x : U64) :
    (x / baby_bear.quintic.P_U64 : Result U64) = .ok (udiv x baby_bear.quintic.P_U64) := by
  have h : baby_bear.quintic.P_U64.bv ≠ 0#64 := by
    intro heq
    have : baby_bear.quintic.P_U64.val = 0 := congrArg BitVec.toNat heq
    rw [P_U64_val] at this; exact (by decide : p ≠ 0) this
  change UScalar.div x baby_bear.quintic.P_U64 = .ok (udiv x baby_bear.quintic.P_U64)
  unfold UScalar.div
  simp [h, udiv]

theorem remPQ (x : U64) :
    (x % baby_bear.quintic.P_U64 : Result U64) = .ok (umod x baby_bear.quintic.P_U64) :=
  rem_eq _ _ (by rw [P_U64_val]; decide)

theorem umodPQ_val (x : U64) : (umod x baby_bear.quintic.P_U64).val = x.val % p := by
  rw [umod_val, P_U64_val]

/-- Bounded `u64` limb carrying field value `v`. -/
def Fits (x : U64) (cap : ℕ) (v : F) : Prop := x.val ≤ cap ∧ (x.val : F) = v

theorem fits_weaken {x : U64} {c1 c2 : ℕ} {v : F} (h : Fits x c1 v) (hle : c1 ≤ c2) :
    Fits x c2 v := ⟨le_trans h.1 hle, h.2⟩

theorem fits_cast {a : U32} (ha : a.val < p) :
    Fits (UScalar.cast .U64 a) (p - 1) (a.val : F) := by
  refine ⟨?_, ?_⟩
  · rw [cast64]; omega
  · rw [cast64]

theorem fits_u64_lt {a : U64} (ha : a.val < p) :
    Fits a (p - 1) (a.val : F) := ⟨by omega, rfl⟩

theorem fits_mul {x y : U64} {cx cy : ℕ} {vx vy : F}
    (hx : Fits x cx vx) (hy : Fits y cy vy) (hcap : cx * cy < 2 ^ 64) :
    Fits (core.num.U64.wrapping_mul x y) (cx * cy) (vx * vy) := by
  have hle : x.val * y.val ≤ cx * cy := Nat.mul_le_mul hx.1 hy.1
  have hlt : x.val * y.val < 2 ^ 64 := lt_of_le_of_lt hle hcap
  rw [Fits, wmul, Nat.mod_eq_of_lt hlt, Nat.cast_mul, hx.2, hy.2]
  exact ⟨hle, rfl⟩

theorem fits_add {x y : U64} {cx cy : ℕ} {vx vy : F}
    (hx : Fits x cx vx) (hy : Fits y cy vy) (hcap : cx + cy < 2 ^ 64) :
    Fits (core.num.U64.wrapping_add x y) (cx + cy) (vx + vy) := by
  have hle : x.val + y.val ≤ cx + cy := Nat.add_le_add hx.1 hy.1
  have hlt : x.val + y.val < 2 ^ 64 := lt_of_le_of_lt hle hcap
  rw [Fits, wadd, Nat.mod_eq_of_lt hlt, Nat.cast_add, hx.2, hy.2]
  exact ⟨hle, rfl⟩

theorem fits_shl1 {x : U64} {cx : ℕ} {vx : F}
    (hx : Fits x cx vx) (hcap : 2 * cx < 2 ^ 64) :
    Fits (U64.wrapping_shl x 1#u32) (2 * cx) (2 * vx) := by
  have hle : 2 * x.val ≤ 2 * cx := Nat.mul_le_mul_left 2 hx.1
  have hv : (U64.wrapping_shl x 1#u32).val = 2 * x.val := dbl64 (lt_of_le_of_lt hle hcap)
  rw [Fits, hv, Nat.cast_mul, Nat.cast_ofNat, hx.2]
  exact ⟨hle, rfl⟩

theorem fits_shl2 {x : U64} {cx : ℕ} {vx : F}
    (hx : Fits x cx vx) (hcap : 4 * cx < 2 ^ 64) :
    Fits (U64.wrapping_shl x 2#u32) (4 * cx) (4 * vx) := by
  have hle : x.val * 4 ≤ 4 * cx := by have := hx.1; omega
  have hv : (U64.wrapping_shl x 2#u32).val = x.val * 4 := by
    have h := shl64 (by decide : (2#u32).val < 64) (by change x.val * 2 ^ 2 < 2 ^ 64; omega)
    simpa using h
  rw [Fits, hv, Nat.cast_mul, Nat.cast_ofNat, hx.2]
  exact ⟨hle, by ring⟩

theorem fits_rem {x : U64} {cx : ℕ} {vx : F} (hx : Fits x cx vx) :
    Fits (umod x baby_bear.quintic.P_U64) (p - 1) vx := by
  rw [Fits, umodPQ_val]
  refine ⟨Nat.le_pred_of_lt (Nat.mod_lt _ (by decide)), ?_⟩
  rw [ZMod.natCast_mod, hx.2]

/-- **`fold_u64`**: reduces any `u64` modulo `P` to `[0, P)`. -/
theorem fold_u64_correct (x : U64) :
    ∃ r : U64, baby_bear.quintic.fold_u64 x = .ok r ∧ r.val < p ∧ (r.val : F) = (x.val : F) := by
  unfold baby_bear.quintic.fold_u64
  rw [remPQ]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [umodPQ_val]; exact Nat.mod_lt _ (by decide)
  · rw [umodPQ_val, ZMod.natCast_mod]

/-- **`red1`**: reduces any `u64` modulo `P` to a canonical `u32`. -/
theorem red1_correct (x : U64) :
    ∃ r : U32, baby_bear.quintic.red1 x = .ok r ∧ r.val < p ∧ (r.val : F) = (x.val : F) := by
  unfold baby_bear.quintic.red1
  rw [remPQ]
  simp only [bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [cast32v, umodPQ_val]; exact canon_lt _
  · rw [cast32v, umodPQ_val, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : p < 2 ^ 32)),
      ZMod.natCast_mod]

/-- **`red_u64`**: reduces any `u64` modulo `P` to a canonical `u32`. -/
theorem red_u64_correct (x : U64) :
    ∃ r : U32, baby_bear.quintic.red_u64 x = .ok r ∧ r.val < p ∧ (r.val : F) = (x.val : F) := by
  unfold baby_bear.quintic.red_u64
  rw [remPQ]
  simp only [bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [cast32v, umodPQ_val]; exact canon_lt _
  · rw [cast32v, umodPQ_val, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : p < 2 ^ 32)),
      ZMod.natCast_mod]

theorem fits_red1 {x : U64} {cx : ℕ} {vx : F} (hx : Fits x cx vx) :
    ∃ r : U32, baby_bear.quintic.red1 x = .ok r ∧ r.val < p ∧ (r.val : F) = vx := by
  obtain ⟨r, hr, hlt, hv⟩ := red1_correct x
  exact ⟨r, hr, hlt, hv.trans hx.2⟩

theorem fits_fold {x : U64} {cx : ℕ} {vx : F} (hx : Fits x cx vx) :
    ∃ r : U64, baby_bear.quintic.fold_u64 x = .ok r ∧ Fits r (p - 1) vx := by
  obtain ⟨r, hr, hlt, hv⟩ := fold_u64_correct x
  exact ⟨r, hr, Nat.le_pred_of_lt hlt, hv.trans hx.2⟩

/-! ## Constants and constructors -/

theorem zero_correct : Canon5 baby_bear.quintic.Quintic.ZERO ∧ absF5 baby_bear.quintic.Quintic.ZERO = 0 := by
  unfold baby_bear.quintic.Quintic.ZERO
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  simp [absF5, eval5, q5Limb]

theorem one_correct : Canon5 baby_bear.quintic.Quintic.ONE ∧ absF5 baby_bear.quintic.Quintic.ONE = 1 := by
  unfold baby_bear.quintic.Quintic.ONE
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  simp [absF5, eval5, q5Limb]

theorem x_correct : Canon5 baby_bear.quintic.Quintic.X ∧ absF5 baby_bear.quintic.Quintic.X = xF5 := by
  unfold baby_bear.quintic.Quintic.X
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  simp [absF5, eval5, q5Limb]

theorem from_base_correct (v : baby_bear.BabyBear) (hv : v.val < p) :
    ∃ z, baby_bear.quintic.Quintic.from_base v = .ok z ∧ Canon5 z ∧
      absF5 z = algebraMap F F5 (v.val : F) := by
  have h0p : (0#u32).val < p := by decide
  refine ⟨five v 0#u32 0#u32 0#u32 0#u32, rfl, ?_, ?_⟩
  · simp only [Canon5, q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    exact ⟨hv, h0p, h0p, h0p, h0p⟩
  · simp [abs_five, eval5]

theorem to_limbs_correct (x : baby_bear.quintic.Quintic) :
    baby_bear.quintic.Quintic.to_limbs x = .ok x := rfl

open Classical in
theorem from_limbs_correct (limbs : Array U32 5#usize) :
    baby_bear.quintic.Quintic.from_limbs limbs =
      .ok (if Canon5 limbs then some limbs else none) := by
  have ltP : ∀ u : U32, (u < baby_bear.quintic.P_U32) ↔ u.val < p := fun u => by
    change u.val < baby_bear.quintic.P_U32.val ↔ _; rw [P_U32_val]
  unfold baby_bear.quintic.Quintic.from_limbs
  simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_ok]
  by_cases h0 : (q5Limb limbs 0).val < p <;>
  by_cases h1 : (q5Limb limbs 1).val < p <;>
  by_cases h2 : (q5Limb limbs 2).val < p <;>
  by_cases h3 : (q5Limb limbs 3).val < p <;>
  by_cases h4 : (q5Limb limbs 4).val < p <;>
  simp [Canon5, ltP, h0, h1, h2, h3, h4]

/-! ## Basic arithmetic (`add`, `sub`, `neg`, `double`, `mul_base`, `add_base`) -/

private theorem add_limb_ok (a b : U32) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : U32,
      baby_bear.quintic.red1
        (core.num.U64.wrapping_add (core.num.U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b))
          baby_bear.quintic.P_U64) = .ok r ∧
      r.val < p ∧ (r.val : F) = (a.val : F) + (b.val : F) := by
  have hp0 : ((p : ℕ) : F) = 0 := ZMod.natCast_self p
  have hP : Fits baby_bear.quintic.P_U64 p 0 := ⟨le_of_eq P_U64_val, by rw [P_U64_val, hp0]⟩
  have hsum := fits_add (fits_add (fits_cast ha) (fits_cast hb) (by decide)) hP (by decide)
  obtain ⟨r, hr, hlt, hv⟩ := fits_red1 hsum
  exact ⟨r, hr, hlt, by simpa using hv⟩

theorem add_correct (x y : baby_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, baby_bear.quintic.Quintic.add x y = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x + absF5 y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  obtain ⟨z0, e0, c0, v0⟩ := add_limb_ok _ _ x0 y0
  obtain ⟨z1, e1, c1, v1⟩ := add_limb_ok _ _ x1 y1
  obtain ⟨z2, e2, c2, v2⟩ := add_limb_ok _ _ x2 y2
  obtain ⟨z3, e3, c3, v3⟩ := add_limb_ok _ _ x3 y3
  obtain ⟨z4, e4, c4, v4⟩ := add_limb_ok _ _ x4 y4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.add
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_add]; rfl

private theorem sub_P2_ok : baby_bear.quintic.Quintic.sub.P2 = .ok (4026531842#u64) := by
  unfold baby_bear.quintic.Quintic.sub.P2 baby_bear.quintic.P_U64; rfl

private theorem sub_limb_ok (a b : U32) (ha : a.val < p) (hb : b.val < p) :
    ∃ r : U32,
      baby_bear.quintic.red1
        (core.num.U64.wrapping_sub (core.num.U64.wrapping_add (UScalar.cast .U64 a) 4026531842#u64)
          (UScalar.cast .U64 b)) = .ok r ∧
      r.val < p ∧ (r.val : F) = (a.val : F) - (b.val : F) := by
  obtain ⟨r, hr, hlt, hv⟩ := red1_correct _
  refine ⟨r, hr, hlt, ?_⟩
  rw [hv]
  have hv2 : (core.num.U64.wrapping_sub
      (core.num.U64.wrapping_add (UScalar.cast .U64 a) 4026531842#u64) (UScalar.cast .U64 b)).val =
      a.val + 2 * p - b.val := by
    rw [wsub, wadd, cast64, cast64]
    have h1 : a.val + (4026531842#u64).val < 2 ^ 64 := by
      change a.val + 4026531842 < 2 ^ 64; simp only [p, BabyBear.p] at *; omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : a.val + 4026531842 + (2 ^ 64 - b.val) = 2 ^ 64 + (a.val + 2 * p - b.val) := by
      simp only [p, BabyBear.p] at *; omega
    change (a.val + 4026531842 + (2 ^ 64 - b.val)) % 2 ^ 64 = _
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at *; omega)]
  rw [hv2, Nat.cast_sub (by simp only [p, BabyBear.p] at *; omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]
  ring

theorem sub_correct (x y : baby_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, baby_bear.quintic.Quintic.sub x y = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x - absF5 y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  obtain ⟨z0, e0, c0, v0⟩ := sub_limb_ok _ _ x0 y0
  obtain ⟨z1, e1, c1, v1⟩ := sub_limb_ok _ _ x1 y1
  obtain ⟨z2, e2, c2, v2⟩ := sub_limb_ok _ _ x2 y2
  obtain ⟨z3, e3, c3, v3⟩ := sub_limb_ok _ _ x3 y3
  obtain ⟨z4, e4, c4, v4⟩ := sub_limb_ok _ _ x4 y4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.sub
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, sub_P2_ok, lift, bind_ok,
      e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_sub]; rfl

private theorem neg_limb_ok (a : U32) (ha : a.val < p) :
    ∃ r : U32,
      baby_bear.quintic.red1 (core.num.U64.wrapping_sub baby_bear.quintic.P_U64 (UScalar.cast .U64 a)) = .ok r ∧
      r.val < p ∧ (r.val : F) = -(a.val : F) := by
  obtain ⟨r, hr, hlt, hv⟩ := red1_correct _
  refine ⟨r, hr, hlt, ?_⟩
  rw [hv]
  have hv2 : (core.num.U64.wrapping_sub baby_bear.quintic.P_U64 (UScalar.cast .U64 a)).val = p - a.val := by
    rw [wsub, P_U64_val, cast64]
    have h2 : p + (2 ^ 64 - a.val) = 2 ^ 64 + (p - a.val) := by simp only [p, BabyBear.p] at *; omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at *; omega)]
  rw [hv2, Nat.cast_sub (by omega), ZMod.natCast_self]; ring

theorem neg_correct (x : baby_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, baby_bear.quintic.Quintic.neg x = .ok z ∧ Canon5 z ∧ absF5 z = -absF5 x := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨z0, e0, c0, v0⟩ := neg_limb_ok _ x0
  obtain ⟨z1, e1, c1, v1⟩ := neg_limb_ok _ x1
  obtain ⟨z2, e2, c2, v2⟩ := neg_limb_ok _ x2
  obtain ⟨z3, e3, c3, v3⟩ := neg_limb_ok _ x3
  obtain ⟨z4, e4, c4, v4⟩ := neg_limb_ok _ x4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.neg
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_neg]; rfl

theorem double_correct (x : baby_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, baby_bear.quintic.Quintic.double x = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x + absF5 x := by
  unfold baby_bear.quintic.Quintic.double
  exact add_correct x x hx hx

theorem mul_base_correct (x : baby_bear.quintic.Quintic) (y : baby_bear.BabyBear)
    (hx : Canon5 x) (hy : y.val < p) :
    ∃ z, baby_bear.quintic.Quintic.mul_base x y = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 x * algebraMap F F5 (y.val : F) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨z0, e0, c0, v0⟩ := fits_red1 (fits_mul (fits_cast x0) (fits_cast hy) (by decide))
  obtain ⟨z1, e1, c1, v1⟩ := fits_red1 (fits_mul (fits_cast x1) (fits_cast hy) (by decide))
  obtain ⟨z2, e2, c2, v2⟩ := fits_red1 (fits_mul (fits_cast x2) (fits_cast hy) (by decide))
  obtain ⟨z3, e3, c3, v3⟩ := fits_red1 (fits_mul (fits_cast x3) (fits_cast hy) (by decide))
  obtain ⟨z4, e4, c4, v4⟩ := fits_red1 (fits_mul (fits_cast x4) (fits_cast hy) (by decide))
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.mul_base
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_smul]; rfl

theorem add_base_correct (x : baby_bear.quintic.Quintic) (c : U32)
    (hx : Canon5 x) (hc : c.val < p) :
    ∃ z, baby_bear.quintic.Quintic.add_base x c = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 x + algebraMap F F5 (c.val : F) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨z0, e0, c0, v0⟩ := add_limb_ok _ _ x0 hc
  refine ⟨five z0 (q5Limb x 1) (q5Limb x 2) (q5Limb x 3) (q5Limb x 4), ?_,
    ⟨c0, x1, x2, x3, x4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.add_base
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e0]
    rfl
  · rw [abs_five, v0, absF5]; simp only [eval5, map_add]; ring

/-! ## Delayed-reduction multiplication (`mul_raw`, `mul_lazy`, `mul_double`, `mul`, `mul_add`, `square`) -/

/-- Upper bound for limbs of `mul_raw`: `3 * (p - 1)`. -/
abbrev rawCap : ℕ := 3 * (p - 1)

/-- Upper bound for limbs of `mul_lazy`: `4 * (p - 1)^2 + 2 * (p - 1)`. -/
abbrev lazyCap : ℕ := 4 * (p - 1) * (p - 1) + 2 * (p - 1)

theorem mul_raw_correct (x y : baby_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ r : Array U64 5#usize, baby_bear.quintic.Quintic.mul_raw x y = .ok r ∧
      (∀ i < 5, (q5Limb r i).val ≤ rawCap) ∧ evalWide5 r = absF5 x * absF5 y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have c5_f := fits_add (fits_add (fits_add
      (fits_mul (fits_cast x1) (fits_cast y4) P2)
      (fits_mul (fits_cast x2) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y1) P2) (by decide)
  obtain ⟨c5, ec5, fc5⟩ := fits_fold c5_f
  obtain ⟨l0, el0, fl0⟩ := fits_fold (fits_mul (fits_cast x0) (fits_cast y0) P2)
  have r0_f := fits_add fl0 (fits_shl1 fc5 (by decide)) (by decide)
  have c6_f := fits_add (fits_add
      (fits_mul (fits_cast x2) (fits_cast y4) P2)
      (fits_mul (fits_cast x3) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y2) P2) (by decide)
  obtain ⟨c6, ec6, fc6⟩ := fits_fold c6_f
  obtain ⟨l1, el1, fl1⟩ := fits_fold (fits_add
      (fits_mul (fits_cast x0) (fits_cast y1) P2)
      (fits_mul (fits_cast x1) (fits_cast y0) P2) (by decide))
  have r1_f := fits_add fl1 (fits_shl1 fc6 (by decide)) (by decide)
  have c7_f := fits_add
      (fits_mul (fits_cast x3) (fits_cast y4) P2)
      (fits_mul (fits_cast x4) (fits_cast y3) P2) (by decide)
  obtain ⟨c7, ec7, fc7⟩ := fits_fold c7_f
  obtain ⟨l2, el2, fl2⟩ := fits_fold (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y2) P2)
      (fits_mul (fits_cast x1) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y0) P2) (by decide))
  have r2_f := fits_add fl2 (fits_shl1 fc7 (by decide)) (by decide)
  obtain ⟨c8, ec8, fc8⟩ := fits_fold (fits_mul (fits_cast x4) (fits_cast y4) P2)
  obtain ⟨l3, el3, fl3⟩ := fits_fold (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y3) P2)
      (fits_mul (fits_cast x1) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y0) P2) (by decide))
  have r3_f := fits_add fl3 (fits_shl1 fc8 (by decide)) (by decide)
  obtain ⟨p4, ep4, fp4⟩ := fits_fold (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y4) P2)
      (fits_mul (fits_cast x1) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y1) P2) (by decide))
  obtain ⟨r4, er4, fr4⟩ := fits_fold (fits_add fp4 (fits_mul (fits_cast x4) (fits_cast y0) P2) (by decide))
  refine ⟨five (core.num.U64.wrapping_add l0 (U64.wrapping_shl c5 1#u32))
    (core.num.U64.wrapping_add l1 (U64.wrapping_shl c6 1#u32))
    (core.num.U64.wrapping_add l2 (U64.wrapping_shl c7 1#u32))
    (core.num.U64.wrapping_add l3 (U64.wrapping_shl c8 1#u32)) r4, ?_, ?_, ?_⟩
  · unfold baby_bear.quintic.Quintic.mul_raw
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok,
      ec5, el0, ec6, el1, ec7, el2, ec8, el3, ep4, er4]
    rfl
  · intro i hi
    interval_cases i
    · exact le_trans r0_f.1 (by decide)
    · exact le_trans r1_f.1 (by decide)
    · exact le_trans r2_f.1 (by decide)
    · exact le_trans r3_f.1 (by decide)
    · exact le_trans fr4.1 (by decide)
  · simp only [evalWide5, q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    rw [r0_f.2, r1_f.2, r2_f.2, r3_f.2, fr4.2, absF5, absF5, ← eval5_mul]

theorem mul_lazy_correct (x y : baby_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ r : Array U64 5#usize, baby_bear.quintic.Quintic.mul_lazy x y = .ok r ∧
      (∀ i < 5, (q5Limb r i).val ≤ lazyCap) ∧ evalWide5 r = absF5 x * absF5 y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have fc5 := fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x1) (fits_cast y4) P2)
      (fits_mul (fits_cast x2) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y1) P2) (by decide))
  have r0_f := fits_add (fits_mul (fits_cast x0) (fits_cast y0) P2) (fits_shl1 fc5 (by decide)) (by decide)
  have fc6 := fits_rem (fits_add (fits_add
      (fits_mul (fits_cast x2) (fits_cast y4) P2)
      (fits_mul (fits_cast x3) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y2) P2) (by decide))
  have r1_f := fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y1) P2)
      (fits_mul (fits_cast x1) (fits_cast y0) P2) (by decide))
      (fits_shl1 fc6 (by decide)) (by decide)
  have fc7 := fits_rem (fits_add
      (fits_mul (fits_cast x3) (fits_cast y4) P2)
      (fits_mul (fits_cast x4) (fits_cast y3) P2) (by decide))
  have r2_f := fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y2) P2)
      (fits_mul (fits_cast x1) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y0) P2) (by decide))
      (fits_shl1 fc7 (by decide)) (by decide)
  have fc8 := fits_rem (fits_mul (fits_cast x4) (fits_cast y4) P2)
  have r3_f := fits_add (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y3) P2)
      (fits_mul (fits_cast x1) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y0) P2) (by decide))
      (fits_shl1 fc8 (by decide)) (by decide)
  have fp4 := fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y4) P2)
      (fits_mul (fits_cast x1) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y1) P2) (by decide))
  have r4_f := fits_add fp4 (fits_mul (fits_cast x4) (fits_cast y0) P2) (by decide)
  let c5 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 (q5Limb y 4)))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 3))))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 2))))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 1))))
      baby_bear.quintic.P_U64
  let r0 := core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 (q5Limb y 0)))
      (U64.wrapping_shl c5 1#u32)
  let c6 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 4)))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 3))))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 2))))
      baby_bear.quintic.P_U64
  let r1 := core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 (q5Limb y 1)))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 (q5Limb y 0))))
      (U64.wrapping_shl c6 1#u32)
  let c7 := umod (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 4)))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 3))))
      baby_bear.quintic.P_U64
  let r2 := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 (q5Limb y 2)))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 (q5Limb y 1))))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 0))))
      (U64.wrapping_shl c7 1#u32)
  let c8 := umod (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 4)))
      baby_bear.quintic.P_U64
  let r3 := core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 (q5Limb y 3)))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 (q5Limb y 2))))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 1))))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 0))))
      (U64.wrapping_shl c8 1#u32)
  let p4 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 (q5Limb y 4)))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 (q5Limb y 3))))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 (q5Limb y 2))))
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 (q5Limb y 1))))
      baby_bear.quintic.P_U64
  let r4 := core.num.U64.wrapping_add p4
      (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 (q5Limb y 0)))
  refine ⟨five r0 r1 r2 r3 r4, ?_, ?_, ?_⟩
  · unfold baby_bear.quintic.Quintic.mul_lazy
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ, bind_ok]
    rfl
  · intro i hi
    interval_cases i
    · exact le_trans r0_f.1 (by decide)
    · exact le_trans r1_f.1 (by decide)
    · exact le_trans r2_f.1 (by decide)
    · exact le_trans r3_f.1 (by decide)
    · exact le_trans r4_f.1 (by decide)
  · simp only [evalWide5, q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    rw [r0_f.2, r1_f.2, r2_f.2, r3_f.2, r4_f.2, absF5, absF5, ← eval5_mul]

theorem mul_double_correct (x y : baby_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, baby_bear.quintic.Quintic.mul_double x y = .ok z ∧ Canon5 z ∧
      absF5 z = 2 * (absF5 x * absF5 y) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have fc5 := fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x1) (fits_cast y4) P2)
      (fits_mul (fits_cast x2) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y1) P2) (by decide))
  have s0_f := fits_add (fits_mul (fits_cast x0) (fits_cast y0) P2) (fits_shl1 fc5 (by decide)) (by decide)
  have fc6 := fits_rem (fits_add (fits_add
      (fits_mul (fits_cast x2) (fits_cast y4) P2)
      (fits_mul (fits_cast x3) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast y2) P2) (by decide))
  have s1_f := fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y1) P2)
      (fits_mul (fits_cast x1) (fits_cast y0) P2) (by decide))
      (fits_shl1 fc6 (by decide)) (by decide)
  have fc7 := fits_rem (fits_add
      (fits_mul (fits_cast x3) (fits_cast y4) P2)
      (fits_mul (fits_cast x4) (fits_cast y3) P2) (by decide))
  have s2_f := fits_add (fits_rem (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y2) P2)
      (fits_mul (fits_cast x1) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y0) P2) (by decide)))
      (fits_shl1 fc7 (by decide)) (by decide)
  have fc8 := fits_rem (fits_mul (fits_cast x4) (fits_cast y4) P2)
  have s3_f := fits_add (fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y3) P2)
      (fits_mul (fits_cast x1) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y1) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y0) P2) (by decide)))
      (fits_shl1 fc8 (by decide)) (by decide)
  have fp4 := fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast y4) P2)
      (fits_mul (fits_cast x1) (fits_cast y3) P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast y2) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast y1) P2) (by decide))
  have s4_f := fits_add fp4 (fits_mul (fits_cast x4) (fits_cast y0) P2) (by decide)
  obtain ⟨z0, e0, c0, v0⟩ := fits_red1 (fits_add s0_f s0_f (by decide))
  obtain ⟨z1, e1, c1, v1⟩ := fits_red1 (fits_add s1_f s1_f (by decide))
  obtain ⟨z2, e2, c2, v2⟩ := fits_red1 (fits_add s2_f s2_f (by decide))
  obtain ⟨z3, e3, c3, v3⟩ := fits_red1 (fits_add s3_f s3_f (by decide))
  obtain ⟨z4, e4, c4, v4⟩ := fits_red1 (fits_add s4_f s4_f (by decide))
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.mul_double
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ, bind_ok,
      e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_add]
    have hm : eval5
        (((q5Limb x 0).val : F) * ((q5Limb y 0).val : F) +
          2 * (((q5Limb x 1).val : F) * ((q5Limb y 4).val : F) + ((q5Limb x 2).val : F) * ((q5Limb y 3).val : F) +
            ((q5Limb x 3).val : F) * ((q5Limb y 2).val : F) + ((q5Limb x 4).val : F) * ((q5Limb y 1).val : F)))
        (((q5Limb x 0).val : F) * ((q5Limb y 1).val : F) + ((q5Limb x 1).val : F) * ((q5Limb y 0).val : F) +
          2 * (((q5Limb x 2).val : F) * ((q5Limb y 4).val : F) + ((q5Limb x 3).val : F) * ((q5Limb y 3).val : F) +
            ((q5Limb x 4).val : F) * ((q5Limb y 2).val : F)))
        (((q5Limb x 0).val : F) * ((q5Limb y 2).val : F) + ((q5Limb x 1).val : F) * ((q5Limb y 1).val : F) +
          ((q5Limb x 2).val : F) * ((q5Limb y 0).val : F) +
          2 * (((q5Limb x 3).val : F) * ((q5Limb y 4).val : F) + ((q5Limb x 4).val : F) * ((q5Limb y 3).val : F)))
        (((q5Limb x 0).val : F) * ((q5Limb y 3).val : F) + ((q5Limb x 1).val : F) * ((q5Limb y 2).val : F) +
          ((q5Limb x 2).val : F) * ((q5Limb y 1).val : F) + ((q5Limb x 3).val : F) * ((q5Limb y 0).val : F) +
          2 * (((q5Limb x 4).val : F) * ((q5Limb y 4).val : F)))
        (((q5Limb x 0).val : F) * ((q5Limb y 4).val : F) + ((q5Limb x 1).val : F) * ((q5Limb y 3).val : F) +
          ((q5Limb x 2).val : F) * ((q5Limb y 2).val : F) + ((q5Limb x 3).val : F) * ((q5Limb y 1).val : F) +
          ((q5Limb x 4).val : F) * ((q5Limb y 0).val : F)) = absF5 x * absF5 y := by
      rw [absF5, absF5, ← eval5_mul]
    rw [hm]; ring

theorem mul_correct (x y : baby_bear.quintic.Quintic) (hx : Canon5 x) (hy : Canon5 y) :
    ∃ z, baby_bear.quintic.Quintic.mul x y = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x * absF5 y := by
  obtain ⟨r, hr, _, hv⟩ := mul_lazy_correct x y hx hy
  obtain ⟨z0, e0, c0, v0⟩ := red1_correct (q5Limb r 0)
  obtain ⟨z1, e1, c1, v1⟩ := red1_correct (q5Limb r 1)
  obtain ⟨z2, e2, c2, v2⟩ := red1_correct (q5Limb r 2)
  obtain ⟨z3, e3, c3, v3⟩ := red1_correct (q5Limb r 3)
  obtain ⟨z4, e4, c4, v4⟩ := red1_correct (q5Limb r 4)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.mul
    simp only [hr, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4]; exact hv

theorem mul_add_correct (x y w : baby_bear.quintic.Quintic)
    (hx : Canon5 x) (hy : Canon5 y) (hw : Canon5 w) :
    ∃ z, baby_bear.quintic.Quintic.mul_add x y w = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 x * absF5 y + absF5 w := by
  obtain ⟨r, hr, hcap, hv⟩ := mul_lazy_correct x y hx hy
  obtain ⟨w0, w1, w2, w3, w4⟩ := hw
  have step : ∀ i < 5, ∀ (wi : U32), wi.val < p →
      ∃ zi, baby_bear.quintic.red1 (core.num.U64.wrapping_add (q5Limb r i) (UScalar.cast .U64 wi)) = .ok zi ∧
        zi.val < p ∧ (zi.val : F) = ((q5Limb r i).val : F) + (wi.val : F) := by
    intro i hi wi hwi
    exact fits_red1 (fits_add ⟨hcap i hi, rfl⟩ (fits_cast hwi) (by decide))
  obtain ⟨z0, e0, c0, v0⟩ := step 0 (by decide) _ w0
  obtain ⟨z1, e1, c1, v1⟩ := step 1 (by decide) _ w1
  obtain ⟨z2, e2, c2, v2⟩ := step 2 (by decide) _ w2
  obtain ⟨z3, e3, c3, v3⟩ := step 3 (by decide) _ w3
  obtain ⟨z4, e4, c4, v4⟩ := step 4 (by decide) _ w4
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.mul_add
    simp only [hr, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_add]; rw [← hv]; rfl

theorem square_correct (x : baby_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, baby_bear.quintic.Quintic.square x = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x * absF5 x := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have fd32 := fits_rem (fits_shl1 (fits_cast x3) (by decide))
  have fd42 := fits_rem (fits_shl1 (fits_cast x4) (by decide))
  have fd34 := fits_rem (fits_shl2 (fits_cast x3) (by decide))
  have fd44 := fits_rem (fits_shl2 (fits_cast x4) (by decide))
  obtain ⟨z0, e0, c0, v0⟩ := fits_red1 (fits_add (fits_add
      (fits_mul (fits_cast x0) (fits_cast x0) P2)
      (fits_mul (fits_cast x1) fd44 P2) (by decide))
      (fits_mul (fits_cast x2) fd34 P2) (by decide))
  have ft1 := fits_mul (fits_cast x0) (fits_cast x1) P2
  obtain ⟨z1, e1, c1, v1⟩ := fits_red1 (fits_add (fits_add (fits_add ft1 ft1 (by decide))
      (fits_mul (fits_cast x2) fd44 P2) (by decide))
      (fits_mul (fits_cast x3) fd32 P2) (by decide))
  have ft2 := fits_mul (fits_cast x0) (fits_cast x2) P2
  obtain ⟨z2, e2, c2, v2⟩ := fits_red1 (fits_add (fits_add (fits_add ft2 ft2 (by decide))
      (fits_mul (fits_cast x1) (fits_cast x1) P2) (by decide))
      (fits_mul (fits_cast x3) fd44 P2) (by decide))
  have ft3 := fits_mul (fits_cast x1) (fits_cast x2) P2
  obtain ⟨z3, e3, c3, v3⟩ := fits_red1 (fits_add (fits_add
      (fits_mul (fits_cast x0) fd32 P2)
      (fits_add ft3 ft3 (by decide)) (by decide))
      (fits_mul (fits_cast x4) fd42 P2) (by decide))
  obtain ⟨z4, e4, c4, v4⟩ := fits_red1 (fits_add (fits_add
      (fits_mul (fits_cast x0) fd42 P2)
      (fits_mul (fits_cast x1) fd32 P2) (by decide))
      (fits_mul (fits_cast x2) (fits_cast x2) P2) (by decide))
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.square
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ, bind_ok,
      e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, eval5_square]; rfl

theorem pow5_correct (x : baby_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, baby_bear.quintic.Quintic.pow5 x = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ 5 := by
  obtain ⟨s, hs, cs, vs⟩ := square_correct x hx
  obtain ⟨q, hq, cq, vq⟩ := square_correct s cs
  obtain ⟨z, hz, cz, vz⟩ := mul_correct q x cq hx
  refine ⟨z, ?_, cz, ?_⟩
  · unfold baby_bear.quintic.Quintic.pow5; simp only [hs, hq, hz, bind_ok]
  · rw [vz, vq, vs]; ring

private theorem pow_loop_step (e : U64) (base acc : baby_bear.quintic.Quintic) :
    baby_bear.quintic.Quintic.pow_loop e base acc =
      (do let r ← baby_bear.quintic.Quintic.pow_loop.body e base acc
          match r with
          | .cont (e1, b1, a1) => baby_bear.quintic.Quintic.pow_loop e1 b1 a1
          | .done y => ok y) := by
  unfold baby_bear.quintic.Quintic.pow_loop; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

theorem pow_correct (x : baby_bear.quintic.Quintic) (exp : U64) (hx : Canon5 x) :
    ∃ z, baby_bear.quintic.Quintic.pow x exp = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ exp.val := by
  have hloop : ∀ (n : ℕ) (e : U64) (base acc : baby_bear.quintic.Quintic),
      e.val < n → Canon5 base → Canon5 acc →
      ∃ z, baby_bear.quintic.Quintic.pow_loop e base acc = .ok z ∧ Canon5 z ∧
        absF5 z = absF5 acc * absF5 base ^ e.val := by
    intro n
    induction n with
    | zero => intro e _ _ h; omega
    | succ n ih =>
      intro e base acc he hbase hacc
      rw [pow_loop_step]
      unfold baby_bear.quintic.Quintic.pow_loop.body
      by_cases h0 : e > 0#u64
      · have he0 : e.val > 0 := h0
        simp only [h0, ↓reduceIte, lift, bind_ok]
        let e1 := Std.U64.wrapping_shr e 1#u32
        have hshr_val : e1.val = e.val / 2 := by
          change (e.bv >>> (1 % 64)).toNat = e.bv.toNat / 2
          rw [BitVec.toNat_ushiftRight]
          exact Nat.shiftRight_eq_div_pow e.bv.toNat 1
        have hlt_shr : e1.val < n := by rw [hshr_val]; omega
        have hbit : (e &&& 1#u64).val = e.val % 2 := by
          rw [UScalar.val_and, UScalar.ofNatCore_val_eq]
          exact Nat.and_one_is_mod e.val
        have step_acc : ∃ acc1,
            (if (e &&& 1#u64) = 1#u64 then baby_bear.quintic.Quintic.mul acc base else .ok acc) = .ok acc1 ∧
            Canon5 acc1 ∧ absF5 acc1 = absF5 acc * absF5 base ^ (e.val % 2) := by
          by_cases hb : (e &&& 1#u64) = 1#u64
          · have hm : e.val % 2 = 1 := by rw [← hbit, hb]; rfl
            obtain ⟨a1, ha1, ca1, va1⟩ := mul_correct acc base hacc hbase
            exact ⟨a1, by simp [hb, ha1], ca1, by rw [hm, pow_one, va1]⟩
          · have hm : e.val % 2 = 0 := by
              have hle : e.val % 2 < 2 := Nat.mod_lt _ (by decide)
              have hne : e.val % 2 ≠ 1 := fun h => hb (UScalar.eq_of_val_eq (by rw [hbit, h]; rfl))
              omega
            exact ⟨acc, by simp [hb], hacc, by rw [hm, pow_zero, mul_one]⟩
        obtain ⟨acc1, hacc1_eq, cacc1, vacc1⟩ := step_acc
        rw [hacc1_eq]
        simp only [bind_ok]
        by_cases hgt : e1 > 0#u64
        · obtain ⟨b1, hb1, cb1, vb1⟩ := square_correct base hbase
          obtain ⟨z, hz, cz, vz⟩ := ih e1 b1 acc1 hlt_shr cb1 cacc1
          refine ⟨z, ?_, cz, ?_⟩
          · simp only [show (Std.U64.wrapping_shr e 1#u32 > 0#u64) from hgt, ↓reduceIte, hb1, bind_ok]
            exact hz
          · rw [vz, vacc1, vb1, ← sq, ← pow_mul, mul_assoc, ← pow_add, hshr_val]
            congr 2; omega
        · have heq0 : e1.val = 0 := by
            change ¬ (e1.val > 0) at hgt; omega
          obtain ⟨z, hz, cz, vz⟩ := ih e1 base acc1 hlt_shr hbase cacc1
          refine ⟨z, ?_, cz, ?_⟩
          · simp only [show ¬(Std.U64.wrapping_shr e 1#u32 > 0#u64) from hgt, ↓reduceIte, bind_ok]
            exact hz
          · rw [vz, vacc1, heq0, pow_zero, mul_one]
            have : e.val = e.val % 2 := by rw [hshr_val] at heq0; omega
            rw [← this]
      · have he0 : e.val = 0 := by change ¬ (e.val > 0) at h0; omega
        simp only [h0, ↓reduceIte, bind_ok]
        exact ⟨acc, rfl, hacc, by rw [he0, pow_zero, mul_one]⟩
  unfold baby_bear.quintic.Quintic.pow
  obtain ⟨z, hz, cz, vz⟩ := hloop (exp.val + 1) exp x baby_bear.quintic.Quintic.ONE (by omega) hx one_correct.1
  exact ⟨z, hz, cz, by rw [vz, one_correct.2, one_mul]⟩

/-! ## Frobenius maps and Itoh-Tsujii inversion -/

theorem frobenius_correct (x : baby_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, baby_bear.quintic.Quintic.frobenius x = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ p := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have r1 : Fits baby_bear.quintic.DTH_ROOT (p - 1) 815036133 :=
    ⟨by rw [DTH_ROOT_val]; decide, by rw [DTH_ROOT_val]; norm_num⟩
  have r2 : Fits baby_bear.quintic.DTH_ROOT_2 (p - 1) 609564788 :=
    ⟨by rw [DTH_ROOT_2_val]; decide, by rw [DTH_ROOT_2_val]; norm_num⟩
  have r3 : Fits baby_bear.quintic.DTH_ROOT_3 (p - 1) 1956349769 :=
    ⟨by rw [DTH_ROOT_3_val]; decide, by rw [DTH_ROOT_3_val]; norm_num⟩
  have r4 : Fits baby_bear.quintic.DTH_ROOT_4 (p - 1) 645581151 :=
    ⟨by rw [DTH_ROOT_4_val]; decide, by rw [DTH_ROOT_4_val]; norm_num⟩
  obtain ⟨z1, e1, c1, v1⟩ := fits_red1 (fits_mul (fits_cast x1) r1 P2)
  obtain ⟨z2, e2, c2, v2⟩ := fits_red1 (fits_mul (fits_cast x2) r2 P2)
  obtain ⟨z3, e3, c3, v3⟩ := fits_red1 (fits_mul (fits_cast x3) r3 P2)
  obtain ⟨z4, e4, c4, v4⟩ := fits_red1 (fits_mul (fits_cast x4) r4 P2)
  refine ⟨five (q5Limb x 0) z1 z2 z3 z4, ?_, ⟨x0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.frobenius
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v1, v2, v3, v4, ← eval5_frob]; rfl

theorem frobenius2_correct (x : baby_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ z, baby_bear.quintic.Quintic.frobenius2 x = .ok z ∧ Canon5 z ∧ absF5 z = absF5 x ^ (p ^ 2) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have r1 : Fits baby_bear.quintic.DTH_ROOT (p - 1) 815036133 :=
    ⟨by rw [DTH_ROOT_val]; decide, by rw [DTH_ROOT_val]; norm_num⟩
  have r2 : Fits baby_bear.quintic.DTH_ROOT_2 (p - 1) 609564788 :=
    ⟨by rw [DTH_ROOT_2_val]; decide, by rw [DTH_ROOT_2_val]; norm_num⟩
  have r3 : Fits baby_bear.quintic.DTH_ROOT_3 (p - 1) 1956349769 :=
    ⟨by rw [DTH_ROOT_3_val]; decide, by rw [DTH_ROOT_3_val]; norm_num⟩
  have r4 : Fits baby_bear.quintic.DTH_ROOT_4 (p - 1) 645581151 :=
    ⟨by rw [DTH_ROOT_4_val]; decide, by rw [DTH_ROOT_4_val]; norm_num⟩
  obtain ⟨z1, e1, c1, v1⟩ := fits_red1 (fits_mul (fits_cast x1) r2 P2)
  obtain ⟨z2, e2, c2, v2⟩ := fits_red1 (fits_mul (fits_cast x2) r4 P2)
  obtain ⟨z3, e3, c3, v3⟩ := fits_red1 (fits_mul (fits_cast x3) r1 P2)
  obtain ⟨z4, e4, c4, v4⟩ := fits_red1 (fits_mul (fits_cast x4) r3 P2)
  refine ⟨five (q5Limb x 0) z1 z2 z3 z4, ?_, ⟨x0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.frobenius2
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v1, v2, v3, v4, ← eval5_frob2]; rfl

abbrev FrobMat := Array (Array U64 5#usize) 4#usize

def frow (m : FrobMat) (r : ℕ) : Array U64 5#usize := m.val.getD r default

def fmatCanon (m : FrobMat) : Prop := ∀ r < 4, ∀ c < 5, (q5Limb (frow m r) c).val < p

theorem frob_apply_correct (a : baby_bear.quintic.Quintic) (mat : FrobMat)
    (ha : Canon5 a) (hm : fmatCanon mat) :
    ∃ z, baby_bear.quintic.frob_apply a mat = .ok z ∧ Canon5 z ∧
      absF5 z =
        algebraMap F F5 ((q5Limb a 0).val : F) +
        algebraMap F F5 ((q5Limb a 1).val : F) * evalWide5 (frow mat 0) +
        algebraMap F F5 ((q5Limb a 2).val : F) * evalWide5 (frow mat 1) +
        algebraMap F F5 ((q5Limb a 3).val : F) * evalWide5 (frow mat 2) +
        algebraMap F F5 ((q5Limb a 4).val : F) * evalWide5 (frow mat 3) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have col := fun c (hc : c < 5) =>
    fits_add (fits_add (fits_add
      (fits_mul (fits_cast a1) (fits_u64_lt (hm 0 (by decide) c hc)) P2)
      (fits_mul (fits_cast a2) (fits_u64_lt (hm 1 (by decide) c hc)) P2) (by decide))
      (fits_mul (fits_cast a3) (fits_u64_lt (hm 2 (by decide) c hc)) P2) (by decide))
      (fits_mul (fits_cast a4) (fits_u64_lt (hm 3 (by decide) c hc)) P2) (by decide)
  have col0 := fits_add (fits_add (fits_add (fits_add (fits_cast a0)
      (fits_mul (fits_cast a1) (fits_u64_lt (hm 0 (by decide) 0 (by decide))) P2) (by decide))
      (fits_mul (fits_cast a2) (fits_u64_lt (hm 1 (by decide) 0 (by decide))) P2) (by decide))
      (fits_mul (fits_cast a3) (fits_u64_lt (hm 2 (by decide) 0 (by decide))) P2) (by decide))
      (fits_mul (fits_cast a4) (fits_u64_lt (hm 3 (by decide) 0 (by decide))) P2) (by decide)
  obtain ⟨z0, e0, c0, v0⟩ := fits_red1 col0
  obtain ⟨z1, e1, c1, v1⟩ := fits_red1 (col 1 (by decide))
  obtain ⟨z2, e2, c2, v2⟩ := fits_red1 (col 2 (by decide))
  obtain ⟨z3, e3, c3, v3⟩ := fits_red1 (col 3 (by decide))
  obtain ⟨z4, e4, c4, v4⟩ := fits_red1 (col 4 (by decide))
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.frob_apply
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, ix0, ix1, ix2, ix3, lift, bind_ok]
    simp only [frow] at e0 e1 e2 e3 e4
    rw [e0, bind_ok, e1, bind_ok, e2, bind_ok, e3, bind_ok, e4, bind_ok]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4]
    simp only [eval5, evalWide5, map_add, map_mul]
    ring

theorem frob1_correct (a : baby_bear.quintic.Quintic) (ha : Canon5 a) :
    ∃ z, baby_bear.quintic.frob_apply a baby_bear.quintic.FROB1 = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 a ^ p := by
  have hm : fmatCanon baby_bear.quintic.FROB1 := by
    intro r hr c hc
    interval_cases r <;> interval_cases c <;>
      unfold baby_bear.quintic.FROB1 baby_bear.quintic.DTH_ROOT baby_bear.quintic.DTH_ROOT_2
        baby_bear.quintic.DTH_ROOT_3 baby_bear.quintic.DTH_ROOT_4 frow q5Limb <;> decide
  obtain ⟨z, hz, cz, vz⟩ := frob_apply_correct a baby_bear.quintic.FROB1 ha hm
  refine ⟨z, hz, cz, ?_⟩
  rw [vz, absF5, eval5_frob]
  have hr0 : evalWide5 (frow baby_bear.quintic.FROB1 0) = algebraMap F F5 815036133 * xF5 := by
    unfold baby_bear.quintic.FROB1 baby_bear.quintic.DTH_ROOT frow evalWide5 q5Limb eval5
    simp only [List.getD, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq, Nat.cast_zero, map_zero,
      zero_mul, zero_add, add_zero, Nat.cast_ofNat]
  have hr1 : evalWide5 (frow baby_bear.quintic.FROB1 1) = algebraMap F F5 609564788 * xF5 ^ 2 := by
    unfold baby_bear.quintic.FROB1 baby_bear.quintic.DTH_ROOT_2 frow evalWide5 q5Limb eval5
    simp only [List.getD, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq, Nat.cast_zero, map_zero,
      zero_mul, zero_add, add_zero, Nat.cast_ofNat]
  have hr2 : evalWide5 (frow baby_bear.quintic.FROB1 2) = algebraMap F F5 1956349769 * xF5 ^ 3 := by
    unfold baby_bear.quintic.FROB1 baby_bear.quintic.DTH_ROOT_3 frow evalWide5 q5Limb eval5
    simp only [List.getD, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq, Nat.cast_zero, map_zero,
      zero_mul, zero_add, add_zero, Nat.cast_ofNat]
  have hr3 : evalWide5 (frow baby_bear.quintic.FROB1 3) = algebraMap F F5 645581151 * xF5 ^ 4 := by
    unfold baby_bear.quintic.FROB1 baby_bear.quintic.DTH_ROOT_4 frow evalWide5 q5Limb eval5
    simp only [List.getD, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq, Nat.cast_zero, map_zero,
      zero_mul, zero_add, add_zero, Nat.cast_ofNat]
  rw [hr0, hr1, hr2, hr3]
  simp only [eval5, map_mul]
  ring

theorem frob2_correct (a : baby_bear.quintic.Quintic) (ha : Canon5 a) :
    ∃ z, baby_bear.quintic.frob_apply a baby_bear.quintic.FROB2 = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 a ^ (p ^ 2) := by
  have hm : fmatCanon baby_bear.quintic.FROB2 := by
    intro r hr c hc
    interval_cases r <;> interval_cases c <;>
      unfold baby_bear.quintic.FROB2 baby_bear.quintic.DTH_ROOT baby_bear.quintic.DTH_ROOT_2
        baby_bear.quintic.DTH_ROOT_3 baby_bear.quintic.DTH_ROOT_4 frow q5Limb <;> decide
  obtain ⟨z, hz, cz, vz⟩ := frob_apply_correct a baby_bear.quintic.FROB2 ha hm
  refine ⟨z, hz, cz, ?_⟩
  rw [vz, absF5, eval5_frob2]
  have hr0 : evalWide5 (frow baby_bear.quintic.FROB2 0) = algebraMap F F5 609564788 * xF5 := by
    unfold baby_bear.quintic.FROB2 baby_bear.quintic.DTH_ROOT_2 frow evalWide5 q5Limb eval5
    simp only [List.getD, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq, Nat.cast_zero, map_zero,
      zero_mul, zero_add, add_zero, Nat.cast_ofNat]
  have hr1 : evalWide5 (frow baby_bear.quintic.FROB2 1) = algebraMap F F5 645581151 * xF5 ^ 2 := by
    unfold baby_bear.quintic.FROB2 baby_bear.quintic.DTH_ROOT_4 frow evalWide5 q5Limb eval5
    simp only [List.getD, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq, Nat.cast_zero, map_zero,
      zero_mul, zero_add, add_zero, Nat.cast_ofNat]
  have hr2 : evalWide5 (frow baby_bear.quintic.FROB2 2) = algebraMap F F5 815036133 * xF5 ^ 3 := by
    unfold baby_bear.quintic.FROB2 baby_bear.quintic.DTH_ROOT frow evalWide5 q5Limb eval5
    simp only [List.getD, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq, Nat.cast_zero, map_zero,
      zero_mul, zero_add, add_zero, Nat.cast_ofNat]
  have hr3 : evalWide5 (frow baby_bear.quintic.FROB2 3) = algebraMap F F5 1956349769 * xF5 ^ 4 := by
    unfold baby_bear.quintic.FROB2 baby_bear.quintic.DTH_ROOT_3 frow evalWide5 q5Limb eval5
    simp only [List.getD, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, UScalar.ofNatCore_val_eq, Nat.cast_zero, map_zero,
      zero_mul, zero_add, add_zero, Nat.cast_ofNat]
  rw [hr0, hr1, hr2, hr3]
  simp only [eval5, map_mul]
  ring

/-- In `F5`, an element fixed by Frobenius `z^p = z` lies in the base field `F`. -/
private theorem fixed_by_frob_mem_base {z : F5} (hz : z ^ p = z) :
    ∃ c : F, z = algebraMap F F5 c := by
  let v := quinticBasis z
  have hv : z = eval5 (v 0) (v 1) (v 2) (v 3) (v 4) := by
    rw [← basis5]; exact (quinticBasis.symm_apply_apply z).symm
  rw [hv, eval5_frob] at hz
  obtain ⟨_, h1, h2, h3, h4⟩ := eval5_inj hz
  have nz1 : (815036133 : F) - 1 ≠ 0 := by decide
  have nz2 : (609564788 : F) - 1 ≠ 0 := by decide
  have nz3 : (1956349769 : F) - 1 ≠ 0 := by decide
  have nz4 : (645581151 : F) - 1 ≠ 0 := by decide
  have z1 : v 1 = 0 := mul_right_cancel₀ nz1 (by linear_combination h1)
  have z2 : v 2 = 0 := mul_right_cancel₀ nz2 (by linear_combination h2)
  have z3 : v 3 = 0 := mul_right_cancel₀ nz3 (by linear_combination h3)
  have z4 : v 4 = 0 := mul_right_cancel₀ nz4 (by linear_combination h4)
  refine ⟨v 0, ?_⟩
  rw [hv, z1, z2, z3, z4]
  simp [eval5]

/-- **`adj_norm`**: the Itoh-Tsujii adjoint `adj = x^(p + p^2 + p^3 + p^4)` and the base-field norm
`x * adj`, both canonical; the norm is zero exactly when `x` is zero. -/
theorem adj_norm_correct (x : baby_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ adj norm, baby_bear.quintic.adj_norm x = .ok (adj, norm) ∧ Canon5 adj ∧ norm.val < p ∧
      absF5 x * absF5 adj = algebraMap F F5 (norm.val : F) ∧
      (norm.val = 0 ↔ absF5 x = 0) := by
  obtain ⟨t1, ht1, ct1, vt1⟩ := frobenius_correct x hx
  obtain ⟨a, ha, ca, va⟩ := mul_correct x t1 hx ct1
  obtain ⟨b, hb, cb, vb⟩ := frobenius_correct a ca
  obtain ⟨c, hc, cc, vc⟩ := frobenius2_correct b cb
  obtain ⟨adj, hadj, cadj, vadj⟩ := mul_correct b c cb cc
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  have ⟨j0, j1, j2, j3, j4⟩ := cadj
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have fc5 := fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast x1) (fits_cast j4) P2)
      (fits_mul (fits_cast x2) (fits_cast j3) P2) (by decide))
      (fits_mul (fits_cast x3) (fits_cast j2) P2) (by decide))
      (fits_mul (fits_cast x4) (fits_cast j1) P2) (by decide))
  obtain ⟨norm, enorm, cnorm, vnorm⟩ := fits_red1
    (fits_add (fits_mul (fits_cast x0) (fits_cast j0) P2) (fits_shl1 fc5 (by decide)) (by decide))
  have hadj_pow : absF5 adj = absF5 x ^ (p + p ^ 2 + p ^ 3 + p ^ 4) := by
    rw [vadj, vc, vb, va, vt1]
    simp only [mul_pow, ← pow_mul, ← pow_add]
    congr 1
  have hnorm_prod : absF5 x * absF5 adj = algebraMap F F5 (norm.val : F) := by
    have hfix : (absF5 x * absF5 adj) ^ p = absF5 x * absF5 adj := by
      have _ := Fintype.ofFinite F5
      have hcard : Fintype.card F5 = p ^ 5 := by rw [← Nat.card_eq_fintype_card, card_f5]
      have hxp5 : absF5 x ^ (p ^ 5) = absF5 x := by rw [← hcard]; exact FiniteField.pow_card _
      rw [hadj_pow, ← pow_succ', ← pow_mul]
      have hexp : (p + p ^ 2 + p ^ 3 + p ^ 4 + 1) * p = p ^ 5 + (p + p ^ 2 + p ^ 3 + p ^ 4) := by ring
      rw [hexp, pow_add, hxp5, ← pow_succ']
    obtain ⟨n0, hn0⟩ := fixed_by_frob_mem_base hfix
    have heq : eval5
        (((q5Limb x 0).val : F) * ((q5Limb adj 0).val : F) +
          2 * (((q5Limb x 1).val : F) * ((q5Limb adj 4).val : F) + ((q5Limb x 2).val : F) * ((q5Limb adj 3).val : F) +
            ((q5Limb x 3).val : F) * ((q5Limb adj 2).val : F) + ((q5Limb x 4).val : F) * ((q5Limb adj 1).val : F)))
        (((q5Limb x 0).val : F) * ((q5Limb adj 1).val : F) + ((q5Limb x 1).val : F) * ((q5Limb adj 0).val : F) +
          2 * (((q5Limb x 2).val : F) * ((q5Limb adj 4).val : F) + ((q5Limb x 3).val : F) * ((q5Limb adj 3).val : F) +
            ((q5Limb x 4).val : F) * ((q5Limb adj 2).val : F)))
        (((q5Limb x 0).val : F) * ((q5Limb adj 2).val : F) + ((q5Limb x 1).val : F) * ((q5Limb adj 1).val : F) +
          ((q5Limb x 2).val : F) * ((q5Limb adj 0).val : F) +
          2 * (((q5Limb x 3).val : F) * ((q5Limb adj 4).val : F) + ((q5Limb x 4).val : F) * ((q5Limb adj 3).val : F)))
        (((q5Limb x 0).val : F) * ((q5Limb adj 3).val : F) + ((q5Limb x 1).val : F) * ((q5Limb adj 2).val : F) +
          ((q5Limb x 2).val : F) * ((q5Limb adj 1).val : F) + ((q5Limb x 3).val : F) * ((q5Limb adj 0).val : F) +
          2 * (((q5Limb x 4).val : F) * ((q5Limb adj 4).val : F)))
        (((q5Limb x 0).val : F) * ((q5Limb adj 4).val : F) + ((q5Limb x 1).val : F) * ((q5Limb adj 3).val : F) +
          ((q5Limb x 2).val : F) * ((q5Limb adj 2).val : F) + ((q5Limb x 3).val : F) * ((q5Limb adj 1).val : F) +
          ((q5Limb x 4).val : F) * ((q5Limb adj 0).val : F)) = eval5 n0 0 0 0 0 := by
      rw [eval5_mul]; simpa [absF5, eval5] using hn0
    obtain ⟨e0, _, _, _, _⟩ := eval5_inj heq
    rw [hn0, ← e0, vnorm]
  have heval : baby_bear.quintic.adj_norm x = .ok (adj, norm) := by
    unfold baby_bear.quintic.adj_norm
    simp only [ht1, ha, hb, hc, hadj, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      lift, remPQ, bind_ok]
    rw [enorm, bind_ok]
  refine ⟨adj, norm, heval, cadj, cnorm, hnorm_prod, ?_⟩
  constructor
  · intro hnv
    have h0 : absF5 x * absF5 adj = 0 := by rw [hnorm_prod, hnv, Nat.cast_zero, map_zero]
    rw [hadj_pow, ← pow_succ'] at h0
    by_contra hne
    exact pow_ne_zero _ hne h0
  · intro hx0
    have hn0 : (norm.val : F) = 0 := by
      apply (algebraMap F F5).injective
      rw [map_zero, ← hnorm_prod, hx0, zero_mul]
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff norm.val p).mp hn0) cnorm

theorem inv_f_correct (x : baby_bear.quintic.Quintic) (hx : Canon5 x) :
    (absF5 x = 0 → baby_bear.quintic.inv_f x = .ok none) ∧
    (absF5 x ≠ 0 → ∃ y, baby_bear.quintic.inv_f x = .ok (some y) ∧ Canon5 y ∧
      absF5 x * absF5 y = 1) := by
  obtain ⟨adj, norm, heval, cadj, cnorm, hnorm_prod, hzero⟩ := adj_norm_correct x hx
  obtain ⟨hinv0, hinv1⟩ := BabyBear.try_inv_correct norm cnorm
  constructor
  · intro hx0
    unfold baby_bear.quintic.inv_f
    simp only [heval, bind_ok, uncurry_pair, hinv0 (hzero.mpr hx0)]
  · intro hxne
    have hnv : norm.val ≠ 0 := fun h => hxne (hzero.mp h)
    obtain ⟨ni, hni, cni, vni⟩ := hinv1 hnv
    obtain ⟨y, hy, cy, vy⟩ := mul_base_correct adj ni cadj cni
    refine ⟨y, ?_, cy, ?_⟩
    · unfold baby_bear.quintic.inv_f
      simp only [heval, bind_ok, uncurry_pair, hni, hy]
    · rw [vy, ← mul_assoc, hnorm_prod, ← map_mul, mul_comm, vni, map_one]

theorem try_inv_correct (x : baby_bear.quintic.Quintic) (hx : Canon5 x) :
    (absF5 x = 0 → baby_bear.quintic.Quintic.try_inv x = .ok none) ∧
    (absF5 x ≠ 0 → ∃ y, baby_bear.quintic.Quintic.try_inv x = .ok (some y) ∧ Canon5 y ∧
      absF5 x * absF5 y = 1) := by
  unfold baby_bear.quintic.Quintic.try_inv
  exact inv_f_correct x hx

/-! ## `Prepared`, `pack_base4`, `DenseDot`, `ScalarDot`, and sum-of-products -/

def PreparedInv (b : baby_bear.quintic.Prepared) : Prop :=
  Canon5 b.value ∧
  b.m1.val < p ∧ (b.m1.val : F) = 2 * ((q5Limb b.value 1).val : F) ∧
  b.m2.val < p ∧ (b.m2.val : F) = 2 * ((q5Limb b.value 2).val : F) ∧
  b.m3.val < p ∧ (b.m3.val : F) = 2 * ((q5Limb b.value 3).val : F) ∧
  b.m4.val < p ∧ (b.m4.val : F) = 2 * ((q5Limb b.value 4).val : F)

instance : Inhabited baby_bear.quintic.Prepared :=
  ⟨⟨baby_bear.quintic.Quintic.ZERO, 0#u32, 0#u32, 0#u32, 0#u32⟩⟩

theorem prepared_new_correct (y : baby_bear.quintic.Quintic) (hy : Canon5 y) :
    ∃ b, baby_bear.quintic.Prepared.new y = .ok b ∧ b.value = y ∧ PreparedInv b := by
  have ⟨_, y1, y2, y3, y4⟩ := hy
  obtain ⟨m1, e1, c1, v1⟩ := fits_red1 (fits_shl1 (fits_cast y1) (by decide))
  obtain ⟨m2, e2, c2, v2⟩ := fits_red1 (fits_shl1 (fits_cast y2) (by decide))
  obtain ⟨m3, e3, c3, v3⟩ := fits_red1 (fits_shl1 (fits_cast y3) (by decide))
  obtain ⟨m4, e4, c4, v4⟩ := fits_red1 (fits_shl1 (fits_cast y4) (by decide))
  refine ⟨⟨y, m1, m2, m3, m4⟩, ?_, rfl, ⟨hy, c1, v1, c2, v2, c3, v3, c4, v4⟩⟩
  unfold baby_bear.quintic.Prepared.new
  simp only [q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok, e1, e2, e3, e4]

theorem prepared_value_correct (b : baby_bear.quintic.Prepared) :
    baby_bear.quintic.Prepared.impl.value b = .ok b.value := rfl

private theorem prep_row_fit {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U32}
    (ha0 : a0.val < p) (ha1 : a1.val < p) (ha2 : a2.val < p) (ha3 : a3.val < p) (ha4 : a4.val < p)
    (hb0 : b0.val < p) (hb1 : b1.val < p) (hb2 : b2.val < p) (hb3 : b3.val < p) (hb4 : b4.val < p) :
    Fits (core.num.U64.wrapping_add
      (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b0))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b1)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 b2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b3)))
        baby_bear.quintic.P_U64)
      (core.num.U64.wrapping_mul (UScalar.cast .U64 a4) (UScalar.cast .U64 b4)))
      ((p - 1) + (p - 1) * (p - 1))
      ((a0.val : F) * b0.val + (a1.val : F) * b1.val + (a2.val : F) * b2.val +
        (a3.val : F) * b3.val + (a4.val : F) * b4.val) := by
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  exact fits_add (fits_rem (fits_add (fits_add (fits_add
      (fits_mul (fits_cast ha0) (fits_cast hb0) P2)
      (fits_mul (fits_cast ha1) (fits_cast hb1) P2) (by decide))
      (fits_mul (fits_cast ha2) (fits_cast hb2) P2) (by decide))
      (fits_mul (fits_cast ha3) (fits_cast hb3) P2) (by decide)))
      (fits_mul (fits_cast ha4) (fits_cast hb4) P2) (by decide)

theorem prepared_mul_correct (b : baby_bear.quintic.Prepared) (x : baby_bear.quintic.Quintic)
    (hb : PreparedInv b) (hx : Canon5 x) :
    ∃ z, baby_bear.quintic.Prepared.mul b x = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 b.value * absF5 x := by
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, cm1, vm1, cm2, vm2, cm3, vm3, cm4, vm4⟩ := hb
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  obtain ⟨z0, e0, c0, v0⟩ := fits_red1 (prep_row_fit a0 a1 a2 a3 a4 b0 cm4 cm3 cm2 cm1)
  obtain ⟨z1, e1, c1, v1⟩ := fits_red1 (prep_row_fit a0 a1 a2 a3 a4 b1 b0 cm4 cm3 cm2)
  obtain ⟨z2, e2, c2, v2⟩ := fits_red1 (prep_row_fit a0 a1 a2 a3 a4 b2 b1 b0 cm4 cm3)
  obtain ⟨z3, e3, c3, v3⟩ := fits_red1 (prep_row_fit a0 a1 a2 a3 a4 b3 b2 b1 b0 cm4)
  obtain ⟨z4, e4, c4, v4⟩ := fits_red1 (prep_row_fit a0 a1 a2 a3 a4 b4 b3 b2 b1 b0)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Prepared.mul
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ, bind_ok,
      e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, vm1, vm2, vm3, vm4, mul_comm, absF5, absF5, ← eval5_mul]
    congr 1 <;> ring

theorem prepared_mul_add_correct (b : baby_bear.quintic.Prepared) (x w : baby_bear.quintic.Quintic)
    (hb : PreparedInv b) (hx : Canon5 x) (hw : Canon5 w) :
    ∃ z, baby_bear.quintic.Prepared.mul_add b x w = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 b.value * absF5 x + absF5 w := by
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, cm1, vm1, cm2, vm2, cm3, vm3, cm4, vm4⟩ := hb
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  obtain ⟨w0, w1, w2, w3, w4⟩ := hw
  obtain ⟨z0, e0, c0, v0⟩ := fits_red1 (fits_add (prep_row_fit a0 a1 a2 a3 a4 b0 cm4 cm3 cm2 cm1) (fits_cast w0) (by decide))
  obtain ⟨z1, e1, c1, v1⟩ := fits_red1 (fits_add (prep_row_fit a0 a1 a2 a3 a4 b1 b0 cm4 cm3 cm2) (fits_cast w1) (by decide))
  obtain ⟨z2, e2, c2, v2⟩ := fits_red1 (fits_add (prep_row_fit a0 a1 a2 a3 a4 b2 b1 b0 cm4 cm3) (fits_cast w2) (by decide))
  obtain ⟨z3, e3, c3, v3⟩ := fits_red1 (fits_add (prep_row_fit a0 a1 a2 a3 a4 b3 b2 b1 b0 cm4) (fits_cast w3) (by decide))
  obtain ⟨z4, e4, c4, v4⟩ := fits_red1 (fits_add (prep_row_fit a0 a1 a2 a3 a4 b4 b3 b2 b1 b0) (fits_cast w4) (by decide))
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.Prepared.mul_add
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ, bind_ok,
      e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4, vm1, vm2, vm3, vm4, eval5_add]
    congr 1
    rw [mul_comm, absF5, absF5, ← eval5_mul]; congr 1 <;> ring

theorem pack_base4_correct (u : Array baby_bear.quintic.Quintic 4#usize)
    (a b c d : baby_bear.quintic.Quintic)
    (ea : Array.index_usize u 0#usize = .ok a)
    (eb : Array.index_usize u 1#usize = .ok b)
    (ec : Array.index_usize u 2#usize = .ok c)
    (ed : Array.index_usize u 3#usize = .ok d)
    (ha : Canon5 a) (hb : Canon5 b) (hc : Canon5 c) (hd : Canon5 d) :
    ∃ z, baby_bear.quintic.pack_base4 u = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 a + xF5 * absF5 b + xF5 ^ 2 * absF5 c + xF5 ^ 3 * absF5 d := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4⟩ := hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  obtain ⟨d0, d1, d2, d3, d4⟩ := hd
  have ft0 := fits_add (fits_add (fits_cast b4) (fits_cast c3) (by decide)) (fits_cast d2) (by decide)
  have ft1 := fits_add (fits_cast c4) (fits_cast d3) (by decide)
  have ft2 := fits_cast d4
  obtain ⟨z0, e0, cz0, v0⟩ := fits_red1 (fits_add (fits_cast a0) (fits_shl1 ft0 (by decide)) (by decide))
  obtain ⟨z1, e1, cz1, v1⟩ := fits_red1 (fits_add (fits_add (fits_cast a1) (fits_cast b0) (by decide))
    (fits_shl1 ft1 (by decide)) (by decide))
  obtain ⟨z2, e2, cz2, v2⟩ := fits_red1 (fits_add (fits_add (fits_add (fits_cast a2) (fits_cast b1) (by decide))
    (fits_cast c0) (by decide)) (fits_shl1 ft2 (by decide)) (by decide))
  obtain ⟨z3, e3, cz3, v3⟩ := fits_red1 (fits_add (fits_add (fits_add (fits_cast a3) (fits_cast b2) (by decide))
    (fits_cast c1) (by decide)) (fits_cast d0) (by decide))
  obtain ⟨z4, e4, cz4, v4⟩ := fits_red1 (fits_add (fits_add (fits_add (fits_cast a4) (fits_cast b3) (by decide))
    (fits_cast c2) (by decide)) (fits_cast d1) (by decide))
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨cz0, cz1, cz2, cz3, cz4⟩, ?_⟩
  · unfold baby_bear.quintic.pack_base4
    simp only [ea, eb, ec, ed, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok,
      e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4]
    simp only [absF5, eval5, map_add, map_mul, map_ofNat]
    linear_combination
      -(algebraMap F F5 ((q5Limb b 4).val : F) + algebraMap F F5 ((q5Limb c 3).val : F) +
        algebraMap F F5 ((q5Limb d 2).val : F) +
        (algebraMap F F5 ((q5Limb c 4).val : F) + algebraMap F F5 ((q5Limb d 3).val : F)) * xF5 +
        algebraMap F F5 ((q5Limb d 4).val : F) * xF5 ^ 2) * root5

def DenseDotInv (d : baby_bear.quintic.DenseDot) (n : ℕ) (v : F5) : Prop :=
  (∀ i < 5, (q5Limb d.sums i).val ≤ n * rawCap) ∧ evalWide5 d.sums = v

theorem dense_dot_new_correct :
    ∃ d, baby_bear.quintic.DenseDot.new = .ok d ∧ DenseDotInv d 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64⟩, rfl, ?_, ?_⟩
  · intro i hi; interval_cases i <;> decide
  · simp [evalWide5, eval5, q5Limb]

theorem dense_dot_push_correct {d : baby_bear.quintic.DenseDot} {n : ℕ} {v : F5}
    (hd : DenseDotInv d n v) (room : (n + 1) * rawCap < 2 ^ 64)
    {x y : baby_bear.quintic.Quintic} (hx : Canon5 x) (hy : Canon5 y) :
    ∃ d', baby_bear.quintic.DenseDot.push d x y = .ok d' ∧
      DenseDotInv d' (n + 1) (v + absF5 x * absF5 y) := by
  obtain ⟨r, hr, hrcap, hrv⟩ := mul_raw_correct x y hx hy
  have hbound : ∀ i < 5, (q5Limb d.sums i).val + (q5Limb r i).val ≤ (n + 1) * rawCap := by
    intro i hi; have := hd.1 i hi; have := hrcap i hi; rw [Nat.add_mul, one_mul]; omega
  have hadd : ∀ i < 5, (core.num.U64.wrapping_add (q5Limb d.sums i) (q5Limb r i)).val =
      (q5Limb d.sums i).val + (q5Limb r i).val := fun i hi => by
    rw [wadd, Nat.mod_eq_of_lt (lt_of_le_of_lt (hbound i hi) room)]
  refine ⟨⟨five
    (core.num.U64.wrapping_add (q5Limb d.sums 0) (q5Limb r 0))
    (core.num.U64.wrapping_add (q5Limb d.sums 1) (q5Limb r 1))
    (core.num.U64.wrapping_add (q5Limb d.sums 2) (q5Limb r 2))
    (core.num.U64.wrapping_add (q5Limb d.sums 3) (q5Limb r 3))
    (core.num.U64.wrapping_add (q5Limb d.sums 4) (q5Limb r 4))⟩, ?_, ?_, ?_⟩
  · unfold baby_bear.quintic.DenseDot.push
    rw [hr, ← expand_five d.sums]
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
      q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4,
      q5_upd0, q5_upd1, q5_upd2, q5_upd3, q5_upd4, lift, bind_ok]
  · intro i hi
    interval_cases i <;> simp only [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    · rw [hadd 0 (by decide)]; exact hbound 0 (by decide)
    · rw [hadd 1 (by decide)]; exact hbound 1 (by decide)
    · rw [hadd 2 (by decide)]; exact hbound 2 (by decide)
    · rw [hadd 3 (by decide)]; exact hbound 3 (by decide)
    · rw [hadd 4 (by decide)]; exact hbound 4 (by decide)
  · simp only [evalWide5, q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    rw [hadd 0 (by decide), hadd 1 (by decide), hadd 2 (by decide), hadd 3 (by decide), hadd 4 (by decide)]
    simp only [Nat.cast_add, eval5_add]
    exact congrArg₂ (· + ·) hd.2 hrv

theorem dense_dot_finish_correct (d : baby_bear.quintic.DenseDot) :
    ∃ z, baby_bear.quintic.DenseDot.finish d = .ok z ∧ Canon5 z ∧ absF5 z = evalWide5 d.sums := by
  obtain ⟨z0, e0, c0, v0⟩ := red_u64_correct (q5Limb d.sums 0)
  obtain ⟨z1, e1, c1, v1⟩ := red_u64_correct (q5Limb d.sums 1)
  obtain ⟨z2, e2, c2, v2⟩ := red_u64_correct (q5Limb d.sums 2)
  obtain ⟨z3, e3, c3, v3⟩ := red_u64_correct (q5Limb d.sums 3)
  obtain ⟨z4, e4, c4, v4⟩ := red_u64_correct (q5Limb d.sums 4)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.DenseDot.finish
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4]; rfl

theorem sum_products2_correct (x y : Array baby_bear.quintic.Quintic 2#usize)
    (hx0 : Canon5 (x.val.getD 0 default)) (hx1 : Canon5 (x.val.getD 1 default))
    (hy0 : Canon5 (y.val.getD 0 default)) (hy1 : Canon5 (y.val.getD 1 default)) :
    ∃ z, baby_bear.quintic.sum_products2 x y = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 (x.val.getD 0 default) * absF5 (y.val.getD 0 default) +
        absF5 (x.val.getD 1 default) * absF5 (y.val.getD 1 default) := by
  obtain ⟨d0, ed0, id0⟩ := dense_dot_new_correct
  obtain ⟨d1, ed1, id1⟩ := dense_dot_push_correct id0 (by decide) hx0 hy0
  obtain ⟨d2, ed2, id2⟩ := dense_dot_push_correct id1 (by decide) hx1 hy1
  obtain ⟨z, ez, cz, vz⟩ := dense_dot_finish_correct d2
  refine ⟨z, ?_, cz, ?_⟩
  · unfold baby_bear.quintic.sum_products2
    simp only [idxD x 0#usize (by decide), idxD x 1#usize (by decide),
      idxD y 0#usize (by decide), idxD y 1#usize (by decide),
      UScalar.ofNatCore_val_eq, ed0, ed1, ed2, ez, bind_ok]
  · rw [vz, id2.2, zero_add]

theorem sum_products3_correct (x y : Array baby_bear.quintic.Quintic 3#usize)
    (hx : ∀ i < 3, Canon5 (x.val.getD i default)) (hy : ∀ i < 3, Canon5 (y.val.getD i default)) :
    ∃ z, baby_bear.quintic.sum_products3 x y = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 (x.val.getD 0 default) * absF5 (y.val.getD 0 default) +
        absF5 (x.val.getD 1 default) * absF5 (y.val.getD 1 default) +
        absF5 (x.val.getD 2 default) * absF5 (y.val.getD 2 default) := by
  obtain ⟨d0, ed0, id0⟩ := dense_dot_new_correct
  obtain ⟨d1, ed1, id1⟩ := dense_dot_push_correct id0 (by decide) (hx 0 (by decide)) (hy 0 (by decide))
  obtain ⟨d2, ed2, id2⟩ := dense_dot_push_correct id1 (by decide) (hx 1 (by decide)) (hy 1 (by decide))
  obtain ⟨d3, ed3, id3⟩ := dense_dot_push_correct id2 (by decide) (hx 2 (by decide)) (hy 2 (by decide))
  obtain ⟨z, ez, cz, vz⟩ := dense_dot_finish_correct d3
  refine ⟨z, ?_, cz, ?_⟩
  · unfold baby_bear.quintic.sum_products3
    simp only [idxD x 0#usize (by decide), idxD x 1#usize (by decide), idxD x 2#usize (by decide),
      idxD y 0#usize (by decide), idxD y 1#usize (by decide), idxD y 2#usize (by decide),
      UScalar.ofNatCore_val_eq, ed0, ed1, ed2, ed3, ez, bind_ok]
  · rw [vz, id3.2, zero_add]

theorem sum_products4_correct (x y : Array baby_bear.quintic.Quintic 4#usize)
    (hx : ∀ i < 4, Canon5 (x.val.getD i default)) (hy : ∀ i < 4, Canon5 (y.val.getD i default)) :
    ∃ z, baby_bear.quintic.sum_products4 x y = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 (x.val.getD 0 default) * absF5 (y.val.getD 0 default) +
        absF5 (x.val.getD 1 default) * absF5 (y.val.getD 1 default) +
        absF5 (x.val.getD 2 default) * absF5 (y.val.getD 2 default) +
        absF5 (x.val.getD 3 default) * absF5 (y.val.getD 3 default) := by
  obtain ⟨d0, ed0, id0⟩ := dense_dot_new_correct
  obtain ⟨d1, ed1, id1⟩ := dense_dot_push_correct id0 (by decide) (hx 0 (by decide)) (hy 0 (by decide))
  obtain ⟨d2, ed2, id2⟩ := dense_dot_push_correct id1 (by decide) (hx 1 (by decide)) (hy 1 (by decide))
  obtain ⟨d3, ed3, id3⟩ := dense_dot_push_correct id2 (by decide) (hx 2 (by decide)) (hy 2 (by decide))
  obtain ⟨d4, ed4, id4⟩ := dense_dot_push_correct id3 (by decide) (hx 3 (by decide)) (hy 3 (by decide))
  obtain ⟨z, ez, cz, vz⟩ := dense_dot_finish_correct d4
  refine ⟨z, ?_, cz, ?_⟩
  · unfold baby_bear.quintic.sum_products4
    simp only [idxD x 0#usize (by decide), idxD x 1#usize (by decide),
      idxD x 2#usize (by decide), idxD x 3#usize (by decide),
      idxD y 0#usize (by decide), idxD y 1#usize (by decide),
      idxD y 2#usize (by decide), idxD y 3#usize (by decide),
      UScalar.ofNatCore_val_eq, ed0, ed1, ed2, ed3, ed4, ez, bind_ok]
  · rw [vz, id4.2, zero_add]

theorem sum_products3_prepared_correct
    (x : Array baby_bear.quintic.Prepared 3#usize) (y : Array baby_bear.quintic.Quintic 3#usize)
    (hx : ∀ i < 3, Canon5 (x.val.getD i default).value)
    (hy : ∀ i < 3, Canon5 (y.val.getD i default)) :
    ∃ z, baby_bear.quintic.sum_products3_prepared x y = .ok z ∧ Canon5 z ∧
      absF5 z = absF5 (x.val.getD 0 default).value * absF5 (y.val.getD 0 default) +
        absF5 (x.val.getD 1 default).value * absF5 (y.val.getD 1 default) +
        absF5 (x.val.getD 2 default).value * absF5 (y.val.getD 2 default) := by
  obtain ⟨d0, ed0, id0⟩ := dense_dot_new_correct
  obtain ⟨d1, ed1, id1⟩ := dense_dot_push_correct id0 (by decide) (hx 0 (by decide)) (hy 0 (by decide))
  obtain ⟨d2, ed2, id2⟩ := dense_dot_push_correct id1 (by decide) (hx 1 (by decide)) (hy 1 (by decide))
  obtain ⟨d3, ed3, id3⟩ := dense_dot_push_correct id2 (by decide) (hx 2 (by decide)) (hy 2 (by decide))
  obtain ⟨z, ez, cz, vz⟩ := dense_dot_finish_correct d3
  refine ⟨z, ?_, cz, ?_⟩
  · unfold baby_bear.quintic.sum_products3_prepared
    simp only [idxD x 0#usize (by decide), idxD x 1#usize (by decide), idxD x 2#usize (by decide),
      idxD y 0#usize (by decide), idxD y 1#usize (by decide), idxD y 2#usize (by decide),
      UScalar.ofNatCore_val_eq, ed0, ed1, ed2, ed3, ez, bind_ok]
  · rw [vz, id3.2, zero_add]

/-! ## `ScalarDot` -/

def ScalarDotInv (s : baby_bear.quintic.ScalarDot) (n : ℕ) (v : F5) : Prop :=
  s.count.val = n ∧
  (∀ i < 5, (q5Limb s.sums i).val ≤ (n % 4) * ((p - 1) * (p - 1)) + (p - 1)) ∧
  evalWide5 s.sums = v

theorem scalar_dot_new_correct :
    ∃ s, baby_bear.quintic.ScalarDot.new = .ok s ∧ ScalarDotInv s 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64, 0#usize⟩, rfl, rfl, ?_, ?_⟩
  · intro i hi; interval_cases i <;> decide
  · simp [evalWide5, eval5, q5Limb]

theorem scalar_dot_push_correct {s : baby_bear.quintic.ScalarDot} {n : ℕ} {v : F5}
    (hs : ScalarDotInv s n v) (hcnt : n + 1 < UScalar.size .Usize)
    {x : baby_bear.quintic.Quintic} {y : baby_bear.BabyBear}
    (hx : Canon5 x) (hy : y.val < p) :
    ∃ t, baby_bear.quintic.ScalarDot.push s x y = .ok t ∧
      ScalarDotInv t (n + 1) (v + absF5 x * algebraMap F F5 (y.val : F)) := by
  obtain ⟨hnc, hcap, hval⟩ := hs
  have hr : n % 4 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt n (by decide))
  have hprod : ∀ i < 5, Fits
      (core.num.U64.wrapping_add (q5Limb s.sums i)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x i)) (UScalar.cast .U64 y)))
      ((n % 4 + 1) * ((p - 1) * (p - 1)) + (p - 1))
      (((q5Limb s.sums i).val : F) + ((q5Limb x i).val : F) * (y.val : F)) := by
    intro i hi
    have hxi : (q5Limb x i).val < p := (canon5_forall x).mp hx i hi
    have hcap_lt : (n % 4) * ((p - 1) * (p - 1)) + (p - 1) + (p - 1) * (p - 1) < 2 ^ 64 := by
      have : (n % 4) * ((p - 1) * (p - 1)) ≤ 3 * ((p - 1) * (p - 1)) := Nat.mul_le_mul_right _ hr
      have : 4 * ((p - 1) * (p - 1)) + (p - 1) < 2 ^ 64 := by decide
      omega
    have hf := fits_add ⟨hcap i hi, rfl⟩ (fits_mul (fits_cast hxi) (fits_cast hy) (by decide)) hcap_lt
    exact fits_weaken hf (by ring_nf; omega)
  have hc1 : (core.num.Usize.wrapping_add s.count 1#usize).val = n + 1 := by
    rw [core.num.Usize.wrapping_add_val_eq, hnc]; exact Nat.mod_eq_of_lt hcnt
  have hmod4 : ((core.num.Usize.wrapping_add s.count 1#usize) &&& 3#usize).val = (n + 1) % 4 := by
    rw [UScalar.val_and, hc1, UScalar.ofNatCore_val_eq]
    exact Nat.and_two_pow_sub_one_eq_mod (n + 1) 2
  let u0 := core.num.U64.wrapping_add (q5Limb s.sums 0) (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 0)) (UScalar.cast .U64 y))
  let u1 := core.num.U64.wrapping_add (q5Limb s.sums 1) (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 1)) (UScalar.cast .U64 y))
  let u2 := core.num.U64.wrapping_add (q5Limb s.sums 2) (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 2)) (UScalar.cast .U64 y))
  let u3 := core.num.U64.wrapping_add (q5Limb s.sums 3) (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 3)) (UScalar.cast .U64 y))
  let u4 := core.num.U64.wrapping_add (q5Limb s.sums 4) (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb x 4)) (UScalar.cast .U64 y))
  have hbind : ∀ {β : Type} (f : U64 → (U64 → Array U64 5#usize) → Result β),
      (do let (a, b) ← Array.index_mut_usize (five u0 u1 u2 u3 (q5Limb s.sums 4)) 4#usize; f a b) =
      f (q5Limb s.sums 4) (fun v => five u0 u1 u2 u3 v) := by
    intro β f
    have hmut : Array.index_mut_usize (five u0 u1 u2 u3 (q5Limb s.sums 4)) 4#usize =
        .ok (q5Limb s.sums 4, Aeneas.Std.Array.set (five u0 u1 u2 u3 (q5Limb s.sums 4)) 4#usize) := by
      simp [Array.index_mut_usize, q5_idx4, q5_limb_five4]
    have hset4 : Aeneas.Std.Array.set (five u0 u1 u2 u3 (q5Limb s.sums 4)) 4#usize =
        fun v => five u0 u1 u2 u3 v := by
      funext v; apply Aeneas.Std.Array.ext; simp [Aeneas.Std.Array.set_val_eq, five]
    rw [hmut, hset4, bind_ok]; rfl
  have heval_u : evalWide5 (five u0 u1 u2 u3 u4) = v + absF5 x * algebraMap F F5 (y.val : F) := by
    simp only [evalWide5, q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    rw [(hprod 0 (by decide)).2, (hprod 1 (by decide)).2, (hprod 2 (by decide)).2,
      (hprod 3 (by decide)).2, (hprod 4 (by decide)).2, eval5_add, eval5_smul]
    exact congrArg (· + _) hval
  by_cases hfold : ((core.num.Usize.wrapping_add s.count 1#usize) &&& 3#usize) = 0#usize
  · obtain ⟨f0, ef0, ff0⟩ := fits_fold (hprod 0 (by decide))
    obtain ⟨f1, ef1, ff1⟩ := fits_fold (hprod 1 (by decide))
    obtain ⟨f2, ef2, ff2⟩ := fits_fold (hprod 2 (by decide))
    obtain ⟨f3, ef3, ff3⟩ := fits_fold (hprod 3 (by decide))
    obtain ⟨f4, ef4, ff4⟩ := fits_fold (hprod 4 (by decide))
    refine ⟨⟨five f0 f1 f2 f3 f4, core.num.Usize.wrapping_add s.count 1#usize⟩, ?_, hc1, ?_, ?_⟩
    · unfold baby_bear.quintic.ScalarDot.push
      rw [← expand_five s.sums]
      simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
        q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4,
        q5_upd0, q5_upd1, q5_upd2, q5_upd3, q5_upd4, lift, bind_ok]
      rw [hbind]
      simp only [hfold, ↓reduceIte, q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
        q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4,
        u0, u1, u2, u3, u4, ef0, ef1, ef2, ef3, ef4, q5_upd0, q5_upd1, q5_upd2, q5_upd3, q5_upd4, bind_ok]
    · intro i hi
      interval_cases i <;> simp only [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
      · exact le_trans ff0.1 (Nat.le_add_left _ _)
      · exact le_trans ff1.1 (Nat.le_add_left _ _)
      · exact le_trans ff2.1 (Nat.le_add_left _ _)
      · exact le_trans ff3.1 (Nat.le_add_left _ _)
      · exact le_trans ff4.1 (Nat.le_add_left _ _)
    · simp only [evalWide5, q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
      rw [ff0.2, ff1.2, ff2.2, ff3.2, ff4.2, eval5_add, eval5_smul]
      exact congrArg (· + _) hval
  · have hmod_ne : (n + 1) % 4 ≠ 0 := fun h => hfold (UScalar.eq_of_val_eq (by rw [hmod4, h]; rfl))
    have hmod_eq : (n + 1) % 4 = n % 4 + 1 := by omega
    refine ⟨⟨five u0 u1 u2 u3 u4, core.num.Usize.wrapping_add s.count 1#usize⟩, ?_, hc1, ?_, heval_u⟩
    · unfold baby_bear.quintic.ScalarDot.push
      rw [← expand_five s.sums]
      simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4,
        q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4,
        q5_upd0, q5_upd1, q5_upd2, q5_upd3, q5_upd4, lift, bind_ok]
      rw [hbind]
      simp only [hfold, ↓reduceIte, u0, u1, u2, u3, u4]
    · intro i hi
      rw [hmod_eq]
      interval_cases i <;> simp only [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
      · exact (hprod 0 (by decide)).1
      · exact (hprod 1 (by decide)).1
      · exact (hprod 2 (by decide)).1
      · exact (hprod 3 (by decide)).1
      · exact (hprod 4 (by decide)).1

theorem scalar_dot_finish_correct (s : baby_bear.quintic.ScalarDot) :
    ∃ z, baby_bear.quintic.ScalarDot.finish s = .ok z ∧ Canon5 z ∧ absF5 z = evalWide5 s.sums := by
  obtain ⟨z0, e0, c0, v0⟩ := red_u64_correct (q5Limb s.sums 0)
  obtain ⟨z1, e1, c1, v1⟩ := red_u64_correct (q5Limb s.sums 1)
  obtain ⟨z2, e2, c2, v2⟩ := red_u64_correct (q5Limb s.sums 2)
  obtain ⟨z3, e3, c3, v3⟩ := red_u64_correct (q5Limb s.sums 3)
  obtain ⟨z4, e4, c4, v4⟩ := red_u64_correct (q5Limb s.sums 4)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold baby_bear.quintic.ScalarDot.finish
    simp only [q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, bind_ok, e0, e1, e2, e3, e4]
    rfl
  · rw [abs_five, v0, v1, v2, v3, v4]; rfl

/-! ## Slice helpers -/

private theorem fits_lt_p {a : U64} (h : a.val < p) : Fits a (p - 1) (a.val : F) :=
  ⟨by simp only [p, BabyBear.p] at *; omega, rfl⟩

private theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def]
private theorem size32 : UScalar.size .U32 = 2 ^ 32 := by simp [UScalar.size_def]
private theorem numBits64 : UScalarTy.U64.numBits = 64 := rfl
private theorem numBits32 : UScalarTy.U32.numBits = 32 := rfl

private theorem array_upd_k {α : Type} {N : Usize} (a : Array α N) (i : Usize) (v : α)
    (hlt : i.val < N.val) :
    Array.update a i v = .ok (a.set i v) := by
  have hi : i.val < a.val.length := by rw [a.property]; exact hlt
  unfold Array.update
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some _ => ok (Aeneas.Std.Array.set a i v)) = _
  rw [List.getElem?_eq_getElem hi]

private theorem res_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← Result.ok x; f y) = f x := by
  exact Aeneas.Std.bind_ok x f

private theorem ok_bind {α β : Type} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hm : m = .ok a) (hf : f a = r) : (m >>= f) = r := by
  rw [hm]; exact (Aeneas.Std.bind_ok a f).trans hf

private theorem array_set_getD_self {α : Type} [Inhabited α] {N : Usize} (a : Array α N)
    (i : Usize) (v : α) (hi : i.val < N.val) : (a.set i v).val.getD i.val default = v := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  rw [Aeneas.Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]; rfl

private theorem array_set_getD_ne {α : Type} [Inhabited α] {N : Usize} (a : Array α N)
    (i : Usize) (v : α) (j : ℕ) (hne : i.val ≠ j) :
    (a.set i v).val.getD j default = a.val.getD j default := by
  rw [Aeneas.Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
    ← List.getD_eq_getElem?_getD]

private theorem slice_set_getD_self {α : Type} [Inhabited α] (s : Slice α)
    (i : Usize) (v : α) (hi : i.val < s.val.length) : (s.set i v).val.getD i.val default = v := by
  rw [Slice.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_self hi]; rfl

private theorem slice_set_getD_ne {α : Type} [Inhabited α] (s : Slice α)
    (i : Usize) (v : α) (j : ℕ) (hne : i.val ≠ j) :
    (s.set i v).val.getD j default = s.val.getD j default := by
  rw [Slice.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
    ← List.getD_eq_getElem?_getD]

private theorem add_usize_val {a b : Usize} (h : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem sub_usize_val {a b : Usize} (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.Usize.wrapping_sub_val_eq, UScalar.size_def]
  have ha : a.val < 2 ^ UScalarTy.Usize.numBits := by simpa [UScalar.size_def] using a.hBounds
  have h1 : a.val + (2 ^ UScalarTy.Usize.numBits - b.val) = (a.val - b.val) + 2 ^ UScalarTy.Usize.numBits := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem sub_u64_val {a b : U64} (h : b.val ≤ a.val) :
    (core.num.U64.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.U64.wrapping_sub_val_eq, size64]
  have ha : a.val < 2 ^ 64 := by simpa [size64] using a.hBounds
  have h1 : a.val + (2 ^ 64 - b.val) = (a.val - b.val) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem slice_idx_k {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (k : ℕ)
    (hk : i.val = k) (hlt : k < s.val.length) :
    Slice.index_usize s i = .ok (s.val.getD k default) := by
  unfold Slice.index_usize
  change (match s.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (s.val.getD k default)
  rw [hk, List.getElem?_eq_getElem hlt, List.getD_eq_getElem _ _ hlt]

private theorem slice_upd_k {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (v : α)
    (hlt : i.val < s.val.length) :
    Slice.update s i v = .ok (s.set i v) := by
  unfold Slice.update
  change (match s.val[i.val]? with | none => fail Error.arrayOutOfBounds | some _ => ok (s.set i v)) = _
  rw [List.getElem?_eq_getElem hlt]

private theorem slice_range_to_ok {α : Type} (s : Slice α) (n : Usize) (hn : n.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := n } =
      .ok (Slice.from (s.val.take n.val) (by scalar_tac)) := by
  have hle : n.val ≤ s.length := hn
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Slice.length] at hle ⊢
  simp only [hle, ↓reduceIte, List.slice, List.drop_zero]
  rfl

private theorem slice_range_from_ok {α : Type} (s : Slice α) (k : Usize) (hk : k.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s { start := k } =
      .ok (Slice.from (s.val.drop k.val) (by scalar_tac)) := by
  have hle : k.val ≤ s.length := hk
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Slice.length] at hle ⊢
  simp only [hle, ↓reduceIte]
  apply congrArg Result.ok; apply Slice.ext; simp [Slice.drop]

private theorem slice_is_empty_eq {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s = .ok (decide (s.val.length = 0)) := by
  unfold core.slice.Slice.is_empty
  by_cases h : s.val.length = 0
  · have hl : Slice.len s = 0#usize := UScalar.eq_of_val_eq (by simp [Slice.len_val, Slice.length, h])
    simp [hl, h]
  · have hl : Slice.len s ≠ 0#usize := fun he => h (by
      have := congrArg UScalar.val he; simpa [Slice.len_val, Slice.length] using this)
    simp [hl, h]

/-! ## `dot_base` and `base_dot` -/

private theorem dot_base_loop0_step
    (a : Slice baby_bear.quintic.Quintic) (b : Slice baby_bear.BabyBear)
    (s0 s1 s2 s3 s4 : U64) :
    baby_bear.quintic.Quintic.dot_base_loop0 a b s0 s1 s2 s3 s4 =
      (do let r ← baby_bear.quintic.Quintic.dot_base_loop0.body a b s0 s1 s2 s3 s4
          match r with
          | .cont (a1, b1, s01, s11, s21, s31, s41) =>
            baby_bear.quintic.Quintic.dot_base_loop0 a1 b1 s01 s11 s21 s31 s41
          | .done res => ok res) := by
  unfold baby_bear.quintic.Quintic.dot_base_loop0; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_base_loop1_step
    (a : Slice baby_bear.quintic.Quintic) (b : Slice baby_bear.BabyBear)
    (s0 s1 s2 s3 s4 : U64) (rem i : Usize) :
    baby_bear.quintic.Quintic.dot_base_loop1 a b s0 s1 s2 s3 s4 rem i =
      (do let r ← baby_bear.quintic.Quintic.dot_base_loop1.body a b rem s0 s1 s2 s3 s4 i
          match r with
          | .cont (s01, s11, s21, s31, s41, i1) =>
            baby_bear.quintic.Quintic.dot_base_loop1 a b s01 s11 s21 s31 s41 rem i1
          | .done res => ok res) := by
  unfold baby_bear.quintic.Quintic.dot_base_loop1; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_base_limb4 {s : U64} (hs : s.val < p)
    {q0 q1 q2 q3 w0 w1 w2 w3 : U32}
    (hq0 : q0.val < p) (hq1 : q1.val < p) (hq2 : q2.val < p) (hq3 : q3.val < p)
    (hw0 : w0.val < p) (hw1 : w1.val < p) (hw2 : w2.val < p) (hw3 : w3.val < p) :
    Fits (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s (core.num.U64.wrapping_mul (UScalar.cast .U64 q0) (UScalar.cast .U64 w0)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 q1) (UScalar.cast .U64 w1)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 q2) (UScalar.cast .U64 w2)))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 q3) (UScalar.cast .U64 w3)))
      baby_bear.quintic.P_U64)
      (p - 1)
      ((s.val : F) + (q0.val : F) * (w0.val : F) + (q1.val : F) * (w1.val : F) +
        (q2.val : F) * (w2.val : F) + (q3.val : F) * (w3.val : F)) := by
  have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
  have hs' : Fits s (p - 1) (s.val : F) := ⟨by omega, rfl⟩
  exact fits_rem (fits_add (fits_add (fits_add (fits_add hs'
    (fits_mul (fits_cast hq0) (fits_cast hw0) P2) (by decide))
    (fits_mul (fits_cast hq1) (fits_cast hw1) P2) (by decide))
    (fits_mul (fits_cast hq2) (fits_cast hw2) P2) (by decide))
    (fits_mul (fits_cast hq3) (fits_cast hw3) P2) (by decide))

private theorem dot_base_loop0_correct :
    ∀ (m : ℕ) (a : Slice baby_bear.quintic.Quintic) (b : Slice baby_bear.BabyBear)
      (s0 s1 s2 s3 s4 : U64),
      a.val.length < m → a.val.length = b.val.length →
      (∀ k < a.val.length, Canon5 (a.val.getD k default)) →
      (∀ k < b.val.length, (b.val.getD k default).val < p) →
      s0.val < p → s1.val < p → s2.val < p → s3.val < p → s4.val < p →
      ∃ a' b' s0' s1' s2' s3' s4',
        baby_bear.quintic.Quintic.dot_base_loop0 a b s0 s1 s2 s3 s4 =
          .ok (a', b', s0', s1', s2', s3', s4') ∧
        a'.val.length = b'.val.length ∧ a'.val.length < 4 ∧
        (∀ k < a'.val.length, Canon5 (a'.val.getD k default)) ∧
        (∀ k < b'.val.length, (b'.val.getD k default).val < p) ∧
        s0'.val < p ∧ s1'.val < p ∧ s2'.val < p ∧ s3'.val < p ∧ s4'.val < p ∧
        eval5 (s0'.val : F) (s1'.val : F) (s2'.val : F) (s3'.val : F) (s4'.val : F) +
          ∑ k ∈ Finset.range a'.val.length,
            absF5 (a'.val.getD k default) * algebraMap F F5 ((b'.val.getD k default).val : F) =
        eval5 (s0.val : F) (s1.val : F) (s2.val : F) (s3.val : F) (s4.val : F) +
          ∑ k ∈ Finset.range a.val.length,
            absF5 (a.val.getD k default) * algebraMap F F5 ((b.val.getD k default).val : F) := by
  intro m
  induction m with
  | zero => intro a _ _ _ _ _ _ hm; omega
  | succ m ih =>
    intro a b s0 s1 s2 s3 s4 hm hlen ha hb hs0 hs1 hs2 hs3 hs4
    rw [dot_base_loop0_step]
    unfold baby_bear.quintic.Quintic.dot_base_loop0.body
    by_cases h4 : a.val.length ≥ 4
    · have ha4 : Slice.len a ≥ 4#usize := by
        change (4#usize).val ≤ (Slice.len a).val; simpa [Slice.len_val, Slice.length] using h4
      have hb4 : Slice.len b ≥ 4#usize := by
        change (4#usize).val ≤ (Slice.len b).val; simpa [Slice.len_val, Slice.length, ← hlen] using h4
      have hq0 := ha 0 (by omega); have hq1 := ha 1 (by omega)
      have hq2 := ha 2 (by omega); have hq3 := ha 3 (by omega)
      have hw0 := hb 0 (by omega); have hw1 := hb 1 (by omega)
      have hw2 := hb 2 (by omega); have hw3 := hb 3 (by omega)
      have f0 := dot_base_limb4 hs0 hq0.1 hq1.1 hq2.1 hq3.1 hw0 hw1 hw2 hw3
      have f1 := dot_base_limb4 hs1 hq0.2.1 hq1.2.1 hq2.2.1 hq3.2.1 hw0 hw1 hw2 hw3
      have f2 := dot_base_limb4 hs2 hq0.2.2.1 hq1.2.2.1 hq2.2.2.1 hq3.2.2.1 hw0 hw1 hw2 hw3
      have f3 := dot_base_limb4 hs3 hq0.2.2.2.1 hq1.2.2.2.1 hq2.2.2.2.1 hq3.2.2.2.1 hw0 hw1 hw2 hw3
      have f4 := dot_base_limb4 hs4 hq0.2.2.2.2 hq1.2.2.2.2 hq2.2.2.2.2 hq3.2.2.2.2 hw0 hw1 hw2 hw3
      let a1 : Slice baby_bear.quintic.Quintic := Slice.from (a.val.drop 4) (by scalar_tac)
      let b1 : Slice baby_bear.BabyBear := Slice.from (b.val.drop 4) (by scalar_tac)
      have ha1_len : a1.val.length = a.val.length - 4 := by simp [a1]
      have hb1_len : b1.val.length = b.val.length - 4 := by simp [b1]
      have hgeta : ∀ k < a1.val.length, a1.val.getD k default = a.val.getD (4 + k) default := fun k hk => by
        simp only [a1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hgetb : ∀ k < b1.val.length, b1.val.getD k default = b.val.getD (4 + k) default := fun k hk => by
        simp only [b1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      let s01 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s0 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 0 default) 0)) (UScalar.cast .U64 (b.val.getD 0 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 1 default) 0)) (UScalar.cast .U64 (b.val.getD 1 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 2 default) 0)) (UScalar.cast .U64 (b.val.getD 2 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 3 default) 0)) (UScalar.cast .U64 (b.val.getD 3 default))))
        baby_bear.quintic.P_U64
      let s11 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s1 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 0 default) 1)) (UScalar.cast .U64 (b.val.getD 0 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 1 default) 1)) (UScalar.cast .U64 (b.val.getD 1 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 2 default) 1)) (UScalar.cast .U64 (b.val.getD 2 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 3 default) 1)) (UScalar.cast .U64 (b.val.getD 3 default))))
        baby_bear.quintic.P_U64
      let s21 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s2 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 0 default) 2)) (UScalar.cast .U64 (b.val.getD 0 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 1 default) 2)) (UScalar.cast .U64 (b.val.getD 1 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 2 default) 2)) (UScalar.cast .U64 (b.val.getD 2 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 3 default) 2)) (UScalar.cast .U64 (b.val.getD 3 default))))
        baby_bear.quintic.P_U64
      let s31 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s3 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 0 default) 3)) (UScalar.cast .U64 (b.val.getD 0 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 1 default) 3)) (UScalar.cast .U64 (b.val.getD 1 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 2 default) 3)) (UScalar.cast .U64 (b.val.getD 2 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 3 default) 3)) (UScalar.cast .U64 (b.val.getD 3 default))))
        baby_bear.quintic.P_U64
      let s41 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add s4 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 0 default) 4)) (UScalar.cast .U64 (b.val.getD 0 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 1 default) 4)) (UScalar.cast .U64 (b.val.getD 1 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 2 default) 4)) (UScalar.cast .U64 (b.val.getD 2 default))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD 3 default) 4)) (UScalar.cast .U64 (b.val.getD 3 default))))
        baby_bear.quintic.P_U64
      obtain ⟨a', b', s0', s1', s2', s3', s4', heq, hlen', hlt4', ha', hb',
          hs0', hs1', hs2', hs3', hs4', hsum'⟩ :=
        ih a1 b1 s01 s11 s21 s31 s41 (by omega) (by omega)
          (fun k hk => by rw [hgeta k hk]; exact ha (4 + k) (by omega))
          (fun k hk => by rw [hgetb k hk]; exact hb (4 + k) (by omega))
          (by dsimp only [s01]; have := f0.1; simp only [p, BabyBear.p] at *; omega)
          (by dsimp only [s11]; have := f1.1; simp only [p, BabyBear.p] at *; omega)
          (by dsimp only [s21]; have := f2.1; simp only [p, BabyBear.p] at *; omega)
          (by dsimp only [s31]; have := f3.1; simp only [p, BabyBear.p] at *; omega)
          (by dsimp only [s41]; have := f4.1; simp only [p, BabyBear.p] at *; omega)
      refine ⟨a', b', s0', s1', s2', s3', s4', ?_, hlen', hlt4', ha', hb',
        hs0', hs1', hs2', hs3', hs4', ?_⟩
      · simp only [ha4, hb4, ↓reduceIte,
          slice_idx_k b 0#usize 0 rfl (by omega), slice_idx_k b 1#usize 1 rfl (by omega),
          slice_idx_k b 2#usize 2 rfl (by omega), slice_idx_k b 3#usize 3 rfl (by omega),
          slice_idx_k a 0#usize 0 rfl (by omega), slice_idx_k a 1#usize 1 rfl (by omega),
          slice_idx_k a 2#usize 2 rfl (by omega), slice_idx_k a 3#usize 3 rfl (by omega),
          q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ,
          slice_range_from_ok a 4#usize (by simp; omega), slice_range_from_ok b 4#usize (by simp; omega),
          bind_ok]
        exact heq
      · rw [hsum']
        have heval_step :
            eval5 (s01.val : F) (s11.val : F) (s21.val : F) (s31.val : F) (s41.val : F) =
            eval5 (s0.val : F) (s1.val : F) (s2.val : F) (s3.val : F) (s4.val : F) +
              absF5 (a.val.getD 0 default) * algebraMap F F5 ((b.val.getD 0 default).val : F) +
              absF5 (a.val.getD 1 default) * algebraMap F F5 ((b.val.getD 1 default).val : F) +
              absF5 (a.val.getD 2 default) * algebraMap F F5 ((b.val.getD 2 default).val : F) +
              absF5 (a.val.getD 3 default) * algebraMap F F5 ((b.val.getD 3 default).val : F) := by
          dsimp only [s01, s11, s21, s31, s41]
          rw [f0.2, f1.2, f2.2, f3.2, f4.2]
          simp only [eval5_add, eval5_smul, absF5]
        have hsplit : ∑ k ∈ Finset.range a.val.length,
              absF5 (a.val.getD k default) * algebraMap F F5 ((b.val.getD k default).val : F) =
            (∑ k ∈ Finset.range 4,
              absF5 (a.val.getD k default) * algebraMap F F5 ((b.val.getD k default).val : F)) +
            ∑ k ∈ Finset.range a1.val.length,
              absF5 (a1.val.getD k default) * algebraMap F F5 ((b1.val.getD k default).val : F) := by
          rw [show a.val.length = 4 + a1.val.length by omega, Finset.sum_range_add]
          apply congrArg (_ + ·)
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          rw [hgeta k hk, hgetb k (by omega)]
        rw [heval_step, hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        ring
    · have hna4 : ¬(Slice.len a ≥ 4#usize) := by
        change ¬((4#usize).val ≤ (Slice.len a).val); simpa [Slice.len_val, Slice.length] using h4
      refine ⟨a, b, s0, s1, s2, s3, s4, ?_, hlen, by omega, ha, hb, hs0, hs1, hs2, hs3, hs4, rfl⟩
      simp only [hna4, ↓reduceIte, bind_ok]

private theorem dot_base_loop1_correct (a : Slice baby_bear.quintic.Quintic) (b : Slice baby_bear.BabyBear)
    (rem : Usize) (hrem_a : rem.val = a.val.length) (hrem_b : rem.val = b.val.length) (hrem4 : rem.val < 4)
    (ha : ∀ k < a.val.length, Canon5 (a.val.getD k default))
    (hb : ∀ k < b.val.length, (b.val.getD k default).val < p) :
    ∀ (k : ℕ) (i : Usize) (s0 s1 s2 s3 s4 : U64),
      i.val + k = rem.val →
      s0.val ≤ (p - 1) + i.val * ((p - 1) * (p - 1)) →
      s1.val ≤ (p - 1) + i.val * ((p - 1) * (p - 1)) →
      s2.val ≤ (p - 1) + i.val * ((p - 1) * (p - 1)) →
      s3.val ≤ (p - 1) + i.val * ((p - 1) * (p - 1)) →
      s4.val ≤ (p - 1) + i.val * ((p - 1) * (p - 1)) →
      ∃ s0' s1' s2' s3' s4',
        baby_bear.quintic.Quintic.dot_base_loop1 a b s0 s1 s2 s3 s4 rem i =
          .ok (s0', s1', s2', s3', s4') ∧
        eval5 (s0'.val : F) (s1'.val : F) (s2'.val : F) (s3'.val : F) (s4'.val : F) =
        eval5 (s0.val : F) (s1.val : F) (s2.val : F) (s3.val : F) (s4.val : F) +
          ∑ j ∈ Finset.range k,
            absF5 (a.val.getD (i.val + j) default) * algebraMap F F5 ((b.val.getD (i.val + j) default).val : F) := by
  intro k
  induction k with
  | zero =>
    intro i s0 s1 s2 s3 s4 hik _ _ _ _ _
    rw [dot_base_loop1_step]
    unfold baby_bear.quintic.Quintic.dot_base_loop1.body
    have hni : ¬(i < rem) := by change ¬(i.val < rem.val); omega
    refine ⟨s0, s1, s2, s3, s4, ?_, by simp⟩
    simp only [hni, ↓reduceIte, bind_ok]
  | succ k ih =>
    intro i s0 s1 s2 s3 s4 hik hs0 hs1 hs2 hs3 hs4
    rw [dot_base_loop1_step]
    unfold baby_bear.quintic.Quintic.dot_base_loop1.body
    have hi : i < rem := by change i.val < rem.val; omega
    have hqi := ha i.val (by omega)
    have hwi := hb i.val (by omega)
    have hfit_bound : (p - 1) + i.val * ((p - 1) * (p - 1)) + (p - 1) * (p - 1) < 2 ^ 64 := by
      have hi3 : i.val ≤ 2 := by omega
      have hmul : i.val * ((p - 1) * (p - 1)) ≤ 2 * ((p - 1) * (p - 1)) := Nat.mul_le_mul_right _ hi3
      have h3 : (p - 1) + 3 * ((p - 1) * (p - 1)) < 2 ^ 64 := by decide
      omega
    have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
    have f0 := fits_add ⟨hs0, rfl⟩ (fits_mul (fits_cast hqi.1) (fits_cast hwi) P2) hfit_bound
    have f1 := fits_add ⟨hs1, rfl⟩ (fits_mul (fits_cast hqi.2.1) (fits_cast hwi) P2) hfit_bound
    have f2 := fits_add ⟨hs2, rfl⟩ (fits_mul (fits_cast hqi.2.2.1) (fits_cast hwi) P2) hfit_bound
    have f3 := fits_add ⟨hs3, rfl⟩ (fits_mul (fits_cast hqi.2.2.2.1) (fits_cast hwi) P2) hfit_bound
    have f4 := fits_add ⟨hs4, rfl⟩ (fits_mul (fits_cast hqi.2.2.2.2) (fits_cast hwi) P2) hfit_bound
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have h := add_usize_val (a := i) (b := 1#usize) (by have := rem.hBounds; simp only [UScalar.ofNatCore_val_eq] at *; omega)
      simpa using h
    let s01 := core.num.U64.wrapping_add s0 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD i.val default) 0)) (UScalar.cast .U64 (b.val.getD i.val default)))
    let s11 := core.num.U64.wrapping_add s1 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD i.val default) 1)) (UScalar.cast .U64 (b.val.getD i.val default)))
    let s21 := core.num.U64.wrapping_add s2 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD i.val default) 2)) (UScalar.cast .U64 (b.val.getD i.val default)))
    let s31 := core.num.U64.wrapping_add s3 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD i.val default) 3)) (UScalar.cast .U64 (b.val.getD i.val default)))
    let s41 := core.num.U64.wrapping_add s4 (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (a.val.getD i.val default) 4)) (UScalar.cast .U64 (b.val.getD i.val default)))
    have hstep_le : (p - 1) + i.val * ((p - 1) * (p - 1)) + (p - 1) * (p - 1) =
        (p - 1) + (i.val + 1) * ((p - 1) * (p - 1)) := by ring
    obtain ⟨s0', s1', s2', s3', s4', heq, hval⟩ :=
      ih (core.num.Usize.wrapping_add i 1#usize) s01 s11 s21 s31 s41
        (by omega) (by rw [hi1, ← hstep_le]; exact f0.1)
        (by rw [hi1, ← hstep_le]; exact f1.1) (by rw [hi1, ← hstep_le]; exact f2.1)
        (by rw [hi1, ← hstep_le]; exact f3.1) (by rw [hi1, ← hstep_le]; exact f4.1)
    refine ⟨s0', s1', s2', s3', s4', ?_, ?_⟩
    · simp only [hi, ↓reduceIte,
        slice_idx_k b i i.val rfl (by omega), slice_idx_k a i i.val rfl (by omega),
        q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok]
      exact heq
    · rw [hval, f0.2, f1.2, f2.2, f3.2, f4.2, eval5_add, eval5_smul, Finset.sum_range_succ']
      have hshift : ∑ j ∈ Finset.range k,
            absF5 (a.val.getD ((core.num.Usize.wrapping_add i 1#usize).val + j) default) *
              algebraMap F F5 ((b.val.getD ((core.num.Usize.wrapping_add i 1#usize).val + j) default).val : F) =
          ∑ j ∈ Finset.range k,
            absF5 (a.val.getD (i.val + (j + 1)) default) *
              algebraMap F F5 ((b.val.getD (i.val + (j + 1)) default).val : F) := by
        apply Finset.sum_congr rfl; intro j _
        rw [hi1, show i.val + 1 + j = i.val + (j + 1) by omega]
      rw [hshift, Nat.add_zero]; simp only [absF5]; ring

theorem dot_base_correct (a : Slice baby_bear.quintic.Quintic) (b : Slice baby_bear.BabyBear)
    (ha : ∀ k < min a.val.length b.val.length, Canon5 (a.val.getD k default))
    (hb : ∀ k < min a.val.length b.val.length, (b.val.getD k default).val < p) :
    ∃ z, baby_bear.quintic.Quintic.dot_base a b = .ok z ∧ Canon5 z ∧
      absF5 z = ∑ k ∈ Finset.range (min a.val.length b.val.length),
        absF5 (a.val.getD k default) * algebraMap F F5 ((b.val.getD k default).val : F) := by
  let n : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hn_val : n.val = min a.val.length b.val.length := by
    by_cases h : Slice.len a < Slice.len b
    · have h' : a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
      simp [n, h, Slice.len_val, Slice.length, Nat.min_eq_left (Nat.le_of_lt h')]
    · have h' : b.val.length ≤ a.val.length := by
        have : ¬(a.val.length < b.val.length) := by simpa [Slice.len_val, Slice.length] using h
        omega
      simp [n, h, Slice.len_val, Slice.length, Nat.min_eq_right h']
  let a1 : Slice baby_bear.quintic.Quintic := Slice.from (a.val.take n.val) (by scalar_tac)
  let b1 : Slice baby_bear.BabyBear := Slice.from (b.val.take n.val) (by scalar_tac)
  have ha1_len : a1.val.length = n.val := by simp [a1]; omega
  have hb1_len : b1.val.length = n.val := by simp [b1]; omega
  have hgeta : ∀ k < n.val, a1.val.getD k default = a.val.getD k default := fun k hk => by
    simp only [a1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte]
  have hgetb : ∀ k < n.val, b1.val.getD k default = b.val.getD k default := fun k hk => by
    simp only [b1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte]
  have h0p : (0#u64).val < p := by decide
  obtain ⟨a2, b2, s0, s1, s2, s3, s4, el0, hlen2, hlt4, ha2, hb2, hs0, hs1, hs2, hs3, hs4, hsum0⟩ :=
    dot_base_loop0_correct (n.val + 1) a1 b1 0#u64 0#u64 0#u64 0#u64 0#u64
      (by omega) (by omega)
      (fun k hk => by rw [hgeta k (by omega)]; exact ha k (by omega))
      (fun k hk => by rw [hgetb k (by omega)]; exact hb k (by omega))
      h0p h0p h0p h0p h0p
  have hrem_eq : (if Slice.len a2 < Slice.len b2 then Slice.len a2 else Slice.len b2) = Slice.len b2 := by
    have hnl : ¬(Slice.len a2 < Slice.len b2) := by
      change ¬((Slice.len a2).val < (Slice.len b2).val)
      simp only [Slice.len_val, Slice.length, hlen2]; omega
    simp [hnl]
  have hrem_a : (Slice.len b2).val = a2.val.length := by simp [Slice.len_val, Slice.length, hlen2]
  have hrem_b : (Slice.len b2).val = b2.val.length := by simp [Slice.len_val, Slice.length]
  obtain ⟨s0', s1', s2', s3', s4', el1, hsum1⟩ :=
    dot_base_loop1_correct a2 b2 (Slice.len b2) hrem_a hrem_b (by omega) ha2 hb2
      a2.val.length 0#usize s0 s1 s2 s3 s4 (by simp [hrem_a])
      (by simp only [p, BabyBear.p, UScalar.ofNatCore_val_eq, Nat.zero_mul, Nat.add_zero] at *; omega)
      (by simp only [p, BabyBear.p, UScalar.ofNatCore_val_eq, Nat.zero_mul, Nat.add_zero] at *; omega)
      (by simp only [p, BabyBear.p, UScalar.ofNatCore_val_eq, Nat.zero_mul, Nat.add_zero] at *; omega)
      (by simp only [p, BabyBear.p, UScalar.ofNatCore_val_eq, Nat.zero_mul, Nat.add_zero] at *; omega)
      (by simp only [p, BabyBear.p, UScalar.ofNatCore_val_eq, Nat.zero_mul, Nat.add_zero] at *; omega)
  obtain ⟨z0, ez0, cz0, vz0⟩ := red_u64_correct s0'
  obtain ⟨z1, ez1, cz1, vz1⟩ := red_u64_correct s1'
  obtain ⟨z2, ez2, cz2, vz2⟩ := red_u64_correct s2'
  obtain ⟨z3, ez3, cz3, vz3⟩ := red_u64_correct s3'
  obtain ⟨z4, ez4, cz4, vz4⟩ := red_u64_correct s4'
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨cz0, cz1, cz2, cz3, cz4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.dot_base
    have hmin_ok : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = .ok n := by
      by_cases h : Slice.len a < Slice.len b <;> simp [n, h]
    have hrem_ok : (if Slice.len a2 < Slice.len b2 then ok (Slice.len a2) else ok (Slice.len b2)) =
        .ok (Slice.len b2) := by
      have hnl : ¬(Slice.len a2 < Slice.len b2) := by
        change ¬((Slice.len a2).val < (Slice.len b2).val)
        simp only [Slice.len_val, Slice.length, hlen2]; omega
      simp [hnl]
    refine ok_bind hmin_ok ?_
    refine ok_bind (slice_range_to_ok a n (by omega)) ?_
    refine ok_bind (slice_range_to_ok b n (by omega)) ?_
    refine ok_bind el0 ?_
    refine ok_bind hrem_ok ?_
    refine ok_bind el1 ?_
    refine ok_bind ez0 (ok_bind ez1 (ok_bind ez2 (ok_bind ez3 (ok_bind ez4 rfl))))
  · rw [abs_five, vz0, vz1, vz2, vz3, vz4, hsum1]
    simp only [UScalar.ofNatCore_val_eq, Nat.zero_add]
    rw [hsum0]
    have hzero : eval5 ((0#u64).val : F) ((0#u64).val : F) ((0#u64).val : F)
        ((0#u64).val : F) ((0#u64).val : F) = 0 := by simp [eval5]
    rw [hzero, zero_add, ha1_len, ← hn_val]
    apply Finset.sum_congr rfl
    intro k hk; rw [Finset.mem_range] at hk
    rw [hgeta k hk, hgetb k hk]

theorem base_dot_correct (x : Slice baby_bear.quintic.Quintic) (w : Slice baby_bear.BabyBear)
    (hx : ∀ k < min x.val.length w.val.length, Canon5 (x.val.getD k default))
    (hw : ∀ k < min x.val.length w.val.length, (w.val.getD k default).val < p) :
    ∃ z, baby_bear.quintic.base_dot x w = .ok z ∧ Canon5 z ∧
      absF5 z = ∑ k ∈ Finset.range (min x.val.length w.val.length),
        absF5 (x.val.getD k default) * algebraMap F F5 ((w.val.getD k default).val : F) :=
  dot_base_correct x w hx hw

/-! ## `dot_product` -/

private theorem dot_product_loop0_step
    (d0 d1 d7 d8 : U64) (pa pb : Slice baby_bear.quintic.Quintic) :
    baby_bear.quintic.Quintic.dot_product_loop0 d0 d1 d7 d8 pa pb =
      (do let r ← baby_bear.quintic.Quintic.dot_product_loop0.body d0 d1 d7 d8 pa pb
          match r with
          | .cont (d0', d1', d7', d8', pa', pb') =>
            baby_bear.quintic.Quintic.dot_product_loop0 d0' d1' d7' d8' pa' pb'
          | .done res => ok res) := by
  unfold baby_bear.quintic.Quintic.dot_product_loop0; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_product_loop1_step
    (d2 d3 d6 : U64) (pa pb : Slice baby_bear.quintic.Quintic) :
    baby_bear.quintic.Quintic.dot_product_loop1 d2 d3 d6 pa pb =
      (do let r ← baby_bear.quintic.Quintic.dot_product_loop1.body d2 d3 d6 pa pb
          match r with
          | .cont (d2', d3', d6', pa', pb') =>
            baby_bear.quintic.Quintic.dot_product_loop1 d2' d3' d6' pa' pb'
          | .done res => ok res) := by
  unfold baby_bear.quintic.Quintic.dot_product_loop1; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem dot_product_loop2_step
    (d4 d5 : U64) (pa pb : Slice baby_bear.quintic.Quintic) :
    baby_bear.quintic.Quintic.dot_product_loop2 d4 d5 pa pb =
      (do let r ← baby_bear.quintic.Quintic.dot_product_loop2.body d4 d5 pa pb
          match r with
          | .cont (d4', d5', pa', pb') =>
            baby_bear.quintic.Quintic.dot_product_loop2 d4' d5' pa' pb'
          | .done res => ok res) := by
  unfold baby_bear.quintic.Quintic.dot_product_loop2; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private def cLimb (q : baby_bear.quintic.Quintic) (i : ℕ) : F := ((q5Limb q i).val : F)

private theorem dot_product_loop0_correct :
    ∀ (m : ℕ) (d0 d1 d7 d8 : U64) (pa pb : Slice baby_bear.quintic.Quintic),
      pa.val.length < m → pa.val.length = pb.val.length →
      (∀ k < pa.val.length, Canon5 (pa.val.getD k default)) →
      (∀ k < pb.val.length, Canon5 (pb.val.getD k default)) →
      d0.val < p → d1.val < p → d7.val < p → d8.val < p →
      ∃ d0' d1' d7' d8' pa' pb',
        baby_bear.quintic.Quintic.dot_product_loop0 d0 d1 d7 d8 pa pb =
          .ok (d0', d1', d7', d8', pa', pb') ∧
        pa'.val.length = pb'.val.length ∧ pa'.val.length < 2 ∧
        (∀ k < pa'.val.length, Canon5 (pa'.val.getD k default)) ∧
        (∀ k < pb'.val.length, Canon5 (pb'.val.getD k default)) ∧
        d0'.val < p ∧ d1'.val < p ∧ d7'.val < p ∧ d8'.val < p ∧
        (d0'.val : F) + ∑ k ∈ Finset.range pa'.val.length,
            cLimb (pa'.val.getD k default) 0 * cLimb (pb'.val.getD k default) 0 =
          (d0.val : F) + ∑ k ∈ Finset.range pa.val.length,
            cLimb (pa.val.getD k default) 0 * cLimb (pb.val.getD k default) 0 ∧
        (d1'.val : F) + ∑ k ∈ Finset.range pa'.val.length,
            (cLimb (pa'.val.getD k default) 0 * cLimb (pb'.val.getD k default) 1 +
             cLimb (pa'.val.getD k default) 1 * cLimb (pb'.val.getD k default) 0) =
          (d1.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 0 * cLimb (pb.val.getD k default) 1 +
             cLimb (pa.val.getD k default) 1 * cLimb (pb.val.getD k default) 0) ∧
        (d7'.val : F) + ∑ k ∈ Finset.range pa'.val.length,
            (cLimb (pa'.val.getD k default) 3 * cLimb (pb'.val.getD k default) 4 +
             cLimb (pa'.val.getD k default) 4 * cLimb (pb'.val.getD k default) 3) =
          (d7.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 3 * cLimb (pb.val.getD k default) 4 +
             cLimb (pa.val.getD k default) 4 * cLimb (pb.val.getD k default) 3) ∧
        (d8'.val : F) + ∑ k ∈ Finset.range pa'.val.length,
            cLimb (pa'.val.getD k default) 4 * cLimb (pb'.val.getD k default) 4 =
          (d8.val : F) + ∑ k ∈ Finset.range pa.val.length,
            cLimb (pa.val.getD k default) 4 * cLimb (pb.val.getD k default) 4 := by
  intro m
  induction m with
  | zero => intro _ _ _ _ pa _ hm; omega
  | succ m ih =>
    intro d0 d1 d7 d8 pa pb hm hlen ha hb hd0 hd1 hd7 hd8
    rw [dot_product_loop0_step]
    unfold baby_bear.quintic.Quintic.dot_product_loop0.body
    by_cases h2 : pa.val.length ≥ 2
    · have ha2 : Slice.len pa ≥ 2#usize := by
        change (2#usize).val ≤ (Slice.len pa).val; simpa [Slice.len_val, Slice.length] using h2
      have hb2 : Slice.len pb ≥ 2#usize := by
        change (2#usize).val ≤ (Slice.len pb).val; simpa [Slice.len_val, Slice.length, ← hlen] using h2
      have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
      have hpa0 := ha 0 (by omega); have hpa1 := ha 1 (by omega)
      have hpb0 := hb 0 (by omega); have hpb1 := hb 1 (by omega)
      have f0 := fits_rem (fits_add (fits_add (fits_lt_p hd0)
        (fits_mul (fits_cast hpa0.1) (fits_cast hpb0.1) P2) (by decide))
        (fits_mul (fits_cast hpa1.1) (fits_cast hpb1.1) P2) (by decide))
      have f1 := fits_rem (fits_add (fits_add (fits_add (fits_add (fits_lt_p hd1)
        (fits_mul (fits_cast hpa0.1) (fits_cast hpb0.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.1) (fits_cast hpb0.1) P2) (by decide))
        (fits_mul (fits_cast hpa1.1) (fits_cast hpb1.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa1.2.1) (fits_cast hpb1.1) P2) (by decide))
      have f7 := fits_rem (fits_add (fits_add (fits_add (fits_add (fits_lt_p hd7)
        (fits_mul (fits_cast hpa0.2.2.2.1) (fits_cast hpb0.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.2) (fits_cast hpb0.2.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa1.2.2.2.1) (fits_cast hpb1.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa1.2.2.2.2) (fits_cast hpb1.2.2.2.1) P2) (by decide))
      have f8 := fits_rem (fits_add (fits_add (fits_lt_p hd8)
        (fits_mul (fits_cast hpa0.2.2.2.2) (fits_cast hpb0.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa1.2.2.2.2) (fits_cast hpb1.2.2.2.2) P2) (by decide))
      let pa1 : Slice baby_bear.quintic.Quintic := Slice.from (pa.val.drop 2) (by scalar_tac)
      let pb1 : Slice baby_bear.quintic.Quintic := Slice.from (pb.val.drop 2) (by scalar_tac)
      have hpa1_len : pa1.val.length = pa.val.length - 2 := by simp [pa1]
      have hpb1_len : pb1.val.length = pb.val.length - 2 := by simp [pb1]
      have hgeta : ∀ k < pa1.val.length, pa1.val.getD k default = pa.val.getD (2 + k) default := fun k _ => by
        simp only [pa1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hgetb : ∀ k < pb1.val.length, pb1.val.getD k default = pb.val.getD (2 + k) default := fun k _ => by
        simp only [pb1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      let d02 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d0
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 0))))
        baby_bear.quintic.P_U64
      let d12 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d1
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 0))))
        baby_bear.quintic.P_U64
      let d72 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d7
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 3))))
        baby_bear.quintic.P_U64
      let d82 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d8
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 1 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 1 default) 4))))
        baby_bear.quintic.P_U64
      obtain ⟨d0', d1', d7', d8', pa', pb', heq, hlen', hlt2', ha', hb',
          hd0', hd1', hd7', hd8', hs0, hs1, hs7, hs8⟩ :=
        ih d02 d12 d72 d82 pa1 pb1 (by omega) (by omega)
          (fun k hk => by rw [hgeta k hk]; exact ha (2 + k) (by omega))
          (fun k hk => by rw [hgetb k hk]; exact hb (2 + k) (by omega))
          (by dsimp only [d02]; have := f0.1; simp only [p, BabyBear.p] at *; omega)
          (by dsimp only [d12]; have := f1.1; simp only [p, BabyBear.p] at *; omega)
          (by dsimp only [d72]; have := f7.1; simp only [p, BabyBear.p] at *; omega)
          (by dsimp only [d82]; have := f8.1; simp only [p, BabyBear.p] at *; omega)
      have hsplit : ∀ (g : baby_bear.quintic.Quintic → baby_bear.quintic.Quintic → F),
          ∑ k ∈ Finset.range pa.val.length, g (pa.val.getD k default) (pb.val.getD k default) =
          g (pa.val.getD 0 default) (pb.val.getD 0 default) +
          g (pa.val.getD 1 default) (pb.val.getD 1 default) +
          ∑ k ∈ Finset.range pa1.val.length, g (pa1.val.getD k default) (pb1.val.getD k default) := by
        intro g
        rw [show pa.val.length = 2 + pa1.val.length by omega, Finset.sum_range_add,
          Finset.sum_range_succ, Finset.sum_range_one]
        congr 1; apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_range] at hk
        rw [hgeta k hk, hgetb k (by omega)]
      refine ⟨d0', d1', d7', d8', pa', pb', ?_, hlen', hlt2', ha', hb',
        hd0', hd1', hd7', hd8', ?_, ?_, ?_, ?_⟩
      · simp only [ha2, hb2, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          q5_idx0, q5_idx1, q5_idx3, q5_idx4, lift, remPQ,
          slice_range_from_ok pa 2#usize (by simp; omega), slice_range_from_ok pb 2#usize (by simp; omega),
          bind_ok]
        exact heq
      · rw [hs0]; dsimp only [d02]; rw [f0.2, hsplit (fun x y => cLimb x 0 * cLimb y 0)]; simp only [cLimb]; ring
      · rw [hs1]; dsimp only [d12]; rw [f1.2, hsplit (fun x y => cLimb x 0 * cLimb y 1 + cLimb x 1 * cLimb y 0)]; simp only [cLimb]; ring
      · rw [hs7]; dsimp only [d72]; rw [f7.2, hsplit (fun x y => cLimb x 3 * cLimb y 4 + cLimb x 4 * cLimb y 3)]; simp only [cLimb]; ring
      · rw [hs8]; dsimp only [d82]; rw [f8.2, hsplit (fun x y => cLimb x 4 * cLimb y 4)]; simp only [cLimb]; ring
    · have hna2 : ¬(Slice.len pa ≥ 2#usize) := by
        change ¬((2#usize).val ≤ (Slice.len pa).val); simpa [Slice.len_val, Slice.length] using h2
      refine ⟨d0, d1, d7, d8, pa, pb, ?_, hlen, by omega, ha, hb,
        hd0, hd1, hd7, hd8, rfl, rfl, rfl, rfl⟩
      simp only [hna2, ↓reduceIte, bind_ok]

private theorem dot_product_loop1_correct :
    ∀ (m : ℕ) (d2 d3 d6 : U64) (pa pb : Slice baby_bear.quintic.Quintic),
      pa.val.length < m → pa.val.length = pb.val.length →
      (∀ k < pa.val.length, Canon5 (pa.val.getD k default)) →
      (∀ k < pb.val.length, Canon5 (pb.val.getD k default)) →
      d2.val < p → d3.val < p → d6.val < p →
      ∃ d2' d3' d6',
        baby_bear.quintic.Quintic.dot_product_loop1 d2 d3 d6 pa pb = .ok (d2', d3', d6') ∧
        d2'.val < p ∧ d3'.val < p ∧ d6'.val < p ∧
        (d2'.val : F) = (d2.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 0 * cLimb (pb.val.getD k default) 2 +
             cLimb (pa.val.getD k default) 1 * cLimb (pb.val.getD k default) 1 +
             cLimb (pa.val.getD k default) 2 * cLimb (pb.val.getD k default) 0) ∧
        (d3'.val : F) = (d3.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 0 * cLimb (pb.val.getD k default) 3 +
             cLimb (pa.val.getD k default) 1 * cLimb (pb.val.getD k default) 2 +
             cLimb (pa.val.getD k default) 2 * cLimb (pb.val.getD k default) 1 +
             cLimb (pa.val.getD k default) 3 * cLimb (pb.val.getD k default) 0) ∧
        (d6'.val : F) = (d6.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 2 * cLimb (pb.val.getD k default) 4 +
             cLimb (pa.val.getD k default) 3 * cLimb (pb.val.getD k default) 3 +
             cLimb (pa.val.getD k default) 4 * cLimb (pb.val.getD k default) 2) := by
  intro m
  induction m with
  | zero => intro _ _ _ pa _ hm; omega
  | succ m ih =>
    intro d2 d3 d6 pa pb hm hlen ha hb hd2 hd3 hd6
    rw [dot_product_loop1_step]
    unfold baby_bear.quintic.Quintic.dot_product_loop1.body
    by_cases h0 : pa.val.length = 0
    · refine ⟨d2, d3, d6, ?_, hd2, hd3, hd6, by simp [h0], by simp [h0], by simp [h0]⟩
      simp only [slice_is_empty_eq, h0, decide_true, ↓reduceIte, bind_ok]
    · have hb0 : pb.val.length ≠ 0 := by omega
      have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
      have hpa0 := ha 0 (by omega); have hpb0 := hb 0 (by omega)
      have f2 := fits_rem (fits_add (fits_add (fits_add (fits_lt_p hd2)
        (fits_mul (fits_cast hpa0.1) (fits_cast hpb0.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.1) (fits_cast hpb0.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.1) (fits_cast hpb0.1) P2) (by decide))
      have f3 := fits_rem (fits_add (fits_add (fits_add (fits_add (fits_lt_p hd3)
        (fits_mul (fits_cast hpa0.1) (fits_cast hpb0.2.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.1) (fits_cast hpb0.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.1) (fits_cast hpb0.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.1) (fits_cast hpb0.1) P2) (by decide))
      have f6 := fits_rem (fits_add (fits_add (fits_add (fits_lt_p hd6)
        (fits_mul (fits_cast hpa0.2.2.1) (fits_cast hpb0.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.1) (fits_cast hpb0.2.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.2) (fits_cast hpb0.2.2.1) P2) (by decide))
      let pa1 : Slice baby_bear.quintic.Quintic := Slice.from (pa.val.drop 1) (by scalar_tac)
      let pb1 : Slice baby_bear.quintic.Quintic := Slice.from (pb.val.drop 1) (by scalar_tac)
      have hpa1_len : pa1.val.length = pa.val.length - 1 := by simp [pa1]
      have hpb1_len : pb1.val.length = pb.val.length - 1 := by simp [pb1]
      have hgeta : ∀ k < pa1.val.length, pa1.val.getD k default = pa.val.getD (1 + k) default := fun k _ => by
        simp only [pa1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hgetb : ∀ k < pb1.val.length, pb1.val.getD k default = pb.val.getD (1 + k) default := fun k _ => by
        simp only [pb1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      let d21 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d2
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 2))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 2)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        baby_bear.quintic.P_U64
      let d31 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d3
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 2))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 2)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        baby_bear.quintic.P_U64
      let d61 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d6
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 2)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 2))))
        baby_bear.quintic.P_U64
      obtain ⟨d2', d3', d6', heq, hd2', hd3', hd6', hs2, hs3, hs6⟩ :=
        ih d21 d31 d61 pa1 pb1 (by omega) (by omega)
          (fun k hk => by rw [hgeta k hk]; exact ha (1 + k) (by omega))
          (fun k hk => by rw [hgetb k hk]; exact hb (1 + k) (by omega))
          (by dsimp only [d21]; have := f2.1; simp only [p, BabyBear.p] at *; omega)
          (by dsimp only [d31]; have := f3.1; simp only [p, BabyBear.p] at *; omega)
          (by dsimp only [d61]; have := f6.1; simp only [p, BabyBear.p] at *; omega)
      have hsplit : ∀ (g : baby_bear.quintic.Quintic → baby_bear.quintic.Quintic → F),
          ∑ k ∈ Finset.range pa.val.length, g (pa.val.getD k default) (pb.val.getD k default) =
          g (pa.val.getD 0 default) (pb.val.getD 0 default) +
          ∑ k ∈ Finset.range pa1.val.length, g (pa1.val.getD k default) (pb1.val.getD k default) := by
        intro g
        rw [show pa.val.length = 1 + pa1.val.length by omega, Finset.sum_range_add, Finset.sum_range_one]
        congr 1; apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_range] at hk
        rw [hgeta k hk, hgetb k (by omega)]
      refine ⟨d2', d3', d6', ?_, hd2', hd3', hd6', ?_, ?_, ?_⟩
      · simp only [slice_is_empty_eq, h0, hb0, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
          q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ,
          slice_range_from_ok pa 1#usize (by simp; omega), slice_range_from_ok pb 1#usize (by simp; omega)]
        exact heq
      · rw [hs2]; dsimp only [d21]; rw [f2.2, hsplit (fun x y => cLimb x 0 * cLimb y 2 + cLimb x 1 * cLimb y 1 + cLimb x 2 * cLimb y 0)]; simp only [cLimb]; ring
      · rw [hs3]; dsimp only [d31]; rw [f3.2, hsplit (fun x y => cLimb x 0 * cLimb y 3 + cLimb x 1 * cLimb y 2 + cLimb x 2 * cLimb y 1 + cLimb x 3 * cLimb y 0)]; simp only [cLimb]; ring
      · rw [hs6]; dsimp only [d61]; rw [f6.2, hsplit (fun x y => cLimb x 2 * cLimb y 4 + cLimb x 3 * cLimb y 3 + cLimb x 4 * cLimb y 2)]; simp only [cLimb]; ring

private theorem dot_product_loop2_correct :
    ∀ (m : ℕ) (d4 d5 : U64) (pa pb : Slice baby_bear.quintic.Quintic),
      pa.val.length < m → pa.val.length = pb.val.length →
      (∀ k < pa.val.length, Canon5 (pa.val.getD k default)) →
      (∀ k < pb.val.length, Canon5 (pb.val.getD k default)) →
      d4.val < p → d5.val < p →
      ∃ d4' d5',
        baby_bear.quintic.Quintic.dot_product_loop2 d4 d5 pa pb = .ok (d4', d5') ∧
        d4'.val < p ∧ d5'.val < p ∧
        (d4'.val : F) = (d4.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 0 * cLimb (pb.val.getD k default) 4 +
             cLimb (pa.val.getD k default) 1 * cLimb (pb.val.getD k default) 3 +
             cLimb (pa.val.getD k default) 2 * cLimb (pb.val.getD k default) 2 +
             cLimb (pa.val.getD k default) 3 * cLimb (pb.val.getD k default) 1 +
             cLimb (pa.val.getD k default) 4 * cLimb (pb.val.getD k default) 0) ∧
        (d5'.val : F) = (d5.val : F) + ∑ k ∈ Finset.range pa.val.length,
            (cLimb (pa.val.getD k default) 1 * cLimb (pb.val.getD k default) 4 +
             cLimb (pa.val.getD k default) 2 * cLimb (pb.val.getD k default) 3 +
             cLimb (pa.val.getD k default) 3 * cLimb (pb.val.getD k default) 2 +
             cLimb (pa.val.getD k default) 4 * cLimb (pb.val.getD k default) 1) := by
  intro m
  induction m with
  | zero => intro _ _ pa _ hm; omega
  | succ m ih =>
    intro d4 d5 pa pb hm hlen ha hb hd4 hd5
    rw [dot_product_loop2_step]
    unfold baby_bear.quintic.Quintic.dot_product_loop2.body
    by_cases h0 : pa.val.length = 0
    · refine ⟨d4, d5, ?_, hd4, hd5, by simp [h0], by simp [h0]⟩
      simp only [slice_is_empty_eq, h0, decide_true, ↓reduceIte, bind_ok]
    · have hb0 : pb.val.length ≠ 0 := by omega
      have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
      have hpa0 := ha 0 (by omega); have hpb0 := hb 0 (by omega)
      have f4a := fits_rem (fits_add (fits_add (fits_add (fits_add (fits_lt_p hd4)
        (fits_mul (fits_cast hpa0.1) (fits_cast hpb0.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.1) (fits_cast hpb0.2.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.1) (fits_cast hpb0.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.1) (fits_cast hpb0.2.1) P2) (by decide))
      have f4 := fits_rem (fits_add f4a (fits_mul (fits_cast hpa0.2.2.2.2) (fits_cast hpb0.1) P2) (by decide))
      have f5 := fits_rem (fits_add (fits_add (fits_add (fits_add (fits_lt_p hd5)
        (fits_mul (fits_cast hpa0.2.1) (fits_cast hpb0.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.1) (fits_cast hpb0.2.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.1) (fits_cast hpb0.2.2.1) P2) (by decide))
        (fits_mul (fits_cast hpa0.2.2.2.2) (fits_cast hpb0.2.1) P2) (by decide))
      let pa1 : Slice baby_bear.quintic.Quintic := Slice.from (pa.val.drop 1) (by scalar_tac)
      let pb1 : Slice baby_bear.quintic.Quintic := Slice.from (pb.val.drop 1) (by scalar_tac)
      have hpa1_len : pa1.val.length = pa.val.length - 1 := by simp [pa1]
      have hpb1_len : pb1.val.length = pb.val.length - 1 := by simp [pb1]
      have hgeta : ∀ k < pa1.val.length, pa1.val.getD k default = pa.val.getD (1 + k) default := fun k _ => by
        simp only [pa1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hgetb : ∀ k < pb1.val.length, pb1.val.getD k default = pb.val.getD (1 + k) default := fun k _ => by
        simp only [pb1, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_drop]
      let d41 := umod (core.num.U64.wrapping_add
        (umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d4
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 2)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 2))))
          (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
          baby_bear.quintic.P_U64)
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        baby_bear.quintic.P_U64
      let d51 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add d5
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 2)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 2))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
        baby_bear.quintic.P_U64
      obtain ⟨d4', d5', heq, hd4', hd5', hs4, hs5⟩ :=
        ih d41 d51 pa1 pb1 (by omega) (by omega)
          (fun k hk => by rw [hgeta k hk]; exact ha (1 + k) (by omega))
          (fun k hk => by rw [hgetb k hk]; exact hb (1 + k) (by omega))
          (by dsimp only [d41]; have := f4.1; simp only [p, BabyBear.p] at *; omega)
          (by dsimp only [d51]; have := f5.1; simp only [p, BabyBear.p] at *; omega)
      have hsplit : ∀ (g : baby_bear.quintic.Quintic → baby_bear.quintic.Quintic → F),
          ∑ k ∈ Finset.range pa.val.length, g (pa.val.getD k default) (pb.val.getD k default) =
          g (pa.val.getD 0 default) (pb.val.getD 0 default) +
          ∑ k ∈ Finset.range pa1.val.length, g (pa1.val.getD k default) (pb1.val.getD k default) := by
        intro g
        rw [show pa.val.length = 1 + pa1.val.length by omega, Finset.sum_range_add, Finset.sum_range_one]
        congr 1; apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_range] at hk
        rw [hgeta k hk, hgetb k (by omega)]
      refine ⟨d4', d5', ?_, hd4', hd5', ?_, ?_⟩
      · simp only [slice_is_empty_eq, h0, hb0, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
          q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, remPQ,
          slice_range_from_ok pa 1#usize (by simp; omega), slice_range_from_ok pb 1#usize (by simp; omega)]
        exact heq
      · rw [hs4]; dsimp only [d41]; rw [f4.2, hsplit (fun x y => cLimb x 0 * cLimb y 4 + cLimb x 1 * cLimb y 3 + cLimb x 2 * cLimb y 2 + cLimb x 3 * cLimb y 1 + cLimb x 4 * cLimb y 0)]; simp only [cLimb]; ring
      · rw [hs5]; dsimp only [d51]; rw [f5.2, hsplit (fun x y => cLimb x 1 * cLimb y 4 + cLimb x 2 * cLimb y 3 + cLimb x 3 * cLimb y 2 + cLimb x 4 * cLimb y 1)]; simp only [cLimb]; ring

theorem dot_product_correct (a b : Slice baby_bear.quintic.Quintic)
    (ha : ∀ k < min a.val.length b.val.length, Canon5 (a.val.getD k default))
    (hb : ∀ k < min a.val.length b.val.length, Canon5 (b.val.getD k default)) :
    ∃ z, baby_bear.quintic.Quintic.dot_product a b = .ok z ∧ Canon5 z ∧
      absF5 z = ∑ k ∈ Finset.range (min a.val.length b.val.length),
        absF5 (a.val.getD k default) * absF5 (b.val.getD k default) := by
  let n : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hn_val : n.val = min a.val.length b.val.length := by
    by_cases h : Slice.len a < Slice.len b
    · have h' : a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
      simp [n, h, Slice.len_val, Slice.length, Nat.min_eq_left (Nat.le_of_lt h')]
    · have h' : b.val.length ≤ a.val.length := by
        have : ¬(a.val.length < b.val.length) := by simpa [Slice.len_val, Slice.length] using h
        omega
      simp [n, h, Slice.len_val, Slice.length, Nat.min_eq_right h']
  let a_eq : Slice baby_bear.quintic.Quintic := Slice.from (a.val.take n.val) (by scalar_tac)
  let b_eq : Slice baby_bear.quintic.Quintic := Slice.from (b.val.take n.val) (by scalar_tac)
  have ha_len : a_eq.val.length = n.val := by simp [a_eq]; omega
  have hb_len : b_eq.val.length = n.val := by simp [b_eq]; omega
  have hgeta : ∀ k < n.val, a_eq.val.getD k default = a.val.getD k default := fun k hk => by
    simp only [a_eq, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte]
  have hgetb : ∀ k < n.val, b_eq.val.getD k default = b.val.getD k default := fun k hk => by
    simp only [b_eq, Slice.from_val, List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte]
  have ha_eq : ∀ k < a_eq.val.length, Canon5 (a_eq.val.getD k default) := fun k hk => by
    rw [hgeta k (by omega)]; exact ha k (by omega)
  have hb_eq : ∀ k < b_eq.val.length, Canon5 (b_eq.val.getD k default) := fun k hk => by
    rw [hgetb k (by omega)]; exact hb k (by omega)
  have h0p : (0#u64).val < p := by decide
  obtain ⟨d0, d1, d7, d8, pa, pb, el0, hlenp, hlt2, hpa, hpb, hd0, hd1, hd7, hd8,
      hs0, hs1, hs7, hs8⟩ :=
    dot_product_loop0_correct (n.val + 1) 0#u64 0#u64 0#u64 0#u64 a_eq b_eq
      (by omega) (by omega) ha_eq hb_eq h0p h0p h0p h0p
  have htail : ∃ d01 d11 d71 d81 : U64,
      (if decide (pa.val.length = 0) then ok (d0, d1, d7, d8)
       else do
          let b2 ← core.slice.Slice.is_empty pb
          if b2 then ok (d0, d1, d7, d8)
          else
            let q ← Slice.index_usize pa 0#usize
            let i2 ← Array.index_usize q 0#usize
            let a0 ← lift (UScalar.cast .U64 i2)
            let i3 ← Array.index_usize q 1#usize
            let a1 ← lift (UScalar.cast .U64 i3)
            let i4 ← Array.index_usize q 3#usize
            let a3 ← lift (UScalar.cast .U64 i4)
            let i5 ← Array.index_usize q 4#usize
            let a4 ← lift (UScalar.cast .U64 i5)
            let q1 ← Slice.index_usize pb 0#usize
            let i6 ← Array.index_usize q1 0#usize
            let b0 ← lift (UScalar.cast .U64 i6)
            let i7 ← Array.index_usize q1 1#usize
            let b11 ← lift (UScalar.cast .U64 i7)
            let i8 ← Array.index_usize q1 3#usize
            let b3 ← lift (UScalar.cast .U64 i8)
            let i9 ← Array.index_usize q1 4#usize
            let b4 ← lift (UScalar.cast .U64 i9)
            let i10 ← lift (core.num.U64.wrapping_mul a0 b0)
            let i11 ← lift (core.num.U64.wrapping_add d0 i10)
            let d02 ← i11 % baby_bear.quintic.P_U64
            let i12 ← lift (core.num.U64.wrapping_mul a0 b11)
            let i13 ← lift (core.num.U64.wrapping_add d1 i12)
            let i14 ← lift (core.num.U64.wrapping_mul a1 b0)
            let i15 ← lift (core.num.U64.wrapping_add i13 i14)
            let d12 ← i15 % baby_bear.quintic.P_U64
            let i16 ← lift (core.num.U64.wrapping_mul a3 b4)
            let i17 ← lift (core.num.U64.wrapping_add d7 i16)
            let i18 ← lift (core.num.U64.wrapping_mul a4 b3)
            let i19 ← lift (core.num.U64.wrapping_add i17 i18)
            let d72 ← i19 % baby_bear.quintic.P_U64
            let i20 ← lift (core.num.U64.wrapping_mul a4 b4)
            let i21 ← lift (core.num.U64.wrapping_add d8 i20)
            let d82 ← i21 % baby_bear.quintic.P_U64
            ok (d02, d12, d72, d82)) = .ok (d01, d11, d71, d81) ∧
      d01.val < p ∧ d11.val < p ∧ d71.val < p ∧ d81.val < p ∧
      (d01.val : F) = ∑ k ∈ Finset.range a_eq.val.length,
          cLimb (a_eq.val.getD k default) 0 * cLimb (b_eq.val.getD k default) 0 ∧
      (d11.val : F) = ∑ k ∈ Finset.range a_eq.val.length,
          (cLimb (a_eq.val.getD k default) 0 * cLimb (b_eq.val.getD k default) 1 +
           cLimb (a_eq.val.getD k default) 1 * cLimb (b_eq.val.getD k default) 0) ∧
      (d71.val : F) = ∑ k ∈ Finset.range a_eq.val.length,
          (cLimb (a_eq.val.getD k default) 3 * cLimb (b_eq.val.getD k default) 4 +
           cLimb (a_eq.val.getD k default) 4 * cLimb (b_eq.val.getD k default) 3) ∧
      (d81.val : F) = ∑ k ∈ Finset.range a_eq.val.length,
          cLimb (a_eq.val.getD k default) 4 * cLimb (b_eq.val.getD k default) 4 := by
    by_cases hemp : pa.val.length = 0
    · refine ⟨d0, d1, d7, d8, by simp [hemp], hd0, hd1, hd7, hd8, ?_, ?_, ?_, ?_⟩
      · simpa [hemp] using hs0
      · simpa [hemp] using hs1
      · simpa [hemp] using hs7
      · simpa [hemp] using hs8
    · have hpa1 : pa.val.length = 1 := by omega
      have hpb1 : pb.val.length = 1 := by omega
      have P2 : (p - 1) * (p - 1) < 2 ^ 64 := by decide
      have hqa := hpa 0 (by omega); have hqb := hpb 0 (by omega)
      have f0 := fits_rem (fits_add (fits_lt_p hd0) (fits_mul (fits_cast hqa.1) (fits_cast hqb.1) P2) (by decide))
      have f1 := fits_rem (fits_add (fits_add (fits_lt_p hd1)
        (fits_mul (fits_cast hqa.1) (fits_cast hqb.2.1) P2) (by decide))
        (fits_mul (fits_cast hqa.2.1) (fits_cast hqb.1) P2) (by decide))
      have f7 := fits_rem (fits_add (fits_add (fits_lt_p hd7)
        (fits_mul (fits_cast hqa.2.2.2.1) (fits_cast hqb.2.2.2.2) P2) (by decide))
        (fits_mul (fits_cast hqa.2.2.2.2) (fits_cast hqb.2.2.2.1) P2) (by decide))
      have f8 := fits_rem (fits_add (fits_lt_p hd8) (fits_mul (fits_cast hqa.2.2.2.2) (fits_cast hqb.2.2.2.2) P2) (by decide))
      let d02 := umod (core.num.U64.wrapping_add d0
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        baby_bear.quintic.P_U64
      let d12 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d1
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 0)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 1))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 1)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 0))))
        baby_bear.quintic.P_U64
      let d72 := umod (core.num.U64.wrapping_add (core.num.U64.wrapping_add d7
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 3)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 3))))
        baby_bear.quintic.P_U64
      let d82 := umod (core.num.U64.wrapping_add d8
        (core.num.U64.wrapping_mul (UScalar.cast .U64 (q5Limb (pa.val.getD 0 default) 4)) (UScalar.cast .U64 (q5Limb (pb.val.getD 0 default) 4))))
        baby_bear.quintic.P_U64
      refine ⟨d02, d12, d72, d82, ?_,
        by dsimp only [d02]; have := f0.1; simp only [p, BabyBear.p] at *; omega,
        by dsimp only [d12]; have := f1.1; simp only [p, BabyBear.p] at *; omega,
        by dsimp only [d72]; have := f7.1; simp only [p, BabyBear.p] at *; omega,
        by dsimp only [d82]; have := f8.1; simp only [p, BabyBear.p] at *; omega, ?_, ?_, ?_, ?_⟩
      · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ok_bind (slice_is_empty_eq pb) ?_
        simp only [show pb.val.length ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega),
          q5_idx0, q5_idx1, q5_idx3, q5_idx4, lift, remPQ, Bind.bind, bind_ok]
        rfl
      · dsimp only [d02]; rw [f0.2]; rw [hpa1, Finset.sum_range_one] at hs0; simpa [cLimb] using hs0
      · dsimp only [d12]; rw [f1.2]; rw [hpa1, Finset.sum_range_one] at hs1; simpa [cLimb, add_assoc] using hs1
      · dsimp only [d72]; rw [f7.2]; rw [hpa1, Finset.sum_range_one] at hs7; simpa [cLimb, add_assoc] using hs7
      · dsimp only [d82]; rw [f8.2]; rw [hpa1, Finset.sum_range_one] at hs8; simpa [cLimb] using hs8
  obtain ⟨d01, d11, d71, d81, etail, hd01, hd11, hd71, hd81, vd01, vd11, vd71, vd81⟩ := htail
  obtain ⟨d2, d3, d6, el1, hd2, hd3, hd6, vd2, vd3, vd6⟩ :=
    dot_product_loop1_correct (n.val + 1) 0#u64 0#u64 0#u64 a_eq b_eq
      (by omega) (by omega) ha_eq hb_eq h0p h0p h0p
  obtain ⟨d4, d5, el2, hd4, hd5, vd4, vd5⟩ :=
    dot_product_loop2_correct (n.val + 1) 0#u64 0#u64 a_eq b_eq
      (by omega) (by omega) ha_eq hb_eq h0p h0p
  obtain ⟨r0, er0, cr0, vr0⟩ := fits_red1 (fits_add (fits_lt_p hd01) (fits_shl1 (fits_lt_p hd5) (by decide)) (by decide))
  obtain ⟨r1, er1, cr1, vr1⟩ := fits_red1 (fits_add (fits_lt_p hd11) (fits_shl1 (fits_lt_p hd6) (by decide)) (by decide))
  obtain ⟨r2, er2, cr2, vr2⟩ := fits_red1 (fits_add (fits_lt_p hd2) (fits_shl1 (fits_lt_p hd71) (by decide)) (by decide))
  obtain ⟨r3, er3, cr3, vr3⟩ := fits_red1 (fits_add (fits_lt_p hd3) (fits_shl1 (fits_lt_p hd81) (by decide)) (by decide))
  have hr4_val : (UScalar.cast .U32 d4).val = d4.val := by
    rw [UScalar.cast_val_eq, numBits32]; exact Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at *; omega)
  have cr4 : (UScalar.cast .U32 d4).val < p := by rw [hr4_val]; exact hd4
  refine ⟨five r0 r1 r2 r3 (UScalar.cast .U32 d4), ?_, ⟨cr0, cr1, cr2, cr3, cr4⟩, ?_⟩
  · unfold baby_bear.quintic.Quintic.dot_product
    have hmin_ok : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = .ok n := by
      by_cases h : Slice.len a < Slice.len b <;> simp [n, h]
    refine ok_bind hmin_ok ?_
    refine ok_bind (slice_range_to_ok a n (by omega)) ?_
    refine ok_bind (slice_range_to_ok b n (by omega)) ?_
    refine ok_bind el0 ?_
    refine ok_bind (slice_is_empty_eq pa) ?_
    refine ok_bind etail ?_
    refine ok_bind el1 ?_
    refine ok_bind el2 ?_
    refine ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind er0 ?_))
    refine ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind er1 ?_))
    refine ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind er2 ?_))
    refine ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind er3 ?_))
    exact ok_bind (rfl : lift _ = .ok _) rfl
  · rw [abs_five, vr0, vr1, vr2, vr3, hr4_val, vd01, vd11, vd71, vd81]
    simp only [UScalar.ofNatCore_val_eq, Nat.cast_zero, zero_add] at vd2 vd3 vd4 vd5 vd6
    rw [vd2, vd3, vd4, vd5, vd6]
    have hsum_eval : ∀ (f0 f1 f2 f3 f4 : ℕ → F),
        eval5 (∑ k ∈ Finset.range a_eq.val.length, f0 k)
              (∑ k ∈ Finset.range a_eq.val.length, f1 k)
              (∑ k ∈ Finset.range a_eq.val.length, f2 k)
              (∑ k ∈ Finset.range a_eq.val.length, f3 k)
              (∑ k ∈ Finset.range a_eq.val.length, f4 k) =
        ∑ k ∈ Finset.range a_eq.val.length, eval5 (f0 k) (f1 k) (f2 k) (f3 k) (f4 k) := by
      intro f0 f1 f2 f3 f4
      simp only [eval5, map_sum, Finset.sum_mul, Finset.sum_add_distrib]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hsum_eval, ha_len, ← hn_val]
    apply Finset.sum_congr rfl
    intro k hk; rw [Finset.mem_range] at hk
    rw [hgeta k hk, hgetb k hk, absF5, absF5, ← eval5_mul]
    congr 1 <;> simp only [cLimb] <;> ring

/-! ## `batch_inv` and `batch_inv_into` -/

private theorem BATCH_CHUNK_eq : baby_bear.quintic.BATCH_CHUNK = 64#usize := by
  unfold baby_bear.quintic.BATCH_CHUNK; rfl

theorem cast32_of_le {s : U64} (h : s.val ≤ p - 1) : (UScalar.cast .U32 s).val = s.val := by
  rw [cast32v]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt h (by decide))

private theorem array_idx_k {α : Type} [Inhabited α] {N : Usize} (a : Array α N) (i : Usize) (k : ℕ)
    (hk : i.val = k) (hlt : k < N.val) :
    Array.index_usize a i = .ok (a.val.getD k default) := by
  have hl : k < a.val.length := by rw [a.property]; exact hlt
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (a.val.getD k default)
  rw [hk, List.getElem?_eq_getElem hl, List.getD_eq_getElem _ _ hl]

private theorem or5_eq_zero_iff (q : baby_bear.quintic.Quintic) (hq : Canon5 q) :
    ((((q5Limb q 0 ||| q5Limb q 1) ||| q5Limb q 2) ||| q5Limb q 3) ||| q5Limb q 4) = 0#u32 ↔
      absF5 q = 0 := by
  have eq (u : U32) : u = 0#u32 ↔ u.val = 0 :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_eq_imp _ _ h⟩
  have both (a b : ℕ) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro e
      constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
        have h := congrArg (fun n => Nat.testBit n i) e <;> simp at h ⊢
      · exact h.1
      · exact h.2
    · rintro ⟨rfl, rfl⟩; rfl
  rw [absF5_eq_zero_iff q hq]
  simp only [eq, UScalar.val_or, both, and_assoc]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have to0 : ∀ u : U32, u.val = 0 → u = 0#u32 := fun u h => UScalar.val_eq_imp _ _ h
    rw [← expand_five q, to0 _ h0, to0 _ h1, to0 _ h2, to0 _ h3, to0 _ h4]
    unfold baby_bear.quintic.Quintic.ZERO; rfl
  · intro h; rw [h]; unfold baby_bear.quintic.Quintic.ZERO
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- State of one entry after the forward pass: `v` is the adjoint of an element with value `X`,
`nrm` the norm `X * v`, and `pre` the product `pref` of the norms of the entries before it. -/
def FwdOk (X : F5) (v : baby_bear.quintic.Quintic) (pre nrm : U32) (pref : F) : Prop :=
  Canon5 v ∧ pre.val < p ∧ nrm.val < p ∧ (pre.val : F) = pref ∧
    X * absF5 v = algebraMap F F5 (nrm.val : F) ∧ ((nrm.val : F) = 0 ↔ X = 0)

/-- One forward step: adjoint and norm of `x`, and the running product of norms. -/
theorem fwd_step (x : baby_bear.quintic.Quintic) (hx : Canon5 x) (acc : U64) (hacc : acc.val < p) :
    ∃ adj norm, baby_bear.quintic.adj_norm x = .ok (adj, norm) ∧
      FwdOk (absF5 x) adj (UScalar.cast .U32 acc) norm (acc.val : F) ∧
      (umod (core.num.U64.wrapping_mul acc (UScalar.cast .U64 norm)) baby_bear.quintic.P_U64).val < p ∧
      ((umod (core.num.U64.wrapping_mul acc (UScalar.cast .U64 norm)) baby_bear.quintic.P_U64).val : F) =
        (acc.val : F) * (norm.val : F) := by
  obtain ⟨adj, norm, heval, cadj, cnorm, hprod, hzero⟩ := adj_norm_correct x hx
  have hc : (UScalar.cast .U32 acc).val = acc.val := cast32_of_le (by omega)
  have fa := fits_rem (fits_mul (fits_u64_lt hacc) (fits_cast cnorm) (by decide))
  refine ⟨adj, norm, heval, ⟨cadj, by rw [hc]; exact hacc, cnorm, by rw [hc], hprod, ?_⟩,
    lt_of_le_of_lt fa.1 (by decide), fa.2⟩
  constructor
  · intro h
    exact hzero.mp (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff norm.val p).mp h) cnorm)
  · intro h; rw [hzero.mpr h, Nat.cast_zero]

/-- One backward step: the entry becomes the inverse of `x`, and the running inverse drops the
norm of `x`. -/
theorem back_step {X : F5} {v : baby_bear.quintic.Quintic} {pre nrm : U32} {P : F} {inv : U64}
    (h : FwdOk X v pre nrm P) (hinv : inv.val < p) (vinv : P * (nrm.val : F) * (inv.val : F) = 1) :
    ∃ z, baby_bear.quintic.Quintic.mul_base v
        (UScalar.cast .U32 (umod (core.num.U64.wrapping_mul (UScalar.cast .U64 pre) inv)
          baby_bear.quintic.P_U64)) = .ok z ∧
      Canon5 z ∧ X * absF5 z = 1 ∧
      (umod (core.num.U64.wrapping_mul inv (UScalar.cast .U64 nrm)) baby_bear.quintic.P_U64).val < p ∧
      P * ((umod (core.num.U64.wrapping_mul inv (UScalar.cast .U64 nrm))
        baby_bear.quintic.P_U64).val : F) = 1 := by
  obtain ⟨cv, hpre, hnrm, vpre, hprod, _⟩ := h
  have fs := fits_rem (fits_mul (fits_cast hpre) (fits_u64_lt hinv) (by decide))
  have fi := fits_rem (fits_mul (fits_u64_lt hinv) (fits_cast hnrm) (by decide))
  have hs : (UScalar.cast .U32 (umod (core.num.U64.wrapping_mul (UScalar.cast .U64 pre) inv)
      baby_bear.quintic.P_U64)).val =
      (umod (core.num.U64.wrapping_mul (UScalar.cast .U64 pre) inv) baby_bear.quintic.P_U64).val :=
    cast32_of_le fs.1
  obtain ⟨z, ez, cz, vz⟩ := mul_base_correct v
    (UScalar.cast .U32 (umod (core.num.U64.wrapping_mul (UScalar.cast .U64 pre) inv)
      baby_bear.quintic.P_U64)) cv (by rw [hs]; exact lt_of_le_of_lt fs.1 (by decide))
  refine ⟨z, ez, cz, ?_, lt_of_le_of_lt fi.1 (by decide), ?_⟩
  · rw [vz, ← mul_assoc, hprod, ← map_mul, hs, fs.2, vpre]
    have h1 : (nrm.val : F) * (P * (inv.val : F)) = 1 := by linear_combination vinv
    rw [h1, map_one]
  · rw [fi.2]; linear_combination vinv

/-- Product of the first `k` norms. -/
def nprod (g : ℕ → U32) (k : ℕ) : F := ∏ j ∈ Finset.range k, ((g j).val : F)

theorem nprod_succ (g : ℕ → U32) (k : ℕ) : nprod g (k + 1) = nprod g k * ((g k).val : F) :=
  Finset.prod_range_succ _ k

theorem nprod_congr {g g' : ℕ → U32} {k : ℕ} (h : ∀ j < k, g j = g' j) :
    nprod g k = nprod g' k :=
  Finset.prod_congr rfl (fun j hj => by rw [h j (Finset.mem_range.mp hj)])

theorem nprod_ne_zero {g : ℕ → U32} {k : ℕ} (h : ∀ j < k, ((g j).val : F) ≠ 0) :
    nprod g k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j hj => h j (Finset.mem_range.mp hj))

theorem nprod_eq_zero {g : ℕ → U32} {k j : ℕ} (hj : j < k) (h : ((g j).val : F) = 0) :
    nprod g k = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hj) h

/-- Prefix product and norm held in limbs 0 and 1 of a scratch entry. -/
private abbrev scP (sc : Slice baby_bear.quintic.Quintic) (j : ℕ) : U32 := q5Limb (sc.val.getD j default) 0
private abbrev scN (sc : Slice baby_bear.quintic.Quintic) (j : ℕ) : U32 := q5Limb (sc.val.getD j default) 1

private theorem batch_inv_loop0_step
    (vals : Slice baby_bear.quintic.Quintic) (n : Usize) (nz : Bool) (i : Usize) :
    baby_bear.quintic.Quintic.batch_inv_loop0 vals n nz i =
      (do let r ← baby_bear.quintic.Quintic.batch_inv_loop0.body vals n nz i
          match r with
          | .cont (nz1, i1) => baby_bear.quintic.Quintic.batch_inv_loop0 vals n nz1 i1
          | .done res => ok res) := by
  unfold baby_bear.quintic.Quintic.batch_inv_loop0; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem batch_inv_loop1_step
    (n : Usize) (vals scratch : Slice baby_bear.quintic.Quintic) (acc : U64) (i : Usize) :
    baby_bear.quintic.Quintic.batch_inv_loop1 vals n scratch acc i =
      (do let r ← baby_bear.quintic.Quintic.batch_inv_loop1.body n vals scratch acc i
          match r with
          | .cont (vals1, sc1, acc1, i1) =>
            baby_bear.quintic.Quintic.batch_inv_loop1 vals1 n sc1 acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.quintic.Quintic.batch_inv_loop1; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem batch_inv_loop2_step
    (vals scratch : Slice baby_bear.quintic.Quintic) (inv : U64) (j : Usize) :
    baby_bear.quintic.Quintic.batch_inv_loop2 vals scratch inv j =
      (do let r ← baby_bear.quintic.Quintic.batch_inv_loop2.body scratch vals inv j
          match r with
          | .cont (vals1, inv1, j1) =>
            baby_bear.quintic.Quintic.batch_inv_loop2 vals1 scratch inv1 j1
          | .done res => ok res) := by
  unfold baby_bear.quintic.Quintic.batch_inv_loop2; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

/-- The zero scan returns `true` exactly when no remaining entry is zero. -/
private theorem batch_inv_loop0_correct
    (vals : Slice baby_bear.quintic.Quintic) (n : Usize) (hn : n.val = vals.val.length)
    (hvals : ∀ k < n.val, Canon5 (vals.val.getD k default)) :
    ∀ (m : ℕ) (i : Usize) (nz : Bool), i.val + m = n.val →
      ∃ r, baby_bear.quintic.Quintic.batch_inv_loop0 vals n nz i = .ok r ∧
        (r = true ↔ nz = true ∧
          ∀ k, i.val ≤ k → k < n.val → absF5 (vals.val.getD k default) ≠ 0) := by
  intro m
  induction m with
  | zero =>
    intro i nz him
    rw [batch_inv_loop0_step]
    unfold baby_bear.quintic.Quintic.batch_inv_loop0.body
    have hni : ¬(i < n) := by change ¬(i.val < n.val); omega
    refine ⟨nz, ?_, ⟨fun h => ⟨h, fun k h1 h2 => by omega⟩, fun h => h.1⟩⟩
    simp only [hni, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro i nz him
    rw [batch_inv_loop0_step]
    unfold baby_bear.quintic.Quintic.batch_inv_loop0.body
    have hi : i < n := by change i.val < n.val; omega
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have h := add_usize_val (a := i) (b := 1#usize) (by have := n.hBounds; simp only [UScalar.ofNatCore_val_eq] at *; omega)
      simpa using h
    have hcq := hvals i.val (by omega)
    by_cases hz : ((((q5Limb (vals.val.getD i.val default) 0 ||| q5Limb (vals.val.getD i.val default) 1) |||
        q5Limb (vals.val.getD i.val default) 2) ||| q5Limb (vals.val.getD i.val default) 3) |||
        q5Limb (vals.val.getD i.val default) 4) = 0#u32
    · obtain ⟨r, heq, hr⟩ := ih (core.num.Usize.wrapping_add i 1#usize) false (by omega)
      have hq0 : absF5 (vals.val.getD i.val default) = 0 := (or5_eq_zero_iff _ hcq).mp hz
      refine ⟨r, ?_, ?_⟩
      · simp only [hi, ↓reduceIte, slice_idx_k vals i i.val rfl (by omega),
          q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok]
        rw [if_pos hz]
        simp only [bind_ok]
        exact heq
      · constructor
        · intro h; exact absurd (hr.mp h).1 (by decide)
        · rintro ⟨_, hall⟩; exact absurd hq0 (hall i.val le_rfl (by omega))
    · obtain ⟨r, heq, hr⟩ := ih (core.num.Usize.wrapping_add i 1#usize) nz (by omega)
      have hq0 : absF5 (vals.val.getD i.val default) ≠ 0 := fun h => hz ((or5_eq_zero_iff _ hcq).mpr h)
      refine ⟨r, ?_, ?_⟩
      · simp only [hi, ↓reduceIte, slice_idx_k vals i i.val rfl (by omega),
          q5_idx0, q5_idx1, q5_idx2, q5_idx3, q5_idx4, lift, bind_ok]
        rw [if_neg hz]
        simp only [bind_ok]
        exact heq
      · rw [hr, hi1]
        constructor
        · rintro ⟨h1, hall⟩
          refine ⟨h1, fun k hk1 hk2 => ?_⟩
          by_cases hki : k = i.val
          · rw [hki]; exact hq0
          · exact hall k (by omega) hk2
        · rintro ⟨h1, hall⟩; exact ⟨h1, fun k hk1 hk2 => hall k (by omega) hk2⟩

/-- Forward pass: every entry of `vals` becomes its adjoint, and `scratch` receives the prefix
products and the norms. -/
private theorem batch_inv_loop1_correct
    (vals0 : Slice baby_bear.quintic.Quintic) (n : Usize)
    (hvals0 : ∀ k < n.val, Canon5 (vals0.val.getD k default)) :
    ∀ (m : ℕ) (i : Usize) (vals scratch : Slice baby_bear.quintic.Quintic) (acc : U64),
      i.val + m = n.val → vals.val.length = n.val → scratch.val.length = n.val →
      (∀ k, i.val ≤ k → k < n.val → vals.val.getD k default = vals0.val.getD k default) →
      (∀ k < i.val, FwdOk (absF5 (vals0.val.getD k default)) (vals.val.getD k default)
        (scP scratch k) (scN scratch k) (nprod (scN scratch) k)) →
      acc.val < p → (acc.val : F) = nprod (scN scratch) i.val →
      ∃ vals' sc' acc',
        baby_bear.quintic.Quintic.batch_inv_loop1 vals n scratch acc i = .ok (vals', sc', acc') ∧
        vals'.val.length = n.val ∧ sc'.val.length = n.val ∧
        (∀ k < n.val, FwdOk (absF5 (vals0.val.getD k default)) (vals'.val.getD k default)
          (scP sc' k) (scN sc' k) (nprod (scN sc') k)) ∧
        acc'.val < p ∧ (acc'.val : F) = nprod (scN sc') n.val := by
  intro m
  induction m with
  | zero =>
    intro i vals scratch acc him hvl hsl hrest hdone hacc vacc
    rw [batch_inv_loop1_step]
    unfold baby_bear.quintic.Quintic.batch_inv_loop1.body
    have hni : ¬(i < n) := by change ¬(i.val < n.val); omega
    have hin : i.val = n.val := by omega
    refine ⟨vals, scratch, acc, ?_, hvl, hsl, by rwa [hin] at hdone, hacc, by rwa [hin] at vacc⟩
    simp only [hni, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro i vals scratch acc him hvl hsl hrest hdone hacc vacc
    rw [batch_inv_loop1_step]
    unfold baby_bear.quintic.Quintic.batch_inv_loop1.body
    have hi : i < n := by change i.val < n.val; omega
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have h := add_usize_val (a := i) (b := 1#usize) (by have := n.hBounds; simp only [UScalar.ofNatCore_val_eq] at *; omega)
      simpa using h
    have hcur : vals.val.getD i.val default = vals0.val.getD i.val default := hrest i.val le_rfl (by omega)
    obtain ⟨adj, norm, eadj, hfwd, hacc1, vacc1⟩ :=
      fwd_step (vals.val.getD i.val default) (by rw [hcur]; exact hvals0 i.val (by omega)) acc hacc
    let e : baby_bear.quintic.Quintic :=
      Array.make 5#usize [UScalar.cast .U32 acc, norm, 0#u32, 0#u32, 0#u32]
    let sc1 := scratch.set i e
    let vals1 := vals.set i adj
    have hsc1_len : sc1.val.length = n.val := by simp [sc1, Slice.set, hsl]
    have hv1_len : vals1.val.length = n.val := by simp [vals1, Slice.set, hvl]
    have hv1_ne : ∀ k, k ≠ i.val → vals1.val.getD k default = vals.val.getD k default :=
      fun k hk => slice_set_getD_ne vals i adj k (Ne.symm hk)
    have hv1_i : vals1.val.getD i.val default = adj := slice_set_getD_self vals i adj (by omega)
    have hN_ne : ∀ j, j ≠ i.val → scN sc1 j = scN scratch j := fun j hj =>
      congrArg (fun q => q5Limb q 1) (slice_set_getD_ne scratch i e j (Ne.symm hj))
    have hP_ne : ∀ j, j ≠ i.val → scP sc1 j = scP scratch j := fun j hj =>
      congrArg (fun q => q5Limb q 0) (slice_set_getD_ne scratch i e j (Ne.symm hj))
    have hN_i : scN sc1 i.val = norm :=
      congrArg (fun q => q5Limb q 1) (slice_set_getD_self scratch i e (by omega))
    have hP_i : scP sc1 i.val = UScalar.cast .U32 acc :=
      congrArg (fun q => q5Limb q 0) (slice_set_getD_self scratch i e (by omega))
    have hprod_le : ∀ k ≤ i.val, nprod (scN sc1) k = nprod (scN scratch) k := fun k hk =>
      nprod_congr (fun j hj => hN_ne j (by omega))
    obtain ⟨vals', sc', acc', heq, h1, h2, h3, h4, h5⟩ :=
      ih (core.num.Usize.wrapping_add i 1#usize) vals1 sc1
        (umod (core.num.U64.wrapping_mul acc (UScalar.cast .U64 norm)) baby_bear.quintic.P_U64)
        (by omega) hv1_len hsc1_len
        (fun k hk1 hk2 => by
          rw [hi1] at hk1
          rw [hv1_ne k (by omega)]; exact hrest k (by omega) hk2)
        (fun k hk => by
          rw [hi1] at hk
          by_cases hki : k = i.val
          · rw [hki, hv1_i, hN_i, hP_i, hprod_le i.val le_rfl, ← vacc, ← hcur]
            exact hfwd
          · rw [hv1_ne k hki, hN_ne k hki, hP_ne k hki, hprod_le k (by omega)]
            exact hdone k (by omega))
        hacc1
        (by rw [hi1, nprod_succ, hprod_le i.val le_rfl, hN_i, vacc1, vacc])
    refine ⟨vals', sc', acc', ?_, h1, h2, h3, h4, h5⟩
    simp only [hi, ↓reduceIte, lift, bind_ok]
    rw [slice_idx_k vals i i.val rfl (by omega), bind_ok, eadj, bind_ok]
    simp only [uncurry_pair, fun v => slice_upd_k scratch i v (by omega), slice_upd_k vals i adj (by omega),
      remPQ, bind_ok]
    exact heq

/-- Backward pass: every adjoint is scaled into the inverse of the original entry. -/
private theorem batch_inv_loop2_correct
    (vals0 vals1 scratch : Slice baby_bear.quintic.Quintic) (n : Usize)
    (hsc : scratch.val.length = n.val)
    (hfwd : ∀ k < n.val, FwdOk (absF5 (vals0.val.getD k default)) (vals1.val.getD k default)
      (scP scratch k) (scN scratch k) (nprod (scN scratch) k)) :
    ∀ (m : ℕ) (j : Usize) (vals : Slice baby_bear.quintic.Quintic) (inv : U64),
      j.val = m → j.val ≤ n.val → vals.val.length = n.val →
      (∀ k < j.val, vals.val.getD k default = vals1.val.getD k default) →
      (∀ k, j.val ≤ k → k < n.val →
        Canon5 (vals.val.getD k default) ∧
        absF5 (vals0.val.getD k default) * absF5 (vals.val.getD k default) = 1) →
      inv.val < p → nprod (scN scratch) j.val * (inv.val : F) = 1 →
      ∃ vals',
        baby_bear.quintic.Quintic.batch_inv_loop2 vals scratch inv j = .ok vals' ∧
        vals'.val.length = n.val ∧
        (∀ k < n.val, Canon5 (vals'.val.getD k default) ∧
          absF5 (vals0.val.getD k default) * absF5 (vals'.val.getD k default) = 1) := by
  intro m
  induction m with
  | zero =>
    intro j vals inv hj _ hlen _ hdone _ _
    rw [batch_inv_loop2_step]
    unfold baby_bear.quintic.Quintic.batch_inv_loop2.body
    have hnj : ¬(j > 0#usize) := by change ¬(j.val > 0); omega
    refine ⟨vals, ?_, hlen, fun k hk => hdone k (by omega) hk⟩
    simp only [hnj, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro j vals inv hj hjn hlen hlo hhi hinv vinv
    rw [batch_inv_loop2_step]
    unfold baby_bear.quintic.Quintic.batch_inv_loop2.body
    have hj0 : j > 0#usize := by change j.val > 0; omega
    let j1 := core.num.Usize.wrapping_sub j 1#usize
    have hj1 : j1.val = m := by
      have h := sub_usize_val (a := j) (b := 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simpa [j1, hj] using h
    have hcur_eq : vals.val.getD m default = vals1.val.getD m default := hlo m (by omega)
    have hf := hfwd m (by omega)
    rw [← hcur_eq] at hf
    rw [hj, nprod_succ] at vinv
    obtain ⟨z, ez, cz, vz, hinv1, vinv1⟩ := back_step hf hinv vinv
    let valsN := vals.set j1 z
    have hvN_len : valsN.val.length = n.val := by simp [valsN, Slice.set, hlen]
    have hvN_ne : ∀ k, k ≠ m → valsN.val.getD k default = vals.val.getD k default := fun k hk =>
      slice_set_getD_ne vals j1 z k (by omega)
    have hvN_m : valsN.val.getD m default = z := by
      have h := slice_set_getD_self vals j1 z (by omega)
      rwa [hj1] at h
    obtain ⟨vals', heq, hlen', hdone'⟩ :=
      ih j1 valsN
        (umod (core.num.U64.wrapping_mul inv (UScalar.cast .U64 (scN scratch m))) baby_bear.quintic.P_U64)
        hj1 (by omega) hvN_len
        (fun k hk => by rw [hvN_ne k (by omega)]; exact hlo k (by omega))
        (fun k hk1 hk2 => by
          by_cases hkm : k = m
          · rw [hkm, hvN_m]; exact ⟨cz, vz⟩
          · rw [hvN_ne k hkm]; exact hhi k (by omega) hk2)
        hinv1 (by rw [hj1]; exact vinv1)
    refine ⟨vals', ?_, hlen', hdone'⟩
    simp only [hj0, ↓reduceIte, lift, bind_ok]
    rw [slice_idx_k scratch j1 m hj1 (by omega), bind_ok]
    simp only [q5_idx0, q5_idx1, remPQ, bind_ok]
    rw [slice_idx_k vals j1 m hj1 (by omega), bind_ok, ez, bind_ok,
      slice_upd_k vals j1 z (by omega), bind_ok, bind_ok]
    exact heq

/-- **`Quintic::batch_inv`**: inverts every entry of `vals` in place with one base-field inversion
(adjoints and norms, then Montgomery's trick on the norms). -/
theorem batch_inv_correct (vals scratch : Slice baby_bear.quintic.Quintic)
    (hvals : ∀ k < vals.val.length, Canon5 (vals.val.getD k default)) :
    (vals.val.length = 0 → baby_bear.quintic.Quintic.batch_inv vals scratch = .ok (true, vals, scratch)) ∧
    (vals.val.length > 0 → scratch.val.length < vals.val.length →
      baby_bear.quintic.Quintic.batch_inv vals scratch = .ok (false, vals, scratch)) ∧
    (vals.val.length > 0 → vals.val.length ≤ scratch.val.length →
      ((∃ k < vals.val.length, absF5 (vals.val.getD k default) = 0) →
        ∃ sc', baby_bear.quintic.Quintic.batch_inv vals scratch = .ok (false, vals, sc')) ∧
      ((∀ k < vals.val.length, absF5 (vals.val.getD k default) ≠ 0) →
        ∃ vals' sc', baby_bear.quintic.Quintic.batch_inv vals scratch = .ok (true, vals', sc') ∧
          vals'.val.length = vals.val.length ∧
          (∀ k < vals.val.length, Canon5 (vals'.val.getD k default) ∧
            absF5 (vals.val.getD k default) * absF5 (vals'.val.getD k default) = 1))) := by
  have hlen_zero : Slice.len vals = 0#usize ↔ vals.val.length = 0 := by
    constructor
    · intro h; have := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length] using this
    · intro h; apply UScalar.val_eq_imp; simpa [Slice.len_val, Slice.length] using h
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    unfold baby_bear.quintic.Quintic.batch_inv
    simp [hlen_zero.mpr h0]
  · intro hpos hlt
    unfold baby_bear.quintic.Quintic.batch_inv
    have hne : Slice.len vals ≠ 0#usize := fun h => by have := hlen_zero.mp h; omega
    have hsc_lt : Slice.len scratch < Slice.len vals := by
      change (Slice.len scratch).val < (Slice.len vals).val
      simpa [Slice.len_val, Slice.length] using hlt
    simp [hne, hsc_lt]
  · intro hpos hle
    have hne : Slice.len vals ≠ 0#usize := fun h => by have := hlen_zero.mp h; omega
    have hsc_ge : ¬(Slice.len scratch < Slice.len vals) := by
      change ¬((Slice.len scratch).val < (Slice.len vals).val)
      simpa [Slice.len_val, Slice.length] using hle
    let n := Slice.len vals
    have hn_val : n.val = vals.val.length := by simp [n, Slice.len_val, Slice.length]
    let sc0 : Slice baby_bear.quintic.Quintic := Slice.from (scratch.val.slice 0 n.val) (by scalar_tac)
    have hsc0_len : sc0.val.length = n.val := by
      simp [sc0, List.slice]; omega
    have him : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice baby_bear.quintic.Quintic) scratch { «end» := n } =
        .ok (sc0, fun o => Slice.from (List.setSlice! scratch.val 0 o.val) (by scalar_tac)) := by
      have hle' : n.val ≤ scratch.length := by simpa [Slice.length, hn_val] using hle
      simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
        UScalar.le_equiv, Slice.length] at hle' ⊢
      simp [hle', sc0]
    have hcan : ∀ k < n.val, Canon5 (vals.val.getD k default) := by simpa [hn_val] using hvals
    obtain ⟨r, el0, hr⟩ := batch_inv_loop0_correct vals n hn_val hcan n.val 0#usize true (by simp)
    constructor
    · rintro ⟨k, hk, hzk⟩
      have hrf : r = false := by
        cases r with
        | false => rfl
        | true => exact absurd hzk ((hr.mp rfl).2 k (by simp) (by omega))
      rw [hrf] at el0
      refine ⟨Slice.from (List.setSlice! scratch.val 0 sc0.val) (by scalar_tac), ?_⟩
      unfold baby_bear.quintic.Quintic.batch_inv
      simp only [hne, hsc_ge, ↓reduceIte]
      refine ok_bind him (ok_bind el0 ?_)
      rfl
    · intro hnz
      have hrt : r = true := hr.mpr ⟨rfl, fun k _ hk => hnz k (by omega)⟩
      rw [hrt] at el0
      obtain ⟨vals1, sc1, acc, el1, hv1_len, hsc1_len, hfwd, hacc, vacc⟩ :=
        batch_inv_loop1_correct vals n hcan n.val 0#usize vals sc0 1#u64 (by simp) hn_val.symm hsc0_len
          (fun _ _ _ => rfl) (fun k hk => by simp at hk)
          (by simp only [UScalar.ofNatCore_val_eq]; decide) (by simp [nprod])
      have hacc_ne : (acc.val : F) ≠ 0 := by
        rw [vacc]
        exact nprod_ne_zero (fun j hj h0 => hnz j (by omega) ((hfwd j hj).2.2.2.2.2.mp h0))
      have hc32 : (UScalar.cast .U32 acc).val = acc.val := cast32_of_le (by omega)
      obtain ⟨_, hinv1⟩ := BabyBear.try_inv_correct (UScalar.cast .U32 acc) (by rw [hc32]; exact hacc)
      obtain ⟨iv, eiv, civ, viv⟩ :=
        hinv1 (by rw [hc32]; intro h0; exact hacc_ne (by rw [h0, Nat.cast_zero]))
      obtain ⟨vals', el2, hv'_len, hdone⟩ :=
        batch_inv_loop2_correct vals vals1 sc1 n hsc1_len hfwd n.val n vals1 (UScalar.cast .U64 iv)
          rfl le_rfl hv1_len (fun _ _ => rfl) (fun _ h1 h2 => by omega)
          (by rw [cast64]; exact civ)
          (by rw [cast64, ← vacc, ← hc32, mul_comm]; exact viv)
      refine ⟨vals', Slice.from (List.setSlice! scratch.val 0 sc1.val) (by scalar_tac), ?_,
        by rw [hv'_len, hn_val], by simpa [hn_val] using hdone⟩
      unfold baby_bear.quintic.Quintic.batch_inv
      simp only [hne, hsc_ge, ↓reduceIte]
      refine ok_bind him (ok_bind el0 ?_)
      simp only [↓reduceIte]
      refine ok_bind el1 ?_
      simp only [uncurry_pair, lift, bind_ok, eiv]
      exact ok_bind el2 rfl

private theorem chunk_loop0_step (xs out : Slice baby_bear.quintic.Quintic) (base c : Usize)
    (pre nrm : Array U32 64#usize) (acc : U64) (i : Usize) :
    baby_bear.quintic.batch_inv_chunk_loop0 xs out base c pre nrm acc i =
      (do let r ← baby_bear.quintic.batch_inv_chunk_loop0.body xs base c out pre nrm acc i
          match r with
          | .cont (out1, pre1, nrm1, acc1, i1) =>
            baby_bear.quintic.batch_inv_chunk_loop0 xs out1 base c pre1 nrm1 acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.quintic.batch_inv_chunk_loop0; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem chunk_loop1_step (out : Slice baby_bear.quintic.Quintic) (base : Usize)
    (pre nrm : Array U32 64#usize) (inv : U64) (j : Usize) :
    baby_bear.quintic.batch_inv_chunk_loop1 out base pre nrm inv j =
      (do let r ← baby_bear.quintic.batch_inv_chunk_loop1.body base pre nrm out inv j
          match r with
          | .cont (out1, inv1, j1) =>
            baby_bear.quintic.batch_inv_chunk_loop1 out1 base pre nrm inv1 j1
          | .done res => ok res) := by
  unfold baby_bear.quintic.batch_inv_chunk_loop1; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem batch_inv_into_loop_step (xs out : Slice baby_bear.quintic.Quintic) (n : Usize)
    (pre nrm : Array U32 64#usize) (base : Usize) :
    baby_bear.quintic.Quintic.batch_inv_into_loop xs out n pre nrm base =
      (do let r ← baby_bear.quintic.Quintic.batch_inv_into_loop.body xs n out pre nrm base
          match r with
          | .cont (out1, pre1, nrm1, base1) =>
            baby_bear.quintic.Quintic.batch_inv_into_loop xs out1 n pre1 nrm1 base1
          | .done res => ok res) := by
  unfold baby_bear.quintic.Quintic.batch_inv_into_loop; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

/-- Norm held in slot `j` of the chunk's norm array. -/
private abbrev arN (nrm : Array U32 64#usize) (j : ℕ) : U32 := nrm.val.getD j default

/-- Forward pass over one chunk. -/
private theorem chunk_loop0_correct
    (xs out0 : Slice baby_bear.quintic.Quintic) (base c n : Usize) (hn : n.val = xs.val.length)
    (hxl : base.val + c.val ≤ xs.val.length) (hc64 : c.val ≤ 64)
    (hcan : ∀ t < c.val, Canon5 (xs.val.getD (base.val + t) default)) :
    ∀ (m : ℕ) (i : Usize) (out : Slice baby_bear.quintic.Quintic) (pre nrm : Array U32 64#usize)
      (acc : U64),
      i.val + m = c.val → out.val.length = xs.val.length →
      (∀ k < base.val, out.val.getD k default = out0.val.getD k default) →
      (∀ t < i.val, FwdOk (absF5 (xs.val.getD (base.val + t) default)) (out.val.getD (base.val + t) default)
        (pre.val.getD t default) (nrm.val.getD t default) (nprod (arN nrm) t)) →
      acc.val < p → (acc.val : F) = nprod (arN nrm) i.val →
      ∃ out' pre' nrm' acc',
        baby_bear.quintic.batch_inv_chunk_loop0 xs out base c pre nrm acc i =
          .ok (out', pre', nrm', acc') ∧
        out'.val.length = xs.val.length ∧
        (∀ k < base.val, out'.val.getD k default = out0.val.getD k default) ∧
        (∀ t < c.val, FwdOk (absF5 (xs.val.getD (base.val + t) default)) (out'.val.getD (base.val + t) default)
          (pre'.val.getD t default) (nrm'.val.getD t default) (nprod (arN nrm') t)) ∧
        acc'.val < p ∧ (acc'.val : F) = nprod (arN nrm') c.val := by
  have hnb : n.val < 2 ^ UScalarTy.Usize.numBits := by simpa [UScalar.size_def] using n.hBounds
  intro m
  induction m with
  | zero =>
    intro i out pre nrm acc him hol hlo hdone hacc vacc
    rw [chunk_loop0_step]
    unfold baby_bear.quintic.batch_inv_chunk_loop0.body
    have hni : ¬(i < c) := by change ¬(i.val < c.val); omega
    have hic : i.val = c.val := by omega
    refine ⟨out, pre, nrm, acc, ?_, hol, hlo, by rwa [hic] at hdone, hacc, by rwa [hic] at vacc⟩
    simp only [hni, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro i out pre nrm acc him hol hlo hdone hacc vacc
    rw [chunk_loop0_step]
    unfold baby_bear.quintic.batch_inv_chunk_loop0.body
    have hi : i < c := by change i.val < c.val; omega
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have h := add_usize_val (a := i) (b := 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simpa using h
    let kk := core.num.Usize.wrapping_add base i
    have hkk : kk.val = base.val + i.val := add_usize_val (by omega)
    have h64 : i.val < (64#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    obtain ⟨adj, norm, eadj, hfwd, hacc1, vacc1⟩ :=
      fwd_step (xs.val.getD (base.val + i.val) default) (hcan i.val (by omega)) acc hacc
    let out1 := out.set kk adj
    let pre1 := pre.set i (UScalar.cast .U32 acc)
    let nrm1 := nrm.set i norm
    have ho1_len : out1.val.length = xs.val.length := by simp [out1, Slice.set, hol]
    have ho1_ne : ∀ k, k ≠ base.val + i.val → out1.val.getD k default = out.val.getD k default :=
      fun k hk => slice_set_getD_ne out kk adj k (by omega)
    have ho1_i : out1.val.getD (base.val + i.val) default = adj := by
      have h := slice_set_getD_self out kk adj (by omega)
      rwa [hkk] at h
    have hp1_ne : ∀ t, t ≠ i.val → pre1.val.getD t default = pre.val.getD t default :=
      fun t ht => array_set_getD_ne pre i _ t (Ne.symm ht)
    have hp1_i : pre1.val.getD i.val default = UScalar.cast .U32 acc := array_set_getD_self pre i _ h64
    have hn1_ne : ∀ t, t ≠ i.val → nrm1.val.getD t default = nrm.val.getD t default :=
      fun t ht => array_set_getD_ne nrm i norm t (Ne.symm ht)
    have hn1_i : nrm1.val.getD i.val default = norm := array_set_getD_self nrm i norm h64
    have hprod_le : ∀ k ≤ i.val, nprod (arN nrm1) k = nprod (arN nrm) k := fun k hk =>
      nprod_congr (fun j hj => hn1_ne j (by omega))
    obtain ⟨out', pre', nrm', acc', heq, h1, h2, h3, h4, h5⟩ :=
      ih (core.num.Usize.wrapping_add i 1#usize) out1 pre1 nrm1
        (umod (core.num.U64.wrapping_mul acc (UScalar.cast .U64 norm)) baby_bear.quintic.P_U64)
        (by omega) ho1_len
        (fun k hk => by rw [ho1_ne k (by omega)]; exact hlo k hk)
        (fun t ht => by
          rw [hi1] at ht
          by_cases hti : t = i.val
          · rw [hti, ho1_i, hp1_i, hn1_i, hprod_le i.val le_rfl, ← vacc]
            exact hfwd
          · rw [ho1_ne (base.val + t) (by omega), hp1_ne t hti, hn1_ne t hti, hprod_le t (by omega)]
            exact hdone t (by omega))
        hacc1
        (by
          rw [hi1, nprod_succ, hprod_le i.val le_rfl]
          change _ = nprod (arN nrm) i.val * ((nrm1.val.getD i.val default).val : F)
          rw [hn1_i, vacc1, vacc])
    refine ⟨out', pre', nrm', acc', ?_, h1, h2, h3, h4, h5⟩
    simp only [hi, ↓reduceIte, lift, bind_ok]
    rw [slice_idx_k xs kk (base.val + i.val) hkk (by omega), bind_ok, eadj, bind_ok]
    simp only [uncurry_pair]
    rw [slice_upd_k out kk adj (by omega), bind_ok, array_upd_k pre i _ h64, bind_ok,
      array_upd_k nrm i norm h64, bind_ok]
    simp only [remPQ, bind_ok]
    exact heq

/-- Backward pass over one chunk. -/
private theorem chunk_loop1_correct
    (xs out1 : Slice baby_bear.quintic.Quintic) (base c : Usize) (pre nrm : Array U32 64#usize)
    (n : Usize) (hn : n.val = xs.val.length)
    (hxl : base.val + c.val ≤ xs.val.length) (hc64 : c.val ≤ 64)
    (hfwd : ∀ t < c.val, FwdOk (absF5 (xs.val.getD (base.val + t) default)) (out1.val.getD (base.val + t) default)
      (pre.val.getD t default) (nrm.val.getD t default) (nprod (arN nrm) t)) :
    ∀ (m : ℕ) (j : Usize) (out : Slice baby_bear.quintic.Quintic) (inv : U64),
      j.val = m → j.val ≤ c.val → out.val.length = xs.val.length →
      (∀ k, k < base.val + j.val → out.val.getD k default = out1.val.getD k default) →
      (∀ t, j.val ≤ t → t < c.val →
        Canon5 (out.val.getD (base.val + t) default) ∧
        absF5 (xs.val.getD (base.val + t) default) * absF5 (out.val.getD (base.val + t) default) = 1) →
      inv.val < p → nprod (arN nrm) j.val * (inv.val : F) = 1 →
      ∃ out',
        baby_bear.quintic.batch_inv_chunk_loop1 out base pre nrm inv j = .ok out' ∧
        out'.val.length = xs.val.length ∧
        (∀ k < base.val, out'.val.getD k default = out1.val.getD k default) ∧
        (∀ t < c.val, Canon5 (out'.val.getD (base.val + t) default) ∧
          absF5 (xs.val.getD (base.val + t) default) * absF5 (out'.val.getD (base.val + t) default) = 1) := by
  have hnb : n.val < 2 ^ UScalarTy.Usize.numBits := by simpa [UScalar.size_def] using n.hBounds
  intro m
  induction m with
  | zero =>
    intro j out inv hj _ hol hlo hdone _ _
    rw [chunk_loop1_step]
    unfold baby_bear.quintic.batch_inv_chunk_loop1.body
    have hnj : ¬(j > 0#usize) := by change ¬(j.val > 0); omega
    refine ⟨out, ?_, hol, fun k hk => hlo k (by omega), fun t ht => hdone t (by omega) ht⟩
    simp only [hnj, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro j out inv hj hjc hol hlo hhi hinv vinv
    rw [chunk_loop1_step]
    unfold baby_bear.quintic.batch_inv_chunk_loop1.body
    have hj0 : j > 0#usize := by change j.val > 0; omega
    let j1 := core.num.Usize.wrapping_sub j 1#usize
    have hj1 : j1.val = m := by
      have h := sub_usize_val (a := j) (b := 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simpa [j1, hj] using h
    let kk := core.num.Usize.wrapping_add base j1
    have hkk : kk.val = base.val + m := by
      have h := add_usize_val (a := base) (b := j1) (by omega)
      rwa [hj1] at h
    have h64 : m < (64#usize).val := by simp only [UScalar.ofNatCore_val_eq]; omega
    have hcur_eq : out.val.getD (base.val + m) default = out1.val.getD (base.val + m) default :=
      hlo (base.val + m) (by omega)
    have hf := hfwd m (by omega)
    rw [← hcur_eq] at hf
    rw [hj, nprod_succ] at vinv
    obtain ⟨z, ez, cz, vz, hinv1, vinv1⟩ := back_step hf hinv vinv
    let outN := out.set kk z
    have hoN_len : outN.val.length = xs.val.length := by simp [outN, Slice.set, hol]
    have hoN_ne : ∀ k, k ≠ base.val + m → outN.val.getD k default = out.val.getD k default :=
      fun k hk => slice_set_getD_ne out kk z k (by omega)
    have hoN_m : outN.val.getD (base.val + m) default = z := by
      have h := slice_set_getD_self out kk z (by omega)
      rwa [hkk] at h
    obtain ⟨out', heq, hlen', hlo', hdone'⟩ :=
      ih j1 outN
        (umod (core.num.U64.wrapping_mul inv (UScalar.cast .U64 (nrm.val.getD m default)))
          baby_bear.quintic.P_U64)
        hj1 (by omega) hoN_len
        (fun k hk => by rw [hoN_ne k (by omega)]; exact hlo k (by omega))
        (fun t ht1 ht2 => by
          by_cases htm : t = m
          · rw [htm, hoN_m]; exact ⟨cz, vz⟩
          · rw [hoN_ne (base.val + t) (by omega)]; exact hhi t (by omega) ht2)
        hinv1 (by rw [hj1]; exact vinv1)
    refine ⟨out', ?_, hlen', hlo', hdone'⟩
    simp only [hj0, ↓reduceIte, lift, bind_ok]
    rw [array_idx_k pre j1 m hj1 h64, bind_ok]
    simp only [remPQ, bind_ok]
    rw [array_idx_k nrm j1 m hj1 h64, bind_ok]
    rw [slice_idx_k out kk (base.val + m) hkk (by omega), bind_ok, ez, bind_ok,
      slice_upd_k out kk z (by omega), bind_ok, bind_ok]
    exact heq

/-- One chunk: `false` if an entry of the chunk is zero, otherwise the chunk's entries of `out`
become the inverses and the entries before the chunk are kept. -/
private theorem batch_inv_chunk_correct
    (xs out : Slice baby_bear.quintic.Quintic) (base c : Usize) (pre nrm : Array U32 64#usize)
    (n : Usize) (hn : n.val = xs.val.length) (hol : out.val.length = xs.val.length)
    (hxl : base.val + c.val ≤ xs.val.length) (hc64 : c.val ≤ 64)
    (hcan : ∀ t < c.val, Canon5 (xs.val.getD (base.val + t) default)) :
    ((∃ t < c.val, absF5 (xs.val.getD (base.val + t) default) = 0) →
      ∃ out' pre' nrm',
        baby_bear.quintic.batch_inv_chunk xs out base c pre nrm = .ok (false, out', pre', nrm')) ∧
    ((∀ t < c.val, absF5 (xs.val.getD (base.val + t) default) ≠ 0) →
      ∃ out' pre' nrm',
        baby_bear.quintic.batch_inv_chunk xs out base c pre nrm = .ok (true, out', pre', nrm') ∧
        out'.val.length = xs.val.length ∧
        (∀ k < base.val, out'.val.getD k default = out.val.getD k default) ∧
        (∀ t < c.val, Canon5 (out'.val.getD (base.val + t) default) ∧
          absF5 (xs.val.getD (base.val + t) default) * absF5 (out'.val.getD (base.val + t) default) = 1)) := by
  obtain ⟨out1, pre1, nrm1, acc, el0, hl1, hlo1, hfwd, hacc, vacc⟩ :=
    chunk_loop0_correct xs out base c n hn hxl hc64 hcan c.val 0#usize out pre nrm 1#u64
      (by simp) hol (fun _ _ => rfl) (fun t ht => by simp at ht)
      (by simp only [UScalar.ofNatCore_val_eq]; decide) (by simp [nprod])
  have hc32 : (UScalar.cast .U32 acc).val = acc.val := cast32_of_le (by omega)
  obtain ⟨hinv0, hinv1⟩ := BabyBear.try_inv_correct (UScalar.cast .U32 acc) (by rw [hc32]; exact hacc)
  constructor
  · rintro ⟨t, ht, hzt⟩
    have hF0 : (acc.val : F) = 0 := by
      rw [vacc]; exact nprod_eq_zero ht ((hfwd t ht).2.2.2.2.2.mpr hzt)
    have hv0 : (UScalar.cast .U32 acc).val = 0 := by
      rw [hc32]; exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff acc.val p).mp hF0) hacc
    refine ⟨out1, pre1, nrm1, ?_⟩
    unfold baby_bear.quintic.batch_inv_chunk
    refine ok_bind el0 ?_
    simp only [uncurry_pair, lift, bind_ok, hinv0 hv0]
  · intro hnz
    have hacc_ne : (acc.val : F) ≠ 0 := by
      rw [vacc]
      exact nprod_ne_zero (fun j hj h0 => hnz j hj ((hfwd j hj).2.2.2.2.2.mp h0))
    obtain ⟨iv, eiv, civ, viv⟩ :=
      hinv1 (by rw [hc32]; intro h0; exact hacc_ne (by rw [h0, Nat.cast_zero]))
    obtain ⟨out2, el1, hl2, hlo2, hdone⟩ :=
      chunk_loop1_correct xs out1 base c pre1 nrm1 n hn hxl hc64 hfwd c.val c out1 (UScalar.cast .U64 iv)
        rfl le_rfl hl1 (fun _ _ => rfl) (fun _ h1 h2 => by omega)
        (by rw [cast64]; exact civ)
        (by rw [cast64, ← vacc, ← hc32, mul_comm]; exact viv)
    refine ⟨out2, pre1, nrm1, ?_, hl2, fun k hk => by rw [hlo2 k hk, hlo1 k hk], hdone⟩
    unfold baby_bear.quintic.batch_inv_chunk
    refine ok_bind el0 ?_
    simp only [uncurry_pair, lift, bind_ok, eiv, el1]

/-- The chunk loop of `batch_inv_into`, started at `base` with everything before `base` done. -/
private theorem batch_inv_into_loop_correct
    (xs : Slice baby_bear.quintic.Quintic) (n : Usize) (hn : n.val = xs.val.length)
    (hxs : ∀ k < n.val, Canon5 (xs.val.getD k default)) :
    ∀ (m : ℕ) (base : Usize) (out : Slice baby_bear.quintic.Quintic) (pre nrm : Array U32 64#usize),
      n.val - base.val ≤ m → base.val ≤ n.val → out.val.length = n.val →
      (∀ k < base.val, Canon5 (out.val.getD k default) ∧
        absF5 (xs.val.getD k default) * absF5 (out.val.getD k default) = 1) →
      ((∃ k, base.val ≤ k ∧ k < n.val ∧ absF5 (xs.val.getD k default) = 0) →
        ∃ out', baby_bear.quintic.Quintic.batch_inv_into_loop xs out n pre nrm base = .ok (false, out')) ∧
      ((∀ k, base.val ≤ k → k < n.val → absF5 (xs.val.getD k default) ≠ 0) →
        ∃ out', baby_bear.quintic.Quintic.batch_inv_into_loop xs out n pre nrm base = .ok (true, out') ∧
          out'.val.length = n.val ∧
          (∀ k < n.val, Canon5 (out'.val.getD k default) ∧
            absF5 (xs.val.getD k default) * absF5 (out'.val.getD k default) = 1)) := by
  have hnb : n.val < 2 ^ UScalarTy.Usize.numBits := by simpa [UScalar.size_def] using n.hBounds
  have hstop : ∀ (base : Usize) (out : Slice baby_bear.quintic.Quintic) (pre nrm : Array U32 64#usize),
      ¬(base.val < n.val) →
      baby_bear.quintic.Quintic.batch_inv_into_loop xs out n pre nrm base = .ok (true, out) := by
    intro base out pre nrm hb
    have hnb' : ¬(base < n) := hb
    rw [batch_inv_into_loop_step]
    unfold baby_bear.quintic.Quintic.batch_inv_into_loop.body
    simp only [hnb', ↓reduceIte, bind_ok]
  intro m
  induction m with
  | zero =>
    intro base out pre nrm hm hbn hol hdone
    have hrun := hstop base out pre nrm (by omega)
    constructor
    · rintro ⟨k, hk1, hk2, _⟩; omega
    · intro _; exact ⟨out, hrun, hol, fun k hk => hdone k (by omega)⟩
  | succ m ih =>
    intro base out pre nrm hm hbn hol hdone
    by_cases hb : base.val < n.val
    · have hbl : base < n := hb
      have hrem : (core.num.Usize.wrapping_sub n base).val = n.val - base.val := sub_usize_val (by omega)
      obtain ⟨c, hcdef, hcpos, hc64, hcle⟩ : ∃ c : Usize,
          (if core.num.Usize.wrapping_sub n base < baby_bear.quintic.BATCH_CHUNK
            then (ok (core.num.Usize.wrapping_sub n base) : Result Usize)
            else ok baby_bear.quintic.BATCH_CHUNK) = ok c ∧
          0 < c.val ∧ c.val ≤ 64 ∧ base.val + c.val ≤ n.val := by
        rw [BATCH_CHUNK_eq]
        have h64v : (64#usize).val = 64 := by simp only [UScalar.ofNatCore_val_eq]
        by_cases hlt : core.num.Usize.wrapping_sub n base < 64#usize
        · have hlt' : (core.num.Usize.wrapping_sub n base).val < (64#usize).val := hlt
          exact ⟨_, if_pos hlt, by omega, by omega, by omega⟩
        · have hlt' : ¬((core.num.Usize.wrapping_sub n base).val < (64#usize).val) := hlt
          exact ⟨64#usize, if_neg hlt, by omega, by omega, by omega⟩
      have hcan : ∀ t < c.val, Canon5 (xs.val.getD (base.val + t) default) :=
        fun t ht => hxs _ (by omega)
      obtain ⟨hz, hnzc⟩ :=
        batch_inv_chunk_correct xs out base c pre nrm n hn (by omega) (by omega) hc64 hcan
      have hbc : (core.num.Usize.wrapping_add base c).val = base.val + c.val :=
        add_usize_val (by omega)
      by_cases hzc : ∃ t < c.val, absF5 (xs.val.getD (base.val + t) default) = 0
      · obtain ⟨out', pre', nrm', ech⟩ := hz hzc
        have hrun : baby_bear.quintic.Quintic.batch_inv_into_loop xs out n pre nrm base =
            .ok (false, out') := by
          rw [batch_inv_into_loop_step]
          unfold baby_bear.quintic.Quintic.batch_inv_into_loop.body
          simp only [hbl, ↓reduceIte, lift, bind_ok]
          rw [hcdef, bind_ok, ech]
          simp only [bind_ok, uncurry_pair, ↓reduceIte, Bool.false_eq_true]
        constructor
        · intro _; exact ⟨out', hrun⟩
        · intro hall
          obtain ⟨t, ht, h0⟩ := hzc
          exact absurd h0 (hall _ (by omega) (by omega))
      · have hnz : ∀ t < c.val, absF5 (xs.val.getD (base.val + t) default) ≠ 0 :=
          fun t ht h0 => hzc ⟨t, ht, h0⟩
        obtain ⟨out', pre', nrm', ech, hl', hlo', hdone'⟩ := hnzc hnz
        have hrun : baby_bear.quintic.Quintic.batch_inv_into_loop xs out n pre nrm base =
            baby_bear.quintic.Quintic.batch_inv_into_loop xs out' n pre' nrm'
              (core.num.Usize.wrapping_add base c) := by
          rw [batch_inv_into_loop_step]
          unfold baby_bear.quintic.Quintic.batch_inv_into_loop.body
          simp only [hbl, ↓reduceIte, lift, bind_ok]
          rw [hcdef, bind_ok, ech]
          simp only [bind_ok, uncurry_pair, ↓reduceIte]
        have hdoneN : ∀ k < (core.num.Usize.wrapping_add base c).val,
            Canon5 (out'.val.getD k default) ∧
            absF5 (xs.val.getD k default) * absF5 (out'.val.getD k default) = 1 := by
          intro k hk
          rw [hbc] at hk
          by_cases hkb : k < base.val
          · rw [hlo' k hkb]; exact hdone k hkb
          · have h := hdone' (k - base.val) (by omega)
            rwa [show base.val + (k - base.val) = k by omega] at h
        obtain ⟨ihz, ihnz⟩ := ih (core.num.Usize.wrapping_add base c) out' pre' nrm'
          (by omega) (by omega) (by omega) hdoneN
        rw [hrun]
        constructor
        · rintro ⟨k, hk1, hk2, h0⟩
          have hkc : base.val + c.val ≤ k := by
            by_contra hlt
            have h := hnz (k - base.val) (by omega)
            rw [show base.val + (k - base.val) = k by omega] at h
            exact h h0
          exact ihz ⟨k, by omega, hk2, h0⟩
        · intro hall; exact ihnz (fun k hk1 hk2 => hall k (by omega) hk2)
    · have hrun := hstop base out pre nrm hb
      constructor
      · rintro ⟨k, hk1, hk2, _⟩; omega
      · intro _; exact ⟨out, hrun, hol, fun k hk => hdone k (by omega)⟩

/-- **`Quintic::batch_inv_into`**: writes the inverses of `xs` into `out`, in chunks of 64 entries
with one base-field inversion per chunk. -/
theorem batch_inv_into_correct (xs out : Slice baby_bear.quintic.Quintic)
    (hxs : ∀ k < xs.val.length, Canon5 (xs.val.getD k default)) :
    (out.val.length ≠ xs.val.length →
      baby_bear.quintic.Quintic.batch_inv_into xs out = .ok (false, out)) ∧
    (out.val.length = xs.val.length → xs.val.length = 0 →
      baby_bear.quintic.Quintic.batch_inv_into xs out = .ok (true, out)) ∧
    (out.val.length = xs.val.length → xs.val.length > 0 →
      ((∃ k < xs.val.length, absF5 (xs.val.getD k default) = 0) →
        ∃ out', baby_bear.quintic.Quintic.batch_inv_into xs out = .ok (false, out')) ∧
      ((∀ k < xs.val.length, absF5 (xs.val.getD k default) ≠ 0) →
        ∃ out', baby_bear.quintic.Quintic.batch_inv_into xs out = .ok (true, out') ∧
          out'.val.length = xs.val.length ∧
          (∀ k < xs.val.length, Canon5 (out'.val.getD k default) ∧
            absF5 (xs.val.getD k default) * absF5 (out'.val.getD k default) = 1))) := by
  let n := Slice.len xs
  have hn_val : n.val = xs.val.length := by simp [n, Slice.len_val, Slice.length]
  have hmain := fun (hol : out.val.length = n.val) =>
    batch_inv_into_loop_correct xs n hn_val (by simpa [hn_val] using hxs) n.val 0#usize out
      (Array.repeat 64#usize 0#u32) (Array.repeat 64#usize 0#u32) (by simp) (by simp) hol
      (fun k hk => by simp at hk)
  refine ⟨?_, ?_, ?_⟩
  · intro hne_len
    have hne : (Slice.len out != Slice.len xs) = true := by
      apply bne_iff_ne.mpr
      intro h; apply hne_len; have := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length] using this
    unfold baby_bear.quintic.Quintic.batch_inv_into
    simp [hne]
  · intro heq_len h0
    have heq : ¬((Slice.len out != Slice.len xs) = true) := by
      intro h
      exact bne_iff_ne.mp h (by apply UScalar.val_eq_imp; simpa [Slice.len_val, Slice.length] using heq_len)
    have hstop : baby_bear.quintic.Quintic.batch_inv_into_loop xs out n
        (Array.repeat 64#usize 0#u32) (Array.repeat 64#usize 0#u32) 0#usize = .ok (true, out) := by
      have hnb : ¬((0#usize) < n) := by
        change ¬((0#usize).val < n.val); simp only [UScalar.ofNatCore_val_eq]; omega
      rw [batch_inv_into_loop_step]
      unfold baby_bear.quintic.Quintic.batch_inv_into_loop.body
      simp only [hnb, ↓reduceIte, bind_ok]
    unfold baby_bear.quintic.Quintic.batch_inv_into
    simp only [heq, Bool.false_eq_true, ↓reduceIte]
    exact hstop
  · intro heq_len hpos
    have heq : ¬((Slice.len out != Slice.len xs) = true) := by
      intro h
      exact bne_iff_ne.mp h (by apply UScalar.val_eq_imp; simpa [Slice.len_val, Slice.length] using heq_len)
    obtain ⟨hz, hnz⟩ := hmain (by omega)
    constructor
    · rintro ⟨k, hk, hzk⟩
      obtain ⟨out', e⟩ := hz ⟨k, by simp, by omega, hzk⟩
      refine ⟨out', ?_⟩
      unfold baby_bear.quintic.Quintic.batch_inv_into
      simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact e
    · intro hall
      obtain ⟨out', e, hl, hd⟩ := hnz (fun k _ hk => hall k (by omega))
      refine ⟨out', ?_, by omega, by simpa [hn_val] using hd⟩
      unfold baby_bear.quintic.Quintic.batch_inv_into
      simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact e

/-! ## `eval_poly` -/

private theorem eval_poly_loop_step
    (coeffs : Slice baby_bear.quintic.Quintic) (px : baby_bear.quintic.Prepared)
    (acc : baby_bear.quintic.Quintic) (i : Usize) :
    baby_bear.quintic.Quintic.eval_poly_loop coeffs px acc i =
      (do let r ← baby_bear.quintic.Quintic.eval_poly_loop.body coeffs px acc i
          match r with
          | .cont (acc1, i1) =>
            baby_bear.quintic.Quintic.eval_poly_loop coeffs px acc1 i1
          | .done res => ok res) := by
  unfold baby_bear.quintic.Quintic.eval_poly_loop; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

theorem eval_poly_correct (coeffs : Slice baby_bear.quintic.Quintic) (x : baby_bear.quintic.Quintic)
    (hc : ∀ k < coeffs.val.length, Canon5 (coeffs.val.getD k default)) (hx : Canon5 x) :
    ∃ z, baby_bear.quintic.Quintic.eval_poly coeffs x = .ok z ∧ Canon5 z ∧
      absF5 z = ∑ k ∈ Finset.range coeffs.val.length, absF5 (coeffs.val.getD k default) * absF5 x ^ k := by
  obtain ⟨px, epx, vpx, cpx⟩ := prepared_new_correct x hx
  have hloop : ∀ (m : ℕ) (i : Usize) (acc : baby_bear.quintic.Quintic),
      i.val = m → i.val ≤ coeffs.val.length → Canon5 acc →
      ∃ z, baby_bear.quintic.Quintic.eval_poly_loop coeffs px acc i = .ok z ∧ Canon5 z ∧
        absF5 z = absF5 acc * absF5 x ^ m +
          ∑ k ∈ Finset.range m, absF5 (coeffs.val.getD k default) * absF5 x ^ k := by
    intro m
    induction m with
    | zero =>
      intro i acc hi _ hacc
      rw [eval_poly_loop_step]
      unfold baby_bear.quintic.Quintic.eval_poly_loop.body
      have hni : ¬(i > 0#usize) := by change ¬(i.val > 0); omega
      refine ⟨acc, ?_, hacc, by simp⟩
      simp only [hni, ↓reduceIte, bind_ok]
    | succ m ih =>
      intro i acc hi hilen hacc
      rw [eval_poly_loop_step]
      unfold baby_bear.quintic.Quintic.eval_poly_loop.body
      have hi0 : i > 0#usize := by change i.val > 0; omega
      let i1 := core.num.Usize.wrapping_sub i 1#usize
      have hi1 : i1.val = m := by
        have h := sub_usize_val (a := i) (b := 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
        simpa [i1, hi] using h
      obtain ⟨acc1, eacc1, cacc1, vacc1⟩ :=
        prepared_mul_add_correct px acc (coeffs.val.getD m default) cpx hacc (hc m (by omega))
      obtain ⟨z, ez, cz, vz⟩ := ih i1 acc1 hi1 (by omega) cacc1
      refine ⟨z, ?_, cz, ?_⟩
      · simp only [hi0, ↓reduceIte, lift, bind_ok]
        rw [slice_idx_k coeffs i1 m hi1 (by omega), bind_ok, eacc1, bind_ok, bind_ok]
        exact ez
      · rw [vz, vacc1, vpx, Finset.sum_range_succ, pow_succ]; ring
  obtain ⟨z, ez, cz, vz⟩ :=
    hloop coeffs.val.length (Slice.len coeffs) baby_bear.quintic.Quintic.ZERO
      (by simp [Slice.len_val, Slice.length]) le_rfl zero_correct.1
  refine ⟨z, ?_, cz, ?_⟩
  · unfold baby_bear.quintic.Quintic.eval_poly
    simp only [epx, ez, bind_ok]
  · rw [vz, zero_correct.2, zero_mul, zero_add]

/-! ## `baseP` and byte encoding (`from_le_bytes`, `write_le_bytes`, `to_le_bytes`) -/

def baseP (x : baby_bear.quintic.Quintic) : ℕ :=
  (q5Limb x 0).val + (q5Limb x 1).val * p + (q5Limb x 2).val * p ^ 2 +
    (q5Limb x 3).val * p ^ 3 + (q5Limb x 4).val * p ^ 4

theorem baseP_lt {x : baby_bear.quintic.Quintic} (hx : Canon5 x) : baseP x < p ^ 5 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  unfold baseP
  have h1' : (q5Limb x 1).val ≤ p - 1 := by omega
  have h2' : (q5Limb x 2).val ≤ p - 1 := by omega
  have h3' : (q5Limb x 3).val ≤ p - 1 := by omega
  have h4' : (q5Limb x 4).val ≤ p - 1 := by omega
  have m1 := Nat.mul_le_mul_right p h1'
  have m2 := Nat.mul_le_mul_right (p ^ 2) h2'
  have m3 := Nat.mul_le_mul_right (p ^ 3) h3'
  have m4 := Nat.mul_le_mul_right (p ^ 4) h4'
  have hsum : (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + (p - 1) * p ^ 3 + (p - 1) * p ^ 4 < p ^ 5 := by
    decide
  omega

theorem baseP_zero_eq : baseP baby_bear.quintic.Quintic.ZERO = 0 := by
  unfold baseP baby_bear.quintic.Quintic.ZERO q5Limb; decide

theorem baseP_ne_zero_absF5 {x : baby_bear.quintic.Quintic} (hx : Canon5 x) (h : baseP x ≠ 0) :
    absF5 x ≠ 0 := by
  intro hz
  have h0 : eval5 ((q5Limb x 0).val : F) ((q5Limb x 1).val : F) ((q5Limb x 2).val : F)
      ((q5Limb x 3).val : F) ((q5Limb x 4).val : F) = eval5 0 0 0 0 0 := by
    simpa [absF5, eval5] using hz
  obtain ⟨e0, e1, e2, e3, e4⟩ := eval5_inj h0
  obtain ⟨h0p, h1p, h2p, h3p, h4p⟩ := hx
  have z0 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp e0) h0p
  have z1 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp e1) h1p
  have z2 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp e2) h2p
  have z3 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp e3) h3p
  have z4 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp e4) h4p
  apply h; unfold baseP; rw [z0, z1, z2, z3, z4]; decide

theorem u32_bytes_roundtrip (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x :=
  UScalar.eq_of_val_eq (by rw [u32_from_le_val, u32_to_le_val])

theorem leVal_append (l1 l2 : List U8) : leVal (l1 ++ l2) = leVal l1 + 256 ^ l1.length * leVal l2 := by
  induction l1 with
  | nil => simp [leVal]
  | cons b l ih =>
    simp only [List.cons_append, List.length_cons, leVal, ih, pow_succ]
    ring

theorem slice_list_len {α : Type} (l : List α) (s e : ℕ) (hse : s ≤ e) (he : e ≤ l.length) :
    (l.slice s e).length = e - s := by
  unfold List.slice
  rw [List.length_take, List.length_drop]
  omega

theorem array_index_mut_copy_range {N M : Usize} (out : Array U8 N) (src : Array U8 M)
    (s e : Usize) (hse : s.val ≤ e.val) (he : e.val ≤ N.val) (hlen : e.val - s.val = M.val) :
    ∃ sl back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        out { start := s, «end» := e } = .ok (sl, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 sl (Array.to_slice src) =
        .ok (Array.to_slice src) ∧
      (back (Array.to_slice src)).val = List.setSlice! out.val s.val src.val := by
  have h1 : s ≤ e := hse
  have h2 : e ≤ N := he
  refine ⟨Slice.from (out.val.slice s.val e.val) (by scalar_tac),
    fun o => out.from_slice (Slice.from (List.setSlice! out.val s.val o.val) (by scalar_tac)), ?_, ?_, ?_⟩
  · simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
      Array.to_slice, Slice.length]
    simp only [UScalar.le_equiv] at h1 h2
    simp [h1, h2]
  · have hsl : (Slice.from (out.val.slice s.val e.val) (by scalar_tac)).len = (Array.to_slice src).len := by
      apply UScalar.val_eq_imp
      simp only [Slice.len_val, Slice.length, Slice.from_val, Array.to_slice, src.property,
        slice_list_len out.val s.val e.val hse (by rw [out.property]; exact he), hlen]
    simp [core.slice.Slice.copy_from_slice, hsl]
  · simp [Array.from_slice, Array.to_slice]

theorem array_index_mut_copy_range_to {N M : Usize} (out : Array U8 N) (src : Array U8 M)
    (e : Usize) (he : e.val ≤ N.val) (hlen : e.val = M.val) :
    ∃ sl back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        out { «end» := e } = .ok (sl, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 sl (Array.to_slice src) =
        .ok (Array.to_slice src) ∧
      (back (Array.to_slice src)).val = List.setSlice! out.val 0 src.val := by
  have h2 : e ≤ N := he
  refine ⟨Slice.from (out.val.slice 0 e.val) (by scalar_tac),
    fun o => out.from_slice (Slice.from (List.setSlice! out.val 0 o.val) (by scalar_tac)), ?_, ?_, ?_⟩
  · simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      Array.to_slice, Slice.length]
    simp only [UScalar.le_equiv] at h2
    simp [h2]
  · have hmin : min e.val N.val = M.val := by omega
    simp [core.slice.Slice.copy_from_slice, hmin]
  · simp [Array.from_slice, Array.to_slice]

theorem list_setSlice!_eq {α : Type} (l s : List α) (k : ℕ) (hk : k + s.length ≤ l.length) :
    l.setSlice! k s = l.take k ++ s ++ l.drop (k + s.length) := by
  unfold List.setSlice!
  dsimp only
  have hmin : min s.length (l.length - k) = s.length := Nat.min_eq_left (by omega)
  rw [hmin, List.take_length]

theorem from_le_bytes_correct (b : Slice U8) :
    baby_bear.quintic.Quintic.from_le_bytes b = .ok (
      if b.val.length = 20 then
        let l := fun k => core.num.U32.from_le_bytes (Array.make 4#usize
          [b.val.getD (4 * k) default, b.val.getD (4 * k + 1) default,
           b.val.getD (4 * k + 2) default, b.val.getD (4 * k + 3) default])
        if (l 0).val < p ∧ (l 1).val < p ∧ (l 2).val < p ∧ (l 3).val < p ∧ (l 4).val < p then
          some (Array.make 5#usize [l 0, l 1, l 2, l 3, l 4])
        else none
      else none) := by
  unfold baby_bear.quintic.Quintic.from_le_bytes
  have hne : (Slice.len b != 20#usize) = decide (b.val.length ≠ 20) := by
    simp only [bne]
    have : Slice.len b = 20#usize ↔ b.val.length = 20 := by
      constructor
      · intro h; have := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length] using this
      · intro h; apply UScalar.val_eq_imp; simpa [Slice.len_val, Slice.length] using h
    by_cases hb : b.val.length = 20 <;> simp [this, hb]
  by_cases hlen : b.val.length = 20
  · simp only [hne, hlen, ↓reduceIte,
      slice_idx_k b 0#usize 0 rfl (by omega), slice_idx_k b 1#usize 1 rfl (by omega),
      slice_idx_k b 2#usize 2 rfl (by omega), slice_idx_k b 3#usize 3 rfl (by omega),
      slice_idx_k b 4#usize 4 rfl (by omega), slice_idx_k b 5#usize 5 rfl (by omega),
      slice_idx_k b 6#usize 6 rfl (by omega), slice_idx_k b 7#usize 7 rfl (by omega),
      slice_idx_k b 8#usize 8 rfl (by omega), slice_idx_k b 9#usize 9 rfl (by omega),
      slice_idx_k b 10#usize 10 rfl (by omega), slice_idx_k b 11#usize 11 rfl (by omega),
      slice_idx_k b 12#usize 12 rfl (by omega), slice_idx_k b 13#usize 13 rfl (by omega),
      slice_idx_k b 14#usize 14 rfl (by omega), slice_idx_k b 15#usize 15 rfl (by omega),
      slice_idx_k b 16#usize 16 rfl (by omega), slice_idx_k b 17#usize 17 rfl (by omega),
      slice_idx_k b 18#usize 18 rfl (by omega), slice_idx_k b 19#usize 19 rfl (by omega),
      lift, bind_ok, from_limbs_correct, Canon5, q5Limb, Array.make_val,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rfl
  · simp [hne, hlen]

theorem write_le_bytes_correct (x : baby_bear.quintic.Quintic) (out : Array U8 20#usize) :
    ∃ bs : Array U8 20#usize, baby_bear.quintic.Quintic.write_le_bytes x out = .ok bs ∧
      bs.val = (core.num.U32.to_le_bytes (q5Limb x 0)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 1)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 2)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 3)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 4)).val := by
  let b0 := core.num.U32.to_le_bytes (q5Limb x 0)
  let b1 := core.num.U32.to_le_bytes (q5Limb x 1)
  let b2 := core.num.U32.to_le_bytes (q5Limb x 2)
  let b3 := core.num.U32.to_le_bytes (q5Limb x 3)
  let b4 := core.num.U32.to_le_bytes (q5Limb x 4)
  obtain ⟨sl0, bk0, him0, hc0, hv0⟩ := array_index_mut_copy_range out b0 0#usize 4#usize (by decide) (by decide) (by decide)
  let out1 := bk0 (Array.to_slice b0)
  obtain ⟨sl1, bk1, him1, hc1, hv1⟩ := array_index_mut_copy_range out1 b1 4#usize 8#usize (by decide) (by decide) (by decide)
  let out2 := bk1 (Array.to_slice b1)
  obtain ⟨sl2, bk2, him2, hc2, hv2⟩ := array_index_mut_copy_range out2 b2 8#usize 12#usize (by decide) (by decide) (by decide)
  let out3 := bk2 (Array.to_slice b2)
  obtain ⟨sl3, bk3, him3, hc3, hv3⟩ := array_index_mut_copy_range out3 b3 12#usize 16#usize (by decide) (by decide) (by decide)
  let out4 := bk3 (Array.to_slice b3)
  obtain ⟨sl4, bk4, him4, hc4, hv4⟩ := array_index_mut_copy_range out4 b4 16#usize 20#usize (by decide) (by decide) (by decide)
  refine ⟨bk4 (Array.to_slice b4), ?_, ?_⟩
  · unfold baby_bear.quintic.Quintic.write_le_bytes
    refine ok_bind him0 (ok_bind (q5_idx0 x) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind hc0 ?_))))
    refine ok_bind him1 (ok_bind (q5_idx1 x) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind hc1 ?_))))
    refine ok_bind him2 (ok_bind (q5_idx2 x) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind hc2 ?_))))
    refine ok_bind him3 (ok_bind (q5_idx3 x) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind hc3 ?_))))
    refine ok_bind him4 (ok_bind (q5_idx4 x) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind hc4 rfl))))
  · have hb0 : b0.val.length = 4 := b0.property
    have hb1 : b1.val.length = 4 := b1.property
    have hb2 : b2.val.length = 4 := b2.property
    have hb3 : b3.val.length = 4 := b3.property
    have hb4 : b4.val.length = 4 := b4.property
    have h0 : out1.val = b0.val ++ List.drop 4 out.val := by
      dsimp only [out1]; rw [hv0]; simp only [UScalar.ofNatCore_val_eq]
      rw [list_setSlice!_eq _ _ 0 (by rw [out.property, hb0]; decide)]; simp [hb0]
    have h1 : out2.val = (b0.val ++ b1.val) ++ List.drop 8 out.val := by
      dsimp only [out2]; rw [hv1]; simp only [UScalar.ofNatCore_val_eq]
      rw [list_setSlice!_eq _ _ 4 (by rw [out1.property, hb1]; decide), h0, hb1]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop,
        List.append_assoc]
      simp [hb0]
    have h2 : out3.val = (b0.val ++ b1.val ++ b2.val) ++ List.drop 12 out.val := by
      dsimp only [out3]; rw [hv2]; simp only [UScalar.ofNatCore_val_eq]
      rw [list_setSlice!_eq _ _ 8 (by rw [out2.property, hb2]; decide), h1, hb2]
      have hlen8 : (b0.val ++ b1.val).length = 8 := by simp [hb0, hb1]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop,
        List.append_assoc]
      simp [hlen8]
    have h3 : out4.val = (b0.val ++ b1.val ++ b2.val ++ b3.val) ++ List.drop 16 out.val := by
      dsimp only [out4]; rw [hv3]; simp only [UScalar.ofNatCore_val_eq]
      rw [list_setSlice!_eq _ _ 12 (by rw [out3.property, hb3]; decide), h2, hb3]
      have hlen12 : (b0.val ++ b1.val ++ b2.val).length = 12 := by simp [hb0, hb1, hb2]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop,
        List.append_assoc]
      simp [hlen12]
    rw [hv4]; simp only [UScalar.ofNatCore_val_eq]
    rw [list_setSlice!_eq _ _ 16 (by rw [out4.property, hb4]; decide), h3, hb4]
    have hlen16 : (b0.val ++ b1.val ++ b2.val ++ b3.val).length = 16 := by simp [hb0, hb1, hb2, hb3]
    have hdrop20 : List.drop 20 out.val = [] := List.drop_eq_nil_of_le (by rw [out.property]; decide)
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop]
    have h20 : 16 + (16 + 4 - (b0.val ++ b1.val ++ b2.val ++ b3.val).length) = 20 := by omega
    rw [h20, hdrop20, List.append_nil]

theorem to_le_bytes_correct (x : baby_bear.quintic.Quintic) :
    ∃ bs : Array U8 20#usize, baby_bear.quintic.Quintic.to_le_bytes x = .ok bs ∧
      bs.val = (core.num.U32.to_le_bytes (q5Limb x 0)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 1)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 2)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 3)).val ++
        (core.num.U32.to_le_bytes (q5Limb x 4)).val :=
  write_le_bytes_correct x (Array.repeat 20#usize 0#u8)

theorem bytes_roundtrip (x : baby_bear.quintic.Quintic) (hx : Canon5 x) :
    ∃ bs : Array U8 20#usize, baby_bear.quintic.Quintic.to_le_bytes x = .ok bs ∧
      baby_bear.quintic.Quintic.from_le_bytes (Array.to_slice bs) = .ok (some x) := by
  obtain ⟨bs, ebs, vbs⟩ := to_le_bytes_correct x
  refine ⟨bs, ebs, ?_⟩
  rw [from_le_bytes_correct]
  have hlen : (Array.to_slice bs).val.length = 20 := by simp [Array.to_slice, bs.property]
  simp only [hlen, ↓reduceIte]
  set b0 := core.num.U32.to_le_bytes (q5Limb x 0)
  set b1 := core.num.U32.to_le_bytes (q5Limb x 1)
  set b2 := core.num.U32.to_le_bytes (q5Limb x 2)
  set b3 := core.num.U32.to_le_bytes (q5Limb x 3)
  set b4 := core.num.U32.to_le_bytes (q5Limb x 4)
  have hchunk : ∀ k < 5,
      core.num.U32.from_le_bytes (Array.make 4#usize
        [(Array.to_slice bs).val.getD (4 * k) default, (Array.to_slice bs).val.getD (4 * k + 1) default,
         (Array.to_slice bs).val.getD (4 * k + 2) default, (Array.to_slice bs).val.getD (4 * k + 3) default]) =
        q5Limb x k := by
    intro k hk
    have ha : Array.make 4#usize
        [(Array.to_slice bs).val.getD (4 * k) default, (Array.to_slice bs).val.getD (4 * k + 1) default,
         (Array.to_slice bs).val.getD (4 * k + 2) default, (Array.to_slice bs).val.getD (4 * k + 3) default] =
        core.num.U32.to_le_bytes (q5Limb x k) := by
      apply Aeneas.Std.Array.ext
      have he : (Array.to_slice bs).val = b0.val ++ b1.val ++ b2.val ++ b3.val ++ b4.val := by
        simpa [Array.to_slice] using vbs
      have e4 : ∀ (u : Array U8 4#usize), u.val =
          [u.val.getD 0 default, u.val.getD 1 default, u.val.getD 2 default, u.val.getD 3 default] :=
        fun u => len4 u.val default u.property
      have hb : (Array.to_slice bs).val =
          [b0.val.getD 0 default, b0.val.getD 1 default, b0.val.getD 2 default, b0.val.getD 3 default,
           b1.val.getD 0 default, b1.val.getD 1 default, b1.val.getD 2 default, b1.val.getD 3 default,
           b2.val.getD 0 default, b2.val.getD 1 default, b2.val.getD 2 default, b2.val.getD 3 default,
           b3.val.getD 0 default, b3.val.getD 1 default, b3.val.getD 2 default, b3.val.getD 3 default,
           b4.val.getD 0 default, b4.val.getD 1 default, b4.val.getD 2 default, b4.val.getD 3 default] := by
        rw [he, e4 b0, e4 b1, e4 b2, e4 b3, e4 b4]; rfl
      rw [Array.make_val, hb]
      interval_cases k
      · exact (e4 b0).symm
      · exact (e4 b1).symm
      · exact (e4 b2).symm
      · exact (e4 b3).symm
      · exact (e4 b4).symm
    rw [ha, u32_bytes_roundtrip]
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  rw [hchunk 0 (by decide), hchunk 1 (by decide), hchunk 2 (by decide), hchunk 3 (by decide),
    hchunk 4 (by decide)]
  simp only [h0, h1, h2, h3, h4, and_self, ↓reduceIte]
  exact congrArg (fun a => Result.ok (some a)) (expand_five x)

/-! ## Samplers (`ordinary_sample_f`, `gamma_sample_f`) -/

private def limbsVal (u : Array U32 8#usize) : ℕ :=
  ∑ k ∈ Finset.range 8, (u.val.getD k default).val * (2 ^ 32) ^ k

private theorem limbsVal_lt (u : Array U32 8#usize) : limbsVal u < 2 ^ 256 := by
  unfold limbsVal
  have hlt : ∀ k ∈ Finset.range 8, (u.val.getD k default).val ≤ 2 ^ 32 - 1 := fun k _ => by
    have := (u.val.getD k default).hBounds; rw [numBits32] at this; omega
  have hle : ∑ k ∈ Finset.range 8, (u.val.getD k default).val * (2 ^ 32) ^ k ≤
      ∑ k ∈ Finset.range 8, (2 ^ 32 - 1) * (2 ^ 32) ^ k :=
    Finset.sum_le_sum (fun k hk => Nat.mul_le_mul_right _ (hlt k hk))
  have htop : ∑ k ∈ Finset.range 8, (2 ^ 32 - 1) * (2 ^ 32) ^ k < 2 ^ 256 := by decide
  omega

private theorem leVal_len32 (l : List U8) (hl : l.length = 32) :
    leVal l = ∑ k ∈ Finset.range 8,
      leVal [l.getD (4 * k) default, l.getD (4 * k + 1) default,
             l.getD (4 * k + 2) default, l.getD (4 * k + 3) default] * (2 ^ 32) ^ k := by
  have hexpand : ∀ n (xs : List U8), xs.length = 4 * n →
      leVal xs = ∑ k ∈ Finset.range n,
        leVal [xs.getD (4 * k) default, xs.getD (4 * k + 1) default,
               xs.getD (4 * k + 2) default, xs.getD (4 * k + 3) default] * (2 ^ 32) ^ k := by
    intro n
    induction n with
    | zero => intro xs hlen; cases xs with | nil => simp [leVal] | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs hlen
      rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen; omega
      · simp at hlen; omega
      simp only [List.length_cons] at hlen
      have hrest : leVal rest = ∑ k ∈ Finset.range n,
          leVal [rest.getD (4 * k) default, rest.getD (4 * k + 1) default,
                 rest.getD (4 * k + 2) default, rest.getD (4 * k + 3) default] * (2 ^ 32) ^ k :=
        ih rest (by omega)
      have hcons : leVal (b0 :: b1 :: b2 :: b3 :: rest) =
          leVal [b0, b1, b2, b3] + 2 ^ 32 * leVal rest := by
        simp [leVal]; ring
      rw [hcons, hrest, Finset.sum_range_succ', Finset.mul_sum]
      have htail : ∑ k ∈ Finset.range n,
            leVal [(b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1)) default,
                   (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1) + 1) default,
                   (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1) + 2) default,
                   (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1) + 3) default] * (2 ^ 32) ^ (k + 1) =
          ∑ k ∈ Finset.range n,
            2 ^ 32 * (leVal [rest.getD (4 * k) default, rest.getD (4 * k + 1) default,
                             rest.getD (4 * k + 2) default, rest.getD (4 * k + 3) default] * (2 ^ 32) ^ k) := by
        apply Finset.sum_congr rfl; intro k _
        have hg : ∀ j, (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1) + j) default =
            rest.getD (4 * k + j) default := fun j => by
          rw [show 4 * (k + 1) + j = (4 * k + j) + 4 by omega]; rfl
        rw [show 4 * (k + 1) = 4 * (k + 1) + 0 by omega, hg 0, hg 1, hg 2, hg 3, Nat.add_zero, pow_succ]
        ring
      rw [htail]; simp [add_comm]
  exact hexpand 8 l hl

private theorem block_to_u32_limbs_correct (block : Array U8 32#usize) :
    ∃ u : Array U32 8#usize, baby_bear.quintic.block_to_u32_limbs block = .ok u ∧
      limbsVal u = leVal block.val := by
  let w := fun k => core.num.U32.from_le_bytes (Array.make 4#usize
    [block.val.getD (4 * k) default, block.val.getD (4 * k + 1) default,
     block.val.getD (4 * k + 2) default, block.val.getD (4 * k + 3) default])
  let u : Array U32 8#usize := Array.make 8#usize [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7]
  refine ⟨u, ?_, ?_⟩
  · unfold baby_bear.quintic.block_to_u32_limbs
    simp only [
      idxD block 0#usize (by decide), idxD block 1#usize (by decide),
      idxD block 2#usize (by decide), idxD block 3#usize (by decide),
      idxD block 4#usize (by decide), idxD block 5#usize (by decide),
      idxD block 6#usize (by decide), idxD block 7#usize (by decide),
      idxD block 8#usize (by decide), idxD block 9#usize (by decide),
      idxD block 10#usize (by decide), idxD block 11#usize (by decide),
      idxD block 12#usize (by decide), idxD block 13#usize (by decide),
      idxD block 14#usize (by decide), idxD block 15#usize (by decide),
      idxD block 16#usize (by decide), idxD block 17#usize (by decide),
      idxD block 18#usize (by decide), idxD block 19#usize (by decide),
      idxD block 20#usize (by decide), idxD block 21#usize (by decide),
      idxD block 22#usize (by decide), idxD block 23#usize (by decide),
      idxD block 24#usize (by decide), idxD block 25#usize (by decide),
      idxD block 26#usize (by decide), idxD block 27#usize (by decide),
      idxD block 28#usize (by decide), idxD block 29#usize (by decide),
      idxD block 30#usize (by decide), idxD block 31#usize (by decide),
      UScalar.ofNatCore_val_eq, lift, bind_ok]
    rfl
  · rw [leVal_len32 block.val block.property]
    unfold limbsVal
    apply Finset.sum_congr rfl
    intro k hk; rw [Finset.mem_range] at hk
    have hu : u.val.getD k default = w k := by
      interval_cases k <;> rfl
    rw [hu, u32_from_le_val]; rfl

private theorem div_mod_p_limbs_loop_step
    (u : Array U32 8#usize) (rem : U64) (k : Usize) :
    baby_bear.quintic.div_mod_p_limbs_loop u rem k =
      (do let r ← baby_bear.quintic.div_mod_p_limbs_loop.body u rem k
          match r with
          | .cont (u1, rem1, k1) => baby_bear.quintic.div_mod_p_limbs_loop u1 rem1 k1
          | .done res => ok res) := by
  unfold baby_bear.quintic.div_mod_p_limbs_loop; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem div_mod_p_limbs_loop_correct :
    ∀ (m : ℕ) (k : Usize) (u : Array U32 8#usize) (rem : U64),
      k.val = m → m ≤ 8 → rem.val < p →
      ∃ q rem',
        baby_bear.quintic.div_mod_p_limbs_loop u rem k = .ok (q, rem') ∧
        rem'.val < p ∧
        (∀ j, m ≤ j → j < 8 → q.val.getD j default = u.val.getD j default) ∧
        (∑ j ∈ Finset.range m, (q.val.getD j default).val * (2 ^ 32) ^ j) * p + rem'.val =
          rem.val * (2 ^ 32) ^ m + ∑ j ∈ Finset.range m, (u.val.getD j default).val * (2 ^ 32) ^ j := by
  intro m
  induction m with
  | zero =>
    intro k u rem hk _ hrem
    rw [div_mod_p_limbs_loop_step]
    unfold baby_bear.quintic.div_mod_p_limbs_loop.body
    have hnk : ¬(k > 0#usize) := by change ¬(k.val > 0); omega
    refine ⟨u, rem, ?_, hrem, fun _ _ _ => rfl, by simp⟩
    simp only [hnk, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro k u rem hk hm8 hrem
    rw [div_mod_p_limbs_loop_step]
    unfold baby_bear.quintic.div_mod_p_limbs_loop.body
    have hk0 : k > 0#usize := by change k.val > 0; omega
    let k1 := core.num.Usize.wrapping_sub k 1#usize
    have hk1 : k1.val = m := by
      have h := sub_usize_val (a := k) (b := 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simpa [k1, hk] using h
    have hshl : (Std.U64.wrapping_shl rem 32#u32).val = rem.val * 2 ^ 32 := by
      change (rem.bv <<< (32 % 64)).toNat = rem.val * 2 ^ 32
      rw [BitVec.toNat_shiftLeft, show 32 % 64 = 32 by decide]
      have hlt : rem.val * 2 ^ 32 < 2 ^ 64 := by simp only [p, BabyBear.p] at hrem; omega
      rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt hlt
    let um := u.val.getD m default
    have hum_lt : um.val < 2 ^ 32 := by have := um.hBounds; rw [numBits32] at this; exact this
    let cur := core.num.U64.wrapping_add (Std.U64.wrapping_shl rem 32#u32) (UScalar.cast .U64 um)
    have hcur_val : cur.val = rem.val * 2 ^ 32 + um.val := by
      rw [core.num.U64.wrapping_add_val_eq, hshl, UScalar.cast_val_eq, size64, numBits64]
      rw [Nat.mod_eq_of_lt (by omega : um.val < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at hrem; omega)
    have hdiv_ok : (cur / baby_bear.quintic.P_U64 : Result U64) = Result.ok (udiv cur baby_bear.quintic.P_U64) :=
      divPQ cur
    have hrem_ok : (cur % baby_bear.quintic.P_U64 : Result U64) = Result.ok (umod cur baby_bear.quintic.P_U64) :=
      remPQ cur
    have hq_val : (udiv cur baby_bear.quintic.P_U64).val = cur.val / p := by
      rw [udiv_val, P_U64_val]
    have hq_lt : cur.val / p < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < p)]
      have h1 : rem.val + 1 ≤ p := by omega
      have h2 : (rem.val + 1) * 2 ^ 32 ≤ p * 2 ^ 32 := Nat.mul_le_mul_right _ h1
      omega
    let qm : U32 := UScalar.cast .U32 (udiv cur baby_bear.quintic.P_U64)
    have hqm_val : qm.val = cur.val / p := by
      rw [UScalar.cast_val_eq, hq_val, numBits32]; exact Nat.mod_eq_of_lt hq_lt
    let rem1 := umod cur baby_bear.quintic.P_U64
    have hrem1_val : rem1.val = cur.val % p := by rw [umod_val, P_U64_val]
    have hrem1_lt : rem1.val < p := by rw [hrem1_val]; exact Nat.mod_lt _ (by decide)
    let u1 := u.set k1 qm
    have hupd : Array.update u k1 qm = .ok u1 := array_upd_k u k1 qm (by simp [hk1]; omega)
    obtain ⟨q, rem', heq, hrem'_lt, hhi, hsum⟩ := ih k1 u1 rem1 hk1 (by omega) hrem1_lt
    have hqm_eq : q.val.getD m default = qm := by
      rw [hhi m le_rfl (by omega), ← hk1]
      exact array_set_getD_self u k1 qm (by simp [hk1]; omega)
    have hlo_u : ∀ j < m, u1.val.getD j default = u.val.getD j default := fun j hj =>
      array_set_getD_ne u k1 qm j (by omega)
    refine ⟨q, rem', ?_, hrem'_lt, ?_, ?_⟩
    · have hbody : baby_bear.quintic.div_mod_p_limbs_loop.body u rem k = .ok (.cont (u1, rem1, k1)) := by
        unfold baby_bear.quintic.div_mod_p_limbs_loop.body
        simp only [hk0, ↓reduceIte]
        have hidx : Array.index_usize u k1 = .ok um := by
          have h := idxD u k1 (by simp [hk1]; omega)
          simpa [um, hk1] using h
        refine ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) ?_)
        refine ok_bind hidx (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) ?_))
        exact ok_bind hdiv_ok (ok_bind (rfl : lift _ = .ok _) (ok_bind hupd (ok_bind hrem_ok rfl)))
      exact ok_bind hbody heq
    · intro j hj1 hj2
      rw [hhi j (by omega) hj2]
      exact array_set_getD_ne u k1 qm j (by omega)
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hqm_eq, add_mul, add_assoc]
      have hu1_sum : ∑ j ∈ Finset.range m, (u1.val.getD j default).val * (2 ^ 32) ^ j =
          ∑ j ∈ Finset.range m, (u.val.getD j default).val * (2 ^ 32) ^ j :=
        Finset.sum_congr rfl (fun j hj => by rw [hlo_u j (Finset.mem_range.mp hj)])
      rw [hu1_sum] at hsum
      have hdm : qm.val * p + rem1.val = rem.val * 2 ^ 32 + um.val := by
        rw [hqm_val, hrem1_val, ← hcur_val]; rw [mul_comm]; exact Nat.div_add_mod cur.val p
      have hstep : (qm.val * (2 ^ 32) ^ m) * p + rem1.val * (2 ^ 32) ^ m =
          rem.val * (2 ^ 32) ^ (m + 1) + um.val * (2 ^ 32) ^ m := by
        calc (qm.val * (2 ^ 32) ^ m) * p + rem1.val * (2 ^ 32) ^ m
            = (qm.val * p + rem1.val) * (2 ^ 32) ^ m := by ring
          _ = (rem.val * 2 ^ 32 + um.val) * (2 ^ 32) ^ m := by rw [hdm]
          _ = rem.val * (2 ^ 32) ^ (m + 1) + um.val * (2 ^ 32) ^ m := by rw [pow_succ]; ring
      dsimp only [um] at hstep
      linarith

private theorem div_mod_p_limbs_correct (u : Array U32 8#usize) :
    ∃ (rem : U32) (q : Array U32 8#usize),
      baby_bear.quintic.div_mod_p_limbs u = .ok (rem, q) ∧
      rem.val < p ∧ rem.val = limbsVal u % p ∧ limbsVal q = limbsVal u / p := by
  obtain ⟨q, rem64, el, hrem_lt, _, hsum⟩ :=
    div_mod_p_limbs_loop_correct 8 8#usize u 0#u64 rfl le_rfl (by decide)
  simp only [UScalar.ofNatCore_val_eq, Nat.zero_mul, zero_add] at hsum
  have hcast : (UScalar.cast .U32 rem64).val = rem64.val := by
    rw [UScalar.cast_val_eq, numBits32]
    exact Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at hrem_lt; omega)
  refine ⟨UScalar.cast .U32 rem64, q, ?_, by rw [hcast]; exact hrem_lt, ?_, ?_⟩
  · unfold baby_bear.quintic.div_mod_p_limbs; rw [el, bind_ok]; simp [lift]
  · rw [hcast]; unfold limbsVal
    have hmod := congrArg (· % p) hsum
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt] using hmod
  · unfold limbsVal
    have hdiv := congrArg (· / p) hsum
    rw [mul_comm _ p, Nat.mul_add_div (by decide : 0 < p), Nat.div_eq_of_lt hrem_lt, Nat.add_zero] at hdiv
    exact hdiv

theorem ordinary_sample_f_correct (block : Array U8 32#usize) :
    ∃ z, baby_bear.quintic.ordinary_sample_f block = .ok z ∧ Canon5 z ∧
      baseP z = leVal block.val % p ^ 5 := by
  obtain ⟨u0, eu0, vu0⟩ := block_to_u32_limbs_correct block
  obtain ⟨d0, u1, ed0, hd0, vd0, vu1⟩ := div_mod_p_limbs_correct u0
  obtain ⟨d1, u2, ed1, hd1, vd1, vu2⟩ := div_mod_p_limbs_correct u1
  obtain ⟨d2, u3, ed2, hd2, vd2, vu3⟩ := div_mod_p_limbs_correct u2
  obtain ⟨d3, u4, ed3, hd3, vd3, vu4⟩ := div_mod_p_limbs_correct u3
  obtain ⟨d4, u5, ed4, hd4, vd4, vu5⟩ := div_mod_p_limbs_correct u4
  refine ⟨five d0 d1 d2 d3 d4, ?_, ⟨hd0, hd1, hd2, hd3, hd4⟩, ?_⟩
  · unfold baby_bear.quintic.ordinary_sample_f
    refine ok_bind eu0 (ok_bind ed0 (ok_bind ed1 (ok_bind ed2 (ok_bind ed3 (ok_bind ed4 rfl)))))
  · unfold baseP
    simp only [q5_limb_five0, q5_limb_five1, q5_limb_five2, q5_limb_five3, q5_limb_five4]
    have e0 : limbsVal u0 = d0.val + p * limbsVal u1 := by rw [vd0, vu1, Nat.mod_add_div]
    have e1 : limbsVal u1 = d1.val + p * limbsVal u2 := by rw [vd1, vu2, Nat.mod_add_div]
    have e2 : limbsVal u2 = d2.val + p * limbsVal u3 := by rw [vd2, vu3, Nat.mod_add_div]
    have e3 : limbsVal u3 = d3.val + p * limbsVal u4 := by rw [vd3, vu4, Nat.mod_add_div]
    have e4 : limbsVal u4 = d4.val + p * limbsVal u5 := by rw [vd4, vu5, Nat.mod_add_div]
    have hall : leVal block.val =
        (d0.val + d1.val * p + d2.val * p ^ 2 + d3.val * p ^ 3 + d4.val * p ^ 4) +
        p ^ 5 * limbsVal u5 := by
      rw [← vu0, e0, e1, e2, e3, e4]
      ring
    have hlt : d0.val + d1.val * p + d2.val * p ^ 2 + d3.val * p ^ 3 + d4.val * p ^ 4 < p ^ 5 :=
      baseP_lt (x := five d0 d1 d2 d3 d4) ⟨hd0, hd1, hd2, hd3, hd4⟩
    rw [hall, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem gamma_loop0_step
    (lo hi : Array U64 5#usize) (out : Array U32 5#usize) (c : U64) (i : Usize) :
    baby_bear.quintic.gamma_sample_f_loop0 lo hi out c i =
      (do let r ← baby_bear.quintic.gamma_sample_f_loop0.body lo hi out c i
          match r with
          | .cont (out1, c1, i1) => baby_bear.quintic.gamma_sample_f_loop0 lo hi out1 c1 i1
          | .done res => ok res) := by
  unfold baby_bear.quintic.gamma_sample_f_loop0; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem gamma_loop1_step
    (out : Array U32 5#usize) (c : U64) (i : Usize) :
    baby_bear.quintic.gamma_sample_f_loop1 out c i =
      (do let r ← baby_bear.quintic.gamma_sample_f_loop1.body out c i
          match r with
          | .cont (out1, c1, i1) => baby_bear.quintic.gamma_sample_f_loop1 out1 c1 i1
          | .done res => ok res) := by
  unfold baby_bear.quintic.gamma_sample_f_loop1; rw [loop.eq_1]
  congr 1; funext r; cases r <;> rfl

private theorem gamma_loop0_correct (lo hi : Array U64 5#usize)
    (hlo : ∀ k < 5, (q5Limb lo k).val < p) (hhi : ∀ k < 5, (q5Limb hi k).val < p) :
    ∀ (m : ℕ) (i : Usize) (out : Array U32 5#usize) (c : U64),
      i.val + m = 5 → c.val ≤ 2 →
      (∀ k < i.val, (q5Limb out k).val < p) →
      ∃ out' c',
        baby_bear.quintic.gamma_sample_f_loop0 lo hi out c i = .ok (out', c') ∧
        Canon5 out' ∧ c'.val ≤ 2 ∧
        (∀ k < i.val, q5Limb out' k = q5Limb out k) ∧
        (∑ k ∈ Finset.range m, (q5Limb out' (i.val + k)).val * p ^ k) + c'.val * p ^ m =
          c.val + ∑ k ∈ Finset.range m, ((q5Limb lo (i.val + k)).val + (q5Limb hi (i.val + k)).val) * p ^ k := by
  intro m
  induction m with
  | zero =>
    intro i out c him hc hout
    rw [gamma_loop0_step]
    unfold baby_bear.quintic.gamma_sample_f_loop0.body
    have hni : ¬(i < 5#usize) := by change ¬(i.val < 5); omega
    refine ⟨out, c, ?_, (canon5_forall out).mpr (fun k hk => hout k (by omega)), hc,
      fun _ _ => rfl, by simp⟩
    simp only [hni, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro i out c him hc hout
    rw [gamma_loop0_step]
    unfold baby_bear.quintic.gamma_sample_f_loop0.body
    have hi5 : i < 5#usize := by change i.val < 5; omega
    have hloi := hlo i.val (by omega)
    have hhii := hhi i.val (by omega)
    let s := core.num.U64.wrapping_add
      (core.num.U64.wrapping_add (q5Limb lo i.val) (q5Limb hi i.val)) c
    have hs_val : s.val = (q5Limb lo i.val).val + (q5Limb hi i.val).val + c.val := by
      have h1 : (core.num.U64.wrapping_add (q5Limb lo i.val) (q5Limb hi i.val)).val =
          (q5Limb lo i.val).val + (q5Limb hi i.val).val := by
        rw [core.num.U64.wrapping_add_val_eq, size64]
        exact Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at *; omega)
      rw [core.num.U64.wrapping_add_val_eq, size64, h1]
      exact Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at *; omega)
    have h2p : (core.num.U64.wrapping_mul 2#u64 baby_bear.quintic.P_U64).val = 2 * p := by
      rw [core.num.U64.wrapping_mul_val_eq, size64, UScalar.ofNatCore_val_eq, P_U64_val]
      exact Nat.mod_eq_of_lt (by decide)
    have hstep : ∃ (di : U32) (c1 : U64),
        (if s ≥ core.num.U64.wrapping_mul 2#u64 baby_bear.quintic.P_U64 then
          do
            let i5 ← lift (core.num.U64.wrapping_mul 2#u64 baby_bear.quintic.P_U64)
            let i6 ← lift (core.num.U64.wrapping_sub s i5)
            let i7 ← lift (UScalar.cast .U32 i6)
            let a ← Array.update out i i7
            ok (a, 2#u64)
        else if s ≥ baby_bear.quintic.P_U64 then
          do
            let i5 ← lift (core.num.U64.wrapping_sub s baby_bear.quintic.P_U64)
            let i6 ← lift (UScalar.cast .U32 i5)
            let a ← Array.update out i i6
            ok (a, 1#u64)
        else
          do
            let i5 ← lift (UScalar.cast .U32 s)
            let a ← Array.update out i i5
            ok (a, 0#u64)) = .ok (out.set i di, c1) ∧
        di.val < p ∧ c1.val ≤ 2 ∧ di.val + c1.val * p = s.val := by
      have hupd : ∀ v : U32, Array.update out i v = .ok (out.set i v) := fun v =>
        array_upd_k out i v (by simp; omega)
      by_cases hge2 : s ≥ core.num.U64.wrapping_mul 2#u64 baby_bear.quintic.P_U64
      · have hs2 : 2 * p ≤ s.val := by
          have : (core.num.U64.wrapping_mul 2#u64 baby_bear.quintic.P_U64).val ≤ s.val := hge2
          omega
        let sub2 := core.num.U64.wrapping_sub s (core.num.U64.wrapping_mul 2#u64 baby_bear.quintic.P_U64)
        have hsub2 : sub2.val = s.val - 2 * p := by
          rw [sub_u64_val (by omega), h2p]
        have hdi : (UScalar.cast .U32 sub2).val = s.val - 2 * p := by
          rw [UScalar.cast_val_eq, hsub2, numBits32]
          exact Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at *; omega)
        refine ⟨UScalar.cast .U32 sub2, 2#u64, ?_, by simp only [p, BabyBear.p] at *; omega, by decide, ?_⟩
        · simp only [hge2, ↓reduceIte, lift, Bind.bind, bind_ok, hupd]; rfl
        · rw [hdi, UScalar.ofNatCore_val_eq]; omega
      · by_cases hge1 : s ≥ baby_bear.quintic.P_U64
        · have hs2 : s.val < 2 * p := by
            have : ¬((core.num.U64.wrapping_mul 2#u64 baby_bear.quintic.P_U64).val ≤ s.val) := hge2
            omega
          have hs1 : p ≤ s.val := by
            have : baby_bear.quintic.P_U64.val ≤ s.val := hge1
            rw [P_U64_val] at this; exact this
          let sub1 := core.num.U64.wrapping_sub s baby_bear.quintic.P_U64
          have hsub1 : sub1.val = s.val - p := by
            rw [sub_u64_val (by rw [P_U64_val]; exact hs1), P_U64_val]
          have hdi : (UScalar.cast .U32 sub1).val = s.val - p := by
            rw [UScalar.cast_val_eq, hsub1, numBits32]
            exact Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at *; omega)
          refine ⟨UScalar.cast .U32 sub1, 1#u64, ?_, by omega, by decide, ?_⟩
          · simp only [hge2, hge1, ↓reduceIte, lift, Bind.bind, bind_ok, hupd]; rfl
          · rw [hdi, UScalar.ofNatCore_val_eq]; omega
        · have hs1 : s.val < p := by
            have : ¬(baby_bear.quintic.P_U64.val ≤ s.val) := hge1
            rw [P_U64_val] at this; omega
          have hdi : (UScalar.cast .U32 s).val = s.val := by
            rw [UScalar.cast_val_eq, numBits32]
            exact Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at *; omega)
          refine ⟨UScalar.cast .U32 s, 0#u64, ?_, by omega, by decide, ?_⟩
          · simp only [hge2, hge1, ↓reduceIte, lift, Bind.bind, bind_ok, hupd]
          · rw [hdi, UScalar.ofNatCore_val_eq]; omega
    obtain ⟨di, c1, estep, hdi_lt, hc1_le, hdi_eq⟩ := hstep
    let out1 := out.set i di
    let i1 := core.num.Usize.wrapping_add i 1#usize
    have hi1 : i1.val = i.val + 1 := by
      have h := add_usize_val (a := i) (b := 1#usize)
        (by have := (5#usize).hBounds; simp only [UScalar.ofNatCore_val_eq] at *; omega)
      simpa [i1] using h
    have hout1 : ∀ k < i1.val, (q5Limb out1 k).val < p := by
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        unfold q5Limb; rw [array_set_getD_self out i di (by simp; omega)]; exact hdi_lt
      · unfold q5Limb; rw [array_set_getD_ne out i di k (Ne.symm hki)]; exact hout k (by omega)
    obtain ⟨out', c', el, cout', hc', hkeep, hsum⟩ :=
      ih i1 out1 c1 (by omega) hc1_le hout1
    have houti : q5Limb out' i.val = di := by
      rw [hkeep i.val (by omega)]
      unfold q5Limb; exact array_set_getD_self out i di (by simp; omega)
    refine ⟨out', c', ?_, cout', hc', ?_, ?_⟩
    · have hbody : baby_bear.quintic.gamma_sample_f_loop0.body lo hi out c i = .ok (.cont (out1, c1, i1)) := by
        unfold baby_bear.quintic.gamma_sample_f_loop0.body
        simp only [hi5, ↓reduceIte]
        refine ok_bind (idxD lo i (by omega)) (ok_bind (idxD hi i (by omega)) ?_)
        refine ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) ?_))
        exact ok_bind estep (ok_bind (rfl : lift _ = .ok _) rfl)
      exact ok_bind hbody el
    · intro k hk
      rw [hkeep k (by omega)]
      unfold q5Limb; exact array_set_getD_ne out i di k (by omega)
    · rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.add_zero, pow_zero, mul_one, mul_one, houti]
      have hshift1 : ∑ k ∈ Finset.range m, (q5Limb out' (i.val + (k + 1))).val * p ^ (k + 1) =
          p * ∑ k ∈ Finset.range m, (q5Limb out' (i1.val + k)).val * p ^ k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
        rw [hi1, show i.val + (k + 1) = i.val + 1 + k by omega, pow_succ]; ring
      have hshift2 : ∑ k ∈ Finset.range m,
            ((q5Limb lo (i.val + (k + 1))).val + (q5Limb hi (i.val + (k + 1))).val) * p ^ (k + 1) =
          p * ∑ k ∈ Finset.range m,
            ((q5Limb lo (i1.val + k)).val + (q5Limb hi (i1.val + k)).val) * p ^ k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
        rw [hi1, show i.val + (k + 1) = i.val + 1 + k by omega, pow_succ]; ring
      rw [hshift1, hshift2, pow_succ]
      nlinarith

private theorem gamma_loop1_correct :
    ∀ (m : ℕ) (i : Usize) (out : Array U32 5#usize) (c : U64),
      i.val + m = 5 → Canon5 out → c.val ≤ 1 →
      (∑ k ∈ Finset.range m, (q5Limb out (i.val + k)).val * p ^ k) + c.val < p ^ m →
      ∃ out',
        baby_bear.quintic.gamma_sample_f_loop1 out c i = .ok out' ∧
        Canon5 out' ∧
        (∀ k < i.val, q5Limb out' k = q5Limb out k) ∧
        (∑ k ∈ Finset.range m, (q5Limb out' (i.val + k)).val * p ^ k) =
          (∑ k ∈ Finset.range m, (q5Limb out (i.val + k)).val * p ^ k) + c.val := by
  intro m
  induction m with
  | zero =>
    intro i out c him hout hc hlt
    rw [gamma_loop1_step]
    unfold baby_bear.quintic.gamma_sample_f_loop1.body
    have hni : ¬(i < 5#usize) := by change ¬(i.val < 5); omega
    have hc0 : c.val = 0 := by simp at hlt; omega
    refine ⟨out, ?_, hout, fun _ _ => rfl, by simp [hc0]⟩
    simp only [hni, ↓reduceIte, bind_ok]
  | succ m ih =>
    intro i out c him hout hc hlt
    rw [gamma_loop1_step]
    unfold baby_bear.quintic.gamma_sample_f_loop1.body
    have hi5 : i < 5#usize := by change i.val < 5; omega
    by_cases hc0 : c > 0#u64
    · have hc1 : c.val = 1 := by have : c.val > 0 := hc0; omega
      have houti : (q5Limb out i.val).val < p := (canon5_forall out).mp hout i.val (by omega)
      let s := core.num.U64.wrapping_add (UScalar.cast .U64 (q5Limb out i.val)) c
      have hs_val : s.val = (q5Limb out i.val).val + c.val := by
        rw [core.num.U64.wrapping_add_val_eq, size64, UScalar.cast_val_eq, numBits64]
        rw [Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at *; omega : (q5Limb out i.val).val < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at *; omega)
      have hupd : ∀ v : U32, Array.update out i v = .ok (out.set i v) := fun v =>
        array_upd_k out i v (by simp; omega)
      have hstep : ∃ (di : U32) (c1 : U64),
          (if s ≥ baby_bear.quintic.P_U64 then
            do
              let i3 ← lift (core.num.U64.wrapping_sub s baby_bear.quintic.P_U64)
              let i4 ← lift (UScalar.cast .U32 i3)
              let a ← Array.update out i i4
              ok (a, 1#u64)
          else
            do
              let i3 ← lift (UScalar.cast .U32 s)
              let a ← Array.update out i i3
              ok (a, 0#u64)) = .ok (out.set i di, c1) ∧
          di.val < p ∧ c1.val ≤ 1 ∧ di.val + c1.val * p = s.val := by
        by_cases hge : s ≥ baby_bear.quintic.P_U64
        · have hsp : s.val = p := by
            have : baby_bear.quintic.P_U64.val ≤ s.val := hge
            rw [P_U64_val] at this; omega
          let sub := core.num.U64.wrapping_sub s baby_bear.quintic.P_U64
          have hsub : sub.val = 0 := by rw [sub_u64_val (by rw [P_U64_val]; omega), P_U64_val, hsp]; simp
          have hdi : (UScalar.cast .U32 sub).val = 0 := by rw [UScalar.cast_val_eq, hsub]; simp
          refine ⟨UScalar.cast .U32 sub, 1#u64, ?_, by rw [hdi]; decide, by decide, ?_⟩
          · simp only [hge, ↓reduceIte, lift, Bind.bind, bind_ok, hupd]; rfl
          · rw [hdi, UScalar.ofNatCore_val_eq]; omega
        · have hsp : s.val < p := by
            have : ¬(baby_bear.quintic.P_U64.val ≤ s.val) := hge
            rw [P_U64_val] at this; omega
          have hdi : (UScalar.cast .U32 s).val = s.val := by
            rw [UScalar.cast_val_eq, numBits32]
            exact Nat.mod_eq_of_lt (by simp only [p, BabyBear.p] at *; omega)
          refine ⟨UScalar.cast .U32 s, 0#u64, ?_, by omega, by decide, ?_⟩
          · simp only [hge, ↓reduceIte, lift, Bind.bind, bind_ok, hupd]
          · rw [hdi, UScalar.ofNatCore_val_eq]; omega
      obtain ⟨di, c1, estep, hdi_lt, hc1_le, hdi_eq⟩ := hstep
      let out1 := out.set i di
      let i1 := core.num.Usize.wrapping_add i 1#usize
      have hi1 : i1.val = i.val + 1 := by
        have h := add_usize_val (a := i) (b := 1#usize)
          (by have := (5#usize).hBounds; simp only [UScalar.ofNatCore_val_eq] at *; omega)
        simpa [i1] using h
      have cout1 : Canon5 out1 := (canon5_forall out1).mpr fun k hk => by
        by_cases hki : k = i.val
        · subst hki
          unfold q5Limb; rw [array_set_getD_self out i di (by simp; omega)]; exact hdi_lt
        · unfold q5Limb; rw [array_set_getD_ne out i di k (Ne.symm hki)]; exact (canon5_forall out).mp hout k hk
      have hout1_hi : ∀ k < m, q5Limb out1 (i1.val + k) = q5Limb out (i.val + (k + 1)) := fun k _ => by
        rw [show i1.val + k = i.val + (k + 1) by omega]
        unfold q5Limb; exact array_set_getD_ne out i di (i.val + (k + 1)) (by omega)
      have hsum_split : ∑ k ∈ Finset.range (m + 1), (q5Limb out (i.val + k)).val * p ^ k =
          (q5Limb out i.val).val + p * ∑ k ∈ Finset.range m, (q5Limb out1 (i1.val + k)).val * p ^ k := by
        rw [Finset.sum_range_succ', Nat.add_zero, pow_zero, mul_one, Finset.mul_sum]
        rw [add_comm]; congr 1
        apply Finset.sum_congr rfl; intro k hk
        rw [hout1_hi k (Finset.mem_range.mp hk), pow_succ]; ring
      have hlt_next : (∑ k ∈ Finset.range m, (q5Limb out1 (i1.val + k)).val * p ^ k) + c1.val < p ^ m := by
        have hp_pos : 0 < p := by decide
        have : p * ((∑ k ∈ Finset.range m, (q5Limb out1 (i1.val + k)).val * p ^ k) + c1.val) < p * p ^ m := by
          rw [pow_succ] at hlt; nlinarith
        exact Nat.lt_of_mul_lt_mul_left this
      obtain ⟨out', el, cout', hkeep, hsum⟩ := ih i1 out1 c1 (by omega) cout1 hc1_le hlt_next
      have houti' : q5Limb out' i.val = di := by
        rw [hkeep i.val (by omega)]
        unfold q5Limb; exact array_set_getD_self out i di (by simp; omega)
      refine ⟨out', ?_, cout', ?_, ?_⟩
      · have hbody : baby_bear.quintic.gamma_sample_f_loop1.body out c i = .ok (.cont (out1, c1, i1)) := by
          unfold baby_bear.quintic.gamma_sample_f_loop1.body
          simp only [hi5, hc0, ↓reduceIte]
          refine ok_bind (idxD out i (by omega)) (ok_bind (rfl : lift _ = .ok _) (ok_bind (rfl : lift _ = .ok _) ?_))
          exact ok_bind estep (ok_bind (rfl : lift _ = .ok _) rfl)
        exact ok_bind hbody el
      · intro k hk
        rw [hkeep k (by omega)]
        unfold q5Limb; exact array_set_getD_ne out i di k (by omega)
      · rw [Finset.sum_range_succ', Nat.add_zero, pow_zero, mul_one, houti', hsum_split]
        have hshift : ∑ k ∈ Finset.range m, (q5Limb out' (i.val + (k + 1))).val * p ^ (k + 1) =
            p * ∑ k ∈ Finset.range m, (q5Limb out' (i1.val + k)).val * p ^ k := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
          rw [hi1, show i.val + (k + 1) = i.val + 1 + k by omega, pow_succ]; ring
        rw [hshift, hsum]; nlinarith
    · have hc_zero : c.val = 0 := by change ¬(c.val > 0) at hc0; omega
      refine ⟨out, ?_, hout, fun _ _ => rfl, by simp [hc_zero]⟩
      simp only [hi5, hc0, ↓reduceIte, bind_ok]

theorem gamma_sample_f_correct (block : Array U8 32#usize) :
    ∃ z, baby_bear.quintic.gamma_sample_f block = .ok z ∧ Canon5 z ∧
      baseP z = leVal block.val % (p ^ 5 - 1) + 1 ∧ absF5 z ≠ 0 := by
  obtain ⟨u0, eu0, vu0⟩ := block_to_u32_limbs_correct block
  obtain ⟨d0, u1, ed0, hd0, vd0, vu1⟩ := div_mod_p_limbs_correct u0
  obtain ⟨d1, u2, ed1, hd1, vd1, vu2⟩ := div_mod_p_limbs_correct u1
  obtain ⟨d2, u3, ed2, hd2, vd2, vu3⟩ := div_mod_p_limbs_correct u2
  obtain ⟨d3, u4, ed3, hd3, vd3, vu4⟩ := div_mod_p_limbs_correct u3
  obtain ⟨d4, u5, ed4, hd4, vd4, vu5⟩ := div_mod_p_limbs_correct u4
  obtain ⟨d5, u6, ed5, hd5, vd5, vu6⟩ := div_mod_p_limbs_correct u5
  obtain ⟨d6, u7, ed6, hd6, vd6, vu7⟩ := div_mod_p_limbs_correct u6
  obtain ⟨d7, u8, ed7, hd7, vd7, vu8⟩ := div_mod_p_limbs_correct u7
  have hu0_lt : limbsVal u0 < 2 ^ 256 := limbsVal_lt u0
  have hu8_val : limbsVal u8 = limbsVal u0 / p ^ 8 := by
    rw [vu8, vu7, vu6, vu5, vu4, vu3, vu2, vu1]
    simp only [Nat.div_div_eq_div_mul]; congr 1
  have hu8_lt_p : limbsVal u8 < p := by
    rw [hu8_val, Nat.div_lt_iff_lt_mul (by decide : 0 < p ^ 8)]
    have h256 : 2 ^ 256 < p * p ^ 8 := by decide
    omega
  have hu8_0 : (u8.val.getD 0 default).val = limbsVal u8 := by
    have hsum : limbsVal u8 = (u8.val.getD 0 default).val +
        ∑ k ∈ Finset.range 7, (u8.val.getD (k + 1) default).val * (2 ^ 32) ^ (k + 1) := by
      unfold limbsVal; rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    have hrest0 : ∑ k ∈ Finset.range 7, (u8.val.getD (k + 1) default).val * (2 ^ 32) ^ (k + 1) = 0 := by
      by_contra hne
      have hpos : 0 < ∑ k ∈ Finset.range 7, (u8.val.getD (k + 1) default).val * (2 ^ 32) ^ (k + 1) :=
        Nat.pos_of_ne_zero hne
      have hdvd : 2 ^ 32 ∣ ∑ k ∈ Finset.range 7, (u8.val.getD (k + 1) default).val * (2 ^ 32) ^ (k + 1) := by
        apply Finset.dvd_sum; intro k _; rw [pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      have hge : 2 ^ 32 ≤ ∑ k ∈ Finset.range 7, (u8.val.getD (k + 1) default).val * (2 ^ 32) ^ (k + 1) :=
        Nat.le_of_dvd hpos hdvd
      have hp32 : p < 2 ^ 32 := by decide
      omega
    omega
  let d8 := u8.val.getD 0 default
  have hd8 : d8.val < p := by rw [hu8_0]; exact hu8_lt_p
  have e0 : limbsVal u0 = d0.val + p * limbsVal u1 := by rw [vd0, vu1, Nat.mod_add_div]
  have e1 : limbsVal u1 = d1.val + p * limbsVal u2 := by rw [vd1, vu2, Nat.mod_add_div]
  have e2 : limbsVal u2 = d2.val + p * limbsVal u3 := by rw [vd2, vu3, Nat.mod_add_div]
  have e3 : limbsVal u3 = d3.val + p * limbsVal u4 := by rw [vd3, vu4, Nat.mod_add_div]
  have e4 : limbsVal u4 = d4.val + p * limbsVal u5 := by rw [vd4, vu5, Nat.mod_add_div]
  have e5 : limbsVal u5 = d5.val + p * limbsVal u6 := by rw [vd5, vu6, Nat.mod_add_div]
  have e6 : limbsVal u6 = d6.val + p * limbsVal u7 := by rw [vd6, vu7, Nat.mod_add_div]
  have e7 : limbsVal u7 = d7.val + p * d8.val := by rw [vd7, hu8_0, vu8, Nat.mod_add_div]
  let loVal := d0.val + d1.val * p + d2.val * p ^ 2 + d3.val * p ^ 3 + d4.val * p ^ 4
  let hiVal := d5.val + d6.val * p + d7.val * p ^ 2 + d8.val * p ^ 3
  have hdecomp : leVal block.val = loVal + hiVal * p ^ 5 := by
    rw [← vu0, e0, e1, e2, e3, e4, e5, e6, e7]; dsimp only [loVal, hiVal]; ring
  have hlo_lt : loVal < p ^ 5 := baseP_lt (x := five d0 d1 d2 d3 d4) ⟨hd0, hd1, hd2, hd3, hd4⟩
  have hhi_lt : hiVal < p ^ 4 := by
    have h0 : d5.val ≤ p - 1 := by omega
    have h1 : d6.val ≤ p - 1 := by omega
    have h2 : d7.val ≤ p - 1 := by omega
    have h3 : d8.val ≤ p - 1 := by omega
    have m1 := Nat.mul_le_mul_right p h1
    have m2 := Nat.mul_le_mul_right (p ^ 2) h2
    have m3 := Nat.mul_le_mul_right (p ^ 3) h3
    have htop : (p - 1) + (p - 1) * p + (p - 1) * p ^ 2 + (p - 1) * p ^ 3 < p ^ 4 := by decide
    dsimp only [hiVal]; omega
  let loArr : Array U64 5#usize := five (UScalar.cast .U64 d0) (UScalar.cast .U64 d1)
    (UScalar.cast .U64 d2) (UScalar.cast .U64 d3) (UScalar.cast .U64 d4)
  let hiArr : Array U64 5#usize := five (UScalar.cast .U64 d5) (UScalar.cast .U64 d6)
    (UScalar.cast .U64 d7) (UScalar.cast .U64 d8) 0#u64
  have hcast64 : ∀ u : U32, (UScalar.cast .U64 u).val = u.val := fun u => by
    rw [UScalar.cast_val_eq, numBits64]
    have := u.hBounds; rw [numBits32] at this; exact Nat.mod_eq_of_lt (by omega)
  have hlo_c : ∀ k < 5, (q5Limb loArr k).val < p := by
    intro k hk; interval_cases k <;> simp [loArr, q5_limb_five0, q5_limb_five1, q5_limb_five2,
      q5_limb_five3, q5_limb_five4, hcast64] <;> assumption
  have hhi_c : ∀ k < 5, (q5Limb hiArr k).val < p := by
    intro k hk; interval_cases k <;> simp [hiArr, q5_limb_five0, q5_limb_five1, q5_limb_five2,
      q5_limb_five3, q5_limb_five4, hcast64]
    · exact hd5
    · exact hd6
    · exact hd7
    · exact hd8
  obtain ⟨out1, c, el0, cout1, hc_le, _, hsum0⟩ :=
    gamma_loop0_correct loArr hiArr hlo_c hhi_c 5 0#usize (Array.repeat 5#usize 0#u32) 1#u64
      rfl (by decide) (fun k hk => by simp at hk)
  have hsum_baseP : ∀ o : Array U32 5#usize,
      ∑ k ∈ Finset.range 5, (q5Limb o (0 + k)).val * p ^ k = baseP o := fun o => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [baseP, pow_zero, pow_one]
  have hsum_lohi :
      ∑ k ∈ Finset.range 5, ((q5Limb loArr (0 + k)).val + (q5Limb hiArr (0 + k)).val) * p ^ k =
      loVal + hiVal := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.zero_add, loArr, hiArr, q5_limb_five0, q5_limb_five1, q5_limb_five2,
      q5_limb_five3, q5_limb_five4, hcast64, UScalar.ofNatCore_val_eq, Nat.add_zero, pow_zero,
      pow_one, mul_one]
    dsimp only [loVal, hiVal]; ring
  simp only [UScalar.ofNatCore_val_eq] at hsum0
  rw [hsum_baseP, hsum_lohi] at hsum0
  have hp4_lt : p ^ 4 < p ^ 5 - 1 := by decide
  have hc_lt2 : c.val ≤ 1 := by
    by_contra h2
    have hge2 : c.val ≥ 2 := by omega
    have : 2 * p ^ 5 ≤ c.val * p ^ 5 := Nat.mul_le_mul_right _ hge2
    omega
  have hmod_eq : leVal block.val % (p ^ 5 - 1) = (loVal + hiVal) % (p ^ 5 - 1) := by
    have h1 : leVal block.val = (loVal + hiVal) + hiVal * (p ^ 5 - 1) := by
      have hp5 : 1 ≤ p ^ 5 := by decide
      rw [hdecomp, Nat.mul_sub_left_distrib, mul_one]
      have : hiVal ≤ hiVal * p ^ 5 := Nat.le_mul_of_pos_right _ (by decide)
      omega
    rw [h1, Nat.add_mul_mod_self_right]
  have hgamma_eval : baby_bear.quintic.gamma_sample_f block =
      if c > 0#u64 then
        do let out2' ← baby_bear.quintic.gamma_sample_f_loop1 out1 c 0#usize; ok out2'
      else ok out1 := by
    unfold baby_bear.quintic.gamma_sample_f
    refine ok_bind eu0 ?_
    refine ok_bind ed0 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed1 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed2 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed3 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed4 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed5 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed6 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind ed7 (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind (idxD u8 0#usize (by decide)) (ok_bind (rfl : lift _ = .ok _) ?_)
    refine ok_bind el0 rfl
  by_cases hc_pos : c > 0#u64
  · have hc1 : c.val = 1 := by have : c.val > 0 := hc_pos; omega
    have hbase1_lt : baseP out1 + 1 < p ^ 5 := by
      rw [hc1, one_mul] at hsum0; omega
    obtain ⟨out2, el1, cout2, _, hsum1⟩ :=
      gamma_loop1_correct 5 0#usize out1 c rfl cout1 hc_lt2
        (by simpa only [UScalar.ofNatCore_val_eq, hsum_baseP, hc1] using hbase1_lt)
    simp only [UScalar.ofNatCore_val_eq] at hsum1
    rw [hsum_baseP, hsum_baseP, hc1] at hsum1
    have hbase2_eq : baseP out2 = leVal block.val % (p ^ 5 - 1) + 1 := by
      rw [hmod_eq, hsum1]
      have hdecomp2 : loVal + hiVal = baseP out1 + (p ^ 5 - 1) := by
        rw [hc1, one_mul] at hsum0; simp only [p, BabyBear.p] at hsum0 ⊢; omega
      have hlt_m : baseP out1 < p ^ 5 - 1 := by omega
      rw [hdecomp2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_m]
    refine ⟨out2, ?_, cout2, hbase2_eq, baseP_ne_zero_absF5 cout2 (by rw [hbase2_eq]; exact Nat.succ_ne_zero _)⟩
    rw [hgamma_eval]; simp only [hc_pos, ↓reduceIte, el1, Bind.bind, bind_ok]
  · have hc0 : c.val = 0 := by change ¬(c.val > 0) at hc_pos; omega
    have hbase1_eq : baseP out1 = leVal block.val % (p ^ 5 - 1) + 1 := by
      rw [hc0, zero_mul, Nat.add_zero] at hsum0
      have hlt_m : loVal + hiVal < p ^ 5 - 1 := by
        have := baseP_lt cout1; omega
      rw [hmod_eq, Nat.mod_eq_of_lt hlt_m]; omega
    refine ⟨out1, ?_, cout1, hbase1_eq, baseP_ne_zero_absF5 cout1 (by rw [hbase1_eq]; exact Nat.succ_ne_zero _)⟩
    rw [hgamma_eval]; simp only [hc_pos, ↓reduceIte]

#print axioms bb_quintic_irreducible
#print axioms card_f5
#print axioms fold_u64_correct
#print axioms red1_correct
#print axioms red_u64_correct
#print axioms zero_correct
#print axioms one_correct
#print axioms from_base_correct
#print axioms from_limbs_correct
#print axioms to_limbs_correct
#print axioms from_le_bytes_correct
#print axioms to_le_bytes_correct
#print axioms write_le_bytes_correct
#print axioms bytes_roundtrip
#print axioms add_correct
#print axioms sub_correct
#print axioms neg_correct
#print axioms double_correct
#print axioms mul_base_correct
#print axioms add_base_correct
#print axioms mul_raw_correct
#print axioms mul_lazy_correct
#print axioms mul_double_correct
#print axioms mul_correct
#print axioms mul_add_correct
#print axioms square_correct
#print axioms pow5_correct
#print axioms pow_correct
#print axioms frobenius_correct
#print axioms frobenius2_correct
#print axioms try_inv_correct
#print axioms dot_base_correct
#print axioms dot_product_correct
#print axioms batch_inv_correct
#print axioms batch_inv_into_correct
#print axioms eval_poly_correct
#print axioms prepared_new_correct
#print axioms prepared_value_correct
#print axioms prepared_mul_add_correct
#print axioms prepared_mul_correct
#print axioms pack_base4_correct
#print axioms dense_dot_new_correct
#print axioms dense_dot_push_correct
#print axioms dense_dot_finish_correct
#print axioms scalar_dot_new_correct
#print axioms scalar_dot_push_correct
#print axioms scalar_dot_finish_correct
#print axioms base_dot_correct
#print axioms sum_products3_prepared_correct
#print axioms sum_products2_correct
#print axioms sum_products3_correct
#print axioms sum_products4_correct
#print axioms frob_apply_correct
#print axioms frob1_correct
#print axioms frob2_correct
#print axioms adj_norm_correct
#print axioms inv_f_correct
#print axioms ordinary_sample_f_correct
#print axioms gamma_sample_f_correct

end SolmathFields.Correct.BabyBearQuintic
