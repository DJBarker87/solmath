import Field
import Mathlib.RingTheory.AdjoinRoot

/-! # `Qm31` computes in `M31[u] / (u^4 - 4 u^2 + 5)`

The crate's tower is `M31[i] / (i^2 + 1)`, then `[u] / (u^2 - 2 - i)`. Eliminating `i = u^2 - 2` gives the
single defining polynomial `u^4 - 4 u^2 + 5` over `F = ZMod (2^31 - 1)`. A `Qm31` with limbs
`[x0, x1, x2, x3]` is the element `x0 + x1 i + x2 u + x3 i u` of `Q = F[u] / (u^4 - 4 u^2 + 5)`. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result Polynomial

/-- The defining polynomial of the degree-4 extension. -/
noncomputable def qm31Poly : F[X] := X ^ 4 - C 4 * X ^ 2 + C 5

abbrev Q := AdjoinRoot qm31Poly

/-- `u`, the class of `X`. -/
noncomputable def uQ : Q := AdjoinRoot.root qm31Poly

/-- `i = u^2 - 2`. -/
noncomputable def iQ : Q := uQ ^ 2 - 2

theorem uQ_root : uQ ^ 4 = 4 * uQ ^ 2 - 5 := by
  have h : Polynomial.aeval uQ qm31Poly = 0 := by
    unfold uQ; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [qm31Poly, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
    map_ofNat] at h
  linear_combination h

theorem iQ_sq : iQ ^ 2 = -1 := by
  unfold iQ; linear_combination uQ_root

theorem uQ_sq : uQ ^ 2 = 2 + iQ := by unfold iQ; ring

/-- The element with coordinates `c 0, c 1, c 2, c 3` on `1, i, u, i u`. -/
noncomputable def embed (c : ℕ → F) : Q :=
  algebraMap F Q (c 0) + algebraMap F Q (c 1) * iQ + algebraMap F Q (c 2) * uQ +
    algebraMap F Q (c 3) * iQ * uQ

/-- The value of a `Qm31`. -/
noncomputable def absQ (a : qm31.Qm31) : Q := embed fun k => (limb a k : F)

/-- Every limb is canonical. -/
def Canon (a : qm31.Qm31) : Prop := ∀ k < 4, limb a k < p

theorem embed_congr {c d : ℕ → F} (h : ∀ k < 4, c k = d k) : embed c = embed d := by
  unfold embed; rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

theorem embed_add (c d : ℕ → F) : embed (fun k => c k + d k) = embed c + embed d := by
  simp only [embed, map_add]; ring

theorem embed_sub (c d : ℕ → F) : embed (fun k => c k - d k) = embed c - embed d := by
  simp only [embed, map_sub]; ring

theorem embed_neg (c : ℕ → F) : embed (fun k => - c k) = - embed c := by
  simp only [embed, map_neg]; ring

theorem embed_smul (c : ℕ → F) (s : F) : embed (fun k => c k * s) = embed c * algebraMap F Q s := by
  simp only [embed, map_mul]; ring

/-- The limbs of a four-element array literal. -/
theorem limb_make (w x y z : U32) (k : ℕ) (hk : k < 4) :
    limb (Array.make 4#usize [w, x, y, z]) k = ([w, x, y, z].getD k 0#u32).val := rfl

theorem limb4 (a : qm31.Qm31) (ha : Canon a) :
    ∃ a0 a1 a2 a3 : U32,
      Array.index_usize a 0#usize = .ok a0 ∧ Array.index_usize a 1#usize = .ok a1 ∧
      Array.index_usize a 2#usize = .ok a2 ∧ Array.index_usize a 3#usize = .ok a3 ∧
      a0.val = limb a 0 ∧ a1.val = limb a 1 ∧ a2.val = limb a 2 ∧ a3.val = limb a 3 ∧
      a0.val < p ∧ a1.val < p ∧ a2.val < p ∧ a3.val < p := by
  obtain ⟨a0, e0, v0⟩ := limb_idx a 0#usize (by decide)
  obtain ⟨a1, e1, v1⟩ := limb_idx a 1#usize (by decide)
  obtain ⟨a2, e2, v2⟩ := limb_idx a 2#usize (by decide)
  obtain ⟨a3, e3, v3⟩ := limb_idx a 3#usize (by decide)
  refine ⟨a0, a1, a2, a3, e0, e1, e2, e3, v0, v1, v2, v3, ?_, ?_, ?_, ?_⟩
  · rw [v0]; exact ha 0 (by omega)
  · rw [v1]; exact ha 1 (by omega)
  · rw [v2]; exact ha 2 (by omega)
  · rw [v3]; exact ha 3 (by omega)

/-- A coordinatewise result: canonical limbs `w x y z` whose values are `g 0 .. g 3`. -/
theorem make_spec (w x y z : U32) (g : ℕ → F)
    (cw : w.val < p) (cx : x.val < p) (cy : y.val < p) (cz : z.val < p)
    (vw : (w.val : F) = g 0) (vx : (x.val : F) = g 1) (vy : (y.val : F) = g 2) (vz : (z.val : F) = g 3) :
    Canon (Array.make 4#usize [w, x, y, z]) ∧
      ∀ k < 4, (limb (Array.make 4#usize [w, x, y, z]) k : F) = g k := by
  constructor
  · intro k hk; interval_cases k
    · exact cw
    · exact cx
    · exact cy
    · exact cz
  · intro k hk; interval_cases k
    · exact vw
    · exact vx
    · exact vy
    · exact vz

/-- **`Qm31::add`** adds coordinatewise in `F`, so it is addition in `Q`. -/
theorem qm31_add_correct (a b : qm31.Qm31) (ha : Canon a) (hb : Canon b) :
    ∃ r, qm31.Qm31.add a b = .ok r ∧ Canon r ∧
      (∀ k < 4, (limb r k : F) = limb a k + limb b k) ∧ absQ r = absQ a + absQ b := by
  obtain ⟨a0, a1, a2, a3, ea0, ea1, ea2, ea3, va0, va1, va2, va3, A0, A1, A2, A3⟩ := limb4 a ha
  obtain ⟨b0, b1, b2, b3, eb0, eb1, eb2, eb3, vb0, vb1, vb2, vb3, B0, B1, B2, B3⟩ := limb4 b hb
  obtain ⟨r0, h0, c0, w0⟩ := add_correct a0 b0 A0 B0
  obtain ⟨r1, h1, c1, w1⟩ := add_correct a1 b1 A1 B1
  obtain ⟨r2, h2, c2, w2⟩ := add_correct a2 b2 A2 B2
  obtain ⟨r3, h3, c3, w3⟩ := add_correct a3 b3 A3 B3
  obtain ⟨C, V⟩ := make_spec r0 r1 r2 r3 (fun k => (limb a k : F) + limb b k) c0 c1 c2 c3
    (by rw [w0, va0, vb0]) (by rw [w1, va1, vb1]) (by rw [w2, va2, vb2]) (by rw [w3, va3, vb3])
  refine ⟨_, ?_, C, V, ?_⟩
  · unfold qm31.Qm31.add
    simp only [ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3, h0, h1, h2, h3, bind_ok]
  · unfold absQ; rw [embed_congr V, embed_add]

/-- **`Qm31::sub`** is subtraction in `Q`. -/
theorem qm31_sub_correct (a b : qm31.Qm31) (ha : Canon a) (hb : Canon b) :
    ∃ r, qm31.Qm31.sub a b = .ok r ∧ Canon r ∧
      (∀ k < 4, (limb r k : F) = limb a k - limb b k) ∧ absQ r = absQ a - absQ b := by
  obtain ⟨a0, a1, a2, a3, ea0, ea1, ea2, ea3, va0, va1, va2, va3, A0, A1, A2, A3⟩ := limb4 a ha
  obtain ⟨b0, b1, b2, b3, eb0, eb1, eb2, eb3, vb0, vb1, vb2, vb3, B0, B1, B2, B3⟩ := limb4 b hb
  obtain ⟨r0, h0, c0, w0⟩ := sub_correct a0 b0 A0 B0
  obtain ⟨r1, h1, c1, w1⟩ := sub_correct a1 b1 A1 B1
  obtain ⟨r2, h2, c2, w2⟩ := sub_correct a2 b2 A2 B2
  obtain ⟨r3, h3, c3, w3⟩ := sub_correct a3 b3 A3 B3
  obtain ⟨C, V⟩ := make_spec r0 r1 r2 r3 (fun k => (limb a k : F) - limb b k) c0 c1 c2 c3
    (by rw [w0, va0, vb0]) (by rw [w1, va1, vb1]) (by rw [w2, va2, vb2]) (by rw [w3, va3, vb3])
  refine ⟨_, ?_, C, V, ?_⟩
  · unfold qm31.Qm31.sub
    simp only [ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3, h0, h1, h2, h3, bind_ok]
  · unfold absQ; rw [embed_congr V, embed_sub]

/-- **`Qm31::neg`** is negation in `Q`. -/
theorem qm31_neg_correct (a : qm31.Qm31) (ha : Canon a) :
    ∃ r, qm31.Qm31.neg a = .ok r ∧ Canon r ∧
      (∀ k < 4, (limb r k : F) = - limb a k) ∧ absQ r = - absQ a := by
  obtain ⟨a0, a1, a2, a3, ea0, ea1, ea2, ea3, va0, va1, va2, va3, A0, A1, A2, A3⟩ := limb4 a ha
  obtain ⟨r0, h0, c0, w0⟩ := neg_correct a0 A0
  obtain ⟨r1, h1, c1, w1⟩ := neg_correct a1 A1
  obtain ⟨r2, h2, c2, w2⟩ := neg_correct a2 A2
  obtain ⟨r3, h3, c3, w3⟩ := neg_correct a3 A3
  obtain ⟨C, V⟩ := make_spec r0 r1 r2 r3 (fun k => - (limb a k : F)) c0 c1 c2 c3
    (by rw [w0, va0]) (by rw [w1, va1]) (by rw [w2, va2]) (by rw [w3, va3])
  refine ⟨_, ?_, C, V, ?_⟩
  · unfold qm31.Qm31.neg
    simp only [ea0, ea1, ea2, ea3, h0, h1, h2, h3, bind_ok]
  · unfold absQ; rw [embed_congr V, embed_neg]

#print axioms qm31_neg_correct

/-- **`Qm31::mul_m31`** multiplies by an element of the base field. -/
theorem qm31_mul_m31_correct (a : qm31.Qm31) (s : m31.M31) (ha : Canon a) (hs : s.val < p) :
    ∃ r, qm31.Qm31.mul_m31 a s = .ok r ∧ Canon r ∧
      (∀ k < 4, (limb r k : F) = limb a k * s.val) ∧ absQ r = absQ a * algebraMap F Q (s.val : F) := by
  obtain ⟨a0, a1, a2, a3, ea0, ea1, ea2, ea3, va0, va1, va2, va3, A0, A1, A2, A3⟩ := limb4 a ha
  obtain ⟨r0, h0, c0, w0⟩ := mul_correct a0 s A0 hs
  obtain ⟨r1, h1, c1, w1⟩ := mul_correct a1 s A1 hs
  obtain ⟨r2, h2, c2, w2⟩ := mul_correct a2 s A2 hs
  obtain ⟨r3, h3, c3, w3⟩ := mul_correct a3 s A3 hs
  obtain ⟨C, V⟩ := make_spec r0 r1 r2 r3 (fun k => (limb a k : F) * s.val) c0 c1 c2 c3
    (by rw [w0, va0]) (by rw [w1, va1]) (by rw [w2, va2]) (by rw [w3, va3])
  refine ⟨_, ?_, C, V, ?_⟩
  · unfold qm31.Qm31.mul_m31
    simp only [ea0, ea1, ea2, ea3, h0, h1, h2, h3, bind_ok]
  · unfold absQ; rw [embed_congr V, embed_smul]

/-- **`Qm31::mul`** is multiplication in `Q`. -/
theorem qm31_mul_field (a b : qm31.Qm31) (ha : Canon a) (hb : Canon b) :
    ∃ r, qm31.Qm31.mul a b = .ok r ∧ Canon r ∧ absQ r = absQ a * absQ b := by
  obtain ⟨r, hr, cr, e0, e1, e2, e3⟩ := qm31_mul_correct a b ha hb
  refine ⟨r, hr, cr, ?_⟩
  unfold absQ embed
  beta_reduce at e0 e1 e2 e3 ⊢
  rw [e0, e1, e2, e3]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  generalize algebraMap F Q (limb a 0 : F) = x0
  generalize algebraMap F Q (limb a 1 : F) = x1
  generalize algebraMap F Q (limb a 2 : F) = x2
  generalize algebraMap F Q (limb a 3 : F) = x3
  generalize algebraMap F Q (limb b 0 : F) = y0
  generalize algebraMap F Q (limb b 1 : F) = y1
  generalize algebraMap F Q (limb b 2 : F) = y2
  generalize algebraMap F Q (limb b 3 : F) = y3
  linear_combination (-(x1 * y1 + (x1 * y3 + x3 * y1) * uQ + x3 * y3 * (2 + iQ) + (x2 * y3 + x3 * y2))) * iQ_sq +
    (-((x2 + x3 * iQ) * (y2 + y3 * iQ))) * uQ_sq

/-- **`Qm31::square`** is squaring in `Q`. -/
theorem qm31_square_correct (a : qm31.Qm31) (ha : Canon a) :
    ∃ r, qm31.Qm31.square a = .ok r ∧ Canon r ∧ absQ r = absQ a * absQ a := by
  obtain ⟨u0, u1, u2, u3, eu0, eu1, eu2, eu3, vu0, vu1, vu2, vu3, A0, A1, A2, A3⟩ := limb4 a ha
  have hp : p = 2147483647 := rfl
  have hp2 : p * p = 4611686014132420609 := rfl
  have h4p2 : 4 * p * p = 18446744056529682436 := rfl
  unfold qm31.Qm31.square
  simp only [eu0, eu1, eu2, eu3, p64_ok, lift, bind_ok]
  set a0 : U64 := UScalar.cast .U64 u0
  set a1 : U64 := UScalar.cast .U64 u1
  set a2 : U64 := UScalar.cast .U64 u2
  set a3 : U64 := UScalar.cast .U64 u3
  have ha0 : a0.val = limb a 0 := by rw [cast64, vu0]
  have ha1 : a1.val = limb a 1 := by rw [cast64, vu1]
  have ha2 : a2.val = limb a 2 := by rw [cast64, vu2]
  have ha3 : a3.val = limb a 3 := by rw [cast64, vu3]
  have Ba0 : a0.val < p := by rw [ha0, ← vu0]; exact A0
  have Ba1 : a1.val < p := by rw [ha1, ← vu1]; exact A1
  have Ba2 : a2.val < p := by rw [ha2, ← vu2]; exact A2
  have Ba3 : a3.val < p := by rw [ha3, ← vu3]; exact A3
  have hna1 : (core.num.U64.wrapping_sub pU a1).val = p - a1.val := by
    rw [sub64 (by rw [p64_val]; omega), p64_val]
  generalize core.num.U64.wrapping_sub pU a1 = na1 at hna1 ⊢
  have hi5 : (core.num.U64.wrapping_add a2 a3).val = a2.val + a3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add a2 a3 = i5 at hi5 ⊢
  have hi6 : (core.num.U64.wrapping_add a2 pU).val = a2.val + p := by
    rw [add64 (by rw [p64_val]; omega), p64_val]
  generalize core.num.U64.wrapping_add a2 pU = i6 at hi6 ⊢
  have hi7 : (core.num.U64.wrapping_sub i6 a3).val = a2.val + p - a3.val := by
    rw [sub64 (by omega), hi6]
  generalize core.num.U64.wrapping_sub i6 a3 = i7 at hi7 ⊢
  have hi8 : (core.num.U64.wrapping_mul i5 i7).val = i5.val * i7.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (show i5.val ≤ 2 * p by omega) (show i7.val ≤ 2 * p by omega)) (by decide))
  have Bi8 : (core.num.U64.wrapping_mul i5 i7).val ≤ 4 * p * p := by
    rw [hi8]; calc i5.val * i7.val ≤ (2 * p) * (2 * p) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * p * p := by ring
  generalize core.num.U64.wrapping_mul i5 i7 = i8 at hi8 Bi8 ⊢
  obtain ⟨re, hre, vre⟩ := modp i8
  have Bre : re.val < p := by rw [vre]; exact Nat.mod_lt _ (by decide)
  have hi9 : (core.num.U64.wrapping_mul a2 a3).val = a2.val * a3.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (by omega : a2.val ≤ p) (by omega : a3.val ≤ p)) (by decide))
  have Bi9 : (core.num.U64.wrapping_mul a2 a3).val ≤ p * p := by
    rw [hi9]; exact Nat.mul_le_mul (by omega) (by omega)
  generalize core.num.U64.wrapping_mul a2 a3 = i9 at hi9 Bi9 ⊢
  have hi10 : (U64.wrapping_shl i9 1#u32).val = 2 * i9.val := dbl64 (by omega)
  generalize U64.wrapping_shl i9 1#u32 = i10 at hi10 ⊢
  obtain ⟨im, him, vim⟩ := modp i10
  have Bim : im.val < p := by rw [vim]; exact Nat.mod_lt _ (by decide)
  simp only [hre, him, bind_ok]
  have hi11 : (core.num.U64.wrapping_add a0 a1).val = a0.val + a1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add a0 a1 = i11 at hi11 ⊢
  have hi12 : (core.num.U64.wrapping_add a0 na1).val = a0.val + na1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add a0 na1 = i12 at hi12 ⊢
  have hi13 : (core.num.U64.wrapping_mul i11 i12).val = i11.val * i12.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (show i11.val ≤ 2 * p by omega) (show i12.val ≤ 2 * p by omega)) (by decide))
  have Bi13 : (core.num.U64.wrapping_mul i11 i12).val ≤ 4 * p * p := by
    rw [hi13]; calc i11.val * i12.val ≤ (2 * p) * (2 * p) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * p * p := by ring
  generalize core.num.U64.wrapping_mul i11 i12 = i13 at hi13 Bi13 ⊢
  have hi14 : (U64.wrapping_shl re 1#u32).val = 2 * re.val := dbl64 (by omega)
  generalize U64.wrapping_shl re 1#u32 = i14 at hi14 ⊢
  have hi15 : (core.num.U64.wrapping_add i13 i14).val = i13.val + i14.val := add64 (by omega)
  generalize core.num.U64.wrapping_add i13 i14 = i15 at hi15 ⊢
  have hi16 : (core.num.U64.wrapping_add i15 pU).val = i15.val + p := by
    rw [add64 (by rw [p64_val]; omega), p64_val]
  generalize core.num.U64.wrapping_add i15 pU = i16 at hi16 ⊢
  have hi17 : (core.num.U64.wrapping_sub i16 im).val = i16.val - im.val := sub64 (by omega)
  generalize core.num.U64.wrapping_sub i16 im = i17 at hi17 ⊢
  obtain ⟨r0, hr0, vr0⟩ := modp i17
  have hi18 : (core.num.U64.wrapping_mul a0 a1).val = a0.val * a1.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (by omega : a0.val ≤ p) (by omega : a1.val ≤ p)) (by decide))
  have Bi18 : (core.num.U64.wrapping_mul a0 a1).val ≤ p * p := by
    rw [hi18]; exact Nat.mul_le_mul (by omega) (by omega)
  generalize core.num.U64.wrapping_mul a0 a1 = i18 at hi18 Bi18 ⊢
  have hi19 : (U64.wrapping_shl i18 1#u32).val = 2 * i18.val := dbl64 (by omega)
  generalize U64.wrapping_shl i18 1#u32 = i19 at hi19 ⊢
  have hi20 : (core.num.U64.wrapping_add i19 re).val = i19.val + re.val := add64 (by omega)
  generalize core.num.U64.wrapping_add i19 re = i20 at hi20 ⊢
  have hi21 : (U64.wrapping_shl im 1#u32).val = 2 * im.val := dbl64 (by omega)
  generalize U64.wrapping_shl im 1#u32 = i21 at hi21 ⊢
  have hi22 : (core.num.U64.wrapping_add i20 i21).val = i20.val + i21.val := add64 (by omega)
  generalize core.num.U64.wrapping_add i20 i21 = i22 at hi22 ⊢
  obtain ⟨r1, hr1, vr1⟩ := modp i22
  have hi23 : (core.num.U64.wrapping_mul a0 a2).val = a0.val * a2.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (by omega : a0.val ≤ p) (by omega : a2.val ≤ p)) (by decide))
  have Bi23 : (core.num.U64.wrapping_mul a0 a2).val ≤ p * p := by
    rw [hi23]; exact Nat.mul_le_mul (by omega) (by omega)
  generalize core.num.U64.wrapping_mul a0 a2 = i23 at hi23 Bi23 ⊢
  have hi24 : (core.num.U64.wrapping_mul na1 a3).val = na1.val * a3.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (by omega : na1.val ≤ p) (by omega : a3.val ≤ p)) (by decide))
  have Bi24 : (core.num.U64.wrapping_mul na1 a3).val ≤ p * p := by
    rw [hi24]; exact Nat.mul_le_mul (by omega) (by omega)
  generalize core.num.U64.wrapping_mul na1 a3 = i24 at hi24 Bi24 ⊢
  have hi25 : (core.num.U64.wrapping_add i23 i24).val = i23.val + i24.val := add64 (by omega)
  generalize core.num.U64.wrapping_add i23 i24 = i25 at hi25 ⊢
  have hi26 : (U64.wrapping_shl i25 1#u32).val = 2 * i25.val := dbl64 (by omega)
  generalize U64.wrapping_shl i25 1#u32 = i26 at hi26 ⊢
  obtain ⟨r2, hr2, vr2⟩ := modp i26
  have hi27 : (core.num.U64.wrapping_mul a0 a3).val = a0.val * a3.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (by omega : a0.val ≤ p) (by omega : a3.val ≤ p)) (by decide))
  have Bi27 : (core.num.U64.wrapping_mul a0 a3).val ≤ p * p := by
    rw [hi27]; exact Nat.mul_le_mul (by omega) (by omega)
  generalize core.num.U64.wrapping_mul a0 a3 = i27 at hi27 Bi27 ⊢
  have hi28 : (core.num.U64.wrapping_mul a1 a2).val = a1.val * a2.val :=
    mul64 (lt_of_le_of_lt (Nat.mul_le_mul (by omega : a1.val ≤ p) (by omega : a2.val ≤ p)) (by decide))
  have Bi28 : (core.num.U64.wrapping_mul a1 a2).val ≤ p * p := by
    rw [hi28]; exact Nat.mul_le_mul (by omega) (by omega)
  generalize core.num.U64.wrapping_mul a1 a2 = i28 at hi28 Bi28 ⊢
  have hi29 : (core.num.U64.wrapping_add i27 i28).val = i27.val + i28.val := add64 (by omega)
  generalize core.num.U64.wrapping_add i27 i28 = i29 at hi29 ⊢
  have hi30 : (U64.wrapping_shl i29 1#u32).val = 2 * i29.val := dbl64 (by omega)
  generalize U64.wrapping_shl i29 1#u32 = i30 at hi30 ⊢
  obtain ⟨r3, hr3, vr3⟩ := modp i30
  simp only [hr0, hr1, hr2, hr3, bind_ok]
  have K : ∀ (r c : U64), r.val = c.val % p →
      (UScalar.cast .U32 r).val < p ∧ ((UScalar.cast .U32 r).val : F) = c.val := by
    intro r c h
    have B : r.val < p := by rw [h]; exact Nat.mod_lt _ (by decide)
    rw [cast32 (lt_trans B (by decide))]
    exact ⟨B, by rw [h, cast_mod]⟩
  obtain ⟨L0, V0⟩ := K r0 _ vr0
  obtain ⟨L1, V1⟩ := K r1 _ vr1
  obtain ⟨L2, V2⟩ := K r2 _ vr2
  obtain ⟨L3, V3⟩ := K r3 _ vr3
  have p0 : (p : F) = 0 := ZMod.natCast_self p
  have Fna1 : (na1.val : F) = -(a1.val : F) := by
    have h : na1.val + a1.val = p := by omega
    have h' := congrArg (Nat.cast : ℕ → F) h
    rw [Nat.cast_add, p0] at h'; linear_combination h'
  have Fi7 : (i7.val : F) = (a2.val : F) - (a3.val : F) := by
    have h : i7.val + a3.val = a2.val + p := by omega
    have h' := congrArg (Nat.cast : ℕ → F) h
    rw [Nat.cast_add, Nat.cast_add, p0] at h'; linear_combination h'
  have Fre : (re.val : F) = (a2.val : F) * a2.val - (a3.val : F) * a3.val := by
    rw [vre, cast_mod, hi8, Nat.cast_mul, hi5, Nat.cast_add, Fi7]; ring
  have Fim : (im.val : F) = 2 * (a2.val : F) * a3.val := by
    rw [vim, cast_mod, hi10, hi9]; push_cast; ring
  have Fr0 : ((UScalar.cast .U32 r0).val : F) =
      (a0.val : F) * a0.val - (a1.val : F) * a1.val + 2 * (a2.val * a2.val - a3.val * a3.val) - 2 * a2.val * a3.val := by
    have h : i17.val + im.val = i13.val + 2 * re.val + p := by omega
    have h' := congrArg (Nat.cast : ℕ → F) h
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, p0] at h'
    simp only [Nat.cast_ofNat, hi13, hi11, hi12, Nat.cast_mul, Nat.cast_add, Fna1, Fre, Fim] at h'
    rw [V0]; linear_combination h'
  have Fr1 : ((UScalar.cast .U32 r1).val : F) =
      2 * (a0.val : F) * a1.val + (a2.val * a2.val - a3.val * a3.val) + 4 * a2.val * a3.val := by
    have h : i22.val = 2 * i18.val + re.val + 2 * im.val := by omega
    rw [V1, h, hi18]; push_cast; rw [Fre, Fim]; ring
  have Fr2 : ((UScalar.cast .U32 r2).val : F) =
      2 * ((a0.val : F) * a2.val - (a1.val : F) * a3.val) := by
    have h : i26.val = 2 * (i23.val + i24.val) := by omega
    rw [V2, h, hi23, hi24]; push_cast; rw [Fna1]; ring
  have Fr3 : ((UScalar.cast .U32 r3).val : F) =
      2 * ((a0.val : F) * a3.val + (a1.val : F) * a2.val) := by
    have h : i30.val = 2 * (i27.val + i28.val) := by omega
    rw [V3, h, hi27, hi28]; push_cast; ring
  refine ⟨_, rfl, ?_, ?_⟩
  · intro k hk; interval_cases k
    · exact L0
    · exact L1
    · exact L2
    · exact L3
  · unfold absQ embed
    change algebraMap F Q ((UScalar.cast .U32 r0).val : F) +
        algebraMap F Q ((UScalar.cast .U32 r1).val : F) * iQ +
        algebraMap F Q ((UScalar.cast .U32 r2).val : F) * uQ +
        algebraMap F Q ((UScalar.cast .U32 r3).val : F) * iQ * uQ = _
    rw [Fr0, Fr1, Fr2, Fr3, ha0, ha1, ha2, ha3]
    simp only [map_add, map_sub, map_mul, map_ofNat]
    generalize algebraMap F Q (limb a 0 : F) = x0
    generalize algebraMap F Q (limb a 1 : F) = x1
    generalize algebraMap F Q (limb a 2 : F) = x2
    generalize algebraMap F Q (limb a 3 : F) = x3
    linear_combination (-(x1 * x1 + 2 * x1 * x3 * uQ + x3 * x3 * (2 + iQ) + 2 * x2 * x3)) * iQ_sq +
      (-((x2 + x3 * iQ) * (x2 + x3 * iQ))) * uQ_sq

/-- `Qm31::new` and `Qm31::coords` are inverse: `coords` returns the four limbs in order. -/
theorem qm31_new_correct (a b c d : m31.M31) :
    qm31.Qm31.new a b c d = .ok (Array.make 4#usize [a, b, c, d]) := rfl

theorem qm31_coords_correct (x : qm31.Qm31) :
    ∃ r : Array m31.M31 4#usize, qm31.Qm31.coords x = .ok r ∧ ∀ k < 4, limb r k = limb x k := by
  obtain ⟨a0, e0, v0⟩ := limb_idx x 0#usize (by decide)
  obtain ⟨a1, e1, v1⟩ := limb_idx x 1#usize (by decide)
  obtain ⟨a2, e2, v2⟩ := limb_idx x 2#usize (by decide)
  obtain ⟨a3, e3, v3⟩ := limb_idx x 3#usize (by decide)
  refine ⟨Array.make 4#usize [a0, a1, a2, a3], ?_, ?_⟩
  · unfold qm31.Qm31.coords; simp only [e0, e1, e2, e3, bind_ok]
  · intro k hk; interval_cases k
    · exact v0
    · exact v1
    · exact v2
    · exact v3

/-- `Qm31::from_m31` embeds the base field. -/
theorem qm31_from_m31_correct (v : m31.M31) :
    ∃ r, qm31.Qm31.from_m31 v = .ok r ∧ absQ r = algebraMap F Q (v.val : F) ∧
      (v.val < p → Canon r) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · unfold absQ embed
    change algebraMap F Q (v.val : F) + algebraMap F Q ((0 : ℕ) : F) * iQ +
      algebraMap F Q ((0 : ℕ) : F) * uQ + algebraMap F Q ((0 : ℕ) : F) * iQ * uQ = _
    simp
  · intro hv k hk; interval_cases k
    · exact hv
    all_goals (change 0 < p; decide)

theorem qm31_zero_correct : absQ qm31.Qm31.ZERO = 0 ∧ Canon qm31.Qm31.ZERO := by
  unfold qm31.Qm31.ZERO
  refine ⟨?_, ?_⟩
  · unfold absQ embed
    change algebraMap F Q ((0 : ℕ) : F) + algebraMap F Q ((0 : ℕ) : F) * iQ +
      algebraMap F Q ((0 : ℕ) : F) * uQ + algebraMap F Q ((0 : ℕ) : F) * iQ * uQ = _
    simp
  · intro k hk; interval_cases k <;> (change 0 < p; decide)

theorem qm31_one_correct : absQ qm31.Qm31.ONE = 1 ∧ Canon qm31.Qm31.ONE := by
  unfold qm31.Qm31.ONE
  refine ⟨?_, ?_⟩
  · unfold absQ embed
    change algebraMap F Q ((1 : ℕ) : F) + algebraMap F Q ((0 : ℕ) : F) * iQ +
      algebraMap F Q ((0 : ℕ) : F) * uQ + algebraMap F Q ((0 : ℕ) : F) * iQ * uQ = _
    simp
  · intro k hk; interval_cases k <;> (change _ < p; decide)

#print axioms qm31_add_correct
#print axioms qm31_sub_correct
#print axioms qm31_mul_m31_correct
#print axioms qm31_mul_field
#print axioms qm31_square_correct
#print axioms qm31_coords_correct
#print axioms qm31_from_m31_correct
#print axioms qm31_new_correct

end SolmathFields.Correct
