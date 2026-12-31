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
#print axioms qm31_coords_correct
#print axioms qm31_from_m31_correct

end SolmathFields.Correct
