import Qm31
import Common

/-! # Constructors and little-endian byte conversions of `M31` and `Qm31` -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result

/-! ## Little-endian value of a byte list -/

/-- The little-endian value of a list of bytes: `b0 + 256 * b1 + 256^2 * b2 + ...`. -/
def leVal : List U8 → ℕ
  | [] => 0
  | b :: l => b.val + 256 * leVal l

def leBV : List Byte → ℕ
  | [] => 0
  | b :: l => b.toNat + 256 * leBV l

theorem fromLE_toNat (l : List Byte) : (BitVec.fromLEBytes l).toNat = leBV l := by
  induction l with
  | nil => simp [BitVec.fromLEBytes, leBV]
  | cons b l ih =>
    have hx : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * l.length) := (BitVec.fromLEBytes l).isLt
    have hb : b.toNat < 2 ^ 8 := b.isLt
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, ih, leBV]
    rw [ih] at hx
    simp only [List.length_cons]
    have W : 8 * (l.length + 1) = 8 * l.length + 8 := by ring
    rw [W]
    have h1 : b.toNat % 2 ^ (8 * l.length + 8) = b.toNat :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    have hx' : leBV l < 2 ^ (8 * l.length + 8) :=
      lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : ((leBV l % 2 ^ (8 * l.length + 8)) <<< 8) % 2 ^ (8 * l.length + 8) = leBV l <<< 8 := by
      rw [Nat.mod_eq_of_lt hx', Nat.shiftLeft_eq]
      apply Nat.mod_eq_of_lt
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right hx (by decide)
    rw [h1, h2, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
    ring

theorem leBV_map (l : List U8) : leBV (l.map U8.bv) = leVal l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, leBV, leVal, ih]; rfl

/-- `u32::from_le_bytes` is the little-endian value of its four bytes. -/
theorem u32_from_le_val (b : Array U8 4#usize) : (core.num.U32.from_le_bytes b).val = leVal b.val := by
  simp only [UScalar.val, core.num.U32.from_le_bytes, BitVec.toNat_cast]
  rw [fromLE_toNat, leBV_map]

/-- `u32::to_le_bytes` produces four bytes whose little-endian value is the input. -/
theorem u32_to_le_val (x : U32) : leVal (core.num.U32.to_le_bytes x).val = x.val := by
  rw [← u32_from_le_val, u32_bytes_roundtrip]

theorem len4 {α : Type} (l : List α) (d : α) (h : l.length = 4) :
    l = [l.getD 0 d, l.getD 1 d, l.getD 2 d, l.getD 3 d] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩ <;> simp_all

/-! ## `M31` -/

theorem lt_P (x : U32) : (x < m31.P) ↔ x.val < p := by unfold m31.P; exact Iff.rfl

theorem m31_zero_val : m31.M31.ZERO.val = 0 := by unfold m31.M31.ZERO; rfl
theorem m31_one_val : m31.M31.ONE.val = 1 := by unfold m31.M31.ONE; rfl

/-- **`M31::new`** accepts exactly the canonical representatives `x < p`. -/
theorem m31_new_correct (x : U32) : m31.M31.new x = .ok (if x.val < p then some x else none) := by
  unfold m31.M31.new
  by_cases h : x.val < p
  · simp only [(lt_P x).mpr h, ↓reduceIte, h]
  · simp only [mt (lt_P x).mp h, ↓reduceIte, h]

/-- **`M31::get`** returns the representative. -/
theorem m31_get_correct (x : m31.M31) : m31.M31.get x = .ok x := rfl

/-- **`M31::square`** is squaring in `ZMod p`. -/
theorem m31_square_correct (a : m31.M31) (ha : a.val < p) :
    ∃ r : m31.M31, m31.M31.square a = .ok r ∧ r.val < p ∧ (r.val : F) = (a.val : F) ^ 2 := by
  obtain ⟨r, h, B, V⟩ := mul_correct a a ha ha
  exact ⟨r, h, B, by rw [V, sq]⟩

/-- **`M31::double`** is doubling in `ZMod p`. -/
theorem m31_double_correct (a : m31.M31) (ha : a.val < p) :
    ∃ r : m31.M31, m31.M31.double a = .ok r ∧ r.val < p ∧ (r.val : F) = (a.val : F) + (a.val : F) := by
  unfold m31.M31.double
  exact add_correct a a ha ha

/-- **`M31::from_le_bytes`** reads the little-endian `u32` and rejects it (returns `None`) unless it is
below `p`; no reduction takes place. -/
theorem m31_from_le_bytes_correct (b : Array U8 4#usize) :
    ∃ x : U32, x.val = leVal b.val ∧
      m31.M31.from_le_bytes b = .ok (if leVal b.val < p then some x else none) := by
  refine ⟨_, u32_from_le_val b, ?_⟩
  unfold m31.M31.from_le_bytes
  simp only [lift, bind_ok, m31_new_correct, u32_from_le_val]

/-- **`M31::to_le_bytes`** writes the representative as four little-endian bytes. -/
theorem m31_to_le_bytes_correct (a : m31.M31) :
    ∃ bs, m31.M31.to_le_bytes a = .ok bs ∧ leVal bs.val = a.val :=
  ⟨_, rfl, u32_to_le_val a⟩

/-- `M31::from_le_bytes` inverts `M31::to_le_bytes` on canonical values. -/
theorem m31_bytes_roundtrip (a : m31.M31) (ha : a.val < p) :
    m31.M31.from_le_bytes (core.num.U32.to_le_bytes a) = .ok (some a) := by
  unfold m31.M31.from_le_bytes
  simp only [lift, bind_ok, m31_new_correct, u32_bytes_roundtrip, ha, ↓reduceIte]

/-! ## `Qm31` -/

/-- Byte `i` of a byte array (zero past the end). -/
def byte {n : Usize} (b : Array U8 n) (i : ℕ) : U8 := b.val.getD i default

/-- The little-endian value of bytes `4k .. 4k+3`. -/
def grp {n : Usize} (b : Array U8 n) (k : ℕ) : ℕ :=
  leVal [byte b (4 * k), byte b (4 * k + 1), byte b (4 * k + 2), byte b (4 * k + 3)]

theorem bix (b : Array U8 16#usize) (i : Usize) (n : ℕ) (hn : i.val = n) (h : n < 16) :
    Array.index_usize b i = .ok (byte b n) := by rw [← hn]; exact idxD b i (by rw [hn]; exact h)

theorem m31_from4 (b0 b1 b2 b3 : U8) :
    ∃ x : U32, x.val = leVal [b0, b1, b2, b3] ∧
      m31.M31.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) =
        .ok (if leVal [b0, b1, b2, b3] < p then some x else none) := by
  have h := m31_from_le_bytes_correct (Array.make 4#usize [b0, b1, b2, b3])
  exact h

theorem arr4_ext (a q : qm31.Qm31) (h : ∀ k < 4, limb q k = limb a k) : q = a := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by rw [q.property, a.property])
  intro n h1 h2
  have hn : n < 4 := by rw [q.property] at h1; exact h1
  apply UScalar.eq_of_val_eq
  have := h n hn
  unfold limb at this
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

open Classical in
/-- **`Qm31::from_le_bytes`** reads four little-endian `u32` limbs and returns `None` unless every limb
is below `p`. -/
theorem qm31_from_le_bytes_correct (b : Array U8 16#usize) :
    ∃ q : qm31.Qm31, (∀ k < 4, limb q k = grp b k) ∧
      qm31.Qm31.from_le_bytes b = .ok (if ∀ k < 4, grp b k < p then some q else none) := by
  obtain ⟨x0, v0, e0⟩ := m31_from4 (byte b 0) (byte b 1) (byte b 2) (byte b 3)
  obtain ⟨x1, v1, e1⟩ := m31_from4 (byte b 4) (byte b 5) (byte b 6) (byte b 7)
  obtain ⟨x2, v2, e2⟩ := m31_from4 (byte b 8) (byte b 9) (byte b 10) (byte b 11)
  obtain ⟨x3, v3, e3⟩ := m31_from4 (byte b 12) (byte b 13) (byte b 14) (byte b 15)
  refine ⟨Array.make 4#usize [x0, x1, x2, x3], ?_, ?_⟩
  · intro k hk
    interval_cases k
    · exact v0
    · exact v1
    · exact v2
    · exact v3
  · have g0 : grp b 0 = leVal [byte b 0, byte b 1, byte b 2, byte b 3] := rfl
    have g1 : grp b 1 = leVal [byte b 4, byte b 5, byte b 6, byte b 7] := rfl
    have g2 : grp b 2 = leVal [byte b 8, byte b 9, byte b 10, byte b 11] := rfl
    have g3 : grp b 3 = leVal [byte b 12, byte b 13, byte b 14, byte b 15] := rfl
    have hall : (∀ k < 4, grp b k < p) ↔
        (grp b 0 < p ∧ grp b 1 < p ∧ grp b 2 < p ∧ grp b 3 < p) := by
      constructor
      · intro h; exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩
      · rintro ⟨h0, h1, h2, h3⟩ k hk; interval_cases k <;> assumption
    unfold qm31.Qm31.from_le_bytes
    simp only [bix b 0#usize 0 rfl (by decide), bix b 1#usize 1 rfl (by decide), bix b 2#usize 2 rfl (by decide), bix b 3#usize 3 rfl (by decide), bix b 4#usize 4 rfl (by decide), bix b 5#usize 5 rfl (by decide), bix b 6#usize 6 rfl (by decide), bix b 7#usize 7 rfl (by decide), bix b 8#usize 8 rfl (by decide), bix b 9#usize 9 rfl (by decide), bix b 10#usize 10 rfl (by decide), bix b 11#usize 11 rfl (by decide), bix b 12#usize 12 rfl (by decide), bix b 13#usize 13 rfl (by decide), bix b 14#usize 14 rfl (by decide), bix b 15#usize 15 rfl (by decide), bind_ok]
    rw [e0, e1, e2, e3]
    simp only [bind_ok]
    rw [← g0, ← g1, ← g2, ← g3]
    by_cases h0 : grp b 0 < p <;> by_cases h1 : grp b 1 < p <;> by_cases h2 : grp b 2 < p <;>
      by_cases h3 : grp b 3 < p <;>
      simp only [hall, h0, h1, h2, h3, ↓reduceIte, and_self, and_false, false_and, qm31.Qm31.new, bind_ok]
    all_goals rfl

/-- **`Qm31::to_le_bytes`** writes the four limbs as consecutive little-endian `u32`s. -/
theorem qm31_to_le_bytes_correct (a : qm31.Qm31) :
    ∃ bs, qm31.Qm31.to_le_bytes a = .ok bs ∧ ∀ k < 4, grp bs k = limb a k := by
  have L : ∀ x : U32, (core.num.U32.to_le_bytes x).val.length = 4 := fun x => (core.num.U32.to_le_bytes x).property
  have gv : ∀ x : U32, leVal [byte (core.num.U32.to_le_bytes x) 0, byte (core.num.U32.to_le_bytes x) 1,
      byte (core.num.U32.to_le_bytes x) 2, byte (core.num.U32.to_le_bytes x) 3] = x.val := by
    intro x
    rw [← u32_to_le_val x]
    unfold byte
    rw [← len4 _ default (L x)]
  unfold qm31.Qm31.to_le_bytes
  simp only [ix0, ix1, ix2, ix3, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  intro k hk
  interval_cases k
  · exact gv _
  · exact gv _
  · exact gv _
  · exact gv _

open Classical in
/-- `Qm31::from_le_bytes` inverts `Qm31::to_le_bytes` on canonical elements. -/
theorem qm31_bytes_roundtrip (a : qm31.Qm31) (ha : Canon a) :
    ∃ bs, qm31.Qm31.to_le_bytes a = .ok bs ∧ qm31.Qm31.from_le_bytes bs = .ok (some a) := by
  obtain ⟨bs, e, g⟩ := qm31_to_le_bytes_correct a
  obtain ⟨q, vq, eq⟩ := qm31_from_le_bytes_correct bs
  have c : ∀ k < 4, grp bs k < p := fun k hk => by rw [g k hk]; exact ha k hk
  have qa : q = a := arr4_ext a q (fun k hk => by rw [vq k hk, g k hk])
  refine ⟨bs, e, ?_⟩
  rw [eq, if_pos c, qa]

#print axioms m31_new_correct
#print axioms m31_square_correct
#print axioms m31_double_correct
#print axioms m31_from_le_bytes_correct
#print axioms m31_to_le_bytes_correct
#print axioms m31_bytes_roundtrip
#print axioms qm31_from_le_bytes_correct
#print axioms qm31_to_le_bytes_correct
#print axioms qm31_bytes_roundtrip
#print axioms m31_get_correct

end SolmathFields.Correct
