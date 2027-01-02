import Goldilocks
import Poseidon
import DepBridge

/-! # Poseidon2 over Goldilocks at widths 8, 12, and 16 (`x^7`)

A width-generic proof engine establishes overflow-freedom, panic-freedom, canonicality, and exact
correspondence to the mathematical Poseidon2 specification over `FGL = ZMod (2^64 - 2^32 + 1)`
with S-box `x ↦ x^7` for `goldilocks::poseidon2::w8` (width 8, rate 4, digest 4),
`goldilocks::poseidon2::w12` (width 12, rate 8, digest 4), and `goldilocks::poseidon2::w16`
(width 16, rate 12, digest 4), each with 4 initial full rounds, 22 partial rounds, and 4 final
full rounds. The specifications cover permutation, compression, hashing and fixed-depth Merkle paths. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace SolmathHash.Correct.GoldilocksPoseidon2
open Aeneas Aeneas.Std Aeneas.Std.Result ControlFlow
open SolmathFields SolmathFields.Correct SolmathFields.Correct.Goldilocks SolmathHash SolmathHash.DepBridge
open SolmathHash.Correct (blockN)

/-! ## Width-generic lane, array, and loop primitives -/

/-- Lane `k` of a width-`W` `u64` / `Goldilocks` array (zero past the end). -/
abbrev laneGL {W : Usize} (s : Array U64 W) (k : ℕ) : ℕ := (s.val.getD k 0#u64).val

theorem lenGL {α : Type} {W : Usize} (s : Array α W) : s.val.length = W.val := by
  have h := s.property; simp [h]

theorem idxGL {W : Usize} (s : Array U64 W) (i : Usize) (h : i.val < W.val) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = laneGL s i.val := by
  refine ⟨_, index_ok s i h, ?_⟩
  dsimp only [laneGL]
  rw [List.getD_eq_getElem _ _ (by rw [lenGL]; exact h)]

theorem updGL {W : Usize} (s : Array U64 W) (i : Usize) (v : U64) (h : i.val < W.val) :
    ∃ s' : Array U64 W, Array.update s i v = .ok s' ∧
      ∀ k, laneGL s' k = if k = i.val then v.val else laneGL s k := by
  obtain ⟨s', h1, h2⟩ := update_ok s i v h
  refine ⟨s', h1, fun k => ?_⟩
  dsimp only [laneGL]
  rw [h2]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, lenGL]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

private theorem idxGL_n {W : Usize} (s : Array U64 W) (i : Usize) (n : ℕ) (e : i.val = n) (h : n < W.val) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = laneGL s n := by
  rw [← e]; exact idxGL s i (by omega)

private theorem updGL_n {W : Usize} (s : Array U64 W) (i : Usize) (n : ℕ) (v : U64) (e : i.val = n) (h : n < W.val) :
    ∃ s' : Array U64 W, Array.update s i v = .ok s' ∧
      ∀ k, laneGL s' k = if k = n then v.val else laneGL s k := by
  rw [← e]; exact updGL s i v (by omega)

theorem laneGL_set {W : Usize} (st : Array U64 W) (i : Usize) (v : U64) (h : i.val < W.val) (k : ℕ) :
    laneGL (Aeneas.Std.Array.set st i v) k = if k = i.val then v.val else laneGL st k := by
  dsimp only [laneGL]
  rw [Array.set_val_eq]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, lenGL]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem updU64W {W : Usize} (st : Array U64 W) (i : Usize) (v : U64) (h : i.val < W.val) :
    Array.update st i v = .ok (Aeneas.Std.Array.set st i v) := by
  obtain ⟨a', h1, h2⟩ := update_ok st i v h
  rw [h1]; congr 1
  exact Aeneas.Std.Array.ext _ _ (by rw [h2, Array.set_val_eq])

theorem nextGL {W : Usize} (hW : W.val < 100) (i : Usize) (h : i.val < W.val) :
    (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
  addU (by change i.val + 1 < _; omega)

theorem succ_lt_valGL {a L : Usize} (h : a.val < L.val) :
    (core.num.Usize.wrapping_add a 1#usize).val = a.val + 1 := by
  rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
  have hb := L.hBounds
  exact Nat.mod_eq_of_lt (by change a.val + 1 < _; omega)

private theorem castUsize64GL (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  have h := x.bv.isLt
  cases System.Platform.numBits_eq with
  | inl e => simp only [e] at h; omega
  | inr e => simp only [e] at h; omega

private theorem slice_idx_gl (s : Slice solmath_fields.goldilocks.Goldilocks) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok (s.val[i.val]) := by
  unfold Slice.index_usize; simp [h]

private theorem imuGL {W : Usize} (st : Array solmath_fields.goldilocks.Goldilocks W) (i : Usize) (h : i.val < W.val) :
    Array.index_mut_usize st i =
      .ok (st.val[i.val]'(by rw [lenGL]; exact h), Aeneas.Std.Array.set st i) := by
  unfold Array.index_mut_usize
  rw [index_ok st i h, Std.bind_tc_ok]

/-- Canonical `Goldilocks` state representation at width `W`. -/
def RepGL {W : Usize} (st : Array U64 W) (z : ℕ → FGL) : Prop :=
  ∀ k < W.val, laneGL st k < pGL ∧ (laneGL st k : FGL) = z k

theorem zero_repGL (W : Usize) : RepGL (Array.repeat W solmath_fields.goldilocks.Goldilocks.ZERO) (fun _ => 0) := by
  intro k hk
  have : laneGL (Array.repeat W solmath_fields.goldilocks.Goldilocks.ZERO) k = 0 := by
    dsimp only [laneGL]
    unfold solmath_fields.goldilocks.Goldilocks.ZERO
    rw [Array.repeat_val, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_replicate]; rfl
  rw [this]; exact ⟨by omgGL, by simp⟩

theorem repGL_set {W : Usize} {st : Array U64 W} {z : ℕ → FGL}
    (h : RepGL st z) (i : Usize) (v : U64) (hi : i.val < W.val) (hv : v.val < pGL) :
    RepGL (Aeneas.Std.Array.set st i v) (fun k => if k = i.val then (v.val : FGL) else z k) := by
  intro k hk
  rw [laneGL_set st i v hi]
  dsimp only
  by_cases e : k = i.val
  · rw [ite_eq_left e, ite_eq_left e]; exact ⟨hv, rfl⟩
  · rw [ite_eq_right e, ite_eq_right e]; exact h k hk

theorem digest4_rep {W : Usize} (hW : 4 ≤ W.val)
    (digFn : Array solmath_fields.goldilocks.Goldilocks W → Result (Array solmath_fields.goldilocks.Goldilocks 4#usize))
    (hdig : ∀ st, digFn st = do
      let g0 ← Array.index_usize st 0#usize
      let g1 ← Array.index_usize st 1#usize
      let g2 ← Array.index_usize st 2#usize
      let g3 ← Array.index_usize st 3#usize
      ok (Array.make 4#usize [g0, g1, g2, g3]))
    {st : Array solmath_fields.goldilocks.Goldilocks W} {z : ℕ → FGL} (h : RepGL st z) :
    ∃ d, digFn st = .ok d ∧ ∀ k < 4, laneGL d k < pGL ∧ (laneGL d k : FGL) = z k := by
  obtain ⟨m0, e0, v0⟩ := idxGL_n st 0#usize 0 rfl (by change 0 < W.val; omega)
  obtain ⟨m1, e1, v1⟩ := idxGL_n st 1#usize 1 rfl (by change 1 < W.val; omega)
  obtain ⟨m2, e2, v2⟩ := idxGL_n st 2#usize 2 rfl (by change 2 < W.val; omega)
  obtain ⟨m3, e3, v3⟩ := idxGL_n st 3#usize 3 rfl (by change 3 < W.val; omega)
  refine ⟨Array.make 4#usize [m0, m1, m2, m3], ?_, ?_⟩
  · rw [hdig]; simp only [e0, e1, e2, e3, bind_ok]
  · intro k hk
    interval_cases k
    · change m0.val < pGL ∧ (m0.val : FGL) = _; rw [v0]; exact h 0 (by omega)
    · change m1.val < pGL ∧ (m1.val : FGL) = _; rw [v1]; exact h 1 (by omega)
    · change m2.val < pGL ∧ (m2.val : FGL) = _; rw [v2]; exact h 2 (by omega)
    · change m3.val < pGL ∧ (m3.val : FGL) = _; rw [v3]; exact h 3 (by omega)

/-! ## Mathematical Poseidon2 specification over `FGL` (`x^7`) -/

/-- Every lane plus the sum of its column across `m` four-lane blocks. -/
def columnsNGL {R : Type} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) (k : ℕ) : R :=
  f k + ∑ r ∈ Finset.range m, f (k % 4 + 4 * r)

/-- External linear layer on `4 * m` lanes: four-lane block `blockN`, then `columnsNGL m`. -/
def externalLayerGL (m : ℕ) (z : ℕ → FGL) : ℕ → FGL := columnsNGL m (blockN z)

/-- Internal linear layer `(J + Diag(V)) z` on `W` lanes. -/
def internalLayerGL (W : ℕ) (diag : ℕ → FGL) (z : ℕ → FGL) (k : ℕ) : FGL :=
  (∑ j ∈ Finset.range W, z j) + diag k * z k

def fullRoundGL (m : ℕ) (rc : ℕ → FGL) (z : ℕ → FGL) : ℕ → FGL :=
  externalLayerGL m fun k => (z k + rc k) ^ 7

def partialRoundGL (W : ℕ) (diag : ℕ → FGL) (rc : FGL) (z : ℕ → FGL) : ℕ → FGL :=
  internalLayerGL W diag fun k => if k = 0 then (z 0 + rc) ^ 7 else z k

/-- Iterate round function `step 0, step 1, ..., step (n - 1)`. -/
def roundsGL (step : ℕ → (ℕ → FGL) → ℕ → FGL) : ℕ → (ℕ → FGL) → ℕ → FGL
  | 0, z => z
  | n + 1, z => step n (roundsGL step n z)

/-- The Poseidon2 permutation at width `W = 4 * m` with 4 initial full rounds, 22 partial
rounds, and 4 final full rounds (`x^7`). -/
def permutationGL (m : ℕ) (initC finC : ℕ → ℕ → FGL) (intC diag : ℕ → FGL)
    (z : ℕ → FGL) : ℕ → FGL :=
  roundsGL (fun r => fullRoundGL m (finC r)) 4
    (roundsGL (fun r => partialRoundGL (4 * m) diag (intC r)) 22
      (roundsGL (fun r => fullRoundGL m (initC r)) 4 (externalLayerGL m z)))

private theorem roundsGL_4 (f : ℕ → (ℕ → FGL) → ℕ → FGL) (z : ℕ → FGL) :
    roundsGL f 4 z = f 3 (f 2 (f 1 (f 0 z))) := rfl

/-! ## Agreement on lanes `0 .. W - 1` -/

def AgreeGL (W : ℕ) (z w : ℕ → FGL) : Prop := ∀ k < W, z k = w k

theorem blockN_agreeGL {m : ℕ} {z w : ℕ → FGL} (h : AgreeGL (4 * m) z w) :
    AgreeGL (4 * m) (blockN z) (blockN w) := by
  intro k hk
  unfold blockN; dsimp only
  rw [h (4 * (k / 4)) (by omega), h (4 * (k / 4) + 1) (by omega),
    h (4 * (k / 4) + 2) (by omega), h (4 * (k / 4) + 3) (by omega)]

theorem columnsNGL_agreeGL {m : ℕ} {z w : ℕ → FGL} (h : AgreeGL (4 * m) z w) :
    AgreeGL (4 * m) (columnsNGL m z) (columnsNGL m w) := by
  intro k hk
  unfold columnsNGL
  rw [h k hk]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  exact h _ (by omega)

theorem external_agreeGL {m : ℕ} {z w : ℕ → FGL} (h : AgreeGL (4 * m) z w) :
    AgreeGL (4 * m) (externalLayerGL m z) (externalLayerGL m w) :=
  columnsNGL_agreeGL (blockN_agreeGL h)

theorem fullRound_agreeGL {m : ℕ} (rc : ℕ → FGL) {z w : ℕ → FGL} (h : AgreeGL (4 * m) z w) :
    AgreeGL (4 * m) (fullRoundGL m rc z) (fullRoundGL m rc w) :=
  external_agreeGL fun k hk => by rw [h k hk]

theorem partialRound_agreeGL {W : ℕ} (hW : 0 < W) (diag : ℕ → FGL) (rc : FGL)
    {z w : ℕ → FGL} (h : AgreeGL W z w) :
    AgreeGL W (partialRoundGL W diag rc z) (partialRoundGL W diag rc w) := by
  intro k hk
  unfold partialRoundGL internalLayerGL
  have hs : ∑ j ∈ Finset.range W, (if j = 0 then (z 0 + rc) ^ 7 else z j) =
      ∑ j ∈ Finset.range W, (if j = 0 then (w 0 + rc) ^ 7 else w j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [h j hj, h 0 hW]
  rw [hs]
  by_cases k0 : k = 0 <;> simp only [k0, ↓reduceIte, h 0 hW, h k hk]

theorem rounds_agreeGL {W : ℕ} (step : ℕ → (ℕ → FGL) → ℕ → FGL)
    (hs : ∀ r (z w : ℕ → FGL), AgreeGL W z w → AgreeGL W (step r z) (step r w)) :
    ∀ n (z w : ℕ → FGL), AgreeGL W z w → AgreeGL W (roundsGL step n z) (roundsGL step n w) := by
  intro n
  induction n with
  | zero => intro z w h; exact h
  | succ n ih => intro z w h; exact hs n _ _ (ih z w h)

theorem permutationGL_agree {m : ℕ} (hm : 0 < m)
    (initC finC : ℕ → ℕ → FGL) (intC diag : ℕ → FGL) {z w : ℕ → FGL}
    (h : AgreeGL (4 * m) z w) :
    AgreeGL (4 * m) (permutationGL m initC finC intC diag z)
      (permutationGL m initC finC intC diag w) := by
  unfold permutationGL
  apply rounds_agreeGL _ (fun r _ _ => fullRound_agreeGL (finC r)) 4
  apply rounds_agreeGL _ (fun r _ _ => partialRound_agreeGL (by omega) diag (intC r)) 22
  apply rounds_agreeGL _ (fun r _ _ => fullRound_agreeGL (initC r)) 4
  exact external_agreeGL h

/-! ## Sponge (`hash`) specification and generic proof -/

/-- Add the chunk `c` into lanes `0 .. c.length - 1`. -/
def addChunkGL (c : List FGL) (z : ℕ → FGL) (k : ℕ) : FGL :=
  if k < c.length then z k + c.getD k 0 else z k

/-- Width-generic sponge absorption at rate `R > 0`. -/
def absorbGL (R : ℕ) (hR : 0 < R) (perm : (ℕ → FGL) → ℕ → FGL) :
    List FGL → (ℕ → FGL) → ℕ → FGL
  | [], z => z
  | x :: xs, z => absorbGL R hR perm ((x :: xs).drop R) (perm (addChunkGL ((x :: xs).take R) z))
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem absorbGL_cons (R : ℕ) (hR : 0 < R) (perm : (ℕ → FGL) → ℕ → FGL)
    (ys : List FGL) (h : ys ≠ []) (z : ℕ → FGL) :
    absorbGL R hR perm ys z =
      absorbGL R hR perm (ys.drop R) (perm (addChunkGL (ys.take R) z)) := by
  cases ys with
  | nil => exact absurd rfl h
  | cons y ys => rw [absorbGL]

/-- Width-generic sponge hash specification: `domain` at lane `R`, `input.length` at lane `R + 1`,
permute once if empty, otherwise absorb in chunks of `R` with one permutation per chunk. -/
def hashSpecGL (R : ℕ) (hR : 0 < R) (perm : (ℕ → FGL) → ℕ → FGL)
    (domain : FGL) (xs : List FGL) : ℕ → FGL :=
  let z0 : ℕ → FGL := fun k => if k = R then domain else if k = R + 1 then (xs.length : FGL) else 0
  absorbGL R hR perm xs (if xs = [] then perm z0 else z0)

theorem hash_genericGL (W R : Usize) (hR0 : 0 < R.val) (hRW : R.val + 1 < W.val) (hW : W.val < 100)
    (permSpec : (ℕ → FGL) → ℕ → FGL)
    (permFn : Array solmath_fields.goldilocks.Goldilocks W → Result (Array solmath_fields.goldilocks.Goldilocks W))
    (hperm : ∀ st z, RepGL st z → ∃ out, permFn st = .ok out ∧ RepGL out (permSpec z))
    (digFn : Array solmath_fields.goldilocks.Goldilocks W → Result (Array solmath_fields.goldilocks.Goldilocks 4#usize))
    (hdig : ∀ st z, RepGL st z →
      ∃ d, digFn st = .ok d ∧ ∀ k < 4, laneGL d k < pGL ∧ (laneGL d k : FGL) = z k)
    (innerBody : Slice solmath_fields.goldilocks.Goldilocks → Array solmath_fields.goldilocks.Goldilocks W × Usize × Usize →
      Result (ControlFlow (Array solmath_fields.goldilocks.Goldilocks W × Usize × Usize)
        (Array solmath_fields.goldilocks.Goldilocks W × Usize)))
    (hinner : ∀ input st at_ lane, innerBody input (st, at_, lane) =
      if lane < R then
        if at_ < Slice.len input then do
          let g ← Array.index_usize st lane
          let g1 ← Slice.index_usize input at_
          let g2 ← solmath_fields.goldilocks.Goldilocks.add g g1
          let a ← Array.update st lane g2
          let lane1 ← lift (core.num.Usize.wrapping_add lane 1#usize)
          let at1 ← lift (core.num.Usize.wrapping_add at_ 1#usize)
          ok (cont (a, at1, lane1))
        else ok (done (st, at_))
      else ok (done (st, at_)))
    (outerBody : Slice solmath_fields.goldilocks.Goldilocks → Array solmath_fields.goldilocks.Goldilocks W × Usize →
      Result (ControlFlow (Array solmath_fields.goldilocks.Goldilocks W × Usize) (Array solmath_fields.goldilocks.Goldilocks W)))
    (houter : ∀ input st at_, outerBody input (st, at_) =
      if at_ < Slice.len input then do
        let (st1, at1) ← loop (innerBody input) (st, at_, 0#usize)
        let st2 ← permFn st1
        ok (cont (st2, at1))
      else ok (done st))
    (hashFn : solmath_fields.goldilocks.Goldilocks → Slice solmath_fields.goldilocks.Goldilocks →
      Result (Array solmath_fields.goldilocks.Goldilocks 4#usize))
    (hhash : ∀ domain input, hashFn domain input = do
      let st := Array.repeat W solmath_fields.goldilocks.Goldilocks.ZERO
      let st1 ← Array.update st R domain
      let i := Slice.len input
      let i1 ← lift (UScalar.cast .U64 i)
      let g ← solmath_fields.goldilocks.Goldilocks.reduce i1
      let i2 ← lift (Std.Usize.wrapping_add R 1#usize)
      let (_, index_mut_back) ← Array.index_mut_usize st1 i2
      let b ← core.slice.Slice.is_empty input
      let st2 ←
        if b then permFn (index_mut_back g)
        else ok (index_mut_back g)
      let st3 ← loop (outerBody input) (st2, 0#usize)
      digFn st3)
    (domain : solmath_fields.goldilocks.Goldilocks) (hd : domain.val < pGL)
    (input : Slice solmath_fields.goldilocks.Goldilocks)
    (hinput : ∀ i < input.val.length, (input.val.getD i 0#u64).val < pGL) :
    let xs := input.val.map fun x => (x.val : FGL)
    ∃ d, hashFn domain input = .ok d ∧
      ∀ k < 4, laneGL d k < pGL ∧ (laneGL d k : FGL) = hashSpecGL R.val hR0 permSpec domain.val xs k := by
  intro xs
  let L := input.val.length
  have hL : (Slice.len input).val = L := Slice.len_val input
  have hchunk : ∀ (st : Array solmath_fields.goldilocks.Goldilocks W) (z : ℕ → FGL) (at0 : Usize),
      RepGL st z → at0.val < L →
      ∃ y, loop (innerBody input) (st, at0, 0#usize) = .ok y ∧
        y.2.val = at0.val + min R.val (L - at0.val) ∧
        RepGL y.1 (addChunkGL ((xs.drop at0.val).take R.val) z) := by
    intro st z at0 hR hat
    have cget : ∀ n k, k < n → at0.val + n ≤ L →
        ((xs.drop at0.val).take n).getD k 0 = ((input.val.getD (at0.val + k) 0#u64).val : FGL) := by
      intro n k hk hn
      have h1 : at0.val + k < input.val.length := by omega
      simp only [xs, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
        List.getElem?_map, hk, ↓reduceIte, List.getElem?_eq_getElem h1, Option.map_some,
        Option.getD_some]
    have clen : ∀ n, at0.val + n ≤ L → ((xs.drop at0.val).take n).length = n := by
      intro n hn; simp only [xs, List.length_take, List.length_drop, List.length_map]; omega
    refine loop_spec (innerBody input)
      (fun n x => x.2.2.val ≤ R.val ∧ x.2.1.val = at0.val + x.2.2.val ∧ x.2.1.val ≤ L ∧
        n = min (R.val - x.2.2.val) (L - x.2.1.val) ∧
        RepGL x.1 (addChunkGL ((xs.drop at0.val).take x.2.2.val) z))
      (fun y => y.2.val = at0.val + min R.val (L - at0.val) ∧
        RepGL y.1 (addChunkGL ((xs.drop at0.val).take R.val) z))
      ?_ ?_ (min R.val (L - at0.val)) (st, at0, 0#usize)
      ⟨by simp, by simp, hat.le, by simp, fun k hk => by
        obtain ⟨B, V⟩ := hR k hk; exact ⟨B, by simp [addChunkGL, V]⟩⟩
    · rintro n ⟨u, a, lane⟩ ⟨hRl, ha, hle, hn, hu⟩
      dsimp only at hRl ha hle hn hu ⊢
      have hl : lane.val < R.val := by omega
      have hal : a.val < L := by omega
      have hlt : lane < R := hl
      have hlt2 : a < Slice.len input := by change a.val < (Slice.len input).val; rw [hL]; exact hal
      obtain ⟨x, ex, vx⟩ := idxGL u lane (by omega)
      obtain ⟨y, ey, vy⟩ : ∃ y, Slice.index_usize input a = .ok y ∧ input.val.getD a.val 0#u64 = y :=
        ⟨_, slice_idx_gl input a hal, List.getD_eq_getElem _ _ hal⟩
      have hx_c : x.val < pGL := by rw [vx]; exact (hu lane.val (by omega)).1
      have hy_c : y.val < pGL := by rw [← vy]; exact hinput a.val hal
      obtain ⟨r, er, Br, Vr⟩ := Goldilocks.add_correct x y hx_c hy_c
      rw [hinner]
      simp only [hlt, hlt2, ↓reduceIte, ex, ey, goldilocks_add, er, updU64W u lane r (by omega), lift, bind_ok]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [nextGL hW lane (by omega)]; omega
      · dsimp only; rw [nextGL hW lane (by omega), succ_lt_valGL hlt2]; omega
      · dsimp only; rw [succ_lt_valGL hlt2]; omega
      · dsimp only; rw [nextGL hW lane (by omega), succ_lt_valGL hlt2]; omega
      · dsimp only
        rw [nextGL hW lane (by omega)]
        have R' := repGL_set hu lane r (by omega) Br
        intro k hk
        obtain ⟨B, V⟩ := R' k hk
        refine ⟨B, V.trans ?_⟩
        dsimp only
        unfold addChunkGL
        rw [clen _ (by omega), clen _ (by omega)]
        by_cases e : k = lane.val
        · subst e
          have hz : (laneGL u lane.val : FGL) = z lane.val := by
            rw [(hu _ hk).2]; unfold addChunkGL; rw [clen _ (by omega), ite_eq_right (lt_irrefl _)]
          rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _), Vr, vx,
            cget _ _ (Nat.lt_succ_self _) (by omega), ← ha, vy, hz]
        · rw [ite_eq_right e]
          by_cases c : k < lane.val
          · rw [ite_eq_left c, ite_eq_left (by omega : k < lane.val + 1),
              cget _ _ c (by omega), cget _ _ (by omega) (by omega)]
          · rw [ite_eq_right c, ite_eq_right (by omega : ¬ k < lane.val + 1)]
    · rintro ⟨u, a, lane⟩ ⟨hRl, ha, hle, hn, hu⟩
      dsimp only at hRl ha hle hn hu ⊢
      have hstop : ¬ (lane < R ∧ a < Slice.len input) := by
        rintro ⟨h1, h2⟩
        change lane.val < R.val at h1
        change a.val < (Slice.len input).val at h2
        rw [hL] at h2; omega
      rw [hinner]
      have hres : (if lane < R then
          if a < Slice.len input then do
            let g ← Array.index_usize u lane
            let g1 ← Slice.index_usize input a
            let g2 ← solmath_fields.goldilocks.Goldilocks.add g g1
            let a1 ← Array.update u lane g2
            let lane1 ← lift (core.num.Usize.wrapping_add lane 1#usize)
            let at1 ← lift (core.num.Usize.wrapping_add a 1#usize)
            ok (cont (a1, at1, lane1))
          else ok (done (u, a))
        else ok (done (u, a))) = ok (done (u, a)) := by
        by_cases h1 : lane < R
        · have h2 : ¬ a < Slice.len input := fun h2 => hstop ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      rw [hres]
      have hmn : min R.val (L - at0.val) = lane.val := by
        rw [Nat.min_def] at hn ⊢; split_ifs at hn ⊢ <;> omega
      refine ⟨(u, a), rfl, by change a.val = _; omega, ?_⟩
      have htake : (xs.drop at0.val).take lane.val = (xs.drop at0.val).take R.val := by
        by_cases h1 : lane.val = R.val
        · rw [h1]
        · have haL : a.val = L := by omega
          have hlen : (xs.drop at0.val).length = lane.val := by
            simp [xs, List.length_drop, List.length_map]; omega
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [← htake]; exact hu
  -- Outer absorption loop
  have houter_ok : ∀ (n : ℕ) (st : Array solmath_fields.goldilocks.Goldilocks W) (at0 : Usize) (z : ℕ → FGL),
      at0.val ≤ L → L - at0.val ≤ n * R.val → RepGL st z →
      ∃ out, loop (outerBody input) (st, at0) = .ok out ∧
        RepGL out (absorbGL R.val hR0 permSpec (xs.drop at0.val) z) := by
    intro n
    induction n with
    | zero =>
      intro st at0 z hle hrem hR
      have haL : at0.val = L := by omega
      have hnl : ¬ at0 < Slice.len input := by change ¬ at0.val < (Slice.len input).val; rw [hL]; omega
      refine ⟨st, ?_, ?_⟩
      · rw [loop.eq_1, houter, ite_eq_right hnl, bind_ok]
      · have hnil : xs.drop at0.val = [] := by
          rw [List.drop_eq_nil_iff]; simp [xs, haL, L]
        rw [hnil, absorbGL]; exact hR
    | succ n ih =>
      intro st at0 z hle hrem hR
      by_cases hat : at0.val < L
      · have hlt : at0 < Slice.len input := by change at0.val < (Slice.len input).val; rw [hL]; exact hat
        obtain ⟨⟨st1, at1⟩, h1, hat1, R1⟩ := hchunk st z at0 hR hat
        obtain ⟨st2, h2, R2⟩ := hperm st1 _ R1
        have hdrop : (xs.drop at0.val).drop R.val = xs.drop at1.val := by
          rw [List.drop_drop]
          by_cases hle' : R.val ≤ L - at0.val
          · have ha1 : at1.val = at0.val + R.val := by rw [hat1, Nat.min_eq_left hle']
            congr 1; omega
          · have ha1 : at1.val = L := by rw [hat1, Nat.min_eq_right (by omega)]; omega
            rw [List.drop_eq_nil_iff.mpr (by simp [xs]; omega),
              List.drop_eq_nil_iff.mpr (by simp [xs]; omega)]
        have hne : xs.drop at0.val ≠ [] := by
          intro hnil
          have := List.drop_eq_nil_iff.mp hnil
          simp only [xs, List.length_map] at this; omega
        have hat1_le : at1.val ≤ L := by
          rw [hat1]
          have : min R.val (L - at0.val) ≤ L - at0.val := Nat.min_le_right _ _
          omega
        have hrem1 : L - at1.val ≤ n * R.val := by
          have hn1 : (n + 1) * R.val = n * R.val + R.val := by ring
          by_cases hle' : R.val ≤ L - at0.val
          · have ha1 : at1.val = at0.val + R.val := by rw [hat1, Nat.min_eq_left hle']
            omega
          · have ha1 : at1.val = L := by rw [hat1, Nat.min_eq_right (by omega)]; omega
            omega
        obtain ⟨out, hout, Rout⟩ := ih st2 at1 _ hat1_le hrem1 R2
        refine ⟨out, ?_, ?_⟩
        · have hstep : outerBody input (st, at0) = ok (cont (st2, at1)) := by
            rw [houter, ite_eq_left hlt, h1, bind_ok]
            change Aeneas.Std.bind (permFn st1) (fun st2 => ok (cont (st2, at1))) = _
            rw [h2, bind_ok]
          rw [loop.eq_1, hstep, bind_ok]; exact hout
        · rw [absorbGL_cons R.val hR0 permSpec _ hne, hdrop]; exact Rout
      · have haL : at0.val = L := by omega
        have hnl : ¬ at0 < Slice.len input := by change ¬ at0.val < (Slice.len input).val; rw [hL]; omega
        refine ⟨st, ?_, ?_⟩
        · rw [loop.eq_1, houter, ite_eq_right hnl, bind_ok]
        · have hnil : xs.drop at0.val = [] := by
            rw [List.drop_eq_nil_iff]; simp [xs, haL, L]
          rw [hnil, absorbGL]; exact hR
  -- Initial setup and empty-input branch
  rw [hhash]
  have hR_lt : R.val < W.val := by omega
  have hR1_val : (Std.Usize.wrapping_add R 1#usize).val = R.val + 1 := nextGL hW R hR_lt
  have hR1_lt : (Std.Usize.wrapping_add R 1#usize).val < W.val := by omega
  obtain ⟨lenGL_, hlenGL, hlenGLc, hlenGLv⟩ :=
    Goldilocks.reduce_correct (UScalar.cast .U64 (Slice.len input))
  have hlenF : (lenGL_.val : FGL) = (xs.length : FGL) := by
    rw [hlenGLv, castUsize64GL, hL]; simp [xs, L]
  let st0 := Array.repeat W solmath_fields.goldilocks.Goldilocks.ZERO
  let st1 := Aeneas.Std.Array.set st0 R domain
  let st_init := Aeneas.Std.Array.set st1 (Std.Usize.wrapping_add R 1#usize) lenGL_
  have R1 : RepGL st1 (fun k => if k = R.val then (domain.val : FGL) else 0) :=
    repGL_set (zero_repGL W) R domain hR_lt hd
  have Rinit : RepGL st_init
      (fun k => if k = R.val then (domain.val : FGL) else if k = R.val + 1 then (xs.length : FGL) else 0) := by
    have R' := repGL_set R1 (Std.Usize.wrapping_add R 1#usize) lenGL_ hR1_lt hlenGLc
    intro k hk
    obtain ⟨B, V⟩ := R' k hk
    refine ⟨B, V.trans ?_⟩
    dsimp only; rw [hR1_val, hlenF]
    by_cases h1 : k = R.val + 1
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h0 : k = R.val
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h1]
  have hisEmpty : core.slice.Slice.is_empty input = .ok (decide (L = 0)) := by
    unfold core.slice.Slice.is_empty
    change ok (decide ((Slice.len input).val = 0)) = ok (decide (L = 0))
    rw [hL]
  have hupd0 := updU64W (Array.repeat W solmath_fields.goldilocks.Goldilocks.ZERO) R domain hR_lt
  have himu1 := imuGL (Aeneas.Std.Array.set (Array.repeat W solmath_fields.goldilocks.Goldilocks.ZERO) R domain)
    (Std.Usize.wrapping_add R 1#usize) hR1_lt
  simp only [hupd0, lift, goldilocks_reduce, hlenGL, himu1, hisEmpty, bind_ok]
  let z0 : ℕ → FGL := fun k =>
    if k = R.val then (domain.val : FGL) else if k = R.val + 1 then (xs.length : FGL) else 0
  have hst2 : ∃ st2, (if decide (L = 0) = true then permFn st_init else ok st_init) = .ok st2 ∧
      RepGL st2 (if xs = [] then permSpec z0 else z0) := by
    by_cases hL0 : L = 0
    · have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simp [xs, L, hL0])
      obtain ⟨st2, h2, R2⟩ := hperm st_init z0 Rinit
      exact ⟨st2, by simp [hL0, h2], by simp [hxs, R2]⟩
    · have hxs : xs ≠ [] := by
        intro hnil
        have hlen0 : input.val.length = 0 := by
          have : xs.length = 0 := by rw [hnil]; rfl
          simpa [xs] using this
        exact hL0 hlen0
      exact ⟨st_init, by simp [hL0], by simp [hxs]; exact Rinit⟩
  obtain ⟨st2, h2, R2⟩ := hst2
  dsimp only [st_init, st1, st0] at h2
  have hbound : L - (0#usize).val ≤ L * R.val := by
    change L - 0 ≤ L * R.val
    calc L - 0 = L * 1 := by omega
      _ ≤ L * R.val := Nat.mul_le_mul_left L hR0
  obtain ⟨st3, h3, R3⟩ := houter_ok L st2 0#usize _ (Nat.zero_le _) hbound R2
  obtain ⟨d, hd', Rd⟩ := hdig st3 _ R3
  refine ⟨d, ?_, fun k hk => ?_⟩
  · change (Aeneas.Std.bind (if decide (L = 0) = true then permFn st_init else ok st_init)
      fun st2 => Aeneas.Std.bind (loop (outerBody input) (st2, 0#usize)) fun st3 => digFn st3) = ok d
    dsimp only [st_init, st1, st0]
    rw [h2, bind_ok, h3, bind_ok, hd']
  · obtain ⟨Bk, Vk⟩ := Rd k hk
    refine ⟨Bk, Vk.trans ?_⟩
    change absorbGL R.val hR0 permSpec (xs.drop 0) _ k = hashSpecGL R.val hR0 permSpec domain.val xs k
    simp [hashSpecGL, z0]

/-! ## Goldilocks Poseidon2 arithmetic primitives -/

private theorem pm1_sub_ok :
    ∃ d : U64, (goldilocks.P - 1#u64 : Result U64) = .ok d ∧ d.val = pGL - 1 := by
  refine ⟨⟨BitVec.ofNat 64 (goldilocks.P.val - (1#u64).val)⟩, ?_, ?_⟩
  · change UScalar.sub goldilocks.P 1#u64 = _
    unfold UScalar.sub
    have hlt : ¬ goldilocks.P.val = 0 := by rw [p_val]; omgGL
    simp [hlt]
  · change (BitVec.ofNat 64 (goldilocks.P.val - (1#u64).val)).toNat = pGL - 1
    rw [BitVec.toNat_ofNat, p_val]
    change (pGL - 1) % 2 ^ 64 = pGL - 1
    rw [Nat.mod_eq_of_lt (by omgGL)]

private theorem u64_shr_ok (x : U64) (s : U32) (hs : s.val < 64) :
    ∃ r : U64, (x >>> s : Result U64) = .ok r ∧ r.val = x.val / 2 ^ s.val := by
  refine ⟨⟨x.bv >>> s.val⟩, ?_, ?_⟩
  · change UScalar.shiftRight_UScalar x s = _
    unfold UScalar.shiftRight_UScalar UScalar.shiftRight
    simp [UScalarTy.U64_numBits_eq, hs]
  · change (x.bv >>> s.val).toNat = x.val / 2 ^ s.val
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem pm1_shr_ok (s : U32) (hs : s.val < 64) :
    ∃ c : U64, (do let i ← goldilocks.P - 1#u64; i >>> s) = .ok c ∧ c.val = (pGL - 1) / 2 ^ s.val := by
  obtain ⟨d, hd, hdv⟩ := pm1_sub_ok
  obtain ⟨c, hc, hcv⟩ := u64_shr_ok d s hs
  exact ⟨c, by simp only [hd, Std.bind_tc_ok, hc], by rw [hcv, hdv]⟩

private theorem pm1_shr2_ok : ∃ c : U64, poseidon2.goldilocks.PM1_SHR2 = .ok c ∧ c.val = (pGL - 1) / 4 := by
  unfold poseidon2.goldilocks.PM1_SHR2; rw [goldilocks_P]; exact pm1_shr_ok 2#u32 (by decide)

private theorem pm1_shr3_ok : ∃ c : U64, poseidon2.goldilocks.PM1_SHR3 = .ok c ∧ c.val = (pGL - 1) / 8 := by
  unfold poseidon2.goldilocks.PM1_SHR3; rw [goldilocks_P]; exact pm1_shr_ok 3#u32 (by decide)

private theorem pm1_shr4_ok : ∃ c : U64, poseidon2.goldilocks.PM1_SHR4 = .ok c ∧ c.val = (pGL - 1) / 16 := by
  unfold poseidon2.goldilocks.PM1_SHR4; rw [goldilocks_P]; exact pm1_shr_ok 4#u32 (by decide)

private theorem pm1_shr5_ok : ∃ c : U64, poseidon2.goldilocks.PM1_SHR5 = .ok c ∧ c.val = (pGL - 1) / 32 := by
  unfold poseidon2.goldilocks.PM1_SHR5; rw [goldilocks_P]; exact pm1_shr_ok 5#u32 (by decide)

private theorem wshr_u64_val (x : U64) (s : U32) (hs : s.val < 64) :
    (Std.U64.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  simp only [Std.U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, UScalarTy.U64_numBits_eq]
  change (x.bv >>> (s.val % 64)).toNat = x.val / 2 ^ s.val
  rw [Nat.mod_eq_of_lt hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem and_pow2_sub_one (x : U64) (k : ℕ) (_hk : k ≤ 64) (mask : U64)
    (hm : mask.val = 2 ^ k - 1) :
    (x &&& mask).val = x.val % 2 ^ k := by
  have h1 : (x &&& mask).val = x.val &&& mask.val := by
    change (x.bv &&& mask.bv).toNat = x.bv.toNat &&& mask.bv.toNat
    exact BitVec.toNat_and x.bv mask.bv
  rw [h1, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem wsub_zero_val (x : U64) :
    (core.num.U64.wrapping_sub 0#u64 x).val = (2 ^ 64 - x.val) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_sub_val_eq, size64]
  change (0 + (2 ^ 64 - x.val)) % 2 ^ 64 = _
  rw [Nat.zero_add]

/-- S-box `x^7` over `FGL`. -/
theorem sbox_correct (x : U64) :
    ∃ r, poseidon2.goldilocks.sbox x = .ok r ∧ r.val < pGL ∧ (r.val : FGL) = (x.val : FGL) ^ 7 := by
  obtain ⟨x2, hx2, vx2⟩ := square_lazy_correct x
  obtain ⟨x3, hx3, vx3⟩ := mul_lazy_correct x2 x
  obtain ⟨x6, hx6, vx6⟩ := square_lazy_correct x3
  obtain ⟨x7, hx7, cx7, vx7⟩ := mul_raw_correct x6 x
  refine ⟨x7, ?_, cx7, ?_⟩
  · unfold poseidon2.goldilocks.sbox; simp only [goldilocks_square_lazy, goldilocks_mul_lazy, goldilocks_mul_raw, hx2, hx3, hx6, hx7, bind_ok]
  · rw [vx7, vx6, vx3, vx2]; ring

/-- `div2(x)` computes `x / 2` in `FGL` for canonical `x < pGL`. -/
theorem div2_correct (x : U64) (hx : x.val < pGL) :
    ∃ r, poseidon2.goldilocks.div2 x = .ok r ∧ r.val < pGL ∧ (r.val : FGL) = (2 : FGL)⁻¹ * (x.val : FGL) := by
  unfold poseidon2.goldilocks.div2
  simp only [lift, bind_ok]
  set r := x &&& 1#u64
  set hi := Std.U64.wrapping_shr x 1#u32
  set prod := core.num.U64.wrapping_mul r poseidon2.goldilocks.HALF_P_PLUS_1
  set res := core.num.U64.wrapping_add hi prod
  have hr : r.val = x.val % 2 := and_pow2_sub_one x 1 (by decide) 1#u64 rfl
  have hhi : hi.val = x.val / 2 := by simpa using wshr_u64_val x 1#u32 (by decide)
  have hhalf : poseidon2.goldilocks.HALF_P_PLUS_1.val = (pGL + 1) / 2 := by
    unfold poseidon2.goldilocks.HALF_P_PLUS_1; rfl
  have hprod : prod.val = r.val * ((pGL + 1) / 2) := by
    rw [core.num.U64.wrapping_mul_val_eq, size64, hhalf, Nat.mod_eq_of_lt (by omgGL)]
  have hres : res.val = hi.val + prod.val := by
    rw [core.num.U64.wrapping_add_val_eq, size64, Nat.mod_eq_of_lt (by omgGL)]
  have hcan : res.val < pGL := by omgGL
  have h2eq : 2 * res.val = x.val + (x.val % 2) * pGL := by omgGL
  have h2z : (2 : FGL) * (res.val : FGL) = (x.val : FGL) := by
    have hc := congrArg (fun n : ℕ => (n : FGL)) h2eq
    simp only [Nat.cast_mul, Nat.cast_add, pGL_cast_zero, mul_zero, add_zero] at hc
    exact hc
  have h2ne : (2 : FGL) ≠ 0 := by intro h; have := congrArg ZMod.val h; revert this; decide
  refine ⟨res, rfl, hcan, ?_⟩
  apply mul_left_cancel₀ h2ne
  rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul, h2z]

/-- Unified proof for `div4`, `div8`, `div16`, `div32`, `div2_32`: dividing canonical `x < pGL`
by `2^k` (`2 ≤ k ≤ 32`) via `r = (-x) & (2^k - 1)`, `((x + r) >> k) + r * ((pGL - 1) / 2^k)`. -/
private theorem div_pow2_core (x mask q : U64) (s : U32)
    (hx : x.val < pGL) (_hs_lo : 1 ≤ s.val) (hs_hi : s.val ≤ 32)
    (hmask : mask.val = 2 ^ s.val - 1)
    (hq : q.val = (pGL - 1) / 2 ^ s.val) :
    let i := core.num.U64.wrapping_sub 0#u64 x
    let r := i &&& mask
    let i1 := core.num.U64.wrapping_add x r
    let i2 := Std.U64.wrapping_shr i1 s
    let i4 := core.num.U64.wrapping_mul r q
    let res := core.num.U64.wrapping_add i2 i4
    res.val < pGL ∧ (res.val : FGL) = ((2 ^ s.val : ℕ) : FGL)⁻¹ * (x.val : FGL) := by
  intro i r i1 i2 i4 res
  set M := 2 ^ s.val
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (by positivity)
  have hM_le : M ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hs_hi
  have hM_dvd_2_64 : M ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  have hM_dvd_pm1 : M ∣ (pGL - 1) := by
    have hpm1 : pGL - 1 = 2 ^ 32 * (2 ^ 32 - 1) := rfl
    rw [hpm1]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hs_hi) _
  have hMq : M * q.val = pGL - 1 := by rw [hq]; exact Nat.mul_div_cancel' hM_dvd_pm1
  have hr_val : r.val = (2 ^ 64 - x.val) % M := by
    have h1 : r.val = i.val % M := and_pow2_sub_one i s.val (by omega) mask hmask
    rw [h1, wsub_zero_val, Nat.mod_mod_of_dvd _ hM_dvd_2_64]
  have hr_lt : r.val < M := by rw [hr_val]; exact Nat.mod_lt _ hM_pos
  have hxr_dvd : M ∣ (x.val + r.val) := by
    have h2 : (x.val + (2 ^ 64 - x.val)) % M = 0 := by
      have hxlt : x.val ≤ 2 ^ 64 := by omgGL
      rw [Nat.add_sub_of_le hxlt]
      exact Nat.mod_eq_zero_of_dvd hM_dvd_2_64
    rw [Nat.dvd_iff_mod_eq_zero, hr_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact h2
  have hxr_lt : x.val + r.val < 2 ^ 64 := by omgGL
  have hi1 : i1.val = x.val + r.val := add64 hxr_lt
  have hi2 : i2.val = (x.val + r.val) / M := by rw [wshr_u64_val i1 s (by omega), hi1]
  have hMi2 : M * i2.val = x.val + r.val := by rw [hi2]; exact Nat.mul_div_cancel' hxr_dvd
  have hrq_lt : r.val * q.val < pGL := by
    have h1 : M * (r.val * q.val) = r.val * (M * q.val) := by ring
    rw [hMq] at h1
    have h2 : r.val * (pGL - 1) < M * pGL := by
      have hp0 : 0 < pGL := by unfold pGL; omega
      calc r.val * (pGL - 1) ≤ r.val * pGL := Nat.mul_le_mul_left _ (by omega)
        _ < M * pGL := Nat.mul_lt_mul_of_pos_right hr_lt hp0
    nlinarith
  have hi4 : i4.val = r.val * q.val := mul64 (by omgGL)
  have hMsum : M * (i2.val + i4.val) = x.val + r.val * pGL := by
    have h1 : M * (i2.val + i4.val) = M * i2.val + r.val * (M * q.val) := by rw [hi4]; ring
    rw [hMi2, hMq] at h1
    have hrp : r.val + r.val * (pGL - 1) = r.val * pGL := by
      have hp1 : pGL = (pGL - 1) + 1 := by unfold pGL; omega
      conv_rhs => rw [hp1]
      ring
    omega
  have hsum_lt : i2.val + i4.val < pGL := by
    have h1 : x.val + r.val * pGL < M * pGL := by nlinarith
    nlinarith
  have hres : res.val = i2.val + i4.val := add64 (by omgGL)
  have hcan : res.val < pGL := by omega
  have hMz : ((M : ℕ) : FGL) * (res.val : FGL) = (x.val : FGL) := by
    have hEq : M * res.val = x.val + r.val * pGL := by rw [hres]; exact hMsum
    have hc := congrArg (fun n : ℕ => (n : FGL)) hEq
    simp only [Nat.cast_mul, Nat.cast_add, pGL_cast_zero, mul_zero, add_zero] at hc
    exact hc
  have hMne : ((M : ℕ) : FGL) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff M pGL).mp h0
    have hle : pGL ≤ M := Nat.le_of_dvd hM_pos hdvd
    omgGL
  refine ⟨hcan, ?_⟩
  apply mul_left_cancel₀ hMne
  rw [← mul_assoc, mul_inv_cancel₀ hMne, one_mul, hMz]

theorem div4_correct (x : U64) (hx : x.val < pGL) :
    ∃ r, poseidon2.goldilocks.div4 x = .ok r ∧ r.val < pGL ∧ (r.val : FGL) = (4 : FGL)⁻¹ * (x.val : FGL) := by
  obtain ⟨c, hc, hcv⟩ := pm1_shr2_ok
  have h := div_pow2_core x 3#u64 c 2#u32 hx (by decide) (by decide) rfl hcv
  have hcast : ((2 ^ (2#u32).val : ℕ) : FGL) = 4 := by rfl
  rw [hcast] at h
  unfold poseidon2.goldilocks.div4
  simp only [lift, hc, bind_ok]
  exact ⟨_, rfl, h.1, h.2⟩

theorem div8_correct (x : U64) (hx : x.val < pGL) :
    ∃ r, poseidon2.goldilocks.div8 x = .ok r ∧ r.val < pGL ∧ (r.val : FGL) = (8 : FGL)⁻¹ * (x.val : FGL) := by
  obtain ⟨c, hc, hcv⟩ := pm1_shr3_ok
  have h := div_pow2_core x 7#u64 c 3#u32 hx (by decide) (by decide) rfl hcv
  have hcast : ((2 ^ (3#u32).val : ℕ) : FGL) = 8 := by rfl
  rw [hcast] at h
  unfold poseidon2.goldilocks.div8
  simp only [lift, hc, bind_ok]
  exact ⟨_, rfl, h.1, h.2⟩

theorem div16_correct (x : U64) (hx : x.val < pGL) :
    ∃ r, poseidon2.goldilocks.div16 x = .ok r ∧ r.val < pGL ∧ (r.val : FGL) = (16 : FGL)⁻¹ * (x.val : FGL) := by
  obtain ⟨c, hc, hcv⟩ := pm1_shr4_ok
  have h := div_pow2_core x 15#u64 c 4#u32 hx (by decide) (by decide) rfl hcv
  have hcast : ((2 ^ (4#u32).val : ℕ) : FGL) = 16 := by rfl
  rw [hcast] at h
  unfold poseidon2.goldilocks.div16
  simp only [lift, hc, bind_ok]
  exact ⟨_, rfl, h.1, h.2⟩

theorem div32_correct (x : U64) (hx : x.val < pGL) :
    ∃ r, poseidon2.goldilocks.div32 x = .ok r ∧ r.val < pGL ∧ (r.val : FGL) = (32 : FGL)⁻¹ * (x.val : FGL) := by
  obtain ⟨c, hc, hcv⟩ := pm1_shr5_ok
  have h := div_pow2_core x 31#u64 c 5#u32 hx (by decide) (by decide) rfl hcv
  have hcast : ((2 ^ (5#u32).val : ℕ) : FGL) = 32 := by rfl
  rw [hcast] at h
  unfold poseidon2.goldilocks.div32
  simp only [lift, hc, bind_ok]
  exact ⟨_, rfl, h.1, h.2⟩

theorem div2_32_correct (x : U64) (hx : x.val < pGL) :
    ∃ r, poseidon2.goldilocks.div2_32 x = .ok r ∧ r.val < pGL ∧ (r.val : FGL) = ((2 ^ 32 : ℕ) : FGL)⁻¹ * (x.val : FGL) := by
  have heps : goldilocks.lanes.EPS.val = 2 ^ 32 - 1 := by rw [eps_val]; rfl
  have hq : goldilocks.lanes.EPS.val = (pGL - 1) / 2 ^ 32 := by rw [eps_val]; rfl
  have h := div_pow2_core x goldilocks.lanes.EPS goldilocks.lanes.EPS 32#u32 hx (by decide) (by decide) heps hq
  unfold poseidon2.goldilocks.div2_32
  rw [goldilocks_EPS]
  simp only [lift, bind_ok]
  exact ⟨_, rfl, h.1, h.2⟩

/-! ### Negated columns

The value `pGL` represents zero in a negated column. Subtracting the column
from a canonical lane always gives a canonical result. -/

private theorem neg_weak_correct (a : U64) (ha : a.val < pGL) :
    ∃ r : U64, poseidon2.goldilocks.neg_weak a = .ok r ∧ r.val ≤ pGL ∧
      (r.val : FGL) = -(a.val : FGL) := by
  unfold poseidon2.goldilocks.neg_weak
  rw [goldilocks_P]
  have hd : (core.num.U64.wrapping_sub goldilocks.P a).val = pGL - a.val := by
    rw [wsub, p_val]
    have h1 : pGL + (2 ^ 64 - a.val) = (pGL - a.val) + 2 ^ 64 := by omgGL
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omgGL)]
  refine ⟨_, rfl, by rw [hd]; omega, ?_⟩
  rw [hd]
  have hadd : (pGL - a.val) + a.val = pGL := by omega
  have hc : (((pGL - a.val : ℕ) : FGL)) + (a.val : FGL) = (pGL : FGL) := by
    rw [← Nat.cast_add, hadd]
  rw [pGL_cast_zero] at hc
  linear_combination hc

/-- `block4` computes the 4×4 circulant MDS matrix `[2 3 1 1; 1 2 3 1; 1 1 2 3; 3 1 1 2]`. -/
theorem block4_correct (a b c d : U64) (ha : a.val < pGL) (hb : b.val < pGL) (hc : c.val < pGL) (hd : d.val < pGL) :
    ∃ out : Array U64 4#usize, poseidon2.goldilocks.block4 a b c d = .ok out ∧
      (∀ k < 4, laneGL out k < pGL) ∧
      (laneGL out 0 : FGL) = 2 * (a.val : FGL) + 3 * (b.val : FGL) + (c.val : FGL) + (d.val : FGL) ∧
      (laneGL out 1 : FGL) = (a.val : FGL) + 2 * (b.val : FGL) + 3 * (c.val : FGL) + (d.val : FGL) ∧
      (laneGL out 2 : FGL) = (a.val : FGL) + (b.val : FGL) + 2 * (c.val : FGL) + 3 * (d.val : FGL) ∧
      (laneGL out 3 : FGL) = 3 * (a.val : FGL) + (b.val : FGL) + (c.val : FGL) + 2 * (d.val : FGL) := by
  obtain ⟨nb, hnb, cnb, vnb⟩ := neg_weak_correct b hb
  obtain ⟨nd, hnd, cnd, vnd⟩ := neg_weak_correct d hd
  obtain ⟨t01, h01, c01, v01⟩ := sub_raw_right a nb ha cnb
  obtain ⟨t23, h23, c23, v23⟩ := sub_raw_right c nd hc cnd
  obtain ⟨n23, hn23, cn23, vn23⟩ := neg_weak_correct t23 c23
  obtain ⟨t0123, h0123, c0123, v0123⟩ := sub_raw_right t01 n23 c01 cn23
  obtain ⟨u, hu, cu, vu⟩ := sub_raw_right t0123 nb c0123 cnb
  obtain ⟨v, hv, cv, vv⟩ := sub_raw_right t0123 nd c0123 cnd
  obtain ⟨nc, hnc, cnc, vnc⟩ := neg_weak_correct c hc
  obtain ⟨na, hna, cna, vna⟩ := neg_weak_correct a ha
  obtain ⟨cc, hcc, ccc, _, vcc⟩ := sub_raw_bounded nc c cnc hc.le
  obtain ⟨aa, haa, caa, _, vaa⟩ := sub_raw_bounded na a cna ha.le
  obtain ⟨n01, hn01, cn01, vn01⟩ := neg_weak_correct t01 c01
  obtain ⟨o0, ho0, co0, vo0⟩ := sub_raw_right u n01 cu cn01
  obtain ⟨o1, ho1, co1, vo1⟩ := sub_raw_right u cc cu ccc
  obtain ⟨o2, ho2, co2, vo2⟩ := sub_raw_right v n23 cv cn23
  obtain ⟨o3, ho3, co3, vo3⟩ := sub_raw_right v aa cv caa
  refine ⟨Array.make 4#usize [o0, o1, o2, o3], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold poseidon2.goldilocks.block4
    simp only [goldilocks_sub_raw, hnb, hnd, h01, h23, hn23, h0123, hu, hv, hnc, hna, hcc, haa,
      hn01, ho0, ho1, ho2, ho3, bind_ok]
  · intro k hk; interval_cases k
    · exact co0
    · exact co1
    · exact co2
    · exact co3
  · change (o0.val : FGL) = _; rw [vo0, vu, vn01, v0123, vn23, v01, v23, vnb, vnd]; ring
  · change (o1.val : FGL) = _; rw [vo1, vu, vcc, vnc, v0123, vn23, v01, v23, vnb, vnd]; ring
  · change (o2.val : FGL) = _; rw [vo2, vv, v0123, vn23, v01, v23, vnb, vnd]; ring
  · change (o3.val : FGL) = _; rw [vo3, vv, vaa, vna, v0123, vn23, v01, v23, vnb, vnd]; ring

private theorem array_all_lt_pGL {W : Usize} (a : Array U64 W)
    (h : a.val.all (fun x => decide (x.val < pGL)) = true) :
    ∀ k < W.val, laneGL a k < pGL := by
  intro k hk
  have hk' : k < a.val.length := by rw [lenGL]; exact hk
  dsimp only [laneGL]
  rw [List.getD_eq_getElem _ _ hk']
  have hall := List.all_eq_true.mp h (a.val[k]'hk') (List.getElem_mem hk')
  exact of_decide_eq_true hall

private theorem array2_all_lt_pGL {R W : Usize} (a : Array (Array U64 W) R)
    (h : a.val.all (fun row => row.val.all (fun x => decide (x.val < pGL))) = true) :
    ∀ r < R.val, ∀ k < W.val, laneGL (a.val.getD r (Array.repeat W 0#u64)) k < pGL := by
  intro r hr k hk
  have hr' : r < a.val.length := by rw [lenGL]; exact hr
  rw [List.getD_eq_getElem _ _ hr']
  have hrow := List.all_eq_true.mp h (a.val[r]'hr') (List.getElem_mem hr')
  exact array_all_lt_pGL _ hrow k hk

/-! ## Generic `permute` loop helpers (copy-in, `full_round_loop`, `neg_sum_rest`, `partial_loop`, copy-out) -/

private theorem full_round_loop_generic {W : Usize} (hW : W.val < 100)
    (body : Array U64 W → Array U64 W → Usize → Result (ControlFlow (Array U64 W × Usize) (Array U64 W)))
    (hbody : ∀ rc s i, body rc s i =
      if i < W then do
        let i1 ← Array.index_usize s i
        let i2 ← Array.index_usize rc i
        let i3 ← goldilocks.lanes.add_raw i1 i2
        let i4 ← poseidon2.goldilocks.sbox i3
        let a ← Array.update s i i4
        let i5 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (a, i5))
      else ok (done s))
    (s rc : Array U64 W) (z : ℕ → FGL)
    (hs : RepGL s z) (hrc : ∀ k < W.val, laneGL rc k < pGL) :
    ∃ s1, loop (fun (u, i) => body rc u i) (s, 0#usize) = .ok s1 ∧
      RepGL s1 (fun k => (z k + (laneGL rc k : FGL)) ^ 7) := by
  refine loop_spec (fun (u, i) => body rc u i)
    (fun n x => x.2.val + n = W.val ∧
      (∀ k < x.2.val, laneGL x.1 k < pGL ∧ (laneGL x.1 k : FGL) = (z k + (laneGL rc k : FGL)) ^ 7) ∧
      (∀ k, x.2.val ≤ k → k < W.val → laneGL x.1 k = laneGL s k))
    (fun t => RepGL t (fun k => (z k + (laneGL rc k : FGL)) ^ 7)) ?_ ?_ W.val (s, 0#usize)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  · rintro n ⟨u, i⟩ ⟨hn, hd, hr⟩
    dsimp only at hn hd hr ⊢
    have hi : i.val < W.val := by omega
    have hlt : i < W := hi
    obtain ⟨v1, e1, hv1⟩ := idxGL u i hi
    obtain ⟨v2, e2, hv2⟩ := idxGL rc i hi
    have hv1_eq : v1.val = laneGL s i.val := hv1.trans (hr i.val (le_refl _) hi)
    have h1c : v1.val < pGL := by rw [hv1_eq]; exact (hs i.val hi).1
    have h2c : v2.val < pGL := by rw [hv2]; exact hrc i.val hi
    obtain ⟨v3, e3, _, hv3⟩ := add_raw_correct v1 v2 h1c h2c
    obtain ⟨v4, e4, c4, hv4⟩ := sbox_correct v3
    obtain ⟨u', eu, hu'⟩ := updGL u i v4 hi
    rw [hbody]
    simp only [hlt, ↓reduceIte, e1, e2, e3, e4, eu, lift, bind_ok]
    have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := nextGL hW i hi
    refine ⟨_, rfl, by dsimp only; omega, ?_, ?_⟩
    · intro k hk; dsimp only at hk ⊢; rw [hu']
      by_cases hki : k = i.val
      · subst k; rw [ite_eq_left rfl]
        exact ⟨c4, by rw [hv4, hv3, hv1_eq, hv2, (hs i.val hi).2]⟩
      · rw [ite_eq_right hki]; exact hd k (by omega)
    · intro k hk1 hk2; dsimp only at hk1 ⊢; rw [hu', ite_eq_right (by omega)]; exact hr k (by omega) hk2
  · rintro ⟨u, i⟩ ⟨hn, hd, _⟩
    dsimp only at hn hd ⊢
    have hnl : ¬ i < W := by change ¬ i.val < W.val; omega
    rw [hbody, ite_eq_right hnl]
    exact ⟨u, rfl, fun k hk => hd k (by omega)⟩

private theorem sum_rest_generic {W : Usize} (hW : W.val ≤ 16) (hWpos : 1 ≤ W.val)
    (body : Array U64 W → U64 → Usize → Result (ControlFlow (U64 × Usize) U64))
    (hbody : ∀ s nr i, body s nr i =
      if i < W then do
        let v ← Array.index_usize s i
        let nr1 ← goldilocks.lanes.sub_raw nr v
        let i1 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (nr1, i1))
      else ok (done nr))
    (s : Array U64 W) (z : ℕ → FGL) (hs : RepGL s z) :
    ∃ rest, loop (fun (a, i) => body s a i) (0#u64, 1#usize) = .ok rest ∧
      rest.val < pGL ∧ (rest.val : FGL) = -(∑ j ∈ Finset.Ico 1 W.val, z j) := by
  refine loop_spec (fun (a, i) => body s a i)
    (fun n x => 1 ≤ x.2.val ∧ x.2.val + n = W.val ∧ x.1.val < pGL ∧
      (x.1.val : FGL) = -(∑ j ∈ Finset.Ico 1 x.2.val, z j))
    (fun r => r.val < pGL ∧ (r.val : FGL) = -(∑ j ∈ Finset.Ico 1 W.val, z j))
    ?_ ?_ (W.val - 1) (0#u64, 1#usize)
    ⟨le_rfl, by change 1 + (W.val - 1) = W.val; omega, pGL_pos,
      by change ((0 : ℕ) : FGL) = -(∑ j ∈ Finset.Ico 1 1, z j); simp⟩
  · rintro n ⟨r, i⟩ ⟨h1, hn, hc, hv⟩
    dsimp only at h1 hn hc hv ⊢
    have hi : i.val < W.val := by omega
    have hlt : i < W := hi
    obtain ⟨v, ev, dv⟩ := idxGL s i hi
    obtain ⟨t, et, ct, vt⟩ := sub_raw_correct r v hc (by rw [dv]; exact (hs i.val hi).1)
    rw [hbody]
    simp only [hlt, ↓reduceIte, ev, et, lift, bind_ok]
    have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := nextGL (by omega) i hi
    refine ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, ct, ?_⟩
    dsimp only
    rw [his, Finset.sum_Ico_succ_top h1, vt, hv, dv, (hs i.val hi).2]
    ring
  · rintro ⟨r, i⟩ ⟨_, hn, hc, hv⟩
    dsimp only at hn hc hv ⊢
    have hnl : ¬ i < W := by change ¬ i.val < W.val; omega
    have heq : i.val = W.val := by omega
    rw [hbody, ite_eq_right hnl]
    exact ⟨r, rfl, hc, by rwa [← heq]⟩

private theorem copy_loop_generic {W : Usize} (hW : W.val < 100)
    (body : Array U64 W → Array U64 W → Usize → Result (ControlFlow (Array U64 W × Usize) (Array U64 W)))
    (hbody : ∀ src dst i, body src dst i =
      if i < W then do
        let g ← Array.index_usize src i
        let a ← Array.update dst i g
        let i1 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (a, i1))
      else ok (done dst))
    (src dst : Array U64 W) (z : ℕ → FGL) (hsrc : RepGL src z) :
    ∃ out, loop (fun (u, i) => body src u i) (dst, 0#usize) = .ok out ∧ RepGL out z := by
  refine loop_spec (fun (u, i) => body src u i)
    (fun n x => x.2.val + n = W.val ∧ ∀ k < x.2.val, laneGL x.1 k = laneGL src k)
    (fun t => RepGL t z) ?_ ?_ W.val (dst, 0#usize)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro n ⟨u, i⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hi : i.val < W.val := by omega
    have hlt : i < W := hi
    obtain ⟨g, eg, hg⟩ := idxGL src i hi
    obtain ⟨u', eu, hu'⟩ := updGL u i g hi
    rw [hbody]
    simp only [hlt, ↓reduceIte, eg, eu, lift, bind_ok]
    have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := nextGL hW i hi
    refine ⟨_, rfl, by dsimp only; omega, ?_⟩
    intro k hk; dsimp only at hk ⊢; rw [hu']
    by_cases hki : k = i.val
    · subst hki; rw [ite_eq_left rfl, hg]
    · rw [ite_eq_right hki]; exact hd k (by omega)
  · rintro ⟨u, i⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hnl : ¬ i < W := by change ¬ i.val < W.val; omega
    rw [hbody, ite_eq_right hnl]
    exact ⟨u, rfl, fun k hk => by rw [hd k (by omega)]; exact hsrc k hk⟩


private theorem copy_reduce_loop_generic {W : Usize} (hW : W.val < 100)
    (body : Array U64 W → Array solmath_fields.goldilocks.Goldilocks W → Usize →
      Result (ControlFlow (Array solmath_fields.goldilocks.Goldilocks W × Usize)
        (Array solmath_fields.goldilocks.Goldilocks W)))
    (hbody : ∀ src dst i, body src dst i =
      if i < W then do
        let i1 ← Array.index_usize src i
        let g ← solmath_fields.goldilocks.Goldilocks.from_canonical i1
        let a ← Array.update dst i g
        let i2 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (a, i2))
      else ok (done dst))
    (src : Array U64 W) (dst : Array solmath_fields.goldilocks.Goldilocks W) (z : ℕ → FGL) (hsrc : RepGL src z) :
    ∃ out, loop (fun (u, i) => body src u i) (dst, 0#usize) = .ok out ∧ RepGL out z := by
  refine loop_spec (fun (u, i) => body src u i)
    (fun n x => x.2.val + n = W.val ∧ ∀ k < x.2.val, laneGL x.1 k < pGL ∧ (laneGL x.1 k : FGL) = z k)
    (fun t => RepGL t z) ?_ ?_ W.val (dst, 0#usize)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro n ⟨u, i⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hi : i.val < W.val := by omega
    have hlt : i < W := hi
    obtain ⟨v, ev, hv⟩ := idxGL src i hi
    obtain ⟨g, eg, cg, vg⟩ := Goldilocks.from_canonical_correct v (by rw [hv]; exact (hsrc i.val hi).1)
    obtain ⟨u', eu, hu'⟩ := updGL u i g hi
    rw [hbody]
    simp only [hlt, ↓reduceIte, ev, goldilocks_from_canonical, eg, eu, lift, bind_ok]
    have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := nextGL hW i hi
    refine ⟨_, rfl, by dsimp only; omega, ?_⟩
    intro k hk; dsimp only at hk ⊢; rw [hu']
    by_cases hki : k = i.val
    · subst hki; rw [ite_eq_left rfl]; exact ⟨cg, by rw [vg, hv, (hsrc i.val hi).2]⟩
    · rw [ite_eq_right hki]; exact hd k (by omega)
  · rintro ⟨u, i⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hnl : ¬ i < W := by change ¬ i.val < W.val; omega
    rw [hbody, ite_eq_right hnl]
    exact ⟨u, rfl, fun k hk => hd k (by omega)⟩

private theorem compress_load_generic {W : Usize} (hW : 8 ≤ W.val) (hW100 : W.val < 100)
    (body : Array solmath_fields.goldilocks.Goldilocks 4#usize → Array solmath_fields.goldilocks.Goldilocks 4#usize →
      Array solmath_fields.goldilocks.Goldilocks W → Usize →
      Result (ControlFlow (Array solmath_fields.goldilocks.Goldilocks W × Usize) (Array solmath_fields.goldilocks.Goldilocks W)))
    (hbody : ∀ left right st i, body left right st i =
      if i < 4#usize then do
        let g ← Array.index_usize left i
        let st1 ← Array.update st i g
        let g1 ← Array.index_usize right i
        let i1 ← lift (core.num.Usize.wrapping_add i 4#usize)
        let a ← Array.update st1 i1 g1
        let i2 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (a, i2))
      else ok (done st))
    (left right : Array solmath_fields.goldilocks.Goldilocks 4#usize)
    (hl : ∀ k < 4, laneGL left k < pGL) (hr : ∀ k < 4, laneGL right k < pGL) :
    ∃ st1, loop (fun (st, i) => body left right st i) (Array.repeat W solmath_fields.goldilocks.Goldilocks.ZERO, 0#usize) = .ok st1 ∧
      RepGL st1 (fun k => if k < 4 then (laneGL left k : FGL) else if k < 8 then (laneGL right (k - 4) : FGL) else 0) := by
  refine loop_spec (fun (st, i) => body left right st i)
    (fun n x => x.2.val + n = 4 ∧
      RepGL x.1 (fun k => if k < x.2.val then (laneGL left k : FGL)
        else if 4 ≤ k ∧ k < 4 + x.2.val then (laneGL right (k - 4) : FGL) else 0))
    (fun st => RepGL st (fun k => if k < 4 then (laneGL left k : FGL)
      else if k < 8 then (laneGL right (k - 4) : FGL) else 0))
    ?_ ?_ 4 (Array.repeat W solmath_fields.goldilocks.Goldilocks.ZERO, 0#usize)
    ⟨rfl, by
      intro k hk
      obtain ⟨B, V⟩ := zero_repGL W k hk
      refine ⟨B, V.trans ?_⟩
      change (0 : FGL) = if k < 0 then _ else if 4 ≤ k ∧ k < 4 + 0 then _ else 0
      simp⟩
  · rintro n ⟨st, i⟩ ⟨hn, hrep⟩
    dsimp only at hn hrep ⊢
    have hi : i.val < 4 := by omega
    have hlt : i < 4#usize := hi
    obtain ⟨g, eg, hg⟩ := idxGL left i hi
    obtain ⟨st1, e1, hst1⟩ := updGL st i g (by omega)
    obtain ⟨g1, eg1, hg1⟩ := idxGL right i hi
    have hi4 : (core.num.Usize.wrapping_add i 4#usize).val = i.val + 4 := addU (by change i.val + 4 < _; omega)
    obtain ⟨st2, e2, hst2⟩ := updGL st1 (core.num.Usize.wrapping_add i 4#usize) g1 (by omega)
    have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := nextGL hW100 i (by omega)
    rw [hbody]
    simp only [hlt, ↓reduceIte, eg, e1, eg1, e2, lift, bind_ok]
    refine ⟨_, rfl, by dsimp only; omega, ?_⟩
    intro k hk; dsimp only; rw [his, hst2, hi4, hst1]
    by_cases h1 : k = i.val + 4
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ i.val + 4 < i.val + 1),
        ite_eq_left (by omega : 4 ≤ i.val + 4 ∧ i.val + 4 < 4 + (i.val + 1)),
        Nat.add_sub_cancel, hg1]
      exact ⟨hr i.val hi, rfl⟩
    · rw [ite_eq_right h1]
      by_cases h0 : k = i.val
      · subst h0
        rw [ite_eq_left rfl, ite_eq_left (by omega : i.val < i.val + 1), hg]
        exact ⟨hl i.val hi, rfl⟩
      · rw [ite_eq_right h0]
        obtain ⟨B, V⟩ := hrep k hk
        refine ⟨B, V.trans ?_⟩
        dsimp only
        by_cases c1 : k < i.val
        · rw [ite_eq_left c1, ite_eq_left (by omega : k < i.val + 1)]
        · rw [ite_eq_right c1, ite_eq_right (by omega : ¬ k < i.val + 1)]
          by_cases c2 : 4 ≤ k ∧ k < 4 + i.val
          · rw [ite_eq_left c2, ite_eq_left (by omega : 4 ≤ k ∧ k < 4 + (i.val + 1))]
          · rw [ite_eq_right c2, ite_eq_right (by omega : ¬ (4 ≤ k ∧ k < 4 + (i.val + 1)))]
  · rintro ⟨st, i⟩ ⟨hn, hrep⟩
    dsimp only at hn hrep ⊢
    have hi4 : i.val = 4 := by omega
    have hnl : ¬ i < 4#usize := by change ¬ i.val < 4; omega
    rw [hbody, ite_eq_right hnl]
    refine ⟨st, rfl, fun k hk => ?_⟩
    obtain ⟨B, V⟩ := hrep k hk
    refine ⟨B, V.trans ?_⟩
    dsimp only
    rw [hi4]
    by_cases h1 : k < 4
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : k < 8
      · rw [ite_eq_left (by omega : 4 ≤ k ∧ k < 4 + 4), ite_eq_left h2]
      · rw [ite_eq_right (by omega : ¬ (4 ≤ k ∧ k < 4 + 4)), ite_eq_right h2]

/-! ## Width 8 (`goldilocks::poseidon2::w8`) -/

/-- Plonky3 0.8.0 width-8 Goldilocks internal diagonal vector `V` (`M_I = J + Diag(V)`). -/
noncomputable def diag8 : ℕ → FGL
  | 0 => -2
  | 1 => 1
  | 2 => 2
  | 3 => (2 : FGL)⁻¹
  | 4 => 3
  | 5 => -(2 : FGL)⁻¹
  | 6 => -3
  | 7 => -4
  | _ => 0

def initC8 (r k : ℕ) : FGL := (laneGL (poseidon2.goldilocks.w8.INITIAL.val.getD r (Array.repeat 8#usize 0#u64)) k : FGL)
def finC8 (r k : ℕ) : FGL := (laneGL (poseidon2.goldilocks.w8.FINAL.val.getD r (Array.repeat 8#usize 0#u64)) k : FGL)
def intC8 (r : ℕ) : FGL := (laneGL poseidon2.goldilocks.w8.INTERNAL r : FGL)

/-- Mathematical width-8 Goldilocks Poseidon2 permutation. -/
noncomputable def perm8Spec : (ℕ → FGL) → ℕ → FGL :=
  permutationGL 2 initC8 finC8 intC8 diag8

private theorem w8_initial_lt : ∀ r < 4, ∀ k < 8,
    laneGL (poseidon2.goldilocks.w8.INITIAL.val.getD r (Array.repeat 8#usize 0#u64)) k < pGL :=
  array2_all_lt_pGL poseidon2.goldilocks.w8.INITIAL (by unfold poseidon2.goldilocks.w8.INITIAL; decide)

private theorem w8_final_lt : ∀ r < 4, ∀ k < 8,
    laneGL (poseidon2.goldilocks.w8.FINAL.val.getD r (Array.repeat 8#usize 0#u64)) k < pGL :=
  array2_all_lt_pGL poseidon2.goldilocks.w8.FINAL (by unfold poseidon2.goldilocks.w8.FINAL; decide)

private theorem w8_internal_lt : ∀ r < 22, laneGL poseidon2.goldilocks.w8.INTERNAL r < pGL :=
  array_all_lt_pGL poseidon2.goldilocks.w8.INTERNAL (by unfold poseidon2.goldilocks.w8.INTERNAL; decide)

private theorem w8_ext_linear_correct (s : Array U64 8#usize) (z : ℕ → FGL) (hs : RepGL s z) :
    ∃ out, poseidon2.goldilocks.w8.ext_linear s = .ok out ∧ RepGL out (externalLayerGL 2 z) := by
  obtain ⟨x0, e0, v0⟩ := idxGL_n s 0#usize 0 rfl (by decide)
  obtain ⟨x1, e1, v1⟩ := idxGL_n s 1#usize 1 rfl (by decide)
  obtain ⟨x2, e2, v2⟩ := idxGL_n s 2#usize 2 rfl (by decide)
  obtain ⟨x3, e3, v3⟩ := idxGL_n s 3#usize 3 rfl (by decide)
  obtain ⟨x4, e4, v4⟩ := idxGL_n s 4#usize 4 rfl (by decide)
  obtain ⟨x5, e5, v5⟩ := idxGL_n s 5#usize 5 rfl (by decide)
  obtain ⟨x6, e6, v6⟩ := idxGL_n s 6#usize 6 rfl (by decide)
  obtain ⟨x7, e7, v7⟩ := idxGL_n s 7#usize 7 rfl (by decide)
  obtain ⟨b0, hb0, cb0, vb00, vb01, vb02, vb03⟩ := block4_correct x0 x1 x2 x3
    (by rw [v0]; exact (hs 0 (by decide)).1) (by rw [v1]; exact (hs 1 (by decide)).1)
    (by rw [v2]; exact (hs 2 (by decide)).1) (by rw [v3]; exact (hs 3 (by decide)).1)
  obtain ⟨b1, hb1, cb1, vb10, vb11, vb12, vb13⟩ := block4_correct x4 x5 x6 x7
    (by rw [v4]; exact (hs 4 (by decide)).1) (by rw [v5]; exact (hs 5 (by decide)).1)
    (by rw [v6]; exact (hs 6 (by decide)).1) (by rw [v7]; exact (hs 7 (by decide)).1)
  obtain ⟨b00, eb00, db00⟩ := idxGL_n b0 0#usize 0 rfl (by decide)
  obtain ⟨b10, eb10, db10⟩ := idxGL_n b1 0#usize 0 rfl (by decide)
  obtain ⟨n0, hn0, cn0, vn0⟩ := neg_weak_correct b00 (by rw [db00]; exact cb0 0 (by decide))
  obtain ⟨sum0, hsum0, csum0, _, vsum0⟩ := sub_raw_bounded n0 b10 cn0 (by rw [db10]; exact (cb1 0 (by decide)).le)
  obtain ⟨o0, ho0, co0, vo0⟩ := sub_raw_right b00 sum0 (by rw [db00]; exact cb0 0 (by decide)) csum0
  obtain ⟨s1, hs1, ls1⟩ := updGL_n s 0#usize 0 o0 rfl (by decide)
  obtain ⟨o4, ho4, co4, vo4⟩ := sub_raw_right b10 sum0 (by rw [db10]; exact cb1 0 (by decide)) csum0
  obtain ⟨s2, hs2, ls2⟩ := updGL_n s1 4#usize 4 o4 rfl (by decide)
  obtain ⟨b01, eb01, db01⟩ := idxGL_n b0 1#usize 1 rfl (by decide)
  obtain ⟨b11, eb11, db11⟩ := idxGL_n b1 1#usize 1 rfl (by decide)
  obtain ⟨n1, hn1, cn1, vn1⟩ := neg_weak_correct b01 (by rw [db01]; exact cb0 1 (by decide))
  obtain ⟨sum1, hsum1, csum1, _, vsum1⟩ := sub_raw_bounded n1 b11 cn1 (by rw [db11]; exact (cb1 1 (by decide)).le)
  obtain ⟨o1, ho1, co1, vo1⟩ := sub_raw_right b01 sum1 (by rw [db01]; exact cb0 1 (by decide)) csum1
  obtain ⟨s3, hs3, ls3⟩ := updGL_n s2 1#usize 1 o1 rfl (by decide)
  obtain ⟨o5, ho5, co5, vo5⟩ := sub_raw_right b11 sum1 (by rw [db11]; exact cb1 1 (by decide)) csum1
  obtain ⟨s4, hs4, ls4⟩ := updGL_n s3 5#usize 5 o5 rfl (by decide)
  obtain ⟨b02, eb02, db02⟩ := idxGL_n b0 2#usize 2 rfl (by decide)
  obtain ⟨b12, eb12, db12⟩ := idxGL_n b1 2#usize 2 rfl (by decide)
  obtain ⟨n2, hn2, cn2, vn2⟩ := neg_weak_correct b02 (by rw [db02]; exact cb0 2 (by decide))
  obtain ⟨sum2, hsum2, csum2, _, vsum2⟩ := sub_raw_bounded n2 b12 cn2 (by rw [db12]; exact (cb1 2 (by decide)).le)
  obtain ⟨o2, ho2, co2, vo2⟩ := sub_raw_right b02 sum2 (by rw [db02]; exact cb0 2 (by decide)) csum2
  obtain ⟨s5, hs5, ls5⟩ := updGL_n s4 2#usize 2 o2 rfl (by decide)
  obtain ⟨o6, ho6, co6, vo6⟩ := sub_raw_right b12 sum2 (by rw [db12]; exact cb1 2 (by decide)) csum2
  obtain ⟨s6, hs6, ls6⟩ := updGL_n s5 6#usize 6 o6 rfl (by decide)
  obtain ⟨b03, eb03, db03⟩ := idxGL_n b0 3#usize 3 rfl (by decide)
  obtain ⟨b13, eb13, db13⟩ := idxGL_n b1 3#usize 3 rfl (by decide)
  obtain ⟨n3, hn3, cn3, vn3⟩ := neg_weak_correct b03 (by rw [db03]; exact cb0 3 (by decide))
  obtain ⟨sum3, hsum3, csum3, _, vsum3⟩ := sub_raw_bounded n3 b13 cn3 (by rw [db13]; exact (cb1 3 (by decide)).le)
  obtain ⟨o3, ho3, co3, vo3⟩ := sub_raw_right b03 sum3 (by rw [db03]; exact cb0 3 (by decide)) csum3
  obtain ⟨s7, hs7, ls7⟩ := updGL_n s6 3#usize 3 o3 rfl (by decide)
  obtain ⟨o7, ho7, co7, vo7⟩ := sub_raw_right b13 sum3 (by rw [db13]; exact cb1 3 (by decide)) csum3
  obtain ⟨s8, hs8, ls8⟩ := updGL_n s7 7#usize 7 o7 rfl (by decide)
  refine ⟨s8, ?_, ?_⟩
  · unfold poseidon2.goldilocks.w8.ext_linear
    simp only [goldilocks_sub_raw, e0, e1, e2, e3, e4, e5, e6, e7, hb0, hb1,
      eb00, eb10, hn0, hsum0, ho0, hs1, ho4, hs2,
      eb01, eb11, hn1, hsum1, ho1, hs3, ho5, hs4,
      eb02, eb12, hn2, hsum2, ho2, hs5, ho6, hs6,
      eb03, eb13, hn3, hsum3, ho3, hs7, ho7, hs8, bind_ok]
  · intro k hk
    have hz : ∀ j < 8, (laneGL s j : FGL) = z j := fun j hj => (hs j hj).2
    have h0 := hz 0 (by decide); have h1 := hz 1 (by decide); have h2 := hz 2 (by decide); have h3 := hz 3 (by decide)
    have h4 := hz 4 (by decide); have h5 := hz 5 (by decide); have h6 := hz 6 (by decide); have h7 := hz 7 (by decide)
    rw [v0, h0, v1, h1, v2, h2, v3, h3] at vb00 vb01 vb02 vb03
    rw [v4, h4, v5, h5, v6, h6, v7, h7] at vb10 vb11 vb12 vb13
    have hk8 : k < 8 := hk
    interval_cases k
    · simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, show (0 : ℕ) ≠ 7 by decide, show (0 : ℕ) ≠ 3 by decide,
        show (0 : ℕ) ≠ 6 by decide, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 5 by decide, show (0 : ℕ) ≠ 1 by decide,
        show (0 : ℕ) ≠ 4 by decide, ↓reduceIte]
      refine ⟨co0, ?_⟩
      rw [vo0, vsum0, vn0, db00, db10, vb00, vb10]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, show (1 : ℕ) ≠ 7 by decide, show (1 : ℕ) ≠ 3 by decide,
        show (1 : ℕ) ≠ 6 by decide, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 5 by decide, ↓reduceIte]
      refine ⟨co1, ?_⟩
      rw [vo1, vsum1, vn1, db01, db11, vb01, vb11]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, show (2 : ℕ) ≠ 7 by decide, show (2 : ℕ) ≠ 3 by decide,
        show (2 : ℕ) ≠ 6 by decide, ↓reduceIte]
      refine ⟨co2, ?_⟩
      rw [vo2, vsum2, vn2, db02, db12, vb02, vb12]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, show (3 : ℕ) ≠ 7 by decide, ↓reduceIte]
      refine ⟨co3, ?_⟩
      rw [vo3, vsum3, vn3, db03, db13, vb03, vb13]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, show (4 : ℕ) ≠ 7 by decide, show (4 : ℕ) ≠ 3 by decide,
        show (4 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 1 by decide,
        ↓reduceIte]
      refine ⟨co4, ?_⟩
      rw [vo4, vsum0, vn0, db00, db10, vb00, vb10]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, show (5 : ℕ) ≠ 7 by decide, show (5 : ℕ) ≠ 3 by decide,
        show (5 : ℕ) ≠ 6 by decide, show (5 : ℕ) ≠ 2 by decide, ↓reduceIte]
      refine ⟨co5, ?_⟩
      rw [vo5, vsum1, vn1, db01, db11, vb01, vb11]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, show (6 : ℕ) ≠ 7 by decide, show (6 : ℕ) ≠ 3 by decide,
        ↓reduceIte]
      refine ⟨co6, ?_⟩
      rw [vo6, vsum2, vn2, db02, db12, vb02, vb12]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls8, ↓reduceIte]
      refine ⟨co7, ?_⟩
      rw [vo7, vsum3, vn3, db03, db13, vb03, vb13]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring

private theorem w8_full_round_correct (s rc : Array U64 8#usize) (z : ℕ → FGL)
    (hs : RepGL s z) (hrc : ∀ k < 8, laneGL rc k < pGL) :
    ∃ out, poseidon2.goldilocks.w8.full_round s rc = .ok out ∧
      RepGL out (fullRoundGL 2 (fun k => (laneGL rc k : FGL)) z) := by
  obtain ⟨s1, hs1, hrep1⟩ := full_round_loop_generic (W := 8#usize) (by decide)
    poseidon2.goldilocks.w8.full_round_loop.body
    (fun rc s i => by unfold poseidon2.goldilocks.w8.full_round_loop.body poseidon2.goldilocks.w8.WIDTH; rw [goldilocks_add_raw])
    s rc z hs hrc
  obtain ⟨s2, hs2, hrep2⟩ := w8_ext_linear_correct s1 _ hrep1
  exact ⟨s2, by unfold poseidon2.goldilocks.w8.full_round poseidon2.goldilocks.w8.full_round_loop; simp only [hs1, hs2, bind_ok], hrep2⟩

private theorem w8_partial_step_correct (s : Array U64 8#usize) (rest rc : U64) (z : ℕ → FGL)
    (hs : RepGL s z) (hrc : rc.val < pGL)
    (hrest_c : rest.val < pGL) (hrest_v : (rest.val : FGL) = -(∑ j ∈ Finset.Ico 1 8, z j)) :
    ∃ (rest' : U64) (s' : Array U64 8#usize),
      poseidon2.goldilocks.w8.partial_step s rest rc = .ok (rest', s') ∧
      RepGL s' (partialRoundGL 8 diag8 (rc.val : FGL) z) ∧
      rest'.val < pGL ∧ (rest'.val : FGL) = -(∑ j ∈ Finset.Ico 1 8, partialRoundGL 8 diag8 (rc.val : FGL) z j) := by
  obtain ⟨s0, e0, d0⟩ := idxGL_n s 0#usize 0 rfl (by decide)
  obtain ⟨a0, ha0, _, va0⟩ := add_raw_correct s0 rc (by rw [d0]; exact (hs 0 (by decide)).1) hrc
  obtain ⟨x0, hx0, cx0, vx0⟩ := sbox_correct a0
  obtain ⟨sum, hsum, csum, vsum⟩ := sub_raw_correct x0 rest cx0 hrest_c
  obtain ⟨m, hm, cm, vm⟩ := sub_raw_correct rest x0 hrest_c cx0
  have vneg : (m.val : FGL) = -(sum.val : FGL) := by rw [vm, vsum]; ring
  obtain ⟨t0, ht0, ct0, vt0⟩ := sub_raw_correct sum x0 csum cx0
  obtain ⟨v0, hv0, cv0, vv0⟩ := sub_raw_correct t0 x0 ct0 cx0
  obtain ⟨s1, hs1, ls1⟩ := updGL_n s 0#usize 0 v0 rfl (by decide)
  obtain ⟨r1, e1, d1⟩ := idxGL_n s1 1#usize 1 rfl (by decide)
  have c1_in : r1.val < pGL := by rw [d1, ls1]; exact (hs 1 (by decide)).1
  obtain ⟨v1, hv1, cv1, vv1⟩ := sub_raw_correct r1 m c1_in cm
  obtain ⟨s2, hs2, ls2⟩ := updGL_n s1 1#usize 1 v1 rfl (by decide)
  obtain ⟨nr1, hnr1, cnr1, vnr1⟩ := sub_raw_correct 0#u64 v1 pGL_pos cv1
  obtain ⟨r2, e2, d2⟩ := idxGL_n s2 2#usize 2 rfl (by decide)
  have c2_in : r2.val < pGL := by rw [d2, ls2, ls1]; exact (hs 2 (by decide)).1
  obtain ⟨t2a, ht2a, ct2a, vt2a⟩ := sub_raw_correct m r2 cm c2_in
  obtain ⟨v2, hv2, cv2, vv2⟩ := sub_raw_correct r2 t2a c2_in ct2a
  obtain ⟨s3, hs3, ls3⟩ := updGL_n s2 2#usize 2 v2 rfl (by decide)
  obtain ⟨nr2, hnr2, cnr2, vnr2⟩ := sub_raw_correct nr1 v2 cnr1 cv2
  obtain ⟨r3, e3, d3⟩ := idxGL_n s3 3#usize 3 rfl (by decide)
  have c3_in : r3.val < pGL := by rw [d3, ls3, ls2, ls1]; exact (hs 3 (by decide)).1
  obtain ⟨t3, ht3, ct3, vt3⟩ := div2_correct r3 c3_in
  obtain ⟨v3, hv3, cv3, vv3⟩ := sub_raw_correct t3 m ct3 cm
  obtain ⟨s4, hs4, ls4⟩ := updGL_n s3 3#usize 3 v3 rfl (by decide)
  obtain ⟨nr3, hnr3, cnr3, vnr3⟩ := sub_raw_correct nr2 v3 cnr2 cv3
  obtain ⟨r4, e4, d4⟩ := idxGL_n s4 4#usize 4 rfl (by decide)
  have c4_in : r4.val < pGL := by rw [d4, ls4, ls3, ls2, ls1]; exact (hs 4 (by decide)).1
  obtain ⟨t4a, ht4a, ct4a, vt4a⟩ := sub_raw_correct m r4 cm c4_in
  obtain ⟨t4b, ht4b, ct4b, vt4b⟩ := sub_raw_correct t4a r4 ct4a c4_in
  obtain ⟨v4, hv4, cv4, vv4⟩ := sub_raw_correct r4 t4b c4_in ct4b
  obtain ⟨s5, hs5, ls5⟩ := updGL_n s4 4#usize 4 v4 rfl (by decide)
  obtain ⟨nr4, hnr4, cnr4, vnr4⟩ := sub_raw_correct nr3 v4 cnr3 cv4
  obtain ⟨r5, e5, d5⟩ := idxGL_n s5 5#usize 5 rfl (by decide)
  have c5_in : r5.val < pGL := by rw [d5, ls5, ls4, ls3, ls2, ls1]; exact (hs 5 (by decide)).1
  obtain ⟨t5, ht5, ct5, vt5⟩ := div2_correct r5 c5_in
  obtain ⟨v5, hv5, cv5, vv5⟩ := sub_raw_correct sum t5 csum ct5
  obtain ⟨s6, hs6, ls6⟩ := updGL_n s5 5#usize 5 v5 rfl (by decide)
  obtain ⟨nr5, hnr5, cnr5, vnr5⟩ := sub_raw_correct nr4 v5 cnr4 cv5
  obtain ⟨r6, e6, d6⟩ := idxGL_n s6 6#usize 6 rfl (by decide)
  have c6_in : r6.val < pGL := by rw [d6, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 6 (by decide)).1
  obtain ⟨t6a, ht6a, ct6a, vt6a⟩ := sub_raw_correct sum r6 csum c6_in
  obtain ⟨t6b, ht6b, ct6b, vt6b⟩ := sub_raw_correct t6a r6 ct6a c6_in
  obtain ⟨v6, hv6, cv6, vv6⟩ := sub_raw_correct t6b r6 ct6b c6_in
  obtain ⟨s7, hs7, ls7⟩ := updGL_n s6 6#usize 6 v6 rfl (by decide)
  obtain ⟨nr6, hnr6, cnr6, vnr6⟩ := sub_raw_correct nr5 v6 cnr5 cv6
  obtain ⟨r7, e7, d7⟩ := idxGL_n s7 7#usize 7 rfl (by decide)
  have c7_in : r7.val < pGL := by rw [d7, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 7 (by decide)).1
  obtain ⟨t7a, ht7a, ct7a, vt7a⟩ := sub_raw_correct sum r7 csum c7_in
  obtain ⟨t7b, ht7b, ct7b, vt7b⟩ := sub_raw_correct t7a r7 ct7a c7_in
  obtain ⟨t7c, ht7c, ct7c, vt7c⟩ := sub_raw_correct t7b r7 ct7b c7_in
  obtain ⟨v7, hv7, cv7, vv7⟩ := sub_raw_correct t7c r7 ct7c c7_in
  obtain ⟨s8, hs8, ls8⟩ := updGL_n s7 7#usize 7 v7 rfl (by decide)
  obtain ⟨nr7, hnr7, cnr7, vnr7⟩ := sub_raw_correct nr6 v7 cnr6 cv7
  have hsum_eq : (sum.val : FGL) = ∑ j ∈ Finset.range 8, (if j = 0 then (z 0 + (rc.val : FGL)) ^ 7 else z j) := by
    have hsplit : ∑ j ∈ Finset.range 8, (if j = 0 then (z 0 + (rc.val : FGL)) ^ 7 else z j) =
        (z 0 + (rc.val : FGL)) ^ 7 + ∑ j ∈ Finset.Ico 1 8, z j := by
      have h1 : Finset.range 8 = insert 0 (Finset.Ico 1 8) := by decide
      rw [h1, Finset.sum_insert (by decide)]; simp only [↓reduceIte]
      exact congrArg _ (Finset.sum_congr rfl fun j hj => ite_eq_right (by have := (Finset.mem_Ico.mp hj).1; omega))
    rw [hsplit, vsum, hrest_v, vx0, va0, d0, (hs 0 (by decide)).2]; try ring
  have hrep : RepGL s8 (partialRoundGL 8 diag8 (rc.val : FGL) z) := by
    intro k hk
    have hk8 : k < 8 := hk
    interval_cases k
    · simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, show (0 : ℕ) ≠ 7 by decide, show (0 : ℕ) ≠ 6 by decide,
        show (0 : ℕ) ≠ 5 by decide, show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide,
        show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
      refine ⟨cv0, ?_⟩
      unfold partialRoundGL internalLayerGL diag8
      rw [← hsum_eq, vv0, vt0, vx0, va0, d0, (hs 0 (by decide)).2]; simp; ring
    · simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, show (1 : ℕ) ≠ 7 by decide, show (1 : ℕ) ≠ 6 by decide,
        show (1 : ℕ) ≠ 5 by decide, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      refine ⟨cv1, ?_⟩
      unfold partialRoundGL internalLayerGL diag8
      rw [← hsum_eq, vv1, vneg, d1]; simp only [ls1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, (hs 1 (by decide)).2]; try ring
    · simp only [ls8, ls7, ls6, ls5, ls4, ls3, show (2 : ℕ) ≠ 7 by decide, show (2 : ℕ) ≠ 6 by decide,
        show (2 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]
      refine ⟨cv2, ?_⟩
      unfold partialRoundGL internalLayerGL diag8
      rw [← hsum_eq, vv2, vt2a, vneg, d2]; simp only [ls2, ls1, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, (hs 2 (by decide)).2]; try ring
    · simp only [ls8, ls7, ls6, ls5, ls4, show (3 : ℕ) ≠ 7 by decide, show (3 : ℕ) ≠ 6 by decide,
        show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 4 by decide, ↓reduceIte]
      refine ⟨cv3, ?_⟩
      unfold partialRoundGL internalLayerGL diag8
      rw [← hsum_eq, vv3, vt3, vneg, d3]; simp only [ls3, ls2, ls1, show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, (hs 3 (by decide)).2]; try ring
    · simp only [ls8, ls7, ls6, ls5, show (4 : ℕ) ≠ 7 by decide, show (4 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 5 by decide, ↓reduceIte]
      refine ⟨cv4, ?_⟩
      unfold partialRoundGL internalLayerGL diag8
      rw [← hsum_eq, vv4, vt4b, vt4a, vneg, d4]; simp only [ls4, ls3, ls2, ls1, show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 0 by decide, ↓reduceIte, (hs 4 (by decide)).2]; try ring
    · simp only [ls8, ls7, ls6, show (5 : ℕ) ≠ 7 by decide, show (5 : ℕ) ≠ 6 by decide, ↓reduceIte]
      refine ⟨cv5, ?_⟩
      unfold partialRoundGL internalLayerGL diag8
      rw [← hsum_eq, vv5, vt5, d5]; simp only [ls5, ls4, ls3, ls2, ls1, show (5 : ℕ) ≠ 4 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 0 by decide, ↓reduceIte, (hs 5 (by decide)).2]; try ring
    · simp only [ls8, ls7, show (6 : ℕ) ≠ 7 by decide, ↓reduceIte]
      refine ⟨cv6, ?_⟩
      unfold partialRoundGL internalLayerGL diag8
      rw [← hsum_eq, vv6, vt6b, vt6a, d6]; simp only [ls6, ls5, ls4, ls3, ls2, ls1, show (6 : ℕ) ≠ 5 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 0 by decide, ↓reduceIte, (hs 6 (by decide)).2]; try ring
    · simp only [ls8, ↓reduceIte]
      refine ⟨cv7, ?_⟩
      unfold partialRoundGL internalLayerGL diag8
      rw [← hsum_eq, vv7, vt7c, vt7b, vt7a, d7]; simp only [ls7, ls6, ls5, ls4, ls3, ls2, ls1, show (7 : ℕ) ≠ 6 by decide, show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 4 by decide, show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 0 by decide, ↓reduceIte, (hs 7 (by decide)).2]; try ring
  refine ⟨nr7, s8, ?_, hrep, cnr7, ?_⟩
  · unfold poseidon2.goldilocks.w8.partial_step
    simp only [goldilocks_add_raw, goldilocks_sub_raw, e0, ha0, hx0, hsum, hm, ht0, hv0, hs1,
      e1, hv1, hs2, hnr1,
      e2, ht2a, hv2, hs3, hnr2,
      e3, ht3, hv3, hs4, hnr3,
      e4, ht4a, ht4b, hv4, hs5, hnr4,
      e5, ht5, hv5, hs6, hnr5,
      e6, ht6a, ht6b, hv6, hs7, hnr6,
      e7, ht7a, ht7b, ht7c, hv7, hs8, hnr7, bind_ok]
  · rw [vnr7, vnr6, vnr5, vnr4, vnr3, vnr2, vnr1]
    rw [show (0#u64).val = 0 by rfl, Nat.cast_zero]
    have hico : Finset.Ico 1 8 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hico]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_add, Nat.cast_zero, zero_add]
    have e1' : (v1.val : FGL) = partialRoundGL 8 diag8 (rc.val : FGL) z 1 := by
      have := (hrep 1 (by decide)).2; simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, show (1 : ℕ) ≠ 7 by decide, show (1 : ℕ) ≠ 6 by decide, show (1 : ℕ) ≠ 5 by decide, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at this; exact this
    have e2' : (v2.val : FGL) = partialRoundGL 8 diag8 (rc.val : FGL) z 2 := by
      have := (hrep 2 (by decide)).2; simp only [ls8, ls7, ls6, ls5, ls4, ls3, show (2 : ℕ) ≠ 7 by decide, show (2 : ℕ) ≠ 6 by decide, show (2 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte] at this; exact this
    have e3' : (v3.val : FGL) = partialRoundGL 8 diag8 (rc.val : FGL) z 3 := by
      have := (hrep 3 (by decide)).2; simp only [ls8, ls7, ls6, ls5, ls4, show (3 : ℕ) ≠ 7 by decide, show (3 : ℕ) ≠ 6 by decide, show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 4 by decide, ↓reduceIte] at this; exact this
    have e4' : (v4.val : FGL) = partialRoundGL 8 diag8 (rc.val : FGL) z 4 := by
      have := (hrep 4 (by decide)).2; simp only [ls8, ls7, ls6, ls5, show (4 : ℕ) ≠ 7 by decide, show (4 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 5 by decide, ↓reduceIte] at this; exact this
    have e5' : (v5.val : FGL) = partialRoundGL 8 diag8 (rc.val : FGL) z 5 := by
      have := (hrep 5 (by decide)).2; simp only [ls8, ls7, ls6, show (5 : ℕ) ≠ 7 by decide, show (5 : ℕ) ≠ 6 by decide, ↓reduceIte] at this; exact this
    have e6' : (v6.val : FGL) = partialRoundGL 8 diag8 (rc.val : FGL) z 6 := by
      have := (hrep 6 (by decide)).2; simp only [ls8, ls7, show (6 : ℕ) ≠ 7 by decide, ↓reduceIte] at this; exact this
    have e7' : (v7.val : FGL) = partialRoundGL 8 diag8 (rc.val : FGL) z 7 := by
      have := (hrep 7 (by decide)).2; simp only [ls8, ↓reduceIte] at this; exact this
    rw [e1', e2', e3', e4', e5', e6', e7']; ring

/-- **`goldilocks::poseidon2::w8::permute`** computes the width-8 Goldilocks Poseidon2 permutation. -/
theorem w8_permute_correct (state : Array solmath_fields.goldilocks.Goldilocks 8#usize) (z : ℕ → FGL)
    (h : RepGL state z) :
    ∃ out, poseidon2.goldilocks.w8.permute state = .ok out ∧ RepGL out (perm8Spec z) := by
  obtain ⟨s1, hs1, hrep1⟩ := copy_loop_generic (W := 8#usize) (by decide)
    poseidon2.goldilocks.w8.permute_loop0.body
    (fun st s i => by unfold poseidon2.goldilocks.w8.permute_loop0.body poseidon2.goldilocks.w8.WIDTH; simp only [solmath_fields.goldilocks.Goldilocks.get, bind_ok])
    state (Array.repeat 8#usize 0#u64) z h
  obtain ⟨s2, hs2, hrep2⟩ := w8_ext_linear_correct s1 z hrep1
  have hinit_idx : ∀ (i : Usize) (n : ℕ), i.val = n → n < 4 →
      Array.index_usize poseidon2.goldilocks.w8.INITIAL i =
        .ok (poseidon2.goldilocks.w8.INITIAL.val.getD n (Array.repeat 8#usize 0#u64)) := by
    intro i n e hn; rw [← e, index_ok _ i (by change i.val < 4; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [lenGL]; change i.val < 4; omega)]
  have hfin_idx : ∀ (i : Usize) (n : ℕ), i.val = n → n < 4 →
      Array.index_usize poseidon2.goldilocks.w8.FINAL i =
        .ok (poseidon2.goldilocks.w8.FINAL.val.getD n (Array.repeat 8#usize 0#u64)) := by
    intro i n e hn; rw [← e, index_ok _ i (by change i.val < 4; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [lenGL]; change i.val < 4; omega)]
  obtain ⟨s3, hs3, hrep3⟩ := w8_full_round_correct s2 _ _ hrep2 (w8_initial_lt 0 (by decide))
  obtain ⟨s4, hs4, hrep4⟩ := w8_full_round_correct s3 _ _ hrep3 (w8_initial_lt 1 (by decide))
  obtain ⟨s5, hs5, hrep5⟩ := w8_full_round_correct s4 _ _ hrep4 (w8_initial_lt 2 (by decide))
  obtain ⟨s6, hs6, hrep6⟩ := w8_full_round_correct s5 _ _ hrep5 (w8_initial_lt 3 (by decide))
  let z_mid := roundsGL (fun r => fullRoundGL 2 (initC8 r)) 4 (externalLayerGL 2 z)
  have hrep6' : RepGL s6 z_mid := hrep6
  obtain ⟨rest0, hrest0, crest0, vrest0⟩ := sum_rest_generic (W := 8#usize) (by decide) (by decide)
    poseidon2.goldilocks.w8.neg_sum_rest_loop.body
    (fun s nr i => by unfold poseidon2.goldilocks.w8.neg_sum_rest_loop.body poseidon2.goldilocks.w8.WIDTH; rw [goldilocks_sub_raw])
    s6 z_mid hrep6'
  have hrest0' : poseidon2.goldilocks.w8.neg_sum_rest s6 = .ok rest0 := by
    unfold poseidon2.goldilocks.w8.neg_sum_rest poseidon2.goldilocks.w8.neg_sum_rest_loop; exact hrest0
  obtain ⟨s7, hs7, hrep7⟩ :=
    loop_spec (fun (s, rest, r) => poseidon2.goldilocks.w8.permute_loop1.body s rest r)
      (fun n x => x.2.2.val + n = 22 ∧
        RepGL x.1 (roundsGL (fun r => partialRoundGL 8 diag8 (intC8 r)) x.2.2.val z_mid) ∧
        x.2.1.val < pGL ∧
        (x.2.1.val : FGL) = -(∑ j ∈ Finset.Ico 1 8, roundsGL (fun r => partialRoundGL 8 diag8 (intC8 r)) x.2.2.val z_mid j))
      (fun t => RepGL t (roundsGL (fun r => partialRoundGL 8 diag8 (intC8 r)) 22 z_mid))
      (by
        rintro n ⟨u, rest, r⟩ ⟨hn, hrep, hrc, hrv⟩
        dsimp only at hn hrep hrc hrv ⊢
        have hr : r.val < 22 := by omega
        have hlt : r < 22#usize := hr
        obtain ⟨rc, erc, vrc⟩ := idxGL poseidon2.goldilocks.w8.INTERNAL r hr
        have hrc_lt : rc.val < pGL := by rw [vrc]; exact w8_internal_lt r.val hr
        obtain ⟨rest1, u1, hstep, hrep1, crest1, vrest1⟩ := w8_partial_step_correct u rest rc _ hrep hrc_lt hrc hrv
        have hrs : (core.num.Usize.wrapping_add r 1#usize).val = r.val + 1 := nextGL (W := 22#usize) (by decide) r hr
        unfold poseidon2.goldilocks.w8.permute_loop1.body
        simp only [hlt, ↓reduceIte, erc, hstep, Std.bind_tc_ok, lift, bind_ok]
        refine ⟨_, rfl, by dsimp only; omega, ?_, crest1, ?_⟩
        · dsimp only; rw [hrs]; change RepGL u1 (partialRoundGL 8 diag8 (intC8 r.val) _)
          unfold intC8; rwa [← vrc]
        · dsimp only; rw [hrs]; change (rest1.val : FGL) = -(∑ j ∈ Finset.Ico 1 8, partialRoundGL 8 diag8 (intC8 r.val) _ j)
          unfold intC8; rwa [← vrc])
      (by
        rintro ⟨u, rest, r⟩ ⟨hn, hrep, _, _⟩
        dsimp only at hn hrep ⊢
        have hr22 : r.val = 22 := by omega
        have hnl : ¬ r < 22#usize := by change ¬ r.val < 22; omega
        unfold poseidon2.goldilocks.w8.permute_loop1.body
        simp only [hnl, ↓reduceIte]
        exact ⟨u, rfl, by rwa [← hr22]⟩)
      22 (s6, rest0, 0#usize) ⟨rfl, hrep6', crest0, vrest0⟩
  obtain ⟨s8, hs8, hrep8⟩ := w8_full_round_correct s7 _ _ hrep7 (w8_final_lt 0 (by decide))
  obtain ⟨s9, hs9, hrep9⟩ := w8_full_round_correct s8 _ _ hrep8 (w8_final_lt 1 (by decide))
  obtain ⟨s10, hs10, hrep10⟩ := w8_full_round_correct s9 _ _ hrep9 (w8_final_lt 2 (by decide))
  obtain ⟨s11, hs11, hrep11⟩ := w8_full_round_correct s10 _ _ hrep10 (w8_final_lt 3 (by decide))
  obtain ⟨out, hout, hrep_out⟩ := copy_reduce_loop_generic (W := 8#usize) (by decide)
    poseidon2.goldilocks.w8.permute_loop2.body
    (fun s st i => by unfold poseidon2.goldilocks.w8.permute_loop2.body poseidon2.goldilocks.w8.WIDTH; rfl)
    s11 state (perm8Spec z) hrep11
  refine ⟨out, ?_, hrep_out⟩
  unfold poseidon2.goldilocks.w8.permute poseidon2.goldilocks.w8.permute_loop0
    poseidon2.goldilocks.w8.permute_loop1 poseidon2.goldilocks.w8.permute_loop2
  simp only [hs1, hs2, hinit_idx 0#usize 0 rfl (by decide), hs3,
    hinit_idx 1#usize 1 rfl (by decide), hs4, hinit_idx 2#usize 2 rfl (by decide), hs5,
    hinit_idx 3#usize 3 rfl (by decide), hs6, hrest0', hs7,
    hfin_idx 0#usize 0 rfl (by decide), hs8, hfin_idx 1#usize 1 rfl (by decide), hs9,
    hfin_idx 2#usize 2 rfl (by decide), hs10, hfin_idx 3#usize 3 rfl (by decide), hs11, hout, bind_ok]

/-- **`goldilocks::poseidon2::w8::compress`** computes the unkeyed 2-to-1 compression `perm8(left || right)[0..4]`. -/
theorem w8_compress_correct (left right : Array solmath_fields.goldilocks.Goldilocks 4#usize)
    (hl : ∀ k < 4, laneGL left k < pGL) (hr : ∀ k < 4, laneGL right k < pGL) :
    ∃ d, poseidon2.goldilocks.w8.compress left right = .ok d ∧
      ∀ k < 4, laneGL d k < pGL ∧
        (laneGL d k : FGL) = perm8Spec (fun j => if j < 4 then (laneGL left j : FGL) else if j < 8 then (laneGL right (j - 4) : FGL) else 0) k := by
  obtain ⟨st1, hst1, hrep1⟩ := compress_load_generic (W := 8#usize) (by decide) (by decide)
    poseidon2.goldilocks.w8.compress_loop.body
    (fun l r st i => by unfold poseidon2.goldilocks.w8.compress_loop.body poseidon2.goldilocks.w8.DIGEST; rfl)
    left right hl hr
  obtain ⟨st2, hst2, hrep2⟩ := w8_permute_correct st1 _ hrep1
  obtain ⟨d, hd, hrepd⟩ := digest4_rep (W := 8#usize) (by decide) poseidon2.goldilocks.w8.digest
    (fun _ => rfl) hrep2
  refine ⟨d, ?_, hrepd⟩
  unfold poseidon2.goldilocks.w8.compress poseidon2.goldilocks.w8.compress_loop
  simp only [hst1, hst2, hd, bind_ok]

/-- **`goldilocks::poseidon2::w8::hash`** computes the domain-separated rate-4 Goldilocks Poseidon2 sponge. -/
theorem w8_hash_correct (domain : solmath_fields.goldilocks.Goldilocks) (hd : domain.val < pGL)
    (input : Slice solmath_fields.goldilocks.Goldilocks)
    (hinput : ∀ i < input.val.length, (input.val.getD i 0#u64).val < pGL) :
    let xs := input.val.map fun x => (x.val : FGL)
    ∃ d, poseidon2.goldilocks.w8.hash domain input = .ok d ∧
      ∀ k < 4, laneGL d k < pGL ∧ (laneGL d k : FGL) = hashSpecGL 4 (by decide) perm8Spec domain.val xs k :=
  hash_genericGL 8#usize 4#usize (by decide) (by decide) (by decide) perm8Spec
    poseidon2.goldilocks.w8.permute w8_permute_correct
    poseidon2.goldilocks.w8.digest (fun _ _ h => digest4_rep (by decide) _ (fun _ => rfl) h)
    (fun input x => poseidon2.goldilocks.w8.hash_loop0_loop0.body input x.1 x.2.1 x.2.2)
    (fun _ _ _ _ => by unfold poseidon2.goldilocks.w8.hash_loop0_loop0.body poseidon2.goldilocks.w8.RATE; rfl)
    (fun input x => poseidon2.goldilocks.w8.hash_loop0.body input x.1 x.2)
    (fun _ _ _ => by unfold poseidon2.goldilocks.w8.hash_loop0.body poseidon2.goldilocks.w8.hash_loop0_loop0; rfl)
    poseidon2.goldilocks.w8.hash
    (fun _ _ => by unfold poseidon2.goldilocks.w8.hash poseidon2.goldilocks.w8.hash_loop0 poseidon2.goldilocks.w8.RATE; rfl)
    domain hd input hinput

/-! ## Width 12 (`goldilocks::poseidon2::w12`) -/

/-- Plonky3 0.8.0 width-12 Goldilocks internal diagonal vector `V` (`M_I = J + Diag(V)`). -/
noncomputable def diag12 : ℕ → FGL
  | 0 => -2
  | 1 => 1
  | 2 => 2
  | 3 => (2 : FGL)⁻¹
  | 4 => 3
  | 5 => 4
  | 6 => -(2 : FGL)⁻¹
  | 7 => -3
  | 8 => -4
  | 9 => (4 : FGL)⁻¹
  | 10 => -(4 : FGL)⁻¹
  | 11 => (8 : FGL)⁻¹
  | _ => 0

def initC12 (r k : ℕ) : FGL := (laneGL (poseidon2.goldilocks.w12.INITIAL.val.getD r (Array.repeat 12#usize 0#u64)) k : FGL)
def finC12 (r k : ℕ) : FGL := (laneGL (poseidon2.goldilocks.w12.FINAL.val.getD r (Array.repeat 12#usize 0#u64)) k : FGL)
def intC12 (r : ℕ) : FGL := (laneGL poseidon2.goldilocks.w12.INTERNAL r : FGL)

/-- Mathematical width-12 Goldilocks Poseidon2 permutation. -/
noncomputable def perm12Spec : (ℕ → FGL) → ℕ → FGL :=
  permutationGL 3 initC12 finC12 intC12 diag12

private theorem w12_initial_lt : ∀ r < 4, ∀ k < 12,
    laneGL (poseidon2.goldilocks.w12.INITIAL.val.getD r (Array.repeat 12#usize 0#u64)) k < pGL :=
  array2_all_lt_pGL poseidon2.goldilocks.w12.INITIAL (by unfold poseidon2.goldilocks.w12.INITIAL; decide)

private theorem w12_final_lt : ∀ r < 4, ∀ k < 12,
    laneGL (poseidon2.goldilocks.w12.FINAL.val.getD r (Array.repeat 12#usize 0#u64)) k < pGL :=
  array2_all_lt_pGL poseidon2.goldilocks.w12.FINAL (by unfold poseidon2.goldilocks.w12.FINAL; decide)

private theorem w12_internal_lt : ∀ r < 22, laneGL poseidon2.goldilocks.w12.INTERNAL r < pGL :=
  array_all_lt_pGL poseidon2.goldilocks.w12.INTERNAL (by unfold poseidon2.goldilocks.w12.INTERNAL; decide)

private theorem w12_ext_linear_correct (s : Array U64 12#usize) (z : ℕ → FGL) (hs : RepGL s z) :
    ∃ out, poseidon2.goldilocks.w12.ext_linear s = .ok out ∧ RepGL out (externalLayerGL 3 z) := by
  obtain ⟨x0, e0, v0⟩ := idxGL_n s 0#usize 0 rfl (by decide); obtain ⟨x1, e1, v1⟩ := idxGL_n s 1#usize 1 rfl (by decide)
  obtain ⟨x2, e2, v2⟩ := idxGL_n s 2#usize 2 rfl (by decide); obtain ⟨x3, e3, v3⟩ := idxGL_n s 3#usize 3 rfl (by decide)
  obtain ⟨x4, e4, v4⟩ := idxGL_n s 4#usize 4 rfl (by decide); obtain ⟨x5, e5, v5⟩ := idxGL_n s 5#usize 5 rfl (by decide)
  obtain ⟨x6, e6, v6⟩ := idxGL_n s 6#usize 6 rfl (by decide); obtain ⟨x7, e7, v7⟩ := idxGL_n s 7#usize 7 rfl (by decide)
  obtain ⟨x8, e8, v8⟩ := idxGL_n s 8#usize 8 rfl (by decide); obtain ⟨x9, e9, v9⟩ := idxGL_n s 9#usize 9 rfl (by decide)
  obtain ⟨x10, e10, v10⟩ := idxGL_n s 10#usize 10 rfl (by decide); obtain ⟨x11, e11, v11⟩ := idxGL_n s 11#usize 11 rfl (by decide)
  obtain ⟨b0, hb0, cb0, vb00, vb01, vb02, vb03⟩ := block4_correct x0 x1 x2 x3
    (by rw [v0]; exact (hs 0 (by decide)).1) (by rw [v1]; exact (hs 1 (by decide)).1)
    (by rw [v2]; exact (hs 2 (by decide)).1) (by rw [v3]; exact (hs 3 (by decide)).1)
  obtain ⟨b1, hb1, cb1, vb10, vb11, vb12, vb13⟩ := block4_correct x4 x5 x6 x7
    (by rw [v4]; exact (hs 4 (by decide)).1) (by rw [v5]; exact (hs 5 (by decide)).1)
    (by rw [v6]; exact (hs 6 (by decide)).1) (by rw [v7]; exact (hs 7 (by decide)).1)
  obtain ⟨b2, hb2, cb2, vb20, vb21, vb22, vb23⟩ := block4_correct x8 x9 x10 x11
    (by rw [v8]; exact (hs 8 (by decide)).1) (by rw [v9]; exact (hs 9 (by decide)).1)
    (by rw [v10]; exact (hs 10 (by decide)).1) (by rw [v11]; exact (hs 11 (by decide)).1)
  obtain ⟨b00, eb00, db00⟩ := idxGL_n b0 0#usize 0 rfl (by decide); obtain ⟨b10, eb10, db10⟩ := idxGL_n b1 0#usize 0 rfl (by decide)
  obtain ⟨b20, eb20, db20⟩ := idxGL_n b2 0#usize 0 rfl (by decide)
  obtain ⟨n0, hn0, cn0, vn0⟩ := neg_weak_correct b00 (by rw [db00]; exact cb0 0 (by decide))
  obtain ⟨p01, hp01, cp01, _, vp01⟩ := sub_raw_bounded n0 b10 cn0 (by rw [db10]; exact (cb1 0 (by decide)).le)
  obtain ⟨sum0, hsum0, csum0, _, vsum0⟩ := sub_raw_bounded p01 b20 cp01 (by rw [db20]; exact (cb2 0 (by decide)).le)
  obtain ⟨o0, ho0, co0, vo0⟩ := sub_raw_right b00 sum0 (by rw [db00]; exact cb0 0 (by decide)) csum0
  obtain ⟨s1, hs1, ls1⟩ := updGL_n s 0#usize 0 o0 rfl (by decide)
  obtain ⟨o4, ho4, co4, vo4⟩ := sub_raw_right b10 sum0 (by rw [db10]; exact cb1 0 (by decide)) csum0
  obtain ⟨s2, hs2, ls2⟩ := updGL_n s1 4#usize 4 o4 rfl (by decide)
  obtain ⟨o8, ho8, co8, vo8⟩ := sub_raw_right b20 sum0 (by rw [db20]; exact cb2 0 (by decide)) csum0
  obtain ⟨s3, hs3, ls3⟩ := updGL_n s2 8#usize 8 o8 rfl (by decide)
  obtain ⟨b01, eb01, db01⟩ := idxGL_n b0 1#usize 1 rfl (by decide); obtain ⟨b11, eb11, db11⟩ := idxGL_n b1 1#usize 1 rfl (by decide)
  obtain ⟨b21, eb21, db21⟩ := idxGL_n b2 1#usize 1 rfl (by decide)
  obtain ⟨n1, hn1, cn1, vn1⟩ := neg_weak_correct b01 (by rw [db01]; exact cb0 1 (by decide))
  obtain ⟨p11, hp11, cp11, _, vp11⟩ := sub_raw_bounded n1 b11 cn1 (by rw [db11]; exact (cb1 1 (by decide)).le)
  obtain ⟨sum1, hsum1, csum1, _, vsum1⟩ := sub_raw_bounded p11 b21 cp11 (by rw [db21]; exact (cb2 1 (by decide)).le)
  obtain ⟨o1, ho1, co1, vo1⟩ := sub_raw_right b01 sum1 (by rw [db01]; exact cb0 1 (by decide)) csum1
  obtain ⟨s4, hs4, ls4⟩ := updGL_n s3 1#usize 1 o1 rfl (by decide)
  obtain ⟨o5, ho5, co5, vo5⟩ := sub_raw_right b11 sum1 (by rw [db11]; exact cb1 1 (by decide)) csum1
  obtain ⟨s5, hs5, ls5⟩ := updGL_n s4 5#usize 5 o5 rfl (by decide)
  obtain ⟨o9, ho9, co9, vo9⟩ := sub_raw_right b21 sum1 (by rw [db21]; exact cb2 1 (by decide)) csum1
  obtain ⟨s6, hs6, ls6⟩ := updGL_n s5 9#usize 9 o9 rfl (by decide)
  obtain ⟨b02, eb02, db02⟩ := idxGL_n b0 2#usize 2 rfl (by decide); obtain ⟨b12, eb12, db12⟩ := idxGL_n b1 2#usize 2 rfl (by decide)
  obtain ⟨b22, eb22, db22⟩ := idxGL_n b2 2#usize 2 rfl (by decide)
  obtain ⟨n2, hn2, cn2, vn2⟩ := neg_weak_correct b02 (by rw [db02]; exact cb0 2 (by decide))
  obtain ⟨p21, hp21, cp21, _, vp21⟩ := sub_raw_bounded n2 b12 cn2 (by rw [db12]; exact (cb1 2 (by decide)).le)
  obtain ⟨sum2, hsum2, csum2, _, vsum2⟩ := sub_raw_bounded p21 b22 cp21 (by rw [db22]; exact (cb2 2 (by decide)).le)
  obtain ⟨o2, ho2, co2, vo2⟩ := sub_raw_right b02 sum2 (by rw [db02]; exact cb0 2 (by decide)) csum2
  obtain ⟨s7, hs7, ls7⟩ := updGL_n s6 2#usize 2 o2 rfl (by decide)
  obtain ⟨o6, ho6, co6, vo6⟩ := sub_raw_right b12 sum2 (by rw [db12]; exact cb1 2 (by decide)) csum2
  obtain ⟨s8, hs8, ls8⟩ := updGL_n s7 6#usize 6 o6 rfl (by decide)
  obtain ⟨o10, ho10, co10, vo10⟩ := sub_raw_right b22 sum2 (by rw [db22]; exact cb2 2 (by decide)) csum2
  obtain ⟨s9, hs9, ls9⟩ := updGL_n s8 10#usize 10 o10 rfl (by decide)
  obtain ⟨b03, eb03, db03⟩ := idxGL_n b0 3#usize 3 rfl (by decide); obtain ⟨b13, eb13, db13⟩ := idxGL_n b1 3#usize 3 rfl (by decide)
  obtain ⟨b23, eb23, db23⟩ := idxGL_n b2 3#usize 3 rfl (by decide)
  obtain ⟨n3, hn3, cn3, vn3⟩ := neg_weak_correct b03 (by rw [db03]; exact cb0 3 (by decide))
  obtain ⟨p31, hp31, cp31, _, vp31⟩ := sub_raw_bounded n3 b13 cn3 (by rw [db13]; exact (cb1 3 (by decide)).le)
  obtain ⟨sum3, hsum3, csum3, _, vsum3⟩ := sub_raw_bounded p31 b23 cp31 (by rw [db23]; exact (cb2 3 (by decide)).le)
  obtain ⟨o3, ho3, co3, vo3⟩ := sub_raw_right b03 sum3 (by rw [db03]; exact cb0 3 (by decide)) csum3
  obtain ⟨s10, hs10, ls10⟩ := updGL_n s9 3#usize 3 o3 rfl (by decide)
  obtain ⟨o7, ho7, co7, vo7⟩ := sub_raw_right b13 sum3 (by rw [db13]; exact cb1 3 (by decide)) csum3
  obtain ⟨s11, hs11, ls11⟩ := updGL_n s10 7#usize 7 o7 rfl (by decide)
  obtain ⟨o11, ho11, co11, vo11⟩ := sub_raw_right b23 sum3 (by rw [db23]; exact cb2 3 (by decide)) csum3
  obtain ⟨s12, hs12, ls12⟩ := updGL_n s11 11#usize 11 o11 rfl (by decide)
  refine ⟨s12, ?_, ?_⟩
  · unfold poseidon2.goldilocks.w12.ext_linear
    simp only [goldilocks_sub_raw, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hb0, hb1, hb2,
      eb00, eb10, eb20, hn0, hp01, hsum0, ho0, hs1, ho4, hs2, ho8, hs3,
      eb01, eb11, eb21, hn1, hp11, hsum1, ho1, hs4, ho5, hs5, ho9, hs6,
      eb02, eb12, eb22, hn2, hp21, hsum2, ho2, hs7, ho6, hs8, ho10, hs9,
      eb03, eb13, eb23, hn3, hp31, hsum3, ho3, hs10, ho7, hs11, ho11, hs12, bind_ok]
  · intro k hk
    have hz : ∀ j < 12, (laneGL s j : FGL) = z j := fun j hj => (hs j hj).2
    rw [v0, hz 0 (by decide), v1, hz 1 (by decide), v2, hz 2 (by decide), v3, hz 3 (by decide)] at vb00 vb01 vb02 vb03
    rw [v4, hz 4 (by decide), v5, hz 5 (by decide), v6, hz 6 (by decide), v7, hz 7 (by decide)] at vb10 vb11 vb12 vb13
    rw [v8, hz 8 (by decide), v9, hz 9 (by decide), v10, hz 10 (by decide), v11, hz 11 (by decide)] at vb20 vb21 vb22 vb23
    have hk12 : k < 12 := hk
    interval_cases k
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co0, ?_⟩; rw [vo0, vsum0, vp01, vn0, db00, db10, db20, vb00, vb10, vb20]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co1, ?_⟩; rw [vo1, vsum1, vp11, vn1, db01, db11, db21, vb01, vb11, vb21]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co2, ?_⟩; rw [vo2, vsum2, vp21, vn2, db02, db12, db22, vb02, vb12, vb22]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls12, ls11, ls10, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co3, ?_⟩; rw [vo3, vsum3, vp31, vn3, db03, db13, db23, vb03, vb13, vb23]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co4, ?_⟩; rw [vo4, vsum0, vp01, vn0, db00, db10, db20, vb00, vb10, vb20]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co5, ?_⟩; rw [vo5, vsum1, vp11, vn1, db01, db11, db21, vb01, vb11, vb21]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co6, ?_⟩; rw [vo6, vsum2, vp21, vn2, db02, db12, db22, vb02, vb12, vb22]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls12, ls11, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co7, ?_⟩; rw [vo7, vsum3, vp31, vn3, db03, db13, db23, vb03, vb13, vb23]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co8, ?_⟩; rw [vo8, vsum0, vp01, vn0, db00, db10, db20, vb00, vb10, vb20]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co9, ?_⟩; rw [vo9, vsum1, vp11, vn1, db01, db11, db21, vb01, vb11, vb21]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls12, ls11, ls10, ls9, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co10, ?_⟩; rw [vo10, vsum2, vp21, vn2, db02, db12, db22, vb02, vb12, vb22]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls12, ↓reduceIte]
      refine ⟨co11, ?_⟩; rw [vo11, vsum3, vp31, vn3, db03, db13, db23, vb03, vb13, vb23]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring

private theorem w12_full_round_correct (s rc : Array U64 12#usize) (z : ℕ → FGL)
    (hs : RepGL s z) (hrc : ∀ k < 12, laneGL rc k < pGL) :
    ∃ out, poseidon2.goldilocks.w12.full_round s rc = .ok out ∧
      RepGL out (fullRoundGL 3 (fun k => (laneGL rc k : FGL)) z) := by
  obtain ⟨s1, hs1, hrep1⟩ := full_round_loop_generic (W := 12#usize) (by decide)
    poseidon2.goldilocks.w12.full_round_loop.body
    (fun rc s i => by unfold poseidon2.goldilocks.w12.full_round_loop.body poseidon2.goldilocks.w12.WIDTH; rw [goldilocks_add_raw])
    s rc z hs hrc
  obtain ⟨s2, hs2, hrep2⟩ := w12_ext_linear_correct s1 _ hrep1
  exact ⟨s2, by unfold poseidon2.goldilocks.w12.full_round poseidon2.goldilocks.w12.full_round_loop; simp only [hs1, hs2, bind_ok], hrep2⟩

private theorem w12_partial_step_correct (s : Array U64 12#usize) (rest rc : U64) (z : ℕ → FGL)
    (hs : RepGL s z) (hrc : rc.val < pGL)
    (hrest_c : rest.val < pGL) (hrest_v : (rest.val : FGL) = -(∑ j ∈ Finset.Ico 1 12, z j)) :
    ∃ (rest' : U64) (s' : Array U64 12#usize),
      poseidon2.goldilocks.w12.partial_step s rest rc = .ok (rest', s') ∧
      RepGL s' (partialRoundGL 12 diag12 (rc.val : FGL) z) ∧
      rest'.val < pGL ∧ (rest'.val : FGL) = -(∑ j ∈ Finset.Ico 1 12, partialRoundGL 12 diag12 (rc.val : FGL) z j) := by
  obtain ⟨s0, e0, d0⟩ := idxGL_n s 0#usize 0 rfl (by decide)
  obtain ⟨a0, ha0, _, va0⟩ := add_raw_correct s0 rc (by rw [d0]; exact (hs 0 (by decide)).1) hrc
  obtain ⟨x0, hx0, cx0, vx0⟩ := sbox_correct a0
  obtain ⟨sum, hsum, csum, vsum⟩ := sub_raw_correct x0 rest cx0 hrest_c
  obtain ⟨m, hm, cm, vm⟩ := sub_raw_correct rest x0 hrest_c cx0
  have vneg : (m.val : FGL) = -(sum.val : FGL) := by rw [vm, vsum]; ring
  obtain ⟨t0, ht0, ct0, vt0⟩ := sub_raw_correct sum x0 csum cx0
  obtain ⟨v0, hv0, cv0, vv0⟩ := sub_raw_correct t0 x0 ct0 cx0
  obtain ⟨s1, hs1, ls1⟩ := updGL_n s 0#usize 0 v0 rfl (by decide)
  obtain ⟨r1, e1, d1⟩ := idxGL_n s1 1#usize 1 rfl (by decide)
  have c1_in : r1.val < pGL := by rw [d1, ls1]; exact (hs 1 (by decide)).1
  obtain ⟨v1, hv1, cv1, vv1⟩ := sub_raw_correct r1 m c1_in cm
  obtain ⟨s2, hs2, ls2⟩ := updGL_n s1 1#usize 1 v1 rfl (by decide)
  obtain ⟨nr1, hnr1, cnr1, vnr1⟩ := sub_raw_correct 0#u64 v1 pGL_pos cv1
  obtain ⟨r2, e2, d2⟩ := idxGL_n s2 2#usize 2 rfl (by decide)
  have c2_in : r2.val < pGL := by rw [d2, ls2, ls1]; exact (hs 2 (by decide)).1
  obtain ⟨t2a, ht2a, ct2a, vt2a⟩ := sub_raw_correct m r2 cm c2_in
  obtain ⟨v2, hv2, cv2, vv2⟩ := sub_raw_correct r2 t2a c2_in ct2a
  obtain ⟨s3, hs3, ls3⟩ := updGL_n s2 2#usize 2 v2 rfl (by decide)
  obtain ⟨nr2, hnr2, cnr2, vnr2⟩ := sub_raw_correct nr1 v2 cnr1 cv2
  obtain ⟨r3, e3, d3⟩ := idxGL_n s3 3#usize 3 rfl (by decide)
  have c3_in : r3.val < pGL := by rw [d3, ls3, ls2, ls1]; exact (hs 3 (by decide)).1
  obtain ⟨t3, ht3, ct3, vt3⟩ := div2_correct r3 c3_in
  obtain ⟨v3, hv3, cv3, vv3⟩ := sub_raw_correct t3 m ct3 cm
  obtain ⟨s4, hs4, ls4⟩ := updGL_n s3 3#usize 3 v3 rfl (by decide)
  obtain ⟨nr3, hnr3, cnr3, vnr3⟩ := sub_raw_correct nr2 v3 cnr2 cv3
  obtain ⟨r4, e4, d4⟩ := idxGL_n s4 4#usize 4 rfl (by decide)
  have c4_in : r4.val < pGL := by rw [d4, ls4, ls3, ls2, ls1]; exact (hs 4 (by decide)).1
  obtain ⟨t4a, ht4a, ct4a, vt4a⟩ := sub_raw_correct m r4 cm c4_in
  obtain ⟨t4b, ht4b, ct4b, vt4b⟩ := sub_raw_correct t4a r4 ct4a c4_in
  obtain ⟨v4, hv4, cv4, vv4⟩ := sub_raw_correct r4 t4b c4_in ct4b
  obtain ⟨s5, hs5, ls5⟩ := updGL_n s4 4#usize 4 v4 rfl (by decide)
  obtain ⟨nr4, hnr4, cnr4, vnr4⟩ := sub_raw_correct nr3 v4 cnr3 cv4
  obtain ⟨r5, e5, d5⟩ := idxGL_n s5 5#usize 5 rfl (by decide)
  have c5_in : r5.val < pGL := by rw [d5, ls5, ls4, ls3, ls2, ls1]; exact (hs 5 (by decide)).1
  obtain ⟨t5a, ht5a, ct5a, vt5a⟩ := sub_raw_correct m r5 cm c5_in
  obtain ⟨t5b, ht5b, ct5b, vt5b⟩ := sub_raw_correct t5a r5 ct5a c5_in
  obtain ⟨t5c, ht5c, ct5c, vt5c⟩ := sub_raw_correct t5b r5 ct5b c5_in
  obtain ⟨v5, hv5, cv5, vv5⟩ := sub_raw_correct r5 t5c c5_in ct5c
  obtain ⟨s6, hs6, ls6⟩ := updGL_n s5 5#usize 5 v5 rfl (by decide)
  obtain ⟨nr5, hnr5, cnr5, vnr5⟩ := sub_raw_correct nr4 v5 cnr4 cv5
  obtain ⟨r6, e6, d6⟩ := idxGL_n s6 6#usize 6 rfl (by decide)
  have c6_in : r6.val < pGL := by rw [d6, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 6 (by decide)).1
  obtain ⟨t6, ht6, ct6, vt6⟩ := div2_correct r6 c6_in
  obtain ⟨v6, hv6, cv6, vv6⟩ := sub_raw_correct sum t6 csum ct6
  obtain ⟨s7, hs7, ls7⟩ := updGL_n s6 6#usize 6 v6 rfl (by decide)
  obtain ⟨nr6, hnr6, cnr6, vnr6⟩ := sub_raw_correct nr5 v6 cnr5 cv6
  obtain ⟨r7, e7, d7⟩ := idxGL_n s7 7#usize 7 rfl (by decide)
  have c7_in : r7.val < pGL := by rw [d7, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 7 (by decide)).1
  obtain ⟨t7a, ht7a, ct7a, vt7a⟩ := sub_raw_correct sum r7 csum c7_in
  obtain ⟨t7b, ht7b, ct7b, vt7b⟩ := sub_raw_correct t7a r7 ct7a c7_in
  obtain ⟨v7, hv7, cv7, vv7⟩ := sub_raw_correct t7b r7 ct7b c7_in
  obtain ⟨s8, hs8, ls8⟩ := updGL_n s7 7#usize 7 v7 rfl (by decide)
  obtain ⟨nr7, hnr7, cnr7, vnr7⟩ := sub_raw_correct nr6 v7 cnr6 cv7
  obtain ⟨r8, e8, d8⟩ := idxGL_n s8 8#usize 8 rfl (by decide)
  have c8_in : r8.val < pGL := by rw [d8, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 8 (by decide)).1
  obtain ⟨t8a, ht8a, ct8a, vt8a⟩ := sub_raw_correct sum r8 csum c8_in
  obtain ⟨t8b, ht8b, ct8b, vt8b⟩ := sub_raw_correct t8a r8 ct8a c8_in
  obtain ⟨t8c, ht8c, ct8c, vt8c⟩ := sub_raw_correct t8b r8 ct8b c8_in
  obtain ⟨v8, hv8, cv8, vv8⟩ := sub_raw_correct t8c r8 ct8c c8_in
  obtain ⟨s9, hs9, ls9⟩ := updGL_n s8 8#usize 8 v8 rfl (by decide)
  obtain ⟨nr8, hnr8, cnr8, vnr8⟩ := sub_raw_correct nr7 v8 cnr7 cv8
  obtain ⟨r9, e9, d9⟩ := idxGL_n s9 9#usize 9 rfl (by decide)
  have c9_in : r9.val < pGL := by rw [d9, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 9 (by decide)).1
  obtain ⟨t9, ht9, ct9, vt9⟩ := div4_correct r9 c9_in
  obtain ⟨v9, hv9, cv9, vv9⟩ := sub_raw_correct t9 m ct9 cm
  obtain ⟨s10, hs10, ls10⟩ := updGL_n s9 9#usize 9 v9 rfl (by decide)
  obtain ⟨nr9, hnr9, cnr9, vnr9⟩ := sub_raw_correct nr8 v9 cnr8 cv9
  obtain ⟨r10, e10, d10⟩ := idxGL_n s10 10#usize 10 rfl (by decide)
  have c10_in : r10.val < pGL := by rw [d10, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 10 (by decide)).1
  obtain ⟨t10, ht10, ct10, vt10⟩ := div4_correct r10 c10_in
  obtain ⟨v10, hv10, cv10, vv10⟩ := sub_raw_correct sum t10 csum ct10
  obtain ⟨s11, hs11, ls11⟩ := updGL_n s10 10#usize 10 v10 rfl (by decide)
  obtain ⟨nr10, hnr10, cnr10, vnr10⟩ := sub_raw_correct nr9 v10 cnr9 cv10
  obtain ⟨r11, e11, d11⟩ := idxGL_n s11 11#usize 11 rfl (by decide)
  have c11_in : r11.val < pGL := by rw [d11, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 11 (by decide)).1
  obtain ⟨t11, ht11, ct11, vt11⟩ := div8_correct r11 c11_in
  obtain ⟨v11, hv11, cv11, vv11⟩ := sub_raw_correct t11 m ct11 cm
  obtain ⟨s12, hs12, ls12⟩ := updGL_n s11 11#usize 11 v11 rfl (by decide)
  obtain ⟨nr11, hnr11, cnr11, vnr11⟩ := sub_raw_correct nr10 v11 cnr10 cv11
  have hsum_eq : (sum.val : FGL) = ∑ j ∈ Finset.range 12, (if j = 0 then (z 0 + (rc.val : FGL)) ^ 7 else z j) := by
    have hsplit : ∑ j ∈ Finset.range 12, (if j = 0 then (z 0 + (rc.val : FGL)) ^ 7 else z j) =
        (z 0 + (rc.val : FGL)) ^ 7 + ∑ j ∈ Finset.Ico 1 12, z j := by
      have h1 : Finset.range 12 = insert 0 (Finset.Ico 1 12) := by decide
      rw [h1, Finset.sum_insert (by decide)]; simp only [↓reduceIte]
      exact congrArg _ (Finset.sum_congr rfl fun j hj => ite_eq_right (by have := (Finset.mem_Ico.mp hj).1; omega))
    rw [hsplit, vsum, hrest_v, vx0, va0, d0, (hs 0 (by decide)).2]; try ring
  have hrep : RepGL s12 (partialRoundGL 12 diag12 (rc.val : FGL) z) := by
    intro k hk
    have hk12 : k < 12 := hk
    interval_cases k
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv0, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv0, vt0, vx0, va0, d0, (hs 0 (by decide)).2]; simp; ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv1, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv1, vneg, d1]; simp only [ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 1 (by decide)).2]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv2, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv2, vt2a, vneg, d2]; simp only [ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 2 (by decide)).2]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv3, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv3, vt3, vneg, d3]; simp only [ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 3 (by decide)).2]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv4, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv4, vt4b, vt4a, vneg, d4]; simp only [ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 4 (by decide)).2]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv5, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv5, vt5c, vt5b, vt5a, vneg, d5]; simp only [ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 5 (by decide)).2]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, ls7, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv6, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv6, vt6, d6]; simp only [ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 6 (by decide)).2]; try ring
    · simp only [ls12, ls11, ls10, ls9, ls8, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv7, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv7, vt7b, vt7a, d7]; simp only [ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 7 (by decide)).2]; try ring
    · simp only [ls12, ls11, ls10, ls9, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv8, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv8, vt8c, vt8b, vt8a, d8]; simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 8 (by decide)).2]; try ring
    · simp only [ls12, ls11, ls10, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv9, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv9, vt9, vneg, d9]; simp only [ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 9 (by decide)).2]; try ring
    · simp only [ls12, ls11, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv10, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv10, vt10, d10]; simp only [ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 10 (by decide)).2]; try ring
    · simp only [ls12, ↓reduceIte]
      refine ⟨cv11, ?_⟩; unfold partialRoundGL internalLayerGL diag12
      rw [← hsum_eq, vv11, vt11, vneg, d11]; simp only [ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 11 (by decide)).2]; try ring
  refine ⟨nr11, s12, ?_, hrep, cnr11, ?_⟩
  · unfold poseidon2.goldilocks.w12.partial_step
    simp only [goldilocks_add_raw, goldilocks_sub_raw, e0, ha0, hx0, hsum, hm, ht0, hv0, hs1,
      e1, hv1, hs2, hnr1,
      e2, ht2a, hv2, hs3, hnr2,
      e3, ht3, hv3, hs4, hnr3,
      e4, ht4a, ht4b, hv4, hs5, hnr4,
      e5, ht5a, ht5b, ht5c, hv5, hs6, hnr5,
      e6, ht6, hv6, hs7, hnr6,
      e7, ht7a, ht7b, hv7, hs8, hnr7,
      e8, ht8a, ht8b, ht8c, hv8, hs9, hnr8,
      e9, ht9, hv9, hs10, hnr9,
      e10, ht10, hv10, hs11, hnr10,
      e11, ht11, hv11, hs12, hnr11, bind_ok]
  · rw [vnr11, vnr10, vnr9, vnr8, vnr7, vnr6, vnr5, vnr4, vnr3, vnr2, vnr1]
    rw [show (0#u64).val = 0 by rfl, Nat.cast_zero]
    have hico : Finset.Ico 1 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
    rw [hico]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_add, Nat.cast_zero, zero_add]
    have e1' : (v1.val : FGL) = partialRoundGL 12 diag12 (rc.val : FGL) z 1 := by
      have := (hrep 1 (by decide)).2; simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e2' : (v2.val : FGL) = partialRoundGL 12 diag12 (rc.val : FGL) z 2 := by
      have := (hrep 2 (by decide)).2; simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e3' : (v3.val : FGL) = partialRoundGL 12 diag12 (rc.val : FGL) z 3 := by
      have := (hrep 3 (by decide)).2; simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e4' : (v4.val : FGL) = partialRoundGL 12 diag12 (rc.val : FGL) z 4 := by
      have := (hrep 4 (by decide)).2; simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e5' : (v5.val : FGL) = partialRoundGL 12 diag12 (rc.val : FGL) z 5 := by
      have := (hrep 5 (by decide)).2; simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e6' : (v6.val : FGL) = partialRoundGL 12 diag12 (rc.val : FGL) z 6 := by
      have := (hrep 6 (by decide)).2; simp only [ls12, ls11, ls10, ls9, ls8, ls7, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e7' : (v7.val : FGL) = partialRoundGL 12 diag12 (rc.val : FGL) z 7 := by
      have := (hrep 7 (by decide)).2; simp only [ls12, ls11, ls10, ls9, ls8, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e8' : (v8.val : FGL) = partialRoundGL 12 diag12 (rc.val : FGL) z 8 := by
      have := (hrep 8 (by decide)).2; simp only [ls12, ls11, ls10, ls9, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e9' : (v9.val : FGL) = partialRoundGL 12 diag12 (rc.val : FGL) z 9 := by
      have := (hrep 9 (by decide)).2; simp only [ls12, ls11, ls10, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e10' : (v10.val : FGL) = partialRoundGL 12 diag12 (rc.val : FGL) z 10 := by
      have := (hrep 10 (by decide)).2; simp only [ls12, ls11, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e11' : (v11.val : FGL) = partialRoundGL 12 diag12 (rc.val : FGL) z 11 := by
      have := (hrep 11 (by decide)).2; simp only [ls12, ↓reduceIte] at this; exact this
    rw [e1', e2', e3', e4', e5', e6', e7', e8', e9', e10', e11']; ring

/-- **`goldilocks::poseidon2::w12::permute`** computes the width-12 Goldilocks Poseidon2 permutation. -/
theorem w12_permute_correct (state : Array solmath_fields.goldilocks.Goldilocks 12#usize) (z : ℕ → FGL)
    (h : RepGL state z) :
    ∃ out, poseidon2.goldilocks.w12.permute state = .ok out ∧ RepGL out (perm12Spec z) := by
  obtain ⟨s1, hs1, hrep1⟩ := copy_loop_generic (W := 12#usize) (by decide)
    poseidon2.goldilocks.w12.permute_loop0.body
    (fun st s i => by unfold poseidon2.goldilocks.w12.permute_loop0.body poseidon2.goldilocks.w12.WIDTH; simp only [solmath_fields.goldilocks.Goldilocks.get, bind_ok])
    state (Array.repeat 12#usize 0#u64) z h
  obtain ⟨s2, hs2, hrep2⟩ := w12_ext_linear_correct s1 z hrep1
  have hinit_idx : ∀ (i : Usize) (n : ℕ), i.val = n → n < 4 →
      Array.index_usize poseidon2.goldilocks.w12.INITIAL i =
        .ok (poseidon2.goldilocks.w12.INITIAL.val.getD n (Array.repeat 12#usize 0#u64)) := by
    intro i n e hn; rw [← e, index_ok _ i (by change i.val < 4; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [lenGL]; change i.val < 4; omega)]
  have hfin_idx : ∀ (i : Usize) (n : ℕ), i.val = n → n < 4 →
      Array.index_usize poseidon2.goldilocks.w12.FINAL i =
        .ok (poseidon2.goldilocks.w12.FINAL.val.getD n (Array.repeat 12#usize 0#u64)) := by
    intro i n e hn; rw [← e, index_ok _ i (by change i.val < 4; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [lenGL]; change i.val < 4; omega)]
  obtain ⟨s3, hs3, hrep3⟩ := w12_full_round_correct s2 _ _ hrep2 (w12_initial_lt 0 (by decide))
  obtain ⟨s4, hs4, hrep4⟩ := w12_full_round_correct s3 _ _ hrep3 (w12_initial_lt 1 (by decide))
  obtain ⟨s5, hs5, hrep5⟩ := w12_full_round_correct s4 _ _ hrep4 (w12_initial_lt 2 (by decide))
  obtain ⟨s6, hs6, hrep6⟩ := w12_full_round_correct s5 _ _ hrep5 (w12_initial_lt 3 (by decide))
  let z_mid := roundsGL (fun r => fullRoundGL 3 (initC12 r)) 4 (externalLayerGL 3 z)
  have hrep6' : RepGL s6 z_mid := hrep6
  obtain ⟨rest0, hrest0, crest0, vrest0⟩ := sum_rest_generic (W := 12#usize) (by decide) (by decide)
    poseidon2.goldilocks.w12.neg_sum_rest_loop.body
    (fun s nr i => by unfold poseidon2.goldilocks.w12.neg_sum_rest_loop.body poseidon2.goldilocks.w12.WIDTH; rw [goldilocks_sub_raw])
    s6 z_mid hrep6'
  have hrest0' : poseidon2.goldilocks.w12.neg_sum_rest s6 = .ok rest0 := by
    unfold poseidon2.goldilocks.w12.neg_sum_rest poseidon2.goldilocks.w12.neg_sum_rest_loop; exact hrest0
  obtain ⟨s7, hs7, hrep7⟩ :=
    loop_spec (fun (s, rest, r) => poseidon2.goldilocks.w12.permute_loop1.body s rest r)
      (fun n x => x.2.2.val + n = 22 ∧
        RepGL x.1 (roundsGL (fun r => partialRoundGL 12 diag12 (intC12 r)) x.2.2.val z_mid) ∧
        x.2.1.val < pGL ∧
        (x.2.1.val : FGL) = -(∑ j ∈ Finset.Ico 1 12, roundsGL (fun r => partialRoundGL 12 diag12 (intC12 r)) x.2.2.val z_mid j))
      (fun t => RepGL t (roundsGL (fun r => partialRoundGL 12 diag12 (intC12 r)) 22 z_mid))
      (by
        rintro n ⟨u, rest, r⟩ ⟨hn, hrep, hrc, hrv⟩
        dsimp only at hn hrep hrc hrv ⊢
        have hr : r.val < 22 := by omega
        have hlt : r < 22#usize := hr
        obtain ⟨rc, erc, vrc⟩ := idxGL poseidon2.goldilocks.w12.INTERNAL r hr
        have hrc_lt : rc.val < pGL := by rw [vrc]; exact w12_internal_lt r.val hr
        obtain ⟨rest1, u1, hstep, hrep1, crest1, vrest1⟩ := w12_partial_step_correct u rest rc _ hrep hrc_lt hrc hrv
        have hrs : (core.num.Usize.wrapping_add r 1#usize).val = r.val + 1 := nextGL (W := 22#usize) (by decide) r hr
        unfold poseidon2.goldilocks.w12.permute_loop1.body
        simp only [hlt, ↓reduceIte, erc, hstep, Std.bind_tc_ok, lift, bind_ok]
        refine ⟨_, rfl, by dsimp only; omega, ?_, crest1, ?_⟩
        · dsimp only; rw [hrs]; change RepGL u1 (partialRoundGL 12 diag12 (intC12 r.val) _)
          unfold intC12; rwa [← vrc]
        · dsimp only; rw [hrs]; change (rest1.val : FGL) = -(∑ j ∈ Finset.Ico 1 12, partialRoundGL 12 diag12 (intC12 r.val) _ j)
          unfold intC12; rwa [← vrc])
      (by
        rintro ⟨u, rest, r⟩ ⟨hn, hrep, _, _⟩
        dsimp only at hn hrep ⊢
        have hr22 : r.val = 22 := by omega
        have hnl : ¬ r < 22#usize := by change ¬ r.val < 22; omega
        unfold poseidon2.goldilocks.w12.permute_loop1.body
        simp only [hnl, ↓reduceIte]
        exact ⟨u, rfl, by rwa [← hr22]⟩)
      22 (s6, rest0, 0#usize) ⟨rfl, hrep6', crest0, vrest0⟩
  obtain ⟨s8, hs8, hrep8⟩ := w12_full_round_correct s7 _ _ hrep7 (w12_final_lt 0 (by decide))
  obtain ⟨s9, hs9, hrep9⟩ := w12_full_round_correct s8 _ _ hrep8 (w12_final_lt 1 (by decide))
  obtain ⟨s10, hs10, hrep10⟩ := w12_full_round_correct s9 _ _ hrep9 (w12_final_lt 2 (by decide))
  obtain ⟨s11, hs11, hrep11⟩ := w12_full_round_correct s10 _ _ hrep10 (w12_final_lt 3 (by decide))
  obtain ⟨out, hout, hrep_out⟩ := copy_reduce_loop_generic (W := 12#usize) (by decide)
    poseidon2.goldilocks.w12.permute_loop2.body
    (fun s st i => by unfold poseidon2.goldilocks.w12.permute_loop2.body poseidon2.goldilocks.w12.WIDTH; rfl)
    s11 state (perm12Spec z) hrep11
  refine ⟨out, ?_, hrep_out⟩
  unfold poseidon2.goldilocks.w12.permute poseidon2.goldilocks.w12.permute_loop0
    poseidon2.goldilocks.w12.permute_loop1 poseidon2.goldilocks.w12.permute_loop2
  simp only [hs1, hs2, hinit_idx 0#usize 0 rfl (by decide), hs3,
    hinit_idx 1#usize 1 rfl (by decide), hs4, hinit_idx 2#usize 2 rfl (by decide), hs5,
    hinit_idx 3#usize 3 rfl (by decide), hs6, hrest0', hs7,
    hfin_idx 0#usize 0 rfl (by decide), hs8, hfin_idx 1#usize 1 rfl (by decide), hs9,
    hfin_idx 2#usize 2 rfl (by decide), hs10, hfin_idx 3#usize 3 rfl (by decide), hs11, hout, bind_ok]

/-- **`goldilocks::poseidon2::w12::compress`** computes the domain-separated 2-to-1 compression at width 12. -/
theorem w12_compress_correct (domain : solmath_fields.goldilocks.Goldilocks) (hd : domain.val < pGL)
    (left right : Array solmath_fields.goldilocks.Goldilocks 4#usize)
    (hl : ∀ k < 4, laneGL left k < pGL) (hr : ∀ k < 4, laneGL right k < pGL) :
    ∃ d, poseidon2.goldilocks.w12.compress domain left right = .ok d ∧
      ∀ k < 4, laneGL d k < pGL ∧
        (laneGL d k : FGL) = perm12Spec
          (fun j => if j = 11 then (domain.val : FGL) else if j < 4 then (laneGL left j : FGL)
            else if j < 8 then (laneGL right (j - 4) : FGL) else 0) k := by
  obtain ⟨st1, hst1, hrep1⟩ := compress_load_generic (W := 12#usize) (by decide) (by decide)
    poseidon2.goldilocks.w12.compress_loop.body
    (fun l r st i => by unfold poseidon2.goldilocks.w12.compress_loop.body poseidon2.goldilocks.w12.DIGEST; rfl)
    left right hl hr
  have hst2_eq := updU64W st1 11#usize domain (by decide)
  have hrep2 := repGL_set hrep1 11#usize domain (by decide) hd
  obtain ⟨st3, hst3, hrep3⟩ := w12_permute_correct _ _ hrep2
  obtain ⟨d, hd', hrepd⟩ := digest4_rep (W := 12#usize) (by decide) poseidon2.goldilocks.w12.digest
    (fun _ => rfl) hrep3
  refine ⟨d, ?_, hrepd⟩
  unfold poseidon2.goldilocks.w12.compress poseidon2.goldilocks.w12.compress_loop
  simp only [hst1, hst2_eq, hst3, hd', bind_ok]

/-- **`goldilocks::poseidon2::w12::hash`** computes the domain-separated rate-8 Goldilocks Poseidon2 sponge. -/
theorem w12_hash_correct (domain : solmath_fields.goldilocks.Goldilocks) (hd : domain.val < pGL)
    (input : Slice solmath_fields.goldilocks.Goldilocks)
    (hinput : ∀ i < input.val.length, (input.val.getD i 0#u64).val < pGL) :
    let xs := input.val.map fun x => (x.val : FGL)
    ∃ d, poseidon2.goldilocks.w12.hash domain input = .ok d ∧
      ∀ k < 4, laneGL d k < pGL ∧ (laneGL d k : FGL) = hashSpecGL 8 (by decide) perm12Spec domain.val xs k :=
  hash_genericGL 12#usize 8#usize (by decide) (by decide) (by decide) perm12Spec
    poseidon2.goldilocks.w12.permute w12_permute_correct
    poseidon2.goldilocks.w12.digest (fun _ _ h => digest4_rep (by decide) _ (fun _ => rfl) h)
    (fun input x => poseidon2.goldilocks.w12.hash_loop0_loop0.body input x.1 x.2.1 x.2.2)
    (fun _ _ _ _ => by unfold poseidon2.goldilocks.w12.hash_loop0_loop0.body poseidon2.goldilocks.w12.RATE; rfl)
    (fun input x => poseidon2.goldilocks.w12.hash_loop0.body input x.1 x.2)
    (fun _ _ _ => by unfold poseidon2.goldilocks.w12.hash_loop0.body poseidon2.goldilocks.w12.hash_loop0_loop0; rfl)
    poseidon2.goldilocks.w12.hash
    (fun _ _ => by unfold poseidon2.goldilocks.w12.hash poseidon2.goldilocks.w12.hash_loop0 poseidon2.goldilocks.w12.RATE; rfl)
    domain hd input hinput

/-! ## Width 16 (`goldilocks::poseidon2::w16`) -/

/-- Plonky3 0.8.0 width-16 Goldilocks internal diagonal vector `V` (`M_I = J + Diag(V)`). -/
noncomputable def diag16 : ℕ → FGL
  | 0 => -2
  | 1 => 1
  | 2 => 2
  | 3 => (2 : FGL)⁻¹
  | 4 => 3
  | 5 => 4
  | 6 => -(2 : FGL)⁻¹
  | 7 => -3
  | 8 => -4
  | 9 => (8 : FGL)⁻¹
  | 10 => (16 : FGL)⁻¹
  | 11 => (32 : FGL)⁻¹
  | 12 => -(8 : FGL)⁻¹
  | 13 => -(16 : FGL)⁻¹
  | 14 => -(32 : FGL)⁻¹
  | 15 => ((2 ^ 32 : ℕ) : FGL)⁻¹
  | _ => 0

def initC16 (r k : ℕ) : FGL := (laneGL (poseidon2.goldilocks.w16.INITIAL.val.getD r (Array.repeat 16#usize 0#u64)) k : FGL)
def finC16 (r k : ℕ) : FGL := (laneGL (poseidon2.goldilocks.w16.FINAL.val.getD r (Array.repeat 16#usize 0#u64)) k : FGL)
def intC16 (r : ℕ) : FGL := (laneGL poseidon2.goldilocks.w16.INTERNAL r : FGL)

/-- Mathematical width-16 Goldilocks Poseidon2 permutation. -/
noncomputable def perm16Spec : (ℕ → FGL) → ℕ → FGL :=
  permutationGL 4 initC16 finC16 intC16 diag16

private theorem w16_initial_lt : ∀ r < 4, ∀ k < 16,
    laneGL (poseidon2.goldilocks.w16.INITIAL.val.getD r (Array.repeat 16#usize 0#u64)) k < pGL :=
  array2_all_lt_pGL poseidon2.goldilocks.w16.INITIAL (by unfold poseidon2.goldilocks.w16.INITIAL; decide)

private theorem w16_final_lt : ∀ r < 4, ∀ k < 16,
    laneGL (poseidon2.goldilocks.w16.FINAL.val.getD r (Array.repeat 16#usize 0#u64)) k < pGL :=
  array2_all_lt_pGL poseidon2.goldilocks.w16.FINAL (by unfold poseidon2.goldilocks.w16.FINAL; decide)

private theorem w16_internal_lt : ∀ r < 22, laneGL poseidon2.goldilocks.w16.INTERNAL r < pGL :=
  array_all_lt_pGL poseidon2.goldilocks.w16.INTERNAL (by unfold poseidon2.goldilocks.w16.INTERNAL; decide)

private theorem w16_ext_linear_correct (s : Array U64 16#usize) (z : ℕ → FGL) (hs : RepGL s z) :
    ∃ out, poseidon2.goldilocks.w16.ext_linear s = .ok out ∧ RepGL out (externalLayerGL 4 z) := by
  obtain ⟨x0, e0, v0⟩ := idxGL_n s 0#usize 0 rfl (by decide); obtain ⟨x1, e1, v1⟩ := idxGL_n s 1#usize 1 rfl (by decide)
  obtain ⟨x2, e2, v2⟩ := idxGL_n s 2#usize 2 rfl (by decide); obtain ⟨x3, e3, v3⟩ := idxGL_n s 3#usize 3 rfl (by decide)
  obtain ⟨x4, e4, v4⟩ := idxGL_n s 4#usize 4 rfl (by decide); obtain ⟨x5, e5, v5⟩ := idxGL_n s 5#usize 5 rfl (by decide)
  obtain ⟨x6, e6, v6⟩ := idxGL_n s 6#usize 6 rfl (by decide); obtain ⟨x7, e7, v7⟩ := idxGL_n s 7#usize 7 rfl (by decide)
  obtain ⟨x8, e8, v8⟩ := idxGL_n s 8#usize 8 rfl (by decide); obtain ⟨x9, e9, v9⟩ := idxGL_n s 9#usize 9 rfl (by decide)
  obtain ⟨x10, e10, v10⟩ := idxGL_n s 10#usize 10 rfl (by decide); obtain ⟨x11, e11, v11⟩ := idxGL_n s 11#usize 11 rfl (by decide)
  obtain ⟨x12, e12, v12⟩ := idxGL_n s 12#usize 12 rfl (by decide); obtain ⟨x13, e13, v13⟩ := idxGL_n s 13#usize 13 rfl (by decide)
  obtain ⟨x14, e14, v14⟩ := idxGL_n s 14#usize 14 rfl (by decide); obtain ⟨x15, e15, v15⟩ := idxGL_n s 15#usize 15 rfl (by decide)
  obtain ⟨b0, hb0, cb0, vb00, vb01, vb02, vb03⟩ := block4_correct x0 x1 x2 x3
    (by rw [v0]; exact (hs 0 (by decide)).1) (by rw [v1]; exact (hs 1 (by decide)).1)
    (by rw [v2]; exact (hs 2 (by decide)).1) (by rw [v3]; exact (hs 3 (by decide)).1)
  obtain ⟨b1, hb1, cb1, vb10, vb11, vb12, vb13⟩ := block4_correct x4 x5 x6 x7
    (by rw [v4]; exact (hs 4 (by decide)).1) (by rw [v5]; exact (hs 5 (by decide)).1)
    (by rw [v6]; exact (hs 6 (by decide)).1) (by rw [v7]; exact (hs 7 (by decide)).1)
  obtain ⟨b2, hb2, cb2, vb20, vb21, vb22, vb23⟩ := block4_correct x8 x9 x10 x11
    (by rw [v8]; exact (hs 8 (by decide)).1) (by rw [v9]; exact (hs 9 (by decide)).1)
    (by rw [v10]; exact (hs 10 (by decide)).1) (by rw [v11]; exact (hs 11 (by decide)).1)
  obtain ⟨b3, hb3, cb3, vb30, vb31, vb32, vb33⟩ := block4_correct x12 x13 x14 x15
    (by rw [v12]; exact (hs 12 (by decide)).1) (by rw [v13]; exact (hs 13 (by decide)).1)
    (by rw [v14]; exact (hs 14 (by decide)).1) (by rw [v15]; exact (hs 15 (by decide)).1)
  -- col 0
  obtain ⟨b00, eb00, db00⟩ := idxGL_n b0 0#usize 0 rfl (by decide); obtain ⟨b10, eb10, db10⟩ := idxGL_n b1 0#usize 0 rfl (by decide)
  obtain ⟨b20, eb20, db20⟩ := idxGL_n b2 0#usize 0 rfl (by decide); obtain ⟨b30, eb30, db30⟩ := idxGL_n b3 0#usize 0 rfl (by decide)
  obtain ⟨n0, hn0, cn0, vn0⟩ := neg_weak_correct b00 (by rw [db00]; exact cb0 0 (by decide))
  obtain ⟨p01, hp01, cp01, _, vp01⟩ := sub_raw_bounded n0 b10 cn0 (by rw [db10]; exact (cb1 0 (by decide)).le)
  obtain ⟨p02, hp02, cp02, _, vp02⟩ := sub_raw_bounded p01 b20 cp01 (by rw [db20]; exact (cb2 0 (by decide)).le)
  obtain ⟨sum0, hsum0, csum0, _, vsum0⟩ := sub_raw_bounded p02 b30 cp02 (by rw [db30]; exact (cb3 0 (by decide)).le)
  obtain ⟨o0, ho0, co0, vo0⟩ := sub_raw_right b00 sum0 (by rw [db00]; exact cb0 0 (by decide)) csum0
  obtain ⟨s1, hs1, ls1⟩ := updGL_n s 0#usize 0 o0 rfl (by decide)
  obtain ⟨o4, ho4, co4, vo4⟩ := sub_raw_right b10 sum0 (by rw [db10]; exact cb1 0 (by decide)) csum0
  obtain ⟨s2, hs2, ls2⟩ := updGL_n s1 4#usize 4 o4 rfl (by decide)
  obtain ⟨o8, ho8, co8, vo8⟩ := sub_raw_right b20 sum0 (by rw [db20]; exact cb2 0 (by decide)) csum0
  obtain ⟨s3, hs3, ls3⟩ := updGL_n s2 8#usize 8 o8 rfl (by decide)
  obtain ⟨o12, ho12, co12, vo12⟩ := sub_raw_right b30 sum0 (by rw [db30]; exact cb3 0 (by decide)) csum0
  obtain ⟨s4, hs4, ls4⟩ := updGL_n s3 12#usize 12 o12 rfl (by decide)
  -- col 1
  obtain ⟨b01, eb01, db01⟩ := idxGL_n b0 1#usize 1 rfl (by decide); obtain ⟨b11, eb11, db11⟩ := idxGL_n b1 1#usize 1 rfl (by decide)
  obtain ⟨b21, eb21, db21⟩ := idxGL_n b2 1#usize 1 rfl (by decide); obtain ⟨b31, eb31, db31⟩ := idxGL_n b3 1#usize 1 rfl (by decide)
  obtain ⟨n1, hn1, cn1, vn1⟩ := neg_weak_correct b01 (by rw [db01]; exact cb0 1 (by decide))
  obtain ⟨p11, hp11, cp11, _, vp11⟩ := sub_raw_bounded n1 b11 cn1 (by rw [db11]; exact (cb1 1 (by decide)).le)
  obtain ⟨p12, hp12, cp12, _, vp12⟩ := sub_raw_bounded p11 b21 cp11 (by rw [db21]; exact (cb2 1 (by decide)).le)
  obtain ⟨sum1, hsum1, csum1, _, vsum1⟩ := sub_raw_bounded p12 b31 cp12 (by rw [db31]; exact (cb3 1 (by decide)).le)
  obtain ⟨o1, ho1, co1, vo1⟩ := sub_raw_right b01 sum1 (by rw [db01]; exact cb0 1 (by decide)) csum1
  obtain ⟨s5, hs5, ls5⟩ := updGL_n s4 1#usize 1 o1 rfl (by decide)
  obtain ⟨o5, ho5, co5, vo5⟩ := sub_raw_right b11 sum1 (by rw [db11]; exact cb1 1 (by decide)) csum1
  obtain ⟨s6, hs6, ls6⟩ := updGL_n s5 5#usize 5 o5 rfl (by decide)
  obtain ⟨o9, ho9, co9, vo9⟩ := sub_raw_right b21 sum1 (by rw [db21]; exact cb2 1 (by decide)) csum1
  obtain ⟨s7, hs7, ls7⟩ := updGL_n s6 9#usize 9 o9 rfl (by decide)
  obtain ⟨o13, ho13, co13, vo13⟩ := sub_raw_right b31 sum1 (by rw [db31]; exact cb3 1 (by decide)) csum1
  obtain ⟨s8, hs8, ls8⟩ := updGL_n s7 13#usize 13 o13 rfl (by decide)
  -- col 2
  obtain ⟨b02, eb02, db02⟩ := idxGL_n b0 2#usize 2 rfl (by decide); obtain ⟨b12, eb12, db12⟩ := idxGL_n b1 2#usize 2 rfl (by decide)
  obtain ⟨b22, eb22, db22⟩ := idxGL_n b2 2#usize 2 rfl (by decide); obtain ⟨b32, eb32, db32⟩ := idxGL_n b3 2#usize 2 rfl (by decide)
  obtain ⟨n2, hn2, cn2, vn2⟩ := neg_weak_correct b02 (by rw [db02]; exact cb0 2 (by decide))
  obtain ⟨p21, hp21, cp21, _, vp21⟩ := sub_raw_bounded n2 b12 cn2 (by rw [db12]; exact (cb1 2 (by decide)).le)
  obtain ⟨p22, hp22, cp22, _, vp22⟩ := sub_raw_bounded p21 b22 cp21 (by rw [db22]; exact (cb2 2 (by decide)).le)
  obtain ⟨sum2, hsum2, csum2, _, vsum2⟩ := sub_raw_bounded p22 b32 cp22 (by rw [db32]; exact (cb3 2 (by decide)).le)
  obtain ⟨o2, ho2, co2, vo2⟩ := sub_raw_right b02 sum2 (by rw [db02]; exact cb0 2 (by decide)) csum2
  obtain ⟨s9, hs9, ls9⟩ := updGL_n s8 2#usize 2 o2 rfl (by decide)
  obtain ⟨o6, ho6, co6, vo6⟩ := sub_raw_right b12 sum2 (by rw [db12]; exact cb1 2 (by decide)) csum2
  obtain ⟨s10, hs10, ls10⟩ := updGL_n s9 6#usize 6 o6 rfl (by decide)
  obtain ⟨o10, ho10, co10, vo10⟩ := sub_raw_right b22 sum2 (by rw [db22]; exact cb2 2 (by decide)) csum2
  obtain ⟨s11, hs11, ls11⟩ := updGL_n s10 10#usize 10 o10 rfl (by decide)
  obtain ⟨o14, ho14, co14, vo14⟩ := sub_raw_right b32 sum2 (by rw [db32]; exact cb3 2 (by decide)) csum2
  obtain ⟨s12, hs12, ls12⟩ := updGL_n s11 14#usize 14 o14 rfl (by decide)
  -- col 3
  obtain ⟨b03, eb03, db03⟩ := idxGL_n b0 3#usize 3 rfl (by decide); obtain ⟨b13, eb13, db13⟩ := idxGL_n b1 3#usize 3 rfl (by decide)
  obtain ⟨b23, eb23, db23⟩ := idxGL_n b2 3#usize 3 rfl (by decide); obtain ⟨b33, eb33, db33⟩ := idxGL_n b3 3#usize 3 rfl (by decide)
  obtain ⟨n3, hn3, cn3, vn3⟩ := neg_weak_correct b03 (by rw [db03]; exact cb0 3 (by decide))
  obtain ⟨p31, hp31, cp31, _, vp31⟩ := sub_raw_bounded n3 b13 cn3 (by rw [db13]; exact (cb1 3 (by decide)).le)
  obtain ⟨p32, hp32, cp32, _, vp32⟩ := sub_raw_bounded p31 b23 cp31 (by rw [db23]; exact (cb2 3 (by decide)).le)
  obtain ⟨sum3, hsum3, csum3, _, vsum3⟩ := sub_raw_bounded p32 b33 cp32 (by rw [db33]; exact (cb3 3 (by decide)).le)
  obtain ⟨o3, ho3, co3, vo3⟩ := sub_raw_right b03 sum3 (by rw [db03]; exact cb0 3 (by decide)) csum3
  obtain ⟨s13, hs13, ls13⟩ := updGL_n s12 3#usize 3 o3 rfl (by decide)
  obtain ⟨o7, ho7, co7, vo7⟩ := sub_raw_right b13 sum3 (by rw [db13]; exact cb1 3 (by decide)) csum3
  obtain ⟨s14, hs14, ls14⟩ := updGL_n s13 7#usize 7 o7 rfl (by decide)
  obtain ⟨o11, ho11, co11, vo11⟩ := sub_raw_right b23 sum3 (by rw [db23]; exact cb2 3 (by decide)) csum3
  obtain ⟨s15, hs15, ls15⟩ := updGL_n s14 11#usize 11 o11 rfl (by decide)
  obtain ⟨o15, ho15, co15, vo15⟩ := sub_raw_right b33 sum3 (by rw [db33]; exact cb3 3 (by decide)) csum3
  obtain ⟨s16, hs16, ls16⟩ := updGL_n s15 15#usize 15 o15 rfl (by decide)
  refine ⟨s16, ?_, ?_⟩
  · unfold poseidon2.goldilocks.w16.ext_linear
    simp only [goldilocks_sub_raw, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, hb0, hb1, hb2, hb3,
      eb00, eb10, eb20, eb30, hn0, hp01, hp02, hsum0, ho0, hs1, ho4, hs2, ho8, hs3, ho12, hs4,
      eb01, eb11, eb21, eb31, hn1, hp11, hp12, hsum1, ho1, hs5, ho5, hs6, ho9, hs7, ho13, hs8,
      eb02, eb12, eb22, eb32, hn2, hp21, hp22, hsum2, ho2, hs9, ho6, hs10, ho10, hs11, ho14, hs12,
      eb03, eb13, eb23, eb33, hn3, hp31, hp32, hsum3, ho3, hs13, ho7, hs14, ho11, hs15, ho15, hs16, bind_ok]
  · intro k hk
    have hz : ∀ j < 16, (laneGL s j : FGL) = z j := fun j hj => (hs j hj).2
    rw [v0, hz 0 (by decide), v1, hz 1 (by decide), v2, hz 2 (by decide), v3, hz 3 (by decide)] at vb00 vb01 vb02 vb03
    rw [v4, hz 4 (by decide), v5, hz 5 (by decide), v6, hz 6 (by decide), v7, hz 7 (by decide)] at vb10 vb11 vb12 vb13
    rw [v8, hz 8 (by decide), v9, hz 9 (by decide), v10, hz 10 (by decide), v11, hz 11 (by decide)] at vb20 vb21 vb22 vb23
    rw [v12, hz 12 (by decide), v13, hz 13 (by decide), v14, hz 14 (by decide), v15, hz 15 (by decide)] at vb30 vb31 vb32 vb33
    have hk16 : k < 16 := hk
    interval_cases k
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co0, ?_⟩; rw [vo0, vsum0, vp02, vp01, vn0, db00, db10, db20, db30, vb00, vb10, vb20, vb30]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co1, ?_⟩; rw [vo1, vsum1, vp12, vp11, vn1, db01, db11, db21, db31, vb01, vb11, vb21, vb31]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co2, ?_⟩; rw [vo2, vsum2, vp22, vp21, vn2, db02, db12, db22, db32, vb02, vb12, vb22, vb32]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co3, ?_⟩; rw [vo3, vsum3, vp32, vp31, vn3, db03, db13, db23, db33, vb03, vb13, vb23, vb33]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co4, ?_⟩; rw [vo4, vsum0, vp02, vp01, vn0, db00, db10, db20, db30, vb00, vb10, vb20, vb30]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co5, ?_⟩; rw [vo5, vsum1, vp12, vp11, vn1, db01, db11, db21, db31, vb01, vb11, vb21, vb31]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co6, ?_⟩; rw [vo6, vsum2, vp22, vp21, vn2, db02, db12, db22, db32, vb02, vb12, vb22, vb32]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co7, ?_⟩; rw [vo7, vsum3, vp32, vp31, vn3, db03, db13, db23, db33, vb03, vb13, vb23, vb33]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co8, ?_⟩; rw [vo8, vsum0, vp02, vp01, vn0, db00, db10, db20, db30, vb00, vb10, vb20, vb30]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co9, ?_⟩; rw [vo9, vsum1, vp12, vp11, vn1, db01, db11, db21, db31, vb01, vb11, vb21, vb31]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co10, ?_⟩; rw [vo10, vsum2, vp22, vp21, vn2, db02, db12, db22, db32, vb02, vb12, vb22, vb32]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co11, ?_⟩; rw [vo11, vsum3, vp32, vp31, vn3, db03, db13, db23, db33, vb03, vb13, vb23, vb33]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co12, ?_⟩; rw [vo12, vsum0, vp02, vp01, vn0, db00, db10, db20, db30, vb00, vb10, vb20, vb30]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co13, ?_⟩; rw [vo13, vsum1, vp12, vp11, vn1, db01, db11, db21, db31, vb01, vb11, vb21, vb31]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨co14, ?_⟩; rw [vo14, vsum2, vp22, vp21, vn2, db02, db12, db22, db32, vb02, vb12, vb22, vb32]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring
    · simp only [ls16, ↓reduceIte]
      refine ⟨co15, ?_⟩; rw [vo15, vsum3, vp32, vp31, vn3, db03, db13, db23, db33, vb03, vb13, vb23, vb33]
      unfold externalLayerGL columnsNGL blockN; simp [Finset.sum_range_succ]; try ring

private theorem w16_full_round_correct (s rc : Array U64 16#usize) (z : ℕ → FGL)
    (hs : RepGL s z) (hrc : ∀ k < 16, laneGL rc k < pGL) :
    ∃ out, poseidon2.goldilocks.w16.full_round s rc = .ok out ∧
      RepGL out (fullRoundGL 4 (fun k => (laneGL rc k : FGL)) z) := by
  obtain ⟨s1, hs1, hrep1⟩ := full_round_loop_generic (W := 16#usize) (by decide)
    poseidon2.goldilocks.w16.full_round_loop.body
    (fun rc s i => by unfold poseidon2.goldilocks.w16.full_round_loop.body poseidon2.goldilocks.w16.WIDTH; rw [goldilocks_add_raw])
    s rc z hs hrc
  obtain ⟨s2, hs2, hrep2⟩ := w16_ext_linear_correct s1 _ hrep1
  exact ⟨s2, by unfold poseidon2.goldilocks.w16.full_round poseidon2.goldilocks.w16.full_round_loop; simp only [hs1, hs2, bind_ok], hrep2⟩

private theorem w16_partial_step_correct (s : Array U64 16#usize) (rest rc : U64) (z : ℕ → FGL)
    (hs : RepGL s z) (hrc : rc.val < pGL)
    (hrest_c : rest.val < pGL) (hrest_v : (rest.val : FGL) = -(∑ j ∈ Finset.Ico 1 16, z j)) :
    ∃ (rest' : U64) (s' : Array U64 16#usize),
      poseidon2.goldilocks.w16.partial_step s rest rc = .ok (rest', s') ∧
      RepGL s' (partialRoundGL 16 diag16 (rc.val : FGL) z) ∧
      rest'.val < pGL ∧ (rest'.val : FGL) = -(∑ j ∈ Finset.Ico 1 16, partialRoundGL 16 diag16 (rc.val : FGL) z j) := by
  obtain ⟨s0, e0, d0⟩ := idxGL_n s 0#usize 0 rfl (by decide)
  obtain ⟨a0, ha0, _, va0⟩ := add_raw_correct s0 rc (by rw [d0]; exact (hs 0 (by decide)).1) hrc
  obtain ⟨x0, hx0, cx0, vx0⟩ := sbox_correct a0
  obtain ⟨sum, hsum, csum, vsum⟩ := sub_raw_correct x0 rest cx0 hrest_c
  obtain ⟨m, hm, cm, vm⟩ := sub_raw_correct rest x0 hrest_c cx0
  have vneg : (m.val : FGL) = -(sum.val : FGL) := by rw [vm, vsum]; ring
  obtain ⟨t0, ht0, ct0, vt0⟩ := sub_raw_correct sum x0 csum cx0
  obtain ⟨v0, hv0, cv0, vv0⟩ := sub_raw_correct t0 x0 ct0 cx0
  obtain ⟨s1, hs1, ls1⟩ := updGL_n s 0#usize 0 v0 rfl (by decide)
  obtain ⟨r1, e1, d1⟩ := idxGL_n s1 1#usize 1 rfl (by decide)
  have c1_in : r1.val < pGL := by rw [d1, ls1]; exact (hs 1 (by decide)).1
  obtain ⟨v1, hv1, cv1, vv1⟩ := sub_raw_correct r1 m c1_in cm
  obtain ⟨s2, hs2, ls2⟩ := updGL_n s1 1#usize 1 v1 rfl (by decide)
  obtain ⟨nr1, hnr1, cnr1, vnr1⟩ := sub_raw_correct 0#u64 v1 pGL_pos cv1
  obtain ⟨r2, e2, d2⟩ := idxGL_n s2 2#usize 2 rfl (by decide)
  have c2_in : r2.val < pGL := by rw [d2, ls2, ls1]; exact (hs 2 (by decide)).1
  obtain ⟨t2a, ht2a, ct2a, vt2a⟩ := sub_raw_correct m r2 cm c2_in
  obtain ⟨v2, hv2, cv2, vv2⟩ := sub_raw_correct r2 t2a c2_in ct2a
  obtain ⟨s3, hs3, ls3⟩ := updGL_n s2 2#usize 2 v2 rfl (by decide)
  obtain ⟨nr2, hnr2, cnr2, vnr2⟩ := sub_raw_correct nr1 v2 cnr1 cv2
  obtain ⟨r3, e3, d3⟩ := idxGL_n s3 3#usize 3 rfl (by decide)
  have c3_in : r3.val < pGL := by rw [d3, ls3, ls2, ls1]; exact (hs 3 (by decide)).1
  obtain ⟨t3, ht3, ct3, vt3⟩ := div2_correct r3 c3_in
  obtain ⟨v3, hv3, cv3, vv3⟩ := sub_raw_correct t3 m ct3 cm
  obtain ⟨s4, hs4, ls4⟩ := updGL_n s3 3#usize 3 v3 rfl (by decide)
  obtain ⟨nr3, hnr3, cnr3, vnr3⟩ := sub_raw_correct nr2 v3 cnr2 cv3
  obtain ⟨r4, e4, d4⟩ := idxGL_n s4 4#usize 4 rfl (by decide)
  have c4_in : r4.val < pGL := by rw [d4, ls4, ls3, ls2, ls1]; exact (hs 4 (by decide)).1
  obtain ⟨t4a, ht4a, ct4a, vt4a⟩ := sub_raw_correct m r4 cm c4_in
  obtain ⟨t4b, ht4b, ct4b, vt4b⟩ := sub_raw_correct t4a r4 ct4a c4_in
  obtain ⟨v4, hv4, cv4, vv4⟩ := sub_raw_correct r4 t4b c4_in ct4b
  obtain ⟨s5, hs5, ls5⟩ := updGL_n s4 4#usize 4 v4 rfl (by decide)
  obtain ⟨nr4, hnr4, cnr4, vnr4⟩ := sub_raw_correct nr3 v4 cnr3 cv4
  obtain ⟨r5, e5, d5⟩ := idxGL_n s5 5#usize 5 rfl (by decide)
  have c5_in : r5.val < pGL := by rw [d5, ls5, ls4, ls3, ls2, ls1]; exact (hs 5 (by decide)).1
  obtain ⟨t5a, ht5a, ct5a, vt5a⟩ := sub_raw_correct m r5 cm c5_in
  obtain ⟨t5b, ht5b, ct5b, vt5b⟩ := sub_raw_correct t5a r5 ct5a c5_in
  obtain ⟨t5c, ht5c, ct5c, vt5c⟩ := sub_raw_correct t5b r5 ct5b c5_in
  obtain ⟨v5, hv5, cv5, vv5⟩ := sub_raw_correct r5 t5c c5_in ct5c
  obtain ⟨s6, hs6, ls6⟩ := updGL_n s5 5#usize 5 v5 rfl (by decide)
  obtain ⟨nr5, hnr5, cnr5, vnr5⟩ := sub_raw_correct nr4 v5 cnr4 cv5
  obtain ⟨r6, e6, d6⟩ := idxGL_n s6 6#usize 6 rfl (by decide)
  have c6_in : r6.val < pGL := by rw [d6, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 6 (by decide)).1
  obtain ⟨t6, ht6, ct6, vt6⟩ := div2_correct r6 c6_in
  obtain ⟨v6, hv6, cv6, vv6⟩ := sub_raw_correct sum t6 csum ct6
  obtain ⟨s7, hs7, ls7⟩ := updGL_n s6 6#usize 6 v6 rfl (by decide)
  obtain ⟨nr6, hnr6, cnr6, vnr6⟩ := sub_raw_correct nr5 v6 cnr5 cv6
  obtain ⟨r7, e7, d7⟩ := idxGL_n s7 7#usize 7 rfl (by decide)
  have c7_in : r7.val < pGL := by rw [d7, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 7 (by decide)).1
  obtain ⟨t7a, ht7a, ct7a, vt7a⟩ := sub_raw_correct sum r7 csum c7_in
  obtain ⟨t7b, ht7b, ct7b, vt7b⟩ := sub_raw_correct t7a r7 ct7a c7_in
  obtain ⟨v7, hv7, cv7, vv7⟩ := sub_raw_correct t7b r7 ct7b c7_in
  obtain ⟨s8, hs8, ls8⟩ := updGL_n s7 7#usize 7 v7 rfl (by decide)
  obtain ⟨nr7, hnr7, cnr7, vnr7⟩ := sub_raw_correct nr6 v7 cnr6 cv7
  obtain ⟨r8, e8, d8⟩ := idxGL_n s8 8#usize 8 rfl (by decide)
  have c8_in : r8.val < pGL := by rw [d8, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 8 (by decide)).1
  obtain ⟨t8a, ht8a, ct8a, vt8a⟩ := sub_raw_correct sum r8 csum c8_in
  obtain ⟨t8b, ht8b, ct8b, vt8b⟩ := sub_raw_correct t8a r8 ct8a c8_in
  obtain ⟨t8c, ht8c, ct8c, vt8c⟩ := sub_raw_correct t8b r8 ct8b c8_in
  obtain ⟨v8, hv8, cv8, vv8⟩ := sub_raw_correct t8c r8 ct8c c8_in
  obtain ⟨s9, hs9, ls9⟩ := updGL_n s8 8#usize 8 v8 rfl (by decide)
  obtain ⟨nr8, hnr8, cnr8, vnr8⟩ := sub_raw_correct nr7 v8 cnr7 cv8
  obtain ⟨r9, e9, d9⟩ := idxGL_n s9 9#usize 9 rfl (by decide)
  have c9_in : r9.val < pGL := by rw [d9, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 9 (by decide)).1
  obtain ⟨t9, ht9, ct9, vt9⟩ := div8_correct r9 c9_in
  obtain ⟨v9, hv9, cv9, vv9⟩ := sub_raw_correct t9 m ct9 cm
  obtain ⟨s10, hs10, ls10⟩ := updGL_n s9 9#usize 9 v9 rfl (by decide)
  obtain ⟨nr9, hnr9, cnr9, vnr9⟩ := sub_raw_correct nr8 v9 cnr8 cv9
  obtain ⟨r10, e10, d10⟩ := idxGL_n s10 10#usize 10 rfl (by decide)
  have c10_in : r10.val < pGL := by rw [d10, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 10 (by decide)).1
  obtain ⟨t10, ht10, ct10, vt10⟩ := div16_correct r10 c10_in
  obtain ⟨v10, hv10, cv10, vv10⟩ := sub_raw_correct t10 m ct10 cm
  obtain ⟨s11, hs11, ls11⟩ := updGL_n s10 10#usize 10 v10 rfl (by decide)
  obtain ⟨nr10, hnr10, cnr10, vnr10⟩ := sub_raw_correct nr9 v10 cnr9 cv10
  obtain ⟨r11, e11, d11⟩ := idxGL_n s11 11#usize 11 rfl (by decide)
  have c11_in : r11.val < pGL := by rw [d11, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 11 (by decide)).1
  obtain ⟨t11, ht11, ct11, vt11⟩ := div32_correct r11 c11_in
  obtain ⟨v11, hv11, cv11, vv11⟩ := sub_raw_correct t11 m ct11 cm
  obtain ⟨s12, hs12, ls12⟩ := updGL_n s11 11#usize 11 v11 rfl (by decide)
  obtain ⟨nr11, hnr11, cnr11, vnr11⟩ := sub_raw_correct nr10 v11 cnr10 cv11
  obtain ⟨r12, e12, d12⟩ := idxGL_n s12 12#usize 12 rfl (by decide)
  have c12_in : r12.val < pGL := by rw [d12, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 12 (by decide)).1
  obtain ⟨t12, ht12, ct12, vt12⟩ := div8_correct r12 c12_in
  obtain ⟨v12, hv12, cv12, vv12⟩ := sub_raw_correct sum t12 csum ct12
  obtain ⟨s13, hs13, ls13⟩ := updGL_n s12 12#usize 12 v12 rfl (by decide)
  obtain ⟨nr12, hnr12, cnr12, vnr12⟩ := sub_raw_correct nr11 v12 cnr11 cv12
  obtain ⟨r13, e13, d13⟩ := idxGL_n s13 13#usize 13 rfl (by decide)
  have c13_in : r13.val < pGL := by rw [d13, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 13 (by decide)).1
  obtain ⟨t13, ht13, ct13, vt13⟩ := div16_correct r13 c13_in
  obtain ⟨v13, hv13, cv13, vv13⟩ := sub_raw_correct sum t13 csum ct13
  obtain ⟨s14, hs14, ls14⟩ := updGL_n s13 13#usize 13 v13 rfl (by decide)
  obtain ⟨nr13, hnr13, cnr13, vnr13⟩ := sub_raw_correct nr12 v13 cnr12 cv13
  obtain ⟨r14, e14, d14⟩ := idxGL_n s14 14#usize 14 rfl (by decide)
  have c14_in : r14.val < pGL := by rw [d14, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 14 (by decide)).1
  obtain ⟨t14, ht14, ct14, vt14⟩ := div32_correct r14 c14_in
  obtain ⟨v14, hv14, cv14, vv14⟩ := sub_raw_correct sum t14 csum ct14
  obtain ⟨s15, hs15, ls15⟩ := updGL_n s14 14#usize 14 v14 rfl (by decide)
  obtain ⟨nr14, hnr14, cnr14, vnr14⟩ := sub_raw_correct nr13 v14 cnr13 cv14
  obtain ⟨r15, e15, d15⟩ := idxGL_n s15 15#usize 15 rfl (by decide)
  have c15_in : r15.val < pGL := by rw [d15, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1]; exact (hs 15 (by decide)).1
  obtain ⟨t15, ht15, ct15, vt15⟩ := div2_32_correct r15 c15_in
  obtain ⟨v15, hv15, cv15, vv15⟩ := sub_raw_correct t15 m ct15 cm
  obtain ⟨s16, hs16, ls16⟩ := updGL_n s15 15#usize 15 v15 rfl (by decide)
  obtain ⟨nr15, hnr15, cnr15, vnr15⟩ := sub_raw_correct nr14 v15 cnr14 cv15
  have hsum_eq : (sum.val : FGL) = ∑ j ∈ Finset.range 16, (if j = 0 then (z 0 + (rc.val : FGL)) ^ 7 else z j) := by
    have hsplit : ∑ j ∈ Finset.range 16, (if j = 0 then (z 0 + (rc.val : FGL)) ^ 7 else z j) =
        (z 0 + (rc.val : FGL)) ^ 7 + ∑ j ∈ Finset.Ico 1 16, z j := by
      have h1 : Finset.range 16 = insert 0 (Finset.Ico 1 16) := by decide
      rw [h1, Finset.sum_insert (by decide)]; simp only [↓reduceIte]
      exact congrArg _ (Finset.sum_congr rfl fun j hj => ite_eq_right (by have := (Finset.mem_Ico.mp hj).1; omega))
    rw [hsplit, vsum, hrest_v, vx0, va0, d0, (hs 0 (by decide)).2]; try ring
  have hrep : RepGL s16 (partialRoundGL 16 diag16 (rc.val : FGL) z) := by
    intro k hk
    have hk16 : k < 16 := hk
    interval_cases k
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv0, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv0, vt0, vx0, va0, d0, (hs 0 (by decide)).2]; simp; ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv1, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv1, vneg, d1]; simp only [ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 1 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv2, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv2, vt2a, vneg, d2]; simp only [ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 2 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv3, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv3, vt3, vneg, d3]; simp only [ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 3 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv4, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv4, vt4b, vt4a, vneg, d4]; simp only [ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 4 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv5, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv5, vt5c, vt5b, vt5a, vneg, d5]; simp only [ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 5 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv6, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv6, vt6, d6]; simp only [ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 6 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv7, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv7, vt7b, vt7a, d7]; simp only [ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 7 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv8, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv8, vt8c, vt8b, vt8a, d8]; simp only [ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 8 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv9, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv9, vt9, vneg, d9]; simp only [ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 9 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, ls11, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv10, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv10, vt10, vneg, d10]; simp only [ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 10 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, ls13, ls12, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv11, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv11, vt11, vneg, d11]; simp only [ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 11 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, ls13, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv12, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv12, vt12, d12]; simp only [ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 12 (by decide)).2]; try ring
    · simp only [ls16, ls15, ls14, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv13, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv13, vt13, d13]; simp only [ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 13 (by decide)).2]; try ring
    · simp only [ls16, ls15, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨cv14, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv14, vt14, d14]; simp only [ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 14 (by decide)).2]; try ring
    · simp only [ls16, ↓reduceIte]
      refine ⟨cv15, ?_⟩; unfold partialRoundGL internalLayerGL diag16
      rw [← hsum_eq, vv15, vt15, vneg, d15]; simp only [ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, ls1, Nat.reduceEqDiff, ↓reduceIte, (hs 15 (by decide)).2]; try ring
  refine ⟨nr15, s16, ?_, hrep, cnr15, ?_⟩
  · unfold poseidon2.goldilocks.w16.partial_step
    simp only [goldilocks_add_raw, goldilocks_sub_raw, e0, ha0, hx0, hsum, hm, ht0, hv0, hs1,
      e1, hv1, hs2, hnr1,
      e2, ht2a, hv2, hs3, hnr2,
      e3, ht3, hv3, hs4, hnr3,
      e4, ht4a, ht4b, hv4, hs5, hnr4,
      e5, ht5a, ht5b, ht5c, hv5, hs6, hnr5,
      e6, ht6, hv6, hs7, hnr6,
      e7, ht7a, ht7b, hv7, hs8, hnr7,
      e8, ht8a, ht8b, ht8c, hv8, hs9, hnr8,
      e9, ht9, hv9, hs10, hnr9,
      e10, ht10, hv10, hs11, hnr10,
      e11, ht11, hv11, hs12, hnr11,
      e12, ht12, hv12, hs13, hnr12,
      e13, ht13, hv13, hs14, hnr13,
      e14, ht14, hv14, hs15, hnr14,
      e15, ht15, hv15, hs16, hnr15, bind_ok]
  · rw [vnr15, vnr14, vnr13, vnr12, vnr11, vnr10, vnr9, vnr8, vnr7, vnr6, vnr5, vnr4, vnr3, vnr2, vnr1]
    rw [show (0#u64).val = 0 by rfl, Nat.cast_zero]
    have hico : Finset.Ico 1 16 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
    rw [hico]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_add, Nat.cast_zero, zero_add]
    have e1' : (v1.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 1 := by
      have := (hrep 1 (by decide)).2; simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, ls2, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e2' : (v2.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 2 := by
      have := (hrep 2 (by decide)).2; simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, ls3, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e3' : (v3.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 3 := by
      have := (hrep 3 (by decide)).2; simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, ls4, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e4' : (v4.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 4 := by
      have := (hrep 4 (by decide)).2; simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, ls5, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e5' : (v5.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 5 := by
      have := (hrep 5 (by decide)).2; simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, ls6, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e6' : (v6.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 6 := by
      have := (hrep 6 (by decide)).2; simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, ls7, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e7' : (v7.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 7 := by
      have := (hrep 7 (by decide)).2; simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, ls8, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e8' : (v8.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 8 := by
      have := (hrep 8 (by decide)).2; simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, ls9, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e9' : (v9.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 9 := by
      have := (hrep 9 (by decide)).2; simp only [ls16, ls15, ls14, ls13, ls12, ls11, ls10, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e10' : (v10.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 10 := by
      have := (hrep 10 (by decide)).2; simp only [ls16, ls15, ls14, ls13, ls12, ls11, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e11' : (v11.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 11 := by
      have := (hrep 11 (by decide)).2; simp only [ls16, ls15, ls14, ls13, ls12, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e12' : (v12.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 12 := by
      have := (hrep 12 (by decide)).2; simp only [ls16, ls15, ls14, ls13, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e13' : (v13.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 13 := by
      have := (hrep 13 (by decide)).2; simp only [ls16, ls15, ls14, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e14' : (v14.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 14 := by
      have := (hrep 14 (by decide)).2; simp only [ls16, ls15, Nat.reduceEqDiff, ↓reduceIte] at this; exact this
    have e15' : (v15.val : FGL) = partialRoundGL 16 diag16 (rc.val : FGL) z 15 := by
      have := (hrep 15 (by decide)).2; simp only [ls16, ↓reduceIte] at this; exact this
    rw [e1', e2', e3', e4', e5', e6', e7', e8', e9', e10', e11', e12', e13', e14', e15']; ring

/-- **`goldilocks::poseidon2::w16::permute`** computes the width-16 Goldilocks Poseidon2 permutation. -/
theorem w16_permute_correct (state : Array solmath_fields.goldilocks.Goldilocks 16#usize) (z : ℕ → FGL)
    (h : RepGL state z) :
    ∃ out, poseidon2.goldilocks.w16.permute state = .ok out ∧ RepGL out (perm16Spec z) := by
  obtain ⟨s1, hs1, hrep1⟩ := copy_loop_generic (W := 16#usize) (by decide)
    poseidon2.goldilocks.w16.permute_loop0.body
    (fun st s i => by unfold poseidon2.goldilocks.w16.permute_loop0.body poseidon2.goldilocks.w16.WIDTH; simp only [solmath_fields.goldilocks.Goldilocks.get, bind_ok])
    state (Array.repeat 16#usize 0#u64) z h
  obtain ⟨s2, hs2, hrep2⟩ := w16_ext_linear_correct s1 z hrep1
  have hinit_idx : ∀ (i : Usize) (n : ℕ), i.val = n → n < 4 →
      Array.index_usize poseidon2.goldilocks.w16.INITIAL i =
        .ok (poseidon2.goldilocks.w16.INITIAL.val.getD n (Array.repeat 16#usize 0#u64)) := by
    intro i n e hn; rw [← e, index_ok _ i (by change i.val < 4; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [lenGL]; change i.val < 4; omega)]
  have hfin_idx : ∀ (i : Usize) (n : ℕ), i.val = n → n < 4 →
      Array.index_usize poseidon2.goldilocks.w16.FINAL i =
        .ok (poseidon2.goldilocks.w16.FINAL.val.getD n (Array.repeat 16#usize 0#u64)) := by
    intro i n e hn; rw [← e, index_ok _ i (by change i.val < 4; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [lenGL]; change i.val < 4; omega)]
  obtain ⟨s3, hs3, hrep3⟩ := w16_full_round_correct s2 _ _ hrep2 (w16_initial_lt 0 (by decide))
  obtain ⟨s4, hs4, hrep4⟩ := w16_full_round_correct s3 _ _ hrep3 (w16_initial_lt 1 (by decide))
  obtain ⟨s5, hs5, hrep5⟩ := w16_full_round_correct s4 _ _ hrep4 (w16_initial_lt 2 (by decide))
  obtain ⟨s6, hs6, hrep6⟩ := w16_full_round_correct s5 _ _ hrep5 (w16_initial_lt 3 (by decide))
  let z_mid := fullRoundGL 4 (initC16 3) (fullRoundGL 4 (initC16 2) (fullRoundGL 4 (initC16 1) (fullRoundGL 4 (initC16 0) (externalLayerGL 4 z))))
  have hrep6' : RepGL s6 z_mid := hrep6
  obtain ⟨rest0, hrest0, crest0, vrest0⟩ := sum_rest_generic (W := 16#usize) (by decide) (by decide)
    poseidon2.goldilocks.w16.neg_sum_rest_loop.body
    (fun s nr i => by unfold poseidon2.goldilocks.w16.neg_sum_rest_loop.body poseidon2.goldilocks.w16.WIDTH; rw [goldilocks_sub_raw])
    s6 z_mid hrep6'
  have hrest0' : poseidon2.goldilocks.w16.neg_sum_rest s6 = .ok rest0 := by
    unfold poseidon2.goldilocks.w16.neg_sum_rest poseidon2.goldilocks.w16.neg_sum_rest_loop; exact hrest0
  obtain ⟨s7, hs7, hrep7⟩ :=
    loop_spec (fun (s, rest, r) => poseidon2.goldilocks.w16.permute_loop1.body s rest r)
      (fun n x => x.2.2.val + n = 22 ∧
        RepGL x.1 (roundsGL (fun r => partialRoundGL 16 diag16 (intC16 r)) x.2.2.val z_mid) ∧
        x.2.1.val < pGL ∧
        (x.2.1.val : FGL) = -(∑ j ∈ Finset.Ico 1 16, roundsGL (fun r => partialRoundGL 16 diag16 (intC16 r)) x.2.2.val z_mid j))
      (fun t => RepGL t (roundsGL (fun r => partialRoundGL 16 diag16 (intC16 r)) 22 z_mid))
      (by
        rintro n ⟨u, rest, r⟩ ⟨hn, hrep, hrc, hrv⟩
        dsimp only at hn hrep hrc hrv ⊢
        have hr : r.val < 22 := by omega
        have hlt : r < 22#usize := hr
        obtain ⟨rc, erc, vrc⟩ := idxGL poseidon2.goldilocks.w16.INTERNAL r hr
        have hrc_lt : rc.val < pGL := by rw [vrc]; exact w16_internal_lt r.val hr
        obtain ⟨rest1, u1, hstep, hrep1, crest1, vrest1⟩ := w16_partial_step_correct u rest rc _ hrep hrc_lt hrc hrv
        have hrs : (core.num.Usize.wrapping_add r 1#usize).val = r.val + 1 := nextGL (W := 22#usize) (by decide) r hr
        unfold poseidon2.goldilocks.w16.permute_loop1.body
        simp only [hlt, ↓reduceIte, erc, hstep, Std.bind_tc_ok, lift, bind_ok]
        refine ⟨_, rfl, by dsimp only; omega, ?_, crest1, ?_⟩
        · dsimp only; rw [hrs]; change RepGL u1 (partialRoundGL 16 diag16 (intC16 r.val) _)
          unfold intC16; rwa [← vrc]
        · dsimp only; rw [hrs]; change (rest1.val : FGL) = -(∑ j ∈ Finset.Ico 1 16, partialRoundGL 16 diag16 (intC16 r.val) _ j)
          unfold intC16; rwa [← vrc])
      (by
        rintro ⟨u, rest, r⟩ ⟨hn, hrep, _, _⟩
        dsimp only at hn hrep ⊢
        have hr22 : r.val = 22 := by omega
        have hnl : ¬ r < 22#usize := by change ¬ r.val < 22; omega
        unfold poseidon2.goldilocks.w16.permute_loop1.body
        simp only [hnl, ↓reduceIte]
        exact ⟨u, rfl, by rwa [← hr22]⟩)
      22 (s6, rest0, 0#usize) ⟨rfl, hrep6', crest0, vrest0⟩
  obtain ⟨s8, hs8, hrep8⟩ := w16_full_round_correct s7 _ _ hrep7 (w16_final_lt 0 (by decide))
  obtain ⟨s9, hs9, hrep9⟩ := w16_full_round_correct s8 _ _ hrep8 (w16_final_lt 1 (by decide))
  obtain ⟨s10, hs10, hrep10⟩ := w16_full_round_correct s9 _ _ hrep9 (w16_final_lt 2 (by decide))
  obtain ⟨s11, hs11, hrep11⟩ := w16_full_round_correct s10 _ _ hrep10 (w16_final_lt 3 (by decide))
  have hrep11' : RepGL s11 (perm16Spec z) := by
    unfold perm16Spec permutationGL
    rw [roundsGL_4 (fun r => fullRoundGL 4 (finC16 r)), roundsGL_4 (fun r => fullRoundGL 4 (initC16 r))]
    exact hrep11
  obtain ⟨out, hout, hrep_out⟩ := copy_reduce_loop_generic (W := 16#usize) (by decide)
    poseidon2.goldilocks.w16.permute_loop2.body
    (fun s st i => by unfold poseidon2.goldilocks.w16.permute_loop2.body poseidon2.goldilocks.w16.WIDTH; rfl)
    s11 state (perm16Spec z) hrep11'
  refine ⟨out, ?_, hrep_out⟩
  unfold poseidon2.goldilocks.w16.permute poseidon2.goldilocks.w16.permute_loop0
    poseidon2.goldilocks.w16.permute_loop1 poseidon2.goldilocks.w16.permute_loop2
  simp only [hs1, hs2, hinit_idx 0#usize 0 rfl (by decide), hs3,
    hinit_idx 1#usize 1 rfl (by decide), hs4, hinit_idx 2#usize 2 rfl (by decide), hs5,
    hinit_idx 3#usize 3 rfl (by decide), hs6, hrest0', hs7,
    hfin_idx 0#usize 0 rfl (by decide), hs8, hfin_idx 1#usize 1 rfl (by decide), hs9,
    hfin_idx 2#usize 2 rfl (by decide), hs10, hfin_idx 3#usize 3 rfl (by decide), hs11, hout, bind_ok]

/-- **`goldilocks::poseidon2::w16::compress`** computes the domain-separated 2-to-1 compression at width 16. -/
theorem w16_compress_correct (domain : solmath_fields.goldilocks.Goldilocks) (hd : domain.val < pGL)
    (left right : Array solmath_fields.goldilocks.Goldilocks 4#usize)
    (hl : ∀ k < 4, laneGL left k < pGL) (hr : ∀ k < 4, laneGL right k < pGL) :
    ∃ d, poseidon2.goldilocks.w16.compress domain left right = .ok d ∧
      ∀ k < 4, laneGL d k < pGL ∧
        (laneGL d k : FGL) = perm16Spec
          (fun j => if j = 15 then (domain.val : FGL) else if j < 4 then (laneGL left j : FGL)
            else if j < 8 then (laneGL right (j - 4) : FGL) else 0) k := by
  obtain ⟨st1, hst1, hrep1⟩ := compress_load_generic (W := 16#usize) (by decide) (by decide)
    poseidon2.goldilocks.w16.compress_loop.body
    (fun l r st i => by unfold poseidon2.goldilocks.w16.compress_loop.body poseidon2.goldilocks.w16.DIGEST; rfl)
    left right hl hr
  have hst2_eq := updU64W st1 15#usize domain (by decide)
  have hrep2 := repGL_set hrep1 15#usize domain (by decide) hd
  obtain ⟨st3, hst3, hrep3⟩ := w16_permute_correct _ _ hrep2
  obtain ⟨d, hd', hrepd⟩ := digest4_rep (W := 16#usize) (by decide) poseidon2.goldilocks.w16.digest
    (fun _ => rfl) hrep3
  refine ⟨d, ?_, hrepd⟩
  unfold poseidon2.goldilocks.w16.compress poseidon2.goldilocks.w16.compress_loop
  simp only [hst1, hst2_eq, hst3, hd', bind_ok]

/-- **`goldilocks::poseidon2::w16::hash`** computes the domain-separated rate-12 Goldilocks Poseidon2 sponge. -/
theorem w16_hash_correct (domain : solmath_fields.goldilocks.Goldilocks) (hd : domain.val < pGL)
    (input : Slice solmath_fields.goldilocks.Goldilocks)
    (hinput : ∀ i < input.val.length, (input.val.getD i 0#u64).val < pGL) :
    let xs := input.val.map fun x => (x.val : FGL)
    ∃ d, poseidon2.goldilocks.w16.hash domain input = .ok d ∧
      ∀ k < 4, laneGL d k < pGL ∧ (laneGL d k : FGL) = hashSpecGL 12 (by decide) perm16Spec domain.val xs k :=
  hash_genericGL 16#usize 12#usize (by decide) (by decide) (by decide) perm16Spec
    poseidon2.goldilocks.w16.permute w16_permute_correct
    poseidon2.goldilocks.w16.digest (fun _ _ h => digest4_rep (by decide) _ (fun _ => rfl) h)
    (fun input x => poseidon2.goldilocks.w16.hash_loop0_loop0.body input x.1 x.2.1 x.2.2)
    (fun _ _ _ _ => by unfold poseidon2.goldilocks.w16.hash_loop0_loop0.body poseidon2.goldilocks.w16.RATE; rfl)
    (fun input x => poseidon2.goldilocks.w16.hash_loop0.body input x.1 x.2)
    (fun _ _ _ => by unfold poseidon2.goldilocks.w16.hash_loop0.body poseidon2.goldilocks.w16.hash_loop0_loop0; rfl)
    poseidon2.goldilocks.w16.hash
    (fun _ _ => by unfold poseidon2.goldilocks.w16.hash poseidon2.goldilocks.w16.hash_loop0 poseidon2.goldilocks.w16.RATE; rfl)
    domain hd input hinput

#print axioms w8_permute_correct
#print axioms w8_compress_correct
#print axioms w8_hash_correct
#print axioms w12_permute_correct
#print axioms w12_compress_correct
#print axioms w12_hash_correct
#print axioms w16_permute_correct
#print axioms w16_compress_correct
#print axioms w16_hash_correct

/-! ## Merkle tree proofs (`w8`, `w12`, `w16`) -/

/-- Mathematical Merkle root fold for any 4-lane Goldilocks node compression function. -/
def merkleRootSpecGL (nodeFn : (ℕ → FGL) → (ℕ → FGL) → ℕ → FGL) :
    (ℕ → FGL) → ℕ → List (ℕ → FGL) → ℕ → FGL
  | cur, _, [] => cur
  | cur, idx, sib :: rest =>
    let nxt := if idx % 2 = 1 then nodeFn sib cur else nodeFn cur sib
    merkleRootSpecGL nodeFn nxt (idx / 2) rest

private theorem merkleRootSpecGL_congr
    {nodeFn : (ℕ → FGL) → (ℕ → FGL) → ℕ → FGL}
    (hnode_congr : ∀ {l1 l2 r1 r2 : ℕ → FGL},
      (∀ k < 4, l1 k = l2 k) → (∀ k < 4, r1 k = r2 k) → ∀ k < 4, nodeFn l1 r1 k = nodeFn l2 r2 k)
    (idx : ℕ) (sibs : List (ℕ → FGL)) {f g : ℕ → FGL}
    (hfg : ∀ k < 4, f k = g k) :
    ∀ k < 4, merkleRootSpecGL nodeFn f idx sibs k = merkleRootSpecGL nodeFn g idx sibs k := by
  induction sibs generalizing f g idx with
  | nil => exact hfg
  | cons sib rest ih =>
    intro k hk
    unfold merkleRootSpecGL
    split_ifs
    · exact ih (idx / 2) (hnode_congr (fun _ _ => rfl) hfg) k hk
    · exact ih (idx / 2) (hnode_congr hfg (fun _ _ => rfl)) k hk

private theorem merkle_slice_idxGL (s : Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize))
    (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok (s.val.getD i.val (Array.repeat 4#usize 0#u64)) := by
  unfold Slice.index_usize; simp [h, List.getD_eq_getElem]

private theorem u64_and_one_valGL (x : U64) : (x &&& 1#u64).val = x.val % 2 := by
  have h := and_pow2_sub_one x 1 (by decide) 1#u64 (by decide)
  simp [h]

private theorem cast_usize_u32GL (d : Usize) (hd : d.val < 64) : (UScalar.cast .U32 d).val = d.val := by
  change (BitVec.setWidth 32 d.bv).toNat = d.bv.toNat
  rw [BitVec.toNat_setWidth]
  have hd' : d.bv.toNat < 64 := hd
  exact Nat.mod_eq_of_lt (by omega)

private theorem merkle_root_from_path_genericGL
    (nodeSpec : (ℕ → FGL) → (ℕ → FGL) → ℕ → FGL)
    (hnode_congr : ∀ {l1 l2 r1 r2 : ℕ → FGL},
      (∀ k < 4, l1 k = l2 k) → (∀ k < 4, r1 k = r2 k) → ∀ k < 4, nodeSpec l1 r1 k = nodeSpec l2 r2 k)
    (nodeFn : Array solmath_fields.goldilocks.Goldilocks 4#usize → Array solmath_fields.goldilocks.Goldilocks 4#usize →
      Result (Array solmath_fields.goldilocks.Goldilocks 4#usize))
    (hnode : ∀ left right, (∀ k < 4, laneGL left k < pGL) → (∀ k < 4, laneGL right k < pGL) →
      ∃ out, nodeFn left right = .ok out ∧ (∀ k < 4, laneGL out k < pGL) ∧
        ∀ k < 4, (laneGL out k : FGL) = nodeSpec (fun j => (laneGL left j : FGL)) (fun j => (laneGL right j : FGL)) k)
    (loopBody : Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize) →
      Array solmath_fields.goldilocks.Goldilocks 4#usize → U64 → Usize →
      Result (ControlFlow (Array solmath_fields.goldilocks.Goldilocks 4#usize × U64 × Usize) (Array solmath_fields.goldilocks.Goldilocks 4#usize)))
    (hbody : ∀ path cur idx i, loopBody path cur idx i =
      (do
        let i1 := Slice.len path
        if i < i1 then
          let i2 ← lift (idx &&& 1#u64)
          let cur1 ← if i2 = 1#u64 then
              do let a ← Slice.index_usize path i; nodeFn a cur
            else
              do let a ← Slice.index_usize path i; nodeFn cur a
          let idx1 ← lift (U64.wrapping_shr idx 1#u32)
          let i3 ← lift (core.num.Usize.wrapping_add i 1#usize)
          ok (cont (cur1, idx1, i3))
        else ok (done cur)))
    (leaf_digest : Array solmath_fields.goldilocks.Goldilocks 4#usize) (index : U64)
    (path : Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize))
    (hleaf : ∀ k < 4, laneGL leaf_digest k < pGL)
    (hpath : ∀ j < path.val.length, ∀ k < 4, laneGL (path.val.getD j (Array.repeat 4#usize 0#u64)) k < pGL) :
    ∃ out : Array solmath_fields.goldilocks.Goldilocks 4#usize,
      loop (fun (cur, idx, i) => loopBody path cur idx i) (leaf_digest, index, 0#usize) = .ok out ∧
      (∀ k < 4, laneGL out k < pGL) ∧
      ∀ k < 4, (laneGL out k : FGL) =
        merkleRootSpecGL nodeSpec (fun m => (laneGL leaf_digest m : FGL)) index.val
          (path.val.map fun s m => (laneGL s m : FGL)) k := by
  let L := path.val.length
  let target : ℕ → FGL := merkleRootSpecGL nodeSpec (fun m => (laneGL leaf_digest m : FGL)) index.val
    (path.val.map fun s m => (laneGL s m : FGL))
  have hL : (Slice.len path).val = L := by rw [Slice.len_val, Slice.length]
  refine loop_spec (fun (cur, idx, i) => loopBody path cur idx i)
    (fun n x => x.2.2.val + n = L ∧ (∀ k < 4, laneGL x.1 k < pGL) ∧
      ∀ k < 4, merkleRootSpecGL nodeSpec (fun m => (laneGL x.1 m : FGL)) x.2.1.val
        ((path.val.drop x.2.2.val).map fun s m => (laneGL s m : FGL)) k = target k)
    (fun out => (∀ k < 4, laneGL out k < pGL) ∧ ∀ k < 4, (laneGL out k : FGL) = target k)
    ?_ ?_ L (leaf_digest, index, 0#usize) ⟨by simp, hleaf, fun k _ => by simp [target]⟩
  · rintro n ⟨cur, idx, i⟩ ⟨hn, hcur, hinv⟩
    dsimp only at hn hcur hinv ⊢
    have hilt : i.val < L := by omega
    have hlt : i < Slice.len path := by change i.val < (Slice.len path).val; rw [hL]; exact hilt
    have hdrop : path.val.drop i.val = path.val.getD i.val (Array.repeat 4#usize 0#u64) :: path.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hilt]; congr 1; exact (List.getD_eq_getElem _ _ hilt).symm
    have hsib := hpath i.val hilt
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := succ_lt_valGL (L := Slice.len path) (by rw [hL]; exact hilt)
    have hshr1 : (U64.wrapping_shr idx 1#u32).val = idx.val / 2 := by
      rw [wshr_u64_val idx 1#u32 (by decide)]; rfl
    have hbit : ((idx &&& 1#u64) = 1#u64) ↔ idx.val % 2 = 1 := by
      constructor
      · intro h; have := congrArg UScalar.val h; rwa [u64_and_one_valGL] at this
      · intro h; apply UScalar.eq_of_val_eq; rw [u64_and_one_valGL]; exact h
    by_cases hb : (idx &&& 1#u64) = 1#u64
    · have hb1 : idx.val % 2 = 1 := hbit.mp hb
      obtain ⟨nxt, hnxt, hnxt_c, hnxt_v⟩ := hnode (path.val.getD i.val (Array.repeat 4#usize 0#u64)) cur hsib hcur
      refine ⟨(nxt, U64.wrapping_shr idx 1#u32, core.num.Usize.wrapping_add i 1#usize), ?_, ?_, hnxt_c, ?_⟩
      · rw [hbody]; simp only [hlt, ↓reduceIte, lift, bind_ok, hb, merkle_slice_idxGL path i hilt, hnxt]
      · dsimp only; omega
      · intro k hk; dsimp only; rw [hshr1, hi1]
        rw [merkleRootSpecGL_congr hnode_congr (idx.val / 2) _ hnxt_v k hk]
        have := hinv k hk; rw [hdrop, List.map_cons, merkleRootSpecGL, ite_eq_left hb1] at this; exact this
    · have hb0 : idx.val % 2 ≠ 1 := fun h => hb (hbit.mpr h)
      obtain ⟨nxt, hnxt, hnxt_c, hnxt_v⟩ := hnode cur (path.val.getD i.val (Array.repeat 4#usize 0#u64)) hcur hsib
      refine ⟨(nxt, U64.wrapping_shr idx 1#u32, core.num.Usize.wrapping_add i 1#usize), ?_, ?_, hnxt_c, ?_⟩
      · rw [hbody]; simp only [hlt, ↓reduceIte, lift, bind_ok, hb, merkle_slice_idxGL path i hilt, hnxt]
      · dsimp only; omega
      · intro k hk; dsimp only; rw [hshr1, hi1]
        rw [merkleRootSpecGL_congr hnode_congr (idx.val / 2) _ hnxt_v k hk]
        have := hinv k hk; rw [hdrop, List.map_cons, merkleRootSpecGL, ite_eq_right hb0] at this; exact this
  · rintro ⟨cur, idx, i⟩ ⟨hn, hcur, hinv⟩
    dsimp only at hn hcur hinv ⊢
    have hiL : i.val = L := by omega
    have hge : ¬ i < Slice.len path := by change ¬ i.val < (Slice.len path).val; rw [hL]; omega
    rw [hbody]; simp only [hge, ↓reduceIte]
    refine ⟨cur, rfl, hcur, fun k hk => ?_⟩
    have := hinv k hk; rw [hiL, List.drop_eq_nil_of_le (by omega), List.map_nil, merkleRootSpecGL] at this; exact this

private theorem digest4_eq_loopGL
    (body : Array solmath_fields.goldilocks.Goldilocks 4#usize → Array solmath_fields.goldilocks.Goldilocks 4#usize → Usize → Result (ControlFlow Usize Bool))
    (hbody : ∀ r c i, body r c i =
      (do
        if i < 4#usize then
          let g ← Array.index_usize c i
          let g1 ← Array.index_usize r i
          if g != g1 then ok (done false)
          else let i1 ← lift (core.num.Usize.wrapping_add i 1#usize); ok (cont i1)
        else ok (done true)))
    (root computed : Array solmath_fields.goldilocks.Goldilocks 4#usize) :
    ∃ b : Bool, loop (body root computed) 0#usize = .ok b ∧
      (b = true ↔ ∀ k < 4, laneGL computed k = laneGL root k) := by
  have aux : ∀ n (i : Usize), i.val + n = 4 →
      (∀ k < i.val, laneGL computed k = laneGL root k) →
      ∃ b : Bool, loop (body root computed) i = .ok b ∧
        (b = true ↔ ∀ k < 4, laneGL computed k = laneGL root k) := by
    intro n; induction n with
    | zero =>
      intro i hn hprev
      have hi : i.val = 4 := by omega
      have hge : ¬ i < 4#usize := by change ¬ i.val < 4; omega
      refine ⟨true, ?_, ⟨fun _ k hk => hprev k (by omega), fun _ => rfl⟩⟩
      rw [loop.eq_1, hbody]; simp only [hge, ↓reduceIte, bind_ok]
    | succ n ih =>
      intro i hn hprev
      have hi : i.val < 4 := by omega
      have hlt : i < 4#usize := hi
      have hc : Array.index_usize computed i = .ok (computed.val.getD i.val 0#u64) := by
        rw [index_ok computed i hi, List.getD_eq_getElem]
      have hr : Array.index_usize root i = .ok (root.val.getD i.val 0#u64) := by
        rw [index_ok root i hi, List.getD_eq_getElem]
      by_cases hne : (computed.val.getD i.val 0#u64 != root.val.getD i.val 0#u64) = true
      · have hne' : laneGL computed i.val ≠ laneGL root i.val := by
          intro e; exact (bne_iff_ne.mp hne) (UScalar.eq_of_val_eq e)
        refine ⟨false, ?_, ⟨fun h => absurd h (by decide), fun h => absurd (h i.val hi) hne'⟩⟩
        rw [loop.eq_1, hbody]; simp only [hlt, ↓reduceIte, hc, hr, bind_ok, hne]
      · have heq : laneGL computed i.val = laneGL root i.val := by
          have h : computed.val.getD i.val 0#u64 = root.val.getD i.val 0#u64 := by
            by_contra hc'; exact hne (bne_iff_ne.mpr hc')
          exact congrArg UScalar.val h
        have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := nextGL (W := 4#usize) (by decide) i hi
        obtain ⟨b, hb, hbeq⟩ := ih (core.num.Usize.wrapping_add i 1#usize) (by omega) (fun k hk => by
          by_cases hki : k = i.val
          · subst hki; exact heq
          · exact hprev k (by omega))
        refine ⟨b, ?_, hbeq⟩
        rw [loop.eq_1, hbody]; simp only [hlt, ↓reduceIte, hc, hr, bind_ok, hne, Bool.false_eq_true, lift]
        exact hb
  exact aux 4 0#usize rfl (fun k hk => by change k < 0 at hk; omega)

private theorem merkle_verify_path_genericGL
    (nodeSpec : (ℕ → FGL) → (ℕ → FGL) → ℕ → FGL)
    (rootFn : Array solmath_fields.goldilocks.Goldilocks 4#usize → U64 → Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize) →
      Result (Array solmath_fields.goldilocks.Goldilocks 4#usize))
    (hrootFn : ∀ leaf index path, (∀ k < 4, laneGL leaf k < pGL) →
      (∀ j < path.val.length, ∀ k < 4, laneGL (path.val.getD j (Array.repeat 4#usize 0#u64)) k < pGL) →
      ∃ out, rootFn leaf index path = .ok out ∧ (∀ k < 4, laneGL out k < pGL) ∧
        ∀ k < 4, (laneGL out k : FGL) =
          merkleRootSpecGL nodeSpec (fun m => (laneGL leaf m : FGL)) index.val
            (path.val.map fun s m => (laneGL s m : FGL)) k)
    (body0 body1 : Array solmath_fields.goldilocks.Goldilocks 4#usize → Array solmath_fields.goldilocks.Goldilocks 4#usize → Usize →
      Result (ControlFlow Usize Bool))
    (hb0 : ∀ r c i, body0 r c i = (do
        if i < 4#usize then
          let g ← Array.index_usize c i; let g1 ← Array.index_usize r i
          if g != g1 then ok (done false)
          else let i1 ← lift (core.num.Usize.wrapping_add i 1#usize); ok (cont i1)
        else ok (done true)))
    (hb1 : ∀ r c i, body1 r c i = (do
        if i < 4#usize then
          let g ← Array.index_usize c i; let g1 ← Array.index_usize r i
          if g != g1 then ok (done false)
          else let i1 ← lift (core.num.Usize.wrapping_add i 1#usize); ok (cont i1)
        else ok (done true)))
    (verifyFn : Array solmath_fields.goldilocks.Goldilocks 4#usize → Array solmath_fields.goldilocks.Goldilocks 4#usize → U64 →
      Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize) → Usize → Result Bool)
    (hver : ∀ root leaf index path depth, verifyFn root leaf index path depth = (do
      let i := Slice.len path
      if i != depth then ok false
      else if depth < 64#usize then
        let i1 ← lift (UScalar.cast .U32 depth)
        let i2 ← lift (U64.wrapping_shr index i1)
        if i2 != 0#u64 then ok false
        else let computed ← rootFn leaf index path; loop (body0 root computed) 0#usize
      else let computed ← rootFn leaf index path; loop (body1 root computed) 0#usize))
    (root leaf_digest : Array solmath_fields.goldilocks.Goldilocks 4#usize) (index : U64)
    (path : Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize)) (depth : Usize)
    (hroot : ∀ k < 4, laneGL root k < pGL) (hleaf : ∀ k < 4, laneGL leaf_digest k < pGL)
    (hpath : ∀ j < path.val.length, ∀ k < 4, laneGL (path.val.getD j (Array.repeat 4#usize 0#u64)) k < pGL) :
    ∃ b : Bool, verifyFn root leaf_digest index path depth = .ok b ∧
      (b = true ↔ path.val.length = depth.val ∧ index.val < 2 ^ depth.val ∧
        ∀ k < 4, (laneGL root k : FGL) =
          merkleRootSpecGL nodeSpec (fun m => (laneGL leaf_digest m : FGL)) index.val
            (path.val.map fun s m => (laneGL s m : FGL)) k) := by
  have hL : (Slice.len path).val = path.val.length := by rw [Slice.len_val, Slice.length]
  rw [hver]
  by_cases hlen : (Slice.len path != depth) = true
  · have hneq : path.val.length ≠ depth.val := by
      intro e; exact (bne_iff_ne.mp hlen) (UScalar.eq_of_val_eq (by rw [hL, e]))
    simp only [hlen, ↓reduceIte]
    exact ⟨false, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h.1 hneq⟩⟩
  · have hlen_eq : path.val.length = depth.val := by
      have h : Slice.len path = depth := by by_contra hne; exact hlen (bne_iff_ne.mpr hne)
      rw [← hL, h]
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨comp, hcomp, hcomp_c, hcomp_v⟩ := hrootFn leaf_digest index path hleaf hpath
    have hcomp_iff : (∀ k < 4, laneGL comp k = laneGL root k) ↔
        (∀ k < 4, (laneGL root k : FGL) =
          merkleRootSpecGL nodeSpec (fun m => (laneGL leaf_digest m : FGL)) index.val
            (path.val.map fun s m => (laneGL s m : FGL)) k) := by
      constructor
      · intro h k hk; rw [← h k hk]; exact hcomp_v k hk
      · intro h k hk
        have heqF : (laneGL comp k : FGL) = (laneGL root k : FGL) := (hcomp_v k hk).trans (h k hk).symm
        have hv := congrArg ZMod.val heqF
        rwa [ZMod.val_natCast_of_lt (hcomp_c k hk), ZMod.val_natCast_of_lt (hroot k hk)] at hv
    by_cases hd64 : depth < 64#usize
    · have hdlt : depth.val < 64 := hd64
      have hcast : (UScalar.cast .U32 depth).val = depth.val := cast_usize_u32GL depth hdlt
      have hshr : (U64.wrapping_shr index (UScalar.cast .U32 depth)).val = index.val / 2 ^ depth.val := by
        rw [wshr_u64_val _ _ (by omega), hcast]
      simp only [hd64, ↓reduceIte, lift, bind_ok]
      by_cases hnz : (U64.wrapping_shr index (UScalar.cast .U32 depth) != 0#u64) = true
      · have hge : ¬ index.val < 2 ^ depth.val := by
          have hne0 : index.val / 2 ^ depth.val ≠ 0 := by
            intro e; exact (bne_iff_ne.mp hnz) (UScalar.eq_of_val_eq (by rw [hshr, e]; rfl))
          intro hlt; exact hne0 (Nat.div_eq_of_lt hlt)
        simp only [hnz, ↓reduceIte]
        exact ⟨false, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h.2.1 hge⟩⟩
      · have hlt_idx : index.val < 2 ^ depth.val := by
          have h0 : index.val / 2 ^ depth.val = 0 := by
            have h : U64.wrapping_shr index (UScalar.cast .U32 depth) = 0#u64 := by
              by_contra hc; exact hnz (bne_iff_ne.mpr hc)
            have hv := congrArg UScalar.val h; rwa [hshr] at hv
          exact (Nat.div_eq_zero_iff.mp h0).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
        simp only [hnz, Bool.false_eq_true, ↓reduceIte, hcomp, bind_ok]
        obtain ⟨b, hb, hbeq⟩ := digest4_eq_loopGL body0 hb0 root comp
        exact ⟨b, hb, by rw [hbeq, hcomp_iff]; exact ⟨fun h => ⟨hlen_eq, hlt_idx, h⟩, fun h => h.2.2⟩⟩
    · have hdge : 64 ≤ depth.val := by change ¬ depth.val < 64 at hd64; omega
      have hlt_idx : index.val < 2 ^ depth.val := by
        have h64 : index.val < 2 ^ 64 := by have h := index.hBounds; rwa [UScalarTy.U64_numBits_eq] at h
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by decide) hdge)
      simp only [hd64, ↓reduceIte, hcomp, bind_ok]
      obtain ⟨b, hb, hbeq⟩ := digest4_eq_loopGL body1 hb1 root comp
      exact ⟨b, hb, by rw [hbeq, hcomp_iff]; exact ⟨fun h => ⟨hlen_eq, hlt_idx, h⟩, fun h => h.2.2⟩⟩

/-! ### Width-8 Goldilocks Merkle proofs -/

noncomputable def w8MerkleNodeSpec (l r : ℕ → FGL) : ℕ → FGL :=
  perm8Spec (fun j => if j < 4 then l j else if j < 8 then r (j - 4) else 0)

private theorem w8MerkleNodeSpec_congr {l1 l2 r1 r2 : ℕ → FGL}
    (hl : ∀ k < 4, l1 k = l2 k) (hr : ∀ k < 4, r1 k = r2 k) :
    ∀ k < 4, w8MerkleNodeSpec l1 r1 k = w8MerkleNodeSpec l2 r2 k := by
  intro k _; unfold w8MerkleNodeSpec; congr 1; funext j
  split_ifs with h1 h2
  · exact hl j h1
  · exact hr (j - 4) (by omega)
  · rfl

theorem w8_merkle_leaf_correct (domain : solmath_fields.goldilocks.Goldilocks) (hd : domain.val < pGL)
    (input : Slice solmath_fields.goldilocks.Goldilocks)
    (hinput : ∀ i < input.val.length, (input.val.getD i 0#u64).val < pGL) :
    let xs := input.val.map fun x => (x.val : FGL)
    ∃ d, poseidon2.goldilocks.w8.merkle.leaf domain input = .ok d ∧
      ∀ k < 4, laneGL d k < pGL ∧ (laneGL d k : FGL) = hashSpecGL 4 (by decide) perm8Spec domain.val xs k :=
  w8_hash_correct domain hd input hinput

theorem w8_merkle_node_correct (left right : Array solmath_fields.goldilocks.Goldilocks 4#usize)
    (hl : ∀ k < 4, laneGL left k < pGL) (hr : ∀ k < 4, laneGL right k < pGL) :
    ∃ out, poseidon2.goldilocks.w8.merkle.node left right = .ok out ∧
      (∀ k < 4, laneGL out k < pGL) ∧
      ∀ k < 4, (laneGL out k : FGL) = w8MerkleNodeSpec (fun j => (laneGL left j : FGL)) (fun j => (laneGL right j : FGL)) k := by
  unfold poseidon2.goldilocks.w8.merkle.node
  obtain ⟨out, hok, hpost⟩ := w8_compress_correct left right hl hr
  exact ⟨out, hok, fun k hk => (hpost k hk).1, fun k hk => (hpost k hk).2⟩

theorem w8_merkle_root_from_path_correct
    (leaf_digest : Array solmath_fields.goldilocks.Goldilocks 4#usize) (index : U64)
    (path : Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize))
    (hleaf : ∀ k < 4, laneGL leaf_digest k < pGL)
    (hpath : ∀ j < path.val.length, ∀ k < 4, laneGL (path.val.getD j (Array.repeat 4#usize 0#u64)) k < pGL) :
    ∃ out, poseidon2.goldilocks.w8.merkle.root_from_path leaf_digest index path = .ok out ∧
      (∀ k < 4, laneGL out k < pGL) ∧
      ∀ k < 4, (laneGL out k : FGL) =
        merkleRootSpecGL w8MerkleNodeSpec (fun m => (laneGL leaf_digest m : FGL)) index.val
          (path.val.map fun s m => (laneGL s m : FGL)) k :=
  merkle_root_from_path_genericGL w8MerkleNodeSpec w8MerkleNodeSpec_congr
    poseidon2.goldilocks.w8.merkle.node w8_merkle_node_correct
    poseidon2.goldilocks.w8.merkle.root_from_path_loop.body
    (fun _ _ _ _ => rfl) leaf_digest index path hleaf hpath

theorem w8_merkle_verify_path_correct
    (root leaf_digest : Array solmath_fields.goldilocks.Goldilocks 4#usize) (index : U64)
    (path : Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize)) (depth : Usize)
    (hroot : ∀ k < 4, laneGL root k < pGL) (hleaf : ∀ k < 4, laneGL leaf_digest k < pGL)
    (hpath : ∀ j < path.val.length, ∀ k < 4, laneGL (path.val.getD j (Array.repeat 4#usize 0#u64)) k < pGL) :
    ∃ b : Bool, poseidon2.goldilocks.w8.merkle.verify_path root leaf_digest index path depth = .ok b ∧
      (b = true ↔ path.val.length = depth.val ∧ index.val < 2 ^ depth.val ∧
        ∀ k < 4, (laneGL root k : FGL) =
          merkleRootSpecGL w8MerkleNodeSpec (fun m => (laneGL leaf_digest m : FGL)) index.val
            (path.val.map fun s m => (laneGL s m : FGL)) k) :=
  merkle_verify_path_genericGL w8MerkleNodeSpec
    poseidon2.goldilocks.w8.merkle.root_from_path w8_merkle_root_from_path_correct
    poseidon2.goldilocks.w8.merkle.verify_path_loop0.body
    poseidon2.goldilocks.w8.merkle.verify_path_loop1.body
    (fun _ _ _ => by unfold poseidon2.goldilocks.w8.merkle.verify_path_loop0.body poseidon2.goldilocks.w8.DIGEST; simp only [solmath_fields.goldilocks.Goldilocks.get, bind_ok])
    (fun _ _ _ => by unfold poseidon2.goldilocks.w8.merkle.verify_path_loop1.body poseidon2.goldilocks.w8.DIGEST; simp only [solmath_fields.goldilocks.Goldilocks.get, bind_ok])
    poseidon2.goldilocks.w8.merkle.verify_path
    (fun _ _ _ _ _ => by unfold poseidon2.goldilocks.w8.merkle.verify_path poseidon2.goldilocks.w8.merkle.verify_path_loop0 poseidon2.goldilocks.w8.merkle.verify_path_loop1; rfl)
    root leaf_digest index path depth hroot hleaf hpath

/-! ### Width-12 Goldilocks Merkle proofs -/

noncomputable def w12MerkleNodeSpec (l r : ℕ → FGL) : ℕ → FGL :=
  perm12Spec (fun j => if j = 11 then (2 : FGL) else if j < 4 then l j else if j < 8 then r (j - 4) else 0)

private theorem w12MerkleNodeSpec_congr {l1 l2 r1 r2 : ℕ → FGL}
    (hl : ∀ k < 4, l1 k = l2 k) (hr : ∀ k < 4, r1 k = r2 k) :
    ∀ k < 4, w12MerkleNodeSpec l1 r1 k = w12MerkleNodeSpec l2 r2 k := by
  intro k _; unfold w12MerkleNodeSpec; congr 1; funext j
  split_ifs with h0 h1 h2
  · rfl
  · exact hl j h1
  · exact hr (j - 4) (by omega)
  · rfl

theorem w12_merkle_leaf_correct (domain : solmath_fields.goldilocks.Goldilocks) (hd : domain.val < pGL)
    (input : Slice solmath_fields.goldilocks.Goldilocks)
    (hinput : ∀ i < input.val.length, (input.val.getD i 0#u64).val < pGL) :
    let xs := input.val.map fun x => (x.val : FGL)
    ∃ d, poseidon2.goldilocks.w12.merkle.leaf domain input = .ok d ∧
      ∀ k < 4, laneGL d k < pGL ∧ (laneGL d k : FGL) = hashSpecGL 8 (by decide) perm12Spec domain.val xs k :=
  w12_hash_correct domain hd input hinput

theorem w12_merkle_node_correct (left right : Array solmath_fields.goldilocks.Goldilocks 4#usize)
    (hl : ∀ k < 4, laneGL left k < pGL) (hr : ∀ k < 4, laneGL right k < pGL) :
    ∃ out, poseidon2.goldilocks.w12.merkle.node left right = .ok out ∧
      (∀ k < 4, laneGL out k < pGL) ∧
      ∀ k < 4, (laneGL out k : FGL) = w12MerkleNodeSpec (fun j => (laneGL left j : FGL)) (fun j => (laneGL right j : FGL)) k := by
  unfold poseidon2.goldilocks.w12.merkle.node poseidon2.goldilocks.w12.merkle.NODE_DOMAIN
  rw [goldilocks_reduce]
  obtain ⟨d2, hd2, hdom, hV2⟩ := Goldilocks.reduce_correct 2#u64
  have hdom2 : (d2.val : FGL) = 2 := by rw [hV2]; norm_num
  rw [hd2, bind_ok]
  obtain ⟨out, hok, hpost⟩ := w12_compress_correct d2 hdom left right hl hr
  refine ⟨out, hok, fun k hk => (hpost k hk).1, fun k hk => (hpost k hk).2.trans ?_⟩
  unfold w12MerkleNodeSpec; simp only [hdom2]

theorem w12_merkle_root_from_path_correct
    (leaf_digest : Array solmath_fields.goldilocks.Goldilocks 4#usize) (index : U64)
    (path : Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize))
    (hleaf : ∀ k < 4, laneGL leaf_digest k < pGL)
    (hpath : ∀ j < path.val.length, ∀ k < 4, laneGL (path.val.getD j (Array.repeat 4#usize 0#u64)) k < pGL) :
    ∃ out, poseidon2.goldilocks.w12.merkle.root_from_path leaf_digest index path = .ok out ∧
      (∀ k < 4, laneGL out k < pGL) ∧
      ∀ k < 4, (laneGL out k : FGL) =
        merkleRootSpecGL w12MerkleNodeSpec (fun m => (laneGL leaf_digest m : FGL)) index.val
          (path.val.map fun s m => (laneGL s m : FGL)) k :=
  merkle_root_from_path_genericGL w12MerkleNodeSpec w12MerkleNodeSpec_congr
    poseidon2.goldilocks.w12.merkle.node w12_merkle_node_correct
    poseidon2.goldilocks.w12.merkle.root_from_path_loop.body
    (fun _ _ _ _ => rfl) leaf_digest index path hleaf hpath

theorem w12_merkle_verify_path_correct
    (root leaf_digest : Array solmath_fields.goldilocks.Goldilocks 4#usize) (index : U64)
    (path : Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize)) (depth : Usize)
    (hroot : ∀ k < 4, laneGL root k < pGL) (hleaf : ∀ k < 4, laneGL leaf_digest k < pGL)
    (hpath : ∀ j < path.val.length, ∀ k < 4, laneGL (path.val.getD j (Array.repeat 4#usize 0#u64)) k < pGL) :
    ∃ b : Bool, poseidon2.goldilocks.w12.merkle.verify_path root leaf_digest index path depth = .ok b ∧
      (b = true ↔ path.val.length = depth.val ∧ index.val < 2 ^ depth.val ∧
        ∀ k < 4, (laneGL root k : FGL) =
          merkleRootSpecGL w12MerkleNodeSpec (fun m => (laneGL leaf_digest m : FGL)) index.val
            (path.val.map fun s m => (laneGL s m : FGL)) k) :=
  merkle_verify_path_genericGL w12MerkleNodeSpec
    poseidon2.goldilocks.w12.merkle.root_from_path w12_merkle_root_from_path_correct
    poseidon2.goldilocks.w12.merkle.verify_path_loop0.body
    poseidon2.goldilocks.w12.merkle.verify_path_loop1.body
    (fun _ _ _ => by unfold poseidon2.goldilocks.w12.merkle.verify_path_loop0.body poseidon2.goldilocks.w12.DIGEST; simp only [solmath_fields.goldilocks.Goldilocks.get, bind_ok])
    (fun _ _ _ => by unfold poseidon2.goldilocks.w12.merkle.verify_path_loop1.body poseidon2.goldilocks.w12.DIGEST; simp only [solmath_fields.goldilocks.Goldilocks.get, bind_ok])
    poseidon2.goldilocks.w12.merkle.verify_path
    (fun _ _ _ _ _ => by unfold poseidon2.goldilocks.w12.merkle.verify_path poseidon2.goldilocks.w12.merkle.verify_path_loop0 poseidon2.goldilocks.w12.merkle.verify_path_loop1; rfl)
    root leaf_digest index path depth hroot hleaf hpath

/-! ### Width-16 Goldilocks Merkle proofs -/

noncomputable def w16MerkleNodeSpec (l r : ℕ → FGL) : ℕ → FGL :=
  perm16Spec (fun j => if j = 15 then (2 : FGL) else if j < 4 then l j else if j < 8 then r (j - 4) else 0)

private theorem w16MerkleNodeSpec_congr {l1 l2 r1 r2 : ℕ → FGL}
    (hl : ∀ k < 4, l1 k = l2 k) (hr : ∀ k < 4, r1 k = r2 k) :
    ∀ k < 4, w16MerkleNodeSpec l1 r1 k = w16MerkleNodeSpec l2 r2 k := by
  intro k _; unfold w16MerkleNodeSpec; congr 1; funext j
  split_ifs with h0 h1 h2
  · rfl
  · exact hl j h1
  · exact hr (j - 4) (by omega)
  · rfl

theorem w16_merkle_leaf_correct (domain : solmath_fields.goldilocks.Goldilocks) (hd : domain.val < pGL)
    (input : Slice solmath_fields.goldilocks.Goldilocks)
    (hinput : ∀ i < input.val.length, (input.val.getD i 0#u64).val < pGL) :
    let xs := input.val.map fun x => (x.val : FGL)
    ∃ d, poseidon2.goldilocks.w16.merkle.leaf domain input = .ok d ∧
      ∀ k < 4, laneGL d k < pGL ∧ (laneGL d k : FGL) = hashSpecGL 12 (by decide) perm16Spec domain.val xs k :=
  w16_hash_correct domain hd input hinput

theorem w16_merkle_node_correct (left right : Array solmath_fields.goldilocks.Goldilocks 4#usize)
    (hl : ∀ k < 4, laneGL left k < pGL) (hr : ∀ k < 4, laneGL right k < pGL) :
    ∃ out, poseidon2.goldilocks.w16.merkle.node left right = .ok out ∧
      (∀ k < 4, laneGL out k < pGL) ∧
      ∀ k < 4, (laneGL out k : FGL) = w16MerkleNodeSpec (fun j => (laneGL left j : FGL)) (fun j => (laneGL right j : FGL)) k := by
  unfold poseidon2.goldilocks.w16.merkle.node poseidon2.goldilocks.w16.merkle.NODE_DOMAIN
  rw [goldilocks_reduce]
  obtain ⟨d2, hd2, hdom, hV2⟩ := Goldilocks.reduce_correct 2#u64
  have hdom2 : (d2.val : FGL) = 2 := by rw [hV2]; norm_num
  rw [hd2, bind_ok]
  obtain ⟨out, hok, hpost⟩ := w16_compress_correct d2 hdom left right hl hr
  refine ⟨out, hok, fun k hk => (hpost k hk).1, fun k hk => (hpost k hk).2.trans ?_⟩
  unfold w16MerkleNodeSpec; simp only [hdom2]

theorem w16_merkle_root_from_path_correct
    (leaf_digest : Array solmath_fields.goldilocks.Goldilocks 4#usize) (index : U64)
    (path : Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize))
    (hleaf : ∀ k < 4, laneGL leaf_digest k < pGL)
    (hpath : ∀ j < path.val.length, ∀ k < 4, laneGL (path.val.getD j (Array.repeat 4#usize 0#u64)) k < pGL) :
    ∃ out, poseidon2.goldilocks.w16.merkle.root_from_path leaf_digest index path = .ok out ∧
      (∀ k < 4, laneGL out k < pGL) ∧
      ∀ k < 4, (laneGL out k : FGL) =
        merkleRootSpecGL w16MerkleNodeSpec (fun m => (laneGL leaf_digest m : FGL)) index.val
          (path.val.map fun s m => (laneGL s m : FGL)) k :=
  merkle_root_from_path_genericGL w16MerkleNodeSpec w16MerkleNodeSpec_congr
    poseidon2.goldilocks.w16.merkle.node w16_merkle_node_correct
    poseidon2.goldilocks.w16.merkle.root_from_path_loop.body
    (fun _ _ _ _ => rfl) leaf_digest index path hleaf hpath

theorem w16_merkle_verify_path_correct
    (root leaf_digest : Array solmath_fields.goldilocks.Goldilocks 4#usize) (index : U64)
    (path : Slice (Array solmath_fields.goldilocks.Goldilocks 4#usize)) (depth : Usize)
    (hroot : ∀ k < 4, laneGL root k < pGL) (hleaf : ∀ k < 4, laneGL leaf_digest k < pGL)
    (hpath : ∀ j < path.val.length, ∀ k < 4, laneGL (path.val.getD j (Array.repeat 4#usize 0#u64)) k < pGL) :
    ∃ b : Bool, poseidon2.goldilocks.w16.merkle.verify_path root leaf_digest index path depth = .ok b ∧
      (b = true ↔ path.val.length = depth.val ∧ index.val < 2 ^ depth.val ∧
        ∀ k < 4, (laneGL root k : FGL) =
          merkleRootSpecGL w16MerkleNodeSpec (fun m => (laneGL leaf_digest m : FGL)) index.val
            (path.val.map fun s m => (laneGL s m : FGL)) k) :=
  merkle_verify_path_genericGL w16MerkleNodeSpec
    poseidon2.goldilocks.w16.merkle.root_from_path w16_merkle_root_from_path_correct
    poseidon2.goldilocks.w16.merkle.verify_path_loop0.body
    poseidon2.goldilocks.w16.merkle.verify_path_loop1.body
    (fun _ _ _ => by unfold poseidon2.goldilocks.w16.merkle.verify_path_loop0.body poseidon2.goldilocks.w16.DIGEST; simp only [solmath_fields.goldilocks.Goldilocks.get, bind_ok])
    (fun _ _ _ => by unfold poseidon2.goldilocks.w16.merkle.verify_path_loop1.body poseidon2.goldilocks.w16.DIGEST; simp only [solmath_fields.goldilocks.Goldilocks.get, bind_ok])
    poseidon2.goldilocks.w16.merkle.verify_path
    (fun _ _ _ _ _ => by unfold poseidon2.goldilocks.w16.merkle.verify_path poseidon2.goldilocks.w16.merkle.verify_path_loop0 poseidon2.goldilocks.w16.merkle.verify_path_loop1; rfl)
    root leaf_digest index path depth hroot hleaf hpath

#print axioms w8_merkle_leaf_correct
#print axioms w8_merkle_node_correct
#print axioms w8_merkle_root_from_path_correct
#print axioms w8_merkle_verify_path_correct
#print axioms w12_merkle_leaf_correct
#print axioms w12_merkle_node_correct
#print axioms w12_merkle_root_from_path_correct
#print axioms w12_merkle_verify_path_correct
#print axioms w16_merkle_leaf_correct
#print axioms w16_merkle_node_correct
#print axioms w16_merkle_root_from_path_correct
#print axioms w16_merkle_verify_path_correct

end SolmathHash.Correct.GoldilocksPoseidon2
