import KoalaBear
import Poseidon
import DepBridge

/-! # Poseidon2 over KoalaBear at widths 16 and 24 (`x^3`)

A single width-generic proof engine establishes overflow-freedom, panic-freedom, and exact
correspondence to the mathematical Poseidon2 specification for both `koala_bear::poseidon2::w16`
(width 16, rate 8, digest 8, 4 initial full rounds, 20 partial rounds, 4 final full rounds) and
`koala_bear::poseidon2::w24` (width 24, rate 16, digest 8, 4 initial full rounds, 23 partial
rounds, 4 final full rounds). Both `permute`, `compress`, and `hash` are proved. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathHash.Correct.KoalaBearPoseidon
open Aeneas Aeneas.Std Aeneas.Std.Result ControlFlow
open SolmathFields.Correct SolmathFields.Correct.KoalaBear SolmathHash SolmathHash.DepBridge
open SolmathHash.Correct (blockN)

/-! ## Width-generic lane and loop primitives -/

/-- Lane `k` of a width-`W` `u64` array (zero past the end). -/
def laneW {W : Usize} (s : Array U64 W) (k : ℕ) : ℕ := (s.val.getD k 0#u64).val

/-- Entry `k` of a width-`W` `u32` array (zero past the end). -/
def conW {W : Usize} (a : Array U32 W) (k : ℕ) : ℕ := (a.val.getD k 0#u32).val

theorem lenW {α : Type} {W : Usize} (s : Array α W) : s.val.length = W.val := by
  have h := s.property; simp [h]

theorem conW_lt {W : Usize} (a : Array U32 W) (k : ℕ) : conW a k < 2 ^ 32 := u32_lt _

theorem idxW {W : Usize} (s : Array U64 W) (i : Usize) (h : i.val < W.val) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = laneW s i.val := by
  refine ⟨_, index_ok s i h, ?_⟩
  unfold laneW
  rw [List.getD_eq_getElem _ _ (by rw [lenW]; exact h)]

theorem idxU32W {W : Usize} (a : Array U32 W) (i : Usize) (h : i.val < W.val) :
    ∃ x, Array.index_usize a i = .ok x ∧ x.val = conW a i.val := by
  refine ⟨_, index_ok a i h, ?_⟩
  unfold conW
  rw [List.getD_eq_getElem _ _ (by rw [lenW]; exact h)]

theorem updW {W : Usize} (s : Array U64 W) (i : Usize) (v : U64) (h : i.val < W.val) :
    ∃ s' : Array U64 W, Array.update s i v = .ok s' ∧
      ∀ k, laneW s' k = if k = i.val then v.val else laneW s k := by
  obtain ⟨s', h1, h2⟩ := update_ok s i v h
  refine ⟨s', h1, fun k => ?_⟩
  unfold laneW
  rw [h2]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, lenW]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem conW_set {W : Usize} (st : Array U32 W) (i : Usize) (v : U32) (h : i.val < W.val) (k : ℕ) :
    conW (Aeneas.Std.Array.set st i v) k = if k = i.val then v.val else conW st k := by
  unfold conW
  rw [Array.set_val_eq]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, lenW]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem updU32W {W : Usize} (st : Array U32 W) (i : Usize) (v : U32) (h : i.val < W.val) :
    Array.update st i v = .ok (Aeneas.Std.Array.set st i v) := by
  obtain ⟨a', h1, h2⟩ := update_ok st i v h
  rw [h1]; congr 1
  exact Aeneas.Std.Array.ext _ _ (by rw [h2, Array.set_val_eq])

theorem nextW {W : Usize} (hW : W.val < 100) (i : Usize) (h : i.val < W.val) :
    (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
  addU (by change i.val + 1 < _; omega)

theorem succ_lt_val {a L : Usize} (h : a.val < L.val) :
    (core.num.Usize.wrapping_add a 1#usize).val = a.val + 1 := by
  rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
  have hb := L.hBounds
  exact Nat.mod_eq_of_lt (by change a.val + 1 < _; omega)

/-- A loop that rewrites each of the `W` lanes once, in order. -/
theorem map_loopW {W : Usize}
    (body : Array U64 W × Usize → Result (ControlFlow (Array U64 W × Usize) (Array U64 W)))
    (s : Array U64 W) (g : ℕ → ℕ)
    (step : ∀ (u : Array U64 W) (i : Usize), i.val < W.val → laneW u i.val = laneW s i.val →
      ∃ (u' : Array U64 W) (i' : Usize), body (u, i) = .ok (.cont (u', i')) ∧ i'.val = i.val + 1 ∧
        ∀ k, laneW u' k = if k = i.val then g i.val else laneW u k)
    (last : ∀ (u : Array U64 W) (i : Usize), i.val = W.val → body (u, i) = .ok (.done u)) :
    ∃ t, loop body (s, 0#usize) = .ok t ∧ ∀ k < W.val, laneW t k = g k := by
  refine loop_spec body
    (fun n x => x.2.val + n = W.val ∧ (∀ k < x.2.val, laneW x.1 k = g k) ∧
      ∀ k, x.2.val ≤ k → laneW x.1 k = laneW s k)
    (fun t => ∀ k < W.val, laneW t k = g k) ?_ ?_ W.val (s, 0#usize)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  · rintro n ⟨u, i⟩ ⟨hn, hd, hr⟩
    dsimp only at hn hd hr ⊢
    obtain ⟨u', i', he, hi', hu⟩ := step u i (by omega) (hr _ (le_refl _))
    refine ⟨_, he, by dsimp only; omega, ?_, ?_⟩
    · intro k hk; dsimp only at hk ⊢; rw [hu]
      by_cases h : k = i.val
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h]; exact hd k (by omega)
    · intro k hk; dsimp only at hk ⊢; rw [hu, ite_eq_right (by omega)]; exact hr k (by omega)
  · rintro ⟨u, i⟩ ⟨hn, hd, _⟩
    dsimp only at hn hd ⊢
    exact ⟨u, last u i (by omega), fun k hk => hd k (by omega)⟩

/-! ## Mathematical specification (generic in width `W = 4 * m`)

Poseidon2 over `FKB = ZMod (2^31 - 2^24 + 1)` with S-box `x ↦ x^3`. A state is a function on
lane indices `ℕ → FKB`; only lanes `0 .. W - 1` affect the permutation.

* External linear layer: apply the 4×4 circulant block `[2 3 1 1; 1 2 3 1; 1 1 2 3; 3 1 1 2]`
  to each group of 4 lanes (`blockN`), then add to every lane the sum of its column across the
  `m = W / 4` four-lane groups (`columnsNW m`).
* Internal linear layer: `x ↦ (J + Diag(V)) x`, where `J` is the all-ones `W × W` matrix and
  `V` is the diagonal vector from the crate's `DIAG` table.
* Rounds: an initial external linear layer, 4 initial full rounds (`INITIAL`), `Rp` partial
  rounds (`INTERNAL`, with `Rp = 20` at width 16 and `Rp = 23` at width 24), and 4 final full
  rounds (`FINAL`). -/

/-- Every lane plus the sum of its column across `m` four-lane blocks. -/
def columnsNW {R : Type} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) (k : ℕ) : R :=
  f k + ∑ r ∈ Finset.range m, f (k % 4 + 4 * r)

/-- External linear layer on `4 * m` lanes: four-lane block `blockN`, then `columnsNW m`. -/
def externalLayerW (m : ℕ) (z : ℕ → FKB) : ℕ → FKB := columnsNW m (blockN z)

/-- Internal linear layer `(J + Diag(V)) z` on `W` lanes. -/
def internalLayerW (W : ℕ) (diag : ℕ → FKB) (z : ℕ → FKB) (k : ℕ) : FKB :=
  (∑ j ∈ Finset.range W, z j) + diag k * z k

def fullRoundW (m : ℕ) (rc : ℕ → FKB) (z : ℕ → FKB) : ℕ → FKB :=
  externalLayerW m fun k => (z k + rc k) ^ 3

def partialRoundW (W : ℕ) (diag : ℕ → FKB) (rc : FKB) (z : ℕ → FKB) : ℕ → FKB :=
  internalLayerW W diag fun k => if k = 0 then (z 0 + rc) ^ 3 else z k

/-- Iterate round function `step 0, step 1, ..., step (n - 1)`. -/
def roundsKB (step : ℕ → (ℕ → FKB) → ℕ → FKB) : ℕ → (ℕ → FKB) → ℕ → FKB
  | 0, z => z
  | n + 1, z => step n (roundsKB step n z)

/-- The Poseidon2 permutation at width `W = 4 * m` with 4 initial full rounds, `Rp` partial
rounds, and 4 final full rounds. -/
def permutationW (m Rp : ℕ) (initC finC : ℕ → ℕ → FKB) (intC diag : ℕ → FKB)
    (z : ℕ → FKB) : ℕ → FKB :=
  roundsKB (fun r => fullRoundW m (finC r)) 4
    (roundsKB (fun r => partialRoundW (4 * m) diag (intC r)) Rp
      (roundsKB (fun r => fullRoundW m (initC r)) 4 (externalLayerW m z)))

/-! ## Agreement on lanes `0 .. W - 1` -/

def AgreeW (W : ℕ) (z w : ℕ → FKB) : Prop := ∀ k < W, z k = w k

theorem blockN_agreeW {m : ℕ} {z w : ℕ → FKB} (h : AgreeW (4 * m) z w) :
    AgreeW (4 * m) (blockN z) (blockN w) := by
  intro k hk
  unfold blockN; dsimp only
  rw [h (4 * (k / 4)) (by omega), h (4 * (k / 4) + 1) (by omega),
    h (4 * (k / 4) + 2) (by omega), h (4 * (k / 4) + 3) (by omega)]

theorem columnsNW_agreeW {m : ℕ} {z w : ℕ → FKB} (h : AgreeW (4 * m) z w) :
    AgreeW (4 * m) (columnsNW m z) (columnsNW m w) := by
  intro k hk
  unfold columnsNW
  rw [h k hk]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  exact h _ (by omega)

theorem external_agreeW {m : ℕ} {z w : ℕ → FKB} (h : AgreeW (4 * m) z w) :
    AgreeW (4 * m) (externalLayerW m z) (externalLayerW m w) :=
  columnsNW_agreeW (blockN_agreeW h)

theorem fullRound_agreeW {m : ℕ} (rc : ℕ → FKB) {z w : ℕ → FKB} (h : AgreeW (4 * m) z w) :
    AgreeW (4 * m) (fullRoundW m rc z) (fullRoundW m rc w) :=
  external_agreeW fun k hk => by rw [h k hk]

theorem partialRound_agreeW {W : ℕ} (hW : 0 < W) (diag : ℕ → FKB) (rc : FKB)
    {z w : ℕ → FKB} (h : AgreeW W z w) :
    AgreeW W (partialRoundW W diag rc z) (partialRoundW W diag rc w) := by
  intro k hk
  unfold partialRoundW internalLayerW
  have hs : ∑ j ∈ Finset.range W, (if j = 0 then (z 0 + rc) ^ 3 else z j) =
      ∑ j ∈ Finset.range W, (if j = 0 then (w 0 + rc) ^ 3 else w j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [h j hj, h 0 hW]
  rw [hs]
  by_cases k0 : k = 0 <;> simp only [k0, ↓reduceIte, h 0 hW, h k hk]

theorem rounds_agreeW {W : ℕ} (step : ℕ → (ℕ → FKB) → ℕ → FKB)
    (hs : ∀ r (z w : ℕ → FKB), AgreeW W z w → AgreeW W (step r z) (step r w)) :
    ∀ n (z w : ℕ → FKB), AgreeW W z w → AgreeW W (roundsKB step n z) (roundsKB step n w) := by
  intro n
  induction n with
  | zero => intro z w h; exact h
  | succ n ih => intro z w h; exact hs n _ _ (ih z w h)

theorem permutationW_agree {m Rp : ℕ} (hm : 0 < m)
    (initC finC : ℕ → ℕ → FKB) (intC diag : ℕ → FKB) {z w : ℕ → FKB}
    (h : AgreeW (4 * m) z w) :
    AgreeW (4 * m) (permutationW m Rp initC finC intC diag z)
      (permutationW m Rp initC finC intC diag w) := by
  unfold permutationW
  apply rounds_agreeW _ (fun r _ _ => fullRound_agreeW (finC r)) 4
  apply rounds_agreeW _ (fun r _ _ => partialRound_agreeW (by omega) diag (intC r)) Rp
  apply rounds_agreeW _ (fun r _ _ => fullRound_agreeW (initC r)) 4
  exact external_agreeW h

/-! ## Width-generic sponge (`compress` and `hash`) specifications and proofs -/

/-- Canonical `KoalaBear` state representation at width `W`. -/
def RepSW {W : Usize} (st : Array solmath_fields.koala_bear.KoalaBear W) (z : ℕ → FKB) : Prop :=
  ∀ k < W.val, conW st k < pKB ∧ (conW st k : FKB) = z k

theorem zero_repSW (W : Usize) : RepSW (Array.repeat W solmath_fields.koala_bear.KoalaBear.ZERO) (fun _ => 0) := by
  intro k hk
  have : conW (Array.repeat W solmath_fields.koala_bear.KoalaBear.ZERO) k = 0 := by
    unfold conW solmath_fields.koala_bear.KoalaBear.ZERO
    rw [Array.repeat_val, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_replicate]; rfl
  rw [this]; exact ⟨pKB_pos, by simp⟩

theorem repSW_set {W : Usize} {st : Array solmath_fields.koala_bear.KoalaBear W} {z : ℕ → FKB}
    (h : RepSW st z) (i : Usize) (v : solmath_fields.koala_bear.KoalaBear) (hi : i.val < W.val) (hv : v.val < pKB) :
    RepSW (Aeneas.Std.Array.set st i v) (fun k => if k = i.val then (v.val : FKB) else z k) := by
  intro k hk
  rw [conW_set st i v hi]
  dsimp only
  by_cases e : k = i.val
  · rw [ite_eq_left e, ite_eq_left e]; exact ⟨hv, rfl⟩
  · rw [ite_eq_right e, ite_eq_right e]; exact h k hk

theorem digest8_rep {W : Usize} (hW : 8 ≤ W.val)
    (digFn : Array solmath_fields.koala_bear.KoalaBear W → Result (Array solmath_fields.koala_bear.KoalaBear 8#usize))
    (hdig : ∀ st, digFn st = do
      let kb ← Array.index_usize st 0#usize
      let kb1 ← Array.index_usize st 1#usize
      let kb2 ← Array.index_usize st 2#usize
      let kb3 ← Array.index_usize st 3#usize
      let kb4 ← Array.index_usize st 4#usize
      let kb5 ← Array.index_usize st 5#usize
      let kb6 ← Array.index_usize st 6#usize
      let kb7 ← Array.index_usize st 7#usize
      ok (Array.make 8#usize [kb, kb1, kb2, kb3, kb4, kb5, kb6, kb7]))
    {st : Array solmath_fields.koala_bear.KoalaBear W} {z : ℕ → FKB} (h : RepSW st z) :
    ∃ d, digFn st = .ok d ∧ ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = z k := by
  obtain ⟨m0, e0, v0⟩ := idxU32W st 0#usize (by change 0 < W.val; omega)
  obtain ⟨m1, e1, v1⟩ := idxU32W st 1#usize (by change 1 < W.val; omega)
  obtain ⟨m2, e2, v2⟩ := idxU32W st 2#usize (by change 2 < W.val; omega)
  obtain ⟨m3, e3, v3⟩ := idxU32W st 3#usize (by change 3 < W.val; omega)
  obtain ⟨m4, e4, v4⟩ := idxU32W st 4#usize (by change 4 < W.val; omega)
  obtain ⟨m5, e5, v5⟩ := idxU32W st 5#usize (by change 5 < W.val; omega)
  obtain ⟨m6, e6, v6⟩ := idxU32W st 6#usize (by change 6 < W.val; omega)
  obtain ⟨m7, e7, v7⟩ := idxU32W st 7#usize (by change 7 < W.val; omega)
  refine ⟨Array.make 8#usize [m0, m1, m2, m3, m4, m5, m6, m7], ?_, ?_⟩
  · rw [hdig]; simp only [e0, e1, e2, e3, e4, e5, e6, e7, bind_ok]
  · intro k hk
    interval_cases k
    · change m0.val < pKB ∧ (m0.val : FKB) = _; rw [v0]; exact h 0 (by omega)
    · change m1.val < pKB ∧ (m1.val : FKB) = _; rw [v1]; exact h 1 (by omega)
    · change m2.val < pKB ∧ (m2.val : FKB) = _; rw [v2]; exact h 2 (by omega)
    · change m3.val < pKB ∧ (m3.val : FKB) = _; rw [v3]; exact h 3 (by omega)
    · change m4.val < pKB ∧ (m4.val : FKB) = _; rw [v4]; exact h 4 (by omega)
    · change m5.val < pKB ∧ (m5.val : FKB) = _; rw [v5]; exact h 5 (by omega)
    · change m6.val < pKB ∧ (m6.val : FKB) = _; rw [v6]; exact h 6 (by omega)
    · change m7.val < pKB ∧ (m7.val : FKB) = _; rw [v7]; exact h 7 (by omega)

/-- Add the chunk `c` into lanes `0 .. c.length - 1`. -/
def addChunkKB (c : List FKB) (z : ℕ → FKB) (k : ℕ) : FKB :=
  if k < c.length then z k + c.getD k 0 else z k

/-- Width-generic sponge absorption at rate `R > 0`. -/
def absorbKB (R : ℕ) (hR : 0 < R) (perm : (ℕ → FKB) → ℕ → FKB) :
    List FKB → (ℕ → FKB) → ℕ → FKB
  | [], z => z
  | x :: xs, z => absorbKB R hR perm ((x :: xs).drop R) (perm (addChunkKB ((x :: xs).take R) z))
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem absorbKB_cons (R : ℕ) (hR : 0 < R) (perm : (ℕ → FKB) → ℕ → FKB)
    (ys : List FKB) (h : ys ≠ []) (z : ℕ → FKB) :
    absorbKB R hR perm ys z =
      absorbKB R hR perm (ys.drop R) (perm (addChunkKB (ys.take R) z)) := by
  cases ys with
  | nil => exact absurd rfl h
  | cons y ys => rw [absorbKB]

theorem addChunkKB_agree {W : ℕ} (c : List FKB) {z w : ℕ → FKB} (h : AgreeW W z w) :
    AgreeW W (addChunkKB c z) (addChunkKB c w) := by
  intro k hk; unfold addChunkKB; rw [h k hk]

theorem absorbKB_agree {W : ℕ} (R : ℕ) (hR : 0 < R) (perm : (ℕ → FKB) → ℕ → FKB)
    (hperm : ∀ z w, AgreeW W z w → AgreeW W (perm z) (perm w)) :
    ∀ (xs : List FKB) (z w : ℕ → FKB), AgreeW W z w →
      AgreeW W (absorbKB R hR perm xs z) (absorbKB R hR perm xs w)
  | [], z, w, h => by unfold absorbKB; exact h
  | x :: xs, z, w, h => by
    unfold absorbKB
    exact absorbKB_agree R hR perm hperm _ _ _ (hperm _ _ (addChunkKB_agree _ h))
termination_by xs => xs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- Width-generic sponge hash specification: `domain` at lane `R`, `input.length` at lane `R + 1`,
permute once if empty, otherwise absorb in chunks of `R` with one permutation per chunk. -/
def hashSpecW (R : ℕ) (hR : 0 < R) (perm : (ℕ → FKB) → ℕ → FKB)
    (domain : FKB) (xs : List FKB) : ℕ → FKB :=
  let z0 : ℕ → FKB := fun k => if k = R then domain else if k = R + 1 then (xs.length : FKB) else 0
  absorbKB R hR perm xs (if xs = [] then perm z0 else z0)

private theorem castUsize64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  have h := x.bv.isLt
  cases System.Platform.numBits_eq with
  | inl e => simp only [e] at h; omega
  | inr e => simp only [e] at h; omega

private theorem slice_idx_kb (s : Slice solmath_fields.koala_bear.KoalaBear) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok (s.val[i.val]) := by
  unfold Slice.index_usize; simp [h]

private theorem imuW {W : Usize} (st : Array solmath_fields.koala_bear.KoalaBear W) (i : Usize) (h : i.val < W.val) :
    Array.index_mut_usize st i =
      .ok (st.val[i.val]'(by rw [lenW]; exact h), Aeneas.Std.Array.set st i) := by
  unfold Array.index_mut_usize
  rw [index_ok st i h, Std.bind_tc_ok]

/-- Width-generic sponge `hash` correctness proof (works for any width `W` and rate `R` with
`0 < R` and `R + 1 < W`, and for all input slice elements). -/
theorem hash_generic (W R : Usize) (hR0 : 0 < R.val) (hRW : R.val + 1 < W.val) (hW : W.val < 100)
    (permSpec : (ℕ → FKB) → ℕ → FKB)
    (permFn : Array solmath_fields.koala_bear.KoalaBear W → Result (Array solmath_fields.koala_bear.KoalaBear W))
    (hperm : ∀ st z, RepSW st z → ∃ out, permFn st = .ok out ∧ RepSW out (permSpec z))
    (digFn : Array solmath_fields.koala_bear.KoalaBear W → Result (Array solmath_fields.koala_bear.KoalaBear 8#usize))
    (hdig : ∀ st z, RepSW st z →
      ∃ d, digFn st = .ok d ∧ ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = z k)
    (innerBody : Slice solmath_fields.koala_bear.KoalaBear → Array solmath_fields.koala_bear.KoalaBear W × Usize × Usize →
      Result (ControlFlow (Array solmath_fields.koala_bear.KoalaBear W × Usize × Usize)
        (Array solmath_fields.koala_bear.KoalaBear W × Usize)))
    (hinner : ∀ input st at_ lane, innerBody input (st, at_, lane) =
      if lane < R then
        if at_ < Slice.len input then do
          let kb ← Array.index_usize st lane
          let kb1 ← Slice.index_usize input at_
          let kb2 ← solmath_fields.koala_bear.KoalaBear.add kb kb1
          let a ← Array.update st lane kb2
          let lane1 ← lift (core.num.Usize.wrapping_add lane 1#usize)
          let at1 ← lift (core.num.Usize.wrapping_add at_ 1#usize)
          ok (cont (a, at1, lane1))
        else ok (done (st, at_))
      else ok (done (st, at_)))
    (outerBody : Slice solmath_fields.koala_bear.KoalaBear → Array solmath_fields.koala_bear.KoalaBear W × Usize →
      Result (ControlFlow (Array solmath_fields.koala_bear.KoalaBear W × Usize) (Array solmath_fields.koala_bear.KoalaBear W)))
    (houter : ∀ input st at_, outerBody input (st, at_) =
      if at_ < Slice.len input then do
        let (st1, at1) ← loop (innerBody input) (st, at_, 0#usize)
        let st2 ← permFn st1
        ok (cont (st2, at1))
      else ok (done st))
    (hashFn : solmath_fields.koala_bear.KoalaBear → Slice solmath_fields.koala_bear.KoalaBear →
      Result (Array solmath_fields.koala_bear.KoalaBear 8#usize))
    (hhash : ∀ domain input, hashFn domain input = do
      let st := Array.repeat W solmath_fields.koala_bear.KoalaBear.ZERO
      let st1 ← Array.update st R domain
      let i := Slice.len input
      let i1 ← lift (UScalar.cast .U64 i)
      let kb ← solmath_fields.koala_bear.KoalaBear.reduce i1
      let i2 ← lift (Std.Usize.wrapping_add R 1#usize)
      let (_, index_mut_back) ← Array.index_mut_usize st1 i2
      let b ← core.slice.Slice.is_empty input
      let st2 ←
        if b then permFn (index_mut_back kb)
        else ok (index_mut_back kb)
      let st3 ← loop (outerBody input) (st2, 0#usize)
      digFn st3)
    (domain : solmath_fields.koala_bear.KoalaBear) (hd : domain.val < pKB)
    (input : Slice solmath_fields.koala_bear.KoalaBear) :
    let xs := input.val.map fun x => (x.val : FKB)
    ∃ d, hashFn domain input = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = hashSpecW R.val hR0 permSpec domain.val xs k := by
  intro xs
  let L := input.val.length
  have hL : (Slice.len input).val = L := Slice.len_val input
  have hchunk : ∀ (st : Array solmath_fields.koala_bear.KoalaBear W) (z : ℕ → FKB) (at0 : Usize),
      RepSW st z → at0.val < L →
      ∃ y, loop (innerBody input) (st, at0, 0#usize) = .ok y ∧
        y.2.val = at0.val + min R.val (L - at0.val) ∧
        RepSW y.1 (addChunkKB ((xs.drop at0.val).take R.val) z) := by
    intro st z at0 hR hat
    have cget : ∀ n k, k < n → at0.val + n ≤ L →
        ((xs.drop at0.val).take n).getD k 0 = ((input.val.getD (at0.val + k) 0#u32).val : FKB) := by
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
        RepSW x.1 (addChunkKB ((xs.drop at0.val).take x.2.2.val) z))
      (fun y => y.2.val = at0.val + min R.val (L - at0.val) ∧
        RepSW y.1 (addChunkKB ((xs.drop at0.val).take R.val) z))
      ?_ ?_ (min R.val (L - at0.val)) (st, at0, 0#usize)
      ⟨by simp, by simp, hat.le, by simp, fun k hk => by
        obtain ⟨B, V⟩ := hR k hk; exact ⟨B, by simp [addChunkKB, V]⟩⟩
    · rintro n ⟨u, a, lane⟩ ⟨hRl, ha, hle, hn, hu⟩
      dsimp only at hRl ha hle hn hu ⊢
      have hl : lane.val < R.val := by omega
      have hal : a.val < L := by omega
      have hlt : lane < R := hl
      have hlt2 : a < Slice.len input := by change a.val < (Slice.len input).val; rw [hL]; exact hal
      obtain ⟨x, ex, vx⟩ := idxU32W u lane (by omega)
      obtain ⟨y, ey, vy⟩ : ∃ y, Slice.index_usize input a = .ok y ∧ input.val.getD a.val 0#u32 = y :=
        ⟨_, slice_idx_kb input a hal, List.getD_eq_getElem _ _ hal⟩
      obtain ⟨r, er, Br, Vr⟩ := KoalaBear.add_correct x y
      rw [hinner]
      simp only [hlt, hlt2, ↓reduceIte, ex, ey, koala_bear_add, er, updU32W u lane r (by omega), lift, bind_ok]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [nextW hW lane (by omega)]; omega
      · dsimp only; rw [nextW hW lane (by omega), succ_lt_val hlt2]; omega
      · dsimp only; rw [succ_lt_val hlt2]; omega
      · dsimp only; rw [nextW hW lane (by omega), succ_lt_val hlt2]; omega
      · dsimp only
        rw [nextW hW lane (by omega)]
        have R' := repSW_set hu lane r (by omega) Br
        intro k hk
        obtain ⟨B, V⟩ := R' k hk
        refine ⟨B, V.trans ?_⟩
        dsimp only
        unfold addChunkKB
        rw [clen _ (by omega), clen _ (by omega)]
        by_cases e : k = lane.val
        · subst e
          have hz : (conW u lane.val : FKB) = z lane.val := by
            rw [(hu _ hk).2]; unfold addChunkKB; rw [clen _ (by omega), ite_eq_right (lt_irrefl _)]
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
            let kb ← Array.index_usize u lane
            let kb1 ← Slice.index_usize input a
            let kb2 ← solmath_fields.koala_bear.KoalaBear.add kb kb1
            let a1 ← Array.update u lane kb2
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
  have houter_ok : ∀ (n : ℕ) (st : Array solmath_fields.koala_bear.KoalaBear W) (at0 : Usize) (z : ℕ → FKB),
      at0.val ≤ L → L - at0.val ≤ n * R.val → RepSW st z →
      ∃ out, loop (outerBody input) (st, at0) = .ok out ∧
        RepSW out (absorbKB R.val hR0 permSpec (xs.drop at0.val) z) := by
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
        rw [hnil, absorbKB]; exact hR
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
        · rw [absorbKB_cons R.val hR0 permSpec _ hne, hdrop]; exact Rout
      · have haL : at0.val = L := by omega
        have hnl : ¬ at0 < Slice.len input := by change ¬ at0.val < (Slice.len input).val; rw [hL]; omega
        refine ⟨st, ?_, ?_⟩
        · rw [loop.eq_1, houter, ite_eq_right hnl, bind_ok]
        · have hnil : xs.drop at0.val = [] := by
            rw [List.drop_eq_nil_iff]; simp [xs, haL, L]
          rw [hnil, absorbKB]; exact hR
  -- Initial setup and empty-input branch
  rw [hhash]
  have hR_lt : R.val < W.val := by omega
  have hR1_val : (Std.Usize.wrapping_add R 1#usize).val = R.val + 1 := nextW hW R hR_lt
  have hR1_lt : (Std.Usize.wrapping_add R 1#usize).val < W.val := by omega
  obtain ⟨lenKB, hlenKB, hlenKBc, -, hlenKBv⟩ :=
    KoalaBear.reduce_correct (UScalar.cast .U64 (Slice.len input))
  have hlenF : (lenKB.val : FKB) = (xs.length : FKB) := by
    rw [hlenKBv, castUsize64, hL]; simp [xs, L]
  let st0 := Array.repeat W solmath_fields.koala_bear.KoalaBear.ZERO
  let st1 := Aeneas.Std.Array.set st0 R domain
  let st_init := Aeneas.Std.Array.set st1 (Std.Usize.wrapping_add R 1#usize) lenKB
  have R1 : RepSW st1 (fun k => if k = R.val then (domain.val : FKB) else 0) :=
    repSW_set (zero_repSW W) R domain hR_lt hd
  have Rinit : RepSW st_init
      (fun k => if k = R.val then (domain.val : FKB) else if k = R.val + 1 then (xs.length : FKB) else 0) := by
    have R' := repSW_set R1 (Std.Usize.wrapping_add R 1#usize) lenKB hR1_lt hlenKBc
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
  have hupd0 := updU32W (Array.repeat W solmath_fields.koala_bear.KoalaBear.ZERO) R domain hR_lt
  have himu1 := imuW (Aeneas.Std.Array.set (Array.repeat W solmath_fields.koala_bear.KoalaBear.ZERO) R domain)
    (Std.Usize.wrapping_add R 1#usize) hR1_lt
  simp only [hupd0, lift, koala_bear_reduce, hlenKB, himu1, hisEmpty, bind_ok]
  let z0 : ℕ → FKB := fun k =>
    if k = R.val then (domain.val : FKB) else if k = R.val + 1 then (xs.length : FKB) else 0
  have hst2 : ∃ st2, (if decide (L = 0) = true then permFn st_init else ok st_init) = .ok st2 ∧
      RepSW st2 (if xs = [] then permSpec z0 else z0) := by
    by_cases hL0 : L = 0
    · have hxs : xs = [] := by
        cases h : input.val with
        | nil => simp [xs, h]
        | cons _ _ => simp [L, h] at hL0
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
    change absorbKB R.val hR0 permSpec (xs.drop 0) _ k = hashSpecW R.val hR0 permSpec domain.val xs k
    simp [hashSpecW, z0]

/-! ## Width-generic Merkle tree specifications and proofs -/

/-- Mathematical Merkle root obtained by folding `cur` upward along `path` using the low bits of `idx`. -/
def merkleRootSpecKB (nodeFn : (ℕ → FKB) → (ℕ → FKB) → ℕ → FKB) :
    (ℕ → FKB) → ℕ → List (ℕ → FKB) → ℕ → FKB
  | cur, _, [] => cur
  | cur, idx, sib :: rest =>
    let next := if idx % 2 = 1 then nodeFn sib cur else nodeFn cur sib
    merkleRootSpecKB nodeFn next (idx / 2) rest

private theorem u64_and_one_valKB (x : U64) : (x &&& 1#u64).val = x.val % 2 := by
  have h : (x &&& 1#u64).val = x.val &&& (1#u64).val := by
    change (BitVec.and x.bv (1#u64).bv).toNat = _
    exact BitVec.toNat_and _ _
  rw [h]; change x.val &&& 1 = x.val % 2; exact Nat.and_one_is_mod x.val

private theorem u64_shr_valKB (x : U64) (s : U32) (hs : s.val < 64) :
    (U64.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  simp only [U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, UScalarTy.U64_numBits_eq]
  change (x.bv >>> (s.val % 64)).toNat = x.bv.toNat / 2 ^ s.val
  rw [Nat.mod_eq_of_lt hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem cast_usize_u32KB (x : Usize) (hx : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hx

private theorem merkle_slice_idxKB (path : Slice (Array solmath_fields.koala_bear.KoalaBear 8#usize)) (i : Usize)
    (h : i.val < path.val.length) :
    Slice.index_usize path i = .ok (path.val.getD i.val (Array.repeat 8#usize 0#u32)) := by
  unfold Slice.index_usize
  have h1 : path[i]? = some (path.val.getD i.val (Array.repeat 8#usize 0#u32)) := by
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rw [h1]

private theorem merkleRootSpecKB_congr (nodeFn : (ℕ → FKB) → (ℕ → FKB) → ℕ → FKB)
    (hnode : ∀ l1 l2 r1 r2, (∀ k < 8, l1 k = l2 k) → (∀ k < 8, r1 k = r2 k) →
      ∀ k < 8, nodeFn l1 r1 k = nodeFn l2 r2 k)
    (m : ℕ) (rest : List (ℕ → FKB)) {f g : ℕ → FKB} (hfg : ∀ j < 8, f j = g j) :
    ∀ j < 8, merkleRootSpecKB nodeFn f m rest j = merkleRootSpecKB nodeFn g m rest j := by
  induction rest generalizing m f g with
  | nil => intro j hj; exact hfg j hj
  | cons s rs ih =>
    intro j hj
    unfold merkleRootSpecKB
    split_ifs
    · exact ih (m / 2) (hnode s s f g (fun _ _ => rfl) hfg) j hj
    · exact ih (m / 2) (hnode f g s s hfg (fun _ _ => rfl)) j hj

theorem merkle_root_from_path_generic
    (nodeSpec : (ℕ → FKB) → (ℕ → FKB) → ℕ → FKB)
    (hnode_congr : ∀ l1 l2 r1 r2, (∀ k < 8, l1 k = l2 k) → (∀ k < 8, r1 k = r2 k) →
      ∀ k < 8, nodeSpec l1 r1 k = nodeSpec l2 r2 k)
    (nodeFn : Array solmath_fields.koala_bear.KoalaBear 8#usize → Array solmath_fields.koala_bear.KoalaBear 8#usize →
      Result (Array solmath_fields.koala_bear.KoalaBear 8#usize))
    (hnode_ok : ∀ left right, (∀ k < 8, conW left k < pKB) → (∀ k < 8, conW right k < pKB) →
      ∃ d, nodeFn left right = .ok d ∧
        ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = nodeSpec (fun j => (conW left j : FKB)) (fun j => (conW right j : FKB)) k)
    (body : Slice (Array solmath_fields.koala_bear.KoalaBear 8#usize) →
      Array solmath_fields.koala_bear.KoalaBear 8#usize × U64 × Usize →
      Result (ControlFlow (Array solmath_fields.koala_bear.KoalaBear 8#usize × U64 × Usize) (Array solmath_fields.koala_bear.KoalaBear 8#usize)))
    (hbody : ∀ path cur idx i, body path (cur, idx, i) = do
      let i1 := Slice.len path
      if i < i1 then
        let i2 ← lift (idx &&& 1#u64)
        let cur1 ←
          if i2 = 1#u64 then do let a ← Slice.index_usize path i; nodeFn a cur
          else do let a ← Slice.index_usize path i; nodeFn cur a
        let idx1 ← lift (Std.U64.wrapping_shr idx 1#u32)
        let i3 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (cur1, idx1, i3))
      else ok (done cur))
    (leaf_digest : Array solmath_fields.koala_bear.KoalaBear 8#usize) (index : U64)
    (path : Slice (Array solmath_fields.koala_bear.KoalaBear 8#usize))
    (hleaf : ∀ k < 8, conW leaf_digest k < pKB)
    (hpath : ∀ j < path.val.length, ∀ k < 8, conW (path.val.getD j (Array.repeat 8#usize 0#u32)) k < pKB) :
    ∃ d, loop (body path) (leaf_digest, index, 0#usize) = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧
        (conW d k : FKB) =
          merkleRootSpecKB nodeSpec (fun m => (conW leaf_digest m : FKB)) index.val
            (path.val.map fun s m => (conW s m : FKB)) k := by
  let L := path.val.length
  let target : ℕ → FKB := merkleRootSpecKB nodeSpec (fun m => (conW leaf_digest m : FKB)) index.val
    (path.val.map fun s m => (conW s m : FKB))
  have hL : (Slice.len path).val = L := by rw [Slice.len_val, Slice.length]
  have hLlt : L < UScalar.size .Usize := by
    have := (Slice.len path).hBounds; rw [← UScalar.size_def] at this; omega
  refine loop_spec (body path)
    (fun n x => x.2.2.val + n = L ∧ (∀ k < 8, conW x.1 k < pKB) ∧
      ∀ k < 8, merkleRootSpecKB nodeSpec (fun m => (conW x.1 m : FKB)) x.2.1.val
        ((path.val.drop x.2.2.val).map fun s m => (conW s m : FKB)) k = target k)
    (fun d => ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = target k)
    ?_ ?_ L (leaf_digest, index, 0#usize) ⟨by simp, hleaf, fun k _ => by simp [target]⟩
  · rintro n ⟨cur, idx, i⟩ ⟨hn, hcur, hinv⟩
    dsimp only at hn hcur hinv ⊢
    have hilt : i.val < L := by omega
    have hlt : i < Slice.len path := by change i.val < (Slice.len path).val; rw [hL]; exact hilt
    have hdrop : path.val.drop i.val = path.val.getD i.val (Array.repeat 8#usize 0#u32) :: path.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hilt]; congr 1; exact (List.getD_eq_getElem _ _ hilt).symm
    have hsib := hpath i.val hilt
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [core.num.Usize.wrapping_add_val_eq]; have h1v : (1#usize).val = 1 := rfl; rw [h1v]
      exact Nat.mod_eq_of_lt (by omega)
    have hshr1 : (U64.wrapping_shr idx 1#u32).val = idx.val / 2 := by
      rw [u64_shr_valKB idx 1#u32 (by decide)]; rfl
    have hbit : ((idx &&& 1#u64) = 1#u64) ↔ idx.val % 2 = 1 := by
      constructor
      · intro h; have := congrArg UScalar.val h; rwa [u64_and_one_valKB] at this
      · intro h; apply UScalar.eq_of_val_eq; rw [u64_and_one_valKB]; exact h
    by_cases hb : (idx &&& 1#u64) = 1#u64
    · have hb1 : idx.val % 2 = 1 := hbit.mp hb
      obtain ⟨nxt, hnxt, hnxt_spec⟩ := hnode_ok (path.val.getD i.val (Array.repeat 8#usize 0#u32)) cur hsib hcur
      refine ⟨(nxt, U64.wrapping_shr idx 1#u32, core.num.Usize.wrapping_add i 1#usize), ?_, ?_, fun k hk => (hnxt_spec k hk).1, ?_⟩
      · rw [hbody]; simp only [hlt, ↓reduceIte, lift, bind_ok, hb, merkle_slice_idxKB path i hilt, hnxt]
      · dsimp only; omega
      · intro k hk; dsimp only; rw [hshr1, hi1]
        rw [merkleRootSpecKB_congr nodeSpec hnode_congr (idx.val / 2) _ (fun j hj => (hnxt_spec j hj).2) k hk]
        have := hinv k hk; rw [hdrop, List.map_cons, merkleRootSpecKB, ite_eq_left hb1] at this; exact this
    · have hb0 : idx.val % 2 ≠ 1 := fun h => hb (hbit.mpr h)
      obtain ⟨nxt, hnxt, hnxt_spec⟩ := hnode_ok cur (path.val.getD i.val (Array.repeat 8#usize 0#u32)) hcur hsib
      refine ⟨(nxt, U64.wrapping_shr idx 1#u32, core.num.Usize.wrapping_add i 1#usize), ?_, ?_, fun k hk => (hnxt_spec k hk).1, ?_⟩
      · rw [hbody]; simp only [hlt, ↓reduceIte, lift, bind_ok, hb, merkle_slice_idxKB path i hilt, hnxt]
      · dsimp only; omega
      · intro k hk; dsimp only; rw [hshr1, hi1]
        rw [merkleRootSpecKB_congr nodeSpec hnode_congr (idx.val / 2) _ (fun j hj => (hnxt_spec j hj).2) k hk]
        have := hinv k hk; rw [hdrop, List.map_cons, merkleRootSpecKB, ite_eq_right hb0] at this; exact this
  · rintro ⟨cur, idx, i⟩ ⟨hn, hcur, hinv⟩
    dsimp only at hn hcur hinv ⊢
    have hiL : i.val = L := by omega
    have hge : ¬ i < Slice.len path := by change ¬ i.val < (Slice.len path).val; rw [hL]; omega
    rw [hbody]; simp only [hge, ↓reduceIte]
    refine ⟨cur, rfl, fun k hk => ⟨hcur k hk, ?_⟩⟩
    have := hinv k hk; rw [hiL, List.drop_eq_nil_of_le (by omega), List.map_nil, merkleRootSpecKB] at this; exact this

private theorem digest8_eq_loopKB
    (D : Usize) (hD : D.val = 8)
    (body : Array solmath_fields.koala_bear.KoalaBear 8#usize → Array solmath_fields.koala_bear.KoalaBear 8#usize → Usize → Result (ControlFlow Usize Bool))
    (hbody : ∀ root computed i, body root computed i = do
      if i < D then
        let kb ← Array.index_usize computed i
        let kb1 ← Array.index_usize root i
        if kb != kb1 then ok (done false)
        else let i1 ← lift (core.num.Usize.wrapping_add i 1#usize); ok (cont i1)
      else ok (done true))
    (root computed : Array solmath_fields.koala_bear.KoalaBear 8#usize) :
    ∃ b : Bool, loop (body root computed) 0#usize = .ok b ∧
      (b = true ↔ ∀ k < 8, conW computed k = conW root k) := by
  have aux : ∀ n (i : Usize), i.val + n = 8 →
      (∀ k < i.val, conW computed k = conW root k) →
      ∃ b : Bool, loop (body root computed) i = .ok b ∧
        (b = true ↔ ∀ k < 8, conW computed k = conW root k) := by
    intro n; induction n with
    | zero =>
      intro i hn hprev
      have hi : i.val = 8 := by omega
      have hge : ¬ i < D := by change ¬ i.val < D.val; rw [hD]; omega
      refine ⟨true, ?_, ⟨fun _ k hk => hprev k (by omega), fun _ => rfl⟩⟩
      rw [loop.eq_1, hbody]; simp only [hge, ↓reduceIte, bind_ok]
    | succ n ih =>
      intro i hn hprev
      have hi : i.val < 8 := by omega
      have hlt : i < D := by change i.val < D.val; rw [hD]; exact hi
      have hc : Array.index_usize computed i = .ok (computed.val.getD i.val 0#u32) := by
        rw [index_ok computed i (by change i.val < 8; exact hi), List.getD_eq_getElem]
      have hr : Array.index_usize root i = .ok (root.val.getD i.val 0#u32) := by
        rw [index_ok root i (by change i.val < 8; exact hi), List.getD_eq_getElem]
      by_cases hne : (computed.val.getD i.val 0#u32 != root.val.getD i.val 0#u32) = true
      · have hne' : conW computed i.val ≠ conW root i.val := by
          intro e; exact (bne_iff_ne.mp hne) (UScalar.eq_of_val_eq e)
        refine ⟨false, ?_, ⟨fun h => absurd h (by decide), fun h => absurd (h i.val hi) hne'⟩⟩
        rw [loop.eq_1, hbody]; simp only [hlt, ↓reduceIte, hc, hr, bind_ok, hne]
      · have heq : conW computed i.val = conW root i.val := by
          have h : computed.val.getD i.val 0#u32 = root.val.getD i.val 0#u32 := by
            by_contra hc'; exact hne (bne_iff_ne.mpr hc')
          exact congrArg UScalar.val h
        have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := addU (by
          have h1v : (1#usize).val = 1 := rfl; omega)
        obtain ⟨b, hb, hbeq⟩ := ih (core.num.Usize.wrapping_add i 1#usize) (by omega) (fun k hk => by
          by_cases hki : k = i.val
          · subst hki; exact heq
          · exact hprev k (by omega))
        refine ⟨b, ?_, hbeq⟩
        rw [loop.eq_1, hbody]; simp only [hlt, ↓reduceIte, hc, hr, bind_ok, hne, Bool.false_eq_true, lift]
        exact hb
  exact aux 8 0#usize rfl (fun k hk => by change k < 0 at hk; omega)

theorem merkle_verify_path_generic
    (D : Usize) (hD : D.val = 8)
    (nodeSpec : (ℕ → FKB) → (ℕ → FKB) → ℕ → FKB)
    (rootFn : Array solmath_fields.koala_bear.KoalaBear 8#usize → U64 → Slice (Array solmath_fields.koala_bear.KoalaBear 8#usize) →
      Result (Array solmath_fields.koala_bear.KoalaBear 8#usize))
    (hrootFn : ∀ leaf index path, (∀ k < 8, conW leaf k < pKB) →
      (∀ j < path.val.length, ∀ k < 8, conW (path.val.getD j (Array.repeat 8#usize 0#u32)) k < pKB) →
      ∃ d, rootFn leaf index path = .ok d ∧
        ∀ k < 8, conW d k < pKB ∧
          (conW d k : FKB) = merkleRootSpecKB nodeSpec (fun m => (conW leaf m : FKB)) index.val
            (path.val.map fun s m => (conW s m : FKB)) k)
    (loop0 loop1 : Array solmath_fields.koala_bear.KoalaBear 8#usize → Array solmath_fields.koala_bear.KoalaBear 8#usize → Usize → Result (ControlFlow Usize Bool))
    (hloop0 : ∀ root computed i, loop0 root computed i = do
      if i < D then
        let kb ← Array.index_usize computed i
        let kb1 ← Array.index_usize root i
        if kb != kb1 then ok (done false)
        else let i1 ← lift (core.num.Usize.wrapping_add i 1#usize); ok (cont i1)
      else ok (done true))
    (hloop1 : ∀ root computed i, loop1 root computed i = do
      if i < D then
        let kb ← Array.index_usize computed i
        let kb1 ← Array.index_usize root i
        if kb != kb1 then ok (done false)
        else let i1 ← lift (core.num.Usize.wrapping_add i 1#usize); ok (cont i1)
      else ok (done true))
    (verifyFn : Array solmath_fields.koala_bear.KoalaBear 8#usize → Array solmath_fields.koala_bear.KoalaBear 8#usize → U64 →
      Slice (Array solmath_fields.koala_bear.KoalaBear 8#usize) → Usize → Result Bool)
    (hverify : ∀ root leaf index path depth, verifyFn root leaf index path depth = do
      let i := Slice.len path
      if i != depth then ok false
      else
        if depth < 64#usize then
          let i1 ← lift (UScalar.cast .U32 depth)
          let i2 ← lift (Std.U64.wrapping_shr index i1)
          if i2 != 0#u64 then ok false
          else
            let computed ← rootFn leaf index path
            loop (loop0 root computed) 0#usize
        else
          let computed ← rootFn leaf index path
          loop (loop1 root computed) 0#usize)
    (root leaf_digest : Array solmath_fields.koala_bear.KoalaBear 8#usize) (index : U64)
    (path : Slice (Array solmath_fields.koala_bear.KoalaBear 8#usize)) (depth : Usize)
    (hroot : ∀ k < 8, conW root k < pKB) (hleaf : ∀ k < 8, conW leaf_digest k < pKB)
    (hpath : ∀ j < path.val.length, ∀ k < 8, conW (path.val.getD j (Array.repeat 8#usize 0#u32)) k < pKB) :
    ∃ b : Bool, verifyFn root leaf_digest index path depth = .ok b ∧
      (b = true ↔ path.val.length = depth.val ∧ index.val < 2 ^ depth.val ∧
        ∀ k < 8, (conW root k : FKB) =
          merkleRootSpecKB nodeSpec (fun m => (conW leaf_digest m : FKB)) index.val
            (path.val.map fun s m => (conW s m : FKB)) k) := by
  have hL : (Slice.len path).val = path.val.length := by rw [Slice.len_val, Slice.length]
  rw [hverify]
  by_cases hlen : (Slice.len path != depth) = true
  · have hneq : path.val.length ≠ depth.val := by
      intro e; exact (bne_iff_ne.mp hlen) (UScalar.eq_of_val_eq (by rw [hL, e]))
    simp only [hlen, ↓reduceIte]
    exact ⟨false, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h.1 hneq⟩⟩
  · have hlen_eq : path.val.length = depth.val := by
      have h : Slice.len path = depth := by by_contra hne; exact hlen (bne_iff_ne.mpr hne)
      rw [← hL, h]
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨comp, hcomp, hcomp_spec⟩ := hrootFn leaf_digest index path hleaf hpath
    have hcomp_iff : (∀ k < 8, conW comp k = conW root k) ↔
        (∀ k < 8, (conW root k : FKB) =
          merkleRootSpecKB nodeSpec (fun m => (conW leaf_digest m : FKB)) index.val
            (path.val.map fun s m => (conW s m : FKB)) k) := by
      constructor
      · intro h k hk; rw [← h k hk]; exact (hcomp_spec k hk).2
      · intro h k hk
        have heqF : (conW comp k : FKB) = (conW root k : FKB) := (hcomp_spec k hk).2.trans (h k hk).symm
        have hv := congrArg ZMod.val heqF
        rwa [ZMod.val_natCast_of_lt (hcomp_spec k hk).1, ZMod.val_natCast_of_lt (hroot k hk)] at hv
    by_cases hd64 : depth < 64#usize
    · have hdlt : depth.val < 64 := hd64
      have hcast : (UScalar.cast .U32 depth).val = depth.val := cast_usize_u32KB depth (by omega)
      have hshr : (U64.wrapping_shr index (UScalar.cast .U32 depth)).val = index.val / 2 ^ depth.val := by
        rw [u64_shr_valKB _ _ (by omega), hcast]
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
        obtain ⟨b, hb, hbeq⟩ := digest8_eq_loopKB D hD loop0 hloop0 root comp
        exact ⟨b, hb, by rw [hbeq, hcomp_iff]; exact ⟨fun h => ⟨hlen_eq, hlt_idx, h⟩, fun h => h.2.2⟩⟩
    · have hdge : 64 ≤ depth.val := by change ¬ depth.val < 64 at hd64; omega
      have hlt_idx : index.val < 2 ^ depth.val := by
        have h64 : index.val < 2 ^ 64 := by have h := index.hBounds; rwa [UScalarTy.U64_numBits_eq] at h
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by decide) hdge)
      simp only [hd64, ↓reduceIte, hcomp, bind_ok]
      obtain ⟨b, hb, hbeq⟩ := digest8_eq_loopKB D hD loop1 hloop1 root comp
      exact ⟨b, hb, by rw [hbeq, hcomp_iff]; exact ⟨fun h => ⟨hlen_eq, hlt_idx, h⟩, fun h => h.2.2⟩⟩

/-! ## Width 16 (`koala_bear::poseidon2::w16`)

Parameters: `WIDTH = 16`, `RATE = 8`, `DIGEST = 8`, 4 initial full rounds (`w16.INITIAL`),
20 partial rounds (`w16.INTERNAL`, diagonal `w16.DIAG`), 4 final full rounds (`w16.FINAL`),
S-box `x^3`. -/

/-! # Poseidon2 over KoalaBear at width 16: the Rust computes the permutation

The proof structure follows `Poseidon.lean` (the Mersenne-31 width-24 permutation). -/

namespace W16Impl
open Aeneas Aeneas.Std Aeneas.Std.Result

abbrev pU : U64 := UScalar.cast .U64 SolmathFields.koala_bear.P

theorem p64_ok : solmath_fields.koala_bear.lanes.P64 = .ok pU := by rw [koala_bear_P64]; exact P64_ok

theorem p64_val : pU.val = pKB := P64_val

/-- `x % P` never fails and is the remainder. -/
theorem modp (x : U64) : ∃ r : U64, (x % pU) = Result.ok r ∧ r.val = x.val % pKB :=
  ⟨_, remP x, umodP_val x⟩

/-! ## Lanes, states, and loops -/


theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← Result.ok (a, b); f x y) = f a b := by rw [bind_ok]; rfl

theorem bind_ok_pair2 {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let ((x, y), z) ← Result.ok ((a, b), c); f x y z) = f a b c := by rw [bind_ok]; rfl

theorem bind_ok_triple {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← Result.ok (a, b, c); f x y z) = f a b c := by rw [bind_ok]; rfl

abbrev Lanes := Array U64 16#usize
abbrev State := Array solmath_fields.koala_bear.KoalaBear 16#usize

/-- The integer in lane `k` (zero past the end). -/
def lane (s : Lanes) (k : ℕ) : ℕ := (s.val.getD k 0#u64).val

theorem len (s : Lanes) : s.val.length = 16 := by have h := s.property; simp [h]

/-- Entry `k` of a table of 16 round constants or state elements. -/
def con (rc : Array U32 16#usize) (k : ℕ) : ℕ := (rc.val.getD k 0#u32).val

theorem con_lt (rc : Array U32 16#usize) (k : ℕ) : con rc k < 2 ^ 32 := u32_lt _

theorem index_ok_impl {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; omega)) := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (a.val[i.val]'hlt)
  rw [List.getElem?_eq_getElem hlt]

theorem update_ok_impl {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (hi : i.val < n.val) :
    ∃ a' : Array α n, Array.update a i x = .ok a' ∧ a'.val = a.val.set i.val x := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.update
  have hget : a[i]? = some (a.val[i.val]'hlt) := by
    change a.val[i.val]? = some (a.val[i.val]'hlt)
    exact List.getElem?_eq_getElem hlt
  rw [hget]
  exact ⟨_, rfl, Array.from_val _ _⟩

theorem idx (s : Lanes) (i : Usize) (h : i.val < 16) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = lane s i.val := by
  refine ⟨_, index_ok_impl s i h, ?_⟩
  unfold lane
  rw [List.getD_eq_getElem _ _ (by rw [len]; exact h)]

theorem upd (s : Lanes) (i : Usize) (v : U64) (h : i.val < 16) :
    ∃ s' : Lanes, Array.update s i v = .ok s' ∧
      ∀ k, lane s' k = if k = i.val then v.val else lane s k := by
  obtain ⟨s', h1, h2⟩ := update_ok_impl s i v h
  refine ⟨s', h1, fun k => ?_⟩
  unfold lane
  rw [h2]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, len]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem state_idx (st : State) (i : Usize) (h : i.val < 16) :
    ∃ x : solmath_fields.koala_bear.KoalaBear, Array.index_usize st i = .ok x ∧ x.val = con st i.val := by
  refine ⟨_, index_ok_impl st i h, ?_⟩
  unfold con
  rw [List.getD_eq_getElem _ _ (by have := st.property; have h2 : (16#usize).val = 16 := rfl; omega)]

theorem rc_idx (rc : Array U32 16#usize) (i : Usize) (h : i.val < 16) :
    ∃ x : U32, Array.index_usize rc i = .ok x ∧ x.val = con rc i.val := by
  refine ⟨_, index_ok_impl rc i h, ?_⟩
  unfold con
  rw [List.getD_eq_getElem _ _ (by have := rc.property; have h2 : (16#usize).val = 16 := rfl; omega)]

theorem state_upd (st : State) (i : Usize) (v : solmath_fields.koala_bear.KoalaBear) (h : i.val < 16) :
    ∃ st' : State, Array.update st i v = .ok st' ∧
      ∀ k, con st' k = if k = i.val then v.val else con st k := by
  obtain ⟨st', h1, h2⟩ := update_ok_impl st i v h
  have hlen : st.val.length = 16 := by have := st.property; simp [this]
  refine ⟨st', h1, fun k => ?_⟩
  unfold con
  rw [h2]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]


theorem table_idxK {α : Type} {n : Usize} (a : Array α n) (i : Usize) (k : ℕ) (d : α)
    (hk : i.val = k) (h : k < n.val) : Array.index_usize a i = .ok (a.val.getD k d) := by
  have hi : i.val < n.val := by omega
  have hlt : k < a.val.length := by have := a.property; omega
  rw [index_ok_impl a i hi, List.getD_eq_getElem _ _ hlt]
  congr 1; simp only [hk]

theorem idxK (s : Lanes) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 16) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = lane s k := by
  obtain ⟨x, hx, vx⟩ := idx s i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

theorem updK (s : Lanes) (i : Usize) (k : ℕ) (v : U64) (hk : i.val = k) (h : k < 16) :
    ∃ s' : Lanes, Array.update s i v = .ok s' ∧
      ∀ j, lane s' j = if j = k then v.val else lane s j := by
  obtain ⟨s', hs', ws'⟩ := upd s i v (by omega)
  exact ⟨s', hs', fun j => by rw [ws' j, hk]⟩

theorem state_idxK (st : State) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 16) :
    ∃ x : solmath_fields.koala_bear.KoalaBear, Array.index_usize st i = .ok x ∧ x.val = con st k := by
  obtain ⟨x, hx, vx⟩ := state_idx st i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

theorem rc_idxK (rc : Array U32 16#usize) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 16) :
    ∃ x : U32, Array.index_usize rc i = .ok x ∧ x.val = con rc k := by
  obtain ⟨x, hx, vx⟩ := rc_idx rc i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

/-- A loop whose counter reaches its end in `n` steps. -/
theorem loop_spec_impl {α β : Type} (body : α → Result (ControlFlow α β))
    (I : ℕ → α → Prop) (Q : β → Prop)
    (step : ∀ n x, I (n + 1) x → ∃ x', body x = .ok (.cont x') ∧ I n x')
    (last : ∀ x, I 0 x → ∃ y, body x = .ok (.done y) ∧ Q y) :
    ∀ n x, I n x → ∃ y, loop body x = .ok y ∧ Q y := by
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain ⟨y, hb, hq⟩ := last x hx
    exact ⟨y, by rw [loop.eq_1, hb, bind_ok], hq⟩
  | succ n ih =>
    intro x hx
    obtain ⟨x', hb, hx'⟩ := step n x hx
    obtain ⟨y, hl, hq⟩ := ih x' hx'
    exact ⟨y, by rw [loop.eq_1, hb, bind_ok]; exact hl, hq⟩

/-! ## Integer meaning of each kernel -/

theorem width : poseidon2.koala_bear.w16.WIDTH.val = 16 := by unfold poseidon2.koala_bear.w16.WIDTH; rfl

/-- Entry `k` of the internal diagonal `DIAG`, stored as a canonical residue. -/
def dg (k : ℕ) : ℕ := (poseidon2.koala_bear.w16.DIAG.val.getD k 0#u32).val

theorem dg0 : dg 0 = pKB - 2 := by
  unfold dg poseidon2.koala_bear.w16.DIAG; rfl

theorem sbox_ok (x : U64) (h : x.val < 2 ^ 31) :
    ∃ y, poseidon2.koala_bear.w16.sbox x = .ok y ∧ y.val = x.val ^ 3 % pKB := by
  unfold poseidon2.koala_bear.w16.sbox
  simp only [p64_ok, lift, bind_ok]
  have hsq : ∀ a b : ℕ, a < 2 ^ 31 → b < 2 ^ 31 → a * b < 2 ^ 64 := fun a b ha hb =>
    lt_trans (Nat.mul_lt_mul'' ha hb) (by decide)
  have hm : ∀ n, n % pKB < 2 ^ 31 := fun n => lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨x2, h2, v2⟩ := modp (core.num.U64.wrapping_mul x x)
  rw [h2, bind_ok]
  rw [mul64 (hsq _ _ h h)] at v2
  have b2 : x2.val < 2 ^ 31 := by rw [v2]; exact hm _
  obtain ⟨x3, h3, v3⟩ := modp (core.num.U64.wrapping_mul x2 x)
  rw [mul64 (hsq _ _ b2 h)] at v3
  refine ⟨x3, h3, ?_⟩
  rw [v3, v2]
  apply (ZMod.natCast_eq_natCast_iff' _ _ pKB).mp
  simp only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod]
  ring

theorem sbox_umod_ok (x : U64) (c : U32) (hx : x.val < 2 ^ 40) :
    ∃ y, poseidon2.koala_bear.w16.sbox (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU) = .ok y ∧
      y.val = ((x.val + c.val) % pKB) ^ 3 % pKB := by
  have hc : c.val < 2 ^ 32 := u32_lt c
  have hv : (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU).val = (x.val + c.val) % pKB := by
    rw [umodP_val, add64 (by rw [cast64]; omega), cast64]
  have Br : (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU).val < 2 ^ 31 := by
    rw [hv]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y, hy, vy⟩ := sbox_ok _ Br
  rw [hv] at vy
  exact ⟨y, hy, vy⟩

/-- The four-lane block, over the integers. -/
def blockN_impl {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  let b := 4 * (k / 4)
  if k % 4 = 0 then 2 * f b + 3 * f (b + 1) + f (b + 2) + f (b + 3)
  else if k % 4 = 1 then f b + 2 * f (b + 1) + 3 * f (b + 2) + f (b + 3)
  else if k % 4 = 2 then f b + f (b + 1) + 2 * f (b + 2) + 3 * f (b + 3)
  else 3 * f b + f (b + 1) + f (b + 2) + 2 * f (b + 3)

theorem block4_inline_ok (s : Lanes) (k : Usize) (a b c d : U64)
    (hk : k.val + 4 ≤ 16)
    (ha : a.val < 2 ^ 40) (hb : b.val < 2 ^ 40) (hc : c.val < 2 ^ 40) (hd : d.val < 2 ^ 40) :
    ∃ s', poseidon2.koala_bear.w16.block4_inline s k a b c d = .ok s' ∧
      ∀ j, lane s' j =
        if j = k.val then 2 * a.val + 3 * b.val + c.val + d.val
        else if j = k.val + 1 then a.val + 2 * b.val + 3 * c.val + d.val
        else if j = k.val + 2 then a.val + b.val + 2 * c.val + 3 * d.val
        else if j = k.val + 3 then 3 * a.val + b.val + c.val + 2 * d.val
        else lane s j := by
  unfold poseidon2.koala_bear.w16.block4_inline
  simp only [lift, bind_ok]
  have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
  have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
  have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
  have ht01 : (core.num.U64.wrapping_add a b).val = a.val + b.val := add64 (by omega)
  have ht23 : (core.num.U64.wrapping_add c d).val = c.val + d.val := add64 (by omega)
  generalize core.num.U64.wrapping_add a b = t01 at ht01 ⊢
  generalize core.num.U64.wrapping_add c d = t23 at ht23 ⊢
  have ht0123 : (core.num.U64.wrapping_add t01 t23).val = t01.val + t23.val := add64 (by omega)
  generalize core.num.U64.wrapping_add t01 t23 = t0123 at ht0123 ⊢
  have ht01123 : (core.num.U64.wrapping_add t0123 b).val = t0123.val + b.val := add64 (by omega)
  have ht01233 : (core.num.U64.wrapping_add t0123 d).val = t0123.val + d.val := add64 (by omega)
  generalize core.num.U64.wrapping_add t0123 b = t01123 at ht01123 ⊢
  generalize core.num.U64.wrapping_add t0123 d = t01233 at ht01233 ⊢
  have hv0 : (core.num.U64.wrapping_add t01123 t01).val = t01123.val + t01.val := add64 (by omega)
  have h2c : (U64.wrapping_shl c 1#u32).val = 2 * c.val := dbl64 (by omega)
  have hv1 : (core.num.U64.wrapping_add t01123 (U64.wrapping_shl c 1#u32)).val = t01123.val + 2 * c.val := by
    rw [add64 (by rw [h2c]; omega), h2c]
  have hv2 : (core.num.U64.wrapping_add t01233 t23).val = t01233.val + t23.val := add64 (by omega)
  have h2a : (U64.wrapping_shl a 1#u32).val = 2 * a.val := dbl64 (by omega)
  have hv3 : (core.num.U64.wrapping_add t01233 (U64.wrapping_shl a 1#u32)).val = t01233.val + 2 * a.val := by
    rw [add64 (by rw [h2a]; omega), h2a]
  obtain ⟨s1, h1, w1⟩ := upd s k (core.num.U64.wrapping_add t01123 t01) (by omega)
  obtain ⟨s2, h2, w2⟩ := upd s1 (core.num.Usize.wrapping_add k 1#usize) (core.num.U64.wrapping_add t01123 (U64.wrapping_shl c 1#u32)) (by rw [e1]; omega)
  obtain ⟨s3, h3, w3⟩ := upd s2 (core.num.Usize.wrapping_add k 2#usize) (core.num.U64.wrapping_add t01233 t23) (by rw [e2]; omega)
  obtain ⟨s4, h4, w4⟩ := upd s3 (core.num.Usize.wrapping_add k 3#usize) (core.num.U64.wrapping_add t01233 (U64.wrapping_shl a 1#u32)) (by rw [e3]; omega)
  simp only [h1, h2, h3, h4, bind_ok]
  refine ⟨s4, rfl, fun j => ?_⟩
  rw [w4, w3, w2, w1, e1, e2, e3, hv0, hv1, hv2, hv3]
  split_ifs <;> omega

theorem block4_inline_okK (s : Lanes) (i : Usize) (k : ℕ) (a b c d : U64)
    (hi : i.val = k) (hk : k + 4 ≤ 16)
    (ha : a.val < 2 ^ 40) (hb : b.val < 2 ^ 40) (hc : c.val < 2 ^ 40) (hd : d.val < 2 ^ 40) :
    ∃ s', poseidon2.koala_bear.w16.block4_inline s i a b c d = .ok s' ∧
      ∀ j, lane s' j =
        if j = k then 2 * a.val + 3 * b.val + c.val + d.val
        else if j = k + 1 then a.val + 2 * b.val + 3 * c.val + d.val
        else if j = k + 2 then a.val + b.val + 2 * c.val + 3 * d.val
        else if j = k + 3 then 3 * a.val + b.val + c.val + 2 * d.val
        else lane s j := by
  obtain ⟨s', hs', ws'⟩ := block4_inline_ok s i a b c d (by omega) ha hb hc hd
  exact ⟨s', hs', fun j => by rw [ws' j, hi]⟩

/-- Every lane plus the sum of its column. -/
def columnsN {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  f k + (f (k % 4) + f (k % 4 + 4) + f (k % 4 + 8) + f (k % 4 + 12))

theorem init_blocks_ok (state : State) (s : Lanes) (hB : ∀ k < 16, con state k < pKB) :
    ∃ t, poseidon2.koala_bear.w16.init_blocks state s = .ok t ∧ ∀ k < 16, lane t k = blockN_impl (con state) k := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w16.init_blocks
  simp only [lift, bind_ok]
  obtain ⟨x0, hx0, vx0⟩ := state_idxK state 0#usize 0 rfl (by decide)
  obtain ⟨x1, hx1, vx1⟩ := state_idxK state 1#usize 1 rfl (by decide)
  obtain ⟨x2, hx2, vx2⟩ := state_idxK state 2#usize 2 rfl (by decide)
  obtain ⟨x3, hx3, vx3⟩ := state_idxK state 3#usize 3 rfl (by decide)
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 (UScalar.cast .U64 x0) (UScalar.cast .U64 x1) (UScalar.cast .U64 x2) (UScalar.cast .U64 x3) rfl (by decide) (by rw [cast64, vx0]; have := hB 0 (by decide); omega) (by rw [cast64, vx1]; have := hB 1 (by decide); omega) (by rw [cast64, vx2]; have := hB 2 (by decide); omega) (by rw [cast64, vx3]; have := hB 3 (by decide); omega)
  obtain ⟨x4, hx4, vx4⟩ := state_idxK state 4#usize 4 rfl (by decide)
  obtain ⟨x5, hx5, vx5⟩ := state_idxK state 5#usize 5 rfl (by decide)
  obtain ⟨x6, hx6, vx6⟩ := state_idxK state 6#usize 6 rfl (by decide)
  obtain ⟨x7, hx7, vx7⟩ := state_idxK state 7#usize 7 rfl (by decide)
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 (UScalar.cast .U64 x4) (UScalar.cast .U64 x5) (UScalar.cast .U64 x6) (UScalar.cast .U64 x7) rfl (by decide) (by rw [cast64, vx4]; have := hB 4 (by decide); omega) (by rw [cast64, vx5]; have := hB 5 (by decide); omega) (by rw [cast64, vx6]; have := hB 6 (by decide); omega) (by rw [cast64, vx7]; have := hB 7 (by decide); omega)
  obtain ⟨x8, hx8, vx8⟩ := state_idxK state 8#usize 8 rfl (by decide)
  obtain ⟨x9, hx9, vx9⟩ := state_idxK state 9#usize 9 rfl (by decide)
  obtain ⟨x10, hx10, vx10⟩ := state_idxK state 10#usize 10 rfl (by decide)
  obtain ⟨x11, hx11, vx11⟩ := state_idxK state 11#usize 11 rfl (by decide)
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 (UScalar.cast .U64 x8) (UScalar.cast .U64 x9) (UScalar.cast .U64 x10) (UScalar.cast .U64 x11) rfl (by decide) (by rw [cast64, vx8]; have := hB 8 (by decide); omega) (by rw [cast64, vx9]; have := hB 9 (by decide); omega) (by rw [cast64, vx10]; have := hB 10 (by decide); omega) (by rw [cast64, vx11]; have := hB 11 (by decide); omega)
  obtain ⟨x12, hx12, vx12⟩ := state_idxK state 12#usize 12 rfl (by decide)
  obtain ⟨x13, hx13, vx13⟩ := state_idxK state 13#usize 13 rfl (by decide)
  obtain ⟨x14, hx14, vx14⟩ := state_idxK state 14#usize 14 rfl (by decide)
  obtain ⟨x15, hx15, vx15⟩ := state_idxK state 15#usize 15 rfl (by decide)
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 (UScalar.cast .U64 x12) (UScalar.cast .U64 x13) (UScalar.cast .U64 x14) (UScalar.cast .U64 x15) rfl (by decide) (by rw [cast64, vx12]; have := hB 12 (by decide); omega) (by rw [cast64, vx13]; have := hB 13 (by decide); omega) (by rw [cast64, vx14]; have := hB 14 (by decide); omega) (by rw [cast64, vx15]; have := hB 15 (by decide); omega)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hs1, hs2, hs3, hs4, solmath_fields.koala_bear.KoalaBear.get, bind_ok]
  refine ⟨s4, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [cast64, vx0, vx1, vx2, vx3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [cast64, vx4, vx5, vx6, vx7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [cast64, vx8, vx9, vx10, vx11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  rw [ws4]; simp only [cast64, vx12, vx13, vx14, vx15]
  have hdiv : 4 * (k / 4) = 12 := by omega
  unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp

theorem mix_col_ok (s : Lanes) (c : Usize) (hc : c.val < 4) (hB : ∀ m < 4, lane s (c.val + 4 * m) < 2 ^ 40) :
    ∃ t, poseidon2.koala_bear.w16.mix_col s c = .ok t ∧
      ∀ j < 16, lane t j = if j % 4 = c.val then columnsN (lane s) j else lane s j := by
  unfold poseidon2.koala_bear.w16.mix_col
  simp only [lift, bind_ok]
  have e4 : (core.num.Usize.wrapping_add c 4#usize).val = c.val + 4 := addU (by change c.val + 4 < _; omega)
  have e8 : (core.num.Usize.wrapping_add c 8#usize).val = c.val + 8 := addU (by change c.val + 8 < _; omega)
  have e12 : (core.num.Usize.wrapping_add c 12#usize).val = c.val + 12 := addU (by change c.val + 12 < _; omega)
  obtain ⟨x0, h0, v0⟩ := idx s c (by omega)
  obtain ⟨x1, h1, v1⟩ := idx s (core.num.Usize.wrapping_add c 4#usize) (by rw [e4]; omega)
  rw [e4] at v1
  obtain ⟨x2, h2, v2⟩ := idx s (core.num.Usize.wrapping_add c 8#usize) (by rw [e8]; omega)
  rw [e8] at v2
  obtain ⟨x3, h3, v3⟩ := idx s (core.num.Usize.wrapping_add c 12#usize) (by rw [e12]; omega)
  rw [e12] at v3
  simp only [h0, h1, h2, h3, bind_ok]
  have B0 : x0.val < 2 ^ 40 := by rw [v0]; simpa using hB 0 (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [v1]; simpa using hB 1 (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [v2]; simpa using hB 2 (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [v3]; simpa using hB 3 (by decide)
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = sum at t3 ⊢
  have go : ∀ x : U64, x.val < 2 ^ 40 → (core.num.U64.wrapping_add x sum).val = x.val + sum.val := fun x hx => add64 (by omega)
  obtain ⟨u0, g0, w0⟩ := upd s c (core.num.U64.wrapping_add x0 sum) (by omega)
  rw [go _ B0] at w0
  obtain ⟨u1, g1, w1⟩ := upd u0 (core.num.Usize.wrapping_add c 4#usize) (core.num.U64.wrapping_add x1 sum) (by rw [e4]; omega)
  rw [e4, go _ B1] at w1
  obtain ⟨u2, g2, w2⟩ := upd u1 (core.num.Usize.wrapping_add c 8#usize) (core.num.U64.wrapping_add x2 sum) (by rw [e8]; omega)
  rw [e8, go _ B2] at w2
  obtain ⟨u3, g3, w3⟩ := upd u2 (core.num.Usize.wrapping_add c 12#usize) (core.num.U64.wrapping_add x3 sum) (by rw [e12]; omega)
  rw [e12, go _ B3] at w3
  simp only [g0, g1, g2, g3, bind_ok]
  refine ⟨u3, rfl, fun j hj => ?_⟩
  rw [w3, w2, w1, w0]
  by_cases hmod : j % 4 = c.val
  · rw [ite_eq_left hmod]; unfold columnsN; rw [hmod]
    have hj' : j = c.val ∨ j = c.val + 4 ∨ j = c.val + 8 ∨ j = c.val + 12 := by omega
    rcases hj' with h | h | h | h <;> subst h <;> simp only [← v0, ← v1, ← v2, ← v3] <;> split_ifs <;> omega
  · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem mix_col_okK (s : Lanes) (ci : Usize) (c : ℕ) (hci : ci.val = c) (hc : c < 4)
    (hB : ∀ m < 4, lane s (c + 4 * m) < 2 ^ 40) :
    ∃ t, poseidon2.koala_bear.w16.mix_col s ci = .ok t ∧ ∀ j < 16, lane t j = if j % 4 = c then columnsN (lane s) j else lane s j := by
  obtain ⟨t, ht, wt⟩ := mix_col_ok s ci (by omega) (fun m hm => by rw [hci]; exact hB m hm)
  exact ⟨t, ht, fun j hj => by rw [wt j hj, hci]⟩

theorem mix_all_cols_ok (s : Lanes) (hB : ∀ k < 16, lane s k < 2 ^ 40) :
    ∃ t, poseidon2.koala_bear.w16.mix_all_cols s = .ok t ∧ ∀ k < 16, lane t k = columnsN (lane s) k := by
  unfold poseidon2.koala_bear.w16.mix_all_cols
  obtain ⟨s1, h1, w1⟩ := mix_col_okK s 0#usize 0 rfl (by decide) (fun m hm => hB _ (by omega))
  obtain ⟨s2, h2, w2⟩ := mix_col_okK s1 1#usize 1 rfl (by decide) (fun m hm => by rw [w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  obtain ⟨s3, h3, w3⟩ := mix_col_okK s2 2#usize 2 rfl (by decide) (fun m hm => by rw [w2 _ (by omega), ite_eq_right (by omega), w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  obtain ⟨s4, h4, w4⟩ := mix_col_okK s3 3#usize 3 rfl (by decide) (fun m hm => by rw [w3 _ (by omega), ite_eq_right (by omega), w2 _ (by omega), ite_eq_right (by omega), w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  simp only [h1, h2, h3, h4, bind_ok]
  refine ⟨s4, rfl, fun k hk => ?_⟩
  have hcols : ∀ (u : Lanes) (c : ℕ), c < 4 → (∀ j < 16, j % 4 = c → lane u j = lane s j) →
      ∀ j < 16, j % 4 = c → columnsN (lane u) j = columnsN (lane s) j := by
    intro u c hc hu j hj hmod; unfold columnsN
    rw [hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega)]
  rw [w4 k hk]; by_cases h3' : k % 4 = 3
  · rw [ite_eq_left h3']; exact hcols s3 3 (by decide) (fun j hj hm => by rw [w3 j hj, ite_eq_right (by omega), w2 j hj, ite_eq_right (by omega), w1 j hj, ite_eq_right (by omega)]) k hk h3'
  · rw [ite_eq_right h3', w3 k hk]; by_cases h2' : k % 4 = 2
    · rw [ite_eq_left h2']; exact hcols s2 2 (by decide) (fun j hj hm => by rw [w2 j hj, ite_eq_right (by omega), w1 j hj, ite_eq_right (by omega)]) k hk h2'
    · rw [ite_eq_right h2', w2 k hk]; by_cases h1' : k % 4 = 1
      · rw [ite_eq_left h1']; exact hcols s1 1 (by decide) (fun j hj hm => by rw [w1 j hj, ite_eq_right (by omega)]) k hk h1'
      · rw [ite_eq_right h1', w1 k hk, ite_eq_left (by omega)]

theorem full_sbox_blocks_ok (s : Lanes) (rc : Array U32 16#usize) (hB : ∀ k < 16, lane s k < 2 ^ 40) :
    ∃ t, poseidon2.koala_bear.w16.full_sbox_blocks s rc = .ok t ∧
      ∀ k < 16, lane t k = blockN_impl (fun j => ((lane s j + con rc j) % pKB) ^ 3 % pKB) k := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w16.full_sbox_blocks poseidon2.koala_bear.w16.block4_0 poseidon2.koala_bear.w16.block4_4 poseidon2.koala_bear.w16.block4_8 poseidon2.koala_bear.w16.block4_12
  simp only [p64_ok, remP, lift, bind_ok]
  obtain ⟨x0, hx0, vx0⟩ := idxK s 0#usize 0 rfl (by decide)
  obtain ⟨c0, hc0, vc0⟩ := rc_idxK rc 0#usize 0 rfl (by decide)
  obtain ⟨y0, hy0, vy0⟩ := sbox_umod_ok x0 c0 (by rw [vx0]; exact hB 0 (by decide))
  rw [vx0, vc0] at vy0
  obtain ⟨x1, hx1, vx1⟩ := idxK s 1#usize 1 rfl (by decide)
  obtain ⟨c1, hc1, vc1⟩ := rc_idxK rc 1#usize 1 rfl (by decide)
  obtain ⟨y1, hy1, vy1⟩ := sbox_umod_ok x1 c1 (by rw [vx1]; exact hB 1 (by decide))
  rw [vx1, vc1] at vy1
  obtain ⟨x2, hx2, vx2⟩ := idxK s 2#usize 2 rfl (by decide)
  obtain ⟨c2, hc2, vc2⟩ := rc_idxK rc 2#usize 2 rfl (by decide)
  obtain ⟨y2, hy2, vy2⟩ := sbox_umod_ok x2 c2 (by rw [vx2]; exact hB 2 (by decide))
  rw [vx2, vc2] at vy2
  obtain ⟨x3, hx3, vx3⟩ := idxK s 3#usize 3 rfl (by decide)
  obtain ⟨c3, hc3, vc3⟩ := rc_idxK rc 3#usize 3 rfl (by decide)
  obtain ⟨y3, hy3, vy3⟩ := sbox_umod_ok x3 c3 (by rw [vx3]; exact hB 3 (by decide))
  rw [vx3, vc3] at vy3
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 y0 y1 y2 y3 rfl (by decide) (by rw [vy0]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy1]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy2]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy3]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x4, hx4, vx4⟩ := idxK s1 4#usize 4 rfl (by decide)
  rw [ws1] at vx4; simp at vx4
  obtain ⟨c4, hc4, vc4⟩ := rc_idxK rc 4#usize 4 rfl (by decide)
  obtain ⟨y4, hy4, vy4⟩ := sbox_umod_ok x4 c4 (by rw [vx4]; exact hB 4 (by decide))
  rw [vx4, vc4] at vy4
  obtain ⟨x5, hx5, vx5⟩ := idxK s1 5#usize 5 rfl (by decide)
  rw [ws1] at vx5; simp at vx5
  obtain ⟨c5, hc5, vc5⟩ := rc_idxK rc 5#usize 5 rfl (by decide)
  obtain ⟨y5, hy5, vy5⟩ := sbox_umod_ok x5 c5 (by rw [vx5]; exact hB 5 (by decide))
  rw [vx5, vc5] at vy5
  obtain ⟨x6, hx6, vx6⟩ := idxK s1 6#usize 6 rfl (by decide)
  rw [ws1] at vx6; simp at vx6
  obtain ⟨c6, hc6, vc6⟩ := rc_idxK rc 6#usize 6 rfl (by decide)
  obtain ⟨y6, hy6, vy6⟩ := sbox_umod_ok x6 c6 (by rw [vx6]; exact hB 6 (by decide))
  rw [vx6, vc6] at vy6
  obtain ⟨x7, hx7, vx7⟩ := idxK s1 7#usize 7 rfl (by decide)
  rw [ws1] at vx7; simp at vx7
  obtain ⟨c7, hc7, vc7⟩ := rc_idxK rc 7#usize 7 rfl (by decide)
  obtain ⟨y7, hy7, vy7⟩ := sbox_umod_ok x7 c7 (by rw [vx7]; exact hB 7 (by decide))
  rw [vx7, vc7] at vy7
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 y4 y5 y6 y7 rfl (by decide) (by rw [vy4]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy5]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy6]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy7]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x8, hx8, vx8⟩ := idxK s2 8#usize 8 rfl (by decide)
  rw [ws2, ws1] at vx8; simp at vx8
  obtain ⟨c8, hc8, vc8⟩ := rc_idxK rc 8#usize 8 rfl (by decide)
  obtain ⟨y8, hy8, vy8⟩ := sbox_umod_ok x8 c8 (by rw [vx8]; exact hB 8 (by decide))
  rw [vx8, vc8] at vy8
  obtain ⟨x9, hx9, vx9⟩ := idxK s2 9#usize 9 rfl (by decide)
  rw [ws2, ws1] at vx9; simp at vx9
  obtain ⟨c9, hc9, vc9⟩ := rc_idxK rc 9#usize 9 rfl (by decide)
  obtain ⟨y9, hy9, vy9⟩ := sbox_umod_ok x9 c9 (by rw [vx9]; exact hB 9 (by decide))
  rw [vx9, vc9] at vy9
  obtain ⟨x10, hx10, vx10⟩ := idxK s2 10#usize 10 rfl (by decide)
  rw [ws2, ws1] at vx10; simp at vx10
  obtain ⟨c10, hc10, vc10⟩ := rc_idxK rc 10#usize 10 rfl (by decide)
  obtain ⟨y10, hy10, vy10⟩ := sbox_umod_ok x10 c10 (by rw [vx10]; exact hB 10 (by decide))
  rw [vx10, vc10] at vy10
  obtain ⟨x11, hx11, vx11⟩ := idxK s2 11#usize 11 rfl (by decide)
  rw [ws2, ws1] at vx11; simp at vx11
  obtain ⟨c11, hc11, vc11⟩ := rc_idxK rc 11#usize 11 rfl (by decide)
  obtain ⟨y11, hy11, vy11⟩ := sbox_umod_ok x11 c11 (by rw [vx11]; exact hB 11 (by decide))
  rw [vx11, vc11] at vy11
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 y8 y9 y10 y11 rfl (by decide) (by rw [vy8]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy9]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy10]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy11]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x12, hx12, vx12⟩ := idxK s3 12#usize 12 rfl (by decide)
  rw [ws3, ws2, ws1] at vx12; simp at vx12
  obtain ⟨c12, hc12, vc12⟩ := rc_idxK rc 12#usize 12 rfl (by decide)
  obtain ⟨y12, hy12, vy12⟩ := sbox_umod_ok x12 c12 (by rw [vx12]; exact hB 12 (by decide))
  rw [vx12, vc12] at vy12
  obtain ⟨x13, hx13, vx13⟩ := idxK s3 13#usize 13 rfl (by decide)
  rw [ws3, ws2, ws1] at vx13; simp at vx13
  obtain ⟨c13, hc13, vc13⟩ := rc_idxK rc 13#usize 13 rfl (by decide)
  obtain ⟨y13, hy13, vy13⟩ := sbox_umod_ok x13 c13 (by rw [vx13]; exact hB 13 (by decide))
  rw [vx13, vc13] at vy13
  obtain ⟨x14, hx14, vx14⟩ := idxK s3 14#usize 14 rfl (by decide)
  rw [ws3, ws2, ws1] at vx14; simp at vx14
  obtain ⟨c14, hc14, vc14⟩ := rc_idxK rc 14#usize 14 rfl (by decide)
  obtain ⟨y14, hy14, vy14⟩ := sbox_umod_ok x14 c14 (by rw [vx14]; exact hB 14 (by decide))
  rw [vx14, vc14] at vy14
  obtain ⟨x15, hx15, vx15⟩ := idxK s3 15#usize 15 rfl (by decide)
  rw [ws3, ws2, ws1] at vx15; simp at vx15
  obtain ⟨c15, hc15, vc15⟩ := rc_idxK rc 15#usize 15 rfl (by decide)
  obtain ⟨y15, hy15, vy15⟩ := sbox_umod_ok x15 c15 (by rw [vx15]; exact hB 15 (by decide))
  rw [vx15, vc15] at vy15
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 y12 y13 y14 y15 rfl (by decide) (by rw [vy12]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy13]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy14]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy15]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  simp only [hx0, hc0, hy0, hx1, hc1, hy1, hx2, hc2, hy2, hx3, hc3, hy3, hx4, hc4, hy4, hx5, hc5, hy5, hx6, hc6, hy6, hx7, hc7, hy7, hx8, hc8, hy8, hx9, hc9, hy9, hx10, hc10, hy10, hx11, hc11, hy11, hx12, hc12, hy12, hx13, hc13, hy13, hx14, hc14, hy14, hx15, hc15, hy15, hs1, hs2, hs3, hs4, solmath_fields.koala_bear.KoalaBear.get, bind_ok]
  refine ⟨s4, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [vy0, vy1, vy2, vy3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [vy4, vy5, vy6, vy7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [vy8, vy9, vy10, vy11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  rw [ws4]; simp only [vy12, vy13, vy14, vy15]
  have hdiv : 4 * (k / 4) = 12 := by omega
  unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp

theorem sum_ico_expand (f : ℕ → ℕ) : ∑ k ∈ Finset.Ico 1 16, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  rw [Finset.sum_Ico_succ_top (by decide : 1 ≤ 15), Finset.sum_Ico_succ_top (by decide : 1 ≤ 14), Finset.sum_Ico_succ_top (by decide : 1 ≤ 13), Finset.sum_Ico_succ_top (by decide : 1 ≤ 12), Finset.sum_Ico_succ_top (by decide : 1 ≤ 11), Finset.sum_Ico_succ_top (by decide : 1 ≤ 10), Finset.sum_Ico_succ_top (by decide : 1 ≤ 9), Finset.sum_Ico_succ_top (by decide : 1 ≤ 8), Finset.sum_Ico_succ_top (by decide : 1 ≤ 7), Finset.sum_Ico_succ_top (by decide : 1 ≤ 6), Finset.sum_Ico_succ_top (by decide : 1 ≤ 5), Finset.sum_Ico_succ_top (by decide : 1 ≤ 4), Finset.sum_Ico_succ_top (by decide : 1 ≤ 3), Finset.sum_Ico_succ_top (by decide : 1 ≤ 2), Finset.sum_Ico_succ_top (by decide : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty, Nat.zero_add]

theorem col_to_partial_1_ok (s : Lanes) (hB : ∀ m < 4, lane s (1 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.koala_bear.w16.col_to_partial_1 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 1 % pKB + columnsN (lane s) 5 % pKB + columnsN (lane s) 9 % pKB + columnsN (lane s) 13 % pKB ∧
      ∀ j < 16, lane s' j = if j % 4 = 1 then columnsN (lane s) j % pKB else lane s j := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w16.col_to_partial_1
  obtain ⟨x0, hx0, vx0⟩ := idxK s 1#usize 1 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 5#usize 5 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 9#usize 9 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 13#usize 13 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  simp only [hx0, hx1, hx2, hx3, solmath_fields.koala_bear.KoalaBear.reduce, koala_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = sum at t3 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 1 % pKB := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv0 : v0.val < pKB := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 5 % pKB := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv1 : v1.val < pKB := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 9 % pKB := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv2 : v2.val < pKB := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 13 % pKB := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv3 : v3.val < pKB := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 1#usize 1 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 5#usize 5 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 9#usize 9 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 13#usize 13 v3 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, bind_ok]
  refine ⟨_, u4, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3)).val = _
    rw [r3, hv0, hv1, hv2, hv3]
  · intro j hj
    rw [wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 1
    · rw [ite_eq_left hmod]
      have hj' : j = 1 ∨ j = 5 ∨ j = 9 ∨ j = 13 := by omega
      rcases hj' with h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem col_to_partial_2_ok (s : Lanes) (hB : ∀ m < 4, lane s (2 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.koala_bear.w16.col_to_partial_2 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 2 % pKB + columnsN (lane s) 6 % pKB + columnsN (lane s) 10 % pKB + columnsN (lane s) 14 % pKB ∧
      ∀ j < 16, lane s' j = if j % 4 = 2 then columnsN (lane s) j % pKB else lane s j := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w16.col_to_partial_2
  obtain ⟨x0, hx0, vx0⟩ := idxK s 2#usize 2 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 6#usize 6 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 10#usize 10 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 14#usize 14 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  simp only [hx0, hx1, hx2, hx3, solmath_fields.koala_bear.KoalaBear.reduce, koala_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = sum at t3 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 2 % pKB := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv0 : v0.val < pKB := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 6 % pKB := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv1 : v1.val < pKB := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 10 % pKB := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv2 : v2.val < pKB := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 14 % pKB := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv3 : v3.val < pKB := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 2#usize 2 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 6#usize 6 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 10#usize 10 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 14#usize 14 v3 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, bind_ok]
  refine ⟨_, u4, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3)).val = _
    rw [r3, hv0, hv1, hv2, hv3]
  · intro j hj
    rw [wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 2
    · rw [ite_eq_left hmod]
      have hj' : j = 2 ∨ j = 6 ∨ j = 10 ∨ j = 14 := by omega
      rcases hj' with h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem col_to_partial_3_ok (s : Lanes) (hB : ∀ m < 4, lane s (3 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.koala_bear.w16.col_to_partial_3 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 3 % pKB + columnsN (lane s) 7 % pKB + columnsN (lane s) 11 % pKB + columnsN (lane s) 15 % pKB ∧
      ∀ j < 16, lane s' j = if j % 4 = 3 then columnsN (lane s) j % pKB else lane s j := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w16.col_to_partial_3
  obtain ⟨x0, hx0, vx0⟩ := idxK s 3#usize 3 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 7#usize 7 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 11#usize 11 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 15#usize 15 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  simp only [hx0, hx1, hx2, hx3, solmath_fields.koala_bear.KoalaBear.reduce, koala_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = sum at t3 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 3 % pKB := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv0 : v0.val < pKB := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 7 % pKB := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv1 : v1.val < pKB := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 11 % pKB := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv2 : v2.val < pKB := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 15 % pKB := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv3 : v3.val < pKB := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 3#usize 3 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 7#usize 7 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 11#usize 11 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 15#usize 15 v3 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, bind_ok]
  refine ⟨_, u4, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3)).val = _
    rw [r3, hv0, hv1, hv2, hv3]
  · intro j hj
    rw [wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 3
    · rw [ite_eq_left hmod]
      have hj' : j = 3 ∨ j = 7 ∨ j = 11 ∨ j = 15 := by omega
      rcases hj' with h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem cols_to_partial_ok (s : Lanes) (hB : ∀ k < 16, lane s k < 7 * pKB) :
    ∃ s0 rest s', poseidon2.koala_bear.w16.cols_to_partial s = .ok ((s0, rest), s') ∧
      s0.val = columnsN (lane s) 0 ∧
      (∀ k, 1 ≤ k → k < 16 → lane s' k = columnsN (lane s) k % pKB) ∧
      rest.val = ∑ k ∈ Finset.Ico 1 16, lane s' k := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w16.cols_to_partial
  obtain ⟨x0, hx0, vx0⟩ := idxK s 0#usize 0 rfl (by decide)
  have B0 : x0.val < 7 * pKB := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 4#usize 4 rfl (by decide)
  have B1 : x1.val < 7 * pKB := by rw [vx1]; exact hB 4 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 8#usize 8 rfl (by decide)
  have B2 : x2.val < 7 * pKB := by rw [vx2]; exact hB 8 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 12#usize 12 rfl (by decide)
  have B3 : x3.val < 7 * pKB := by rw [vx3]; exact hB 12 (by decide)
  simp only [hx0, hx1, hx2, hx3, solmath_fields.koala_bear.KoalaBear.reduce, koala_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = sum0 at t3 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum0).val = x0.val + sum0.val := add64 (by omega)
  set s0 : U64 := core.num.U64.wrapping_add x0 sum0
  have hs0 : s0.val = columnsN (lane s) 0 := by
    simp only [s0, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; omega
  have ha_x1 : (core.num.U64.wrapping_add x1 sum0).val = x1.val + sum0.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum0) pU
  have hv1 : v1.val = columnsN (lane s) 4 % pKB := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv1 : v1.val < pKB := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum0).val = x2.val + sum0.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum0) pU
  have hv2 : v2.val = columnsN (lane s) 8 % pKB := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv2 : v2.val < pKB := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum0).val = x3.val + sum0.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum0) pU
  have hv3 : v3.val = columnsN (lane s) 12 % pKB := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3]; congr 1; omega
  have Bv3 : v3.val < pKB := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 4#usize 4 v1 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 8#usize 8 v2 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 12#usize 12 v3 rfl (by decide)
  set rest0 : U64 := (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3)
  have hrest0 : rest0.val = v1.val + v2.val + v3.val := by
    simp only [rest0]
    have rr2 : (core.num.U64.wrapping_add v1 v2).val = v1.val + v2.val := add64 (by omega)
    have rr3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3).val = v1.val + v2.val + v3.val := by rw [add64 (by rw [rr2]; omega), rr2]
    exact rr3
  have hB_u : ∀ c : ℕ, 1 ≤ c → c < 4 → ∀ m < 4, lane u3 (c + 4 * m) = lane s (c + 4 * m) := by
    intro c hc1 hc4 m hm; rw [wu3, wu2, wu1]; split_ifs <;> first | rfl | omega
  have hcol_eq : ∀ (u : Lanes) (c : ℕ), c < 4 → (∀ j < 16, j % 4 = c → lane u j = lane s j) →
      ∀ j < 16, j % 4 = c → columnsN (lane u) j = columnsN (lane s) j := by
    intro u c hc hu j hj hm; unfold columnsN; rw [hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega)]
  obtain ⟨r1, s4, hc1, vr1, ws4⟩ := col_to_partial_1_ok u3 (fun m hm => by rw [hB_u 1 (by decide) (by decide) m hm]; have := hB (1 + 4 * m) (by omega); omega)
  obtain ⟨r2, s5, hc2, vr2, ws5⟩ := col_to_partial_2_ok s4 (fun m hm => by rw [ws4 _ (by omega), ite_eq_right (by omega), hB_u 2 (by decide) (by decide) m hm]; have := hB (2 + 4 * m) (by omega); omega)
  obtain ⟨r3, s6, hc3, vr3, ws6⟩ := col_to_partial_3_ok s5 (fun m hm => by rw [ws5 _ (by omega), ite_eq_right (by omega), ws4 _ (by omega), ite_eq_right (by omega), hB_u 3 (by decide) (by decide) m hm]; have := hB (3 + 4 * m) (by omega); omega)
  have hce1 : ∀ j < 16, j % 4 = 1 → columnsN (lane u3) j = columnsN (lane s) j := hcol_eq u3 1 (by decide) (fun j hj hm => by rw [wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  have hce2 : ∀ j < 16, j % 4 = 2 → columnsN (lane s4) j = columnsN (lane s) j := hcol_eq s4 2 (by decide) (fun j hj hm => by rw [ws4 j hj, ite_eq_right (by omega), wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  have hce3 : ∀ j < 16, j % 4 = 3 → columnsN (lane s5) j = columnsN (lane s) j := hcol_eq s5 3 (by decide) (fun j hj hm => by rw [ws5 j hj, ite_eq_right (by omega), ws4 j hj, ite_eq_right (by omega), wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  rw [hce1 1 (by decide) (by decide), hce1 5 (by decide) (by decide), hce1 9 (by decide) (by decide), hce1 13 (by decide) (by decide)] at vr1
  rw [hce2 2 (by decide) (by decide), hce2 6 (by decide) (by decide), hce2 10 (by decide) (by decide), hce2 14 (by decide) (by decide)] at vr2
  rw [hce3 3 (by decide) (by decide), hce3 7 (by decide) (by decide), hce3 11 (by decide) (by decide), hce3 15 (by decide) (by decide)] at vr3
  have hlanes : ∀ k, 1 ≤ k → k < 16 → lane s6 k = columnsN (lane s) k % pKB := by
    intro k hk1 hkW; rw [ws6 k hkW]
    by_cases m3 : k % 4 = 3
    · rw [ite_eq_left m3, hce3 k hkW m3]
    · rw [ite_eq_right m3, ws5 k hkW]; by_cases m2 : k % 4 = 2
      · rw [ite_eq_left m2, hce2 k hkW m2]
      · rw [ite_eq_right m2, ws4 k hkW]; by_cases m1 : k % 4 = 1
        · rw [ite_eq_left m1, hce1 k hkW m1]
        · rw [ite_eq_right m1, wu3, wu2, wu1]
          have hk0 : k = 4 ∨ k = 8 ∨ k = 12 := by omega
          rcases hk0 with h | h | h <;> subst h <;> simp [hv1, hv2, hv3]
  simp only [hu1, hu2, hu3, bind_ok]; rw [hc1, bind_ok_pair, hc2, bind_ok_pair, hc3, bind_ok_pair]
  refine ⟨s0, _, s6, rfl, hs0, hlanes, ?_⟩
  have Br1 : r1.val < 4 * pKB := by rw [vr1]; have := Nat.mod_lt (columnsN (lane s) 1) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 5) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 9) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 13) (by decide : 0 < pKB); omega
  have Br2 : r2.val < 4 * pKB := by rw [vr2]; have := Nat.mod_lt (columnsN (lane s) 2) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 6) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 10) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 14) (by decide : 0 < pKB); omega
  have Br3 : r3.val < 4 * pKB := by rw [vr3]; have := Nat.mod_lt (columnsN (lane s) 3) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 7) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 11) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 15) (by decide : 0 < pKB); omega
  have ha1 : (core.num.U64.wrapping_add rest0 r1).val = rest0.val + r1.val := add64 (by omega)
  have ha2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2).val = rest0.val + r1.val + r2.val := by rw [add64 (by rw [ha1]; omega), ha1]
  have ha3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2) r3).val = rest0.val + r1.val + r2.val + r3.val := by rw [add64 (by rw [ha2]; omega), ha2]
  change (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2) r3).val = _
  rw [ha3, hrest0, hv1, hv2, hv3, vr1, vr2, vr3]
  rw [sum_ico_expand (lane s6)]
  simp only [hlanes 1 (by decide) (by decide), hlanes 2 (by decide) (by decide), hlanes 3 (by decide) (by decide), hlanes 4 (by decide) (by decide), hlanes 5 (by decide) (by decide), hlanes 6 (by decide) (by decide), hlanes 7 (by decide) (by decide), hlanes 8 (by decide) (by decide), hlanes 9 (by decide) (by decide), hlanes 10 (by decide) (by decide), hlanes 11 (by decide) (by decide), hlanes 12 (by decide) (by decide), hlanes 13 (by decide) (by decide), hlanes 14 (by decide) (by decide), hlanes 15 (by decide) (by decide)]
  omega

theorem partial_lane_ok (s : Lanes) (i : Usize) (sum rest : U64)
    (hi : i.val < 16) (hs : lane s i.val < pKB) (hsum : sum.val < 16 * pKB) (hrest : rest.val < 16 * pKB) :
    ∃ rest' s', poseidon2.koala_bear.w16.partial_lane s i sum rest = .ok (rest', s') ∧
      rest'.val = rest.val + (sum.val + lane s i.val * dg i.val) % pKB ∧
      ∀ k, lane s' k = if k = i.val then (sum.val + lane s i.val * dg i.val) % pKB else lane s k := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w16.partial_lane
  obtain ⟨x, hx, vx⟩ := idx s i hi
  have hd := index_ok_impl poseidon2.koala_bear.w16.DIAG i hi
  have vd : (poseidon2.koala_bear.w16.DIAG.val[i.val]'(by have := poseidon2.koala_bear.w16.DIAG.property; have h2 : (16#usize).val = 16 := rfl; omega)).val = dg i.val := by
    unfold dg; rw [List.getD_eq_getElem]
  simp only [hx, hd, p64_ok, remP, lift, bind_ok]
  generalize (poseidon2.koala_bear.w16.DIAG.val[i.val]'_) = d at vd ⊢
  have Bx : x.val < 2 ^ 31 := by rw [vx]; exact lt_trans hs (by decide)
  have Bd : d.val < 2 ^ 32 := u32_lt d
  have Bp : x.val * d.val < 2 ^ 63 := lt_of_lt_of_le (Nat.mul_lt_mul'' Bx Bd) (by decide)
  have hmul : (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)).val = lane s i.val * dg i.val := by
    rw [mul64 (by rw [cast64]; omega), cast64, vx, vd]
  rw [vx, vd] at Bp
  set v : U64 := umod (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d))) pU
  have hv : v.val = (sum.val + lane s i.val * dg i.val) % pKB := by
    simp only [v, umodP_val]; rw [add64 (by rw [hmul]; omega), hmul]
  have Bv : v.val < pKB := by rw [hv]; exact Nat.mod_lt _ (by decide)
  obtain ⟨s', hupd, ws'⟩ := upd s i v hi
  simp only [hupd, bind_ok]
  refine ⟨core.num.U64.wrapping_add rest v, s', rfl, ?_, fun k => ?_⟩
  · rw [add64 (by omega), hv]
  · rw [ws', hv]

theorem partial_lane_okK (s : Lanes) (i : Usize) (k : ℕ) (sum rest : U64)
    (hk : i.val = k) (hi : k < 16) (hs : lane s k < pKB) (hsum : sum.val < 16 * pKB) (hrest : rest.val < 16 * pKB) :
    ∃ rest' s', poseidon2.koala_bear.w16.partial_lane s i sum rest = .ok (rest', s') ∧
      rest'.val = rest.val + (sum.val + lane s k * dg k) % pKB ∧
      ∀ j, lane s' j = if j = k then (sum.val + lane s k * dg k) % pKB else lane s j := by
  obtain ⟨r', s', hok, vr', ws'⟩ := partial_lane_ok s i sum rest (by omega) (by rw [hk]; exact hs) hsum hrest
  exact ⟨r', s', hok, by rw [vr', hk], fun j => by rw [ws' j, hk]⟩

theorem partial_step_ok (s : Lanes) (s0 rest : U64) (rc : U32)
    (hs0 : s0.val < 2 ^ 40) (hB : ∀ k, 1 ≤ k → k < 16 → lane s k < pKB)
    (hrest : rest.val = ∑ k ∈ Finset.Ico 1 16, lane s k) :
    let x0 := ((s0.val + rc.val) % pKB) ^ 3 % pKB
    let S := rest.val + x0
    ∃ next_s0 next_rest s', poseidon2.koala_bear.w16.partial_step s s0 rest rc = .ok ((next_s0, next_rest), s') ∧
      next_s0.val = rest.val + pKB - x0 ∧
      (∀ k, 1 ≤ k → k < 16 → lane s' k = (S + lane s k * dg k) % pKB) ∧
      next_rest.val = ∑ k ∈ Finset.Ico 1 16, lane s' k := by
  intro x0 S
  have hp : pKB = 2130706433 := rfl
  have Brc : rc.val < 2 ^ 32 := u32_lt rc
  have hrest_lt : rest.val < 15 * pKB := by
    rw [hrest, sum_ico_expand]
    have := hB 1 (by decide) (by decide); have := hB 2 (by decide) (by decide); have := hB 3 (by decide) (by decide); have := hB 4 (by decide) (by decide); have := hB 5 (by decide) (by decide); have := hB 6 (by decide) (by decide); have := hB 7 (by decide) (by decide); have := hB 8 (by decide) (by decide); have := hB 9 (by decide) (by decide); have := hB 10 (by decide) (by decide); have := hB 11 (by decide) (by decide); have := hB 12 (by decide) (by decide); have := hB 13 (by decide) (by decide); have := hB 14 (by decide) (by decide); have := hB 15 (by decide) (by decide); omega
  unfold poseidon2.koala_bear.w16.partial_step
  simp only [p64_ok, remP, lift, bind_ok]
  obtain ⟨ux0, hx0, vx0⟩ := sbox_umod_ok s0 rc hs0
  rw [hx0, bind_ok]
  change ux0.val = x0 at vx0
  have Bx0 : ux0.val < pKB := by rw [vx0]; exact Nat.mod_lt _ (by decide)
  set sum : U64 := core.num.U64.wrapping_add rest ux0
  have hsum : sum.val = S := by simp only [sum, S]; rw [add64 (by omega), vx0]
  have Bsum : sum.val < 16 * pKB := by rw [hsum]; omega
  have hns0 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest pU) ux0).val = rest.val + pKB - x0 := by
    have ha : (core.num.U64.wrapping_add rest pU).val = rest.val + pKB := by rw [add64 (by rw [p64_val]; omega), p64_val]
    rw [sub64 (by rw [ha]; omega), ha, vx0]
  obtain ⟨r1, s1, hp1, vr1, ws1⟩ := partial_lane_okK s 1#usize 1 sum 0#u64 rfl (by decide) (hB 1 (by decide) (by decide)) Bsum (by change (0 : ℕ) < 16 * pKB; omega)
  obtain ⟨r2, s2, hp2, vr2, ws2⟩ := partial_lane_okK s1 2#usize 2 sum r1 rfl (by decide) (by rw [ws1]; simp; exact hB 2 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); omega)
  have eq2 : lane s1 2 = lane s 2 := by rw [ws1]; simp
  rw [eq2] at vr2 ws2
  obtain ⟨r3, s3, hp3, vr3, ws3⟩ := partial_lane_okK s2 3#usize 3 sum r2 rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 3 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); omega)
  have eq3 : lane s2 3 = lane s 3 := by rw [ws2, ws1]; simp
  rw [eq3] at vr3 ws3
  obtain ⟨r4, s4, hp4, vr4, ws4⟩ := partial_lane_okK s3 4#usize 4 sum r3 rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 4 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); omega)
  have eq4 : lane s3 4 = lane s 4 := by rw [ws3, ws2, ws1]; simp
  rw [eq4] at vr4 ws4
  obtain ⟨r5, s5, hp5, vr5, ws5⟩ := partial_lane_okK s4 5#usize 5 sum r4 rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 5 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); omega)
  have eq5 : lane s4 5 = lane s 5 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq5] at vr5 ws5
  obtain ⟨r6, s6, hp6, vr6, ws6⟩ := partial_lane_okK s5 6#usize 6 sum r5 rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 6 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); omega)
  have eq6 : lane s5 6 = lane s 6 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq6] at vr6 ws6
  obtain ⟨r7, s7, hp7, vr7, ws7⟩ := partial_lane_okK s6 7#usize 7 sum r6 rfl (by decide) (by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 7 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); omega)
  have eq7 : lane s6 7 = lane s 7 := by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq7] at vr7 ws7
  obtain ⟨r8, s8, hp8, vr8, ws8⟩ := partial_lane_okK s7 8#usize 8 sum r7 rfl (by decide) (by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 8 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < pKB); omega)
  have eq8 : lane s7 8 = lane s 8 := by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq8] at vr8 ws8
  obtain ⟨r9, s9, hp9, vr9, ws9⟩ := partial_lane_okK s8 9#usize 9 sum r8 rfl (by decide) (by rw [ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 9 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < pKB); omega)
  have eq9 : lane s8 9 = lane s 9 := by rw [ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq9] at vr9 ws9
  obtain ⟨r10, s10, hp10, vr10, ws10⟩ := partial_lane_okK s9 10#usize 10 sum r9 rfl (by decide) (by rw [ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 10 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); omega)
  have eq10 : lane s9 10 = lane s 10 := by rw [ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq10] at vr10 ws10
  obtain ⟨r11, s11, hp11, vr11, ws11⟩ := partial_lane_okK s10 11#usize 11 sum r10 rfl (by decide) (by rw [ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 11 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); omega)
  have eq11 : lane s10 11 = lane s 11 := by rw [ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq11] at vr11 ws11
  obtain ⟨r12, s12, hp12, vr12, ws12⟩ := partial_lane_okK s11 12#usize 12 sum r11 rfl (by decide) (by rw [ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 12 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr11, vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < pKB); omega)
  have eq12 : lane s11 12 = lane s 12 := by rw [ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq12] at vr12 ws12
  obtain ⟨r13, s13, hp13, vr13, ws13⟩ := partial_lane_okK s12 13#usize 13 sum r12 rfl (by decide) (by rw [ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 13 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr12, vr11, vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < pKB); omega)
  have eq13 : lane s12 13 = lane s 13 := by rw [ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq13] at vr13 ws13
  obtain ⟨r14, s14, hp14, vr14, ws14⟩ := partial_lane_okK s13 14#usize 14 sum r13 rfl (by decide) (by rw [ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 14 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr13, vr12, vr11, vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < pKB); omega)
  have eq14 : lane s13 14 = lane s 14 := by rw [ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq14] at vr14 ws14
  obtain ⟨r15, s15, hp15, vr15, ws15⟩ := partial_lane_okK s14 15#usize 15 sum r14 rfl (by decide) (by rw [ws14, ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 15 (by decide) (by decide)) Bsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr14, vr13, vr12, vr11, vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 14 * dg 14) (by decide : 0 < pKB); omega)
  have eq15 : lane s14 15 = lane s 15 := by rw [ws14, ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq15] at vr15 ws15
  rw [hp1, bind_ok_pair, hp2, bind_ok_pair, hp3, bind_ok_pair, hp4, bind_ok_pair, hp5, bind_ok_pair, hp6, bind_ok_pair, hp7, bind_ok_pair, hp8, bind_ok_pair, hp9, bind_ok_pair, hp10, bind_ok_pair, hp11, bind_ok_pair, hp12, bind_ok_pair, hp13, bind_ok_pair, hp14, bind_ok_pair, hp15, bind_ok_pair]
  refine ⟨_, r15, s15, rfl, hns0, ?_, ?_⟩
  · intro k hk1 hk16
    interval_cases k <;> (rw [ws15, ws14, ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1, hsum]; simp)
  · rw [sum_ico_expand (lane s15), vr15, vr14, vr13, vr12, vr11, vr10, vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1]
    have hvs : ∀ k, 1 ≤ k → k < 16 → lane s15 k = (sum.val + lane s k * dg k) % pKB := by
      intro k hk1 hk16; interval_cases k <;> (rw [ws15, ws14, ws13, ws12, ws11, ws10, ws9, ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp)
    simp only [hvs 1 (by decide) (by decide), hvs 2 (by decide) (by decide), hvs 3 (by decide) (by decide), hvs 4 (by decide) (by decide), hvs 5 (by decide) (by decide), hvs 6 (by decide) (by decide), hvs 7 (by decide) (by decide), hvs 8 (by decide) (by decide), hvs 9 (by decide) (by decide), hvs 10 (by decide) (by decide), hvs 11 (by decide) (by decide), hvs 12 (by decide) (by decide), hvs 13 (by decide) (by decide), hvs 14 (by decide) (by decide), hvs 15 (by decide) (by decide)]
    have h0 : (0#u64).val = 0 := rfl; rw [h0]; omega

theorem last_partial_sbox_ok (s : Lanes) (i : Usize) (sum : U64)
    (hi : i.val < 16) (hs : lane s i.val < pKB) (hsum : sum.val < 16 * pKB) :
    ∃ y, poseidon2.koala_bear.w16.last_partial_sbox s i sum = .ok y ∧
      y.val = ((sum.val + lane s i.val * dg i.val +
        con (poseidon2.koala_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) i.val) % pKB) ^ 3 % pKB := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w16.last_partial_sbox
  obtain ⟨x, hx, vx⟩ := idx s i hi
  have hd := index_ok_impl poseidon2.koala_bear.w16.DIAG i hi
  have vd : (poseidon2.koala_bear.w16.DIAG.val[i.val]'(by have := poseidon2.koala_bear.w16.DIAG.property; have h2 : (16#usize).val = 16 := rfl; omega)).val = dg i.val := by
    unfold dg; rw [List.getD_eq_getElem]
  have hf0 := table_idxK poseidon2.koala_bear.w16.FINAL 0#usize 0 (Array.repeat 16#usize 0#u32) rfl (by decide)
  obtain ⟨cf, hcf, vcf⟩ := rc_idx (poseidon2.koala_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) i hi
  simp only [hx, hd, hf0, hcf, p64_ok, remP, lift, bind_ok]
  generalize (poseidon2.koala_bear.w16.DIAG.val[i.val]'_) = d at vd ⊢
  have Bx : x.val < 2 ^ 31 := by rw [vx]; exact lt_trans hs (by decide)
  have Bd : d.val < 2 ^ 32 := u32_lt d
  have Bp : x.val * d.val < 2 ^ 63 := lt_of_lt_of_le (Nat.mul_lt_mul'' Bx Bd) (by decide)
  have hmul : (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)).val = lane s i.val * dg i.val := by
    rw [mul64 (by rw [cast64]; omega), cast64, vx, vd]
  rw [vx, vd] at Bp
  have hadd1 : (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d))).val =
      sum.val + lane s i.val * dg i.val := by
    rw [add64 (by rw [hmul]; omega), hmul]
  have Bcf : cf.val < 2 ^ 32 := u32_lt cf
  have hadd2 : (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)).val = sum.val + lane s i.val * dg i.val + cf.val := by
    rw [add64 (by rw [hadd1, cast64]; omega), hadd1, cast64]
  have hmod : (umod (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)) pU).val =
      (sum.val + lane s i.val * dg i.val + con (poseidon2.koala_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) i.val) % pKB := by
    rw [umodP_val, hadd2, vcf]
  have Bmod : (umod (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)) pU).val < 2 ^ 31 := by
    rw [hmod]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y, hy, vy⟩ := sbox_ok _ Bmod
  rw [hmod] at vy
  exact ⟨y, hy, vy⟩

theorem last_partial_sbox_okK (s : Lanes) (i : Usize) (k : ℕ) (sum : U64)
    (hk : i.val = k) (hi : k < 16) (hs : lane s k < pKB) (hsum : sum.val < 16 * pKB) :
    ∃ y, poseidon2.koala_bear.w16.last_partial_sbox s i sum = .ok y ∧
      y.val = ((sum.val + lane s k * dg k +
        con (poseidon2.koala_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) k) % pKB) ^ 3 % pKB := by
  obtain ⟨y, hy, vy⟩ := last_partial_sbox_ok s i sum (by omega) (by rw [hk]; exact hs) hsum
  exact ⟨y, hy, by rw [vy, hk]⟩

theorem last_partial_and_final0_blocks_ok (s : Lanes) (s0 rest : U64)
    (hs0 : s0.val < 2 ^ 40) (hB : ∀ k, 1 ≤ k → k < 16 → lane s k < pKB)
    (hrest : rest.val = ∑ k ∈ Finset.Ico 1 16, lane s k) :
    let x0 := ((s0.val + (poseidon2.koala_bear.w16.INTERNAL.val.getD 19 0#u32).val) % pKB) ^ 3 % pKB
    let S := rest.val + x0
    let f := fun k =>
      if k = 0 then ((rest.val + pKB - x0 + con (poseidon2.koala_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) 0) % pKB) ^ 3 % pKB
      else ((S + lane s k * dg k + con (poseidon2.koala_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) k) % pKB) ^ 3 % pKB
    ∃ t, poseidon2.koala_bear.w16.last_partial_and_final0_blocks s s0 rest = .ok t ∧
      ∀ k < 16, lane t k = blockN_impl f k := by
  intro x0 S f
  have hp : pKB = 2130706433 := rfl
  have hrest_lt : rest.val < 15 * pKB := by
    rw [hrest, sum_ico_expand]
    have := hB 1 (by decide) (by decide); have := hB 2 (by decide) (by decide); have := hB 3 (by decide) (by decide); have := hB 4 (by decide) (by decide); have := hB 5 (by decide) (by decide); have := hB 6 (by decide) (by decide); have := hB 7 (by decide) (by decide); have := hB 8 (by decide) (by decide); have := hB 9 (by decide) (by decide); have := hB 10 (by decide) (by decide); have := hB 11 (by decide) (by decide); have := hB 12 (by decide) (by decide); have := hB 13 (by decide) (by decide); have := hB 14 (by decide) (by decide); have := hB 15 (by decide) (by decide); omega
  unfold poseidon2.koala_bear.w16.last_partial_and_final0_blocks poseidon2.koala_bear.w16.block4_0 poseidon2.koala_bear.w16.block4_4 poseidon2.koala_bear.w16.block4_8 poseidon2.koala_bear.w16.block4_12
  have hi_rc := table_idxK poseidon2.koala_bear.w16.INTERNAL 19#usize 19 0#u32 rfl (by decide)
  obtain ⟨ux0, hx0, vx0⟩ := sbox_umod_ok s0 (poseidon2.koala_bear.w16.INTERNAL.val.getD 19 0#u32) hs0
  have hf0 := table_idxK poseidon2.koala_bear.w16.FINAL 0#usize 0 (Array.repeat 16#usize 0#u32) rfl (by decide)
  obtain ⟨cf0, hcf0, vcf0⟩ := rc_idxK (poseidon2.koala_bear.w16.FINAL.val.getD 0 (Array.repeat 16#usize 0#u32)) 0#usize 0 rfl (by decide)
  simp only [hi_rc, hf0, hcf0, p64_ok, remP, lift, bind_ok]
  rw [hx0, bind_ok]
  change ux0.val = x0 at vx0
  have Bx0 : ux0.val < pKB := by rw [vx0]; exact Nat.mod_lt _ (by decide)
  set sum : U64 := core.num.U64.wrapping_add rest ux0
  have hsum : sum.val = S := by simp only [sum, S]; rw [add64 (by omega), vx0]
  have Bsum : sum.val < 16 * pKB := by rw [hsum]; omega
  set v0 : U64 := core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest pU) ux0
  have hv0 : v0.val = rest.val + pKB - x0 := by
    have ha : (core.num.U64.wrapping_add rest pU).val = rest.val + pKB := by rw [add64 (by rw [p64_val]; omega), p64_val]
    simp only [v0]; rw [sub64 (by rw [ha]; omega), ha, vx0]
  have Bv0 : v0.val < 2 ^ 40 := by rw [hv0]; omega
  obtain ⟨y0, hy0, vy0⟩ := sbox_umod_ok v0 cf0 Bv0
  rw [hv0, vcf0] at vy0
  have By0 : y0.val < 2 ^ 40 := by rw [vy0]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y1, hy1, vy1⟩ := last_partial_sbox_okK s 1#usize 1 sum rfl (by decide) (hB 1 (by decide) (by decide)) Bsum
  rw [hsum] at vy1
  have By1 : y1.val < 2 ^ 40 := by rw [vy1]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y2, hy2, vy2⟩ := last_partial_sbox_okK s 2#usize 2 sum rfl (by decide) (hB 2 (by decide) (by decide)) Bsum
  rw [hsum] at vy2
  have By2 : y2.val < 2 ^ 40 := by rw [vy2]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y3, hy3, vy3⟩ := last_partial_sbox_okK s 3#usize 3 sum rfl (by decide) (hB 3 (by decide) (by decide)) Bsum
  rw [hsum] at vy3
  have By3 : y3.val < 2 ^ 40 := by rw [vy3]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 y0 y1 y2 y3 rfl (by decide) By0 By1 By2 By3
  obtain ⟨y4, hy4, vy4⟩ := last_partial_sbox_okK s1 4#usize 4 sum rfl (by decide) (by rw [ws1]; simp; exact hB 4 (by decide) (by decide)) Bsum
  have eq4 : lane s1 4 = lane s 4 := by rw [ws1]; simp
  rw [eq4] at vy4
  rw [hsum] at vy4
  have By4 : y4.val < 2 ^ 40 := by rw [vy4]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y5, hy5, vy5⟩ := last_partial_sbox_okK s1 5#usize 5 sum rfl (by decide) (by rw [ws1]; simp; exact hB 5 (by decide) (by decide)) Bsum
  have eq5 : lane s1 5 = lane s 5 := by rw [ws1]; simp
  rw [eq5] at vy5
  rw [hsum] at vy5
  have By5 : y5.val < 2 ^ 40 := by rw [vy5]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y6, hy6, vy6⟩ := last_partial_sbox_okK s1 6#usize 6 sum rfl (by decide) (by rw [ws1]; simp; exact hB 6 (by decide) (by decide)) Bsum
  have eq6 : lane s1 6 = lane s 6 := by rw [ws1]; simp
  rw [eq6] at vy6
  rw [hsum] at vy6
  have By6 : y6.val < 2 ^ 40 := by rw [vy6]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y7, hy7, vy7⟩ := last_partial_sbox_okK s1 7#usize 7 sum rfl (by decide) (by rw [ws1]; simp; exact hB 7 (by decide) (by decide)) Bsum
  have eq7 : lane s1 7 = lane s 7 := by rw [ws1]; simp
  rw [eq7] at vy7
  rw [hsum] at vy7
  have By7 : y7.val < 2 ^ 40 := by rw [vy7]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 y4 y5 y6 y7 rfl (by decide) By4 By5 By6 By7
  obtain ⟨y8, hy8, vy8⟩ := last_partial_sbox_okK s2 8#usize 8 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 8 (by decide) (by decide)) Bsum
  have eq8 : lane s2 8 = lane s 8 := by rw [ws2, ws1]; simp
  rw [eq8] at vy8
  rw [hsum] at vy8
  have By8 : y8.val < 2 ^ 40 := by rw [vy8]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y9, hy9, vy9⟩ := last_partial_sbox_okK s2 9#usize 9 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 9 (by decide) (by decide)) Bsum
  have eq9 : lane s2 9 = lane s 9 := by rw [ws2, ws1]; simp
  rw [eq9] at vy9
  rw [hsum] at vy9
  have By9 : y9.val < 2 ^ 40 := by rw [vy9]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y10, hy10, vy10⟩ := last_partial_sbox_okK s2 10#usize 10 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 10 (by decide) (by decide)) Bsum
  have eq10 : lane s2 10 = lane s 10 := by rw [ws2, ws1]; simp
  rw [eq10] at vy10
  rw [hsum] at vy10
  have By10 : y10.val < 2 ^ 40 := by rw [vy10]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y11, hy11, vy11⟩ := last_partial_sbox_okK s2 11#usize 11 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 11 (by decide) (by decide)) Bsum
  have eq11 : lane s2 11 = lane s 11 := by rw [ws2, ws1]; simp
  rw [eq11] at vy11
  rw [hsum] at vy11
  have By11 : y11.val < 2 ^ 40 := by rw [vy11]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 y8 y9 y10 y11 rfl (by decide) By8 By9 By10 By11
  obtain ⟨y12, hy12, vy12⟩ := last_partial_sbox_okK s3 12#usize 12 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 12 (by decide) (by decide)) Bsum
  have eq12 : lane s3 12 = lane s 12 := by rw [ws3, ws2, ws1]; simp
  rw [eq12] at vy12
  rw [hsum] at vy12
  have By12 : y12.val < 2 ^ 40 := by rw [vy12]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y13, hy13, vy13⟩ := last_partial_sbox_okK s3 13#usize 13 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 13 (by decide) (by decide)) Bsum
  have eq13 : lane s3 13 = lane s 13 := by rw [ws3, ws2, ws1]; simp
  rw [eq13] at vy13
  rw [hsum] at vy13
  have By13 : y13.val < 2 ^ 40 := by rw [vy13]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y14, hy14, vy14⟩ := last_partial_sbox_okK s3 14#usize 14 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 14 (by decide) (by decide)) Bsum
  have eq14 : lane s3 14 = lane s 14 := by rw [ws3, ws2, ws1]; simp
  rw [eq14] at vy14
  rw [hsum] at vy14
  have By14 : y14.val < 2 ^ 40 := by rw [vy14]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y15, hy15, vy15⟩ := last_partial_sbox_okK s3 15#usize 15 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 15 (by decide) (by decide)) Bsum
  have eq15 : lane s3 15 = lane s 15 := by rw [ws3, ws2, ws1]; simp
  rw [eq15] at vy15
  rw [hsum] at vy15
  have By15 : y15.val < 2 ^ 40 := by rw [vy15]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 y12 y13 y14 y15 rfl (by decide) By12 By13 By14 By15
  simp only [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11, hy12, hy13, hy14, hy15, hs1, hs2, hs3, hs4, solmath_fields.koala_bear.KoalaBear.get, bind_ok]
  refine ⟨s4, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [vy0, vy1, vy2, vy3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN_impl f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [vy4, vy5, vy6, vy7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN_impl f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [vy8, vy9, vy10, vy11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN_impl f; simp only [hdiv]; interval_cases k <;> simp
  rw [ws4]; simp only [vy12, vy13, vy14, vy15]
  have hdiv : 4 * (k / 4) = 12 := by omega
  unfold blockN_impl f; simp only [hdiv]; interval_cases k <;> simp

theorem cols_to_state_ok (s : Lanes) (st : State) (hB : ∀ k < 16, lane s k < 2 ^ 40) :
    ∃ out : State, poseidon2.koala_bear.w16.cols_to_state s st = .ok out ∧
      ∀ k < 16, con out k = columnsN (lane s) k % pKB := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w16.cols_to_state poseidon2.koala_bear.w16.cols_to_state_loop
  refine loop_spec_impl (fun (x : State × Usize) => poseidon2.koala_bear.w16.cols_to_state_loop.body s x.1 x.2)
    (fun n x => x.2.val + n = 4 ∧ ∀ k < 16, k % 4 < x.2.val → con x.1 k = columnsN (lane s) k % pKB)
    (fun out => ∀ k < 16, con out k = columnsN (lane s) k % pKB) ?_ ?_ 4 (st, 0#usize) ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro n ⟨u, c⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hc : c < 4#usize := by change c.val < 4; omega
    unfold poseidon2.koala_bear.w16.cols_to_state_loop.body
    simp only [hc, ↓reduceIte, p64_ok, remP, lift, bind_ok]
    have e1 : (core.num.Usize.wrapping_add c 1#usize).val = c.val + 1 := addU (by change c.val + 1 < _; omega)
    have e4 : (core.num.Usize.wrapping_add c 4#usize).val = c.val + 4 := addU (by change c.val + 4 < _; omega)
    have e8 : (core.num.Usize.wrapping_add c 8#usize).val = c.val + 8 := addU (by change c.val + 8 < _; omega)
    have e12 : (core.num.Usize.wrapping_add c 12#usize).val = c.val + 12 := addU (by change c.val + 12 < _; omega)
    obtain ⟨x0, hx0, vx0⟩ := idx s c (by omega)
    obtain ⟨x1, hx1, vx1⟩ := idx s (core.num.Usize.wrapping_add c 4#usize) (by rw [e4]; omega)
    rw [e4] at vx1
    obtain ⟨x2, hx2, vx2⟩ := idx s (core.num.Usize.wrapping_add c 8#usize) (by rw [e8]; omega)
    rw [e8] at vx2
    obtain ⟨x3, hx3, vx3⟩ := idx s (core.num.Usize.wrapping_add c 12#usize) (by rw [e12]; omega)
    rw [e12] at vx3
    simp only [hx0, hx1, hx2, hx3, solmath_fields.koala_bear.KoalaBear.reduce, koala_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
    have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB _ (by omega)
    have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB _ (by omega)
    have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB _ (by omega)
    have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB _ (by omega)
    have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
    generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
    have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
    have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q2 x3 = sum at t3 ⊢
    set w0 : solmath_fields.koala_bear.KoalaBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x0 sum) pU)
    have hw0 : w0.val = (x0.val + sum.val) % pKB := by
      have hm : (umod (core.num.U64.wrapping_add x0 sum) pU).val = (x0.val + sum.val) % pKB := by rw [umodP_val, add64 (by omega)]
      simp only [w0]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w1 : solmath_fields.koala_bear.KoalaBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x1 sum) pU)
    have hw1 : w1.val = (x1.val + sum.val) % pKB := by
      have hm : (umod (core.num.U64.wrapping_add x1 sum) pU).val = (x1.val + sum.val) % pKB := by rw [umodP_val, add64 (by omega)]
      simp only [w1]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w2 : solmath_fields.koala_bear.KoalaBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x2 sum) pU)
    have hw2 : w2.val = (x2.val + sum.val) % pKB := by
      have hm : (umod (core.num.U64.wrapping_add x2 sum) pU).val = (x2.val + sum.val) % pKB := by rw [umodP_val, add64 (by omega)]
      simp only [w2]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w3 : solmath_fields.koala_bear.KoalaBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x3 sum) pU)
    have hw3 : w3.val = (x3.val + sum.val) % pKB := by
      have hm : (umod (core.num.U64.wrapping_add x3 sum) pU).val = (x3.val + sum.val) % pKB := by rw [umodP_val, add64 (by omega)]
      simp only [w3]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    obtain ⟨u0, g0, wu0⟩ := state_upd u c w0 (by omega)
    obtain ⟨u1, g1, wu1⟩ := state_upd u0 (core.num.Usize.wrapping_add c 4#usize) w1 (by rw [e4]; omega)
    rw [e4] at wu1
    obtain ⟨u2, g2, wu2⟩ := state_upd u1 (core.num.Usize.wrapping_add c 8#usize) w2 (by rw [e8]; omega)
    rw [e8] at wu2
    obtain ⟨u3, g3, wu3⟩ := state_upd u2 (core.num.Usize.wrapping_add c 12#usize) w3 (by rw [e12]; omega)
    rw [e12] at wu3
    simp only [g0, g1, g2, g3, bind_ok]
    refine ⟨_, rfl, by dsimp only; rw [e1]; omega, fun j hj hjc => ?_⟩
    dsimp only at hjc ⊢; rw [e1] at hjc
    rw [wu3, wu2, wu1, wu0]
    by_cases hlt : j % 4 < c.val
    · split_ifs <;> first | exact hd j hj hlt | omega
    · have hm : j % 4 = c.val := by omega
      have hj' : j = c.val ∨ j = c.val + 4 ∨ j = c.val + 8 ∨ j = c.val + 12 := by omega
      unfold columnsN; rw [hm]
      rcases hj' with h | h | h | h <;> subst h <;> simp only [hw0, hw1, hw2, hw3, ← vx0, ← vx1, ← vx2, ← vx3] <;> split_ifs <;> first | (congr 1; omega) | omega
  · rintro ⟨u, c⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hc : ¬ c < 4#usize := by change ¬ c.val < 4; omega
    unfold poseidon2.koala_bear.w16.cols_to_state_loop.body
    simp only [hc, ↓reduceIte]
    exact ⟨u, rfl, fun j hj => hd j hj (by omega)⟩

/-! ## Specification

Poseidon2 (Grassi, Khovratovich and Schofnegger) at width 16 over `FKB = ZMod pKB`, written without reference
to the Rust. A state is a function on lane numbers; only lanes `0..15` matter. -/

/-- The external matrix: the four-lane block, then every lane plus its column sum. -/
def externalLayer (z : ℕ → FKB) : ℕ → FKB := columnsN (blockN_impl z)

/-- The internal matrix `J + diag(V)`, where `J` is all ones and `V` is the crate's `DIAG` table. -/
def internalLayer (z : ℕ → FKB) (k : ℕ) : FKB :=
  ∑ j ∈ Finset.range 16, z j + (dg k : FKB) * z k

def fullRound (rc : ℕ → FKB) (z : ℕ → FKB) : ℕ → FKB := externalLayer fun k => (z k + rc k) ^ 3

def partialRound (rc : FKB) (z : ℕ → FKB) : ℕ → FKB := internalLayer fun k => if k = 0 then (z 0 + rc) ^ 3 else z k

/-- `step (n - 1) (.. (step 1 (step 0 z)))`. -/
def rounds (step : ℕ → (ℕ → FKB) → ℕ → FKB) : ℕ → (ℕ → FKB) → ℕ → FKB
  | 0, z => z
  | n + 1, z => step n (rounds step n z)

/-- Round constants, read from the crate's tables. -/
def initialC (r k : ℕ) : FKB := con (poseidon2.koala_bear.w16.INITIAL.val.getD r (Array.repeat 16#usize 0#u32)) k
def finalC (r k : ℕ) : FKB := con (poseidon2.koala_bear.w16.FINAL.val.getD r (Array.repeat 16#usize 0#u32)) k
def internalC (r : ℕ) : FKB := (poseidon2.koala_bear.w16.INTERNAL.val.getD r 0#u32).val

/-- An external layer, 4 full rounds, 20 partial rounds, 4 full rounds. -/
def permutation (z : ℕ → FKB) : ℕ → FKB :=
  rounds (fun r => fullRound (finalC r)) 4
    (rounds (fun r => partialRound (internalC r)) 20
      (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z)))

/-! ## The kernels compute the specification -/

/-- The lanes of `s` represent the field state `z`. -/
def Rep (s : Lanes) (z : ℕ → FKB) : Prop := ∀ k < 16, (lane s k : FKB) = z k

/-- Invariant during the partial rounds: lane 0 lives unreduced in `s0`, lanes `1..15` live
reduced in `s`, and `rest` holds their integer sum. -/
def PRep (s : Lanes) (s0 rest : U64) (z : ℕ → FKB) : Prop :=
  s0.val < 2 ^ 40 ∧ (s0.val : FKB) = z 0 ∧
  (∀ k, 1 ≤ k → k < 16 → lane s k < pKB ∧ (lane s k : FKB) = z k) ∧
  rest.val = ∑ k ∈ Finset.Ico 1 16, lane s k

theorem cast_mod (n : ℕ) : ((n % pKB : ℕ) : FKB) = n := ZMod.natCast_mod n pKB

theorem columnsN_cast {f : ℕ → ℕ} {g : ℕ → FKB} (h : ∀ k < 16, (f k : FKB) = g k) :
    ∀ k < 16, ((columnsN f k : ℕ) : FKB) = columnsN g k := by
  intro k hk
  unfold columnsN
  push_cast
  rw [h k hk, h (k % 4) (by omega), h (k % 4 + 4) (by omega), h (k % 4 + 8) (by omega), h (k % 4 + 12) (by omega)]

theorem blockN_impl_cast {f : ℕ → ℕ} {g : ℕ → FKB} (h : ∀ k < 16, (f k : FKB) = g k) :
    ∀ k < 16, ((blockN_impl f k : ℕ) : FKB) = blockN_impl g k := by
  intro k hk
  have h0 := h (4 * (k / 4)) (by omega)
  have h1 := h (4 * (k / 4) + 1) (by omega)
  have h2 := h (4 * (k / 4) + 2) (by omega)
  have h3 := h (4 * (k / 4) + 3) (by omega)
  unfold blockN_impl; try dsimp only
  rw [← h0, ← h1, ← h2, ← h3]; split_ifs <;> push_cast <;> rfl

theorem blockN_impl_bound {f : ℕ → ℕ} (hB : ∀ k < 16, f k < pKB) :
    ∀ k < 16, blockN_impl f k < 7 * pKB := by
  intro k hk
  have h0 := hB (4 * (k / 4)) (by omega)
  have h1 := hB (4 * (k / 4) + 1) (by omega)
  have h2 := hB (4 * (k / 4) + 2) (by omega)
  have h3 := hB (4 * (k / 4) + 3) (by omega)
  unfold blockN_impl; try dsimp only; split_ifs <;> omega

theorem columnsN_bound {f : ℕ → ℕ} (hB : ∀ k < 16, f k < 7 * pKB) :
    ∀ k < 16, columnsN f k < 2 ^ 40 := by
  have hp : pKB = 2130706433 := rfl
  intro k hk
  unfold columnsN
  have h0 := hB k hk
  have hm0 := hB (k % 4) (by omega)
  have hm1 := hB (k % 4 + 4) (by omega)
  have hm2 := hB (k % 4 + 8) (by omega)
  have hm3 := hB (k % 4 + 12) (by omega)
  omega

theorem full_step_rep {s : Lanes} {prev : ℕ → FKB} (rc : Array U32 16#usize)
    (hB : ∀ k < 16, lane s k < 7 * pKB) (h : Rep s (blockN_impl prev)) :
    ∃ s1 s2, poseidon2.koala_bear.w16.mix_all_cols s = .ok s1 ∧ poseidon2.koala_bear.w16.full_sbox_blocks s1 rc = .ok s2 ∧
      Rep s2 (blockN_impl (fun k => (externalLayer prev k + (con rc k : FKB)) ^ 3)) ∧
      ∀ k < 16, lane s2 k < 7 * pKB := by
  have hp : pKB = 2130706433 := rfl
  obtain ⟨s1, h1, v1⟩ := mix_all_cols_ok s (fun k hk => by have := hB k hk; omega)
  have Bs1 : ∀ k < 16, lane s1 k < 2 ^ 40 := fun k hk => by rw [v1 k hk]; exact columnsN_bound hB k hk
  have Rs1 : Rep s1 (externalLayer prev) := fun k hk => by
    rw [v1 k hk]; exact columnsN_cast h k hk
  obtain ⟨s2, h2, v2⟩ := full_sbox_blocks_ok s1 rc Bs1
  refine ⟨s1, s2, h1, h2, ?_, ?_⟩
  · intro k hk
    rw [v2 k hk]
    refine blockN_impl_cast (fun j hj => ?_) k hk
    rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Rs1 j hj]
  · intro k hk
    rw [v2 k hk]
    exact blockN_impl_bound (fun j _ => Nat.mod_lt _ (by decide)) k hk

theorem cols_to_partial_rep {s : Lanes} {prev : ℕ → FKB}
    (hB : ∀ k < 16, lane s k < 7 * pKB) (h : Rep s (blockN_impl prev)) :
    ∃ s0 rest s', poseidon2.koala_bear.w16.cols_to_partial s = .ok ((s0, rest), s') ∧
      PRep s' s0 rest (externalLayer prev) := by
  obtain ⟨s0, rest, s', hok, hs0, hlanes, hrest⟩ := cols_to_partial_ok s hB
  refine ⟨s0, rest, s', hok, ?_, ?_, ?_, hrest⟩
  · rw [hs0]; exact columnsN_bound hB 0 (by decide)
  · rw [hs0]; exact columnsN_cast h 0 (by decide)
  · intro k hk1 hkW
    rw [hlanes k hk1 hkW]
    exact ⟨Nat.mod_lt _ (by decide), by rw [cast_mod]; exact columnsN_cast h k hkW⟩


theorem full_step_rounds {s : Lanes} {stepC : ℕ → ℕ → FKB} {z0 : ℕ → FKB}
    (r : ℕ) (rc : Array U32 16#usize) (hrc : ∀ k, (con rc k : FKB) = stepC (r + 1) k)
    (hB : ∀ k < 16, lane s k < 7 * pKB)
    (h : Rep s (blockN_impl (fun k => (rounds (fun i => fullRound (stepC i)) r z0 k + stepC r k) ^ 3))) :
    ∃ s1 s2, poseidon2.koala_bear.w16.mix_all_cols s = .ok s1 ∧ poseidon2.koala_bear.w16.full_sbox_blocks s1 rc = .ok s2 ∧
      Rep s2 (blockN_impl (fun k => (rounds (fun i => fullRound (stepC i)) (r + 1) z0 k + stepC (r + 1) k) ^ 3)) ∧
      ∀ k < 16, lane s2 k < 7 * pKB := by
  obtain ⟨s1, s2, h1, h2, R, B⟩ := full_step_rep rc hB h
  refine ⟨s1, s2, h1, h2, ?_, B⟩
  have heq : (fun k => (externalLayer (fun j => (rounds (fun i => fullRound (stepC i)) r z0 j + stepC r j) ^ 3) k + (con rc k : FKB)) ^ 3) =
      (fun k => (rounds (fun i => fullRound (stepC i)) (r + 1) z0 k + stepC (r + 1) k) ^ 3) := by
    funext k; rw [hrc k]; rfl
  rw [heq] at R; exact R

theorem cols_to_partial_rounds {s : Lanes} {stepC : ℕ → ℕ → FKB} {z0 : ℕ → FKB}
    (r : ℕ) (hB : ∀ k < 16, lane s k < 7 * pKB)
    (h : Rep s (blockN_impl (fun k => (rounds (fun i => fullRound (stepC i)) r z0 k + stepC r k) ^ 3))) :
    ∃ s0 rest s', poseidon2.koala_bear.w16.cols_to_partial s = .ok ((s0, rest), s') ∧
      PRep s' s0 rest (rounds (fun i => fullRound (stepC i)) (r + 1) z0) :=
  cols_to_partial_rep hB h

theorem partial_step_rep {s : Lanes} {s0 rest : U64} {z : ℕ → FKB}
    (hP : PRep s s0 rest z) (rc : U32) :
    ∃ next_s0 next_rest s', poseidon2.koala_bear.w16.partial_step s s0 rest rc = .ok ((next_s0, next_rest), s') ∧
      PRep s' next_s0 next_rest (partialRound (rc.val : FKB) z) := by
  have hp : pKB = 2130706433 := rfl
  rcases hP with ⟨hs0B, hs0F, hlanes, hrest⟩
  obtain ⟨ns0, nrest, s', hok, hns0, hsl, hnrest⟩ :=
    partial_step_ok s s0 rest rc hs0B (fun k h1 hW => (hlanes k h1 hW).1) hrest
  set x0 : ℕ := ((s0.val + rc.val) % pKB) ^ 3 % pKB
  have Bx0 : x0 < pKB := Nat.mod_lt _ (by decide)
  have hrestB : rest.val < 15 * pKB := by
    rw [hrest]
    calc ∑ k ∈ Finset.Ico 1 16, lane s k < ∑ _k ∈ Finset.Ico 1 16, pKB := by
          apply Finset.sum_lt_sum_of_nonempty (⟨1, by decide⟩ : (Finset.Ico 1 16).Nonempty)
          intro k hk; simp only [Finset.mem_Ico] at hk; exact (hlanes k hk.1 hk.2).1
      _ = 15 * pKB := by simp
  have Fx0 : (x0 : FKB) = (z 0 + (rc.val : FKB)) ^ 3 := by
    simp only [x0]; rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, hs0F]
  have Frest : (rest.val : FKB) = ∑ k ∈ Finset.Ico 1 16, z k := by
    rw [hrest, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    exact (hlanes k hk.1 hk.2).2
  have Fsum : ((rest.val + x0 : ℕ) : FKB) =
      ∑ k ∈ Finset.range 16, (if k = 0 then (z 0 + (rc.val : FKB)) ^ 3 else z k) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by decide : 0 < 16)]
    simp only [ite_true]
    have hrest_eq : ∑ k ∈ Finset.Ico 1 16, (if k = 0 then (z 0 + (rc.val : FKB)) ^ 3 else z k) =
        ∑ k ∈ Finset.Ico 1 16, z k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk; rw [ite_eq_right (by omega)]
    rw [hrest_eq, Nat.cast_add, Frest, Fx0]; ring
  have Fdg0 : (dg 0 : FKB) = -2 := by
    rw [dg0, Nat.cast_sub (by decide : 2 ≤ pKB), ZMod.natCast_self]; ring
  refine ⟨ns0, nrest, s', hok, ?_, ?_, ?_, hnrest⟩
  · rw [hns0]; omega
  · rw [hns0, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    unfold partialRound internalLayer
    beta_reduce
    rw [← Fsum, ite_eq_left rfl, Fdg0, ← Fx0, Nat.cast_add]; ring
  · intro k hk1 hkW
    rw [hsl k hk1 hkW]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    unfold partialRound internalLayer
    beta_reduce
    rw [cast_mod, Nat.cast_add, Nat.cast_mul, Fsum, ite_eq_right (by omega), (hlanes k hk1 hkW).2]; ring

theorem last_partial_and_final0_blocks_rep {s : Lanes} {s0 rest : U64} {z : ℕ → FKB}
    (hP : PRep s s0 rest z) :
    ∃ t, poseidon2.koala_bear.w16.last_partial_and_final0_blocks s s0 rest = .ok t ∧
      Rep t (blockN_impl (fun k => (partialRound (internalC 19) z k + finalC 0 k) ^ 3)) ∧
      ∀ k < 16, lane t k < 7 * pKB := by
  have hp : pKB = 2130706433 := rfl
  rcases hP with ⟨hs0B, hs0F, hlanes, hrest⟩
  obtain ⟨t, hok, vt⟩ :=
    last_partial_and_final0_blocks_ok s s0 rest hs0B (fun k h1 hW => (hlanes k h1 hW).1) hrest
  set x0 : ℕ := ((s0.val + (poseidon2.koala_bear.w16.INTERNAL.val.getD 19 0#u32).val) % pKB) ^ 3 % pKB
  have Bx0 : x0 < pKB := Nat.mod_lt _ (by decide)
  have Fx0 : (x0 : FKB) = (z 0 + internalC 19) ^ 3 := by
    simp only [x0, internalC]; rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, hs0F]
  have Frest : (rest.val : FKB) = ∑ k ∈ Finset.Ico 1 16, z k := by
    rw [hrest, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    exact (hlanes k hk.1 hk.2).2
  have Fsum : ((rest.val + x0 : ℕ) : FKB) =
      ∑ k ∈ Finset.range 16, (if k = 0 then (z 0 + internalC 19) ^ 3 else z k) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by decide : 0 < 16)]
    simp only [ite_true]
    have hrest_eq : ∑ k ∈ Finset.Ico 1 16, (if k = 0 then (z 0 + internalC 19) ^ 3 else z k) =
        ∑ k ∈ Finset.Ico 1 16, z k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk; rw [ite_eq_right (by omega)]
    rw [hrest_eq, Nat.cast_add, Frest, Fx0]; ring
  have Fdg0 : (dg 0 : FKB) = -2 := by
    rw [dg0, Nat.cast_sub (by decide : 2 ≤ pKB), ZMod.natCast_self]; ring
  refine ⟨t, hok, ?_, ?_⟩
  · intro k hk
    rw [vt k hk]
    refine blockN_impl_cast (fun j hj => ?_) k hk
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true]
      rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add,
        ZMod.natCast_self, add_zero]
      unfold partialRound internalLayer finalC
      beta_reduce
      rw [← Fsum, ite_eq_left rfl, Fdg0, ← Fx0, Nat.cast_add]; ring
    · simp only [ite_eq_right hj0]
      rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      unfold partialRound internalLayer finalC
      beta_reduce
      rw [Fsum, ite_eq_right hj0, (hlanes j (by omega) hj).2]; ring
  · intro k hk
    rw [vt k hk]
    refine blockN_impl_bound (fun j _ => ?_) k hk
    split_ifs <;> exact Nat.mod_lt _ (by decide)

theorem permute_lanes_rep {s : Lanes} {z : ℕ → FKB}
    (hB : ∀ k < 16, lane s k < 7 * pKB) (h : Rep s (blockN_impl z)) :
    let z_f2 := rounds (fun r => fullRound (finalC r)) 3
      (rounds (fun r => partialRound (internalC r)) 20
        (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z)))
    ∃ t, poseidon2.koala_bear.w16.permute_lanes s = .ok t ∧
      Rep t (blockN_impl (fun k => (z_f2 k + finalC 3 k) ^ 3)) ∧
      ∀ k < 16, lane t k < 7 * pKB := by
  dsimp only
  have hi0 := table_idxK poseidon2.koala_bear.w16.INITIAL 0#usize 0 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hi1 := table_idxK poseidon2.koala_bear.w16.INITIAL 1#usize 1 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hi2 := table_idxK poseidon2.koala_bear.w16.INITIAL 2#usize 2 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hi3 := table_idxK poseidon2.koala_bear.w16.INITIAL 3#usize 3 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hf1 := table_idxK poseidon2.koala_bear.w16.FINAL 1#usize 1 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hf2 := table_idxK poseidon2.koala_bear.w16.FINAL 2#usize 2 (Array.repeat 16#usize 0#u32) rfl (by decide)
  have hf3 := table_idxK poseidon2.koala_bear.w16.FINAL 3#usize 3 (Array.repeat 16#usize 0#u32) rfl (by decide)
  obtain ⟨s1, s2, hm1, hf_i0, R2, B2⟩ := full_step_rep (poseidon2.koala_bear.w16.INITIAL.val.getD 0 (Array.repeat 16#usize 0#u32)) hB h
  have R2' : Rep s2 (blockN_impl (fun k => (rounds (fun i => fullRound (initialC i)) 0 (externalLayer z) k + initialC 0 k) ^ 3)) := R2
  obtain ⟨s3, s4, hm2, hf_i1, R4, B4⟩ := full_step_rounds (stepC := initialC) 0 (poseidon2.koala_bear.w16.INITIAL.val.getD 1 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B2 R2'
  obtain ⟨s5, s6, hm3, hf_i2, R6, B6⟩ := full_step_rounds (stepC := initialC) 1 (poseidon2.koala_bear.w16.INITIAL.val.getD 2 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B4 R4
  obtain ⟨s7, s8, hm4, hf_i3, R8, B8⟩ := full_step_rounds (stepC := initialC) 2 (poseidon2.koala_bear.w16.INITIAL.val.getD 3 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B6 R6
  obtain ⟨s0, rest, s9, hcp, hp9⟩ := cols_to_partial_rounds (stepC := initialC) 3 B8 R8
  generalize rounds (fun r => fullRound (initialC r)) 4 (externalLayer z) = z5 at hp9 ⊢
  obtain ⟨⟨s10, s01, rest1⟩, hloop, hp10⟩ : ∃ res,
      poseidon2.koala_bear.w16.permute_lanes_loop s9 s0 rest 0#usize = .ok res ∧
        PRep res.1 res.2.1 res.2.2 (rounds (fun r => partialRound (internalC r)) 19 z5) := by
    unfold poseidon2.koala_bear.w16.permute_lanes_loop
    refine loop_spec_impl (fun x => poseidon2.koala_bear.w16.permute_lanes_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun n x => x.2.2.2.val + n = 19 ∧ PRep x.1 x.2.1 x.2.2.1 (rounds (fun r => partialRound (internalC r)) x.2.2.2.val z5))
      (fun res => PRep res.1 res.2.1 res.2.2 (rounds (fun r => partialRound (internalC r)) 19 z5))
      ?_ ?_ 19 (s9, s0, rest, 0#usize) ⟨rfl, hp9⟩
    · rintro n ⟨u, u0, ur, r⟩ ⟨hn, hP⟩
      dsimp only at hn hP ⊢
      have hr : r < 19#usize := by change r.val < 19; omega
      have hi : Array.index_usize poseidon2.koala_bear.w16.INTERNAL r = .ok (poseidon2.koala_bear.w16.INTERNAL.val.getD r.val 0#u32) :=
        table_idxK poseidon2.koala_bear.w16.INTERNAL r r.val 0#u32 rfl (by change r.val < 20; omega)
      obtain ⟨u0', ur', u', hstep, hP'⟩ := partial_step_rep hP (poseidon2.koala_bear.w16.INTERNAL.val.getD r.val 0#u32)
      have er : (core.num.Usize.wrapping_add r 1#usize).val = r.val + 1 := addU (by change r.val + 1 < _; omega)
      unfold poseidon2.koala_bear.w16.permute_lanes_loop.body
      simp only [hr, ↓reduceIte, hi, hstep, lift, bind_ok]
      refine ⟨(u', u0', ur', core.num.Usize.wrapping_add r 1#usize), rfl, by dsimp only; omega, ?_⟩
      dsimp only; rw [er]; exact hP'
    · rintro ⟨u, u0, ur, r⟩ ⟨hn, hP⟩
      dsimp only at hn hP ⊢
      have hr : ¬ r < 19#usize := by change ¬ r.val < 19; omega
      unfold poseidon2.koala_bear.w16.permute_lanes_loop.body
      simp only [hr, ↓reduceIte]
      have heq : r.val = 19 := by omega
      exact ⟨(u, u0, ur), rfl, by rw [← heq]; exact hP⟩
  try dsimp only at hp10
  obtain ⟨s11, hlp, R11, B11⟩ := last_partial_and_final0_blocks_rep hp10
  have R11' : Rep s11 (blockN_impl (fun k => (rounds (fun i => fullRound (finalC i)) 0 (rounds (fun r => partialRound (internalC r)) 20 z5) k + finalC 0 k) ^ 3)) := R11
  generalize rounds (fun r => partialRound (internalC r)) 20 z5 = zp at R11' ⊢
  obtain ⟨s12, s13, hm5, hf_f1, R13, B13⟩ := full_step_rounds (stepC := finalC) 0 (poseidon2.koala_bear.w16.FINAL.val.getD 1 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B11 R11'
  obtain ⟨s14, s15, hm6, hf_f2, R15, B15⟩ := full_step_rounds (stepC := finalC) 1 (poseidon2.koala_bear.w16.FINAL.val.getD 2 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B13 R13
  obtain ⟨s16, s17, hm7, hf_f3, R17, B17⟩ := full_step_rounds (stepC := finalC) 2 (poseidon2.koala_bear.w16.FINAL.val.getD 3 (Array.repeat 16#usize 0#u32)) (fun _ => rfl) B15 R15
  refine ⟨s17, ?_, R17, B17⟩
  unfold poseidon2.koala_bear.w16.permute_lanes
  rw [hm1, bind_ok, hi0, bind_ok, hf_i0, bind_ok,
      hm2, bind_ok, hi1, bind_ok, hf_i1, bind_ok,
      hm3, bind_ok, hi2, bind_ok, hf_i2, bind_ok,
      hm4, bind_ok, hi3, bind_ok, hf_i3, bind_ok,
      hcp, bind_ok_pair2]
  rw [hloop, bind_ok_triple]
  rw [hlp, bind_ok, hm5, bind_ok, hf1, bind_ok, hf_f1, bind_ok,
      hm6, bind_ok, hf2, bind_ok, hf_f2, bind_ok,
      hm7, bind_ok, hf3, bind_ok, hf_f3]

/-! ## The public function -/

/-- **`koala_bear::poseidon2::w16::permute` is Poseidon2.** On every state whose elements are below `pKB` (which the `KoalaBear` type
guarantees), the Rust returns without panicking, every output is below `pKB`, and the output is the
specification's permutation of the input. -/
theorem permute_correct (st : State) (hB : ∀ k < 16, con st k < pKB) :
    ∃ out : State, poseidon2.koala_bear.w16.permute st = .ok out ∧ (∀ k < 16, con out k < pKB) ∧
      ∀ k < 16, (con out k : FKB) = permutation (fun j => (con st j : FKB)) k := by
  have hp : pKB = 2130706433 := rfl
  obtain ⟨s1, h1, v1⟩ := init_blocks_ok st (Array.repeat 16#usize 0#u64) hB
  have Bs1 : ∀ k < 16, lane s1 k < 7 * pKB := fun k hk => by rw [v1 k hk]; exact blockN_impl_bound hB k hk
  have Rs1 : Rep s1 (blockN_impl (fun j => (con st j : FKB))) := fun k hk => by
    rw [v1 k hk]; exact blockN_impl_cast (fun _ _ => rfl) k hk
  obtain ⟨s2, h2, R2, B2⟩ := permute_lanes_rep Bs1 Rs1
  obtain ⟨out, h3, v3⟩ := cols_to_state_ok s2 st (fun k hk => by have := B2 k hk; omega)
  refine ⟨out, ?_, fun k hk => by rw [v3 k hk]; exact Nat.mod_lt _ (by decide), fun k hk => ?_⟩
  · unfold poseidon2.koala_bear.w16.permute
    simp only [h1, h2, h3, bind_ok]
  · rw [v3 k hk, cast_mod]
    exact columnsN_cast R2 k hk




end W16Impl

namespace W16

theorem width_val : poseidon2.koala_bear.w16.WIDTH.val = 16 := by
  unfold poseidon2.koala_bear.w16.WIDTH; rfl

theorem rate_val : poseidon2.koala_bear.w16.RATE.val = 8 := by
  unfold poseidon2.koala_bear.w16.RATE; rfl

theorem digest_val : poseidon2.koala_bear.w16.DIGEST.val = 8 := by
  unfold poseidon2.koala_bear.w16.DIGEST; rfl

def initC (r k : ℕ) : FKB :=
  conW (poseidon2.koala_bear.w16.INITIAL.val.getD r (Array.repeat 16#usize 0#u32)) k

def finC (r k : ℕ) : FKB :=
  conW (poseidon2.koala_bear.w16.FINAL.val.getD r (Array.repeat 16#usize 0#u32)) k

def intC (r : ℕ) : FKB := (poseidon2.koala_bear.w16.INTERNAL.val.getD r 0#u32).val

def diagC (k : ℕ) : FKB := conW poseidon2.koala_bear.w16.DIAG k

/-- Mathematical specification of width-16 KoalaBear Poseidon2. -/
def permutation (z : ℕ → FKB) : ℕ → FKB :=
  permutationW 4 20 initC finC intC diagC z

/-- Two-to-one compression: `permutation(left || right)[..8]`. -/
def compressSpec (l r : ℕ → FKB) : ℕ → FKB :=
  permutation fun k => if k < 8 then l k else r (k - 8)

/-- Width-16 sponge hash specification (`RATE = 8`, `DIGEST = 8`). -/
def hashSpec (domain : FKB) (xs : List FKB) : ℕ → FKB :=
  hashSpecW 8 (by decide) permutation domain xs


private theorem impl_block_eq (f : ℕ → FKB) : W16Impl.blockN_impl f = blockN f := rfl

private theorem impl_columns_eq (f : ℕ → FKB) (k : ℕ) :
    W16Impl.columnsN f k = columnsNW 4 f k := by
  unfold W16Impl.columnsN columnsNW
  simp [Finset.sum_range_succ]

private theorem impl_ext_eq (z : ℕ → FKB) :
    W16Impl.externalLayer z = externalLayerW 4 z := by
  funext k
  unfold W16Impl.externalLayer externalLayerW
  rw [impl_columns_eq, impl_block_eq]

private theorem impl_full_eq (rc z : ℕ → FKB) :
    W16Impl.fullRound rc z = fullRoundW 4 rc z := by
  unfold W16Impl.fullRound fullRoundW; exact impl_ext_eq _

private theorem impl_partial_eq (rc : FKB) (z : ℕ → FKB) :
    W16Impl.partialRound rc z = partialRoundW 16 diagC rc z := by
  funext k; unfold W16Impl.partialRound partialRoundW W16Impl.internalLayer internalLayerW diagC W16Impl.dg conW; rfl

private theorem impl_rounds_eq {s1 s2 : ℕ → (ℕ → FKB) → ℕ → FKB}
    (hs : ∀ r z, s1 r z = s2 r z) :
    ∀ n z, W16Impl.rounds s1 n z = roundsKB s2 n z := by
  intro n; induction n with
  | zero => intro z; rfl
  | succ n ih => intro z; unfold W16Impl.rounds roundsKB; rw [ih, hs]

private theorem impl_perm_eq (z : ℕ → FKB) :
    W16Impl.permutation z = permutation z := by
  unfold W16Impl.permutation permutation permutationW
  rw [impl_ext_eq]
  rw [impl_rounds_eq (fun r w => impl_full_eq _ w)]
  rw [impl_rounds_eq (fun r w => impl_partial_eq _ w)]
  rw [impl_rounds_eq (fun r w => impl_full_eq _ w)]
  rfl

/-- **`koala_bear::poseidon2::w16::permute`** never panics or overflows on canonical inputs,
returns canonical outputs, and equals the width-16 Poseidon2 permutation. -/
theorem permute_correct (st : Array solmath_fields.koala_bear.KoalaBear 16#usize)
    (hB : ∀ k < 16, conW st k < pKB) :
    ∃ out, poseidon2.koala_bear.w16.permute st = .ok out ∧
      (∀ k < 16, conW out k < pKB) ∧
      ∀ k < 16, (conW out k : FKB) = permutation (fun j => (conW st j : FKB)) k := by
  obtain ⟨out, hok, hcan, hval⟩ := W16Impl.permute_correct st hB
  exact ⟨out, hok, hcan, fun k hk => by rw [← impl_perm_eq]; exact hval k hk⟩

theorem permute_rep {st : Array solmath_fields.koala_bear.KoalaBear 16#usize} {z : ℕ → FKB} (h : RepSW st z) :
    ∃ out, poseidon2.koala_bear.w16.permute st = .ok out ∧ RepSW out (permutation z) := by
  obtain ⟨out, ho, Bo, Vo⟩ := permute_correct st (fun k hk => (h k hk).1)
  refine ⟨out, ho, fun k hk => ⟨Bo k hk, ?_⟩⟩
  rw [Vo k hk]
  exact permutationW_agree (by decide) initC finC intC diagC (fun j hj => (h j hj).2) k hk

/-- **`koala_bear::poseidon2::w16::compress`** equals `compressSpec` on canonical digests. -/
theorem compress_correct (left right : Array solmath_fields.koala_bear.KoalaBear 8#usize)
    (hl : ∀ k < 8, conW left k < pKB) (hr : ∀ k < 8, conW right k < pKB) :
    ∃ d, poseidon2.koala_bear.w16.compress left right = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧
        (conW d k : FKB) = compressSpec (fun j => (conW left j : FKB)) (fun j => (conW right j : FKB)) k := by
  let w : ℕ → FKB := fun k => if k < 8 then (conW left k : FKB) else (conW right (k - 8) : FKB)
  obtain ⟨st1, h1, R1⟩ : ∃ st1,
      poseidon2.koala_bear.w16.compress_loop left right
        (Array.repeat 16#usize solmath_fields.koala_bear.KoalaBear.ZERO) 0#usize = .ok st1 ∧ RepSW st1 w := by
    unfold poseidon2.koala_bear.w16.compress_loop
    refine loop_spec (fun x => poseidon2.koala_bear.w16.compress_loop.body left right x.1 x.2)
      (fun n x => x.2.val + n = 8 ∧
        RepSW x.1 fun k => if k < x.2.val then (conW left k : FKB)
          else if 8 ≤ k ∧ k < 8 + x.2.val then (conW right (k - 8) : FKB) else 0)
      (fun st1 => RepSW st1 w) ?_ ?_ 8
      (Array.repeat 16#usize solmath_fields.koala_bear.KoalaBear.ZERO, 0#usize)
      ⟨rfl, fun k hk => by
        obtain ⟨B, V⟩ := zero_repSW 16#usize k hk
        refine ⟨B, V.trans ?_⟩
        simp⟩
    · rintro n ⟨u, i⟩ ⟨hn, hR⟩
      dsimp only at hn hR ⊢
      have hi : i.val < 8 := by omega
      have hlt : i < poseidon2.koala_bear.w16.DIGEST := by
        change i.val < poseidon2.koala_bear.w16.DIGEST.val; rw [digest_val]; exact hi
      have ei8 : (core.num.Usize.wrapping_add i poseidon2.koala_bear.w16.DIGEST).val = i.val + 8 := by
        rw [addU (by rw [digest_val]; omega), digest_val]
      obtain ⟨xl, exl, vxl⟩ := idxU32W left i hi
      obtain ⟨xr, exr, vxr⟩ := idxU32W right i hi
      have hupd2 := updU32W (Aeneas.Std.Array.set u i xl)
        (core.num.Usize.wrapping_add i poseidon2.koala_bear.w16.DIGEST) xr
        (by rw [ei8]; change i.val + 8 < 16; omega)
      unfold poseidon2.koala_bear.w16.compress_loop.body
      simp only [hlt, ↓reduceIte, exl, exr, updU32W u i xl (by change i.val < 16; omega),
        hupd2, lift, bind_ok]
      refine ⟨_, rfl, by rw [nextW (W := 16#usize) (by decide) i (by change i.val < 16; omega)]; omega, ?_⟩
      dsimp only
      rw [nextW (W := 16#usize) (by decide) i (by change i.val < 16; omega)]
      have R1' := repSW_set hR i xl (by change i.val < 16; omega) (by rw [vxl]; exact hl i.val hi)
      have R2' := repSW_set R1' (core.num.Usize.wrapping_add i poseidon2.koala_bear.w16.DIGEST) xr
        (by rw [ei8]; change i.val + 8 < 16; omega) (by rw [vxr]; exact hr i.val hi)
      intro k hk
      obtain ⟨B, V⟩ := R2' k hk
      refine ⟨B, V.trans ?_⟩
      dsimp only; rw [ei8, vxl, vxr]
      by_cases h1 : k = i.val + 8
      · subst h1
        simp [show i.val + 8 - 8 = i.val by omega, show ¬ i.val + 8 < i.val + 1 by omega,
          show i.val + 8 < 8 + (i.val + 1) by omega]
      · rw [ite_eq_right h1]
        by_cases h2 : k = i.val
        · subst h2; simp
        · rw [ite_eq_right h2]
          by_cases c1 : k < i.val
          · simp [c1, show k < i.val + 1 by omega]
          · simp [c1, show ¬ k < i.val + 1 by omega,
              show (8 ≤ k ∧ k < 8 + (i.val + 1)) ↔ (8 ≤ k ∧ k < 8 + i.val) by omega]
    · rintro ⟨u, i⟩ ⟨hn, hR⟩
      dsimp only at hn hR ⊢
      have hnl : ¬ i < poseidon2.koala_bear.w16.DIGEST := by
        change ¬ i.val < poseidon2.koala_bear.w16.DIGEST.val; rw [digest_val]; omega
      unfold poseidon2.koala_bear.w16.compress_loop.body
      simp only [hnl, ↓reduceIte]
      refine ⟨u, rfl, fun k hk => ?_⟩
      obtain ⟨B, V⟩ := hR k hk
      refine ⟨B, V.trans ?_⟩
      dsimp only [w]
      have hi8 : i.val = 8 := by omega
      rw [hi8]
      by_cases h : k < 8
      · simp [h]
      · have h2 : 8 ≤ k ∧ k < 8 + 8 := by change k < 16 at hk; omega
        simp [h, h2]
  obtain ⟨st2, h2, R2⟩ := permute_rep R1
  obtain ⟨d, hd, Rd⟩ := digest8_rep (by decide) poseidon2.koala_bear.w16.digest (fun _ => rfl) R2
  refine ⟨d, ?_, Rd⟩
  unfold poseidon2.koala_bear.w16.compress
  dsimp only
  rw [h1, bind_ok, h2, bind_ok, hd]

/-- **`koala_bear::poseidon2::w16::hash`** equals `hashSpec` for every input slice. -/
theorem hash_correct (domain : solmath_fields.koala_bear.KoalaBear) (hd : domain.val < pKB)
    (input : Slice solmath_fields.koala_bear.KoalaBear) :
    let xs := input.val.map fun x => (x.val : FKB)
    ∃ d, poseidon2.koala_bear.w16.hash domain input = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = hashSpec domain.val xs k :=
  hash_generic 16#usize 8#usize (by decide) (by decide) (by decide)
    permutation
    poseidon2.koala_bear.w16.permute (fun _ _ => permute_rep)
    poseidon2.koala_bear.w16.digest (fun _ _ => digest8_rep (by decide) poseidon2.koala_bear.w16.digest (fun _ => rfl))
    (fun input x => poseidon2.koala_bear.w16.hash_loop0_loop0.body input x.1 x.2.1 x.2.2)
    (fun input st at_ lane => by
      unfold poseidon2.koala_bear.w16.hash_loop0_loop0.body poseidon2.koala_bear.w16.RATE; rfl)
    (fun input x => poseidon2.koala_bear.w16.hash_loop0.body input x.1 x.2)
    (fun input st at_ => by
      unfold poseidon2.koala_bear.w16.hash_loop0.body poseidon2.koala_bear.w16.hash_loop0_loop0; rfl)
    poseidon2.koala_bear.w16.hash
    (fun domain input => by
      unfold poseidon2.koala_bear.w16.hash poseidon2.koala_bear.w16.hash_loop0
        poseidon2.koala_bear.w16.RATE; rfl)
    domain hd input

/-- **`koala_bear::poseidon2::w16::merkle::leaf`** delegates directly to `w16::hash`. -/
theorem merkle_leaf_correct (domain : solmath_fields.koala_bear.KoalaBear) (hd : domain.val < pKB)
    (input : Slice solmath_fields.koala_bear.KoalaBear) :
    let xs := input.val.map fun x => (x.val : FKB)
    ∃ d, poseidon2.koala_bear.w16.merkle.leaf domain input = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = hashSpec domain.val xs k := by
  unfold poseidon2.koala_bear.w16.merkle.leaf
  exact hash_correct domain hd input

/-- **`koala_bear::poseidon2::w16::merkle::node`** delegates to Plonky3-exact `w16::compress`. -/
theorem merkle_node_correct (left right : Array solmath_fields.koala_bear.KoalaBear 8#usize)
    (hl : ∀ k < 8, conW left k < pKB) (hr : ∀ k < 8, conW right k < pKB) :
    ∃ d, poseidon2.koala_bear.w16.merkle.node left right = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧
        (conW d k : FKB) = compressSpec (fun j => (conW left j : FKB)) (fun j => (conW right j : FKB)) k := by
  unfold poseidon2.koala_bear.w16.merkle.node
  exact compress_correct left right hl hr

/-- **`koala_bear::poseidon2::w16::merkle::root_from_path`** folds `leaf_digest` along `path` using the bits of `index`. -/
theorem merkle_root_from_path_correct
    (leaf_digest : Array solmath_fields.koala_bear.KoalaBear 8#usize) (index : U64)
    (path : Slice (Array solmath_fields.koala_bear.KoalaBear 8#usize))
    (hleaf : ∀ k < 8, conW leaf_digest k < pKB)
    (hpath : ∀ j < path.val.length, ∀ k < 8, conW (path.val.getD j (Array.repeat 8#usize 0#u32)) k < pKB) :
    ∃ d, poseidon2.koala_bear.w16.merkle.root_from_path leaf_digest index path = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧
        (conW d k : FKB) = merkleRootSpecKB compressSpec (fun m => (conW leaf_digest m : FKB)) index.val
          (path.val.map fun s m => (conW s m : FKB)) k := by
  unfold poseidon2.koala_bear.w16.merkle.root_from_path poseidon2.koala_bear.w16.merkle.root_from_path_loop
  exact merkle_root_from_path_generic compressSpec
    (fun l1 l2 r1 r2 hl hr k hk => by
      unfold compressSpec; apply permutationW_agree (by decide) initC finC intC diagC (fun j hj => ?_) k (by omega)
      split_ifs with h1
      · exact hl j h1
      · exact hr (j - 8) (by omega))
    poseidon2.koala_bear.w16.merkle.node merkle_node_correct
    (fun p x => poseidon2.koala_bear.w16.merkle.root_from_path_loop.body p x.1 x.2.1 x.2.2)
    (fun _ _ _ _ => rfl)
    leaf_digest index path hleaf hpath

/-- **`koala_bear::poseidon2::w16::merkle::verify_path`** returns `true` iff `path.len == depth`,
`index < 2^depth`, and the computed Merkle root equals `root`. -/
theorem merkle_verify_path_correct
    (root leaf_digest : Array solmath_fields.koala_bear.KoalaBear 8#usize) (index : U64)
    (path : Slice (Array solmath_fields.koala_bear.KoalaBear 8#usize)) (depth : Usize)
    (hroot : ∀ k < 8, conW root k < pKB) (hleaf : ∀ k < 8, conW leaf_digest k < pKB)
    (hpath : ∀ j < path.val.length, ∀ k < 8, conW (path.val.getD j (Array.repeat 8#usize 0#u32)) k < pKB) :
    ∃ b : Bool, poseidon2.koala_bear.w16.merkle.verify_path root leaf_digest index path depth = .ok b ∧
      (b = true ↔ path.val.length = depth.val ∧ index.val < 2 ^ depth.val ∧
        ∀ k < 8, (conW root k : FKB) =
          merkleRootSpecKB compressSpec (fun m => (conW leaf_digest m : FKB)) index.val
            (path.val.map fun s m => (conW s m : FKB)) k) :=
  merkle_verify_path_generic poseidon2.koala_bear.w16.DIGEST digest_val compressSpec
    poseidon2.koala_bear.w16.merkle.root_from_path merkle_root_from_path_correct
    poseidon2.koala_bear.w16.merkle.verify_path_loop0.body poseidon2.koala_bear.w16.merkle.verify_path_loop1.body
    (fun _ _ _ => by unfold poseidon2.koala_bear.w16.merkle.verify_path_loop0.body; simp only [solmath_fields.koala_bear.KoalaBear.get, bind_ok])
    (fun _ _ _ => by unfold poseidon2.koala_bear.w16.merkle.verify_path_loop1.body; simp only [solmath_fields.koala_bear.KoalaBear.get, bind_ok])
    poseidon2.koala_bear.w16.merkle.verify_path
    (fun _ _ _ _ _ => by
      unfold poseidon2.koala_bear.w16.merkle.verify_path
        poseidon2.koala_bear.w16.merkle.verify_path_loop0
        poseidon2.koala_bear.w16.merkle.verify_path_loop1; rfl)
    root leaf_digest index path depth hroot hleaf hpath

end W16

/-! ## Width 24 (`koala_bear::poseidon2::w24`)

Parameters: `WIDTH = 24`, `RATE = 16`, `DIGEST = 8`, 4 initial full rounds (`w24.INITIAL`),
23 partial rounds (`w24.INTERNAL`, diagonal `w24.DIAG`), 4 final full rounds (`w24.FINAL`),
S-box `x^3`. -/

/-! # Poseidon2 over KoalaBear at width 24: the Rust computes the permutation

The proof structure follows `Poseidon.lean` (the Mersenne-31 width-24 permutation). -/

namespace W24Impl
open Aeneas Aeneas.Std Aeneas.Std.Result

abbrev pU : U64 := UScalar.cast .U64 SolmathFields.koala_bear.P

theorem p64_ok : solmath_fields.koala_bear.lanes.P64 = .ok pU := by rw [koala_bear_P64]; exact P64_ok

theorem p64_val : pU.val = pKB := P64_val

/-- `x % P` never fails and is the remainder. -/
theorem modp (x : U64) : ∃ r : U64, (x % pU) = Result.ok r ∧ r.val = x.val % pKB :=
  ⟨_, remP x, umodP_val x⟩

/-! ## Lanes, states, and loops -/


theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← Result.ok (a, b); f x y) = f a b := by rw [bind_ok]; rfl

theorem bind_ok_pair2 {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let ((x, y), z) ← Result.ok ((a, b), c); f x y z) = f a b c := by rw [bind_ok]; rfl

theorem bind_ok_triple {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← Result.ok (a, b, c); f x y z) = f a b c := by rw [bind_ok]; rfl

abbrev Lanes := Array U64 24#usize
abbrev State := Array solmath_fields.koala_bear.KoalaBear 24#usize

/-- The integer in lane `k` (zero past the end). -/
def lane (s : Lanes) (k : ℕ) : ℕ := (s.val.getD k 0#u64).val

theorem len (s : Lanes) : s.val.length = 24 := by have h := s.property; simp [h]

/-- Entry `k` of a table of 24 round constants or state elements. -/
def con (rc : Array U32 24#usize) (k : ℕ) : ℕ := (rc.val.getD k 0#u32).val

theorem con_lt (rc : Array U32 24#usize) (k : ℕ) : con rc k < 2 ^ 32 := u32_lt _

theorem index_ok_impl {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; omega)) := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (a.val[i.val]'hlt)
  rw [List.getElem?_eq_getElem hlt]

theorem update_ok_impl {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (hi : i.val < n.val) :
    ∃ a' : Array α n, Array.update a i x = .ok a' ∧ a'.val = a.val.set i.val x := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.update
  have hget : a[i]? = some (a.val[i.val]'hlt) := by
    change a.val[i.val]? = some (a.val[i.val]'hlt)
    exact List.getElem?_eq_getElem hlt
  rw [hget]
  exact ⟨_, rfl, Array.from_val _ _⟩

theorem idx (s : Lanes) (i : Usize) (h : i.val < 24) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = lane s i.val := by
  refine ⟨_, index_ok_impl s i h, ?_⟩
  unfold lane
  rw [List.getD_eq_getElem _ _ (by rw [len]; exact h)]

theorem upd (s : Lanes) (i : Usize) (v : U64) (h : i.val < 24) :
    ∃ s' : Lanes, Array.update s i v = .ok s' ∧
      ∀ k, lane s' k = if k = i.val then v.val else lane s k := by
  obtain ⟨s', h1, h2⟩ := update_ok_impl s i v h
  refine ⟨s', h1, fun k => ?_⟩
  unfold lane
  rw [h2]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, len]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem state_idx (st : State) (i : Usize) (h : i.val < 24) :
    ∃ x : solmath_fields.koala_bear.KoalaBear, Array.index_usize st i = .ok x ∧ x.val = con st i.val := by
  refine ⟨_, index_ok_impl st i h, ?_⟩
  unfold con
  rw [List.getD_eq_getElem _ _ (by have := st.property; have h2 : (24#usize).val = 24 := rfl; omega)]

theorem rc_idx (rc : Array U32 24#usize) (i : Usize) (h : i.val < 24) :
    ∃ x : U32, Array.index_usize rc i = .ok x ∧ x.val = con rc i.val := by
  refine ⟨_, index_ok_impl rc i h, ?_⟩
  unfold con
  rw [List.getD_eq_getElem _ _ (by have := rc.property; have h2 : (24#usize).val = 24 := rfl; omega)]

theorem state_upd (st : State) (i : Usize) (v : solmath_fields.koala_bear.KoalaBear) (h : i.val < 24) :
    ∃ st' : State, Array.update st i v = .ok st' ∧
      ∀ k, con st' k = if k = i.val then v.val else con st k := by
  obtain ⟨st', h1, h2⟩ := update_ok_impl st i v h
  have hlen : st.val.length = 24 := by have := st.property; simp [this]
  refine ⟨st', h1, fun k => ?_⟩
  unfold con
  rw [h2]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]


theorem table_idxK {α : Type} {n : Usize} (a : Array α n) (i : Usize) (k : ℕ) (d : α)
    (hk : i.val = k) (h : k < n.val) : Array.index_usize a i = .ok (a.val.getD k d) := by
  have hi : i.val < n.val := by omega
  have hlt : k < a.val.length := by have := a.property; omega
  rw [index_ok_impl a i hi, List.getD_eq_getElem _ _ hlt]
  congr 1; simp only [hk]

theorem idxK (s : Lanes) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 24) :
    ∃ x, Array.index_usize s i = .ok x ∧ x.val = lane s k := by
  obtain ⟨x, hx, vx⟩ := idx s i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

theorem updK (s : Lanes) (i : Usize) (k : ℕ) (v : U64) (hk : i.val = k) (h : k < 24) :
    ∃ s' : Lanes, Array.update s i v = .ok s' ∧
      ∀ j, lane s' j = if j = k then v.val else lane s j := by
  obtain ⟨s', hs', ws'⟩ := upd s i v (by omega)
  exact ⟨s', hs', fun j => by rw [ws' j, hk]⟩

theorem state_idxK (st : State) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 24) :
    ∃ x : solmath_fields.koala_bear.KoalaBear, Array.index_usize st i = .ok x ∧ x.val = con st k := by
  obtain ⟨x, hx, vx⟩ := state_idx st i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

theorem rc_idxK (rc : Array U32 24#usize) (i : Usize) (k : ℕ) (hk : i.val = k) (h : k < 24) :
    ∃ x : U32, Array.index_usize rc i = .ok x ∧ x.val = con rc k := by
  obtain ⟨x, hx, vx⟩ := rc_idx rc i (by omega)
  exact ⟨x, hx, by rw [vx, hk]⟩

/-- A loop whose counter reaches its end in `n` steps. -/
theorem loop_spec_impl {α β : Type} (body : α → Result (ControlFlow α β))
    (I : ℕ → α → Prop) (Q : β → Prop)
    (step : ∀ n x, I (n + 1) x → ∃ x', body x = .ok (.cont x') ∧ I n x')
    (last : ∀ x, I 0 x → ∃ y, body x = .ok (.done y) ∧ Q y) :
    ∀ n x, I n x → ∃ y, loop body x = .ok y ∧ Q y := by
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain ⟨y, hb, hq⟩ := last x hx
    exact ⟨y, by rw [loop.eq_1, hb, bind_ok], hq⟩
  | succ n ih =>
    intro x hx
    obtain ⟨x', hb, hx'⟩ := step n x hx
    obtain ⟨y, hl, hq⟩ := ih x' hx'
    exact ⟨y, by rw [loop.eq_1, hb, bind_ok]; exact hl, hq⟩

/-! ## Integer meaning of each kernel -/

theorem width : poseidon2.koala_bear.w24.WIDTH.val = 24 := by unfold poseidon2.koala_bear.w24.WIDTH; rfl

/-- Entry `k` of the internal diagonal `DIAG`, stored as a canonical residue. -/
def dg (k : ℕ) : ℕ := (poseidon2.koala_bear.w24.DIAG.val.getD k 0#u32).val

theorem dg0 : dg 0 = pKB - 2 := by
  unfold dg poseidon2.koala_bear.w24.DIAG; rfl

theorem sbox_ok (x : U64) (h : x.val < 2 ^ 31) :
    ∃ y, poseidon2.koala_bear.w24.sbox x = .ok y ∧ y.val = x.val ^ 3 % pKB := by
  unfold poseidon2.koala_bear.w24.sbox
  simp only [p64_ok, lift, bind_ok]
  have hsq : ∀ a b : ℕ, a < 2 ^ 31 → b < 2 ^ 31 → a * b < 2 ^ 64 := fun a b ha hb =>
    lt_trans (Nat.mul_lt_mul'' ha hb) (by decide)
  have hm : ∀ n, n % pKB < 2 ^ 31 := fun n => lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨x2, h2, v2⟩ := modp (core.num.U64.wrapping_mul x x)
  rw [h2, bind_ok]
  rw [mul64 (hsq _ _ h h)] at v2
  have b2 : x2.val < 2 ^ 31 := by rw [v2]; exact hm _
  obtain ⟨x3, h3, v3⟩ := modp (core.num.U64.wrapping_mul x2 x)
  rw [mul64 (hsq _ _ b2 h)] at v3
  refine ⟨x3, h3, ?_⟩
  rw [v3, v2]
  apply (ZMod.natCast_eq_natCast_iff' _ _ pKB).mp
  simp only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod]
  ring

theorem sbox_umod_ok (x : U64) (c : U32) (hx : x.val < 2 ^ 40) :
    ∃ y, poseidon2.koala_bear.w24.sbox (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU) = .ok y ∧
      y.val = ((x.val + c.val) % pKB) ^ 3 % pKB := by
  have hc : c.val < 2 ^ 32 := u32_lt c
  have hv : (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU).val = (x.val + c.val) % pKB := by
    rw [umodP_val, add64 (by rw [cast64]; omega), cast64]
  have Br : (umod (core.num.U64.wrapping_add x (UScalar.cast .U64 c)) pU).val < 2 ^ 31 := by
    rw [hv]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y, hy, vy⟩ := sbox_ok _ Br
  rw [hv] at vy
  exact ⟨y, hy, vy⟩

/-- The four-lane block, over the integers. -/
def blockN_impl {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  let b := 4 * (k / 4)
  if k % 4 = 0 then 2 * f b + 3 * f (b + 1) + f (b + 2) + f (b + 3)
  else if k % 4 = 1 then f b + 2 * f (b + 1) + 3 * f (b + 2) + f (b + 3)
  else if k % 4 = 2 then f b + f (b + 1) + 2 * f (b + 2) + 3 * f (b + 3)
  else 3 * f b + f (b + 1) + f (b + 2) + 2 * f (b + 3)

theorem block4_inline_ok (s : Lanes) (k : Usize) (a b c d : U64)
    (hk : k.val + 4 ≤ 24)
    (ha : a.val < 2 ^ 40) (hb : b.val < 2 ^ 40) (hc : c.val < 2 ^ 40) (hd : d.val < 2 ^ 40) :
    ∃ s', poseidon2.koala_bear.w24.block4_inline s k a b c d = .ok s' ∧
      ∀ j, lane s' j =
        if j = k.val then 2 * a.val + 3 * b.val + c.val + d.val
        else if j = k.val + 1 then a.val + 2 * b.val + 3 * c.val + d.val
        else if j = k.val + 2 then a.val + b.val + 2 * c.val + 3 * d.val
        else if j = k.val + 3 then 3 * a.val + b.val + c.val + 2 * d.val
        else lane s j := by
  unfold poseidon2.koala_bear.w24.block4_inline
  simp only [lift, bind_ok]
  have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
  have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
  have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
  have ht01 : (core.num.U64.wrapping_add a b).val = a.val + b.val := add64 (by omega)
  have ht23 : (core.num.U64.wrapping_add c d).val = c.val + d.val := add64 (by omega)
  generalize core.num.U64.wrapping_add a b = t01 at ht01 ⊢
  generalize core.num.U64.wrapping_add c d = t23 at ht23 ⊢
  have ht0123 : (core.num.U64.wrapping_add t01 t23).val = t01.val + t23.val := add64 (by omega)
  generalize core.num.U64.wrapping_add t01 t23 = t0123 at ht0123 ⊢
  have ht01123 : (core.num.U64.wrapping_add t0123 b).val = t0123.val + b.val := add64 (by omega)
  have ht01233 : (core.num.U64.wrapping_add t0123 d).val = t0123.val + d.val := add64 (by omega)
  generalize core.num.U64.wrapping_add t0123 b = t01123 at ht01123 ⊢
  generalize core.num.U64.wrapping_add t0123 d = t01233 at ht01233 ⊢
  have hv0 : (core.num.U64.wrapping_add t01123 t01).val = t01123.val + t01.val := add64 (by omega)
  have h2c : (U64.wrapping_shl c 1#u32).val = 2 * c.val := dbl64 (by omega)
  have hv1 : (core.num.U64.wrapping_add t01123 (U64.wrapping_shl c 1#u32)).val = t01123.val + 2 * c.val := by
    rw [add64 (by rw [h2c]; omega), h2c]
  have hv2 : (core.num.U64.wrapping_add t01233 t23).val = t01233.val + t23.val := add64 (by omega)
  have h2a : (U64.wrapping_shl a 1#u32).val = 2 * a.val := dbl64 (by omega)
  have hv3 : (core.num.U64.wrapping_add t01233 (U64.wrapping_shl a 1#u32)).val = t01233.val + 2 * a.val := by
    rw [add64 (by rw [h2a]; omega), h2a]
  obtain ⟨s1, h1, w1⟩ := upd s k (core.num.U64.wrapping_add t01123 t01) (by omega)
  obtain ⟨s2, h2, w2⟩ := upd s1 (core.num.Usize.wrapping_add k 1#usize) (core.num.U64.wrapping_add t01123 (U64.wrapping_shl c 1#u32)) (by rw [e1]; omega)
  obtain ⟨s3, h3, w3⟩ := upd s2 (core.num.Usize.wrapping_add k 2#usize) (core.num.U64.wrapping_add t01233 t23) (by rw [e2]; omega)
  obtain ⟨s4, h4, w4⟩ := upd s3 (core.num.Usize.wrapping_add k 3#usize) (core.num.U64.wrapping_add t01233 (U64.wrapping_shl a 1#u32)) (by rw [e3]; omega)
  simp only [h1, h2, h3, h4, bind_ok]
  refine ⟨s4, rfl, fun j => ?_⟩
  rw [w4, w3, w2, w1, e1, e2, e3, hv0, hv1, hv2, hv3]
  split_ifs <;> omega

theorem block4_inline_okK (s : Lanes) (i : Usize) (k : ℕ) (a b c d : U64)
    (hi : i.val = k) (hk : k + 4 ≤ 24)
    (ha : a.val < 2 ^ 40) (hb : b.val < 2 ^ 40) (hc : c.val < 2 ^ 40) (hd : d.val < 2 ^ 40) :
    ∃ s', poseidon2.koala_bear.w24.block4_inline s i a b c d = .ok s' ∧
      ∀ j, lane s' j =
        if j = k then 2 * a.val + 3 * b.val + c.val + d.val
        else if j = k + 1 then a.val + 2 * b.val + 3 * c.val + d.val
        else if j = k + 2 then a.val + b.val + 2 * c.val + 3 * d.val
        else if j = k + 3 then 3 * a.val + b.val + c.val + 2 * d.val
        else lane s j := by
  obtain ⟨s', hs', ws'⟩ := block4_inline_ok s i a b c d (by omega) ha hb hc hd
  exact ⟨s', hs', fun j => by rw [ws' j, hi]⟩

/-- Every lane plus the sum of its column. -/
def columnsN {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=
  f k + (f (k % 4) + f (k % 4 + 4) + f (k % 4 + 8) + f (k % 4 + 12) + f (k % 4 + 16) + f (k % 4 + 20))

theorem init_blocks_ok (state : State) (s : Lanes) (hB : ∀ k < 24, con state k < pKB) :
    ∃ t, poseidon2.koala_bear.w24.init_blocks state s = .ok t ∧ ∀ k < 24, lane t k = blockN_impl (con state) k := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.init_blocks
  simp only [lift, bind_ok]
  obtain ⟨x0, hx0, vx0⟩ := state_idxK state 0#usize 0 rfl (by decide)
  obtain ⟨x1, hx1, vx1⟩ := state_idxK state 1#usize 1 rfl (by decide)
  obtain ⟨x2, hx2, vx2⟩ := state_idxK state 2#usize 2 rfl (by decide)
  obtain ⟨x3, hx3, vx3⟩ := state_idxK state 3#usize 3 rfl (by decide)
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 (UScalar.cast .U64 x0) (UScalar.cast .U64 x1) (UScalar.cast .U64 x2) (UScalar.cast .U64 x3) rfl (by decide) (by rw [cast64, vx0]; have := hB 0 (by decide); omega) (by rw [cast64, vx1]; have := hB 1 (by decide); omega) (by rw [cast64, vx2]; have := hB 2 (by decide); omega) (by rw [cast64, vx3]; have := hB 3 (by decide); omega)
  obtain ⟨x4, hx4, vx4⟩ := state_idxK state 4#usize 4 rfl (by decide)
  obtain ⟨x5, hx5, vx5⟩ := state_idxK state 5#usize 5 rfl (by decide)
  obtain ⟨x6, hx6, vx6⟩ := state_idxK state 6#usize 6 rfl (by decide)
  obtain ⟨x7, hx7, vx7⟩ := state_idxK state 7#usize 7 rfl (by decide)
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 (UScalar.cast .U64 x4) (UScalar.cast .U64 x5) (UScalar.cast .U64 x6) (UScalar.cast .U64 x7) rfl (by decide) (by rw [cast64, vx4]; have := hB 4 (by decide); omega) (by rw [cast64, vx5]; have := hB 5 (by decide); omega) (by rw [cast64, vx6]; have := hB 6 (by decide); omega) (by rw [cast64, vx7]; have := hB 7 (by decide); omega)
  obtain ⟨x8, hx8, vx8⟩ := state_idxK state 8#usize 8 rfl (by decide)
  obtain ⟨x9, hx9, vx9⟩ := state_idxK state 9#usize 9 rfl (by decide)
  obtain ⟨x10, hx10, vx10⟩ := state_idxK state 10#usize 10 rfl (by decide)
  obtain ⟨x11, hx11, vx11⟩ := state_idxK state 11#usize 11 rfl (by decide)
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 (UScalar.cast .U64 x8) (UScalar.cast .U64 x9) (UScalar.cast .U64 x10) (UScalar.cast .U64 x11) rfl (by decide) (by rw [cast64, vx8]; have := hB 8 (by decide); omega) (by rw [cast64, vx9]; have := hB 9 (by decide); omega) (by rw [cast64, vx10]; have := hB 10 (by decide); omega) (by rw [cast64, vx11]; have := hB 11 (by decide); omega)
  obtain ⟨x12, hx12, vx12⟩ := state_idxK state 12#usize 12 rfl (by decide)
  obtain ⟨x13, hx13, vx13⟩ := state_idxK state 13#usize 13 rfl (by decide)
  obtain ⟨x14, hx14, vx14⟩ := state_idxK state 14#usize 14 rfl (by decide)
  obtain ⟨x15, hx15, vx15⟩ := state_idxK state 15#usize 15 rfl (by decide)
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 (UScalar.cast .U64 x12) (UScalar.cast .U64 x13) (UScalar.cast .U64 x14) (UScalar.cast .U64 x15) rfl (by decide) (by rw [cast64, vx12]; have := hB 12 (by decide); omega) (by rw [cast64, vx13]; have := hB 13 (by decide); omega) (by rw [cast64, vx14]; have := hB 14 (by decide); omega) (by rw [cast64, vx15]; have := hB 15 (by decide); omega)
  obtain ⟨x16, hx16, vx16⟩ := state_idxK state 16#usize 16 rfl (by decide)
  obtain ⟨x17, hx17, vx17⟩ := state_idxK state 17#usize 17 rfl (by decide)
  obtain ⟨x18, hx18, vx18⟩ := state_idxK state 18#usize 18 rfl (by decide)
  obtain ⟨x19, hx19, vx19⟩ := state_idxK state 19#usize 19 rfl (by decide)
  obtain ⟨s5, hs5, ws5⟩ := block4_inline_okK s4 16#usize 16 (UScalar.cast .U64 x16) (UScalar.cast .U64 x17) (UScalar.cast .U64 x18) (UScalar.cast .U64 x19) rfl (by decide) (by rw [cast64, vx16]; have := hB 16 (by decide); omega) (by rw [cast64, vx17]; have := hB 17 (by decide); omega) (by rw [cast64, vx18]; have := hB 18 (by decide); omega) (by rw [cast64, vx19]; have := hB 19 (by decide); omega)
  obtain ⟨x20, hx20, vx20⟩ := state_idxK state 20#usize 20 rfl (by decide)
  obtain ⟨x21, hx21, vx21⟩ := state_idxK state 21#usize 21 rfl (by decide)
  obtain ⟨x22, hx22, vx22⟩ := state_idxK state 22#usize 22 rfl (by decide)
  obtain ⟨x23, hx23, vx23⟩ := state_idxK state 23#usize 23 rfl (by decide)
  obtain ⟨s6, hs6, ws6⟩ := block4_inline_okK s5 20#usize 20 (UScalar.cast .U64 x20) (UScalar.cast .U64 x21) (UScalar.cast .U64 x22) (UScalar.cast .U64 x23) rfl (by decide) (by rw [cast64, vx20]; have := hB 20 (by decide); omega) (by rw [cast64, vx21]; have := hB 21 (by decide); omega) (by rw [cast64, vx22]; have := hB 22 (by decide); omega) (by rw [cast64, vx23]; have := hB 23 (by decide); omega)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hx19, hx20, hx21, hx22, hx23, hs1, hs2, hs3, hs4, hs5, hs6, solmath_fields.koala_bear.KoalaBear.get, bind_ok]
  refine ⟨s6, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [cast64, vx0, vx1, vx2, vx3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [cast64, vx4, vx5, vx6, vx7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [cast64, vx8, vx9, vx10, vx11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h3 : k < 16
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4]; simp only [cast64, vx12, vx13, vx14, vx15]
    have hdiv : 4 * (k / 4) = 12 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h4 : k < 20
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5]; simp only [cast64, vx16, vx17, vx18, vx19]
    have hdiv : 4 * (k / 4) = 16 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  rw [ws6]; simp only [cast64, vx20, vx21, vx22, vx23]
  have hdiv : 4 * (k / 4) = 20 := by omega
  unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp

theorem mix_col_ok (s : Lanes) (c : Usize) (hc : c.val < 4) (hB : ∀ m < 6, lane s (c.val + 4 * m) < 2 ^ 40) :
    ∃ t, poseidon2.koala_bear.w24.mix_col s c = .ok t ∧
      ∀ j < 24, lane t j = if j % 4 = c.val then columnsN (lane s) j else lane s j := by
  unfold poseidon2.koala_bear.w24.mix_col
  simp only [lift, bind_ok]
  have e4 : (core.num.Usize.wrapping_add c 4#usize).val = c.val + 4 := addU (by change c.val + 4 < _; omega)
  have e8 : (core.num.Usize.wrapping_add c 8#usize).val = c.val + 8 := addU (by change c.val + 8 < _; omega)
  have e12 : (core.num.Usize.wrapping_add c 12#usize).val = c.val + 12 := addU (by change c.val + 12 < _; omega)
  have e16 : (core.num.Usize.wrapping_add c 16#usize).val = c.val + 16 := addU (by change c.val + 16 < _; omega)
  have e20 : (core.num.Usize.wrapping_add c 20#usize).val = c.val + 20 := addU (by change c.val + 20 < _; omega)
  obtain ⟨x0, h0, v0⟩ := idx s c (by omega)
  obtain ⟨x1, h1, v1⟩ := idx s (core.num.Usize.wrapping_add c 4#usize) (by rw [e4]; omega)
  rw [e4] at v1
  obtain ⟨x2, h2, v2⟩ := idx s (core.num.Usize.wrapping_add c 8#usize) (by rw [e8]; omega)
  rw [e8] at v2
  obtain ⟨x3, h3, v3⟩ := idx s (core.num.Usize.wrapping_add c 12#usize) (by rw [e12]; omega)
  rw [e12] at v3
  obtain ⟨x4, h4, v4⟩ := idx s (core.num.Usize.wrapping_add c 16#usize) (by rw [e16]; omega)
  rw [e16] at v4
  obtain ⟨x5, h5, v5⟩ := idx s (core.num.Usize.wrapping_add c 20#usize) (by rw [e20]; omega)
  rw [e20] at v5
  simp only [h0, h1, h2, h3, h4, h5, bind_ok]
  have B0 : x0.val < 2 ^ 40 := by rw [v0]; simpa using hB 0 (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [v1]; simpa using hB 1 (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [v2]; simpa using hB 2 (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [v3]; simpa using hB 3 (by decide)
  have B4 : x4.val < 2 ^ 40 := by rw [v4]; simpa using hB 4 (by decide)
  have B5 : x5.val < 2 ^ 40 := by rw [v5]; simpa using hB 5 (by decide)
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
  have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
  have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
  have go : ∀ x : U64, x.val < 2 ^ 40 → (core.num.U64.wrapping_add x sum).val = x.val + sum.val := fun x hx => add64 (by omega)
  obtain ⟨u0, g0, w0⟩ := upd s c (core.num.U64.wrapping_add x0 sum) (by omega)
  rw [go _ B0] at w0
  obtain ⟨u1, g1, w1⟩ := upd u0 (core.num.Usize.wrapping_add c 4#usize) (core.num.U64.wrapping_add x1 sum) (by rw [e4]; omega)
  rw [e4, go _ B1] at w1
  obtain ⟨u2, g2, w2⟩ := upd u1 (core.num.Usize.wrapping_add c 8#usize) (core.num.U64.wrapping_add x2 sum) (by rw [e8]; omega)
  rw [e8, go _ B2] at w2
  obtain ⟨u3, g3, w3⟩ := upd u2 (core.num.Usize.wrapping_add c 12#usize) (core.num.U64.wrapping_add x3 sum) (by rw [e12]; omega)
  rw [e12, go _ B3] at w3
  obtain ⟨u4, g4, w4⟩ := upd u3 (core.num.Usize.wrapping_add c 16#usize) (core.num.U64.wrapping_add x4 sum) (by rw [e16]; omega)
  rw [e16, go _ B4] at w4
  obtain ⟨u5, g5, w5⟩ := upd u4 (core.num.Usize.wrapping_add c 20#usize) (core.num.U64.wrapping_add x5 sum) (by rw [e20]; omega)
  rw [e20, go _ B5] at w5
  simp only [g0, g1, g2, g3, g4, g5, bind_ok]
  refine ⟨u5, rfl, fun j hj => ?_⟩
  rw [w5, w4, w3, w2, w1, w0]
  by_cases hmod : j % 4 = c.val
  · rw [ite_eq_left hmod]; unfold columnsN; rw [hmod]
    have hj' : j = c.val ∨ j = c.val + 4 ∨ j = c.val + 8 ∨ j = c.val + 12 ∨ j = c.val + 16 ∨ j = c.val + 20 := by omega
    rcases hj' with h | h | h | h | h | h <;> subst h <;> simp only [← v0, ← v1, ← v2, ← v3, ← v4, ← v5] <;> split_ifs <;> omega
  · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem mix_col_okK (s : Lanes) (ci : Usize) (c : ℕ) (hci : ci.val = c) (hc : c < 4)
    (hB : ∀ m < 6, lane s (c + 4 * m) < 2 ^ 40) :
    ∃ t, poseidon2.koala_bear.w24.mix_col s ci = .ok t ∧ ∀ j < 24, lane t j = if j % 4 = c then columnsN (lane s) j else lane s j := by
  obtain ⟨t, ht, wt⟩ := mix_col_ok s ci (by omega) (fun m hm => by rw [hci]; exact hB m hm)
  exact ⟨t, ht, fun j hj => by rw [wt j hj, hci]⟩

theorem mix_all_cols_ok (s : Lanes) (hB : ∀ k < 24, lane s k < 2 ^ 40) :
    ∃ t, poseidon2.koala_bear.w24.mix_all_cols s = .ok t ∧ ∀ k < 24, lane t k = columnsN (lane s) k := by
  unfold poseidon2.koala_bear.w24.mix_all_cols
  obtain ⟨s1, h1, w1⟩ := mix_col_okK s 0#usize 0 rfl (by decide) (fun m hm => hB _ (by omega))
  obtain ⟨s2, h2, w2⟩ := mix_col_okK s1 1#usize 1 rfl (by decide) (fun m hm => by rw [w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  obtain ⟨s3, h3, w3⟩ := mix_col_okK s2 2#usize 2 rfl (by decide) (fun m hm => by rw [w2 _ (by omega), ite_eq_right (by omega), w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  obtain ⟨s4, h4, w4⟩ := mix_col_okK s3 3#usize 3 rfl (by decide) (fun m hm => by rw [w3 _ (by omega), ite_eq_right (by omega), w2 _ (by omega), ite_eq_right (by omega), w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))
  simp only [h1, h2, h3, h4, bind_ok]
  refine ⟨s4, rfl, fun k hk => ?_⟩
  have hcols : ∀ (u : Lanes) (c : ℕ), c < 4 → (∀ j < 24, j % 4 = c → lane u j = lane s j) →
      ∀ j < 24, j % 4 = c → columnsN (lane u) j = columnsN (lane s) j := by
    intro u c hc hu j hj hmod; unfold columnsN
    rw [hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega)]
  rw [w4 k hk]; by_cases h3' : k % 4 = 3
  · rw [ite_eq_left h3']; exact hcols s3 3 (by decide) (fun j hj hm => by rw [w3 j hj, ite_eq_right (by omega), w2 j hj, ite_eq_right (by omega), w1 j hj, ite_eq_right (by omega)]) k hk h3'
  · rw [ite_eq_right h3', w3 k hk]; by_cases h2' : k % 4 = 2
    · rw [ite_eq_left h2']; exact hcols s2 2 (by decide) (fun j hj hm => by rw [w2 j hj, ite_eq_right (by omega), w1 j hj, ite_eq_right (by omega)]) k hk h2'
    · rw [ite_eq_right h2', w2 k hk]; by_cases h1' : k % 4 = 1
      · rw [ite_eq_left h1']; exact hcols s1 1 (by decide) (fun j hj hm => by rw [w1 j hj, ite_eq_right (by omega)]) k hk h1'
      · rw [ite_eq_right h1', w1 k hk, ite_eq_left (by omega)]

theorem full_sbox_blocks_ok (s : Lanes) (rc : Array U32 24#usize) (hB : ∀ k < 24, lane s k < 2 ^ 40) :
    ∃ t, poseidon2.koala_bear.w24.full_sbox_blocks s rc = .ok t ∧
      ∀ k < 24, lane t k = blockN_impl (fun j => ((lane s j + con rc j) % pKB) ^ 3 % pKB) k := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.full_sbox_blocks poseidon2.koala_bear.w24.block4_0 poseidon2.koala_bear.w24.block4_4 poseidon2.koala_bear.w24.block4_8 poseidon2.koala_bear.w24.block4_12 poseidon2.koala_bear.w24.block4_16 poseidon2.koala_bear.w24.block4_20
  simp only [p64_ok, remP, lift, bind_ok]
  obtain ⟨x0, hx0, vx0⟩ := idxK s 0#usize 0 rfl (by decide)
  obtain ⟨c0, hc0, vc0⟩ := rc_idxK rc 0#usize 0 rfl (by decide)
  obtain ⟨y0, hy0, vy0⟩ := sbox_umod_ok x0 c0 (by rw [vx0]; exact hB 0 (by decide))
  rw [vx0, vc0] at vy0
  obtain ⟨x1, hx1, vx1⟩ := idxK s 1#usize 1 rfl (by decide)
  obtain ⟨c1, hc1, vc1⟩ := rc_idxK rc 1#usize 1 rfl (by decide)
  obtain ⟨y1, hy1, vy1⟩ := sbox_umod_ok x1 c1 (by rw [vx1]; exact hB 1 (by decide))
  rw [vx1, vc1] at vy1
  obtain ⟨x2, hx2, vx2⟩ := idxK s 2#usize 2 rfl (by decide)
  obtain ⟨c2, hc2, vc2⟩ := rc_idxK rc 2#usize 2 rfl (by decide)
  obtain ⟨y2, hy2, vy2⟩ := sbox_umod_ok x2 c2 (by rw [vx2]; exact hB 2 (by decide))
  rw [vx2, vc2] at vy2
  obtain ⟨x3, hx3, vx3⟩ := idxK s 3#usize 3 rfl (by decide)
  obtain ⟨c3, hc3, vc3⟩ := rc_idxK rc 3#usize 3 rfl (by decide)
  obtain ⟨y3, hy3, vy3⟩ := sbox_umod_ok x3 c3 (by rw [vx3]; exact hB 3 (by decide))
  rw [vx3, vc3] at vy3
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 y0 y1 y2 y3 rfl (by decide) (by rw [vy0]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy1]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy2]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy3]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x4, hx4, vx4⟩ := idxK s1 4#usize 4 rfl (by decide)
  rw [ws1] at vx4; simp at vx4
  obtain ⟨c4, hc4, vc4⟩ := rc_idxK rc 4#usize 4 rfl (by decide)
  obtain ⟨y4, hy4, vy4⟩ := sbox_umod_ok x4 c4 (by rw [vx4]; exact hB 4 (by decide))
  rw [vx4, vc4] at vy4
  obtain ⟨x5, hx5, vx5⟩ := idxK s1 5#usize 5 rfl (by decide)
  rw [ws1] at vx5; simp at vx5
  obtain ⟨c5, hc5, vc5⟩ := rc_idxK rc 5#usize 5 rfl (by decide)
  obtain ⟨y5, hy5, vy5⟩ := sbox_umod_ok x5 c5 (by rw [vx5]; exact hB 5 (by decide))
  rw [vx5, vc5] at vy5
  obtain ⟨x6, hx6, vx6⟩ := idxK s1 6#usize 6 rfl (by decide)
  rw [ws1] at vx6; simp at vx6
  obtain ⟨c6, hc6, vc6⟩ := rc_idxK rc 6#usize 6 rfl (by decide)
  obtain ⟨y6, hy6, vy6⟩ := sbox_umod_ok x6 c6 (by rw [vx6]; exact hB 6 (by decide))
  rw [vx6, vc6] at vy6
  obtain ⟨x7, hx7, vx7⟩ := idxK s1 7#usize 7 rfl (by decide)
  rw [ws1] at vx7; simp at vx7
  obtain ⟨c7, hc7, vc7⟩ := rc_idxK rc 7#usize 7 rfl (by decide)
  obtain ⟨y7, hy7, vy7⟩ := sbox_umod_ok x7 c7 (by rw [vx7]; exact hB 7 (by decide))
  rw [vx7, vc7] at vy7
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 y4 y5 y6 y7 rfl (by decide) (by rw [vy4]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy5]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy6]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy7]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x8, hx8, vx8⟩ := idxK s2 8#usize 8 rfl (by decide)
  rw [ws2, ws1] at vx8; simp at vx8
  obtain ⟨c8, hc8, vc8⟩ := rc_idxK rc 8#usize 8 rfl (by decide)
  obtain ⟨y8, hy8, vy8⟩ := sbox_umod_ok x8 c8 (by rw [vx8]; exact hB 8 (by decide))
  rw [vx8, vc8] at vy8
  obtain ⟨x9, hx9, vx9⟩ := idxK s2 9#usize 9 rfl (by decide)
  rw [ws2, ws1] at vx9; simp at vx9
  obtain ⟨c9, hc9, vc9⟩ := rc_idxK rc 9#usize 9 rfl (by decide)
  obtain ⟨y9, hy9, vy9⟩ := sbox_umod_ok x9 c9 (by rw [vx9]; exact hB 9 (by decide))
  rw [vx9, vc9] at vy9
  obtain ⟨x10, hx10, vx10⟩ := idxK s2 10#usize 10 rfl (by decide)
  rw [ws2, ws1] at vx10; simp at vx10
  obtain ⟨c10, hc10, vc10⟩ := rc_idxK rc 10#usize 10 rfl (by decide)
  obtain ⟨y10, hy10, vy10⟩ := sbox_umod_ok x10 c10 (by rw [vx10]; exact hB 10 (by decide))
  rw [vx10, vc10] at vy10
  obtain ⟨x11, hx11, vx11⟩ := idxK s2 11#usize 11 rfl (by decide)
  rw [ws2, ws1] at vx11; simp at vx11
  obtain ⟨c11, hc11, vc11⟩ := rc_idxK rc 11#usize 11 rfl (by decide)
  obtain ⟨y11, hy11, vy11⟩ := sbox_umod_ok x11 c11 (by rw [vx11]; exact hB 11 (by decide))
  rw [vx11, vc11] at vy11
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 y8 y9 y10 y11 rfl (by decide) (by rw [vy8]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy9]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy10]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy11]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x12, hx12, vx12⟩ := idxK s3 12#usize 12 rfl (by decide)
  rw [ws3, ws2, ws1] at vx12; simp at vx12
  obtain ⟨c12, hc12, vc12⟩ := rc_idxK rc 12#usize 12 rfl (by decide)
  obtain ⟨y12, hy12, vy12⟩ := sbox_umod_ok x12 c12 (by rw [vx12]; exact hB 12 (by decide))
  rw [vx12, vc12] at vy12
  obtain ⟨x13, hx13, vx13⟩ := idxK s3 13#usize 13 rfl (by decide)
  rw [ws3, ws2, ws1] at vx13; simp at vx13
  obtain ⟨c13, hc13, vc13⟩ := rc_idxK rc 13#usize 13 rfl (by decide)
  obtain ⟨y13, hy13, vy13⟩ := sbox_umod_ok x13 c13 (by rw [vx13]; exact hB 13 (by decide))
  rw [vx13, vc13] at vy13
  obtain ⟨x14, hx14, vx14⟩ := idxK s3 14#usize 14 rfl (by decide)
  rw [ws3, ws2, ws1] at vx14; simp at vx14
  obtain ⟨c14, hc14, vc14⟩ := rc_idxK rc 14#usize 14 rfl (by decide)
  obtain ⟨y14, hy14, vy14⟩ := sbox_umod_ok x14 c14 (by rw [vx14]; exact hB 14 (by decide))
  rw [vx14, vc14] at vy14
  obtain ⟨x15, hx15, vx15⟩ := idxK s3 15#usize 15 rfl (by decide)
  rw [ws3, ws2, ws1] at vx15; simp at vx15
  obtain ⟨c15, hc15, vc15⟩ := rc_idxK rc 15#usize 15 rfl (by decide)
  obtain ⟨y15, hy15, vy15⟩ := sbox_umod_ok x15 c15 (by rw [vx15]; exact hB 15 (by decide))
  rw [vx15, vc15] at vy15
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 y12 y13 y14 y15 rfl (by decide) (by rw [vy12]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy13]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy14]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy15]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x16, hx16, vx16⟩ := idxK s4 16#usize 16 rfl (by decide)
  rw [ws4, ws3, ws2, ws1] at vx16; simp at vx16
  obtain ⟨c16, hc16, vc16⟩ := rc_idxK rc 16#usize 16 rfl (by decide)
  obtain ⟨y16, hy16, vy16⟩ := sbox_umod_ok x16 c16 (by rw [vx16]; exact hB 16 (by decide))
  rw [vx16, vc16] at vy16
  obtain ⟨x17, hx17, vx17⟩ := idxK s4 17#usize 17 rfl (by decide)
  rw [ws4, ws3, ws2, ws1] at vx17; simp at vx17
  obtain ⟨c17, hc17, vc17⟩ := rc_idxK rc 17#usize 17 rfl (by decide)
  obtain ⟨y17, hy17, vy17⟩ := sbox_umod_ok x17 c17 (by rw [vx17]; exact hB 17 (by decide))
  rw [vx17, vc17] at vy17
  obtain ⟨x18, hx18, vx18⟩ := idxK s4 18#usize 18 rfl (by decide)
  rw [ws4, ws3, ws2, ws1] at vx18; simp at vx18
  obtain ⟨c18, hc18, vc18⟩ := rc_idxK rc 18#usize 18 rfl (by decide)
  obtain ⟨y18, hy18, vy18⟩ := sbox_umod_ok x18 c18 (by rw [vx18]; exact hB 18 (by decide))
  rw [vx18, vc18] at vy18
  obtain ⟨x19, hx19, vx19⟩ := idxK s4 19#usize 19 rfl (by decide)
  rw [ws4, ws3, ws2, ws1] at vx19; simp at vx19
  obtain ⟨c19, hc19, vc19⟩ := rc_idxK rc 19#usize 19 rfl (by decide)
  obtain ⟨y19, hy19, vy19⟩ := sbox_umod_ok x19 c19 (by rw [vx19]; exact hB 19 (by decide))
  rw [vx19, vc19] at vy19
  obtain ⟨s5, hs5, ws5⟩ := block4_inline_okK s4 16#usize 16 y16 y17 y18 y19 rfl (by decide) (by rw [vy16]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy17]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy18]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy19]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨x20, hx20, vx20⟩ := idxK s5 20#usize 20 rfl (by decide)
  rw [ws5, ws4, ws3, ws2, ws1] at vx20; simp at vx20
  obtain ⟨c20, hc20, vc20⟩ := rc_idxK rc 20#usize 20 rfl (by decide)
  obtain ⟨y20, hy20, vy20⟩ := sbox_umod_ok x20 c20 (by rw [vx20]; exact hB 20 (by decide))
  rw [vx20, vc20] at vy20
  obtain ⟨x21, hx21, vx21⟩ := idxK s5 21#usize 21 rfl (by decide)
  rw [ws5, ws4, ws3, ws2, ws1] at vx21; simp at vx21
  obtain ⟨c21, hc21, vc21⟩ := rc_idxK rc 21#usize 21 rfl (by decide)
  obtain ⟨y21, hy21, vy21⟩ := sbox_umod_ok x21 c21 (by rw [vx21]; exact hB 21 (by decide))
  rw [vx21, vc21] at vy21
  obtain ⟨x22, hx22, vx22⟩ := idxK s5 22#usize 22 rfl (by decide)
  rw [ws5, ws4, ws3, ws2, ws1] at vx22; simp at vx22
  obtain ⟨c22, hc22, vc22⟩ := rc_idxK rc 22#usize 22 rfl (by decide)
  obtain ⟨y22, hy22, vy22⟩ := sbox_umod_ok x22 c22 (by rw [vx22]; exact hB 22 (by decide))
  rw [vx22, vc22] at vy22
  obtain ⟨x23, hx23, vx23⟩ := idxK s5 23#usize 23 rfl (by decide)
  rw [ws5, ws4, ws3, ws2, ws1] at vx23; simp at vx23
  obtain ⟨c23, hc23, vc23⟩ := rc_idxK rc 23#usize 23 rfl (by decide)
  obtain ⟨y23, hy23, vy23⟩ := sbox_umod_ok x23 c23 (by rw [vx23]; exact hB 23 (by decide))
  rw [vx23, vc23] at vy23
  obtain ⟨s6, hs6, ws6⟩ := block4_inline_okK s5 20#usize 20 y20 y21 y22 y23 rfl (by decide) (by rw [vy20]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy21]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy22]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy23]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  simp only [hx0, hc0, hy0, hx1, hc1, hy1, hx2, hc2, hy2, hx3, hc3, hy3, hx4, hc4, hy4, hx5, hc5, hy5, hx6, hc6, hy6, hx7, hc7, hy7, hx8, hc8, hy8, hx9, hc9, hy9, hx10, hc10, hy10, hx11, hc11, hy11, hx12, hc12, hy12, hx13, hc13, hy13, hx14, hc14, hy14, hx15, hc15, hy15, hx16, hc16, hy16, hx17, hc17, hy17, hx18, hc18, hy18, hx19, hc19, hy19, hx20, hc20, hy20, hx21, hc21, hy21, hx22, hc22, hy22, hx23, hc23, hy23, hs1, hs2, hs3, hs4, hs5, hs6, solmath_fields.koala_bear.KoalaBear.get, bind_ok]
  refine ⟨s6, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [vy0, vy1, vy2, vy3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [vy4, vy5, vy6, vy7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [vy8, vy9, vy10, vy11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h3 : k < 16
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4]; simp only [vy12, vy13, vy14, vy15]
    have hdiv : 4 * (k / 4) = 12 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  by_cases h4 : k < 20
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5]; simp only [vy16, vy17, vy18, vy19]
    have hdiv : 4 * (k / 4) = 16 := by omega
    unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp
  rw [ws6]; simp only [vy20, vy21, vy22, vy23]
  have hdiv : 4 * (k / 4) = 20 := by omega
  unfold blockN_impl; simp only [hdiv]; interval_cases k <;> simp

theorem sum_ico_expand (f : ℕ → ℕ) : ∑ k ∈ Finset.Ico 1 24, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  rw [Finset.sum_Ico_succ_top (by decide : 1 ≤ 23), Finset.sum_Ico_succ_top (by decide : 1 ≤ 22), Finset.sum_Ico_succ_top (by decide : 1 ≤ 21), Finset.sum_Ico_succ_top (by decide : 1 ≤ 20), Finset.sum_Ico_succ_top (by decide : 1 ≤ 19), Finset.sum_Ico_succ_top (by decide : 1 ≤ 18), Finset.sum_Ico_succ_top (by decide : 1 ≤ 17), Finset.sum_Ico_succ_top (by decide : 1 ≤ 16), Finset.sum_Ico_succ_top (by decide : 1 ≤ 15), Finset.sum_Ico_succ_top (by decide : 1 ≤ 14), Finset.sum_Ico_succ_top (by decide : 1 ≤ 13), Finset.sum_Ico_succ_top (by decide : 1 ≤ 12), Finset.sum_Ico_succ_top (by decide : 1 ≤ 11), Finset.sum_Ico_succ_top (by decide : 1 ≤ 10), Finset.sum_Ico_succ_top (by decide : 1 ≤ 9), Finset.sum_Ico_succ_top (by decide : 1 ≤ 8), Finset.sum_Ico_succ_top (by decide : 1 ≤ 7), Finset.sum_Ico_succ_top (by decide : 1 ≤ 6), Finset.sum_Ico_succ_top (by decide : 1 ≤ 5), Finset.sum_Ico_succ_top (by decide : 1 ≤ 4), Finset.sum_Ico_succ_top (by decide : 1 ≤ 3), Finset.sum_Ico_succ_top (by decide : 1 ≤ 2), Finset.sum_Ico_succ_top (by decide : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty, Nat.zero_add]

theorem col_to_partial_1_ok (s : Lanes) (hB : ∀ m < 6, lane s (1 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.koala_bear.w24.col_to_partial_1 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 1 % pKB + columnsN (lane s) 5 % pKB + columnsN (lane s) 9 % pKB + columnsN (lane s) 13 % pKB + columnsN (lane s) 17 % pKB + columnsN (lane s) 21 % pKB ∧
      ∀ j < 24, lane s' j = if j % 4 = 1 then columnsN (lane s) j % pKB else lane s j := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.col_to_partial_1
  obtain ⟨x0, hx0, vx0⟩ := idxK s 1#usize 1 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 5#usize 5 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 9#usize 9 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 13#usize 13 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  obtain ⟨x4, hx4, vx4⟩ := idxK s 17#usize 17 rfl (by decide)
  have B4 : x4.val < 2 ^ 40 := by rw [vx4]; exact hB 4 (by decide)
  obtain ⟨x5, hx5, vx5⟩ := idxK s 21#usize 21 rfl (by decide)
  have B5 : x5.val < 2 ^ 40 := by rw [vx5]; exact hB 5 (by decide)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, solmath_fields.koala_bear.KoalaBear.reduce, koala_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
  have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
  have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 1 % pKB := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv0 : v0.val < pKB := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 5 % pKB := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv1 : v1.val < pKB := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 9 % pKB := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv2 : v2.val < pKB := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 13 % pKB := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv3 : v3.val < pKB := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  have ha_x4 : (core.num.U64.wrapping_add x4 sum).val = x4.val + sum.val := add64 (by omega)
  set v4 : U64 := umod (core.num.U64.wrapping_add x4 sum) pU
  have hv4 : v4.val = columnsN (lane s) 17 % pKB := by
    simp only [v4, umodP_val, ha_x4]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv4 : v4.val < pKB := by rw [hv4]; exact Nat.mod_lt _ (by decide)
  have ha_x5 : (core.num.U64.wrapping_add x5 sum).val = x5.val + sum.val := add64 (by omega)
  set v5 : U64 := umod (core.num.U64.wrapping_add x5 sum) pU
  have hv5 : v5.val = columnsN (lane s) 21 % pKB := by
    simp only [v5, umodP_val, ha_x5]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv5 : v5.val < pKB := by rw [hv5]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 1#usize 1 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 5#usize 5 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 9#usize 9 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 13#usize 13 v3 rfl (by decide)
  obtain ⟨u5, hu5, wu5⟩ := updK u4 17#usize 17 v4 rfl (by decide)
  obtain ⟨u6, hu6, wu6⟩ := updK u5 21#usize 21 v5 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, hu5, hu6, bind_ok]
  refine ⟨_, u6, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    have r4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4).val = v0.val + v1.val + v2.val + v3.val + v4.val := by rw [add64 (by rw [r3]; omega), r3]
    have r5 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5).val = v0.val + v1.val + v2.val + v3.val + v4.val + v5.val := by rw [add64 (by rw [r4]; omega), r4]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5)).val = _
    rw [r5, hv0, hv1, hv2, hv3, hv4, hv5]
  · intro j hj
    rw [wu6, wu5, wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 1
    · rw [ite_eq_left hmod]
      have hj' : j = 1 ∨ j = 5 ∨ j = 9 ∨ j = 13 ∨ j = 17 ∨ j = 21 := by omega
      rcases hj' with h | h | h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3, hv4, hv5]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem col_to_partial_2_ok (s : Lanes) (hB : ∀ m < 6, lane s (2 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.koala_bear.w24.col_to_partial_2 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 2 % pKB + columnsN (lane s) 6 % pKB + columnsN (lane s) 10 % pKB + columnsN (lane s) 14 % pKB + columnsN (lane s) 18 % pKB + columnsN (lane s) 22 % pKB ∧
      ∀ j < 24, lane s' j = if j % 4 = 2 then columnsN (lane s) j % pKB else lane s j := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.col_to_partial_2
  obtain ⟨x0, hx0, vx0⟩ := idxK s 2#usize 2 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 6#usize 6 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 10#usize 10 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 14#usize 14 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  obtain ⟨x4, hx4, vx4⟩ := idxK s 18#usize 18 rfl (by decide)
  have B4 : x4.val < 2 ^ 40 := by rw [vx4]; exact hB 4 (by decide)
  obtain ⟨x5, hx5, vx5⟩ := idxK s 22#usize 22 rfl (by decide)
  have B5 : x5.val < 2 ^ 40 := by rw [vx5]; exact hB 5 (by decide)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, solmath_fields.koala_bear.KoalaBear.reduce, koala_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
  have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
  have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 2 % pKB := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv0 : v0.val < pKB := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 6 % pKB := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv1 : v1.val < pKB := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 10 % pKB := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv2 : v2.val < pKB := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 14 % pKB := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv3 : v3.val < pKB := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  have ha_x4 : (core.num.U64.wrapping_add x4 sum).val = x4.val + sum.val := add64 (by omega)
  set v4 : U64 := umod (core.num.U64.wrapping_add x4 sum) pU
  have hv4 : v4.val = columnsN (lane s) 18 % pKB := by
    simp only [v4, umodP_val, ha_x4]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv4 : v4.val < pKB := by rw [hv4]; exact Nat.mod_lt _ (by decide)
  have ha_x5 : (core.num.U64.wrapping_add x5 sum).val = x5.val + sum.val := add64 (by omega)
  set v5 : U64 := umod (core.num.U64.wrapping_add x5 sum) pU
  have hv5 : v5.val = columnsN (lane s) 22 % pKB := by
    simp only [v5, umodP_val, ha_x5]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv5 : v5.val < pKB := by rw [hv5]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 2#usize 2 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 6#usize 6 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 10#usize 10 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 14#usize 14 v3 rfl (by decide)
  obtain ⟨u5, hu5, wu5⟩ := updK u4 18#usize 18 v4 rfl (by decide)
  obtain ⟨u6, hu6, wu6⟩ := updK u5 22#usize 22 v5 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, hu5, hu6, bind_ok]
  refine ⟨_, u6, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    have r4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4).val = v0.val + v1.val + v2.val + v3.val + v4.val := by rw [add64 (by rw [r3]; omega), r3]
    have r5 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5).val = v0.val + v1.val + v2.val + v3.val + v4.val + v5.val := by rw [add64 (by rw [r4]; omega), r4]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5)).val = _
    rw [r5, hv0, hv1, hv2, hv3, hv4, hv5]
  · intro j hj
    rw [wu6, wu5, wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 2
    · rw [ite_eq_left hmod]
      have hj' : j = 2 ∨ j = 6 ∨ j = 10 ∨ j = 14 ∨ j = 18 ∨ j = 22 := by omega
      rcases hj' with h | h | h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3, hv4, hv5]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem col_to_partial_3_ok (s : Lanes) (hB : ∀ m < 6, lane s (3 + 4 * m) < 2 ^ 40) :
    ∃ r s', poseidon2.koala_bear.w24.col_to_partial_3 s = .ok (r, s') ∧
      r.val = columnsN (lane s) 3 % pKB + columnsN (lane s) 7 % pKB + columnsN (lane s) 11 % pKB + columnsN (lane s) 15 % pKB + columnsN (lane s) 19 % pKB + columnsN (lane s) 23 % pKB ∧
      ∀ j < 24, lane s' j = if j % 4 = 3 then columnsN (lane s) j % pKB else lane s j := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.col_to_partial_3
  obtain ⟨x0, hx0, vx0⟩ := idxK s 3#usize 3 rfl (by decide)
  have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 7#usize 7 rfl (by decide)
  have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB 1 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 11#usize 11 rfl (by decide)
  have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB 2 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 15#usize 15 rfl (by decide)
  have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB 3 (by decide)
  obtain ⟨x4, hx4, vx4⟩ := idxK s 19#usize 19 rfl (by decide)
  have B4 : x4.val < 2 ^ 40 := by rw [vx4]; exact hB 4 (by decide)
  obtain ⟨x5, hx5, vx5⟩ := idxK s 23#usize 23 rfl (by decide)
  have B5 : x5.val < 2 ^ 40 := by rw [vx5]; exact hB 5 (by decide)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, solmath_fields.koala_bear.KoalaBear.reduce, koala_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
  have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
  have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum).val = x0.val + sum.val := add64 (by omega)
  set v0 : U64 := umod (core.num.U64.wrapping_add x0 sum) pU
  have hv0 : v0.val = columnsN (lane s) 3 % pKB := by
    simp only [v0, umodP_val, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv0 : v0.val < pKB := by rw [hv0]; exact Nat.mod_lt _ (by decide)
  have ha_x1 : (core.num.U64.wrapping_add x1 sum).val = x1.val + sum.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum) pU
  have hv1 : v1.val = columnsN (lane s) 7 % pKB := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv1 : v1.val < pKB := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum).val = x2.val + sum.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum) pU
  have hv2 : v2.val = columnsN (lane s) 11 % pKB := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv2 : v2.val < pKB := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum).val = x3.val + sum.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum) pU
  have hv3 : v3.val = columnsN (lane s) 15 % pKB := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv3 : v3.val < pKB := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  have ha_x4 : (core.num.U64.wrapping_add x4 sum).val = x4.val + sum.val := add64 (by omega)
  set v4 : U64 := umod (core.num.U64.wrapping_add x4 sum) pU
  have hv4 : v4.val = columnsN (lane s) 19 % pKB := by
    simp only [v4, umodP_val, ha_x4]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv4 : v4.val < pKB := by rw [hv4]; exact Nat.mod_lt _ (by decide)
  have ha_x5 : (core.num.U64.wrapping_add x5 sum).val = x5.val + sum.val := add64 (by omega)
  set v5 : U64 := umod (core.num.U64.wrapping_add x5 sum) pU
  have hv5 : v5.val = columnsN (lane s) 23 % pKB := by
    simp only [v5, umodP_val, ha_x5]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv5 : v5.val < pKB := by rw [hv5]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 3#usize 3 v0 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 7#usize 7 v1 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 11#usize 11 v2 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 15#usize 15 v3 rfl (by decide)
  obtain ⟨u5, hu5, wu5⟩ := updK u4 19#usize 19 v4 rfl (by decide)
  obtain ⟨u6, hu6, wu6⟩ := updK u5 23#usize 23 v5 rfl (by decide)
  simp only [hu1, hu2, hu3, hu4, hu5, hu6, bind_ok]
  refine ⟨_, u6, rfl, ?_, ?_⟩
  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)
    have r2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2).val = v0.val + v1.val + v2.val := by rw [add64 (by rw [r1]; omega), r1]
    have r3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3).val = v0.val + v1.val + v2.val + v3.val := by rw [add64 (by rw [r2]; omega), r2]
    have r4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4).val = v0.val + v1.val + v2.val + v3.val + v4.val := by rw [add64 (by rw [r3]; omega), r3]
    have r5 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5).val = v0.val + v1.val + v2.val + v3.val + v4.val + v5.val := by rw [add64 (by rw [r4]; omega), r4]
    change ((core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v0 v1) v2) v3) v4) v5)).val = _
    rw [r5, hv0, hv1, hv2, hv3, hv4, hv5]
  · intro j hj
    rw [wu6, wu5, wu4, wu3, wu2, wu1]
    by_cases hmod : j % 4 = 3
    · rw [ite_eq_left hmod]
      have hj' : j = 3 ∨ j = 7 ∨ j = 11 ∨ j = 15 ∨ j = 19 ∨ j = 23 := by omega
      rcases hj' with h | h | h | h | h | h <;> subst h <;> simp [hv0, hv1, hv2, hv3, hv4, hv5]
    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega

theorem cols_to_partial_ok (s : Lanes) (hB : ∀ k < 24, lane s k < 7 * pKB) :
    ∃ s0 rest s', poseidon2.koala_bear.w24.cols_to_partial s = .ok ((s0, rest), s') ∧
      s0.val = columnsN (lane s) 0 ∧
      (∀ k, 1 ≤ k → k < 24 → lane s' k = columnsN (lane s) k % pKB) ∧
      rest.val = ∑ k ∈ Finset.Ico 1 24, lane s' k := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.cols_to_partial
  obtain ⟨x0, hx0, vx0⟩ := idxK s 0#usize 0 rfl (by decide)
  have B0 : x0.val < 7 * pKB := by rw [vx0]; exact hB 0 (by decide)
  obtain ⟨x1, hx1, vx1⟩ := idxK s 4#usize 4 rfl (by decide)
  have B1 : x1.val < 7 * pKB := by rw [vx1]; exact hB 4 (by decide)
  obtain ⟨x2, hx2, vx2⟩ := idxK s 8#usize 8 rfl (by decide)
  have B2 : x2.val < 7 * pKB := by rw [vx2]; exact hB 8 (by decide)
  obtain ⟨x3, hx3, vx3⟩ := idxK s 12#usize 12 rfl (by decide)
  have B3 : x3.val < 7 * pKB := by rw [vx3]; exact hB 12 (by decide)
  obtain ⟨x4, hx4, vx4⟩ := idxK s 16#usize 16 rfl (by decide)
  have B4 : x4.val < 7 * pKB := by rw [vx4]; exact hB 16 (by decide)
  obtain ⟨x5, hx5, vx5⟩ := idxK s 20#usize 20 rfl (by decide)
  have B5 : x5.val < 7 * pKB := by rw [vx5]; exact hB 20 (by decide)
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, solmath_fields.koala_bear.KoalaBear.reduce, koala_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
  have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
  have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
  have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
  have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
  generalize core.num.U64.wrapping_add q4 x5 = sum0 at t5 ⊢
  have ha_x0 : (core.num.U64.wrapping_add x0 sum0).val = x0.val + sum0.val := add64 (by omega)
  set s0 : U64 := core.num.U64.wrapping_add x0 sum0
  have hs0 : s0.val = columnsN (lane s) 0 := by
    simp only [s0, ha_x0]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; omega
  have ha_x1 : (core.num.U64.wrapping_add x1 sum0).val = x1.val + sum0.val := add64 (by omega)
  set v1 : U64 := umod (core.num.U64.wrapping_add x1 sum0) pU
  have hv1 : v1.val = columnsN (lane s) 4 % pKB := by
    simp only [v1, umodP_val, ha_x1]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv1 : v1.val < pKB := by rw [hv1]; exact Nat.mod_lt _ (by decide)
  have ha_x2 : (core.num.U64.wrapping_add x2 sum0).val = x2.val + sum0.val := add64 (by omega)
  set v2 : U64 := umod (core.num.U64.wrapping_add x2 sum0) pU
  have hv2 : v2.val = columnsN (lane s) 8 % pKB := by
    simp only [v2, umodP_val, ha_x2]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv2 : v2.val < pKB := by rw [hv2]; exact Nat.mod_lt _ (by decide)
  have ha_x3 : (core.num.U64.wrapping_add x3 sum0).val = x3.val + sum0.val := add64 (by omega)
  set v3 : U64 := umod (core.num.U64.wrapping_add x3 sum0) pU
  have hv3 : v3.val = columnsN (lane s) 12 % pKB := by
    simp only [v3, umodP_val, ha_x3]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv3 : v3.val < pKB := by rw [hv3]; exact Nat.mod_lt _ (by decide)
  have ha_x4 : (core.num.U64.wrapping_add x4 sum0).val = x4.val + sum0.val := add64 (by omega)
  set v4 : U64 := umod (core.num.U64.wrapping_add x4 sum0) pU
  have hv4 : v4.val = columnsN (lane s) 16 % pKB := by
    simp only [v4, umodP_val, ha_x4]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv4 : v4.val < pKB := by rw [hv4]; exact Nat.mod_lt _ (by decide)
  have ha_x5 : (core.num.U64.wrapping_add x5 sum0).val = x5.val + sum0.val := add64 (by omega)
  set v5 : U64 := umod (core.num.U64.wrapping_add x5 sum0) pU
  have hv5 : v5.val = columnsN (lane s) 20 % pKB := by
    simp only [v5, umodP_val, ha_x5]; unfold columnsN; simp only [← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5]; congr 1; omega
  have Bv5 : v5.val < pKB := by rw [hv5]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u1, hu1, wu1⟩ := updK s 4#usize 4 v1 rfl (by decide)
  obtain ⟨u2, hu2, wu2⟩ := updK u1 8#usize 8 v2 rfl (by decide)
  obtain ⟨u3, hu3, wu3⟩ := updK u2 12#usize 12 v3 rfl (by decide)
  obtain ⟨u4, hu4, wu4⟩ := updK u3 16#usize 16 v4 rfl (by decide)
  obtain ⟨u5, hu5, wu5⟩ := updK u4 20#usize 20 v5 rfl (by decide)
  set rest0 : U64 := (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3) v4) v5)
  have hrest0 : rest0.val = v1.val + v2.val + v3.val + v4.val + v5.val := by
    simp only [rest0]
    have rr2 : (core.num.U64.wrapping_add v1 v2).val = v1.val + v2.val := add64 (by omega)
    have rr3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3).val = v1.val + v2.val + v3.val := by rw [add64 (by rw [rr2]; omega), rr2]
    have rr4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3) v4).val = v1.val + v2.val + v3.val + v4.val := by rw [add64 (by rw [rr3]; omega), rr3]
    have rr5 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add v1 v2) v3) v4) v5).val = v1.val + v2.val + v3.val + v4.val + v5.val := by rw [add64 (by rw [rr4]; omega), rr4]
    exact rr5
  have hB_u : ∀ c : ℕ, 1 ≤ c → c < 4 → ∀ m < 6, lane u5 (c + 4 * m) = lane s (c + 4 * m) := by
    intro c hc1 hc4 m hm; rw [wu5, wu4, wu3, wu2, wu1]; split_ifs <;> first | rfl | omega
  have hcol_eq : ∀ (u : Lanes) (c : ℕ), c < 4 → (∀ j < 24, j % 4 = c → lane u j = lane s j) →
      ∀ j < 24, j % 4 = c → columnsN (lane u) j = columnsN (lane s) j := by
    intro u c hc hu j hj hm; unfold columnsN; rw [hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega), hu _ (by omega) (by omega)]
  obtain ⟨r1, s4, hc1, vr1, ws4⟩ := col_to_partial_1_ok u5 (fun m hm => by rw [hB_u 1 (by decide) (by decide) m hm]; have := hB (1 + 4 * m) (by omega); omega)
  obtain ⟨r2, s5, hc2, vr2, ws5⟩ := col_to_partial_2_ok s4 (fun m hm => by rw [ws4 _ (by omega), ite_eq_right (by omega), hB_u 2 (by decide) (by decide) m hm]; have := hB (2 + 4 * m) (by omega); omega)
  obtain ⟨r3, s6, hc3, vr3, ws6⟩ := col_to_partial_3_ok s5 (fun m hm => by rw [ws5 _ (by omega), ite_eq_right (by omega), ws4 _ (by omega), ite_eq_right (by omega), hB_u 3 (by decide) (by decide) m hm]; have := hB (3 + 4 * m) (by omega); omega)
  have hce1 : ∀ j < 24, j % 4 = 1 → columnsN (lane u5) j = columnsN (lane s) j := hcol_eq u5 1 (by decide) (fun j hj hm => by rw [wu5, wu4, wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  have hce2 : ∀ j < 24, j % 4 = 2 → columnsN (lane s4) j = columnsN (lane s) j := hcol_eq s4 2 (by decide) (fun j hj hm => by rw [ws4 j hj, ite_eq_right (by omega), wu5, wu4, wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  have hce3 : ∀ j < 24, j % 4 = 3 → columnsN (lane s5) j = columnsN (lane s) j := hcol_eq s5 3 (by decide) (fun j hj hm => by rw [ws5 j hj, ite_eq_right (by omega), ws4 j hj, ite_eq_right (by omega), wu5, wu4, wu3, wu2, wu1]; split_ifs <;> first | rfl | omega)
  rw [hce1 1 (by decide) (by decide), hce1 5 (by decide) (by decide), hce1 9 (by decide) (by decide), hce1 13 (by decide) (by decide), hce1 17 (by decide) (by decide), hce1 21 (by decide) (by decide)] at vr1
  rw [hce2 2 (by decide) (by decide), hce2 6 (by decide) (by decide), hce2 10 (by decide) (by decide), hce2 14 (by decide) (by decide), hce2 18 (by decide) (by decide), hce2 22 (by decide) (by decide)] at vr2
  rw [hce3 3 (by decide) (by decide), hce3 7 (by decide) (by decide), hce3 11 (by decide) (by decide), hce3 15 (by decide) (by decide), hce3 19 (by decide) (by decide), hce3 23 (by decide) (by decide)] at vr3
  have hlanes : ∀ k, 1 ≤ k → k < 24 → lane s6 k = columnsN (lane s) k % pKB := by
    intro k hk1 hkW; rw [ws6 k hkW]
    by_cases m3 : k % 4 = 3
    · rw [ite_eq_left m3, hce3 k hkW m3]
    · rw [ite_eq_right m3, ws5 k hkW]; by_cases m2 : k % 4 = 2
      · rw [ite_eq_left m2, hce2 k hkW m2]
      · rw [ite_eq_right m2, ws4 k hkW]; by_cases m1 : k % 4 = 1
        · rw [ite_eq_left m1, hce1 k hkW m1]
        · rw [ite_eq_right m1, wu5, wu4, wu3, wu2, wu1]
          have hk0 : k = 4 ∨ k = 8 ∨ k = 12 ∨ k = 16 ∨ k = 20 := by omega
          rcases hk0 with h | h | h | h | h <;> subst h <;> simp [hv1, hv2, hv3, hv4, hv5]
  simp only [hu1, hu2, hu3, hu4, hu5, bind_ok]; rw [hc1, bind_ok_pair, hc2, bind_ok_pair, hc3, bind_ok_pair]
  refine ⟨s0, _, s6, rfl, hs0, hlanes, ?_⟩
  have Br1 : r1.val < 6 * pKB := by rw [vr1]; have := Nat.mod_lt (columnsN (lane s) 1) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 5) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 9) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 13) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 17) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 21) (by decide : 0 < pKB); omega
  have Br2 : r2.val < 6 * pKB := by rw [vr2]; have := Nat.mod_lt (columnsN (lane s) 2) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 6) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 10) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 14) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 18) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 22) (by decide : 0 < pKB); omega
  have Br3 : r3.val < 6 * pKB := by rw [vr3]; have := Nat.mod_lt (columnsN (lane s) 3) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 7) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 11) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 15) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 19) (by decide : 0 < pKB); have := Nat.mod_lt (columnsN (lane s) 23) (by decide : 0 < pKB); omega
  have ha1 : (core.num.U64.wrapping_add rest0 r1).val = rest0.val + r1.val := add64 (by omega)
  have ha2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2).val = rest0.val + r1.val + r2.val := by rw [add64 (by rw [ha1]; omega), ha1]
  have ha3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2) r3).val = rest0.val + r1.val + r2.val + r3.val := by rw [add64 (by rw [ha2]; omega), ha2]
  change (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2) r3).val = _
  rw [ha3, hrest0, hv1, hv2, hv3, hv4, hv5, vr1, vr2, vr3]
  rw [sum_ico_expand (lane s6)]
  simp only [hlanes 1 (by decide) (by decide), hlanes 2 (by decide) (by decide), hlanes 3 (by decide) (by decide), hlanes 4 (by decide) (by decide), hlanes 5 (by decide) (by decide), hlanes 6 (by decide) (by decide), hlanes 7 (by decide) (by decide), hlanes 8 (by decide) (by decide), hlanes 9 (by decide) (by decide), hlanes 10 (by decide) (by decide), hlanes 11 (by decide) (by decide), hlanes 12 (by decide) (by decide), hlanes 13 (by decide) (by decide), hlanes 14 (by decide) (by decide), hlanes 15 (by decide) (by decide), hlanes 16 (by decide) (by decide), hlanes 17 (by decide) (by decide), hlanes 18 (by decide) (by decide), hlanes 19 (by decide) (by decide), hlanes 20 (by decide) (by decide), hlanes 21 (by decide) (by decide), hlanes 22 (by decide) (by decide), hlanes 23 (by decide) (by decide)]
  omega

theorem partial_lane_ok (s : Lanes) (i : Usize) (sum rest : U64)
    (hi : i.val < 24) (hs : lane s i.val < pKB) (hsum : sum.val < 24 * pKB) (hrest : rest.val < 24 * pKB) :
    ∃ rest' s', poseidon2.koala_bear.w24.partial_lane s i sum rest = .ok (rest', s') ∧
      rest'.val = rest.val + (sum.val + lane s i.val * dg i.val) % pKB ∧
      ∀ k, lane s' k = if k = i.val then (sum.val + lane s i.val * dg i.val) % pKB else lane s k := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.partial_lane
  obtain ⟨x, hx, vx⟩ := idx s i hi
  have hd := index_ok_impl poseidon2.koala_bear.w24.DIAG i hi
  have vd : (poseidon2.koala_bear.w24.DIAG.val[i.val]'(by have := poseidon2.koala_bear.w24.DIAG.property; have h2 : (24#usize).val = 24 := rfl; omega)).val = dg i.val := by
    unfold dg; rw [List.getD_eq_getElem]
  simp only [hx, hd, p64_ok, remP, lift, bind_ok]
  generalize (poseidon2.koala_bear.w24.DIAG.val[i.val]'_) = d at vd ⊢
  have Bx : x.val < 2 ^ 31 := by rw [vx]; exact lt_trans hs (by decide)
  have Bd : d.val < 2 ^ 32 := u32_lt d
  have Bp : x.val * d.val < 2 ^ 63 := lt_of_lt_of_le (Nat.mul_lt_mul'' Bx Bd) (by decide)
  have hmul : (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)).val = lane s i.val * dg i.val := by
    rw [mul64 (by rw [cast64]; omega), cast64, vx, vd]
  rw [vx, vd] at Bp
  set v : U64 := umod (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d))) pU
  have hv : v.val = (sum.val + lane s i.val * dg i.val) % pKB := by
    simp only [v, umodP_val]; rw [add64 (by rw [hmul]; omega), hmul]
  have Bv : v.val < pKB := by rw [hv]; exact Nat.mod_lt _ (by decide)
  obtain ⟨s', hupd, ws'⟩ := upd s i v hi
  simp only [hupd, bind_ok]
  refine ⟨core.num.U64.wrapping_add rest v, s', rfl, ?_, fun k => ?_⟩
  · rw [add64 (by omega), hv]
  · rw [ws', hv]

theorem partial_lane_okK (s : Lanes) (i : Usize) (k : ℕ) (sum rest : U64)
    (hk : i.val = k) (hi : k < 24) (hs : lane s k < pKB) (hsum : sum.val < 24 * pKB) (hrest : rest.val < 24 * pKB) :
    ∃ rest' s', poseidon2.koala_bear.w24.partial_lane s i sum rest = .ok (rest', s') ∧
      rest'.val = rest.val + (sum.val + lane s k * dg k) % pKB ∧
      ∀ j, lane s' j = if j = k then (sum.val + lane s k * dg k) % pKB else lane s j := by
  obtain ⟨r', s', hok, vr', ws'⟩ := partial_lane_ok s i sum rest (by omega) (by rw [hk]; exact hs) hsum hrest
  exact ⟨r', s', hok, by rw [vr', hk], fun j => by rw [ws' j, hk]⟩

theorem partial_lanes_lo_ok (s : Lanes) (sum : U64)
    (hB : ∀ k, 1 ≤ k → k < 9 → lane s k < pKB) (hsum : sum.val < 24 * pKB) :
    ∃ acc s', poseidon2.koala_bear.w24.partial_lanes_lo s sum = .ok (acc, s') ∧
      acc.val = (sum.val + lane s 1 * dg 1) % pKB + (sum.val + lane s 2 * dg 2) % pKB + (sum.val + lane s 3 * dg 3) % pKB + (sum.val + lane s 4 * dg 4) % pKB + (sum.val + lane s 5 * dg 5) % pKB + (sum.val + lane s 6 * dg 6) % pKB + (sum.val + lane s 7 * dg 7) % pKB + (sum.val + lane s 8 * dg 8) % pKB ∧
      ∀ k, lane s' k = if 1 ≤ k ∧ k < 9 then (sum.val + lane s k * dg k) % pKB else lane s k := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.partial_lanes_lo
  obtain ⟨r1, s1, hp1, vr1, ws1⟩ := partial_lane_okK s 1#usize 1 sum 0#u64 rfl (by decide) (hB 1 (by decide) (by decide)) hsum (by change (0 : ℕ) < 24 * pKB; omega)
  obtain ⟨r2, s2, hp2, vr2, ws2⟩ := partial_lane_okK s1 2#usize 2 sum r1 rfl (by decide) (by rw [ws1]; simp; exact hB 2 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); omega)
  have eq2 : lane s1 2 = lane s 2 := by rw [ws1]; simp
  rw [eq2] at vr2 ws2
  obtain ⟨r3, s3, hp3, vr3, ws3⟩ := partial_lane_okK s2 3#usize 3 sum r2 rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 3 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); omega)
  have eq3 : lane s2 3 = lane s 3 := by rw [ws2, ws1]; simp
  rw [eq3] at vr3 ws3
  obtain ⟨r4, s4, hp4, vr4, ws4⟩ := partial_lane_okK s3 4#usize 4 sum r3 rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 4 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); omega)
  have eq4 : lane s3 4 = lane s 4 := by rw [ws3, ws2, ws1]; simp
  rw [eq4] at vr4 ws4
  obtain ⟨r5, s5, hp5, vr5, ws5⟩ := partial_lane_okK s4 5#usize 5 sum r4 rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 5 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); omega)
  have eq5 : lane s4 5 = lane s 5 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq5] at vr5 ws5
  obtain ⟨r6, s6, hp6, vr6, ws6⟩ := partial_lane_okK s5 6#usize 6 sum r5 rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 6 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); omega)
  have eq6 : lane s5 6 = lane s 6 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq6] at vr6 ws6
  obtain ⟨r7, s7, hp7, vr7, ws7⟩ := partial_lane_okK s6 7#usize 7 sum r6 rfl (by decide) (by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 7 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); omega)
  have eq7 : lane s6 7 = lane s 7 := by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq7] at vr7 ws7
  obtain ⟨r8, s8, hp8, vr8, ws8⟩ := partial_lane_okK s7 8#usize 8 sum r7 rfl (by decide) (by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 8 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < pKB); omega)
  have eq8 : lane s7 8 = lane s 8 := by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq8] at vr8 ws8
  rw [hp1, bind_ok_pair, hp2, bind_ok_pair, hp3, bind_ok_pair, hp4, bind_ok_pair, hp5, bind_ok_pair, hp6, bind_ok_pair, hp7, bind_ok_pair, hp8]
  refine ⟨r8, s8, rfl, ?_, ?_⟩
  · have h0 : (0#u64).val = 0 := rfl; rw [vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; omega
  · intro k
    by_cases h : 1 ≤ k ∧ k < 9
    · rw [ite_eq_left h]; rcases h with ⟨h1, h2⟩; interval_cases k <;> (rw [ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp)
    · rw [ite_eq_right h, ws8, ite_eq_right (by omega), ws7, ite_eq_right (by omega), ws6, ite_eq_right (by omega), ws5, ite_eq_right (by omega), ws4, ite_eq_right (by omega), ws3, ite_eq_right (by omega), ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]

theorem partial_lanes_mid_ok (s : Lanes) (sum : U64)
    (hB : ∀ k, 9 ≤ k → k < 17 → lane s k < pKB) (hsum : sum.val < 24 * pKB) :
    ∃ acc s', poseidon2.koala_bear.w24.partial_lanes_mid s sum = .ok (acc, s') ∧
      acc.val = (sum.val + lane s 9 * dg 9) % pKB + (sum.val + lane s 10 * dg 10) % pKB + (sum.val + lane s 11 * dg 11) % pKB + (sum.val + lane s 12 * dg 12) % pKB + (sum.val + lane s 13 * dg 13) % pKB + (sum.val + lane s 14 * dg 14) % pKB + (sum.val + lane s 15 * dg 15) % pKB + (sum.val + lane s 16 * dg 16) % pKB ∧
      ∀ k, lane s' k = if 9 ≤ k ∧ k < 17 then (sum.val + lane s k * dg k) % pKB else lane s k := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.partial_lanes_mid
  obtain ⟨r1, s1, hp1, vr1, ws1⟩ := partial_lane_okK s 9#usize 9 sum 0#u64 rfl (by decide) (hB 9 (by decide) (by decide)) hsum (by change (0 : ℕ) < 24 * pKB; omega)
  obtain ⟨r2, s2, hp2, vr2, ws2⟩ := partial_lane_okK s1 10#usize 10 sum r1 rfl (by decide) (by rw [ws1]; simp; exact hB 10 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); omega)
  have eq2 : lane s1 10 = lane s 10 := by rw [ws1]; simp
  rw [eq2] at vr2 ws2
  obtain ⟨r3, s3, hp3, vr3, ws3⟩ := partial_lane_okK s2 11#usize 11 sum r2 rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 11 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); omega)
  have eq3 : lane s2 11 = lane s 11 := by rw [ws2, ws1]; simp
  rw [eq3] at vr3 ws3
  obtain ⟨r4, s4, hp4, vr4, ws4⟩ := partial_lane_okK s3 12#usize 12 sum r3 rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 12 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < pKB); omega)
  have eq4 : lane s3 12 = lane s 12 := by rw [ws3, ws2, ws1]; simp
  rw [eq4] at vr4 ws4
  obtain ⟨r5, s5, hp5, vr5, ws5⟩ := partial_lane_okK s4 13#usize 13 sum r4 rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 13 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < pKB); omega)
  have eq5 : lane s4 13 = lane s 13 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq5] at vr5 ws5
  obtain ⟨r6, s6, hp6, vr6, ws6⟩ := partial_lane_okK s5 14#usize 14 sum r5 rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 14 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < pKB); omega)
  have eq6 : lane s5 14 = lane s 14 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq6] at vr6 ws6
  obtain ⟨r7, s7, hp7, vr7, ws7⟩ := partial_lane_okK s6 15#usize 15 sum r6 rfl (by decide) (by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 15 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 14 * dg 14) (by decide : 0 < pKB); omega)
  have eq7 : lane s6 15 = lane s 15 := by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq7] at vr7 ws7
  obtain ⟨r8, s8, hp8, vr8, ws8⟩ := partial_lane_okK s7 16#usize 16 sum r7 rfl (by decide) (by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 16 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 14 * dg 14) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 15 * dg 15) (by decide : 0 < pKB); omega)
  have eq8 : lane s7 16 = lane s 16 := by rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq8] at vr8 ws8
  rw [hp1, bind_ok_pair, hp2, bind_ok_pair, hp3, bind_ok_pair, hp4, bind_ok_pair, hp5, bind_ok_pair, hp6, bind_ok_pair, hp7, bind_ok_pair, hp8]
  refine ⟨r8, s8, rfl, ?_, ?_⟩
  · have h0 : (0#u64).val = 0 := rfl; rw [vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; omega
  · intro k
    by_cases h : 9 ≤ k ∧ k < 17
    · rw [ite_eq_left h]; rcases h with ⟨h1, h2⟩; interval_cases k <;> (rw [ws8, ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp)
    · rw [ite_eq_right h, ws8, ite_eq_right (by omega), ws7, ite_eq_right (by omega), ws6, ite_eq_right (by omega), ws5, ite_eq_right (by omega), ws4, ite_eq_right (by omega), ws3, ite_eq_right (by omega), ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]

theorem partial_lanes_hi_ok (s : Lanes) (sum : U64)
    (hB : ∀ k, 17 ≤ k → k < 24 → lane s k < pKB) (hsum : sum.val < 24 * pKB) :
    ∃ acc s', poseidon2.koala_bear.w24.partial_lanes_hi s sum = .ok (acc, s') ∧
      acc.val = (sum.val + lane s 17 * dg 17) % pKB + (sum.val + lane s 18 * dg 18) % pKB + (sum.val + lane s 19 * dg 19) % pKB + (sum.val + lane s 20 * dg 20) % pKB + (sum.val + lane s 21 * dg 21) % pKB + (sum.val + lane s 22 * dg 22) % pKB + (sum.val + lane s 23 * dg 23) % pKB ∧
      ∀ k, lane s' k = if 17 ≤ k ∧ k < 24 then (sum.val + lane s k * dg k) % pKB else lane s k := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.partial_lanes_hi
  obtain ⟨r1, s1, hp1, vr1, ws1⟩ := partial_lane_okK s 17#usize 17 sum 0#u64 rfl (by decide) (hB 17 (by decide) (by decide)) hsum (by change (0 : ℕ) < 24 * pKB; omega)
  obtain ⟨r2, s2, hp2, vr2, ws2⟩ := partial_lane_okK s1 18#usize 18 sum r1 rfl (by decide) (by rw [ws1]; simp; exact hB 18 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < pKB); omega)
  have eq2 : lane s1 18 = lane s 18 := by rw [ws1]; simp
  rw [eq2] at vr2 ws2
  obtain ⟨r3, s3, hp3, vr3, ws3⟩ := partial_lane_okK s2 19#usize 19 sum r2 rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 19 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < pKB); omega)
  have eq3 : lane s2 19 = lane s 19 := by rw [ws2, ws1]; simp
  rw [eq3] at vr3 ws3
  obtain ⟨r4, s4, hp4, vr4, ws4⟩ := partial_lane_okK s3 20#usize 20 sum r3 rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 20 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 19 * dg 19) (by decide : 0 < pKB); omega)
  have eq4 : lane s3 20 = lane s 20 := by rw [ws3, ws2, ws1]; simp
  rw [eq4] at vr4 ws4
  obtain ⟨r5, s5, hp5, vr5, ws5⟩ := partial_lane_okK s4 21#usize 21 sum r4 rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 21 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 19 * dg 19) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 20 * dg 20) (by decide : 0 < pKB); omega)
  have eq5 : lane s4 21 = lane s 21 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq5] at vr5 ws5
  obtain ⟨r6, s6, hp6, vr6, ws6⟩ := partial_lane_okK s5 22#usize 22 sum r5 rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 22 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 19 * dg 19) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 20 * dg 20) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 21 * dg 21) (by decide : 0 < pKB); omega)
  have eq6 : lane s5 22 = lane s 22 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq6] at vr6 ws6
  obtain ⟨r7, s7, hp7, vr7, ws7⟩ := partial_lane_okK s6 23#usize 23 sum r6 rfl (by decide) (by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp; exact hB 23 (by decide) (by decide)) hsum (by have h0 : (0#u64).val = 0 := rfl; rw [vr6, vr5, vr4, vr3, vr2, vr1, h0]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 19 * dg 19) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 20 * dg 20) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 21 * dg 21) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 22 * dg 22) (by decide : 0 < pKB); omega)
  have eq7 : lane s6 23 = lane s 23 := by rw [ws6, ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq7] at vr7 ws7
  rw [hp1, bind_ok_pair, hp2, bind_ok_pair, hp3, bind_ok_pair, hp4, bind_ok_pair, hp5, bind_ok_pair, hp6, bind_ok_pair, hp7]
  refine ⟨r7, s7, rfl, ?_, ?_⟩
  · have h0 : (0#u64).val = 0 := rfl; rw [vr7, vr6, vr5, vr4, vr3, vr2, vr1, h0]; omega
  · intro k
    by_cases h : 17 ≤ k ∧ k < 24
    · rw [ite_eq_left h]; rcases h with ⟨h1, h2⟩; interval_cases k <;> (rw [ws7, ws6, ws5, ws4, ws3, ws2, ws1]; simp)
    · rw [ite_eq_right h, ws7, ite_eq_right (by omega), ws6, ite_eq_right (by omega), ws5, ite_eq_right (by omega), ws4, ite_eq_right (by omega), ws3, ite_eq_right (by omega), ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]

theorem partial_step_ok (s : Lanes) (s0 rest : U64) (rc : U32)
    (hs0 : s0.val < 2 ^ 40) (hB : ∀ k, 1 ≤ k → k < 24 → lane s k < pKB)
    (hrest : rest.val = ∑ k ∈ Finset.Ico 1 24, lane s k) :
    let x0 := ((s0.val + rc.val) % pKB) ^ 3 % pKB
    let S := rest.val + x0
    ∃ next_s0 next_rest s', poseidon2.koala_bear.w24.partial_step s s0 rest rc = .ok ((next_s0, next_rest), s') ∧
      next_s0.val = rest.val + pKB - x0 ∧
      (∀ k, 1 ≤ k → k < 24 → lane s' k = (S + lane s k * dg k) % pKB) ∧
      next_rest.val = ∑ k ∈ Finset.Ico 1 24, lane s' k := by
  intro x0 S
  have hp : pKB = 2130706433 := rfl
  have Brc : rc.val < 2 ^ 32 := u32_lt rc
  have hrest_lt : rest.val < 23 * pKB := by
    rw [hrest, sum_ico_expand]
    have := hB 1 (by decide) (by decide); have := hB 2 (by decide) (by decide); have := hB 3 (by decide) (by decide); have := hB 4 (by decide) (by decide); have := hB 5 (by decide) (by decide); have := hB 6 (by decide) (by decide); have := hB 7 (by decide) (by decide); have := hB 8 (by decide) (by decide); have := hB 9 (by decide) (by decide); have := hB 10 (by decide) (by decide); have := hB 11 (by decide) (by decide); have := hB 12 (by decide) (by decide); have := hB 13 (by decide) (by decide); have := hB 14 (by decide) (by decide); have := hB 15 (by decide) (by decide); have := hB 16 (by decide) (by decide); have := hB 17 (by decide) (by decide); have := hB 18 (by decide) (by decide); have := hB 19 (by decide) (by decide); have := hB 20 (by decide) (by decide); have := hB 21 (by decide) (by decide); have := hB 22 (by decide) (by decide); have := hB 23 (by decide) (by decide); omega
  unfold poseidon2.koala_bear.w24.partial_step
  simp only [p64_ok, remP, lift, bind_ok]
  obtain ⟨ux0, hx0, vx0⟩ := sbox_umod_ok s0 rc hs0
  rw [hx0, bind_ok]
  change ux0.val = x0 at vx0
  have Bx0 : ux0.val < pKB := by rw [vx0]; exact Nat.mod_lt _ (by decide)
  set sum : U64 := core.num.U64.wrapping_add rest ux0
  have hsum : sum.val = S := by simp only [sum, S]; rw [add64 (by omega), vx0]
  have Bsum : sum.val < 24 * pKB := by rw [hsum]; omega
  have hns0 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest pU) ux0).val = rest.val + pKB - x0 := by
    have ha : (core.num.U64.wrapping_add rest pU).val = rest.val + pKB := by rw [add64 (by rw [p64_val]; omega), p64_val]
    rw [sub64 (by rw [ha]; omega), ha, vx0]
  obtain ⟨r1, s1, hlo, vr1, ws1⟩ := partial_lanes_lo_ok s sum (fun k h1 h2 => hB k h1 (by omega)) Bsum
  obtain ⟨r2, s2, hmid, vr2, ws2⟩ := partial_lanes_mid_ok s1 sum (fun k h1 h2 => by rw [ws1, ite_eq_right (by omega)]; exact hB k (by omega) (by omega)) Bsum
  obtain ⟨r3, s3, hhi, vr3, ws3⟩ := partial_lanes_hi_ok s2 sum (fun k h1 h2 => by rw [ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]; exact hB k (by omega) h2) Bsum
  rw [hlo, bind_ok_pair, hmid, bind_ok_pair, hhi, bind_ok_pair]
  have e_mid : ∀ k, 9 ≤ k → k < 17 → lane s1 k = lane s k := fun k h1 h2 => by rw [ws1, ite_eq_right (by omega)]
  have e_hi : ∀ k, 17 ≤ k → k < 24 → lane s2 k = lane s k := fun k h1 h2 => by rw [ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]
  rw [e_mid 9 (by decide) (by decide), e_mid 10 (by decide) (by decide), e_mid 11 (by decide) (by decide), e_mid 12 (by decide) (by decide), e_mid 13 (by decide) (by decide), e_mid 14 (by decide) (by decide), e_mid 15 (by decide) (by decide), e_mid 16 (by decide) (by decide)] at vr2
  rw [e_hi 17 (by decide) (by decide), e_hi 18 (by decide) (by decide), e_hi 19 (by decide) (by decide), e_hi 20 (by decide) (by decide), e_hi 21 (by decide) (by decide), e_hi 22 (by decide) (by decide), e_hi 23 (by decide) (by decide)] at vr3
  have Br1 : r1.val < 8 * pKB := by rw [vr1]; have := Nat.mod_lt (sum.val + lane s 1 * dg 1) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 2 * dg 2) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 3 * dg 3) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 4 * dg 4) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 5 * dg 5) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 6 * dg 6) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 7 * dg 7) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 8 * dg 8) (by decide : 0 < pKB); omega
  have Br2 : r2.val < 8 * pKB := by rw [vr2]; have := Nat.mod_lt (sum.val + lane s 9 * dg 9) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 10 * dg 10) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 11 * dg 11) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 12 * dg 12) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 13 * dg 13) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 14 * dg 14) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 15 * dg 15) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 16 * dg 16) (by decide : 0 < pKB); omega
  have Br3 : r3.val < 7 * pKB := by rw [vr3]; have := Nat.mod_lt (sum.val + lane s 17 * dg 17) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 18 * dg 18) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 19 * dg 19) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 20 * dg 20) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 21 * dg 21) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 22 * dg 22) (by decide : 0 < pKB); have := Nat.mod_lt (sum.val + lane s 23 * dg 23) (by decide : 0 < pKB); omega
  have hlanes : ∀ k, 1 ≤ k → k < 24 → lane s3 k = (S + lane s k * dg k) % pKB := by
    intro k hk1 hk24; rw [ws3]
    by_cases h3 : 17 ≤ k ∧ k < 24
    · rw [ite_eq_left h3, e_hi k h3.1 h3.2, hsum]
    · rw [ite_eq_right h3, ws2]; by_cases h2 : 9 ≤ k ∧ k < 17
      · rw [ite_eq_left h2, e_mid k h2.1 h2.2, hsum]
      · rw [ite_eq_right h2, ws1, ite_eq_left (by omega), hsum]
  refine ⟨_, _, s3, rfl, hns0, hlanes, ?_⟩
  have ha1 : (core.num.U64.wrapping_add r1 r2).val = r1.val + r2.val := add64 (by omega)
  have ha2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add r1 r2) r3).val = r1.val + r2.val + r3.val := by rw [add64 (by rw [ha1]; omega), ha1]
  rw [ha2, vr1, vr2, vr3, sum_ico_expand (lane s3)]
  simp only [hlanes 1 (by decide) (by decide), hlanes 2 (by decide) (by decide), hlanes 3 (by decide) (by decide), hlanes 4 (by decide) (by decide), hlanes 5 (by decide) (by decide), hlanes 6 (by decide) (by decide), hlanes 7 (by decide) (by decide), hlanes 8 (by decide) (by decide), hlanes 9 (by decide) (by decide), hlanes 10 (by decide) (by decide), hlanes 11 (by decide) (by decide), hlanes 12 (by decide) (by decide), hlanes 13 (by decide) (by decide), hlanes 14 (by decide) (by decide), hlanes 15 (by decide) (by decide), hlanes 16 (by decide) (by decide), hlanes 17 (by decide) (by decide), hlanes 18 (by decide) (by decide), hlanes 19 (by decide) (by decide), hlanes 20 (by decide) (by decide), hlanes 21 (by decide) (by decide), hlanes 22 (by decide) (by decide), hlanes 23 (by decide) (by decide), hsum]
  omega

theorem last_partial_sbox_ok (s : Lanes) (i : Usize) (sum : U64)
    (hi : i.val < 24) (hs : lane s i.val < pKB) (hsum : sum.val < 24 * pKB) :
    ∃ y, poseidon2.koala_bear.w24.last_partial_sbox s i sum = .ok y ∧
      y.val = ((sum.val + lane s i.val * dg i.val +
        con (poseidon2.koala_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) i.val) % pKB) ^ 3 % pKB := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.last_partial_sbox
  obtain ⟨x, hx, vx⟩ := idx s i hi
  have hd := index_ok_impl poseidon2.koala_bear.w24.DIAG i hi
  have vd : (poseidon2.koala_bear.w24.DIAG.val[i.val]'(by have := poseidon2.koala_bear.w24.DIAG.property; have h2 : (24#usize).val = 24 := rfl; omega)).val = dg i.val := by
    unfold dg; rw [List.getD_eq_getElem]
  have hf0 := table_idxK poseidon2.koala_bear.w24.FINAL 0#usize 0 (Array.repeat 24#usize 0#u32) rfl (by decide)
  obtain ⟨cf, hcf, vcf⟩ := rc_idx (poseidon2.koala_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) i hi
  simp only [hx, hd, hf0, hcf, p64_ok, remP, lift, bind_ok]
  generalize (poseidon2.koala_bear.w24.DIAG.val[i.val]'_) = d at vd ⊢
  have Bx : x.val < 2 ^ 31 := by rw [vx]; exact lt_trans hs (by decide)
  have Bd : d.val < 2 ^ 32 := u32_lt d
  have Bp : x.val * d.val < 2 ^ 63 := lt_of_lt_of_le (Nat.mul_lt_mul'' Bx Bd) (by decide)
  have hmul : (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)).val = lane s i.val * dg i.val := by
    rw [mul64 (by rw [cast64]; omega), cast64, vx, vd]
  rw [vx, vd] at Bp
  have hadd1 : (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d))).val =
      sum.val + lane s i.val * dg i.val := by
    rw [add64 (by rw [hmul]; omega), hmul]
  have Bcf : cf.val < 2 ^ 32 := u32_lt cf
  have hadd2 : (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)).val = sum.val + lane s i.val * dg i.val + cf.val := by
    rw [add64 (by rw [hadd1, cast64]; omega), hadd1, cast64]
  have hmod : (umod (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)) pU).val =
      (sum.val + lane s i.val * dg i.val + con (poseidon2.koala_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) i.val) % pKB := by
    rw [umodP_val, hadd2, vcf]
  have Bmod : (umod (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add sum (core.num.U64.wrapping_mul x (UScalar.cast .U64 d)))
      (UScalar.cast .U64 cf)) pU).val < 2 ^ 31 := by
    rw [hmod]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y, hy, vy⟩ := sbox_ok _ Bmod
  rw [hmod] at vy
  exact ⟨y, hy, vy⟩

theorem last_partial_sbox_okK (s : Lanes) (i : Usize) (k : ℕ) (sum : U64)
    (hk : i.val = k) (hi : k < 24) (hs : lane s k < pKB) (hsum : sum.val < 24 * pKB) :
    ∃ y, poseidon2.koala_bear.w24.last_partial_sbox s i sum = .ok y ∧
      y.val = ((sum.val + lane s k * dg k +
        con (poseidon2.koala_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) k) % pKB) ^ 3 % pKB := by
  obtain ⟨y, hy, vy⟩ := last_partial_sbox_ok s i sum (by omega) (by rw [hk]; exact hs) hsum
  exact ⟨y, hy, by rw [vy, hk]⟩

theorem last_partial_and_final0_blocks_ok (s : Lanes) (s0 rest : U64)
    (hs0 : s0.val < 2 ^ 40) (hB : ∀ k, 1 ≤ k → k < 24 → lane s k < pKB)
    (hrest : rest.val = ∑ k ∈ Finset.Ico 1 24, lane s k) :
    let x0 := ((s0.val + (poseidon2.koala_bear.w24.INTERNAL.val.getD 22 0#u32).val) % pKB) ^ 3 % pKB
    let S := rest.val + x0
    let f := fun k =>
      if k = 0 then ((rest.val + pKB - x0 + con (poseidon2.koala_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) 0) % pKB) ^ 3 % pKB
      else ((S + lane s k * dg k + con (poseidon2.koala_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) k) % pKB) ^ 3 % pKB
    ∃ t, poseidon2.koala_bear.w24.last_partial_and_final0_blocks s s0 rest = .ok t ∧
      ∀ k < 24, lane t k = blockN_impl f k := by
  intro x0 S f
  have hp : pKB = 2130706433 := rfl
  have hrest_lt : rest.val < 23 * pKB := by
    rw [hrest, sum_ico_expand]
    have := hB 1 (by decide) (by decide); have := hB 2 (by decide) (by decide); have := hB 3 (by decide) (by decide); have := hB 4 (by decide) (by decide); have := hB 5 (by decide) (by decide); have := hB 6 (by decide) (by decide); have := hB 7 (by decide) (by decide); have := hB 8 (by decide) (by decide); have := hB 9 (by decide) (by decide); have := hB 10 (by decide) (by decide); have := hB 11 (by decide) (by decide); have := hB 12 (by decide) (by decide); have := hB 13 (by decide) (by decide); have := hB 14 (by decide) (by decide); have := hB 15 (by decide) (by decide); have := hB 16 (by decide) (by decide); have := hB 17 (by decide) (by decide); have := hB 18 (by decide) (by decide); have := hB 19 (by decide) (by decide); have := hB 20 (by decide) (by decide); have := hB 21 (by decide) (by decide); have := hB 22 (by decide) (by decide); have := hB 23 (by decide) (by decide); omega
  unfold poseidon2.koala_bear.w24.last_partial_and_final0_blocks poseidon2.koala_bear.w24.block4_0 poseidon2.koala_bear.w24.block4_4 poseidon2.koala_bear.w24.block4_8 poseidon2.koala_bear.w24.block4_12 poseidon2.koala_bear.w24.block4_16 poseidon2.koala_bear.w24.block4_20
  have hi_rc := table_idxK poseidon2.koala_bear.w24.INTERNAL 22#usize 22 0#u32 rfl (by decide)
  obtain ⟨ux0, hx0, vx0⟩ := sbox_umod_ok s0 (poseidon2.koala_bear.w24.INTERNAL.val.getD 22 0#u32) hs0
  have hf0 := table_idxK poseidon2.koala_bear.w24.FINAL 0#usize 0 (Array.repeat 24#usize 0#u32) rfl (by decide)
  obtain ⟨cf0, hcf0, vcf0⟩ := rc_idxK (poseidon2.koala_bear.w24.FINAL.val.getD 0 (Array.repeat 24#usize 0#u32)) 0#usize 0 rfl (by decide)
  simp only [hi_rc, hf0, hcf0, p64_ok, remP, lift, bind_ok]
  rw [hx0, bind_ok]
  change ux0.val = x0 at vx0
  have Bx0 : ux0.val < pKB := by rw [vx0]; exact Nat.mod_lt _ (by decide)
  set sum : U64 := core.num.U64.wrapping_add rest ux0
  have hsum : sum.val = S := by simp only [sum, S]; rw [add64 (by omega), vx0]
  have Bsum : sum.val < 24 * pKB := by rw [hsum]; omega
  set v0 : U64 := core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest pU) ux0
  have hv0 : v0.val = rest.val + pKB - x0 := by
    have ha : (core.num.U64.wrapping_add rest pU).val = rest.val + pKB := by rw [add64 (by rw [p64_val]; omega), p64_val]
    simp only [v0]; rw [sub64 (by rw [ha]; omega), ha, vx0]
  have Bv0 : v0.val < 2 ^ 40 := by rw [hv0]; omega
  obtain ⟨y0, hy0, vy0⟩ := sbox_umod_ok v0 cf0 Bv0
  rw [hv0, vcf0] at vy0
  have By0 : y0.val < 2 ^ 40 := by rw [vy0]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y1, hy1, vy1⟩ := last_partial_sbox_okK s 1#usize 1 sum rfl (by decide) (hB 1 (by decide) (by decide)) Bsum
  rw [hsum] at vy1
  have By1 : y1.val < 2 ^ 40 := by rw [vy1]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y2, hy2, vy2⟩ := last_partial_sbox_okK s 2#usize 2 sum rfl (by decide) (hB 2 (by decide) (by decide)) Bsum
  rw [hsum] at vy2
  have By2 : y2.val < 2 ^ 40 := by rw [vy2]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y3, hy3, vy3⟩ := last_partial_sbox_okK s 3#usize 3 sum rfl (by decide) (hB 3 (by decide) (by decide)) Bsum
  rw [hsum] at vy3
  have By3 : y3.val < 2 ^ 40 := by rw [vy3]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s1, hs1, ws1⟩ := block4_inline_okK s 0#usize 0 y0 y1 y2 y3 rfl (by decide) By0 By1 By2 By3
  obtain ⟨y4, hy4, vy4⟩ := last_partial_sbox_okK s1 4#usize 4 sum rfl (by decide) (by rw [ws1]; simp; exact hB 4 (by decide) (by decide)) Bsum
  have eq4 : lane s1 4 = lane s 4 := by rw [ws1]; simp
  rw [eq4] at vy4
  rw [hsum] at vy4
  have By4 : y4.val < 2 ^ 40 := by rw [vy4]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y5, hy5, vy5⟩ := last_partial_sbox_okK s1 5#usize 5 sum rfl (by decide) (by rw [ws1]; simp; exact hB 5 (by decide) (by decide)) Bsum
  have eq5 : lane s1 5 = lane s 5 := by rw [ws1]; simp
  rw [eq5] at vy5
  rw [hsum] at vy5
  have By5 : y5.val < 2 ^ 40 := by rw [vy5]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y6, hy6, vy6⟩ := last_partial_sbox_okK s1 6#usize 6 sum rfl (by decide) (by rw [ws1]; simp; exact hB 6 (by decide) (by decide)) Bsum
  have eq6 : lane s1 6 = lane s 6 := by rw [ws1]; simp
  rw [eq6] at vy6
  rw [hsum] at vy6
  have By6 : y6.val < 2 ^ 40 := by rw [vy6]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y7, hy7, vy7⟩ := last_partial_sbox_okK s1 7#usize 7 sum rfl (by decide) (by rw [ws1]; simp; exact hB 7 (by decide) (by decide)) Bsum
  have eq7 : lane s1 7 = lane s 7 := by rw [ws1]; simp
  rw [eq7] at vy7
  rw [hsum] at vy7
  have By7 : y7.val < 2 ^ 40 := by rw [vy7]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s2, hs2, ws2⟩ := block4_inline_okK s1 4#usize 4 y4 y5 y6 y7 rfl (by decide) By4 By5 By6 By7
  obtain ⟨y8, hy8, vy8⟩ := last_partial_sbox_okK s2 8#usize 8 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 8 (by decide) (by decide)) Bsum
  have eq8 : lane s2 8 = lane s 8 := by rw [ws2, ws1]; simp
  rw [eq8] at vy8
  rw [hsum] at vy8
  have By8 : y8.val < 2 ^ 40 := by rw [vy8]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y9, hy9, vy9⟩ := last_partial_sbox_okK s2 9#usize 9 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 9 (by decide) (by decide)) Bsum
  have eq9 : lane s2 9 = lane s 9 := by rw [ws2, ws1]; simp
  rw [eq9] at vy9
  rw [hsum] at vy9
  have By9 : y9.val < 2 ^ 40 := by rw [vy9]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y10, hy10, vy10⟩ := last_partial_sbox_okK s2 10#usize 10 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 10 (by decide) (by decide)) Bsum
  have eq10 : lane s2 10 = lane s 10 := by rw [ws2, ws1]; simp
  rw [eq10] at vy10
  rw [hsum] at vy10
  have By10 : y10.val < 2 ^ 40 := by rw [vy10]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y11, hy11, vy11⟩ := last_partial_sbox_okK s2 11#usize 11 sum rfl (by decide) (by rw [ws2, ws1]; simp; exact hB 11 (by decide) (by decide)) Bsum
  have eq11 : lane s2 11 = lane s 11 := by rw [ws2, ws1]; simp
  rw [eq11] at vy11
  rw [hsum] at vy11
  have By11 : y11.val < 2 ^ 40 := by rw [vy11]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s3, hs3, ws3⟩ := block4_inline_okK s2 8#usize 8 y8 y9 y10 y11 rfl (by decide) By8 By9 By10 By11
  obtain ⟨y12, hy12, vy12⟩ := last_partial_sbox_okK s3 12#usize 12 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 12 (by decide) (by decide)) Bsum
  have eq12 : lane s3 12 = lane s 12 := by rw [ws3, ws2, ws1]; simp
  rw [eq12] at vy12
  rw [hsum] at vy12
  have By12 : y12.val < 2 ^ 40 := by rw [vy12]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y13, hy13, vy13⟩ := last_partial_sbox_okK s3 13#usize 13 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 13 (by decide) (by decide)) Bsum
  have eq13 : lane s3 13 = lane s 13 := by rw [ws3, ws2, ws1]; simp
  rw [eq13] at vy13
  rw [hsum] at vy13
  have By13 : y13.val < 2 ^ 40 := by rw [vy13]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y14, hy14, vy14⟩ := last_partial_sbox_okK s3 14#usize 14 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 14 (by decide) (by decide)) Bsum
  have eq14 : lane s3 14 = lane s 14 := by rw [ws3, ws2, ws1]; simp
  rw [eq14] at vy14
  rw [hsum] at vy14
  have By14 : y14.val < 2 ^ 40 := by rw [vy14]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y15, hy15, vy15⟩ := last_partial_sbox_okK s3 15#usize 15 sum rfl (by decide) (by rw [ws3, ws2, ws1]; simp; exact hB 15 (by decide) (by decide)) Bsum
  have eq15 : lane s3 15 = lane s 15 := by rw [ws3, ws2, ws1]; simp
  rw [eq15] at vy15
  rw [hsum] at vy15
  have By15 : y15.val < 2 ^ 40 := by rw [vy15]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s4, hs4, ws4⟩ := block4_inline_okK s3 12#usize 12 y12 y13 y14 y15 rfl (by decide) By12 By13 By14 By15
  obtain ⟨y16, hy16, vy16⟩ := last_partial_sbox_okK s4 16#usize 16 sum rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 16 (by decide) (by decide)) Bsum
  have eq16 : lane s4 16 = lane s 16 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq16] at vy16
  rw [hsum] at vy16
  have By16 : y16.val < 2 ^ 40 := by rw [vy16]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y17, hy17, vy17⟩ := last_partial_sbox_okK s4 17#usize 17 sum rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 17 (by decide) (by decide)) Bsum
  have eq17 : lane s4 17 = lane s 17 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq17] at vy17
  rw [hsum] at vy17
  have By17 : y17.val < 2 ^ 40 := by rw [vy17]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y18, hy18, vy18⟩ := last_partial_sbox_okK s4 18#usize 18 sum rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 18 (by decide) (by decide)) Bsum
  have eq18 : lane s4 18 = lane s 18 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq18] at vy18
  rw [hsum] at vy18
  have By18 : y18.val < 2 ^ 40 := by rw [vy18]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y19, hy19, vy19⟩ := last_partial_sbox_okK s4 19#usize 19 sum rfl (by decide) (by rw [ws4, ws3, ws2, ws1]; simp; exact hB 19 (by decide) (by decide)) Bsum
  have eq19 : lane s4 19 = lane s 19 := by rw [ws4, ws3, ws2, ws1]; simp
  rw [eq19] at vy19
  rw [hsum] at vy19
  have By19 : y19.val < 2 ^ 40 := by rw [vy19]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s5, hs5, ws5⟩ := block4_inline_okK s4 16#usize 16 y16 y17 y18 y19 rfl (by decide) By16 By17 By18 By19
  obtain ⟨y20, hy20, vy20⟩ := last_partial_sbox_okK s5 20#usize 20 sum rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 20 (by decide) (by decide)) Bsum
  have eq20 : lane s5 20 = lane s 20 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq20] at vy20
  rw [hsum] at vy20
  have By20 : y20.val < 2 ^ 40 := by rw [vy20]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y21, hy21, vy21⟩ := last_partial_sbox_okK s5 21#usize 21 sum rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 21 (by decide) (by decide)) Bsum
  have eq21 : lane s5 21 = lane s 21 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq21] at vy21
  rw [hsum] at vy21
  have By21 : y21.val < 2 ^ 40 := by rw [vy21]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y22, hy22, vy22⟩ := last_partial_sbox_okK s5 22#usize 22 sum rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 22 (by decide) (by decide)) Bsum
  have eq22 : lane s5 22 = lane s 22 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq22] at vy22
  rw [hsum] at vy22
  have By22 : y22.val < 2 ^ 40 := by rw [vy22]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨y23, hy23, vy23⟩ := last_partial_sbox_okK s5 23#usize 23 sum rfl (by decide) (by rw [ws5, ws4, ws3, ws2, ws1]; simp; exact hB 23 (by decide) (by decide)) Bsum
  have eq23 : lane s5 23 = lane s 23 := by rw [ws5, ws4, ws3, ws2, ws1]; simp
  rw [eq23] at vy23
  rw [hsum] at vy23
  have By23 : y23.val < 2 ^ 40 := by rw [vy23]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s6, hs6, ws6⟩ := block4_inline_okK s5 20#usize 20 y20 y21 y22 y23 rfl (by decide) By20 By21 By22 By23
  simp only [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11, hy12, hy13, hy14, hy15, hy16, hy17, hy18, hy19, hy20, hy21, hy22, hy23, hs1, hs2, hs3, hs4, hs5, hs6, solmath_fields.koala_bear.KoalaBear.get, bind_ok]
  refine ⟨s6, rfl, fun k hk => ?_⟩
  by_cases h0 : k < 4
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws1]; simp only [vy0, vy1, vy2, vy3]
    have hdiv : 4 * (k / 4) = 0 := by omega
    unfold blockN_impl f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h1 : k < 8
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws2]; simp only [vy4, vy5, vy6, vy7]
    have hdiv : 4 * (k / 4) = 4 := by omega
    unfold blockN_impl f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h2 : k < 12
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws3]; simp only [vy8, vy9, vy10, vy11]
    have hdiv : 4 * (k / 4) = 8 := by omega
    unfold blockN_impl f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h3 : k < 16
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws4]; simp only [vy12, vy13, vy14, vy15]
    have hdiv : 4 * (k / 4) = 12 := by omega
    unfold blockN_impl f; simp only [hdiv]; interval_cases k <;> simp
  by_cases h4 : k < 20
  · rw [ws6, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ws5]; simp only [vy16, vy17, vy18, vy19]
    have hdiv : 4 * (k / 4) = 16 := by omega
    unfold blockN_impl f; simp only [hdiv]; interval_cases k <;> simp
  rw [ws6]; simp only [vy20, vy21, vy22, vy23]
  have hdiv : 4 * (k / 4) = 20 := by omega
  unfold blockN_impl f; simp only [hdiv]; interval_cases k <;> simp

theorem cols_to_state_ok (s : Lanes) (st : State) (hB : ∀ k < 24, lane s k < 2 ^ 40) :
    ∃ out : State, poseidon2.koala_bear.w24.cols_to_state s st = .ok out ∧
      ∀ k < 24, con out k = columnsN (lane s) k % pKB := by
  have hp : pKB = 2130706433 := rfl
  unfold poseidon2.koala_bear.w24.cols_to_state poseidon2.koala_bear.w24.cols_to_state_loop
  refine loop_spec_impl (fun (x : State × Usize) => poseidon2.koala_bear.w24.cols_to_state_loop.body s x.1 x.2)
    (fun n x => x.2.val + n = 4 ∧ ∀ k < 24, k % 4 < x.2.val → con x.1 k = columnsN (lane s) k % pKB)
    (fun out => ∀ k < 24, con out k = columnsN (lane s) k % pKB) ?_ ?_ 4 (st, 0#usize) ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro n ⟨u, c⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hc : c < 4#usize := by change c.val < 4; omega
    unfold poseidon2.koala_bear.w24.cols_to_state_loop.body
    simp only [hc, ↓reduceIte, p64_ok, remP, lift, bind_ok]
    have e1 : (core.num.Usize.wrapping_add c 1#usize).val = c.val + 1 := addU (by change c.val + 1 < _; omega)
    have e4 : (core.num.Usize.wrapping_add c 4#usize).val = c.val + 4 := addU (by change c.val + 4 < _; omega)
    have e8 : (core.num.Usize.wrapping_add c 8#usize).val = c.val + 8 := addU (by change c.val + 8 < _; omega)
    have e12 : (core.num.Usize.wrapping_add c 12#usize).val = c.val + 12 := addU (by change c.val + 12 < _; omega)
    have e16 : (core.num.Usize.wrapping_add c 16#usize).val = c.val + 16 := addU (by change c.val + 16 < _; omega)
    have e20 : (core.num.Usize.wrapping_add c 20#usize).val = c.val + 20 := addU (by change c.val + 20 < _; omega)
    obtain ⟨x0, hx0, vx0⟩ := idx s c (by omega)
    obtain ⟨x1, hx1, vx1⟩ := idx s (core.num.Usize.wrapping_add c 4#usize) (by rw [e4]; omega)
    rw [e4] at vx1
    obtain ⟨x2, hx2, vx2⟩ := idx s (core.num.Usize.wrapping_add c 8#usize) (by rw [e8]; omega)
    rw [e8] at vx2
    obtain ⟨x3, hx3, vx3⟩ := idx s (core.num.Usize.wrapping_add c 12#usize) (by rw [e12]; omega)
    rw [e12] at vx3
    obtain ⟨x4, hx4, vx4⟩ := idx s (core.num.Usize.wrapping_add c 16#usize) (by rw [e16]; omega)
    rw [e16] at vx4
    obtain ⟨x5, hx5, vx5⟩ := idx s (core.num.Usize.wrapping_add c 20#usize) (by rw [e20]; omega)
    rw [e20] at vx5
    simp only [hx0, hx1, hx2, hx3, hx4, hx5, solmath_fields.koala_bear.KoalaBear.reduce, koala_bear_P64, P64_ok, p64_ok, remP, lift, bind_ok]
    have B0 : x0.val < 2 ^ 40 := by rw [vx0]; exact hB _ (by omega)
    have B1 : x1.val < 2 ^ 40 := by rw [vx1]; exact hB _ (by omega)
    have B2 : x2.val < 2 ^ 40 := by rw [vx2]; exact hB _ (by omega)
    have B3 : x3.val < 2 ^ 40 := by rw [vx3]; exact hB _ (by omega)
    have B4 : x4.val < 2 ^ 40 := by rw [vx4]; exact hB _ (by omega)
    have B5 : x5.val < 2 ^ 40 := by rw [vx5]; exact hB _ (by omega)
    have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)
    generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
    have t2 : (core.num.U64.wrapping_add q1 x2).val = q1.val + x2.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
    have t3 : (core.num.U64.wrapping_add q2 x3).val = q2.val + x3.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
    have t4 : (core.num.U64.wrapping_add q3 x4).val = q3.val + x4.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
    have t5 : (core.num.U64.wrapping_add q4 x5).val = q4.val + x5.val := add64 (by omega)
    generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
    set w0 : solmath_fields.koala_bear.KoalaBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x0 sum) pU)
    have hw0 : w0.val = (x0.val + sum.val) % pKB := by
      have hm : (umod (core.num.U64.wrapping_add x0 sum) pU).val = (x0.val + sum.val) % pKB := by rw [umodP_val, add64 (by omega)]
      simp only [w0]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w1 : solmath_fields.koala_bear.KoalaBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x1 sum) pU)
    have hw1 : w1.val = (x1.val + sum.val) % pKB := by
      have hm : (umod (core.num.U64.wrapping_add x1 sum) pU).val = (x1.val + sum.val) % pKB := by rw [umodP_val, add64 (by omega)]
      simp only [w1]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w2 : solmath_fields.koala_bear.KoalaBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x2 sum) pU)
    have hw2 : w2.val = (x2.val + sum.val) % pKB := by
      have hm : (umod (core.num.U64.wrapping_add x2 sum) pU).val = (x2.val + sum.val) % pKB := by rw [umodP_val, add64 (by omega)]
      simp only [w2]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w3 : solmath_fields.koala_bear.KoalaBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x3 sum) pU)
    have hw3 : w3.val = (x3.val + sum.val) % pKB := by
      have hm : (umod (core.num.U64.wrapping_add x3 sum) pU).val = (x3.val + sum.val) % pKB := by rw [umodP_val, add64 (by omega)]
      simp only [w3]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w4 : solmath_fields.koala_bear.KoalaBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x4 sum) pU)
    have hw4 : w4.val = (x4.val + sum.val) % pKB := by
      have hm : (umod (core.num.U64.wrapping_add x4 sum) pU).val = (x4.val + sum.val) % pKB := by rw [umodP_val, add64 (by omega)]
      simp only [w4]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    set w5 : solmath_fields.koala_bear.KoalaBear := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x5 sum) pU)
    have hw5 : w5.val = (x5.val + sum.val) % pKB := by
      have hm : (umod (core.num.U64.wrapping_add x5 sum) pU).val = (x5.val + sum.val) % pKB := by rw [umodP_val, add64 (by omega)]
      simp only [w5]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]
    obtain ⟨u0, g0, wu0⟩ := state_upd u c w0 (by omega)
    obtain ⟨u1, g1, wu1⟩ := state_upd u0 (core.num.Usize.wrapping_add c 4#usize) w1 (by rw [e4]; omega)
    rw [e4] at wu1
    obtain ⟨u2, g2, wu2⟩ := state_upd u1 (core.num.Usize.wrapping_add c 8#usize) w2 (by rw [e8]; omega)
    rw [e8] at wu2
    obtain ⟨u3, g3, wu3⟩ := state_upd u2 (core.num.Usize.wrapping_add c 12#usize) w3 (by rw [e12]; omega)
    rw [e12] at wu3
    obtain ⟨u4, g4, wu4⟩ := state_upd u3 (core.num.Usize.wrapping_add c 16#usize) w4 (by rw [e16]; omega)
    rw [e16] at wu4
    obtain ⟨u5, g5, wu5⟩ := state_upd u4 (core.num.Usize.wrapping_add c 20#usize) w5 (by rw [e20]; omega)
    rw [e20] at wu5
    simp only [g0, g1, g2, g3, g4, g5, bind_ok]
    refine ⟨_, rfl, by dsimp only; rw [e1]; omega, fun j hj hjc => ?_⟩
    dsimp only at hjc ⊢; rw [e1] at hjc
    rw [wu5, wu4, wu3, wu2, wu1, wu0]
    by_cases hlt : j % 4 < c.val
    · split_ifs <;> first | exact hd j hj hlt | omega
    · have hm : j % 4 = c.val := by omega
      have hj' : j = c.val ∨ j = c.val + 4 ∨ j = c.val + 8 ∨ j = c.val + 12 ∨ j = c.val + 16 ∨ j = c.val + 20 := by omega
      unfold columnsN; rw [hm]
      rcases hj' with h | h | h | h | h | h <;> subst h <;> simp only [hw0, hw1, hw2, hw3, hw4, hw5, ← vx0, ← vx1, ← vx2, ← vx3, ← vx4, ← vx5] <;> split_ifs <;> first | (congr 1; omega) | omega
  · rintro ⟨u, c⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hc : ¬ c < 4#usize := by change ¬ c.val < 4; omega
    unfold poseidon2.koala_bear.w24.cols_to_state_loop.body
    simp only [hc, ↓reduceIte]
    exact ⟨u, rfl, fun j hj => hd j hj (by omega)⟩

/-! ## Specification

Poseidon2 (Grassi, Khovratovich and Schofnegger) at width 24 over `FKB = ZMod pKB`, written without reference
to the Rust. A state is a function on lane numbers; only lanes `0..23` matter. -/

/-- The external matrix: the four-lane block, then every lane plus its column sum. -/
def externalLayer (z : ℕ → FKB) : ℕ → FKB := columnsN (blockN_impl z)

/-- The internal matrix `J + diag(V)`, where `J` is all ones and `V` is the crate's `DIAG` table. -/
def internalLayer (z : ℕ → FKB) (k : ℕ) : FKB :=
  ∑ j ∈ Finset.range 24, z j + (dg k : FKB) * z k

def fullRound (rc : ℕ → FKB) (z : ℕ → FKB) : ℕ → FKB := externalLayer fun k => (z k + rc k) ^ 3

def partialRound (rc : FKB) (z : ℕ → FKB) : ℕ → FKB := internalLayer fun k => if k = 0 then (z 0 + rc) ^ 3 else z k

/-- `step (n - 1) (.. (step 1 (step 0 z)))`. -/
def rounds (step : ℕ → (ℕ → FKB) → ℕ → FKB) : ℕ → (ℕ → FKB) → ℕ → FKB
  | 0, z => z
  | n + 1, z => step n (rounds step n z)

/-- Round constants, read from the crate's tables. -/
def initialC (r k : ℕ) : FKB := con (poseidon2.koala_bear.w24.INITIAL.val.getD r (Array.repeat 24#usize 0#u32)) k
def finalC (r k : ℕ) : FKB := con (poseidon2.koala_bear.w24.FINAL.val.getD r (Array.repeat 24#usize 0#u32)) k
def internalC (r : ℕ) : FKB := (poseidon2.koala_bear.w24.INTERNAL.val.getD r 0#u32).val

/-- An external layer, 4 full rounds, 23 partial rounds, 4 full rounds. -/
def permutation (z : ℕ → FKB) : ℕ → FKB :=
  rounds (fun r => fullRound (finalC r)) 4
    (rounds (fun r => partialRound (internalC r)) 23
      (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z)))

/-! ## The kernels compute the specification -/

/-- The lanes of `s` represent the field state `z`. -/
def Rep (s : Lanes) (z : ℕ → FKB) : Prop := ∀ k < 24, (lane s k : FKB) = z k

/-- Invariant during the partial rounds: lane 0 lives unreduced in `s0`, lanes `1..23` live
reduced in `s`, and `rest` holds their integer sum. -/
def PRep (s : Lanes) (s0 rest : U64) (z : ℕ → FKB) : Prop :=
  s0.val < 2 ^ 40 ∧ (s0.val : FKB) = z 0 ∧
  (∀ k, 1 ≤ k → k < 24 → lane s k < pKB ∧ (lane s k : FKB) = z k) ∧
  rest.val = ∑ k ∈ Finset.Ico 1 24, lane s k

theorem cast_mod (n : ℕ) : ((n % pKB : ℕ) : FKB) = n := ZMod.natCast_mod n pKB

theorem columnsN_cast {f : ℕ → ℕ} {g : ℕ → FKB} (h : ∀ k < 24, (f k : FKB) = g k) :
    ∀ k < 24, ((columnsN f k : ℕ) : FKB) = columnsN g k := by
  intro k hk
  unfold columnsN
  push_cast
  rw [h k hk, h (k % 4) (by omega), h (k % 4 + 4) (by omega), h (k % 4 + 8) (by omega), h (k % 4 + 12) (by omega), h (k % 4 + 16) (by omega), h (k % 4 + 20) (by omega)]

theorem blockN_impl_cast {f : ℕ → ℕ} {g : ℕ → FKB} (h : ∀ k < 24, (f k : FKB) = g k) :
    ∀ k < 24, ((blockN_impl f k : ℕ) : FKB) = blockN_impl g k := by
  intro k hk
  have h0 := h (4 * (k / 4)) (by omega)
  have h1 := h (4 * (k / 4) + 1) (by omega)
  have h2 := h (4 * (k / 4) + 2) (by omega)
  have h3 := h (4 * (k / 4) + 3) (by omega)
  unfold blockN_impl; try dsimp only
  rw [← h0, ← h1, ← h2, ← h3]; split_ifs <;> push_cast <;> rfl

theorem blockN_impl_bound {f : ℕ → ℕ} (hB : ∀ k < 24, f k < pKB) :
    ∀ k < 24, blockN_impl f k < 7 * pKB := by
  intro k hk
  have h0 := hB (4 * (k / 4)) (by omega)
  have h1 := hB (4 * (k / 4) + 1) (by omega)
  have h2 := hB (4 * (k / 4) + 2) (by omega)
  have h3 := hB (4 * (k / 4) + 3) (by omega)
  unfold blockN_impl; try dsimp only; split_ifs <;> omega

theorem columnsN_bound {f : ℕ → ℕ} (hB : ∀ k < 24, f k < 7 * pKB) :
    ∀ k < 24, columnsN f k < 2 ^ 40 := by
  have hp : pKB = 2130706433 := rfl
  intro k hk
  unfold columnsN
  have h0 := hB k hk
  have hm0 := hB (k % 4) (by omega)
  have hm1 := hB (k % 4 + 4) (by omega)
  have hm2 := hB (k % 4 + 8) (by omega)
  have hm3 := hB (k % 4 + 12) (by omega)
  have hm4 := hB (k % 4 + 16) (by omega)
  have hm5 := hB (k % 4 + 20) (by omega)
  omega

theorem full_step_rep {s : Lanes} {prev : ℕ → FKB} (rc : Array U32 24#usize)
    (hB : ∀ k < 24, lane s k < 7 * pKB) (h : Rep s (blockN_impl prev)) :
    ∃ s1 s2, poseidon2.koala_bear.w24.mix_all_cols s = .ok s1 ∧ poseidon2.koala_bear.w24.full_sbox_blocks s1 rc = .ok s2 ∧
      Rep s2 (blockN_impl (fun k => (externalLayer prev k + (con rc k : FKB)) ^ 3)) ∧
      ∀ k < 24, lane s2 k < 7 * pKB := by
  have hp : pKB = 2130706433 := rfl
  obtain ⟨s1, h1, v1⟩ := mix_all_cols_ok s (fun k hk => by have := hB k hk; omega)
  have Bs1 : ∀ k < 24, lane s1 k < 2 ^ 40 := fun k hk => by rw [v1 k hk]; exact columnsN_bound hB k hk
  have Rs1 : Rep s1 (externalLayer prev) := fun k hk => by
    rw [v1 k hk]; exact columnsN_cast h k hk
  obtain ⟨s2, h2, v2⟩ := full_sbox_blocks_ok s1 rc Bs1
  refine ⟨s1, s2, h1, h2, ?_, ?_⟩
  · intro k hk
    rw [v2 k hk]
    refine blockN_impl_cast (fun j hj => ?_) k hk
    rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Rs1 j hj]
  · intro k hk
    rw [v2 k hk]
    exact blockN_impl_bound (fun j _ => Nat.mod_lt _ (by decide)) k hk

theorem cols_to_partial_rep {s : Lanes} {prev : ℕ → FKB}
    (hB : ∀ k < 24, lane s k < 7 * pKB) (h : Rep s (blockN_impl prev)) :
    ∃ s0 rest s', poseidon2.koala_bear.w24.cols_to_partial s = .ok ((s0, rest), s') ∧
      PRep s' s0 rest (externalLayer prev) := by
  obtain ⟨s0, rest, s', hok, hs0, hlanes, hrest⟩ := cols_to_partial_ok s hB
  refine ⟨s0, rest, s', hok, ?_, ?_, ?_, hrest⟩
  · rw [hs0]; exact columnsN_bound hB 0 (by decide)
  · rw [hs0]; exact columnsN_cast h 0 (by decide)
  · intro k hk1 hkW
    rw [hlanes k hk1 hkW]
    exact ⟨Nat.mod_lt _ (by decide), by rw [cast_mod]; exact columnsN_cast h k hkW⟩


theorem full_step_rounds {s : Lanes} {stepC : ℕ → ℕ → FKB} {z0 : ℕ → FKB}
    (r : ℕ) (rc : Array U32 24#usize) (hrc : ∀ k, (con rc k : FKB) = stepC (r + 1) k)
    (hB : ∀ k < 24, lane s k < 7 * pKB)
    (h : Rep s (blockN_impl (fun k => (rounds (fun i => fullRound (stepC i)) r z0 k + stepC r k) ^ 3))) :
    ∃ s1 s2, poseidon2.koala_bear.w24.mix_all_cols s = .ok s1 ∧ poseidon2.koala_bear.w24.full_sbox_blocks s1 rc = .ok s2 ∧
      Rep s2 (blockN_impl (fun k => (rounds (fun i => fullRound (stepC i)) (r + 1) z0 k + stepC (r + 1) k) ^ 3)) ∧
      ∀ k < 24, lane s2 k < 7 * pKB := by
  obtain ⟨s1, s2, h1, h2, R, B⟩ := full_step_rep rc hB h
  refine ⟨s1, s2, h1, h2, ?_, B⟩
  have heq : (fun k => (externalLayer (fun j => (rounds (fun i => fullRound (stepC i)) r z0 j + stepC r j) ^ 3) k + (con rc k : FKB)) ^ 3) =
      (fun k => (rounds (fun i => fullRound (stepC i)) (r + 1) z0 k + stepC (r + 1) k) ^ 3) := by
    funext k; rw [hrc k]; rfl
  rw [heq] at R; exact R

theorem cols_to_partial_rounds {s : Lanes} {stepC : ℕ → ℕ → FKB} {z0 : ℕ → FKB}
    (r : ℕ) (hB : ∀ k < 24, lane s k < 7 * pKB)
    (h : Rep s (blockN_impl (fun k => (rounds (fun i => fullRound (stepC i)) r z0 k + stepC r k) ^ 3))) :
    ∃ s0 rest s', poseidon2.koala_bear.w24.cols_to_partial s = .ok ((s0, rest), s') ∧
      PRep s' s0 rest (rounds (fun i => fullRound (stepC i)) (r + 1) z0) :=
  cols_to_partial_rep hB h

theorem partial_step_rep {s : Lanes} {s0 rest : U64} {z : ℕ → FKB}
    (hP : PRep s s0 rest z) (rc : U32) :
    ∃ next_s0 next_rest s', poseidon2.koala_bear.w24.partial_step s s0 rest rc = .ok ((next_s0, next_rest), s') ∧
      PRep s' next_s0 next_rest (partialRound (rc.val : FKB) z) := by
  have hp : pKB = 2130706433 := rfl
  rcases hP with ⟨hs0B, hs0F, hlanes, hrest⟩
  obtain ⟨ns0, nrest, s', hok, hns0, hsl, hnrest⟩ :=
    partial_step_ok s s0 rest rc hs0B (fun k h1 hW => (hlanes k h1 hW).1) hrest
  set x0 : ℕ := ((s0.val + rc.val) % pKB) ^ 3 % pKB
  have Bx0 : x0 < pKB := Nat.mod_lt _ (by decide)
  have hrestB : rest.val < 23 * pKB := by
    rw [hrest]
    calc ∑ k ∈ Finset.Ico 1 24, lane s k < ∑ _k ∈ Finset.Ico 1 24, pKB := by
          apply Finset.sum_lt_sum_of_nonempty (⟨1, by decide⟩ : (Finset.Ico 1 24).Nonempty)
          intro k hk; simp only [Finset.mem_Ico] at hk; exact (hlanes k hk.1 hk.2).1
      _ = 23 * pKB := by simp
  have Fx0 : (x0 : FKB) = (z 0 + (rc.val : FKB)) ^ 3 := by
    simp only [x0]; rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, hs0F]
  have Frest : (rest.val : FKB) = ∑ k ∈ Finset.Ico 1 24, z k := by
    rw [hrest, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    exact (hlanes k hk.1 hk.2).2
  have Fsum : ((rest.val + x0 : ℕ) : FKB) =
      ∑ k ∈ Finset.range 24, (if k = 0 then (z 0 + (rc.val : FKB)) ^ 3 else z k) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by decide : 0 < 24)]
    simp only [ite_true]
    have hrest_eq : ∑ k ∈ Finset.Ico 1 24, (if k = 0 then (z 0 + (rc.val : FKB)) ^ 3 else z k) =
        ∑ k ∈ Finset.Ico 1 24, z k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk; rw [ite_eq_right (by omega)]
    rw [hrest_eq, Nat.cast_add, Frest, Fx0]; ring
  have Fdg0 : (dg 0 : FKB) = -2 := by
    rw [dg0, Nat.cast_sub (by decide : 2 ≤ pKB), ZMod.natCast_self]; ring
  refine ⟨ns0, nrest, s', hok, ?_, ?_, ?_, hnrest⟩
  · rw [hns0]; omega
  · rw [hns0, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    unfold partialRound internalLayer
    beta_reduce
    rw [← Fsum, ite_eq_left rfl, Fdg0, ← Fx0, Nat.cast_add]; ring
  · intro k hk1 hkW
    rw [hsl k hk1 hkW]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    unfold partialRound internalLayer
    beta_reduce
    rw [cast_mod, Nat.cast_add, Nat.cast_mul, Fsum, ite_eq_right (by omega), (hlanes k hk1 hkW).2]; ring

theorem last_partial_and_final0_blocks_rep {s : Lanes} {s0 rest : U64} {z : ℕ → FKB}
    (hP : PRep s s0 rest z) :
    ∃ t, poseidon2.koala_bear.w24.last_partial_and_final0_blocks s s0 rest = .ok t ∧
      Rep t (blockN_impl (fun k => (partialRound (internalC 22) z k + finalC 0 k) ^ 3)) ∧
      ∀ k < 24, lane t k < 7 * pKB := by
  have hp : pKB = 2130706433 := rfl
  rcases hP with ⟨hs0B, hs0F, hlanes, hrest⟩
  obtain ⟨t, hok, vt⟩ :=
    last_partial_and_final0_blocks_ok s s0 rest hs0B (fun k h1 hW => (hlanes k h1 hW).1) hrest
  set x0 : ℕ := ((s0.val + (poseidon2.koala_bear.w24.INTERNAL.val.getD 22 0#u32).val) % pKB) ^ 3 % pKB
  have Bx0 : x0 < pKB := Nat.mod_lt _ (by decide)
  have Fx0 : (x0 : FKB) = (z 0 + internalC 22) ^ 3 := by
    simp only [x0, internalC]; rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, hs0F]
  have Frest : (rest.val : FKB) = ∑ k ∈ Finset.Ico 1 24, z k := by
    rw [hrest, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    exact (hlanes k hk.1 hk.2).2
  have Fsum : ((rest.val + x0 : ℕ) : FKB) =
      ∑ k ∈ Finset.range 24, (if k = 0 then (z 0 + internalC 22) ^ 3 else z k) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by decide : 0 < 24)]
    simp only [ite_true]
    have hrest_eq : ∑ k ∈ Finset.Ico 1 24, (if k = 0 then (z 0 + internalC 22) ^ 3 else z k) =
        ∑ k ∈ Finset.Ico 1 24, z k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk; rw [ite_eq_right (by omega)]
    rw [hrest_eq, Nat.cast_add, Frest, Fx0]; ring
  have Fdg0 : (dg 0 : FKB) = -2 := by
    rw [dg0, Nat.cast_sub (by decide : 2 ≤ pKB), ZMod.natCast_self]; ring
  refine ⟨t, hok, ?_, ?_⟩
  · intro k hk
    rw [vt k hk]
    refine blockN_impl_cast (fun j hj => ?_) k hk
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true]
      rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add,
        ZMod.natCast_self, add_zero]
      unfold partialRound internalLayer finalC
      beta_reduce
      rw [← Fsum, ite_eq_left rfl, Fdg0, ← Fx0, Nat.cast_add]; ring
    · simp only [ite_eq_right hj0]
      rw [cast_mod, Nat.cast_pow, cast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      unfold partialRound internalLayer finalC
      beta_reduce
      rw [Fsum, ite_eq_right hj0, (hlanes j (by omega) hj).2]; ring
  · intro k hk
    rw [vt k hk]
    refine blockN_impl_bound (fun j _ => ?_) k hk
    split_ifs <;> exact Nat.mod_lt _ (by decide)

theorem permute_lanes_rep {s : Lanes} {z : ℕ → FKB}
    (hB : ∀ k < 24, lane s k < 7 * pKB) (h : Rep s (blockN_impl z)) :
    let z_f2 := rounds (fun r => fullRound (finalC r)) 3
      (rounds (fun r => partialRound (internalC r)) 23
        (rounds (fun r => fullRound (initialC r)) 4 (externalLayer z)))
    ∃ t, poseidon2.koala_bear.w24.permute_lanes s = .ok t ∧
      Rep t (blockN_impl (fun k => (z_f2 k + finalC 3 k) ^ 3)) ∧
      ∀ k < 24, lane t k < 7 * pKB := by
  dsimp only
  have hi0 := table_idxK poseidon2.koala_bear.w24.INITIAL 0#usize 0 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hi1 := table_idxK poseidon2.koala_bear.w24.INITIAL 1#usize 1 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hi2 := table_idxK poseidon2.koala_bear.w24.INITIAL 2#usize 2 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hi3 := table_idxK poseidon2.koala_bear.w24.INITIAL 3#usize 3 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hf1 := table_idxK poseidon2.koala_bear.w24.FINAL 1#usize 1 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hf2 := table_idxK poseidon2.koala_bear.w24.FINAL 2#usize 2 (Array.repeat 24#usize 0#u32) rfl (by decide)
  have hf3 := table_idxK poseidon2.koala_bear.w24.FINAL 3#usize 3 (Array.repeat 24#usize 0#u32) rfl (by decide)
  obtain ⟨s1, s2, hm1, hf_i0, R2, B2⟩ := full_step_rep (poseidon2.koala_bear.w24.INITIAL.val.getD 0 (Array.repeat 24#usize 0#u32)) hB h
  have R2' : Rep s2 (blockN_impl (fun k => (rounds (fun i => fullRound (initialC i)) 0 (externalLayer z) k + initialC 0 k) ^ 3)) := R2
  obtain ⟨s3, s4, hm2, hf_i1, R4, B4⟩ := full_step_rounds (stepC := initialC) 0 (poseidon2.koala_bear.w24.INITIAL.val.getD 1 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B2 R2'
  obtain ⟨s5, s6, hm3, hf_i2, R6, B6⟩ := full_step_rounds (stepC := initialC) 1 (poseidon2.koala_bear.w24.INITIAL.val.getD 2 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B4 R4
  obtain ⟨s7, s8, hm4, hf_i3, R8, B8⟩ := full_step_rounds (stepC := initialC) 2 (poseidon2.koala_bear.w24.INITIAL.val.getD 3 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B6 R6
  obtain ⟨s0, rest, s9, hcp, hp9⟩ := cols_to_partial_rounds (stepC := initialC) 3 B8 R8
  generalize rounds (fun r => fullRound (initialC r)) 4 (externalLayer z) = z5 at hp9 ⊢
  have hic0 := table_idxK poseidon2.koala_bear.w24.INTERNAL 0#usize 0 0#u32 rfl (by decide)
  obtain ⟨s0p1, rp1, sp1, hps0, hpp1⟩ := partial_step_rep hp9 (poseidon2.koala_bear.w24.INTERNAL.val.getD 0 0#u32)
  change PRep sp1 s0p1 rp1 (rounds (fun r => partialRound (internalC r)) 1 z5) at hpp1
  have hic1 := table_idxK poseidon2.koala_bear.w24.INTERNAL 1#usize 1 0#u32 rfl (by decide)
  obtain ⟨s0p2, rp2, sp2, hps1, hpp2⟩ := partial_step_rep hpp1 (poseidon2.koala_bear.w24.INTERNAL.val.getD 1 0#u32)
  change PRep sp2 s0p2 rp2 (rounds (fun r => partialRound (internalC r)) 2 z5) at hpp2
  have hic2 := table_idxK poseidon2.koala_bear.w24.INTERNAL 2#usize 2 0#u32 rfl (by decide)
  obtain ⟨s0p3, rp3, sp3, hps2, hpp3⟩ := partial_step_rep hpp2 (poseidon2.koala_bear.w24.INTERNAL.val.getD 2 0#u32)
  change PRep sp3 s0p3 rp3 (rounds (fun r => partialRound (internalC r)) 3 z5) at hpp3
  have hic3 := table_idxK poseidon2.koala_bear.w24.INTERNAL 3#usize 3 0#u32 rfl (by decide)
  obtain ⟨s0p4, rp4, sp4, hps3, hpp4⟩ := partial_step_rep hpp3 (poseidon2.koala_bear.w24.INTERNAL.val.getD 3 0#u32)
  change PRep sp4 s0p4 rp4 (rounds (fun r => partialRound (internalC r)) 4 z5) at hpp4
  have hic4 := table_idxK poseidon2.koala_bear.w24.INTERNAL 4#usize 4 0#u32 rfl (by decide)
  obtain ⟨s0p5, rp5, sp5, hps4, hpp5⟩ := partial_step_rep hpp4 (poseidon2.koala_bear.w24.INTERNAL.val.getD 4 0#u32)
  change PRep sp5 s0p5 rp5 (rounds (fun r => partialRound (internalC r)) 5 z5) at hpp5
  have hic5 := table_idxK poseidon2.koala_bear.w24.INTERNAL 5#usize 5 0#u32 rfl (by decide)
  obtain ⟨s0p6, rp6, sp6, hps5, hpp6⟩ := partial_step_rep hpp5 (poseidon2.koala_bear.w24.INTERNAL.val.getD 5 0#u32)
  change PRep sp6 s0p6 rp6 (rounds (fun r => partialRound (internalC r)) 6 z5) at hpp6
  have hic6 := table_idxK poseidon2.koala_bear.w24.INTERNAL 6#usize 6 0#u32 rfl (by decide)
  obtain ⟨s0p7, rp7, sp7, hps6, hpp7⟩ := partial_step_rep hpp6 (poseidon2.koala_bear.w24.INTERNAL.val.getD 6 0#u32)
  change PRep sp7 s0p7 rp7 (rounds (fun r => partialRound (internalC r)) 7 z5) at hpp7
  have hic7 := table_idxK poseidon2.koala_bear.w24.INTERNAL 7#usize 7 0#u32 rfl (by decide)
  obtain ⟨s0p8, rp8, sp8, hps7, hpp8⟩ := partial_step_rep hpp7 (poseidon2.koala_bear.w24.INTERNAL.val.getD 7 0#u32)
  change PRep sp8 s0p8 rp8 (rounds (fun r => partialRound (internalC r)) 8 z5) at hpp8
  have hic8 := table_idxK poseidon2.koala_bear.w24.INTERNAL 8#usize 8 0#u32 rfl (by decide)
  obtain ⟨s0p9, rp9, sp9, hps8, hpp9⟩ := partial_step_rep hpp8 (poseidon2.koala_bear.w24.INTERNAL.val.getD 8 0#u32)
  change PRep sp9 s0p9 rp9 (rounds (fun r => partialRound (internalC r)) 9 z5) at hpp9
  have hic9 := table_idxK poseidon2.koala_bear.w24.INTERNAL 9#usize 9 0#u32 rfl (by decide)
  obtain ⟨s0p10, rp10, sp10, hps9, hpp10⟩ := partial_step_rep hpp9 (poseidon2.koala_bear.w24.INTERNAL.val.getD 9 0#u32)
  change PRep sp10 s0p10 rp10 (rounds (fun r => partialRound (internalC r)) 10 z5) at hpp10
  have hic10 := table_idxK poseidon2.koala_bear.w24.INTERNAL 10#usize 10 0#u32 rfl (by decide)
  obtain ⟨s0p11, rp11, sp11, hps10, hpp11⟩ := partial_step_rep hpp10 (poseidon2.koala_bear.w24.INTERNAL.val.getD 10 0#u32)
  change PRep sp11 s0p11 rp11 (rounds (fun r => partialRound (internalC r)) 11 z5) at hpp11
  have hic11 := table_idxK poseidon2.koala_bear.w24.INTERNAL 11#usize 11 0#u32 rfl (by decide)
  obtain ⟨s0p12, rp12, sp12, hps11, hpp12⟩ := partial_step_rep hpp11 (poseidon2.koala_bear.w24.INTERNAL.val.getD 11 0#u32)
  change PRep sp12 s0p12 rp12 (rounds (fun r => partialRound (internalC r)) 12 z5) at hpp12
  have hic12 := table_idxK poseidon2.koala_bear.w24.INTERNAL 12#usize 12 0#u32 rfl (by decide)
  obtain ⟨s0p13, rp13, sp13, hps12, hpp13⟩ := partial_step_rep hpp12 (poseidon2.koala_bear.w24.INTERNAL.val.getD 12 0#u32)
  change PRep sp13 s0p13 rp13 (rounds (fun r => partialRound (internalC r)) 13 z5) at hpp13
  have hic13 := table_idxK poseidon2.koala_bear.w24.INTERNAL 13#usize 13 0#u32 rfl (by decide)
  obtain ⟨s0p14, rp14, sp14, hps13, hpp14⟩ := partial_step_rep hpp13 (poseidon2.koala_bear.w24.INTERNAL.val.getD 13 0#u32)
  change PRep sp14 s0p14 rp14 (rounds (fun r => partialRound (internalC r)) 14 z5) at hpp14
  have hic14 := table_idxK poseidon2.koala_bear.w24.INTERNAL 14#usize 14 0#u32 rfl (by decide)
  obtain ⟨s0p15, rp15, sp15, hps14, hpp15⟩ := partial_step_rep hpp14 (poseidon2.koala_bear.w24.INTERNAL.val.getD 14 0#u32)
  change PRep sp15 s0p15 rp15 (rounds (fun r => partialRound (internalC r)) 15 z5) at hpp15
  have hic15 := table_idxK poseidon2.koala_bear.w24.INTERNAL 15#usize 15 0#u32 rfl (by decide)
  obtain ⟨s0p16, rp16, sp16, hps15, hpp16⟩ := partial_step_rep hpp15 (poseidon2.koala_bear.w24.INTERNAL.val.getD 15 0#u32)
  change PRep sp16 s0p16 rp16 (rounds (fun r => partialRound (internalC r)) 16 z5) at hpp16
  have hic16 := table_idxK poseidon2.koala_bear.w24.INTERNAL 16#usize 16 0#u32 rfl (by decide)
  obtain ⟨s0p17, rp17, sp17, hps16, hpp17⟩ := partial_step_rep hpp16 (poseidon2.koala_bear.w24.INTERNAL.val.getD 16 0#u32)
  change PRep sp17 s0p17 rp17 (rounds (fun r => partialRound (internalC r)) 17 z5) at hpp17
  have hic17 := table_idxK poseidon2.koala_bear.w24.INTERNAL 17#usize 17 0#u32 rfl (by decide)
  obtain ⟨s0p18, rp18, sp18, hps17, hpp18⟩ := partial_step_rep hpp17 (poseidon2.koala_bear.w24.INTERNAL.val.getD 17 0#u32)
  change PRep sp18 s0p18 rp18 (rounds (fun r => partialRound (internalC r)) 18 z5) at hpp18
  have hic18 := table_idxK poseidon2.koala_bear.w24.INTERNAL 18#usize 18 0#u32 rfl (by decide)
  obtain ⟨s0p19, rp19, sp19, hps18, hpp19⟩ := partial_step_rep hpp18 (poseidon2.koala_bear.w24.INTERNAL.val.getD 18 0#u32)
  change PRep sp19 s0p19 rp19 (rounds (fun r => partialRound (internalC r)) 19 z5) at hpp19
  have hic19 := table_idxK poseidon2.koala_bear.w24.INTERNAL 19#usize 19 0#u32 rfl (by decide)
  obtain ⟨s0p20, rp20, sp20, hps19, hpp20⟩ := partial_step_rep hpp19 (poseidon2.koala_bear.w24.INTERNAL.val.getD 19 0#u32)
  change PRep sp20 s0p20 rp20 (rounds (fun r => partialRound (internalC r)) 20 z5) at hpp20
  have hic20 := table_idxK poseidon2.koala_bear.w24.INTERNAL 20#usize 20 0#u32 rfl (by decide)
  obtain ⟨s0p21, rp21, sp21, hps20, hpp21⟩ := partial_step_rep hpp20 (poseidon2.koala_bear.w24.INTERNAL.val.getD 20 0#u32)
  change PRep sp21 s0p21 rp21 (rounds (fun r => partialRound (internalC r)) 21 z5) at hpp21
  have hic21 := table_idxK poseidon2.koala_bear.w24.INTERNAL 21#usize 21 0#u32 rfl (by decide)
  obtain ⟨s0p22, rp22, sp22, hps21, hpp22⟩ := partial_step_rep hpp21 (poseidon2.koala_bear.w24.INTERNAL.val.getD 21 0#u32)
  change PRep sp22 s0p22 rp22 (rounds (fun r => partialRound (internalC r)) 22 z5) at hpp22
  let s10 := sp22; let s01 := s0p22; let rest1 := rp22
  have hp10 : PRep s10 s01 rest1 (rounds (fun r => partialRound (internalC r)) 22 z5) := hpp22
  try dsimp only at hp10
  obtain ⟨s11, hlp, R11, B11⟩ := last_partial_and_final0_blocks_rep hp10
  have R11' : Rep s11 (blockN_impl (fun k => (rounds (fun i => fullRound (finalC i)) 0 (rounds (fun r => partialRound (internalC r)) 23 z5) k + finalC 0 k) ^ 3)) := R11
  generalize rounds (fun r => partialRound (internalC r)) 23 z5 = zp at R11' ⊢
  obtain ⟨s12, s13, hm5, hf_f1, R13, B13⟩ := full_step_rounds (stepC := finalC) 0 (poseidon2.koala_bear.w24.FINAL.val.getD 1 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B11 R11'
  obtain ⟨s14, s15, hm6, hf_f2, R15, B15⟩ := full_step_rounds (stepC := finalC) 1 (poseidon2.koala_bear.w24.FINAL.val.getD 2 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B13 R13
  obtain ⟨s16, s17, hm7, hf_f3, R17, B17⟩ := full_step_rounds (stepC := finalC) 2 (poseidon2.koala_bear.w24.FINAL.val.getD 3 (Array.repeat 24#usize 0#u32)) (fun _ => rfl) B15 R15
  refine ⟨s17, ?_, R17, B17⟩
  unfold poseidon2.koala_bear.w24.permute_lanes
  rw [hm1, bind_ok, hi0, bind_ok, hf_i0, bind_ok,
      hm2, bind_ok, hi1, bind_ok, hf_i1, bind_ok,
      hm3, bind_ok, hi2, bind_ok, hf_i2, bind_ok,
      hm4, bind_ok, hi3, bind_ok, hf_i3, bind_ok,
      hcp, bind_ok_pair2]
  rw [hic0, bind_ok, hps0, bind_ok_pair2]
  rw [hic1, bind_ok, hps1, bind_ok_pair2]
  rw [hic2, bind_ok, hps2, bind_ok_pair2]
  rw [hic3, bind_ok, hps3, bind_ok_pair2]
  rw [hic4, bind_ok, hps4, bind_ok_pair2]
  rw [hic5, bind_ok, hps5, bind_ok_pair2]
  rw [hic6, bind_ok, hps6, bind_ok_pair2]
  rw [hic7, bind_ok, hps7, bind_ok_pair2]
  rw [hic8, bind_ok, hps8, bind_ok_pair2]
  rw [hic9, bind_ok, hps9, bind_ok_pair2]
  rw [hic10, bind_ok, hps10, bind_ok_pair2]
  rw [hic11, bind_ok, hps11, bind_ok_pair2]
  rw [hic12, bind_ok, hps12, bind_ok_pair2]
  rw [hic13, bind_ok, hps13, bind_ok_pair2]
  rw [hic14, bind_ok, hps14, bind_ok_pair2]
  rw [hic15, bind_ok, hps15, bind_ok_pair2]
  rw [hic16, bind_ok, hps16, bind_ok_pair2]
  rw [hic17, bind_ok, hps17, bind_ok_pair2]
  rw [hic18, bind_ok, hps18, bind_ok_pair2]
  rw [hic19, bind_ok, hps19, bind_ok_pair2]
  rw [hic20, bind_ok, hps20, bind_ok_pair2]
  rw [hic21, bind_ok, hps21, bind_ok_pair2]
  rw [hlp, bind_ok, hm5, bind_ok, hf1, bind_ok, hf_f1, bind_ok,
      hm6, bind_ok, hf2, bind_ok, hf_f2, bind_ok,
      hm7, bind_ok, hf3, bind_ok, hf_f3]

/-! ## The public function -/

/-- **`koala_bear::poseidon2::w24::permute` is Poseidon2.** On every state whose elements are below `pKB` (which the `KoalaBear` type
guarantees), the Rust returns without panicking, every output is below `pKB`, and the output is the
specification's permutation of the input. -/
theorem permute_correct (st : State) (hB : ∀ k < 24, con st k < pKB) :
    ∃ out : State, poseidon2.koala_bear.w24.permute st = .ok out ∧ (∀ k < 24, con out k < pKB) ∧
      ∀ k < 24, (con out k : FKB) = permutation (fun j => (con st j : FKB)) k := by
  have hp : pKB = 2130706433 := rfl
  obtain ⟨s1, h1, v1⟩ := init_blocks_ok st (Array.repeat 24#usize 0#u64) hB
  have Bs1 : ∀ k < 24, lane s1 k < 7 * pKB := fun k hk => by rw [v1 k hk]; exact blockN_impl_bound hB k hk
  have Rs1 : Rep s1 (blockN_impl (fun j => (con st j : FKB))) := fun k hk => by
    rw [v1 k hk]; exact blockN_impl_cast (fun _ _ => rfl) k hk
  obtain ⟨s2, h2, R2, B2⟩ := permute_lanes_rep Bs1 Rs1
  obtain ⟨out, h3, v3⟩ := cols_to_state_ok s2 st (fun k hk => by have := B2 k hk; omega)
  refine ⟨out, ?_, fun k hk => by rw [v3 k hk]; exact Nat.mod_lt _ (by decide), fun k hk => ?_⟩
  · unfold poseidon2.koala_bear.w24.permute
    simp only [h1, h2, h3, bind_ok]
  · rw [v3 k hk, cast_mod]
    exact columnsN_cast R2 k hk




end W24Impl

namespace W24

theorem width_val : poseidon2.koala_bear.w24.WIDTH.val = 24 := by
  unfold poseidon2.koala_bear.w24.WIDTH; rfl

theorem rate_val : poseidon2.koala_bear.w24.RATE.val = 16 := by
  unfold poseidon2.koala_bear.w24.RATE; rfl

theorem digest_val : poseidon2.koala_bear.w24.DIGEST.val = 8 := by
  unfold poseidon2.koala_bear.w24.DIGEST; rfl

def initC (r k : ℕ) : FKB :=
  conW (poseidon2.koala_bear.w24.INITIAL.val.getD r (Array.repeat 24#usize 0#u32)) k

def finC (r k : ℕ) : FKB :=
  conW (poseidon2.koala_bear.w24.FINAL.val.getD r (Array.repeat 24#usize 0#u32)) k

def intC (r : ℕ) : FKB := (poseidon2.koala_bear.w24.INTERNAL.val.getD r 0#u32).val

def diagC (k : ℕ) : FKB := conW poseidon2.koala_bear.w24.DIAG k

/-- Mathematical specification of width-24 KoalaBear Poseidon2. -/
def permutation (z : ℕ → FKB) : ℕ → FKB :=
  permutationW 6 23 initC finC intC diagC z

/-- Two-to-one compression: `permutation(left || right || 0..0 || domain)[..8]`. -/
def compressSpec (domain : FKB) (l r : ℕ → FKB) : ℕ → FKB :=
  permutation fun k =>
    if k < 8 then l k else if k < 16 then r (k - 8) else if k = 23 then domain else 0

/-- Width-24 sponge hash specification (`RATE = 16`, `DIGEST = 8`). -/
def hashSpec (domain : FKB) (xs : List FKB) : ℕ → FKB :=
  hashSpecW 16 (by decide) permutation domain xs


private theorem impl_block_eq (f : ℕ → FKB) : W24Impl.blockN_impl f = blockN f := rfl

private theorem impl_columns_eq (f : ℕ → FKB) (k : ℕ) :
    W24Impl.columnsN f k = columnsNW 6 f k := by
  unfold W24Impl.columnsN columnsNW
  simp [Finset.sum_range_succ]

private theorem impl_ext_eq (z : ℕ → FKB) :
    W24Impl.externalLayer z = externalLayerW 6 z := by
  funext k
  unfold W24Impl.externalLayer externalLayerW
  rw [impl_columns_eq, impl_block_eq]

private theorem impl_full_eq (rc z : ℕ → FKB) :
    W24Impl.fullRound rc z = fullRoundW 6 rc z := by
  unfold W24Impl.fullRound fullRoundW; exact impl_ext_eq _

private theorem impl_partial_eq (rc : FKB) (z : ℕ → FKB) :
    W24Impl.partialRound rc z = partialRoundW 24 diagC rc z := by
  funext k; unfold W24Impl.partialRound partialRoundW W24Impl.internalLayer internalLayerW diagC W24Impl.dg conW; rfl

private theorem impl_rounds_eq {s1 s2 : ℕ → (ℕ → FKB) → ℕ → FKB}
    (hs : ∀ r z, s1 r z = s2 r z) :
    ∀ n z, W24Impl.rounds s1 n z = roundsKB s2 n z := by
  intro n; induction n with
  | zero => intro z; rfl
  | succ n ih => intro z; unfold W24Impl.rounds roundsKB; rw [ih, hs]

private theorem impl_perm_eq (z : ℕ → FKB) :
    W24Impl.permutation z = permutation z := by
  unfold W24Impl.permutation permutation permutationW
  rw [impl_ext_eq]
  rw [impl_rounds_eq (fun r w => impl_full_eq _ w)]
  rw [impl_rounds_eq (fun r w => impl_partial_eq _ w)]
  rw [impl_rounds_eq (fun r w => impl_full_eq _ w)]
  rfl

/-- **`koala_bear::poseidon2::w24::permute`** never panics or overflows on canonical inputs,
returns canonical outputs, and equals the width-24 Poseidon2 permutation. -/
theorem permute_correct (st : Array solmath_fields.koala_bear.KoalaBear 24#usize)
    (hB : ∀ k < 24, conW st k < pKB) :
    ∃ out, poseidon2.koala_bear.w24.permute st = .ok out ∧
      (∀ k < 24, conW out k < pKB) ∧
      ∀ k < 24, (conW out k : FKB) = permutation (fun j => (conW st j : FKB)) k := by
  obtain ⟨out, hok, hcan, hval⟩ := W24Impl.permute_correct st hB
  exact ⟨out, hok, hcan, fun k hk => by rw [← impl_perm_eq]; exact hval k hk⟩

theorem permute_rep {st : Array solmath_fields.koala_bear.KoalaBear 24#usize} {z : ℕ → FKB} (h : RepSW st z) :
    ∃ out, poseidon2.koala_bear.w24.permute st = .ok out ∧ RepSW out (permutation z) := by
  obtain ⟨out, ho, Bo, Vo⟩ := permute_correct st (fun k hk => (h k hk).1)
  refine ⟨out, ho, fun k hk => ⟨Bo k hk, ?_⟩⟩
  rw [Vo k hk]
  exact permutationW_agree (by decide) initC finC intC diagC (fun j hj => (h j hj).2) k hk

/-- **`koala_bear::poseidon2::w24::compress`** equals `compressSpec` on canonical inputs. -/
theorem compress_correct (domain : solmath_fields.koala_bear.KoalaBear)
    (left right : Array solmath_fields.koala_bear.KoalaBear 8#usize)
    (hd : domain.val < pKB) (hl : ∀ k < 8, conW left k < pKB) (hr : ∀ k < 8, conW right k < pKB) :
    ∃ d, poseidon2.koala_bear.w24.compress domain left right = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧
        (conW d k : FKB) =
          compressSpec domain.val (fun j => (conW left j : FKB)) (fun j => (conW right j : FKB)) k := by
  let w : ℕ → FKB := fun k =>
    if k < 8 then (conW left k : FKB) else if k < 16 then (conW right (k - 8) : FKB) else 0
  obtain ⟨st1, h1, R1⟩ : ∃ st1,
      poseidon2.koala_bear.w24.compress_loop left right
        (Array.repeat 24#usize solmath_fields.koala_bear.KoalaBear.ZERO) 0#usize = .ok st1 ∧ RepSW st1 w := by
    unfold poseidon2.koala_bear.w24.compress_loop
    refine loop_spec (fun x => poseidon2.koala_bear.w24.compress_loop.body left right x.1 x.2)
      (fun n x => x.2.val + n = 8 ∧
        RepSW x.1 fun k => if k < x.2.val then (conW left k : FKB)
          else if 8 ≤ k ∧ k < 8 + x.2.val then (conW right (k - 8) : FKB) else 0)
      (fun st1 => RepSW st1 w) ?_ ?_ 8
      (Array.repeat 24#usize solmath_fields.koala_bear.KoalaBear.ZERO, 0#usize)
      ⟨rfl, fun k hk => by
        obtain ⟨B, V⟩ := zero_repSW 24#usize k hk
        refine ⟨B, V.trans ?_⟩
        simp⟩
    · rintro n ⟨u, i⟩ ⟨hn, hR⟩
      dsimp only at hn hR ⊢
      have hi : i.val < 8 := by omega
      have hlt : i < poseidon2.koala_bear.w24.DIGEST := by
        change i.val < poseidon2.koala_bear.w24.DIGEST.val; rw [digest_val]; exact hi
      have ei8 : (core.num.Usize.wrapping_add i poseidon2.koala_bear.w24.DIGEST).val = i.val + 8 := by
        rw [addU (by rw [digest_val]; omega), digest_val]
      obtain ⟨xl, exl, vxl⟩ := idxU32W left i hi
      obtain ⟨xr, exr, vxr⟩ := idxU32W right i hi
      have hupd2 := updU32W (Aeneas.Std.Array.set u i xl)
        (core.num.Usize.wrapping_add i poseidon2.koala_bear.w24.DIGEST) xr
        (by rw [ei8]; change i.val + 8 < 24; omega)
      unfold poseidon2.koala_bear.w24.compress_loop.body
      simp only [hlt, ↓reduceIte, exl, exr, updU32W u i xl (by change i.val < 24; omega),
        hupd2, lift, bind_ok]
      refine ⟨_, rfl, by rw [nextW (W := 24#usize) (by decide) i (by change i.val < 24; omega)]; omega, ?_⟩
      dsimp only
      rw [nextW (W := 24#usize) (by decide) i (by change i.val < 24; omega)]
      have R1' := repSW_set hR i xl (by change i.val < 24; omega) (by rw [vxl]; exact hl i.val hi)
      have R2' := repSW_set R1' (core.num.Usize.wrapping_add i poseidon2.koala_bear.w24.DIGEST) xr
        (by rw [ei8]; change i.val + 8 < 24; omega) (by rw [vxr]; exact hr i.val hi)
      intro k hk
      obtain ⟨B, V⟩ := R2' k hk
      refine ⟨B, V.trans ?_⟩
      dsimp only; rw [ei8, vxl, vxr]
      by_cases h1 : k = i.val + 8
      · subst h1
        simp [show i.val + 8 - 8 = i.val by omega, show ¬ i.val + 8 < i.val + 1 by omega,
          show i.val + 8 < 8 + (i.val + 1) by omega]
      · rw [ite_eq_right h1]
        by_cases h2 : k = i.val
        · subst h2; simp
        · rw [ite_eq_right h2]
          by_cases c1 : k < i.val
          · simp [c1, show k < i.val + 1 by omega]
          · simp [c1, show ¬ k < i.val + 1 by omega,
              show (8 ≤ k ∧ k < 8 + (i.val + 1)) ↔ (8 ≤ k ∧ k < 8 + i.val) by omega]
    · rintro ⟨u, i⟩ ⟨hn, hR⟩
      dsimp only at hn hR ⊢
      have hnl : ¬ i < poseidon2.koala_bear.w24.DIGEST := by
        change ¬ i.val < poseidon2.koala_bear.w24.DIGEST.val; rw [digest_val]; omega
      unfold poseidon2.koala_bear.w24.compress_loop.body
      simp only [hnl, ↓reduceIte]
      refine ⟨u, rfl, fun k hk => ?_⟩
      obtain ⟨B, V⟩ := hR k hk
      refine ⟨B, V.trans ?_⟩
      dsimp only [w]
      have hi8 : i.val = 8 := by omega
      rw [hi8]
      by_cases h : k < 8
      · simp [h]
      · by_cases h2 : k < 16
        · simp [h, h2, show 8 ≤ k ∧ k < 8 + 8 by omega]
        · simp [h, h2]
  have R2 : RepSW (Aeneas.Std.Array.set st1 23#usize domain)
      (fun k => if k < 8 then (conW left k : FKB) else if k < 16 then (conW right (k - 8) : FKB)
        else if k = 23 then domain.val else 0) := by
    have R' := repSW_set R1 23#usize domain (by decide) hd
    intro k hk
    obtain ⟨B, V⟩ := R' k hk
    refine ⟨B, V.trans ?_⟩
    dsimp only [w]
    by_cases h23 : k = 23
    · subst h23; simp
    · simp [h23]
  obtain ⟨st3, h3, R3⟩ := permute_rep R2
  obtain ⟨d, hd', Rd⟩ := digest8_rep (by decide) poseidon2.koala_bear.w24.digest (fun _ => rfl) R3
  refine ⟨d, ?_, Rd⟩
  unfold poseidon2.koala_bear.w24.compress
  dsimp only
  rw [h1, bind_ok, updU32W st1 23#usize domain (by decide), bind_ok, h3, bind_ok, hd']

/-- **`koala_bear::poseidon2::w24::hash`** equals `hashSpec` for every input slice. -/
theorem hash_correct (domain : solmath_fields.koala_bear.KoalaBear) (hd : domain.val < pKB)
    (input : Slice solmath_fields.koala_bear.KoalaBear) :
    let xs := input.val.map fun x => (x.val : FKB)
    ∃ d, poseidon2.koala_bear.w24.hash domain input = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = hashSpec domain.val xs k :=
  hash_generic 24#usize 16#usize (by decide) (by decide) (by decide)
    permutation
    poseidon2.koala_bear.w24.permute (fun _ _ => permute_rep)
    poseidon2.koala_bear.w24.digest (fun _ _ => digest8_rep (by decide) poseidon2.koala_bear.w24.digest (fun _ => rfl))
    (fun input x => poseidon2.koala_bear.w24.hash_loop0_loop0.body input x.1 x.2.1 x.2.2)
    (fun input st at_ lane => by
      unfold poseidon2.koala_bear.w24.hash_loop0_loop0.body poseidon2.koala_bear.w24.RATE; rfl)
    (fun input x => poseidon2.koala_bear.w24.hash_loop0.body input x.1 x.2)
    (fun input st at_ => by
      unfold poseidon2.koala_bear.w24.hash_loop0.body poseidon2.koala_bear.w24.hash_loop0_loop0; rfl)
    poseidon2.koala_bear.w24.hash
    (fun domain input => by
      unfold poseidon2.koala_bear.w24.hash poseidon2.koala_bear.w24.hash_loop0
        poseidon2.koala_bear.w24.RATE; rfl)
    domain hd input

/-- **`koala_bear::poseidon2::w24::merkle::leaf`** delegates directly to `w24::hash`. -/
theorem merkle_leaf_correct (domain : solmath_fields.koala_bear.KoalaBear) (hd : domain.val < pKB)
    (input : Slice solmath_fields.koala_bear.KoalaBear) :
    let xs := input.val.map fun x => (x.val : FKB)
    ∃ d, poseidon2.koala_bear.w24.merkle.leaf domain input = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = hashSpec domain.val xs k := by
  unfold poseidon2.koala_bear.w24.merkle.leaf
  exact hash_correct domain hd input

/-- **`koala_bear::poseidon2::w24::merkle::node`** compresses with `NODE_DOMAIN = 2`. -/
theorem merkle_node_correct (left right : Array solmath_fields.koala_bear.KoalaBear 8#usize)
    (hl : ∀ k < 8, conW left k < pKB) (hr : ∀ k < 8, conW right k < pKB) :
    ∃ d, poseidon2.koala_bear.w24.merkle.node left right = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧
        (conW d k : FKB) = compressSpec (2 : FKB) (fun j => (conW left j : FKB)) (fun j => (conW right j : FKB)) k := by
  unfold poseidon2.koala_bear.w24.merkle.node poseidon2.koala_bear.w24.merkle.NODE_DOMAIN
  rw [koala_bear_reduce]
  obtain ⟨d2, hd2, hB2, -, hV2⟩ := KoalaBear.reduce_correct 2#u64
  have hv2 : d2.val = 2 := by
    have := congrArg ZMod.val hV2
    rwa [ZMod.val_natCast_of_lt hB2, ZMod.val_natCast_of_lt (by decide : (2#u64).val < pKB)] at this
  rw [hd2, bind_ok]
  have h2F : (2 : FKB) = (d2.val : FKB) := by rw [hv2]; norm_num
  rw [h2F]
  exact compress_correct d2 left right hB2 hl hr

/-- **`koala_bear::poseidon2::w24::merkle::root_from_path`** folds `leaf_digest` along `path` using the bits of `index`. -/
theorem merkle_root_from_path_correct
    (leaf_digest : Array solmath_fields.koala_bear.KoalaBear 8#usize) (index : U64)
    (path : Slice (Array solmath_fields.koala_bear.KoalaBear 8#usize))
    (hleaf : ∀ k < 8, conW leaf_digest k < pKB)
    (hpath : ∀ j < path.val.length, ∀ k < 8, conW (path.val.getD j (Array.repeat 8#usize 0#u32)) k < pKB) :
    ∃ d, poseidon2.koala_bear.w24.merkle.root_from_path leaf_digest index path = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧
        (conW d k : FKB) = merkleRootSpecKB (compressSpec (2 : FKB)) (fun m => (conW leaf_digest m : FKB)) index.val
          (path.val.map fun s m => (conW s m : FKB)) k := by
  unfold poseidon2.koala_bear.w24.merkle.root_from_path poseidon2.koala_bear.w24.merkle.root_from_path_loop
  exact merkle_root_from_path_generic (compressSpec (2 : FKB))
    (fun l1 l2 r1 r2 hl hr k hk => by
      unfold compressSpec; apply permutationW_agree (by decide) initC finC intC diagC (fun j hj => ?_) k (by omega)
      split_ifs with h1 h2 h23
      · exact hl j h1
      · exact hr (j - 8) (by omega)
      · rfl
      · rfl)
    poseidon2.koala_bear.w24.merkle.node merkle_node_correct
    (fun p x => poseidon2.koala_bear.w24.merkle.root_from_path_loop.body p x.1 x.2.1 x.2.2)
    (fun _ _ _ _ => rfl)
    leaf_digest index path hleaf hpath

/-- **`koala_bear::poseidon2::w24::merkle::verify_path`** returns `true` iff `path.len == depth`,
`index < 2^depth`, and the computed Merkle root equals `root`. -/
theorem merkle_verify_path_correct
    (root leaf_digest : Array solmath_fields.koala_bear.KoalaBear 8#usize) (index : U64)
    (path : Slice (Array solmath_fields.koala_bear.KoalaBear 8#usize)) (depth : Usize)
    (hroot : ∀ k < 8, conW root k < pKB) (hleaf : ∀ k < 8, conW leaf_digest k < pKB)
    (hpath : ∀ j < path.val.length, ∀ k < 8, conW (path.val.getD j (Array.repeat 8#usize 0#u32)) k < pKB) :
    ∃ b : Bool, poseidon2.koala_bear.w24.merkle.verify_path root leaf_digest index path depth = .ok b ∧
      (b = true ↔ path.val.length = depth.val ∧ index.val < 2 ^ depth.val ∧
        ∀ k < 8, (conW root k : FKB) =
          merkleRootSpecKB (compressSpec (2 : FKB)) (fun m => (conW leaf_digest m : FKB)) index.val
            (path.val.map fun s m => (conW s m : FKB)) k) :=
  merkle_verify_path_generic poseidon2.koala_bear.w24.DIGEST digest_val (compressSpec (2 : FKB))
    poseidon2.koala_bear.w24.merkle.root_from_path merkle_root_from_path_correct
    poseidon2.koala_bear.w24.merkle.verify_path_loop0.body poseidon2.koala_bear.w24.merkle.verify_path_loop1.body
    (fun _ _ _ => by unfold poseidon2.koala_bear.w24.merkle.verify_path_loop0.body; simp only [solmath_fields.koala_bear.KoalaBear.get, bind_ok])
    (fun _ _ _ => by unfold poseidon2.koala_bear.w24.merkle.verify_path_loop1.body; simp only [solmath_fields.koala_bear.KoalaBear.get, bind_ok])
    poseidon2.koala_bear.w24.merkle.verify_path
    (fun _ _ _ _ _ => by
      unfold poseidon2.koala_bear.w24.merkle.verify_path
        poseidon2.koala_bear.w24.merkle.verify_path_loop0
        poseidon2.koala_bear.w24.merkle.verify_path_loop1; rfl)
    root leaf_digest index path depth hroot hleaf hpath

end W24

#print axioms W16.merkle_leaf_correct
#print axioms W16.merkle_node_correct
#print axioms W16.merkle_root_from_path_correct
#print axioms W16.merkle_verify_path_correct
#print axioms W24.merkle_leaf_correct
#print axioms W24.merkle_node_correct
#print axioms W24.merkle_root_from_path_correct
#print axioms W24.merkle_verify_path_correct

#print axioms W16.permute_correct
#print axioms W16.compress_correct
#print axioms W16.hash_correct
#print axioms W24.permute_correct
#print axioms W24.compress_correct
#print axioms W24.hash_correct

end SolmathHash.Correct.KoalaBearPoseidon
