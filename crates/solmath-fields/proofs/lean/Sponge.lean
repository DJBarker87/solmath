import Field
import Poseidon

/-! # `poseidon2::compress` and `poseidon2::hash`

Both wrappers are stated over the specification `permutation` of `Poseidon.lean`. A state is a
function on lane numbers; a digest is lanes `0..9` of the final state. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathHash.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result
open SolmathFields.Correct SolmathHash SolmathHash.DepBridge

/-! ## Specification -/

/-- Add the chunk `c` into lanes `0 .. c.length - 1`. -/
def addChunk (c : List F) (z : ℕ → F) (k : ℕ) : F := if k < c.length then z k + c.getD k 0 else z k

/-- The sponge: add the next 14 inputs (or fewer, at the end) into the rate lanes, permute, repeat. -/
def absorb : List F → (ℕ → F) → ℕ → F
  | [], z => z
  | x :: xs, z => absorb ((x :: xs).drop 14) (permutation (addChunk ((x :: xs).take 14) z))
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- **`hash` specification.** Lane 14 holds the domain and lane 15 the input length; an empty input
is permuted once; otherwise the input is absorbed 14 elements at a time with one permutation per chunk.
The digest is lanes `0..9`. -/
def hashSpec (domain : F) (xs : List F) : ℕ → F :=
  let z0 : ℕ → F := fun k => if k = 14 then domain else if k = 15 then (xs.length : F) else 0
  absorb xs (if xs = [] then permutation z0 else z0)

/-- **`compress` specification.** Lanes `0..9` hold `left`, lanes `10..19` hold `right`, lane 23 holds the
domain, the other lanes are zero; the digest is lanes `0..9` of the permuted state. -/
def compressSpec (domain : F) (l r : ℕ → F) : ℕ → F :=
  permutation fun k => if k < 10 then l k else if k < 20 then r (k - 10) else if k = 23 then domain else 0

/-! ## The permutation reads only lanes `0..23` -/

def Agree (z w : ℕ → F) : Prop := ∀ k < 24, z k = w k

theorem blockN_agree {z w : ℕ → F} (h : Agree z w) : Agree (blockN z) (blockN w) := by
  intro k hk
  unfold blockN
  simp only []
  rw [h (4 * (k / 4)) (by omega), h (4 * (k / 4) + 1) (by omega), h (4 * (k / 4) + 2) (by omega),
    h (4 * (k / 4) + 3) (by omega)]

theorem columnsN_agree {z w : ℕ → F} (h : Agree z w) : Agree (columnsN z) (columnsN w) := by
  intro k hk
  unfold columnsN
  rw [h k hk, h (k % 4) (by omega), h (k % 4 + 4) (by omega), h (k % 4 + 8) (by omega),
    h (k % 4 + 12) (by omega), h (k % 4 + 16) (by omega), h (k % 4 + 20) (by omega)]

theorem external_agree {z w : ℕ → F} (h : Agree z w) : Agree (externalLayer z) (externalLayer w) :=
  columnsN_agree (blockN_agree h)

theorem fullRound_agree (rc : ℕ → F) {z w : ℕ → F} (h : Agree z w) :
    Agree (fullRound rc z) (fullRound rc w) :=
  external_agree fun k hk => by rw [h k hk]

theorem partialRound_agree (rc : F) {z w : ℕ → F} (h : Agree z w) :
    Agree (partialRound rc z) (partialRound rc w) := by
  intro k hk
  unfold partialRound internalLayer
  have hs : ∑ j ∈ Finset.range 24, (if j = 0 then (z 0 + rc) ^ 5 else z j) =
      ∑ j ∈ Finset.range 24, (if j = 0 then (w 0 + rc) ^ 5 else w j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [h j hj, h 0 (by omega)]
  rw [hs]
  by_cases k0 : k = 0 <;> simp only [k0, ↓reduceIte, h 0 (by omega), h k hk]

theorem rounds_agree (step : ℕ → (ℕ → F) → ℕ → F)
    (hs : ∀ r (z w : ℕ → F), Agree z w → Agree (step r z) (step r w)) :
    ∀ n (z w : ℕ → F), Agree z w → Agree (rounds step n z) (rounds step n w) := by
  intro n
  induction n with
  | zero => intro z w h; exact h
  | succ n ih => intro z w h; exact hs n _ _ (ih z w h)

theorem permutation_agree {z w : ℕ → F} (h : Agree z w) : Agree (permutation z) (permutation w) := by
  unfold permutation
  apply rounds_agree _ (fun r _ _ => fullRound_agree (finalC r)) 4
  apply rounds_agree _ (fun r _ _ => partialRound_agree (internalC r)) 22
  apply rounds_agree _ (fun r _ _ => fullRound_agree (initialC r)) 4
  exact external_agree h

theorem addChunk_agree (c : List F) {z w : ℕ → F} (h : Agree z w) : Agree (addChunk c z) (addChunk c w) := by
  intro k hk; unfold addChunk; rw [h k hk]

theorem absorb_agree : ∀ (xs : List F) (z w : ℕ → F), Agree z w → Agree (absorb xs z) (absorb xs w)
  | [], z, w, h => by unfold absorb; exact h
  | x :: xs, z, w, h => by
    unfold absorb
    exact absorb_agree _ _ _ (permutation_agree (addChunk_agree _ h))
termination_by xs => xs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-! ## States of the Rust -/

/-- The lanes of `st` are canonical and represent `z`. -/
def RepS (st : State) (z : ℕ → F) : Prop := ∀ k < 24, con st k < p ∧ (con st k : F) = z k

theorem permute_rep {st : State} {z : ℕ → F} (h : RepS st z) :
    ∃ out, poseidon2.m31.permute st = .ok out ∧ RepS out (permutation z) := by
  obtain ⟨out, ho, Bo, Vo⟩ := permute_correct st (fun k hk => (h k hk).1)
  refine ⟨out, ho, fun k hk => ⟨Bo k hk, ?_⟩⟩
  rw [Vo k hk]
  exact permutation_agree (fun j hj => (h j hj).2) k hk

theorem stlen (st : State) : st.val.length = 24 := by have h := st.property; simpa using h

theorem st_idx (st : State) (i : Usize) (h : i.val < 24) :
    ∃ x, Array.index_usize st i = .ok x ∧ x.val = con st i.val := by
  refine ⟨_, index_ok st i h, ?_⟩
  unfold con
  rw [List.getD_eq_getElem _ _ (by rw [stlen]; exact h)]

theorem con_set (st : State) (i : Usize) (v : U32) (h : i.val < 24) (k : ℕ) :
    con (Aeneas.Std.Array.set st i v) k = if k = i.val then v.val else con st k := by
  unfold con
  rw [Array.set_val_eq]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, stlen]; exact h),
      List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem st_upd (st : State) (i : Usize) (v : U32) (h : i.val < 24) :
    Array.update st i v = .ok (Aeneas.Std.Array.set st i v) := by
  obtain ⟨a', h1, h2⟩ := update_ok st i v h
  rw [h1]; congr 1
  exact Aeneas.Std.Array.ext _ _ (by rw [h2, Array.set_val_eq])

/-- The digest: lanes `0..9` of a state. -/
def dig (d : Array solmath_fields.m31.M31 10#usize) (k : ℕ) : ℕ := (d.val.getD k 0#u32).val

theorem digest_rep {st : State} {z : ℕ → F} (h : RepS st z) :
    ∃ d, poseidon2.m31.digest st = .ok d ∧ ∀ k < 10, dig d k < p ∧ (dig d k : F) = z k := by
  obtain ⟨m0, e0, v0⟩ := st_idx st 0#usize (by decide)
  obtain ⟨m1, e1, v1⟩ := st_idx st 1#usize (by decide)
  obtain ⟨m2, e2, v2⟩ := st_idx st 2#usize (by decide)
  obtain ⟨m3, e3, v3⟩ := st_idx st 3#usize (by decide)
  obtain ⟨m4, e4, v4⟩ := st_idx st 4#usize (by decide)
  obtain ⟨m5, e5, v5⟩ := st_idx st 5#usize (by decide)
  obtain ⟨m6, e6, v6⟩ := st_idx st 6#usize (by decide)
  obtain ⟨m7, e7, v7⟩ := st_idx st 7#usize (by decide)
  obtain ⟨m8, e8, v8⟩ := st_idx st 8#usize (by decide)
  obtain ⟨m9, e9, v9⟩ := st_idx st 9#usize (by decide)
  refine ⟨Array.make 10#usize [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9], ?_, ?_⟩
  · unfold poseidon2.m31.digest
    simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, bind_ok]
  · intro k hk
    interval_cases k
    · change m0.val < p ∧ (m0.val : F) = _; rw [v0]; exact h 0 (by omega)
    · change m1.val < p ∧ (m1.val : F) = _; rw [v1]; exact h 1 (by omega)
    · change m2.val < p ∧ (m2.val : F) = _; rw [v2]; exact h 2 (by omega)
    · change m3.val < p ∧ (m3.val : F) = _; rw [v3]; exact h 3 (by omega)
    · change m4.val < p ∧ (m4.val : F) = _; rw [v4]; exact h 4 (by omega)
    · change m5.val < p ∧ (m5.val : F) = _; rw [v5]; exact h 5 (by omega)
    · change m6.val < p ∧ (m6.val : F) = _; rw [v6]; exact h 6 (by omega)
    · change m7.val < p ∧ (m7.val : F) = _; rw [v7]; exact h 7 (by omega)
    · change m8.val < p ∧ (m8.val : F) = _; rw [v8]; exact h 8 (by omega)
    · change m9.val < p ∧ (m9.val : F) = _; rw [v9]; exact h 9 (by omega)

theorem zero_rep : RepS (Array.repeat 24#usize solmath_fields.m31.M31.ZERO) (fun _ => 0) := by
  intro k hk
  have : con (Array.repeat 24#usize solmath_fields.m31.M31.ZERO) k = 0 := by
    unfold con solmath_fields.m31.M31.ZERO
    rw [Array.repeat_val, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_replicate]; rfl
  rw [this]; exact ⟨by decide, by simp⟩

theorem rep_set {st : State} {z : ℕ → F} (h : RepS st z) (i : Usize) (v : U32) (hi : i.val < 24)
    (hv : v.val < p) : RepS (Aeneas.Std.Array.set st i v) (fun k => if k = i.val then (v.val : F) else z k) := by
  intro k hk
  rw [con_set st i v hi]
  dsimp only
  by_cases e : k = i.val
  · rw [if_pos e, if_pos e]; exact ⟨hv, rfl⟩
  · rw [if_neg e, if_neg e]; exact h k hk

theorem succ_val {a L : Usize} (h : a.val < L.val) : (core.num.Usize.wrapping_add a 1#usize).val = a.val + 1 := by
  rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_def]
  have hb := L.hBounds
  exact Nat.mod_eq_of_lt (by change a.val + 1 < _; omega)

/-! ## `compress` -/

theorem digest_c : poseidon2.m31.DIGEST.val = 10 := by unfold poseidon2.m31.DIGEST; rfl

/-- **`poseidon2::compress` is `compressSpec`.** For canonical inputs it returns without panicking,
the digest is canonical, and it equals the specification. -/
theorem compress_correct (domain : solmath_fields.m31.M31) (left right : Array solmath_fields.m31.M31 10#usize)
    (hd : domain.val < p) (hl : ∀ k < 10, dig left k < p) (hr : ∀ k < 10, dig right k < p) :
    ∃ d, poseidon2.m31.compress domain left right = .ok d ∧
      ∀ k < 10, dig d k < p ∧
        (dig d k : F) = compressSpec domain.val (fun j => (dig left j : F)) (fun j => (dig right j : F)) k := by
  -- the loop writes left into lanes 0..9 and right into lanes 10..19
  let w : ℕ → F := fun k => if k < 10 then (dig left k : F) else if k < 20 then (dig right (k - 10) : F) else 0
  have llen : left.val.length = 10 := by have h := left.property; simpa using h
  have rlen : right.val.length = 10 := by have h := right.property; simpa using h
  obtain ⟨st1, h1, R1⟩ : ∃ st1, poseidon2.m31.compress_loop left right (Array.repeat 24#usize solmath_fields.m31.M31.ZERO) 0#usize
      = .ok st1 ∧ RepS st1 w := by
    unfold poseidon2.m31.compress_loop
    refine loop_spec _ (fun n x => x.2.val + n = 10 ∧
        RepS x.1 (fun k => if k < x.2.val then (dig left k : F) else
          if 10 ≤ k ∧ k < 10 + x.2.val then (dig right (k - 10) : F) else 0))
      (fun t => RepS t w) ?_ ?_ 10 _ ⟨rfl, ?_⟩
    · rintro n ⟨u, i⟩ ⟨hn, hR⟩
      dsimp only at hn hR ⊢
      have hi : i.val < 10 := by omega
      have hlt : i < poseidon2.m31.DIGEST := by change i.val < poseidon2.m31.DIGEST.val; rw [digest_c]; exact hi
      have il := index_ok left i (by change i.val < 10; exact hi)
      have ir := index_ok right i (by change i.val < 10; exact hi)
      have vl : (left.val[i.val]'(by omega)).val = dig left i.val := by
        unfold dig; rw [List.getD_eq_getElem]
      have vr : (right.val[i.val]'(by omega)).val = dig right i.val := by
        unfold dig; rw [List.getD_eq_getElem]
      have e10 : (core.num.Usize.wrapping_add i poseidon2.m31.DIGEST).val = i.val + 10 := by
        rw [addU (by rw [digest_c]; omega), digest_c]
      unfold poseidon2.m31.compress_loop.body
      simp only [hlt, ↓reduceIte, il, ir, bind_ok, lift, st_upd u i _ (by omega)]
      rw [st_upd (Aeneas.Std.Array.set u i _) (core.num.Usize.wrapping_add i poseidon2.m31.DIGEST) _
        (by rw [e10]; omega), bind_ok]
      refine ⟨_, rfl, ?_, ?_⟩
      · dsimp only; rw [next i (by omega)]; omega
      · dsimp only
        rw [next i (by omega)]
        have R' := rep_set (rep_set hR i _ (by omega) (by rw [vl]; exact hl _ hi)) _ _
          (by rw [e10]; omega) (by rw [vr]; exact hr _ hi)
        intro k hk
        obtain ⟨B, V⟩ := R' k hk
        refine ⟨B, V.trans ?_⟩
        rw [e10, vl, vr]
        dsimp only
        split_ifs <;> (try subst_vars) <;> first | rfl | (exfalso; omega) | simp
    · rintro ⟨u, i⟩ ⟨hn, hR⟩
      dsimp only at hn hR ⊢
      have hi : i.val = 10 := by omega
      have hlt : ¬ i < poseidon2.m31.DIGEST := by change ¬ i.val < poseidon2.m31.DIGEST.val; rw [digest_c]; omega
      unfold poseidon2.m31.compress_loop.body
      simp only [hlt, ↓reduceIte]
      refine ⟨u, rfl, fun k hk => ?_⟩
      obtain ⟨B, V⟩ := hR k hk
      refine ⟨B, V.trans ?_⟩
      simp only [w, hi]
      split_ifs <;> (try subst_vars) <;> first | rfl | (exfalso; omega) | simp
    · intro k hk
      obtain ⟨B, V⟩ := zero_rep k hk
      refine ⟨B, V.trans ?_⟩
      dsimp only
      rw [if_neg (by change ¬ k < 0; omega), if_neg (by change ¬ (10 ≤ k ∧ k < 10 + 0); omega)]
  have R2 := rep_set R1 23#usize domain (by decide) hd
  obtain ⟨st3, h3, R3⟩ := permute_rep R2
  obtain ⟨d, hd', Rd⟩ := digest_rep R3
  refine ⟨d, ?_, fun k hk => ⟨(Rd k hk).1, ?_⟩⟩
  · unfold poseidon2.m31.compress
    dsimp only
    rw [h1, bind_ok, st_upd st1 23#usize domain (by decide), bind_ok, h3, bind_ok, hd']
  · rw [(Rd k hk).2]
    unfold compressSpec
    apply permutation_agree _ k (by omega)
    intro j hj
    change (if j = 23 then (domain.val : F) else w j) = _
    simp only [w]
    split_ifs <;> (try subst_vars) <;> first | rfl | (exfalso; omega) | simp

#print axioms compress_correct

/-! ## `hash` -/

theorem rate_c : poseidon2.m31.RATE.val = 14 := by unfold poseidon2.m31.RATE; rfl

theorem castU64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  have h := x.bv.isLt
  cases System.Platform.numBits_eq with
  | inl e => simp only [e] at h; omega
  | inr e => simp only [e] at h; omega

theorem slice_idx (s : Slice solmath_fields.m31.M31) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok (s.val[i.val]) := by
  unfold Slice.index_usize; simp [h]

theorem imu (st : State) (i : Usize) (h : i.val < 24) :
    Array.index_mut_usize st i = .ok (st.val[i.val]'(by rw [stlen]; exact h), Aeneas.Std.Array.set st i) := by
  unfold Array.index_mut_usize
  rw [index_ok st i h, Std.bind_tc_ok]

theorem absorb_cons (ys : List F) (h : ys ≠ []) (z : ℕ → F) :
    absorb ys z = absorb (ys.drop 14) (permutation (addChunk (ys.take 14) z)) := by
  cases ys with
  | nil => exact absurd rfl h
  | cons y ys => rw [absorb]

/-- One chunk: the inner loop adds `min 14 (L - at)` inputs into lanes `0..`. -/
theorem chunk_loop (input : Slice solmath_fields.m31.M31) (hin : ∀ j < input.val.length, (input.val.getD j 0#u32).val < p)
    (st : State) (z : ℕ → F) (R : RepS st z) (at0 : Usize) (hat : at0.val < input.val.length) :
    ∃ y : State × Usize, poseidon2.m31.hash_loop0_loop0 input st at0 0#usize = .ok y ∧
      y.2.val = at0.val + min 14 (input.val.length - at0.val) ∧
      RepS y.1 (addChunk (((input.val.map fun x => (x.val : F)).drop at0.val).take 14) z) := by
  let xs := input.val.map fun x => (x.val : F)
  let L := input.val.length
  have hL : (Slice.len input).val = L := Slice.len_val input
  have cget : ∀ n k, k < n → at0.val + n ≤ L →
      ((xs.drop at0.val).take n).getD k 0 = ((input.val.getD (at0.val + k) 0#u32).val : F) := by
    intro n k hk hn
    have h1 : at0.val + k < input.val.length := by omega
    simp only [xs, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, List.getElem?_map,
      hk, ↓reduceIte, List.getElem?_eq_getElem h1, Option.map_some, Option.getD_some]
  have clen : ∀ n, at0.val + n ≤ L → ((xs.drop at0.val).take n).length = n := by
    intro n hn; simp only [xs, List.length_take, List.length_drop, List.length_map]; omega
  unfold poseidon2.m31.hash_loop0_loop0
  refine loop_spec _ (fun n (x : State × Usize × Usize) => x.2.2.val ≤ 14 ∧ x.2.1.val = at0.val + x.2.2.val ∧ x.2.1.val ≤ L ∧
        n = min (14 - x.2.2.val) (L - x.2.1.val) ∧ RepS x.1 (addChunk ((xs.drop at0.val).take x.2.2.val) z))
      (fun (y : State × Usize) => y.2.val = at0.val + min 14 (L - at0.val) ∧
        RepS y.1 (addChunk ((xs.drop at0.val).take 14) z)) ?_ ?_ (min 14 (L - at0.val)) (st, at0, 0#usize)
      ⟨by simp, by simp, hat.le, by simp, fun k hk => ?_⟩
  · rintro n ⟨u, a, lane⟩ ⟨h14, ha, hle, hn, hR⟩
    dsimp only at h14 ha hle hn hR ⊢
    have hl : lane.val < 14 := by omega
    have hal : a.val < L := by omega
    have hlt : lane < poseidon2.m31.RATE := by change lane.val < poseidon2.m31.RATE.val; rw [rate_c]; exact hl
    have hlt2 : a < Slice.len input := by change a.val < (Slice.len input).val; rw [hL]; exact hal
    obtain ⟨x, ex, vx⟩ := st_idx u lane (by omega)
    obtain ⟨y, ey, vy⟩ : ∃ y, Slice.index_usize input a = .ok y ∧ input.val.getD a.val 0#u32 = y :=
      ⟨_, slice_idx input a hal, List.getD_eq_getElem _ _ hal⟩
    have Bx : x.val < p := by rw [vx]; exact (hR _ (by omega)).1
    have By : y.val < p := by rw [← vy]; exact hin _ hal
    obtain ⟨r, er, Br, Vr⟩ := add_correct x y Bx By
    unfold poseidon2.m31.hash_loop0_loop0.body
    simp only [hlt, hlt2, ↓reduceIte, ex, ey, m31_add, er, bind_ok, lift, st_upd u lane r (by omega)]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [next lane (by omega)]; omega
    · dsimp only; rw [next lane (by omega), succ_val hlt2]; omega
    · dsimp only; rw [succ_val hlt2]; omega
    · dsimp only; rw [next lane (by omega), succ_val hlt2]; omega
    · dsimp only
      rw [next lane (by omega)]
      have R' := rep_set hR lane r (by omega) Br
      intro k hk
      obtain ⟨B, V⟩ := R' k hk
      refine ⟨B, V.trans ?_⟩
      try dsimp only
      unfold addChunk
      rw [clen _ (by omega), clen _ (by omega)]
      by_cases e : k = lane.val
      · subst e
        have hz : (con u lane.val : F) = z lane.val := by
          rw [(hR _ hk).2]; unfold addChunk; rw [clen _ (by omega), if_neg (lt_irrefl _)]
        rw [if_pos rfl, if_pos (Nat.lt_succ_self _), Vr, vx, cget _ _ (Nat.lt_succ_self _) (by omega),
          ← ha, vy, hz]
      · rw [if_neg e]
        by_cases c : k < lane.val
        · rw [if_pos c, if_pos (by omega), cget _ _ c (by omega), cget _ _ (by omega) (by omega)]
        · rw [if_neg c, if_neg (by omega)]
  · rintro ⟨u, a, lane⟩ ⟨h14, ha, hle, hn, hR⟩
    dsimp only at h14 ha hle hn hR ⊢
    have hlane : lane.val = min 14 (L - at0.val) := by omega
    have done_eq : poseidon2.m31.hash_loop0_loop0.body input u a lane = .ok (.done (u, a)) := by
      unfold poseidon2.m31.hash_loop0_loop0.body
      by_cases c : lane.val < 14
      · have hlt : lane < poseidon2.m31.RATE := by change lane.val < poseidon2.m31.RATE.val; rw [rate_c]; exact c
        have hge : ¬ a < Slice.len input := by change ¬ a.val < (Slice.len input).val; rw [hL]; omega
        simp only [hlt, hge, ↓reduceIte]
      · have hlt : ¬ lane < poseidon2.m31.RATE := by change ¬ lane.val < poseidon2.m31.RATE.val; rw [rate_c]; exact c
        simp only [hlt, ↓reduceIte]
    have tk : (xs.drop at0.val).take lane.val = (xs.drop at0.val).take 14 := by
      rw [List.take_eq_take_iff]; simp only [xs, List.length_drop, List.length_map]; omega
    refine ⟨(u, a), done_eq, by show a.val = at0.val + min 14 (L - at0.val); omega, ?_⟩
    rw [← tk]; exact hR
  · obtain ⟨B, V⟩ := R k hk
    refine ⟨B, V.trans ?_⟩
    unfold addChunk
    simp

/-- **`poseidon2::hash` is `hashSpec`.** For a canonical domain and canonical inputs, of any length the
slice type allows, the Rust returns without panicking, the digest is canonical, and it equals the
specification applied to the inputs' field values. -/
theorem hash_correct (domain : solmath_fields.m31.M31) (input : Slice solmath_fields.m31.M31) (hd : domain.val < p)
    (hin : ∀ j < input.val.length, (input.val.getD j 0#u32).val < p) :
    ∃ d, poseidon2.m31.hash domain input = .ok d ∧
      ∀ k < 10, dig d k < p ∧
        (dig d k : F) = hashSpec domain.val (input.val.map fun x => (x.val : F)) k := by
  let xs := input.val.map fun x => (x.val : F)
  let L := input.val.length
  have hL : (Slice.len input).val = L := Slice.len_val input
  have xlen : xs.length = L := by simp [xs, L]
  let T := hashSpec domain.val xs
  -- set-up
  have R0 := rep_set zero_rep poseidon2.m31.RATE domain (by rw [rate_c]; decide) hd
  obtain ⟨m, em, Bm, Vm⟩ := reduce_correct (UScalar.cast .U64 (Slice.len input))
  rw [castU64, hL] at Vm
  have e15v : (Usize.wrapping_add poseidon2.m31.RATE 1#usize).val = 15 := by
    rw [Usize.wrapping_add_val_eq, rate_c]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide) sizeU)
  have R1 := rep_set R0 (Usize.wrapping_add poseidon2.m31.RATE 1#usize) m (by rw [e15v]; decide) Bm
  rw [e15v, rate_c] at R1
  set s1 := Aeneas.Std.Array.set (Aeneas.Std.Array.set (Array.repeat 24#usize solmath_fields.m31.M31.ZERO) poseidon2.m31.RATE domain)
    (Usize.wrapping_add poseidon2.m31.RATE 1#usize) m with hs1
  let zr : ℕ → F := fun k => if k = 15 then (m.val : F) else if k = 14 then (domain.val : F) else 0
  have Rr : RepS s1 zr := R1
  -- the state after the optional first permutation
  obtain ⟨s2, h2, z2, R2, A2⟩ : ∃ s2, (if input.val.length = 0 then poseidon2.m31.permute s1 else .ok s1) = .ok s2 ∧
      ∃ z2, RepS s2 z2 ∧ Agree (absorb xs z2) T := by
    have Ar : Agree zr (fun k => if k = 14 then (domain.val : F) else if k = 15 then (xs.length : F) else 0) := by
      intro k hk
      simp only [zr]
      rw [Vm, ← xlen]
      split_ifs <;> (try subst_vars) <;> first | rfl | (exfalso; omega) | simp_all
    by_cases e : input.val.length = 0
    · obtain ⟨s2, h2, R2⟩ := permute_rep Rr
      have xe : xs = [] := by simp only [xs]; exact List.map_eq_nil_iff.mpr (List.eq_nil_of_length_eq_zero e)
      refine ⟨s2, by rw [if_pos e]; exact h2, _, R2, ?_⟩
      intro k hk
      simp only [T, hashSpec, xe, ↓reduceIte]
      simp only [absorb]
      exact permutation_agree (by rw [xe] at Ar; exact Ar) k hk
    · have xe : xs ≠ [] := by simp only [xs, ne_eq, List.map_eq_nil_iff]; exact fun h => e (by rw [h]; rfl)
      refine ⟨s1, by rw [if_neg e], zr, Rr, ?_⟩
      intro k hk
      simp only [T, hashSpec, xe, ↓reduceIte]
      exact absorb_agree xs _ _ Ar k hk
  -- the outer loop
  obtain ⟨s3, h3, z3, R3, A3⟩ : ∃ s3, poseidon2.m31.hash_loop0 input s2 0#usize = .ok s3 ∧
      ∃ z3, RepS s3 z3 ∧ Agree z3 T := by
    unfold poseidon2.m31.hash_loop0
    refine loop_spec _ (fun n (x : State × Usize) => x.2.val ≤ L ∧ n = (L - x.2.val + 13) / 14 ∧
        ∃ z, RepS x.1 z ∧ Agree (absorb (xs.drop x.2.val) z) T)
      (fun (s3 : State) => ∃ z3, RepS s3 z3 ∧ Agree z3 T) ?_ ?_ ((L + 13) / 14) (s2, 0#usize) ⟨Nat.zero_le _, by simp, z2, R2, A2⟩
    · rintro n ⟨u, a⟩ ⟨hle, hn, z, hR, hA⟩
      dsimp only at hle hn hR hA ⊢
      have hal : a.val < L := by omega
      have hlt : a < Slice.len input := by change a.val < (Slice.len input).val; rw [hL]; exact hal
      obtain ⟨⟨u', a'⟩, ec, ea', Rc⟩ := chunk_loop input hin u z hR a hal
      dsimp only at ea' Rc
      change a'.val = a.val + min 14 (L - a.val) at ea'
      obtain ⟨u'', ep, Rp⟩ := permute_rep Rc
      refine ⟨(u'', a'), ?_, ?_, ?_, _, Rp, ?_⟩
      · show poseidon2.m31.hash_loop0.body input u a = _
        unfold poseidon2.m31.hash_loop0.body
        simp only [hlt, ↓reduceIte, ec, bind_ok]
        show (do let st2 ← poseidon2.m31.permute u'; ok (ControlFlow.cont (st2, a'))) = _
        rw [ep, Std.bind_tc_ok]
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only
        have hne : xs.drop a.val ≠ [] := by
          intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
        rw [absorb_cons _ hne, List.drop_drop] at hA
        have hd : xs.drop (a.val + 14) = xs.drop a'.val := by
          by_cases c : 14 ≤ L - a.val
          · congr 1; omega
          · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
        rw [hd] at hA
        exact hA
    · rintro ⟨u, a⟩ ⟨hle, hn, z, hR, hA⟩
      dsimp only at hle hn hR hA ⊢
      have haL : a.val = L := by omega
      have hge : ¬ a < Slice.len input := by change ¬ a.val < (Slice.len input).val; rw [hL]; omega
      unfold poseidon2.m31.hash_loop0.body
      simp only [hge, ↓reduceIte]
      refine ⟨u, rfl, z, hR, ?_⟩
      rw [haL, List.drop_eq_nil_of_le (by omega)] at hA
      simpa [absorb] using hA
  obtain ⟨d, hd', Rd⟩ := digest_rep R3
  refine ⟨d, ?_, fun k hk => ⟨(Rd k hk).1, (Rd k hk).2.trans (A3 k (by omega))⟩⟩
  have key : Std.bind (if decide (input.val.length = 0) = true then poseidon2.m31.permute s1 else ok s1)
      (fun st2 => Std.bind (poseidon2.m31.hash_loop0 input st2 0#usize) (fun st3 => poseidon2.m31.digest st3)) = ok d := by
    by_cases e : input.val.length = 0
    · rw [if_pos e] at h2
      simp only [e, decide_true, ↓reduceIte, h2, bind_ok, h3, hd']
    · rw [if_neg e] at h2
      simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte, h2, bind_ok, h3, hd']
  unfold poseidon2.m31.hash
  dsimp only
  rw [st_upd _ poseidon2.m31.RATE domain (by rw [rate_c]; decide), bind_ok]
  simp only [lift, bind_ok, m31_reduce, em]
  rw [imu _ (Usize.wrapping_add poseidon2.m31.RATE 1#usize) (by rw [e15v]; decide), bind_ok]
  simp only [core.slice.Slice.is_empty, Slice.length, bind_ok]
  exact key

#print axioms hash_correct

/-! ## Merkle tree operations (`poseidon2::merkle`) -/

/-- Mathematical Merkle root obtained by folding `cur` upward along `path` using the low bits of `idx`. -/
def merkleRootSpec (nodeFn : (ℕ → F) → (ℕ → F) → ℕ → F) :
    (ℕ → F) → ℕ → List (ℕ → F) → ℕ → F
  | cur, _, [] => cur
  | cur, idx, sib :: rest =>
    let next := if idx % 2 = 1 then nodeFn sib cur else nodeFn cur sib
    merkleRootSpec nodeFn next (idx / 2) rest

private theorem u64_and_one_val (x : U64) : (x &&& 1#u64).val = x.val % 2 := by
  have h : (x &&& 1#u64).val = x.val &&& (1#u64).val := by
    change (BitVec.and x.bv (1#u64).bv).toNat = _
    exact BitVec.toNat_and _ _
  rw [h]
  change x.val &&& 1 = x.val % 2
  exact Nat.and_one_is_mod x.val

private theorem u64_shr_val (x : U64) (s : U32) (hs : s.val < 64) :
    (U64.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  simp only [U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, UScalarTy.U64_numBits_eq]
  change (x.bv >>> (s.val % 64)).toNat = x.bv.toNat / 2 ^ s.val
  rw [Nat.mod_eq_of_lt hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- **`poseidon2::merkle::leaf`** delegates directly to `poseidon2::hash`. -/
theorem merkle_leaf_correct (domain : solmath_fields.m31.M31) (hd : domain.val < p) (input : Slice solmath_fields.m31.M31)
    (hin : ∀ j < input.val.length, (input.val.getD j 0#u32).val < p) :
    let xs := input.val.map fun x => (x.val : F)
    ∃ d, poseidon2.m31.merkle.leaf domain input = .ok d ∧
      ∀ k < 10, (d.val.getD k 0#u32).val < p ∧ ((d.val.getD k 0#u32).val : F) = hashSpec domain.val xs k := by
  unfold poseidon2.m31.merkle.leaf
  exact hash_correct domain input hd hin

/-- **`poseidon2::merkle::node`** compresses with the fixed non-zero `NODE_DOMAIN = 2`. -/
theorem merkle_node_correct (left right : Array solmath_fields.m31.M31 10#usize)
    (hl : ∀ k < 10, (left.val.getD k 0#u32).val < p)
    (hr : ∀ k < 10, (right.val.getD k 0#u32).val < p) :
    ∃ d, poseidon2.m31.merkle.node left right = .ok d ∧
      ∀ k < 10, (d.val.getD k 0#u32).val < p ∧
        ((d.val.getD k 0#u32).val : F) =
          compressSpec (2 : F) (fun k => ((left.val.getD k 0#u32).val : F))
            (fun k => ((right.val.getD k 0#u32).val : F)) k := by
  unfold poseidon2.m31.merkle.node poseidon2.m31.merkle.NODE_DOMAIN
  rw [m31_reduce]
  obtain ⟨d2, hd2, hB2, hV2⟩ := reduce_correct 2#u64
  have hv2 : d2.val = 2 := by
    have := congrArg ZMod.val hV2
    rwa [ZMod.val_natCast_of_lt hB2, ZMod.val_natCast_of_lt (by decide : (2#u64).val < p)] at this
  rw [hd2, bind_ok]
  have h2F : (2 : F) = (d2.val : F) := by rw [hv2]; norm_num
  rw [h2F]
  exact compress_correct d2 left right hB2 hl hr

private theorem merkle_node_rep (left right : Array solmath_fields.m31.M31 10#usize)
    {zl zr : ℕ → F}
    (hl : ∀ k < 10, (left.val.getD k 0#u32).val < p ∧ ((left.val.getD k 0#u32).val : F) = zl k)
    (hr : ∀ k < 10, (right.val.getD k 0#u32).val < p ∧ ((right.val.getD k 0#u32).val : F) = zr k) :
    ∃ d, poseidon2.m31.merkle.node left right = .ok d ∧
      ∀ k < 10, (d.val.getD k 0#u32).val < p ∧
        ((d.val.getD k 0#u32).val : F) = compressSpec (2 : F) zl zr k := by
  obtain ⟨d, hd, hdk⟩ := merkle_node_correct left right (fun k hk => (hl k hk).1) (fun k hk => (hr k hk).1)
  refine ⟨d, hd, fun k hk => ⟨(hdk k hk).1, (hdk k hk).2.trans ?_⟩⟩
  apply permutation_agree (fun j hj => ?_) k (by omega)
  split_ifs with h10 h20
  · exact (hl j h10).2
  · exact (hr (j - 10) (by omega)).2
  · rfl
  · rfl

private theorem merkle_slice_idx (path : Slice (Array solmath_fields.m31.M31 10#usize)) (i : Usize) (h : i.val < path.val.length) :
    Slice.index_usize path i = .ok (path.val.getD i.val (Array.repeat 10#usize 0#u32)) := by
  unfold Slice.index_usize
  have h1 : path[i]? = some (path.val.getD i.val (Array.repeat 10#usize 0#u32)) := by
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rw [h1]

/-- **`poseidon2::merkle::root_from_path`** folds `leaf_digest` along `path` using the bits of `index`. -/
theorem merkle_root_from_path_correct
    (leaf_digest : Array solmath_fields.m31.M31 10#usize) (index : U64) (path : Slice (Array solmath_fields.m31.M31 10#usize))
    (hleaf : ∀ k < 10, (leaf_digest.val.getD k 0#u32).val < p)
    (hpath : ∀ j < path.val.length, ∀ k < 10, ((path.val.getD j (Array.repeat 10#usize 0#u32)).val.getD k 0#u32).val < p) :
    ∃ d, poseidon2.m31.merkle.root_from_path leaf_digest index path = .ok d ∧
      ∀ k < 10, (d.val.getD k 0#u32).val < p ∧
        ((d.val.getD k 0#u32).val : F) =
          merkleRootSpec (compressSpec (2 : F))
            (fun m => ((leaf_digest.val.getD m 0#u32).val : F)) index.val
            (path.val.map fun s m => ((s.val.getD m 0#u32).val : F)) k := by
  let L := path.val.length
  let target : ℕ → F := merkleRootSpec (compressSpec (2 : F))
    (fun m => ((leaf_digest.val.getD m 0#u32).val : F)) index.val
    (path.val.map fun s m => ((s.val.getD m 0#u32).val : F))
  have hL : (Slice.len path).val = L := by rw [Slice.len_val, Slice.length]
  have hLlt : L < UScalar.size .Usize := by
    have := (Slice.len path).hBounds; rw [← UScalar.size_def] at this; omega
  unfold poseidon2.m31.merkle.root_from_path poseidon2.m31.merkle.root_from_path_loop
  refine loop_spec (fun x => poseidon2.m31.merkle.root_from_path_loop.body path x.1 x.2.1 x.2.2)
    (fun n x => x.2.2.val + n = L ∧
      (∀ k < 10, (x.1.val.getD k 0#u32).val < p) ∧
      ∀ k < 10, merkleRootSpec (compressSpec (2 : F))
        (fun m => ((x.1.val.getD m 0#u32).val : F)) x.2.1.val
        ((path.val.drop x.2.2.val).map fun s m => ((s.val.getD m 0#u32).val : F)) k = target k)
    (fun d => ∀ k < 10, (d.val.getD k 0#u32).val < p ∧ ((d.val.getD k 0#u32).val : F) = target k)
    ?_ ?_ L (leaf_digest, index, 0#usize) ⟨by simp, hleaf, fun k _ => by simp [target]⟩
  · rintro n ⟨cur, idx, i⟩ ⟨hn, hcur, hinv⟩
    dsimp only at hn hcur hinv ⊢
    have hilt : i.val < L := by omega
    have hlt : i < Slice.len path := by change i.val < (Slice.len path).val; rw [hL]; exact hilt
    have hdrop : path.val.drop i.val = path.val.getD i.val (Array.repeat 10#usize 0#u32) :: path.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hilt]; congr 1
      exact (List.getD_eq_getElem _ _ hilt).symm
    have hsib : ∀ k < 10, ((path.val.getD i.val (Array.repeat 10#usize 0#u32)).val.getD k 0#u32).val < p :=
      hpath i.val hilt
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [core.num.Usize.wrapping_add_val_eq]
      have h1v : (1#usize).val = 1 := rfl
      rw [h1v]; exact Nat.mod_eq_of_lt (by omega)
    have hbit : ((idx &&& 1#u64) = 1#u64) ↔ idx.val % 2 = 1 := by
      constructor
      · intro h; have := congrArg UScalar.val h; rwa [u64_and_one_val] at this
      · intro h; apply UScalar.eq_of_val_eq; rw [u64_and_one_val]; exact h
    by_cases hb : (idx &&& 1#u64) = 1#u64
    · have hb1 : idx.val % 2 = 1 := hbit.mp hb
      obtain ⟨nxt, hnxt, hnxt_spec⟩ := merkle_node_rep (path.val.getD i.val (Array.repeat 10#usize 0#u32)) cur
        (fun k hk => ⟨hsib k hk, rfl⟩) (fun k hk => ⟨hcur k hk, rfl⟩)
      refine ⟨(nxt, U64.wrapping_shr idx 1#u32, core.num.Usize.wrapping_add i 1#usize), ?_, ?_, fun k hk => (hnxt_spec k hk).1, ?_⟩
      · unfold poseidon2.m31.merkle.root_from_path_loop.body
        simp only [hlt, ↓reduceIte, lift, bind_ok, hb, merkle_slice_idx path i hilt, hnxt]
      · dsimp only; omega
      · intro k hk
        dsimp only
        rw [shr64_1, hi1]
        have heq_fn : ∀ (m : ℕ) (rest : List (ℕ → F)) (f g : ℕ → F),
            (∀ j < 10, f j = g j) →
            ∀ j < 10, merkleRootSpec (compressSpec (2 : F)) f m rest j =
              merkleRootSpec (compressSpec (2 : F)) g m rest j := by
          intro m rest
          induction rest generalizing m with
          | nil => intro f g hfg j hj; exact hfg j hj
          | cons s rs ih =>
            intro f g hfg j hj
            unfold merkleRootSpec
            apply ih (m / 2) _ _ (fun r hr => ?_) j hj
            split_ifs
            · apply permutation_agree (fun t ht => ?_) r (by omega)
              split_ifs with h10 h20
              · rfl
              · exact hfg (t - 10) (by omega)
              · rfl
              · rfl
            · apply permutation_agree (fun t ht => ?_) r (by omega)
              split_ifs with h10 h20
              · exact hfg t h10
              · rfl
              · rfl
              · rfl
        rw [heq_fn (idx.val / 2) _ _ _ (fun j hj => (hnxt_spec j hj).2) k hk]
        have := hinv k hk
        rw [hdrop, List.map_cons, merkleRootSpec, if_pos hb1] at this
        exact this
    · have hb0 : idx.val % 2 ≠ 1 := fun h => hb (hbit.mpr h)
      obtain ⟨nxt, hnxt, hnxt_spec⟩ := merkle_node_rep cur (path.val.getD i.val (Array.repeat 10#usize 0#u32))
        (fun k hk => ⟨hcur k hk, rfl⟩) (fun k hk => ⟨hsib k hk, rfl⟩)
      refine ⟨(nxt, U64.wrapping_shr idx 1#u32, core.num.Usize.wrapping_add i 1#usize), ?_, ?_, fun k hk => (hnxt_spec k hk).1, ?_⟩
      · unfold poseidon2.m31.merkle.root_from_path_loop.body
        simp only [hlt, ↓reduceIte, lift, bind_ok, hb, merkle_slice_idx path i hilt, hnxt]
      · dsimp only; omega
      · intro k hk
        dsimp only
        rw [shr64_1, hi1]
        have heq_fn : ∀ (m : ℕ) (rest : List (ℕ → F)) (f g : ℕ → F),
            (∀ j < 10, f j = g j) →
            ∀ j < 10, merkleRootSpec (compressSpec (2 : F)) f m rest j =
              merkleRootSpec (compressSpec (2 : F)) g m rest j := by
          intro m rest
          induction rest generalizing m with
          | nil => intro f g hfg j hj; exact hfg j hj
          | cons s rs ih =>
            intro f g hfg j hj
            unfold merkleRootSpec
            apply ih (m / 2) _ _ (fun r hr => ?_) j hj
            split_ifs
            · apply permutation_agree (fun t ht => ?_) r (by omega)
              split_ifs with h10 h20
              · rfl
              · exact hfg (t - 10) (by omega)
              · rfl
              · rfl
            · apply permutation_agree (fun t ht => ?_) r (by omega)
              split_ifs with h10 h20
              · exact hfg t h10
              · rfl
              · rfl
              · rfl
        rw [heq_fn (idx.val / 2) _ _ _ (fun j hj => (hnxt_spec j hj).2) k hk]
        have := hinv k hk
        rw [hdrop, List.map_cons, merkleRootSpec, if_neg hb0] at this
        exact this
  · rintro ⟨cur, idx, i⟩ ⟨hn, hcur, hinv⟩
    dsimp only at hn hcur hinv ⊢
    have hiL : i.val = L := by omega
    have hge : ¬ i < Slice.len path := by change ¬ i.val < (Slice.len path).val; rw [hL]; omega
    unfold poseidon2.m31.merkle.root_from_path_loop.body
    simp only [hge, ↓reduceIte]
    refine ⟨cur, rfl, fun k hk => ⟨hcur k hk, ?_⟩⟩
    have := hinv k hk
    rw [hiL, List.drop_eq_nil_of_le (by omega), List.map_nil, merkleRootSpec] at this
    exact this

private theorem digest10_eq_loop (body : Array solmath_fields.m31.M31 10#usize → Array solmath_fields.m31.M31 10#usize → Usize → Result (ControlFlow Usize Bool))
    (hbody : ∀ r c i, body r c i = poseidon2.m31.merkle.verify_path_loop0.body r c i)
    (root computed : Array solmath_fields.m31.M31 10#usize) :
    ∃ b : Bool, loop (body root computed) 0#usize = .ok b ∧
      (b = true ↔ ∀ k < 10, (computed.val.getD k 0#u32).val = (root.val.getD k 0#u32).val) := by
  have hd10 : poseidon2.m31.DIGEST.val = 10 := by unfold poseidon2.m31.DIGEST; rfl
  have aux : ∀ n (i : Usize), i.val + n = 10 →
      (∀ k < i.val, (computed.val.getD k 0#u32).val = (root.val.getD k 0#u32).val) →
      ∃ b : Bool, loop (body root computed) i = .ok b ∧
        (b = true ↔ ∀ k < 10, (computed.val.getD k 0#u32).val = (root.val.getD k 0#u32).val) := by
    intro n
    induction n with
    | zero =>
      intro i hn hprev
      have hi : i.val = 10 := by omega
      have hge : ¬ i < poseidon2.m31.DIGEST := by change ¬ i.val < poseidon2.m31.DIGEST.val; rw [hd10]; omega
      refine ⟨true, ?_, ⟨fun _ k hk => hprev k (by omega), fun _ => rfl⟩⟩
      rw [loop.eq_1, hbody]; unfold poseidon2.m31.merkle.verify_path_loop0.body
      simp only [hge, ↓reduceIte, bind_ok]
    | succ n ih =>
      intro i hn hprev
      have hi : i.val < 10 := by omega
      have hlt : i < poseidon2.m31.DIGEST := by change i.val < poseidon2.m31.DIGEST.val; rw [hd10]; exact hi
      have hc : Array.index_usize computed i = .ok (computed.val.getD i.val 0#u32) := by
        rw [index_ok computed i (by change i.val < 10; exact hi), List.getD_eq_getElem]
      have hr : Array.index_usize root i = .ok (root.val.getD i.val 0#u32) := by
        rw [index_ok root i (by change i.val < 10; exact hi), List.getD_eq_getElem]
      by_cases hne : (computed.val.getD i.val 0#u32 != root.val.getD i.val 0#u32) = true
      · have hne' : (computed.val.getD i.val 0#u32).val ≠ (root.val.getD i.val 0#u32).val := by
          intro e; exact (bne_iff_ne.mp hne) (UScalar.eq_of_val_eq e)
        refine ⟨false, ?_, ⟨fun h => absurd h (by decide), fun h => absurd (h i.val hi) hne'⟩⟩
        rw [loop.eq_1, hbody]; unfold poseidon2.m31.merkle.verify_path_loop0.body
        simp only [hlt, ↓reduceIte, hc, hr, solmath_fields.m31.M31.get, bind_ok, hne]
      · have heq : (computed.val.getD i.val 0#u32).val = (root.val.getD i.val 0#u32).val := by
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
        rw [loop.eq_1, hbody]; unfold poseidon2.m31.merkle.verify_path_loop0.body
        simp only [hlt, ↓reduceIte, hc, hr, solmath_fields.m31.M31.get, bind_ok, hne, Bool.false_eq_true, lift]
        exact hb
  exact aux 10 0#usize rfl (fun k hk => by change k < 0 at hk; omega)

/-- **`poseidon2::merkle::verify_path`** returns `true` iff `path.len == depth`, `index < 2^depth`,
and the computed Merkle root equals `root`. -/
theorem merkle_verify_path_correct
    (root leaf_digest : Array solmath_fields.m31.M31 10#usize) (index : U64)
    (path : Slice (Array solmath_fields.m31.M31 10#usize)) (depth : Usize)
    (hroot : ∀ k < 10, (root.val.getD k 0#u32).val < p)
    (hleaf : ∀ k < 10, (leaf_digest.val.getD k 0#u32).val < p)
    (hpath : ∀ j < path.val.length, ∀ k < 10, ((path.val.getD j (Array.repeat 10#usize 0#u32)).val.getD k 0#u32).val < p) :
    ∃ b : Bool, poseidon2.m31.merkle.verify_path root leaf_digest index path depth = .ok b ∧
      (b = true ↔ path.val.length = depth.val ∧ index.val < 2 ^ depth.val ∧
        ∀ k < 10, ((root.val.getD k 0#u32).val : F) =
          merkleRootSpec (compressSpec (2 : F))
            (fun m => ((leaf_digest.val.getD m 0#u32).val : F)) index.val
            (path.val.map fun s m => ((s.val.getD m 0#u32).val : F)) k) := by
  have hL : (Slice.len path).val = path.val.length := by rw [Slice.len_val, Slice.length]
  unfold poseidon2.m31.merkle.verify_path
  by_cases hlen : (Slice.len path != depth) = true
  · have hneq : path.val.length ≠ depth.val := by
      intro e; exact (bne_iff_ne.mp hlen) (UScalar.eq_of_val_eq (by rw [hL, e]))
    simp only [hlen, ↓reduceIte]
    exact ⟨false, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h.1 hneq⟩⟩
  · have hlen_eq : path.val.length = depth.val := by
      have h : Slice.len path = depth := by by_contra hne; exact hlen (bne_iff_ne.mpr hne)
      rw [← hL, h]
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨comp, hcomp, hcomp_spec⟩ := merkle_root_from_path_correct leaf_digest index path hleaf hpath
    have hcomp_iff : (∀ k < 10, (comp.val.getD k 0#u32).val = (root.val.getD k 0#u32).val) ↔
        (∀ k < 10, ((root.val.getD k 0#u32).val : F) =
          merkleRootSpec (compressSpec (2 : F))
            (fun m => ((leaf_digest.val.getD m 0#u32).val : F)) index.val
            (path.val.map fun s m => ((s.val.getD m 0#u32).val : F)) k) := by
      constructor
      · intro h k hk; rw [← h k hk]; exact (hcomp_spec k hk).2
      · intro h k hk
        have heqF : ((comp.val.getD k 0#u32).val : F) = ((root.val.getD k 0#u32).val : F) :=
          (hcomp_spec k hk).2.trans (h k hk).symm
        have hv := congrArg ZMod.val heqF
        rwa [ZMod.val_natCast_of_lt (hcomp_spec k hk).1, ZMod.val_natCast_of_lt (hroot k hk)] at hv
    by_cases hd64 : depth < 64#usize
    · have hdlt : depth.val < 64 := hd64
      have hcast : (UScalar.cast .U32 depth).val = depth.val := castU32 (by omega)
      have hshr : (U64.wrapping_shr index (UScalar.cast .U32 depth)).val = index.val / 2 ^ depth.val := by
        rw [u64_shr_val _ _ (by omega), hcast]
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
        unfold poseidon2.m31.merkle.verify_path_loop0
        obtain ⟨b, hb, hbeq⟩ := digest10_eq_loop poseidon2.m31.merkle.verify_path_loop0.body (fun _ _ _ => rfl) root comp
        exact ⟨b, hb, by rw [hbeq, hcomp_iff]; exact ⟨fun h => ⟨hlen_eq, hlt_idx, h⟩, fun h => h.2.2⟩⟩
    · have hdge : 64 ≤ depth.val := by change ¬ depth.val < 64 at hd64; omega
      have hlt_idx : index.val < 2 ^ depth.val := by
        have h64 : index.val < 2 ^ 64 := by have h := index.hBounds; rwa [UScalarTy.U64_numBits_eq] at h
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by decide) hdge)
      simp only [hd64, ↓reduceIte, hcomp, bind_ok]
      unfold poseidon2.m31.merkle.verify_path_loop1
      obtain ⟨b, hb, hbeq⟩ := digest10_eq_loop poseidon2.m31.merkle.verify_path_loop1.body (fun r c i => by
        unfold poseidon2.m31.merkle.verify_path_loop1.body poseidon2.m31.merkle.verify_path_loop0.body; rfl) root comp
      exact ⟨b, hb, by rw [hbeq, hcomp_iff]; exact ⟨fun h => ⟨hlen_eq, hlt_idx, h⟩, fun h => h.2.2⟩⟩

#print axioms merkle_leaf_correct
#print axioms merkle_node_correct
#print axioms merkle_root_from_path_correct
#print axioms merkle_verify_path_correct

end SolmathHash.Correct
