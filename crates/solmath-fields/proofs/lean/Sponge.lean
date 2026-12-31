import Poseidon

/-! # `poseidon2::compress` and `poseidon2::hash`

Both wrappers are stated over the specification `permutation` of `Poseidon.lean`. A state is a
function on lane numbers; a digest is lanes `0..9` of the final state. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct
open Aeneas Aeneas.Std Aeneas.Std.Result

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
    ∃ out, poseidon2.permute st = .ok out ∧ RepS out (permutation z) := by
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
def dig (d : Array m31.M31 10#usize) (k : ℕ) : ℕ := (d.val.getD k 0#u32).val

theorem digest_rep {st : State} {z : ℕ → F} (h : RepS st z) :
    ∃ d, poseidon2.digest st = .ok d ∧ ∀ k < 10, dig d k < p ∧ (dig d k : F) = z k := by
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
  · unfold poseidon2.digest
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

theorem zero_rep : RepS (Array.repeat 24#usize m31.M31.ZERO) (fun _ => 0) := by
  intro k hk
  have : con (Array.repeat 24#usize m31.M31.ZERO) k = 0 := by
    unfold con m31.M31.ZERO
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

theorem digest_c : poseidon2.DIGEST.val = 10 := by unfold poseidon2.DIGEST; rfl

/-- **`poseidon2::compress` is `compressSpec`.** For canonical inputs it returns without panicking,
the digest is canonical, and it equals the specification. -/
theorem compress_correct (domain : m31.M31) (left right : Array m31.M31 10#usize)
    (hd : domain.val < p) (hl : ∀ k < 10, dig left k < p) (hr : ∀ k < 10, dig right k < p) :
    ∃ d, poseidon2.compress domain left right = .ok d ∧
      ∀ k < 10, dig d k < p ∧
        (dig d k : F) = compressSpec domain.val (fun j => (dig left j : F)) (fun j => (dig right j : F)) k := by
  -- the loop writes left into lanes 0..9 and right into lanes 10..19
  let w : ℕ → F := fun k => if k < 10 then (dig left k : F) else if k < 20 then (dig right (k - 10) : F) else 0
  have llen : left.val.length = 10 := by have h := left.property; simpa using h
  have rlen : right.val.length = 10 := by have h := right.property; simpa using h
  obtain ⟨st1, h1, R1⟩ : ∃ st1, poseidon2.compress_loop left right (Array.repeat 24#usize m31.M31.ZERO) 0#usize
      = .ok st1 ∧ RepS st1 w := by
    unfold poseidon2.compress_loop
    refine loop_spec _ (fun n x => x.2.val + n = 10 ∧
        RepS x.1 (fun k => if k < x.2.val then (dig left k : F) else
          if 10 ≤ k ∧ k < 10 + x.2.val then (dig right (k - 10) : F) else 0))
      (fun t => RepS t w) ?_ ?_ 10 _ ⟨rfl, ?_⟩
    · rintro n ⟨u, i⟩ ⟨hn, hR⟩
      dsimp only at hn hR ⊢
      have hi : i.val < 10 := by omega
      have hlt : i < poseidon2.DIGEST := by change i.val < poseidon2.DIGEST.val; rw [digest_c]; exact hi
      have il := index_ok left i (by change i.val < 10; exact hi)
      have ir := index_ok right i (by change i.val < 10; exact hi)
      have vl : (left.val[i.val]'(by omega)).val = dig left i.val := by
        unfold dig; rw [List.getD_eq_getElem]
      have vr : (right.val[i.val]'(by omega)).val = dig right i.val := by
        unfold dig; rw [List.getD_eq_getElem]
      have e10 : (core.num.Usize.wrapping_add i poseidon2.DIGEST).val = i.val + 10 := by
        rw [addU (by rw [digest_c]; omega), digest_c]
      unfold poseidon2.compress_loop.body
      simp only [hlt, ↓reduceIte, il, ir, bind_ok, lift, st_upd u i _ (by omega)]
      rw [st_upd (Aeneas.Std.Array.set u i _) (core.num.Usize.wrapping_add i poseidon2.DIGEST) _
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
      have hlt : ¬ i < poseidon2.DIGEST := by change ¬ i.val < poseidon2.DIGEST.val; rw [digest_c]; omega
      unfold poseidon2.compress_loop.body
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
  · unfold poseidon2.compress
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

end SolmathFields.Correct
