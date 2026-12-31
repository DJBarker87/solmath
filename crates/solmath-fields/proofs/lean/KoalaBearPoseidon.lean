import KoalaBear

/-! # Poseidon2 over KoalaBear at widths 16 and 24 (`x^3`)

A single width-generic proof engine establishes overflow-freedom, panic-freedom, and exact
correspondence to the mathematical Poseidon2 specification for both `koala_bear::poseidon2::w16`
(width 16, rate 8, digest 8, 4 initial full rounds, 20 partial rounds, 4 final full rounds) and
`koala_bear::poseidon2::w24` (width 24, rate 16, digest 8, 4 initial full rounds, 23 partial
rounds, 4 final full rounds). Both `permute`, `compress`, and `hash` are proved. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SolmathFields.Correct.KoalaBearPoseidon
open Aeneas Aeneas.Std Aeneas.Std.Result ControlFlow
open SolmathFields.Correct SolmathFields.Correct.KoalaBear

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

/-! ## Width-generic kernel proofs -/

/-- `sbox x = x^3 % pKB` without overflow for `x < 2^31`. -/
theorem sbox_kernel_ok (f : U64 → Result U64)
    (hf : ∀ x, f x = do
      let i ← lift (core.num.U64.wrapping_mul x x)
      let i1 ← koala_bear.P64
      let x2 ← i % i1
      let i2 ← lift (core.num.U64.wrapping_mul x2 x)
      i2 % i1)
    (x : U64) (h : x.val < 2 ^ 31) :
    ∃ y, f x = .ok y ∧ y.val = x.val ^ 3 % pKB := by
  rw [hf]
  simp only [KoalaBear.p64_ok, lift, bind_ok]
  have hsq : ∀ a b : ℕ, a < 2 ^ 31 → b < 2 ^ 31 → a * b < 2 ^ 64 := fun a b ha hb =>
    lt_trans (Nat.mul_lt_mul'' ha hb) (by decide)
  obtain ⟨x2, h2, v2⟩ := modpKB (core.num.U64.wrapping_mul x x)
  rw [h2, bind_ok]
  rw [mul64 (hsq _ _ h h)] at v2
  have b2 : x2.val < 2 ^ 31 := by
    rw [v2]; exact lt_trans (Nat.mod_lt _ pKB_pos) (by decide)
  obtain ⟨x3, h3, v3⟩ := modpKB (core.num.U64.wrapping_mul x2 x)
  rw [mul64 (hsq _ _ b2 h)] at v3
  refine ⟨x3, h3, ?_⟩
  rw [v3, v2, show x.val ^ 3 = x.val * x.val * x.val by ring, Nat.mod_mul_mod]

/-- Width-generic `mix_blocks`: applies `blockN` to every group of 4 lanes for `W = 4 * m ≤ 24`. -/
theorem mix_blocks_generic {W : Usize} (m : ℕ) (hW : W.val = 4 * m) (hm : m ≤ 6)
    (body : Array U64 W × Usize → Result (ControlFlow (Array U64 W × Usize) (Array U64 W)))
    (hbody : ∀ s k, body (s, k) =
      if k < W then do
        let a ← Array.index_usize s k
        let i ← lift (core.num.Usize.wrapping_add k 1#usize)
        let b ← Array.index_usize s i
        let i1 ← lift (core.num.Usize.wrapping_add k 2#usize)
        let c ← Array.index_usize s i1
        let i2 ← lift (core.num.Usize.wrapping_add k 3#usize)
        let d ← Array.index_usize s i2
        let i3 ← lift (core.num.U64.wrapping_add a b)
        let i4 ← lift (core.num.U64.wrapping_add i3 c)
        let t ← lift (core.num.U64.wrapping_add i4 d)
        let i5 ← lift (core.num.U64.wrapping_add t a)
        let i6 ← lift (Std.U64.wrapping_shl b 1#u32)
        let i7 ← lift (core.num.U64.wrapping_add i5 i6)
        let s1 ← Array.update s k i7
        let i8 ← lift (core.num.U64.wrapping_add t b)
        let i9 ← lift (Std.U64.wrapping_shl c 1#u32)
        let i10 ← lift (core.num.U64.wrapping_add i8 i9)
        let i11 ← lift (core.num.Usize.wrapping_add k 1#usize)
        let s2 ← Array.update s1 i11 i10
        let i12 ← lift (core.num.U64.wrapping_add t c)
        let i13 ← lift (Std.U64.wrapping_shl d 1#u32)
        let i14 ← lift (core.num.U64.wrapping_add i12 i13)
        let i15 ← lift (core.num.Usize.wrapping_add k 2#usize)
        let s3 ← Array.update s2 i15 i14
        let i16 ← lift (core.num.U64.wrapping_add t d)
        let i17 ← lift (Std.U64.wrapping_shl a 1#u32)
        let i18 ← lift (core.num.U64.wrapping_add i16 i17)
        let i19 ← lift (core.num.Usize.wrapping_add k 3#usize)
        let a1 ← Array.update s3 i19 i18
        let k1 ← lift (core.num.Usize.wrapping_add k 4#usize)
        ok (cont (a1, k1))
      else ok (done s))
    (s : Array U64 W) (hB : ∀ k < W.val, laneW s k < 2 ^ 40) :
    ∃ t, loop body (s, 0#usize) = .ok t ∧ ∀ k < W.val, laneW t k = blockN (laneW s) k := by
  refine loop_spec body
    (fun n x => x.2.val + 4 * n = W.val ∧ (∀ k < x.2.val, laneW x.1 k = blockN (laneW s) k) ∧
      ∀ k, x.2.val ≤ k → laneW x.1 k = laneW s k)
    (fun t => ∀ k < W.val, laneW t k = blockN (laneW s) k) ?_ ?_ m (s, 0#usize)
    ⟨by change 0 + 4 * m = W.val; omega, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  · rintro n ⟨u, k⟩ ⟨hn, hd, hr⟩
    dsimp only at hn hd hr ⊢
    have hc : k < W := by change k.val < W.val; omega
    rw [hbody]
    simp only [hc, ↓reduceIte, lift, bind_ok]
    have e1 : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := addU (by change k.val + 1 < _; omega)
    have e2 : (core.num.Usize.wrapping_add k 2#usize).val = k.val + 2 := addU (by change k.val + 2 < _; omega)
    have e3 : (core.num.Usize.wrapping_add k 3#usize).val = k.val + 3 := addU (by change k.val + 3 < _; omega)
    have e4 : (core.num.Usize.wrapping_add k 4#usize).val = k.val + 4 := addU (by change k.val + 4 < _; omega)
    obtain ⟨a, ha, va⟩ := idxW u k (by omega)
    obtain ⟨b, hb, vb⟩ := idxW u _ (by rw [e1]; omega : (core.num.Usize.wrapping_add k 1#usize).val < W.val)
    obtain ⟨c, hc', vc⟩ := idxW u _ (by rw [e2]; omega : (core.num.Usize.wrapping_add k 2#usize).val < W.val)
    obtain ⟨d, hd', vd⟩ := idxW u _ (by rw [e3]; omega : (core.num.Usize.wrapping_add k 3#usize).val < W.val)
    simp only [ha, hb, hc', hd', bind_ok]
    rw [hr _ (le_refl _)] at va
    rw [e1, hr _ (by omega)] at vb
    rw [e2, hr _ (by omega)] at vc
    rw [e3, hr _ (by omega)] at vd
    have Ba := hB k.val (by omega)
    have Bb := hB (k.val + 1) (by omega)
    have Bc := hB (k.val + 2) (by omega)
    have Bd := hB (k.val + 3) (by omega)
    rw [← va] at Ba; rw [← vb] at Bb; rw [← vc] at Bc; rw [← vd] at Bd
    have t1 : (core.num.U64.wrapping_add a b).val = a.val + b.val := add64 (by omega)
    have t2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) c).val = a.val + b.val + c.val := by
      rw [add64 (by rw [t1]; omega), t1]
    have t3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) c) d).val =
        a.val + b.val + c.val + d.val := by
      rw [add64 (by rw [t2]; omega), t2]
    generalize core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) c) d = t at t3 ⊢
    have out : ∀ x y : U64, x.val < 2 ^ 40 → y.val < 2 ^ 40 →
        (core.num.U64.wrapping_add (core.num.U64.wrapping_add t x) (U64.wrapping_shl y 1#u32)).val =
          t.val + x.val + 2 * y.val := by
      intro x y hx hy
      have q1 : (core.num.U64.wrapping_add t x).val = t.val + x.val := add64 (by omega)
      have q2 : (U64.wrapping_shl y 1#u32).val = 2 * y.val := dbl64 (by omega)
      rw [add64 (by rw [q1, q2]; omega), q1, q2]
    obtain ⟨u1, h1, w1⟩ := updW u k (core.num.U64.wrapping_add (core.num.U64.wrapping_add t a) (U64.wrapping_shl b 1#u32)) (by omega)
    simp only [h1, bind_ok]
    obtain ⟨u2, h2, w2⟩ := updW u1 (core.num.Usize.wrapping_add k 1#usize) (core.num.U64.wrapping_add (core.num.U64.wrapping_add t b) (U64.wrapping_shl c 1#u32)) (by rw [e1]; omega)
    simp only [h2, bind_ok]
    obtain ⟨u3, h3, w3⟩ := updW u2 (core.num.Usize.wrapping_add k 2#usize) (core.num.U64.wrapping_add (core.num.U64.wrapping_add t c) (U64.wrapping_shl d 1#u32)) (by rw [e2]; omega)
    simp only [h3, bind_ok]
    obtain ⟨u4, h4, w4⟩ := updW u3 (core.num.Usize.wrapping_add k 3#usize) (core.num.U64.wrapping_add (core.num.U64.wrapping_add t d) (U64.wrapping_shl a 1#u32)) (by rw [e3]; omega)
    simp only [h4, bind_ok]
    rw [e1, out _ _ Bb Bc] at w2
    rw [e2, out _ _ Bc Bd] at w3
    rw [e3, out _ _ Bd Ba] at w4
    rw [out _ _ Ba Bb] at w1
    refine ⟨_, rfl, by rw [e4]; omega, ?_, ?_⟩
    · intro j hj
      dsimp only at hj ⊢
      rw [e4] at hj
      rw [w4, w3, w2, w1]
      by_cases hlt : j < k.val
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hd j hlt
      · have hb4 : 4 * (j / 4) = k.val := by omega
        unfold blockN
        simp only [hb4, ← va, ← vb, ← vc, ← vd]
        split_ifs <;> omega
    · intro j hj
      dsimp only at hj ⊢
      rw [e4] at hj
      rw [w4, w3, w2, w1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hr j (by omega)
  · rintro ⟨u, k⟩ ⟨hn, hd, _⟩
    dsimp only at hn hd ⊢
    have hc : ¬ k < W := by change ¬ k.val < W.val; omega
    rw [hbody]
    simp only [hc, ↓reduceIte]
    exact ⟨u, rfl, fun j hj => hd j (by omega)⟩

/-- Width-generic `full_sbox`: adds `rc[i]` and applies `x^3 % pKB` to every lane. -/
theorem full_sbox_generic {W : Usize} (hW : W.val < 100)
    (sboxFn : U64 → Result U64)
    (hsbox : ∀ x : U64, x.val < 2 ^ 31 → ∃ y, sboxFn x = .ok y ∧ y.val = x.val ^ 3 % pKB)
    (rc : Array U32 W)
    (body : Array U64 W × Usize → Result (ControlFlow (Array U64 W × Usize) (Array U64 W)))
    (hbody : ∀ s i, body (s, i) =
      if i < W then do
        let i1 ← Array.index_usize s i
        let i2 ← Array.index_usize rc i
        let i3 ← lift (UScalar.cast .U64 i2)
        let i4 ← lift (core.num.U64.wrapping_add i1 i3)
        let i5 ← koala_bear.P64
        let i6 ← i4 % i5
        let i7 ← sboxFn i6
        let a ← Array.update s i i7
        let i8 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (a, i8))
      else ok (done s))
    (s : Array U64 W) (hB : ∀ k < W.val, laneW s k < 2 ^ 40) :
    ∃ t, loop body (s, 0#usize) = .ok t ∧
      ∀ k < W.val, laneW t k = ((laneW s k + conW rc k) % pKB) ^ 3 % pKB := by
  refine map_loopW body s (fun k => ((laneW s k + conW rc k) % pKB) ^ 3 % pKB) ?_ ?_
  · intro u i hi hu
    have hlt : i < W := hi
    rw [hbody]
    simp only [hlt, ↓reduceIte, KoalaBear.p64_ok, lift, bind_ok]
    obtain ⟨x, hx, vx⟩ := idxW u i hi
    obtain ⟨c, hc, vc⟩ := idxU32W rc i hi
    simp only [hx, hc, bind_ok]
    have B := hB _ hi
    rw [hu] at vx
    have C := conW_lt rc i.val
    have a1 : (core.num.U64.wrapping_add x (UScalar.cast .U64 c)).val = laneW s i.val + conW rc i.val := by
      rw [add64 (by rw [cast64, vc, vx]; omega), cast64, vc, vx]
    obtain ⟨y, hy, vy⟩ := modpKB (core.num.U64.wrapping_add x (UScalar.cast .U64 c))
    rw [a1] at vy
    simp only [hy, bind_ok]
    have By : y.val < 2 ^ 31 := by rw [vy]; exact lt_trans (Nat.mod_lt _ pKB_pos) (by decide)
    obtain ⟨z, hz, vz⟩ := hsbox y By
    obtain ⟨u', h', w'⟩ := updW u i z hi
    simp only [hz, h', bind_ok]
    refine ⟨u', _, rfl, nextW hW i hi, fun k => ?_⟩
    rw [w', vz, vy]
  · intro u i hi
    have hnl : ¬ i < W := by change ¬ i.val < W.val; omega
    rw [hbody]
    simp only [hnl, ↓reduceIte]

/-- Width-generic `reduce_lanes`: reduces every lane modulo `pKB`. -/
theorem reduce_lanes_generic {W : Usize} (hW : W.val < 100)
    (body : Array U64 W × Usize → Result (ControlFlow (Array U64 W × Usize) (Array U64 W)))
    (hbody : ∀ s i, body (s, i) =
      if i < W then do
        let i1 ← Array.index_usize s i
        let i2 ← koala_bear.P64
        let i3 ← i1 % i2
        let a ← Array.update s i i3
        let i4 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (a, i4))
      else ok (done s))
    (s : Array U64 W) :
    ∃ t, loop body (s, 0#usize) = .ok t ∧ ∀ k < W.val, laneW t k = laneW s k % pKB := by
  refine map_loopW body s (fun k => laneW s k % pKB) ?_ ?_
  · intro u i hi hu
    have hlt : i < W := hi
    rw [hbody]
    simp only [hlt, ↓reduceIte, KoalaBear.p64_ok, lift, bind_ok]
    obtain ⟨x, hx, vx⟩ := idxW u i hi
    obtain ⟨y, hy, vy⟩ := modpKB x
    obtain ⟨u', h', w'⟩ := updW u i y hi
    simp only [hx, hy, h', bind_ok]
    refine ⟨u', _, rfl, nextW hW i hi, fun k => ?_⟩
    rw [w', vy, vx, hu]
  · intro u i hi
    have hnl : ¬ i < W := by change ¬ i.val < W.val; omega
    rw [hbody]
    simp only [hnl, ↓reduceIte]

/-- Width-generic `lane_sum`: sums all `W` lanes without overflow for lanes `< 2^40` and `W ≤ 24`. -/
theorem lane_sum_generic {W : Usize} (hW : W.val ≤ 24)
    (s : Array U64 W)
    (body : U64 × Usize → Result (ControlFlow (U64 × Usize) U64))
    (hbody : ∀ sum i, body (sum, i) =
      if i < W then do
        let i1 ← Array.index_usize s i
        let sum1 ← lift (core.num.U64.wrapping_add sum i1)
        let i2 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (sum1, i2))
      else ok (done sum))
    (hB : ∀ k < W.val, laneW s k < 2 ^ 40) :
    ∃ r, loop body (0#u64, 0#usize) = .ok r ∧ r.val = ∑ k ∈ Finset.range W.val, laneW s k := by
  have bound : ∀ n ≤ W.val, ∑ k ∈ Finset.range n, laneW s k ≤ n * 2 ^ 40 := by
    intro n hn
    calc _ ≤ ∑ _k ∈ Finset.range n, 2 ^ 40 :=
          Finset.sum_le_sum fun k hk => (hB k (by have := Finset.mem_range.mp hk; omega)).le
      _ = _ := by simp
  refine loop_spec body
    (fun n x => x.2.val + n = W.val ∧ x.1.val = ∑ k ∈ Finset.range x.2.val, laneW s k)
    (fun r => r.val = ∑ k ∈ Finset.range W.val, laneW s k) ?_ ?_ W.val (0#u64, 0#usize)
    ⟨Nat.zero_add _, rfl⟩
  · rintro n ⟨r, i⟩ ⟨hn, hr⟩
    dsimp only at hn hr ⊢
    have hi : i.val < W.val := by omega
    have hlt : i < W := hi
    rw [hbody]
    obtain ⟨x, hx, vx⟩ := idxW s i hi
    simp only [hlt, ↓reduceIte, lift, hx, bind_ok]
    refine ⟨_, rfl, by rw [nextW (by omega) i hi]; omega, ?_⟩
    dsimp only
    have h1 := bound i.val (by omega)
    have h2 := hB _ hi
    rw [nextW (by omega) i hi, Finset.sum_range_succ, add64 (by rw [hr, vx]; omega), hr, vx]
  · rintro ⟨r, i⟩ ⟨hn, hr⟩
    dsimp only at hn hr ⊢
    have hnl : ¬ i < W := by change ¬ i.val < W.val; omega
    rw [hbody]
    simp only [hnl, ↓reduceIte]
    exact ⟨r, rfl, by rw [hr, show i.val = W.val by omega]⟩

/-- Width-generic `partial_round`: applies `x^3` on lane 0 and then `(J + Diag(V))` on all `W` lanes. -/
theorem partial_round_generic {W : Usize} (hW0 : 0 < W.val) (hW : W.val ≤ 24)
    (diag : Array U32 W)
    (sboxFn : U64 → Result U64)
    (hsbox : ∀ x : U64, x.val < 2 ^ 31 → ∃ y, sboxFn x = .ok y ∧ y.val = x.val ^ 3 % pKB)
    (sumFn : Array U64 W → Result U64)
    (hsum : ∀ u : Array U64 W, (∀ k < W.val, laneW u k < 2 ^ 40) →
      ∃ r, sumFn u = .ok r ∧ r.val = ∑ k ∈ Finset.range W.val, laneW u k)
    (loopBody : U64 → U64 → Array U64 W × Usize → Result (ControlFlow (Array U64 W × Usize) (Array U64 W)))
    (hloopBody : ∀ p_ sum u i, loopBody p_ sum (u, i) =
      if i < W then do
        let i2 ← Array.index_usize u i
        let i3 ← Array.index_usize diag i
        let i4 ← lift (UScalar.cast .U64 i3)
        let i5 ← lift (core.num.U64.wrapping_mul i2 i4)
        let i6 ← lift (core.num.U64.wrapping_add sum i5)
        let i7 ← i6 % p_
        let a ← Array.update u i i7
        let i8 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (a, i8))
      else ok (done u))
    (prFn : Array U64 W → U32 → Result (Array U64 W))
    (hpr : ∀ s rc, prFn s rc = do
      let i ← Array.index_usize s 0#usize
      let i1 ← lift (UScalar.cast .U64 rc)
      let i2 ← lift (core.num.U64.wrapping_add i i1)
      let i3 ← koala_bear.P64
      let i4 ← i2 % i3
      let i5 ← sboxFn i4
      let s1 ← Array.update s 0#usize i5
      let sum ← sumFn s1
      loop (loopBody i3 sum) (s1, 0#usize))
    (s : Array U64 W) (rc : U32) (hB : ∀ k < W.val, laneW s k < pKB) :
    let x := ((laneW s 0 + rc.val) % pKB) ^ 3 % pKB
    let f := fun k => if k = 0 then x else laneW s k
    let S := ∑ k ∈ Finset.range W.val, f k
    ∃ t, prFn s rc = .ok t ∧
      ∀ k < W.val, laneW t k = (S + f k * conW diag k) % pKB := by
  intro x f S
  have hp : pKB = 2130706433 := rfl
  rw [hpr]
  simp only [KoalaBear.p64_ok, lift, bind_ok]
  obtain ⟨a, ha, va⟩ := idxW s 0#usize (by change 0 < W.val; omega)
  have R := u32_lt rc
  have A := hB 0 hW0
  change a.val = laneW s 0 at va
  obtain ⟨b, hb, vb⟩ := modpKB (core.num.U64.wrapping_add a (UScalar.cast .U64 rc))
  rw [add64 (by rw [cast64, va]; omega), cast64, va] at vb
  have Bb : b.val < 2 ^ 31 := by rw [vb]; exact lt_trans (Nat.mod_lt _ pKB_pos) (by decide)
  obtain ⟨c, hc, vc⟩ := hsbox b Bb
  rw [vb] at vc
  change c.val = x at vc
  have Bx : x < pKB := Nat.mod_lt _ pKB_pos
  obtain ⟨u, hu, wu⟩ := updW s 0#usize c (by change 0 < W.val; omega)
  have wu' : ∀ k, laneW u k = f k := fun k => by rw [wu, vc]; rfl
  have Bu : ∀ k < W.val, laneW u k < pKB := by
    intro k hk; rw [wu']; dsimp only [f]; split_ifs
    · exact Bx
    · exact hB k hk
  obtain ⟨r, hr, vr⟩ := hsum u (fun k hk => lt_trans (Bu k hk) (by decide))
  have vr' : r.val = S := by rw [vr]; exact Finset.sum_congr rfl fun k _ => wu' k
  have BS : S ≤ 24 * pKB := by
    rw [← vr', vr]
    calc _ ≤ ∑ _k ∈ Finset.range W.val, pKB :=
          Finset.sum_le_sum fun k hk => (Bu k (Finset.mem_range.mp hk)).le
      _ = W.val * pKB := by simp
      _ ≤ 24 * pKB := Nat.mul_le_mul_right _ hW
  simp only [ha, hb, hc, hu, hr, bind_ok]
  refine map_loopW (loopBody pKBU r) u (fun k => (S + f k * conW diag k) % pKB) ?_ ?_
  · intro v i hi hv
    have hlt : i < W := hi
    rw [hloopBody]
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    obtain ⟨y, hy, vy⟩ := idxW v i hi
    obtain ⟨d, hd, vd⟩ := idxU32W diag i hi
    have vy' : y.val = f i.val := by rw [vy, hv, wu']
    have By : y.val < pKB := by rw [vy, hv]; exact Bu _ hi
    have Bd : d.val < 2 ^ 32 := u32_lt d
    have hmul_lt : y.val * (UScalar.cast .U64 d).val < 2 ^ 64 := by
      rw [cast64]
      have : y.val * d.val < pKB * 2 ^ 32 := Nat.mul_lt_mul'' By Bd
      omega
    have hm : (core.num.U64.wrapping_mul y (UScalar.cast .U64 d)).val = f i.val * conW diag i.val := by
      rw [mul64 hmul_lt, cast64, vy', vd]
    have hprod_lt : f i.val * conW diag i.val < pKB * 2 ^ 32 := by
      rw [← vy', ← vd]; exact Nat.mul_lt_mul'' By Bd
    obtain ⟨z, hz, vz⟩ := modpKB (core.num.U64.wrapping_add r
      (core.num.U64.wrapping_mul y (UScalar.cast .U64 d)))
    rw [add64 (by rw [vr', hm]; omega), vr', hm] at vz
    obtain ⟨v', hv', wv'⟩ := updW v i z hi
    simp only [hy, hd, hz, hv', bind_ok]
    refine ⟨v', _, rfl, nextW (by omega) i hi, fun k => ?_⟩
    rw [wv', vz]
  · intro v i hi
    have hnl : ¬ i < W := by change ¬ i.val < W.val; omega
    rw [hloopBody]
    simp only [hnl, ↓reduceIte]

/-! ## Width-generic representation and full permutation proof -/

/-- The `W` `u64` lanes of `s` represent field state `z`. -/
def RepW {W : Usize} (s : Array U64 W) (z : ℕ → FKB) : Prop :=
  ∀ k < W.val, (laneW s k : FKB) = z k

theorem external_repW {W : Usize} (m : ℕ) (hW : W.val = 4 * m) (hm : m ≤ 6)
    (mixB mixC : Array U64 W → Result (Array U64 W))
    (hmixB : ∀ s, (∀ k < W.val, laneW s k < 2 ^ 40) →
      ∃ t, mixB s = .ok t ∧ ∀ k < W.val, laneW t k = blockN (laneW s) k)
    (hmixC : ∀ s, (∀ k < W.val, laneW s k < 2 ^ 40) →
      ∃ t, mixC s = .ok t ∧ ∀ k < W.val, laneW t k = columnsNW m (laneW s) k)
    {s : Array U64 W} {z : ℕ → FKB} (hB : ∀ k < W.val, laneW s k < pKB) (h : RepW s z) :
    ∃ t u, mixB s = .ok t ∧ mixC t = .ok u ∧ RepW u (externalLayerW m z) ∧
      ∀ k < W.val, laneW u k < 2 ^ 40 := by
  have hp : pKB = 2130706433 := rfl
  obtain ⟨t, ht, vt⟩ := hmixB s fun k hk => lt_trans (hB k hk) (by decide)
  have Bt : ∀ k < W.val, laneW t k < 7 * pKB := by
    intro k hk
    have h0 := hB (4 * (k / 4)) (by omega)
    have h1 := hB (4 * (k / 4) + 1) (by omega)
    have h2 := hB (4 * (k / 4) + 2) (by omega)
    have h3 := hB (4 * (k / 4) + 3) (by omega)
    rw [vt k hk]; unfold blockN; dsimp only; split_ifs <;> omega
  obtain ⟨u, hu, vu⟩ := hmixC t fun k hk => lt_trans (Bt k hk) (by decide)
  have Rt : RepW t (blockN z) := by
    intro k hk
    have h0 := h (4 * (k / 4)) (by omega)
    have h1 := h (4 * (k / 4) + 1) (by omega)
    have h2 := h (4 * (k / 4) + 2) (by omega)
    have h3 := h (4 * (k / 4) + 3) (by omega)
    rw [vt k hk]; unfold blockN; dsimp only
    rw [← h0, ← h1, ← h2, ← h3]; split_ifs <;> push_cast <;> rfl
  refine ⟨t, u, ht, hu, ?_, ?_⟩
  · intro k hk
    rw [vu k hk]; unfold externalLayerW columnsNW; push_cast
    rw [Rt k hk]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    exact Rt _ (by omega)
  · intro k hk
    rw [vu k hk]; unfold columnsNW
    have hsum : ∑ r ∈ Finset.range m, laneW t (k % 4 + 4 * r) ≤ m * (7 * pKB) := by
      calc _ ≤ ∑ _r ∈ Finset.range m, (7 * pKB) :=
            Finset.sum_le_sum fun r hr => (Bt _ (by rw [Finset.mem_range] at hr; omega)).le
        _ = m * (7 * pKB) := by simp
    have hm_le : m * (7 * pKB) ≤ 6 * (7 * pKB) := Nat.mul_le_mul_right _ hm
    have hk' := Bt k hk
    omega

theorem full_round_repW {W : Usize} (m : ℕ) (hW : W.val = 4 * m) (hm : m ≤ 6)
    (fsbox : Array U64 W → Array U32 W → Result (Array U64 W))
    (mixB mixC : Array U64 W → Result (Array U64 W))
    (fround : Array U64 W → Array U32 W → Result (Array U64 W))
    (hfround : ∀ s rc, fround s rc = do
      let s1 ← fsbox s rc
      let s2 ← mixB s1
      mixC s2)
    (hfs : ∀ s rc, (∀ k < W.val, laneW s k < 2 ^ 40) →
      ∃ t, fsbox s rc = .ok t ∧ ∀ k < W.val, laneW t k = ((laneW s k + conW rc k) % pKB) ^ 3 % pKB)
    (hmixB : ∀ s, (∀ k < W.val, laneW s k < 2 ^ 40) →
      ∃ t, mixB s = .ok t ∧ ∀ k < W.val, laneW t k = blockN (laneW s) k)
    (hmixC : ∀ s, (∀ k < W.val, laneW s k < 2 ^ 40) →
      ∃ t, mixC s = .ok t ∧ ∀ k < W.val, laneW t k = columnsNW m (laneW s) k)
    {s : Array U64 W} {z : ℕ → FKB} (rc : Array U32 W)
    (hB : ∀ k < W.val, laneW s k < 2 ^ 40) (h : RepW s z) :
    ∃ t, fround s rc = .ok t ∧ RepW t (fullRoundW m (fun k => (conW rc k : FKB)) z) ∧
      ∀ k < W.val, laneW t k < 2 ^ 40 := by
  obtain ⟨a, ha, va⟩ := hfs s rc hB
  have Ra : RepW a fun k => (z k + (conW rc k : FKB)) ^ 3 := by
    intro k hk
    rw [va k hk, cast_modKB, Nat.cast_pow, cast_modKB, Nat.cast_add, h k hk]
  obtain ⟨b, c, hb, hc, Rc, Bc⟩ :=
    external_repW m hW hm mixB mixC hmixB hmixC (fun k hk => by rw [va k hk]; exact Nat.mod_lt _ pKB_pos) Ra
  exact ⟨c, by rw [hfround, ha, bind_ok, hb, bind_ok, hc], Rc, Bc⟩

theorem partial_round_repW {W : Usize} (hW0 : 0 < W.val)
    (diag : Array U32 W) (pround : Array U64 W → U32 → Result (Array U64 W))
    (hpround : ∀ s rc, (∀ k < W.val, laneW s k < pKB) →
      let x := ((laneW s 0 + rc.val) % pKB) ^ 3 % pKB
      let f := fun k => if k = 0 then x else laneW s k
      let S := ∑ k ∈ Finset.range W.val, f k
      ∃ t, pround s rc = .ok t ∧ ∀ k < W.val, laneW t k = (S + f k * conW diag k) % pKB)
    {s : Array U64 W} {z : ℕ → FKB} (rc : U32) (hB : ∀ k < W.val, laneW s k < pKB) (h : RepW s z) :
    ∃ t, pround s rc = .ok t ∧
      RepW t (partialRoundW W.val (fun k => (conW diag k : FKB)) (rc.val : FKB) z) ∧
      ∀ k < W.val, laneW t k < pKB := by
  obtain ⟨t, ht, vt⟩ := hpround s rc hB
  have Bt : ∀ k < W.val, laneW t k < pKB := fun k hk => by rw [vt k hk]; exact Nat.mod_lt _ pKB_pos
  refine ⟨t, ht, ?_, Bt⟩
  have hx : ((((laneW s 0 + rc.val) % pKB) ^ 3 % pKB : ℕ) : FKB) = (z 0 + rc.val) ^ 3 := by
    rw [cast_modKB, Nat.cast_pow, cast_modKB, Nat.cast_add, h 0 hW0]
  have hS : ((∑ k ∈ Finset.range W.val,
      (if k = 0 then ((laneW s 0 + rc.val) % pKB) ^ 3 % pKB else laneW s k) : ℕ) : FKB) =
      ∑ k ∈ Finset.range W.val, (if k = 0 then (z 0 + (rc.val : FKB)) ^ 3 else z k) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    split_ifs
    · exact hx
    · exact h k (Finset.mem_range.mp hk)
  intro k hk
  rw [vt k hk]
  unfold partialRoundW internalLayerW
  rw [cast_modKB, Nat.cast_add, hS, Nat.cast_mul]
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, hx]; ring
  · simp only [hk0, ↓reduceIte, h k hk]; ring

/-- Width-generic round loop over a constant table. -/
theorem rounds_loopW {W : Usize} {α : Type} (N : Usize) (hN : N.val < 100)
    (tab : Array α N) (dflt : α)
    (f : Array U64 W → α → Result (Array U64 W)) (step : ℕ → (ℕ → FKB) → ℕ → FKB) (B : ℕ)
    (body : Array U64 W × Usize → Result (ControlFlow (Array U64 W × Usize) (Array U64 W)))
    (hbody : ∀ (s : Array U64 W) (r : Usize) (a : α) (t : Array U64 W),
      r.val < N.val → Array.index_usize tab r = .ok a → f s a = .ok t →
      body (s, r) = .ok (.cont (t, core.num.Usize.wrapping_add r 1#usize)))
    (hend : ∀ (s : Array U64 W) (r : Usize), r.val = N.val → body (s, r) = .ok (.done s))
    (hstep : ∀ (s : Array U64 W) (z : ℕ → FKB) (r : ℕ), r < N.val →
      (∀ k < W.val, laneW s k < B) → RepW s z →
      ∃ t, f s (tab.val.getD r dflt) = .ok t ∧ RepW t (step r z) ∧ ∀ k < W.val, laneW t k < B)
    (s : Array U64 W) (z : ℕ → FKB) (hB : ∀ k < W.val, laneW s k < B) (h : RepW s z) :
    ∃ t, loop body (s, 0#usize) = .ok t ∧ RepW t (roundsKB step N.val z) ∧
      ∀ k < W.val, laneW t k < B := by
  refine loop_spec body
    (fun n x => x.2.val + n = N.val ∧ RepW x.1 (roundsKB step x.2.val z) ∧
      ∀ k < W.val, laneW x.1 k < B)
    (fun t => RepW t (roundsKB step N.val z) ∧ ∀ k < W.val, laneW t k < B)
    ?_ ?_ N.val (s, 0#usize) ⟨Nat.zero_add _, h, hB⟩
  · rintro n ⟨u, r⟩ ⟨hn, hR, hb⟩
    dsimp only at hn hR hb ⊢
    have hr : r.val < N.val := by omega
    obtain ⟨t, ht, Rt, Bt⟩ := hstep u _ r.val hr hb hR
    have hi := index_ok tab r hr
    rw [List.getD_eq_getElem _ _ (by have := tab.property; omega)] at ht
    have e : (core.num.Usize.wrapping_add r 1#usize).val = r.val + 1 := addU (by change r.val + 1 < _; omega)
    refine ⟨_, hbody u r _ t hr hi ht, by dsimp only; omega, ?_, Bt⟩
    dsimp only; rw [e]; exact Rt
  · rintro ⟨u, r⟩ ⟨hn, hR, hb⟩
    dsimp only at hn hR hb ⊢
    have hr : r.val = N.val := by omega
    exact ⟨u, hend u r hr, by rw [← hr]; exact hR, hb⟩

/-- Width-generic `permute_lanes` proof. -/
theorem permute_lanes_generic {W Rp : Usize} (m : ℕ) (hW : W.val = 4 * m) (hm : m ≤ 6)
    (hRp : Rp.val < 100)
    (initTab finTab : Array (Array U32 W) 4#usize) (intTab : Array U32 Rp) (diag : Array U32 W)
    (mixB mixC redL : Array U64 W → Result (Array U64 W))
    (fround : Array U64 W → Array U32 W → Result (Array U64 W))
    (pround : Array U64 W → U32 → Result (Array U64 W))
    (body0 body1 body2 : Array U64 W × Usize → Result (ControlFlow (Array U64 W × Usize) (Array U64 W)))
    (permL : Array U64 W → Result (Array U64 W))
    (hpermL : ∀ s, permL s = do
      let s1 ← mixB s
      let s2 ← mixC s1
      let s3 ← loop body0 (s2, 0#usize)
      let s4 ← redL s3
      let s5 ← loop body1 (s4, 0#usize)
      let s6 ← loop body2 (s5, 0#usize)
      redL s6)
    (hb0 : ∀ s r a t, r.val < 4 → Array.index_usize initTab r = .ok a → fround s a = .ok t →
      body0 (s, r) = .ok (.cont (t, core.num.Usize.wrapping_add r 1#usize)))
    (he0 : ∀ s r, r.val = 4 → body0 (s, r) = .ok (.done s))
    (hb1 : ∀ s r a t, r.val < Rp.val → Array.index_usize intTab r = .ok a → pround s a = .ok t →
      body1 (s, r) = .ok (.cont (t, core.num.Usize.wrapping_add r 1#usize)))
    (he1 : ∀ s r, r.val = Rp.val → body1 (s, r) = .ok (.done s))
    (hb2 : ∀ s r a t, r.val < 4 → Array.index_usize finTab r = .ok a → fround s a = .ok t →
      body2 (s, r) = .ok (.cont (t, core.num.Usize.wrapping_add r 1#usize)))
    (he2 : ∀ s r, r.val = 4 → body2 (s, r) = .ok (.done s))
    (hmixB : ∀ s, (∀ k < W.val, laneW s k < 2 ^ 40) →
      ∃ t, mixB s = .ok t ∧ ∀ k < W.val, laneW t k = blockN (laneW s) k)
    (hmixC : ∀ s, (∀ k < W.val, laneW s k < 2 ^ 40) →
      ∃ t, mixC s = .ok t ∧ ∀ k < W.val, laneW t k = columnsNW m (laneW s) k)
    (hred : ∀ s, ∃ t, redL s = .ok t ∧ ∀ k < W.val, laneW t k = laneW s k % pKB)
    (hfr : ∀ s z rc, (∀ k < W.val, laneW s k < 2 ^ 40) → RepW s z →
      ∃ t, fround s rc = .ok t ∧ RepW t (fullRoundW m (fun k => (conW rc k : FKB)) z) ∧
        ∀ k < W.val, laneW t k < 2 ^ 40)
    (hpr : ∀ s z rc, (∀ k < W.val, laneW s k < pKB) → RepW s z →
      ∃ t, pround s rc = .ok t ∧
        RepW t (partialRoundW (4 * m) (fun k => (conW diag k : FKB)) (rc.val : FKB) z) ∧
        ∀ k < W.val, laneW t k < pKB)
    {s : Array U64 W} {z : ℕ → FKB} (hB : ∀ k < W.val, laneW s k < pKB) (h : RepW s z) :
    let initC := fun r k => (conW (initTab.val.getD r (Array.repeat W 0#u32)) k : FKB)
    let finC := fun r k => (conW (finTab.val.getD r (Array.repeat W 0#u32)) k : FKB)
    let intC := fun r => ((intTab.val.getD r 0#u32).val : FKB)
    let diagC := fun k => (conW diag k : FKB)
    ∃ t, permL s = .ok t ∧ RepW t (permutationW m Rp.val initC finC intC diagC z) ∧
      ∀ k < W.val, laneW t k < pKB := by
  intro initC finC intC diagC
  obtain ⟨a, b, ha, hb, Rb, Bb⟩ := external_repW m hW hm mixB mixC hmixB hmixC hB h
  obtain ⟨c, hc, Rc, _⟩ := rounds_loopW 4#usize (by decide) initTab (Array.repeat W 0#u32)
    fround (fun r => fullRoundW m (initC r)) (2 ^ 40) body0 hb0 he0
    (fun u w r _ hBu hRu => hfr u w _ hBu hRu) b (externalLayerW m z) Bb Rb
  obtain ⟨d, hd, vd⟩ := hred c
  have Rd : RepW d (roundsKB (fun r => fullRoundW m (initC r)) 4 (externalLayerW m z)) :=
    fun k hk => by rw [vd k hk, cast_modKB]; exact Rc k hk
  obtain ⟨e, he, Re, Be⟩ := rounds_loopW Rp hRp intTab 0#u32
    pround (fun r => partialRoundW (4 * m) diagC (intC r)) pKB body1 hb1 he1
    (fun u w r _ hBu hRu => hpr u w _ hBu hRu) d
    (roundsKB (fun r => fullRoundW m (initC r)) 4 (externalLayerW m z))
    (fun k hk => by rw [vd k hk]; exact Nat.mod_lt _ pKB_pos) Rd
  obtain ⟨f, hf, Rf, _⟩ := rounds_loopW 4#usize (by decide) finTab (Array.repeat W 0#u32)
    fround (fun r => fullRoundW m (finC r)) (2 ^ 40) body2 hb2 he2
    (fun u w r _ hBu hRu => hfr u w _ hBu hRu) e
    (roundsKB (fun r => partialRoundW (4 * m) diagC (intC r)) Rp.val
      (roundsKB (fun r => fullRoundW m (initC r)) 4 (externalLayerW m z)))
    (fun k hk => lt_trans (Be k hk) (by decide)) Re
  obtain ⟨g, hg, vg⟩ := hred f
  refine ⟨g, ?_, fun k hk => by rw [vg k hk, cast_modKB]; exact Rf k hk,
    fun k hk => by rw [vg k hk]; exact Nat.mod_lt _ pKB_pos⟩
  rw [hpermL, ha, bind_ok, hb, bind_ok, hc, bind_ok, hd, bind_ok, he, bind_ok, hf, bind_ok, hg]

/-- Width-generic `permute` wrapper proof (u32 -> u64 -> permute_lanes -> u32). -/
theorem permute_generic {W : Usize} (hW : W.val < 100)
    (spec : (ℕ → FKB) → ℕ → FKB)
    (permL : Array U64 W → Result (Array U64 W))
    (hpermL : ∀ s z, (∀ k < W.val, laneW s k < pKB) → RepW s z →
      ∃ t, permL s = .ok t ∧ RepW t (spec z) ∧ ∀ k < W.val, laneW t k < pKB)
    (body0 : Array koala_bear.KoalaBear W → Array U64 W × Usize →
      Result (ControlFlow (Array U64 W × Usize) (Array U64 W)))
    (hbody0 : ∀ st s i, body0 st (s, i) =
      if i < W then do
        let kb ← Array.index_usize st i
        let i1 ← lift (UScalar.cast .U64 kb)
        let a ← Array.update s i i1
        let i2 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (a, i2))
      else ok (done s))
    (body1 : Array U64 W → Array koala_bear.KoalaBear W × Usize →
      Result (ControlFlow (Array koala_bear.KoalaBear W × Usize) (Array koala_bear.KoalaBear W)))
    (hbody1 : ∀ s st i, body1 s (st, i) =
      if i < W then do
        let i1 ← Array.index_usize s i
        let i2 ← lift (UScalar.cast .U32 i1)
        let a ← Array.update st i i2
        let i3 ← lift (core.num.Usize.wrapping_add i 1#usize)
        ok (cont (a, i3))
      else ok (done st))
    (permFn : Array koala_bear.KoalaBear W → Result (Array koala_bear.KoalaBear W))
    (hperm : ∀ st, permFn st = do
      let s1 ← loop (body0 st) (Array.repeat W 0#u64, 0#usize)
      let s2 ← permL s1
      loop (body1 s2) (st, 0#usize))
    (st : Array koala_bear.KoalaBear W) (hB : ∀ k < W.val, conW st k < pKB) :
    ∃ out, permFn st = .ok out ∧ (∀ k < W.val, conW out k < pKB) ∧
      ∀ k < W.val, (conW out k : FKB) = spec (fun j => (conW st j : FKB)) k := by
  obtain ⟨s, hs, vs⟩ := map_loopW (body0 st) (Array.repeat W 0#u64) (fun k => conW st k)
    (by
      intro u i hi _
      have hlt : i < W := hi
      rw [hbody0]
      obtain ⟨c, hc, vc⟩ := idxU32W st i hi
      simp only [hlt, ↓reduceIte, hc, lift, bind_ok]
      obtain ⟨u', h', w'⟩ := updW u i (UScalar.cast .U64 c) hi
      simp only [h', bind_ok]
      exact ⟨u', _, rfl, nextW hW i hi, fun k => by rw [w', cast64, vc]⟩)
    (by
      intro u i hi
      have hnl : ¬ i < W := by change ¬ i.val < W.val; omega
      rw [hbody0]; simp only [hnl, ↓reduceIte])
  obtain ⟨t, ht, Rt, Bt⟩ := hpermL s (fun j => (conW st j : FKB))
    (fun k hk => by rw [vs k hk]; exact hB k hk) (fun k hk => by rw [vs k hk])
  obtain ⟨out, ho, vo⟩ : ∃ out, loop (body1 t) (st, 0#usize) = .ok out ∧
      ∀ k < W.val, conW out k = laneW t k := by
    refine loop_spec (body1 t)
      (fun n x => x.2.val + n = W.val ∧ ∀ k < x.2.val, conW x.1 k = laneW t k)
      (fun out => ∀ k < W.val, conW out k = laneW t k) ?_ ?_ W.val (st, 0#usize)
      ⟨Nat.zero_add _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    · rintro n ⟨u, i⟩ ⟨hn, hd⟩
      dsimp only at hn hd ⊢
      have hi : i.val < W.val := by omega
      have hlt : i < W := hi
      rw [hbody1]
      obtain ⟨x, hx, vx⟩ := idxW t i hi
      simp only [hlt, ↓reduceIte, hx, updU32W u i _ hi, lift, bind_ok]
      refine ⟨_, rfl, by rw [nextW hW i hi]; omega, fun k hk => ?_⟩
      dsimp only at hk ⊢
      rw [nextW hW i hi] at hk
      rw [conW_set u i _ hi]
      by_cases h : k = i.val
      · subst h
        rw [ite_eq_left rfl, cast32 (by rw [vx]; exact lt_trans (Bt _ hi) (by decide)), vx]
      · rw [ite_eq_right h]; exact hd k (by omega)
    · rintro ⟨u, i⟩ ⟨hn, hd⟩
      dsimp only at hn hd ⊢
      have hnl : ¬ i < W := by change ¬ i.val < W.val; omega
      rw [hbody1]; simp only [hnl, ↓reduceIte]
      exact ⟨u, rfl, fun k hk => hd k (by omega)⟩
  refine ⟨out, ?_, fun k hk => by rw [vo k hk]; exact Bt k hk,
    fun k hk => by rw [vo k hk]; exact Rt k hk⟩
  rw [hperm, hs, bind_ok, ht, bind_ok, ho]

/-! ## Width-generic sponge (`compress` and `hash`) specifications and proofs -/

/-- Canonical `KoalaBear` state representation at width `W`. -/
def RepSW {W : Usize} (st : Array koala_bear.KoalaBear W) (z : ℕ → FKB) : Prop :=
  ∀ k < W.val, conW st k < pKB ∧ (conW st k : FKB) = z k

theorem zero_repSW (W : Usize) : RepSW (Array.repeat W koala_bear.KoalaBear.ZERO) (fun _ => 0) := by
  intro k hk
  have : conW (Array.repeat W koala_bear.KoalaBear.ZERO) k = 0 := by
    unfold conW koala_bear.KoalaBear.ZERO
    rw [Array.repeat_val, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_replicate]; rfl
  rw [this]; exact ⟨pKB_pos, by simp⟩

theorem repSW_set {W : Usize} {st : Array koala_bear.KoalaBear W} {z : ℕ → FKB}
    (h : RepSW st z) (i : Usize) (v : koala_bear.KoalaBear) (hi : i.val < W.val) (hv : v.val < pKB) :
    RepSW (Aeneas.Std.Array.set st i v) (fun k => if k = i.val then (v.val : FKB) else z k) := by
  intro k hk
  rw [conW_set st i v hi]
  dsimp only
  by_cases e : k = i.val
  · rw [ite_eq_left e, ite_eq_left e]; exact ⟨hv, rfl⟩
  · rw [ite_eq_right e, ite_eq_right e]; exact h k hk

theorem digest8_rep {W : Usize} (hW : 8 ≤ W.val)
    (digFn : Array koala_bear.KoalaBear W → Result (Array koala_bear.KoalaBear 8#usize))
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
    {st : Array koala_bear.KoalaBear W} {z : ℕ → FKB} (h : RepSW st z) :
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

private theorem slice_idx_kb (s : Slice koala_bear.KoalaBear) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok (s.val[i.val]) := by
  unfold Slice.index_usize; simp [h]

private theorem imuW {W : Usize} (st : Array koala_bear.KoalaBear W) (i : Usize) (h : i.val < W.val) :
    Array.index_mut_usize st i =
      .ok (st.val[i.val]'(by rw [lenW]; exact h), Aeneas.Std.Array.set st i) := by
  unfold Array.index_mut_usize
  rw [index_ok st i h, Std.bind_tc_ok]

/-- Width-generic sponge `hash` correctness proof (works for any width `W` and rate `R` with
`0 < R` and `R + 1 < W`, and for all input slice elements). -/
theorem hash_generic (W R : Usize) (hR0 : 0 < R.val) (hRW : R.val + 1 < W.val) (hW : W.val < 100)
    (permSpec : (ℕ → FKB) → ℕ → FKB)
    (permFn : Array koala_bear.KoalaBear W → Result (Array koala_bear.KoalaBear W))
    (hperm : ∀ st z, RepSW st z → ∃ out, permFn st = .ok out ∧ RepSW out (permSpec z))
    (digFn : Array koala_bear.KoalaBear W → Result (Array koala_bear.KoalaBear 8#usize))
    (hdig : ∀ st z, RepSW st z →
      ∃ d, digFn st = .ok d ∧ ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = z k)
    (innerBody : Slice koala_bear.KoalaBear → Array koala_bear.KoalaBear W × Usize × Usize →
      Result (ControlFlow (Array koala_bear.KoalaBear W × Usize × Usize)
        (Array koala_bear.KoalaBear W × Usize)))
    (hinner : ∀ input st at_ lane, innerBody input (st, at_, lane) =
      if lane < R then
        if at_ < Slice.len input then do
          let kb ← Array.index_usize st lane
          let kb1 ← Slice.index_usize input at_
          let kb2 ← koala_bear.KoalaBear.add kb kb1
          let a ← Array.update st lane kb2
          let lane1 ← lift (core.num.Usize.wrapping_add lane 1#usize)
          let at1 ← lift (core.num.Usize.wrapping_add at_ 1#usize)
          ok (cont (a, at1, lane1))
        else ok (done (st, at_))
      else ok (done (st, at_)))
    (outerBody : Slice koala_bear.KoalaBear → Array koala_bear.KoalaBear W × Usize →
      Result (ControlFlow (Array koala_bear.KoalaBear W × Usize) (Array koala_bear.KoalaBear W)))
    (houter : ∀ input st at_, outerBody input (st, at_) =
      if at_ < Slice.len input then do
        let (st1, at1) ← loop (innerBody input) (st, at_, 0#usize)
        let st2 ← permFn st1
        ok (cont (st2, at1))
      else ok (done st))
    (hashFn : koala_bear.KoalaBear → Slice koala_bear.KoalaBear →
      Result (Array koala_bear.KoalaBear 8#usize))
    (hhash : ∀ domain input, hashFn domain input = do
      let st := Array.repeat W koala_bear.KoalaBear.ZERO
      let st1 ← Array.update st R domain
      let i := Slice.len input
      let i1 ← lift (UScalar.cast .U64 i)
      let kb ← koala_bear.KoalaBear.reduce i1
      let i2 ← lift (Std.Usize.wrapping_add R 1#usize)
      let (_, index_mut_back) ← Array.index_mut_usize st1 i2
      let b ← core.slice.Slice.is_empty input
      let st2 ←
        if b then permFn (index_mut_back kb)
        else ok (index_mut_back kb)
      let st3 ← loop (outerBody input) (st2, 0#usize)
      digFn st3)
    (domain : koala_bear.KoalaBear) (hd : domain.val < pKB)
    (input : Slice koala_bear.KoalaBear) :
    let xs := input.val.map fun x => (x.val : FKB)
    ∃ d, hashFn domain input = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = hashSpecW R.val hR0 permSpec domain.val xs k := by
  intro xs
  let L := input.val.length
  have hL : (Slice.len input).val = L := Slice.len_val input
  have hchunk : ∀ (st : Array koala_bear.KoalaBear W) (z : ℕ → FKB) (at0 : Usize),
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
      simp only [hlt, hlt2, ↓reduceIte, ex, ey, er, updU32W u lane r (by omega), lift, bind_ok]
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
            let kb2 ← koala_bear.KoalaBear.add kb kb1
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
  have houter_ok : ∀ (n : ℕ) (st : Array koala_bear.KoalaBear W) (at0 : Usize) (z : ℕ → FKB),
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
  let st0 := Array.repeat W koala_bear.KoalaBear.ZERO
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
  have hupd0 := updU32W (Array.repeat W koala_bear.KoalaBear.ZERO) R domain hR_lt
  have himu1 := imuW (Aeneas.Std.Array.set (Array.repeat W koala_bear.KoalaBear.ZERO) R domain)
    (Std.Usize.wrapping_add R 1#usize) hR1_lt
  simp only [hupd0, lift, hlenKB, himu1, hisEmpty, bind_ok]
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

/-! ## Width 16 (`koala_bear::poseidon2::w16`)

Parameters: `WIDTH = 16`, `RATE = 8`, `DIGEST = 8`, 4 initial full rounds (`w16.INITIAL`),
20 partial rounds (`w16.INTERNAL`, diagonal `w16.DIAG`), 4 final full rounds (`w16.FINAL`),
S-box `x^3`. -/

namespace W16

theorem width_val : koala_bear.poseidon2.w16.WIDTH.val = 16 := by
  unfold koala_bear.poseidon2.w16.WIDTH; rfl

theorem rate_val : koala_bear.poseidon2.w16.RATE.val = 8 := by
  unfold koala_bear.poseidon2.w16.RATE; rfl

theorem digest_val : koala_bear.poseidon2.w16.DIGEST.val = 8 := by
  unfold koala_bear.poseidon2.w16.DIGEST; rfl

def initC (r k : ℕ) : FKB :=
  conW (koala_bear.poseidon2.w16.INITIAL.val.getD r (Array.repeat 16#usize 0#u32)) k

def finC (r k : ℕ) : FKB :=
  conW (koala_bear.poseidon2.w16.FINAL.val.getD r (Array.repeat 16#usize 0#u32)) k

def intC (r : ℕ) : FKB := (koala_bear.poseidon2.w16.INTERNAL.val.getD r 0#u32).val

def diagC (k : ℕ) : FKB := conW koala_bear.poseidon2.w16.DIAG k

/-- Mathematical specification of width-16 KoalaBear Poseidon2. -/
def permutation (z : ℕ → FKB) : ℕ → FKB :=
  permutationW 4 20 initC finC intC diagC z

/-- Two-to-one compression: `permutation(left || right)[..8]`. -/
def compressSpec (l r : ℕ → FKB) : ℕ → FKB :=
  permutation fun k => if k < 8 then l k else r (k - 8)

/-- Width-16 sponge hash specification (`RATE = 8`, `DIGEST = 8`). -/
def hashSpec (domain : FKB) (xs : List FKB) : ℕ → FKB :=
  hashSpecW 8 (by decide) permutation domain xs

theorem sbox_ok (x : U64) (h : x.val < 2 ^ 31) :
    ∃ y, koala_bear.poseidon2.w16.sbox x = .ok y ∧ y.val = x.val ^ 3 % pKB :=
  sbox_kernel_ok koala_bear.poseidon2.w16.sbox (fun _ => rfl) x h

theorem mix_blocks_ok (s : Array U64 16#usize) (hB : ∀ k < 16, laneW s k < 2 ^ 40) :
    ∃ t, koala_bear.poseidon2.w16.mix_blocks s = .ok t ∧ ∀ k < 16, laneW t k = blockN (laneW s) k :=
  mix_blocks_generic 4 rfl (by decide)
    (fun x => koala_bear.poseidon2.w16.mix_blocks_loop.body x.1 x.2)
    (fun s k => by
      unfold koala_bear.poseidon2.w16.mix_blocks_loop.body koala_bear.poseidon2.w16.WIDTH; rfl)
    s hB

theorem mix_columns_ok (s : Array U64 16#usize) (hB : ∀ k < 16, laneW s k < 2 ^ 40) :
    ∃ t, koala_bear.poseidon2.w16.mix_columns s = .ok t ∧
      ∀ k < 16, laneW t k = columnsNW 4 (laneW s) k := by
  have col4 : ∀ (f : ℕ → ℕ) (k : ℕ),
      columnsNW 4 f k = f k + (f (k % 4) + f (k % 4 + 4) + f (k % 4 + 8) + f (k % 4 + 12)) := by
    intro f k; unfold columnsNW; simp [Finset.sum_range_succ]
  refine loop_spec (fun x => koala_bear.poseidon2.w16.mix_columns_loop.body x.1 x.2)
    (fun n x => x.2.val + n = 4 ∧
      (∀ k < 16, k % 4 < x.2.val → laneW x.1 k = columnsNW 4 (laneW s) k) ∧
      ∀ k < 16, x.2.val ≤ k % 4 → laneW x.1 k = laneW s k)
    (fun t => ∀ k < 16, laneW t k = columnsNW 4 (laneW s) k) ?_ ?_ 4 (s, 0#usize)
    ⟨rfl, fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  · rintro n ⟨u, c⟩ ⟨hn, hd, hr⟩
    dsimp only at hn hd hr ⊢
    have hc : c < 4#usize := by change c.val < 4; omega
    unfold koala_bear.poseidon2.w16.mix_columns_loop.body
    simp only [hc, ↓reduceIte, lift, bind_ok]
    have e1 : (core.num.Usize.wrapping_add c 1#usize).val = c.val + 1 := addU (by change c.val + 1 < _; omega)
    have e4 : (core.num.Usize.wrapping_add c 4#usize).val = c.val + 4 := addU (by change c.val + 4 < _; omega)
    have e8 : (core.num.Usize.wrapping_add c 8#usize).val = c.val + 8 := addU (by change c.val + 8 < _; omega)
    have e12 : (core.num.Usize.wrapping_add c 12#usize).val = c.val + 12 := addU (by change c.val + 12 < _; omega)
    generalize core.num.Usize.wrapping_add c 1#usize = c1 at e1 ⊢
    generalize core.num.Usize.wrapping_add c 4#usize = c4 at e4 ⊢
    generalize core.num.Usize.wrapping_add c 8#usize = c8 at e8 ⊢
    generalize core.num.Usize.wrapping_add c 12#usize = c12 at e12 ⊢
    obtain ⟨x0, h0, v0⟩ := idxW u c (by change c.val < 16; omega)
    obtain ⟨x1, h1, v1⟩ := idxW u c4 (by change c4.val < 16; omega)
    obtain ⟨x2, h2, v2⟩ := idxW u c8 (by change c8.val < 16; omega)
    obtain ⟨x3, h3, v3⟩ := idxW u c12 (by change c12.val < 16; omega)
    simp only [h0, h1, h2, h3, bind_ok]
    rw [hr _ (by omega) (by omega)] at v0 v1 v2 v3
    rw [e4] at v1; rw [e8] at v2; rw [e12] at v3
    have B0 := hB c.val (by omega)
    have B1 := hB (c.val + 4) (by omega)
    have B2 := hB (c.val + 8) (by omega)
    have B3 := hB (c.val + 12) (by omega)
    rw [← v0] at B0; rw [← v1] at B1; rw [← v2] at B2; rw [← v3] at B3
    have t1 := add64 (a := x0) (b := x1) (by omega)
    generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
    have t2 := add64 (a := q1) (b := x2) (by omega)
    generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
    have t3 := add64 (a := q2) (b := x3) (by omega)
    generalize core.num.U64.wrapping_add q2 x3 = sum at t3 ⊢
    have go : ∀ x : U64, x.val < 2 ^ 40 → (core.num.U64.wrapping_add x sum).val = x.val + sum.val :=
      fun x hx => add64 (by omega)
    obtain ⟨u0, g0, w0⟩ := updW u c (core.num.U64.wrapping_add x0 sum) (by change c.val < 16; omega)
    simp only [g0, bind_ok]
    rw [go _ B0] at w0
    obtain ⟨y1, k1, z1⟩ := idxW u0 c4 (by change c4.val < 16; omega)
    rw [w0, ite_eq_right (by omega), hr _ (by omega) (by omega), e4, ← v1] at z1
    obtain ⟨u1, g1, w1⟩ := updW u0 c4 (core.num.U64.wrapping_add y1 sum) (by change c4.val < 16; omega)
    simp only [k1, g1, bind_ok]
    rw [go _ (by omega), z1] at w1
    obtain ⟨y2, k2, z2⟩ := idxW u1 c8 (by change c8.val < 16; omega)
    rw [w1, ite_eq_right (by omega), w0, ite_eq_right (by omega), hr _ (by omega) (by omega), e8, ← v2] at z2
    obtain ⟨u2, g2, w2⟩ := updW u1 c8 (core.num.U64.wrapping_add y2 sum) (by change c8.val < 16; omega)
    simp only [k2, g2, bind_ok]
    rw [go _ (by omega), z2] at w2
    obtain ⟨y3, k3, z3⟩ := idxW u2 c12 (by change c12.val < 16; omega)
    rw [w2, ite_eq_right (by omega), w1, ite_eq_right (by omega), w0, ite_eq_right (by omega),
      hr _ (by omega) (by omega), e12, ← v3] at z3
    obtain ⟨u3, g3, w3⟩ := updW u2 c12 (core.num.U64.wrapping_add y3 sum) (by change c12.val < 16; omega)
    simp only [k3, g3, bind_ok]
    rw [go _ (by omega), z3] at w3
    refine ⟨_, rfl, by dsimp only; omega, ?_, ?_⟩
    · intro j hj hj4
      dsimp only at hj4 ⊢
      rw [w3, w2, w1, w0, e4, e8, e12]
      by_cases hlt : j % 4 < c.val
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hd j hj hlt
      · have hm : j % 4 = c.val := by omega
        have hj' : j = c.val ∨ j = c.val + 4 ∨ j = c.val + 8 ∨ j = c.val + 12 := by omega
        rw [col4, hm, ← v0, ← v1, ← v2, ← v3]
        rcases hj' with h | h | h | h <;> subst h <;>
          simp only [← v0, ← v1, ← v2, ← v3] <;> split_ifs <;> omega
    · intro j hj hj4
      dsimp only at hj4 ⊢
      rw [w3, w2, w1, w0, e4, e8, e12, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hr j hj (by omega)
  · rintro ⟨u, c⟩ ⟨hn, hd, _⟩
    dsimp only at hn hd ⊢
    have hc : ¬ c < 4#usize := by change ¬ c.val < 4; omega
    unfold koala_bear.poseidon2.w16.mix_columns_loop.body
    simp only [hc, ↓reduceIte]
    exact ⟨u, rfl, fun j hj => hd j hj (by omega)⟩

theorem full_sbox_ok (s : Array U64 16#usize) (rc : Array U32 16#usize)
    (hB : ∀ k < 16, laneW s k < 2 ^ 40) :
    ∃ t, koala_bear.poseidon2.w16.full_sbox s rc = .ok t ∧
      ∀ k < 16, laneW t k = ((laneW s k + conW rc k) % pKB) ^ 3 % pKB :=
  full_sbox_generic (by decide) koala_bear.poseidon2.w16.sbox sbox_ok rc
    (fun x => koala_bear.poseidon2.w16.full_sbox_loop.body rc x.1 x.2)
    (fun s i => by
      unfold koala_bear.poseidon2.w16.full_sbox_loop.body koala_bear.poseidon2.w16.WIDTH; rfl)
    s hB

theorem reduce_lanes_ok (s : Array U64 16#usize) :
    ∃ t, koala_bear.poseidon2.w16.reduce_lanes s = .ok t ∧ ∀ k < 16, laneW t k = laneW s k % pKB :=
  reduce_lanes_generic (by decide)
    (fun x => koala_bear.poseidon2.w16.reduce_lanes_loop.body x.1 x.2)
    (fun s i => by
      unfold koala_bear.poseidon2.w16.reduce_lanes_loop.body koala_bear.poseidon2.w16.WIDTH; rfl)
    s

theorem lane_sum_ok (s : Array U64 16#usize) (hB : ∀ k < 16, laneW s k < 2 ^ 40) :
    ∃ r, koala_bear.poseidon2.w16.lane_sum s = .ok r ∧ r.val = ∑ k ∈ Finset.range 16, laneW s k :=
  lane_sum_generic (by decide) s
    (fun x => koala_bear.poseidon2.w16.lane_sum_loop.body s x.1 x.2)
    (fun sum i => by
      unfold koala_bear.poseidon2.w16.lane_sum_loop.body koala_bear.poseidon2.w16.WIDTH; rfl)
    hB

theorem partial_round_ok (s : Array U64 16#usize) (rc : U32) (hB : ∀ k < 16, laneW s k < pKB) :
    let x := ((laneW s 0 + rc.val) % pKB) ^ 3 % pKB
    let f := fun k => if k = 0 then x else laneW s k
    let S := ∑ k ∈ Finset.range 16, f k
    ∃ t, koala_bear.poseidon2.w16.partial_round s rc = .ok t ∧
      ∀ k < 16, laneW t k = (S + f k * conW koala_bear.poseidon2.w16.DIAG k) % pKB :=
  partial_round_generic (by decide) (by decide) koala_bear.poseidon2.w16.DIAG
    koala_bear.poseidon2.w16.sbox sbox_ok
    koala_bear.poseidon2.w16.lane_sum lane_sum_ok
    (fun p_ sum x => koala_bear.poseidon2.w16.partial_round_loop.body p_ sum x.1 x.2)
    (fun p_ sum u i => by
      unfold koala_bear.poseidon2.w16.partial_round_loop.body koala_bear.poseidon2.w16.WIDTH; rfl)
    koala_bear.poseidon2.w16.partial_round
    (fun s rc => by
      unfold koala_bear.poseidon2.w16.partial_round koala_bear.poseidon2.w16.partial_round_loop; rfl)
    s rc hB

theorem permute_lanes_rep {s : Array U64 16#usize} {z : ℕ → FKB}
    (hB : ∀ k < 16, laneW s k < pKB) (h : RepW s z) :
    ∃ t, koala_bear.poseidon2.w16.permute_lanes s = .ok t ∧
      RepW t (permutation z) ∧ ∀ k < 16, laneW t k < pKB :=
  permute_lanes_generic (W := 16#usize) (Rp := 20#usize) 4 rfl (by decide) (by decide)
    koala_bear.poseidon2.w16.INITIAL koala_bear.poseidon2.w16.FINAL
    koala_bear.poseidon2.w16.INTERNAL koala_bear.poseidon2.w16.DIAG
    koala_bear.poseidon2.w16.mix_blocks koala_bear.poseidon2.w16.mix_columns
    koala_bear.poseidon2.w16.reduce_lanes koala_bear.poseidon2.w16.full_round
    koala_bear.poseidon2.w16.partial_round
    (fun x => koala_bear.poseidon2.w16.permute_lanes_loop0.body x.1 x.2)
    (fun x => koala_bear.poseidon2.w16.permute_lanes_loop1.body x.1 x.2)
    (fun x => koala_bear.poseidon2.w16.permute_lanes_loop2.body x.1 x.2)
    koala_bear.poseidon2.w16.permute_lanes
    (fun s => by
      unfold koala_bear.poseidon2.w16.permute_lanes koala_bear.poseidon2.w16.permute_lanes_loop0
        koala_bear.poseidon2.w16.permute_lanes_loop1 koala_bear.poseidon2.w16.permute_lanes_loop2
      rfl)
    (fun s r x t hr hx ht => by
      have hr' : r < 4#usize := hr
      unfold koala_bear.poseidon2.w16.permute_lanes_loop0.body
      simp only [hr', ↓reduceIte, hx, ht, lift, bind_ok])
    (fun s r hr => by
      have hr' : ¬ r < 4#usize := by change ¬ r.val < 4; omega
      unfold koala_bear.poseidon2.w16.permute_lanes_loop0.body
      simp only [hr', ↓reduceIte])
    (fun s r x t hr hx ht => by
      have hr' : r < 20#usize := hr
      unfold koala_bear.poseidon2.w16.permute_lanes_loop1.body
      simp only [hr', ↓reduceIte, hx, ht, lift, bind_ok])
    (fun s r hr => by
      have hr' : ¬ r < 20#usize := by change r.val = 20 at hr; change ¬ r.val < 20; omega
      unfold koala_bear.poseidon2.w16.permute_lanes_loop1.body
      simp only [hr', ↓reduceIte])
    (fun s r x t hr hx ht => by
      have hr' : r < 4#usize := hr
      unfold koala_bear.poseidon2.w16.permute_lanes_loop2.body
      simp only [hr', ↓reduceIte, hx, ht, lift, bind_ok])
    (fun s r hr => by
      have hr' : ¬ r < 4#usize := by change ¬ r.val < 4; omega
      unfold koala_bear.poseidon2.w16.permute_lanes_loop2.body
      simp only [hr', ↓reduceIte])
    mix_blocks_ok mix_columns_ok reduce_lanes_ok
    (fun s z rc hB h => full_round_repW 4 rfl (by decide)
      koala_bear.poseidon2.w16.full_sbox koala_bear.poseidon2.w16.mix_blocks
      koala_bear.poseidon2.w16.mix_columns koala_bear.poseidon2.w16.full_round
      (fun _ _ => rfl) full_sbox_ok mix_blocks_ok mix_columns_ok rc hB h)
    (fun s z rc hB h => partial_round_repW (by decide) koala_bear.poseidon2.w16.DIAG
      koala_bear.poseidon2.w16.partial_round partial_round_ok rc hB h)
    hB h

/-- **`koala_bear::poseidon2::w16::permute`** never panics or overflows on canonical inputs,
returns canonical outputs, and equals the width-16 Poseidon2 permutation. -/
theorem permute_correct (st : Array koala_bear.KoalaBear 16#usize)
    (hB : ∀ k < 16, conW st k < pKB) :
    ∃ out, koala_bear.poseidon2.w16.permute st = .ok out ∧
      (∀ k < 16, conW out k < pKB) ∧
      ∀ k < 16, (conW out k : FKB) = permutation (fun j => (conW st j : FKB)) k :=
  permute_generic (by decide) permutation koala_bear.poseidon2.w16.permute_lanes
    (fun _ _ hB h => permute_lanes_rep hB h)
    (fun st x => koala_bear.poseidon2.w16.permute_loop0.body st x.1 x.2)
    (fun st s i => by
      unfold koala_bear.poseidon2.w16.permute_loop0.body koala_bear.poseidon2.w16.WIDTH; rfl)
    (fun s x => koala_bear.poseidon2.w16.permute_loop1.body s x.1 x.2)
    (fun s st i => by
      unfold koala_bear.poseidon2.w16.permute_loop1.body koala_bear.poseidon2.w16.WIDTH; rfl)
    koala_bear.poseidon2.w16.permute
    (fun st => by
      unfold koala_bear.poseidon2.w16.permute koala_bear.poseidon2.w16.permute_loop0
        koala_bear.poseidon2.w16.permute_loop1; rfl)
    st hB

theorem permute_rep {st : Array koala_bear.KoalaBear 16#usize} {z : ℕ → FKB} (h : RepSW st z) :
    ∃ out, koala_bear.poseidon2.w16.permute st = .ok out ∧ RepSW out (permutation z) := by
  obtain ⟨out, ho, Bo, Vo⟩ := permute_correct st (fun k hk => (h k hk).1)
  refine ⟨out, ho, fun k hk => ⟨Bo k hk, ?_⟩⟩
  rw [Vo k hk]
  exact permutationW_agree (by decide) initC finC intC diagC (fun j hj => (h j hj).2) k hk

/-- **`koala_bear::poseidon2::w16::compress`** equals `compressSpec` on canonical digests. -/
theorem compress_correct (left right : Array koala_bear.KoalaBear 8#usize)
    (hl : ∀ k < 8, conW left k < pKB) (hr : ∀ k < 8, conW right k < pKB) :
    ∃ d, koala_bear.poseidon2.w16.compress left right = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧
        (conW d k : FKB) = compressSpec (fun j => (conW left j : FKB)) (fun j => (conW right j : FKB)) k := by
  let w : ℕ → FKB := fun k => if k < 8 then (conW left k : FKB) else (conW right (k - 8) : FKB)
  obtain ⟨st1, h1, R1⟩ : ∃ st1,
      koala_bear.poseidon2.w16.compress_loop left right
        (Array.repeat 16#usize koala_bear.KoalaBear.ZERO) 0#usize = .ok st1 ∧ RepSW st1 w := by
    unfold koala_bear.poseidon2.w16.compress_loop
    refine loop_spec (fun x => koala_bear.poseidon2.w16.compress_loop.body left right x.1 x.2)
      (fun n x => x.2.val + n = 8 ∧
        RepSW x.1 fun k => if k < x.2.val then (conW left k : FKB)
          else if 8 ≤ k ∧ k < 8 + x.2.val then (conW right (k - 8) : FKB) else 0)
      (fun st1 => RepSW st1 w) ?_ ?_ 8
      (Array.repeat 16#usize koala_bear.KoalaBear.ZERO, 0#usize)
      ⟨rfl, fun k hk => by
        obtain ⟨B, V⟩ := zero_repSW 16#usize k hk
        refine ⟨B, V.trans ?_⟩
        simp⟩
    · rintro n ⟨u, i⟩ ⟨hn, hR⟩
      dsimp only at hn hR ⊢
      have hi : i.val < 8 := by omega
      have hlt : i < koala_bear.poseidon2.w16.DIGEST := by
        change i.val < koala_bear.poseidon2.w16.DIGEST.val; rw [digest_val]; exact hi
      have ei8 : (core.num.Usize.wrapping_add i koala_bear.poseidon2.w16.DIGEST).val = i.val + 8 := by
        rw [addU (by rw [digest_val]; omega), digest_val]
      obtain ⟨xl, exl, vxl⟩ := idxU32W left i hi
      obtain ⟨xr, exr, vxr⟩ := idxU32W right i hi
      have hupd2 := updU32W (Aeneas.Std.Array.set u i xl)
        (core.num.Usize.wrapping_add i koala_bear.poseidon2.w16.DIGEST) xr
        (by rw [ei8]; change i.val + 8 < 16; omega)
      unfold koala_bear.poseidon2.w16.compress_loop.body
      simp only [hlt, ↓reduceIte, exl, exr, updU32W u i xl (by change i.val < 16; omega),
        hupd2, lift, bind_ok]
      refine ⟨_, rfl, by rw [nextW (W := 16#usize) (by decide) i (by change i.val < 16; omega)]; omega, ?_⟩
      dsimp only
      rw [nextW (W := 16#usize) (by decide) i (by change i.val < 16; omega)]
      have R1' := repSW_set hR i xl (by change i.val < 16; omega) (by rw [vxl]; exact hl i.val hi)
      have R2' := repSW_set R1' (core.num.Usize.wrapping_add i koala_bear.poseidon2.w16.DIGEST) xr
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
      have hnl : ¬ i < koala_bear.poseidon2.w16.DIGEST := by
        change ¬ i.val < koala_bear.poseidon2.w16.DIGEST.val; rw [digest_val]; omega
      unfold koala_bear.poseidon2.w16.compress_loop.body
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
  obtain ⟨d, hd, Rd⟩ := digest8_rep (by decide) koala_bear.poseidon2.w16.digest (fun _ => rfl) R2
  refine ⟨d, ?_, Rd⟩
  unfold koala_bear.poseidon2.w16.compress
  dsimp only
  rw [h1, bind_ok, h2, bind_ok, hd]

/-- **`koala_bear::poseidon2::w16::hash`** equals `hashSpec` for every input slice. -/
theorem hash_correct (domain : koala_bear.KoalaBear) (hd : domain.val < pKB)
    (input : Slice koala_bear.KoalaBear) :
    let xs := input.val.map fun x => (x.val : FKB)
    ∃ d, koala_bear.poseidon2.w16.hash domain input = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = hashSpec domain.val xs k :=
  hash_generic 16#usize 8#usize (by decide) (by decide) (by decide)
    permutation
    koala_bear.poseidon2.w16.permute (fun _ _ => permute_rep)
    koala_bear.poseidon2.w16.digest (fun _ _ => digest8_rep (by decide) koala_bear.poseidon2.w16.digest (fun _ => rfl))
    (fun input x => koala_bear.poseidon2.w16.hash_loop0_loop0.body input x.1 x.2.1 x.2.2)
    (fun input st at_ lane => by
      unfold koala_bear.poseidon2.w16.hash_loop0_loop0.body koala_bear.poseidon2.w16.RATE; rfl)
    (fun input x => koala_bear.poseidon2.w16.hash_loop0.body input x.1 x.2)
    (fun input st at_ => by
      unfold koala_bear.poseidon2.w16.hash_loop0.body koala_bear.poseidon2.w16.hash_loop0_loop0; rfl)
    koala_bear.poseidon2.w16.hash
    (fun domain input => by
      unfold koala_bear.poseidon2.w16.hash koala_bear.poseidon2.w16.hash_loop0
        koala_bear.poseidon2.w16.RATE; rfl)
    domain hd input

end W16

/-! ## Width 24 (`koala_bear::poseidon2::w24`)

Parameters: `WIDTH = 24`, `RATE = 16`, `DIGEST = 8`, 4 initial full rounds (`w24.INITIAL`),
23 partial rounds (`w24.INTERNAL`, diagonal `w24.DIAG`), 4 final full rounds (`w24.FINAL`),
S-box `x^3`. -/

namespace W24

theorem width_val : koala_bear.poseidon2.w24.WIDTH.val = 24 := by
  unfold koala_bear.poseidon2.w24.WIDTH; rfl

theorem rate_val : koala_bear.poseidon2.w24.RATE.val = 16 := by
  unfold koala_bear.poseidon2.w24.RATE; rfl

theorem digest_val : koala_bear.poseidon2.w24.DIGEST.val = 8 := by
  unfold koala_bear.poseidon2.w24.DIGEST; rfl

def initC (r k : ℕ) : FKB :=
  conW (koala_bear.poseidon2.w24.INITIAL.val.getD r (Array.repeat 24#usize 0#u32)) k

def finC (r k : ℕ) : FKB :=
  conW (koala_bear.poseidon2.w24.FINAL.val.getD r (Array.repeat 24#usize 0#u32)) k

def intC (r : ℕ) : FKB := (koala_bear.poseidon2.w24.INTERNAL.val.getD r 0#u32).val

def diagC (k : ℕ) : FKB := conW koala_bear.poseidon2.w24.DIAG k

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

theorem sbox_ok (x : U64) (h : x.val < 2 ^ 31) :
    ∃ y, koala_bear.poseidon2.w24.sbox x = .ok y ∧ y.val = x.val ^ 3 % pKB :=
  sbox_kernel_ok koala_bear.poseidon2.w24.sbox (fun _ => rfl) x h

theorem mix_blocks_ok (s : Array U64 24#usize) (hB : ∀ k < 24, laneW s k < 2 ^ 40) :
    ∃ t, koala_bear.poseidon2.w24.mix_blocks s = .ok t ∧ ∀ k < 24, laneW t k = blockN (laneW s) k :=
  mix_blocks_generic 6 rfl (by decide)
    (fun x => koala_bear.poseidon2.w24.mix_blocks_loop.body x.1 x.2)
    (fun s k => by
      unfold koala_bear.poseidon2.w24.mix_blocks_loop.body koala_bear.poseidon2.w24.WIDTH; rfl)
    s hB

theorem mix_columns_ok (s : Array U64 24#usize) (hB : ∀ k < 24, laneW s k < 2 ^ 40) :
    ∃ t, koala_bear.poseidon2.w24.mix_columns s = .ok t ∧
      ∀ k < 24, laneW t k = columnsNW 6 (laneW s) k := by
  have col6 : ∀ (f : ℕ → ℕ) (k : ℕ),
      columnsNW 6 f k =
        f k + (f (k % 4) + f (k % 4 + 4) + f (k % 4 + 8) + f (k % 4 + 12) + f (k % 4 + 16) + f (k % 4 + 20)) := by
    intro f k; unfold columnsNW; simp [Finset.sum_range_succ]
  refine loop_spec (fun x => koala_bear.poseidon2.w24.mix_columns_loop.body x.1 x.2)
    (fun n x => x.2.val + n = 4 ∧
      (∀ k < 24, k % 4 < x.2.val → laneW x.1 k = columnsNW 6 (laneW s) k) ∧
      ∀ k < 24, x.2.val ≤ k % 4 → laneW x.1 k = laneW s k)
    (fun t => ∀ k < 24, laneW t k = columnsNW 6 (laneW s) k) ?_ ?_ 4 (s, 0#usize)
    ⟨rfl, fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  · rintro n ⟨u, c⟩ ⟨hn, hd, hr⟩
    dsimp only at hn hd hr ⊢
    have hc : c < 4#usize := by change c.val < 4; omega
    unfold koala_bear.poseidon2.w24.mix_columns_loop.body
    simp only [hc, ↓reduceIte, lift, bind_ok]
    have e1 : (core.num.Usize.wrapping_add c 1#usize).val = c.val + 1 := addU (by change c.val + 1 < _; omega)
    have e4 : (core.num.Usize.wrapping_add c 4#usize).val = c.val + 4 := addU (by change c.val + 4 < _; omega)
    have e8 : (core.num.Usize.wrapping_add c 8#usize).val = c.val + 8 := addU (by change c.val + 8 < _; omega)
    have e12 : (core.num.Usize.wrapping_add c 12#usize).val = c.val + 12 := addU (by change c.val + 12 < _; omega)
    have e16 : (core.num.Usize.wrapping_add c 16#usize).val = c.val + 16 := addU (by change c.val + 16 < _; omega)
    have e20 : (core.num.Usize.wrapping_add c 20#usize).val = c.val + 20 := addU (by change c.val + 20 < _; omega)
    generalize core.num.Usize.wrapping_add c 1#usize = c1 at e1 ⊢
    generalize core.num.Usize.wrapping_add c 4#usize = c4 at e4 ⊢
    generalize core.num.Usize.wrapping_add c 8#usize = c8 at e8 ⊢
    generalize core.num.Usize.wrapping_add c 12#usize = c12 at e12 ⊢
    generalize core.num.Usize.wrapping_add c 16#usize = c16 at e16 ⊢
    generalize core.num.Usize.wrapping_add c 20#usize = c20 at e20 ⊢
    obtain ⟨x0, h0, v0⟩ := idxW u c (by change c.val < 24; omega)
    obtain ⟨x1, h1, v1⟩ := idxW u c4 (by change c4.val < 24; omega)
    obtain ⟨x2, h2, v2⟩ := idxW u c8 (by change c8.val < 24; omega)
    obtain ⟨x3, h3, v3⟩ := idxW u c12 (by change c12.val < 24; omega)
    obtain ⟨x4, h4, v4⟩ := idxW u c16 (by change c16.val < 24; omega)
    obtain ⟨x5, h5, v5⟩ := idxW u c20 (by change c20.val < 24; omega)
    simp only [h0, h1, h2, h3, h4, h5, bind_ok]
    rw [hr _ (by omega) (by omega)] at v0 v1 v2 v3 v4 v5
    rw [e4] at v1; rw [e8] at v2; rw [e12] at v3; rw [e16] at v4; rw [e20] at v5
    have B0 := hB c.val (by omega)
    have B1 := hB (c.val + 4) (by omega)
    have B2 := hB (c.val + 8) (by omega)
    have B3 := hB (c.val + 12) (by omega)
    have B4 := hB (c.val + 16) (by omega)
    have B5 := hB (c.val + 20) (by omega)
    rw [← v0] at B0; rw [← v1] at B1; rw [← v2] at B2; rw [← v3] at B3; rw [← v4] at B4; rw [← v5] at B5
    have t1 := add64 (a := x0) (b := x1) (by omega)
    generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢
    have t2 := add64 (a := q1) (b := x2) (by omega)
    generalize core.num.U64.wrapping_add q1 x2 = q2 at t2 ⊢
    have t3 := add64 (a := q2) (b := x3) (by omega)
    generalize core.num.U64.wrapping_add q2 x3 = q3 at t3 ⊢
    have t4 := add64 (a := q3) (b := x4) (by omega)
    generalize core.num.U64.wrapping_add q3 x4 = q4 at t4 ⊢
    have t5 := add64 (a := q4) (b := x5) (by omega)
    generalize core.num.U64.wrapping_add q4 x5 = sum at t5 ⊢
    have go : ∀ x : U64, x.val < 2 ^ 40 → (core.num.U64.wrapping_add x sum).val = x.val + sum.val :=
      fun x hx => add64 (by omega)
    obtain ⟨u0, g0, w0⟩ := updW u c (core.num.U64.wrapping_add x0 sum) (by change c.val < 24; omega)
    simp only [g0, bind_ok]
    rw [go _ B0] at w0
    obtain ⟨y1, k1, z1⟩ := idxW u0 c4 (by change c4.val < 24; omega)
    rw [w0, ite_eq_right (by omega), hr _ (by omega) (by omega), e4, ← v1] at z1
    obtain ⟨u1, g1, w1⟩ := updW u0 c4 (core.num.U64.wrapping_add y1 sum) (by change c4.val < 24; omega)
    simp only [k1, g1, bind_ok]
    rw [go _ (by omega), z1] at w1
    obtain ⟨y2, k2, z2⟩ := idxW u1 c8 (by change c8.val < 24; omega)
    rw [w1, ite_eq_right (by omega), w0, ite_eq_right (by omega), hr _ (by omega) (by omega), e8, ← v2] at z2
    obtain ⟨u2, g2, w2⟩ := updW u1 c8 (core.num.U64.wrapping_add y2 sum) (by change c8.val < 24; omega)
    simp only [k2, g2, bind_ok]
    rw [go _ (by omega), z2] at w2
    obtain ⟨y3, k3, z3⟩ := idxW u2 c12 (by change c12.val < 24; omega)
    rw [w2, ite_eq_right (by omega), w1, ite_eq_right (by omega), w0, ite_eq_right (by omega),
      hr _ (by omega) (by omega), e12, ← v3] at z3
    obtain ⟨u3, g3, w3⟩ := updW u2 c12 (core.num.U64.wrapping_add y3 sum) (by change c12.val < 24; omega)
    simp only [k3, g3, bind_ok]
    rw [go _ (by omega), z3] at w3
    obtain ⟨y4, k4, z4⟩ := idxW u3 c16 (by change c16.val < 24; omega)
    rw [w3, ite_eq_right (by omega), w2, ite_eq_right (by omega), w1, ite_eq_right (by omega), w0,
      ite_eq_right (by omega), hr _ (by omega) (by omega), e16, ← v4] at z4
    obtain ⟨u4, g4, w4⟩ := updW u3 c16 (core.num.U64.wrapping_add y4 sum) (by change c16.val < 24; omega)
    simp only [k4, g4, bind_ok]
    rw [go _ (by omega), z4] at w4
    obtain ⟨y5, k5, z5⟩ := idxW u4 c20 (by change c20.val < 24; omega)
    rw [w4, ite_eq_right (by omega), w3, ite_eq_right (by omega), w2, ite_eq_right (by omega), w1,
      ite_eq_right (by omega), w0, ite_eq_right (by omega), hr _ (by omega) (by omega), e20, ← v5] at z5
    obtain ⟨u5, g5, w5⟩ := updW u4 c20 (core.num.U64.wrapping_add y5 sum) (by change c20.val < 24; omega)
    simp only [k5, g5, bind_ok]
    rw [go _ (by omega), z5] at w5
    refine ⟨_, rfl, by dsimp only; omega, ?_, ?_⟩
    · intro j hj hj4
      dsimp only at hj4 ⊢
      rw [w5, w4, w3, w2, w1, w0, e4, e8, e12, e16, e20]
      by_cases hlt : j % 4 < c.val
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hd j hj hlt
      · have hm : j % 4 = c.val := by omega
        have hj' : j = c.val ∨ j = c.val + 4 ∨ j = c.val + 8 ∨ j = c.val + 12 ∨ j = c.val + 16 ∨ j = c.val + 20 := by
          omega
        rw [col6, hm, ← v0, ← v1, ← v2, ← v3, ← v4, ← v5]
        rcases hj' with h | h | h | h | h | h <;> subst h <;>
          simp only [← v0, ← v1, ← v2, ← v3, ← v4, ← v5] <;> split_ifs <;> omega
    · intro j hj hj4
      dsimp only at hj4 ⊢
      rw [w5, w4, w3, w2, w1, w0, e4, e8, e12, e16, e20, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hr j hj (by omega)
  · rintro ⟨u, c⟩ ⟨hn, hd, _⟩
    dsimp only at hn hd ⊢
    have hc : ¬ c < 4#usize := by change ¬ c.val < 4; omega
    unfold koala_bear.poseidon2.w24.mix_columns_loop.body
    simp only [hc, ↓reduceIte]
    exact ⟨u, rfl, fun j hj => hd j hj (by omega)⟩

theorem full_sbox_ok (s : Array U64 24#usize) (rc : Array U32 24#usize)
    (hB : ∀ k < 24, laneW s k < 2 ^ 40) :
    ∃ t, koala_bear.poseidon2.w24.full_sbox s rc = .ok t ∧
      ∀ k < 24, laneW t k = ((laneW s k + conW rc k) % pKB) ^ 3 % pKB :=
  full_sbox_generic (by decide) koala_bear.poseidon2.w24.sbox sbox_ok rc
    (fun x => koala_bear.poseidon2.w24.full_sbox_loop.body rc x.1 x.2)
    (fun s i => by
      unfold koala_bear.poseidon2.w24.full_sbox_loop.body koala_bear.poseidon2.w24.WIDTH; rfl)
    s hB

theorem reduce_lanes_ok (s : Array U64 24#usize) :
    ∃ t, koala_bear.poseidon2.w24.reduce_lanes s = .ok t ∧ ∀ k < 24, laneW t k = laneW s k % pKB :=
  reduce_lanes_generic (by decide)
    (fun x => koala_bear.poseidon2.w24.reduce_lanes_loop.body x.1 x.2)
    (fun s i => by
      unfold koala_bear.poseidon2.w24.reduce_lanes_loop.body koala_bear.poseidon2.w24.WIDTH; rfl)
    s

theorem lane_sum_ok (s : Array U64 24#usize) (hB : ∀ k < 24, laneW s k < 2 ^ 40) :
    ∃ r, koala_bear.poseidon2.w24.lane_sum s = .ok r ∧ r.val = ∑ k ∈ Finset.range 24, laneW s k :=
  lane_sum_generic (by decide) s
    (fun x => koala_bear.poseidon2.w24.lane_sum_loop.body s x.1 x.2)
    (fun sum i => by
      unfold koala_bear.poseidon2.w24.lane_sum_loop.body koala_bear.poseidon2.w24.WIDTH; rfl)
    hB

theorem partial_round_ok (s : Array U64 24#usize) (rc : U32) (hB : ∀ k < 24, laneW s k < pKB) :
    let x := ((laneW s 0 + rc.val) % pKB) ^ 3 % pKB
    let f := fun k => if k = 0 then x else laneW s k
    let S := ∑ k ∈ Finset.range 24, f k
    ∃ t, koala_bear.poseidon2.w24.partial_round s rc = .ok t ∧
      ∀ k < 24, laneW t k = (S + f k * conW koala_bear.poseidon2.w24.DIAG k) % pKB :=
  partial_round_generic (by decide) (by decide) koala_bear.poseidon2.w24.DIAG
    koala_bear.poseidon2.w24.sbox sbox_ok
    koala_bear.poseidon2.w24.lane_sum lane_sum_ok
    (fun p_ sum x => koala_bear.poseidon2.w24.partial_round_loop.body p_ sum x.1 x.2)
    (fun p_ sum u i => by
      unfold koala_bear.poseidon2.w24.partial_round_loop.body koala_bear.poseidon2.w24.WIDTH; rfl)
    koala_bear.poseidon2.w24.partial_round
    (fun s rc => by
      unfold koala_bear.poseidon2.w24.partial_round koala_bear.poseidon2.w24.partial_round_loop; rfl)
    s rc hB

theorem permute_lanes_rep {s : Array U64 24#usize} {z : ℕ → FKB}
    (hB : ∀ k < 24, laneW s k < pKB) (h : RepW s z) :
    ∃ t, koala_bear.poseidon2.w24.permute_lanes s = .ok t ∧
      RepW t (permutation z) ∧ ∀ k < 24, laneW t k < pKB :=
  permute_lanes_generic (W := 24#usize) (Rp := 23#usize) 6 rfl (by decide) (by decide)
    koala_bear.poseidon2.w24.INITIAL koala_bear.poseidon2.w24.FINAL
    koala_bear.poseidon2.w24.INTERNAL koala_bear.poseidon2.w24.DIAG
    koala_bear.poseidon2.w24.mix_blocks koala_bear.poseidon2.w24.mix_columns
    koala_bear.poseidon2.w24.reduce_lanes koala_bear.poseidon2.w24.full_round
    koala_bear.poseidon2.w24.partial_round
    (fun x => koala_bear.poseidon2.w24.permute_lanes_loop0.body x.1 x.2)
    (fun x => koala_bear.poseidon2.w24.permute_lanes_loop1.body x.1 x.2)
    (fun x => koala_bear.poseidon2.w24.permute_lanes_loop2.body x.1 x.2)
    koala_bear.poseidon2.w24.permute_lanes
    (fun s => by
      unfold koala_bear.poseidon2.w24.permute_lanes koala_bear.poseidon2.w24.permute_lanes_loop0
        koala_bear.poseidon2.w24.permute_lanes_loop1 koala_bear.poseidon2.w24.permute_lanes_loop2
      rfl)
    (fun s r x t hr hx ht => by
      have hr' : r < 4#usize := hr
      unfold koala_bear.poseidon2.w24.permute_lanes_loop0.body
      simp only [hr', ↓reduceIte, hx, ht, lift, bind_ok])
    (fun s r hr => by
      have hr' : ¬ r < 4#usize := by change ¬ r.val < 4; omega
      unfold koala_bear.poseidon2.w24.permute_lanes_loop0.body
      simp only [hr', ↓reduceIte])
    (fun s r x t hr hx ht => by
      have hr' : r < 23#usize := hr
      unfold koala_bear.poseidon2.w24.permute_lanes_loop1.body
      simp only [hr', ↓reduceIte, hx, ht, lift, bind_ok])
    (fun s r hr => by
      have hr' : ¬ r < 23#usize := by change r.val = 23 at hr; change ¬ r.val < 23; omega
      unfold koala_bear.poseidon2.w24.permute_lanes_loop1.body
      simp only [hr', ↓reduceIte])
    (fun s r x t hr hx ht => by
      have hr' : r < 4#usize := hr
      unfold koala_bear.poseidon2.w24.permute_lanes_loop2.body
      simp only [hr', ↓reduceIte, hx, ht, lift, bind_ok])
    (fun s r hr => by
      have hr' : ¬ r < 4#usize := by change ¬ r.val < 4; omega
      unfold koala_bear.poseidon2.w24.permute_lanes_loop2.body
      simp only [hr', ↓reduceIte])
    mix_blocks_ok mix_columns_ok reduce_lanes_ok
    (fun s z rc hB h => full_round_repW 6 rfl (by decide)
      koala_bear.poseidon2.w24.full_sbox koala_bear.poseidon2.w24.mix_blocks
      koala_bear.poseidon2.w24.mix_columns koala_bear.poseidon2.w24.full_round
      (fun _ _ => rfl) full_sbox_ok mix_blocks_ok mix_columns_ok rc hB h)
    (fun s z rc hB h => partial_round_repW (by decide) koala_bear.poseidon2.w24.DIAG
      koala_bear.poseidon2.w24.partial_round partial_round_ok rc hB h)
    hB h

/-- **`koala_bear::poseidon2::w24::permute`** never panics or overflows on canonical inputs,
returns canonical outputs, and equals the width-24 Poseidon2 permutation. -/
theorem permute_correct (st : Array koala_bear.KoalaBear 24#usize)
    (hB : ∀ k < 24, conW st k < pKB) :
    ∃ out, koala_bear.poseidon2.w24.permute st = .ok out ∧
      (∀ k < 24, conW out k < pKB) ∧
      ∀ k < 24, (conW out k : FKB) = permutation (fun j => (conW st j : FKB)) k :=
  permute_generic (by decide) permutation koala_bear.poseidon2.w24.permute_lanes
    (fun _ _ hB h => permute_lanes_rep hB h)
    (fun st x => koala_bear.poseidon2.w24.permute_loop0.body st x.1 x.2)
    (fun st s i => by
      unfold koala_bear.poseidon2.w24.permute_loop0.body koala_bear.poseidon2.w24.WIDTH; rfl)
    (fun s x => koala_bear.poseidon2.w24.permute_loop1.body s x.1 x.2)
    (fun s st i => by
      unfold koala_bear.poseidon2.w24.permute_loop1.body koala_bear.poseidon2.w24.WIDTH; rfl)
    koala_bear.poseidon2.w24.permute
    (fun st => by
      unfold koala_bear.poseidon2.w24.permute koala_bear.poseidon2.w24.permute_loop0
        koala_bear.poseidon2.w24.permute_loop1; rfl)
    st hB

theorem permute_rep {st : Array koala_bear.KoalaBear 24#usize} {z : ℕ → FKB} (h : RepSW st z) :
    ∃ out, koala_bear.poseidon2.w24.permute st = .ok out ∧ RepSW out (permutation z) := by
  obtain ⟨out, ho, Bo, Vo⟩ := permute_correct st (fun k hk => (h k hk).1)
  refine ⟨out, ho, fun k hk => ⟨Bo k hk, ?_⟩⟩
  rw [Vo k hk]
  exact permutationW_agree (by decide) initC finC intC diagC (fun j hj => (h j hj).2) k hk

/-- **`koala_bear::poseidon2::w24::compress`** equals `compressSpec` on canonical inputs. -/
theorem compress_correct (domain : koala_bear.KoalaBear)
    (left right : Array koala_bear.KoalaBear 8#usize)
    (hd : domain.val < pKB) (hl : ∀ k < 8, conW left k < pKB) (hr : ∀ k < 8, conW right k < pKB) :
    ∃ d, koala_bear.poseidon2.w24.compress domain left right = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧
        (conW d k : FKB) =
          compressSpec domain.val (fun j => (conW left j : FKB)) (fun j => (conW right j : FKB)) k := by
  let w : ℕ → FKB := fun k =>
    if k < 8 then (conW left k : FKB) else if k < 16 then (conW right (k - 8) : FKB) else 0
  obtain ⟨st1, h1, R1⟩ : ∃ st1,
      koala_bear.poseidon2.w24.compress_loop left right
        (Array.repeat 24#usize koala_bear.KoalaBear.ZERO) 0#usize = .ok st1 ∧ RepSW st1 w := by
    unfold koala_bear.poseidon2.w24.compress_loop
    refine loop_spec (fun x => koala_bear.poseidon2.w24.compress_loop.body left right x.1 x.2)
      (fun n x => x.2.val + n = 8 ∧
        RepSW x.1 fun k => if k < x.2.val then (conW left k : FKB)
          else if 8 ≤ k ∧ k < 8 + x.2.val then (conW right (k - 8) : FKB) else 0)
      (fun st1 => RepSW st1 w) ?_ ?_ 8
      (Array.repeat 24#usize koala_bear.KoalaBear.ZERO, 0#usize)
      ⟨rfl, fun k hk => by
        obtain ⟨B, V⟩ := zero_repSW 24#usize k hk
        refine ⟨B, V.trans ?_⟩
        simp⟩
    · rintro n ⟨u, i⟩ ⟨hn, hR⟩
      dsimp only at hn hR ⊢
      have hi : i.val < 8 := by omega
      have hlt : i < koala_bear.poseidon2.w24.DIGEST := by
        change i.val < koala_bear.poseidon2.w24.DIGEST.val; rw [digest_val]; exact hi
      have ei8 : (core.num.Usize.wrapping_add i koala_bear.poseidon2.w24.DIGEST).val = i.val + 8 := by
        rw [addU (by rw [digest_val]; omega), digest_val]
      obtain ⟨xl, exl, vxl⟩ := idxU32W left i hi
      obtain ⟨xr, exr, vxr⟩ := idxU32W right i hi
      have hupd2 := updU32W (Aeneas.Std.Array.set u i xl)
        (core.num.Usize.wrapping_add i koala_bear.poseidon2.w24.DIGEST) xr
        (by rw [ei8]; change i.val + 8 < 24; omega)
      unfold koala_bear.poseidon2.w24.compress_loop.body
      simp only [hlt, ↓reduceIte, exl, exr, updU32W u i xl (by change i.val < 24; omega),
        hupd2, lift, bind_ok]
      refine ⟨_, rfl, by rw [nextW (W := 24#usize) (by decide) i (by change i.val < 24; omega)]; omega, ?_⟩
      dsimp only
      rw [nextW (W := 24#usize) (by decide) i (by change i.val < 24; omega)]
      have R1' := repSW_set hR i xl (by change i.val < 24; omega) (by rw [vxl]; exact hl i.val hi)
      have R2' := repSW_set R1' (core.num.Usize.wrapping_add i koala_bear.poseidon2.w24.DIGEST) xr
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
      have hnl : ¬ i < koala_bear.poseidon2.w24.DIGEST := by
        change ¬ i.val < koala_bear.poseidon2.w24.DIGEST.val; rw [digest_val]; omega
      unfold koala_bear.poseidon2.w24.compress_loop.body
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
  obtain ⟨d, hd', Rd⟩ := digest8_rep (by decide) koala_bear.poseidon2.w24.digest (fun _ => rfl) R3
  refine ⟨d, ?_, Rd⟩
  unfold koala_bear.poseidon2.w24.compress
  dsimp only
  rw [h1, bind_ok, updU32W st1 23#usize domain (by decide), bind_ok, h3, bind_ok, hd']

/-- **`koala_bear::poseidon2::w24::hash`** equals `hashSpec` for every input slice. -/
theorem hash_correct (domain : koala_bear.KoalaBear) (hd : domain.val < pKB)
    (input : Slice koala_bear.KoalaBear) :
    let xs := input.val.map fun x => (x.val : FKB)
    ∃ d, koala_bear.poseidon2.w24.hash domain input = .ok d ∧
      ∀ k < 8, conW d k < pKB ∧ (conW d k : FKB) = hashSpec domain.val xs k :=
  hash_generic 24#usize 16#usize (by decide) (by decide) (by decide)
    permutation
    koala_bear.poseidon2.w24.permute (fun _ _ => permute_rep)
    koala_bear.poseidon2.w24.digest (fun _ _ => digest8_rep (by decide) koala_bear.poseidon2.w24.digest (fun _ => rfl))
    (fun input x => koala_bear.poseidon2.w24.hash_loop0_loop0.body input x.1 x.2.1 x.2.2)
    (fun input st at_ lane => by
      unfold koala_bear.poseidon2.w24.hash_loop0_loop0.body koala_bear.poseidon2.w24.RATE; rfl)
    (fun input x => koala_bear.poseidon2.w24.hash_loop0.body input x.1 x.2)
    (fun input st at_ => by
      unfold koala_bear.poseidon2.w24.hash_loop0.body koala_bear.poseidon2.w24.hash_loop0_loop0; rfl)
    koala_bear.poseidon2.w24.hash
    (fun domain input => by
      unfold koala_bear.poseidon2.w24.hash koala_bear.poseidon2.w24.hash_loop0
        koala_bear.poseidon2.w24.RATE; rfl)
    domain hd input

end W24

#print axioms W16.permute_correct
#print axioms W16.compress_correct
#print axioms W16.hash_correct
#print axioms W24.permute_correct
#print axioms W24.compress_correct
#print axioms W24.hash_correct

end SolmathFields.Correct.KoalaBearPoseidon
