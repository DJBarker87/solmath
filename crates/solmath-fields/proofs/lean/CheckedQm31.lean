import CheckedBounds
import RefineM31
import Common
import Qm31

open Aeneas Aeneas.Std Aeneas.Std.Result CheckedOps
open SolmathFields SolmathFields.Correct

set_option maxHeartbeats 1000000

private theorem coord (a : qm31.Qm31) (ha : Canon a) (i : Usize) (hi : i.val < 4) :
    ∃ v, Array.index_usize a i = .ok v ∧ Between (UScalar.cast .U64 v) 0 (p-1) := by
  obtain ⟨v, e, hv⟩ := limb_idx a i hi
  refine ⟨v, e, Nat.zero_le _, ?_⟩
  rw [cast64, hv]
  exact Nat.le_sub_one_of_lt (ha i.val hi)

private theorem residueOf {x : U64} {a b : Nat} (_h : Between x a b) : Between (umod x pU) 0 (p-1) := by
  refine ⟨Nat.zero_le _, ?_⟩
  rw [umod_val, p64_val]
  exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))

/-- The bias p² dominates each subtracted limb product. The two largest
sums are bounded by 2(p-1)² + 2p² and 4(p-1)², both below 2^64. -/
theorem Refinement.qm31.Qm31.mul (a b : qm31.Qm31) (ha : Canon a) (hb : Canon b) :
    SolmathFieldsChecked.qm31.Qm31.mul a b = qm31.Qm31.mul a b := by
  obtain ⟨a0, ea0, A0⟩ := coord a ha 0#usize (by decide)
  obtain ⟨a1, ea1, A1⟩ := coord a ha 1#usize (by decide)
  obtain ⟨a2, ea2, A2⟩ := coord a ha 2#usize (by decide)
  obtain ⟨a3, ea3, A3⟩ := coord a ha 3#usize (by decide)
  obtain ⟨b0, eb0, B0⟩ := coord b hb 0#usize (by decide)
  obtain ⟨b1, eb1, B1⟩ := coord b hb 1#usize (by decide)
  obtain ⟨b2, eb2, B2⟩ := coord b hb 2#usize (by decide)
  obtain ⟨b3, eb3, B3⟩ := coord b hb 3#usize (by decide)
  have bias : Between biasU (p*p) (p*p) := ⟨le_rfl, le_rfl⟩
  have prime : Between pU p p := ⟨le_rfl, le_rfl⟩
  have two : Between 2#u64 2 2 := ⟨le_rfl, le_rfl⟩
  obtain ⟨e8, h8⟩ := times A2 B2 (by decide)
  obtain ⟨e10, h10⟩ := plus h8 bias (by decide)
  obtain ⟨e11, h11⟩ := times A3 B3 (by decide)
  obtain ⟨e12, h12⟩ := minus h10 h11 (by decide)
  have re := residueOf h12
  obtain ⟨e14, h14⟩ := times A2 B3 (by decide)
  obtain ⟨e15, h15⟩ := times A3 B2 (by decide)
  obtain ⟨e16, h16⟩ := plus h14 h15 (by decide)
  have im := residueOf h16
  obtain ⟨e17, h17⟩ := times A0 B0 (by decide)
  obtain ⟨e18, h18⟩ := plus h17 bias (by decide)
  obtain ⟨e19, h19⟩ := times A1 B1 (by decide)
  obtain ⟨e20, h20⟩ := minus h18 h19 (by decide)
  obtain ⟨e21, h21⟩ := times two re (by decide)
  obtain ⟨e22, h22⟩ := plus h20 h21 (by decide)
  obtain ⟨e23, h23⟩ := plus h22 prime (by decide)
  have e24 := (minus h23 im (by decide)).1
  obtain ⟨e27, h27⟩ := times A0 B1 (by decide)
  obtain ⟨e28, h28⟩ := times A1 B0 (by decide)
  obtain ⟨e29, h29⟩ := plus h27 h28 (by decide)
  obtain ⟨e30, h30⟩ := plus h29 re (by decide)
  obtain ⟨e31, h31⟩ := times two im (by decide)
  have e32 := (plus h30 h31 (by decide)).1
  obtain ⟨e35, h35⟩ := times A0 B2 (by decide)
  obtain ⟨e36, h36⟩ := times A2 B0 (by decide)
  obtain ⟨e37, h37⟩ := plus h35 h36 (by decide)
  obtain ⟨e38, h38⟩ := times two bias (by decide)
  obtain ⟨e39, h39⟩ := plus h37 h38 (by decide)
  obtain ⟨e40, h40⟩ := times A1 B3 (by decide)
  obtain ⟨e41, h41⟩ := minus h39 h40 (by decide)
  obtain ⟨e42, h42⟩ := times A3 B1 (by decide)
  have e43 := (minus h41 h42 (by decide)).1
  obtain ⟨e46, h46⟩ := times A0 B3 (by decide)
  obtain ⟨e47, h47⟩ := times A1 B2 (by decide)
  obtain ⟨e48, h48⟩ := plus h46 h47 (by decide)
  obtain ⟨e49, h49⟩ := times A2 B1 (by decide)
  obtain ⟨e50, h50⟩ := plus h48 h49 (by decide)
  obtain ⟨e51, h51⟩ := times A3 B0 (by decide)
  have e52 := (plus h50 h51 (by decide)).1
  unfold SolmathFieldsChecked.qm31.Qm31.mul SolmathFields.qm31.Qm31.mul
  simp only [Refinement.m31.lanes.P64, Refinement.qm31.BIAS, p64_ok, bias_ok,
    ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3, lift, bind_ok,
    rem_eq _ pU (by decide), e8, e10, e11, e12, e14, e15, e16,
    e17, e18, e19, e20, e21, e22, e23, e24, e27, e28, e29, e30, e31, e32,
    e35, e36, e37, e38, e39, e40, e41, e42, e43, e46, e47, e48, e49, e50, e51, e52]

#print axioms Refinement.qm31.Qm31.mul
