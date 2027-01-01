import Goldilocks
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.SplittingField.Construction

/-! # `GoldilocksExt2` (`FGL[X]/(X^2 - 7)`) and `GoldilocksExt5` (`FGL[X]/(X^5 - 3)`)

Every public operation on `goldilocks::GoldilocksExt2` and `goldilocks::GoldilocksExt5`
(`new`, `coords`, `from_base`, `add`, `sub`, `neg`, `mul`, `square`, `mul_base`, `try_inv`, `try_inv_vartime`,
`dot_base`, `dot_product`, `batch_inv`, `batch_inv_into`, `batch_inv_vartime`, `eval_poly`, `from_le_bytes`, `to_le_bytes`) is proved
panic-free, overflow-free, canonical, and exact against the field extensions
`EGL2 = FGL[X] / (X^2 - 7)` and `EGL5 = FGL[X] / (X^5 - 3)`, together with irreducibility
of both defining binomials. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace SolmathFields.Correct.GoldilocksExt
open Aeneas Aeneas.Std Aeneas.Std.Result ControlFlow Polynomial
open SolmathFields.Correct SolmathFields.Correct.Goldilocks

/-! ## Shared array, slice, and byte helpers -/

private theorem ix2_0 {α : Type} [Inhabited α] (a : Array α 2#usize) :
    Array.index_usize a 0#usize = .ok (a.val.getD 0 default) := idxD a _ (by decide)
private theorem ix2_1 {α : Type} [Inhabited α] (a : Array α 2#usize) :
    Array.index_usize a 1#usize = .ok (a.val.getD 1 default) := idxD a _ (by decide)

private theorem ix5_0 {α : Type} [Inhabited α] (a : Array α 5#usize) :
    Array.index_usize a 0#usize = .ok (a.val.getD 0 default) := idxD a _ (by decide)
private theorem ix5_1 {α : Type} [Inhabited α] (a : Array α 5#usize) :
    Array.index_usize a 1#usize = .ok (a.val.getD 1 default) := idxD a _ (by decide)
private theorem ix5_2 {α : Type} [Inhabited α] (a : Array α 5#usize) :
    Array.index_usize a 2#usize = .ok (a.val.getD 2 default) := idxD a _ (by decide)
private theorem ix5_3 {α : Type} [Inhabited α] (a : Array α 5#usize) :
    Array.index_usize a 3#usize = .ok (a.val.getD 3 default) := idxD a _ (by decide)
private theorem ix5_4 {α : Type} [Inhabited α] (a : Array α 5#usize) :
    Array.index_usize a 4#usize = .ok (a.val.getD 4 default) := idxD a _ (by decide)

/-- Coordinate `k` of a `GoldilocksExt2` (zero past the end). -/
abbrev c2 (a : goldilocks.GoldilocksExt2) (k : ℕ) : ℕ := (a.val.getD k default).val

/-- Coordinate `k` of a `GoldilocksExt5` (zero past the end). -/
abbrev c5 (a : goldilocks.GoldilocksExt5) (k : ℕ) : ℕ := (a.val.getD k default).val

theorem c2_0 (a b : U64) : c2 (Array.make 2#usize [a, b]) 0 = a.val := rfl
theorem c2_1 (a b : U64) : c2 (Array.make 2#usize [a, b]) 1 = b.val := rfl

theorem c5_0 (a b c d e : U64) : c5 (Array.make 5#usize [a, b, c, d, e]) 0 = a.val := rfl
theorem c5_1 (a b c d e : U64) : c5 (Array.make 5#usize [a, b, c, d, e]) 1 = b.val := rfl
theorem c5_2 (a b c d e : U64) : c5 (Array.make 5#usize [a, b, c, d, e]) 2 = c.val := rfl
theorem c5_3 (a b c d e : U64) : c5 (Array.make 5#usize [a, b, c, d, e]) 3 = d.val := rfl
theorem c5_4 (a b c d e : U64) : c5 (Array.make 5#usize [a, b, c, d, e]) 4 = e.val := rfl

private theorem mk3_0 (a b c : U64) : (Array.make 3#usize [a, b, c]).val.getD 0 default = a := rfl
private theorem mk3_1 (a b c : U64) : (Array.make 3#usize [a, b, c]).val.getD 1 default = b := rfl
private theorem mk3_2 (a b c : U64) : (Array.make 3#usize [a, b, c]).val.getD 2 default = c := rfl

private theorem mk5_0 (a b c d e : U64) : (Array.make 5#usize [a, b, c, d, e]).val.getD 0 default = a := rfl
private theorem mk5_1 (a b c d e : U64) : (Array.make 5#usize [a, b, c, d, e]).val.getD 1 default = b := rfl
private theorem mk5_2 (a b c d e : U64) : (Array.make 5#usize [a, b, c, d, e]).val.getD 2 default = c := rfl
private theorem mk5_3 (a b c d e : U64) : (Array.make 5#usize [a, b, c, d, e]).val.getD 3 default = d := rfl
private theorem mk5_4 (a b c d e : U64) : (Array.make 5#usize [a, b, c, d, e]).val.getD 4 default = e := rfl

private theorem array2_eta {α : Type} [Inhabited α] (a : Array α 2#usize) :
    Array.make 2#usize [a.val.getD 0 default, a.val.getD 1 default] = a := by
  apply Aeneas.Std.Array.ext
  have hl : a.val.length = 2 := a.property
  refine List.ext_getElem (by change 2 = a.val.length; exact hl.symm) fun i hi _ => ?_
  have hi2 : i < 2 := by simpa [Array.make] using hi
  interval_cases i <;> simp [Array.make, a.property]

private theorem array5_eta {α : Type} [Inhabited α] (a : Array α 5#usize) :
    Array.make 5#usize [a.val.getD 0 default, a.val.getD 1 default, a.val.getD 2 default,
      a.val.getD 3 default, a.val.getD 4 default] = a := by
  apply Aeneas.Std.Array.ext
  have hl : a.val.length = 5 := a.property
  refine List.ext_getElem (by change 5 = a.val.length; exact hl.symm) fun i hi _ => ?_
  have hi5 : i < 5 := by simpa [Array.make] using hi
  interval_cases i <;> simp [Array.make, a.property]

private theorem array8_eta {α : Type} [Inhabited α] (a : Array α 8#usize) :
    Array.make 8#usize [a.val.getD 0 default, a.val.getD 1 default, a.val.getD 2 default,
      a.val.getD 3 default, a.val.getD 4 default, a.val.getD 5 default, a.val.getD 6 default,
      a.val.getD 7 default] = a := by
  apply Aeneas.Std.Array.ext
  have hl : a.val.length = 8 := a.property
  refine List.ext_getElem (by change 8 = a.val.length; exact hl.symm) fun i hi _ => ?_
  have hi8 : i < 8 := by simpa [Array.make] using hi
  interval_cases i <;> simp [Array.make, a.property]

private theorem array_update_ok {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) :
    ∃ a' : Array α n, Array.update a i v = .ok a' ∧ a'.val = a.val.set i.val v :=
  update_ok a i v hi

private theorem pGL_gt0 : (0#u64).val < pGL := by change 0 < pGL; omgGL
private theorem pGL_gt1 : (1#u64).val < pGL := by change 1 < pGL; omgGL

private theorem slice_list_lenGL {α : Type} (l : List α) (s e : ℕ) (_hse : s ≤ e) (he : e ≤ l.length) :
    (l.slice s e).length = e - s := by
  simp only [List.slice, List.length_drop, List.length_take]; omega

private theorem array_index_mut_copy_rangeGL {n m : Usize}
    (out : Array U8 n) (src : Array U8 m) (s e : Usize)
    (hse : s.val ≤ e.val) (he : e.val ≤ n.val) (hlen : e.val - s.val = m.val) :
    ∃ (sl : Slice U8) (back : Slice U8 → Array U8 n),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        out { start := s, «end» := e } = .ok (sl, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 sl (Array.to_slice src) =
        .ok (Array.to_slice src) ∧
      (back (Array.to_slice src)).val = List.setSlice! out.val s.val src.val := by
  have h1 : s ≤ e := hse
  have h2 : e ≤ n := he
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
        slice_list_lenGL out.val s.val e.val hse (by rw [out.property]; exact he), hlen]
    simp [core.slice.Slice.copy_from_slice, hsl]
  · simp [Array.from_slice, Array.to_slice]

private theorem setSlice_bytes16GL (b0 b1 : Array U8 8#usize) :
    List.setSlice! (List.setSlice! (Array.repeat 16#usize 0#u8).val 0 b0.val) 8 b1.val =
      b0.val ++ b1.val := by
  have h0 : b0.val.length = 8 := b0.property
  have h1 : b1.val.length = 8 := b1.property
  generalize b0.val = l0 at h0 ⊢
  generalize b1.val = l1 at h1 ⊢
  match l0, l1 with
  | [x0, x1, x2, x3, x4, x5, x6, x7], [y0, y1, y2, y3, y4, y5, y6, y7] =>
    simp [Array.repeat, List.setSlice!]

private theorem setSlice_bytes40GL (b0 b1 b2 b3 b4 : Array U8 8#usize) :
    List.setSlice! (List.setSlice! (List.setSlice! (List.setSlice!
      (List.setSlice! (Array.repeat 40#usize 0#u8).val 0 b0.val) 8 b1.val) 16 b2.val) 24 b3.val) 32 b4.val =
      b0.val ++ b1.val ++ b2.val ++ b3.val ++ b4.val := by
  have h0 : b0.val.length = 8 := b0.property
  have h1 : b1.val.length = 8 := b1.property
  have h2 : b2.val.length = 8 := b2.property
  have h3 : b3.val.length = 8 := b3.property
  have h4 : b4.val.length = 8 := b4.property
  generalize b0.val = l0 at h0 ⊢
  generalize b1.val = l1 at h1 ⊢
  generalize b2.val = l2 at h2 ⊢
  generalize b3.val = l3 at h3 ⊢
  generalize b4.val = l4 at h4 ⊢
  match l0, l1, l2, l3, l4 with
  | [a0, a1, a2, a3, a4, a5, a6, a7],
    [c0, c1, c2, c3, c4, c5, c6, c7],
    [d0, d1, d2, d3, d4, d5, d6, d7],
    [e0, e1, e2, e3, e4, e5, e6, e7],
    [f0, f1, f2, f3, f4, f5, f6, f7] =>
    simp [Array.repeat, List.setSlice!]

/-- A borrow-counting step written as `if c then ok x else ok y` is `ok` of the selected value. -/
private theorem ite_ok_eq {γ : Type} (c : Prop) [Decidable c] (x y : γ) :
    (if c then (ok x : Result γ) else ok y) = ok (if c then x else y) := by
  split <;> rfl

/-- The empty borrow-counting column. -/
private theorem borrowCol_zero : BorrowCol 0#u64 0#u64 0 := by
  unfold BorrowCol; decide

/-- The product of two 32-bit projections does not wrap. -/
private theorem wmul32_val {α β : Type} (f : α → ℕ) (g : β → ℕ) (fU : α → U64) (gU : β → U64)
    (vf : ∀ x, (fU x).val = f x) (vg : ∀ y, (gU y).val = g y)
    (hf : ∀ x, f x < 2 ^ 32) (hg : ∀ y, g y < 2 ^ 32) (x : α) (y : β) :
    (core.num.U64.wrapping_mul (fU x) (gU y)).val = f x * g y := by
  rw [wmul, vf, vg]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mul_lt_mul'' (hf x) (hg y)) (by norm_num))

/-- One borrow-counting step of an inner-product pass adds `f x * g y` to the column. -/
private theorem step1_borrow_update {α β : Type}
    (f : α → ℕ) (g : β → ℕ) (fU : α → U64) (gU : β → U64)
    (vf : ∀ x, (fU x).val = f x) (vg : ∀ y, (gU y).val = g y)
    (hf : ∀ x, f x < 2 ^ 32) (hg : ∀ y, g y < 2 ^ 32)
    (n k : U64) (x : α) (y : β) (S : ℕ) (hk : k.val + 2 < 2 ^ 64) (h : BorrowCol n k S) :
    let p := core.num.U64.wrapping_mul (fU x) (gU y)
    BorrowCol (core.num.U64.wrapping_sub n p)
        (if n < p then core.num.U64.wrapping_add k 2#u64 else k) (S + f x * g y) ∧
      (if n < p then core.num.U64.wrapping_add k 2#u64 else k).val ≤ k.val + 2 := by
  intro p
  have hp : p.val = f x * g y := wmul32_val f g fU gU vf vg hf hg x y
  have s := borrow_step n k p S hk h
  rw [hp] at s
  exact s

/-- Four borrow-counting steps of an unrolled inner-product pass. -/
private theorem step4_borrow_update {α β : Type} [Inhabited α] [Inhabited β]
    (f : α → ℕ) (g : β → ℕ) (fU : α → U64) (gU : β → U64)
    (vf : ∀ x, (fU x).val = f x) (vg : ∀ y, (gU y).val = g y)
    (hf : ∀ x, f x < 2 ^ 32) (hg : ∀ y, g y < 2 ^ 32)
    (n k : U64) (pa : Slice α) (pb : Slice β) (S : ℕ)
    (hk : k.val + 8 < 2 ^ 64) (h : BorrowCol n k S) :
    let p0 := core.num.U64.wrapping_mul (fU (pa.val.getD 0 default)) (gU (pb.val.getD 0 default))
    let k1 := if n < p0 then core.num.U64.wrapping_add k 2#u64 else k
    let n1 := core.num.U64.wrapping_sub n p0
    let p1 := core.num.U64.wrapping_mul (fU (pa.val.getD 1 default)) (gU (pb.val.getD 1 default))
    let k2 := if n1 < p1 then core.num.U64.wrapping_add k1 2#u64 else k1
    let n2 := core.num.U64.wrapping_sub n1 p1
    let p2 := core.num.U64.wrapping_mul (fU (pa.val.getD 2 default)) (gU (pb.val.getD 2 default))
    let k3 := if n2 < p2 then core.num.U64.wrapping_add k2 2#u64 else k2
    let n3 := core.num.U64.wrapping_sub n2 p2
    let p3 := core.num.U64.wrapping_mul (fU (pa.val.getD 3 default)) (gU (pb.val.getD 3 default))
    let k4 := if n3 < p3 then core.num.U64.wrapping_add k3 2#u64 else k3
    let n4 := core.num.U64.wrapping_sub n3 p3
    BorrowCol n4 k4 (S + f (pa.val.getD 0 default) * g (pb.val.getD 0 default) +
                         f (pa.val.getD 1 default) * g (pb.val.getD 1 default) +
                         f (pa.val.getD 2 default) * g (pb.val.getD 2 default) +
                         f (pa.val.getD 3 default) * g (pb.val.getD 3 default)) ∧
      k4.val ≤ k.val + 8 := by
  intro p0 k1 n1 p1 k2 n2 p2 k3 n3 p3 k4 n4
  obtain ⟨c1, b1⟩ : BorrowCol n1 k1 _ ∧ k1.val ≤ k.val + 2 :=
    step1_borrow_update f g fU gU vf vg hf hg n k _ _ S (by omega) h
  obtain ⟨c2, b2⟩ : BorrowCol n2 k2 _ ∧ k2.val ≤ k1.val + 2 :=
    step1_borrow_update f g fU gU vf vg hf hg n1 k1 _ _ _ (by omega) c1
  obtain ⟨c3, b3⟩ : BorrowCol n3 k3 _ ∧ k3.val ≤ k2.val + 2 :=
    step1_borrow_update f g fU gU vf vg hf hg n2 k2 _ _ _ (by omega) c2
  obtain ⟨c4, b4⟩ : BorrowCol n4 k4 _ ∧ k4.val ≤ k3.val + 2 :=
    step1_borrow_update f g fU gU vf vg hf hg n3 k3 _ _ _ (by omega) c3
  exact ⟨c4, by omega⟩

/-- Generic 4-pass inner product with borrow-counting columns: four `borrow_pass_spec` passes
(low by low, low by high, high by low into the same column, high by high) and `finish_borrow`. -/
private theorem dot4borrow_generic
    {α β : Type} [Inhabited α] [Inhabited β]
    (getA : α → U64) (getB : β → U64)
    (b0 b2 b4 b6 : U64 → U64 → Slice α → Slice β → Result (ControlFlow (U64 × U64 × Slice α × Slice β) (U64 × U64 × Slice α × Slice β)))
    (b1 b3 b5 b7 : U64 → U64 → Slice α → Slice β → Result (ControlFlow (U64 × U64 × Slice α × Slice β) (U64 × U64)))
    (hp0 : ∀ (a : Slice α) (b : Slice β) (n0 k0 : U64) (S0 : ℕ), a.val.length = b.val.length →
      k0.val + 2 * a.val.length < 2 ^ 64 → BorrowCol n0 k0 S0 →
      ∃ (nm km : U64) (pa : Slice α) (pb : Slice β) (n1 k1 : U64),
        loop (fun (n, k, pa, pb) => b0 n k pa pb) (n0, k0, a, b) = .ok (nm, km, pa, pb) ∧
        loop (fun (n, k, pa, pb) => b1 n k pa pb) (nm, km, pa, pb) = .ok (n1, k1) ∧
        BorrowCol n1 k1 (S0 + ∑ i ∈ Finset.range a.val.length,
          (getA (a.val.getD i default)).val % 2 ^ 32 * ((getB (b.val.getD i default)).val % 2 ^ 32)) ∧
        k1.val ≤ k0.val + 2 * a.val.length)
    (hp1 : ∀ (a : Slice α) (b : Slice β) (n0 k0 : U64) (S0 : ℕ), a.val.length = b.val.length →
      k0.val + 2 * a.val.length < 2 ^ 64 → BorrowCol n0 k0 S0 →
      ∃ (nm km : U64) (pa : Slice α) (pb : Slice β) (n1 k1 : U64),
        loop (fun (n, k, pa, pb) => b2 n k pa pb) (n0, k0, a, b) = .ok (nm, km, pa, pb) ∧
        loop (fun (n, k, pa, pb) => b3 n k pa pb) (nm, km, pa, pb) = .ok (n1, k1) ∧
        BorrowCol n1 k1 (S0 + ∑ i ∈ Finset.range a.val.length,
          (getA (a.val.getD i default)).val % 2 ^ 32 * ((getB (b.val.getD i default)).val / 2 ^ 32)) ∧
        k1.val ≤ k0.val + 2 * a.val.length)
    (hp2 : ∀ (a : Slice α) (b : Slice β) (n0 k0 : U64) (S0 : ℕ), a.val.length = b.val.length →
      k0.val + 2 * a.val.length < 2 ^ 64 → BorrowCol n0 k0 S0 →
      ∃ (nm km : U64) (pa : Slice α) (pb : Slice β) (n1 k1 : U64),
        loop (fun (n, k, pa, pb) => b4 n k pa pb) (n0, k0, a, b) = .ok (nm, km, pa, pb) ∧
        loop (fun (n, k, pa, pb) => b5 n k pa pb) (nm, km, pa, pb) = .ok (n1, k1) ∧
        BorrowCol n1 k1 (S0 + ∑ i ∈ Finset.range a.val.length,
          (getA (a.val.getD i default)).val / 2 ^ 32 * ((getB (b.val.getD i default)).val % 2 ^ 32)) ∧
        k1.val ≤ k0.val + 2 * a.val.length)
    (hp3 : ∀ (a : Slice α) (b : Slice β) (n0 k0 : U64) (S0 : ℕ), a.val.length = b.val.length →
      k0.val + 2 * a.val.length < 2 ^ 64 → BorrowCol n0 k0 S0 →
      ∃ (nm km : U64) (pa : Slice α) (pb : Slice β) (n1 k1 : U64),
        loop (fun (n, k, pa, pb) => b6 n k pa pb) (n0, k0, a, b) = .ok (nm, km, pa, pb) ∧
        loop (fun (n, k, pa, pb) => b7 n k pa pb) (nm, km, pa, pb) = .ok (n1, k1) ∧
        BorrowCol n1 k1 (S0 + ∑ i ∈ Finset.range a.val.length,
          (getA (a.val.getD i default)).val / 2 ^ 32 * ((getB (b.val.getD i default)).val / 2 ^ 32)) ∧
        k1.val ≤ k0.val + 2 * a.val.length)
    (a : Slice α) (b : Slice β) (hlen : a.val.length = b.val.length) (hmax : a.val.length ≤ 1048576) :
    ∃ r : U64,
      (do
        let (n0, k0, pa, pb) ← loop (fun (n, k, pa, pb) => b0 n k pa pb) (0#u64, 0#u64, a, b)
        let (n01, k01) ← loop (fun (n, k, pa, pb) => b1 n k pa pb) (n0, k0, pa, pb)
        let (n1, k1, pa1, pb1) ← loop (fun (n, k, pa, pb) => b2 n k pa pb) (0#u64, 0#u64, a, b)
        let (n11, k11) ← loop (fun (n, k, pa, pb) => b3 n k pa pb) (n1, k1, pa1, pb1)
        let (n12, k12, pa2, pb2) ← loop (fun (n, k, pa, pb) => b4 n k pa pb) (n11, k11, a, b)
        let (n13, k13) ← loop (fun (n, k, pa, pb) => b5 n k pa pb) (n12, k12, pa2, pb2)
        let (n2, k2, pa3, pb3) ← loop (fun (n, k, pa, pb) => b6 n k pa pb) (0#u64, 0#u64, a, b)
        let (n21, k21) ← loop (fun (n, k, pa, pb) => b7 n k pa pb) (n2, k2, pa3, pb3)
        goldilocks.finish_borrow n01 k01 n13 k13 n21 k21) = .ok r ∧
      r.val < pGL ∧
      (r.val : FGL) = ∑ i ∈ Finset.range a.val.length,
        ((getA (a.val.getD i default)).val : FGL) * ((getB (b.val.getD i default)).val : FGL) := by
  have hz0 : (0#u64).val = 0 := rfl
  obtain ⟨_, _, _, _, n01, k01, h0a, h0b, c0, bk0⟩ :=
    hp0 a b 0#u64 0#u64 0 hlen (by rw [hz0]; omega) borrowCol_zero
  obtain ⟨_, _, _, _, n11, k11, h1a, h1b, c1, bk1⟩ :=
    hp1 a b 0#u64 0#u64 0 hlen (by rw [hz0]; omega) borrowCol_zero
  rw [hz0] at bk0 bk1
  obtain ⟨_, _, _, _, n13, k13, h2a, h2b, c2, bk2⟩ := hp2 a b n11 k11 _ hlen (by omega) c1
  obtain ⟨_, _, _, _, n21, k21, h3a, h3b, c3, bk3⟩ :=
    hp3 a b 0#u64 0#u64 0 hlen (by rw [hz0]; omega) borrowCol_zero
  rw [hz0] at bk3
  obtain ⟨r, hr, hrc, hrv⟩ := finish_borrow_correct n01 k01 n13 k13 n21 k21 _ _ _ c0 c2 c3
    (by omega) (by omega) (by omega)
  refine ⟨r, ?_, hrc, ?_⟩
  · simp only at h0a h0b h1a h1b h2a h2b h3a h3b ⊢
    simp only [h0a, Std.bind_tc_ok, h0b, h1a, h1b, h2a, h2b, h3a, h3b]
    exact hr
  · rw [hrv]
    simp only [Nat.zero_add, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, add_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha := congrArg (Nat.cast : ℕ → FGL) (Nat.mod_add_div (getA (a.val.getD i default)).val (2 ^ 32))
    have hb := congrArg (Nat.cast : ℕ → FGL) (Nat.mod_add_div (getB (b.val.getD i default)).val (2 ^ 32))
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ha hb
    rw [← ha, ← hb]
    ring

/-! ## Part 1: Quadratic extension `EGL2 = FGL[X] / (X^2 - 7)` -/

/-- The defining quadratic binomial `X^2 - 7` over `FGL = ZMod (2^64 - 2^32 + 1)`. -/
noncomputable def glExt2Poly : FGL[X] := X ^ 2 - C 7

theorem glExt2Poly_monic : glExt2Poly.Monic := by
  unfold glExt2Poly; exact monic_X_pow_sub_C 7 (by decide)

theorem glExt2Poly_natDegree : glExt2Poly.natDegree = 2 := by
  unfold glExt2Poly; exact Polynomial.natDegree_X_pow_sub_C 7

/-- `X^2 - 7` is irreducible over `FGL`, because `7` is a quadratic non-residue modulo `pGL`. -/
theorem glExt2_irreducible : Irreducible glExt2Poly := by
  refine ⟨fun hu => ?_, fun p q hfac => ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [glExt2Poly_natDegree] at hdeg; omega
  · by_contra hnu
    push_neg at hnu
    obtain ⟨hnp, hnq⟩ := hnu
    have hp0 : p ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfac; exact glExt2Poly_monic.ne_zero hfac
    have hq0 : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfac; exact glExt2Poly_monic.ne_zero hfac
    have hdp : 0 < p.natDegree := Nat.pos_of_ne_zero fun hz => hnp (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hp0, hz]; rfl))
    have hdq : 0 < q.natDegree := Nat.pos_of_ne_zero fun hz => hnq (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hq0, hz]; rfl))
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hfac, glExt2Poly_natDegree]
    have hdp1 : p.natDegree = 1 := by omega
    let r : FGL := -(p.coeff 0) * (p.coeff 1)⁻¹
    have hlead : p.coeff 1 ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hp0
      rwa [Polynomial.leadingCoeff, hdp1] at this
    have hp_eval : p.eval r = 0 := by
      rw [Polynomial.eval_eq_sum_range' (show p.natDegree < 2 by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one, r]
      field_simp [hlead]; ring
    have hroot : glExt2Poly.eval r = 0 := by rw [hfac, Polynomial.eval_mul, hp_eval, zero_mul]
    simp only [glExt2Poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hroot
    exact seven_not_square r (sub_eq_zero.mp hroot)

instance : Fact (Irreducible glExt2Poly) := ⟨glExt2_irreducible⟩

abbrev EGL2 := AdjoinRoot glExt2Poly

noncomputable instance : Field EGL2 := inferInstance

/-- The generator `X` in `EGL2`. -/
noncomputable def xGL2 : EGL2 := AdjoinRoot.root glExt2Poly

theorem xGL2_sq : xGL2 ^ 2 = 7 := by
  have h : Polynomial.aeval xGL2 glExt2Poly = 0 := by
    unfold xGL2; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [glExt2Poly, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat] at h
  linear_combination h

/-- Element of `EGL2` with coordinates `(c0, c1)` on `(1, X)`. -/
noncomputable def embed2 (c0 c1 : FGL) : EGL2 :=
  algebraMap FGL EGL2 c0 + algebraMap FGL EGL2 c1 * xGL2

/-- Value of a `GoldilocksExt2` in `EGL2`. -/
noncomputable def absE2 (a : goldilocks.GoldilocksExt2) : EGL2 :=
  embed2 (c2 a 0 : FGL) (c2 a 1 : FGL)

/-- Both coordinates of a `GoldilocksExt2` are canonical (`< pGL`). -/
def CanonE2 (a : goldilocks.GoldilocksExt2) : Prop := ∀ k < 2, c2 a k < pGL

theorem embed2_add (a0 a1 b0 b1 : FGL) :
    embed2 (a0 + b0) (a1 + b1) = embed2 a0 a1 + embed2 b0 b1 := by
  simp only [embed2, map_add]; ring

theorem embed2_sub (a0 a1 b0 b1 : FGL) :
    embed2 (a0 - b0) (a1 - b1) = embed2 a0 a1 - embed2 b0 b1 := by
  simp only [embed2, map_sub]; ring

theorem embed2_neg (a0 a1 : FGL) :
    embed2 (-a0) (-a1) = -embed2 a0 a1 := by
  simp only [embed2, map_neg]; ring

theorem embed2_smul (a0 a1 s : FGL) :
    embed2 (a0 * s) (a1 * s) = embed2 a0 a1 * algebraMap FGL EGL2 s := by
  simp only [embed2, map_mul]; ring

theorem embed2_mul (a0 a1 b0 b1 : FGL) :
    embed2 (a0 * b0 + 7 * (a1 * b1)) (a0 * b1 + a1 * b0) = embed2 a0 a1 * embed2 b0 b1 := by
  simp only [embed2, map_add, map_mul, map_ofNat]
  linear_combination (algebraMap FGL EGL2 a1 * algebraMap FGL EGL2 b1) * (-xGL2_sq)

theorem embed2_eq_zero_iff (a0 a1 : FGL) : embed2 a0 a1 = 0 ↔ a0 = 0 ∧ a1 = 0 := by
  constructor
  · intro h
    by_cases h1 : a1 = 0
    · subst h1
      simp only [embed2, map_zero, zero_mul, add_zero] at h
      exact ⟨(map_eq_zero (algebraMap FGL EGL2)).mp h, rfl⟩
    · exfalso
      have hx : xGL2 = algebraMap FGL EGL2 (-a0 * a1⁻¹) := by
        have h1' : algebraMap FGL EGL2 a1 ≠ 0 := by rwa [ne_eq, map_eq_zero]
        apply mul_left_cancel₀ h1'
        rw [← map_mul, show a1 * (-a0 * a1⁻¹) = -a0 by field_simp [h1], map_neg]
        unfold embed2 at h
        linear_combination h
      have hsq : (-a0 * a1⁻¹) ^ 2 = 7 := by
        apply (algebraMap FGL EGL2).injective
        rw [map_pow, ← hx, xGL2_sq, map_ofNat]
      exact seven_not_square (-a0 * a1⁻¹) hsq
  · rintro ⟨rfl, rfl⟩; simp [embed2]

theorem norm2_eq_zero_iff (a0 a1 : FGL) : a0 ^ 2 - 7 * a1 ^ 2 = 0 ↔ a0 = 0 ∧ a1 = 0 := by
  constructor
  · intro h
    by_cases h1 : a1 = 0
    · subst h1; simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h
      exact ⟨sq_eq_zero_iff.mp h, rfl⟩
    · exfalso
      have hsq : (a0 * a1⁻¹) ^ 2 = 7 := by
        have : a0 ^ 2 = 7 * a1 ^ 2 := sub_eq_zero.mp h
        field_simp [h1]; linear_combination this
      exact seven_not_square (a0 * a1⁻¹) hsq
  · rintro ⟨rfl, rfl⟩; ring

private theorem make2_spec (x0 x1 : U64) (cx0 : x0.val < pGL) (cx1 : x1.val < pGL) :
    CanonE2 (Array.make 2#usize [x0, x1]) := by
  intro k hk; interval_cases k
  · exact cx0
  · exact cx1

/-! ### `GoldilocksExt2` constructors and field operations -/

theorem ext2_zero_correct :
    CanonE2 goldilocks.GoldilocksExt2.ZERO ∧ absE2 goldilocks.GoldilocksExt2.ZERO = 0 := by
  have hz : goldilocks.GoldilocksExt2.ZERO = Array.make 2#usize [0#u64, 0#u64] := by
    unfold goldilocks.GoldilocksExt2.ZERO; rfl
  rw [hz]
  exact ⟨make2_spec _ _ pGL_gt0 pGL_gt0, by unfold absE2 embed2; simp [c2_0, c2_1]⟩

theorem ext2_one_correct :
    CanonE2 goldilocks.GoldilocksExt2.ONE ∧ absE2 goldilocks.GoldilocksExt2.ONE = 1 := by
  have ho : goldilocks.GoldilocksExt2.ONE = Array.make 2#usize [1#u64, 0#u64] := by
    unfold goldilocks.GoldilocksExt2.ONE; rfl
  rw [ho]
  exact ⟨make2_spec _ _ pGL_gt1 pGL_gt0, by unfold absE2 embed2; simp [c2_0, c2_1]⟩

/-- **`GoldilocksExt2::new`** constructs `a + b*X` in `EGL2`. -/
theorem ext2_new_correct (a b : goldilocks.Goldilocks) :
    ∃ r, goldilocks.GoldilocksExt2.new a b = .ok r ∧
      c2 r 0 = a.val ∧ c2 r 1 = b.val ∧
      ((a.val < pGL ∧ b.val < pGL) → CanonE2 r) ∧
      absE2 r = embed2 (a.val : FGL) (b.val : FGL) :=
  ⟨Array.make 2#usize [a, b], rfl, rfl, rfl, fun ⟨ha, hb⟩ => make2_spec a b ha hb,
    by unfold absE2; rw [c2_0, c2_1]⟩

/-- **`GoldilocksExt2::coords`** returns the two base coordinates unchanged. -/
theorem ext2_coords_correct (a : goldilocks.GoldilocksExt2) :
    ∃ c, goldilocks.GoldilocksExt2.coords a = .ok c ∧ (∀ k < 2, c2 c k = c2 a k) ∧ c = a := by
  unfold goldilocks.GoldilocksExt2.coords
  simp only [ix2_0, ix2_1, bind_ok]
  have heq := array2_eta a
  exact ⟨_, rfl, fun _ _ => by rw [heq], heq⟩

/-- **`GoldilocksExt2::from_base`** embeds `v : Goldilocks` as `v + 0*X`. -/
theorem ext2_from_base_correct (v : goldilocks.Goldilocks) :
    ∃ r, goldilocks.GoldilocksExt2.from_base v = .ok r ∧
      (v.val < pGL → CanonE2 r) ∧
      absE2 r = algebraMap FGL EGL2 (v.val : FGL) := by
  refine ⟨Array.make 2#usize [v, 0#u64], rfl, fun hv => make2_spec v 0#u64 hv pGL_gt0, ?_⟩
  unfold absE2 embed2; simp [c2_0, c2_1]

/-- **`GoldilocksExt2::add`** adds canonical elements coordinatewise in `EGL2`. -/
theorem ext2_add_correct (a b : goldilocks.GoldilocksExt2) (ha : CanonE2 a) (hb : CanonE2 b) :
    ∃ r, goldilocks.GoldilocksExt2.add a b = .ok r ∧ CanonE2 r ∧
      (∀ k < 2, (c2 r k : FGL) = (c2 a k : FGL) + (c2 b k : FGL)) ∧
      absE2 r = absE2 a + absE2 b := by
  obtain ⟨r0, h0, c0, v0⟩ := add_raw_correct _ _ (ha 0 (by decide)) (hb 0 (by decide))
  obtain ⟨r1, h1, c1, v1⟩ := add_raw_correct _ _ (ha 1 (by decide)) (hb 1 (by decide))
  refine ⟨Array.make 2#usize [r0, r1], ?_, make2_spec r0 r1 c0 c1, ?_, ?_⟩
  · unfold goldilocks.GoldilocksExt2.add; simp only [ix2_0, ix2_1, h0, h1, bind_ok]
  · intro k hk; interval_cases k
    · exact v0
    · exact v1
  · unfold absE2; rw [c2_0, c2_1, v0, v1, embed2_add]

/-- **`GoldilocksExt2::sub`** subtracts canonical elements coordinatewise in `EGL2`. -/
theorem ext2_sub_correct (a b : goldilocks.GoldilocksExt2) (ha : CanonE2 a) (hb : CanonE2 b) :
    ∃ r, goldilocks.GoldilocksExt2.sub a b = .ok r ∧ CanonE2 r ∧
      (∀ k < 2, (c2 r k : FGL) = (c2 a k : FGL) - (c2 b k : FGL)) ∧
      absE2 r = absE2 a - absE2 b := by
  obtain ⟨r0, h0, c0, v0⟩ := sub_raw_correct _ _ (ha 0 (by decide)) (hb 0 (by decide))
  obtain ⟨r1, h1, c1, v1⟩ := sub_raw_correct _ _ (ha 1 (by decide)) (hb 1 (by decide))
  refine ⟨Array.make 2#usize [r0, r1], ?_, make2_spec r0 r1 c0 c1, ?_, ?_⟩
  · unfold goldilocks.GoldilocksExt2.sub; simp only [ix2_0, ix2_1, h0, h1, bind_ok]
  · intro k hk; interval_cases k
    · exact v0
    · exact v1
  · unfold absE2; rw [c2_0, c2_1, v0, v1, embed2_sub]

/-- **`GoldilocksExt2::neg`** negates a canonical element in `EGL2`. -/
theorem ext2_neg_correct (a : goldilocks.GoldilocksExt2) (ha : CanonE2 a) :
    ∃ r, goldilocks.GoldilocksExt2.neg a = .ok r ∧ CanonE2 r ∧
      (∀ k < 2, (c2 r k : FGL) = -(c2 a k : FGL)) ∧
      absE2 r = -absE2 a := by
  obtain ⟨r0, h0, c0, v0⟩ := neg_raw_correct _ (ha 0 (by decide))
  obtain ⟨r1, h1, c1, v1⟩ := neg_raw_correct _ (ha 1 (by decide))
  refine ⟨Array.make 2#usize [r0, r1], ?_, make2_spec r0 r1 c0 c1, ?_, ?_⟩
  · unfold goldilocks.GoldilocksExt2.neg; simp only [ix2_0, ix2_1, h0, h1, bind_ok]
  · intro k hk; interval_cases k
    · exact v0
    · exact v1
  · unfold absE2; rw [c2_0, c2_1, v0, v1, embed2_neg]

/-- **`GoldilocksExt2::mul`** multiplies canonical elements in `EGL2` via Karatsuba. -/
theorem ext2_mul_correct (a b : goldilocks.GoldilocksExt2) (ha : CanonE2 a) (hb : CanonE2 b) :
    ∃ r, goldilocks.GoldilocksExt2.mul a b = .ok r ∧ CanonE2 r ∧
      absE2 r = absE2 a * absE2 b := by
  obtain ⟨v0, hv0, cv0, ev0⟩ := mul_raw_correct (a.val.getD 0 default) (b.val.getD 0 default)
  obtain ⟨v1, hv1, cv1, ev1⟩ := mul_raw_correct (a.val.getD 1 default) (b.val.getD 1 default)
  obtain ⟨sa, hsa, csa, esa⟩ := add_raw_correct _ _ (ha 0 (by decide)) (ha 1 (by decide))
  obtain ⟨sb, hsb, csb, esb⟩ := add_raw_correct _ _ (hb 0 (by decide)) (hb 1 (by decide))
  obtain ⟨v2, hv2, cv2, ev2⟩ := mul_raw_correct sa sb
  obtain ⟨m7, hm7, cm7, em7⟩ := mul7_raw_correct v1
  obtain ⟨r0, hr0, cr0, er0⟩ := add_raw_correct v0 m7 cv0 cm7
  obtain ⟨t1, ht1, ct1, et1⟩ := sub_raw_correct v2 v0 cv2 cv0
  obtain ⟨r1, hr1, cr1, er1⟩ := sub_raw_correct t1 v1 ct1 cv1
  refine ⟨Array.make 2#usize [r0, r1], ?_, make2_spec r0 r1 cr0 cr1, ?_⟩
  · unfold goldilocks.GoldilocksExt2.mul
    simp only [ix2_0, ix2_1, hv0, hv1, hsa, hsb, hv2, hm7, hr0, ht1, hr1, bind_ok]
  · unfold absE2
    rw [c2_0, c2_1, er0, em7, er1, et1, ev2, esa, esb, ev0, ev1]
    have h0' : (c2 a 0 : FGL) * (c2 b 0 : FGL) + 7 * ((c2 a 1 : FGL) * (c2 b 1 : FGL)) =
        (c2 a 0 : FGL) * (c2 b 0 : FGL) + 7 * ((c2 a 1 : FGL) * (c2 b 1 : FGL)) := rfl
    have h1' : ((c2 a 0 : FGL) + (c2 a 1 : FGL)) * ((c2 b 0 : FGL) + (c2 b 1 : FGL)) -
        (c2 a 0 : FGL) * (c2 b 0 : FGL) - (c2 a 1 : FGL) * (c2 b 1 : FGL) =
        (c2 a 0 : FGL) * (c2 b 1 : FGL) + (c2 a 1 : FGL) * (c2 b 0 : FGL) := by ring
    change embed2 _ _ = _
    rw [h1', embed2_mul]

/-- **`GoldilocksExt2::square`** squares an element in `EGL2`. -/
theorem ext2_square_correct (a : goldilocks.GoldilocksExt2) :
    ∃ r, goldilocks.GoldilocksExt2.square a = .ok r ∧ CanonE2 r ∧
      absE2 r = absE2 a ^ 2 := by
  obtain ⟨s0, hs0, cs0, es0⟩ := square_raw_correct (a.val.getD 0 default)
  obtain ⟨s1, hs1, cs1, es1⟩ := square_raw_correct (a.val.getD 1 default)
  obtain ⟨p, hp, cp, ep⟩ := mul_raw_correct (a.val.getD 0 default) (a.val.getD 1 default)
  obtain ⟨m7, hm7, cm7, em7⟩ := mul7_raw_correct s1
  obtain ⟨r0, hr0, cr0, er0⟩ := add_raw_correct s0 m7 cs0 cm7
  obtain ⟨r1, hr1, cr1, er1⟩ := add_raw_correct p p cp cp
  refine ⟨Array.make 2#usize [r0, r1], ?_, make2_spec r0 r1 cr0 cr1, ?_⟩
  · unfold goldilocks.GoldilocksExt2.square
    simp only [ix2_0, ix2_1, hs0, hs1, hp, hm7, hr0, hr1, bind_ok]
  · unfold absE2
    rw [c2_0, c2_1, er0, em7, er1, es0, es1, ep, sq, ← embed2_mul]
    congr 1; ring

/-- **`GoldilocksExt2::mul_base`** scales a `GoldilocksExt2` by a base-field element. -/
theorem ext2_mul_base_correct (a : goldilocks.GoldilocksExt2) (s : goldilocks.Goldilocks) :
    ∃ r, goldilocks.GoldilocksExt2.mul_base a s = .ok r ∧ CanonE2 r ∧
      absE2 r = absE2 a * algebraMap FGL EGL2 (s.val : FGL) := by
  obtain ⟨r0, h0, c0, v0⟩ := mul_raw_correct (a.val.getD 0 default) s
  obtain ⟨r1, h1, c1, v1⟩ := mul_raw_correct (a.val.getD 1 default) s
  refine ⟨Array.make 2#usize [r0, r1], ?_, make2_spec r0 r1 c0 c1, ?_⟩
  · unfold goldilocks.GoldilocksExt2.mul_base; simp only [ix2_0, ix2_1, h0, h1, bind_ok]
  · unfold absE2; rw [c2_0, c2_1, v0, v1, embed2_smul]

/-- **`GoldilocksExt2::try_inv`** returns `None` iff `absE2 a = 0` and the canonical
multiplicative inverse in `EGL2` otherwise. -/
theorem ext2_try_inv_correct (a : goldilocks.GoldilocksExt2) (ha : CanonE2 a) :
    (absE2 a = 0 → goldilocks.GoldilocksExt2.try_inv a = .ok none) ∧
    (absE2 a ≠ 0 → ∃ r, goldilocks.GoldilocksExt2.try_inv a = .ok (some r) ∧
      CanonE2 r ∧ absE2 a * absE2 r = 1 ∧ absE2 r = (absE2 a)⁻¹) := by
  obtain ⟨s0, hs0, cs0, es0⟩ := square_raw_correct (a.val.getD 0 default)
  obtain ⟨s1, hs1, cs1, es1⟩ := square_raw_correct (a.val.getD 1 default)
  obtain ⟨m7, hm7, cm7, em7⟩ := mul7_raw_correct s1
  obtain ⟨norm, hnorm, cnorm, enorm⟩ := sub_raw_correct s0 m7 cs0 cm7
  have enorm' : (norm.val : FGL) = (c2 a 0 : FGL) ^ 2 - 7 * (c2 a 1 : FGL) ^ 2 := by
    rw [enorm, em7, es0, es1]; change _ = _; ring
  have hnorm0 : norm.val = 0 ↔ absE2 a = 0 := by
    constructor
    · intro h0
      have hz : (c2 a 0 : FGL) ^ 2 - 7 * (c2 a 1 : FGL) ^ 2 = 0 := by
        rw [← enorm', h0, Nat.cast_zero]
      obtain ⟨h0', h1'⟩ := (norm2_eq_zero_iff _ _).mp hz
      exact (embed2_eq_zero_iff _ _).mpr ⟨h0', h1'⟩
    · intro h0
      obtain ⟨h0', h1'⟩ := (embed2_eq_zero_iff _ _).mp h0
      apply val_zeroGL cnorm
      rw [enorm', h0', h1']; ring
  constructor
  · intro haz
    have hn0 : norm.val = 0 := hnorm0.mpr haz
    unfold goldilocks.GoldilocksExt2.try_inv
    simp only [ix2_0, ix2_1, hs0, hs1, hm7, hnorm, (try_inv_correct norm cnorm).1 hn0, bind_ok]
  · intro hne
    have hn_ne : norm.val ≠ 0 := fun h0 => hne (hnorm0.mp h0)
    obtain ⟨v, hv, cv, hnv, -⟩ := (try_inv_correct norm cnorm).2 hn_ne
    obtain ⟨r0, hr0, cr0, er0⟩ := mul_raw_correct (a.val.getD 0 default) v
    obtain ⟨na1, hna1, cna1, ena1⟩ := neg_raw_correct (a.val.getD 1 default) (ha 1 (by decide))
    obtain ⟨r1, hr1, cr1, er1⟩ := mul_raw_correct na1 v
    refine ⟨Array.make 2#usize [r0, r1], ?_, make2_spec r0 r1 cr0 cr1, ?_, ?_⟩
    · unfold goldilocks.GoldilocksExt2.try_inv
      simp only [ix2_0, ix2_1, hs0, hs1, hm7, hnorm, hv, hr0, hna1, hr1, bind_ok]
    · unfold absE2
      rw [c2_0, c2_1, er0, er1, ena1, ← embed2_mul]
      have h0' : (c2 a 0 : FGL) * ((c2 a 0 : FGL) * (v.val : FGL)) +
          7 * ((c2 a 1 : FGL) * (-(c2 a 1 : FGL) * (v.val : FGL))) = 1 := by
        rw [enorm'] at hnv; linear_combination hnv
      have h1' : (c2 a 0 : FGL) * (-(c2 a 1 : FGL) * (v.val : FGL)) +
          (c2 a 1 : FGL) * ((c2 a 0 : FGL) * (v.val : FGL)) = 0 := by ring
      change embed2 _ _ = 1
      rw [h0', h1']; simp [embed2]
    · have hmul : absE2 a * absE2 (Array.make 2#usize [r0, r1]) = 1 := by
        unfold absE2
        rw [c2_0, c2_1, er0, er1, ena1, ← embed2_mul]
        have h0' : (c2 a 0 : FGL) * ((c2 a 0 : FGL) * (v.val : FGL)) +
            7 * ((c2 a 1 : FGL) * (-(c2 a 1 : FGL) * (v.val : FGL))) = 1 := by
          rw [enorm'] at hnv; linear_combination hnv
        have h1' : (c2 a 0 : FGL) * (-(c2 a 1 : FGL) * (v.val : FGL)) +
            (c2 a 1 : FGL) * ((c2 a 0 : FGL) * (v.val : FGL)) = 0 := by ring
        change embed2 _ _ = 1
        rw [h0', h1']; simp [embed2]
      exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)

/-- **`GoldilocksExt2::try_inv_vartime`** returns `None` iff `absE2 a = 0` and the canonical
multiplicative inverse in `EGL2` otherwise. -/
theorem ext2_try_inv_vartime_correct (a : goldilocks.GoldilocksExt2) (ha : CanonE2 a) :
    (absE2 a = 0 → goldilocks.GoldilocksExt2.try_inv_vartime a = .ok none) ∧
    (absE2 a ≠ 0 → ∃ r, goldilocks.GoldilocksExt2.try_inv_vartime a = .ok (some r) ∧
      CanonE2 r ∧ absE2 a * absE2 r = 1 ∧ absE2 r = (absE2 a)⁻¹) := by
  obtain ⟨s0, hs0, cs0, es0⟩ := square_raw_correct (a.val.getD 0 default)
  obtain ⟨s1, hs1, cs1, es1⟩ := square_raw_correct (a.val.getD 1 default)
  obtain ⟨m7, hm7, cm7, em7⟩ := mul7_raw_correct s1
  obtain ⟨norm, hnorm, cnorm, enorm⟩ := sub_raw_correct s0 m7 cs0 cm7
  have enorm' : (norm.val : FGL) = (c2 a 0 : FGL) ^ 2 - 7 * (c2 a 1 : FGL) ^ 2 := by
    rw [enorm, em7, es0, es1]; change _ = _; ring
  have hnorm0 : norm.val = 0 ↔ absE2 a = 0 := by
    constructor
    · intro h0
      have hz : (c2 a 0 : FGL) ^ 2 - 7 * (c2 a 1 : FGL) ^ 2 = 0 := by
        rw [← enorm', h0, Nat.cast_zero]
      obtain ⟨h0', h1'⟩ := (norm2_eq_zero_iff _ _).mp hz
      exact (embed2_eq_zero_iff _ _).mpr ⟨h0', h1'⟩
    · intro h0
      obtain ⟨h0', h1'⟩ := (embed2_eq_zero_iff _ _).mp h0
      apply val_zeroGL cnorm
      rw [enorm', h0', h1']; ring
  constructor
  · intro haz
    have hn0 : norm.val = 0 := hnorm0.mpr haz
    unfold goldilocks.GoldilocksExt2.try_inv_vartime
    simp only [ix2_0, ix2_1, hs0, hs1, hm7, hnorm, (try_inv_vartime_correct norm cnorm).1 hn0, bind_ok]
  · intro hne
    have hn_ne : norm.val ≠ 0 := fun h0 => hne (hnorm0.mp h0)
    obtain ⟨v, hv, cv, hnv, -⟩ := (try_inv_vartime_correct norm cnorm).2 hn_ne
    obtain ⟨r0, hr0, cr0, er0⟩ := mul_raw_correct (a.val.getD 0 default) v
    obtain ⟨na1, hna1, cna1, ena1⟩ := neg_raw_correct (a.val.getD 1 default) (ha 1 (by decide))
    obtain ⟨r1, hr1, cr1, er1⟩ := mul_raw_correct na1 v
    refine ⟨Array.make 2#usize [r0, r1], ?_, make2_spec r0 r1 cr0 cr1, ?_, ?_⟩
    · unfold goldilocks.GoldilocksExt2.try_inv_vartime
      simp only [ix2_0, ix2_1, hs0, hs1, hm7, hnorm, hv, hr0, hna1, hr1, bind_ok]
    · unfold absE2
      rw [c2_0, c2_1, er0, er1, ena1, ← embed2_mul]
      have h0' : (c2 a 0 : FGL) * ((c2 a 0 : FGL) * (v.val : FGL)) +
          7 * ((c2 a 1 : FGL) * (-(c2 a 1 : FGL) * (v.val : FGL))) = 1 := by
        rw [enorm'] at hnv; linear_combination hnv
      have h1' : (c2 a 0 : FGL) * (-(c2 a 1 : FGL) * (v.val : FGL)) +
          (c2 a 1 : FGL) * ((c2 a 0 : FGL) * (v.val : FGL)) = 0 := by ring
      change embed2 _ _ = 1
      rw [h0', h1']; simp [embed2]
    · have hmul : absE2 a * absE2 (Array.make 2#usize [r0, r1]) = 1 := by
        unfold absE2
        rw [c2_0, c2_1, er0, er1, ena1, ← embed2_mul]
        have h0' : (c2 a 0 : FGL) * ((c2 a 0 : FGL) * (v.val : FGL)) +
            7 * ((c2 a 1 : FGL) * (-(c2 a 1 : FGL) * (v.val : FGL))) = 1 := by
          rw [enorm'] at hnv; linear_combination hnv
        have h1' : (c2 a 0 : FGL) * (-(c2 a 1 : FGL) * (v.val : FGL)) +
            (c2 a 1 : FGL) * ((c2 a 0 : FGL) * (v.val : FGL)) = 0 := by ring
        change embed2 _ _ = 1
        rw [h0', h1']; simp [embed2]
      exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)

/-! ### `GoldilocksExt2` inner products (`dot_base`, `dot_product`) -/

private theorem ext2_dot_coord_base_correct (a : Slice goldilocks.GoldilocksExt2)
    (b : Slice goldilocks.Goldilocks) (k : Usize) (hk : k.val < 2)
    (hlen : a.val.length = b.val.length) (hmax : a.val.length ≤ 1048576) :
    ∃ r : U64, goldilocks.ext2_dot_coord_base a b k = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = ∑ i ∈ Finset.range a.val.length,
        ((c2 (a.val.getD i default) k.val : FGL)) * ((b.val.getD i default).val : FGL) := by
  let getA : goldilocks.GoldilocksExt2 → U64 := fun e => e.val.getD k.val default
  let getB : goldilocks.Goldilocks → U64 := id
  let loA : goldilocks.GoldilocksExt2 → ℕ := fun e => (getA e).val % 2 ^ 32
  let hiA : goldilocks.GoldilocksExt2 → ℕ := fun e => (getA e).val / 2 ^ 32
  let loB : goldilocks.Goldilocks → ℕ := fun x => x.val % 2 ^ 32
  let hiB : goldilocks.Goldilocks → ℕ := fun x => x.val / 2 ^ 32
  have hloA : ∀ e, loA e < 2 ^ 32 := fun _ => Nat.mod_lt _ (by positivity)
  have hhiA : ∀ e, hiA e < 2 ^ 32 := fun e => by have := u64v (getA e); change (getA e).val / 2 ^ 32 < _; omega
  have hloB : ∀ x, loB x < 2 ^ 32 := fun _ => Nat.mod_lt _ (by positivity)
  have hhiB : ∀ x, hiB x < 2 ^ 32 := fun x => by have := u64v x; change x.val / 2 ^ 32 < _; omega
  have hge4 : ∀ {γ : Type} (s : Slice γ), 4 ≤ s.val.length → Slice.len s ≥ 4#usize := fun s hs => by
    change 4 ≤ (Slice.len s).val; simp only [Slice.len_val, Slice.length]; exact hs
  have hdone4 : ∀ {γ δ : Type} (pa : Slice γ) (pb : Slice δ), min pa.val.length pb.val.length < 4 →
      ¬ (Slice.len pa ≥ 4#usize ∧ Slice.len pb ≥ 4#usize) := by
    intro γ δ pa pb hlt ⟨ha, hb⟩
    change 4 ≤ (Slice.len pa).val at ha; simp only [Slice.len_val, Slice.length] at ha
    change 4 ≤ (Slice.len pb).val at hb; simp only [Slice.len_val, Slice.length] at hb
    omega
  have hidxk : ∀ e : goldilocks.GoldilocksExt2, Array.index_usize e k = .ok (getA e) := fun e =>
    idxD e k hk
  obtain ⟨r, hr, hrc, hrv⟩ := dot4borrow_generic getA getB
    (goldilocks.ext2_dot_coord_base_loop0.body k) (goldilocks.ext2_dot_coord_base_loop2.body k)
    (goldilocks.ext2_dot_coord_base_loop4.body k) (goldilocks.ext2_dot_coord_base_loop6.body k)
    (goldilocks.ext2_dot_coord_base_loop1.body k) (goldilocks.ext2_dot_coord_base_loop3.body k)
    (goldilocks.ext2_dot_coord_base_loop5.body k) (goldilocks.ext2_dot_coord_base_loop7.body k)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec loA loB hloA hloB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_coord_base_loop0.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxk, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update loA loB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun x => UScalar.cast .U64 (UScalar.cast .U32 x))
          (fun e => cast32_64_val (getA e)) cast32_64_val hloA hloB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext2_dot_coord_base_loop0.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_coord_base_loop1.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxk,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update loA loB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun x => UScalar.cast .U64 (UScalar.cast .U32 x))
          (fun e => cast32_64_val (getA e)) cast32_64_val hloA hloB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext2_dot_coord_base_loop1.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec loA hiB hloA hhiB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_coord_base_loop2.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxk, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update loA hiB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun x => Std.U64.wrapping_shr x 32#u32)
          (fun e => cast32_64_val (getA e)) wshr32_val hloA hhiB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext2_dot_coord_base_loop2.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_coord_base_loop3.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxk,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update loA hiB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun x => Std.U64.wrapping_shr x 32#u32)
          (fun e => cast32_64_val (getA e)) wshr32_val hloA hhiB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext2_dot_coord_base_loop3.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec hiA loB hhiA hloB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_coord_base_loop4.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxk, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update hiA loB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun x => UScalar.cast .U64 (UScalar.cast .U32 x))
          (fun e => wshr32_val (getA e)) cast32_64_val hhiA hloB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext2_dot_coord_base_loop4.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_coord_base_loop5.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxk,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update hiA loB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun x => UScalar.cast .U64 (UScalar.cast .U32 x))
          (fun e => wshr32_val (getA e)) cast32_64_val hhiA hloB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext2_dot_coord_base_loop5.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec hiA hiB hhiA hhiB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_coord_base_loop6.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxk, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update hiA hiB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun x => Std.U64.wrapping_shr x 32#u32)
          (fun e => wshr32_val (getA e)) wshr32_val hhiA hhiB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext2_dot_coord_base_loop6.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_coord_base_loop7.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxk,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update hiA hiB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun x => Std.U64.wrapping_shr x 32#u32)
          (fun e => wshr32_val (getA e)) wshr32_val hhiA hhiB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext2_dot_coord_base_loop7.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    a b hlen hmax
  refine ⟨r, ?_, hrc, hrv⟩
  have hng : ¬ k ≥ 2#usize := by change ¬ 2 ≤ k.val; omega
  unfold goldilocks.ext2_dot_coord_base
  unfold goldilocks.ext2_dot_coord_base_loop0 goldilocks.ext2_dot_coord_base_loop1
    goldilocks.ext2_dot_coord_base_loop2 goldilocks.ext2_dot_coord_base_loop3
    goldilocks.ext2_dot_coord_base_loop4 goldilocks.ext2_dot_coord_base_loop5
    goldilocks.ext2_dot_coord_base_loop6 goldilocks.ext2_dot_coord_base_loop7
  simp only [hng, ↓reduceIte]
  exact hr

/-- **`GoldilocksExt2::dot_base`** computes `∑_{i < min a.len b.len} a[i] * b[i]` in `EGL2`. -/
theorem ext2_dot_base_correct (a : Slice goldilocks.GoldilocksExt2) (b : Slice goldilocks.Goldilocks) :
    ∃ r, goldilocks.GoldilocksExt2.dot_base a b = .ok r ∧ CanonE2 r ∧
      absE2 r = ∑ i ∈ Finset.range (min a.val.length b.val.length),
        absE2 (a.val.getD i default) * algebraMap FGL EGL2 ((b.val.getD i default).val : FGL) := by
  unfold goldilocks.GoldilocksExt2.dot_base goldilocks.GoldilocksExt2.dot_base_loop
  set m := min a.val.length b.val.length
  set nU : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hn_ok : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = ok nU := by
    by_cases h : Slice.len a < Slice.len b <;> simp [nU, h]
  have hn_val : nU.val = m := by
    by_cases h : Slice.len a < Slice.len b
    · have hlt : a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
      simp [nU, h, m, Nat.min_eq_left (le_of_lt hlt)]
    · have hge : b.val.length ≤ a.val.length := by
        have : ¬ a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
        omega
      simp [nU, h, m, Nat.min_eq_right hge]
  obtain ⟨a1, hta, ha1_val⟩ := slice_take_ok a nU (by rw [hn_val]; exact Nat.min_le_left _ _)
  obtain ⟨b1, htb, hb1_val⟩ := slice_take_ok b nU (by rw [hn_val]; exact Nat.min_le_right _ _)
  have ha1_len : a1.val.length = m := by rw [ha1_val, List.length_take, hn_val]; exact Nat.min_eq_left (Nat.min_le_left _ _)
  have hb1_len : b1.val.length = m := by rw [hb1_val, List.length_take, hn_val]; exact Nat.min_eq_left (Nat.min_le_right _ _)
  let I : ℕ → (Slice goldilocks.GoldilocksExt2 × Slice goldilocks.Goldilocks × U64 × U64) → Prop := fun k s =>
    let (sa, sb, r0, r1) := s
    let d := m - sa.val.length
    (sa.val.length + 1048575) / 1048576 = k ∧ sa.val.length = sb.val.length ∧
    sa.val = a1.val.drop d ∧ sb.val = b1.val.drop d ∧ d ≤ m ∧
    r0.val < pGL ∧ r1.val < pGL ∧
    (r0.val : FGL) = ∑ i ∈ Finset.range d, (c2 (a1.val.getD i default) 0 : FGL) * ((b1.val.getD i default).val : FGL) ∧
    (r1.val : FGL) = ∑ i ∈ Finset.range d, (c2 (a1.val.getD i default) 1 : FGL) * ((b1.val.getD i default).val : FGL)
  let P : (U64 × U64) → Prop := fun s =>
    s.1.val < pGL ∧ s.2.val < pGL ∧
    (s.1.val : FGL) = ∑ i ∈ Finset.range m, (c2 (a1.val.getD i default) 0 : FGL) * ((b1.val.getD i default).val : FGL) ∧
    (s.2.val : FGL) = ∑ i ∈ Finset.range m, (c2 (a1.val.getD i default) 1 : FGL) * ((b1.val.getD i default).val : FGL)
  obtain ⟨⟨r0, r1⟩, hloop, hr0c, hr1c, hr0v, hr1v⟩ :=
    loop_spec (fun (a1, b1, c01, c11) => goldilocks.GoldilocksExt2.dot_base_loop.body a1 b1 c01 c11) I P
      (by
        rintro k ⟨sa, sb, acc0, acc1⟩ ⟨hk, heq, hsa, hsb, hd, h0c, h1c, h0v, h1v⟩
        dsimp only at hk heq hsa hsb hd h0c h1c h0v h1v ⊢
        have hpos : 0 < sa.val.length := by omega
        have hsa_le : sa.val.length ≤ m := by rw [hsa, List.length_drop, ha1_len]; omega
        set d := m - sa.val.length
        set cU : Usize := if Slice.len sa > 1048576#usize then 1048576#usize else Slice.len sa
        have hc_ok : (if Slice.len sa > 1048576#usize then ok 1048576#usize else ok (Slice.len sa)) = ok cU := by
          by_cases h : Slice.len sa > 1048576#usize <;> simp [cU, h]
        have hc_val : cU.val = min sa.val.length 1048576 := by
          by_cases h : Slice.len sa > 1048576#usize
          · have hgt : 1048576 < sa.val.length := by simpa [Slice.len_val, Slice.length] using h
            simp [cU, h, Nat.min_eq_right (le_of_lt hgt)]
          · have hle : sa.val.length ≤ 1048576 := by
              have : ¬ 1048576 < sa.val.length := by simpa [Slice.len_val, Slice.length] using h
              omega
            simp [cU, h, Nat.min_eq_left hle]
        have hc_le : cU.val ≤ sa.val.length := by rw [hc_val]; exact Nat.min_le_left _ _
        have hc_max : cU.val ≤ 1048576 := by rw [hc_val]; exact Nat.min_le_right _ _
        obtain ⟨ca, hca, hca_val⟩ := slice_take_ok sa cU hc_le
        obtain ⟨cb, hcb, hcb_val⟩ := slice_take_ok sb cU (by omega)
        have hca_len : ca.val.length = cU.val := by rw [hca_val, List.length_take]; exact Nat.min_eq_left hc_le
        have hcb_len : cb.val.length = cU.val := by rw [hcb_val, List.length_take]; exact Nat.min_eq_left (by omega)
        obtain ⟨p0, hp0, hp0c, hp0v⟩ := ext2_dot_coord_base_correct ca cb 0#usize (by decide) (by omega) (by omega)
        obtain ⟨p1, hp1, hp1c, hp1v⟩ := ext2_dot_coord_base_correct ca cb 1#usize (by decide) (by omega) (by omega)
        obtain ⟨n0, hn0, hn0c, hn0v⟩ := add_raw_correct acc0 p0 h0c hp0c
        obtain ⟨n1, hn1, hn1c, hn1v⟩ := add_raw_correct acc1 p1 h1c hp1c
        unfold goldilocks.GoldilocksExt2.dot_base_loop.body goldilocks.ext2_dot_base_chunk
        simp only [slice_is_empty_eq, show sa.val.length ≠ 0 by omega, show sb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte, hc_ok, hca, hcb, hp0, hp1, hn0, hn1,
          slice_drop_ok sa cU hc_le, slice_drop_ok sb cU (by omega), bind_ok, uncurry_pair]
        have hdrop_len : (sa.drop cU).val.length = sa.val.length - cU.val := by rw [slice_drop_val, List.length_drop]
        have hd' : m - (sa.drop cU).val.length = d + cU.val := by rw [hdrop_len]; omega
        have hga : ∀ j < cU.val, ca.val.getD j default = a1.val.getD (d + j) default := fun j hj => by
          rw [hca_val, hsa]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
        have hgb : ∀ j < cU.val, cb.val.getD j default = b1.val.getD (d + j) default := fun j hj => by
          rw [hcb_val, hsb]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
        refine ⟨_, rfl, by rw [hdrop_len, hc_val]; omega,
          by rw [slice_drop_val, slice_drop_val, List.length_drop, List.length_drop]; omega,
          by rw [hd', slice_drop_val, hsa, List.drop_drop],
          by rw [hd', slice_drop_val, hsb, List.drop_drop], by omega, hn0c, hn1c, ?_, ?_⟩
        · rw [hd', hn0v, h0v, hp0v, hca_len, Finset.sum_range_add]
          congr 1; refine Finset.sum_congr rfl fun j hj => by rw [hga j (Finset.mem_range.mp hj), hgb j (Finset.mem_range.mp hj)]; rfl
        · rw [hd', hn1v, h1v, hp1v, hca_len, Finset.sum_range_add]
          congr 1; refine Finset.sum_congr rfl fun j hj => by rw [hga j (Finset.mem_range.mp hj), hgb j (Finset.mem_range.mp hj)]; rfl)
      (by
        rintro ⟨sa, sb, acc0, acc1⟩ ⟨hk, heq, _, _, hd, h0c, h1c, h0v, h1v⟩
        dsimp only at hk heq hd h0c h1c h0v h1v ⊢
        have hsa0 : sa.val.length = 0 := by omega
        unfold goldilocks.GoldilocksExt2.dot_base_loop.body
        simp only [slice_is_empty_eq, hsa0, decide_true, ↓reduceIte, bind_ok]
        exact ⟨(acc0, acc1), rfl, h0c, h1c,
          by rw [show m - sa.val.length = m by omega] at h0v; exact h0v,
          by rw [show m - sa.val.length = m by omega] at h1v; exact h1v⟩)
      ((m + 1048575) / 1048576) (a1, b1, 0#u64, 0#u64)
      ⟨by rw [ha1_len], by omega, by simp [ha1_len], by simp [ha1_len], by omega,
        pGL_gt0, pGL_gt0, by simp [ha1_len], by simp [ha1_len]⟩
  refine ⟨Array.make 2#usize [r0, r1], ?_, make2_spec r0 r1 hr0c hr1c, ?_⟩
  · dsimp only; simp only [hn_ok, hta, htb, hloop, bind_ok, uncurry_pair]
  · unfold absE2 embed2
    rw [c2_0, c2_1, hr0v, hr1v, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < m := Finset.mem_range.mp hi
    have hga : a1.val.getD i default = a.val.getD i default := by
      rw [ha1_val, hn_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi', ↓reduceIte]
    have hgb : b1.val.getD i default = b.val.getD i default := by
      rw [hb1_val, hn_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi', ↓reduceIte]
    rw [hga, hgb]; simp only [map_mul]; ring

private theorem ext2_dot_pair_correct (a b : Slice goldilocks.GoldilocksExt2)
    (ka kb : Usize) (hka : ka.val < 2) (hkb : kb.val < 2)
    (hlen : a.val.length = b.val.length) (hmax : a.val.length ≤ 1048576) :
    ∃ r : U64, goldilocks.ext2_dot_pair a b ka kb = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = ∑ i ∈ Finset.range a.val.length,
        ((c2 (a.val.getD i default) ka.val : FGL)) * ((c2 (b.val.getD i default) kb.val : FGL)) := by
  let getA : goldilocks.GoldilocksExt2 → U64 := fun e => e.val.getD ka.val default
  let getB : goldilocks.GoldilocksExt2 → U64 := fun e => e.val.getD kb.val default
  let loA : goldilocks.GoldilocksExt2 → ℕ := fun e => (getA e).val % 2 ^ 32
  let hiA : goldilocks.GoldilocksExt2 → ℕ := fun e => (getA e).val / 2 ^ 32
  let loB : goldilocks.GoldilocksExt2 → ℕ := fun e => (getB e).val % 2 ^ 32
  let hiB : goldilocks.GoldilocksExt2 → ℕ := fun e => (getB e).val / 2 ^ 32
  have hloA : ∀ e, loA e < 2 ^ 32 := fun _ => Nat.mod_lt _ (by positivity)
  have hhiA : ∀ e, hiA e < 2 ^ 32 := fun e => by have := u64v (getA e); change (getA e).val / 2 ^ 32 < _; omega
  have hloB : ∀ e, loB e < 2 ^ 32 := fun _ => Nat.mod_lt _ (by positivity)
  have hhiB : ∀ e, hiB e < 2 ^ 32 := fun e => by have := u64v (getB e); change (getB e).val / 2 ^ 32 < _; omega
  have hge4 : ∀ (s : Slice goldilocks.GoldilocksExt2), 4 ≤ s.val.length → Slice.len s ≥ 4#usize := fun s hs => by
    change 4 ≤ (Slice.len s).val; simp only [Slice.len_val, Slice.length]; exact hs
  have hdone4 : ∀ (pa pb : Slice goldilocks.GoldilocksExt2), min pa.val.length pb.val.length < 4 →
      ¬ (Slice.len pa ≥ 4#usize ∧ Slice.len pb ≥ 4#usize) := by
    intro pa pb hlt ⟨ha, hb⟩
    change 4 ≤ (Slice.len pa).val at ha; simp only [Slice.len_val, Slice.length] at ha
    change 4 ≤ (Slice.len pb).val at hb; simp only [Slice.len_val, Slice.length] at hb
    omega
  have hidxka : ∀ e : goldilocks.GoldilocksExt2, Array.index_usize e ka = .ok (getA e) := fun e => idxD e ka hka
  have hidxkb : ∀ e : goldilocks.GoldilocksExt2, Array.index_usize e kb = .ok (getB e) := fun e => idxD e kb hkb
  obtain ⟨r, hr, hrc, hrv⟩ := dot4borrow_generic getA getB
    (goldilocks.ext2_dot_pair_loop0.body ka kb) (goldilocks.ext2_dot_pair_loop2.body ka kb)
    (goldilocks.ext2_dot_pair_loop4.body ka kb) (goldilocks.ext2_dot_pair_loop6.body ka kb)
    (goldilocks.ext2_dot_pair_loop1.body ka kb) (goldilocks.ext2_dot_pair_loop3.body ka kb)
    (goldilocks.ext2_dot_pair_loop5.body ka kb) (goldilocks.ext2_dot_pair_loop7.body ka kb)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec loA loB hloA hloB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_pair_loop0.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxka, hidxkb, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update loA loB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getB e)))
          (fun e => cast32_64_val (getA e)) (fun e => cast32_64_val (getB e)) hloA hloB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext2_dot_pair_loop0.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_pair_loop1.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxka, hidxkb,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update loA loB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getB e)))
          (fun e => cast32_64_val (getA e)) (fun e => cast32_64_val (getB e)) hloA hloB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext2_dot_pair_loop1.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec loA hiB hloA hhiB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_pair_loop2.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxka, hidxkb, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update loA hiB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun e => Std.U64.wrapping_shr (getB e) 32#u32)
          (fun e => cast32_64_val (getA e)) (fun e => wshr32_val (getB e)) hloA hhiB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext2_dot_pair_loop2.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_pair_loop3.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxka, hidxkb,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update loA hiB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun e => Std.U64.wrapping_shr (getB e) 32#u32)
          (fun e => cast32_64_val (getA e)) (fun e => wshr32_val (getB e)) hloA hhiB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext2_dot_pair_loop3.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec hiA loB hhiA hloB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_pair_loop4.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxka, hidxkb, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update hiA loB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getB e)))
          (fun e => wshr32_val (getA e)) (fun e => cast32_64_val (getB e)) hhiA hloB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext2_dot_pair_loop4.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_pair_loop5.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxka, hidxkb,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update hiA loB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getB e)))
          (fun e => wshr32_val (getA e)) (fun e => cast32_64_val (getB e)) hhiA hloB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext2_dot_pair_loop5.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec hiA hiB hhiA hhiB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_pair_loop6.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxka, hidxkb, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update hiA hiB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun e => Std.U64.wrapping_shr (getB e) 32#u32)
          (fun e => wshr32_val (getA e)) (fun e => wshr32_val (getB e)) hhiA hhiB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext2_dot_pair_loop6.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext2_dot_pair_loop7.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxka, hidxkb,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update hiA hiB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun e => Std.U64.wrapping_shr (getB e) 32#u32)
          (fun e => wshr32_val (getA e)) (fun e => wshr32_val (getB e)) hhiA hhiB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext2_dot_pair_loop7.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    a b hlen hmax
  refine ⟨r, ?_, hrc, hrv⟩
  have hnga : ¬ ka ≥ 2#usize := by change ¬ 2 ≤ ka.val; omega
  have hngb : ¬ kb ≥ 2#usize := by change ¬ 2 ≤ kb.val; omega
  unfold goldilocks.ext2_dot_pair
  unfold goldilocks.ext2_dot_pair_loop0 goldilocks.ext2_dot_pair_loop1
    goldilocks.ext2_dot_pair_loop2 goldilocks.ext2_dot_pair_loop3
    goldilocks.ext2_dot_pair_loop4 goldilocks.ext2_dot_pair_loop5
    goldilocks.ext2_dot_pair_loop6 goldilocks.ext2_dot_pair_loop7
  simp only [hnga, hngb, ↓reduceIte]
  exact hr

/-- **`GoldilocksExt2::dot_product`** computes `∑_{i < min a.len b.len} a[i] * b[i]` in `EGL2`. -/
theorem ext2_dot_product_correct (a b : Slice goldilocks.GoldilocksExt2) :
    ∃ r, goldilocks.GoldilocksExt2.dot_product a b = .ok r ∧ CanonE2 r ∧
      absE2 r = ∑ i ∈ Finset.range (min a.val.length b.val.length),
        absE2 (a.val.getD i default) * absE2 (b.val.getD i default) := by
  unfold goldilocks.GoldilocksExt2.dot_product goldilocks.GoldilocksExt2.dot_product_loop
  set m := min a.val.length b.val.length
  set nU : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hn_ok : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = ok nU := by
    by_cases h : Slice.len a < Slice.len b <;> simp [nU, h]
  have hn_val : nU.val = m := by
    by_cases h : Slice.len a < Slice.len b
    · have hlt : a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
      simp [nU, h, m, Nat.min_eq_left (le_of_lt hlt)]
    · have hge : b.val.length ≤ a.val.length := by
        have : ¬ a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
        omega
      simp [nU, h, m, Nat.min_eq_right hge]
  obtain ⟨a1, hta, ha1_val⟩ := slice_take_ok a nU (by rw [hn_val]; exact Nat.min_le_left _ _)
  obtain ⟨b1, htb, hb1_val⟩ := slice_take_ok b nU (by rw [hn_val]; exact Nat.min_le_right _ _)
  have ha1_len : a1.val.length = m := by rw [ha1_val, List.length_take, hn_val]; exact Nat.min_eq_left (Nat.min_le_left _ _)
  have hb1_len : b1.val.length = m := by rw [hb1_val, List.length_take, hn_val]; exact Nat.min_eq_left (Nat.min_le_right _ _)
  let I : ℕ → (Slice goldilocks.GoldilocksExt2 × Slice goldilocks.GoldilocksExt2 × U64 × U64) → Prop := fun k s =>
    let (sa, sb, r0, r1) := s
    let d := m - sa.val.length
    (sa.val.length + 524287) / 524288 = k ∧ sa.val.length = sb.val.length ∧
    sa.val = a1.val.drop d ∧ sb.val = b1.val.drop d ∧ d ≤ m ∧
    r0.val < pGL ∧ r1.val < pGL ∧
    embed2 (r0.val : FGL) (r1.val : FGL) =
      ∑ i ∈ Finset.range d, absE2 (a1.val.getD i default) * absE2 (b1.val.getD i default)
  let P : (U64 × U64) → Prop := fun s =>
    s.1.val < pGL ∧ s.2.val < pGL ∧
    embed2 (s.1.val : FGL) (s.2.val : FGL) =
      ∑ i ∈ Finset.range m, absE2 (a1.val.getD i default) * absE2 (b1.val.getD i default)
  obtain ⟨⟨r0, r1⟩, hloop, hr0c, hr1c, hrv⟩ :=
    loop_spec (fun (a1, b1, c01, c11) => goldilocks.GoldilocksExt2.dot_product_loop.body a1 b1 c01 c11) I P
      (by
        rintro k ⟨sa, sb, acc0, acc1⟩ ⟨hk, heq, hsa, hsb, hd, h0c, h1c, hv⟩
        dsimp only at hk heq hsa hsb hd h0c h1c hv ⊢
        have hpos : 0 < sa.val.length := by omega
        have hsa_le : sa.val.length ≤ m := by rw [hsa, List.length_drop, ha1_len]; omega
        set d := m - sa.val.length
        set cU : Usize := if Slice.len sa > 524288#usize then 524288#usize else Slice.len sa
        have hc_ok : (if Slice.len sa > 524288#usize then ok 524288#usize else ok (Slice.len sa)) = ok cU := by
          by_cases h : Slice.len sa > 524288#usize <;> simp [cU, h]
        have hc_val : cU.val = min sa.val.length 524288 := by
          by_cases h : Slice.len sa > 524288#usize
          · have hgt : 524288 < sa.val.length := by simpa [Slice.len_val, Slice.length] using h
            simp [cU, h, Nat.min_eq_right (le_of_lt hgt)]
          · have hle : sa.val.length ≤ 524288 := by
              have : ¬ 524288 < sa.val.length := by simpa [Slice.len_val, Slice.length] using h
              omega
            simp [cU, h, Nat.min_eq_left hle]
        have hc_le : cU.val ≤ sa.val.length := by rw [hc_val]; exact Nat.min_le_left _ _
        have hc_max : cU.val ≤ 524288 := by rw [hc_val]; exact Nat.min_le_right _ _
        obtain ⟨ca, hca, hca_val⟩ := slice_take_ok sa cU hc_le
        obtain ⟨cb, hcb, hcb_val⟩ := slice_take_ok sb cU (by omega)
        have hca_len : ca.val.length = cU.val := by rw [hca_val, List.length_take]; exact Nat.min_eq_left hc_le
        have hcb_len : cb.val.length = cU.val := by rw [hcb_val, List.length_take]; exact Nat.min_eq_left (by omega)
        obtain ⟨d0, hd0, cd0, ed0⟩ := ext2_dot_pair_correct ca cb 0#usize 0#usize (by decide) (by decide) (by omega) (by omega)
        obtain ⟨d2, hd2, cd2, ed2⟩ := ext2_dot_pair_correct ca cb 1#usize 1#usize (by decide) (by decide) (by omega) (by omega)
        obtain ⟨d1a, hd1a, cd1a, ed1a⟩ := ext2_dot_pair_correct ca cb 0#usize 1#usize (by decide) (by decide) (by omega) (by omega)
        obtain ⟨d1b, hd1b, cd1b, ed1b⟩ := ext2_dot_pair_correct ca cb 1#usize 0#usize (by decide) (by decide) (by omega) (by omega)
        obtain ⟨m7, hm7, cm7, em7⟩ := mul7_raw_correct d2
        obtain ⟨p0, hp0, cp0, ep0⟩ := add_raw_correct d0 m7 cd0 cm7
        obtain ⟨p1, hp1, cp1, ep1⟩ := add_raw_correct d1a d1b cd1a cd1b
        obtain ⟨n0, hn0, hn0c, hn0v⟩ := add_raw_correct acc0 p0 h0c cp0
        obtain ⟨n1, hn1, hn1c, hn1v⟩ := add_raw_correct acc1 p1 h1c cp1
        unfold goldilocks.GoldilocksExt2.dot_product_loop.body goldilocks.ext2_dot_chunk
        simp only [slice_is_empty_eq, show sa.val.length ≠ 0 by omega, show sb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte, hc_ok, hca, hcb, hd0, hd2, hd1a, hd1b, hm7, hp0, hp1,
          hn0, hn1, slice_drop_ok sa cU hc_le, slice_drop_ok sb cU (by omega), bind_ok, uncurry_pair]
        have hdrop_len : (sa.drop cU).val.length = sa.val.length - cU.val := by rw [slice_drop_val, List.length_drop]
        have hd' : m - (sa.drop cU).val.length = d + cU.val := by rw [hdrop_len]; omega
        refine ⟨_, rfl, by rw [hdrop_len, hc_val]; omega,
          by rw [slice_drop_val, slice_drop_val, List.length_drop, List.length_drop]; omega,
          by rw [hd', slice_drop_val, hsa, List.drop_drop],
          by rw [hd', slice_drop_val, hsb, List.drop_drop], by omega, hn0c, hn1c, ?_⟩
        rw [hd', hn0v, hn1v, embed2_add, hv, Finset.sum_range_add]
        congr 1
        rw [ep0, em7, ep1, ed0, ed2, ed1a, ed1b, hca_len]
        unfold embed2
        simp only [map_add, map_mul, map_ofNat, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < cU.val := Finset.mem_range.mp hj
        have hga : ca.val.getD j default = a1.val.getD (d + j) default := by
          rw [hca_val, hsa]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte, List.getElem?_drop]
        have hgb : cb.val.getD j default = b1.val.getD (d + j) default := by
          rw [hcb_val, hsb]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte, List.getElem?_drop]
        rw [hga, hgb]
        unfold absE2 embed2
        simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl]
        linear_combination (algebraMap FGL EGL2 (c2 (a1.val.getD (d + j) default) 1 : FGL) *
          algebraMap FGL EGL2 (c2 (b1.val.getD (d + j) default) 1 : FGL)) * (-xGL2_sq))
      (by
        rintro ⟨sa, sb, acc0, acc1⟩ ⟨hk, heq, _, _, hd, h0c, h1c, hv⟩
        dsimp only at hk heq hd h0c h1c hv ⊢
        have hsa0 : sa.val.length = 0 := by omega
        unfold goldilocks.GoldilocksExt2.dot_product_loop.body
        simp only [slice_is_empty_eq, hsa0, decide_true, ↓reduceIte, bind_ok]
        exact ⟨(acc0, acc1), rfl, h0c, h1c, by rw [show m - sa.val.length = m by omega] at hv; exact hv⟩)
      ((m + 524287) / 524288) (a1, b1, 0#u64, 0#u64)
      ⟨by rw [ha1_len], by omega, by simp [ha1_len], by simp [ha1_len], by omega,
        pGL_gt0, pGL_gt0, by simp [ha1_len, embed2]⟩
  refine ⟨Array.make 2#usize [r0, r1], ?_, make2_spec r0 r1 hr0c hr1c, ?_⟩
  · dsimp only; simp only [hn_ok, hta, htb, hloop, bind_ok, uncurry_pair]
  · change embed2 (c2 (Array.make 2#usize [r0, r1]) 0 : FGL) (c2 (Array.make 2#usize [r0, r1]) 1 : FGL) = _
    rw [c2_0, c2_1, hrv]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < m := Finset.mem_range.mp hi
    have hga : a1.val.getD i default = a.val.getD i default := by
      rw [ha1_val, hn_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi', ↓reduceIte]
    have hgb : b1.val.getD i default = b.val.getD i default := by
      rw [hb1_val, hn_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi', ↓reduceIte]
    rw [hga, hgb]

/-! ### `GoldilocksExt2` batch inversion, polynomial evaluation, and byte codecs -/

/-- **`GoldilocksExt2::batch_inv`**: Montgomery batch inversion over `EGL2` via base-field norms. -/
theorem ext2_batch_inv_correct (vals scratch : Slice goldilocks.GoldilocksExt2)
    (hv : ∀ i < vals.val.length, CanonE2 (vals.val.getD i default)) :
    ∃ (okb : Bool) (vals' scratch' : Slice goldilocks.GoldilocksExt2),
      goldilocks.GoldilocksExt2.batch_inv vals scratch = .ok (okb, vals', scratch') ∧
      (okb = true ↔ vals.val.length = 0 ∨
        (vals.val.length ≤ scratch.val.length ∧ ∀ i < vals.val.length, absE2 (vals.val.getD i default) ≠ 0)) ∧
      (okb = false → vals' = vals) ∧
      (okb = true → vals'.val.length = vals.val.length ∧
        ∀ i < vals.val.length, CanonE2 (vals'.val.getD i default) ∧
          absE2 (vals'.val.getD i default) * absE2 (vals.val.getD i default) = 1) := by
  let N := vals.val.length
  let n : Usize := Slice.len vals
  have hn : n.val = N := by simp [n, N]
  let nrm : ℕ → FGL := fun m =>
    (c2 (vals.val.getD m default) 0 : FGL) ^ 2 - 7 * (c2 (vals.val.getD m default) 1 : FGL) ^ 2
  unfold goldilocks.GoldilocksExt2.batch_inv goldilocks.GoldilocksExt2.batch_inv_loop0 goldilocks.GoldilocksExt2.batch_inv_loop1
  by_cases h0 : N = 0
  · have hn0 : n = 0#usize := UScalar.eq_of_val_eq (by rw [hn, h0]; rfl)
    simp only [show Slice.len vals = 0#usize from hn0, ↓reduceIte]
    exact ⟨true, vals, scratch, rfl, ⟨fun _ => Or.inl h0, fun _ => rfl⟩, (fun h => by cases h), fun _ => ⟨rfl, fun i hi => by omega⟩⟩
  · have hn0 : ¬ (Slice.len vals = 0#usize) := fun h => h0 (by have := congrArg UScalar.val h; simp only [Slice.len_val, Slice.length] at this; exact this)
    simp only [hn0, ↓reduceIte]
    by_cases hsc : scratch.val.length < N
    · have hsc' : Slice.len scratch < Slice.len vals := by
        change (Slice.len scratch).val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; exact hsc
      simp only [hsc', ↓reduceIte]
      exact ⟨false, vals, scratch, rfl, ⟨(fun h => by cases h), (by rintro (he | ⟨hle, _⟩) <;> omega)⟩,
        fun _ => rfl, fun h => by cases h⟩
    · have hsc' : ¬ (Slice.len scratch < Slice.len vals) := by
        intro h; change (Slice.len scratch).val < (Slice.len vals).val at h
        simp only [Slice.len_val, Slice.length] at h; omega
      simp only [hsc', ↓reduceIte]
      obtain ⟨sc1, bk, hmut, hsc1_val⟩ := slice_index_mut_take_ok scratch (Slice.len vals) (by simp only [Slice.len_val, Slice.length]; omega)
      have hsc1_len : sc1.val.length = N := by rw [hsc1_val, List.length_take]; simp only [Slice.len_val, Slice.length]; omega
      simp only [hmut, bind_ok]
      let I0 : ℕ → (Slice goldilocks.GoldilocksExt2 × U64 × Usize) → Prop := fun k s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ k = N - i.val ∧ sc.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range i.val, nrm m ∧
        ∀ m < i.val, (c2 (sc.val.getD m default) 0 : FGL) = ∏ t ∈ Finset.range m, nrm t ∧
          (c2 (sc.val.getD m default) 1 : FGL) = nrm m
      let P0 : (Slice goldilocks.GoldilocksExt2 × U64) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range N, nrm m ∧
        ∀ m < N, (c2 (sc.val.getD m default) 0 : FGL) = ∏ t ∈ Finset.range m, nrm t ∧
          (c2 (sc.val.getD m default) 1 : FGL) = nrm m
      obtain ⟨⟨sc2, acc⟩, hl0, hsc2_len, hacc, vacc, hpref⟩ :=
        loop_spec (fun (sc, acc, i) => goldilocks.GoldilocksExt2.batch_inv_loop0.body vals (Slice.len vals) sc acc i) I0 P0
          (by
            rintro k ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hi : i < Slice.len vals := by change i.val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; omega
            have hiN : i.val < N := by omega
            obtain ⟨s0, hs0, cs0, es0⟩ := square_raw_correct ((vals.val.getD i.val default).val.getD 0 default)
            obtain ⟨s1, hs1, cs1, es1⟩ := square_raw_correct ((vals.val.getD i.val default).val.getD 1 default)
            obtain ⟨m7, hm7, cm7, em7⟩ := mul7_raw_correct s1
            obtain ⟨norm, hnorm, cnorm, enorm⟩ := sub_raw_correct s0 m7 cs0 cm7
            have enorm' : (norm.val : FGL) = nrm i.val := by rw [enorm, em7, es0, es1]; dsimp only [nrm, c2]; ring
            obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i (Array.make 2#usize [acc, norm]) (by omega)
            obtain ⟨acc1, hmul, hacc1_c, hacc1_v⟩ := mul_raw_correct acc norm
            have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
              add_usize_val (L := n) (by change i.val + 1 ≤ n.val; rw [hn]; omega)
            unfold goldilocks.GoldilocksExt2.batch_inv_loop0.body
            simp only [hi, ↓reduceIte, slice_idx_ok vals i hiN, ix2_0, ix2_1, hs0, hs1, hm7, hnorm, hupd, hmul, lift, bind_ok]
            refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hsc', List.length_set]; exact hsl,
              hacc1_c, by rw [hacc1_v, vacc, enorm', his, Finset.prod_range_succ], ?_⟩
            intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              exact ⟨by rw [c2_0]; exact vacc, by rw [c2_1]; exact enorm'⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]
              exact hpref m (by omega))
          (by
            rintro ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hni : ¬ i < Slice.len vals := by change ¬ i.val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; omega
            have heq : i.val = N := by omega
            unfold goldilocks.GoldilocksExt2.batch_inv_loop0.body
            simp only [hni, ↓reduceIte]
            exact ⟨(sc, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩)
          N (sc1, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, hsc1_len, pGL_gt1, by simp, fun m hm => by change m < 0 at hm; omega⟩
      simp only [hl0, Std.bind_tc_ok, bind_ok, uncurry_pair]
      have hzero_iff : acc.val = 0 ↔ ∃ i < N, absE2 (vals.val.getD i default) = 0 := by
        constructor
        · intro hz
          have hF : (∏ m ∈ Finset.range N, nrm m) = 0 := by rw [← vacc, hz, Nat.cast_zero]
          obtain ⟨k, hk, hkf⟩ := prod_eq_zero_iffGL.mp hF
          exact ⟨k, hk, (embed2_eq_zero_iff _ _).mpr ((norm2_eq_zero_iff _ _).mp hkf)⟩
        · rintro ⟨k, hk, hkz⟩
          have hF : (acc.val : FGL) = 0 := by
            rw [vacc]; exact prod_eq_zero_iffGL.mpr ⟨k, hk, (norm2_eq_zero_iff _ _).mpr ((embed2_eq_zero_iff _ _).mp hkz)⟩
          exact val_zeroGL hacc hF
      by_cases haz : acc.val = 0
      · rw [(try_inv_correct acc hacc).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        exact ⟨false, vals, bk sc2, rfl, ⟨(fun h => by cases h), (by rintro (he | ⟨_, hall⟩); exact absurd he h0; exact absurd hkz (hall k hk))⟩,
          fun _ => rfl, fun h => by cases h⟩
      · obtain ⟨v, ev, bv, vv, -⟩ := (try_inv_correct acc hacc).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, absE2 (vals.val.getD i default) ≠ 0 := fun i hi hiz => haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice goldilocks.GoldilocksExt2 × U64 × Usize) → Prop := fun k s =>
          let (vs, inv, j) := s
          j.val = k ∧ j.val ≤ N ∧ vs.val.length = N ∧
          (inv.val : FGL) * (∏ m ∈ Finset.range j.val, nrm m) = 1 ∧
          (∀ m < j.val, vs.val.getD m default = vals.val.getD m default) ∧
          (∀ m, j.val ≤ m → m < N → CanonE2 (vs.val.getD m default) ∧
            absE2 (vs.val.getD m default) * absE2 (vals.val.getD m default) = 1)
        let P1 : Slice goldilocks.GoldilocksExt2 → Prop := fun vs =>
          vs.val.length = N ∧ ∀ m < N, CanonE2 (vs.val.getD m default) ∧
            absE2 (vs.val.getD m default) * absE2 (vals.val.getD m default) = 1
        obtain ⟨vals1, hl1, hv1_len, hv1_inv⟩ :=
          loop_spec (fun (vs, inv, j) => goldilocks.GoldilocksExt2.batch_inv_loop1.body sc2 vs inv j) I1 P1
            (by
              rintro k ⟨vs, inv, j⟩ ⟨hj, hle, hvsl, vinv, hlo, hhi⟩
              have hpos : j > 0#usize := by change 0 < j.val; omega
              have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = k := by
                rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = k; omega
              have hkN : k < N := by omega
              have hcur_eq : vs.val.getD k default = vals.val.getD k default := hlo k (by omega)
              obtain ⟨vp0, vp1⟩ := hpref k hkN
              obtain ⟨invk, hinvk, _, vinvk⟩ := mul_raw_correct ((sc2.val.getD k default).val.getD 0 default) inv
              obtain ⟨inv_next, hinvn, _, vinvn⟩ := mul_raw_correct inv ((sc2.val.getD k default).val.getD 1 default)
              obtain ⟨r0, hr0, cr0, er0⟩ := mul_raw_correct ((vs.val.getD k default).val.getD 0 default) invk
              obtain ⟨na1, hna1, _, ena1⟩ := neg_raw_correct ((vs.val.getD k default).val.getD 1 default) (by rw [hcur_eq]; exact hv k hkN 1 (by decide))
              obtain ⟨r1, hr1, cr1, er1⟩ := mul_raw_correct na1 invk
              obtain ⟨vs', hupd, hvs'⟩ := slice_update_ok vs (core.num.Usize.wrapping_sub j 1#usize) (Array.make 2#usize [r0, r1]) (by rw [hj1]; omega)
              unfold goldilocks.GoldilocksExt2.batch_inv_loop1.body
              simp only [hpos, ↓reduceIte, lift, bind_ok,
                slice_idx_k sc2 (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                slice_idx_k vs (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                ix2_0, ix2_1, hinvk, hinvn, hr0, hna1, hr1, hupd]
              have hprod_step : (∏ m ∈ Finset.range (k + 1), nrm m) = (∏ m ∈ Finset.range k, nrm m) * nrm k :=
                Finset.prod_range_succ _ k
              rw [hj, hprod_step] at vinv
              refine ⟨_, rfl, hj1, by omega, by rw [hvs', List.length_set]; exact hvsl, ?_, ?_, ?_⟩
              · rw [hj1, vinvn]; change (inv.val : FGL) * (c2 (sc2.val.getD k default) 1 : FGL) * _ = 1
                rw [vp1]; linear_combination vinv
              · intro m hm; rw [hj1] at hm; rw [hvs', hj1]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ m by omega)]
                exact hlo m (by omega)
              · intro m hm hlt; rw [hj1] at hm; rw [hvs', hj1]
                by_cases hmk : m = k
                · subst m
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                  refine ⟨make2_spec r0 r1 cr0 cr1, ?_⟩
                  have hinvk_nrm : (invk.val : FGL) * nrm k = 1 := by
                    rw [vinvk]; change (c2 (sc2.val.getD k default) 0 : FGL) * (inv.val : FGL) * nrm k = 1
                    rw [vp0]; linear_combination vinv
                  unfold absE2
                  rw [c2_0, c2_1, er0, er1, ena1, hcur_eq, ← embed2_mul]
                  have h0' : (c2 (vals.val.getD k default) 0 : FGL) * (invk.val : FGL) * (c2 (vals.val.getD k default) 0 : FGL) +
                      7 * (-(c2 (vals.val.getD k default) 1 : FGL) * (invk.val : FGL) * (c2 (vals.val.getD k default) 1 : FGL)) = 1 := by
                    dsimp only [nrm] at hinvk_nrm; linear_combination hinvk_nrm
                  have h1' : (c2 (vals.val.getD k default) 0 : FGL) * (invk.val : FGL) * (c2 (vals.val.getD k default) 1 : FGL) +
                      -(c2 (vals.val.getD k default) 1 : FGL) * (invk.val : FGL) * (c2 (vals.val.getD k default) 0 : FGL) = 0 := by ring
                  change embed2 _ _ = 1
                  rw [h0', h1']; simp [embed2]
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk)]
                  exact hhi m (by omega) hlt)
            (by
              rintro ⟨vs, inv, j⟩ ⟨hj, _, hvsl, _, _, hhi⟩
              have hnpos : ¬ (j > 0#usize) := by change ¬ 0 < j.val; omega
              unfold goldilocks.GoldilocksExt2.batch_inv_loop1.body
              simp only [hnpos, ↓reduceIte]
              exact ⟨vs, rfl, hvsl, fun m hm => hhi m (by omega) hm⟩)
            N (vals, v, Slice.len vals)
            ⟨by simp [N], by simp [N], rfl, by simp only [Slice.len_val, Slice.length]; rw [← vacc, mul_comm]; exact vv,
              fun _ _ => rfl, fun m hm hlt => by simp only [Slice.len_val, Slice.length] at hm; omega⟩
        simp only [hl1, bind_ok]
        exact ⟨true, vals1, bk sc2, rfl, ⟨fun _ => Or.inr ⟨by omega, hall_nz⟩, fun _ => rfl⟩,
          (fun h => by cases h), fun _ => ⟨hv1_len, hv1_inv⟩⟩

/-- **`GoldilocksExt2::batch_inv_into`**: writes inverses of `xs` into `out`, returning `true` iff
`out.len = xs.len` and every entry of `xs` is nonzero. -/
theorem ext2_batch_inv_into_correct (xs out : Slice goldilocks.GoldilocksExt2)
    (hxs : ∀ i < xs.val.length, CanonE2 (xs.val.getD i default)) :
    ∃ (okb : Bool) (out' : Slice goldilocks.GoldilocksExt2),
      goldilocks.GoldilocksExt2.batch_inv_into xs out = .ok (okb, out') ∧
      (okb = true ↔ out.val.length = xs.val.length ∧
        ∀ i < xs.val.length, absE2 (xs.val.getD i default) ≠ 0) ∧
      (okb = true → out'.val.length = xs.val.length ∧
        ∀ i < xs.val.length, CanonE2 (out'.val.getD i default) ∧
          absE2 (out'.val.getD i default) * absE2 (xs.val.getD i default) = 1) := by
  let N := xs.val.length
  let n : Usize := Slice.len xs
  have hn : n.val = N := by simp [n, N]
  let nrm : ℕ → FGL := fun m =>
    (c2 (xs.val.getD m default) 0 : FGL) ^ 2 - 7 * (c2 (xs.val.getD m default) 1 : FGL) ^ 2
  unfold goldilocks.GoldilocksExt2.batch_inv_into goldilocks.GoldilocksExt2.batch_inv_into_loop0
    goldilocks.GoldilocksExt2.batch_inv_into_loop1
  by_cases hne_len : (Slice.len out != Slice.len xs) = true
  · have hneq : out.val.length ≠ N := by
      intro e; exact bne_iff_ne.mp hne_len (UScalar.eq_of_val_eq (by simpa [Slice.len_val, Slice.length, N] using e))
    simp only [hne_len, ↓reduceIte]
    exact ⟨false, out, rfl, ⟨(fun h => by cases h), fun h => absurd h.1 hneq⟩, (fun h => by cases h)⟩
  · have heq_len : out.val.length = N := by
      have h : Slice.len out = Slice.len xs := by by_contra h'; exact hne_len (bne_iff_ne.mpr h')
      have hv := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length, N] using hv
    simp only [hne_len, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : N = 0
    · have hn0 : n = 0#usize := UScalar.eq_of_val_eq (by rw [hn, h0]; rfl)
      simp only [show Slice.len xs = 0#usize from hn0, ↓reduceIte]
      exact ⟨true, out, rfl, ⟨fun _ => ⟨heq_len, fun i hi => by omega⟩, fun _ => rfl⟩,
        fun _ => ⟨heq_len, fun i hi => by omega⟩⟩
    · have hn0 : ¬ (Slice.len xs = 0#usize) := fun h =>
        h0 (by have := congrArg UScalar.val h; simp only [Slice.len_val, Slice.length] at this; exact this)
      simp only [hn0, ↓reduceIte]
      let I0 : ℕ → (Slice goldilocks.GoldilocksExt2 × U64 × Usize) → Prop := fun k s =>
        let (os, acc, i) := s
        i.val ≤ N ∧ k = N - i.val ∧ os.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range i.val, nrm m ∧
        ∀ m < i.val, (c2 (os.val.getD m default) 0 : FGL) = ∏ t ∈ Finset.range m, nrm t ∧
          (c2 (os.val.getD m default) 1 : FGL) = nrm m
      let P0 : (Slice goldilocks.GoldilocksExt2 × U64) → Prop := fun s =>
        let (os, acc) := s
        os.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range N, nrm m ∧
        ∀ m < N, (c2 (os.val.getD m default) 0 : FGL) = ∏ t ∈ Finset.range m, nrm t ∧
          (c2 (os.val.getD m default) 1 : FGL) = nrm m
      obtain ⟨⟨out1, acc⟩, hl0, hout1_len, hacc, vacc, hpref⟩ :=
        loop_spec (fun (os, acc, i) => goldilocks.GoldilocksExt2.batch_inv_into_loop0.body xs (Slice.len xs) os acc i) I0 P0
          (by
            rintro k ⟨os, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hi : i < Slice.len xs := by change i.val < (Slice.len xs).val; simp only [Slice.len_val, Slice.length]; omega
            have hiN : i.val < N := by omega
            obtain ⟨s0, hs0, cs0, es0⟩ := square_raw_correct ((xs.val.getD i.val default).val.getD 0 default)
            obtain ⟨s1, hs1, cs1, es1⟩ := square_raw_correct ((xs.val.getD i.val default).val.getD 1 default)
            obtain ⟨m7, hm7, cm7, em7⟩ := mul7_raw_correct s1
            obtain ⟨norm, hnorm, cnorm, enorm⟩ := sub_raw_correct s0 m7 cs0 cm7
            have enorm' : (norm.val : FGL) = nrm i.val := by rw [enorm, em7, es0, es1]; dsimp only [nrm, c2]; ring
            obtain ⟨os', hupd, hos'⟩ := slice_update_ok os i (Array.make 2#usize [acc, norm]) (by omega)
            obtain ⟨acc1, hmul, hacc1_c, hacc1_v⟩ := mul_raw_correct acc norm
            have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
              add_usize_val (L := n) (by change i.val + 1 ≤ n.val; rw [hn]; omega)
            unfold goldilocks.GoldilocksExt2.batch_inv_into_loop0.body
            simp only [hi, ↓reduceIte, slice_idx_ok xs i hiN, ix2_0, ix2_1, hs0, hs1, hm7, hnorm, hupd, hmul, lift, bind_ok]
            refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hos', List.length_set]; exact hsl,
              hacc1_c, by rw [hacc1_v, vacc, enorm', his, Finset.prod_range_succ], ?_⟩
            intro m hm; rw [his] at hm; rw [hos']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              exact ⟨by rw [c2_0]; exact vacc, by rw [c2_1]; exact enorm'⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]
              exact hpref m (by omega))
          (by
            rintro ⟨os, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hni : ¬ i < Slice.len xs := by change ¬ i.val < (Slice.len xs).val; simp only [Slice.len_val, Slice.length]; omega
            have heq : i.val = N := by omega
            unfold goldilocks.GoldilocksExt2.batch_inv_into_loop0.body
            simp only [hni, ↓reduceIte]
            exact ⟨(os, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩)
          N (out, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, heq_len, pGL_gt1, by simp, fun m hm => by change m < 0 at hm; omega⟩
      simp only [hl0, Std.bind_tc_ok, bind_ok, uncurry_pair]
      have hzero_iff : acc.val = 0 ↔ ∃ i < N, absE2 (xs.val.getD i default) = 0 := by
        constructor
        · intro hz
          have hF : (∏ m ∈ Finset.range N, nrm m) = 0 := by rw [← vacc, hz, Nat.cast_zero]
          obtain ⟨k, hk, hkf⟩ := prod_eq_zero_iffGL.mp hF
          exact ⟨k, hk, (embed2_eq_zero_iff _ _).mpr ((norm2_eq_zero_iff _ _).mp hkf)⟩
        · rintro ⟨k, hk, hkz⟩
          have hF : (acc.val : FGL) = 0 := by
            rw [vacc]; exact prod_eq_zero_iffGL.mpr ⟨k, hk, (norm2_eq_zero_iff _ _).mpr ((embed2_eq_zero_iff _ _).mp hkz)⟩
          exact val_zeroGL hacc hF
      by_cases haz : acc.val = 0
      · rw [(try_inv_correct acc hacc).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        exact ⟨false, out1, rfl, ⟨(fun h => by cases h), fun h => absurd hkz (h.2 k hk)⟩, (fun h => by cases h)⟩
      · obtain ⟨v, ev, bv, vv, -⟩ := (try_inv_correct acc hacc).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, absE2 (xs.val.getD i default) ≠ 0 := fun i hi hiz => haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice goldilocks.GoldilocksExt2 × U64 × Usize) → Prop := fun k s =>
          let (os, inv, j) := s
          j.val = k ∧ j.val ≤ N ∧ os.val.length = N ∧
          (inv.val : FGL) * (∏ m ∈ Finset.range j.val, nrm m) = 1 ∧
          (∀ m < j.val, (c2 (os.val.getD m default) 0 : FGL) = ∏ t ∈ Finset.range m, nrm t ∧
            (c2 (os.val.getD m default) 1 : FGL) = nrm m) ∧
          (∀ m, j.val ≤ m → m < N → CanonE2 (os.val.getD m default) ∧
            absE2 (os.val.getD m default) * absE2 (xs.val.getD m default) = 1)
        let P1 : Slice goldilocks.GoldilocksExt2 → Prop := fun os =>
          os.val.length = N ∧ ∀ m < N, CanonE2 (os.val.getD m default) ∧
            absE2 (os.val.getD m default) * absE2 (xs.val.getD m default) = 1
        obtain ⟨out2, hl1, hout2_len, hout2_inv⟩ :=
          loop_spec (fun (os, inv, j) => goldilocks.GoldilocksExt2.batch_inv_into_loop1.body xs os inv j) I1 P1
            (by
              rintro k ⟨os, inv, j⟩ ⟨hj, hle, hosl, vinv, hlo, hhi⟩
              have hpos : j > 0#usize := by change 0 < j.val; omega
              have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = k := by
                rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = k; omega
              have hkN : k < N := by omega
              obtain ⟨vp0, vp1⟩ := hlo k (by omega)
              obtain ⟨invk, hinvk, _, vinvk⟩ := mul_raw_correct ((os.val.getD k default).val.getD 0 default) inv
              obtain ⟨inv_next, hinvn, _, vinvn⟩ := mul_raw_correct inv ((os.val.getD k default).val.getD 1 default)
              obtain ⟨r0, hr0, cr0, er0⟩ := mul_raw_correct ((xs.val.getD k default).val.getD 0 default) invk
              obtain ⟨na1, hna1, _, ena1⟩ := neg_raw_correct ((xs.val.getD k default).val.getD 1 default) (hxs k hkN 1 (by decide))
              obtain ⟨r1, hr1, cr1, er1⟩ := mul_raw_correct na1 invk
              obtain ⟨os', hupd, hos'⟩ := slice_update_ok os (core.num.Usize.wrapping_sub j 1#usize) (Array.make 2#usize [r0, r1]) (by rw [hj1]; omega)
              unfold goldilocks.GoldilocksExt2.batch_inv_into_loop1.body
              simp only [hpos, ↓reduceIte, lift, bind_ok,
                slice_idx_k os (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                slice_idx_k xs (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                ix2_0, ix2_1, hinvk, hinvn, hr0, hna1, hr1, hupd]
              have hprod_step : (∏ m ∈ Finset.range (k + 1), nrm m) = (∏ m ∈ Finset.range k, nrm m) * nrm k :=
                Finset.prod_range_succ _ k
              rw [hj, hprod_step] at vinv
              refine ⟨_, rfl, hj1, by omega, by rw [hos', List.length_set]; exact hosl, ?_, ?_, ?_⟩
              · rw [hj1, vinvn]; change (inv.val : FGL) * (c2 (os.val.getD k default) 1 : FGL) * _ = 1
                rw [vp1]; linear_combination vinv
              · intro m hm; rw [hj1] at hm; rw [hos', hj1]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ m by omega)]
                exact hlo m (by omega)
              · intro m hm hlt; rw [hj1] at hm; rw [hos', hj1]
                by_cases hmk : m = k
                · subst m
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                  refine ⟨make2_spec r0 r1 cr0 cr1, ?_⟩
                  have hinvk_nrm : (invk.val : FGL) * nrm k = 1 := by
                    rw [vinvk]; change (c2 (os.val.getD k default) 0 : FGL) * (inv.val : FGL) * nrm k = 1
                    rw [vp0]; linear_combination vinv
                  unfold absE2
                  rw [c2_0, c2_1, er0, er1, ena1, ← embed2_mul]
                  have h0' : (c2 (xs.val.getD k default) 0 : FGL) * (invk.val : FGL) * (c2 (xs.val.getD k default) 0 : FGL) +
                      7 * (-(c2 (xs.val.getD k default) 1 : FGL) * (invk.val : FGL) * (c2 (xs.val.getD k default) 1 : FGL)) = 1 := by
                    dsimp only [nrm] at hinvk_nrm; linear_combination hinvk_nrm
                  have h1' : (c2 (xs.val.getD k default) 0 : FGL) * (invk.val : FGL) * (c2 (xs.val.getD k default) 1 : FGL) +
                      -(c2 (xs.val.getD k default) 1 : FGL) * (invk.val : FGL) * (c2 (xs.val.getD k default) 0 : FGL) = 0 := by ring
                  change embed2 _ _ = 1
                  rw [h0', h1']; simp [embed2]
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk)]
                  exact hhi m (by omega) hlt)
            (by
              rintro ⟨os, inv, j⟩ ⟨hj, _, hosl, _, _, hhi⟩
              have hnpos : ¬ (j > 0#usize) := by change ¬ 0 < j.val; omega
              unfold goldilocks.GoldilocksExt2.batch_inv_into_loop1.body
              simp only [hnpos, ↓reduceIte]
              exact ⟨os, rfl, hosl, fun m hm => hhi m (by omega) hm⟩)
            N (out1, v, Slice.len xs)
            ⟨by simp [N], by simp [N], hout1_len, by simp only [Slice.len_val, Slice.length]; rw [← vacc, mul_comm]; exact vv,
              fun m hm => hpref m (by simp only [Slice.len_val, Slice.length] at hm; exact hm),
              fun m hm hlt => by simp only [Slice.len_val, Slice.length] at hm; omega⟩
        simp only [hl1, bind_ok]
        exact ⟨true, out2, rfl, ⟨fun _ => ⟨heq_len, hall_nz⟩, fun _ => rfl⟩,
          fun _ => ⟨hout2_len, hout2_inv⟩⟩

/-- **`GoldilocksExt2::batch_inv_vartime`**: Montgomery batch inversion over `EGL2` via base-field norms. -/
theorem ext2_batch_inv_vartime_correct (vals scratch : Slice goldilocks.GoldilocksExt2)
    (hv : ∀ i < vals.val.length, CanonE2 (vals.val.getD i default)) :
    ∃ (okb : Bool) (vals' scratch' : Slice goldilocks.GoldilocksExt2),
      goldilocks.GoldilocksExt2.batch_inv_vartime vals scratch = .ok (okb, vals', scratch') ∧
      (okb = true ↔ vals.val.length = 0 ∨
        (vals.val.length ≤ scratch.val.length ∧ ∀ i < vals.val.length, absE2 (vals.val.getD i default) ≠ 0)) ∧
      (okb = false → vals' = vals) ∧
      (okb = true → vals'.val.length = vals.val.length ∧
        ∀ i < vals.val.length, CanonE2 (vals'.val.getD i default) ∧
          absE2 (vals'.val.getD i default) * absE2 (vals.val.getD i default) = 1) := by
  let N := vals.val.length
  let n : Usize := Slice.len vals
  have hn : n.val = N := by simp [n, N]
  let nrm : ℕ → FGL := fun m =>
    (c2 (vals.val.getD m default) 0 : FGL) ^ 2 - 7 * (c2 (vals.val.getD m default) 1 : FGL) ^ 2
  unfold goldilocks.GoldilocksExt2.batch_inv_vartime goldilocks.GoldilocksExt2.batch_inv_vartime_loop0 goldilocks.GoldilocksExt2.batch_inv_vartime_loop1
  by_cases h0 : N = 0
  · have hn0 : n = 0#usize := UScalar.eq_of_val_eq (by rw [hn, h0]; rfl)
    simp only [show Slice.len vals = 0#usize from hn0, ↓reduceIte]
    exact ⟨true, vals, scratch, rfl, ⟨fun _ => Or.inl h0, fun _ => rfl⟩, (fun h => by cases h), fun _ => ⟨rfl, fun i hi => by omega⟩⟩
  · have hn0 : ¬ (Slice.len vals = 0#usize) := fun h => h0 (by have := congrArg UScalar.val h; simp only [Slice.len_val, Slice.length] at this; exact this)
    simp only [hn0, ↓reduceIte]
    by_cases hsc : scratch.val.length < N
    · have hsc' : Slice.len scratch < Slice.len vals := by
        change (Slice.len scratch).val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; exact hsc
      simp only [hsc', ↓reduceIte]
      exact ⟨false, vals, scratch, rfl, ⟨(fun h => by cases h), (by rintro (he | ⟨hle, _⟩) <;> omega)⟩,
        fun _ => rfl, fun h => by cases h⟩
    · have hsc' : ¬ (Slice.len scratch < Slice.len vals) := by
        intro h; change (Slice.len scratch).val < (Slice.len vals).val at h
        simp only [Slice.len_val, Slice.length] at h; omega
      simp only [hsc', ↓reduceIte]
      obtain ⟨sc1, bk, hmut, hsc1_val⟩ := slice_index_mut_take_ok scratch (Slice.len vals) (by simp only [Slice.len_val, Slice.length]; omega)
      have hsc1_len : sc1.val.length = N := by rw [hsc1_val, List.length_take]; simp only [Slice.len_val, Slice.length]; omega
      simp only [hmut, bind_ok]
      let I0 : ℕ → (Slice goldilocks.GoldilocksExt2 × U64 × Usize) → Prop := fun k s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ k = N - i.val ∧ sc.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range i.val, nrm m ∧
        ∀ m < i.val, (c2 (sc.val.getD m default) 0 : FGL) = ∏ t ∈ Finset.range m, nrm t ∧
          (c2 (sc.val.getD m default) 1 : FGL) = nrm m
      let P0 : (Slice goldilocks.GoldilocksExt2 × U64) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ acc.val < pGL ∧
        (acc.val : FGL) = ∏ m ∈ Finset.range N, nrm m ∧
        ∀ m < N, (c2 (sc.val.getD m default) 0 : FGL) = ∏ t ∈ Finset.range m, nrm t ∧
          (c2 (sc.val.getD m default) 1 : FGL) = nrm m
      obtain ⟨⟨sc2, acc⟩, hl0, hsc2_len, hacc, vacc, hpref⟩ :=
        loop_spec (fun (sc, acc, i) => goldilocks.GoldilocksExt2.batch_inv_vartime_loop0.body vals (Slice.len vals) sc acc i) I0 P0
          (by
            rintro k ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hi : i < Slice.len vals := by change i.val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; omega
            have hiN : i.val < N := by omega
            obtain ⟨s0, hs0, cs0, es0⟩ := square_raw_correct ((vals.val.getD i.val default).val.getD 0 default)
            obtain ⟨s1, hs1, cs1, es1⟩ := square_raw_correct ((vals.val.getD i.val default).val.getD 1 default)
            obtain ⟨m7, hm7, cm7, em7⟩ := mul7_raw_correct s1
            obtain ⟨norm, hnorm, cnorm, enorm⟩ := sub_raw_correct s0 m7 cs0 cm7
            have enorm' : (norm.val : FGL) = nrm i.val := by rw [enorm, em7, es0, es1]; dsimp only [nrm, c2]; ring
            obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i (Array.make 2#usize [acc, norm]) (by omega)
            obtain ⟨acc1, hmul, hacc1_c, hacc1_v⟩ := mul_raw_correct acc norm
            have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
              add_usize_val (L := n) (by change i.val + 1 ≤ n.val; rw [hn]; omega)
            unfold goldilocks.GoldilocksExt2.batch_inv_vartime_loop0.body
            simp only [hi, ↓reduceIte, slice_idx_ok vals i hiN, ix2_0, ix2_1, hs0, hs1, hm7, hnorm, hupd, hmul, lift, bind_ok]
            refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hsc', List.length_set]; exact hsl,
              hacc1_c, by rw [hacc1_v, vacc, enorm', his, Finset.prod_range_succ], ?_⟩
            intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              exact ⟨by rw [c2_0]; exact vacc, by rw [c2_1]; exact enorm'⟩
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]
              exact hpref m (by omega))
          (by
            rintro ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hni : ¬ i < Slice.len vals := by change ¬ i.val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; omega
            have heq : i.val = N := by omega
            unfold goldilocks.GoldilocksExt2.batch_inv_vartime_loop0.body
            simp only [hni, ↓reduceIte]
            exact ⟨(sc, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩)
          N (sc1, 1#u64, 0#usize)
          ⟨Nat.zero_le _, by simp, hsc1_len, pGL_gt1, by simp, fun m hm => by change m < 0 at hm; omega⟩
      simp only [hl0, Std.bind_tc_ok, bind_ok, uncurry_pair]
      have hzero_iff : acc.val = 0 ↔ ∃ i < N, absE2 (vals.val.getD i default) = 0 := by
        constructor
        · intro hz
          have hF : (∏ m ∈ Finset.range N, nrm m) = 0 := by rw [← vacc, hz, Nat.cast_zero]
          obtain ⟨k, hk, hkf⟩ := prod_eq_zero_iffGL.mp hF
          exact ⟨k, hk, (embed2_eq_zero_iff _ _).mpr ((norm2_eq_zero_iff _ _).mp hkf)⟩
        · rintro ⟨k, hk, hkz⟩
          have hF : (acc.val : FGL) = 0 := by
            rw [vacc]; exact prod_eq_zero_iffGL.mpr ⟨k, hk, (norm2_eq_zero_iff _ _).mpr ((embed2_eq_zero_iff _ _).mp hkz)⟩
          exact val_zeroGL hacc hF
      by_cases haz : acc.val = 0
      · rw [(try_inv_vartime_correct acc hacc).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        exact ⟨false, vals, bk sc2, rfl, ⟨(fun h => by cases h), (by rintro (he | ⟨_, hall⟩); exact absurd he h0; exact absurd hkz (hall k hk))⟩,
          fun _ => rfl, fun h => by cases h⟩
      · obtain ⟨v, ev, bv, vv, -⟩ := (try_inv_vartime_correct acc hacc).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, absE2 (vals.val.getD i default) ≠ 0 := fun i hi hiz => haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice goldilocks.GoldilocksExt2 × U64 × Usize) → Prop := fun k s =>
          let (vs, inv, j) := s
          j.val = k ∧ j.val ≤ N ∧ vs.val.length = N ∧
          (inv.val : FGL) * (∏ m ∈ Finset.range j.val, nrm m) = 1 ∧
          (∀ m < j.val, vs.val.getD m default = vals.val.getD m default) ∧
          (∀ m, j.val ≤ m → m < N → CanonE2 (vs.val.getD m default) ∧
            absE2 (vs.val.getD m default) * absE2 (vals.val.getD m default) = 1)
        let P1 : Slice goldilocks.GoldilocksExt2 → Prop := fun vs =>
          vs.val.length = N ∧ ∀ m < N, CanonE2 (vs.val.getD m default) ∧
            absE2 (vs.val.getD m default) * absE2 (vals.val.getD m default) = 1
        obtain ⟨vals1, hl1, hv1_len, hv1_inv⟩ :=
          loop_spec (fun (vs, inv, j) => goldilocks.GoldilocksExt2.batch_inv_vartime_loop1.body sc2 vs inv j) I1 P1
            (by
              rintro k ⟨vs, inv, j⟩ ⟨hj, hle, hvsl, vinv, hlo, hhi⟩
              have hpos : j > 0#usize := by change 0 < j.val; omega
              have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = k := by
                rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = k; omega
              have hkN : k < N := by omega
              have hcur_eq : vs.val.getD k default = vals.val.getD k default := hlo k (by omega)
              obtain ⟨vp0, vp1⟩ := hpref k hkN
              obtain ⟨invk, hinvk, _, vinvk⟩ := mul_raw_correct ((sc2.val.getD k default).val.getD 0 default) inv
              obtain ⟨inv_next, hinvn, _, vinvn⟩ := mul_raw_correct inv ((sc2.val.getD k default).val.getD 1 default)
              obtain ⟨r0, hr0, cr0, er0⟩ := mul_raw_correct ((vs.val.getD k default).val.getD 0 default) invk
              obtain ⟨na1, hna1, _, ena1⟩ := neg_raw_correct ((vs.val.getD k default).val.getD 1 default) (by rw [hcur_eq]; exact hv k hkN 1 (by decide))
              obtain ⟨r1, hr1, cr1, er1⟩ := mul_raw_correct na1 invk
              obtain ⟨vs', hupd, hvs'⟩ := slice_update_ok vs (core.num.Usize.wrapping_sub j 1#usize) (Array.make 2#usize [r0, r1]) (by rw [hj1]; omega)
              unfold goldilocks.GoldilocksExt2.batch_inv_vartime_loop1.body
              simp only [hpos, ↓reduceIte, lift, bind_ok,
                slice_idx_k sc2 (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                slice_idx_k vs (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                ix2_0, ix2_1, hinvk, hinvn, hr0, hna1, hr1, hupd]
              have hprod_step : (∏ m ∈ Finset.range (k + 1), nrm m) = (∏ m ∈ Finset.range k, nrm m) * nrm k :=
                Finset.prod_range_succ _ k
              rw [hj, hprod_step] at vinv
              refine ⟨_, rfl, hj1, by omega, by rw [hvs', List.length_set]; exact hvsl, ?_, ?_, ?_⟩
              · rw [hj1, vinvn]; change (inv.val : FGL) * (c2 (sc2.val.getD k default) 1 : FGL) * _ = 1
                rw [vp1]; linear_combination vinv
              · intro m hm; rw [hj1] at hm; rw [hvs', hj1]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ m by omega)]
                exact hlo m (by omega)
              · intro m hm hlt; rw [hj1] at hm; rw [hvs', hj1]
                by_cases hmk : m = k
                · subst m
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                  refine ⟨make2_spec r0 r1 cr0 cr1, ?_⟩
                  have hinvk_nrm : (invk.val : FGL) * nrm k = 1 := by
                    rw [vinvk]; change (c2 (sc2.val.getD k default) 0 : FGL) * (inv.val : FGL) * nrm k = 1
                    rw [vp0]; linear_combination vinv
                  unfold absE2
                  rw [c2_0, c2_1, er0, er1, ena1, hcur_eq, ← embed2_mul]
                  have h0' : (c2 (vals.val.getD k default) 0 : FGL) * (invk.val : FGL) * (c2 (vals.val.getD k default) 0 : FGL) +
                      7 * (-(c2 (vals.val.getD k default) 1 : FGL) * (invk.val : FGL) * (c2 (vals.val.getD k default) 1 : FGL)) = 1 := by
                    dsimp only [nrm] at hinvk_nrm; linear_combination hinvk_nrm
                  have h1' : (c2 (vals.val.getD k default) 0 : FGL) * (invk.val : FGL) * (c2 (vals.val.getD k default) 1 : FGL) +
                      -(c2 (vals.val.getD k default) 1 : FGL) * (invk.val : FGL) * (c2 (vals.val.getD k default) 0 : FGL) = 0 := by ring
                  change embed2 _ _ = 1
                  rw [h0', h1']; simp [embed2]
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk)]
                  exact hhi m (by omega) hlt)
            (by
              rintro ⟨vs, inv, j⟩ ⟨hj, _, hvsl, _, _, hhi⟩
              have hnpos : ¬ (j > 0#usize) := by change ¬ 0 < j.val; omega
              unfold goldilocks.GoldilocksExt2.batch_inv_vartime_loop1.body
              simp only [hnpos, ↓reduceIte]
              exact ⟨vs, rfl, hvsl, fun m hm => hhi m (by omega) hm⟩)
            N (vals, v, Slice.len vals)
            ⟨by simp [N], by simp [N], rfl, by simp only [Slice.len_val, Slice.length]; rw [← vacc, mul_comm]; exact vv,
              fun _ _ => rfl, fun m hm hlt => by simp only [Slice.len_val, Slice.length] at hm; omega⟩
        simp only [hl1, bind_ok]
        exact ⟨true, vals1, bk sc2, rfl, ⟨fun _ => Or.inr ⟨by omega, hall_nz⟩, fun _ => rfl⟩,
          (fun h => by cases h), fun _ => ⟨hv1_len, hv1_inv⟩⟩

/-- Mathematical polynomial evaluation `∑_{j < n} coeffs[j] * x^j` in `EGL2`. -/
noncomputable def polyEvalE2 (coeffs : Slice goldilocks.GoldilocksExt2) (x : EGL2) : EGL2 :=
  ∑ j ∈ Finset.range coeffs.val.length, absE2 (coeffs.val.getD j default) * x ^ j

/-- **`GoldilocksExt2::eval_poly`** evaluates `∑ coeffs[j] * x^j` in `EGL2` via Horner's method. -/
theorem ext2_eval_poly_correct (coeffs : Slice goldilocks.GoldilocksExt2) (x : goldilocks.GoldilocksExt2)
    (hc : ∀ i < coeffs.val.length, CanonE2 (coeffs.val.getD i default)) (hx : CanonE2 x) :
    ∃ r, goldilocks.GoldilocksExt2.eval_poly coeffs x = .ok r ∧ CanonE2 r ∧
      absE2 r = polyEvalE2 coeffs (absE2 x) := by
  unfold goldilocks.GoldilocksExt2.eval_poly goldilocks.GoldilocksExt2.eval_poly_loop
  let I : ℕ → (goldilocks.GoldilocksExt2 × Usize) → Prop := fun k s =>
    let (acc, i) := s
    i.val = k ∧ k ≤ coeffs.val.length ∧ CanonE2 acc ∧
    absE2 acc * (absE2 x) ^ k + (∑ j ∈ Finset.range k, absE2 (coeffs.val.getD j default) * (absE2 x) ^ j) =
      polyEvalE2 coeffs (absE2 x)
  let P : goldilocks.GoldilocksExt2 → Prop := fun r => CanonE2 r ∧ absE2 r = polyEvalE2 coeffs (absE2 x)
  refine loop_spec (fun (acc, i) => goldilocks.GoldilocksExt2.eval_poly_loop.body coeffs x acc i) I P ?_ ?_
    coeffs.val.length (goldilocks.GoldilocksExt2.ZERO, Slice.len coeffs)
    ⟨by simp, le_refl _, ext2_zero_correct.1, by rw [ext2_zero_correct.2, zero_mul, zero_add]; rfl⟩
  · rintro k ⟨acc, i⟩ ⟨hi, hle, hacc, vacc⟩
    have hpos : i > 0#usize := by change 0 < i.val; omega
    have hi1 : (core.num.Usize.wrapping_sub i 1#usize).val = k := by
      rw [sub_usize_val (by change 1 ≤ i.val; omega)]; change i.val - 1 = k; omega
    obtain ⟨m, hm, cm, vm⟩ := ext2_mul_correct acc x hacc hx
    obtain ⟨acc1, ha1, ca1, -, va1⟩ := ext2_add_correct m (coeffs.val.getD k default) cm (hc k (by omega))
    unfold goldilocks.GoldilocksExt2.eval_poly_loop.body
    simp only [hpos, ↓reduceIte, lift, bind_ok, hm, slice_idx_k coeffs _ k hi1 (by omega), ha1]
    refine ⟨(acc1, core.num.Usize.wrapping_sub i 1#usize), rfl, hi1, by omega, ca1, ?_⟩
    rw [va1, vm, ← vacc, Finset.sum_range_succ, pow_succ]; ring
  · rintro ⟨acc, i⟩ ⟨hi, _, hacc, vacc⟩
    have hnpos : ¬ i > 0#usize := by change ¬ 0 < i.val; omega
    unfold goldilocks.GoldilocksExt2.eval_poly_loop.body
    simp only [hnpos, ↓reduceIte]
    exact ⟨acc, rfl, hacc, by simpa [hi] using vacc⟩

/-- **`GoldilocksExt2::from_le_bytes`** decodes 16 bytes into two canonical limbs or `None`. -/
theorem ext2_from_le_bytes_correct (b : Array U8 16#usize) :
    let w0 := core.num.U64.from_le_bytes (Array.make 8#usize
      [b.val.getD 0 default, b.val.getD 1 default, b.val.getD 2 default, b.val.getD 3 default,
       b.val.getD 4 default, b.val.getD 5 default, b.val.getD 6 default, b.val.getD 7 default])
    let w1 := core.num.U64.from_le_bytes (Array.make 8#usize
      [b.val.getD 8 default, b.val.getD 9 default, b.val.getD 10 default, b.val.getD 11 default,
       b.val.getD 12 default, b.val.getD 13 default, b.val.getD 14 default, b.val.getD 15 default])
    ∃ o, goldilocks.GoldilocksExt2.from_le_bytes b = .ok o ∧
      o = if w0.val < pGL ∧ w1.val < pGL then some (Array.make 2#usize [w0, w1]) else none := by
  intro w0 w1
  unfold goldilocks.GoldilocksExt2.from_le_bytes
  have hi : ∀ (i : Usize) (n : ℕ), i.val = n → n < 16 → Array.index_usize b i = .ok (b.val.getD n default) := by
    intro i n e hn; rw [← e]; exact idxD b i (by change i.val < 16; omega)
  have hlt : ∀ x : U64, (x < goldilocks.P) ↔ x.val < pGL := fun x => by
    change x.val < goldilocks.P.val ↔ _; rw [p_val]
  simp only [hi 0#usize 0 rfl (by decide), hi 1#usize 1 rfl (by decide), hi 2#usize 2 rfl (by decide),
    hi 3#usize 3 rfl (by decide), hi 4#usize 4 rfl (by decide), hi 5#usize 5 rfl (by decide),
    hi 6#usize 6 rfl (by decide), hi 7#usize 7 rfl (by decide), hi 8#usize 8 rfl (by decide),
    hi 9#usize 9 rfl (by decide), hi 10#usize 10 rfl (by decide), hi 11#usize 11 rfl (by decide),
    hi 12#usize 12 rfl (by decide), hi 13#usize 13 rfl (by decide), hi 14#usize 14 rfl (by decide),
    hi 15#usize 15 rfl (by decide), lift, bind_ok]
  refine ⟨_, ?_, rfl⟩
  by_cases h0 : w0.val < pGL <;> by_cases h1 : w1.val < pGL <;>
    simp only [w0, w1, hlt, h0, h1, ↓reduceIte, and_self, and_false, false_and, true_and]

/-- **`GoldilocksExt2::to_le_bytes`** concatenates the 8-byte little-endian encodings of both limbs. -/
theorem ext2_to_le_bytes_correct (a : goldilocks.GoldilocksExt2) :
    ∃ bs : Array U8 16#usize, goldilocks.GoldilocksExt2.to_le_bytes a = .ok bs ∧
      bs.val = (core.num.U64.to_le_bytes (a.val.getD 0 default)).val ++
        (core.num.U64.to_le_bytes (a.val.getD 1 default)).val := by
  unfold goldilocks.GoldilocksExt2.to_le_bytes
  let b0 := core.num.U64.to_le_bytes (a.val.getD 0 default)
  let b1 := core.num.U64.to_le_bytes (a.val.getD 1 default)
  obtain ⟨s0, bk0, hm0, hc0, hb0⟩ := array_index_mut_copy_rangeGL (Array.repeat 16#usize 0#u8) b0 0#usize 8#usize (by decide) (by decide) (by decide)
  obtain ⟨s1, bk1, hm1, hc1, hb1⟩ := array_index_mut_copy_rangeGL (bk0 (Array.to_slice b0)) b1 8#usize 16#usize (by decide) (by decide) (by decide)
  refine ⟨bk1 (Array.to_slice b1), ?_, ?_⟩
  · simp only [ix2_0, ix2_1, hm0, hc0, hm1, hc1, lift, Std.bind_tc_ok, bind_ok, uncurry_pair, b0, b1]
  · rw [hb1, hb0]; exact setSlice_bytes16GL b0 b1

/-- `from_le_bytes ∘ to_le_bytes` is the identity on canonical `GoldilocksExt2` elements. -/
theorem ext2_bytes_roundtrip (a : goldilocks.GoldilocksExt2) (ha : CanonE2 a) :
    ∃ bs : Array U8 16#usize, goldilocks.GoldilocksExt2.to_le_bytes a = .ok bs ∧
      goldilocks.GoldilocksExt2.from_le_bytes bs = .ok (some a) := by
  obtain ⟨bs, hbs, hval⟩ := ext2_to_le_bytes_correct a
  obtain ⟨o, hfrom, ho⟩ := ext2_from_le_bytes_correct bs
  refine ⟨bs, hbs, ?_⟩
  rw [hfrom, ho]
  let b0 := core.num.U64.to_le_bytes (a.val.getD 0 default)
  let b1 := core.num.U64.to_le_bytes (a.val.getD 1 default)
  change bs.val = b0.val ++ b1.val at hval
  have hlen0 : b0.val.length = 8 := b0.property
  have hg0 : ∀ k < 8, bs.val.getD k default = b0.val.getD k default := fun k hk => by
    have hlt : k < b0.val.length := by omega
    rw [hval]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  have hg1 : ∀ k < 8, bs.val.getD (8 + k) default = b1.val.getD k default := fun k hk => by
    have hle : b0.val.length ≤ 8 + k := by omega
    rw [hval]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hlen0, Nat.add_sub_cancel_left]
  simp only [hg0 0 (by decide), hg0 1 (by decide), hg0 2 (by decide), hg0 3 (by decide),
    hg0 4 (by decide), hg0 5 (by decide), hg0 6 (by decide), hg0 7 (by decide),
    hg1 0 (by decide), hg1 1 (by decide), hg1 2 (by decide), hg1 3 (by decide),
    hg1 4 (by decide), hg1 5 (by decide), hg1 6 (by decide), hg1 7 (by decide),
    array8_eta b0, array8_eta b1, b0, b1, u64_bytes_roundtrip]
  rw [ite_eq_left ⟨ha 0 (by decide), ha 1 (by decide)⟩, array2_eta]

/-! ## Part 2: Quintic extension `EGL5 = FGL[X] / (X^5 - 3)` -/

/-- The defining quintic binomial `X^5 - 3` over `FGL = ZMod (2^64 - 2^32 + 1)`. -/
noncomputable def glExt5Poly : FGL[X] := X ^ 5 - C 3

theorem glExt5Poly_monic : glExt5Poly.Monic := by
  unfold glExt5Poly; exact monic_X_pow_sub_C 3 (by decide)

theorem glExt5Poly_natDegree : glExt5Poly.natDegree = 5 := by
  unfold glExt5Poly; exact Polynomial.natDegree_X_pow_sub_C 3

/-- `X^5 - 3` is irreducible over `FGL`: over a splitting field of any proper monic factor
of degree `d ∈ {1,2,3,4}`, the constant term `c` satisfies `((-1)^d * c)^5 = 3^d`, so
`3^(d * (pGL - 1) / 5) = ζ^d = 1`, contradicting the verified order 5 of `ζ`. -/
theorem glExt5_irreducible : Irreducible glExt5Poly := by
  refine ⟨fun hu => ?_, fun p q hfac => ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [glExt5Poly_natDegree] at hdeg; omega
  · by_contra hnu
    push_neg at hnu
    obtain ⟨hnp, hnq⟩ := hnu
    have hp0 : p ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfac; exact glExt5Poly_monic.ne_zero hfac
    have hq0 : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfac; exact glExt5Poly_monic.ne_zero hfac
    have hdp : 0 < p.natDegree := Nat.pos_of_ne_zero fun hz => hnp (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hp0, hz]; rfl))
    have hdq : 0 < q.natDegree := Nat.pos_of_ne_zero fun hz => hnq (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hq0, hz]; rfl))
    have hsum : p.natDegree + q.natDegree = 5 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hfac, glExt5Poly_natDegree]
    have hdp_le : p.natDegree ≤ 4 := by omega
    -- Normalize p to monic r := C (p.leadingCoeff⁻¹) * p
    let r : FGL[X] := C (p.leadingCoeff⁻¹) * p
    have hr_monic : r.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0))
    have hr_deg : r.natDegree = p.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))
    have hr_dvd : r ∣ glExt5Poly := ⟨C p.leadingCoeff * q, by
      dsimp only [r]
      have hcc : C p.leadingCoeff⁻¹ * C p.leadingCoeff = (1 : FGL[X]) := by
        rw [← C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0), map_one]
      linear_combination hfac - p * q * hcc⟩
    -- Work in the splitting field K of r
    let K := r.SplittingField
    let f : FGL →+* K := algebraMap FGL K
    have hf_inj : Function.Injective f := f.injective
    let rK : K[X] := r.map f
    have hrK_monic : rK.Monic := hr_monic.map f
    have hrK_splits : rK.Splits := Polynomial.SplittingField.splits r
    have hrK_deg : rK.natDegree = r.natDegree := hr_monic.natDegree_map f
    have hrK_card : rK.roots.card = r.natDegree := by
      rw [← hrK_deg, hrK_splits.natDegree_eq_card_roots]
    -- Constant term: f (r.coeff 0) = (-1)^d * rK.roots.prod
    have heval0 : f (r.coeff 0) = (-1 : K) ^ r.natDegree * rK.roots.prod := by
      have h0 := hrK_splits.coeff_zero_eq_prod_roots_of_monic hrK_monic
      rw [hrK_deg] at h0
      simpa only [rK, Polynomial.coeff_map] using h0
    -- Every root β of rK satisfies β^5 = f 3
    have hroot5 : ∀ β ∈ rK.roots, β ^ 5 = f 3 := by
      intro β hβ
      have hβ0 : rK.eval β = 0 := Polynomial.isRoot_of_mem_roots hβ
      obtain ⟨s, hs⟩ := hr_dvd
      have hgl0 : (glExt5Poly.map f).eval β = 0 := by
        rw [hs, Polynomial.map_mul, Polynomial.eval_mul, hβ0, zero_mul]
      simp only [glExt5Poly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hgl0
      exact sub_eq_zero.mp hgl0
    -- Raise heval0 to the 5th power
    have hpow5K : f (((-1 : FGL) ^ r.natDegree * r.coeff 0) ^ 5) = f (3 ^ r.natDegree) := by
      rw [map_pow, map_mul, map_pow, map_neg, map_one, heval0]
      have hneg : ((-1 : K) ^ r.natDegree * ((-1 : K) ^ r.natDegree * rK.roots.prod)) = rK.roots.prod := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      rw [hneg]
      have hprod5 : rK.roots.prod ^ 5 = (rK.roots.map (· ^ 5)).prod := by
        rw [Multiset.prod_map_pow]; simp
      have hmap5 : rK.roots.map (· ^ 5) = Multiset.replicate rK.roots.card (f 3) := by
        rw [← Multiset.map_const']
        exact Multiset.map_congr rfl fun β hβ => hroot5 β hβ
      rw [hprod5, hmap5, Multiset.prod_replicate, hrK_card, map_pow, map_ofNat]
    have hpow5 : ((-1 : FGL) ^ r.natDegree * r.coeff 0) ^ 5 = 3 ^ r.natDegree := hf_inj hpow5K
    -- Raise to (pGL - 1) / 5: LHS = 1 (Fermat), RHS = ζ^d ≠ 1
    set c : FGL := (-1 : FGL) ^ r.natDegree * r.coeff 0
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_pow (by decide : 5 ≠ 0)] at hpow5
      have h3ne : (3 : FGL) ≠ 0 := by intro h; have := congrArg ZMod.val h; revert this; decide
      exact pow_ne_zero r.natDegree h3ne hpow5.symm
    have hlhs : (c ^ 5) ^ ((pGL - 1) / 5) = 1 := by
      rw [← pow_mul, show 5 * ((pGL - 1) / 5) = pGL - 1 by decide]
      exact ZMod.pow_card_sub_one_eq_one hc_ne
    have hzeta_d : (goldilocks.ZETA.val : FGL) ^ r.natDegree = 1 := by
      rw [← three_pow_fifth, ← pow_mul, mul_comm, pow_mul, ← hpow5]
      exact hlhs
    have hd_cases : r.natDegree = 1 ∨ r.natDegree = 2 ∨ r.natDegree = 3 ∨ r.natDegree = 4 := by omega
    rcases hd_cases with h1 | h2 | h3 | h4
    · rw [h1, pow_one] at hzeta_d; exact zeta_ne_one hzeta_d
    · rw [h2] at hzeta_d; exact zeta2_ne_one hzeta_d
    · rw [h3] at hzeta_d; exact zeta3_ne_one hzeta_d
    · rw [h4] at hzeta_d; exact zeta4_ne_one hzeta_d

instance : Fact (Irreducible glExt5Poly) := ⟨glExt5_irreducible⟩

abbrev EGL5 := AdjoinRoot glExt5Poly

noncomputable instance : Field EGL5 := inferInstance

/-- The generator `X` in `EGL5`. -/
noncomputable def xGL5 : EGL5 := AdjoinRoot.root glExt5Poly

theorem xGL5_pow5 : xGL5 ^ 5 = 3 := by
  have h : Polynomial.aeval xGL5 glExt5Poly = 0 := by
    unfold xGL5; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [glExt5Poly, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat] at h
  linear_combination h

/-- Element of `EGL5` with coordinates `c 0 .. c 4` on `1, X, X^2, X^3, X^4`. -/
noncomputable def embed5 (c : ℕ → FGL) : EGL5 :=
  algebraMap FGL EGL5 (c 0) + algebraMap FGL EGL5 (c 1) * xGL5 +
    algebraMap FGL EGL5 (c 2) * xGL5 ^ 2 + algebraMap FGL EGL5 (c 3) * xGL5 ^ 3 +
    algebraMap FGL EGL5 (c 4) * xGL5 ^ 4

/-- Value of a `GoldilocksExt5` in `EGL5`. -/
noncomputable def absE5 (a : goldilocks.GoldilocksExt5) : EGL5 :=
  embed5 fun k => (c5 a k : FGL)

/-- Every coordinate of a `GoldilocksExt5` is canonical (`< pGL`). -/
def CanonE5 (a : goldilocks.GoldilocksExt5) : Prop := ∀ k < 5, c5 a k < pGL

theorem embed5_congr {c d : ℕ → FGL} (h : ∀ k < 5, c k = d k) : embed5 c = embed5 d := by
  unfold embed5
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]

theorem embed5_add (c d : ℕ → FGL) : embed5 (fun k => c k + d k) = embed5 c + embed5 d := by
  simp only [embed5, map_add]; ring

theorem embed5_sub (c d : ℕ → FGL) : embed5 (fun k => c k - d k) = embed5 c - embed5 d := by
  simp only [embed5, map_sub]; ring

theorem embed5_neg (c : ℕ → FGL) : embed5 (fun k => -c k) = -embed5 c := by
  simp only [embed5, map_neg]; ring

theorem embed5_smul (c : ℕ → FGL) (s : FGL) :
    embed5 (fun k => c k * s) = embed5 c * algebraMap FGL EGL5 s := by
  simp only [embed5, map_mul]; ring

theorem embed5_mul (x y : ℕ → FGL) :
    embed5 (fun k =>
      if k = 0 then x 0 * y 0 + 3 * (x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1)
      else if k = 1 then x 0 * y 1 + x 1 * y 0 + 3 * (x 2 * y 4 + x 3 * y 3 + x 4 * y 2)
      else if k = 2 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + 3 * (x 3 * y 4 + x 4 * y 3)
      else if k = 3 then x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 + 3 * (x 4 * y 4)
      else x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0) =
    embed5 x * embed5 y := by
  unfold embed5
  simp only [ite_true, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
    show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ite_false, map_add, map_mul, map_ofNat]
  linear_combination
    (algebraMap FGL EGL5 (x 1) * algebraMap FGL EGL5 (y 4) +
      algebraMap FGL EGL5 (x 2) * algebraMap FGL EGL5 (y 3) +
      algebraMap FGL EGL5 (x 3) * algebraMap FGL EGL5 (y 2) +
      algebraMap FGL EGL5 (x 4) * algebraMap FGL EGL5 (y 1) +
      (algebraMap FGL EGL5 (x 2) * algebraMap FGL EGL5 (y 4) +
        algebraMap FGL EGL5 (x 3) * algebraMap FGL EGL5 (y 3) +
        algebraMap FGL EGL5 (x 4) * algebraMap FGL EGL5 (y 2)) * xGL5 +
      (algebraMap FGL EGL5 (x 3) * algebraMap FGL EGL5 (y 4) +
        algebraMap FGL EGL5 (x 4) * algebraMap FGL EGL5 (y 3)) * xGL5 ^ 2 +
      algebraMap FGL EGL5 (x 4) * algebraMap FGL EGL5 (y 4) * xGL5 ^ 3) * (-xGL5_pow5)

/-- Coordinates on `1, X, X^2, X^3, X^4` are `FGL`-linearly independent in `EGL5`. -/
theorem embed5_eq_zero_iff (c : ℕ → FGL) : embed5 c = 0 ↔ ∀ k < 5, c k = 0 := by
  constructor
  · intro h
    let P : FGL[X] := C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 3) * X ^ 3 + C (c 4) * X ^ 4
    have hP0 : AdjoinRoot.mk glExt5Poly P = 0 := by
      have hev : AdjoinRoot.mk glExt5Poly P = embed5 c := by
        simp only [P, embed5, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, xGL5]
        rfl
      rw [hev, h]
    have hdvd : glExt5Poly ∣ P := AdjoinRoot.mk_eq_zero.mp hP0
    have hdeg_le : P.natDegree < 5 := by
      have h0 : (C (c 0) : FGL[X]).natDegree ≤ 4 := by simp
      have h1 : (C (c 1) * X : FGL[X]).natDegree ≤ 4 := le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have h2 : (C (c 2) * X ^ 2 : FGL[X]).natDegree ≤ 4 := le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have h3 : (C (c 3) * X ^ 3 : FGL[X]).natDegree ≤ 4 := le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have h4 : (C (c 4) * X ^ 4 : FGL[X]).natDegree ≤ 4 := le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hle4 : P.natDegree ≤ 4 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le
          (le_trans (Polynomial.natDegree_add_le _ _) (max_le
            (le_trans (Polynomial.natDegree_add_le _ _) (max_le
              (le_trans (Polynomial.natDegree_add_le _ _) (max_le h0 h1)) h2)) h3)) h4)
      omega
    have hP_zero : P = 0 := by
      by_contra hne
      have := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [glExt5Poly_natDegree] at this; omega
    have hcoeff : ∀ k < 5, P.coeff k = c k := by
      intro k hk
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]
      interval_cases k <;> simp
    intro k hk; rw [← hcoeff k hk, hP_zero, Polynomial.coeff_zero]
  · intro h
    rw [embed5_congr h]; simp [embed5]

/-- The Galois automorphism `σ5 : EGL5 →+* EGL5` fixing `FGL` and sending `X ↦ ζ * X`. -/
noncomputable def sigma5 : EGL5 →+* EGL5 :=
  AdjoinRoot.lift (algebraMap FGL EGL5) (algebraMap FGL EGL5 (goldilocks.ZETA.val : FGL) * xGL5) (by
    simp only [glExt5Poly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [mul_pow, ← map_pow, zeta_pow5_eq, map_one, one_mul, xGL5_pow5, map_ofNat, sub_self])

theorem sigma5_algebraMap (a : FGL) : sigma5 (algebraMap FGL EGL5 a) = algebraMap FGL EGL5 a :=
  AdjoinRoot.lift_of _

theorem sigma5_x : sigma5 xGL5 = algebraMap FGL EGL5 (goldilocks.ZETA.val : FGL) * xGL5 :=
  AdjoinRoot.lift_root _

theorem sigma5_embed5 (c : ℕ → FGL) :
    sigma5 (embed5 c) = embed5 (fun k => c k * (goldilocks.ZETA.val : FGL) ^ k) := by
  simp only [embed5, map_add, map_mul, map_pow, sigma5_algebraMap, sigma5_x]
  simp only [pow_zero, mul_one, pow_one, map_mul, map_pow]
  ring

theorem sigma5_pow5 (z : EGL5) : (sigma5 (sigma5 (sigma5 (sigma5 (sigma5 z))))) = z := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      change sigma5 (sigma5 (sigma5 (sigma5 (sigma5 (algebraMap FGL EGL5 a * xGL5 ^ n))))) =
        algebraMap FGL EGL5 a * xGL5 ^ n
      simp only [map_mul, map_pow, sigma5_algebraMap, sigma5_x]
      have h1 : (algebraMap FGL EGL5 (goldilocks.ZETA.val : FGL)) ^ 5 = 1 := by
        rw [← map_pow, zeta_pow5_eq, map_one]
      calc algebraMap FGL EGL5 a *
            (algebraMap FGL EGL5 (goldilocks.ZETA.val : FGL) *
              (algebraMap FGL EGL5 (goldilocks.ZETA.val : FGL) *
                (algebraMap FGL EGL5 (goldilocks.ZETA.val : FGL) *
                  (algebraMap FGL EGL5 (goldilocks.ZETA.val : FGL) *
                    (algebraMap FGL EGL5 (goldilocks.ZETA.val : FGL) * xGL5))))) ^ n
          = algebraMap FGL EGL5 a * ((algebraMap FGL EGL5 (goldilocks.ZETA.val : FGL)) ^ 5 * xGL5) ^ n := by ring
        _ = algebraMap FGL EGL5 a * xGL5 ^ n := by rw [h1, one_mul]

theorem sigma5_fixed_eq_c0 (c : ℕ → FGL) (hfix : sigma5 (embed5 c) = embed5 c) :
    embed5 c = algebraMap FGL EGL5 (c 0) := by
  rw [sigma5_embed5] at hfix
  have hdiff : embed5 (fun k => c k * ((goldilocks.ZETA.val : FGL) ^ k - 1)) = 0 := by
    have : embed5 (fun k => c k * ((goldilocks.ZETA.val : FGL) ^ k - 1)) =
        embed5 (fun k => c k * (goldilocks.ZETA.val : FGL) ^ k) - embed5 c := by
      rw [← embed5_sub]; exact embed5_congr fun k _ => by ring
    rw [this, hfix, sub_self]
  have hall := (embed5_eq_zero_iff _).mp hdiff
  have hc1 : c 1 = 0 := by
    have h := hall 1 (by decide); rw [pow_one] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr zeta_ne_one)
  have hc2 : c 2 = 0 := by
    have h := hall 2 (by decide)
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr zeta2_ne_one)
  have hc3 : c 3 = 0 := by
    have h := hall 3 (by decide)
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr zeta3_ne_one)
  have hc4 : c 4 = 0 := by
    have h := hall 4 (by decide)
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr zeta4_ne_one)
  unfold embed5; rw [hc1, hc2, hc3, hc4]; simp

private theorem make5_spec (x0 x1 x2 x3 x4 : U64)
    (h0 : x0.val < pGL) (h1 : x1.val < pGL) (h2 : x2.val < pGL) (h3 : x3.val < pGL) (h4 : x4.val < pGL) :
    CanonE5 (Array.make 5#usize [x0, x1, x2, x3, x4]) := by
  intro k hk; interval_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-! ### `GoldilocksExt5` constructors and field operations -/

theorem ext5_zero_correct :
    CanonE5 goldilocks.GoldilocksExt5.ZERO ∧ absE5 goldilocks.GoldilocksExt5.ZERO = 0 := by
  have hz : goldilocks.GoldilocksExt5.ZERO = Array.make 5#usize [0#u64, 0#u64, 0#u64, 0#u64, 0#u64] := by
    unfold goldilocks.GoldilocksExt5.ZERO; rfl
  rw [hz]
  exact ⟨make5_spec _ _ _ _ _ pGL_gt0 pGL_gt0 pGL_gt0 pGL_gt0 pGL_gt0,
    by unfold absE5 embed5; simp [c5_0, c5_1, c5_2, c5_3, c5_4]⟩

theorem ext5_one_correct :
    CanonE5 goldilocks.GoldilocksExt5.ONE ∧ absE5 goldilocks.GoldilocksExt5.ONE = 1 := by
  have ho : goldilocks.GoldilocksExt5.ONE = Array.make 5#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64] := by
    unfold goldilocks.GoldilocksExt5.ONE; rfl
  rw [ho]
  exact ⟨make5_spec _ _ _ _ _ pGL_gt1 pGL_gt0 pGL_gt0 pGL_gt0 pGL_gt0,
    by unfold absE5 embed5; simp [c5_0, c5_1, c5_2, c5_3, c5_4]⟩

/-- **`GoldilocksExt5::new`** constructs `∑ c_k X^k` in `EGL5`. -/
theorem ext5_new_correct (a b c d e : goldilocks.Goldilocks) :
    ∃ r, goldilocks.GoldilocksExt5.new a b c d e = .ok r ∧
      c5 r 0 = a.val ∧ c5 r 1 = b.val ∧ c5 r 2 = c.val ∧ c5 r 3 = d.val ∧ c5 r 4 = e.val ∧
      ((a.val < pGL ∧ b.val < pGL ∧ c.val < pGL ∧ d.val < pGL ∧ e.val < pGL) → CanonE5 r) ∧
      absE5 r = embed5 (fun k => if k = 0 then a.val else if k = 1 then b.val
        else if k = 2 then c.val else if k = 3 then d.val else e.val) := by
  refine ⟨Array.make 5#usize [a, b, c, d, e], rfl, rfl, rfl, rfl, rfl, rfl,
    fun ⟨ha, hb, hc, hd, he⟩ => make5_spec a b c d e ha hb hc hd he, ?_⟩
  unfold absE5; exact embed5_congr fun k hk => by interval_cases k <;> rfl

/-- **`GoldilocksExt5::coords`** returns the five base coordinates unchanged. -/
theorem ext5_coords_correct (a : goldilocks.GoldilocksExt5) :
    ∃ c, goldilocks.GoldilocksExt5.coords a = .ok c ∧ (∀ k < 5, c5 c k = c5 a k) ∧ c = a := by
  unfold goldilocks.GoldilocksExt5.coords
  simp only [ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, bind_ok]
  have heq := array5_eta a
  exact ⟨_, rfl, fun _ _ => by rw [heq], heq⟩

/-- **`GoldilocksExt5::from_base`** embeds `v : Goldilocks` as `v + 0*X + ...`. -/
theorem ext5_from_base_correct (v : goldilocks.Goldilocks) :
    ∃ r, goldilocks.GoldilocksExt5.from_base v = .ok r ∧
      (v.val < pGL → CanonE5 r) ∧
      absE5 r = algebraMap FGL EGL5 (v.val : FGL) := by
  refine ⟨Array.make 5#usize [v, 0#u64, 0#u64, 0#u64, 0#u64], rfl,
    fun hv => make5_spec v 0#u64 0#u64 0#u64 0#u64 hv pGL_gt0 pGL_gt0 pGL_gt0 pGL_gt0, ?_⟩
  unfold absE5 embed5; simp [c5_0, c5_1, c5_2, c5_3, c5_4]

/-- **`GoldilocksExt5::add`** adds canonical elements coordinatewise in `EGL5`. -/
theorem ext5_add_correct (a b : goldilocks.GoldilocksExt5) (ha : CanonE5 a) (hb : CanonE5 b) :
    ∃ r, goldilocks.GoldilocksExt5.add a b = .ok r ∧ CanonE5 r ∧
      (∀ k < 5, (c5 r k : FGL) = (c5 a k : FGL) + (c5 b k : FGL)) ∧
      absE5 r = absE5 a + absE5 b := by
  obtain ⟨r0, h0, c0, v0⟩ := add_raw_correct _ _ (ha 0 (by decide)) (hb 0 (by decide))
  obtain ⟨r1, h1, c1, v1⟩ := add_raw_correct _ _ (ha 1 (by decide)) (hb 1 (by decide))
  obtain ⟨r2, h2, c2', v2⟩ := add_raw_correct _ _ (ha 2 (by decide)) (hb 2 (by decide))
  obtain ⟨r3, h3, c3, v3⟩ := add_raw_correct _ _ (ha 3 (by decide)) (hb 3 (by decide))
  obtain ⟨r4, h4, c4, v4⟩ := add_raw_correct _ _ (ha 4 (by decide)) (hb 4 (by decide))
  have hv : ∀ k < 5, (c5 (Array.make 5#usize [r0, r1, r2, r3, r4]) k : FGL) = (c5 a k : FGL) + (c5 b k : FGL) := by
    intro k hk; interval_cases k
    · exact v0
    · exact v1
    · exact v2
    · exact v3
    · exact v4
  refine ⟨Array.make 5#usize [r0, r1, r2, r3, r4], ?_, make5_spec r0 r1 r2 r3 r4 c0 c1 c2' c3 c4, hv, ?_⟩
  · unfold goldilocks.GoldilocksExt5.add; simp only [ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, h0, h1, h2, h3, h4, bind_ok]
  · unfold absE5; rw [embed5_congr hv, embed5_add]

/-- **`GoldilocksExt5::sub`** subtracts canonical elements coordinatewise in `EGL5`. -/
theorem ext5_sub_correct (a b : goldilocks.GoldilocksExt5) (ha : CanonE5 a) (hb : CanonE5 b) :
    ∃ r, goldilocks.GoldilocksExt5.sub a b = .ok r ∧ CanonE5 r ∧
      (∀ k < 5, (c5 r k : FGL) = (c5 a k : FGL) - (c5 b k : FGL)) ∧
      absE5 r = absE5 a - absE5 b := by
  obtain ⟨r0, h0, c0, v0⟩ := sub_raw_correct _ _ (ha 0 (by decide)) (hb 0 (by decide))
  obtain ⟨r1, h1, c1, v1⟩ := sub_raw_correct _ _ (ha 1 (by decide)) (hb 1 (by decide))
  obtain ⟨r2, h2, c2', v2⟩ := sub_raw_correct _ _ (ha 2 (by decide)) (hb 2 (by decide))
  obtain ⟨r3, h3, c3, v3⟩ := sub_raw_correct _ _ (ha 3 (by decide)) (hb 3 (by decide))
  obtain ⟨r4, h4, c4, v4⟩ := sub_raw_correct _ _ (ha 4 (by decide)) (hb 4 (by decide))
  have hv : ∀ k < 5, (c5 (Array.make 5#usize [r0, r1, r2, r3, r4]) k : FGL) = (c5 a k : FGL) - (c5 b k : FGL) := by
    intro k hk; interval_cases k
    · exact v0
    · exact v1
    · exact v2
    · exact v3
    · exact v4
  refine ⟨Array.make 5#usize [r0, r1, r2, r3, r4], ?_, make5_spec r0 r1 r2 r3 r4 c0 c1 c2' c3 c4, hv, ?_⟩
  · unfold goldilocks.GoldilocksExt5.sub; simp only [ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, h0, h1, h2, h3, h4, bind_ok]
  · unfold absE5; rw [embed5_congr hv, embed5_sub]

/-- **`GoldilocksExt5::neg`** negates a canonical element coordinatewise in `EGL5`. -/
theorem ext5_neg_correct (a : goldilocks.GoldilocksExt5) (ha : CanonE5 a) :
    ∃ r, goldilocks.GoldilocksExt5.neg a = .ok r ∧ CanonE5 r ∧
      (∀ k < 5, (c5 r k : FGL) = -(c5 a k : FGL)) ∧
      absE5 r = -absE5 a := by
  obtain ⟨r0, h0, c0, v0⟩ := neg_raw_correct _ (ha 0 (by decide))
  obtain ⟨r1, h1, c1, v1⟩ := neg_raw_correct _ (ha 1 (by decide))
  obtain ⟨r2, h2, c2', v2⟩ := neg_raw_correct _ (ha 2 (by decide))
  obtain ⟨r3, h3, c3, v3⟩ := neg_raw_correct _ (ha 3 (by decide))
  obtain ⟨r4, h4, c4, v4⟩ := neg_raw_correct _ (ha 4 (by decide))
  have hv : ∀ k < 5, (c5 (Array.make 5#usize [r0, r1, r2, r3, r4]) k : FGL) = -(c5 a k : FGL) := by
    intro k hk; interval_cases k
    · exact v0
    · exact v1
    · exact v2
    · exact v3
    · exact v4
  refine ⟨Array.make 5#usize [r0, r1, r2, r3, r4], ?_, make5_spec r0 r1 r2 r3 r4 c0 c1 c2' c3 c4, hv, ?_⟩
  · unfold goldilocks.GoldilocksExt5.neg; simp only [ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, h0, h1, h2, h3, h4, bind_ok]
  · unfold absE5; rw [embed5_congr hv, embed5_neg]

/-- **`GoldilocksExt5::mul`** multiplies two elements in `EGL5` via 5 calls to `dot5_raw`. -/
theorem ext5_mul_correct (a b : goldilocks.GoldilocksExt5) :
    ∃ r, goldilocks.GoldilocksExt5.mul a b = .ok r ∧ CanonE5 r ∧
      absE5 r = absE5 a * absE5 b := by
  obtain ⟨tb1, htb1, _, vtb1⟩ := mul3_raw_correct (b.val.getD 1 default)
  obtain ⟨tb2, htb2, _, vtb2⟩ := mul3_raw_correct (b.val.getD 2 default)
  obtain ⟨tb3, htb3, _, vtb3⟩ := mul3_raw_correct (b.val.getD 3 default)
  obtain ⟨tb4, htb4, _, vtb4⟩ := mul3_raw_correct (b.val.getD 4 default)
  obtain ⟨r0, hr0, cr0, vr0⟩ := dot5_raw_correct a (Array.make 5#usize [b.val.getD 0 default, tb4, tb3, tb2, tb1])
  obtain ⟨r1, hr1, cr1, vr1⟩ := dot5_raw_correct a (Array.make 5#usize [b.val.getD 1 default, b.val.getD 0 default, tb4, tb3, tb2])
  obtain ⟨r2, hr2, cr2, vr2⟩ := dot5_raw_correct a (Array.make 5#usize [b.val.getD 2 default, b.val.getD 1 default, b.val.getD 0 default, tb4, tb3])
  obtain ⟨r3, hr3, cr3, vr3⟩ := dot5_raw_correct a (Array.make 5#usize [b.val.getD 3 default, b.val.getD 2 default, b.val.getD 1 default, b.val.getD 0 default, tb4])
  obtain ⟨r4, hr4, cr4, vr4⟩ := dot5_raw_correct a (Array.make 5#usize [b.val.getD 4 default, b.val.getD 3 default, b.val.getD 2 default, b.val.getD 1 default, b.val.getD 0 default])
  refine ⟨Array.make 5#usize [r0, r1, r2, r3, r4], ?_, make5_spec r0 r1 r2 r3 r4 cr0 cr1 cr2 cr3 cr4, ?_⟩
  · unfold goldilocks.GoldilocksExt5.mul
    simp only [ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, htb1, htb2, htb3, htb4, hr0, hr1, hr2, hr3, hr4, bind_ok]
  · unfold absE5; rw [← embed5_mul]
    refine embed5_congr fun k hk => ?_
    interval_cases k
    · simp only [c5_0, ↓reduceIte, vr0, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]; rw [vtb1, vtb2, vtb3, vtb4]; ring
    · simp only [c5_1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, vr1, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]; rw [vtb2, vtb3, vtb4]; ring
    · simp only [c5_2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, vr2, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]; rw [vtb3, vtb4]; ring
    · simp only [c5_3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, vr3, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]; rw [vtb4]; ring
    · simp only [c5_4, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, vr4, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]

/-- **`GoldilocksExt5::square`** squares a canonical element in `EGL5` via 5 calls to `dot3_raw`. -/
theorem ext5_square_correct (a : goldilocks.GoldilocksExt5) (ha : CanonE5 a) :
    ∃ r, goldilocks.GoldilocksExt5.square a = .ok r ∧ CanonE5 r ∧
      absE5 r = absE5 a ^ 2 := by
  obtain ⟨d0, hd0, _, vd0⟩ := add_raw_correct _ _ (ha 0 (by decide)) (ha 0 (by decide))
  obtain ⟨d1, hd1, _, vd1⟩ := add_raw_correct _ _ (ha 1 (by decide)) (ha 1 (by decide))
  obtain ⟨d2, hd2, _, vd2⟩ := add_raw_correct _ _ (ha 2 (by decide)) (ha 2 (by decide))
  obtain ⟨d3, hd3, _, vd3⟩ := add_raw_correct _ _ (ha 3 (by decide)) (ha 3 (by decide))
  obtain ⟨t3, ht3, _, vt3⟩ := mul3_raw_correct (a.val.getD 3 default)
  obtain ⟨t4, ht4, _, vt4⟩ := mul3_raw_correct (a.val.getD 4 default)
  obtain ⟨r0, hr0, cr0, vr0⟩ := dot3_raw_correct (Array.make 3#usize [a.val.getD 0 default, d1, d2]) (Array.make 3#usize [a.val.getD 0 default, t4, t3])
  obtain ⟨r1, hr1, cr1, vr1⟩ := dot3_raw_correct (Array.make 3#usize [d0, d2, a.val.getD 3 default]) (Array.make 3#usize [a.val.getD 1 default, t4, t3])
  obtain ⟨r2, hr2, cr2, vr2⟩ := dot3_raw_correct (Array.make 3#usize [d0, a.val.getD 1 default, d3]) (Array.make 3#usize [a.val.getD 2 default, a.val.getD 1 default, t4])
  obtain ⟨r3, hr3, cr3, vr3⟩ := dot3_raw_correct (Array.make 3#usize [d0, d1, a.val.getD 4 default]) (Array.make 3#usize [a.val.getD 3 default, a.val.getD 2 default, t4])
  obtain ⟨r4, hr4, cr4, vr4⟩ := dot3_raw_correct (Array.make 3#usize [d0, d1, a.val.getD 2 default]) (Array.make 3#usize [a.val.getD 4 default, a.val.getD 3 default, a.val.getD 2 default])
  refine ⟨Array.make 5#usize [r0, r1, r2, r3, r4], ?_, make5_spec r0 r1 r2 r3 r4 cr0 cr1 cr2 cr3 cr4, ?_⟩
  · unfold goldilocks.GoldilocksExt5.square
    simp only [ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, hd0, hd1, hd2, hd3, ht3, ht4, hr0, hr1, hr2, hr3, hr4, bind_ok]
  · unfold absE5; rw [sq, ← embed5_mul]
    refine embed5_congr fun k hk => ?_
    interval_cases k
    · simp only [c5_0, ↓reduceIte, vr0, mk3_0, mk3_1, mk3_2]; rw [vd1, vd2, vt3, vt4]; ring
    · simp only [c5_1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, vr1, mk3_0, mk3_1, mk3_2]; rw [vd0, vd2, vt3, vt4]; ring
    · simp only [c5_2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, vr2, mk3_0, mk3_1, mk3_2]; rw [vd0, vd3, vt4]; ring
    · simp only [c5_3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, vr3, mk3_0, mk3_1, mk3_2]; rw [vd0, vd1, vt4]; ring
    · simp only [c5_4, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, vr4, mk3_0, mk3_1, mk3_2]; rw [vd0, vd1]; ring

/-- **`GoldilocksExt5::mul_base`** scales a `GoldilocksExt5` by a base-field element. -/
theorem ext5_mul_base_correct (a : goldilocks.GoldilocksExt5) (s : goldilocks.Goldilocks) :
    ∃ r, goldilocks.GoldilocksExt5.mul_base a s = .ok r ∧ CanonE5 r ∧
      absE5 r = absE5 a * algebraMap FGL EGL5 (s.val : FGL) := by
  obtain ⟨r0, h0, c0, v0⟩ := mul_raw_correct (a.val.getD 0 default) s
  obtain ⟨r1, h1, c1, v1⟩ := mul_raw_correct (a.val.getD 1 default) s
  obtain ⟨r2, h2, c2', v2⟩ := mul_raw_correct (a.val.getD 2 default) s
  obtain ⟨r3, h3, c3, v3⟩ := mul_raw_correct (a.val.getD 3 default) s
  obtain ⟨r4, h4, c4, v4⟩ := mul_raw_correct (a.val.getD 4 default) s
  have hv : ∀ k < 5, (c5 (Array.make 5#usize [r0, r1, r2, r3, r4]) k : FGL) = (c5 a k : FGL) * (s.val : FGL) := by
    intro k hk; interval_cases k
    · exact v0
    · exact v1
    · exact v2
    · exact v3
    · exact v4
  refine ⟨Array.make 5#usize [r0, r1, r2, r3, r4], ?_, make5_spec r0 r1 r2 r3 r4 c0 c1 c2' c3 c4, ?_⟩
  · unfold goldilocks.GoldilocksExt5.mul_base; simp only [ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, h0, h1, h2, h3, h4, bind_ok]
  · unfold absE5; rw [embed5_congr hv, embed5_smul]

private theorem frob1_correct (a : goldilocks.GoldilocksExt5) (ha : CanonE5 a) :
    ∃ r, goldilocks.frob1 a = .ok r ∧ CanonE5 r ∧ absE5 r = sigma5 (absE5 a) := by
  obtain ⟨r1, h1, c1, v1⟩ := mul_raw_correct (a.val.getD 1 default) goldilocks.ZETA
  obtain ⟨r2, h2, c2', v2⟩ := mul_raw_correct (a.val.getD 2 default) goldilocks.ZETA2
  obtain ⟨r3, h3, c3, v3⟩ := mul_raw_correct (a.val.getD 3 default) goldilocks.ZETA3
  obtain ⟨r4, h4, c4, v4⟩ := mul_raw_correct (a.val.getD 4 default) goldilocks.ZETA4
  refine ⟨Array.make 5#usize [a.val.getD 0 default, r1, r2, r3, r4], ?_,
    make5_spec _ r1 r2 r3 r4 (ha 0 (by decide)) c1 c2' c3 c4, ?_⟩
  · unfold goldilocks.frob1; simp only [ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, h1, h2, h3, h4, bind_ok]
  · unfold absE5; rw [sigma5_embed5]
    refine embed5_congr fun k hk => ?_
    interval_cases k
    · simp [c5_0, c5]
    · simp [c5_1, v1, c5]
    · simp [c5_2, v2, ← zeta_pow2_eq, c5]
    · simp [c5_3, v3, ← zeta_pow3_eq, c5]
    · simp [c5_4, v4, ← zeta_pow4_eq, c5]

private theorem frob2_correct (a : goldilocks.GoldilocksExt5) (ha : CanonE5 a) :
    ∃ r, goldilocks.frob2 a = .ok r ∧ CanonE5 r ∧ absE5 r = sigma5 (sigma5 (absE5 a)) := by
  obtain ⟨r1, h1, c1, v1⟩ := mul_raw_correct (a.val.getD 1 default) goldilocks.ZETA2
  obtain ⟨r2, h2, c2', v2⟩ := mul_raw_correct (a.val.getD 2 default) goldilocks.ZETA4
  obtain ⟨r3, h3, c3, v3⟩ := mul_raw_correct (a.val.getD 3 default) goldilocks.ZETA
  obtain ⟨r4, h4, c4, v4⟩ := mul_raw_correct (a.val.getD 4 default) goldilocks.ZETA3
  refine ⟨Array.make 5#usize [a.val.getD 0 default, r1, r2, r3, r4], ?_,
    make5_spec _ r1 r2 r3 r4 (ha 0 (by decide)) c1 c2' c3 c4, ?_⟩
  · unfold goldilocks.frob2; simp only [ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, h1, h2, h3, h4, bind_ok]
  · unfold absE5; rw [sigma5_embed5, sigma5_embed5]
    refine embed5_congr fun k hk => ?_
    interval_cases k
    · simp [c5_0, c5]
    · rw [c5_1, v1, ← zeta_pow2_eq]; change _ = (c5 a 1 : FGL) * _ * _; ring
    · rw [c5_2, v2, ← zeta_pow4_eq]; change _ = (c5 a 2 : FGL) * _ * _; ring
    · rw [c5_3, v3]; change (c5 a 3 : FGL) * (goldilocks.ZETA.val : FGL) = (c5 a 3 : FGL) * _ * _
      linear_combination -(c5 a 3 : FGL) * (goldilocks.ZETA.val : FGL) * zeta_pow5_eq
    · rw [c5_4, v4, ← zeta_pow3_eq]; change (c5 a 4 : FGL) * _ = (c5 a 4 : FGL) * _ * _
      linear_combination -(c5 a 4 : FGL) * (goldilocks.ZETA.val : FGL) ^ 3 * zeta_pow5_eq

/-- **`GoldilocksExt5::try_inv`** returns `None` iff `absE5 a = 0` and the canonical
multiplicative inverse in `EGL5` otherwise, using the Frobenius conjugate `∏_{j=1}^4 σ^j(a)`. -/
theorem ext5_try_inv_correct (a : goldilocks.GoldilocksExt5) (ha : CanonE5 a) :
    (absE5 a = 0 → goldilocks.GoldilocksExt5.try_inv a = .ok none) ∧
    (absE5 a ≠ 0 → ∃ r, goldilocks.GoldilocksExt5.try_inv a = .ok (some r) ∧
      CanonE5 r ∧ absE5 a * absE5 r = 1 ∧ absE5 r = (absE5 a)⁻¹) := by
  obtain ⟨f1, hf1, cf1, vf1⟩ := frob1_correct a ha
  obtain ⟨f2, hf2, cf2, vf2⟩ := frob2_correct a ha
  obtain ⟨p12, hp12, cp12, vp12⟩ := ext5_mul_correct f1 f2
  obtain ⟨p34, hp34, cp34, vp34⟩ := frob2_correct p12 cp12
  obtain ⟨conj, hconj, cconj, vconj⟩ := ext5_mul_correct p12 p34
  obtain ⟨m4, hm4, _, vm4⟩ := mul3_raw_correct (conj.val.getD 4 default)
  obtain ⟨m3, hm3, _, vm3⟩ := mul3_raw_correct (conj.val.getD 3 default)
  obtain ⟨m2, hm2, _, vm2⟩ := mul3_raw_correct (conj.val.getD 2 default)
  obtain ⟨m1, hm1, _, vm1⟩ := mul3_raw_correct (conj.val.getD 1 default)
  obtain ⟨norm, hnorm, cnorm, vnorm⟩ := dot5_raw_correct a (Array.make 5#usize [conj.val.getD 0 default, m4, m3, m2, m1])
  -- Galois norm identity: absE5 a * absE5 conj = algebraMap norm
  have hconj_val : absE5 conj = sigma5 (absE5 a) * sigma5 (sigma5 (absE5 a)) *
      sigma5 (sigma5 (sigma5 (absE5 a))) * sigma5 (sigma5 (sigma5 (sigma5 (absE5 a)))) := by
    rw [vconj, vp34, vp12, vf1, vf2, map_mul, map_mul]; ring
  have hprod_fixed : sigma5 (absE5 a * absE5 conj) = absE5 a * absE5 conj := by
    rw [hconj_val, map_mul, map_mul, map_mul, map_mul, sigma5_pow5]; ring
  have hprod_norm : absE5 a * absE5 conj = algebraMap FGL EGL5 (norm.val : FGL) := by
    have heq := embed5_mul (fun k => (c5 a k : FGL)) (fun k => (c5 conj k : FGL))
    have hfix' : sigma5 (embed5 (fun k =>
      if k = 0 then (c5 a 0 : FGL) * c5 conj 0 + 3 * (c5 a 1 * c5 conj 4 + c5 a 2 * c5 conj 3 + c5 a 3 * c5 conj 2 + c5 a 4 * c5 conj 1)
      else if k = 1 then c5 a 0 * c5 conj 1 + c5 a 1 * c5 conj 0 + 3 * (c5 a 2 * c5 conj 4 + c5 a 3 * c5 conj 3 + c5 a 4 * c5 conj 2)
      else if k = 2 then c5 a 0 * c5 conj 2 + c5 a 1 * c5 conj 1 + c5 a 2 * c5 conj 0 + 3 * (c5 a 3 * c5 conj 4 + c5 a 4 * c5 conj 3)
      else if k = 3 then c5 a 0 * c5 conj 3 + c5 a 1 * c5 conj 2 + c5 a 2 * c5 conj 1 + c5 a 3 * c5 conj 0 + 3 * (c5 a 4 * c5 conj 4)
      else c5 a 0 * c5 conj 4 + c5 a 1 * c5 conj 3 + c5 a 2 * c5 conj 2 + c5 a 3 * c5 conj 1 + c5 a 4 * c5 conj 0)) =
      embed5 (fun k =>
      if k = 0 then (c5 a 0 : FGL) * c5 conj 0 + 3 * (c5 a 1 * c5 conj 4 + c5 a 2 * c5 conj 3 + c5 a 3 * c5 conj 2 + c5 a 4 * c5 conj 1)
      else if k = 1 then c5 a 0 * c5 conj 1 + c5 a 1 * c5 conj 0 + 3 * (c5 a 2 * c5 conj 4 + c5 a 3 * c5 conj 3 + c5 a 4 * c5 conj 2)
      else if k = 2 then c5 a 0 * c5 conj 2 + c5 a 1 * c5 conj 1 + c5 a 2 * c5 conj 0 + 3 * (c5 a 3 * c5 conj 4 + c5 a 4 * c5 conj 3)
      else if k = 3 then c5 a 0 * c5 conj 3 + c5 a 1 * c5 conj 2 + c5 a 2 * c5 conj 1 + c5 a 3 * c5 conj 0 + 3 * (c5 a 4 * c5 conj 4)
      else c5 a 0 * c5 conj 4 + c5 a 1 * c5 conj 3 + c5 a 2 * c5 conj 2 + c5 a 3 * c5 conj 1 + c5 a 4 * c5 conj 0) := by
      rw [heq]; exact hprod_fixed
    have h0 := sigma5_fixed_eq_c0 _ hfix'
    rw [heq] at h0
    rw [show absE5 a * absE5 conj = embed5 (fun k => (c5 a k : FGL)) * embed5 (fun k => (c5 conj k : FGL)) from rfl, h0]
    congr 1
    simp only [ite_true]
    rw [vnorm]
    simp only [mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]
    rw [vm1, vm2, vm3, vm4]; ring
  have hsig_ne : ∀ z : EGL5, z ≠ 0 → sigma5 z ≠ 0 := by
    intro z hz hsz
    apply hz
    have h5 := sigma5_pow5 z
    rw [hsz, map_zero, map_zero, map_zero, map_zero] at h5
    exact h5.symm
  have hnorm0 : norm.val = 0 ↔ absE5 a = 0 := by
    constructor
    · intro h0
      have hpz : absE5 a * absE5 conj = 0 := by rw [hprod_norm, h0, Nat.cast_zero, map_zero]
      by_contra hne
      have h1 := hsig_ne _ hne
      have h2 := hsig_ne _ h1
      have h3 := hsig_ne _ h2
      have h4 := hsig_ne _ h3
      have hcne : absE5 conj ≠ 0 := by rw [hconj_val]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
      exact mul_ne_zero hne hcne hpz
    · intro h0
      have hpz : algebraMap FGL EGL5 (norm.val : FGL) = 0 := by rw [← hprod_norm, h0, zero_mul]
      exact val_zeroGL cnorm ((map_eq_zero (algebraMap FGL EGL5)).mp hpz)
  constructor
  · intro haz
    have hn0 : norm.val = 0 := hnorm0.mpr haz
    unfold goldilocks.GoldilocksExt5.try_inv
    simp only [hf1, hf2, hp12, hp34, hconj, ix5_0, ix5_1, ix5_2, ix5_3, ix5_4,
      hm4, hm3, hm2, hm1, hnorm, (try_inv_correct norm cnorm).1 hn0, bind_ok]
  · intro hne
    have hn_ne : norm.val ≠ 0 := fun h0 => hne (hnorm0.mp h0)
    obtain ⟨v, hv, cv, hnv, -⟩ := (try_inv_correct norm cnorm).2 hn_ne
    obtain ⟨r, hr, cr, vr⟩ := ext5_mul_base_correct conj v
    have hmul : absE5 a * absE5 r = 1 := by
      rw [vr, ← mul_assoc, hprod_norm, ← map_mul, hnv, map_one]
    refine ⟨r, ?_, cr, hmul, mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)⟩
    unfold goldilocks.GoldilocksExt5.try_inv
    simp only [hf1, hf2, hp12, hp34, hconj, ix5_0, ix5_1, ix5_2, ix5_3, ix5_4,
      hm4, hm3, hm2, hm1, hnorm, hv, hr, bind_ok]

/-- **`GoldilocksExt5::try_inv_vartime`** returns `None` iff `absE5 a = 0` and the canonical
multiplicative inverse in `EGL5` otherwise, using the Frobenius conjugate `∏_{j=1}^4 σ^j(a)`. -/
theorem ext5_try_inv_vartime_correct (a : goldilocks.GoldilocksExt5) (ha : CanonE5 a) :
    (absE5 a = 0 → goldilocks.GoldilocksExt5.try_inv_vartime a = .ok none) ∧
    (absE5 a ≠ 0 → ∃ r, goldilocks.GoldilocksExt5.try_inv_vartime a = .ok (some r) ∧
      CanonE5 r ∧ absE5 a * absE5 r = 1 ∧ absE5 r = (absE5 a)⁻¹) := by
  obtain ⟨f1, hf1, cf1, vf1⟩ := frob1_correct a ha
  obtain ⟨f2, hf2, cf2, vf2⟩ := frob2_correct a ha
  obtain ⟨p12, hp12, cp12, vp12⟩ := ext5_mul_correct f1 f2
  obtain ⟨p34, hp34, cp34, vp34⟩ := frob2_correct p12 cp12
  obtain ⟨conj, hconj, cconj, vconj⟩ := ext5_mul_correct p12 p34
  obtain ⟨m4, hm4, _, vm4⟩ := mul3_raw_correct (conj.val.getD 4 default)
  obtain ⟨m3, hm3, _, vm3⟩ := mul3_raw_correct (conj.val.getD 3 default)
  obtain ⟨m2, hm2, _, vm2⟩ := mul3_raw_correct (conj.val.getD 2 default)
  obtain ⟨m1, hm1, _, vm1⟩ := mul3_raw_correct (conj.val.getD 1 default)
  obtain ⟨norm, hnorm, cnorm, vnorm⟩ := dot5_raw_correct a (Array.make 5#usize [conj.val.getD 0 default, m4, m3, m2, m1])
  -- Galois norm identity: absE5 a * absE5 conj = algebraMap norm
  have hconj_val : absE5 conj = sigma5 (absE5 a) * sigma5 (sigma5 (absE5 a)) *
      sigma5 (sigma5 (sigma5 (absE5 a))) * sigma5 (sigma5 (sigma5 (sigma5 (absE5 a)))) := by
    rw [vconj, vp34, vp12, vf1, vf2, map_mul, map_mul]; ring
  have hprod_fixed : sigma5 (absE5 a * absE5 conj) = absE5 a * absE5 conj := by
    rw [hconj_val, map_mul, map_mul, map_mul, map_mul, sigma5_pow5]; ring
  have hprod_norm : absE5 a * absE5 conj = algebraMap FGL EGL5 (norm.val : FGL) := by
    have heq := embed5_mul (fun k => (c5 a k : FGL)) (fun k => (c5 conj k : FGL))
    have hfix' : sigma5 (embed5 (fun k =>
      if k = 0 then (c5 a 0 : FGL) * c5 conj 0 + 3 * (c5 a 1 * c5 conj 4 + c5 a 2 * c5 conj 3 + c5 a 3 * c5 conj 2 + c5 a 4 * c5 conj 1)
      else if k = 1 then c5 a 0 * c5 conj 1 + c5 a 1 * c5 conj 0 + 3 * (c5 a 2 * c5 conj 4 + c5 a 3 * c5 conj 3 + c5 a 4 * c5 conj 2)
      else if k = 2 then c5 a 0 * c5 conj 2 + c5 a 1 * c5 conj 1 + c5 a 2 * c5 conj 0 + 3 * (c5 a 3 * c5 conj 4 + c5 a 4 * c5 conj 3)
      else if k = 3 then c5 a 0 * c5 conj 3 + c5 a 1 * c5 conj 2 + c5 a 2 * c5 conj 1 + c5 a 3 * c5 conj 0 + 3 * (c5 a 4 * c5 conj 4)
      else c5 a 0 * c5 conj 4 + c5 a 1 * c5 conj 3 + c5 a 2 * c5 conj 2 + c5 a 3 * c5 conj 1 + c5 a 4 * c5 conj 0)) =
      embed5 (fun k =>
      if k = 0 then (c5 a 0 : FGL) * c5 conj 0 + 3 * (c5 a 1 * c5 conj 4 + c5 a 2 * c5 conj 3 + c5 a 3 * c5 conj 2 + c5 a 4 * c5 conj 1)
      else if k = 1 then c5 a 0 * c5 conj 1 + c5 a 1 * c5 conj 0 + 3 * (c5 a 2 * c5 conj 4 + c5 a 3 * c5 conj 3 + c5 a 4 * c5 conj 2)
      else if k = 2 then c5 a 0 * c5 conj 2 + c5 a 1 * c5 conj 1 + c5 a 2 * c5 conj 0 + 3 * (c5 a 3 * c5 conj 4 + c5 a 4 * c5 conj 3)
      else if k = 3 then c5 a 0 * c5 conj 3 + c5 a 1 * c5 conj 2 + c5 a 2 * c5 conj 1 + c5 a 3 * c5 conj 0 + 3 * (c5 a 4 * c5 conj 4)
      else c5 a 0 * c5 conj 4 + c5 a 1 * c5 conj 3 + c5 a 2 * c5 conj 2 + c5 a 3 * c5 conj 1 + c5 a 4 * c5 conj 0) := by
      rw [heq]; exact hprod_fixed
    have h0 := sigma5_fixed_eq_c0 _ hfix'
    rw [heq] at h0
    rw [show absE5 a * absE5 conj = embed5 (fun k => (c5 a k : FGL)) * embed5 (fun k => (c5 conj k : FGL)) from rfl, h0]
    congr 1
    simp only [ite_true]
    rw [vnorm]
    simp only [mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]
    rw [vm1, vm2, vm3, vm4]; ring
  have hsig_ne : ∀ z : EGL5, z ≠ 0 → sigma5 z ≠ 0 := by
    intro z hz hsz
    apply hz
    have h5 := sigma5_pow5 z
    rw [hsz, map_zero, map_zero, map_zero, map_zero] at h5
    exact h5.symm
  have hnorm0 : norm.val = 0 ↔ absE5 a = 0 := by
    constructor
    · intro h0
      have hpz : absE5 a * absE5 conj = 0 := by rw [hprod_norm, h0, Nat.cast_zero, map_zero]
      by_contra hne
      have h1 := hsig_ne _ hne
      have h2 := hsig_ne _ h1
      have h3 := hsig_ne _ h2
      have h4 := hsig_ne _ h3
      have hcne : absE5 conj ≠ 0 := by rw [hconj_val]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
      exact mul_ne_zero hne hcne hpz
    · intro h0
      have hpz : algebraMap FGL EGL5 (norm.val : FGL) = 0 := by rw [← hprod_norm, h0, zero_mul]
      exact val_zeroGL cnorm ((map_eq_zero (algebraMap FGL EGL5)).mp hpz)
  constructor
  · intro haz
    have hn0 : norm.val = 0 := hnorm0.mpr haz
    unfold goldilocks.GoldilocksExt5.try_inv_vartime
    simp only [hf1, hf2, hp12, hp34, hconj, ix5_0, ix5_1, ix5_2, ix5_3, ix5_4,
      hm4, hm3, hm2, hm1, hnorm, (try_inv_vartime_correct norm cnorm).1 hn0, bind_ok]
  · intro hne
    have hn_ne : norm.val ≠ 0 := fun h0 => hne (hnorm0.mp h0)
    obtain ⟨v, hv, cv, hnv, -⟩ := (try_inv_vartime_correct norm cnorm).2 hn_ne
    obtain ⟨r, hr, cr, vr⟩ := ext5_mul_base_correct conj v
    have hmul : absE5 a * absE5 r = 1 := by
      rw [vr, ← mul_assoc, hprod_norm, ← map_mul, hnv, map_one]
    refine ⟨r, ?_, cr, hmul, mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)⟩
    unfold goldilocks.GoldilocksExt5.try_inv_vartime
    simp only [hf1, hf2, hp12, hp34, hconj, ix5_0, ix5_1, ix5_2, ix5_3, ix5_4,
      hm4, hm3, hm2, hm1, hnorm, hv, hr, bind_ok]

/-! ### `GoldilocksExt5` inner products (`dot_base`, `dot_product`) -/

private theorem ext5_dot_coord_base_correct (a : Slice goldilocks.GoldilocksExt5)
    (b : Slice goldilocks.Goldilocks) (k : Usize) (hk : k.val < 5)
    (hlen : a.val.length = b.val.length) (hmax : a.val.length ≤ 1048576) :
    ∃ r : U64, goldilocks.ext5_dot_coord_base a b k = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = ∑ i ∈ Finset.range a.val.length,
        ((c5 (a.val.getD i default) k.val : FGL)) * ((b.val.getD i default).val : FGL) := by
  let getA : goldilocks.GoldilocksExt5 → U64 := fun e => e.val.getD k.val default
  let getB : goldilocks.Goldilocks → U64 := id
  let loA : goldilocks.GoldilocksExt5 → ℕ := fun e => (getA e).val % 2 ^ 32
  let hiA : goldilocks.GoldilocksExt5 → ℕ := fun e => (getA e).val / 2 ^ 32
  let loB : goldilocks.Goldilocks → ℕ := fun x => x.val % 2 ^ 32
  let hiB : goldilocks.Goldilocks → ℕ := fun x => x.val / 2 ^ 32
  have hloA : ∀ e, loA e < 2 ^ 32 := fun _ => Nat.mod_lt _ (by positivity)
  have hhiA : ∀ e, hiA e < 2 ^ 32 := fun e => by have := u64v (getA e); change (getA e).val / 2 ^ 32 < _; omega
  have hloB : ∀ x, loB x < 2 ^ 32 := fun _ => Nat.mod_lt _ (by positivity)
  have hhiB : ∀ x, hiB x < 2 ^ 32 := fun x => by have := u64v x; change x.val / 2 ^ 32 < _; omega
  have hge4 : ∀ {γ : Type} (s : Slice γ), 4 ≤ s.val.length → Slice.len s ≥ 4#usize := fun s hs => by
    change 4 ≤ (Slice.len s).val; simp only [Slice.len_val, Slice.length]; exact hs
  have hdone4 : ∀ {γ δ : Type} (pa : Slice γ) (pb : Slice δ), min pa.val.length pb.val.length < 4 →
      ¬ (Slice.len pa ≥ 4#usize ∧ Slice.len pb ≥ 4#usize) := by
    intro γ δ pa pb hlt ⟨ha, hb⟩
    change 4 ≤ (Slice.len pa).val at ha; simp only [Slice.len_val, Slice.length] at ha
    change 4 ≤ (Slice.len pb).val at hb; simp only [Slice.len_val, Slice.length] at hb
    omega
  have hidxk : ∀ e : goldilocks.GoldilocksExt5, Array.index_usize e k = .ok (getA e) := fun e => idxD e k hk
  obtain ⟨r, hr, hrc, hrv⟩ := dot4borrow_generic getA getB
    (goldilocks.ext5_dot_coord_base_loop0.body k) (goldilocks.ext5_dot_coord_base_loop2.body k)
    (goldilocks.ext5_dot_coord_base_loop4.body k) (goldilocks.ext5_dot_coord_base_loop6.body k)
    (goldilocks.ext5_dot_coord_base_loop1.body k) (goldilocks.ext5_dot_coord_base_loop3.body k)
    (goldilocks.ext5_dot_coord_base_loop5.body k) (goldilocks.ext5_dot_coord_base_loop7.body k)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec loA loB hloA hloB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_coord_base_loop0.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxk, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update loA loB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun x => UScalar.cast .U64 (UScalar.cast .U32 x))
          (fun e => cast32_64_val (getA e)) cast32_64_val hloA hloB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext5_dot_coord_base_loop0.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_coord_base_loop1.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxk,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update loA loB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun x => UScalar.cast .U64 (UScalar.cast .U32 x))
          (fun e => cast32_64_val (getA e)) cast32_64_val hloA hloB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext5_dot_coord_base_loop1.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec loA hiB hloA hhiB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_coord_base_loop2.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxk, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update loA hiB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun x => Std.U64.wrapping_shr x 32#u32)
          (fun e => cast32_64_val (getA e)) wshr32_val hloA hhiB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext5_dot_coord_base_loop2.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_coord_base_loop3.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxk,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update loA hiB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun x => Std.U64.wrapping_shr x 32#u32)
          (fun e => cast32_64_val (getA e)) wshr32_val hloA hhiB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext5_dot_coord_base_loop3.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec hiA loB hhiA hloB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_coord_base_loop4.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxk, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update hiA loB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun x => UScalar.cast .U64 (UScalar.cast .U32 x))
          (fun e => wshr32_val (getA e)) cast32_64_val hhiA hloB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext5_dot_coord_base_loop4.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_coord_base_loop5.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxk,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update hiA loB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun x => UScalar.cast .U64 (UScalar.cast .U32 x))
          (fun e => wshr32_val (getA e)) cast32_64_val hhiA hloB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext5_dot_coord_base_loop5.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec hiA hiB hhiA hhiB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_coord_base_loop6.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxk, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update hiA hiB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun x => Std.U64.wrapping_shr x 32#u32)
          (fun e => wshr32_val (getA e)) wshr32_val hhiA hhiB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext5_dot_coord_base_loop6.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_coord_base_loop7.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxk,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update hiA hiB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun x => Std.U64.wrapping_shr x 32#u32)
          (fun e => wshr32_val (getA e)) wshr32_val hhiA hhiB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext5_dot_coord_base_loop7.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    a b hlen hmax
  refine ⟨r, ?_, hrc, hrv⟩
  have hng : ¬ k ≥ 5#usize := by change ¬ 5 ≤ k.val; omega
  unfold goldilocks.ext5_dot_coord_base
  unfold goldilocks.ext5_dot_coord_base_loop0 goldilocks.ext5_dot_coord_base_loop1
    goldilocks.ext5_dot_coord_base_loop2 goldilocks.ext5_dot_coord_base_loop3
    goldilocks.ext5_dot_coord_base_loop4 goldilocks.ext5_dot_coord_base_loop5
    goldilocks.ext5_dot_coord_base_loop6 goldilocks.ext5_dot_coord_base_loop7
  simp only [hng, ↓reduceIte]
  exact hr

/-- **`GoldilocksExt5::dot_base`** computes `∑_{i < min a.len b.len} a[i] * b[i]` in `EGL5`. -/
theorem ext5_dot_base_correct (a : Slice goldilocks.GoldilocksExt5) (b : Slice goldilocks.Goldilocks) :
    ∃ r, goldilocks.GoldilocksExt5.dot_base a b = .ok r ∧ CanonE5 r ∧
      absE5 r = ∑ i ∈ Finset.range (min a.val.length b.val.length),
        absE5 (a.val.getD i default) * algebraMap FGL EGL5 ((b.val.getD i default).val : FGL) := by
  unfold goldilocks.GoldilocksExt5.dot_base goldilocks.GoldilocksExt5.dot_base_loop0
  set m := min a.val.length b.val.length
  set nU : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hn_ok : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = ok nU := by
    by_cases h : Slice.len a < Slice.len b <;> simp [nU, h]
  have hn_val : nU.val = m := by
    by_cases h : Slice.len a < Slice.len b
    · have hlt : a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
      simp [nU, h, m, Nat.min_eq_left (le_of_lt hlt)]
    · have hge : b.val.length ≤ a.val.length := by
        have : ¬ a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
        omega
      simp [nU, h, m, Nat.min_eq_right hge]
  obtain ⟨a1, hta, ha1_val⟩ := slice_take_ok a nU (by rw [hn_val]; exact Nat.min_le_left _ _)
  obtain ⟨b1, htb, hb1_val⟩ := slice_take_ok b nU (by rw [hn_val]; exact Nat.min_le_right _ _)
  have ha1_len : a1.val.length = m := by rw [ha1_val, List.length_take, hn_val]; exact Nat.min_eq_left (Nat.min_le_left _ _)
  have hb1_len : b1.val.length = m := by rw [hb1_val, List.length_take, hn_val]; exact Nat.min_eq_left (Nat.min_le_right _ _)
  let I : ℕ → (Slice goldilocks.GoldilocksExt5 × Slice goldilocks.Goldilocks × Array U64 5#usize) → Prop := fun q s =>
    let (sa, sb, acc) := s
    let d := m - sa.val.length
    (sa.val.length + 1048575) / 1048576 = q ∧ sa.val.length = sb.val.length ∧
    sa.val = a1.val.drop d ∧ sb.val = b1.val.drop d ∧ d ≤ m ∧ CanonE5 acc ∧
    ∀ t < 5, (c5 acc t : FGL) = ∑ i ∈ Finset.range d, (c5 (a1.val.getD i default) t : FGL) * ((b1.val.getD i default).val : FGL)
  let P : Array U64 5#usize → Prop := fun acc =>
    CanonE5 acc ∧ ∀ t < 5, (c5 acc t : FGL) = ∑ i ∈ Finset.range m, (c5 (a1.val.getD i default) t : FGL) * ((b1.val.getD i default).val : FGL)
  have hrep0 : CanonE5 (Array.repeat 5#usize 0#u64) ∧ ∀ t < 5, (c5 (Array.repeat 5#usize 0#u64) t : FGL) = 0 := by
    have heq : Array.repeat 5#usize 0#u64 = Array.make 5#usize [0#u64, 0#u64, 0#u64, 0#u64, 0#u64] := by
      apply Aeneas.Std.Array.ext; rfl
    rw [heq]
    exact ⟨make5_spec _ _ _ _ _ pGL_gt0 pGL_gt0 pGL_gt0 pGL_gt0 pGL_gt0,
      fun t ht => by interval_cases t <;> simp [c5_0, c5_1, c5_2, c5_3, c5_4]⟩
  obtain ⟨r, hloop, hrc, hrv⟩ :=
    loop_spec (fun (a1, b1, acc1) => goldilocks.GoldilocksExt5.dot_base_loop0.body a1 b1 acc1) I P
      (by
        rintro q ⟨sa, sb, acc⟩ ⟨hq, heq, hsa, hsb, hd, hacc, vacc⟩
        dsimp only at hq heq hsa hsb hd hacc vacc ⊢
        have hpos : 0 < sa.val.length := by omega
        have hsa_le : sa.val.length ≤ m := by rw [hsa, List.length_drop, ha1_len]; omega
        set d := m - sa.val.length
        set cU : Usize := if Slice.len sa > 1048576#usize then 1048576#usize else Slice.len sa
        have hc_ok : (if Slice.len sa > 1048576#usize then ok 1048576#usize else ok (Slice.len sa)) = ok cU := by
          by_cases h : Slice.len sa > 1048576#usize <;> simp [cU, h]
        have hc_val : cU.val = min sa.val.length 1048576 := by
          by_cases h : Slice.len sa > 1048576#usize
          · have hgt : 1048576 < sa.val.length := by simpa [Slice.len_val, Slice.length] using h
            simp [cU, h, Nat.min_eq_right (le_of_lt hgt)]
          · have hle : sa.val.length ≤ 1048576 := by
              have : ¬ 1048576 < sa.val.length := by simpa [Slice.len_val, Slice.length] using h
              omega
            simp [cU, h, Nat.min_eq_left hle]
        have hc_le : cU.val ≤ sa.val.length := by rw [hc_val]; exact Nat.min_le_left _ _
        have hc_max : cU.val ≤ 1048576 := by rw [hc_val]; exact Nat.min_le_right _ _
        obtain ⟨ca, hca, hca_val⟩ := slice_take_ok sa cU hc_le
        obtain ⟨cb, hcb, hcb_val⟩ := slice_take_ok sb cU (by omega)
        have hca_len : ca.val.length = cU.val := by rw [hca_val, List.length_take]; exact Nat.min_eq_left hc_le
        have hcb_len : cb.val.length = cU.val := by rw [hcb_val, List.length_take]; exact Nat.min_eq_left (by omega)
        -- Inner 5-iteration coordinate loop
        let IK : ℕ → (Array U64 5#usize × Usize) → Prop := fun remK s =>
          let (ac, k) := s
          k.val ≤ 5 ∧ 5 - k.val = remK ∧ CanonE5 ac ∧
          (∀ t < k.val, (c5 ac t : FGL) = ∑ i ∈ Finset.range (d + cU.val), (c5 (a1.val.getD i default) t : FGL) * ((b1.val.getD i default).val : FGL)) ∧
          (∀ t, k.val ≤ t → t < 5 → (c5 ac t : FGL) = ∑ i ∈ Finset.range d, (c5 (a1.val.getD i default) t : FGL) * ((b1.val.getD i default).val : FGL))
        let PK : Array U64 5#usize → Prop := fun ac =>
          CanonE5 ac ∧ ∀ t < 5, (c5 ac t : FGL) = ∑ i ∈ Finset.range (d + cU.val), (c5 (a1.val.getD i default) t : FGL) * ((b1.val.getD i default).val : FGL)
        obtain ⟨acc1, hlK, hacc1_c, hacc1_v⟩ :=
          loop_spec (fun (ac, k) => goldilocks.GoldilocksExt5.dot_base_loop0_loop0.body sa sb cU ac k) IK PK
            (by
              rintro remK ⟨ac, k⟩ ⟨hkle, hrem, hac, hlo, hhi⟩
              have hklt : k < 5#usize := by change k.val < 5; omega
              have hk5 : k.val < 5 := by omega
              obtain ⟨part, hpart, hpart_c, hpart_v⟩ := ext5_dot_coord_base_correct ca cb k hk5 (by omega) (by omega)
              obtain ⟨sumk, hsumk, hsumk_c, hsumk_v⟩ := add_raw_correct (ac.val.getD k.val default) part (hac k.val hk5) hpart_c
              obtain ⟨ac', hupd, hac'_val⟩ := array_update_ok ac k sumk hk5
              have hks : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 :=
                add_usize_val (L := 5#usize) (by change k.val + 1 ≤ 5; omega)
              unfold goldilocks.GoldilocksExt5.dot_base_loop0_loop0.body
              simp only [hklt, ↓reduceIte, hca, hcb, hpart, idxD ac k hk5, hsumk, hupd, lift, bind_ok]
              refine ⟨(ac', core.num.Usize.wrapping_add k 1#usize), rfl, by rw [hks]; omega, by rw [hks]; omega, ?_, ?_, ?_⟩
              · intro t ht; unfold c5; rw [hac'_val]
                by_cases htk : t = k.val
                · subst htk; rw [List.getD_eq_getElem _ _ (by rw [List.length_set, ac.property]; exact ht), List.getElem_set_self]; exact hsumk_c
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm htk)]; exact hac t ht
              · intro t ht; rw [hks] at ht; unfold c5; rw [hac'_val]
                by_cases htk : t = k.val
                · subst htk
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_set, ac.property]; exact hk5), List.getElem_set_self]
                  rw [hsumk_v, hhi k.val (le_refl _) hk5, hpart_v, hca_len, Finset.sum_range_add]
                  congr 1; refine Finset.sum_congr rfl fun j hj => ?_
                  have hj' : j < cU.val := Finset.mem_range.mp hj
                  have hga : ca.val.getD j default = a1.val.getD (d + j) default := by
                    rw [hca_val, hsa]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte, List.getElem?_drop]
                  have hgb : cb.val.getD j default = b1.val.getD (d + j) default := by
                    rw [hcb_val, hsb]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte, List.getElem?_drop]
                  rw [hga, hgb]
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm htk)]; exact hlo t (by omega)
              · intro t ht1 ht2; rw [hks] at ht1; unfold c5; rw [hac'_val]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k.val ≠ t by omega)]
                exact hhi t (by omega) ht2)
            (by
              rintro ⟨ac, k⟩ ⟨hkle, hrem, hac, hlo, _⟩
              have hk5 : k.val = 5 := by omega
              have hng : ¬ k < 5#usize := by change ¬ k.val < 5; omega
              unfold goldilocks.GoldilocksExt5.dot_base_loop0_loop0.body
              simp only [hng, ↓reduceIte]
              exact ⟨ac, rfl, hac, fun t ht => hlo t (by omega)⟩)
            5 (acc, 0#usize) ⟨by decide, rfl, hacc, fun t ht => absurd ht (Nat.not_lt_zero _), fun t _ ht => vacc t ht⟩
        unfold goldilocks.GoldilocksExt5.dot_base_loop0.body goldilocks.GoldilocksExt5.dot_base_loop0_loop0
        simp only [slice_is_empty_eq, show sa.val.length ≠ 0 by omega, show sb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte, hc_ok, hlK,
          slice_drop_ok sa cU hc_le, slice_drop_ok sb cU (by omega), bind_ok]
        have hdrop_len : (sa.drop cU).val.length = sa.val.length - cU.val := by rw [slice_drop_val, List.length_drop]
        have hd' : m - (sa.drop cU).val.length = d + cU.val := by rw [hdrop_len]; omega
        refine ⟨_, rfl, by rw [hdrop_len, hc_val]; omega,
          by rw [slice_drop_val, slice_drop_val, List.length_drop, List.length_drop]; omega,
          by rw [hd', slice_drop_val, hsa, List.drop_drop],
          by rw [hd', slice_drop_val, hsb, List.drop_drop], by omega, hacc1_c,
          fun t ht => by rw [hd']; exact hacc1_v t ht⟩)
      (by
        rintro ⟨sa, sb, acc⟩ ⟨hq, heq, _, _, hd, hacc, vacc⟩
        dsimp only at hq heq hd hacc vacc ⊢
        have hsa0 : sa.val.length = 0 := by omega
        unfold goldilocks.GoldilocksExt5.dot_base_loop0.body
        simp only [slice_is_empty_eq, hsa0, decide_true, ↓reduceIte, bind_ok]
        exact ⟨acc, rfl, hacc, fun t ht => by rw [show m - sa.val.length = m by omega] at vacc; exact vacc t ht⟩)
      ((m + 1048575) / 1048576) (a1, b1, Array.repeat 5#usize 0#u64)
      ⟨by rw [ha1_len], by omega, by simp [ha1_len], by simp [ha1_len], by omega,
        hrep0.1, fun t ht => by simp [ha1_len, hrep0.2 t ht]⟩
  refine ⟨r, ?_, hrc, ?_⟩
  · dsimp only; simp only [hn_ok, hta, htb, hloop, bind_ok]
  · unfold absE5 embed5; dsimp only
    rw [hrv 0 (by decide), hrv 1 (by decide), hrv 2 (by decide), hrv 3 (by decide), hrv 4 (by decide)]
    simp only [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < m := Finset.mem_range.mp hi
    have hga : a1.val.getD i default = a.val.getD i default := by
      rw [ha1_val, hn_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi', ↓reduceIte]
    have hgb : b1.val.getD i default = b.val.getD i default := by
      rw [hb1_val, hn_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi', ↓reduceIte]
    rw [hga, hgb]; simp only [map_mul]; ring

private theorem ext5_dot_pair_correct (a b : Slice goldilocks.GoldilocksExt5)
    (ka kb : Usize) (hka : ka.val < 5) (hkb : kb.val < 5)
    (hlen : a.val.length = b.val.length) (hmax : a.val.length ≤ 1048576) :
    ∃ r : U64, goldilocks.ext5_dot_pair a b ka kb = .ok r ∧ r.val < pGL ∧
      (r.val : FGL) = ∑ i ∈ Finset.range a.val.length,
        ((c5 (a.val.getD i default) ka.val : FGL)) * ((c5 (b.val.getD i default) kb.val : FGL)) := by
  let getA : goldilocks.GoldilocksExt5 → U64 := fun e => e.val.getD ka.val default
  let getB : goldilocks.GoldilocksExt5 → U64 := fun e => e.val.getD kb.val default
  let loA : goldilocks.GoldilocksExt5 → ℕ := fun e => (getA e).val % 2 ^ 32
  let hiA : goldilocks.GoldilocksExt5 → ℕ := fun e => (getA e).val / 2 ^ 32
  let loB : goldilocks.GoldilocksExt5 → ℕ := fun e => (getB e).val % 2 ^ 32
  let hiB : goldilocks.GoldilocksExt5 → ℕ := fun e => (getB e).val / 2 ^ 32
  have hloA : ∀ e, loA e < 2 ^ 32 := fun _ => Nat.mod_lt _ (by positivity)
  have hhiA : ∀ e, hiA e < 2 ^ 32 := fun e => by have := u64v (getA e); change (getA e).val / 2 ^ 32 < _; omega
  have hloB : ∀ e, loB e < 2 ^ 32 := fun _ => Nat.mod_lt _ (by positivity)
  have hhiB : ∀ e, hiB e < 2 ^ 32 := fun e => by have := u64v (getB e); change (getB e).val / 2 ^ 32 < _; omega
  have hge4 : ∀ (s : Slice goldilocks.GoldilocksExt5), 4 ≤ s.val.length → Slice.len s ≥ 4#usize := fun s hs => by
    change 4 ≤ (Slice.len s).val; simp only [Slice.len_val, Slice.length]; exact hs
  have hdone4 : ∀ (pa pb : Slice goldilocks.GoldilocksExt5), min pa.val.length pb.val.length < 4 →
      ¬ (Slice.len pa ≥ 4#usize ∧ Slice.len pb ≥ 4#usize) := by
    intro pa pb hlt ⟨ha, hb⟩
    change 4 ≤ (Slice.len pa).val at ha; simp only [Slice.len_val, Slice.length] at ha
    change 4 ≤ (Slice.len pb).val at hb; simp only [Slice.len_val, Slice.length] at hb
    omega
  have hidxka : ∀ e : goldilocks.GoldilocksExt5, Array.index_usize e ka = .ok (getA e) := fun e => idxD e ka hka
  have hidxkb : ∀ e : goldilocks.GoldilocksExt5, Array.index_usize e kb = .ok (getB e) := fun e => idxD e kb hkb
  obtain ⟨r, hr, hrc, hrv⟩ := dot4borrow_generic getA getB
    (goldilocks.ext5_dot_pair_loop0.body ka kb) (goldilocks.ext5_dot_pair_loop2.body ka kb)
    (goldilocks.ext5_dot_pair_loop4.body ka kb) (goldilocks.ext5_dot_pair_loop6.body ka kb)
    (goldilocks.ext5_dot_pair_loop1.body ka kb) (goldilocks.ext5_dot_pair_loop3.body ka kb)
    (goldilocks.ext5_dot_pair_loop5.body ka kb) (goldilocks.ext5_dot_pair_loop7.body ka kb)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec loA loB hloA hloB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_pair_loop0.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxka, hidxkb, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update loA loB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getB e)))
          (fun e => cast32_64_val (getA e)) (fun e => cast32_64_val (getB e)) hloA hloB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext5_dot_pair_loop0.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_pair_loop1.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxka, hidxkb,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update loA loB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getB e)))
          (fun e => cast32_64_val (getA e)) (fun e => cast32_64_val (getB e)) hloA hloB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext5_dot_pair_loop1.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec loA hiB hloA hhiB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_pair_loop2.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxka, hidxkb, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update loA hiB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun e => Std.U64.wrapping_shr (getB e) 32#u32)
          (fun e => cast32_64_val (getA e)) (fun e => wshr32_val (getB e)) hloA hhiB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext5_dot_pair_loop2.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_pair_loop3.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxka, hidxkb,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update loA hiB
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getA e)))
          (fun e => Std.U64.wrapping_shr (getB e) 32#u32)
          (fun e => cast32_64_val (getA e)) (fun e => wshr32_val (getB e)) hloA hhiB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext5_dot_pair_loop3.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec hiA loB hhiA hloB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_pair_loop4.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxka, hidxkb, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update hiA loB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getB e)))
          (fun e => wshr32_val (getA e)) (fun e => cast32_64_val (getB e)) hhiA hloB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext5_dot_pair_loop4.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_pair_loop5.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxka, hidxkb,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update hiA loB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun e => UScalar.cast .U64 (UScalar.cast .U32 (getB e)))
          (fun e => wshr32_val (getA e)) (fun e => cast32_64_val (getB e)) hhiA hloB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext5_dot_pair_loop5.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    (fun a b n0 k0 S0 hl hbd h0 => borrow_pass_spec hiA hiB hhiA hhiB _ _
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_pair_loop6.body
        simp only [hge4 pa ha, hge4 pb hb, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pa 1#usize 1 rfl (by omega),
          slice_idx_k pa 2#usize 2 rfl (by omega), slice_idx_k pa 3#usize 3 rfl (by omega),
          slice_idx_k pb 0#usize 0 rfl (by omega), slice_idx_k pb 1#usize 1 rfl (by omega),
          slice_idx_k pb 2#usize 2 rfl (by omega), slice_idx_k pb 3#usize 3 rfl (by omega),
          hidxka, hidxkb, slice_drop_ok pa 4#usize (by change 4 ≤ _; exact ha),
          slice_drop_ok pb 4#usize (by change 4 ≤ _; exact hb), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step4_borrow_update hiA hiB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun e => Std.U64.wrapping_shr (getB e) 32#u32)
          (fun e => wshr32_val (getA e)) (fun e => wshr32_val (getB e)) hhiA hhiB n k pa pb S hk h⟩)
      (fun n k pa pb hlt => by
        unfold goldilocks.ext5_dot_pair_loop6.body
        by_cases ca : Slice.len pa ≥ 4#usize
        · have cb : ¬ Slice.len pb ≥ 4#usize := fun h => hdone4 pa pb hlt ⟨ca, h⟩; simp [ca, cb]
        · simp [ca])
      (fun n k pa pb S ha hb hk h => by
        unfold goldilocks.ext5_dot_pair_loop7.body
        simp only [slice_is_empty_eq, show pa.val.length ≠ 0 by omega, show pb.val.length ≠ 0 by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte,
          slice_idx_k pa 0#usize 0 rfl (by omega), slice_idx_k pb 0#usize 0 rfl (by omega), hidxka, hidxkb,
          slice_drop_ok pa 1#usize (by change 1 ≤ _; omega),
          slice_drop_ok pb 1#usize (by change 1 ≤ _; omega), lift, ite_ok_eq, bind_ok]
        exact ⟨_, _, rfl, step1_borrow_update hiA hiB
          (fun e => Std.U64.wrapping_shr (getA e) 32#u32)
          (fun e => Std.U64.wrapping_shr (getB e) 32#u32)
          (fun e => wshr32_val (getA e)) (fun e => wshr32_val (getB e)) hhiA hhiB n k _ _ S hk h⟩)
      (fun n k pa pb h0 => by
        unfold goldilocks.ext5_dot_pair_loop7.body
        simp only [slice_is_empty_eq, bind_ok]
        rcases Nat.min_eq_zero_iff.mp h0 with h | h <;> simp [h])
      a b n0 k0 S0 hl hbd h0)
    a b hlen hmax
  refine ⟨r, ?_, hrc, hrv⟩
  have hnga : ¬ ka ≥ 5#usize := by change ¬ 5 ≤ ka.val; omega
  have hngb : ¬ kb ≥ 5#usize := by change ¬ 5 ≤ kb.val; omega
  unfold goldilocks.ext5_dot_pair
  unfold goldilocks.ext5_dot_pair_loop0 goldilocks.ext5_dot_pair_loop1
    goldilocks.ext5_dot_pair_loop2 goldilocks.ext5_dot_pair_loop3
    goldilocks.ext5_dot_pair_loop4 goldilocks.ext5_dot_pair_loop5
    goldilocks.ext5_dot_pair_loop6 goldilocks.ext5_dot_pair_loop7
  simp only [hnga, hngb, ↓reduceIte]
  exact hr

private theorem ext5_dot_chunk_correct (a b : Slice goldilocks.GoldilocksExt5)
    (hlen : a.val.length = b.val.length) (hmax : a.val.length ≤ 1048576) :
    ∃ r, goldilocks.ext5_dot_chunk a b = .ok r ∧ CanonE5 r ∧
      absE5 r = ∑ i ∈ Finset.range a.val.length, absE5 (a.val.getD i default) * absE5 (b.val.getD i default) := by
  obtain ⟨p00, hp00, c00, v00⟩ := ext5_dot_pair_correct a b 0#usize 0#usize (by decide) (by decide) hlen hmax
  obtain ⟨p01, hp01, c01, v01⟩ := ext5_dot_pair_correct a b 0#usize 1#usize (by decide) (by decide) hlen hmax
  obtain ⟨p10, hp10, c10, v10⟩ := ext5_dot_pair_correct a b 1#usize 0#usize (by decide) (by decide) hlen hmax
  obtain ⟨p02, hp02, c02, v02⟩ := ext5_dot_pair_correct a b 0#usize 2#usize (by decide) (by decide) hlen hmax
  obtain ⟨p11, hp11, c11, v11⟩ := ext5_dot_pair_correct a b 1#usize 1#usize (by decide) (by decide) hlen hmax
  obtain ⟨p20, hp20, c20, v20⟩ := ext5_dot_pair_correct a b 2#usize 0#usize (by decide) (by decide) hlen hmax
  obtain ⟨p03, hp03, c03, v03⟩ := ext5_dot_pair_correct a b 0#usize 3#usize (by decide) (by decide) hlen hmax
  obtain ⟨p12, hp12, c12, v12⟩ := ext5_dot_pair_correct a b 1#usize 2#usize (by decide) (by decide) hlen hmax
  obtain ⟨p21, hp21, c21, v21⟩ := ext5_dot_pair_correct a b 2#usize 1#usize (by decide) (by decide) hlen hmax
  obtain ⟨p30, hp30, c30, v30⟩ := ext5_dot_pair_correct a b 3#usize 0#usize (by decide) (by decide) hlen hmax
  obtain ⟨p04, hp04, c04, v04⟩ := ext5_dot_pair_correct a b 0#usize 4#usize (by decide) (by decide) hlen hmax
  obtain ⟨p13, hp13, c13, v13⟩ := ext5_dot_pair_correct a b 1#usize 3#usize (by decide) (by decide) hlen hmax
  obtain ⟨p22, hp22, c22, v22⟩ := ext5_dot_pair_correct a b 2#usize 2#usize (by decide) (by decide) hlen hmax
  obtain ⟨p31, hp31, c31, v31⟩ := ext5_dot_pair_correct a b 3#usize 1#usize (by decide) (by decide) hlen hmax
  obtain ⟨p40, hp40, c40, v40⟩ := ext5_dot_pair_correct a b 4#usize 0#usize (by decide) (by decide) hlen hmax
  obtain ⟨p14, hp14, c14, v14⟩ := ext5_dot_pair_correct a b 1#usize 4#usize (by decide) (by decide) hlen hmax
  obtain ⟨p23, hp23, c23, v23⟩ := ext5_dot_pair_correct a b 2#usize 3#usize (by decide) (by decide) hlen hmax
  obtain ⟨p32, hp32, c32, v32⟩ := ext5_dot_pair_correct a b 3#usize 2#usize (by decide) (by decide) hlen hmax
  obtain ⟨p41, hp41, c41, v41⟩ := ext5_dot_pair_correct a b 4#usize 1#usize (by decide) (by decide) hlen hmax
  obtain ⟨p24, hp24, c24, v24⟩ := ext5_dot_pair_correct a b 2#usize 4#usize (by decide) (by decide) hlen hmax
  obtain ⟨p33, hp33, c33, v33⟩ := ext5_dot_pair_correct a b 3#usize 3#usize (by decide) (by decide) hlen hmax
  obtain ⟨p42, hp42, c42, v42⟩ := ext5_dot_pair_correct a b 4#usize 2#usize (by decide) (by decide) hlen hmax
  obtain ⟨p34, hp34, c34, v34⟩ := ext5_dot_pair_correct a b 3#usize 4#usize (by decide) (by decide) hlen hmax
  obtain ⟨p43, hp43, c43, v43⟩ := ext5_dot_pair_correct a b 4#usize 3#usize (by decide) (by decide) hlen hmax
  obtain ⟨p44, hp44, c44, v44⟩ := ext5_dot_pair_correct a b 4#usize 4#usize (by decide) (by decide) hlen hmax
  obtain ⟨d1, hd1, cd1, vd1⟩ := add_raw_correct p01 p10 c01 c10
  obtain ⟨t2, ht2, ct2, vt2⟩ := add_raw_correct p02 p11 c02 c11
  obtain ⟨d2, hd2, cd2, vd2⟩ := add_raw_correct t2 p20 ct2 c20
  obtain ⟨t3a, ht3a, ct3a, vt3a⟩ := add_raw_correct p03 p12 c03 c12
  obtain ⟨t3b, ht3b, ct3b, vt3b⟩ := add_raw_correct p21 p30 c21 c30
  obtain ⟨d3, hd3, cd3, vd3⟩ := add_raw_correct t3a t3b ct3a ct3b
  obtain ⟨t4a, ht4a, ct4a, vt4a⟩ := add_raw_correct p04 p13 c04 c13
  obtain ⟨t4b, ht4b, ct4b, vt4b⟩ := add_raw_correct p22 p31 c22 c31
  obtain ⟨t4c, ht4c, ct4c, vt4c⟩ := add_raw_correct t4a t4b ct4a ct4b
  obtain ⟨d4, hd4, cd4, vd4⟩ := add_raw_correct t4c p40 ct4c c40
  obtain ⟨t5a, ht5a, ct5a, vt5a⟩ := add_raw_correct p14 p23 c14 c23
  obtain ⟨t5b, ht5b, ct5b, vt5b⟩ := add_raw_correct p32 p41 c32 c41
  obtain ⟨d5, hd5, cd5, vd5⟩ := add_raw_correct t5a t5b ct5a ct5b
  obtain ⟨t6, ht6, ct6, vt6⟩ := add_raw_correct p24 p33 c24 c33
  obtain ⟨d6, hd6, cd6, vd6⟩ := add_raw_correct t6 p42 ct6 c42
  obtain ⟨d7, hd7, cd7, vd7⟩ := add_raw_correct p34 p43 c34 c43
  obtain ⟨m5, hm5, cm5, vm5⟩ := mul3_raw_correct d5
  obtain ⟨r0, hr0, cr0, vr0⟩ := add_raw_correct p00 m5 c00 cm5
  obtain ⟨m6, hm6, cm6, vm6⟩ := mul3_raw_correct d6
  obtain ⟨r1, hr1, cr1, vr1⟩ := add_raw_correct d1 m6 cd1 cm6
  obtain ⟨m7, hm7, cm7, vm7⟩ := mul3_raw_correct d7
  obtain ⟨r2, hr2, cr2, vr2⟩ := add_raw_correct d2 m7 cd2 cm7
  obtain ⟨m8, hm8, cm8, vm8⟩ := mul3_raw_correct p44
  obtain ⟨r3, hr3, cr3, vr3⟩ := add_raw_correct d3 m8 cd3 cm8
  refine ⟨Array.make 5#usize [r0, r1, r2, r3, d4], ?_, make5_spec r0 r1 r2 r3 d4 cr0 cr1 cr2 cr3 cd4, ?_⟩
  · unfold goldilocks.ext5_dot_chunk
    simp only [hp00, hp01, hp10, hp02, hp11, hp20, hp03, hp12, hp21, hp30,
      hp04, hp13, hp22, hp31, hp40, hp14, hp23, hp32, hp41, hp24, hp33, hp42, hp34, hp43, hp44,
      hd1, ht2, hd2, ht3a, ht3b, hd3, ht4a, ht4b, ht4c, hd4, ht5a, ht5b, hd5, ht6, hd6, hd7,
      hm5, hr0, hm6, hr1, hm7, hr2, hm8, hr3, bind_ok]
  · have hsum_rhs : ∑ i ∈ Finset.range a.val.length,
        absE5 (a.val.getD i default) * absE5 (b.val.getD i default) =
        embed5 (fun k => ∑ i ∈ Finset.range a.val.length,
          if k = 0 then (c5 (a.val.getD i default) 0 : FGL) * c5 (b.val.getD i default) 0 +
            3 * (c5 (a.val.getD i default) 1 * c5 (b.val.getD i default) 4 + c5 (a.val.getD i default) 2 * c5 (b.val.getD i default) 3 +
              c5 (a.val.getD i default) 3 * c5 (b.val.getD i default) 2 + c5 (a.val.getD i default) 4 * c5 (b.val.getD i default) 1)
          else if k = 1 then c5 (a.val.getD i default) 0 * c5 (b.val.getD i default) 1 + c5 (a.val.getD i default) 1 * c5 (b.val.getD i default) 0 +
            3 * (c5 (a.val.getD i default) 2 * c5 (b.val.getD i default) 4 + c5 (a.val.getD i default) 3 * c5 (b.val.getD i default) 3 +
              c5 (a.val.getD i default) 4 * c5 (b.val.getD i default) 2)
          else if k = 2 then c5 (a.val.getD i default) 0 * c5 (b.val.getD i default) 2 + c5 (a.val.getD i default) 1 * c5 (b.val.getD i default) 1 +
            c5 (a.val.getD i default) 2 * c5 (b.val.getD i default) 0 +
            3 * (c5 (a.val.getD i default) 3 * c5 (b.val.getD i default) 4 + c5 (a.val.getD i default) 4 * c5 (b.val.getD i default) 3)
          else if k = 3 then c5 (a.val.getD i default) 0 * c5 (b.val.getD i default) 3 + c5 (a.val.getD i default) 1 * c5 (b.val.getD i default) 2 +
            c5 (a.val.getD i default) 2 * c5 (b.val.getD i default) 1 + c5 (a.val.getD i default) 3 * c5 (b.val.getD i default) 0 +
            3 * (c5 (a.val.getD i default) 4 * c5 (b.val.getD i default) 4)
          else c5 (a.val.getD i default) 0 * c5 (b.val.getD i default) 4 + c5 (a.val.getD i default) 1 * c5 (b.val.getD i default) 3 +
            c5 (a.val.getD i default) 2 * c5 (b.val.getD i default) 2 + c5 (a.val.getD i default) 3 * c5 (b.val.getD i default) 1 +
            c5 (a.val.getD i default) 4 * c5 (b.val.getD i default) 0) := by
      have h1 : ∀ i, absE5 (a.val.getD i default) * absE5 (b.val.getD i default) =
          embed5 (fun k =>
            if k = 0 then (c5 (a.val.getD i default) 0 : FGL) * c5 (b.val.getD i default) 0 +
              3 * (c5 (a.val.getD i default) 1 * c5 (b.val.getD i default) 4 + c5 (a.val.getD i default) 2 * c5 (b.val.getD i default) 3 +
                c5 (a.val.getD i default) 3 * c5 (b.val.getD i default) 2 + c5 (a.val.getD i default) 4 * c5 (b.val.getD i default) 1)
            else if k = 1 then c5 (a.val.getD i default) 0 * c5 (b.val.getD i default) 1 + c5 (a.val.getD i default) 1 * c5 (b.val.getD i default) 0 +
              3 * (c5 (a.val.getD i default) 2 * c5 (b.val.getD i default) 4 + c5 (a.val.getD i default) 3 * c5 (b.val.getD i default) 3 +
                c5 (a.val.getD i default) 4 * c5 (b.val.getD i default) 2)
            else if k = 2 then c5 (a.val.getD i default) 0 * c5 (b.val.getD i default) 2 + c5 (a.val.getD i default) 1 * c5 (b.val.getD i default) 1 +
              c5 (a.val.getD i default) 2 * c5 (b.val.getD i default) 0 +
              3 * (c5 (a.val.getD i default) 3 * c5 (b.val.getD i default) 4 + c5 (a.val.getD i default) 4 * c5 (b.val.getD i default) 3)
            else if k = 3 then c5 (a.val.getD i default) 0 * c5 (b.val.getD i default) 3 + c5 (a.val.getD i default) 1 * c5 (b.val.getD i default) 2 +
              c5 (a.val.getD i default) 2 * c5 (b.val.getD i default) 1 + c5 (a.val.getD i default) 3 * c5 (b.val.getD i default) 0 +
              3 * (c5 (a.val.getD i default) 4 * c5 (b.val.getD i default) 4)
            else c5 (a.val.getD i default) 0 * c5 (b.val.getD i default) 4 + c5 (a.val.getD i default) 1 * c5 (b.val.getD i default) 3 +
              c5 (a.val.getD i default) 2 * c5 (b.val.getD i default) 2 + c5 (a.val.getD i default) 3 * c5 (b.val.getD i default) 1 +
              c5 (a.val.getD i default) 4 * c5 (b.val.getD i default) 0) :=
        fun i => (embed5_mul _ _).symm
      simp_rw [h1]
      unfold embed5
      simp only [map_sum, Finset.sum_mul, Finset.sum_add_distrib]
    rw [hsum_rhs]
    unfold absE5
    refine embed5_congr fun k hk => ?_
    interval_cases k
    · change (r0.val : FGL) = _
      rw [vr0, vm5, vd5, vt5a, vt5b, v00, v14, v23, v32, v41]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ↓reduceIte,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
        show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl]
      refine Finset.sum_congr rfl fun i _ => by ring
    · change (r1.val : FGL) = _
      rw [vr1, vm6, vd1, vd6, vt6, v01, v10, v24, v33, v42]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
        show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl]
    · change (r2.val : FGL) = _
      rw [vr2, vm7, vd2, vt2, vd7, v02, v11, v20, v34, v43]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
        show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl]
    · change (r3.val : FGL) = _
      rw [vr3, vm8, vd3, vt3a, vt3b, v03, v12, v21, v30, v44]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
        show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl]
      refine Finset.sum_congr rfl fun i _ => by ring
    · change (d4.val : FGL) = _
      rw [vd4, vt4c, vt4a, vt4b, v04, v13, v22, v31, v40]
      simp only [← Finset.sum_add_distrib, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
        show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl]
      refine Finset.sum_congr rfl fun i _ => by ring

private theorem ext5_dot_product_step (sa sb : Slice goldilocks.GoldilocksExt5)
    (acc : goldilocks.GoldilocksExt5) (hpos : 0 < sa.val.length) (heq : sa.val.length = sb.val.length)
    (hacc : CanonE5 acc) :
    let cU : Usize := if Slice.len sa > 524288#usize then 524288#usize else Slice.len sa
    ∃ acc1, goldilocks.GoldilocksExt5.dot_product_loop.body sa sb acc =
        .ok (.cont (sa.drop cU, sb.drop cU, acc1)) ∧
      cU.val = min sa.val.length 524288 ∧
      CanonE5 acc1 ∧
      absE5 acc1 = absE5 acc + ∑ j ∈ Finset.range cU.val,
        absE5 (sa.val.getD j default) * absE5 (sb.val.getD j default) := by
  intro cU
  have hc_ok : (if Slice.len sa > 524288#usize then ok 524288#usize else ok (Slice.len sa)) = ok cU := by
    by_cases h : Slice.len sa > 524288#usize <;> simp [cU, h]
  have hc_val : cU.val = min sa.val.length 524288 := by
    by_cases h : Slice.len sa > 524288#usize
    · have hgt : 524288 < sa.val.length := by simpa [Slice.len_val, Slice.length] using h
      simp [cU, h, Nat.min_eq_right (le_of_lt hgt)]
    · have hle : sa.val.length ≤ 524288 := by
        have : ¬ 524288 < sa.val.length := by simpa [Slice.len_val, Slice.length] using h
        omega
      simp [cU, h, Nat.min_eq_left hle]
  have hc_le : cU.val ≤ sa.val.length := by rw [hc_val]; exact Nat.min_le_left _ _
  have hc_max : cU.val ≤ 524288 := by rw [hc_val]; exact Nat.min_le_right _ _
  obtain ⟨ca, hca, hca_val⟩ := slice_take_ok sa cU hc_le
  obtain ⟨cb, hcb, hcb_val⟩ := slice_take_ok sb cU (by omega)
  have hca_len : ca.val.length = cU.val := by rw [hca_val, List.length_take]; exact Nat.min_eq_left hc_le
  have hcb_len : cb.val.length = cU.val := by rw [hcb_val, List.length_take]; exact Nat.min_eq_left (by omega)
  obtain ⟨part, hpart, hpart_c, hpart_v⟩ := ext5_dot_chunk_correct ca cb (by omega) (by omega)
  obtain ⟨acc1, hacc1, hacc1_c, -, hacc1_v⟩ := ext5_add_correct acc part hacc hpart_c
  refine ⟨acc1, ?_, hc_val, hacc1_c, ?_⟩
  · unfold goldilocks.GoldilocksExt5.dot_product_loop.body
    dsimp only
    simp only [slice_is_empty_eq, show sa.val.length ≠ 0 by omega, show sb.val.length ≠ 0 by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, hc_ok, hca, hcb, hpart, hacc1,
      slice_drop_ok sa cU hc_le, slice_drop_ok sb cU (by omega), bind_ok]
  · rw [hacc1_v, hpart_v, hca_len]
    refine congrArg (absE5 acc + ·) (Finset.sum_congr rfl fun j hj => ?_)
    have hj' : j < cU.val := Finset.mem_range.mp hj
    have hga : ca.val.getD j default = sa.val.getD j default := by
      rw [hca_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte]
    have hgb : cb.val.getD j default = sb.val.getD j default := by
      rw [hcb_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte]
    rw [hga, hgb]

private theorem ext5_dot_product_done (sa sb : Slice goldilocks.GoldilocksExt5)
    (acc : goldilocks.GoldilocksExt5) (hsa0 : sa.val.length = 0) :
    goldilocks.GoldilocksExt5.dot_product_loop.body sa sb acc = .ok (.done acc) := by
  unfold goldilocks.GoldilocksExt5.dot_product_loop.body
  simp only [slice_is_empty_eq, hsa0, decide_true, ↓reduceIte, bind_ok]

/-- **`GoldilocksExt5::dot_product`** computes `∑_{i < min a.len b.len} a[i] * b[i]` in `EGL5`. -/
theorem ext5_dot_product_correct (a b : Slice goldilocks.GoldilocksExt5) :
    ∃ r, goldilocks.GoldilocksExt5.dot_product a b = .ok r ∧ CanonE5 r ∧
      absE5 r = ∑ i ∈ Finset.range (min a.val.length b.val.length),
        absE5 (a.val.getD i default) * absE5 (b.val.getD i default) := by
  unfold goldilocks.GoldilocksExt5.dot_product goldilocks.GoldilocksExt5.dot_product_loop
  set m := min a.val.length b.val.length
  set nU : Usize := if Slice.len a < Slice.len b then Slice.len a else Slice.len b
  have hn_ok : (if Slice.len a < Slice.len b then ok (Slice.len a) else ok (Slice.len b)) = ok nU := by
    by_cases h : Slice.len a < Slice.len b <;> simp [nU, h]
  have hn_val : nU.val = m := by
    by_cases h : Slice.len a < Slice.len b
    · have hlt : a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
      simp [nU, h, m, Nat.min_eq_left (le_of_lt hlt)]
    · have hge : b.val.length ≤ a.val.length := by
        have : ¬ a.val.length < b.val.length := by simpa [Slice.len_val, Slice.length] using h
        omega
      simp [nU, h, m, Nat.min_eq_right hge]
  obtain ⟨a1, hta, ha1_val⟩ := slice_take_ok a nU (by rw [hn_val]; exact Nat.min_le_left _ _)
  obtain ⟨b1, htb, hb1_val⟩ := slice_take_ok b nU (by rw [hn_val]; exact Nat.min_le_right _ _)
  have ha1_len : a1.val.length = m := by rw [ha1_val, List.length_take, hn_val]; exact Nat.min_eq_left (Nat.min_le_left _ _)
  have hb1_len : b1.val.length = m := by rw [hb1_val, List.length_take, hn_val]; exact Nat.min_eq_left (Nat.min_le_right _ _)
  let I : ℕ → (Slice goldilocks.GoldilocksExt5 × Slice goldilocks.GoldilocksExt5 × goldilocks.GoldilocksExt5) → Prop := fun k s =>
    let (sa, sb, acc) := s
    let d := m - sa.val.length
    (sa.val.length + 524287) / 524288 = k ∧ sa.val.length = sb.val.length ∧
    sa.val = a1.val.drop d ∧ sb.val = b1.val.drop d ∧ d ≤ m ∧ CanonE5 acc ∧
    absE5 acc = ∑ i ∈ Finset.range d, absE5 (a1.val.getD i default) * absE5 (b1.val.getD i default)
  let P : goldilocks.GoldilocksExt5 → Prop := fun acc =>
    CanonE5 acc ∧ absE5 acc = ∑ i ∈ Finset.range m, absE5 (a1.val.getD i default) * absE5 (b1.val.getD i default)
  obtain ⟨r, hloop, hrc, hrv⟩ :=
    loop_spec (fun (a1, b1, acc1) => goldilocks.GoldilocksExt5.dot_product_loop.body a1 b1 acc1) I P
      (by
        rintro k ⟨sa, sb, acc⟩ ⟨hk, heq, hsa, hsb, hd, hacc, vacc⟩
        dsimp only at hk heq hsa hsb hd hacc vacc ⊢
        have hpos : 0 < sa.val.length := by omega
        have hsa_le : sa.val.length ≤ m := by rw [hsa, List.length_drop, ha1_len]; omega
        set d := m - sa.val.length
        set cU : Usize := if Slice.len sa > 524288#usize then 524288#usize else Slice.len sa
        obtain ⟨acc1, hstep, hc_val, hacc1_c, hacc1_v⟩ := ext5_dot_product_step sa sb acc hpos heq hacc
        have hc_le : cU.val ≤ sa.val.length := by rw [hc_val]; exact Nat.min_le_left _ _
        have hdrop_len : (sa.drop cU).val.length = sa.val.length - cU.val := by rw [slice_drop_val, List.length_drop]
        have hd' : m - (sa.drop cU).val.length = d + cU.val := by rw [hdrop_len]; omega
        refine ⟨(sa.drop cU, sb.drop cU, acc1), hstep, by rw [hdrop_len, hc_val]; omega,
          by rw [slice_drop_val, slice_drop_val, List.length_drop, List.length_drop]; omega,
          by rw [hd', slice_drop_val, hsa, List.drop_drop],
          by rw [hd', slice_drop_val, hsb, List.drop_drop], by omega, hacc1_c, ?_⟩
        rw [hd', hacc1_v, vacc, Finset.sum_range_add]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        have hga : sa.val.getD j default = a1.val.getD (d + j) default := by
          rw [hsa]; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        have hgb : sb.val.getD j default = b1.val.getD (d + j) default := by
          rw [hsb]; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [hga, hgb])
      (by
        rintro ⟨sa, sb, acc⟩ ⟨hk, heq, _, _, hd, hacc, vacc⟩
        dsimp only at hk heq hd hacc vacc ⊢
        have hsa0 : sa.val.length = 0 := by omega
        exact ⟨acc, ext5_dot_product_done sa sb acc hsa0, hacc, by rw [show m - sa.val.length = m by omega] at vacc; exact vacc⟩)
      ((m + 524287) / 524288) (a1, b1, goldilocks.GoldilocksExt5.ZERO)
      ⟨by rw [ha1_len], by omega,
        by rw [ha1_len, Nat.sub_self, List.drop_zero],
        by rw [ha1_len, Nat.sub_self, List.drop_zero],
        by omega, ext5_zero_correct.1,
        by rw [ha1_len, Nat.sub_self, Finset.range_zero, Finset.sum_empty, ext5_zero_correct.2]⟩
  refine ⟨r, ?_, hrc, ?_⟩
  · dsimp only
    rw [hn_ok, bind_ok, hta, bind_ok, htb, bind_ok]
    exact hloop
  · rw [hrv]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < m := Finset.mem_range.mp hi
    have hga : a1.val.getD i default = a.val.getD i default := by
      rw [ha1_val, hn_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi', ↓reduceIte]
    have hgb : b1.val.getD i default = b.val.getD i default := by
      rw [hb1_val, hn_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi', ↓reduceIte]
    rw [hga, hgb]

/-! ### `GoldilocksExt5` batch inversion, polynomial evaluation, and byte codecs -/

/-- **`GoldilocksExt5::batch_inv`**: Montgomery batch inversion over `EGL5`. -/
theorem ext5_batch_inv_correct (vals scratch : Slice goldilocks.GoldilocksExt5) :
    ∃ (okb : Bool) (vals' scratch' : Slice goldilocks.GoldilocksExt5),
      goldilocks.GoldilocksExt5.batch_inv vals scratch = .ok (okb, vals', scratch') ∧
      (okb = true ↔ vals.val.length = 0 ∨
        (vals.val.length ≤ scratch.val.length ∧ ∀ i < vals.val.length, absE5 (vals.val.getD i default) ≠ 0)) ∧
      (okb = false → vals' = vals) ∧
      (okb = true → vals'.val.length = vals.val.length ∧
        ∀ i < vals.val.length, CanonE5 (vals'.val.getD i default) ∧
          absE5 (vals'.val.getD i default) * absE5 (vals.val.getD i default) = 1) := by
  let N := vals.val.length
  let n : Usize := Slice.len vals
  have hn : n.val = N := by simp [n, N]
  unfold goldilocks.GoldilocksExt5.batch_inv goldilocks.GoldilocksExt5.batch_inv_loop0 goldilocks.GoldilocksExt5.batch_inv_loop1
  by_cases h0 : N = 0
  · have hn0 : n = 0#usize := UScalar.eq_of_val_eq (by rw [hn, h0]; rfl)
    simp only [show Slice.len vals = 0#usize from hn0, ↓reduceIte]
    exact ⟨true, vals, scratch, rfl, ⟨fun _ => Or.inl h0, fun _ => rfl⟩, (fun h => by cases h), fun _ => ⟨rfl, fun i hi => by omega⟩⟩
  · have hn0 : ¬ (Slice.len vals = 0#usize) := fun h => h0 (by have := congrArg UScalar.val h; simp only [Slice.len_val, Slice.length] at this; exact this)
    simp only [hn0, ↓reduceIte]
    by_cases hsc : scratch.val.length < N
    · have hsc' : Slice.len scratch < Slice.len vals := by
        change (Slice.len scratch).val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; exact hsc
      simp only [hsc', ↓reduceIte]
      exact ⟨false, vals, scratch, rfl, ⟨(fun h => by cases h), (by rintro (he | ⟨hle, _⟩) <;> omega)⟩,
        fun _ => rfl, fun h => by cases h⟩
    · have hsc' : ¬ (Slice.len scratch < Slice.len vals) := by
        intro h; change (Slice.len scratch).val < (Slice.len vals).val at h
        simp only [Slice.len_val, Slice.length] at h; omega
      simp only [hsc', ↓reduceIte]
      obtain ⟨sc1, bk, hmut, hsc1_val⟩ := slice_index_mut_take_ok scratch (Slice.len vals) (by simp only [Slice.len_val, Slice.length]; omega)
      have hsc1_len : sc1.val.length = N := by rw [hsc1_val, List.length_take]; simp only [Slice.len_val, Slice.length]; omega
      simp only [hmut, bind_ok]
      let I0 : ℕ → (Slice goldilocks.GoldilocksExt5 × goldilocks.GoldilocksExt5 × Usize) → Prop := fun k s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ k = N - i.val ∧ sc.val.length = N ∧ CanonE5 acc ∧
        absE5 acc = ∏ m ∈ Finset.range i.val, absE5 (vals.val.getD m default) ∧
        ∀ m < i.val, absE5 (sc.val.getD m default) = ∏ t ∈ Finset.range m, absE5 (vals.val.getD t default)
      let P0 : (Slice goldilocks.GoldilocksExt5 × goldilocks.GoldilocksExt5) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ CanonE5 acc ∧
        absE5 acc = ∏ m ∈ Finset.range N, absE5 (vals.val.getD m default) ∧
        ∀ m < N, absE5 (sc.val.getD m default) = ∏ t ∈ Finset.range m, absE5 (vals.val.getD t default)
      obtain ⟨⟨sc2, acc⟩, hl0, hsc2_len, hacc, vacc, hpref⟩ :=
        loop_spec (fun (sc, acc, i) => goldilocks.GoldilocksExt5.batch_inv_loop0.body vals (Slice.len vals) sc acc i) I0 P0
          (by
            rintro k ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hi : i < Slice.len vals := by change i.val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; omega
            have hiN : i.val < N := by omega
            obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i acc (by omega)
            obtain ⟨acc1, hmul, hacc1_c, hacc1_v⟩ := ext5_mul_correct acc (vals.val.getD i.val default)
            have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
              add_usize_val (L := n) (by change i.val + 1 ≤ n.val; rw [hn]; omega)
            unfold goldilocks.GoldilocksExt5.batch_inv_loop0.body
            simp only [hi, ↓reduceIte, hupd, slice_idx_ok vals i hiN, hmul, lift, bind_ok]
            refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hsc', List.length_set]; exact hsl,
              hacc1_c, by rw [hacc1_v, vacc, his, Finset.prod_range_succ], ?_⟩
            intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi; rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]; exact vacc
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]; exact hpref m (by omega))
          (by
            rintro ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hni : ¬ i < Slice.len vals := by change ¬ i.val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; omega
            have heq : i.val = N := by omega
            unfold goldilocks.GoldilocksExt5.batch_inv_loop0.body
            simp only [hni, ↓reduceIte]
            exact ⟨(sc, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩)
          N (sc1, goldilocks.GoldilocksExt5.ONE, 0#usize)
          ⟨Nat.zero_le _, by simp, hsc1_len, ext5_one_correct.1, by simp [ext5_one_correct.2],
            fun m hm => by change m < 0 at hm; omega⟩
      simp only [hl0, Std.bind_tc_ok, bind_ok, uncurry_pair]
      have hzero_iff : absE5 acc = 0 ↔ ∃ i < N, absE5 (vals.val.getD i default) = 0 := by
        rw [vacc, Finset.prod_eq_zero_iff]; simp only [Finset.mem_range]
      by_cases haz : absE5 acc = 0
      · rw [(ext5_try_inv_correct acc hacc).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        exact ⟨false, vals, bk sc2, rfl, ⟨(fun h => by cases h), (by rintro (he | ⟨_, hall⟩); exact absurd he h0; exact absurd hkz (hall k hk))⟩,
          fun _ => rfl, fun h => by cases h⟩
      · obtain ⟨v, ev, _, vv, -⟩ := (ext5_try_inv_correct acc hacc).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, absE5 (vals.val.getD i default) ≠ 0 := fun i hi hiz => haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice goldilocks.GoldilocksExt5 × goldilocks.GoldilocksExt5 × Usize) → Prop := fun k s =>
          let (vs, inv, j) := s
          j.val = k ∧ j.val ≤ N ∧ vs.val.length = N ∧
          absE5 inv * (∏ m ∈ Finset.range j.val, absE5 (vals.val.getD m default)) = 1 ∧
          (∀ m < j.val, vs.val.getD m default = vals.val.getD m default) ∧
          (∀ m, j.val ≤ m → m < N → CanonE5 (vs.val.getD m default) ∧
            absE5 (vs.val.getD m default) * absE5 (vals.val.getD m default) = 1)
        let P1 : Slice goldilocks.GoldilocksExt5 → Prop := fun vs =>
          vs.val.length = N ∧ ∀ m < N, CanonE5 (vs.val.getD m default) ∧
            absE5 (vs.val.getD m default) * absE5 (vals.val.getD m default) = 1
        obtain ⟨vals1, hl1, hv1_len, hv1_inv⟩ :=
          loop_spec (fun (vs, inv, j) => goldilocks.GoldilocksExt5.batch_inv_loop1.body sc2 vs inv j) I1 P1
            (by
              rintro k ⟨vs, inv, j⟩ ⟨hj, hle, hvsl, vinv, hlo, hhi⟩
              have hpos : j > 0#usize := by change 0 < j.val; omega
              have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = k := by
                rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = k; omega
              have hkN : k < N := by omega
              have hcur_eq : vs.val.getD k default = vals.val.getD k default := hlo k (by omega)
              obtain ⟨val_k, hmk, cmk, vmk⟩ := ext5_mul_correct (sc2.val.getD k default) inv
              obtain ⟨vs', hupd, hvs'⟩ := slice_update_ok vs (core.num.Usize.wrapping_sub j 1#usize) val_k (by rw [hj1]; omega)
              obtain ⟨inv1, hmi, _, vmi⟩ := ext5_mul_correct inv (vs.val.getD k default)
              unfold goldilocks.GoldilocksExt5.batch_inv_loop1.body
              simp only [hpos, ↓reduceIte, lift, bind_ok,
                slice_idx_k vs (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                slice_idx_k sc2 (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                hmk, hupd, hmi]
              have hprod_step : (∏ m ∈ Finset.range (k + 1), absE5 (vals.val.getD m default)) =
                  (∏ m ∈ Finset.range k, absE5 (vals.val.getD m default)) * absE5 (vals.val.getD k default) :=
                Finset.prod_range_succ _ k
              rw [hj, hprod_step] at vinv
              refine ⟨_, rfl, hj1, by omega, by rw [hvs', List.length_set]; exact hvsl, ?_, ?_, ?_⟩
              · rw [hj1, vmi, hcur_eq]; linear_combination vinv
              · intro m hm; rw [hj1] at hm; rw [hvs', hj1]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ m by omega)]
                exact hlo m (by omega)
              · intro m hm hlt; rw [hj1] at hm; rw [hvs', hj1]
                by_cases hmk' : m = k
                · subst m
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                  refine ⟨cmk, ?_⟩
                  rw [vmk, hpref k hkN]; linear_combination vinv
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk')]
                  exact hhi m (by omega) hlt)
            (by
              rintro ⟨vs, inv, j⟩ ⟨hj, _, hvsl, _, _, hhi⟩
              have hnpos : ¬ (j > 0#usize) := by change ¬ 0 < j.val; omega
              unfold goldilocks.GoldilocksExt5.batch_inv_loop1.body
              simp only [hnpos, ↓reduceIte]
              exact ⟨vs, rfl, hvsl, fun m hm => hhi m (by omega) hm⟩)
            N (vals, v, Slice.len vals)
            ⟨by simp [N], by simp [N], rfl, by simp only [Slice.len_val, Slice.length]; rw [← vacc, mul_comm]; exact vv,
              fun _ _ => rfl, fun m hm hlt => by simp only [Slice.len_val, Slice.length] at hm; omega⟩
        simp only [hl1, bind_ok]
        exact ⟨true, vals1, bk sc2, rfl, ⟨fun _ => Or.inr ⟨by omega, hall_nz⟩, fun _ => rfl⟩,
          (fun h => by cases h), fun _ => ⟨hv1_len, hv1_inv⟩⟩

/-- **`GoldilocksExt5::batch_inv_into`**: writes inverses of `xs` into `out`, returning `true` iff
`out.len = xs.len` and every entry of `xs` is nonzero. -/
theorem ext5_batch_inv_into_correct (xs out : Slice goldilocks.GoldilocksExt5) :
    ∃ (okb : Bool) (out' : Slice goldilocks.GoldilocksExt5),
      goldilocks.GoldilocksExt5.batch_inv_into xs out = .ok (okb, out') ∧
      (okb = true ↔ out.val.length = xs.val.length ∧
        ∀ i < xs.val.length, absE5 (xs.val.getD i default) ≠ 0) ∧
      (okb = true → out'.val.length = xs.val.length ∧
        ∀ i < xs.val.length, CanonE5 (out'.val.getD i default) ∧
          absE5 (out'.val.getD i default) * absE5 (xs.val.getD i default) = 1) := by
  let N := xs.val.length
  let n : Usize := Slice.len xs
  have hn : n.val = N := by simp [n, N]
  unfold goldilocks.GoldilocksExt5.batch_inv_into goldilocks.GoldilocksExt5.batch_inv_into_loop0
    goldilocks.GoldilocksExt5.batch_inv_into_loop1
  by_cases hne_len : (Slice.len out != Slice.len xs) = true
  · have hneq : out.val.length ≠ N := by
      intro e; exact bne_iff_ne.mp hne_len (UScalar.eq_of_val_eq (by simpa [Slice.len_val, Slice.length, N] using e))
    simp only [hne_len, ↓reduceIte]
    exact ⟨false, out, rfl, ⟨(fun h => by cases h), fun h => absurd h.1 hneq⟩, (fun h => by cases h)⟩
  · have heq_len : out.val.length = N := by
      have h : Slice.len out = Slice.len xs := by by_contra h'; exact hne_len (bne_iff_ne.mpr h')
      have hv := congrArg UScalar.val h; simpa [Slice.len_val, Slice.length, N] using hv
    simp only [hne_len, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : N = 0
    · have hn0 : n = 0#usize := UScalar.eq_of_val_eq (by rw [hn, h0]; rfl)
      simp only [show Slice.len xs = 0#usize from hn0, ↓reduceIte]
      exact ⟨true, out, rfl, ⟨fun _ => ⟨heq_len, fun i hi => by omega⟩, fun _ => rfl⟩,
        fun _ => ⟨heq_len, fun i hi => by omega⟩⟩
    · have hn0 : ¬ (Slice.len xs = 0#usize) := fun h =>
        h0 (by have := congrArg UScalar.val h; simp only [Slice.len_val, Slice.length] at this; exact this)
      simp only [hn0, ↓reduceIte]
      let I0 : ℕ → (Slice goldilocks.GoldilocksExt5 × goldilocks.GoldilocksExt5 × Usize) → Prop := fun k s =>
        let (os, acc, i) := s
        i.val ≤ N ∧ k = N - i.val ∧ os.val.length = N ∧ CanonE5 acc ∧
        absE5 acc = ∏ m ∈ Finset.range i.val, absE5 (xs.val.getD m default) ∧
        ∀ m < i.val, absE5 (os.val.getD m default) = ∏ t ∈ Finset.range m, absE5 (xs.val.getD t default)
      let P0 : (Slice goldilocks.GoldilocksExt5 × goldilocks.GoldilocksExt5) → Prop := fun s =>
        let (os, acc) := s
        os.val.length = N ∧ CanonE5 acc ∧
        absE5 acc = ∏ m ∈ Finset.range N, absE5 (xs.val.getD m default) ∧
        ∀ m < N, absE5 (os.val.getD m default) = ∏ t ∈ Finset.range m, absE5 (xs.val.getD t default)
      obtain ⟨⟨out1, acc⟩, hl0, hout1_len, hacc, vacc, hpref⟩ :=
        loop_spec (fun (os, acc, i) => goldilocks.GoldilocksExt5.batch_inv_into_loop0.body xs (Slice.len xs) os acc i) I0 P0
          (by
            rintro k ⟨os, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hi : i < Slice.len xs := by change i.val < (Slice.len xs).val; simp only [Slice.len_val, Slice.length]; omega
            have hiN : i.val < N := by omega
            obtain ⟨os', hupd, hos'⟩ := slice_update_ok os i acc (by omega)
            obtain ⟨acc1, hmul, hacc1_c, hacc1_v⟩ := ext5_mul_correct acc (xs.val.getD i.val default)
            have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
              add_usize_val (L := n) (by change i.val + 1 ≤ n.val; rw [hn]; omega)
            unfold goldilocks.GoldilocksExt5.batch_inv_into_loop0.body
            simp only [hi, ↓reduceIte, hupd, slice_idx_ok xs i hiN, hmul, lift, bind_ok]
            refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hos', List.length_set]; exact hsl,
              hacc1_c, by rw [hacc1_v, vacc, his, Finset.prod_range_succ], ?_⟩
            intro m hm; rw [his] at hm; rw [hos']
            by_cases hmi : m = i.val
            · subst hmi; rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]; exact vacc
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]; exact hpref m (by omega))
          (by
            rintro ⟨os, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hni : ¬ i < Slice.len xs := by change ¬ i.val < (Slice.len xs).val; simp only [Slice.len_val, Slice.length]; omega
            have heq : i.val = N := by omega
            unfold goldilocks.GoldilocksExt5.batch_inv_into_loop0.body
            simp only [hni, ↓reduceIte]
            exact ⟨(os, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩)
          N (out, goldilocks.GoldilocksExt5.ONE, 0#usize)
          ⟨Nat.zero_le _, by simp, heq_len, ext5_one_correct.1, by simp [ext5_one_correct.2],
            fun m hm => by change m < 0 at hm; omega⟩
      simp only [hl0, Std.bind_tc_ok, bind_ok, uncurry_pair]
      have hzero_iff : absE5 acc = 0 ↔ ∃ i < N, absE5 (xs.val.getD i default) = 0 := by
        rw [vacc, Finset.prod_eq_zero_iff]; simp only [Finset.mem_range]
      by_cases haz : absE5 acc = 0
      · rw [(ext5_try_inv_correct acc hacc).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        exact ⟨false, out1, rfl, ⟨(fun h => by cases h), fun h => absurd hkz (h.2 k hk)⟩, (fun h => by cases h)⟩
      · obtain ⟨v, ev, _, vv, -⟩ := (ext5_try_inv_correct acc hacc).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, absE5 (xs.val.getD i default) ≠ 0 := fun i hi hiz => haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice goldilocks.GoldilocksExt5 × goldilocks.GoldilocksExt5 × Usize) → Prop := fun k s =>
          let (os, inv, j) := s
          j.val = k ∧ j.val ≤ N ∧ os.val.length = N ∧
          absE5 inv * (∏ m ∈ Finset.range j.val, absE5 (xs.val.getD m default)) = 1 ∧
          (∀ m < j.val, absE5 (os.val.getD m default) = ∏ t ∈ Finset.range m, absE5 (xs.val.getD t default)) ∧
          (∀ m, j.val ≤ m → m < N → CanonE5 (os.val.getD m default) ∧
            absE5 (os.val.getD m default) * absE5 (xs.val.getD m default) = 1)
        let P1 : Slice goldilocks.GoldilocksExt5 → Prop := fun os =>
          os.val.length = N ∧ ∀ m < N, CanonE5 (os.val.getD m default) ∧
            absE5 (os.val.getD m default) * absE5 (xs.val.getD m default) = 1
        obtain ⟨out2, hl1, hout2_len, hout2_inv⟩ :=
          loop_spec (fun (os, inv, j) => goldilocks.GoldilocksExt5.batch_inv_into_loop1.body xs os inv j) I1 P1
            (by
              rintro k ⟨os, inv, j⟩ ⟨hj, hle, hosl, vinv, hlo, hhi⟩
              have hpos : j > 0#usize := by change 0 < j.val; omega
              have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = k := by
                rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = k; omega
              have hkN : k < N := by omega
              obtain ⟨val_k, hmk, cmk, vmk⟩ := ext5_mul_correct (os.val.getD k default) inv
              obtain ⟨os', hupd, hos'⟩ := slice_update_ok os (core.num.Usize.wrapping_sub j 1#usize) val_k (by rw [hj1]; omega)
              obtain ⟨inv1, hmi, _, vmi⟩ := ext5_mul_correct inv (xs.val.getD k default)
              unfold goldilocks.GoldilocksExt5.batch_inv_into_loop1.body
              simp only [hpos, ↓reduceIte, lift, bind_ok,
                slice_idx_k os (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                slice_idx_k xs (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                hmk, hupd, hmi]
              have hprod_step : (∏ m ∈ Finset.range (k + 1), absE5 (xs.val.getD m default)) =
                  (∏ m ∈ Finset.range k, absE5 (xs.val.getD m default)) * absE5 (xs.val.getD k default) :=
                Finset.prod_range_succ _ k
              rw [hj, hprod_step] at vinv
              refine ⟨_, rfl, hj1, by omega, by rw [hos', List.length_set]; exact hosl, ?_, ?_, ?_⟩
              · rw [hj1, vmi]; linear_combination vinv
              · intro m hm; rw [hj1] at hm; rw [hos', hj1]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ m by omega)]
                exact hlo m (by omega)
              · intro m hm hlt; rw [hj1] at hm; rw [hos', hj1]
                by_cases hmk' : m = k
                · subst m
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                  refine ⟨cmk, ?_⟩
                  rw [vmk, hlo k (by omega)]; linear_combination vinv
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk')]
                  exact hhi m (by omega) hlt)
            (by
              rintro ⟨os, inv, j⟩ ⟨hj, _, hosl, _, _, hhi⟩
              have hnpos : ¬ (j > 0#usize) := by change ¬ 0 < j.val; omega
              unfold goldilocks.GoldilocksExt5.batch_inv_into_loop1.body
              simp only [hnpos, ↓reduceIte]
              exact ⟨os, rfl, hosl, fun m hm => hhi m (by omega) hm⟩)
            N (out1, v, Slice.len xs)
            ⟨by simp [N], by simp [N], hout1_len, by simp only [Slice.len_val, Slice.length]; rw [← vacc, mul_comm]; exact vv,
              fun m hm => hpref m (by simp only [Slice.len_val, Slice.length] at hm; exact hm),
              fun m hm hlt => by simp only [Slice.len_val, Slice.length] at hm; omega⟩
        simp only [hl1, bind_ok]
        exact ⟨true, out2, rfl, ⟨fun _ => ⟨heq_len, hall_nz⟩, fun _ => rfl⟩,
          fun _ => ⟨hout2_len, hout2_inv⟩⟩

/-- **`GoldilocksExt5::batch_inv_vartime`**: Montgomery batch inversion over `EGL5`. -/
theorem ext5_batch_inv_vartime_correct (vals scratch : Slice goldilocks.GoldilocksExt5) :
    ∃ (okb : Bool) (vals' scratch' : Slice goldilocks.GoldilocksExt5),
      goldilocks.GoldilocksExt5.batch_inv_vartime vals scratch = .ok (okb, vals', scratch') ∧
      (okb = true ↔ vals.val.length = 0 ∨
        (vals.val.length ≤ scratch.val.length ∧ ∀ i < vals.val.length, absE5 (vals.val.getD i default) ≠ 0)) ∧
      (okb = false → vals' = vals) ∧
      (okb = true → vals'.val.length = vals.val.length ∧
        ∀ i < vals.val.length, CanonE5 (vals'.val.getD i default) ∧
          absE5 (vals'.val.getD i default) * absE5 (vals.val.getD i default) = 1) := by
  let N := vals.val.length
  let n : Usize := Slice.len vals
  have hn : n.val = N := by simp [n, N]
  unfold goldilocks.GoldilocksExt5.batch_inv_vartime goldilocks.GoldilocksExt5.batch_inv_vartime_loop0 goldilocks.GoldilocksExt5.batch_inv_vartime_loop1
  by_cases h0 : N = 0
  · have hn0 : n = 0#usize := UScalar.eq_of_val_eq (by rw [hn, h0]; rfl)
    simp only [show Slice.len vals = 0#usize from hn0, ↓reduceIte]
    exact ⟨true, vals, scratch, rfl, ⟨fun _ => Or.inl h0, fun _ => rfl⟩, (fun h => by cases h), fun _ => ⟨rfl, fun i hi => by omega⟩⟩
  · have hn0 : ¬ (Slice.len vals = 0#usize) := fun h => h0 (by have := congrArg UScalar.val h; simp only [Slice.len_val, Slice.length] at this; exact this)
    simp only [hn0, ↓reduceIte]
    by_cases hsc : scratch.val.length < N
    · have hsc' : Slice.len scratch < Slice.len vals := by
        change (Slice.len scratch).val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; exact hsc
      simp only [hsc', ↓reduceIte]
      exact ⟨false, vals, scratch, rfl, ⟨(fun h => by cases h), (by rintro (he | ⟨hle, _⟩) <;> omega)⟩,
        fun _ => rfl, fun h => by cases h⟩
    · have hsc' : ¬ (Slice.len scratch < Slice.len vals) := by
        intro h; change (Slice.len scratch).val < (Slice.len vals).val at h
        simp only [Slice.len_val, Slice.length] at h; omega
      simp only [hsc', ↓reduceIte]
      obtain ⟨sc1, bk, hmut, hsc1_val⟩ := slice_index_mut_take_ok scratch (Slice.len vals) (by simp only [Slice.len_val, Slice.length]; omega)
      have hsc1_len : sc1.val.length = N := by rw [hsc1_val, List.length_take]; simp only [Slice.len_val, Slice.length]; omega
      simp only [hmut, bind_ok]
      let I0 : ℕ → (Slice goldilocks.GoldilocksExt5 × goldilocks.GoldilocksExt5 × Usize) → Prop := fun k s =>
        let (sc, acc, i) := s
        i.val ≤ N ∧ k = N - i.val ∧ sc.val.length = N ∧ CanonE5 acc ∧
        absE5 acc = ∏ m ∈ Finset.range i.val, absE5 (vals.val.getD m default) ∧
        ∀ m < i.val, absE5 (sc.val.getD m default) = ∏ t ∈ Finset.range m, absE5 (vals.val.getD t default)
      let P0 : (Slice goldilocks.GoldilocksExt5 × goldilocks.GoldilocksExt5) → Prop := fun s =>
        let (sc, acc) := s
        sc.val.length = N ∧ CanonE5 acc ∧
        absE5 acc = ∏ m ∈ Finset.range N, absE5 (vals.val.getD m default) ∧
        ∀ m < N, absE5 (sc.val.getD m default) = ∏ t ∈ Finset.range m, absE5 (vals.val.getD t default)
      obtain ⟨⟨sc2, acc⟩, hl0, hsc2_len, hacc, vacc, hpref⟩ :=
        loop_spec (fun (sc, acc, i) => goldilocks.GoldilocksExt5.batch_inv_vartime_loop0.body vals (Slice.len vals) sc acc i) I0 P0
          (by
            rintro k ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hi : i < Slice.len vals := by change i.val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; omega
            have hiN : i.val < N := by omega
            obtain ⟨sc', hupd, hsc'⟩ := slice_update_ok sc i acc (by omega)
            obtain ⟨acc1, hmul, hacc1_c, hacc1_v⟩ := ext5_mul_correct acc (vals.val.getD i.val default)
            have his : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
              add_usize_val (L := n) (by change i.val + 1 ≤ n.val; rw [hn]; omega)
            unfold goldilocks.GoldilocksExt5.batch_inv_vartime_loop0.body
            simp only [hi, ↓reduceIte, hupd, slice_idx_ok vals i hiN, hmul, lift, bind_ok]
            refine ⟨_, rfl, by rw [his]; omega, by rw [his]; omega, by rw [hsc', List.length_set]; exact hsl,
              hacc1_c, by rw [hacc1_v, vacc, his, Finset.prod_range_succ], ?_⟩
            intro m hm; rw [his] at hm; rw [hsc']
            by_cases hmi : m = i.val
            · subst hmi; rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]; exact vacc
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmi)]; exact hpref m (by omega))
          (by
            rintro ⟨sc, acc, i⟩ ⟨hle, hk, hsl, hacc, vacc, hpref⟩
            have hni : ¬ i < Slice.len vals := by change ¬ i.val < (Slice.len vals).val; simp only [Slice.len_val, Slice.length]; omega
            have heq : i.val = N := by omega
            unfold goldilocks.GoldilocksExt5.batch_inv_vartime_loop0.body
            simp only [hni, ↓reduceIte]
            exact ⟨(sc, acc), rfl, hsl, hacc, by rw [← heq]; exact vacc, fun m hm => hpref m (by omega)⟩)
          N (sc1, goldilocks.GoldilocksExt5.ONE, 0#usize)
          ⟨Nat.zero_le _, by simp, hsc1_len, ext5_one_correct.1, by simp [ext5_one_correct.2],
            fun m hm => by change m < 0 at hm; omega⟩
      simp only [hl0, Std.bind_tc_ok, bind_ok, uncurry_pair]
      have hzero_iff : absE5 acc = 0 ↔ ∃ i < N, absE5 (vals.val.getD i default) = 0 := by
        rw [vacc, Finset.prod_eq_zero_iff]; simp only [Finset.mem_range]
      by_cases haz : absE5 acc = 0
      · rw [(ext5_try_inv_vartime_correct acc hacc).1 haz, bind_ok]
        obtain ⟨k, hk, hkz⟩ := hzero_iff.mp haz
        exact ⟨false, vals, bk sc2, rfl, ⟨(fun h => by cases h), (by rintro (he | ⟨_, hall⟩); exact absurd he h0; exact absurd hkz (hall k hk))⟩,
          fun _ => rfl, fun h => by cases h⟩
      · obtain ⟨v, ev, _, vv, -⟩ := (ext5_try_inv_vartime_correct acc hacc).2 haz
        rw [ev, bind_ok]
        have hall_nz : ∀ i < N, absE5 (vals.val.getD i default) ≠ 0 := fun i hi hiz => haz (hzero_iff.mpr ⟨i, hi, hiz⟩)
        let I1 : ℕ → (Slice goldilocks.GoldilocksExt5 × goldilocks.GoldilocksExt5 × Usize) → Prop := fun k s =>
          let (vs, inv, j) := s
          j.val = k ∧ j.val ≤ N ∧ vs.val.length = N ∧
          absE5 inv * (∏ m ∈ Finset.range j.val, absE5 (vals.val.getD m default)) = 1 ∧
          (∀ m < j.val, vs.val.getD m default = vals.val.getD m default) ∧
          (∀ m, j.val ≤ m → m < N → CanonE5 (vs.val.getD m default) ∧
            absE5 (vs.val.getD m default) * absE5 (vals.val.getD m default) = 1)
        let P1 : Slice goldilocks.GoldilocksExt5 → Prop := fun vs =>
          vs.val.length = N ∧ ∀ m < N, CanonE5 (vs.val.getD m default) ∧
            absE5 (vs.val.getD m default) * absE5 (vals.val.getD m default) = 1
        obtain ⟨vals1, hl1, hv1_len, hv1_inv⟩ :=
          loop_spec (fun (vs, inv, j) => goldilocks.GoldilocksExt5.batch_inv_vartime_loop1.body sc2 vs inv j) I1 P1
            (by
              rintro k ⟨vs, inv, j⟩ ⟨hj, hle, hvsl, vinv, hlo, hhi⟩
              have hpos : j > 0#usize := by change 0 < j.val; omega
              have hj1 : (core.num.Usize.wrapping_sub j 1#usize).val = k := by
                rw [sub_usize_val (by change 1 ≤ j.val; omega)]; change j.val - 1 = k; omega
              have hkN : k < N := by omega
              have hcur_eq : vs.val.getD k default = vals.val.getD k default := hlo k (by omega)
              obtain ⟨val_k, hmk, cmk, vmk⟩ := ext5_mul_correct (sc2.val.getD k default) inv
              obtain ⟨vs', hupd, hvs'⟩ := slice_update_ok vs (core.num.Usize.wrapping_sub j 1#usize) val_k (by rw [hj1]; omega)
              obtain ⟨inv1, hmi, _, vmi⟩ := ext5_mul_correct inv (vs.val.getD k default)
              unfold goldilocks.GoldilocksExt5.batch_inv_vartime_loop1.body
              simp only [hpos, ↓reduceIte, lift, bind_ok,
                slice_idx_k vs (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                slice_idx_k sc2 (core.num.Usize.wrapping_sub j 1#usize) k hj1 (by omega),
                hmk, hupd, hmi]
              have hprod_step : (∏ m ∈ Finset.range (k + 1), absE5 (vals.val.getD m default)) =
                  (∏ m ∈ Finset.range k, absE5 (vals.val.getD m default)) * absE5 (vals.val.getD k default) :=
                Finset.prod_range_succ _ k
              rw [hj, hprod_step] at vinv
              refine ⟨_, rfl, hj1, by omega, by rw [hvs', List.length_set]; exact hvsl, ?_, ?_, ?_⟩
              · rw [hj1, vmi, hcur_eq]; linear_combination vinv
              · intro m hm; rw [hj1] at hm; rw [hvs', hj1]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show k ≠ m by omega)]
                exact hlo m (by omega)
              · intro m hm hlt; rw [hj1] at hm; rw [hvs', hj1]
                by_cases hmk' : m = k
                · subst m
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
                  refine ⟨cmk, ?_⟩
                  rw [vmk, hpref k hkN]; linear_combination vinv
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk')]
                  exact hhi m (by omega) hlt)
            (by
              rintro ⟨vs, inv, j⟩ ⟨hj, _, hvsl, _, _, hhi⟩
              have hnpos : ¬ (j > 0#usize) := by change ¬ 0 < j.val; omega
              unfold goldilocks.GoldilocksExt5.batch_inv_vartime_loop1.body
              simp only [hnpos, ↓reduceIte]
              exact ⟨vs, rfl, hvsl, fun m hm => hhi m (by omega) hm⟩)
            N (vals, v, Slice.len vals)
            ⟨by simp [N], by simp [N], rfl, by simp only [Slice.len_val, Slice.length]; rw [← vacc, mul_comm]; exact vv,
              fun _ _ => rfl, fun m hm hlt => by simp only [Slice.len_val, Slice.length] at hm; omega⟩
        simp only [hl1, bind_ok]
        exact ⟨true, vals1, bk sc2, rfl, ⟨fun _ => Or.inr ⟨by omega, hall_nz⟩, fun _ => rfl⟩,
          (fun h => by cases h), fun _ => ⟨hv1_len, hv1_inv⟩⟩

/-- Mathematical polynomial evaluation `∑_{j < n} coeffs[j] * x^j` in `EGL5`. -/
noncomputable def polyEvalE5 (coeffs : Slice goldilocks.GoldilocksExt5) (x : EGL5) : EGL5 :=
  ∑ j ∈ Finset.range coeffs.val.length, absE5 (coeffs.val.getD j default) * x ^ j

/-- **`GoldilocksExt5::eval_poly`** evaluates `∑ coeffs[j] * x^j` in `EGL5` via Horner's method
with hoisted `3 * x_k` factors. -/
theorem ext5_eval_poly_correct (coeffs : Slice goldilocks.GoldilocksExt5) (x : goldilocks.GoldilocksExt5)
    (hc : ∀ i < coeffs.val.length, CanonE5 (coeffs.val.getD i default)) :
    ∃ r, goldilocks.GoldilocksExt5.eval_poly coeffs x = .ok r ∧ CanonE5 r ∧
      absE5 r = polyEvalE5 coeffs (absE5 x) := by
  unfold goldilocks.GoldilocksExt5.eval_poly goldilocks.GoldilocksExt5.eval_poly_loop
  obtain ⟨tb1, htb1, _, vtb1⟩ := mul3_raw_correct (x.val.getD 1 default)
  obtain ⟨tb2, htb2, _, vtb2⟩ := mul3_raw_correct (x.val.getD 2 default)
  obtain ⟨tb3, htb3, _, vtb3⟩ := mul3_raw_correct (x.val.getD 3 default)
  obtain ⟨tb4, htb4, _, vtb4⟩ := mul3_raw_correct (x.val.getD 4 default)
  have hrep0 : CanonE5 (Array.repeat 5#usize 0#u64) ∧ absE5 (Array.repeat 5#usize 0#u64) = 0 := by
    have heq : Array.repeat 5#usize 0#u64 = Array.make 5#usize [0#u64, 0#u64, 0#u64, 0#u64, 0#u64] := by
      apply Aeneas.Std.Array.ext; rfl
    rw [heq]; exact ⟨make5_spec _ _ _ _ _ pGL_gt0 pGL_gt0 pGL_gt0 pGL_gt0 pGL_gt0,
      by unfold absE5 embed5; dsimp only; simp [c5_0, c5_1, c5_2, c5_3, c5_4]⟩
  let b0 := x.val.getD 0 default
  let b1 := x.val.getD 1 default
  let b2 := x.val.getD 2 default
  let b3 := x.val.getD 3 default
  let b4 := x.val.getD 4 default
  let I : ℕ → (Array U64 5#usize × Usize) → Prop := fun k s =>
    let (acc, i) := s
    i.val = k ∧ k ≤ coeffs.val.length ∧ CanonE5 acc ∧
    absE5 acc * (absE5 x) ^ k + (∑ j ∈ Finset.range k, absE5 (coeffs.val.getD j default) * (absE5 x) ^ j) =
      polyEvalE5 coeffs (absE5 x)
  let P : Array U64 5#usize → Prop := fun r => CanonE5 r ∧ absE5 r = polyEvalE5 coeffs (absE5 x)
  obtain ⟨r, hloop, hrc, hrv⟩ :=
    loop_spec (fun (a1, i1) => goldilocks.GoldilocksExt5.eval_poly_loop.body coeffs b0 b1 b2 b3 b4 tb1 tb2 tb3 tb4 a1 i1) I P
      (by
        rintro k ⟨acc, i⟩ ⟨hi, hle, hacc, vacc⟩
        have hpos : i > 0#usize := by change 0 < i.val; omega
        have hi1 : (core.num.Usize.wrapping_sub i 1#usize).val = k := by
          rw [sub_usize_val (by change 1 ≤ i.val; omega)]; change i.val - 1 = k; omega
        have hck := hc k (by omega)
        obtain ⟨m0, hm0, cm0, vm0⟩ := dot5_raw_correct acc (Array.make 5#usize [b0, tb4, tb3, tb2, tb1])
        obtain ⟨m1, hm1, cm1, vm1⟩ := dot5_raw_correct acc (Array.make 5#usize [b1, b0, tb4, tb3, tb2])
        obtain ⟨m2, hm2, cm2, vm2⟩ := dot5_raw_correct acc (Array.make 5#usize [b2, b1, b0, tb4, tb3])
        obtain ⟨m3, hm3, cm3, vm3⟩ := dot5_raw_correct acc (Array.make 5#usize [b3, b2, b1, b0, tb4])
        obtain ⟨m4, hm4, cm4, vm4⟩ := dot5_raw_correct acc (Array.make 5#usize [b4, b3, b2, b1, b0])
        obtain ⟨r0, hr0, cr0, vr0⟩ := add_raw_correct m0 ((coeffs.val.getD k default).val.getD 0 default) cm0 (hck 0 (by decide))
        obtain ⟨r1, hr1, cr1, vr1⟩ := add_raw_correct m1 ((coeffs.val.getD k default).val.getD 1 default) cm1 (hck 1 (by decide))
        obtain ⟨r2, hr2, cr2, vr2⟩ := add_raw_correct m2 ((coeffs.val.getD k default).val.getD 2 default) cm2 (hck 2 (by decide))
        obtain ⟨r3, hr3, cr3, vr3⟩ := add_raw_correct m3 ((coeffs.val.getD k default).val.getD 3 default) cm3 (hck 3 (by decide))
        obtain ⟨r4, hr4, cr4, vr4⟩ := add_raw_correct m4 ((coeffs.val.getD k default).val.getD 4 default) cm4 (hck 4 (by decide))
        unfold goldilocks.GoldilocksExt5.eval_poly_loop.body
        simp only [hpos, ↓reduceIte, lift, bind_ok, slice_idx_k coeffs _ k hi1 (by omega),
          ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, hm0, hm1, hm2, hm3, hm4, hr0, hr1, hr2, hr3, hr4]
        refine ⟨(Array.make 5#usize [r0, r1, r2, r3, r4], core.num.Usize.wrapping_sub i 1#usize), rfl, hi1, by omega,
          make5_spec r0 r1 r2 r3 r4 cr0 cr1 cr2 cr3 cr4, ?_⟩
        have hstep : absE5 (Array.make 5#usize [r0, r1, r2, r3, r4]) = absE5 acc * absE5 x + absE5 (coeffs.val.getD k default) := by
          unfold absE5; rw [← embed5_mul, ← embed5_add]
          refine embed5_congr fun t ht => ?_
          interval_cases t
          · simp only [c5_0, ↓reduceIte, vr0, vm0, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]; rw [vtb1, vtb2, vtb3, vtb4]; ring
          · simp only [c5_1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, vr1, vm1, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]; rw [vtb2, vtb3, vtb4]; ring
          · simp only [c5_2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, vr2, vm2, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]; rw [vtb3, vtb4]; ring
          · simp only [c5_3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, vr3, vm3, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]; rw [vtb4]; ring
          · simp only [c5_4, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, vr4, vm4, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4]; ring
        rw [hstep, ← vacc, Finset.sum_range_succ, pow_succ]; ring)
      (by
        rintro ⟨acc, i⟩ ⟨hi, _, hacc, vacc⟩
        have hnpos : ¬ i > 0#usize := by change ¬ 0 < i.val; omega
        unfold goldilocks.GoldilocksExt5.eval_poly_loop.body
        simp only [hnpos, ↓reduceIte]
        exact ⟨acc, rfl, hacc, by simpa [hi] using vacc⟩)
      coeffs.val.length (Array.repeat 5#usize 0#u64, Slice.len coeffs)
      ⟨by simp, le_refl _, hrep0.1, by rw [hrep0.2, zero_mul, zero_add]; rfl⟩
  refine ⟨r, ?_, hrc, hrv⟩
  dsimp only [b0, b1, b2, b3, b4] at hloop
  simp only [ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, htb1, htb2, htb3, htb4, hloop, bind_ok]

/-- **`GoldilocksExt5::from_le_bytes`** decodes 40 bytes into five canonical limbs or `None`. -/
theorem ext5_from_le_bytes_correct (b : Array U8 40#usize) :
    let mk := fun off => core.num.U64.from_le_bytes (Array.make 8#usize
      [b.val.getD off default, b.val.getD (off + 1) default, b.val.getD (off + 2) default, b.val.getD (off + 3) default,
       b.val.getD (off + 4) default, b.val.getD (off + 5) default, b.val.getD (off + 6) default, b.val.getD (off + 7) default])
    let w0 := mk 0; let w1 := mk 8; let w2 := mk 16; let w3 := mk 24; let w4 := mk 32
    ∃ o, goldilocks.GoldilocksExt5.from_le_bytes b = .ok o ∧
      o = if w0.val < pGL ∧ w1.val < pGL ∧ w2.val < pGL ∧ w3.val < pGL ∧ w4.val < pGL
          then some (Array.make 5#usize [w0, w1, w2, w3, w4]) else none := by
  intro mk w0 w1 w2 w3 w4
  unfold goldilocks.GoldilocksExt5.from_le_bytes
  have hi : ∀ (i : Usize) (n : ℕ), i.val = n → n < 40 → Array.index_usize b i = .ok (b.val.getD n default) := by
    intro i n e hn; rw [← e]; exact idxD b i (by change i.val < 40; omega)
  have hlt : ∀ x : U64, (x < goldilocks.P) ↔ x.val < pGL := fun x => by
    change x.val < goldilocks.P.val ↔ _; rw [p_val]
  simp only [hi 0#usize 0 rfl (by decide), hi 1#usize 1 rfl (by decide), hi 2#usize 2 rfl (by decide),
    hi 3#usize 3 rfl (by decide), hi 4#usize 4 rfl (by decide), hi 5#usize 5 rfl (by decide),
    hi 6#usize 6 rfl (by decide), hi 7#usize 7 rfl (by decide), hi 8#usize 8 rfl (by decide),
    hi 9#usize 9 rfl (by decide), hi 10#usize 10 rfl (by decide), hi 11#usize 11 rfl (by decide),
    hi 12#usize 12 rfl (by decide), hi 13#usize 13 rfl (by decide), hi 14#usize 14 rfl (by decide),
    hi 15#usize 15 rfl (by decide), hi 16#usize 16 rfl (by decide), hi 17#usize 17 rfl (by decide),
    hi 18#usize 18 rfl (by decide), hi 19#usize 19 rfl (by decide), hi 20#usize 20 rfl (by decide),
    hi 21#usize 21 rfl (by decide), hi 22#usize 22 rfl (by decide), hi 23#usize 23 rfl (by decide),
    hi 24#usize 24 rfl (by decide), hi 25#usize 25 rfl (by decide), hi 26#usize 26 rfl (by decide),
    hi 27#usize 27 rfl (by decide), hi 28#usize 28 rfl (by decide), hi 29#usize 29 rfl (by decide),
    hi 30#usize 30 rfl (by decide), hi 31#usize 31 rfl (by decide), hi 32#usize 32 rfl (by decide),
    hi 33#usize 33 rfl (by decide), hi 34#usize 34 rfl (by decide), hi 35#usize 35 rfl (by decide),
    hi 36#usize 36 rfl (by decide), hi 37#usize 37 rfl (by decide), hi 38#usize 38 rfl (by decide),
    hi 39#usize 39 rfl (by decide), lift, bind_ok]
  refine ⟨_, ?_, rfl⟩
  by_cases h0 : w0.val < pGL <;> by_cases h1 : w1.val < pGL <;> by_cases h2 : w2.val < pGL <;>
    by_cases h3 : w3.val < pGL <;> by_cases h4 : w4.val < pGL <;>
    simp only [w0, w1, w2, w3, w4, mk, hlt, h0, h1, h2, h3, h4, ↓reduceIte, and_self, and_false, false_and, true_and]

/-- **`GoldilocksExt5::to_le_bytes`** concatenates the 8-byte little-endian encodings of all five limbs. -/
theorem ext5_to_le_bytes_correct (a : goldilocks.GoldilocksExt5) :
    ∃ bs : Array U8 40#usize, goldilocks.GoldilocksExt5.to_le_bytes a = .ok bs ∧
      bs.val = (core.num.U64.to_le_bytes (a.val.getD 0 default)).val ++
        (core.num.U64.to_le_bytes (a.val.getD 1 default)).val ++
        (core.num.U64.to_le_bytes (a.val.getD 2 default)).val ++
        (core.num.U64.to_le_bytes (a.val.getD 3 default)).val ++
        (core.num.U64.to_le_bytes (a.val.getD 4 default)).val := by
  unfold goldilocks.GoldilocksExt5.to_le_bytes
  let b0 := core.num.U64.to_le_bytes (a.val.getD 0 default)
  let b1 := core.num.U64.to_le_bytes (a.val.getD 1 default)
  let b2 := core.num.U64.to_le_bytes (a.val.getD 2 default)
  let b3 := core.num.U64.to_le_bytes (a.val.getD 3 default)
  let b4 := core.num.U64.to_le_bytes (a.val.getD 4 default)
  obtain ⟨s0, bk0, hm0, hc0, hb0⟩ := array_index_mut_copy_rangeGL (Array.repeat 40#usize 0#u8) b0 0#usize 8#usize (by decide) (by decide) (by decide)
  obtain ⟨s1, bk1, hm1, hc1, hb1⟩ := array_index_mut_copy_rangeGL (bk0 (Array.to_slice b0)) b1 8#usize 16#usize (by decide) (by decide) (by decide)
  obtain ⟨s2, bk2, hm2, hc2, hb2⟩ := array_index_mut_copy_rangeGL (bk1 (Array.to_slice b1)) b2 16#usize 24#usize (by decide) (by decide) (by decide)
  obtain ⟨s3, bk3, hm3, hc3, hb3⟩ := array_index_mut_copy_rangeGL (bk2 (Array.to_slice b2)) b3 24#usize 32#usize (by decide) (by decide) (by decide)
  obtain ⟨s4, bk4, hm4, hc4, hb4⟩ := array_index_mut_copy_rangeGL (bk3 (Array.to_slice b3)) b4 32#usize 40#usize (by decide) (by decide) (by decide)
  refine ⟨bk4 (Array.to_slice b4), ?_, ?_⟩
  · simp only [ix5_0, ix5_1, ix5_2, ix5_3, ix5_4, hm0, hc0, hm1, hc1, hm2, hc2, hm3, hc3, hm4, hc4,
      lift, Std.bind_tc_ok, bind_ok, uncurry_pair, b0, b1, b2, b3, b4]
  · rw [hb4, hb3, hb2, hb1, hb0]; exact setSlice_bytes40GL b0 b1 b2 b3 b4

/-- `from_le_bytes ∘ to_le_bytes` is the identity on canonical `GoldilocksExt5` elements. -/
theorem ext5_bytes_roundtrip (a : goldilocks.GoldilocksExt5) (ha : CanonE5 a) :
    ∃ bs : Array U8 40#usize, goldilocks.GoldilocksExt5.to_le_bytes a = .ok bs ∧
      goldilocks.GoldilocksExt5.from_le_bytes bs = .ok (some a) := by
  obtain ⟨bs, hbs, hval⟩ := ext5_to_le_bytes_correct a
  obtain ⟨o, hfrom, ho⟩ := ext5_from_le_bytes_correct bs
  refine ⟨bs, hbs, ?_⟩
  rw [hfrom, ho]
  let b0 := core.num.U64.to_le_bytes (a.val.getD 0 default)
  let b1 := core.num.U64.to_le_bytes (a.val.getD 1 default)
  let b2 := core.num.U64.to_le_bytes (a.val.getD 2 default)
  let b3 := core.num.U64.to_le_bytes (a.val.getD 3 default)
  let b4 := core.num.U64.to_le_bytes (a.val.getD 4 default)
  change bs.val = b0.val ++ b1.val ++ b2.val ++ b3.val ++ b4.val at hval
  have hl0 : b0.val.length = 8 := b0.property
  have hl1 : b1.val.length = 8 := b1.property
  have hl2 : b2.val.length = 8 := b2.property
  have hl3 : b3.val.length = 8 := b3.property
  have hget : ∀ (k : ℕ), k < 8 →
      bs.val.getD k default = b0.val.getD k default ∧
      bs.val.getD (8 + k) default = b1.val.getD k default ∧
      bs.val.getD (16 + k) default = b2.val.getD k default ∧
      bs.val.getD (24 + k) default = b3.val.getD k default ∧
      bs.val.getD (32 + k) default = b4.val.getD k default := by
    intro k hk
    have hlt0 : k < b0.val.length := by omega
    have hle0_1 : b0.val.length ≤ 8 + k := by omega
    have hlt1 : k < b1.val.length := by omega
    have hle0_2 : b0.val.length ≤ 16 + k := by omega
    have hle1_2 : b1.val.length ≤ 8 + k := by omega
    have hlt2 : k < b2.val.length := by omega
    have hle0_3 : b0.val.length ≤ 24 + k := by omega
    have hle1_3 : b1.val.length ≤ 16 + k := by omega
    have hle2_3 : b2.val.length ≤ 8 + k := by omega
    have hlt3 : k < b3.val.length := by omega
    have hle0_4 : b0.val.length ≤ 32 + k := by omega
    have hle1_4 : b1.val.length ≤ 24 + k := by omega
    have hle2_4 : b2.val.length ≤ 16 + k := by omega
    have hle3_4 : b3.val.length ≤ 8 + k := by omega
    rw [hval]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hlt0]
    · simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right hle0_1,
        hl0, Nat.add_sub_cancel_left, List.getElem?_append_left hlt1]
    · simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right hle0_2,
        hl0, show 16 + k - 8 = 8 + k by omega, List.getElem?_append_right hle1_2,
        hl1, Nat.add_sub_cancel_left, List.getElem?_append_left hlt2]
    · simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right hle0_3,
        hl0, show 24 + k - 8 = 16 + k by omega, List.getElem?_append_right hle1_3,
        hl1, show 16 + k - 8 = 8 + k by omega, List.getElem?_append_right hle2_3,
        hl2, Nat.add_sub_cancel_left, List.getElem?_append_left hlt3]
    · simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right hle0_4,
        hl0, show 32 + k - 8 = 24 + k by omega, List.getElem?_append_right hle1_4,
        hl1, show 24 + k - 8 = 16 + k by omega, List.getElem?_append_right hle2_4,
        hl2, show 16 + k - 8 = 8 + k by omega, List.getElem?_append_right hle3_4,
        hl3, Nat.add_sub_cancel_left]
  simp only [(hget 0 (by decide)).1, (hget 1 (by decide)).1, (hget 2 (by decide)).1, (hget 3 (by decide)).1,
    (hget 4 (by decide)).1, (hget 5 (by decide)).1, (hget 6 (by decide)).1, (hget 7 (by decide)).1,
    (hget 0 (by decide)).2.1, (hget 1 (by decide)).2.1, (hget 2 (by decide)).2.1, (hget 3 (by decide)).2.1,
    (hget 4 (by decide)).2.1, (hget 5 (by decide)).2.1, (hget 6 (by decide)).2.1, (hget 7 (by decide)).2.1,
    (hget 0 (by decide)).2.2.1, (hget 1 (by decide)).2.2.1, (hget 2 (by decide)).2.2.1, (hget 3 (by decide)).2.2.1,
    (hget 4 (by decide)).2.2.1, (hget 5 (by decide)).2.2.1, (hget 6 (by decide)).2.2.1, (hget 7 (by decide)).2.2.1,
    (hget 0 (by decide)).2.2.2.1, (hget 1 (by decide)).2.2.2.1, (hget 2 (by decide)).2.2.2.1, (hget 3 (by decide)).2.2.2.1,
    (hget 4 (by decide)).2.2.2.1, (hget 5 (by decide)).2.2.2.1, (hget 6 (by decide)).2.2.2.1, (hget 7 (by decide)).2.2.2.1,
    (hget 0 (by decide)).2.2.2.2, (hget 1 (by decide)).2.2.2.2, (hget 2 (by decide)).2.2.2.2, (hget 3 (by decide)).2.2.2.2,
    (hget 4 (by decide)).2.2.2.2, (hget 5 (by decide)).2.2.2.2, (hget 6 (by decide)).2.2.2.2, (hget 7 (by decide)).2.2.2.2,
    array8_eta b0, array8_eta b1, array8_eta b2, array8_eta b3, array8_eta b4, b0, b1, b2, b3, b4, u64_bytes_roundtrip]
  rw [ite_eq_left ⟨ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide)⟩, array5_eta]

#print axioms glExt2_irreducible
#print axioms ext2_zero_correct
#print axioms ext2_one_correct
#print axioms ext2_new_correct
#print axioms ext2_coords_correct
#print axioms ext2_from_base_correct
#print axioms ext2_add_correct
#print axioms ext2_sub_correct
#print axioms ext2_neg_correct
#print axioms ext2_mul_correct
#print axioms ext2_square_correct
#print axioms ext2_mul_base_correct
#print axioms ext2_try_inv_correct
#print axioms ext2_try_inv_vartime_correct
#print axioms ext2_dot_base_correct
#print axioms ext2_dot_product_correct
#print axioms ext2_batch_inv_correct
#print axioms ext2_batch_inv_into_correct
#print axioms ext2_batch_inv_vartime_correct
#print axioms ext2_eval_poly_correct
#print axioms ext2_from_le_bytes_correct
#print axioms ext2_to_le_bytes_correct
#print axioms ext2_bytes_roundtrip

#print axioms glExt5_irreducible
#print axioms ext5_zero_correct
#print axioms ext5_one_correct
#print axioms ext5_new_correct
#print axioms ext5_coords_correct
#print axioms ext5_from_base_correct
#print axioms ext5_add_correct
#print axioms ext5_sub_correct
#print axioms ext5_neg_correct
#print axioms ext5_mul_correct
#print axioms ext5_square_correct
#print axioms ext5_mul_base_correct
#print axioms ext5_try_inv_correct
#print axioms ext5_try_inv_vartime_correct
#print axioms ext5_dot_base_correct
#print axioms ext5_dot_product_correct
#print axioms ext5_batch_inv_correct
#print axioms ext5_batch_inv_into_correct
#print axioms ext5_batch_inv_vartime_correct
#print axioms ext5_eval_poly_correct
#print axioms ext5_from_le_bytes_correct
#print axioms ext5_to_le_bytes_correct
#print axioms ext5_bytes_roundtrip

end SolmathFields.Correct.GoldilocksExt
