#!/usr/bin/env python3
"""Emit the Poseidon2 proofs for a 31-bit field from one template.

    python3 proofs/poseidon2/gen.py baby_bear > proofs/lean/BabyBearPoseidon2.lean

The template (template.lean.in plus the sbox_* and hash/compress pieces) is
parameterised by the field module, the prime, the S-box exponent, the width
and the number of partial rounds. Each width becomes one namespace of the
output file.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

FIELDS = {
    "baby_bear": dict(
        FIELD="BabyBear", FNS="BabyBear", FP="baby_bear", TY="baby_bear.BabyBear", TYNAME="BabyBear",
        P="p", F="F", PLIT="2013265921", E="7", widths={16: 13, 24: 21},
    ),
    "koala_bear": dict(
        FIELD="KoalaBear", FNS="KoalaBearPoseidon", FP="koala_bear", TY="koala_bear.KoalaBear", TYNAME="KoalaBear",
        P="pKB", F="FKB", PLIT="2130706433", E="3", widths={16: 20, 24: 23},
    ),
}


def read(name):
    with open(os.path.join(HERE, name)) as f:
        return f.read()


def gen_columns_def(w):
    terms = " + ".join(
        "f (k % 4 + " + str(4 * m) + ")" if m > 0 else "f (k % 4)"
        for m in range(w // 4)
    )
    return "/-- Every lane plus the sum of its column. -/\ndef columnsN {R : Type} [Semiring R] (f : ℕ → R) (k : ℕ) : R :=\n  f k + (" + terms + ")"



def gen_columns_cast(w):
    w4 = w // 4
    rws = ["h k hk"] + [
        "h (k %% 4 + %d) (by omega)" % (4 * m) if m > 0 else "h (k % 4) (by omega)"
        for m in range(w4)
    ]
    return "\n".join([
        "theorem columnsN_cast {f : ℕ → ℕ} {g : ℕ → @F@} (h : ∀ k < @W@, (f k : @F@) = g k) :",
        "    ∀ k < @W@, ((columnsN f k : ℕ) : @F@) = columnsN g k := by",
        "  intro k hk",
        "  unfold columnsN",
        "  push_cast",
        "  rw [%s]" % ", ".join(rws),
    ])

def gen_columns_bound(w):
    w4 = w // 4
    lines = [
        "theorem columnsN_bound {f : ℕ → ℕ} (hB : ∀ k < @W@, f k < 7 * @P@) :",
        "    ∀ k < @W@, columnsN f k < 2 ^ 40 := by",
        "  have hp : @P@ = @PLIT@ := rfl",
        "  intro k hk",
        "  unfold columnsN",
        "  have h0 := hB k hk",
    ]
    for m in range(w4):
        idx_expr = "k % 4" if m == 0 else "k % 4 + " + str(4 * m)
        lines.append("  have hm%d := hB (%s) (by omega)" % (m, idx_expr))
    lines.append("  omega")
    return "\n".join(lines)


def gen_init_blocks(w):
    w4 = w // 4
    lines = [
        "theorem init_blocks_ok (state : State) (s : Lanes) (hB : ∀ k < @W@, con state k < @P@) :",
        "    ∃ t, @MOD@.init_blocks state s = .ok t ∧ ∀ k < @W@, lane t k = blockN (con state) k := by",
        "  have hp : @P@ = @PLIT@ := rfl",
        "  unfold @MOD@.init_blocks",
        "  simp only [lift, bind_ok]",
    ]
    prev = "s"
    for b in range(w4):
        base = 4 * b
        for j in range(4):
            k = base + j
            lines.append("  obtain ⟨x%d, hx%d, vx%d⟩ := state_idxK state %d#usize %d rfl (by decide)" % (k, k, k, k, k))
        nxt = "s%d" % (b + 1)
        lines.append(
            "  obtain ⟨%s, hs%d, ws%d⟩ := block4_inline_okK %s %d#usize %d (UScalar.cast .U64 x%d) (UScalar.cast .U64 x%d) (UScalar.cast .U64 x%d) (UScalar.cast .U64 x%d) rfl (by decide) (by rw [cast64, vx%d]; have := hB %d (by decide); omega) (by rw [cast64, vx%d]; have := hB %d (by decide); omega) (by rw [cast64, vx%d]; have := hB %d (by decide); omega) (by rw [cast64, vx%d]; have := hB %d (by decide); omega)" % (
                nxt, b + 1, b + 1, prev, base, base, base, base + 1, base + 2, base + 3,
                base, base, base + 1, base + 1, base + 2, base + 2, base + 3, base + 3,
            )
        )
        prev = nxt
    hxs = ", ".join("hx%d" % k for k in range(w))
    hss = ", ".join("hs%d" % (b + 1) for b in range(w4))
    lines.append("  simp only [%s, %s, bind_ok]" % (hxs, hss))
    lines.append("  refine ⟨%s, rfl, fun k hk => ?_⟩" % prev)
    for b in range(w4):
        base = 4 * b
        later_blocks = list(range(w4, b + 1, -1))
        def peel_later(indent):
            out_p = []
            for lb in later_blocks:
                out_p.append(indent + "rw [ws%d, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]" % lb)
            out_p.append(indent + "rw [ws%d]; simp only [cast64, vx%d, vx%d, vx%d, vx%d]" % (b + 1, base, base + 1, base + 2, base + 3))
            out_p.append(indent + "have hdiv : 4 * (k / 4) = %d := by omega" % base)
            out_p.append(indent + "unfold blockN; simp only [hdiv]; interval_cases k <;> simp")
            return out_p
        if b < w4 - 1:
            lines.append("  by_cases h%d : k < %d" % (b, base + 4))
            pl = peel_later("    ")
            pl[0] = "  · " + pl[0].lstrip()
            lines.extend(pl)
        else:
            lines.extend(peel_later("  "))
    return "\n".join(lines)


def gen_mix_col(w):
    w4 = w // 4
    lines = [
        "theorem mix_col_ok (s : Lanes) (c : Usize) (hc : c.val < 4) (hB : ∀ m < @W4@, lane s (c.val + 4 * m) < 2 ^ 40) :",
        "    ∃ t, @MOD@.mix_col s c = .ok t ∧",
        "      ∀ j < @W@, lane t j = if j % 4 = c.val then columnsN (lane s) j else lane s j := by",
        "  unfold @MOD@.mix_col",
        "  simp only [lift, bind_ok]",
    ]
    for m in range(1, w4):
        off = 4 * m
        lines.append("  have e%d : (core.num.Usize.wrapping_add c %d#usize).val = c.val + %d := addU (by change c.val + %d < _; omega)" % (off, off, off, off))
    lines.append("  obtain ⟨x0, h0, v0⟩ := idx s c (by omega)")
    for m in range(1, w4):
        off = 4 * m
        lines.append("  obtain ⟨x%d, h%d, v%d⟩ := idx s (core.num.Usize.wrapping_add c %d#usize) (by rw [e%d]; omega)" % (m, m, m, off, off))
        lines.append("  rw [e%d] at v%d" % (off, m))
    hs_pre = ", ".join("h%d" % m for m in range(w4))
    lines.append("  simp only [%s, bind_ok]" % hs_pre)
    for m in range(w4):
        lines.append("  have B%d : x%d.val < 2 ^ 40 := by rw [v%d]; simpa using hB %d (by decide)" % (m, m, m, m))
    lines.append("  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)")
    lines.append("  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢")
    for m in range(2, w4):
        prev = "q%d" % (m - 1)
        cur = "sum" if m == w4 - 1 else "q%d" % m
        lines.append("  have t%d : (core.num.U64.wrapping_add %s x%d).val = %s.val + x%d.val := add64 (by omega)" % (m, prev, m, prev, m))
        lines.append("  generalize core.num.U64.wrapping_add %s x%d = %s at t%d ⊢" % (prev, m, cur, m))
    lines.append("  have go : ∀ x : U64, x.val < 2 ^ 40 → (core.num.U64.wrapping_add x sum).val = x.val + sum.val := fun x hx => add64 (by omega)")
    lines.append("  obtain ⟨u0, g0, w0⟩ := upd s c (core.num.U64.wrapping_add x0 sum) (by omega)")
    lines.append("  rw [go _ B0] at w0")
    for m in range(1, w4):
        off = 4 * m
        lines.append("  obtain ⟨u%d, g%d, w%d⟩ := upd u%d (core.num.Usize.wrapping_add c %d#usize) (core.num.U64.wrapping_add x%d sum) (by rw [e%d]; omega)" % (m, m, m, m - 1, off, m, off))
        lines.append("  rw [e%d, go _ B%d] at w%d" % (off, m, m))
    gs = ", ".join("g%d" % m for m in range(w4))
    lines.append("  simp only [%s, bind_ok]" % gs)
    lines.append("  refine ⟨u%d, rfl, fun j hj => ?_⟩" % (w4 - 1))
    ws_rev = ", ".join("w%d" % m for m in range(w4 - 1, -1, -1))
    lines.append("  rw [%s]" % ws_rev)
    lines.append("  by_cases hmod : j % 4 = c.val")
    lines.append("  · rw [ite_eq_left hmod]; unfold columnsN; rw [hmod]")
    disj = " ∨ ".join("j = c.val + %d" % (4 * m) if m > 0 else "j = c.val" for m in range(w4))
    lines.append("    have hj' : %s := by omega" % disj)
    vs_rev = ", ".join("← v%d" % m for m in range(w4))
    rcases_pat = " | ".join("h" for _ in range(w4))
    lines.append("    rcases hj' with %s <;> subst h <;> simp only [%s] <;> split_ifs <;> omega" % (rcases_pat, vs_rev))
    lines.append("  · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega")
    lines.append("")
    lines.append("theorem mix_col_okK (s : Lanes) (ci : Usize) (c : ℕ) (hci : ci.val = c) (hc : c < 4)")
    lines.append("    (hB : ∀ m < @W4@, lane s (c + 4 * m) < 2 ^ 40) :")
    lines.append("    ∃ t, @MOD@.mix_col s ci = .ok t ∧ ∀ j < @W@, lane t j = if j % 4 = c then columnsN (lane s) j else lane s j := by")
    lines.append("  obtain ⟨t, ht, wt⟩ := mix_col_ok s ci (by omega) (fun m hm => by rw [hci]; exact hB m hm)")
    lines.append("  exact ⟨t, ht, fun j hj => by rw [wt j hj, hci]⟩")
    lines.append("")
    lines.append("theorem mix_all_cols_ok (s : Lanes) (hB : ∀ k < @W@, lane s k < 2 ^ 40) :")
    lines.append("    ∃ t, @MOD@.mix_all_cols s = .ok t ∧ ∀ k < @W@, lane t k = columnsN (lane s) k := by")
    lines.append("  unfold @MOD@.mix_all_cols")
    lines.append("  obtain ⟨s1, h1, w1⟩ := mix_col_okK s 0#usize 0 rfl (by decide) (fun m hm => hB _ (by omega))")
    lines.append("  obtain ⟨s2, h2, w2⟩ := mix_col_okK s1 1#usize 1 rfl (by decide) (fun m hm => by rw [w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))")
    lines.append("  obtain ⟨s3, h3, w3⟩ := mix_col_okK s2 2#usize 2 rfl (by decide) (fun m hm => by rw [w2 _ (by omega), ite_eq_right (by omega), w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))")
    lines.append("  obtain ⟨s4, h4, w4⟩ := mix_col_okK s3 3#usize 3 rfl (by decide) (fun m hm => by rw [w3 _ (by omega), ite_eq_right (by omega), w2 _ (by omega), ite_eq_right (by omega), w1 _ (by omega), ite_eq_right (by omega)]; exact hB _ (by omega))")
    lines.append("  simp only [h1, h2, h3, h4, bind_ok]")
    lines.append("  refine ⟨s4, rfl, fun k hk => ?_⟩")
    lines.append("  have hcols : ∀ (u : Lanes) (c : ℕ), c < 4 → (∀ j < @W@, j % 4 = c → lane u j = lane s j) →")
    lines.append("      ∀ j < @W@, j % 4 = c → columnsN (lane u) j = columnsN (lane s) j := by")
    lines.append("    intro u c hc hu j hj hmod; unfold columnsN")
    rew = ", ".join("hu _ (by omega) (by omega)" for _ in range(w4 + 1))
    lines.append("    rw [%s]" % rew)
    lines.append("  rw [w4 k hk]; by_cases h3' : k % 4 = 3")
    lines.append("  · rw [ite_eq_left h3']; exact hcols s3 3 (by decide) (fun j hj hm => by rw [w3 j hj, ite_eq_right (by omega), w2 j hj, ite_eq_right (by omega), w1 j hj, ite_eq_right (by omega)]) k hk h3'")
    lines.append("  · rw [ite_eq_right h3', w3 k hk]; by_cases h2' : k % 4 = 2")
    lines.append("    · rw [ite_eq_left h2']; exact hcols s2 2 (by decide) (fun j hj hm => by rw [w2 j hj, ite_eq_right (by omega), w1 j hj, ite_eq_right (by omega)]) k hk h2'")
    lines.append("    · rw [ite_eq_right h2', w2 k hk]; by_cases h1' : k % 4 = 1")
    lines.append("      · rw [ite_eq_left h1']; exact hcols s1 1 (by decide) (fun j hj hm => by rw [w1 j hj, ite_eq_right (by omega)]) k hk h1'")
    lines.append("      · rw [ite_eq_right h1', w1 k hk, ite_eq_left (by omega)]")
    return "\n".join(lines)


def gen_full_sbox_blocks(w):
    w4 = w // 4
    bnames = " ".join("@MOD@.block4_%d" % (4 * b) for b in range(w4))
    lines = [
        "theorem full_sbox_blocks_ok (s : Lanes) (rc : Array U32 @W@#usize) (hB : ∀ k < @W@, lane s k < 2 ^ 40) :",
        "    ∃ t, @MOD@.full_sbox_blocks s rc = .ok t ∧",
        "      ∀ k < @W@, lane t k = blockN (fun j => ((lane s j + con rc j) % @P@) ^ @E@ % @P@) k := by",
        "  have hp : @P@ = @PLIT@ := rfl",
        "  unfold @MOD@.full_sbox_blocks %s" % bnames,
        "  simp only [p64_ok, remP, lift, bind_ok]",
    ]
    prev = "s"
    for b in range(w4):
        base = 4 * b
        for j in range(4):
            k = base + j
            lines.append("  obtain ⟨x%d, hx%d, vx%d⟩ := idxK %s %d#usize %d rfl (by decide)" % (k, k, k, prev, k, k))
            if b > 0:
                ws_prev = ", ".join("ws%d" % q for q in range(b, 0, -1))
                lines.append("  rw [%s] at vx%d; simp at vx%d" % (ws_prev, k, k))
            lines.append("  obtain ⟨c%d, hc%d, vc%d⟩ := rc_idxK rc %d#usize %d rfl (by decide)" % (k, k, k, k, k))
            lines.append("  obtain ⟨y%d, hy%d, vy%d⟩ := sbox_umod_ok x%d c%d (by rw [vx%d]; exact hB %d (by decide))" % (k, k, k, k, k, k, k))
            lines.append("  rw [vx%d, vc%d] at vy%d" % (k, k, k))
        nxt = "s%d" % (b + 1)
        lines.append("  obtain ⟨%s, hs%d, ws%d⟩ := block4_inline_okK %s %d#usize %d y%d y%d y%d y%d rfl (by decide) (by rw [vy%d]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy%d]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy%d]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by rw [vy%d]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))" % (
            nxt, b + 1, b + 1, prev, base, base, base, base + 1, base + 2, base + 3,
            base, base + 1, base + 2, base + 3))
        prev = nxt
    all_h = ", ".join(["hx%d, hc%d, hy%d" % (k, k, k) for k in range(w)] + ["hs%d" % (b + 1) for b in range(w4)])
    lines.append("  simp only [%s, bind_ok]" % all_h)
    lines.append("  refine ⟨%s, rfl, fun k hk => ?_⟩" % prev)
    for b in range(w4):
        base = 4 * b
        later_blocks = list(range(w4, b + 1, -1))
        def peel_later(indent):
            out_p = []
            for lb in later_blocks:
                out_p.append(indent + "rw [ws%d, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]" % lb)
            out_p.append(indent + "rw [ws%d]; simp only [vy%d, vy%d, vy%d, vy%d]" % (b + 1, base, base + 1, base + 2, base + 3))
            out_p.append(indent + "have hdiv : 4 * (k / 4) = %d := by omega" % base)
            out_p.append(indent + "unfold blockN; simp only [hdiv]; interval_cases k <;> simp")
            return out_p
        if b < w4 - 1:
            lines.append("  by_cases h%d : k < %d" % (b, base + 4))
            pl = peel_later("    ")
            pl[0] = "  · " + pl[0].lstrip()
            lines.extend(pl)
        else:
            lines.extend(peel_later("  "))
    return "\n".join(lines)


def gen_cols_to_partial(w):
    w4 = w // 4
    out = []
    for c in (1, 2, 3):
        lines = [
            "theorem col_to_partial_%d_ok (s : Lanes) (hB : ∀ m < @W4@, lane s (%d + 4 * m) < 2 ^ 40) :" % (c, c),
            "    ∃ r s', @MOD@.col_to_partial_%d s = .ok (r, s') ∧" % c,
            "      r.val = %s ∧" % " + ".join("columnsN (lane s) %d %% @P@" % (c + 4 * m) for m in range(w4)),
            "      ∀ j < @W@, lane s' j = if j %% 4 = %d then columnsN (lane s) j %% @P@ else lane s j := by" % c,
            "  have hp : @P@ = @PLIT@ := rfl",
            "  unfold @MOD@.col_to_partial_%d" % c,
        ]
        for m in range(w4):
            idx_k = c + 4 * m
            lines.append("  obtain ⟨x%d, hx%d, vx%d⟩ := idxK s %d#usize %d rfl (by decide)" % (m, m, m, idx_k, idx_k))
            lines.append("  have B%d : x%d.val < 2 ^ 40 := by rw [vx%d]; exact hB %d (by decide)" % (m, m, m, m))
        lines.append("  simp only [%s, p64_ok, remP, lift, bind_ok]" % ", ".join("hx%d" % m for m in range(w4)))
        lines.append("  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)")
        lines.append("  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢")
        for m in range(2, w4):
            prev = "q%d" % (m - 1)
            cur = "sum" if m == w4 - 1 else "q%d" % m
            lines.append("  have t%d : (core.num.U64.wrapping_add %s x%d).val = %s.val + x%d.val := add64 (by omega)" % (m, prev, m, prev, m))
            lines.append("  generalize core.num.U64.wrapping_add %s x%d = %s at t%d ⊢" % (prev, m, cur, m))
        for m in range(w4):
            idx_k = c + 4 * m
            lines.append("  have ha_x%d : (core.num.U64.wrapping_add x%d sum).val = x%d.val + sum.val := add64 (by omega)" % (m, m, m))
            lines.append("  set v%d : U64 := umod (core.num.U64.wrapping_add x%d sum) pU" % (m, m))
            lines.append("  have hv%d : v%d.val = columnsN (lane s) %d %% @P@ := by" % (m, m, idx_k))
            lines.append("    simp only [v%d, umodP_val, ha_x%d]; unfold columnsN; simp only [%s]; congr 1; omega" % (m, m, ", ".join("← vx%d" % j for j in range(w4))))
            lines.append("  have Bv%d : v%d.val < @P@ := by rw [hv%d]; exact Nat.mod_lt _ (by decide)" % (m, m, m))
        prev_u = "s"
        for m in range(w4):
            idx_k = c + 4 * m
            nxt_u = "u%d" % (m + 1)
            lines.append("  obtain ⟨%s, hu%d, wu%d⟩ := updK %s %d#usize %d v%d rfl (by decide)" % (nxt_u, m + 1, m + 1, prev_u, idx_k, idx_k, m))
            prev_u = nxt_u
        hus = ", ".join("hu%d" % (m + 1) for m in range(w4))
        hus_sp = " ".join("hu%d" % (m + 1) for m in range(w4))
        vs_list = ", ".join("v%d" % m for m in range(w4))
        lines.append("  simp only [%s, bind_ok]" % hus)
        lines.append("  refine ⟨_, %s, rfl, ?_, ?_⟩" % prev_u)
        lines.append("  · have r1 : (core.num.U64.wrapping_add v0 v1).val = v0.val + v1.val := add64 (by omega)")
        for m in range(2, w4):
            expr = "v0"
            for j in range(1, m):
                expr = "(core.num.U64.wrapping_add %s v%d)" % (expr, j)
            val_sum = " + ".join("v%d.val" % j for j in range(m + 1))
            lines.append("    have r%d : (core.num.U64.wrapping_add %s v%d).val = %s := by rw [add64 (by rw [r%d]; omega), r%d]" % (m, expr, m, val_sum, m - 1, m - 1))
        lines.append("    change (%s).val = _" % (expr if w4 == 2 else "(core.num.U64.wrapping_add %s v%d)" % (expr, w4 - 1)))
        lines.append("    rw [r%d, %s]" % (w4 - 1, ", ".join("hv%d" % m for m in range(w4))))
        lines.append("  · intro j hj")
        ws_rev = ", ".join("wu%d" % m for m in range(w4, 0, -1))
        lines.append("    rw [%s]" % ws_rev)
        lines.append("    by_cases hmod : j %% 4 = %d" % c)
        lines.append("    · rw [ite_eq_left hmod]")
        disj = " ∨ ".join("j = %d" % (c + 4 * m) for m in range(w4))
        lines.append("      have hj' : %s := by omega" % disj)
        hvs = ", ".join("hv%d" % m for m in range(w4))
        rcases_pat = " | ".join("h" for _ in range(w4))
        lines.append("      rcases hj' with %s <;> subst h <;> simp [%s]" % (rcases_pat, hvs))
        lines.append("    · rw [ite_eq_right hmod]; split_ifs <;> first | rfl | omega")
        out.append("\n".join(lines))

    lines = [
        "theorem cols_to_partial_ok (s : Lanes) (hB : ∀ k < @W@, lane s k < 7 * @P@) :",
        "    ∃ s0 rest s', @MOD@.cols_to_partial s = .ok ((s0, rest), s') ∧",
        "      s0.val = columnsN (lane s) 0 ∧",
        "      (∀ k, 1 ≤ k → k < @W@ → lane s' k = columnsN (lane s) k % @P@) ∧",
        "      rest.val = ∑ k ∈ Finset.Ico 1 @W@, lane s' k := by",
        "  have hp : @P@ = @PLIT@ := rfl",
        "  unfold @MOD@.cols_to_partial",
    ]
    for m in range(w4):
        idx_k = 4 * m
        lines.append("  obtain ⟨x%d, hx%d, vx%d⟩ := idxK s %d#usize %d rfl (by decide)" % (m, m, m, idx_k, idx_k))
        lines.append("  have B%d : x%d.val < 7 * @P@ := by rw [vx%d]; exact hB %d (by decide)" % (m, m, m, idx_k))
    lines.append("  simp only [%s, p64_ok, remP, lift, bind_ok]" % ", ".join("hx%d" % m for m in range(w4)))
    lines.append("  have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)")
    lines.append("  generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢")
    for m in range(2, w4):
        prev = "q%d" % (m - 1)
        cur = "sum0" if m == w4 - 1 else "q%d" % m
        lines.append("  have t%d : (core.num.U64.wrapping_add %s x%d).val = %s.val + x%d.val := add64 (by omega)" % (m, prev, m, prev, m))
        lines.append("  generalize core.num.U64.wrapping_add %s x%d = %s at t%d ⊢" % (prev, m, cur, m))
    lines.append("  have ha_x0 : (core.num.U64.wrapping_add x0 sum0).val = x0.val + sum0.val := add64 (by omega)")
    lines.append("  set s0 : U64 := core.num.U64.wrapping_add x0 sum0")
    lines.append("  have hs0 : s0.val = columnsN (lane s) 0 := by")
    lines.append("    simp only [s0, ha_x0]; unfold columnsN; simp only [%s]; omega" % ", ".join("← vx%d" % j for j in range(w4)))
    for m in range(1, w4):
        idx_k = 4 * m
        lines.append("  have ha_x%d : (core.num.U64.wrapping_add x%d sum0).val = x%d.val + sum0.val := add64 (by omega)" % (m, m, m))
        lines.append("  set v%d : U64 := umod (core.num.U64.wrapping_add x%d sum0) pU" % (m, m))
        lines.append("  have hv%d : v%d.val = columnsN (lane s) %d %% @P@ := by" % (m, m, idx_k))
        lines.append("    simp only [v%d, umodP_val, ha_x%d]; unfold columnsN; simp only [%s]; congr 1; omega" % (m, m, ", ".join("← vx%d" % j for j in range(w4))))
        lines.append("  have Bv%d : v%d.val < @P@ := by rw [hv%d]; exact Nat.mod_lt _ (by decide)" % (m, m, m))
    prev_u = "s"
    for m in range(1, w4):
        idx_k = 4 * m
        nxt_u = "u%d" % m
        lines.append("  obtain ⟨%s, hu%d, wu%d⟩ := updK %s %d#usize %d v%d rfl (by decide)" % (nxt_u, m, m, prev_u, idx_k, idx_k, m))
        prev_u = nxt_u
    expr0 = "v1"
    for m in range(2, w4):
        expr0 = "(core.num.U64.wrapping_add %s v%d)" % (expr0, m)
    lines.append("  set rest0 : U64 := %s" % expr0)
    lines.append("  have hrest0 : rest0.val = %s := by" % " + ".join("v%d.val" % m for m in range(1, w4)))
    lines.append("    simp only [rest0]")
    lines.append("    have rr2 : (core.num.U64.wrapping_add v1 v2).val = v1.val + v2.val := add64 (by omega)")
    for m in range(3, w4):
        ex = "v1"
        for j in range(2, m):
            ex = "(core.num.U64.wrapping_add %s v%d)" % (ex, j)
        vs = " + ".join("v%d.val" % j for j in range(1, m + 1))
        lines.append("    have rr%d : (core.num.U64.wrapping_add %s v%d).val = %s := by rw [add64 (by rw [rr%d]; omega), rr%d]" % (m, ex, m, vs, m - 1, m - 1))
    lines.append("    exact rr%d" % (w4 - 1))
    lines.append("  have hB_u : ∀ c : ℕ, 1 ≤ c → c < 4 → ∀ m < @W4@, lane %s (c + 4 * m) = lane s (c + 4 * m) := by" % prev_u)
    lines.append("    intro c hc1 hc4 m hm; rw [%s]; split_ifs <;> first | rfl | omega" % ", ".join("wu%d" % m for m in range(w4 - 1, 0, -1)))
    lines.append("  have hcol_eq : ∀ (u : Lanes) (c : ℕ), c < 4 → (∀ j < @W@, j % 4 = c → lane u j = lane s j) →")
    lines.append("      ∀ j < @W@, j % 4 = c → columnsN (lane u) j = columnsN (lane s) j := by")
    lines.append("    intro u c hc hu j hj hm; unfold columnsN; rw [%s]" % ", ".join("hu _ (by omega) (by omega)" for _ in range(w4 + 1)))
    lines.append("  obtain ⟨r1, s4, hc1, vr1, ws4⟩ := col_to_partial_1_ok %s (fun m hm => by rw [hB_u 1 (by decide) (by decide) m hm]; have := hB (1 + 4 * m) (by omega); omega)" % prev_u)
    lines.append("  obtain ⟨r2, s5, hc2, vr2, ws5⟩ := col_to_partial_2_ok s4 (fun m hm => by rw [ws4 _ (by omega), ite_eq_right (by omega), hB_u 2 (by decide) (by decide) m hm]; have := hB (2 + 4 * m) (by omega); omega)")
    lines.append("  obtain ⟨r3, s6, hc3, vr3, ws6⟩ := col_to_partial_3_ok s5 (fun m hm => by rw [ws5 _ (by omega), ite_eq_right (by omega), ws4 _ (by omega), ite_eq_right (by omega), hB_u 3 (by decide) (by decide) m hm]; have := hB (3 + 4 * m) (by omega); omega)")
    lines.append("  have hce1 : ∀ j < @W@, j %% 4 = 1 → columnsN (lane %s) j = columnsN (lane s) j := hcol_eq %s 1 (by decide) (fun j hj hm => by rw [%s]; split_ifs <;> first | rfl | omega)" % (prev_u, prev_u, ", ".join("wu%d" % m for m in range(w4 - 1, 0, -1))))
    lines.append("  have hce2 : ∀ j < @W@, j %% 4 = 2 → columnsN (lane s4) j = columnsN (lane s) j := hcol_eq s4 2 (by decide) (fun j hj hm => by rw [ws4 j hj, ite_eq_right (by omega), %s]; split_ifs <;> first | rfl | omega)" % ", ".join("wu%d" % m for m in range(w4 - 1, 0, -1)))
    lines.append("  have hce3 : ∀ j < @W@, j %% 4 = 3 → columnsN (lane s5) j = columnsN (lane s) j := hcol_eq s5 3 (by decide) (fun j hj hm => by rw [ws5 j hj, ite_eq_right (by omega), ws4 j hj, ite_eq_right (by omega), %s]; split_ifs <;> first | rfl | omega)" % ", ".join("wu%d" % m for m in range(w4 - 1, 0, -1)))
    for c_i, vr_i, hce_i in ((1, "vr1", "hce1"), (2, "vr2", "hce2"), (3, "vr3", "hce3")):
        rws = ", ".join("%s %d (by decide) (by decide)" % (hce_i, c_i + 4 * m) for m in range(w4))
        lines.append("  rw [%s] at %s" % (rws, vr_i))
    lines.append("  have hlanes : ∀ k, 1 ≤ k → k < @W@ → lane s6 k = columnsN (lane s) k % @P@ := by")
    lines.append("    intro k hk1 hkW; rw [ws6 k hkW]")
    lines.append("    by_cases m3 : k % 4 = 3")
    lines.append("    · rw [ite_eq_left m3, hce3 k hkW m3]")
    lines.append("    · rw [ite_eq_right m3, ws5 k hkW]; by_cases m2 : k % 4 = 2")
    lines.append("      · rw [ite_eq_left m2, hce2 k hkW m2]")
    lines.append("      · rw [ite_eq_right m2, ws4 k hkW]; by_cases m1 : k % 4 = 1")
    lines.append("        · rw [ite_eq_left m1, hce1 k hkW m1]")
    lines.append("        · rw [ite_eq_right m1, %s]" % ", ".join("wu%d" % m for m in range(w4 - 1, 0, -1)))
    disj0 = " ∨ ".join("k = %d" % (4 * m) for m in range(1, w4))
    lines.append("          have hk0 : %s := by omega" % disj0)
    lines.append("          rcases hk0 with %s <;> subst h <;> simp [%s]" % (" | ".join("h" for _ in range(w4 - 1)), ", ".join("hv%d" % m for m in range(1, w4))))
    hus = ", ".join("hu%d" % m for m in range(1, w4))
    hus_sp = " ".join("hu%d" % m for m in range(1, w4))
    vs_list = ", ".join("v%d" % m for m in range(1, w4))
    lines.append("  simp only [%s, bind_ok]; rw [hc1, bind_ok_pair, hc2, bind_ok_pair, hc3, bind_ok_pair]" % hus)
    lines.append("  refine ⟨s0, _, s6, rfl, hs0, hlanes, ?_⟩")
    lines.append("  have Br1 : r1.val < @W4@ * @P@ := by rw [vr1]; %s; omega" % "; ".join("have := Nat.mod_lt (columnsN (lane s) %d) (by decide : 0 < @P@)" % (1 + 4 * m) for m in range(w4)))
    lines.append("  have Br2 : r2.val < @W4@ * @P@ := by rw [vr2]; %s; omega" % "; ".join("have := Nat.mod_lt (columnsN (lane s) %d) (by decide : 0 < @P@)" % (2 + 4 * m) for m in range(w4)))
    lines.append("  have Br3 : r3.val < @W4@ * @P@ := by rw [vr3]; %s; omega" % "; ".join("have := Nat.mod_lt (columnsN (lane s) %d) (by decide : 0 < @P@)" % (3 + 4 * m) for m in range(w4)))
    lines.append("  have ha1 : (core.num.U64.wrapping_add rest0 r1).val = rest0.val + r1.val := add64 (by omega)")
    lines.append("  have ha2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2).val = rest0.val + r1.val + r2.val := by rw [add64 (by rw [ha1]; omega), ha1]")
    lines.append("  have ha3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2) r3).val = rest0.val + r1.val + r2.val + r3.val := by rw [add64 (by rw [ha2]; omega), ha2]")
    lines.append("  change (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add rest0 r1) r2) r3).val = _")
    lines.append("  rw [ha3, hrest0, %s, vr1, vr2, vr3]" % ", ".join("hv%d" % m for m in range(1, w4)))
    lines.append("  rw [sum_ico_expand (lane s6)]")
    lines.append("  simp only [%s]" % ", ".join("hlanes %d (by decide) (by decide)" % k for k in range(1, w)))
    lines.append("  omega")
    out.append("\n".join(lines))
    return "\n\n".join(out)


def gen_sum_ico_expand(w):
    rhs = " + ".join("f %d" % k for k in range(1, w))
    steps = ", ".join("Finset.sum_Ico_succ_top (by decide : 1 ≤ %d)" % k for k in range(w - 1, 0, -1))
    return "\n".join([
        "theorem sum_ico_expand (f : ℕ → ℕ) : ∑ k ∈ Finset.Ico 1 @W@, f k = %s := by" % rhs,
        "  rw [%s, Finset.Ico_self, Finset.sum_empty, Nat.zero_add]" % steps,
    ])


def gen_partial_step(w):
    out = []
    if w == 16:
        lines = [
            "theorem partial_step_ok (s : Lanes) (s0 rest : U64) (rc : U32)",
            "    (hs0 : s0.val < 2 ^ 40) (hB : ∀ k, 1 ≤ k → k < 16 → lane s k < @P@)",
            "    (hrest : rest.val = ∑ k ∈ Finset.Ico 1 16, lane s k) :",
            "    let x0 := ((s0.val + rc.val) % @P@) ^ @E@ % @P@",
            "    let S := rest.val + x0",
            "    ∃ next_s0 next_rest s', @MOD@.partial_step s s0 rest rc = .ok ((next_s0, next_rest), s') ∧",
            "      next_s0.val = rest.val + @P@ - x0 ∧",
            "      (∀ k, 1 ≤ k → k < 16 → lane s' k = (S + lane s k * dg k) % @P@) ∧",
            "      next_rest.val = ∑ k ∈ Finset.Ico 1 16, lane s' k := by",
            "  intro x0 S",
            "  have hp : @P@ = @PLIT@ := rfl",
            "  have Brc : rc.val < 2 ^ 32 := u32_lt rc",
            "  have hrest_lt : rest.val < 15 * @P@ := by",
            "    rw [hrest, sum_ico_expand]",
            "    %s; omega" % "; ".join("have := hB %d (by decide) (by decide)" % k for k in range(1, 16)),
            "  unfold @MOD@.partial_step",
            "  simp only [p64_ok, remP, lift, bind_ok]",
            "  obtain ⟨ux0, hx0, vx0⟩ := sbox_umod_ok s0 rc hs0",
            "  rw [hx0, bind_ok]",
            "  change ux0.val = x0 at vx0",
            "  have Bx0 : ux0.val < @P@ := by rw [vx0]; exact Nat.mod_lt _ (by decide)",
            "  set sum : U64 := core.num.U64.wrapping_add rest ux0",
            "  have hsum : sum.val = S := by simp only [sum, S]; rw [add64 (by omega), vx0]",
            "  have Bsum : sum.val < 16 * @P@ := by rw [hsum]; omega",
            "  have hns0 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest pU) ux0).val = rest.val + @P@ - x0 := by",
            "    have ha : (core.num.U64.wrapping_add rest pU).val = rest.val + @P@ := by rw [add64 (by rw [p64_val]; omega), p64_val]",
            "    rw [sub64 (by rw [ha]; omega), ha, vx0]",
        ]
        prev_s = "s"
        prev_r = "0#u64"
        for k in range(1, 16):
            nxt_s = "s%d" % k
            nxt_r = "r%d" % k
            if k == 1:
                hs_k = "(hB 1 (by decide) (by decide))"
                hr_k = "(by change (0 : ℕ) < 16 * @P@; omega)"
            else:
                ws_prev = ", ".join("ws%d" % j for j in range(k - 1, 0, -1))
                hs_k = "(by rw [%s]; simp; exact hB %d (by decide) (by decide))" % (ws_prev, k)
                vr_prev = ", ".join("vr%d" % j for j in range(k - 1, 0, -1))
                mods = "; ".join("have := Nat.mod_lt (sum.val + lane s %d * dg %d) (by decide : 0 < @P@)" % (j, j) for j in range(1, k))
                hr_k = "(by have h0 : (0#u64).val = 0 := rfl; rw [%s, h0]; %s; omega)" % (vr_prev, mods)
            lines.append("  obtain ⟨%s, %s, hp%d, vr%d, ws%d⟩ := partial_lane_okK %s %d#usize %d sum %s rfl (by decide) %s Bsum %s" % (nxt_r, nxt_s, k, k, k, prev_s, k, k, prev_r, hs_k, hr_k))
            if k > 1:
                ws_prev = ", ".join("ws%d" % j for j in range(k - 1, 0, -1))
                lines.append("  have eq%d : lane %s %d = lane s %d := by rw [%s]; simp" % (k, prev_s, k, k, ws_prev))
                lines.append("  rw [eq%d] at vr%d ws%d" % (k, k, k))
            prev_s = nxt_s
            prev_r = nxt_r
        lines.append("  rw [%s]" % ", ".join("hp%d, bind_ok_pair" % k for k in range(1, 16)))
        lines.append("  refine ⟨_, r15, s15, rfl, hns0, ?_, ?_⟩")
        lines.append("  · intro k hk1 hk16")
        ws_all = ", ".join("ws%d" % k for k in range(15, 0, -1))
        lines.append("    interval_cases k <;> (rw [%s, hsum]; simp)" % ws_all)
        lines.append("  · rw [sum_ico_expand (lane s15), %s]" % ", ".join("vr%d" % k for k in range(15, 0, -1)))
        lines.append("    have hvs : ∀ k, 1 ≤ k → k < 16 → lane s15 k = (sum.val + lane s k * dg k) % @P@ := by")
        lines.append("      intro k hk1 hk16; interval_cases k <;> (rw [%s]; simp)" % ws_all)
        lines.append("    simp only [%s]" % ", ".join("hvs %d (by decide) (by decide)" % k for k in range(1, 16)))
        lines.append("    have h0 : (0#u64).val = 0 := rfl; rw [h0]; omega")
        out.append("\n".join(lines))
    else:
        for name, lo, hi in (("lo", 1, 9), ("mid", 9, 17), ("hi", 17, 24)):
            lines = [
                "theorem partial_lanes_%s_ok (s : Lanes) (sum : U64)" % name,
                "    (hB : ∀ k, %d ≤ k → k < %d → lane s k < @P@) (hsum : sum.val < 24 * @P@) :" % (lo, hi),
                "    ∃ acc s', @MOD@.partial_lanes_%s s sum = .ok (acc, s') ∧" % name,
                "      acc.val = %s ∧" % " + ".join("(sum.val + lane s %d * dg %d) %% @P@" % (k, k) for k in range(lo, hi)),
                "      ∀ k, lane s' k = if %d ≤ k ∧ k < %d then (sum.val + lane s k * dg k) %% @P@ else lane s k := by" % (lo, hi),
                "  have hp : @P@ = @PLIT@ := rfl",
                "  unfold @MOD@.partial_lanes_%s" % name,
            ]
            prev_s = "s"
            prev_r = "0#u64"
            for idx_i, k in enumerate(range(lo, hi)):
                nxt_s = "s%d" % (idx_i + 1)
                nxt_r = "r%d" % (idx_i + 1)
                if idx_i == 0:
                    hs_k = "(hB %d (by decide) (by decide))" % k
                    hr_k = "(by change (0 : ℕ) < 24 * @P@; omega)"
                else:
                    ws_prev = ", ".join("ws%d" % j for j in range(idx_i, 0, -1))
                    hs_k = "(by rw [%s]; simp; exact hB %d (by decide) (by decide))" % (ws_prev, k)
                    vr_prev = ", ".join("vr%d" % j for j in range(idx_i, 0, -1))
                    mods = "; ".join("have := Nat.mod_lt (sum.val + lane s %d * dg %d) (by decide : 0 < @P@)" % (lo + j, lo + j) for j in range(idx_i))
                    hr_k = "(by have h0 : (0#u64).val = 0 := rfl; rw [%s, h0]; %s; omega)" % (vr_prev, mods)
                lines.append("  obtain ⟨%s, %s, hp%d, vr%d, ws%d⟩ := partial_lane_okK %s %d#usize %d sum %s rfl (by decide) %s hsum %s" % (nxt_r, nxt_s, idx_i + 1, idx_i + 1, idx_i + 1, prev_s, k, k, prev_r, hs_k, hr_k))
                if idx_i > 0:
                    ws_prev = ", ".join("ws%d" % j for j in range(idx_i, 0, -1))
                    lines.append("  have eq%d : lane %s %d = lane s %d := by rw [%s]; simp" % (idx_i + 1, prev_s, k, k, ws_prev))
                    lines.append("  rw [eq%d] at vr%d ws%d" % (idx_i + 1, idx_i + 1, idx_i + 1))
                prev_s = nxt_s
                prev_r = nxt_r
            cnt = hi - lo
            lines.append("  rw [%s, hp%d]" % (", ".join("hp%d, bind_ok_pair" % j for j in range(1, cnt)), cnt))
            lines.append("  refine ⟨r%d, s%d, rfl, ?_, ?_⟩" % (cnt, cnt))
            lines.append("  · have h0 : (0#u64).val = 0 := rfl; rw [%s, h0]; omega" % ", ".join("vr%d" % j for j in range(cnt, 0, -1)))
            lines.append("  · intro k")
            lines.append("    by_cases h : %d ≤ k ∧ k < %d" % (lo, hi))
            lines.append("    · rw [ite_eq_left h]; rcases h with ⟨h1, h2⟩; interval_cases k <;> (rw [%s]; simp)" % ", ".join("ws%d" % j for j in range(cnt, 0, -1)))
            lines.append("    · rw [ite_eq_right h, %s]" % ", ".join("ws%d, ite_eq_right (by omega)" % j for j in range(cnt, 0, -1)))
            out.append("\n".join(lines))

        lines = [
            "theorem partial_step_ok (s : Lanes) (s0 rest : U64) (rc : U32)",
            "    (hs0 : s0.val < 2 ^ 40) (hB : ∀ k, 1 ≤ k → k < 24 → lane s k < @P@)",
            "    (hrest : rest.val = ∑ k ∈ Finset.Ico 1 24, lane s k) :",
            "    let x0 := ((s0.val + rc.val) % @P@) ^ @E@ % @P@",
            "    let S := rest.val + x0",
            "    ∃ next_s0 next_rest s', @MOD@.partial_step s s0 rest rc = .ok ((next_s0, next_rest), s') ∧",
            "      next_s0.val = rest.val + @P@ - x0 ∧",
            "      (∀ k, 1 ≤ k → k < 24 → lane s' k = (S + lane s k * dg k) % @P@) ∧",
            "      next_rest.val = ∑ k ∈ Finset.Ico 1 24, lane s' k := by",
            "  intro x0 S",
            "  have hp : @P@ = @PLIT@ := rfl",
            "  have Brc : rc.val < 2 ^ 32 := u32_lt rc",
            "  have hrest_lt : rest.val < 23 * @P@ := by",
            "    rw [hrest, sum_ico_expand]",
            "    %s; omega" % "; ".join("have := hB %d (by decide) (by decide)" % k for k in range(1, 24)),
            "  unfold @MOD@.partial_step",
            "  simp only [p64_ok, remP, lift, bind_ok]",
            "  obtain ⟨ux0, hx0, vx0⟩ := sbox_umod_ok s0 rc hs0",
            "  rw [hx0, bind_ok]",
            "  change ux0.val = x0 at vx0",
            "  have Bx0 : ux0.val < @P@ := by rw [vx0]; exact Nat.mod_lt _ (by decide)",
            "  set sum : U64 := core.num.U64.wrapping_add rest ux0",
            "  have hsum : sum.val = S := by simp only [sum, S]; rw [add64 (by omega), vx0]",
            "  have Bsum : sum.val < 24 * @P@ := by rw [hsum]; omega",
            "  have hns0 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest pU) ux0).val = rest.val + @P@ - x0 := by",
            "    have ha : (core.num.U64.wrapping_add rest pU).val = rest.val + @P@ := by rw [add64 (by rw [p64_val]; omega), p64_val]",
            "    rw [sub64 (by rw [ha]; omega), ha, vx0]",
            "  obtain ⟨r1, s1, hlo, vr1, ws1⟩ := partial_lanes_lo_ok s sum (fun k h1 h2 => hB k h1 (by omega)) Bsum",
            "  obtain ⟨r2, s2, hmid, vr2, ws2⟩ := partial_lanes_mid_ok s1 sum (fun k h1 h2 => by rw [ws1, ite_eq_right (by omega)]; exact hB k (by omega) (by omega)) Bsum",
            "  obtain ⟨r3, s3, hhi, vr3, ws3⟩ := partial_lanes_hi_ok s2 sum (fun k h1 h2 => by rw [ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]; exact hB k (by omega) h2) Bsum",
            "  rw [hlo, bind_ok_pair, hmid, bind_ok_pair, hhi, bind_ok_pair]",
            "  have e_mid : ∀ k, 9 ≤ k → k < 17 → lane s1 k = lane s k := fun k h1 h2 => by rw [ws1, ite_eq_right (by omega)]",
            "  have e_hi : ∀ k, 17 ≤ k → k < 24 → lane s2 k = lane s k := fun k h1 h2 => by rw [ws2, ite_eq_right (by omega), ws1, ite_eq_right (by omega)]",
            "  rw [%s] at vr2" % ", ".join("e_mid %d (by decide) (by decide)" % k for k in range(9, 17)),
            "  rw [%s] at vr3" % ", ".join("e_hi %d (by decide) (by decide)" % k for k in range(17, 24)),
            "  have Br1 : r1.val < 8 * @P@ := by rw [vr1]; %s; omega" % "; ".join("have := Nat.mod_lt (sum.val + lane s %d * dg %d) (by decide : 0 < @P@)" % (k, k) for k in range(1, 9)),
            "  have Br2 : r2.val < 8 * @P@ := by rw [vr2]; %s; omega" % "; ".join("have := Nat.mod_lt (sum.val + lane s %d * dg %d) (by decide : 0 < @P@)" % (k, k) for k in range(9, 17)),
            "  have Br3 : r3.val < 7 * @P@ := by rw [vr3]; %s; omega" % "; ".join("have := Nat.mod_lt (sum.val + lane s %d * dg %d) (by decide : 0 < @P@)" % (k, k) for k in range(17, 24)),
            "  have hlanes : ∀ k, 1 ≤ k → k < 24 → lane s3 k = (S + lane s k * dg k) % @P@ := by",
            "    intro k hk1 hk24; rw [ws3]",
            "    by_cases h3 : 17 ≤ k ∧ k < 24",
            "    · rw [ite_eq_left h3, e_hi k h3.1 h3.2, hsum]",
            "    · rw [ite_eq_right h3, ws2]; by_cases h2 : 9 ≤ k ∧ k < 17",
            "      · rw [ite_eq_left h2, e_mid k h2.1 h2.2, hsum]",
            "      · rw [ite_eq_right h2, ws1, ite_eq_left (by omega), hsum]",
            "  refine ⟨_, _, s3, rfl, hns0, hlanes, ?_⟩",
            "  have ha1 : (core.num.U64.wrapping_add r1 r2).val = r1.val + r2.val := add64 (by omega)",
            "  have ha2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add r1 r2) r3).val = r1.val + r2.val + r3.val := by rw [add64 (by rw [ha1]; omega), ha1]",
            "  rw [ha2, vr1, vr2, vr3, sum_ico_expand (lane s3)]",
            "  simp only [%s, hsum]" % ", ".join("hlanes %d (by decide) (by decide)" % k for k in range(1, 24)),
            "  omega",
        ]
        out.append("\n".join(lines))
    return "\n\n".join(out)


def gen_last_partial_and_final0(w, pr):
    w4 = w // 4
    bnames = " ".join("@MOD@.block4_%d" % (4 * b) for b in range(w4))
    lines = [
        "theorem last_partial_and_final0_blocks_ok (s : Lanes) (s0 rest : U64)",
        "    (hs0 : s0.val < 2 ^ 40) (hB : ∀ k, 1 ≤ k → k < @W@ → lane s k < @P@)",
        "    (hrest : rest.val = ∑ k ∈ Finset.Ico 1 @W@, lane s k) :",
        "    let x0 := ((s0.val + (@MOD@.INTERNAL.val.getD %d 0#u32).val) %% @P@) ^ @E@ %% @P@" % (pr - 1),
        "    let S := rest.val + x0",
        "    let f := fun k =>",
        "      if k = 0 then ((rest.val + @P@ - x0 + con (@MOD@.FINAL.val.getD 0 (Array.repeat @W@#usize 0#u32)) 0) % @P@) ^ @E@ % @P@",
        "      else ((S + lane s k * dg k + con (@MOD@.FINAL.val.getD 0 (Array.repeat @W@#usize 0#u32)) k) % @P@) ^ @E@ % @P@",
        "    ∃ t, @MOD@.last_partial_and_final0_blocks s s0 rest = .ok t ∧",
        "      ∀ k < @W@, lane t k = blockN f k := by",
        "  intro x0 S f",
        "  have hp : @P@ = @PLIT@ := rfl",
        "  have hrest_lt : rest.val < @WM1@ * @P@ := by",
        "    rw [hrest, sum_ico_expand]",
        "    %s; omega" % "; ".join("have := hB %d (by decide) (by decide)" % k for k in range(1, w)),
        "  unfold @MOD@.last_partial_and_final0_blocks %s" % bnames,
        "  have hi_rc := table_idxK @MOD@.INTERNAL %d#usize %d 0#u32 rfl (by decide)" % (pr - 1, pr - 1),
        "  obtain ⟨ux0, hx0, vx0⟩ := sbox_umod_ok s0 (@MOD@.INTERNAL.val.getD %d 0#u32) hs0" % (pr - 1),
        "  have hf0 := table_idxK @MOD@.FINAL 0#usize 0 (Array.repeat @W@#usize 0#u32) rfl (by decide)",
        "  obtain ⟨cf0, hcf0, vcf0⟩ := rc_idxK (@MOD@.FINAL.val.getD 0 (Array.repeat @W@#usize 0#u32)) 0#usize 0 rfl (by decide)",
        "  simp only [hi_rc, hf0, hcf0, p64_ok, remP, lift, bind_ok]",
        "  rw [hx0, bind_ok]",
        "  change ux0.val = x0 at vx0",
        "  have Bx0 : ux0.val < @P@ := by rw [vx0]; exact Nat.mod_lt _ (by decide)",
        "  set sum : U64 := core.num.U64.wrapping_add rest ux0",
        "  have hsum : sum.val = S := by simp only [sum, S]; rw [add64 (by omega), vx0]",
        "  have Bsum : sum.val < @W@ * @P@ := by rw [hsum]; omega",
        "  set v0 : U64 := core.num.U64.wrapping_sub (core.num.U64.wrapping_add rest pU) ux0",
        "  have hv0 : v0.val = rest.val + @P@ - x0 := by",
        "    have ha : (core.num.U64.wrapping_add rest pU).val = rest.val + @P@ := by rw [add64 (by rw [p64_val]; omega), p64_val]",
        "    simp only [v0]; rw [sub64 (by rw [ha]; omega), ha, vx0]",
        "  have Bv0 : v0.val < 2 ^ 40 := by rw [hv0]; omega",
        "  obtain ⟨y0, hy0, vy0⟩ := sbox_umod_ok v0 cf0 Bv0",
        "  rw [hv0, vcf0] at vy0",
        "  have By0 : y0.val < 2 ^ 40 := by rw [vy0]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)",
    ]
    prev = "s"
    for b in range(w4):
        base = 4 * b
        for j in range(4):
            k = base + j
            if k == 0:
                continue
            if b == 0:
                hs_k = "(hB %d (by decide) (by decide))" % k
            else:
                ws_prev = ", ".join("ws%d" % q for q in range(b, 0, -1))
                hs_k = "(by rw [%s]; simp; exact hB %d (by decide) (by decide))" % (ws_prev, k)
            lines.append("  obtain ⟨y%d, hy%d, vy%d⟩ := last_partial_sbox_okK %s %d#usize %d sum rfl (by decide) %s Bsum" % (k, k, k, prev, k, k, hs_k))
            if b > 0:
                ws_prev = ", ".join("ws%d" % q for q in range(b, 0, -1))
                lines.append("  have eq%d : lane %s %d = lane s %d := by rw [%s]; simp" % (k, prev, k, k, ws_prev))
                lines.append("  rw [eq%d] at vy%d" % (k, k))
            lines.append("  rw [hsum] at vy%d" % k)
            lines.append("  have By%d : y%d.val < 2 ^ 40 := by rw [vy%d]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)" % (k, k, k))
        nxt = "s%d" % (b + 1)
        lines.append("  obtain ⟨%s, hs%d, ws%d⟩ := block4_inline_okK %s %d#usize %d y%d y%d y%d y%d rfl (by decide) By%d By%d By%d By%d" % (
            nxt, b + 1, b + 1, prev, base, base, base, base + 1, base + 2, base + 3,
            base, base + 1, base + 2, base + 3))
        prev = nxt
    hys = ", ".join("hy%d" % k for k in range(w))
    hss = ", ".join("hs%d" % (b + 1) for b in range(w4))
    lines.append("  simp only [%s, %s, bind_ok]" % (hys, hss))
    lines.append("  refine ⟨%s, rfl, fun k hk => ?_⟩" % prev)
    for b in range(w4):
        base = 4 * b
        later_blocks = list(range(w4, b + 1, -1))
        def peel_later(indent):
            out_p = []
            for lb in later_blocks:
                out_p.append(indent + "rw [ws%d, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]" % lb)
            out_p.append(indent + "rw [ws%d]; simp only [vy%d, vy%d, vy%d, vy%d]" % (b + 1, base, base + 1, base + 2, base + 3))
            out_p.append(indent + "have hdiv : 4 * (k / 4) = %d := by omega" % base)
            out_p.append(indent + "unfold blockN f; simp only [hdiv]; interval_cases k <;> simp")
            return out_p
        if b < w4 - 1:
            lines.append("  by_cases h%d : k < %d" % (b, base + 4))
            pl = peel_later("    ")
            pl[0] = "  · " + pl[0].lstrip()
            lines.extend(pl)
        else:
            lines.extend(peel_later("  "))
    return "\n".join(lines)


def gen_cols_to_state(w):
    w4 = w // 4
    lines = [
        "theorem cols_to_state_ok (s : Lanes) (st : State) (hB : ∀ k < @W@, lane s k < 2 ^ 40) :",
        "    ∃ out : State, @MOD@.cols_to_state s st = .ok out ∧",
        "      ∀ k < @W@, con out k = columnsN (lane s) k % @P@ := by",
        "  have hp : @P@ = @PLIT@ := rfl",
        "  unfold @MOD@.cols_to_state @MOD@.cols_to_state_loop",
        "  refine loop_spec (fun (x : State × Usize) => @MOD@.cols_to_state_loop.body s x.1 x.2)",
        "    (fun n x => x.2.val + n = 4 ∧ ∀ k < @W@, k % 4 < x.2.val → con x.1 k = columnsN (lane s) k % @P@)",
        "    (fun out => ∀ k < @W@, con out k = columnsN (lane s) k % @P@) ?_ ?_ 4 (st, 0#usize) ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩",
        "  · rintro n ⟨u, c⟩ ⟨hn, hd⟩",
        "    dsimp only at hn hd ⊢",
        "    have hc : c < 4#usize := by change c.val < 4; omega",
        "    unfold @MOD@.cols_to_state_loop.body",
        "    simp only [hc, ↓reduceIte, p64_ok, remP, lift, bind_ok]",
        "    have e1 : (core.num.Usize.wrapping_add c 1#usize).val = c.val + 1 := addU (by change c.val + 1 < _; omega)",
    ]
    for m in range(1, w4):
        off = 4 * m
        lines.append("    have e%d : (core.num.Usize.wrapping_add c %d#usize).val = c.val + %d := addU (by change c.val + %d < _; omega)" % (off, off, off, off))
    lines.append("    obtain ⟨x0, hx0, vx0⟩ := idx s c (by omega)")
    for m in range(1, w4):
        off = 4 * m
        lines.append("    obtain ⟨x%d, hx%d, vx%d⟩ := idx s (core.num.Usize.wrapping_add c %d#usize) (by rw [e%d]; omega)" % (m, m, m, off, off))
        lines.append("    rw [e%d] at vx%d" % (off, m))
    lines.append("    simp only [%s, p64_ok, remP, lift, bind_ok]" % ", ".join("hx%d" % m for m in range(w4)))
    for m in range(w4):
        lines.append("    have B%d : x%d.val < 2 ^ 40 := by rw [vx%d]; exact hB _ (by omega)" % (m, m, m))
    lines.append("    have t1 : (core.num.U64.wrapping_add x0 x1).val = x0.val + x1.val := add64 (by omega)")
    lines.append("    generalize core.num.U64.wrapping_add x0 x1 = q1 at t1 ⊢")
    for m in range(2, w4):
        prev = "q%d" % (m - 1)
        cur = "sum" if m == w4 - 1 else "q%d" % m
        lines.append("    have t%d : (core.num.U64.wrapping_add %s x%d).val = %s.val + x%d.val := add64 (by omega)" % (m, prev, m, prev, m))
        lines.append("    generalize core.num.U64.wrapping_add %s x%d = %s at t%d ⊢" % (prev, m, cur, m))
    for m in range(w4):
        lines.append("    set w%d : @TY@ := UScalar.cast .U32 (umod (core.num.U64.wrapping_add x%d sum) pU)" % (m, m))
        lines.append("    have hw%d : w%d.val = (x%d.val + sum.val) %% @P@ := by" % (m, m, m))
        lines.append("      have hm : (umod (core.num.U64.wrapping_add x%d sum) pU).val = (x%d.val + sum.val) %% @P@ := by rw [umodP_val, add64 (by omega)]" % (m, m))
        lines.append("      simp only [w%d]; rw [cast32 (by rw [hm]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hm]" % m)
    lines.append("    obtain ⟨u0, g0, wu0⟩ := state_upd u c w0 (by omega)")
    for m in range(1, w4):
        off = 4 * m
        lines.append("    obtain ⟨u%d, g%d, wu%d⟩ := state_upd u%d (core.num.Usize.wrapping_add c %d#usize) w%d (by rw [e%d]; omega)" % (m, m, m, m - 1, off, m, off))
        lines.append("    rw [e%d] at wu%d" % (off, m))
    hxs = ", ".join("hx%d" % m for m in range(w4))
    gs = ", ".join("g%d" % m for m in range(w4))
    ws_vars = ", ".join("w%d" % m for m in range(w4))
    lines.append("    simp only [%s, bind_ok]" % gs)
    lines.append("    refine ⟨_, rfl, by dsimp only; rw [e1]; omega, fun j hj hjc => ?_⟩")
    lines.append("    dsimp only at hjc ⊢; rw [e1] at hjc")
    lines.append("    rw [%s]" % ", ".join("wu%d" % m for m in range(w4 - 1, -1, -1)))
    lines.append("    by_cases hlt : j % 4 < c.val")
    lines.append("    · split_ifs <;> first | exact hd j hj hlt | omega")
    lines.append("    · have hm : j % 4 = c.val := by omega")
    disj = " ∨ ".join("j = c.val + %d" % (4 * m) if m > 0 else "j = c.val" for m in range(w4))
    lines.append("      have hj' : %s := by omega" % disj)
    lines.append("      unfold columnsN; rw [hm]")
    rcases_pat = " | ".join("h" for _ in range(w4))
    hws = ", ".join("hw%d" % m for m in range(w4))
    vxs = ", ".join("← vx%d" % m for m in range(w4))
    lines.append("      rcases hj' with %s <;> subst h <;> simp only [%s, %s] <;> split_ifs <;> first | (congr 1; omega) | omega" % (rcases_pat, hws, vxs))
    lines.append("  · rintro ⟨u, c⟩ ⟨hn, hd⟩")
    lines.append("    dsimp only at hn hd ⊢")
    lines.append("    have hc : ¬ c < 4#usize := by change ¬ c.val < 4; omega")
    lines.append("    unfold @MOD@.cols_to_state_loop.body")
    lines.append("    simp only [hc, ↓reduceIte]")
    lines.append("    exact ⟨u, rfl, fun j hj => hd j hj (by omega)⟩")
    return "\n".join(lines)


def gen_partial_chain(w, pr):
    if w == 16:
        return """  obtain ⟨⟨s10, s01, rest1⟩, hloop, hp10⟩ : ∃ res,
      @MOD@.permute_lanes_loop s9 s0 rest 0#usize = .ok res ∧
        PRep res.1 res.2.1 res.2.2 (rounds (fun r => partialRound (internalC r)) %d z5) := by
    unfold @MOD@.permute_lanes_loop
    refine loop_spec (fun x => @MOD@.permute_lanes_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun n x => x.2.2.2.val + n = %d ∧ PRep x.1 x.2.1 x.2.2.1 (rounds (fun r => partialRound (internalC r)) x.2.2.2.val z5))
      (fun res => PRep res.1 res.2.1 res.2.2 (rounds (fun r => partialRound (internalC r)) %d z5))
      ?_ ?_ %d (s9, s0, rest, 0#usize) ⟨rfl, hp9⟩
    · rintro n ⟨u, u0, ur, r⟩ ⟨hn, hP⟩
      dsimp only at hn hP ⊢
      have hr : r < %d#usize := by change r.val < %d; omega
      have hi : Array.index_usize @MOD@.INTERNAL r = .ok (@MOD@.INTERNAL.val.getD r.val 0#u32) :=
        table_idxK @MOD@.INTERNAL r r.val 0#u32 rfl (by change r.val < %d; omega)
      obtain ⟨u0', ur', u', hstep, hP'⟩ := partial_step_rep hP (@MOD@.INTERNAL.val.getD r.val 0#u32)
      have er : (core.num.Usize.wrapping_add r 1#usize).val = r.val + 1 := addU (by change r.val + 1 < _; omega)
      unfold @MOD@.permute_lanes_loop.body
      simp only [hr, ↓reduceIte, hi, hstep, lift, bind_ok]
      refine ⟨(u', u0', ur', core.num.Usize.wrapping_add r 1#usize), rfl, by dsimp only; omega, ?_⟩
      dsimp only; rw [er]; exact hP'
    · rintro ⟨u, u0, ur, r⟩ ⟨hn, hP⟩
      dsimp only at hn hP ⊢
      have hr : ¬ r < %d#usize := by change ¬ r.val < %d; omega
      unfold @MOD@.permute_lanes_loop.body
      simp only [hr, ↓reduceIte]
      have heq : r.val = %d := by omega
      exact ⟨(u, u0, ur), rfl, by rw [← heq]; exact hP⟩""" % (pr - 1, pr - 1, pr - 1, pr - 1, pr - 1, pr - 1, pr, pr - 1, pr - 1, pr - 1)
    else:
        lines = []
        cur_s, cur_s0, cur_r, cur_hp = "s9", "s0", "rest", "hp9"
        for step in range(pr - 1):
            nxt_s = "sp%d" % (step + 1)
            nxt_s0 = "s0p%d" % (step + 1)
            nxt_r = "rp%d" % (step + 1)
            nxt_hp = "hpp%d" % (step + 1)
            lines.append("  have hic%d := table_idxK @MOD@.INTERNAL %d#usize %d 0#u32 rfl (by decide)" % (step, step, step))
            lines.append("  obtain ⟨%s, %s, %s, hps%d, %s⟩ := partial_step_rep %s (@MOD@.INTERNAL.val.getD %d 0#u32)" % (nxt_s0, nxt_r, nxt_s, step, nxt_hp, cur_hp, step))
            lines.append("  change PRep %s %s %s (rounds (fun r => partialRound (internalC r)) %d z5) at %s" % (nxt_s, nxt_s0, nxt_r, step + 1, nxt_hp))
            cur_s, cur_s0, cur_r, cur_hp = nxt_s, nxt_s0, nxt_r, nxt_hp
        lines.append("  let s10 := %s; let s01 := %s; let rest1 := %s" % (cur_s, cur_s0, cur_r))
        lines.append("  have hp10 : PRep s10 s01 rest1 (rounds (fun r => partialRound (internalC r)) %d z5) := %s" % (pr - 1, cur_hp))
        return "\n".join(lines)


def gen_partial_chain_rw(w, pr):
    if w == 16:
        return "  rw [hloop, bind_ok_triple]"
    else:
        return "\n".join("  rw [hic%d, bind_ok, hps%d, bind_ok_pair2]" % (s, s) for s in range(pr - 1))


def instance(cfg, w, pr, include_hash=True):
    t = read("template.lean.in")
    t = t.replace("@SBOX@", read("sbox_%s.lean.in" % cfg["E"]).rstrip("\n"))
    t = t.replace("@COLUMNS_DEF@", gen_columns_def(w))
    t = t.replace("@COLUMNS_CAST@", gen_columns_cast(w))
    t = t.replace("@COLUMNS_BOUND@", gen_columns_bound(w))
    t = t.replace("@INIT_BLOCKS@", gen_init_blocks(w))
    t = t.replace("@MIX_COL@", gen_mix_col(w))
    t = t.replace("@FULL_SBOX_BLOCKS@", gen_full_sbox_blocks(w))
    t = t.replace("@SUM_ICO_EXPAND@", gen_sum_ico_expand(w))
    t = t.replace("@COLS_TO_PARTIAL@", gen_cols_to_partial(w))
    t = t.replace("@PARTIAL_STEP@", gen_partial_step(w))
    t = t.replace("@LAST_PARTIAL_FINAL0@", gen_last_partial_and_final0(w, pr))
    t = t.replace("@COLS_TO_STATE@", gen_cols_to_state(w))
    t = t.replace("@PARTIAL_CHAIN@", gen_partial_chain(w, pr))
    t = t.replace("@PARTIAL_CHAIN_RW@", gen_partial_chain_rw(w, pr))
    if include_hash:
        t = t.replace("@HASH@", read("hash_common.lean.in").rstrip("\n") + "\n\n" +
                      read("compress_%d.lean.in" % w).rstrip("\n"))
    else:
        t = t.replace("@HASH@", "")
    subs = dict(cfg)
    del subs["widths"]
    subs.update(
        NS="W%d" % w, W=str(w), RATE=str(w - 8), W4=str(w // 4), WM1=str(w - 1), PR=str(pr),
        PRM1=str(pr - 1),
        MOD="%s.poseidon2.w%d" % (cfg["FP"], w), RUSTMOD="%s::poseidon2::w%d" % (cfg["FP"], w),
    )
    for k in sorted(subs, key=len, reverse=True):
        t = t.replace("@%s@" % k, subs[k])
    assert "@" not in t.replace("@[", ""), "unfilled placeholder: " + [l for l in t.splitlines() if "@" in l.replace("@[", "")][:5]
    return t


def main():
    cfg = FIELDS[sys.argv[1]]
    out = [
        "import %s" % cfg["FIELD"],
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 1000000",
        "",
    ]
    for w, pr in sorted(cfg["widths"].items()):
        out.append(instance(cfg, w, pr, include_hash=(sys.argv[1] == "baby_bear")))
    sys.stdout.write("\n".join(out))


if __name__ == "__main__":
    main()
