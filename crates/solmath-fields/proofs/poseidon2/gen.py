#!/usr/bin/env python3
"""Emit the Poseidon2 proofs for a 31-bit field from one template.

    python3 proofs/poseidon2/gen.py baby_bear > proofs/lean/BabyBearPoseidon2.lean

The template (template.lean.in plus the sbox_* and mix_columns_* pieces) is
parameterised by the field module, the prime, the S-box exponent, the width
and the number of partial rounds. Each width becomes one namespace of the
output file. A further field needs a FIELDS entry, a `<Field>.lean` file
providing p, F, P64_ok, P64_val, remP, umodP_val and cast_mod, and an S-box
piece for its exponent.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

FIELDS = {
    "baby_bear": dict(
        FIELD="BabyBear", FNS="BabyBear", FP="baby_bear", TY="baby_bear.BabyBear", TYNAME="BabyBear",
        PLIT="2013265921", E="7", widths={16: 13, 24: 21},
    ),
}


WIDTH16_EDITS = [
    ("Rt k hk, Rt _ (by omega), Rt _ (by omega), Rt _ (by omega), Rt _ (by omega), Rt _ (by omega), Rt _ (by omega)]",
     "Rt k hk, Rt _ (by omega), Rt _ (by omega), Rt _ (by omega), Rt _ (by omega)]"),
    ("    have a4 := Bt (k % 4 + 16) (by omega)\n    have a5 := Bt (k % 4 + 20) (by omega)\n", ""),
]


def read(name):
    with open(os.path.join(HERE, name)) as f:
        return f.read()


def instance(cfg, w, pr):
    t = read("template.lean.in")
    t = t.replace("@SBOX@", read("sbox_%s.lean.in" % cfg["E"]).rstrip("\n"))
    t = t.replace("@MIXCOLS@", read("mix_columns_%d.lean.in" % w).rstrip("\n"))
    t = t.replace("@HASH@", read("hash_common.lean.in").rstrip("\n") + "\n\n" +
                  read("compress_%d.lean.in" % w).rstrip("\n"))
    subs = dict(cfg)
    del subs["widths"]
    subs.update(
        NS="W%d" % w, W=str(w), RATE=str(w - 8), W4=str(w // 4), WM1=str(w - 1), PR=str(pr),
        MOD="%s.poseidon2.w%d" % (cfg["FP"], w), RUSTMOD="%s::poseidon2::w%d" % (cfg["FP"], w),
    )
    for k in sorted(subs, key=len, reverse=True):
        t = t.replace("@%s@" % k, subs[k])
    if w == 16:
        # external_rep: four entries per column instead of six
        for old, new in WIDTH16_EDITS:
            assert old in t, old
            t = t.replace(old, new)
    assert "@" not in t.replace("@[", ""), "unfilled placeholder"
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
        out.append(instance(cfg, w, pr))
    sys.stdout.write("\n".join(out))


if __name__ == "__main__":
    main()
