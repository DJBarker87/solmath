"""Generate function equalities and transport the coverage.tsv statements."""
import argparse
import csv
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
OFF = "SolmathFields"
ON = "SolmathFieldsChecked"


def definitions(namespace):
    text = (LEAN / namespace / "Funs.lean").read_text()
    result = {}
    for block in text.split("/--"):
        m = re.search(r"^(?:@[^\n]*? )?def (\S+)([\s\S]*)", block, re.M)
        if m:
            result[m[1]] = m[2].split("\nend SolmathFields")[0].rstrip()
    if len(result) != 1629:
        raise ValueError("review the generated definition inventory")
    return result


off, on = definitions(OFF), definitions(ON)
assert off.keys() == on.keys()
changed = {n for n in off if off[n] != on[n]}
deps = {n: sorted(set(re.findall(r"[\w.]+", body)) & off.keys()) for n, body in off.items()}


# Include every non-trait definition and the trait methods called from them.
required = {n for n in off if ".Insts." not in n}
for n in reversed(list(off)):
    if n in required:
        required.update(deps[n])
assert len(changed) == 153 and changed <= required


def function(row):
    n = (row["module"] + "::" + row["item"]).replace("::", ".")
    if n not in off:
        base, item = n.rsplit(".", 1)
        n = f"{base}.impl.{item}"
    assert n in off, n
    return n


def group(name):
    if name.startswith(("m31.", "qm31.")):
        return "M31"
    if ".poseidon2." not in name:
        for prefix in ("goldilocks", "baby_bear", "koala_bear"):
            if name.startswith(prefix + "."):
                return prefix.title().replace("_", "")
    return "Poseidon" if "poseidon2." in name else "Tower"


def index_proof(n):
    if "prefixes_loop0.body" in n:
        return """  by_cases hi : i < limit
  · have hv : i.val < limit.val := hi
    have e1 := indexAdd i 1#usize (by change i.val + 1 < _; omega)
    have e2 := indexAdd i 2#usize (by change i.val + 2 < _; omega)
    have e3 := indexAdd i 3#usize (by change i.val + 3 < _; omega)
    have e4 := indexAdd i 4#usize (by change i.val + 4 < _; omega)
    simp only [ite_eq_left hi, e1, e2, e3, e4, lift, bind_ok]
  · simp only [ite_eq_right hi]"""
    if n.endswith("batch_inv_prefixes"):
        ns = n.split(".")[0]
        return f"""  by_cases hn : Slice.len xs ≥ 4#usize
  · have hv : 4 ≤ (Slice.len xs).val := hn
    have e := indexSub (Slice.len xs) 3#usize (by change 3 ≤ _; omega)
    have loopEq := Refinement.{ns}.batch_inv_prefixes_loop0 _ (limitBound _ hv)
    simp only [ite_eq_left hn, e, lift, bind_ok, loopEq]
  · simp only [ite_eq_right hn]"""
    if "Std.Usize.wrapping_add" in off[n]:
        return """  by_cases hi : i < n
  · have hv : i.val < n.val := hi
    have hn := indexLt n
    have e := indexAdd i 1#usize (by change i.val + 1 < _; omega)
    simp only [ite_eq_left hi, e, lift, bind_ok]
  · simp only [ite_eq_right hi]"""
    count = 4 if "loop0.body" in n else 1
    test, bound = ("j ≥ 5#usize", "5 ≤ j.val") if count == 4 else ("j > 1#usize", "1 < j.val")
    lines = [f"  by_cases hj : {test}", f"  · have hv : {bound} := hj"]
    for k in range(1, count + 1):
        lines.append(f"    have e{k} := indexSub j {k}#usize (by change {k} ≤ _; omega)")
    rules = ", ".join(f"e{k}" for k in range(1, count + 1))
    return "\n".join(lines + [f"    simp only [ite_eq_left hj, {rules}, lift, bind_ok]", "  · simp only [ite_eq_right hj]"])


def equality(n):
    args, binders, intro = "", "", ""
    body = off[n]
    loop = n.endswith("batch_inv_prefixes_loop0")
    limited = loop or n.endswith("batch_inv_prefixes_loop0.body")
    if limited:
        binders = " (limit : Usize) (h : limit.val + 3 < UScalar.size .Usize)"
        args = " xs prefixes acc i limit" if loop else " xs limit"
        binders += " (xs : Slice U32)" + (" (prefixes : Slice U32) (acc : U64) (i : Usize)" if loop else "")
    if n in changed and not limited:
        intro = "  funext " + " ".join(re.findall(r"\((\w+) :", body.split(":=")[0])) + "\n"
    if limited and not loop:
        intro = "  funext prefixes acc i\n"
    lhs, rhs = ON + "." + n, OFF + "." + n
    rules = ["Refinement." + d for d in deps[n] if not d.endswith("batch_inv_prefixes_loop0")]
    if loop:
        rules = [r + " limit h" for r in rules]
    proof = f"theorem Refinement.{n}{binders} :\n    {lhs}{args} = {rhs}{args} := by\n{intro}"
    proof += f"  unfold {lhs} {rhs}\n"
    if rules:
        proof += "  simp only [" + ", ".join(rules) + "]\n"
    if n not in changed:
        if not rules:
            proof += "  rfl\n"
    elif n.endswith(".verify_path"):
        proof += """  by_cases h : depth < 64#usize
  · have hv : depth.val < 64 := h
    have e := shiftR index (UScalar.cast .U32 depth)
      (by rw [SolmathFields.Correct.castU32 (by omega)]; exact hv)
    simp only [ite_eq_left h, lift, bind_ok, e]
  · simp only [ite_eq_right h]
"""
    elif n.endswith(".hash"):
        rate = OFF + "." + n.rsplit(".", 1)[0] + ".RATE"
        proof += f"""  have e := indexAdd {rate} 1#usize
    (lt_of_lt_of_le (by unfold {rate}; decide) SolmathFields.Correct.sizeU)
  simp only [e, lift]
"""
    elif n == "quintic.m31_mul_fast":
        proof += """  have e := checkedMul (UScalar.cast .U64 a) (UScalar.cast .U64 b) (by
    rw [SolmathFields.Correct.cast64, SolmathFields.Correct.cast64]
    change a.val * b.val < 2^32 * 2^32
    exact Nat.mul_lt_mul'' (SolmathFields.Correct.u32_lt a) (SolmathFields.Correct.u32_lt b))
  simp only [lift, bind_ok, e]
"""
    elif "Std.Usize.wrapping_" in body:
        proof += index_proof(n) + "\n"
    elif "Std.U64.wrapping_mul" in body:
        ns = n.split(".")[0]
        proof += f"""  simp only [{OFF}.{ns}.P64, {OFF}.{ns}.P, lift, bind_ok,
    checkedMul 2#u64 (UScalar.cast .U64 {prime[ns]}#u32) (by decide)]
"""
    else:
        # The two byte samplers contain up to eight slice conversions.
        config = " (config := { maxSteps := 500000 })" if n.endswith("_sample_f") else ""
        proof += f"  simp{config} (disch := decide) only [shiftL, shiftR]\n"
    if "match " in body and rules:
        proof = proof.rstrip() + "\n  rfl\n"
    return proof


prime = {"m31": 2147483647, "baby_bear": 2013265921, "koala_bear": 2130706433}

def generate(g, rows):
    prelude = """-- Generated by generate_checked.py.
import CheckedOps
import SolmathFields.Funs
import SolmathFieldsChecked.Funs

open Aeneas Aeneas.Std Aeneas.Std.Result CheckedOps
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

"""
    if g in ("Poseidon", "Tower"):
        imports = "import Poseidon\nimport RefineM31\n"
        if g == "Poseidon":
            imports += "import RefineGoldilocks\nimport RefineBabyBear\nimport RefineKoalaBear\n"
        prelude = prelude.replace("import CheckedOps", imports + "import CheckedOps")
    names = [n for n in off if group(n) == g and n in required and n != "qm31.Qm31.mul"]
    audit = "".join(f"#print axioms Refinement.{n}\n" for n in names)
    yield f"Refine{g}", prelude + "\n".join(equality(n) for n in names) + "\n" + audit
    selected = [row for row in rows if group(function(row)) == g]
    modules = sorted({r["file"][:-5] for r in selected})
    imports = ["Transfer", f"Refine{g}"] + modules
    if g == "M31":
        imports.append("CheckedQm31")
    s = "-- Generated by generate_checked.py.\n" + "".join(f"import {m}\n" for m in imports)
    printed = set()
    for r in selected:
        ts = [t.strip() for t in r["theorem"].split(",")]
        for old in ts:
            if old in printed:
                continue
            printed.add(old)
            new = old.replace(OFF + ".", ON + ".")
            s += f"\ntheorem {new} :\n    checked_statement% {old} := by\n"
            if old.endswith(".qm31_mul_field"):
                s += f"  intro a b ha hb\n  rw [Refinement.qm31.Qm31.mul a b ha hb]\n  exact {old} a b ha hb\n"
            elif old.endswith(("Decic.from_le_bytes_correct", ".decic_from_le_bytes_correct")):
                # Keep the let-bound decoder shared across the ten coordinates.
                s += f"  rewrite [Refinement.{function(r)}]\n  exact {old}\n"
            else:
                s += f"  transfer_from {old}\n"
            s += f"#print axioms {new}\n"
        s += f"#covers {ON}.{function(r)} by " + " ".join(t.replace(OFF + ".", ON + ".") for t in ts) + "\n"
    yield f"Checked{g}", s


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--group")
    args = parser.parse_args()
    with (ROOT / "coverage.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    print(len(changed), "changed definitions")
    for g in ["M31", "Goldilocks", "BabyBear", "KoalaBear", "Poseidon", "Tower"]:
        if args.group and args.group != g:
            continue
        for module, content in generate(g, rows):
            target = LEAN / (module + ".lean")
            if args.check:
                if target.read_text() != content:
                    raise SystemExit(f"stale generated file: {target.name}")
            else:
                target.write_text(content)
