#!/usr/bin/env bash
# Check the proofs, translation freshness, and AXIOMS.txt.
#   proofs/check.sh AENEAS_LEAN_DIR [TOOLS_DIR]
# AENEAS_LEAN_DIR is `backends/lean` of Aeneas at 0d21a9ec, built with
# `lake exe cache get && lake build Aeneas` (Lean 4.36.0-rc2).
# TOOLS_DIR holds `charon`, `charon-driver` and `aeneas` (or pass via
# TOOLS_DIR env var, or place them on PATH).
set -euo pipefail
lib=$(cd "$1" && pwd)
proofs_dir=$(cd "$(dirname "$0")" && pwd)
tools_arg="${2:-${TOOLS_DIR:-}}"
if [ -z "$tools_arg" ] && command -v aeneas >/dev/null 2>&1; then
  tools_arg=$(dirname "$(command -v aeneas)")
fi
if [ -z "$tools_arg" ] || [ ! -x "$tools_arg/charon" ] || [ ! -x "$tools_arg/aeneas" ]; then
  echo "FAIL: TOOLS_DIR with charon and aeneas is required as \$2, \$TOOLS_DIR, or on PATH" >&2
  exit 1
fi
tools=$(cd "$tools_arg" && pwd)
"$proofs_dir/coverage.sh"
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
"$proofs_dir/translate.sh" "$tools" "$out/gen"
for gen_file in Types.lean Funs.lean FunsExternal_Template.lean; do
  if ! diff -u "$proofs_dir/lean/SolmathFields/$gen_file" "$out/gen/SolmathFields/$gen_file"; then
    echo "FAIL: committed proofs/lean/SolmathFields/$gen_file differs from fresh translation of src/" >&2
    exit 1
  fi
done
cd "$proofs_dir/lean"
mkdir "$out/SolmathFields"
path="$out:$lib/.lake/build/lib/lean"
for d in "$lib"/.lake/packages/*; do path="$path:$d/.lake/build/lib/lean"; done
for m in SolmathFields/Types SolmathFields/FunsExternal SolmathFields/Funs Poseidon Field Common Qm31 Sponge Inv Bytes Quintic Decic BabyBear BabyBearQuintic BabyBearDecic BabyBearPoseidon2 KoalaBear KoalaBearExt KoalaBearQuintic KoalaBearDecic KoalaBearPoseidon Goldilocks GoldilocksExt GoldilocksPoseidon2; do
  LEAN_PATH="$path" lean -R . -o "$out/$m.olean" "$m.lean" >"$out/log" 2>&1 || { cat "$out/log"; exit 1; }
  if grep -E "declaration uses .sorry|sorryAx" "$out/log"; then exit 1; fi
  awk '
    /depends on axioms|does not depend on any axioms/ { if (active) print buf; buf = $0; active = 1; next }
    active && /^ / { buf = buf $0; next }
    active { print buf; active = 0 }
    END { if (active) print buf }
  ' "$out/log" | tee -a "$out/axioms"
done
if ! diff -u "$proofs_dir/AXIOMS.txt" "$out/axioms"; then
  echo "FAIL: freshly printed axioms differ from committed proofs/AXIOMS.txt" >&2
  exit 1
fi
python3 - "$proofs_dir/coverage.tsv" "$out/axioms" <<'PYTHON'
import csv
import re
import sys

with open(sys.argv[1], encoding="utf-8") as src:
    expected = {name.strip() for row in csv.DictReader(src, delimiter="\t")
                for name in row["theorem"].split(",")}
standard = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
with open(sys.argv[2], encoding="utf-8") as log:
    for line in log:
        match = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",
            line.strip(),
        )
        if not match:
            sys.exit(f"Unexpected Lean output: {line}")
        seen.add(match[1])
        if match[2]:
            extra = {a.strip() for a in match[2].split(",")} - standard
            if extra:
                sys.exit(f"{match[1]} depends on {sorted(extra)}")
if expected - seen:
    sys.exit(f"Missing #print axioms for {sorted(expected - seen)}")
PYTHON
echo "all proofs checked"
