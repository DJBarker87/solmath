#!/usr/bin/env bash
# Check the proofs, translation freshness, and AXIOMS.txt for solmath-fields
# and solmath-hash.
#   proofs/check.sh AENEAS_LEAN_DIR [TOOLS_DIR] [--update-axioms]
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
for gen_file in \
  SolmathFields/{Types,Funs,FunsExternal_Template}.lean \
  SolmathFieldsChecked/Funs.lean \
  SolmathHash/{Types,Funs}.lean \
  SolmathHashChecked/Funs.lean; do
  if ! diff -u "$proofs_dir/lean/$gen_file" "$out/gen/$gen_file"; then
    echo "FAIL: committed proofs/lean/$gen_file differs from fresh translation of src/" >&2
    exit 1
  fi
done
if [[ -e "$out/gen/SolmathHash/FunsExternal_Template.lean" ]]; then
  echo "FAIL: SolmathHash emitted opaque external declarations" >&2
  exit 1
fi
cd "$proofs_dir/lean"
mkdir "$out/SolmathFields" "$out/SolmathFieldsChecked" "$out/SolmathHash" "$out/SolmathHashChecked"
path="$out:$lib/.lake/build/lib/lean"
for d in "$lib"/.lake/packages/*; do path="$path:$d/.lake/build/lib/lean"; done
modules=(
  SolmathFields/Types SolmathFields/FunsExternal SolmathFields/Funs
  SolmathHash/Types SolmathHash/Funs DepBridge
  Arith Field Common Qm31 Inv Bytes Quintic Decic
  BabyBear BabyBearQuintic BabyBearDecic
  KoalaBear KoalaBearExt KoalaBearQuintic KoalaBearDecic
  Goldilocks GoldilocksExt
  Poseidon Sponge BabyBearPoseidon2 KoalaBearPoseidon GoldilocksPoseidon2
  SolmathFieldsChecked/Funs SolmathHashChecked/Funs CheckedOps CheckedBounds Transfer
  RefineM31 CheckedQm31 CheckedM31 RefineGoldilocks CheckedGoldilocks
  RefineBabyBear CheckedBabyBear RefineKoalaBear CheckedKoalaBear
  RefinePoseidon CheckedPoseidon RefineTower CheckedTower
)
for m in "${modules[@]}"; do
  for attempt in 1 2; do
    if [[ -r /proc/meminfo ]]; then
      awk '/MemAvailable:/ && $2 < 10485760 {exit 1}' /proc/meminfo || {
        echo "Less than 10 GiB available before $m" >&2; exit 1;
      }
    fi
    echo "Checking $m.lean (attempt $attempt)"
    rc=0
    LEAN_PATH="$path" timeout 900 lean -j1 -R . -o "$out/$m.olean" "$m.lean" >"$out/log" 2>&1 || rc=$?
    if [[ $rc == 0 ]]; then break; fi
    cat "$out/log"
    if [[ $rc != 124 || $attempt == 2 ]]; then exit "$rc"; fi
  done
  if grep -E "declaration uses .sorry|sorryAx" "$out/log"; then exit 1; fi
  awk '
    /depends on axioms|does not depend on any axioms/ { if (active) print buf; buf = $0; active = 1; next }
    active && /^ / { buf = buf $0; next }
    active { print buf; active = 0 }
    END { if (active) print buf }
  ' "$out/log" | tee -a "$out/axioms"
done
python3 - "$proofs_dir/coverage.tsv" "$out/axioms" <<'PYTHON'
import csv
import re
import sys

with open(sys.argv[1], encoding="utf-8") as src:
    rows = list(csv.DictReader(src, delimiter="\t"))
expected = {name.strip() for row in rows for name in row["theorem"].split(",")}
expected |= {
    name.strip()
        .replace("SolmathFields.", "SolmathFieldsChecked.", 1)
        .replace("SolmathHash.", "SolmathHashChecked.", 1)
    for row in rows for name in row["theorem"].split(",")
}
from pathlib import Path
for pattern in ("Refine*.lean", "Checked*.lean"):
    for module in Path(".").glob(pattern):
        expected.update(re.findall(r"^#print axioms (\S+)", module.read_text(), re.M))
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
if [[ ${3:-} == --update-axioms ]]; then
  cp "$out/axioms" "$proofs_dir/AXIOMS.txt"
fi
if ! diff -u "$proofs_dir/AXIOMS.txt" "$out/axioms"; then
  echo "FAIL: freshly printed axioms differ from committed proofs/AXIOMS.txt" >&2
  exit 1
fi
echo "all proofs checked"
