#!/usr/bin/env bash
# Check the proofs.
#   proofs/check.sh AENEAS_LEAN_DIR
# AENEAS_LEAN_DIR is `backends/lean` of Aeneas at 0d21a9ec, built with
# `lake exe cache get && lake build Aeneas` (Lean 4.36.0-rc2).
set -euo pipefail
lib=$(cd "$1" && pwd)
proofs_dir=$(cd "$(dirname "$0")" && pwd)
"$proofs_dir/coverage.sh"
cd "$proofs_dir/lean"
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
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
  ' "$out/log"
done
echo "all proofs checked"
