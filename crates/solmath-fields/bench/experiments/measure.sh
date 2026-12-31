#!/usr/bin/env bash
# Measure every candidate patch against the unpatched table (both
# overflow-check settings). Output: patch, setting, key, baseline, patched.
#   bench/experiments/measure.sh PLATFORM_TOOLS_DIR
set -euo pipefail
tools=$(cd "$1" && pwd); cd "$(dirname "$0")"; here=$(pwd)
runner=$here/../runner/target/release/runner
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
for of in false true; do "$here/../cu.sh" "$tools" $of "$runner" > "$tmp/base-$of.tsv"; done
cat 03-bb-kb-dot-product.patch 03F-m31-dot-product.FROZEN.patch > "$tmp/03-all.patch"
for p in 01-bb-kb-add-sub-keep-mod64 01F-m31-add-sub-keep-mod64.FROZEN 02-bb-kb-poseidon2-fused-rounds \
         02F-m31-poseidon2-fused-full-rounds.FROZEN 04Q-quintic-add-sub-mod64.ASPIS-IDENTICAL 03-all; do
  f=$p.patch; [ -f "$f" ] || f=$tmp/$p.patch
  feat=; [ "$p" = 03-all ] && feat=exp-dot
  for of in false true; do
    BENCH_FEATURES=$feat ./try.sh "$tools" "$f" $of > "$tmp/$p-$of.tsv" 2> "$tmp/$p-$of.err"
    grep -q "13 passed" "$tmp/$p-$of.err" || { echo "differential tests did not pass for $p" >&2; cat "$tmp/$p-$of.err" >&2; exit 1; }
    python3 - "$p" "$of" "$tmp/base-$of.tsv" "$tmp/$p-$of.tsv" <<'PY'
import sys
p, of, b, t = sys.argv[1:]
def load(f):
    return {(l.split("\t")[0], l.split("\t")[1]): float(l.split("\t")[9]) for l in open(f)}
B, T = load(b), load(t)
for k, v in T.items():
    if k[1] != "solmath-fields":
        continue
    if k not in B or abs(v - B[k]) > 0.05:
        print(f"{p}\t{of}\t{k[0]}\t{B.get(k, '')}\t{v}")
PY
  done
done
