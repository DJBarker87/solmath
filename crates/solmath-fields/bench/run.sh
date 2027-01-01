#!/usr/bin/env bash
# Reproduce every measured table in bench/RESULTS.md and bench/results.json.
#   bench/run.sh PLATFORM_TOOLS_DIR [--experiments]
# PLATFORM_TOOLS_DIR: Anza platform-tools v1.57 (`rust/`, `llvm/`).
# The host runner (Mollusk 0.17.1) needs rustc >= 1.98.1; to use another
# toolchain set RUNNER_TOOLCHAIN (rustup name) and RUNNER_FLAGS=--ignore-rust-version.
# --experiments also re-measures every patch in bench/experiments (slow).
set -euo pipefail
tools=$(cd "$1" && pwd); with_exp=${2:-}; cd "$(dirname "$0")"; here=$(pwd)
mkdir -p out
tc=${RUNNER_TOOLCHAIN:+"+$RUNNER_TOOLCHAIN"}
(cd runner && cargo $tc build --release --locked --quiet -j2 ${RUNNER_FLAGS:-} \
  && cargo $tc build --release --locked --quiet -j2 ${RUNNER_FLAGS:-} --features trace --target-dir target-trace)
runner=$here/runner/target/release/runner
./cu.sh "$tools" false "$runner" > out/cu-overflow-off.tsv
./cu.sh "$tools" true "$runner" > out/cu-overflow-on.tsv
./size.sh "$tools" > out/size.tsv
(cd stack && python3 gen.py && RUSTC_BOOTSTRAP=1 PATH="$tools/rust/bin:$PATH" RUSTC="$tools/rust/bin/rustc" \
  CC="$tools/llvm/bin/clang" AR="$tools/llvm/bin/llvm-ar" RUSTFLAGS="-Z emit-stack-sizes" \
  "$tools/rust/bin/cargo" build --release --target sbpfv3-solana-solana --quiet -j2)
python3 stack.py "$tools/llvm/bin" stack/target/sbpfv3-solana-solana/release/stack_probe.so probe_ > out/stack.tsv
elf=$here/program/target/oc-false/sbpfv3-solana-solana/release/bench_program.so
: > out/profile.txt
# opcode lo hi ops-per-step: the hot kernels named in RESULTS.md
for spec in "1 20 30 8" "4 20 30 8" "2 20 30 8" "6 20 30 8" "10 20 30 8" "33 20 30 8" "30 20 30 8" "12 20 30 8" "223 20 30 8" "224 1 2 8" \
            "40 20 30 8" "42 20 30 8" "43 20 30 8" "46 20 30 8" "18 20 30 8" "25 20 30 8" "36 1 2 8" "45 1 2 8" \
            "70 1 2 1" "71 1 2 1" "72 1 2 1" "73 1 2 1" "74 1 2 1" "210 1 2 1" "145 1 2 1" "146 1 2 1" \
            "106 1 2 1000" "181 1 2 1000" "198 1 2 1000" "220 1 2 1000" "194 20 30 8" "190 1 2 8" \
            "243 20 30 8" "244 20 30 8" "245 20 30 8" "246 20 30 8" "247 20 30 8" "248 20 30 8" "249 20 30 8" \
            "19 20 30 8" "20 1 2 8" "26 20 30 8" "27 1 2 8" \
            "403 20 30 8" "404 20 30 8" "406 20 30 8" "407 1 2 8" "427 20 30 8" "428 20 30 8" "431 1 2 8" \
            "443 20 30 8" "444 20 30 8" "446 20 30 8" "447 1 2 8" "467 20 30 8" "468 20 30 8" "471 1 2 8" \
            "500 20 30 8" "501 20 30 8" "503 20 30 8" "504 20 30 8" "506 1 2 8" \
            "513 20 30 8" "514 20 30 8" "516 1 2 8" "521 20 30 8" "522 20 30 8" "524 1 2 8" \
            "527 1 2 1000" "528 1 2 1000" "529 1 2 1000" "539 1 2 1" "546 1 2 1" "553 1 2 1" \
            "563 20 30 8" "571 20 30 8" "577 20 30 8" "580 1 2 1" "587 1 2 1" "594 1 2 1"; do
  set -- $spec
  python3 profile.py runner/target-trace/release/runner "$elf" "$tools/llvm/bin" "$1" "$2" "$3" "$4" >> out/profile.txt
done
if [ "$with_exp" = "--experiments" ]; then ./experiments/measure.sh "$tools" > experiments/measured.tsv; fi
python3 make_results.py "$tools" > results.json
echo "wrote bench/results.json and bench/out/" >&2
