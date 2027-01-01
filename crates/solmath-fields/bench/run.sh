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
            "250 20 30 8" "251 20 30 8" "253 20 30 8" "254 20 30 8" "256 1 2 8" \
            "263 20 30 8" "264 20 30 8" "266 1 2 8" "271 20 30 8" "272 20 30 8" "274 1 2 8" \
            "277 1 2 1000" "278 1 2 1000" "279 1 2 1000" "289 1 2 1" "296 1 2 1" "303 1 2 1" \
            "313 20 30 8" "321 20 30 8" "327 20 30 8" "330 1 2 1" "337 1 2 1" "344 1 2 1"; do
  set -- $spec
  python3 profile.py runner/target-trace/release/runner "$elf" "$tools/llvm/bin" "$1" "$2" "$3" "$4" >> out/profile.txt
done
if [ "$with_exp" = "--experiments" ]; then ./experiments/measure.sh "$tools" > experiments/measured.tsv; fi
python3 make_results.py "$tools" > results.json
echo "wrote bench/results.json and bench/out/" >&2
