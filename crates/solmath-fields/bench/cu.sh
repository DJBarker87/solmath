#!/usr/bin/env bash
# CU table for one overflow-checks setting, tab-separated on stdout.
#   bench/cu.sh PLATFORM_TOOLS_DIR [false|true] [RUNNER_BINARY]
# PLATFORM_TOOLS_DIR is Anza platform-tools v1.57 (`rust/` and `llvm/`).
set -euo pipefail
tools=$(cd "$1" && pwd); of=${2:-false}; cd "$(dirname "$0")"
here=$(pwd)
t=sbpfv3-solana-solana
(cd program && RUSTC_BOOTSTRAP=1 PATH="$tools/rust/bin:$PATH" RUSTC="$tools/rust/bin/rustc" \
  CC="$tools/llvm/bin/clang" AR="$tools/llvm/bin/llvm-ar" CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS="$of" \
  CARGO_TARGET_DIR="target/oc-$of${BENCH_FEATURES:+-$BENCH_FEATURES}" "$tools/rust/bin/cargo" build --release --locked --target $t --quiet -j2 ${BENCH_FEATURES:+--features "$BENCH_FEATURES"} >&2)
elf="$here/program/target/oc-$of${BENCH_FEATURES:+-$BENCH_FEATURES}/$t/release/bench_program.so"
runner=${3:-}
if [ -z "$runner" ]; then
  (cd runner && cargo ${RUNNER_TOOLCHAIN:+"+$RUNNER_TOOLCHAIN"} build --release --locked --quiet ${RUNNER_FLAGS:-} >&2)
  runner="$here/runner/target/release/runner"
fi
RUST_LOG=off "$runner" bench "$elf"
