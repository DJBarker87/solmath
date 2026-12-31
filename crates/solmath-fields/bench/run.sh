#!/usr/bin/env bash
# Measure compute units on sBPF v3.
#   bench/run.sh PLATFORM_TOOLS_DIR [true|false]
# PLATFORM_TOOLS_DIR is Anza platform-tools v1.57 (`rust/` and `llvm/`).
# The second argument sets overflow-checks (default false). The runner (Mollusk)
# needs a host rustc of at least 1.98.1, e.g. RUSTUP_TOOLCHAIN=nightly-2026-09-17.
set -euo pipefail
tools=$(cd "$1" && pwd); cd "$(dirname "$0")"
t=sbpfv3-solana-solana
(cd program && RUSTC_BOOTSTRAP=1 PATH="$tools/rust/bin:$PATH" RUSTC="$tools/rust/bin/rustc" \
  CC="$tools/llvm/bin/clang" AR="$tools/llvm/bin/llvm-ar" CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS="${2:-false}" \
  "$tools/rust/bin/cargo" build --release --target $t)
cd runner
RUST_LOG=off cargo run --release --locked -- ../program/target/$t/release/bench_program.so
