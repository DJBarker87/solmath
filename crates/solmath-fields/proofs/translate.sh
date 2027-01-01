#!/usr/bin/env bash
# Translate the Rust to Lean with Charon and Aeneas.
#   proofs/translate.sh TOOLS_DIR OUT_DIR
# TOOLS_DIR holds `charon`, `charon-driver` and `aeneas` from the Aeneas release
# nightly-2026.11.10-0d21a9e. Needs the Rust toolchain nightly-2026-09-17 with
# the rustc-dev, llvm-tools, rust-src and miri components.
# With OUT_DIR = proofs/lean, `git diff` shows whether the proofs still match src/.
set -euo pipefail
tools=$(cd "$1" && pwd); mkdir -p "$2"; out=$(cd "$2" && pwd)
cd "$(dirname "$0")/.."
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_TARGET_DIR="$work/target" CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
"$tools/charon" cargo --preset aeneas --mir built --sysroot default \
  --start-from crate::poseidon2 --start-from crate::m31 --start-from crate::qm31 \
  --start-from crate::baby_bear --start-from crate::koala_bear --start-from crate::goldilocks --start-from crate::quintic --start-from crate::decic \
  --dest-file "$work/out.llbc" -- --release --lib
"$tools/aeneas" -sequential -no-progress-bar -abort-on-error -max-recdepth 4096 -backend lean \
  -namespace SolmathFields -dest "$out" -subdir SolmathFields -split-files "$work/out.llbc"
