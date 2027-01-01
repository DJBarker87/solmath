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
export RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_TARGET_DIR="$work/target" CARGO_BUILD_JOBS=1
for checks in false true; do
  export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS="$checks"
  dest="$out"
  if [[ $checks == true ]]; then dest="$work/checked"; mkdir -p "$dest"; fi
  "$tools/charon" cargo --preset aeneas --mir built --sysroot default \
    --start-from crate::poseidon2 --start-from crate::m31 --start-from crate::qm31 \
    --start-from crate::baby_bear --start-from crate::koala_bear --start-from crate::goldilocks --start-from crate::quintic --start-from crate::decic \
    --dest-file "$work/out.llbc" -- --release --lib -j1
  "$tools/aeneas" -sequential -no-progress-bar -abort-on-error -max-recdepth 4096 -backend lean \
    -namespace SolmathFields -dest "$dest" -subdir SolmathFields -split-files "$work/out.llbc"
done

# The generated types and external calls must coincide before we share them.
for file in Types.lean FunsExternal_Template.lean; do
  diff -u "$out/SolmathFields/$file" "$dest/SolmathFields/$file"
done
mkdir -p "$out/SolmathFieldsChecked"
sed -e 's/^namespace SolmathFields$/open SolmathFields\nnamespace SolmathFieldsChecked/' \
    -e 's/^end SolmathFields$/end SolmathFieldsChecked/' \
    "$dest/SolmathFields/Funs.lean" > "$out/SolmathFieldsChecked/Funs.lean"
