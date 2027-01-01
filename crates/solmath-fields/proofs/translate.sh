#!/usr/bin/env bash
# Translate solmath-fields and solmath-hash (with its solmath-fields dependency)
# from Rust to Lean with Charon and Aeneas.
#   proofs/translate.sh TOOLS_DIR OUT_DIR
# TOOLS_DIR holds `charon`, `charon-driver` and `aeneas` from the Aeneas release
# nightly-2026.11.10-0d21a9e. Needs the Rust toolchain nightly-2026-09-17 with
# the rustc-dev, llvm-tools, rust-src and miri components.
# With OUT_DIR = proofs/lean, `git diff` shows whether the proofs still match src/.
set -euo pipefail
tools=$(cd "$1" && pwd); mkdir -p "$2"; out=$(cd "$2" && pwd)
fields_dir=$(cd "$(dirname "$0")/.." && pwd)
hash_dir=$(cd "$fields_dir/../solmath-hash" && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_TARGET_DIR="$work/target" CARGO_BUILD_JOBS=1

# 1. Translate solmath-fields.
cd "$fields_dir"
for checks in false true; do
  export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS="$checks"
  dest="$out"
  if [[ $checks == true ]]; then dest="$work/fields-checked"; mkdir -p "$dest"; fi
  "$tools/charon" cargo --preset aeneas --mir built --sysroot default \
    --start-from crate::m31 --start-from crate::qm31 \
    --start-from crate::baby_bear --start-from crate::koala_bear \
    --start-from crate::goldilocks --start-from crate::quintic --start-from crate::decic \
    --dest-file "$work/fields.llbc" -- --release --lib -j1
  "$tools/aeneas" -sequential -no-progress-bar -abort-on-error -max-recdepth 4096 -backend lean \
    -namespace SolmathFields -dest "$dest" -subdir SolmathFields -split-files "$work/fields.llbc"
done

# The generated types and external calls must coincide before we share them.
for file in Types.lean FunsExternal_Template.lean; do
  diff -u "$out/SolmathFields/$file" "$work/fields-checked/SolmathFields/$file"
done
mkdir -p "$out/SolmathFieldsChecked"
sed -e 's/^namespace SolmathFields$/open SolmathFields\nnamespace SolmathFieldsChecked/' \
    -e 's/^end SolmathFields$/end SolmathFieldsChecked/' \
    "$work/fields-checked/SolmathFields/Funs.lean" > "$out/SolmathFieldsChecked/Funs.lean"

# 2. Translate solmath-hash transparently with its solmath-fields dependency.
cd "$hash_dir"
export RUSTFLAGS="--remap-path-prefix=$fields_dir=../solmath-fields"
for checks in false true; do
  export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS="$checks"
  dest="$out"
  if [[ $checks == true ]]; then dest="$work/hash-checked"; mkdir -p "$dest"; fi
  "$tools/charon" cargo --preset aeneas --mir built --sysroot default \
    --rustc-arg="--remap-path-prefix=$fields_dir=../solmath-fields" \
    --include solmath_fields \
    --start-from crate::poseidon2 \
    --dest-file "$work/hash.llbc" -- --release --lib -j1
  "$tools/aeneas" -sequential -no-progress-bar -abort-on-error -max-recdepth 4096 -backend lean \
    -namespace SolmathHash -dest "$dest" -subdir SolmathHash -split-files "$work/hash.llbc"
done

# solmath-hash must translate with zero opaque externals.
if [[ -e "$out/SolmathHash/FunsExternal_Template.lean" || -e "$work/hash-checked/SolmathHash/FunsExternal_Template.lean" ]]; then
  echo "FAIL: SolmathHash produced opaque external declarations" >&2
  exit 1
fi
diff -u "$out/SolmathHash/Types.lean" "$work/hash-checked/SolmathHash/Types.lean"
mkdir -p "$out/SolmathHashChecked"
sed -e 's/^namespace SolmathHash$/open SolmathHash\nnamespace SolmathHashChecked/' \
    -e 's/^end SolmathHash$/end SolmathHashChecked/' \
    "$work/hash-checked/SolmathHash/Funs.lean" > "$out/SolmathHashChecked/Funs.lean"
