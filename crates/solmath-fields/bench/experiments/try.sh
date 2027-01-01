#!/usr/bin/env bash
# Measure one optimisation candidate without touching src/:
#   bench/experiments/try.sh PLATFORM_TOOLS_DIR PATCH [true|false]
# Copies the crate to a temporary directory, applies PATCH there, runs the
# differential tests (bit-identical outputs against Plonky3 and the schoolbook
# references) and the full CU table, and prints the table to stdout.
set -euo pipefail
tools=$(cd "$1" && pwd)
patch=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
here=$(cd "$(dirname "$0")/.." && pwd)        # bench/
crate=$(cd "$here/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/c"
(cd "$crate" && tar --exclude='./bench/program/target' --exclude='./bench/runner/target*' --exclude='./target' --exclude='./proofs' -cf - .) | (cd "$work/c" && tar -xf -)
# reuse the compiled dependencies of the main bench build
[ -d "$here/program/target" ] && cp -R "$here/program/target" "$work/c/bench/program/target" 2>/dev/null || true
(cd "$work/c" && patch -p3 --quiet < "$patch")
if [ "${SKIP_TESTS:-0}" != 1 ]; then
  (cd "$work/c" && CARGO_TARGET_DIR="${HOST_TARGET:-$crate/target}" cargo test --release --quiet 2>&1 | grep -E "test result|FAILED|panicked" >&2)
fi
"$work/c/bench/cu.sh" "$tools" "${3:-false}" "$here/runner/target/release/runner"
