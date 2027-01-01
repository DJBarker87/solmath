#!/usr/bin/env bash
# ELF size of a minimal sBPF v3 program per feature set (tab-separated).
#   bench/size.sh PLATFORM_TOOLS_DIR
set -euo pipefail
tools=$(cd "$1" && pwd); cd "$(dirname "$0")/size"
t=sbpfv3-solana-solana
for feat in "" m31 m31-poseidon2 baby-bear baby-bear-poseidon2 koala-bear koala-bear-poseidon2 goldilocks goldilocks-poseidon2; do
  label=$(echo "${feat:-none}" | sed 's/-poseidon2/ poseidon2/')
  dir="target/f-${feat:-none}"
  RUSTC_BOOTSTRAP=1 PATH="$tools/rust/bin:$PATH" RUSTC="$tools/rust/bin/rustc" CC="$tools/llvm/bin/clang" \
    AR="$tools/llvm/bin/llvm-ar" CARGO_TARGET_DIR="$dir" "$tools/rust/bin/cargo" build --release --target $t \
    --quiet -j2 ${feat:+--features "$feat"} >&2
  so="$dir/$t/release/size_probe.so"
  sec() { "$tools/llvm/bin/llvm-readelf" -S "$so" | sed 's/\[ */[/' | awk -v n="$1" '$2==n{print $6}'; }
  text=$(( 0x$(sec .text) )); r=$(sec .rodata); rodata=$(( 0x${r:-0} ))
  printf '%s\t%s\t%s\t%s\n' "$label" "$(wc -c < "$so" | tr -d ' ')" "$text" "$rodata"
done
