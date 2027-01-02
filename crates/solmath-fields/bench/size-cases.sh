#!/usr/bin/env bash
# Program size per called function: builds every case of a probe crate (first
# column of its cases.tsv; feature `c_CASE`, no feature for `bare`) as an sBPF
# program and prints one tab-separated row per program: profile, case, ELF
# bytes, stripped ELF bytes, text bytes, read-only data bytes. The stripped
# file (`llvm-objcopy --strip-all`) is the form `cargo build-sbf` deploys.
#   bench/size-cases.sh PLATFORM_TOOLS_DIR [PROFILE...] > bench/out/size-cases.tsv
#   python3 bench/size-cases/report.py > bench/out/size-cases.md
#   PROBE=size-compare bench/size-cases.sh PLATFORM_TOOLS_DIR anchor > bench/out/size-compare.tsv
#   python3 bench/size-compare/report.py > bench/out/size-compare.md
# PROBE: size-cases (default; solmath-fields and solmath-hash) or size-compare
# (the same operations in the comparator libraries of bench/RESULTS.md).
# PLATFORM_TOOLS_DIR: Anza platform-tools v1.57 (`rust/`, `llvm/`).
# Profiles (default: all seven), set through CARGO_PROFILE_RELEASE_*:
#   anchor                 lto = "fat", codegen-units = 1, overflow-checks = true, opt-level 3
#                          (the [profile.release] written by `anchor init`), sBPF v3
#   lto-unchecked          the same with overflow-checks = false (the profile of bench/size.sh)
#   cargo-default          no profile settings (opt-level 3, no LTO, 16 codegen units, checks off)
#   cargo-default-checked  cargo-default with overflow-checks = true
#   opt-s                  anchor with opt-level "s"
#   opt-z                  anchor with opt-level "z"
#   v0                     anchor on target sbpf-solana-solana (sBPF v0)
# Source paths are remapped so that the output does not depend on where the
# repository or the cargo home directory is.
set -euo pipefail
tools=$(cd "$1" && pwd); shift
here=$(cd "$(dirname "$0")" && pwd)
crates=$(cd "$here/../.." && pwd)
if [ $# -eq 0 ]; then set -- anchor lto-unchecked cargo-default cargo-default-checked opt-s opt-z v0; fi
export RUSTC_BOOTSTRAP=1 PATH="$tools/rust/bin:$PATH" RUSTC="$tools/rust/bin/rustc" CC="$tools/llvm/bin/clang" AR="$tools/llvm/bin/llvm-ar"
probe=${PROBE:-size-cases}
export RUSTFLAGS="--remap-path-prefix=$crates=crates --remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=cargo"
cd "$here/$probe"
sec() { "$tools/llvm/bin/llvm-readelf" -S "$1" | sed 's/\[ */[/' | awk -v n="$2" '$2==n{print $6}'; }
for prof in "$@"; do
  t=sbpfv3-solana-solana
  unset CARGO_PROFILE_RELEASE_LTO CARGO_PROFILE_RELEASE_CODEGEN_UNITS CARGO_PROFILE_RELEASE_OPT_LEVEL CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS
  lto() { export CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 CARGO_PROFILE_RELEASE_OPT_LEVEL="$1" CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS="$2"; }
  case "$prof" in
    anchor) lto 3 true ;;
    lto-unchecked) lto 3 false ;;
    cargo-default) ;;
    cargo-default-checked) export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true ;;
    opt-s) lto s true ;;
    opt-z) lto z true ;;
    v0) lto 3 true; t=sbpf-solana-solana ;;
    *) echo "unknown profile: $prof" >&2; exit 2 ;;
  esac
  export CARGO_TARGET_DIR="target/$prof"
  while IFS=$'\t' read -r c _; do
    case "$c" in bare) feat="" ;; *) feat="c_$c" ;; esac
    "$tools/rust/bin/cargo" build --release --locked --target $t --quiet -j2 ${feat:+--features "$feat"} >&2
    so="$CARGO_TARGET_DIR/$t/release/${probe//-/_}.so"
    "$tools/llvm/bin/llvm-objcopy" --strip-all "$so" "$so.stripped"
    tx=$(sec "$so" .text); ro=$(sec "$so" .rodata)
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$prof" "$c" "$(wc -c < "$so" | tr -d ' ')" "$(wc -c < "$so.stripped" | tr -d ' ')" "$(( 0x${tx:-0} ))" "$(( 0x${ro:-0} ))"
  done < cases.tsv
done
