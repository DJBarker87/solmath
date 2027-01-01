#!/usr/bin/env bash
# Check library compilation, test compilation, and doctests across all
# supported feature combinations of solmath-fields.
set -euo pipefail

cd "$(dirname "$0")/.."
jobs="${CARGO_BUILD_JOBS:-2}"

run_set() {
    local label="$1"
    shift
    echo "=== feature set: ${label} ==="
    cargo check --lib --tests -j"$jobs" "$@"
    cargo test --release --doc -j"$jobs" "$@"
}

run_set "none"                 --no-default-features
run_set "m31"                  --no-default-features --features m31
run_set "baby-bear"            --no-default-features --features baby-bear
run_set "koala-bear"           --no-default-features --features koala-bear
run_set "goldilocks"           --no-default-features --features goldilocks
run_set "poseidon2"            --no-default-features --features poseidon2
run_set "m31,poseidon2"        --no-default-features --features m31,poseidon2
run_set "baby-bear,poseidon2"  --no-default-features --features baby-bear,poseidon2
run_set "koala-bear,poseidon2" --no-default-features --features koala-bear,poseidon2
run_set "goldilocks,poseidon2" --no-default-features --features goldilocks,poseidon2
run_set "default"
run_set "all-features"         --all-features

echo "feature matrix OK (12 feature sets)"
