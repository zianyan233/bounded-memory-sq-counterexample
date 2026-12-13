#!/usr/bin/env bash
# Without arguments, use the pinned Lake project. With --local, use the supplied
# Lean toolchain and LEAN_PATH; build project modules one at a time in a fresh tree.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
cleanup() { rm -rf -- "$tmp"; }
trap cleanup EXIT
python3 verification/exact.py > "$tmp/exact.json"
diff -u verification/exact.json "$tmp/exact.json"
echo "exact: output matches"
export LEAN_NUM_THREADS=1
(
  cd lean
  lean --version | grep -F 'version 4.33.1,'
  case "${1:-}" in
    --local)
      : "${LEAN_PATH:?Set LEAN_PATH to the absolute paths for the pinned Mathlib and its dependencies}"
      export LEAN_PATH="$tmp:$LEAN_PATH"
      mkdir -p "$tmp/SquareSQ"
      for unit in Average Matrix Dimension Decoder Estimates Storage Growth Profile; do
        lean -DwarningAsError=true -o "$tmp/SquareSQ/$unit.olean" "SquareSQ/$unit.lean"
        echo "$unit passed"
      done
      lean -DwarningAsError=true SquareSQ.lean > "$tmp/axioms.txt"
      ;;
    "")
      lake build SquareSQ
      lake env lean -DwarningAsError=true SquareSQ.lean > "$tmp/axioms.txt"
      ;;
    *)
      echo "usage: bash verification/replay.sh [--local]" >&2
      exit 2
      ;;
  esac
)
python3 verification/audit.py "$tmp/axioms.txt"
diff -u verification/axioms.txt "$tmp/axioms.txt"
echo "kernel report: exact match"
