#!/bin/sh
# Offline replay. All local modules are built afresh, in dependency order.
set -eu
cd "$(dirname "$0")"
packages=${1:-.lake/packages}
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
if [ ! -x "$lean" ] || [ ! -r "$packages/mathlib/.lake/build/lib/lean/Mathlib/LinearAlgebra/Dual/Lemmas.olean" ]; then
  echo "Expected Lean 4.37.1 and built mathlib packages. See README.md." >&2
  exit 1
fi

build=$(mktemp -d ./.replay.XXXXXXXX)
trap 'rm -rf "$build"' EXIT
trap 'exit 1' HUP INT TERM
LEAN_PATH=$build
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH

# Some hosts already run the entire shell at nice 10.
run_lean() {
  if [ "${LEAN_ALREADY_NICE:-0}" = 1 ]; then
    "$lean" "$@"
  else
    nice -n 10 "$lean" "$@"
  fi
}
version=$(run_lean --version)
echo "$version"
case "$version" in
  "Lean (version 4.37.1,"*) ;;
  *) echo "Expected Lean 4.37.1." >&2; exit 1 ;;
esac
for module in Cycles Defect Example FiniteQuotient Subspaces Geodesic Triangle Penalty Transfer TwoDistances Desargues; do
  echo "Checking $module.lean"
  run_lean -j1 -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
