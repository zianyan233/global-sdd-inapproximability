#!/usr/bin/env bash
# A direct build against the package oleans from the pinned Lake manifest.
set -euo pipefail
cd "$(dirname "$0")"
exec ./locked.sh bash -eu -o pipefail -c '
packages="${MATHLIB_PACKAGES:-.lake/packages}"
test -d "$packages/mathlib" || { echo "Fetch the Mathlib cache as in README.md" >&2; exit 1; }
export LEAN_PATH=$(printf "%s:" "$packages"/*/.lake/build/lib/lean)
mkdir -p .lake/build/lib/lean
lean --version
revision=$(git -C "$packages/mathlib" rev-parse HEAD)
test "$revision" = 56a005855ea17e0b0958f73ec801ae140b0a1679
echo "Mathlib $revision"
echo "lean -j 4 -DwarningAsError=true -o .lake/build/lib/lean/GlobalSDD.olean GlobalSDD.lean"
lean -j 4 -DwarningAsError=true -o .lake/build/lib/lean/GlobalSDD.olean GlobalSDD.lean
echo "Build succeeded"
'
