#!/bin/sh
# Compile the library file by file against an existing Mathlib build, without `lake build`.
# usage: sh build_local.sh <dir of a lake project that has Mathlib built> [module ...]
# Output .olean files go to ./.lake/local/AiryFamily/ (ignored by git).
here="$(cd "$(dirname "$0")" && pwd -W 2>/dev/null || pwd)"
lp="$(cd "$1" && lake env printenv LEAN_PATH)"; shift
out="$here/.lake/local"; mkdir -p "$out/AiryFamily"
mods="$*"
[ -z "$mods" ] && mods="FamTelescope Fam41 Fam42 Fam44 Fam46 Fam45a Fam45b Fam45c Fam47 FamModel Sigma46All Sigma615All GenCore GenPoly GenPhi GenMain GenModel GenDeformCore GenDeform"
cd "$here" || exit 1
for m in $mods; do
  echo "== $m"
  LEAN_PATH="$lp;$out" lean -o "$out/AiryFamily/$m.olean" "AiryFamily/$m.lean" 2>&1 | grep -v 'linter\|^$'
done
