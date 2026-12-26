#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/mtt_ranta" "$T/postsup"
cat "$REPO/atlas/mtt_ranta/Numerals_IC.v" > "$T/mtt_ranta/Numerals_IC.v"
cp "$HERE"/PostsupSpec.v "$T/postsup/"
cp "$HERE/PostsupProofs.v" "$T/postsup/"
cd "$T"
coqc --version | head -1
FLAGS="-Q mtt_ranta mtt_ranta -Q postsup Postsup"
for f in mtt_ranta/Numerals_IC.v postsup/PostsupSpec.v postsup/PostsupProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f postsup/PostsupProofs.vo ]; then
  coqchk -silent -o $FLAGS Postsup.PostsupProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." postsup/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
