#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/montague_core" "$T/church"
CORE="Syntax Models Calculus BooleanModels BooleanFinite Ty2Syntax Ty2Models"
for f in $CORE; do cat "$REPO/deep/montague_core/$f.v" > "$T/montague_core/$f.v"; done
cp "$HERE"/ChurchSpec.v "$T/church/"
cp "$HERE/ChurchProofs.v" "$T/church/"
cd "$T"
coqc --version | head -1
FLAGS="-Q montague_core MontagueProof -Q church Church"
for f in $(for c in $CORE; do echo "montague_core/$c.v"; done) church/ChurchSpec.v church/ChurchProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f church/ChurchProofs.vo ]; then
  coqchk -silent -o $FLAGS Church.ChurchSpec Church.ChurchProofs
fi
if grep -n -E "Admitted|^ *Axiom |^ *Parameter |^ *Conjecture |admit\." church/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
