#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/montague" "$T/core" "$T/lewis"
CORE="Syntax Models Calculus BooleanModels BooleanFinite Ty2Syntax Ty2Models ILSyntax ILTranslation"
cat "$REPO/atlas/montague/PTQ.v" > "$T/montague/PTQ.v"
for f in $CORE; do cat "$REPO/deep/montague_core/$f.v" > "$T/core/$f.v"; done
cp "$HERE"/LewisSpec.v "$T/lewis/"
cp "$HERE/LewisProofs.v" "$T/lewis/"
cd "$T"
coqc --version | head -1
FLAGS="-Q montague montague -Q core MontagueProof -Q lewis Lewis"
for f in montague/PTQ.v $(for c in $CORE; do echo "core/$c.v"; done) lewis/LewisSpec.v lewis/LewisProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f lewis/LewisProofs.vo ]; then
  coqchk -silent -o $FLAGS Lewis.LewisProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." lewis/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
