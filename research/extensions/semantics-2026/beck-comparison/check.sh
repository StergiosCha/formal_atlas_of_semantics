#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/model_theoretic" "$T/beck"
cat "$REPO/atlas/model_theoretic/Scale_Structure.v" > "$T/model_theoretic/Scale_Structure.v"
cp "$HERE"/ComparisonSpec.v "$T/beck/"
cp "$HERE/ComparisonProofs.v" "$T/beck/"
cd "$T"
coqc --version | head -1
FLAGS="-R model_theoretic model_theoretic -Q beck BECK"
for f in model_theoretic/Scale_Structure.v beck/ComparisonSpec.v beck/ComparisonProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f beck/ComparisonProofs.vo ]; then
  coqchk -silent -o $FLAGS BECK.ComparisonSpec BECK.ComparisonProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." beck/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
