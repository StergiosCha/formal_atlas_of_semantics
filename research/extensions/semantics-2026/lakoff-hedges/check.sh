#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/pilots" "$T/hedges"
cat "$REPO/atlas/pilots/Rosch1978.v" > "$T/pilots/Rosch1978.v"
cp "$HERE"/HedgesSpec.v "$T/hedges/"
cp "$HERE/HedgesProofs.v" "$T/hedges/"
cd "$T"
coqc --version | head -1
FLAGS="-Q pilots pilots -Q hedges HEDGES"
for f in pilots/Rosch1978.v hedges/HedgesSpec.v hedges/HedgesProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f hedges/HedgesProofs.vo ]; then
  coqchk -silent -o $FLAGS HEDGES.HedgesSpec HEDGES.HedgesProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." hedges/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
