#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/montague" "$T/sense"
cat "$REPO/atlas/montague/PTQ.v" > "$T/montague/PTQ.v"
cp "$HERE"/SenseSpec.v "$T/sense/"
cp "$HERE/SenseProofs.v" "$T/sense/"
cd "$T"
coqc --version | head -1
FLAGS="-R montague montague -Q sense Sense"
for f in montague/PTQ.v sense/SenseSpec.v sense/SenseProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f sense/SenseProofs.vo ]; then
  coqchk -silent -o $FLAGS Sense.SenseProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." sense/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
