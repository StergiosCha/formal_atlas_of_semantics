#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/model_theoretic" "$T/vag"
for f in Scale_Structure; do cat "$REPO/atlas/model_theoretic/$f.v" > "$T/model_theoretic/$f.v"; done
cp "$HERE"/VaguenessSpec.v "$T/vag/"
cp "$HERE/VaguenessProofs.v" "$T/vag/"
cd "$T"
coqc --version | head -1
FLAGS="-R model_theoretic model_theoretic -Q vag VAG"
for f in model_theoretic/Scale_Structure.v vag/VaguenessSpec.v vag/VaguenessProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f vag/VaguenessProofs.vo ]; then
  coqchk -silent -o $FLAGS VAG.VaguenessSpec VAG.VaguenessProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." vag/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
