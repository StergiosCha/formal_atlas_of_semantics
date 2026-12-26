#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/atlas/model_theoretic" "$T/wagner"
for f in Focus_Alternatives GQ_Properties; do cat "$REPO/atlas/model_theoretic/$f.v" > "$T/atlas/model_theoretic/$f.v"; done
cp "$HERE"/AssociationSpec.v "$T/wagner/"
cp "$HERE/AssociationProofs.v" "$T/wagner/"
cd "$T"
coqc --version | head -1
FLAGS="-R atlas \"\" -Q wagner WAGNER"
for f in atlas/model_theoretic/Focus_Alternatives.v atlas/model_theoretic/GQ_Properties.v wagner/AssociationSpec.v wagner/AssociationProofs.v; do
  [ -f "$f" ] || exit 1
  eval coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f wagner/AssociationProofs.vo ]; then
  eval coqchk -silent -o $FLAGS WAGNER.AssociationSpec WAGNER.AssociationProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." wagner/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
