#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/atlas/model_theoretic" "$T/atlas/pilots" "$T/change"
for f in model_theoretic/Scale_Structure pilots/Davidson1967; do cat "$REPO/atlas/$f.v" > "$T/atlas/$f.v"; done
cp "$HERE"/ChangeSpec.v "$T/change/"
cp "$HERE/ChangeProofs.v" "$T/change/"
cd "$T"
coqc --version | head -1
FLAGS=(-R atlas "" -Q change CHANGE)
for f in atlas/model_theoretic/Scale_Structure.v atlas/pilots/Davidson1967.v change/ChangeSpec.v change/ChangeProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q "${FLAGS[@]}" "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f change/ChangeProofs.vo ]; then
  coqchk -silent -o "${FLAGS[@]}" CHANGE.ChangeProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." change/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
