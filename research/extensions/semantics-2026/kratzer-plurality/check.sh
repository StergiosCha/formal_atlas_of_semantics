#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
MDIR=research/extensions/mereology-vectors/proofs
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/atlas/pilots" "$T/mereology" "$T/kratzer"
cat "$REPO/atlas/pilots/Davidson1967.v" > "$T/atlas/pilots/Davidson1967.v"
for f in Mereology Link_spec Krifka_spec Krifka; do cat "$REPO/$MDIR/$f.v" > "$T/mereology/$f.v"; done
cp "$HERE"/PluralitySpec.v "$T/kratzer/"
cp "$HERE/PluralityProofs.v" "$T/kratzer/"
cd "$T"
coqc --version | head -1
FLAGS=(-R atlas "" -R mereology "" -Q kratzer KP)   # -R atlas "" as in the Atlas _CoqProject
for f in atlas/pilots/Davidson1967.v mereology/Mereology.v mereology/Link_spec.v mereology/Krifka_spec.v mereology/Krifka.v kratzer/PluralitySpec.v kratzer/PluralityProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q "${FLAGS[@]}" "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f kratzer/PluralityProofs.vo ]; then
  coqchk -silent -o "${FLAGS[@]}" KP.PluralityProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." kratzer/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
