#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/inquisitive" "$T/inql"
for f in InqB; do cat "$REPO/atlas/inquisitive/$f.v" > "$T/inquisitive/$f.v"; done
cp "$HERE"/InqLogicSpec.v "$T/inql/"
cp "$HERE/InqLogicProofs.v" "$T/inql/"
cd "$T"
coqc --version | head -1
FLAGS="-R inquisitive inquisitive -Q inql INQL"
for f in inquisitive/InqB.v inql/InqLogicSpec.v inql/InqLogicProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f inql/InqLogicProofs.vo ]; then
  coqchk -silent -o $FLAGS INQL.InqLogicProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." inql/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
