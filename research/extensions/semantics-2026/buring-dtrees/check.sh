#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/inquisitive" "$T/model_theoretic" "$T/dtrees"
cat "$REPO/atlas/model_theoretic/Focus_Alternatives.v" > "$T/model_theoretic/Focus_Alternatives.v"
for f in InqB Questions_Partitions; do cat "$REPO/atlas/inquisitive/$f.v" > "$T/inquisitive/$f.v"; done
cp "$HERE"/DtreesSpec.v "$T/dtrees/"
cp "$HERE/DtreesProofs.v" "$T/dtrees/"
cd "$T"
coqc --version | head -1
FLAGS="-R inquisitive inquisitive -R model_theoretic model_theoretic -Q dtrees DTREES"
for f in inquisitive/InqB.v inquisitive/Questions_Partitions.v model_theoretic/Focus_Alternatives.v dtrees/DtreesSpec.v dtrees/DtreesProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f dtrees/DtreesProofs.vo ]; then
  coqchk -silent -o $FLAGS DTREES.DtreesProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." dtrees/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
