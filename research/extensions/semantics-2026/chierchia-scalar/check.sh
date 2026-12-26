#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/model_theoretic" "$T/pragmatics" "$T/scalar"
cat "$REPO/atlas/model_theoretic/GQ_Properties.v" > "$T/model_theoretic/GQ_Properties.v"
cat "$REPO/atlas/pragmatics/Horn1984.v" > "$T/pragmatics/Horn1984.v"
cp "$HERE"/ScalarSpec.v "$T/scalar/"
cp "$HERE/ScalarProofs.v" "$T/scalar/"
cd "$T"
coqc --version | head -1
FLAGS="-R model_theoretic model_theoretic -R pragmatics pragmatics -Q scalar Scalar"
for f in model_theoretic/GQ_Properties.v pragmatics/Horn1984.v scalar/ScalarSpec.v scalar/ScalarProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f scalar/ScalarProofs.vo ]; then
  coqchk -silent -o $FLAGS Scalar.ScalarProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." scalar/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
