#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/pragmatics" "$T/model_theoretic" "$T/deal"
cat "$REPO/atlas/pragmatics/Horn1984.v" > "$T/pragmatics/Horn1984.v"
for f in GQ_Properties Counterfactuals; do cat "$REPO/atlas/model_theoretic/$f.v" > "$T/model_theoretic/$f.v"; done
cp "$HERE"/ModalsSpec.v "$T/deal/"
cp "$HERE/ModalsProofs.v" "$T/deal/"
cd "$T"
coqc --version | head -1
FLAGS="-R pragmatics pragmatics -R model_theoretic model_theoretic -Q deal DEAL"
for f in pragmatics/Horn1984.v model_theoretic/GQ_Properties.v model_theoretic/Counterfactuals.v deal/ModalsSpec.v deal/ModalsProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f deal/ModalsProofs.vo ]; then
  coqchk -silent -o $FLAGS DEAL.ModalsSpec DEAL.ModalsProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." deal/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
