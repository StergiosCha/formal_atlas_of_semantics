#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/pentus" "$T/type_logical" "$T/pf"
for f in Lambek Lambek_Count Lambek_Decision; do cat "$REPO/atlas/type_logical/$f.v" > "$T/type_logical/$f.v"; done
cp "$HERE"/../pentus-context-free/Pentus{Spec,Proofs}.v "$T/pentus/"
cp "$HERE"/PentusPFSpec.v "$T/pf/"
cp "$HERE/PentusPFProofs.v" "$T/pf/"
cd "$T"
coqc --version | head -1
FLAGS="-R type_logical type_logical -Q pentus Pentus -Q pf PentusPF"
for f in type_logical/Lambek.v type_logical/Lambek_Count.v type_logical/Lambek_Decision.v pentus/PentusSpec.v pentus/PentusProofs.v pf/PentusPFSpec.v pf/PentusPFProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f pf/PentusPFProofs.vo ]; then
  coqchk -silent -o $FLAGS PentusPF.PentusPFSpec PentusPF.PentusPFProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." pf/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
