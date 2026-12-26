#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/type_logical" "$T/pentus"
for f in Lambek Lambek_Count Lambek_Decision; do cat "$REPO/atlas/type_logical/$f.v" > "$T/type_logical/$f.v"; done
cp "$HERE"/PentusSpec.v "$T/pentus/"
cp "$HERE/PentusProofs.v" "$T/pentus/"
cd "$T"
coqc --version | head -1
FLAGS="-R type_logical type_logical -Q pentus Pentus"
for f in type_logical/Lambek.v type_logical/Lambek_Count.v type_logical/Lambek_Decision.v pentus/PentusSpec.v pentus/PentusProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f pentus/PentusProofs.vo ]; then
  coqchk -silent -o $FLAGS Pentus.PentusSpec Pentus.PentusProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." pentus/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
