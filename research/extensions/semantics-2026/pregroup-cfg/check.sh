#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/type_logical" "$T/categorical" "$T/pgcfg"
cat "$REPO/atlas/type_logical/Lambek.v" > "$T/type_logical/Lambek.v"
cat "$REPO/atlas/categorical/DisCoCat.v" > "$T/categorical/DisCoCat.v"
# PregroupCfgBase.v is copied from an unreviewed study (see its header).
cp "$HERE"/PregroupCfgBase.v "$HERE"/PregroupCfgSpec.v "$T/pgcfg/"
cp "$HERE/PregroupCfgProofs.v" "$T/pgcfg/"
cd "$T"
coqc --version | head -1
FLAGS="-R type_logical type_logical -R categorical categorical -Q pgcfg PGCFG"
for f in type_logical/Lambek.v categorical/DisCoCat.v pgcfg/PregroupCfgBase.v pgcfg/PregroupCfgSpec.v pgcfg/PregroupCfgProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f pgcfg/PregroupCfgProofs.vo ]; then
  coqchk -silent -o $FLAGS PGCFG.PregroupCfgProofs
fi
if grep -n -E "Admitted|^Axiom |^Parameter |admit\." pgcfg/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
