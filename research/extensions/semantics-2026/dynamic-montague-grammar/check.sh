#!/bin/bash
# Builds in a fresh temp dir. Nothing is written to the Atlas repository
# or to this folder.
# Usage: bash check.sh   (ATLAS_REPO overrides the repository path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/montague" "$T/mc" "$T/dynamic" "$T/dmg"
cat "$REPO/atlas/montague/PTQ.v" > "$T/montague/PTQ.v"
for f in Ty2Syntax ILSyntax; do cat "$REPO/deep/montague_core/$f.v" > "$T/mc/$f.v"; done
cat "$REPO/atlas/dynamic/DPL.v" > "$T/dynamic/DPL.v"
cp "$HERE"/DmgSpec.v "$T/dmg/"
cp "$HERE/DmgProofs.v" "$T/dmg/"
cp "$HERE/DmgBridge.v" "$T/dmg/"
cd "$T"
coqc --version | head -1
FLAGS="-R montague montague -Q mc MontagueProof -R dynamic dynamic -Q dmg DMG"

# Part 1: DmgSpec.v and DmgProofs.v, which must rest on no axiom.
for f in montague/PTQ.v mc/Ty2Syntax.v mc/ILSyntax.v dmg/DmgSpec.v dmg/DmgProofs.v; do
  [ -f "$f" ] || exit 1
  coqc -q $FLAGS "$f"   # a failure stops the script
  echo "compiled $f"
done
if [ -f dmg/DmgProofs.vo ]; then
  echo "== coqchk DMG.DmgProofs =="
  coqchk -silent -o $FLAGS DMG.DmgProofs 2>&1 | tee chk_proofs.txt
  grep -q "Axioms: <none>" chk_proofs.txt || { echo "AXIOMS IN DmgProofs"; exit 1; }
fi

# Part 2: the bridge to the Atlas DPL core, checked separately.  DPL.v
# loads Classical and FunctionalExtensionality; no other axiom is allowed.
if [ -f dmg/DmgBridge.v ]; then
  for f in dynamic/DPL.v dmg/DmgBridge.v; do
    coqc -q $FLAGS "$f"
    echo "compiled $f"
  done
  echo "== coqchk DMG.DmgBridge =="
  coqchk -silent -o $FLAGS DMG.DmgBridge 2>&1 | tee chk_bridge.txt
  sed -n '/^\* Axioms:/,/^\* Constants/p' chk_bridge.txt | grep -E '^ +[A-Za-z]' \
    | grep -v -E 'Coq\.Logic\.(Classical_Prop\.classic|FunctionalExtensionality\.functional_extensionality_dep)$' \
    && { echo "UNEXPECTED AXIOM IN DmgBridge"; exit 1; }
  echo "bridge axioms: only those of the Atlas DPL.v"
fi

if grep -n -E "Admitted|^Axiom |^Parameter |admit\." dmg/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
echo "check passed"
