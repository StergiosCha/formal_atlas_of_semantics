#!/bin/bash
# Compiles the study in a fresh temporary directory against the Atlas
# files in this checkout.  Nothing is built in the repository or in
# this folder.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="${ATLAS_REPO:-$(cd "$HERE/../../../.." && pwd)}"
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT
 mkdir -p "$T/montague" "$T/dynamic" "$T/cdrt"
cat "$REPO/atlas/montague/PTQ.v" > "$T/montague/PTQ.v"
for f in DPL DRT_to_DPL; do cat "$REPO/atlas/dynamic/$f.v" > "$T/dynamic/$f.v"; done
cp "$HERE"/CdrtSpec.v "$T/cdrt/"
cp "$HERE/CdrtProofs.v" "$T/cdrt/"
cp "$HERE/CdrtBridge.v" "$T/cdrt/"
cd "$T"; coqc --version | head -1
FLAGS="-R montague montague -R dynamic dynamic -Q cdrt CDRT"

echo "== Spec and Proofs (must be axiom-free) =="
for f in montague/PTQ.v cdrt/CdrtSpec.v cdrt/CdrtProofs.v; do
  [ -f "$f" ] || exit 1; coqc -q $FLAGS "$f"; echo "compiled $f"; done
if [ -f cdrt/CdrtProofs.vo ]; then
  coqchk -silent -o $FLAGS CDRT.CdrtProofs 2>&1 | tee chk_proofs.txt
  grep -q "Axioms: <none>" chk_proofs.txt || { echo "AXIOMS IN SPEC OR PROOFS"; exit 1; }
fi

echo "== Bridge (imports DPL.v, which loads two axioms) =="
if [ -f cdrt/CdrtBridge.v ] && [ -f cdrt/CdrtProofs.vo ]; then
  for f in dynamic/DPL.v dynamic/DRT_to_DPL.v cdrt/CdrtBridge.v; do
    coqc -q $FLAGS "$f"; echo "compiled $f"; done
  echo "-- coqchk CDRT.CdrtBridge"
  coqchk -silent -o $FLAGS CDRT.CdrtBridge 2>&1 | tee chk_bridge.txt
  echo "-- coqchk dynamic.DRT_to_DPL (the Atlas file alone, for comparison)"
  coqchk -silent -o $FLAGS dynamic.DRT_to_DPL 2>&1 | tee chk_atlas.txt
  if diff <(sed -n '/Axioms:/,/^$/p' chk_bridge.txt) <(sed -n '/Axioms:/,/^$/p' chk_atlas.txt); then
    echo "bridge axioms = axioms of the Atlas file alone"
  else echo "BRIDGE ADDS AXIOMS"; exit 1; fi
fi

if grep -n -E "Admitted|^Axiom |^Parameter |admit\." cdrt/*.v; then echo "FORBIDDEN KEYWORD"; exit 1; fi
if grep -n -E "^(Proof|Qed|Theorem|Lemma)" cdrt/CdrtSpec.v; then echo "PROOF IN SPEC"; exit 1; fi
echo "check passed"
