# From inquisitive meanings to complete proof systems

Formal Atlas of Semantics · Stergios Chatzikyriakidis

A disjunctive-negative normal form connects inquisitive support with finite-premise completeness. A further translation characterizes validity through intuitionistic derivability.

## Sources

- Ciardelli and Roelofsen (2011), Inquisitive Logic

## Normal forms connect meaning and proof

Support is preserved when states are mapped into the canonical model of Boolean valuations. A compositional disjunctive-negative translation preserves support and supports a completeness proof for the existing Atlas calculus.

- [Moving support between arbitrary models and the canonical model](InqLogicProofs.v) (`support_canonical`)
- [Every formula has an equivalent disjunction of negations](InqLogicProofs.v) (`dnt_normal_form`)
- [Completeness for finite lists of premises](InqLogicProofs.v) (`completeness`)

## Finite premises and validity translation

Completeness covers finite premise lists and assumes decidable equality of atoms. The intuitionistic translation result concerns validity. Arbitrary-premise consequence, compactness and Medvedev logic are outside this study. The definitions were checked against the 33-page author manuscript.

- [Completeness for finite lists of premises](InqLogicProofs.v) (`completeness`)
- [Validity translated into intuitionistic derivability](InqLogicProofs.v) (`dnt_translation`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
