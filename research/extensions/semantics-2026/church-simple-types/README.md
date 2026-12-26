# What Church’s typed proofs require

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Follow the axioms through Church’s derivations and compare their interpretation with the Atlas Ty2 semantics. The higher numeral theorem exposes an extra dependency in the printed proof.

## Sources

- Alonzo Church (1940), A Formulation of the Simple Theory of Types

## From axiom variants to higher numerals

Church permits variants of axioms as proof lines on p. 62. The derivation of formula 26 starts with Axiom 8 at the individual type. Its higher steps use 30 and hence 28, whose proof passes through 27 and Axiom 7. The study leaves open whether another route avoids 7.

- [Deduction with a specified stock of axioms](ChurchProofs.v) (`deduction`)
- [The numeral derivations and their axiom sets](ChurchProofs.v) (`derived_theorems`)

## Model assumptions

With function extensionality the two infinity axioms can each be separated from the rest. In the Ty2 embedding, interpretation commutes with translation and theorem truth requires validity of the selected axioms. The comparison with unprovable propositional equality uses additional classical truth and choice assumptions.

- [Separate independence tests for Axioms 7 and 8](ChurchProofs.v) (`independence`)
- [Preservation of denotation in Ty2](ChurchProofs.v) (`ty2_bridge`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
