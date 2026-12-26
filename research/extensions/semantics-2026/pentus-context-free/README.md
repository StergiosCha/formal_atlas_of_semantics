# How Lambek proofs become grammar rules

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Bounded sequents supply unary and binary rewrite rules. The same construction handles the Atlas product-free lexicon by allowing product types in the auxiliary vocabulary.

## Sources

- Mati Pentus (1993), Lambek Grammars Are Context Free

## A cancellation check

The printed Lemma 6 fails when a letter and its inverse flank the identity. A second witness has a nonempty middle word. The proof establishes the length comparison needed for Lemma 7 directly, so the reduction to short sequents survives.

- [Counterexamples and the length lemmas used downstream](PentusProofs.v) (`fg_lengths`)
- [Bounded derivations from short sequents](PentusProofs.v) (`binary_reduction`)

## Which grammars are finite?

Language equality holds given a length bound on lexical and goal types. The separate finite cover of the rules assumes enumerations of both terminals and primitive types. The paper first narrows the primitive stock to those in use. The formal result takes that choice as input.

- [Language equality and finite rule coverage](PentusProofs.v) (`grammar`)
- [Transfer to Atlas lexica with auxiliary product symbols](PentusProofs.v) (`atlas_grammar`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
