# Which parts are small enough?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

When can we build every object satisfying a predicate out of smaller pieces that also satisfy it? Compare counting distinct atoms with measuring the length of a participant vector.

## Sources

- Champollion (2017), Parts of a Whole: Distributivity as a Bridge

## From parts to sums

We use the 2017 book, pp. 94–95, (62)–(64). The book relates these formulas to the 2015 article, which we have yet to check directly. A piece must satisfy the predicate and a fixed granularity test. We use finite nonempty sums and allow pieces to overlap.

If every member can be built from pieces, closure under binary sums ensures that the pieces generate exactly the predicate. For finite atomic sums the study also gives a cover test. The stated cover theorem includes strong supplementation as a redundant hypothesis.

- [Characterise generation by small pieces](StratificationProofs.v) (`generation`)
- [Cover pluralities with pairs of atoms](StratificationProofs.v) (`pairs`)

## What survives fusion?

A vector listing A, A and B is longer than one listing A and B, yet both have the same sum. Counting distinct atoms gives the same bound on each presentation. The pair example uses the identity dimension and the predicate of pluralities.

- [Compare distinct counts with the sum](StratifiedVectorsProofs.v) (`count_test_correct`)
- [Test two presentations and a repetition](StratifiedVectorsProofs.v) (`vector_pair_instance`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 05
```

The build uses temporary directories. The [verification log](../verification/05_stratification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
