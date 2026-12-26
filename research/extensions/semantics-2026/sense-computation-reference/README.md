# Different senses can compute the same reference

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Two descriptions can reach the same answer by different steps. Does reversing the order of two queries count as a different computation?

## Sources

- Muskens (2005), Sense and the Computation of Reference

## Programs and senses

For the selected normal-form language, the liberal reference program computes the intended classical interpretation. Distinct senses can share reference, and the representation distinguishes query identity with and without conjunction order.

- [Correctness of the liberal reference program](SenseProofs.v) (`program_correct`)
- [Equal reference without identical sense](SenseProofs.v) (`hyperintensional`)

## Source readings and limits

The printed-schema and liberal programs are kept distinct. The denotation paradox is tested in a reduced propositional model: the contradiction uses additional closure converses, while a countermodel satisfies only the stated fragment. This does not refute the full theory or its least-model reading.

- [Which closure assumptions drive the denotation paradox](SenseProofs.v) (`denotes`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
