# How scalar strengthening changes under embedding

Formal Atlas of Semantics · Stergios Chatzikyriakidis

A typed compositional fragment tracks scalar alternatives through upward and downward contexts. Its comparisons identify conditions under which strengthened meanings entail plain meanings and when local and global strengthening differ.

## Sources

- Chierchia (2004), Scalar Implicatures, Polarity Phenomena, and the Syntax/Pragmatics Interface

## Composition and monotonicity

Strong meanings entail plain meanings when every application is upward or downward monotone. Downward application uses the plain argument and recalculates alternatives. An exactly-two model shows why the monotonicity restriction matters. The determiner bridge uses the existing scope and restrictor definitions.

- [Strengthening preserves entailment in monotone trees](ScalarProofs.v) (`strength_condition`)
- [Downward contexts recompute scalar strengthening](ScalarProofs.v) (`de_recalibration`)
- [Scope and restrictor monotonicity agree with the determiner core](ScalarProofs.v) (`determiner_bridge`)

## Local versus global strengthening

Believing strengthened content and strengthening a belief claim differ. One entailment requires a nonempty accessibility domain. The converse requires competence about the stronger alternative. These premises remain explicit.

- [Local and global belief strengthening need different conditions](ScalarProofs.v) (`local_global`)

## Source and implementation scope

The source is the May 2002 manuscript associated with the 2004 chapter. Alternatives are implemented as lists, with a one-entry test replacing the source’s singleton-set test. Duplicate or extensionally collapsed entries can therefore affect the recursion. The results concern this specified fragment, not a representation theorem for arbitrary alternative sets or the full NPI analysis.

- [Strengthening preserves entailment in monotone trees](ScalarProofs.v) (`strength_condition`)
- [Downward contexts recompute scalar strengthening](ScalarProofs.v) (`de_recalibration`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
