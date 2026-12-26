# What contrastive topic adds to focus

Formal Atlas of Semantics · Stergios Chatzikyriakidis

A compositional comparison shows how contrastive-topic values group alternatives that ordinary focus flattens together. It also identifies what is lost when sets of answers are represented as partitions.

## Sources

- Büring (2003), On D-Trees, Beans, and B-Accents

## Compositional comparison

The flattening result is proved by structural induction on typed phrase markers. Topic and focus may therefore share ordinary alternatives while organizing those alternatives differently.

- [Flattening contrastive-topic values preserves focus alternatives](DtreesProofs.v) (`ct_focus`)
- [Distinct lexical propositions separate the two topic–focus patterns](DtreesProofs.v) (`exchange`)
- [Partitions preserve entailment but lose answer-set distinctions](DtreesProofs.v) (`ct_questions`)

## Scope and source choices

The partition bridge preserves question entailment, but distinct sets of propositions can induce the same partition. The source used is the December 2000 manuscript. Focus marking uses an explicit singleton repair and discourse congruence uses a two-question reading.

- [Partitions preserve entailment but lose answer-set distinctions](DtreesProofs.v) (`ct_questions`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
