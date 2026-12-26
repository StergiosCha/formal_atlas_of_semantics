# When do plural events distribute?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Two children can each lift two boxes. Which readings follow from summing events, and which require closing the whole verb phrase under sums?

## Sources

- Kratzer (2007), On the Plurality of Verbs

## Closing the phrase

In the June 2005 manuscript, (12a) and (18a) place closure at different levels. The phrasal reading admits a model that the lexical reading misses. It also admits joint action, so it does not force each child to act separately.

- [A phrasal reading beyond lexical closure](PluralityProofs.v) (`distributive`)

## Why the ball stays the same

Under cumulative predication, atomic ball themes and uniqueness of the theme for each event, a qualifying subevent must involve the same ball. The study adds uniqueness as a precise sufficient condition for the discussion on p. 21. A countermodel shows what can happen without it.

- [A sufficient condition for retaining one ball](PluralityProofs.v) (`single_ball`)

## Counting event pairs

At an atomic event, closing a relation under finite sums reduces to closing the individuals associated with that event. The model of Figure 7 needs more than two original pairs to generate the displayed sum.

- [Atomic events and the limit of two generating pairs](PluralityProofs.v) (`winter`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
