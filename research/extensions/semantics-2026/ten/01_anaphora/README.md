# Who gives which flower to whom?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

After “Every student bought most professors a flower”, the continuation “They will give them to them tomorrow” depends on how the buyers, recipients and flowers are linked.

## Sources

- Justyna Grudzińska and Marek Zawadowski (2017), Generalized Quantifiers on Dependent Types: A System for Anaphora

## Retaining each purchase

In §3.5, example (5), the professors depend on the student and the flowers depend on both. For the distributive continuation, checking each dependent family gives the same answer as checking a relation of purchase triples. Reading the majority test as a claim about purchases requires a complete list of professors without repetitions and a test that detects exactly the existence of a purchase.

- [Compare dependent families with triples](FibresProofs.v) (`nested`)
- [Express the universal test as a dynamic implication](FibresProofs.v) (`dynamic`)

## Swapping deliveries

A swap preserves three separate lists and can still send a flower to the wrong professor. All universal tests survive separation exactly when every combination from the lists was present. For a test about flowers alone the flower list suffices. The dynamic comparison uses an update that ignores the incoming assignment, so it establishes only the implication test for these triples.

- [Inspect the swapped deliveries](FibresProofs.v) (`lost_link`)
- [When separate lists suffice](FibresProofs.v) (`erasure`)
- [Project onto flowers alone](FibresProofs.v) (`escape`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 01
```

The build uses temporary directories. The [verification log](../verification/01_anaphora.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
