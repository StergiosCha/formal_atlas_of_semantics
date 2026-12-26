# Who gets the flowers?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Every student bought most professors a flower. Must there be a majority of professors who received a flower from every student?

## Sources

- Justyna Grudzińska and Marek Zawadowski (2017), Generalized Quantifiers on Dependent Types: A System for Anaphora
- Jakub Szymanik (2010), Computational Complexity of Polyadic Lifts of Generalized Quantifiers in Natural Language

## Two lists, one common recipient

One student bought flowers for A and B, the other for B and C. Each reached two professors out of three. Only B appears on both lists. The first reading lets the majority vary with the student. The second reading requires a shared majority.

- [Check the two-student counterexample](JointProofs.v) (`individual_only`)
- [Compare individual majorities with iterated quantification](JointProofs.v) (`first_iteration`)

## When can we forget who bought what?

The Atlas comparison combines the purchase example in §3.5 with Szymanik’s branching quantifiers. Assume complete lists without duplicates, at least one student and a test that correctly detects whether a flower was bought for each student–professor pair.

If every combination of a buying student, a recipient and a purchased flower is itself an actual purchase, individual majorities guarantee a shared majority. This is a strong sufficient condition. Even when students agree on recipients they may give different flowers. The shared reading requires no agreement on flower identity.

- [Derive a shared majority under the condition on triples](JointProofs.v) (`rectangular_majority`)
- [Keep the same recipients while changing the flowers](JointProofs.v) (`rectangularity_unnecessary`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py joint
```

The build uses temporary directories. The [verification log](../verification/joint.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
