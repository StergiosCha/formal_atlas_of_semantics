# Which adverbs can we drop?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

John buttered the toast with a knife in the kitchen. Which changes to the modifiers preserve what follows from that sentence?

## Sources

- Zhaohui Luo and Yunbao Shi (2026), Variable polyadicity without events: a type-theoretic analysis of event semantics, Mathematical Structures in Computer Science 36, e11, pp. 1–23, DOI 10.1017/S0960129526100504

## One verb, any number of modifiers

In §2.2.2, pp. 6–8, each modifier tests the original verb meaning with the subject fixed. The resulting sentence requires the base assertion and every modifier test. Appendix B.1, pp. 19–20, already proves that one modifier can be dropped. The Atlas proof gives the conjunction for every finite list.

The comparison uses a single entity type for both arguments.

- [Expand a verb of any arity into a conjunction](PolyadicProofs.v) (`normalize_vp`)

## An exact test for entailment

The Atlas comparison allows every interpretation of the verb and modifier labels. Entailment holds across all such interpretations exactly when every target label occurs in the source. Swapping the knife and kitchen phrases or repeating one preserves the reading. A single object suffices to expose a missing label, even when each modifier entails its input.

- [Characterize entailment by inclusion of labels](PolyadicProofs.v) (`all_models`)
- [Detect a missing label with one object](PolyadicProofs.v) (`uniform_entailment`)
- [Check repetition, reordering and omission](PolyadicProofs.v) (`duplication_and_drop`)

## What changes under nesting?

Suppose an outer modifier respects equivalent input predicates and entails its input. Applying it after any intersective restriction agrees with testing both modifiers separately exactly when the outer modifier itself adds a fixed condition by conjunction.

In the two-object example the outer modifier requires its input to hold everywhere. It passes on the original predicate, then fails when the first modifier restricts that predicate to one object.

- [Identify the modifiers that commute with intersective restriction](PolyadicProofs.v) (`sequential_criterion`)
- [Separate nested and parallel tests on two objects](PolyadicProofs.v) (`nesting_gap`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 04_polyadicity
```

The build uses temporary directories. The [verification log](../verification/04_polyadicity.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
