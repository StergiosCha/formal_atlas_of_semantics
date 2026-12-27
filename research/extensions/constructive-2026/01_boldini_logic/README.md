# Can a description pick out one copy of a book?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Two copies contain the same work. If every global feature applies to both copies equally, can a feature that applies only locally tell them apart?

## Sources

- Pascal Boldini (1993), Structuration cognitive et logique intrinsèque, Mathématiques et sciences humaines 121, pp. 49–70

## From objects to features and back

Boldini’s Definitions 5.5.1–2 on pp. 60–61 take a collection of objects to the local Boolean features shared by its members. Going back collects all objects satisfying those features wherever they apply. Lemma 5.5.3 relates these operations by a Galois correspondence. Repeating the round trip makes no further change. The selected features inherit restriction and gluing when the original family supports them.

- [Read the correspondence in Lemma 5.5.3](LocalProofs.v) (`boldini_553`)
- [Repeat the round trip](LocalProofs.v) (`boldini_554`)
- [Check restriction and gluing](LocalProofs.v) (`eps_subsheaf`)

## One more neighbourhood

Start with one physical copy. Global tests of the work recover both copies. A physical identifier recovers only the selected one. The Atlas also keeps the global tests fixed and adds an open containing just the other copy. Definition 5.5.2 admits every available feature on an open with no selected member. Even the constantly false feature qualifies there, excluding the other copy. This uses the empty case of the definition explicitly.

- [Compare the three readings](LocalProofs.v) (`copies`)
- [Check that the global features stay fixed](LocalProofs.v) (`extra_open`)
- [See which invariance condition fails](LocalProofs.v) (`criteria`)

## When does a match exist?

Suppose related objects share neighbourhoods and feature values, and each point has a local test that fails there but passes on every unrelated point nearby. The Atlas proves that passing the description rules out the absence of a related selected object, and conversely. Inferring existence requires stability of that claim. The proof uses Boolean tests with total representatives and the stability theorem from the Piwek study. It covers this local fragment of Boldini’s 1993 paper.

- [Inspect the double negation and its hypotheses](LocalProofs.v) (`local_recovery`)
- [Apply the stability criterion](LocalProofs.v) (`positive_recovery`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 01_boldini_logic
```

The build uses temporary directories. The [verification log](../verification/01_boldini_logic.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
