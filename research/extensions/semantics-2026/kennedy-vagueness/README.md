# Where does a positive adjective begin?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

“At least the standard” and “above the standard” can agree on every object in a finite sample. A dense scale exposes the difference.

## Sources

- Kennedy (2007), Vagueness and Grammar: The Semantics of Relative and Absolute Gradable Adjectives

## What the sample hides

The April 2006 draft gives a weak threshold for relative adjectives in (77a). On any finite list of measured objects a shifted strict threshold can match it, and conversely. On the full rational scale with an interior standard the equivalence fails.

- [Finite agreement and a dense-scale separation](VaguenessProofs.v) (`positive_form`)

## What endpoints predict

The study assigns one contextual input to a relative standard and zero to each available endpoint. Minimizing this count favors an endpoint whenever one exists. Both endpoint interpretations remain available on a closed scale. Comparative entailment tests also depend on how fully objects populate the scale.

- [Endpoint preferences under a contextual cost rule](VaguenessProofs.v) (`interpretive_economy`)
- [Why two measured objects can mislead](VaguenessProofs.v) (`entailment_tests`)

## Changing the standard

When each step in a series is smaller than the difference between its endpoints, a suitable standard can treat each neighboring pair alike while distinguishing the endpoints. No one standard can do this for every pair.

- [Pairwise agreement without a common standard](VaguenessProofs.v) (`similarity`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
