# Can the current temperature tell us whether it rose?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

It is 20 degrees now. Earlier it was either 10 or 30. Which properties of a record can we recover from its current value alone?

## Sources

- Robin Cooper (2017), Adapting Type Theory with Records for Natural Language Semantics

## The exact representation criterion

Cooper distinguishes run(r.x) and rise(r) on printed p.88, (35b) and (36a–b), in “Contents of Constituents in Compositional Semantics as Dependent Types”. The study uses actual well-formed TTR records whose argument type requires an individual field x, with an explicit evidence record for returned content. A property admits an equivalent representation through x exactly when it agrees on all records sharing x. A canonical one-field record supplies the constructive proof without choice or extensionality.

- [Individual-only representation exactly matches invariance under shared x](FramesProofs.v) (`erasure_exact`)

## Two observations distinguish rise

Both records have current temperature 20. Earlier temperature is 10 in one and 30 in the other, so rise holds only in the first. Retaining both observations preserves this content when other fields change. The prior-temperature field and arithmetic definition of rise are choices of this example.

- [Equal current temperatures can have different rise content](FramesProofs.v) (`separation`)
- [Keeping both observations preserves rise content](FramesProofs.v) (`history_preserved`)

## Formal scope

The result is a factorization lemma for predicates on well-formed TTR records. The Atlas builds a separate model for each predicate R and uses the record as a predicate code. Inhabitation then expresses R by construction. Interpreting run and rise together in one object-language model remains open here.

- [Individual-only representation exactly matches invariance under shared x](FramesProofs.v) (`erasure_exact`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 06_cooper_frames
```

The build uses temporary directories. The [verification log](../verification/06_cooper_frames.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
