# When crossed composition changes word order

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Trace how a slash’s direction and mode affect which words can combine. The study tests specific English, Turkish and Swiss German patterns against the Atlas Lambek calculus.

## Sources

- Mark Steedman and Jason Baldridge (2011), Combinatory Categorial Grammar

## What the Lambek translation preserves

With crossing disabled, each derivation in the encoded fragment yields a Lambek proof with the same denotation. Two crossed-dependency examples fail after erasure. The longer family has a general positive construction, with the negative tests confined to the two fixed examples.

- [Meaning preservation without crossing](CcgProofs.v) (`lambek_bridge`)
- [Two separating patterns and a family of derivations](CcgProofs.v) (`crossing`)

## Lexical choices matter

The study follows the 62-page manuscript. In (65c) the mode controls the intermediate constituent, while its slash direction already conflicts with the relative pronoun. With permissive slashes, the raised categories from (109) also yield ‘proved Marcel completeness’. Blocking depends on the chosen lexicon and rule inventory.

- [When slash modes license composition](CcgProofs.v) (`modal_control`)
- [A verb-first reading under permissive modes](CcgProofs.v) (`scrambled_order`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
