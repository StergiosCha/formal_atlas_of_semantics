# What does a bounded inference search establish?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

A short search can return Unknown for an implication chain that a deeper search proves. Certificates distinguish a resource limit from a positive or negative conclusion.

## Sources

- Tomita, Matsubara, Daido and Bekki (2025), Natural Language Inference with CCG Parser and Automated Theorem Prover for DTS

## Certificates with semantic evidence

Sections 3.2–3.3 of Tomita et al. (2025), pages 2–3, motivate forward projections and bounded backward search. The finite fragment has atoms, absurdity, conjunction and implication. Every returned certificate satisfies an inductive derivation judgment and yields a context-to-proof map in DTS. Positive labels prove the hypothesis and negative labels prove its implication to absurdity.

- [Check returned proof certificates](NliProofs.v) (`search_sound`)
- [Interpret positive and negative labels](NliProofs.v) (`labels_sound`)
- [Realise certificates in DTS](NliProofs.v) (`realization`)

## Two reasons for Unknown

An implication chain gives Unknown with low fuel and a positive certificate with more fuel. A separate pair of interpretations establishes genuine independence for unrelated atoms. That control abstracts the resolved propositions in the scolding example in Table 1 on page 4.

- [Exhibit a proof beyond the fuel limit](NliProofs.v) (`timeout_not_refutation`)
- [Establish independence with two interpretations](NliProofs.v) (`independent_control`)

## The boundary of the guarantee

Consistency excludes simultaneous proof and refutation. The implementation certifies a finite inference fragment inspired by the search architecture. Japanese lexical analysis, CCG parsing, unrestricted dependent proof search and correspondence with the Wani implementation remain separate tasks.

The pair projection is nondependent. The search tries implication elimination only for an atomic goal or absurdity. It can miss valid derivations.

- [Realise certificates in DTS](NliProofs.v) (`realization`)
- [Use consistency to separate proof and refutation](NliProofs.v) (`exclusivity`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 03_certified_nli
```

The build uses temporary directories. The [verification log](../verification/03_certified_nli.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
