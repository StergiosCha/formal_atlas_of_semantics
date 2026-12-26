# Where can a hypothetical wolf be mentioned again?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

If a wolf came in, when could “it” refer back to the wolf? This study isolates the scope restriction on a context name in modal dependent type semantics.

## Sources

- Iimura, Mizuno and Bekki (2025), Modal Subordination in Dependent Type Semantics

## A name that remains in scope

The encoding of possibility elimination in Appendix A.4 tracks which context names occur free under nested binders. An external name can be extracted from some well-formed package exactly when it is on the supplied list. A name introduced only inside the package cannot escape.

- [Characterise the extractable names](ModalDTSProofs.v) (`extraction_exact`)
- [Inspect the encoded case from Figure 3](ModalDTSProofs.v) (`figure_three`)

## What the example assumes

External names are assumed to have the required context type. Ordinary antecedents have already been filtered. The hypothetical route also requires a lexical premise that wolves are nonhuman. The proof checks availability of a way to fill the slot. It does not track which arrival supplied the wolf or select a preferred antecedent.

- [Compare ordinary and hypothetical routes](ModalDTSProofs.v) (`resolution_exact`)
- [Check the case with neither route](ModalDTSProofs.v) (`no_unmodalised_resolution`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 02
```

The build uses temporary directories. The [verification log](../verification/02_modal_dts.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
