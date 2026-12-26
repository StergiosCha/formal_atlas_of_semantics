# Do coextensive messages license the same inferences?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Two descriptions can apply to exactly the same things. What must a hearer’s inference rule preserve if we replace one description with the other?

## Sources

- Breitholtz and Cooper (2021), Dogwhistles as Inferences in Interaction

## What the hearer can ignore

A relation on TTR types can use just the extension of its input precisely when substituting any coextensive input preserves its possible conclusions. The conclusions remain type codes. The result extends to finite paths of licensed steps.

- [Characterise inference from extensions](TopoiProofs.v) (`factor`)
- [Extend invariance to paths](TopoiProofs.v) (`paths`)

## A two-hearer example

We stipulate a rule that recognises a particular code. Two hearers then draw different conclusions and a coextensive replacement can block the inference. This is one possible model of a topos. The separate calculation for reward table (17) checks which response pair gives mean reward 1. Neither calculation establishes speaker intent or the probability of a response.

- [Compare the two hearers](TopoiProofs.v) (`different_hearers`)
- [Replace the code and keep its extension](TopoiProofs.v) (`coextensive_substitution_fails`)
- [Check the four payoffs](TopoiProofs.v) (`intended_only`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 03
```

The build uses temporary directories. The [verification log](../verification/03_topoi.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
