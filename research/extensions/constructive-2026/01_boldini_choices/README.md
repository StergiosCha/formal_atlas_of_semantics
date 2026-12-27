# Can two owners choose different donkeys?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Every man who owns a donkey beats it. Selecting one donkey for each owner can recover every single-owner test and still miss a comparison between owners.

## Sources

- Michel Bourdeau and Pascal Boldini (2004), Avant propos sur la théorie constructive des types

## One owner at a time

The earlier Atlas study cites p. 10, note 13, and credits the example to Sundholm. We use that passage record and its strong reading. The selection policies are an Atlas extension. Agreement for every predicate of an owner and a donkey holds exactly when each owned pair occurs in some allowed selection.

- [Check coverage of every owned pair](ChoiceProofs.v) (`unary`)
- [Build a selection from a complete finite list and decidable ownership](ChoiceProofs.v) (`enumeration`)

## Comparing two owners

Suppose both owners own both donkeys. A policy that always gives both owners the same donkey reaches each donkey separately. It misses every mixed pair. Agreement on all two-owner comparisons requires reaching every pair simultaneously. Given decidable owner equality and an initial valid selection, we can change the choices of two distinct owners independently under the unrestricted policy.

- [Test simultaneous coverage](ChoiceProofs.v) (`binary`)
- [Inspect the two-owner counterexample](ChoiceProofs.v) (`Examples.joint_failure`)
- [Change the selection for two distinct owners](ChoiceProofs.v) (`completion`)
- [Repeat one owner instead](ChoiceProofs.v) (`diagonal`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 01_boldini_choices
```

The build uses temporary directories. The [verification log](../verification/01_boldini_choices.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
