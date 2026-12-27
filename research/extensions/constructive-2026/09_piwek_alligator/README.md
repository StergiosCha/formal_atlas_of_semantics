# What can “it” refer to in the barn?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

The barn contains a chain saw or a power drill. The proof separates reaching a proposition about a thing from recovering a particular tool.

## Sources

- Piwek (2006), The ALLIGATOR Theorem Prover for Dependent Type Systems — Description and Proof Sample

## The principle used by the proof

Piwek (2006), PDF pages 4–5 and Figure 1b, encodes disjunction as (p → False) → q and supplies maps from p and q to u. The reproduced term uses double-negation elimination at u. For a fixed u, uniform elimination over every p and q is equivalent to stability of u. The constructive prefix establishes double negation, and stability completes the argument.

- [Reproduce the printed proof term](BarnProofs.v) (`figure_one`)
- [Characterise uniform elimination](BarnProofs.v) (`stability_exact`)
- [Locate the constructive proof boundary](BarnProofs.v) (`boundary`)

## Easier instances and retained witnesses

Decidability of p provides a constructive route for an individual instance. A tagged choice of typed tool witnesses preserves both the entity and its branch evidence. Two distinct saws show why branch information alone can lose the selected identity.

The tagged comparison is an elementary rearrangement of dependent pairs. It does not resolve a pronoun in discourse.

- [Eliminate with a decidable branch](BarnProofs.v) (`decidable_route`)
- [Retain tool identity and branch evidence](BarnProofs.v) (`refinement`)
- [Test the loss of tool identity](BarnProofs.v) (`branch_insufficient`)

## The diagnostic fragment

A persistent two-world model validates the three premises while delaying u, which establishes the derivability boundary for the specified implication-and-absurdity calculus. The source presents a propositional sample. The typed tool refinement belongs to this comparison, while the full prover and its declared background knowledge have a broader scope.

- [Locate the constructive proof boundary](BarnProofs.v) (`boundary`)
- [Retain tool identity and branch evidence](BarnProofs.v) (`refinement`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 09_piwek_alligator
```

The build uses temporary directories. The [verification log](../verification/09_piwek_alligator.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
