# Possible at a world, unacceptable as information

Formal Atlas of Semantics · Stergios Chatzikyriakidis

An epistemic contradiction can hold at one world while no nonempty information state accepts it throughout. Recursive supposition shifts the information state used by embedded possibility claims.

## Sources

- Yalcin (2007), Epistemic Modals

## Truth and acceptance differ

The recursive clauses allow a world to satisfy p and might not-p, yet prevent any nonempty state from accepting that conjunction. Supposition universally evaluates its complement in the agent’s own state and passes that state to embedded modals. Empty supposition states form an explicit boundary because universal acceptance becomes vacuous.

- [No nonempty state accepts an epistemic contradiction](EpistemicProofs.v) (`contradiction`)
- [Nonempty supposition states reject the contradiction](EpistemicProofs.v) (`supposition_contradiction`)

## Scope and source choices

The comparison with the imported Veltman development covers possibility applied to factual formulas, including when the test is evaluated inside supposition. It does not equate nested modal languages or sequential dynamic conjunction. The Yalcin clauses were checked against the author-hosted published PDF. Veltman source fidelity is inherited from the earlier Atlas study. These are finite propositional clause checks and bridges, not the full probability or conditional analysis.

- [Factual possibility acceptance agrees with Veltman’s test](EpistemicProofs.v) (`veltman_bridge`)
- [The factual test follows the shifted supposition state](EpistemicProofs.v) (`supposition_veltman`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 10
```

The build uses temporary directories. The [verification log](../verification/10_epistemic.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
