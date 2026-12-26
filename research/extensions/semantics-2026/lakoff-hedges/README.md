# How hedges change degrees of truth

Formal Atlas of Semantics · Stergios Chatzikyriakidis

What happens at the midpoint of a fuzzy scale? The study checks an intensifier, tests criteria for “regular” and finds how much room a presupposition leaves for nonsense.

## Sources

- Lakoff (1973), Hedges: A Study in Meaning Criteria and the Logic of Fuzzy Concepts

## An intensifier at the midpoint

On p. 480 the lower formula gives 1 at a membership degree of one half. The upper formula gives one half. Squaring the membership degree in the lower formula makes the two branches agree and lowers values below the midpoint.

- [Printed and amended contrast intensification](HedgesProofs.v) (`zadeh`)

## Can a regular fish qualify strictly?

An example meeting the definitional, primary and characteristic criteria while missing a secondary one defeats the study’s original exclusion claim. The revised result records the overlap. A separate alternative using union restores exclusion.

- [Counterexample to the first Atlas conjecture](HedgesProofs.v) (`criteria_first_version_false`)
- [Which exclusions survive the example](HedgesProofs.v) (`criteria_corrected`)

## Three components of a judgment

Under the study’s truth-based entailment rule, a presupposition of truth degree q requires a nonsense component of at least 1 − 2q. For q between zero and one half this bound is attainable.

- [A sharp lower bound for nonsense](HedgesProofs.v) (`presupposition`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
