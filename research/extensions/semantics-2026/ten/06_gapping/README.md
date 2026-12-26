# Two modal readings of one gapped sentence

Formal Atlas of Semantics · Stergios Chatzikyriakidis

“Mrs. J can’t live in Boston and Mr. J in LA.” Is it impossible for them to do both, or is each move impossible on its own?

## Sources

- Kubota and Levine (2016), Gapping as hypothetical reasoning

## Derivations and scope

The lexical derivations compute both modal scopes. A model with two accessible worlds permits each arrangement separately while forbidding their conjunction, separating the readings.

- [The two meanings computed from lexical derivations](GapsProofs.v) (`lexical_reductions`)
- [Separate impossibilities entail joint impossibility](GapsProofs.v) (`scope_entailment`)
- [Two accessible worlds separate the readings](GapsProofs.v) (`different`)

## Scope and source choices

The locative example adapts the analysis of eating in the manuscript discussion on pp. 32–34 and appendix derivations on pp. 38–39. Lowering is an added rule with a checked interpretation. We supply the order of the words. The converse holds for every choice of predicates only when there are no accessible worlds, where both readings are vacuously true.

- [The two meanings computed from lexical derivations](GapsProofs.v) (`lexical_reductions`)
- [Uniform converse holds exactly without accessible worlds](GapsProofs.v) (`converse_exact`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 06
```

The build uses temporary directories. The [verification log](../verification/06_gapping.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
